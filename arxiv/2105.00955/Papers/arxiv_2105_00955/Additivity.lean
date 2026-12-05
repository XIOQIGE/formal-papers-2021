module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aline Jaqueline de Oliveira Andrade,
   Gabriela C. Moraes, Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, "Nonlinear
   $*$-Jordan-type derivations on alternative $*$-algebras", arXiv:2105.00955,
   https://arxiv.org/abs/2105.00955, DOI: https://doi.org/10.33048/semi.2022.19.012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00955.Basic

/-!
# Additivity of Nonlinear $*$-Jordan-Type Derivations (`arXiv:2105.00955`, Claims 1–8)

This module formalizes Claims 1 through 8 of Section 2 of Andrade–Moraes–Ferreira–Ferreira
(`arXiv:2105.00955`), proving that every map $\Phi : A \to A$ satisfying the two-sided unit
specialization of the nonlinear $*$-Jordan $n$-derivation identity ($n \ge 2$) on a unital
complex alternative $*$-algebra $A$ with a symmetric idempotent $e$ satisfying $(\spadesuit)$
and $(\clubsuit)$ is additive: $\Phi(a + b) = \Phi(a) + \Phi(b)$ for all $a, b \in A$.
-/

namespace Papers.arxiv_2105_00955

public section

open NonAssocRing

section DefectLemmas

variable {A : Type*} [NonAssocRing A] [StarRing A] {n : ℕ} {Φ : A → A}
  (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ)

include hΦ in
private lemma xiJordanStar_add_defect_right (x y₁ y₂ : A) :
    xiJordanStar n 1 x (Φ (y₁ + y₂) - Φ y₁ - Φ y₂) =
      Φ (xiJordanStar n 1 x (y₁ + y₂)) -
        Φ (xiJordanStar n 1 x y₁) - Φ (xiJordanStar n 1 x y₂) := by
  rw [xiJordanStar_sub_right, xiJordanStar_sub_right, hΦ.2 x (y₁ + y₂), hΦ.2 x y₁, hΦ.2 x y₂,
    unitPrefixLeibnizSum_add_right, xiJordanStar_add_right]
  abel

include hΦ in
private lemma xiJordanStar_add_defect_left (x₁ x₂ y : A) :
    xiJordanStar n 1 (Φ (x₁ + x₂) - Φ x₁ - Φ x₂) y =
      Φ (xiJordanStar n 1 (x₁ + x₂) y) -
        Φ (xiJordanStar n 1 x₁ y) - Φ (xiJordanStar n 1 x₂ y) := by
  rw [xiJordanStar_sub_left, xiJordanStar_sub_left, hΦ.2 (x₁ + x₂) y, hΦ.2 x₁ y, hΦ.2 x₂ y,
    unitPrefixLeibnizSum_add_left, xiJordanStar_add_left]
  abel

include hΦ in
private lemma xiJordanStar_add3_defect_right (x y₁ y₂ y₃ : A) :
    xiJordanStar n 1 x (Φ (y₁ + y₂ + y₃) - Φ y₁ - Φ y₂ - Φ y₃) =
      Φ (xiJordanStar n 1 x (y₁ + y₂ + y₃)) -
        Φ (xiJordanStar n 1 x y₁) - Φ (xiJordanStar n 1 x y₂) - Φ (xiJordanStar n 1 x y₃) := by
  have h1 := xiJordanStar_add_defect_right hΦ x (y₁ + y₂) y₃
  have h2 := xiJordanStar_add_defect_right hΦ x y₁ y₂
  have hsplit : Φ (y₁ + y₂ + y₃) - Φ y₁ - Φ y₂ - Φ y₃ =
      (Φ (y₁ + y₂ + y₃) - Φ (y₁ + y₂) - Φ y₃) + (Φ (y₁ + y₂) - Φ y₁ - Φ y₂) := by abel
  rw [hsplit, xiJordanStar_add_right, h1, h2]
  abel

include hΦ in
private lemma xiJordanStar_add4_defect_right (x y₁ y₂ y₃ y₄ : A) :
    xiJordanStar n 1 x (Φ (y₁ + y₂ + y₃ + y₄) - Φ y₁ - Φ y₂ - Φ y₃ - Φ y₄) =
      Φ (xiJordanStar n 1 x (y₁ + y₂ + y₃ + y₄)) - Φ (xiJordanStar n 1 x y₁) -
        Φ (xiJordanStar n 1 x y₂) - Φ (xiJordanStar n 1 x y₃) - Φ (xiJordanStar n 1 x y₄) := by
  have h1 := xiJordanStar_add_defect_right hΦ x (y₁ + y₂ + y₃) y₄
  have h2 := xiJordanStar_add3_defect_right hΦ x y₁ y₂ y₃
  have hsplit : Φ (y₁ + y₂ + y₃ + y₄) - Φ y₁ - Φ y₂ - Φ y₃ - Φ y₄ =
      (Φ (y₁ + y₂ + y₃ + y₄) - Φ (y₁ + y₂ + y₃) - Φ y₄) +
        (Φ (y₁ + y₂ + y₃) - Φ y₁ - Φ y₂ - Φ y₃) := by abel
  rw [hsplit, xiJordanStar_add_right, h1, h2]
  abel

include hΦ in
private lemma phi_xiJordanStar_add_four {x₀ x₁ y₀ y₁ : A}
    (hx : Φ (x₀ + x₁) = Φ x₀ + Φ x₁) (hy : Φ (y₀ + y₁) = Φ y₀ + Φ y₁) :
    Φ (xiJordanStar n 1 (x₀ + x₁) (y₀ + y₁)) =
      Φ (xiJordanStar n 1 x₀ y₀) + Φ (xiJordanStar n 1 x₀ y₁) +
        Φ (xiJordanStar n 1 x₁ y₀) + Φ (xiJordanStar n 1 x₁ y₁) := by
  rw [hΦ.2 (x₀ + x₁) (y₀ + y₁), hΦ.2 x₀ y₀, hΦ.2 x₀ y₁, hΦ.2 x₁ y₀, hΦ.2 x₁ y₁,
    hx, hy, unitPrefixLeibnizSum_add_left, unitPrefixLeibnizSum_add_right,
    unitPrefixLeibnizSum_add_right, xiJordanStar_add_left, xiJordanStar_add_right,
    xiJordanStar_add_right, xiJordanStar_add_left, xiJordanStar_add_right,
    xiJordanStar_add_right]
  abel

end DefectLemmas

section PeirceEvaluations

variable {A : Type*} [NonAssocRing A] [StarRing A] [Module ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
  {e : A} {n : ℕ}

omit [StarRing A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma pow2_inv_cancel_smul (m : ℕ) (x : A) :
    (((2 : ℂ) ^ m)⁻¹) • (((2 : ℂ) ^ m) • x) = x := by
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul]

omit [StarRing A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma smul_pow2_inv_cancel (m : ℕ) (x : A) :
    ((2 : ℂ) ^ m) • ((((2 : ℂ) ^ m)⁻¹) • x) = x := by
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

private lemma xiJordanStar_one_eq_zero_iff (hn : 2 ≤ n) (x y : A) :
    xiJordanStar n 1 x y = 0 ↔ jordanStarProd x y = 0 := by
  rw [xiJordanStar_one_eq_pow_smul n hn x y]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  simpa [pow2_inv_cancel_smul (n - 2)] using
    congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) h

omit [StarRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma altIdemp_mul_of_mem {i j : Fin 2} {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) : altIdemp e i * x = x :=
  (mem_altPeirceAddSubgroup_iff.mp hx).1

omit [StarRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma mul_altIdemp_of_mem {i j : Fin 2} {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) : x * altIdemp e j = x :=
  (mem_altPeirceAddSubgroup_iff.mp hx).2

omit [StarRing A] [StarModule ℂ A] in
private lemma smul_mem_altPeirceAddSubgroup (c : ℂ) {i j : Fin 2} {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) : c • x ∈ altPeirceAddSubgroup e i j := by
  rw [mem_altPeirceAddSubgroup_iff] at hx ⊢
  exact ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

omit [StarRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma altIdemp_mem_diag (he : IsIdempotentElem e) (i : Fin 2) :
    altIdemp e i ∈ altPeirceAddSubgroup e i i := by
  rw [mem_altPeirceAddSubgroup_iff]
  exact ⟨altIdemp_mul_self he i, altIdemp_mul_self he i⟩

private lemma star_pow2_inv (n : ℕ) :
    star (((2 : ℂ) ^ (n - 2))⁻¹) = ((2 : ℂ) ^ (n - 2))⁻¹ := by
  simp only [star_inv₀, star_pow, Complex.star_def, Complex.conj_ofNat]

private lemma xiJordanStar_altIdemp_mem_self (hstar : star e = e) (hn : 2 ≤ n)
    (k i j : Fin 2) {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) :
    xiJordanStar n 1 (altIdemp e k) x ∈ altPeirceAddSubgroup e i j := by
  rw [xiJordanStar_one_eq_pow_smul n hn, jordanStarProd_apply, star_altIdemp hstar k]
  refine smul_mem_altPeirceAddSubgroup _ (add_mem ?_ ?_)
  · by_cases h1 : k = i
    · subst h1; rwa [altIdemp_mul_of_mem hx]
    · rw [altIdemp_mul_eq_zero_of_ne h1 hx]; exact zero_mem _
  · by_cases h2 : k = j
    · subst h2; rwa [mul_altIdemp_of_mem hx]
    · rw [mul_altIdemp_eq_zero_of_ne h2 hx]; exact zero_mem _

omit [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma jordanStarProd_altIdemp_left_eq [IsAlternative A] (he : IsIdempotentElem e)
    (hstar : star e = e) (k : Fin 2) (t : A) :
    jordanStarProd (altIdemp e k) t =
      (if k = 0 then 2 * altPeirceProj e 0 0 t else 0) +
      altPeirceProj e 0 1 t + altPeirceProj e 1 0 t +
      (if k = 1 then 2 * altPeirceProj e 1 1 t else 0) := by
  have h00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 t
  have h01 := altPeirceProj_mem_altPeirceAddSubgroup he 0 1 t
  have h10 := altPeirceProj_mem_altPeirceAddSubgroup he 1 0 t
  have h11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 t
  rw [jordanStarProd_apply, star_altIdemp hstar k]
  conv_lhs => rw [eq_sum_altPeirceProj e t]
  fin_cases k
  · simp only [↓reduceIte, Fin.zero_eta, zero_ne_one, mul_add, add_mul,
      altIdemp_mul_of_mem h00, mul_altIdemp_of_mem h00, altIdemp_mul_of_mem h01,
      mul_altIdemp_of_mem h10,
      altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h10,
      altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h11,
      mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h01,
      mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h11, two_mul]
    abel
  · simp only [one_ne_zero, ↓reduceIte, Fin.mk_one, mul_add, add_mul,
      altIdemp_mul_of_mem h10, mul_altIdemp_of_mem h01, altIdemp_mul_of_mem h11,
      mul_altIdemp_of_mem h11,
      altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h00,
      altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h01,
      mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h00,
      mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h10, two_mul]
    abel

private lemma components_of_xiJordanStar_altIdemp_zero_left [IsAlternative A]
    (he : IsIdempotentElem e) (hstar : star e = e) (hn : 2 ≤ n) {t : A}
    (ht : xiJordanStar n 1 (altIdemp e 0) t = 0) :
    altPeirceProj e 0 0 t = 0 ∧ altPeirceProj e 0 1 t = 0 ∧ altPeirceProj e 1 0 t = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, jordanStarProd_altIdemp_left_eq he hstar 0 t] at ht
  simp only [↓reduceIte, zero_ne_one] at ht
  have h00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 t
  have ht00 : 2 * altPeirceProj e 0 0 t ∈ altPeirceAddSubgroup e 0 0 := by
    rw [two_mul]; exact add_mem h00 h00
  obtain ⟨c00, c01, c10, _⟩ := altPeirceAddSubgroup_components_eq_zero ht00
    (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 t)
    (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 t) (zero_mem _) ht
  exact ⟨two_mul_eq_zero_imp c00, c01, c10⟩

private lemma components_of_xiJordanStar_altIdemp_one_left [IsAlternative A]
    (he : IsIdempotentElem e) (hstar : star e = e) (hn : 2 ≤ n) {t : A}
    (ht : xiJordanStar n 1 (altIdemp e 1) t = 0) :
    altPeirceProj e 0 1 t = 0 ∧ altPeirceProj e 1 0 t = 0 ∧ altPeirceProj e 1 1 t = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, jordanStarProd_altIdemp_left_eq he hstar 1 t] at ht
  simp only [one_ne_zero, ↓reduceIte] at ht
  have h11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 t
  have ht11 : 2 * altPeirceProj e 1 1 t ∈ altPeirceAddSubgroup e 1 1 := by
    rw [two_mul]; exact add_mem h11 h11
  obtain ⟨_, c01, c10, c11⟩ := altPeirceAddSubgroup_components_eq_zero (zero_mem _)
    (altPeirceProj_mem_altPeirceAddSubgroup he 0 1 t)
    (altPeirceProj_mem_altPeirceAddSubgroup he 1 0 t) ht11 ht
  exact ⟨c01, c10, two_mul_eq_zero_imp c11⟩

private lemma components_of_xiJordanStar_altIdemp_sub_left [IsAlternative A]
    (he : IsIdempotentElem e) (hstar : star e = e) (hn : 2 ≤ n) {t : A}
    (ht : xiJordanStar n 1 (altIdemp e 0 - altIdemp e 1) t = 0) :
    altPeirceProj e 0 0 t = 0 ∧ altPeirceProj e 1 1 t = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, sub_jordanStarProd,
    jordanStarProd_altIdemp_left_eq he hstar 0 t,
    jordanStarProd_altIdemp_left_eq he hstar 1 t] at ht
  simp only [↓reduceIte, zero_ne_one, one_ne_zero] at ht
  have ht' : 2 * altPeirceProj e 0 0 t + 0 + 0 + -(2 * altPeirceProj e 1 1 t) = 0 := by
    calc
      2 * altPeirceProj e 0 0 t + 0 + 0 + -(2 * altPeirceProj e 1 1 t)
        = (2 * altPeirceProj e 0 0 t + altPeirceProj e 0 1 t + altPeirceProj e 1 0 t + 0) -
          (0 + altPeirceProj e 0 1 t + altPeirceProj e 1 0 t + 2 * altPeirceProj e 1 1 t) := by
          abel
      _ = 0 := ht
  have h00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 t
  have h11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 t
  have ht00 : 2 * altPeirceProj e 0 0 t ∈ altPeirceAddSubgroup e 0 0 := by
    rw [two_mul]; exact add_mem h00 h00
  have ht11 : -(2 * altPeirceProj e 1 1 t) ∈ altPeirceAddSubgroup e 1 1 := by
    rw [two_mul]; exact neg_mem (add_mem h11 h11)
  obtain ⟨c00, _, _, c11⟩ :=
    altPeirceAddSubgroup_components_eq_zero ht00 (zero_mem _) (zero_mem _) ht11 ht'
  exact ⟨two_mul_eq_zero_imp c00, two_mul_eq_zero_imp (neg_eq_zero.mp c11)⟩

private lemma component_offDiag_of_xiJordanStar_altIdemp_right [IsAlternative A]
    (he : IsIdempotentElem e) (hstar : star e = e) (hn : 2 ≤ n) (k : Fin 2) {t : A}
    (ht : xiJordanStar n 1 t (altIdemp e k) = 0) :
    (if k = 0 then altPeirceProj e 1 0 t else altPeirceProj e 0 1 t) = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, jordanStarProd_apply] at ht
  have h00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 t
  have h01 := altPeirceProj_mem_altPeirceAddSubgroup he 0 1 t
  have h10 := altPeirceProj_mem_altPeirceAddSubgroup he 1 0 t
  have h11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 t
  have hs00 := star_mem_altPeirceAddSubgroup hstar h00
  have hs01 := star_mem_altPeirceAddSubgroup hstar h01
  have hs10 := star_mem_altPeirceAddSubgroup hstar h10
  have hs11 := star_mem_altPeirceAddSubgroup hstar h11
  fin_cases k
  · change t * altIdemp e 0 + altIdemp e 0 * star t = 0 at ht
    have heq : t * altIdemp e 0 + altIdemp e 0 * star t =
        (altPeirceProj e 0 0 t + star (altPeirceProj e 0 0 t)) +
          star (altPeirceProj e 1 0 t) + altPeirceProj e 1 0 t + 0 := by
      conv_lhs => rw [eq_sum_altPeirceProj e t]
      simp only [star_add, add_mul, mul_add,
        mul_altIdemp_of_mem h00, altIdemp_mul_of_mem hs00,
        mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h01,
        altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hs01,
        mul_altIdemp_of_mem h10, altIdemp_mul_of_mem hs10,
        mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h11,
        altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hs11]
      abel
    rw [heq] at ht
    exact (altPeirceAddSubgroup_components_eq_zero
      (add_mem h00 hs00) hs10 h10 (zero_mem _) ht).2.2.1
  · change t * altIdemp e 1 + altIdemp e 1 * star t = 0 at ht
    have heq : t * altIdemp e 1 + altIdemp e 1 * star t =
        0 + altPeirceProj e 0 1 t + star (altPeirceProj e 0 1 t) +
          (altPeirceProj e 1 1 t + star (altPeirceProj e 1 1 t)) := by
      conv_lhs => rw [eq_sum_altPeirceProj e t]
      simp only [star_add, add_mul, mul_add,
        mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h00,
        altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hs00,
        mul_altIdemp_of_mem h01, altIdemp_mul_of_mem hs01,
        mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h10,
        altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hs10,
        mul_altIdemp_of_mem h11, altIdemp_mul_of_mem hs11]
      abel
    rw [heq] at ht
    exact (altPeirceAddSubgroup_components_eq_zero
      (zero_mem _) h01 hs01 (add_mem h11 hs11) ht).2.1

private lemma xiJordanStar_altIdemp_opp_diag (hstar : star e = e) (hn : 2 ≤ n) {i k : Fin 2}
    (hki : k ≠ i) {x : A} (hx : x ∈ altPeirceAddSubgroup e i i) :
    xiJordanStar n 1 (altIdemp e k) x = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, jordanStarProd_apply, star_altIdemp hstar k,
    altIdemp_mul_eq_zero_of_ne hki hx, mul_altIdemp_eq_zero_of_ne hki hx, add_zero]

private lemma xiJordanStar_altIdemp_sub_of_mem_offDiag (hstar : star e = e) (hn : 2 ≤ n)
    {i j : Fin 2} (hij : i ≠ j) {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) :
    xiJordanStar n 1 (altIdemp e 0 - altIdemp e 1) x = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, jordanStarProd_apply, star_sub,
    star_altIdemp hstar 0, star_altIdemp hstar 1, sub_mul, mul_sub]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change x ∈ altPeirceAddSubgroup e 0 1 at hx
    rw [altIdemp_mul_of_mem hx, mul_altIdemp_of_mem hx,
      altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hx,
      mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hx]
    abel
  · change x ∈ altPeirceAddSubgroup e 1 0 at hx
    rw [altIdemp_mul_of_mem hx, mul_altIdemp_of_mem hx,
      altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hx,
      mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hx]
    abel
  · exact absurd rfl hij

private lemma xiJordanStar_altIdemp_right_of_mem_offDiag (hstar : star e = e) (hn : 2 ≤ n)
    {i j : Fin 2} (hij : i ≠ j) {x : A} (hx : x ∈ altPeirceAddSubgroup e i j) :
    xiJordanStar n 1 x (altIdemp e i) = 0 := by
  rw [xiJordanStar_one_eq_zero_iff hn, jordanStarProd_apply,
    mul_altIdemp_eq_zero_of_ne hij hx,
    altIdemp_mul_eq_zero_of_ne hij (star_mem_altPeirceAddSubgroup hstar hx), add_zero]

private lemma xiJordanStar_inv2_offDiag_idemp (hstar : star e = e) (hn : 2 ≤ n)
    {i j : Fin 2} {a : A} (ha : a ∈ altPeirceAddSubgroup e i j) :
    xiJordanStar n 1 a ((((2 : ℂ) ^ (n - 2))⁻¹) • altIdemp e j) = a + star a := by
  have hsa := star_mem_altPeirceAddSubgroup hstar ha
  rw [xiJordanStar_one_eq_pow_smul n hn, jordanStarProd_smul_complex, smul_pow2_inv_cancel (n - 2),
    jordanStarProd_apply, mul_altIdemp_of_mem ha, altIdemp_mul_of_mem hsa]

private lemma xiJordanStar_inv2_left_offDiag_idemp (hstar : star e = e) (hn : 2 ≤ n)
    {i j : Fin 2} {a : A} (ha : a ∈ altPeirceAddSubgroup e i j) :
    xiJordanStar n 1 ((((2 : ℂ) ^ (n - 2))⁻¹) • a) (altIdemp e j) = a + star a := by
  have hsa := star_mem_altPeirceAddSubgroup hstar ha
  rw [xiJordanStar_one_eq_pow_smul n hn, smul_jordanStarProd_complex, star_pow2_inv,
    mul_altIdemp_of_mem ha, altIdemp_mul_of_mem hsa, ← smul_add, smul_pow2_inv_cancel (n - 2)]

private lemma xiJordanStar_inv2_offDiag_right (hn : 2 ≤ n) (a b : A) :
    xiJordanStar n 1 a ((((2 : ℂ) ^ (n - 2))⁻¹) • b) = a * b + b * star a := by
  rw [xiJordanStar_one_eq_pow_smul n hn, jordanStarProd_smul_complex, smul_pow2_inv_cancel (n - 2),
    jordanStarProd_apply]

private lemma xiJordanStar_inv2_left_offDiag (hn : 2 ≤ n) (a b : A) :
    xiJordanStar n 1 ((((2 : ℂ) ^ (n - 2))⁻¹) • a) b = a * b + b * star a := by
  rw [xiJordanStar_one_eq_pow_smul n hn, smul_jordanStarProd_complex, star_pow2_inv, ← smul_add,
    smul_pow2_inv_cancel (n - 2)]

end PeirceEvaluations

section AdditivityClaims

variable {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
  {e : A} (he : IsIdempotentElem e) (hstar : star e = e) (hann : HasIdempAnnihilatorProp A e)
  {n : ℕ} (hn : 2 ≤ n) {Φ : A → A} (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ)

/-! ### 3. Claims 1 through 8 (`arXiv:2105.00955`, Section 2) -/

omit [IsAlternative A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
  [StarModule ℂ A] hn in
include hΦ in
/-- **Claim 1** (`main.tex`): $\Phi(0) = 0$. -/
theorem claim1_map_zero : Φ 0 = 0 := by
  have h := hΦ.2 0 0
  rw [xiJordanStar_zero_left, xiJordanStar_zero_right, unitPrefixLeibnizSum_zero_left,
    xiJordanStar_zero_left, add_zero, add_zero] at h
  exact h

include he hstar hn hΦ in
/-- **Claim 2** (`main.tex`):
$\Phi(a_{01} + b_{10}) = \Phi(a_{01}) + \Phi(b_{10})$ for $a_{01} \in A_{01}$ and
$b_{10} \in A_{10}$. -/
theorem claim2_add_offDiag :
    ∀ a01 b10,
      a01 ∈ altPeirceAddSubgroup e 0 1 →
      b10 ∈ altPeirceAddSubgroup e 1 0 →
      Φ (a01 + b10) = Φ a01 + Φ b10 := by
  intro a01 b10 ha01 hb10
  set t := Φ (a01 + b10) - Φ a01 - Φ b10
  have h0 := claim1_map_zero hΦ
  have hsub : xiJordanStar n 1 (altIdemp e 0 - altIdemp e 1) t = 0 := by
    rw [xiJordanStar_add_defect_right hΦ, xiJordanStar_add_right,
      xiJordanStar_altIdemp_sub_of_mem_offDiag hstar hn (by decide : (0 : Fin 2) ≠ 1) ha01,
      xiJordanStar_altIdemp_sub_of_mem_offDiag hstar hn (by decide : (1 : Fin 2) ≠ 0) hb10,
      zero_add, h0, sub_zero, sub_self]
  obtain ⟨ht00, ht11⟩ := components_of_xiJordanStar_altIdemp_sub_left he hstar hn hsub
  have hr0 : xiJordanStar n 1 t (altIdemp e 0) = 0 := by
    rw [xiJordanStar_add_defect_left hΦ, xiJordanStar_add_left,
      xiJordanStar_altIdemp_right_of_mem_offDiag hstar hn (by decide : (0 : Fin 2) ≠ 1) ha01,
      zero_add, h0]
    abel
  have ht10 : altPeirceProj e 1 0 t = 0 := by
    simpa using component_offDiag_of_xiJordanStar_altIdemp_right he hstar hn 0 hr0
  have hr1 : xiJordanStar n 1 t (altIdemp e 1) = 0 := by
    rw [xiJordanStar_add_defect_left hΦ, xiJordanStar_add_left,
      xiJordanStar_altIdemp_right_of_mem_offDiag hstar hn (by decide : (1 : Fin 2) ≠ 0) hb10,
      add_zero, h0]
    abel
  have ht01 : altPeirceProj e 0 1 t = 0 := by
    simpa using component_offDiag_of_xiJordanStar_altIdemp_right he hstar hn 1 hr1
  have ht0 : t = 0 := by rw [eq_sum_altPeirceProj e t, ht00, ht01, ht10, ht11]; abel
  calc
    Φ (a01 + b10) = t + Φ a01 + Φ b10 := by dsimp [t]; abel
    _ = Φ a01 + Φ b10 := by rw [ht0]; abel

include he hstar hn hΦ in
/-- **Claim 3** (`main.tex`): $\Phi$ splits three-term Peirce sums
$a_{00} + b_{01} + c_{10}$ and $b_{01} + c_{10} + d_{11}$. -/
theorem claim3_add_three :
    (∀ a00 b01 c10,
      a00 ∈ altPeirceAddSubgroup e 0 0 →
      b01 ∈ altPeirceAddSubgroup e 0 1 →
      c10 ∈ altPeirceAddSubgroup e 1 0 →
      Φ (a00 + b01 + c10) = Φ a00 + Φ b01 + Φ c10) ∧
    (∀ b01 c10 d11,
      b01 ∈ altPeirceAddSubgroup e 0 1 →
      c10 ∈ altPeirceAddSubgroup e 1 0 →
      d11 ∈ altPeirceAddSubgroup e 1 1 →
      Φ (b01 + c10 + d11) = Φ b01 + Φ c10 + Φ d11) := by
  have h0 := claim1_map_zero hΦ
  have hc2 := claim2_add_offDiag he hstar hn hΦ
  refine ⟨fun a00 b01 c10 ha00 hb01 hc10 ↦ ?_, fun b01 c10 d11 hb01 hc10 hd11 ↦ ?_⟩
  · set t := Φ (a00 + b01 + c10) - Φ a00 - Φ b01 - Φ c10
    have he1 : xiJordanStar n 1 (altIdemp e 1) t = 0 := by
      rw [xiJordanStar_add3_defect_right hΦ, xiJordanStar_add_right, xiJordanStar_add_right,
        xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (1 : Fin 2) ≠ 0) ha00, zero_add,
        hc2 _ _ (xiJordanStar_altIdemp_mem_self hstar hn 1 0 1 hb01)
          (xiJordanStar_altIdemp_mem_self hstar hn 1 1 0 hc10), h0, sub_zero]
      abel
    obtain ⟨ht01, ht10, ht11⟩ := components_of_xiJordanStar_altIdemp_one_left he hstar hn he1
    have hsub : xiJordanStar n 1 (altIdemp e 0 - altIdemp e 1) t = 0 := by
      rw [xiJordanStar_add3_defect_right hΦ, xiJordanStar_add_right, xiJordanStar_add_right,
        xiJordanStar_altIdemp_sub_of_mem_offDiag hstar hn (by decide : (0 : Fin 2) ≠ 1) hb01,
        xiJordanStar_altIdemp_sub_of_mem_offDiag hstar hn (by decide : (1 : Fin 2) ≠ 0) hc10,
        add_zero, add_zero, h0, sub_zero, sub_zero, sub_self]
    obtain ⟨ht00, _⟩ := components_of_xiJordanStar_altIdemp_sub_left he hstar hn hsub
    have ht0 : t = 0 := by rw [eq_sum_altPeirceProj e t, ht00, ht01, ht10, ht11]; abel
    calc
      Φ (a00 + b01 + c10) = t + Φ a00 + Φ b01 + Φ c10 := by dsimp [t]; abel
      _ = Φ a00 + Φ b01 + Φ c10 := by rw [ht0]; abel
  · set t := Φ (b01 + c10 + d11) - Φ b01 - Φ c10 - Φ d11
    have he0 : xiJordanStar n 1 (altIdemp e 0) t = 0 := by
      rw [xiJordanStar_add3_defect_right hΦ, xiJordanStar_add_right, xiJordanStar_add_right,
        xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (0 : Fin 2) ≠ 1) hd11, add_zero,
        hc2 _ _ (xiJordanStar_altIdemp_mem_self hstar hn 0 0 1 hb01)
          (xiJordanStar_altIdemp_mem_self hstar hn 0 1 0 hc10), h0, sub_zero]
      abel
    obtain ⟨ht00, ht01, ht10⟩ := components_of_xiJordanStar_altIdemp_zero_left he hstar hn he0
    have hsub : xiJordanStar n 1 (altIdemp e 0 - altIdemp e 1) t = 0 := by
      rw [xiJordanStar_add3_defect_right hΦ, xiJordanStar_add_right, xiJordanStar_add_right,
        xiJordanStar_altIdemp_sub_of_mem_offDiag hstar hn (by decide : (0 : Fin 2) ≠ 1) hb01,
        xiJordanStar_altIdemp_sub_of_mem_offDiag hstar hn (by decide : (1 : Fin 2) ≠ 0) hc10,
        zero_add, zero_add, h0, sub_zero, sub_zero, sub_self]
    obtain ⟨_, ht11⟩ := components_of_xiJordanStar_altIdemp_sub_left he hstar hn hsub
    have ht0 : t = 0 := by rw [eq_sum_altPeirceProj e t, ht00, ht01, ht10, ht11]; abel
    calc
      Φ (b01 + c10 + d11) = t + Φ b01 + Φ c10 + Φ d11 := by dsimp [t]; abel
      _ = Φ b01 + Φ c10 + Φ d11 := by rw [ht0]; abel

include he hstar hn hΦ in
/-- **Claim 4** (`main.tex`): $\Phi$ splits four-term Peirce sums
$a_{00} + b_{01} + c_{10} + d_{11}$. -/
theorem claim4_add_four :
    ∀ a00 b01 c10 d11,
      a00 ∈ altPeirceAddSubgroup e 0 0 →
      b01 ∈ altPeirceAddSubgroup e 0 1 →
      c10 ∈ altPeirceAddSubgroup e 1 0 →
      d11 ∈ altPeirceAddSubgroup e 1 1 →
      Φ (a00 + b01 + c10 + d11) = Φ a00 + Φ b01 + Φ c10 + Φ d11 := by
  intro a00 b01 c10 d11 ha00 hb01 hc10 hd11
  set t := Φ (a00 + b01 + c10 + d11) - Φ a00 - Φ b01 - Φ c10 - Φ d11
  have h0 := claim1_map_zero hΦ
  obtain ⟨hc3_left, hc3_right⟩ := claim3_add_three he hstar hn hΦ
  have he1 : xiJordanStar n 1 (altIdemp e 1) t = 0 := by
    rw [xiJordanStar_add4_defect_right hΦ, xiJordanStar_add_right, xiJordanStar_add_right,
      xiJordanStar_add_right,
      xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (1 : Fin 2) ≠ 0) ha00, zero_add,
      hc3_right _ _ _ (xiJordanStar_altIdemp_mem_self hstar hn 1 0 1 hb01)
        (xiJordanStar_altIdemp_mem_self hstar hn 1 1 0 hc10)
        (xiJordanStar_altIdemp_mem_self hstar hn 1 1 1 hd11), h0, sub_zero]
    abel
  obtain ⟨ht01, ht10, ht11⟩ := components_of_xiJordanStar_altIdemp_one_left he hstar hn he1
  have he0 : xiJordanStar n 1 (altIdemp e 0) t = 0 := by
    rw [xiJordanStar_add4_defect_right hΦ, xiJordanStar_add_right, xiJordanStar_add_right,
      xiJordanStar_add_right,
      xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (0 : Fin 2) ≠ 1) hd11, add_zero,
      hc3_left _ _ _ (xiJordanStar_altIdemp_mem_self hstar hn 0 0 0 ha00)
        (xiJordanStar_altIdemp_mem_self hstar hn 0 0 1 hb01)
        (xiJordanStar_altIdemp_mem_self hstar hn 0 1 0 hc10), h0, sub_zero]
    abel
  obtain ⟨ht00, _, _⟩ := components_of_xiJordanStar_altIdemp_zero_left he hstar hn he0
  have ht0 : t = 0 := by rw [eq_sum_altPeirceProj e t, ht00, ht01, ht10, ht11]; abel
  calc
    Φ (a00 + b01 + c10 + d11) = t + Φ a00 + Φ b01 + Φ c10 + Φ d11 := by dsimp [t]; abel
    _ = Φ a00 + Φ b01 + Φ c10 + Φ d11 := by rw [ht0]; abel

omit [IsAlternative A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
  [StarModule ℂ A] he hstar hn in
include hΦ in
private lemma phi_xiJordanStar_add_right_of_split (x y₁ y₂ : A)
    (hy : Φ (y₁ + y₂) = Φ y₁ + Φ y₂) :
    Φ (xiJordanStar n 1 x (y₁ + y₂)) =
      Φ (xiJordanStar n 1 x y₁) + Φ (xiJordanStar n 1 x y₂) := by
  have hdef := xiJordanStar_add_defect_right hΦ x y₁ y₂
  have h0 : Φ (y₁ + y₂) - Φ y₁ - Φ y₂ = 0 := by rw [hy]; abel
  rw [h0, xiJordanStar_zero_right] at hdef
  calc
    Φ (xiJordanStar n 1 x (y₁ + y₂))
      = (Φ (xiJordanStar n 1 x (y₁ + y₂)) - Φ (xiJordanStar n 1 x y₁) -
          Φ (xiJordanStar n 1 x y₂)) + Φ (xiJordanStar n 1 x y₁) +
          Φ (xiJordanStar n 1 x y₂) := by abel
    _ = Φ (xiJordanStar n 1 x y₁) + Φ (xiJordanStar n 1 x y₂) := by rw [← hdef, zero_add]

include he hstar hn hΦ in
/-- **Claim 5** (`main.tex`): $\Phi(a_{01} b_{01} + a_{01}^*) =
\Phi(a_{01} b_{01}) + \Phi(a_{01}^*)$ and $\Phi(c_{10} d_{10} + c_{10}^*) =
\Phi(c_{10} d_{10}) + \Phi(c_{10}^*)$. -/
theorem claim5_add_mul_star :
    (∀ a01 b01,
      a01 ∈ altPeirceAddSubgroup e 0 1 →
      b01 ∈ altPeirceAddSubgroup e 0 1 →
      Φ (a01 * b01 + star a01) = Φ (a01 * b01) + Φ (star a01)) ∧
    (∀ c10 d10,
      c10 ∈ altPeirceAddSubgroup e 1 0 →
      d10 ∈ altPeirceAddSubgroup e 1 0 →
      Φ (c10 * d10 + star c10) = Φ (c10 * d10) + Φ (star c10)) := by
  have h0 := claim1_map_zero hΦ
  have hc2 := claim2_add_offDiag he hstar hn hΦ
  have hc4 := claim4_add_four he hstar hn hΦ
  set inv2 : ℂ := ((2 : ℂ) ^ (n - 2))⁻¹
  refine ⟨fun a01 b01 ha01 hb01 ↦ ?_, fun c10 d10 hc10 hd10 ↦ ?_⟩
  · have hadd_arg : Φ (inv2 • altIdemp e 1 + inv2 • b01) =
        Φ (inv2 • altIdemp e 1) + Φ (inv2 • b01) := by
      have h1 := hc4 0 (inv2 • b01) 0 (inv2 • altIdemp e 1) (zero_mem _)
        (smul_mem_altPeirceAddSubgroup _ hb01) (zero_mem _)
        (smul_mem_altPeirceAddSubgroup _ (altIdemp_mem_diag he 1))
      simp only [zero_add, add_zero, h0] at h1
      rw [add_comm (inv2 • altIdemp e 1), h1, add_comm]
    have hphi := phi_xiJordanStar_add_right_of_split hΦ a01 _ _ hadd_arg
    rw [xiJordanStar_add_right, xiJordanStar_inv2_offDiag_idemp hstar hn ha01,
      xiJordanStar_inv2_offDiag_right hn a01 b01] at hphi
    have hsa := star_mem_altPeirceAddSubgroup hstar ha01
    have hlhs := hc4 (b01 * star a01) a01 (a01 * b01 + star a01) 0
      (mul_mem_altPeirceAddSubgroup_of_eq hb01 hsa) ha01
      (add_mem (mul_mem_altPeirceAddSubgroup_self ha01 hb01) hsa) (zero_mem _)
    have hrhs1 := hc2 a01 (star a01) ha01 hsa
    have hrhs2 := hc4 (b01 * star a01) 0 (a01 * b01) 0
      (mul_mem_altPeirceAddSubgroup_of_eq hb01 hsa) (zero_mem _)
      (mul_mem_altPeirceAddSubgroup_self ha01 hb01) (zero_mem _)
    simp only [add_zero, h0] at hlhs hrhs2
    have hrearr : a01 + star a01 + (a01 * b01 + b01 * star a01) =
        b01 * star a01 + a01 + (a01 * b01 + star a01) := by abel
    rw [hrearr, hlhs, hrhs1, add_comm (a01 * b01) (b01 * star a01), hrhs2] at hphi
    exact add_left_cancel (by
      calc
        Φ (b01 * star a01) + Φ a01 + Φ (a01 * b01 + star a01)
          = Φ a01 + Φ (star a01) + (Φ (b01 * star a01) + Φ (a01 * b01)) := hphi
        _ = Φ (b01 * star a01) + Φ a01 + (Φ (a01 * b01) + Φ (star a01)) := by abel)
  · have hadd_arg : Φ (inv2 • altIdemp e 0 + inv2 • d10) =
        Φ (inv2 • altIdemp e 0) + Φ (inv2 • d10) := by
      have h1 := hc4 (inv2 • altIdemp e 0) 0 (inv2 • d10) 0
        (smul_mem_altPeirceAddSubgroup _ (altIdemp_mem_diag he 0)) (zero_mem _)
        (smul_mem_altPeirceAddSubgroup _ hd10) (zero_mem _)
      simp only [add_zero, h0] at h1; exact h1
    have hphi := phi_xiJordanStar_add_right_of_split hΦ c10 _ _ hadd_arg
    rw [xiJordanStar_add_right, xiJordanStar_inv2_offDiag_idemp hstar hn hc10,
      xiJordanStar_inv2_offDiag_right hn c10 d10] at hphi
    have hsc := star_mem_altPeirceAddSubgroup hstar hc10
    have hlhs := hc4 0 (c10 * d10 + star c10) c10 (d10 * star c10) (zero_mem _)
      (add_mem (mul_mem_altPeirceAddSubgroup_self hc10 hd10) hsc) hc10
      (mul_mem_altPeirceAddSubgroup_of_eq hd10 hsc)
    have hrhs1 := hc2 (star c10) c10 hsc hc10
    have hrhs2 := hc4 0 (c10 * d10) 0 (d10 * star c10) (zero_mem _)
      (mul_mem_altPeirceAddSubgroup_self hc10 hd10) (zero_mem _)
      (mul_mem_altPeirceAddSubgroup_of_eq hd10 hsc)
    simp only [zero_add, add_zero, h0] at hlhs hrhs2
    have hrearr : c10 + star c10 + (c10 * d10 + d10 * star c10) =
        c10 * d10 + star c10 + c10 + d10 * star c10 := by abel
    rw [hrearr, hlhs, add_comm c10 (star c10), hrhs1, hrhs2] at hphi
    exact add_right_cancel (by
      calc
        Φ (c10 * d10 + star c10) + (Φ c10 + Φ (d10 * star c10))
          = Φ (c10 * d10 + star c10) + Φ c10 + Φ (d10 * star c10) := by abel
        _ = Φ (star c10) + Φ c10 + (Φ (c10 * d10) + Φ (d10 * star c10)) := hphi
        _ = (Φ (c10 * d10) + Φ (star c10)) + (Φ c10 + Φ (d10 * star c10)) := by abel)

include he hstar hn hΦ in
/-- **Claim 6** (`main.tex`):
$\Phi(a_{ij} + b_{ij}) = \Phi(a_{ij}) + \Phi(b_{ij})$ for all $a_{ij}, b_{ij} \in A_{ij}$ with
$i \ne j$. -/
theorem claim6_add_same_offDiag :
    ∀ i j : Fin 2, i ≠ j →
      ∀ a b,
        a ∈ altPeirceAddSubgroup e i j →
        b ∈ altPeirceAddSubgroup e i j →
        Φ (a + b) = Φ a + Φ b := by
  intro i j hij a b ha hb
  have h0 := claim1_map_zero hΦ
  have hc2 := claim2_add_offDiag he hstar hn hΦ
  have hc4 := claim4_add_four he hstar hn hΦ
  obtain ⟨hc5_01, hc5_10⟩ := claim5_add_mul_star he hstar hn hΦ
  set inv2 : ℂ := ((2 : ℂ) ^ (n - 2))⁻¹
  have p00 : ∀ k l : Fin 2, k ≠ l →
      xiJordanStar n 1 (inv2 • altIdemp e k) (altIdemp e l) = 0 := by
    intro k l hkl
    rw [xiJordanStar_one_eq_pow_smul n hn, smul_jordanStarProd_complex, star_pow2_inv,
      star_altIdemp hstar k, altIdemp_mul_of_ne he hkl, altIdemp_mul_of_ne he hkl.symm,
      smul_zero, add_zero, smul_zero]
  have p01 : ∀ k l : Fin 2, k ≠ l → ∀ x : A, x ∈ altPeirceAddSubgroup e k l →
      xiJordanStar n 1 (inv2 • altIdemp e k) x = x := by
    intro k l hkl x hx
    rw [xiJordanStar_one_eq_pow_smul n hn, smul_jordanStarProd_complex, star_pow2_inv,
      star_altIdemp hstar k, altIdemp_mul_of_mem hx, mul_altIdemp_eq_zero_of_ne hkl hx,
      smul_zero, add_zero, smul_pow2_inv_cancel (n - 2)]
  fin_cases i <;> fin_cases j <;> dsimp only at hij
  · exact absurd rfl hij
  · change a ∈ altPeirceAddSubgroup e 0 1 at ha; change b ∈ altPeirceAddSubgroup e 0 1 at hb
    have hx_add : Φ (inv2 • altIdemp e 0 + inv2 • a) =
        Φ (inv2 • altIdemp e 0) + Φ (inv2 • a) := by
      have h1 := hc4 (inv2 • altIdemp e 0) (inv2 • a) 0 0
        (smul_mem_altPeirceAddSubgroup _ (altIdemp_mem_diag he 0))
        (smul_mem_altPeirceAddSubgroup _ ha) (zero_mem _) (zero_mem _)
      simp only [add_zero, h0] at h1; exact h1
    have hy_add : Φ (altIdemp e 1 + b) = Φ (altIdemp e 1) + Φ b := by
      have h1 := hc4 0 b 0 (altIdemp e 1) (zero_mem _) hb (zero_mem _) (altIdemp_mem_diag he 1)
      simp only [zero_add, add_zero, h0] at h1; rw [add_comm (altIdemp e 1), h1, add_comm]
    have hfour := phi_xiJordanStar_add_four hΦ hx_add hy_add
    rw [xiJordanStar_add_left, xiJordanStar_add_right, xiJordanStar_add_right,
      p00 0 1 (by decide), p01 0 1 (by decide) b hb,
      xiJordanStar_inv2_left_offDiag_idemp hstar hn ha,
      xiJordanStar_inv2_left_offDiag hn a b, h0] at hfour
    have hsa := star_mem_altPeirceAddSubgroup hstar ha
    have hlhs := hc4 (b * star a) (a + b) (a * b + star a) 0
      (mul_mem_altPeirceAddSubgroup_of_eq hb hsa) (add_mem ha hb)
      (add_mem (mul_mem_altPeirceAddSubgroup_self ha hb) hsa) (zero_mem _)
    have hrhs1 := hc2 a (star a) ha hsa
    have hrhs2 := hc4 (b * star a) 0 (a * b) 0 (mul_mem_altPeirceAddSubgroup_of_eq hb hsa)
      (zero_mem _) (mul_mem_altPeirceAddSubgroup_self ha hb) (zero_mem _)
    simp only [add_zero, h0] at hlhs hrhs2
    have hrearr : 0 + b + (a + star a + (a * b + b * star a)) =
        b * star a + (a + b) + (a * b + star a) := by abel
    rw [hrearr, hlhs, hc5_01 a b ha hb, hrhs1, add_comm (a * b) (b * star a), hrhs2] at hfour
    exact add_right_cancel (by
      calc Φ (a + b) + (Φ (b * star a) + Φ (a * b) + Φ (star a))
          = Φ (b * star a) + Φ (a + b) + (Φ (a * b) + Φ (star a)) := by abel
        _ = 0 + Φ b + (Φ a + Φ (star a)) + (Φ (b * star a) + Φ (a * b)) := hfour
        _ = (Φ a + Φ b) + (Φ (b * star a) + Φ (a * b) + Φ (star a)) := by abel)
  · change a ∈ altPeirceAddSubgroup e 1 0 at ha; change b ∈ altPeirceAddSubgroup e 1 0 at hb
    have hx_add : Φ (inv2 • altIdemp e 1 + inv2 • a) =
        Φ (inv2 • altIdemp e 1) + Φ (inv2 • a) := by
      have h1 := hc4 0 0 (inv2 • a) (inv2 • altIdemp e 1) (zero_mem _) (zero_mem _)
        (smul_mem_altPeirceAddSubgroup _ ha)
        (smul_mem_altPeirceAddSubgroup _ (altIdemp_mem_diag he 1))
      simp only [zero_add, h0] at h1; rw [add_comm (inv2 • altIdemp e 1), h1, add_comm]
    have hy_add : Φ (altIdemp e 0 + b) = Φ (altIdemp e 0) + Φ b := by
      have h1 := hc4 (altIdemp e 0) 0 b 0 (altIdemp_mem_diag he 0) (zero_mem _) hb (zero_mem _)
      simp only [add_zero, h0] at h1; exact h1
    have hfour := phi_xiJordanStar_add_four hΦ hx_add hy_add
    rw [xiJordanStar_add_left, xiJordanStar_add_right, xiJordanStar_add_right,
      p00 1 0 (by decide), p01 1 0 (by decide) b hb,
      xiJordanStar_inv2_left_offDiag_idemp hstar hn ha,
      xiJordanStar_inv2_left_offDiag hn a b, h0] at hfour
    have hsa := star_mem_altPeirceAddSubgroup hstar ha
    have hlhs := hc4 0 (a * b + star a) (a + b) (b * star a) (zero_mem _)
      (add_mem (mul_mem_altPeirceAddSubgroup_self ha hb) hsa) (add_mem ha hb)
      (mul_mem_altPeirceAddSubgroup_of_eq hb hsa)
    have hrhs1 := hc2 (star a) a hsa ha
    have hrhs2 := hc4 0 (a * b) 0 (b * star a) (zero_mem _)
      (mul_mem_altPeirceAddSubgroup_self ha hb) (zero_mem _)
      (mul_mem_altPeirceAddSubgroup_of_eq hb hsa)
    simp only [zero_add, add_zero, h0] at hlhs hrhs2
    have hrearr : 0 + b + (a + star a + (a * b + b * star a)) =
        a * b + star a + (a + b) + b * star a := by abel
    rw [hrearr, hlhs, hc5_10 a b ha hb, add_comm a (star a), hrhs1, hrhs2] at hfour
    exact add_right_cancel (by
      calc Φ (a + b) + (Φ (b * star a) + Φ (a * b) + Φ (star a))
          = (Φ (a * b) + Φ (star a)) + Φ (a + b) + Φ (b * star a) := by abel
        _ = 0 + Φ b + (Φ (star a) + Φ a) + (Φ (a * b) + Φ (b * star a)) := hfour
        _ = (Φ a + Φ b) + (Φ (b * star a) + Φ (a * b) + Φ (star a)) := by abel)
  · exact absurd rfl hij

include he hstar hann hn hΦ in
/-- **Claim 7** (`main.tex`):
$\Phi(a_{ii} + b_{ii}) = \Phi(a_{ii}) + \Phi(b_{ii})$ for all $a_{ii}, b_{ii} \in A_{ii}$. -/
theorem claim7_add_same_diag :
    ∀ i : Fin 2,
      ∀ a b,
        a ∈ altPeirceAddSubgroup e i i →
        b ∈ altPeirceAddSubgroup e i i →
        Φ (a + b) = Φ a + Φ b := by
  intro i a b ha hb
  have h0 := claim1_map_zero hΦ
  have hc6 := claim6_add_same_offDiag he hstar hn hΦ
  have h_elim : ∀ k j : Fin 2, j ≠ k → ∀ x ∈ altPeirceAddSubgroup e k k,
      ∀ c ∈ altPeirceAddSubgroup e k j, xiJordanStar n 1 x c = ((2 : ℂ) ^ (n - 2)) • (x * c) := by
    intro k j hjk x hx c hc
    have hij : (k, j) ≠ (k, k) := fun h ↦ hjk (Prod.ext_iff.mp h).2
    rw [xiJordanStar_one_eq_pow_smul n hn, jordanStarProd_apply,
      altPeirce_mul_eq_zero_of_ne he hjk hij hc (star_mem_altPeirceAddSubgroup hstar hx), add_zero]
  fin_cases i
  · change a ∈ altPeirceAddSubgroup e 0 0 at ha; change b ∈ altPeirceAddSubgroup e 0 0 at hb
    set t := Φ (a + b) - Φ a - Φ b
    have he1 : xiJordanStar n 1 (altIdemp e 1) t = 0 := by
      rw [xiJordanStar_add_defect_right hΦ, xiJordanStar_add_right,
        xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (1 : Fin 2) ≠ 0) ha,
        xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (1 : Fin 2) ≠ 0) hb,
        add_zero, h0, sub_zero, sub_self]
    obtain ⟨ht01, ht10, ht11⟩ := components_of_xiJordanStar_altIdemp_one_left he hstar hn he1
    have ht00_mem : t ∈ altPeirceAddSubgroup e 0 0 := by
      have ht_eq : t = altPeirceProj e 0 0 t := by
        calc t = altPeirceProj e 0 0 t + altPeirceProj e 0 1 t +
              altPeirceProj e 1 0 t + altPeirceProj e 1 1 t := eq_sum_altPeirceProj e t
          _ = altPeirceProj e 0 0 t := by rw [ht01, ht10, ht11]; abel
      rw [ht_eq]; exact altPeirceProj_mem_altPeirceAddSubgroup he 0 0 t
    have hmul : ∀ c01 : A, c01 ∈ altPeirceAddSubgroup e 0 1 → t * c01 = 0 := by
      intro c01 hc01
      have hleft := h_elim 0 1 (by decide)
      have hac : xiJordanStar n 1 a c01 ∈ altPeirceAddSubgroup e 0 1 := by
        rw [hleft a ha c01 hc01]
        exact smul_mem_altPeirceAddSubgroup _ (mul_mem_altPeirceAddSubgroup_of_eq ha hc01)
      have hbc : xiJordanStar n 1 b c01 ∈ altPeirceAddSubgroup e 0 1 := by
        rw [hleft b hb c01 hc01]
        exact smul_mem_altPeirceAddSubgroup _ (mul_mem_altPeirceAddSubgroup_of_eq hb hc01)
      have htc : xiJordanStar n 1 t c01 = 0 := by
        rw [xiJordanStar_add_defect_left hΦ, xiJordanStar_add_left,
          hc6 0 1 (by decide) _ _ hac hbc]
        abel
      rw [hleft t ht00_mem c01 hc01] at htc
      simpa [pow2_inv_cancel_smul (n - 2)] using
        congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) htc
    have ht0 : t = 0 := eq_zero_of_mul_altPeirce_zero_one he hann ht00_mem hmul
    calc Φ (a + b) = t + Φ a + Φ b := by dsimp [t]; abel
      _ = Φ a + Φ b := by rw [ht0]; abel
  · change a ∈ altPeirceAddSubgroup e 1 1 at ha; change b ∈ altPeirceAddSubgroup e 1 1 at hb
    set t := Φ (a + b) - Φ a - Φ b
    have he0 : xiJordanStar n 1 (altIdemp e 0) t = 0 := by
      rw [xiJordanStar_add_defect_right hΦ, xiJordanStar_add_right,
        xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (0 : Fin 2) ≠ 1) ha,
        xiJordanStar_altIdemp_opp_diag hstar hn (by decide : (0 : Fin 2) ≠ 1) hb,
        add_zero, h0, sub_zero, sub_self]
    obtain ⟨ht00, ht01, ht10⟩ := components_of_xiJordanStar_altIdemp_zero_left he hstar hn he0
    have ht11_mem : t ∈ altPeirceAddSubgroup e 1 1 := by
      have ht_eq : t = altPeirceProj e 1 1 t := by
        calc t = altPeirceProj e 0 0 t + altPeirceProj e 0 1 t +
              altPeirceProj e 1 0 t + altPeirceProj e 1 1 t := eq_sum_altPeirceProj e t
          _ = altPeirceProj e 1 1 t := by rw [ht00, ht01, ht10]; abel
      rw [ht_eq]; exact altPeirceProj_mem_altPeirceAddSubgroup he 1 1 t
    have hmul : ∀ c10 : A, c10 ∈ altPeirceAddSubgroup e 1 0 → t * c10 = 0 := by
      intro c10 hc10
      have hleft := h_elim 1 0 (by decide)
      have hac : xiJordanStar n 1 a c10 ∈ altPeirceAddSubgroup e 1 0 := by
        rw [hleft a ha c10 hc10]
        exact smul_mem_altPeirceAddSubgroup _ (mul_mem_altPeirceAddSubgroup_of_eq ha hc10)
      have hbc : xiJordanStar n 1 b c10 ∈ altPeirceAddSubgroup e 1 0 := by
        rw [hleft b hb c10 hc10]
        exact smul_mem_altPeirceAddSubgroup _ (mul_mem_altPeirceAddSubgroup_of_eq hb hc10)
      have htc : xiJordanStar n 1 t c10 = 0 := by
        rw [xiJordanStar_add_defect_left hΦ, xiJordanStar_add_left,
          hc6 1 0 (by decide) _ _ hac hbc]
        abel
      rw [hleft t ht11_mem c10 hc10] at htc
      simpa [pow2_inv_cancel_smul (n - 2)] using
        congrArg (fun w : A ↦ (((2 : ℂ) ^ (n - 2))⁻¹) • w) htc
    have ht0 : t = 0 := eq_zero_of_mul_altPeirce_one_zero he hann ht11_mem hmul
    calc Φ (a + b) = t + Φ a + Φ b := by dsimp [t]; abel
      _ = Φ a + Φ b := by rw [ht0]; abel

include he hstar hann hn hΦ in
/-- **Claim 8** (`main.tex`): $\Phi$ is additive on $A$. -/
theorem claim8_additive : ∀ a b : A, Φ (a + b) = Φ a + Φ b := by
  intro a b
  have hc4 := claim4_add_four he hstar hn hΦ
  have hc6_01 := claim6_add_same_offDiag he hstar hn hΦ 0 1 (by decide)
  have hc6_10 := claim6_add_same_offDiag he hstar hn hΦ 1 0 (by decide)
  have hc7_00 := claim7_add_same_diag he hstar hann hn hΦ 0
  have hc7_11 := claim7_add_same_diag he hstar hann hn hΦ 1
  let p := fun i j x ↦ altPeirceProj e i j x
  have hp := fun i j x ↦ altPeirceProj_mem_altPeirceAddSubgroup he i j x
  have hsum : a + b = (p 0 0 a + p 0 0 b) + (p 0 1 a + p 0 1 b) +
      (p 1 0 a + p 1 0 b) + (p 1 1 a + p 1 1 b) := by
    conv_lhs => rw [eq_sum_altPeirceProj e a, eq_sum_altPeirceProj e b]
    abel
  have ha_eq : Φ a = Φ (p 0 0 a) + Φ (p 0 1 a) + Φ (p 1 0 a) + Φ (p 1 1 a) := by
    conv_lhs => rw [eq_sum_altPeirceProj e a]
    exact hc4 _ _ _ _ (hp 0 0 a) (hp 0 1 a) (hp 1 0 a) (hp 1 1 a)
  have hb_eq : Φ b = Φ (p 0 0 b) + Φ (p 0 1 b) + Φ (p 1 0 b) + Φ (p 1 1 b) := by
    conv_lhs => rw [eq_sum_altPeirceProj e b]
    exact hc4 _ _ _ _ (hp 0 0 b) (hp 0 1 b) (hp 1 0 b) (hp 1 1 b)
  rw [hsum, hc4 _ _ _ _ (add_mem (hp 0 0 a) (hp 0 0 b)) (add_mem (hp 0 1 a) (hp 0 1 b))
    (add_mem (hp 1 0 a) (hp 1 0 b)) (add_mem (hp 1 1 a) (hp 1 1 b)),
    hc7_00 _ _ (hp 0 0 a) (hp 0 0 b), hc6_01 _ _ (hp 0 1 a) (hp 0 1 b),
    hc6_10 _ _ (hp 1 0 a) (hp 1 0 b), hc7_11 _ _ (hp 1 1 a) (hp 1 1 b), ha_eq, hb_eq]
  abel

end AdditivityClaims

end

end Papers.arxiv_2105_00955
