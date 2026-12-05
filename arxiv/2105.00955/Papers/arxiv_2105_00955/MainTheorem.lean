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

public import Papers.arxiv_2105_00955.Additivity
public import Papers.arxiv_2105_00955.StarJordan

/-!
# Claims 14–17, Main Theorem, and Corollaries (`arXiv:2105.00955`)

This module formalizes Claims 14 through 17, the Main Theorem, Corollary 1,
and Corollary 2 of Section 2 of Andrade–Moraes–Ferreira–Ferreira (`arXiv:2105.00955`) over
standard Lean axioms.

Given a unital complex alternative $*$-algebra $A$ with a nontrivial symmetric idempotent $e$
satisfying $(\spadesuit)$ and $(\clubsuit)$ and a map $\Phi : A \to A$ satisfying the two-sided
unit specialization of the nonlinear $*$-Jordan $n$-derivation identity ($n \ge 2$), subtracting
Schafer's inner derivation $\Xi_{y, e_0}$ with
$y = e_0 \Phi(e_0) e_1 + e_1 \Phi(e_0) e_0$ produces `auxInnerSubDeriv e Φ`, an auxiliary
nonlinear $*$-Jordan derivation that vanishes on $e_0$ and $e_1$, preserves each Peirce summand
$A_{ij}$, and satisfies the Leibniz product rule on every Peirce product and hence on all of $A$.
-/

namespace Papers.arxiv_2105_00955

public section

open NonAssocRing

/-! ### 1. Auxiliary inner-derivation reduction (`main.tex`, line 702) -/

/-- The auxiliary map $\phi(a) = \Phi(a) - \Xi_{y, z}(a)$ (`main.tex`, line 702), where
$y = e_0 \Phi(e_0) e_1 + e_1 \Phi(e_0) e_0$ and $z = e_0$. -/
@[expose]
def auxInnerSubDeriv {A : Type*} [NonAssocRing A] (e : A) (Φ : A → A) (a : A) : A :=
  Φ a -
    altInnerDeriv
      (altIdemp e 0 * Φ (altIdemp e 0) * altIdemp e 1 +
        altIdemp e 1 * Φ (altIdemp e 0) * altIdemp e 0)
      (altIdemp e 0) a

/-- Definitional expansion of `auxInnerSubDeriv`. -/
theorem auxInnerSubDeriv_def {A : Type*} [NonAssocRing A] (e : A) (Φ : A → A) (a : A) :
    auxInnerSubDeriv e Φ a =
      Φ a -
        altInnerDeriv
          (altIdemp e 0 * Φ (altIdemp e 0) * altIdemp e 1 +
            altIdemp e 1 * Φ (altIdemp e 0) * altIdemp e 0)
          (altIdemp e 0) a := rfl

section GeneralHelpers

private lemma jordanStarProd_of_deriv_star {A : Type*} [NonUnitalNonAssocRing A] [StarRing A]
    {D : A → A} (hadd : ∀ a b : A, D (a + b) = D a + D b)
    (hmul : ∀ a b : A, D (a * b) = D a * b + a * D b)
    (hstarD : ∀ a : A, D (star a) = star (D a)) (a b : A) :
    D (jordanStarProd a b) = jordanStarProd (D a) b + jordanStarProd a (D b) := by
  simp only [jordanStarProd_apply, hadd, hmul, hstarD]
  abel

private lemma isNonlinearStarJordanDerivation_sub {A : Type*} [NonAssocRing A] [StarRing A]
    {Φ D : A → A}
    (hΦ : IsNonlinearStarJordanDerivation Φ) (hD : IsNonlinearStarJordanDerivation D) :
    IsNonlinearStarJordanDerivation (fun a ↦ Φ a - D a) := by
  intro a b
  dsimp only
  rw [hΦ a b, hD a b, sub_jordanStarProd, jordanStarProd_sub]
  abel

private lemma altIdemp_mul_of_mem {A : Type*} [NonAssocRing A] {e : A} {i j : Fin 2} {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) : altIdemp e i * x = x :=
  (mem_altPeirceAddSubgroup_iff.mp hx).1

private lemma mul_altIdemp_of_mem {A : Type*} [NonAssocRing A] {e : A} {i j : Fin 2} {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) : x * altIdemp e j = x :=
  (mem_altPeirceAddSubgroup_iff.mp hx).2

private lemma jordanStarProd_altIdemp_zero_decomp {A : Type*} [NonAssocRing A] [IsAlternative A]
    [StarRing A] {e : A} (he : IsIdempotentElem e) (hstar : star e = e) (x : A) :
    jordanStarProd (altIdemp e 0) x =
      2 * altPeirceProj e 0 0 x + altPeirceProj e 0 1 x + altPeirceProj e 1 0 x := by
  have h00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 x
  have h01 := altPeirceProj_mem_altPeirceAddSubgroup he 0 1 x
  have h10 := altPeirceProj_mem_altPeirceAddSubgroup he 1 0 x
  have h11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 x
  rw [jordanStarProd_apply, star_altIdemp hstar 0]
  conv_lhs => rw [eq_sum_altPeirceProj e x]
  simp only [mul_add, add_mul, altIdemp_mul_of_mem h00, mul_altIdemp_of_mem h00,
    altIdemp_mul_of_mem h01, mul_altIdemp_of_mem h10,
    altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h10,
    altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h11,
    mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h01,
    mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) h11, two_mul]
  abel

private lemma jordanStarProd_altIdemp_one_decomp {A : Type*} [NonAssocRing A] [IsAlternative A]
    [StarRing A] {e : A} (he : IsIdempotentElem e) (hstar : star e = e) (x : A) :
    jordanStarProd (altIdemp e 1) x =
      altPeirceProj e 0 1 x + altPeirceProj e 1 0 x + 2 * altPeirceProj e 1 1 x := by
  have h00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 x
  have h01 := altPeirceProj_mem_altPeirceAddSubgroup he 0 1 x
  have h10 := altPeirceProj_mem_altPeirceAddSubgroup he 1 0 x
  have h11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 x
  rw [jordanStarProd_apply, star_altIdemp hstar 1]
  conv_lhs => rw [eq_sum_altPeirceProj e x]
  simp only [mul_add, add_mul, altIdemp_mul_of_mem h10, mul_altIdemp_of_mem h01,
    altIdemp_mul_of_mem h11, mul_altIdemp_of_mem h11,
    altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h00,
    altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h01,
    mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h00,
    mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) h10, two_mul]
  abel

end GeneralHelpers

/-! ### 2. Claims 14 through 17 (`arXiv:2105.00955`, Section 2) -/

section MainTheoremClaims

variable {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
  {e : A} (he : IsIdempotentElem e) (hstar : star e = e) (hann : HasIdempAnnihilatorProp A e)
  {n : ℕ} {Φ : A → A} (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ)

include he hstar hann hΦ in
private lemma auxInnerSubDeriv_innerParam_eq :
    altIdemp e 0 * Φ (altIdemp e 0) * altIdemp e 1 +
      altIdemp e 1 * Φ (altIdemp e 0) * altIdemp e 0 = Φ (altIdemp e 0) := by
  have hAdd := claim8_additive he hstar hann hΦ.1 hΦ
  exact ((claim11_map_idemp_and_one he hstar hann hΦ hAdd).1 0).symm

include he hstar hann hΦ in
private lemma auxInnerSubDeriv_eq_sub_innerDeriv (a : A) :
    auxInnerSubDeriv e Φ a = Φ a - altInnerDeriv (Φ (altIdemp e 0)) (altIdemp e 0) a := by
  rw [auxInnerSubDeriv_def, auxInnerSubDeriv_innerParam_eq he hstar hann hΦ]

include he hstar hann hΦ in
/-- **Claim 14** (`main.tex`): the auxiliary map $\phi = \Phi - \Xi_{y, e_0}$
satisfies:
(1) $\phi$ is a nonlinear $*$-Jordan derivation;
(2) $\phi(e_0) = \phi(e_1) = 0$;
(3) $\phi$ is additive;
(4) $\phi(a^*) = \phi(a)^*$ for all $a \in A$;
(5) $\phi$ is an additive derivation if and only if $\Phi$ is an additive derivation. -/
theorem claim14_auxInnerSubDeriv :
    IsNonlinearStarJordanDerivation (auxInnerSubDeriv e Φ) ∧
      (∀ i : Fin 2, auxInnerSubDeriv e Φ (altIdemp e i) = 0) ∧
      (∀ a b : A,
        auxInnerSubDeriv e Φ (a + b) = auxInnerSubDeriv e Φ a + auxInnerSubDeriv e Φ b) ∧
      (∀ a : A, auxInnerSubDeriv e Φ (star a) = star (auxInnerSubDeriv e Φ a)) ∧
      (IsAdditiveDerivation (auxInnerSubDeriv e Φ) ↔ IsAdditiveDerivation Φ) := by
  have hAdd := claim8_additive he hstar hann hΦ.1 hΦ
  have hc10 := claim10_star_map_idemp he hstar hann hΦ hAdd 0
  have hc11 := claim11_map_idemp_and_one he hstar hann hΦ hAdd
  have hc12 := claim12_jordanStarProd he hstar hann hΦ hAdd
  have hc13 := claim13_map_star he hstar hann hΦ hAdd
  let y : A := Φ (altIdemp e 0)
  let D : A → A := altInnerDeriv y (altIdemp e 0)
  have hD_add : ∀ a b : A, D (a + b) = D a + D b := fun a b ↦ map_add _ a b
  have hD_mul : ∀ a b : A, D (a * b) = D a * b + a * D b := fun a b ↦ altInnerDeriv_mul _ _ a b
  have hD_star : ∀ a : A, D (star a) = star (D a) := fun a ↦
    (star_altInnerDeriv_of_isSelfAdjoint hc10 (star_altIdemp hstar 0) a).symm
  have hD_j : IsNonlinearStarJordanDerivation D :=
    fun a b ↦ jordanStarProd_of_deriv_star hD_add hD_mul hD_star a b
  have hphi_eq : auxInnerSubDeriv e Φ = fun a ↦ Φ a - D a :=
    funext (auxInnerSubDeriv_eq_sub_innerDeriv he hstar hann hΦ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hphi_eq]
    exact isNonlinearStarJordanDerivation_sub hc12 hD_j
  · have h_idemp0 : D (altIdemp e 0) = y := by
      let y01 : A := altPeirceProj e 0 1 y
      let y10 : A := altPeirceProj e 1 0 y
      have hy01 : y01 ∈ altPeirceAddSubgroup e 0 1 :=
        altPeirceProj_mem_altPeirceAddSubgroup he 0 1 y
      have hy10 : y10 ∈ altPeirceAddSubgroup e 1 0 :=
        altPeirceProj_mem_altPeirceAddSubgroup he 1 0 y
      have hy_eq : y = y01 + y10 := by
        dsimp only [y, y01, y10]
        rw [altPeirceProj_apply, altPeirceProj_apply]
        exact hc11.1 0
      have h01r : y01 * altIdemp e 0 = 0 :=
        mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hy01
      have h10r : y10 * altIdemp e 0 = y10 := mul_altIdemp_of_mem hy10
      have h01l : altIdemp e 0 * y01 = y01 := altIdemp_mul_of_mem hy01
      have h10l : altIdemp e 0 * y10 = 0 :=
        altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hy10
      have hy_comm : y * altIdemp e 0 - altIdemp e 0 * y = y10 - y01 := by
        conv_lhs => rw [hy_eq]
        rw [add_mul, mul_add, h01r, h10r, h01l, h10l, zero_add, add_zero]
      have hy_comm2 : (y10 - y01) * altIdemp e 0 - altIdemp e 0 * (y10 - y01) = y := by
        rw [sub_mul, mul_sub, h10r, h01r, h10l, h01l, sub_zero, zero_sub, sub_neg_eq_add,
          add_comm, ← hy_eq]
      dsimp only [D]
      rw [altInnerDeriv_eq_commutator_sub_three_associator, hy_comm, hy_comm2,
        associator_self_right, smul_zero, sub_zero]
    have hD_sum : D (altIdemp e 0) + D (altIdemp e 1) = 0 := by
      dsimp only [D]
      rw [← map_add, altIdemp_zero_add_one, altInnerDeriv_one]
    have hPhi_sum : y + Φ (altIdemp e 1) = 0 := by
      dsimp only [y]
      rw [← hAdd, altIdemp_zero_add_one, hc11.2]
    have h_idemp1 : D (altIdemp e 1) = Φ (altIdemp e 1) := by
      rw [h_idemp0] at hD_sum
      exact add_left_cancel (hD_sum.trans hPhi_sum.symm)
    intro i
    fin_cases i
    · rw [hphi_eq]
      exact sub_eq_zero.mpr h_idemp0.symm
    · rw [hphi_eq]
      exact sub_eq_zero.mpr h_idemp1.symm
  · intro a b
    simp only [hphi_eq, hAdd a b, hD_add a b]
    abel
  · intro a
    simp only [hphi_eq, hc13 a, hD_star a, star_sub]
  · refine ⟨fun hDeriv ↦ ?_, fun hDeriv ↦ ?_⟩
    · rcases hDeriv with ⟨_, hMulϕ⟩
      refine ⟨hAdd, fun a b ↦ ?_⟩
      have h := hMulϕ a b
      rw [hphi_eq] at h
      have h' := congrArg (fun w : A ↦ w + D (a * b)) h
      rw [sub_add_cancel, hD_mul a b, sub_mul, mul_sub] at h'
      calc
        Φ (a * b) = (Φ a * b - D a * b + (a * Φ b - a * D b)) + (D a * b + a * D b) := h'
        _ = Φ a * b + a * Φ b := by abel
    · rcases hDeriv with ⟨_, hMulΦ⟩
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
      · rw [hphi_eq]
        dsimp only
        rw [hAdd, hD_add]
        abel
      · rw [hphi_eq]
        dsimp only
        rw [hMulΦ, hD_mul, sub_mul, mul_sub]
        abel

include he hstar hann hΦ in
/-- **Claim 15** (`main.tex`):
$\phi(a_{ij}) \in A_{ij}$ for all $i, j \in \{0, 1\}$ and $a_{ij} \in A_{ij}$. -/
theorem claim15_aux_mem_altPeirce :
    ∀ i j : Fin 2, ∀ a : A,
      a ∈ altPeirceAddSubgroup e i j → auxInnerSubDeriv e Φ a ∈ altPeirceAddSubgroup e i j := by
  obtain ⟨hJ, hIdemp, hAddϕ, _, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hphi0 : auxInnerSubDeriv e Φ 0 = 0 := by
    have h0 := hAddϕ 0 0
    rw [add_zero] at h0
    exact add_left_cancel (by rw [← h0, add_zero])
  intro i j a ha
  let x00 : A := altPeirceProj e 0 0 (auxInnerSubDeriv e Φ a)
  let x01 : A := altPeirceProj e 0 1 (auxInnerSubDeriv e Φ a)
  let x10 : A := altPeirceProj e 1 0 (auxInnerSubDeriv e Φ a)
  let x11 : A := altPeirceProj e 1 1 (auxInnerSubDeriv e Φ a)
  have hx00 : x00 ∈ altPeirceAddSubgroup e 0 0 :=
    altPeirceProj_mem_altPeirceAddSubgroup he 0 0 (auxInnerSubDeriv e Φ a)
  have hx01 : x01 ∈ altPeirceAddSubgroup e 0 1 :=
    altPeirceProj_mem_altPeirceAddSubgroup he 0 1 (auxInnerSubDeriv e Φ a)
  have hx10 : x10 ∈ altPeirceAddSubgroup e 1 0 :=
    altPeirceProj_mem_altPeirceAddSubgroup he 1 0 (auxInnerSubDeriv e Φ a)
  have hx11 : x11 ∈ altPeirceAddSubgroup e 1 1 :=
    altPeirceProj_mem_altPeirceAddSubgroup he 1 1 (auxInnerSubDeriv e Φ a)
  fin_cases i <;> fin_cases j <;> dsimp only at ha ⊢
  · change a ∈ altPeirceAddSubgroup e 0 0 at ha
    have h1a : jordanStarProd (altIdemp e 1) a = 0 := by
      rw [jordanStarProd_apply, star_altIdemp hstar 1,
        altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) ha,
        mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) ha, add_zero]
    have hJ1 := congrArg (auxInnerSubDeriv e Φ) h1a
    rw [hphi0, hJ (altIdemp e 1) a, hIdemp 1, zero_jordanStarProd, zero_add,
      jordanStarProd_altIdemp_one_decomp he hstar (auxInnerSubDeriv e Φ a)] at hJ1
    have h2x11 : 2 * x11 ∈ altPeirceAddSubgroup e 1 1 := by
      rw [two_mul]
      exact add_mem hx11 hx11
    have hsum : 0 + x01 + x10 + 2 * x11 = 0 := by
      rw [zero_add]
      dsimp only [x01, x10, x11]
      exact hJ1
    obtain ⟨_, hx01_0, hx10_0, h2x11_0⟩ :=
      altPeirceAddSubgroup_components_eq_zero (zero_mem _) hx01 hx10 h2x11 hsum
    have hx11_0 : x11 = 0 := two_mul_eq_zero_imp h2x11_0
    have hphi_eq : auxInnerSubDeriv e Φ a = x00 := by
      calc
        auxInnerSubDeriv e Φ a = x00 + x01 + x10 + x11 :=
          eq_sum_altPeirceProj e (auxInnerSubDeriv e Φ a)
        _ = x00 := by rw [hx01_0, hx10_0, hx11_0]; abel
    rw [hphi_eq]
    exact hx00
  · change a ∈ altPeirceAddSubgroup e 0 1 at ha
    have h0a : jordanStarProd (altIdemp e 0) a = a := by
      rw [jordanStarProd_apply, star_altIdemp hstar 0, altIdemp_mul_of_mem ha,
        mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) ha, add_zero]
    have hJ1 := congrArg (auxInnerSubDeriv e Φ) h0a
    rw [hJ (altIdemp e 0) a, hIdemp 0, zero_jordanStarProd, zero_add,
      jordanStarProd_altIdemp_zero_decomp he hstar (auxInnerSubDeriv e Φ a)] at hJ1
    have hsub : x00 + 0 + 0 + (-x11) = 0 := by
      have h2 : 2 * x00 = x00 + x00 := two_mul x00
      calc
        x00 + 0 + 0 + (-x11) = (2 * x00 + x01 + x10) - (x00 + x01 + x10 + x11) := by
          rw [h2]; abel
        _ = 0 := by
          have hsum_all : x00 + x01 + x10 + x11 = auxInnerSubDeriv e Φ a :=
            (eq_sum_altPeirceProj e (auxInnerSubDeriv e Φ a)).symm
          dsimp only [x00, x01, x10] at hJ1 ⊢
          rw [hsum_all, hJ1, sub_self]
    obtain ⟨hx00_0, _, _, hx11_neg⟩ :=
      altPeirceAddSubgroup_components_eq_zero hx00 (zero_mem _) (zero_mem _) (neg_mem hx11) hsub
    have hx11_0 : x11 = 0 := neg_eq_zero.mp hx11_neg
    have hphi_mid : auxInnerSubDeriv e Φ a = x01 + x10 := by
      calc
        auxInnerSubDeriv e Φ a = x00 + x01 + x10 + x11 :=
          eq_sum_altPeirceProj e (auxInnerSubDeriv e Φ a)
        _ = x01 + x10 := by rw [hx00_0, hx11_0]; abel
    have ha0 : jordanStarProd a (altIdemp e 0) = 0 := by
      rw [jordanStarProd_apply,
        mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) ha,
        altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1)
          (star_mem_altPeirceAddSubgroup hstar ha),
        add_zero]
    have hJ2 := congrArg (auxInnerSubDeriv e Φ) ha0
    rw [hphi0, hJ a (altIdemp e 0), hIdemp 0, jordanStarProd_zero, add_zero,
      jordanStarProd_apply] at hJ2
    rw [hphi_mid, add_mul, star_add, mul_add,
      mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) hx01,
      mul_altIdemp_of_mem hx10,
      altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1)
        (star_mem_altPeirceAddSubgroup hstar hx01),
      altIdemp_mul_of_mem (star_mem_altPeirceAddSubgroup hstar hx10),
      zero_add, zero_add] at hJ2
    have hsum10 : 0 + star x10 + x10 + 0 = 0 := by
      rw [zero_add, add_zero, add_comm, ← hJ2]
    obtain ⟨_, _, hx10_0, _⟩ :=
      altPeirceAddSubgroup_components_eq_zero (zero_mem _)
        (star_mem_altPeirceAddSubgroup hstar hx10) hx10 (zero_mem _) hsum10
    have hphi_eq : auxInnerSubDeriv e Φ a = x01 := by
      rw [hphi_mid, hx10_0, add_zero]
    rw [hphi_eq]
    exact hx01
  · change a ∈ altPeirceAddSubgroup e 1 0 at ha
    have h1a : jordanStarProd (altIdemp e 1) a = a := by
      rw [jordanStarProd_apply, star_altIdemp hstar 1, altIdemp_mul_of_mem ha,
        mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) ha, add_zero]
    have hJ1 := congrArg (auxInnerSubDeriv e Φ) h1a
    rw [hJ (altIdemp e 1) a, hIdemp 1, zero_jordanStarProd, zero_add,
      jordanStarProd_altIdemp_one_decomp he hstar (auxInnerSubDeriv e Φ a)] at hJ1
    have hsub : x00 + 0 + 0 + (-x11) = 0 := by
      have h2 : 2 * x11 = x11 + x11 := two_mul x11
      calc
        x00 + 0 + 0 + (-x11) = (x00 + x01 + x10 + x11) - (x01 + x10 + 2 * x11) := by
          rw [h2]; abel
        _ = 0 := by
          have hsum_all : x00 + x01 + x10 + x11 = auxInnerSubDeriv e Φ a :=
            (eq_sum_altPeirceProj e (auxInnerSubDeriv e Φ a)).symm
          dsimp only [x01, x10, x11] at hJ1 ⊢
          rw [hsum_all, hJ1, sub_self]
    obtain ⟨hx00_0, _, _, hx11_neg⟩ :=
      altPeirceAddSubgroup_components_eq_zero hx00 (zero_mem _) (zero_mem _) (neg_mem hx11) hsub
    have hx11_0 : x11 = 0 := neg_eq_zero.mp hx11_neg
    have hphi_mid : auxInnerSubDeriv e Φ a = x01 + x10 := by
      calc
        auxInnerSubDeriv e Φ a = x00 + x01 + x10 + x11 :=
          eq_sum_altPeirceProj e (auxInnerSubDeriv e Φ a)
        _ = x01 + x10 := by rw [hx00_0, hx11_0]; abel
    have ha1 : jordanStarProd a (altIdemp e 1) = 0 := by
      rw [jordanStarProd_apply,
        mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) ha,
        altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)
          (star_mem_altPeirceAddSubgroup hstar ha),
        add_zero]
    have hJ2 := congrArg (auxInnerSubDeriv e Φ) ha1
    rw [hphi0, hJ a (altIdemp e 1), hIdemp 1, jordanStarProd_zero, add_zero,
      jordanStarProd_apply] at hJ2
    rw [hphi_mid, add_mul, star_add, mul_add,
      mul_altIdemp_of_mem hx01,
      mul_altIdemp_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0) hx10,
      altIdemp_mul_of_mem (star_mem_altPeirceAddSubgroup hstar hx01),
      altIdemp_mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)
        (star_mem_altPeirceAddSubgroup hstar hx10),
      add_zero, add_zero] at hJ2
    have hsum01 : 0 + x01 + star x01 + 0 = 0 := by
      rw [zero_add, add_zero, ← hJ2]
    obtain ⟨_, hx01_0, _, _⟩ :=
      altPeirceAddSubgroup_components_eq_zero (zero_mem _) hx01
        (star_mem_altPeirceAddSubgroup hstar hx01) (zero_mem _) hsum01
    have hphi_eq : auxInnerSubDeriv e Φ a = x10 := by
      rw [hphi_mid, hx01_0, zero_add]
    rw [hphi_eq]
    exact hx10
  · change a ∈ altPeirceAddSubgroup e 1 1 at ha
    have h0a : jordanStarProd (altIdemp e 0) a = 0 := by
      rw [jordanStarProd_apply, star_altIdemp hstar 0,
        altIdemp_mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) ha,
        mul_altIdemp_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1) ha, add_zero]
    have hJ1 := congrArg (auxInnerSubDeriv e Φ) h0a
    rw [hphi0, hJ (altIdemp e 0) a, hIdemp 0, zero_jordanStarProd, zero_add,
      jordanStarProd_altIdemp_zero_decomp he hstar (auxInnerSubDeriv e Φ a)] at hJ1
    have h2x00 : 2 * x00 ∈ altPeirceAddSubgroup e 0 0 := by
      rw [two_mul]
      exact add_mem hx00 hx00
    have hsum : 2 * x00 + x01 + x10 + 0 = 0 := by
      rw [add_zero]
      dsimp only [x00, x01, x10]
      exact hJ1
    obtain ⟨h2x00_0, hx01_0, hx10_0, _⟩ :=
      altPeirceAddSubgroup_components_eq_zero h2x00 hx01 hx10 (zero_mem _) hsum
    have hx00_0 : x00 = 0 := two_mul_eq_zero_imp h2x00_0
    have hphi_eq : auxInnerSubDeriv e Φ a = x11 := by
      calc
        auxInnerSubDeriv e Φ a = x00 + x01 + x10 + x11 :=
          eq_sum_altPeirceProj e (auxInnerSubDeriv e Φ a)
        _ = x11 := by rw [hx00_0, hx01_0, hx10_0]; abel
    rw [hphi_eq]
    exact hx11

omit [StarRing A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A] in
private lemma associator_diag_diag_offDiag {e : A} (he : IsIdempotentElem e) {i j : Fin 2}
    (hij : i ≠ j) {x y z : A}
    (hx : x ∈ altPeirceAddSubgroup e i i) (hy : y ∈ altPeirceAddSubgroup e i i)
    (hz : z ∈ altPeirceAddSubgroup e i j) :
    (x * y) * z = x * (y * z) := by
  have hxz : x * z ∈ altPeirceAddSubgroup e i j := mul_mem_altPeirceAddSubgroup_of_eq hx hz
  have hij_ne : (i, j) ≠ (i, i) := fun h ↦ hij (Prod.ext_iff.mp h).2.symm
  have h1 : (x * z) * y = 0 := altPeirce_mul_eq_zero_of_ne he hij.symm hij_ne hxz hy
  have h2 : z * y = 0 := altPeirce_mul_eq_zero_of_ne he hij.symm hij_ne hz hy
  have ha := associator_swap_right x y z
  rw [associator_apply, associator_apply, h1, h2, mul_zero, sub_zero] at ha
  exact sub_eq_zero.mp (neg_eq_zero.mp ha.symm)

include he hstar hann hΦ in
private lemma aux_mul_diag_offDiag {i j : Fin 2} (hij : i ≠ j) {a b : A}
    (ha : a ∈ altPeirceAddSubgroup e i i) (hb : b ∈ altPeirceAddSubgroup e i j) :
    auxInnerSubDeriv e Φ (a * b) =
      auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by
  obtain ⟨hJ, _, _, _, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hmem := claim15_aux_mem_altPeirce he hstar hann hΦ
  have hpa := hmem i i a ha
  have hpb := hmem i j b hb
  have hsa : star a ∈ altPeirceAddSubgroup e i i := star_mem_altPeirceAddSubgroup hstar ha
  have hspa : star (auxInnerSubDeriv e Φ a) ∈ altPeirceAddSubgroup e i i :=
    star_mem_altPeirceAddSubgroup hstar hpa
  have hij_ne : (i, j) ≠ (i, i) := fun h ↦ hij (Prod.ext_iff.mp h).2.symm
  have h1 : b * star a = 0 := altPeirce_mul_eq_zero_of_ne he hij.symm hij_ne hb hsa
  have h2 : b * star (auxInnerSubDeriv e Φ a) = 0 :=
    altPeirce_mul_eq_zero_of_ne he hij.symm hij_ne hb hspa
  have h3 : auxInnerSubDeriv e Φ b * star a = 0 :=
    altPeirce_mul_eq_zero_of_ne he hij.symm hij_ne hpb hsa
  have hJ_ab := hJ a b
  rw [jordanStarProd_apply, jordanStarProd_apply, jordanStarProd_apply, h1, h2, h3,
    add_zero, add_zero, add_zero] at hJ_ab
  exact hJ_ab

include he hstar hann hΦ in
private lemma aux_mul_diag_diag {i j : Fin 2} (hij : i ≠ j) {a b : A}
    (ha : a ∈ altPeirceAddSubgroup e i i) (hb : b ∈ altPeirceAddSubgroup e i i) :
    auxInnerSubDeriv e Φ (a * b) =
      auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by
  have hmem := claim15_aux_mem_altPeirce he hstar hann hΦ
  have hab : a * b ∈ altPeirceAddSubgroup e i i := mul_mem_altPeirceAddSubgroup_of_eq ha hb
  have hpa := hmem i i a ha
  have hpb := hmem i i b hb
  have hpab := hmem i i (a * b) hab
  let t : A := auxInnerSubDeriv e Φ (a * b) - auxInnerSubDeriv e Φ a * b -
    a * auxInnerSubDeriv e Φ b
  have ht : t ∈ altPeirceAddSubgroup e i i :=
    sub_mem (sub_mem hpab (mul_mem_altPeirceAddSubgroup_of_eq hpa hb))
      (mul_mem_altPeirceAddSubgroup_of_eq ha hpb)
  have hmul : ∀ c : A, c ∈ altPeirceAddSubgroup e i j → t * c = 0 := by
    intro c hc
    have hpc := hmem i j c hc
    have hbc : b * c ∈ altPeirceAddSubgroup e i j := mul_mem_altPeirceAddSubgroup_of_eq hb hc
    have hc1 := aux_mul_diag_offDiag he hstar hann hΦ hij hab hc
    have hc2 := aux_mul_diag_offDiag he hstar hann hΦ hij ha hbc
    have hc3 := aux_mul_diag_offDiag he hstar hann hΦ hij hb hc
    rw [associator_diag_diag_offDiag he hij ha hb hc] at hc1
    rw [hc3, mul_add, ← associator_diag_diag_offDiag he hij hpa hb hc,
      ← associator_diag_diag_offDiag he hij ha hpb hc,
      ← associator_diag_diag_offDiag he hij ha hb hpc] at hc2
    have heq : auxInnerSubDeriv e Φ (a * b) * c + (a * b) * auxInnerSubDeriv e Φ c =
        ((auxInnerSubDeriv e Φ a * b) * c + (a * auxInnerSubDeriv e Φ b) * c) +
          (a * b) * auxInnerSubDeriv e Φ c := by
      rw [← hc1, hc2]
      abel
    have hcancel := add_right_cancel heq
    dsimp only [t]
    rw [sub_mul, sub_mul, hcancel]
    abel
  have ht0 : t = 0 := by
    fin_cases i <;> fin_cases j <;> dsimp only at hij ht hmul
    · exact absurd rfl hij
    · exact eq_zero_of_mul_altPeirce_zero_one he hann ht hmul
    · exact eq_zero_of_mul_altPeirce_one_zero he hann ht hmul
    · exact absurd rfl hij
  calc
    auxInnerSubDeriv e Φ (a * b) =
        t + (auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) := by
      dsimp only [t]; abel
    _ = auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by rw [ht0, zero_add]

include he hstar hann hΦ in
private lemma aux_mul_offDiag_opp {i j : Fin 2} (hij : i ≠ j) {a b : A}
    (ha : a ∈ altPeirceAddSubgroup e i j) (hb : b ∈ altPeirceAddSubgroup e j i) :
    auxInnerSubDeriv e Φ (a * b) =
      auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by
  obtain ⟨hJ, _, hAddϕ, _, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hmem := claim15_aux_mem_altPeirce he hstar hann hΦ
  have hpa := hmem i j a ha
  have hpb := hmem j i b hb
  have hsa : star a ∈ altPeirceAddSubgroup e j i := star_mem_altPeirceAddSubgroup hstar ha
  have hspa : star (auxInnerSubDeriv e Φ a) ∈ altPeirceAddSubgroup e j i :=
    star_mem_altPeirceAddSubgroup hstar hpa
  let t1 : A := auxInnerSubDeriv e Φ (a * b) - auxInnerSubDeriv e Φ a * b -
    a * auxInnerSubDeriv e Φ b
  let t2 : A := auxInnerSubDeriv e Φ (b * star a) - b * star (auxInnerSubDeriv e Φ a) -
    auxInnerSubDeriv e Φ b * star a
  have ht1 : t1 ∈ altPeirceAddSubgroup e i i :=
    sub_mem
      (sub_mem (hmem i i (a * b) (mul_mem_altPeirceAddSubgroup_of_eq ha hb))
        (mul_mem_altPeirceAddSubgroup_of_eq hpa hb))
      (mul_mem_altPeirceAddSubgroup_of_eq ha hpb)
  have ht2 : t2 ∈ altPeirceAddSubgroup e i j :=
    sub_mem
      (sub_mem (hmem i j (b * star a) (mul_mem_altPeirceAddSubgroup_self hb hsa))
        (mul_mem_altPeirceAddSubgroup_self hb hspa))
      (mul_mem_altPeirceAddSubgroup_self hpb hsa)
  have hsum : t1 + t2 = 0 := by
    have hJ_ab := hJ a b
    rw [jordanStarProd_apply, jordanStarProd_apply, jordanStarProd_apply, hAddϕ] at hJ_ab
    calc
      t1 + t2 = (auxInnerSubDeriv e Φ (a * b) + auxInnerSubDeriv e Φ (b * star a)) -
          ((auxInnerSubDeriv e Φ a * b + b * star (auxInnerSubDeriv e Φ a)) +
            (a * auxInnerSubDeriv e Φ b + auxInnerSubDeriv e Φ b * star a)) := by
        dsimp only [t1, t2]; abel
      _ = 0 := by rw [hJ_ab, sub_self]
  have ht1_0 : t1 = 0 := by
    fin_cases i <;> fin_cases j <;> dsimp only at hij ht1 ht2
    · exact absurd rfl hij
    · have h0 : t1 + t2 + 0 + 0 = 0 := by rw [add_zero, add_zero, hsum]
      exact (altPeirceAddSubgroup_components_eq_zero ht1 ht2 (zero_mem _) (zero_mem _) h0).1
    · have h0 : 0 + 0 + t2 + t1 = 0 := by rw [zero_add, zero_add, add_comm, hsum]
      exact (altPeirceAddSubgroup_components_eq_zero (zero_mem _) (zero_mem _) ht2 ht1 h0).2.2.2
    · exact absurd rfl hij
  calc
    auxInnerSubDeriv e Φ (a * b) =
        t1 + (auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) := by
      dsimp only [t1]; abel
    _ = auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by rw [ht1_0, zero_add]

include he hstar hann hΦ in
private lemma aux_mul_offDiag_diag {i j : Fin 2} (hij : i ≠ j) {a b : A}
    (ha : a ∈ altPeirceAddSubgroup e i j) (hb : b ∈ altPeirceAddSubgroup e j j) :
    auxInnerSubDeriv e Φ (a * b) =
      auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by
  obtain ⟨_, _, _, hStarϕ, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hsa : star a ∈ altPeirceAddSubgroup e j i := star_mem_altPeirceAddSubgroup hstar ha
  have hsb : star b ∈ altPeirceAddSubgroup e j j := star_mem_altPeirceAddSubgroup hstar hb
  have hcase2 := aux_mul_diag_offDiag he hstar hann hΦ hij.symm hsb hsa
  have h1 : a * b = star (star b * star a) := by simp only [star_mul, star_star]
  calc
    auxInnerSubDeriv e Φ (a * b)
      = auxInnerSubDeriv e Φ (star (star b * star a)) := by rw [h1]
    _ = star (auxInnerSubDeriv e Φ (star b * star a)) := hStarϕ _
    _ = star (auxInnerSubDeriv e Φ (star b) * star a +
          star b * auxInnerSubDeriv e Φ (star a)) := by rw [hcase2]
    _ = star (star (auxInnerSubDeriv e Φ b) * star a +
          star b * star (auxInnerSubDeriv e Φ a)) := by rw [hStarϕ b, hStarϕ a]
    _ = auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by
      simp only [star_add, star_mul, star_star]
      abel

include he hstar hann hΦ in
private lemma aux_mul_offDiag_offDiag {i j : Fin 2} (hij : i ≠ j) {a b : A}
    (ha : a ∈ altPeirceAddSubgroup e i j) (hb : b ∈ altPeirceAddSubgroup e i j) :
    auxInnerSubDeriv e Φ (a * b) =
      auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b := by
  obtain ⟨hJ, hIdemp, _, _, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hmem := claim15_aux_mem_altPeirce he hstar hann hΦ
  have hpa := hmem i j a ha
  have hpb := hmem i j b hb
  have helper : ∀ x y : A, x ∈ altPeirceAddSubgroup e i j → y ∈ altPeirceAddSubgroup e i j →
      jordanStarProd (altIdemp e j) (jordanStarProd x y) = x * y := by
    intro x y hx hy
    have hxy : x * y ∈ altPeirceAddSubgroup e j i := mul_mem_altPeirceAddSubgroup_self hx hy
    have hsy : star x ∈ altPeirceAddSubgroup e j i := star_mem_altPeirceAddSubgroup hstar hx
    have hyx : y * star x ∈ altPeirceAddSubgroup e i i :=
      mul_mem_altPeirceAddSubgroup_of_eq hy hsy
    rw [jordanStarProd_apply, jordanStarProd_apply, star_altIdemp hstar j,
      mul_add, add_mul, altIdemp_mul_of_mem hxy,
      mul_altIdemp_eq_zero_of_ne hij.symm hxy,
      altIdemp_mul_eq_zero_of_ne hij.symm hyx,
      mul_altIdemp_eq_zero_of_ne hij.symm hyx]
    abel
  have hJ1 := hJ (altIdemp e j) (jordanStarProd a b)
  rw [helper a b ha hb, hIdemp j, zero_jordanStarProd, zero_add, hJ a b,
    jordanStarProd_add, helper _ b hpa hb, helper a _ ha hpb] at hJ1
  exact hJ1

include he hstar hann hΦ in
/-- **Claim 16** (`main.tex`): for all $i \ne j$ in $\{0, 1\}$, the auxiliary
map $\phi$ satisfies the Leibniz product rule on all five nonzero Peirce multiplication patterns
$A_{ii} A_{ii}$, $A_{ii} A_{ij}$, $A_{ij} A_{ji}$, $A_{ij} A_{jj}$, and $A_{ij} A_{ij}$. -/
theorem claim16_aux_mul_cases :
    ∀ i j : Fin 2, i ≠ j →
      (∀ a b : A, a ∈ altPeirceAddSubgroup e i i → b ∈ altPeirceAddSubgroup e i i →
        auxInnerSubDeriv e Φ (a * b) =
          auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) ∧
      (∀ a b : A, a ∈ altPeirceAddSubgroup e i i → b ∈ altPeirceAddSubgroup e i j →
        auxInnerSubDeriv e Φ (a * b) =
          auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) ∧
      (∀ a b : A, a ∈ altPeirceAddSubgroup e i j → b ∈ altPeirceAddSubgroup e j i →
        auxInnerSubDeriv e Φ (a * b) =
          auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) ∧
      (∀ a b : A, a ∈ altPeirceAddSubgroup e i j → b ∈ altPeirceAddSubgroup e j j →
        auxInnerSubDeriv e Φ (a * b) =
          auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) ∧
      (∀ a b : A, a ∈ altPeirceAddSubgroup e i j → b ∈ altPeirceAddSubgroup e i j →
        auxInnerSubDeriv e Φ (a * b) =
          auxInnerSubDeriv e Φ a * b + a * auxInnerSubDeriv e Φ b) :=
  fun _ _ hij ↦
    ⟨fun _ _ ha hb ↦ aux_mul_diag_diag he hstar hann hΦ hij ha hb,
     fun _ _ ha hb ↦ aux_mul_diag_offDiag he hstar hann hΦ hij ha hb,
     fun _ _ ha hb ↦ aux_mul_offDiag_opp he hstar hann hΦ hij ha hb,
     fun _ _ ha hb ↦ aux_mul_offDiag_diag he hstar hann hΦ hij ha hb,
     fun _ _ ha hb ↦ aux_mul_offDiag_offDiag he hstar hann hΦ hij ha hb⟩

include he hstar hann hΦ in
private lemma aux_mul_peirce_component (i j k l : Fin 2) {x y : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) (hy : y ∈ altPeirceAddSubgroup e k l) :
    auxInnerSubDeriv e Φ (x * y) =
      auxInnerSubDeriv e Φ x * y + x * auxInnerSubDeriv e Φ y := by
  obtain ⟨_, _, hAddϕ, _, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hmem := claim15_aux_mem_altPeirce he hstar hann hΦ
  have hpx := hmem i j x hx
  have hpy := hmem k l y hy
  have hc16_01 := claim16_aux_mul_cases he hstar hann hΦ 0 1 (by decide)
  have hc16_10 := claim16_aux_mul_cases he hstar hann hΦ 1 0 (by decide)
  have hphi0 : auxInnerSubDeriv e Φ 0 = 0 := by
    have h0 := hAddϕ 0 0
    rw [add_zero] at h0
    exact add_left_cancel (by rw [← h0, add_zero])
  have hzero : ∀ (hjk : j ≠ k) (hijkl : (i, j) ≠ (k, l)),
      auxInnerSubDeriv e Φ (x * y) =
        auxInnerSubDeriv e Φ x * y + x * auxInnerSubDeriv e Φ y := by
    intro hjk hijkl
    rw [altPeirce_mul_eq_zero_of_ne he hjk hijkl hx hy,
      altPeirce_mul_eq_zero_of_ne he hjk hijkl hpx hy,
      altPeirce_mul_eq_zero_of_ne he hjk hijkl hx hpy,
      hphi0, add_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · exact hc16_01.1 x y hx hy
  · exact hc16_01.2.1 x y hx hy
  · exact hzero (by decide) (by decide)
  · exact hzero (by decide) (by decide)
  · exact hzero (by decide) (by decide)
  · exact hc16_01.2.2.2.2 x y hx hy
  · exact hc16_01.2.2.1 x y hx hy
  · exact hc16_01.2.2.2.1 x y hx hy
  · exact hc16_10.2.2.2.1 x y hx hy
  · exact hc16_10.2.2.1 x y hx hy
  · exact hc16_10.2.2.2.2 x y hx hy
  · exact hzero (by decide) (by decide)
  · exact hzero (by decide) (by decide)
  · exact hzero (by decide) (by decide)
  · exact hc16_10.2.1 x y hx hy
  · exact hc16_10.1 x y hx hy

include he hstar hann hΦ in
private lemma aux_mul_peirce_right (i j : Fin 2) {x : A}
    (hx : x ∈ altPeirceAddSubgroup e i j) (b : A) :
    auxInnerSubDeriv e Φ (x * b) =
      auxInnerSubDeriv e Φ x * b + x * auxInnerSubDeriv e Φ b := by
  obtain ⟨_, _, hAddϕ, _, _⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  have hb00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 b
  have hb01 := altPeirceProj_mem_altPeirceAddSubgroup he 0 1 b
  have hb10 := altPeirceProj_mem_altPeirceAddSubgroup he 1 0 b
  have hb11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 b
  conv_lhs => rw [eq_sum_altPeirceProj e b]
  simp only [mul_add, hAddϕ,
    aux_mul_peirce_component he hstar hann hΦ i j 0 0 hx hb00,
    aux_mul_peirce_component he hstar hann hΦ i j 0 1 hx hb01,
    aux_mul_peirce_component he hstar hann hΦ i j 1 0 hx hb10,
    aux_mul_peirce_component he hstar hann hΦ i j 1 1 hx hb11]
  conv_rhs => rw [eq_sum_altPeirceProj e b]
  simp only [mul_add, hAddϕ]
  abel

include he hstar hann hΦ in
/-- **Claim 17** (`main.tex`): $\Phi$ is an additive derivation on $A$. -/
theorem claim17_mult : IsAdditiveDerivation Φ := by
  obtain ⟨_, _, hAddϕ, _, hDerivIff⟩ := claim14_auxInnerSubDeriv he hstar hann hΦ
  refine hDerivIff.mp ⟨hAddϕ, fun a b ↦ ?_⟩
  have ha00 := altPeirceProj_mem_altPeirceAddSubgroup he 0 0 a
  have ha01 := altPeirceProj_mem_altPeirceAddSubgroup he 0 1 a
  have ha10 := altPeirceProj_mem_altPeirceAddSubgroup he 1 0 a
  have ha11 := altPeirceProj_mem_altPeirceAddSubgroup he 1 1 a
  conv_lhs => rw [eq_sum_altPeirceProj e a]
  simp only [add_mul, hAddϕ,
    aux_mul_peirce_right he hstar hann hΦ 0 0 ha00 b,
    aux_mul_peirce_right he hstar hann hΦ 0 1 ha01 b,
    aux_mul_peirce_right he hstar hann hΦ 1 0 ha10 b,
    aux_mul_peirce_right he hstar hann hΦ 1 1 ha11 b]
  conv_rhs => rw [eq_sum_altPeirceProj e a]
  simp only [add_mul, hAddϕ]
  abel

include he hstar hann hΦ in
/-- Combined conclusion of Claims 8, 13, and 17 (`main.tex`, line 822): $\Phi$ is an additive
$*$-derivation on $A$. -/
theorem claim17_additiveStarDerivation : IsAdditiveStarDerivation Φ :=
  ⟨claim17_mult he hstar hann hΦ,
    claim13_map_star he hstar hann hΦ (claim8_additive he hstar hann hΦ.1 hΦ)⟩

end MainTheoremClaims

/-! ### 3. Main Theorem, Converse, Corollary 1, and Corollary 2 (`main.tex`, Section 2) -/

/-- Every additive $*$-derivation is a nonlinear $*$-Jordan derivation. -/
theorem additiveStarDerivation_to_nonlinearStarJordanDerivation
    {A : Type*} [NonUnitalNonAssocRing A] [StarRing A] {Φ : A → A}
    (hΦ : IsAdditiveStarDerivation Φ) :
    IsNonlinearStarJordanDerivation Φ := by
  intro a b
  simp only [jordanStarProd_apply, hΦ.1.1, hΦ.1.2, hΦ.2]
  abel

/-- Every additive $*$-derivation is a nonlinear $*$-Jordan $n$-derivation for every $n \ge 1$. -/
theorem additiveStarDerivation_to_nonlinearStarJordanNDerivation
    {A : Type*} [NonAssocRing A] [StarRing A] {Φ : A → A}
    (hΦ : IsAdditiveStarDerivation Φ) {n : ℕ} (hn : 1 ≤ n) :
    IsNonlinearStarJordanNDerivation n Φ :=
  (additiveStarDerivation_to_nonlinearStarJordanDerivation hΦ).toNDerivation n hn

/-- **Main Theorem** (`main.tex`):
Let $A$ be a unital complex alternative $*$-algebra containing a nontrivial symmetric idempotent
element $e$ satisfying $(\spadesuit)$ and $(\clubsuit)$. If $\Phi : A \to A$ satisfies the
two-sided unit specialization of the nonlinear $*$-Jordan $n$-derivation identity for some
$n \ge 2$, then $\Phi$ is an additive $*$-derivation. -/
theorem main_theorem
    {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {e : A} (he : IsIdempotentElem e) (_he0 : e ≠ 0) (_he1 : e ≠ 1) (hstar : star e = e)
    (hann : HasIdempAnnihilatorProp A e) {n : ℕ} {Φ : A → A}
    (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ) :
    IsAdditiveStarDerivation Φ :=
  claim17_additiveStarDerivation he hstar hann hΦ

/-- **Corollary 1** (`main.tex`, Corollary 1):
Under the hypotheses of the Main Theorem, a map $\Phi : A \to A$ is a nonlinear $*$-Jordan-type
derivation if and only if $\Phi$ is an additive $*$-derivation. -/
theorem corollary1_iff
    {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) (hstar : star e = e)
    (hann : HasIdempAnnihilatorProp A e) (Φ : A → A) :
    IsNonlinearStarJordanTypeDerivation Φ ↔ IsAdditiveStarDerivation Φ := by
  refine ⟨fun ⟨n, hn, hΦn⟩ ↦ ?_, fun hΦ ↦ ?_⟩
  · exact main_theorem he he0 he1 hstar hann
      (IsNonlinearStarJordanNDerivation.toTwoSidedUnit hn hΦn)
  · exact ⟨2, le_rfl, additiveStarDerivation_to_nonlinearStarJordanNDerivation hΦ (by decide)⟩

/-- **Corollary 2** (`main.tex`, Corollary 2):
Let $A$ be a prime unital complex alternative $*$-algebra containing a nontrivial symmetric
idempotent element $e$. If $\Phi : A \to A$ satisfies the two-sided unit specialization of the
nonlinear $*$-Jordan $n$-derivation identity for some $n \ge 2$, then $\Phi$ is an additive
$*$-derivation. -/
theorem corollary2_prime
    {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    (hprime : IsPrimeNonAssocRing A) {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (he1 : e ≠ 1) (hstar : star e = e) {n : ℕ} {Φ : A → A}
    (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ) :
    IsAdditiveStarDerivation Φ :=
  main_theorem he he0 he1 hstar (HasIdempAnnihilatorProp.of_isPrime hprime he0 he1) hΦ

end

end Papers.arxiv_2105_00955
