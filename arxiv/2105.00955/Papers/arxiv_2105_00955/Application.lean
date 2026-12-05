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

public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2105_00955.MainTheorem

/-!
# Section 3 Application to Alternative $W^*$-Factors

This module formalizes Section 3 (`Application`, `main.tex`, lines 824–849) of
Andrade–Moraes–Ferreira–Ferreira (`arXiv:2105.00955v1`):

1. Definitions of alternative $C^*$-algebras, projections, alternative $W^*$-algebras, and
   alternative $W^*$-factors.
2. An explicit counterexample on the 1-dimensional alternative $W^*$-factor $A = \mathbb{C}$
   showing that the literal Theorem 22 (`main.tex`, Section 3, lines 834–840) fails unless one
   includes the nontriviality hypothesis $\dim_{\mathbb{C}} A > 1$ (equivalently, existence of a
   nontrivial projection $p \ne 0, 1_A$, needed to invoke Corollary 3).
3. The repaired Theorem 22 (`section3_theorem_repaired`) and Corollary 23
   (`section3_corollary_repaired`) assuming `∃ p : A, IsProjection p ∧ p ≠ 1`.
-/

namespace Papers.arxiv_2105_00955

public section

/-! ### 1. Alternative $C^*$-algebras, projections, and alternative $W^*$-factors -/

/-- A complete normed alternative complex $*$-algebra $A$ is an *alternative $C^*$-algebra* if its
metric is induced by its norm, scalar multiplication is homogeneous, multiplication is
submultiplicative, its involution is isometric, $\|a^* a\| = \|a\|^2$, $A$ is alternative, and $A$
is complete (`main.tex`, Section 3). -/
@[expose]
def IsAlternativeCStarAlgebra (A : Type*) [NonAssocRing A] [StarRing A]
    [Module ℂ A] [Norm A] [MetricSpace A] : Prop :=
  (∀ x y : A, dist x y = ‖x - y‖) ∧
    (∀ (c : ℂ) (x : A), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
    (∀ a b : A, ‖a * b‖ ≤ ‖a‖ * ‖b‖) ∧
    (∀ a : A, ‖star a‖ = ‖a‖) ∧
    (∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2) ∧
    (∀ a b : A, (a * a) * b = a * (a * b) ∧ (b * a) * a = b * (a * a)) ∧
    (∀ f : ℕ → A, CauchySeq f → ∃ x : A, Filter.Tendsto f Filter.atTop (nhds x))

/-- A nonzero self-adjoint idempotent $p \in A$ is called a *projection* (`main.tex`,
Section 3). -/
@[expose]
def IsProjection {A : Type*} [NonAssocRing A] [Star A] (p : A) : Prop :=
  p ≠ 0 ∧ star p = p ∧ p * p = p

/-- An alternative $C^*$-algebra $A$ is an *alternative $W^*$-algebra* if it is isometrically
$\mathbb{C}$-linearly isomorphic to the continuous dual $E^*$ of some complex normed space $E$
(`main.tex`, Section 3). -/
@[expose]
def IsAlternativeWStarAlgebra.{u} (A : Type*) [NonAssocRing A] [StarRing A]
    [Module ℂ A] [Norm A] [MetricSpace A] : Prop :=
  IsAlternativeCStarAlgebra A ∧
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (φ : A ≃ₗ[ℂ] (E →L[ℂ] ℂ)), ∀ a : A, ‖φ a‖ = ‖a‖

/-- A prime alternative $W^*$-algebra is called an *alternative $W^*$-factor* (`main.tex`,
Section 3). -/
@[expose]
def IsAlternativeWStarFactor.{u} (A : Type*) [NonAssocRing A] [StarRing A]
    [Module ℂ A] [Norm A] [MetricSpace A] : Prop :=
  IsAlternativeWStarAlgebra.{u} A ∧ IsPrimeNonAssocRing A

/-! ### 2. Counterexample on $A = \mathbb{C}$ ($\dim_{\mathbb{C}} A = 1$) -/

private noncomputable def complexDualLinearEquiv : ℂ ≃ₗ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun z := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) z
  invFun f := f 1
  left_inv z := by simp
  right_inv f := by
    ext
    simp
  map_add' z w := by
    ext
    simp
  map_smul' c z := by
    ext
    simp [mul_left_comm]

private lemma norm_complexDualLinearEquiv (z : ℂ) :
    ‖complexDualLinearEquiv z‖ = ‖z‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ ?_
    simp [complexDualLinearEquiv, mul_comm]
  · simpa [complexDualLinearEquiv] using
      ContinuousLinearMap.le_opNorm (complexDualLinearEquiv z) 1

/-- The 1-dimensional complex $*$-algebra $\mathbb{C}$ is an alternative $W^*$-factor. -/
theorem isAlternativeWStarFactor_complex : IsAlternativeWStarFactor.{0} ℂ := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ℂ, inferInstance, inferInstance, complexDualLinearEquiv, norm_complexDualLinearEquiv⟩, ?_⟩
  · intro x y
    exact dist_eq_norm x y
  · intro c x
    exact norm_smul c x
  · intro a b
    simp
  · intro a
    simp
  · intro a
    rw [Complex.star_def, norm_mul, Complex.norm_conj, sq]
  · intro a b
    exact ⟨IsLeftAlternative.left_alt a b, IsRightAlternative.right_alt b a⟩
  · intro f hf
    exact cauchySeq_tendsto_of_complete hf
  · intro a b hab
    have h1 := hab 1
    rw [mul_one, mul_eq_zero] at h1
    exact h1

/-- $\mathbb{C}$ contains no nontrivial projection ($p \ne 0, 1$). -/
theorem not_exists_nontrivial_projection_complex :
    ¬ ∃ p : ℂ, IsProjection p ∧ p ≠ 1 := by
  rintro ⟨p, ⟨hp0, _, hpp⟩, hp1⟩
  have h : p * (p - 1) = 0 := by linear_combination hpp
  rcases mul_eq_zero.mp h with rfl | hsub
  · exact hp0 rfl
  · exact hp1 (sub_eq_zero.mp hsub)

/-- Counterexample map $\Phi(z) = i\,\mathrm{Re}(z)$ on $\mathbb{C}$. -/
@[expose]
def complexCounterexampleMap (z : ℂ) : ℂ :=
  Complex.I * (z.re : ℂ)

@[simp]
private lemma complexCounterexampleMap_re (z : ℂ) :
    (complexCounterexampleMap z).re = 0 := by
  simp [complexCounterexampleMap]

private lemma complexCounterexampleMap_real_mul (r : ℝ) (z : ℂ) :
    complexCounterexampleMap ((r : ℂ) * z) = (r : ℂ) * complexCounterexampleMap z := by
  simp [complexCounterexampleMap, mul_left_comm]

private lemma jordanStarProd_complex_eq (a b : ℂ) :
    jordanStarProd a b = ((2 * a.re : ℝ) : ℂ) * b := by
  rw [jordanStarProd_apply, Complex.star_def]
  apply Complex.ext <;> simp <;> ring

private lemma jordanStarMonomial_complex_eq :
    ∀ (m : ℕ) (x : Fin (m + 2) → ℂ),
      jordanStarMonomial (m + 2) x =
        (((2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), (x i.castSucc).re : ℝ) : ℂ) *
          x (Fin.last (m + 1))
  | 0, x => by
    rw [jordanStarMonomial_succ_succ, jordanStarMonomial_one, jordanStarProd_complex_eq,
      Fin.prod_univ_one]
    simp [Fin.init]
  | m + 1, x => by
    rw [jordanStarMonomial_succ_succ, jordanStarMonomial_complex_eq m (Fin.init x),
      jordanStarProd_complex_eq]
    have hre :
        ((((2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), (Fin.init x i.castSucc).re : ℝ) : ℂ) *
            Fin.init x (Fin.last (m + 1))).re =
          (2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 2), (x i.castSucc).re := by
      rw [Complex.re_ofReal_mul, Fin.prod_univ_castSucc (n := m + 1)]
      dsimp only [Fin.init]
      ring
    rw [hre]
    push_cast
    ring

/-- For every $n \ge 2$, $\Phi(z) = i\,\mathrm{Re}(z)$ is a nonlinear $*$-Jordan $n$-derivation on
$\mathbb{C}$. -/
theorem complexCounterexampleMap_isNonlinearStarJordanNDerivation (n : ℕ) (hn : 2 ≤ n) :
    IsNonlinearStarJordanNDerivation n complexCounterexampleMap := by
  intro x
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [Fin.sum_univ_castSucc (n := m + 1)]
    have hinit : ∀ i : Fin (m + 1),
        jordanStarMonomial (m + 2)
          (Function.update x i.castSucc (complexCounterexampleMap (x i.castSucc))) = 0 := by
      intro i
      rw [jordanStarMonomial_complex_eq m]
      have hprod :
          ∏ j : Fin (m + 1),
            (Function.update x i.castSucc (complexCounterexampleMap (x i.castSucc)) j.castSucc).re =
          0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp
      rw [hprod]
      simp
    simp only [hinit, Finset.sum_const_zero, zero_add]
    rw [jordanStarMonomial_complex_eq m, jordanStarMonomial_complex_eq m,
      Function.update_self, complexCounterexampleMap_real_mul]
    congr 3
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i))]

/-- For every $n \ge 2$, $\Phi(z) = i\,\mathrm{Re}(z)$ satisfies the two-sided unit specialization
of equation `(1)` on $\mathbb{C}$. -/
theorem complexCounterexampleMap_isTwoSidedUnitStarJordanNDerivation (n : ℕ) (hn : 2 ≤ n) :
    IsTwoSidedUnitStarJordanNDerivation n complexCounterexampleMap :=
  (complexCounterexampleMap_isNonlinearStarJordanNDerivation n hn).toTwoSidedUnit hn

/-- $\Phi(z) = i\,\mathrm{Re}(z)$ is a nonlinear $*$-Jordan-type derivation on $\mathbb{C}$. -/
theorem complexCounterexampleMap_isNonlinearStarJordanTypeDerivation :
    IsNonlinearStarJordanTypeDerivation complexCounterexampleMap :=
  ⟨2, le_rfl, complexCounterexampleMap_isNonlinearStarJordanNDerivation 2 le_rfl⟩

/-- $\Phi(z) = i\,\mathrm{Re}(z)$ is neither a derivation nor $*$-preserving on $\mathbb{C}$. -/
theorem not_isAdditiveStarDerivation_complexCounterexampleMap :
    ¬ IsAdditiveStarDerivation complexCounterexampleMap := by
  rintro ⟨⟨_, hmul⟩, _⟩
  have h := hmul Complex.I Complex.I
  have h1 : complexCounterexampleMap (Complex.I * Complex.I) = -Complex.I := by
    simp [complexCounterexampleMap]
  have h2 : complexCounterexampleMap Complex.I = 0 := by
    simp [complexCounterexampleMap]
  rw [h1, h2, zero_mul, mul_zero, add_zero] at h
  exact Complex.I_ne_zero (neg_eq_zero.mp h)

/-- Counterexample to the literal Theorem 22 (`main.tex`, Section 3, lines 834–840):
on the 1-dimensional alternative $W^*$-factor $A = \mathbb{C}$, the map
$\Phi(z) = i\,\mathrm{Re}(z)$ satisfies equation `(1)` for all $n \ge 2$ (and in particular for
$a_1 = \cdots = a_{n-2} = 1_A$), yet is not an additive $*$-derivation. -/
theorem section3_theorem_false_without_nontrivial_projection :
    ∃ (Φ : ℂ → ℂ),
      IsAlternativeWStarFactor.{0} ℂ ∧
      (∀ n : ℕ, 2 ≤ n → IsTwoSidedUnitStarJordanNDerivation n Φ) ∧
      IsNonlinearStarJordanTypeDerivation Φ ∧
      ¬ IsAdditiveStarDerivation Φ :=
  ⟨complexCounterexampleMap,
    isAlternativeWStarFactor_complex,
    complexCounterexampleMap_isTwoSidedUnitStarJordanNDerivation,
    complexCounterexampleMap_isNonlinearStarJordanTypeDerivation,
    not_isAdditiveStarDerivation_complexCounterexampleMap⟩

/-! ### 3. Repaired Theorem 22 and Corollary 23 ($\dim_{\mathbb{C}} A > 1$) -/

/-- **Repaired Theorem 22** (`main.tex`, Section 3, lines 834–840):
Let $A$ be an alternative $W^*$-factor containing a nontrivial projection $p \ne 0, 1_A$
(equivalently $\dim_{\mathbb{C}} A > 1$). If $\Phi : A \to A$ satisfies the two-sided unit
specialization of equation `(1)` for some $n \ge 2$, then $\Phi$ is an additive $*$-derivation. -/
theorem section3_theorem_repaired.{u}
    {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    [Norm A] [MetricSpace A]
    (hW : IsAlternativeWStarFactor.{u} A) (hproj : ∃ p : A, IsProjection p ∧ p ≠ 1)
    {n : ℕ} {Φ : A → A} (hΦ : IsTwoSidedUnitStarJordanNDerivation n Φ) :
    IsAdditiveStarDerivation Φ := by
  obtain ⟨p, ⟨hp0, hpstar, hpp⟩, hp1⟩ := hproj
  exact corollary2_prime hW.2 (show IsIdempotentElem p from hpp) hp0 hp1 hpstar hΦ

/-- **Repaired Corollary 23** (`main.tex`, Section 3, lines 843–848):
Let $A$ be an alternative $W^*$-factor containing a nontrivial projection $p \ne 0, 1_A$. Then a
map $\Phi : A \to A$ is a nonlinear $*$-Jordan-type derivation on $A$ if and only if $\Phi$ is an
additive $*$-derivation. -/
theorem section3_corollary_repaired.{u}
    {A : Type*} [NonAssocRing A] [IsAlternative A] [StarRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [StarModule ℂ A]
    [Norm A] [MetricSpace A]
    (hW : IsAlternativeWStarFactor.{u} A) (hproj : ∃ p : A, IsProjection p ∧ p ≠ 1)
    (Φ : A → A) :
    IsNonlinearStarJordanTypeDerivation Φ ↔ IsAdditiveStarDerivation Φ := by
  refine ⟨fun ⟨n, hn, hΦn⟩ ↦ ?_, fun hΦ ↦ ?_⟩
  · exact section3_theorem_repaired hW hproj
      (IsNonlinearStarJordanNDerivation.toTwoSidedUnit hn hΦn)
  · exact ⟨2, le_rfl, additiveStarDerivation_to_nonlinearStarJordanNDerivation hΦ (by decide)⟩

end

end Papers.arxiv_2105_00955
