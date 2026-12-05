module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruth Nascimento Ferreira, Bruno Leonardo
   Macedo Ferreira, Henrique Guzzo Junior, Bruno Tadeu Costa, "$*$-Lie-type maps on
   $C^*$-algebras", arXiv:2108.00025, https://arxiv.org/abs/2108.00025. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00025.StarIsomorphism
public import Papers.arxiv_2108_00025.VonNeumannPrelim

/-!
# Corollaries for Multiplicative $*$-Lie $n$-Maps on $C^*$-Algebras and von Neumann Algebras

This module derives the operator-algebraic consequences of the $*$-isomorphism characterization
for multiplicative $*$-Lie $n$-maps ($n \ge 2$) on unital $C^*$-algebras, prime unital
$C^*$-algebras, concrete von Neumann algebras without central summands of type $\mathrm{I}_1$,
and factor von Neumann algebras, formalizing Section 3 (`lines 540–581`) of Ruth Nascimento
Ferreira, Bruno Leonardo Macedo Ferreira, Henrique Guzzo Junior, and Bruno Tadeu Costa,
*$*$-Lie-type maps on $C^*$-algebras* (`arXiv:2108.00025`, `main.tex`).

All results are proved under standard Lean axioms for every arity $n \ge 2$.

## Main declarations

* `CStarAlgebra.isMulStarLieMap_iff_isStarAlgIso`: characterization of multiplicative $*$-Lie
  $n$-maps among complex-homogeneous bijective unital maps between unital $C^*$-algebras admitting
  a nontrivial $*$-projection whose Peirce projections and their images have trivial right
  sandwich annihilators.
* `CStarAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isPrimeRing`: equivalence
  between bijective unital multiplicative $*$-Lie $n$-maps and $\mathbb{C}$-linear $*$-algebra
  isomorphisms for complex-homogeneous maps between prime unital $C^*$-algebras when the domain
  admits a nontrivial $*$-projection.
* `VonNeumannAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_hasNoTypeI1CentralSummand`
  (equivalence between bijective unital multiplicative $*$-Lie $n$-maps and $\mathbb{C}$-linear
  $*$-algebra isomorphisms for complex-homogeneous endomorphisms of a concrete von Neumann algebra
  without central summands of type $\mathrm{I}_1$).
* `VonNeumannAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isFactor`: equivalence
  between bijective unital multiplicative $*$-Lie $n$-maps and $\mathbb{C}$-linear $*$-algebra
  isomorphisms for complex-homogeneous endomorphisms of a factor von Neumann algebra.

## Source correspondence

`main.tex`, Section 3 (`lines 540–581`):

* Corollary 3.1 (`lines 544–555`): `CStarAlgebra.isMulStarLieMap_iff_isStarAlgIso`.
* Corollary 3.2 (`lines 559–561`):
  `CStarAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isPrimeRing`.
* Corollary 3.3 (`lines 565–574`):
  `VonNeumannAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_hasNoTypeI1CentralSummand`
* Corollary 3.4 (`lines 578–580`):
  `VonNeumannAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isFactor`.

-/

public section

namespace Papers.arxiv_2108_00025

namespace CStarAlgebra

open _root_.Papers.arxiv_2108_00025.StarRing

/-- Let $A$ and $A'$ be unital $C^*$-algebras and let $P_1 \in A$ be a nontrivial $*$-projection
such that both Peirce projections $P_j$ ($j \in \mathrm{Fin}\, 2$) have trivial right sandwich
annihilators in $A$. For any complex-homogeneous bijective unital map $\varphi : A \to A'$ whose
images $\varphi(P_j)$ also have trivial right sandwich annihilators in $A'$, and any $n \ge 2$,
$\varphi$ is a multiplicative $*$-Lie $n$-map if and only if $\varphi$ is a $\mathbb{C}$-linear
$*$-algebra isomorphism. -/
theorem isMulStarLieMap_iff_isStarAlgIso
    {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
    {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
    (hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0)
    {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a)
    (hbij : Function.Bijective φ) (hunital : φ 1 = 1)
    (hclub : ∀ (j : Fin 2) (y : A'), (∀ r : A', φ (peirceProj P₁ j) * r * y = 0) → y = 0) :
    IsMulStarLieMap n φ ↔ IsStarAlgIso ℂ φ :=
  ⟨fun hφ ↦ isStarAlgIso_of_starLiePoly hP₁ hspade hn hsmul hbij hunital
      (fun a b ξ _ ↦ hφ.apply_starLieTuple a b ξ) hclub,
    fun hφ ↦ hφ.isMulStarLieMap n⟩

/-- Let $A$ and $A'$ be prime unital $C^*$-algebras such that $A$ admits a nontrivial
$*$-projection $P_1$. For any $n \ge 2$ and any complex-homogeneous map $\varphi : A \to A'$,
$\varphi$ is a bijective unital multiplicative $*$-Lie $n$-map if and only if $\varphi$ is a
$\mathbb{C}$-linear $*$-algebra isomorphism. -/
theorem bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isPrimeRing
    {A A' : Type*} [CStarAlgebra A] [CStarAlgebra A']
    (hA : IsPrimeRing A) (hA' : IsPrimeRing A')
    {P₁ : A} (hP₁ : IsNontrivialStarProjection P₁)
    {n : ℕ} (hn : 2 ≤ n) {φ : A → A'}
    (hsmul : ∀ (c : ℂ) (a : A), φ (c • a) = c • φ a) :
    (Function.Bijective φ ∧ φ 1 = 1 ∧ IsMulStarLieMap n φ) ↔ IsStarAlgIso ℂ φ := by
  refine ⟨?_, fun hφ ↦ ⟨hφ.bijective, hφ.map_one, hφ.isMulStarLieMap n⟩⟩
  rintro ⟨hbij, hunital, hφ⟩
  have hbullet : ∀ (a b ξ : A), ξ ∈ ({P₁, 1 - P₁, 1} : Set A) →
      φ (starLiePoly n (starLieTuple n a b ξ)) =
        starLiePoly n (starLieTuple n (φ a) (φ b) (φ ξ)) :=
    fun a b ξ _ ↦ hφ.apply_starLieTuple a b ξ
  have hspade : ∀ (j : Fin 2) (x : A), (∀ r : A, peirceProj P₁ j * r * x = 0) → x = 0 :=
    fun j x hx ↦ ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp hA).2 (peirceProj P₁ j) x
      hx).resolve_left (peirceProj_ne_zero hP₁ j)
  have hzero : φ 0 = 0 := map_zero_of_surjective_of_map_one hn hbij.2 hunital hbullet
  have hclub : ∀ (j : Fin 2) (y : A'), (∀ r : A', φ (peirceProj P₁ j) * r * y = 0) → y = 0 := by
    intro j y hy
    have hQj_ne : φ (peirceProj P₁ j) ≠ 0 := fun h0 ↦
      peirceProj_ne_zero hP₁ j (hbij.1 (h0.trans hzero.symm))
    exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp hA').2 (φ (peirceProj P₁ j)) y
      hy).resolve_left hQj_ne
  exact (isMulStarLieMap_iff_isStarAlgIso hP₁ hspade hn hsmul hbij hunital hclub).mp hφ

end CStarAlgebra

namespace VonNeumannAlgebra

open _root_.VonNeumannAlgebra

/-- Let $M$ be a concrete von Neumann algebra without central summands of type $\mathrm{I}_1$.
For any $n \ge 2$ and any complex-homogeneous map $\varphi : M \to M$, $\varphi$ is a bijective
unital multiplicative $*$-Lie $n$-map if and only if $\varphi$ is a $\mathbb{C}$-linear
$*$-algebra isomorphism. -/
theorem bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_hasNoTypeI1CentralSummand
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1CentralSummand M)
    {n : ℕ} (hn : 2 ≤ n) {φ : M → M}
    (hsmul : ∀ (c : ℂ) (a : M), φ (c • a) = c • φ a) :
    (Function.Bijective φ ∧ φ 1 = 1 ∧ StarRing.IsMulStarLieMap n φ) ↔
      StarRing.IsStarAlgIso ℂ φ := by
  refine ⟨?_, fun hφ ↦ ⟨hφ.bijective, hφ.map_one, hφ.isMulStarLieMap n⟩⟩
  rintro ⟨hbij, hunital, hφ⟩
  by_cases hN : Nontrivial M
  · obtain ⟨P₁, hP₁_proj, hP₁_ne0, hP₂_ne0, h0, h1⟩ := hM.exists_starProjection_mul_eq_zero_imp
    have hP₁ : StarRing.IsNontrivialStarProjection P₁ :=
      StarRing.isNontrivialStarProjection_iff.mpr ⟨hP₁_proj, hP₁_ne0, hP₂_ne0⟩
    have hspade : ∀ (j : Fin 2) (x : M),
        (∀ r : M, StarRing.peirceProj P₁ j * r * x = 0) → x = 0 := by
      intro j
      by_cases hj : j = 0
      · rw [hj, StarRing.peirceProj_zero]
        exact h0
      · have hj1 : j = 1 := Fin.ext (by omega)
        rw [hj1, StarRing.peirceProj_one]
        exact h1
    exact CStarAlgebra.isStarAlgIso_of_starLiePoly_of_spade hP₁ hspade hn hsmul hbij hunital
      (fun a b ξ _ ↦ hφ.apply_starLieTuple a b ξ)
  · have hsub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hN
    exact StarRing.isStarAlgIso_iff.mpr ⟨hbij, fun _ _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _, hsmul, fun _ ↦ Subsingleton.elim _ _⟩

/-- Let $M$ be a factor concrete von Neumann algebra. For any $n \ge 2$ and any
complex-homogeneous map $\varphi : M \to M$, $\varphi$ is a bijective unital multiplicative
$*$-Lie $n$-map if and only if $\varphi$ is a $\mathbb{C}$-linear $*$-algebra isomorphism. -/
theorem bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isFactor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsFactor)
    {n : ℕ} (hn : 2 ≤ n) {φ : M → M}
    (hsmul : ∀ (c : ℂ) (a : M), φ (c • a) = c • φ a) :
    (Function.Bijective φ ∧ φ 1 = 1 ∧ StarRing.IsMulStarLieMap n φ) ↔
      StarRing.IsStarAlgIso ℂ φ := by
  refine ⟨?_, fun hφ ↦ ⟨hφ.bijective, hφ.map_one, hφ.isMulStarLieMap n⟩⟩
  rintro ⟨hbij, hunital, hφ⟩
  by_cases hbot : M = ⊥
  · have hφ_eq : ∀ a : M, φ a = a := fun a ↦ by
      have ha_bot : (a : H →L[ℂ] H) ∈ (⊥ : VonNeumannAlgebra H) := by
        rw [← hbot]
        exact a.2
      obtain ⟨c, hc⟩ := mem_bot.mp ha_bot
      have ha : a = c • (1 : M) :=
        (Subtype.ext hc.symm).trans (Algebra.algebraMap_eq_smul_one c)
      rw [ha, hsmul c 1, hunital]
    exact StarRing.isStarAlgIso_iff.mpr ⟨hbij,
      fun a b ↦ by rw [hφ_eq, hφ_eq, hφ_eq],
      fun a b ↦ by rw [hφ_eq, hφ_eq, hφ_eq],
      hsmul,
      fun a ↦ by rw [hφ_eq, hφ_eq]⟩
  · obtain ⟨P₁, hP₁_proj, hP₁_ne0, hP₂_ne0⟩ := exists_nontrivial_isStarProjection_of_ne_bot hbot
    have hP₁ : StarRing.IsNontrivialStarProjection P₁ :=
      StarRing.isNontrivialStarProjection_iff.mpr ⟨hP₁_proj, hP₁_ne0, hP₂_ne0⟩
    have : Nontrivial M := hP₁.nontrivial
    have hprime : IsPrimeRing M := IsFactor.isPrimeRing hM
    exact (CStarAlgebra.bijective_unital_isMulStarLieMap_iff_isStarAlgIso_of_isPrimeRing
      hprime hprime hP₁ hn hsmul).mp ⟨hbij, hunital, hφ⟩

end VonNeumannAlgebra

end Papers.arxiv_2108_00025
