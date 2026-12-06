module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shukun Wang, "Rota-Baxter
   $C^{\ast}$-algebras", arXiv:2109.07572, https://arxiv.org/abs/2109.07572. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07572.HilbertProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Representations of Rota–Baxter $C^{\ast}$-Algebras

This module formalizes Section 3.2 of Zhonghua Li and Shukun Wang,
*Rota-Baxter $C^{\ast}$-algebras* (`arXiv:2109.07572v1`):

1. **Rota–Baxter $\ast$-representations (Definition 3.13)**: A triple $\{\pi, \mathcal{H}, f\}$
   consisting of a Rota–Baxter $C^{\ast}$-algebra homomorphism $\pi : (A, P) \to
   (B(\mathcal{H}), P')$ (for a not necessarily unital $C^{\ast}$-algebra $A$) and a
   $\mathbb{C}$-linear operator $f$ on $\mathcal{H}$ such that $P'$ matches $f$ on $\pi(A)$ at
   weight $w$, together with its pointwise characterization
   $\pi(P(a))(f(h)) = f(\pi(P(a))(h)) + f(\pi(a)(f(h))) + w f(\pi(a)(h))$.
2. **Block-diagonal and direct-sum Rota–Baxter homomorphisms (Lemmas 3.14 & 3.15)**:
   - Lemma 3.14: For a star projection $p \in B(\mathcal{H})$ and a weight-$-1$
     Rota–Baxter operator $P'$ on $B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})$, the
     block-diagonal $\ast$-embedding $\iota : B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})
     \to^{\ast} B(\mathcal{H})$ intertwines $P'$ with $\Psi(P')$.
   - Lemma 3.15: The product $\pi_1 \times \pi_2$ of two Rota–Baxter
     $C^{\ast}$-algebra homomorphisms is a Rota–Baxter $C^{\ast}$-algebra homomorphism
     (`nonUnitalStarAlgHomProd_isRotaBaxterNonUnitalStarAlgHom` and unital
     `starAlgHomProd_isRotaBaxterStarAlgHom`).
3. **Direct-sum characterization of Rota–Baxter $\ast$-representations (Theorem 3.16)**:
   On the $L^2$-direct sum $\mathcal{H} = \mathcal{H}_1 \oplus_2 \mathcal{H}_2$ with orthogonal
   projection $p$ onto $\mathcal{H}_1$, factorwise Rota–Baxter $\ast$-representations
   $\{\pi_i, \mathcal{H}_i, \mathrm{id}_{\mathcal{H}_i}\}$ ($i = 1, 2$) exist if and only if
   there exists a Rota–Baxter $\ast$-representation $\{\pi, \mathcal{H}, p\}$ of
   $(A_1 \times A_2, P_1 \times P_2)$ into $(B(\mathcal{H}), P')$ mapping $A_i$ into
   $B(\mathcal{H}_i)$ for $i = 1, 2$.

## Main declarations

- `Papers.arxiv_2109_07572.IsRotaBaxterStarRep`,
  `Papers.arxiv_2109_07572.RotaBaxterStarRep`,
  `Papers.arxiv_2109_07572.isRotaBaxterStarRep_iff_pointwise`,
  `Papers.arxiv_2109_07572.IsRotaBaxterUnitalStarRep`: Definition 3.13 and its pointwise operator
  identity.
- `Papers.arxiv_2109_07572.blockDiagEmbed_isRotaBaxterStarAlgHom`: Lemma 3.14.
- `Papers.arxiv_2109_07572.nonUnitalStarAlgHomProd_isRotaBaxterNonUnitalStarAlgHom`,
  `Papers.arxiv_2109_07572.starAlgHomProd_isRotaBaxterStarAlgHom`: Lemma 3.15.
- `Papers.arxiv_2109_07572.rotaBaxterStarRep_prod_iff_exists_factors`,
  `Papers.arxiv_2109_07572.rotaBaxterUnitalStarRep_prod_iff_exists_factors`: Theorem 3.16.

## Source correspondence

- `main.tex` (`arXiv:2109.07572v1`, Section 3.2):
  - Definition 3.13 (unlabelled `\begin{Def}`): `IsRotaBaxterStarRep`, `RotaBaxterStarRep`,
    `isRotaBaxterStarRep_iff_pointwise`, `IsRotaBaxterUnitalStarRep`
  - Lemma 3.14: `blockDiagEmbed_isRotaBaxterStarAlgHom`
  - Lemma 3.15: `nonUnitalStarAlgHomProd_isRotaBaxterNonUnitalStarAlgHom`,
    `starAlgHomProd_isRotaBaxterStarAlgHom`
  - Theorem 3.16 (unlabelled `\begin{thm}` at the end of Section 3.2):
    `rotaBaxterStarRep_prod_iff_exists_factors`,
    `rotaBaxterUnitalStarRep_prod_iff_exists_factors`
-/

public section

namespace Papers.arxiv_2109_07572

open scoped InnerProductSpace

/-! ### Section 1: Rota–Baxter $\ast$-Representations (Definition 3.13) -/

section RotaBaxterStarRepDef

/-- Definition 3.13: Given a (not necessarily unital) $C^{\ast}$-algebra $A$ with linear operator
$P$, a complex Hilbert space $\mathcal{H}$ with linear operator $P'$ on $B(\mathcal{H})$, a
$\ast$-homomorphism $\pi : A \to^{\ast} B(\mathcal{H})$, and a $\mathbb{C}$-linear operator
$f : \mathcal{H} \to_{\mathbb{C}} \mathcal{H}$, the triple $\{\pi, \mathcal{H}, f\}$ is a
Rota–Baxter $\ast$-representation of $(A, P)$ into $(B(\mathcal{H}), P')$ of weight $w$ if
$\pi$ intertwines $P$ and $P'$ and $P'$ matches $f$ on $\pi(A)$ at weight $w$. -/
def IsRotaBaxterStarRep {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) : Prop :=
  IsRotaBaxterNonUnitalStarAlgHom P P' π ∧ MatchesOpOn w f (Set.range π) P'

lemma isRotaBaxterStarRep_def {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) :
    IsRotaBaxterStarRep w P P' π f =
      (IsRotaBaxterNonUnitalStarAlgHom P P' π ∧ MatchesOpOn w f (Set.range π) P') := by rfl

@[grind =]
lemma isRotaBaxterStarRep_iff {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) :
    IsRotaBaxterStarRep w P P' π f ↔
      IsRotaBaxterNonUnitalStarAlgHom P P' π ∧ MatchesOpOn w f (Set.range π) P' := Iff.rfl

/-- Bundled Rota–Baxter $\ast$-representation $\{\pi, \mathcal{H}, f\}$ of $(A, P)$ into
$(B(\mathcal{H}), P')$ of weight $w \in \mathbb{C}$. -/
structure RotaBaxterStarRep {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) where
  /-- Underlying $\ast$-representation $\pi : A \to^{\ast} B(\mathcal{H})$. -/
  rep : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  /-- Intertwining linear operator $f : \mathcal{H} \to_{\mathbb{C}} \mathcal{H}$. -/
  op : H →ₗ[ℂ] H
  /-- Intertwining condition $\pi(P(a)) = P'(\pi(a))$. -/
  isRotaBaxterHom' : IsRotaBaxterNonUnitalStarAlgHom P P' rep
  /-- Matching condition: $P'$ matches $f$ on $\pi(A)$ at weight $w$. -/
  matchesOp' : MatchesOpOn w op (Set.range rep) P'

/-- Pointwise characterization of a Rota–Baxter $\ast$-representation in Definition 3.13:
$\{\pi, \mathcal{H}, f\}$ is a Rota–Baxter $\ast$-representation of $(A, P)$ into
$(B(\mathcal{H}), P')$ if and only if $\pi \circ P = P' \circ \pi$ and
$\pi(P(a))(f(h)) = f(\pi(P(a))(h)) + f(\pi(a)(f(h))) + w f(\pi(a)(h))$ for all $a \in A$ and
$h \in \mathcal{H}$. -/
theorem isRotaBaxterStarRep_iff_pointwise {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) :
    IsRotaBaxterStarRep w P P' π f ↔
      IsRotaBaxterNonUnitalStarAlgHom P P' π ∧
        ∀ (a : A) (h : H),
          π (P a) (f h) = f (π (P a) h) + f (π a (f h)) + w • f (π a h) := by
  rw [isRotaBaxterStarRep_iff]
  refine and_congr_right fun hhom ↦ ?_
  rw [isRotaBaxterNonUnitalStarAlgHom_iff] at hhom
  constructor
  · intro hmatch a h
    rw [matchesOpOn_iff] at hmatch
    have hm := hmatch (π a) ⟨a, rfl⟩ h
    rw [← hhom a] at hm
    exact hm
  · rintro hpt
    rw [matchesOpOn_iff]
    rintro _ ⟨a, rfl⟩ h
    rw [← hhom a]
    exact hpt a h

/-- Unital specialization of `IsRotaBaxterStarRep` for a unital $C^{\ast}$-algebra $A$ and
unital $\ast$-homomorphism $\pi : A \to^{\ast} B(\mathcal{H})$. -/
def IsRotaBaxterUnitalStarRep {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) : Prop :=
  IsRotaBaxterStarRep w P P' π.toNonUnitalStarAlgHom f

lemma isRotaBaxterUnitalStarRep_iff {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) :
    IsRotaBaxterUnitalStarRep w P P' π f ↔
      IsRotaBaxterStarAlgHom P P' π ∧ MatchesOpOn w f (Set.range π) P' := by
  rw [IsRotaBaxterUnitalStarRep, isRotaBaxterStarRep_iff,
    isRotaBaxterNonUnitalStarAlgHom_iff, isRotaBaxterStarAlgHom_iff]
  rfl

theorem isRotaBaxterUnitalStarRep_iff_pointwise {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : ℂ) (P : A →ₗ[ℂ] A) (P' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (f : H →ₗ[ℂ] H) :
    IsRotaBaxterUnitalStarRep w P P' π f ↔
      IsRotaBaxterStarAlgHom P P' π ∧
        ∀ (a : A) (h : H),
          π (P a) (f h) = f (π (P a) h) + f (π a (f h)) + w • f (π a h) := by
  rw [IsRotaBaxterUnitalStarRep, isRotaBaxterStarRep_iff_pointwise,
    isRotaBaxterNonUnitalStarAlgHom_iff, isRotaBaxterStarAlgHom_iff]
  rfl

end RotaBaxterStarRepDef

/-! ### Section 2: Block-Diagonal and Product Rota–Baxter Homomorphisms (Lemmas 3.14 & 3.15) -/

section EmbeddingAndProductHom

/-- Lemma 3.14: Let $p \in B(\mathcal{H})$ be a star projection and let $P'$ be
a weight-$-1$ Rota–Baxter operator on $B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})$. Then the
block-diagonal $\ast$-embedding $\iota : B(p\mathcal{H}) \times B(p^{\perp}\mathcal{H})
\to^{\ast} B(\mathcal{H})$ is a Rota–Baxter $C^{\ast}$-algebra homomorphism into
$(B(\mathcal{H}), \Psi(P'))$. -/
theorem blockDiagEmbed_isRotaBaxterStarAlgHom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (P' : RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p))) :
    have := completeSpace_projRange hp
    have := completeSpace_orthRange hp
    IsRotaBaxterStarAlgHom P'.toLinearMap
      (prodToMatchingProj hp P').1.toLinearMap (blockDiagEmbed hp) := by
  dsimp only
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  rw [isRotaBaxterStarAlgHom_iff]
  intro b
  rw [RotaBaxterOperator.toLinearMap_apply, RotaBaxterOperator.toLinearMap_apply,
    prodToMatchingProj_apply, blockDiagEmbed_apply, blockDiagEmbed_apply,
    block11_add, block11_embed11 hp, block11_embed22 hp, add_zero,
    block22_add, block22_embed11 hp, block22_embed22 hp, zero_add,
    block12_add, block12_embed11 hp, block12_embed22 hp, add_zero, embed12_zero, add_zero]

/-- Product of two $\mathbb{C}$-linear maps on product spaces. -/
def linearMapProdMap {E₁ E₂ F₁ F₂ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    [AddCommMonoid F₁] [AddCommMonoid F₂] [Module ℂ E₁] [Module ℂ E₂] [Module ℂ F₁] [Module ℂ F₂]
    (P₁ : E₁ →ₗ[ℂ] F₁) (P₂ : E₂ →ₗ[ℂ] F₂) : (E₁ × E₂) →ₗ[ℂ] (F₁ × F₂) where
  toFun x := (P₁ x.1, P₂ x.2)
  map_add' x y := by simp
  map_smul' c x := by simp

@[simp, grind =]
lemma linearMapProdMap_apply {E₁ E₂ F₁ F₂ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    [AddCommMonoid F₁] [AddCommMonoid F₂] [Module ℂ E₁] [Module ℂ E₂] [Module ℂ F₁] [Module ℂ F₂]
    (P₁ : E₁ →ₗ[ℂ] F₁) (P₂ : E₂ →ₗ[ℂ] F₂) (x : E₁ × E₂) :
    linearMapProdMap P₁ P₂ x = (P₁ x.1, P₂ x.2) := by rfl

/-- Product of two (not necessarily unital) $\ast$-homomorphisms
$\pi_1 \times \pi_2 : A_1 \times A'_1 \to^{\ast} A_2 \times A'_2$. -/
def nonUnitalStarAlgHomProdMap {A₁ A₂ A'₁ A'₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [NonUnitalCStarAlgebra A'₁] [NonUnitalCStarAlgebra A'₂]
    (π₁ : A₁ →⋆ₙₐ[ℂ] A₂) (π₂ : A'₁ →⋆ₙₐ[ℂ] A'₂) : (A₁ × A'₁) →⋆ₙₐ[ℂ] (A₂ × A'₂) where
  toFun x := (π₁ x.1, π₂ x.2)
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_smul' c x := by simp
  map_star' x := by ext <;> simp [map_star]

@[simp, grind =]
lemma nonUnitalStarAlgHomProdMap_apply {A₁ A₂ A'₁ A'₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [NonUnitalCStarAlgebra A'₁] [NonUnitalCStarAlgebra A'₂]
    (π₁ : A₁ →⋆ₙₐ[ℂ] A₂) (π₂ : A'₁ →⋆ₙₐ[ℂ] A'₂) (x : A₁ × A'₁) :
    nonUnitalStarAlgHomProdMap π₁ π₂ x = (π₁ x.1, π₂ x.2) := by rfl

/-- Lemma 3.15 (general non-unital case): If
$\pi_1 : (A_1, P_1) \to (A_2, P_2)$ and $\pi_2 : (A'_1, P'_1) \to (A'_2, P'_2)$ are
Rota–Baxter $C^{\ast}$-algebra homomorphisms, then
$\pi_1 \times \pi_2 : (A_1 \times A'_1, P_1 \times P'_1) \to (A_2 \times A'_2, P_2 \times P'_2)$
is a Rota–Baxter $C^{\ast}$-algebra homomorphism. -/
theorem nonUnitalStarAlgHomProd_isRotaBaxterNonUnitalStarAlgHom
    {A₁ A₂ A'₁ A'₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [NonUnitalCStarAlgebra A'₁] [NonUnitalCStarAlgebra A'₂]
    {P₁ : A₁ →ₗ[ℂ] A₁} {P₂ : A₂ →ₗ[ℂ] A₂} {P'₁ : A'₁ →ₗ[ℂ] A'₁} {P'₂ : A'₂ →ₗ[ℂ] A'₂}
    {π₁ : A₁ →⋆ₙₐ[ℂ] A₂} {π₂ : A'₁ →⋆ₙₐ[ℂ] A'₂}
    (h₁ : IsRotaBaxterNonUnitalStarAlgHom P₁ P₂ π₁)
    (h₂ : IsRotaBaxterNonUnitalStarAlgHom P'₁ P'₂ π₂) :
    IsRotaBaxterNonUnitalStarAlgHom (linearMapProdMap P₁ P'₁) (linearMapProdMap P₂ P'₂)
      (nonUnitalStarAlgHomProdMap π₁ π₂) := by
  rw [isRotaBaxterNonUnitalStarAlgHom_iff] at h₁ h₂ ⊢
  intro x
  simp only [nonUnitalStarAlgHomProdMap_apply, linearMapProdMap_apply, h₁ x.1, h₂ x.2]

/-- Product of two unital $\ast$-homomorphisms $\pi_1 \times \pi_2 : A_1 \times A'_1 \to^{\ast}
A_2 \times A'_2$. -/
def starAlgHomProdMap {A₁ A₂ A'₁ A'₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    [CStarAlgebra A'₁] [CStarAlgebra A'₂]
    (π₁ : A₁ →⋆ₐ[ℂ] A₂) (π₂ : A'₁ →⋆ₐ[ℂ] A'₂) : (A₁ × A'₁) →⋆ₐ[ℂ] (A₂ × A'₂) where
  toFun x := (π₁ x.1, π₂ x.2)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by ext <;> simp [Algebra.algebraMap_eq_smul_one]
  map_star' x := by ext <;> simp [map_star]

@[simp, grind =]
lemma starAlgHomProdMap_apply {A₁ A₂ A'₁ A'₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    [CStarAlgebra A'₁] [CStarAlgebra A'₂]
    (π₁ : A₁ →⋆ₐ[ℂ] A₂) (π₂ : A'₁ →⋆ₐ[ℂ] A'₂) (x : A₁ × A'₁) :
    starAlgHomProdMap π₁ π₂ x = (π₁ x.1, π₂ x.2) := by rfl

/-- Lemma 3.15 (unital specialization): If $\pi_1 : (A_1, P_1) \to (A_2, P_2)$
and $\pi_2 : (A'_1, P'_1) \to (A'_2, P'_2)$ are unital Rota–Baxter $C^{\ast}$-algebra
homomorphisms, then $\pi_1 \times \pi_2$ is a unital Rota–Baxter $C^{\ast}$-algebra
homomorphism. -/
theorem starAlgHomProd_isRotaBaxterStarAlgHom
    {A₁ A₂ A'₁ A'₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    [CStarAlgebra A'₁] [CStarAlgebra A'₂]
    {P₁ : A₁ →ₗ[ℂ] A₁} {P₂ : A₂ →ₗ[ℂ] A₂} {P'₁ : A'₁ →ₗ[ℂ] A'₁} {P'₂ : A'₂ →ₗ[ℂ] A'₂}
    {π₁ : A₁ →⋆ₐ[ℂ] A₂} {π₂ : A'₁ →⋆ₐ[ℂ] A'₂}
    (h₁ : IsRotaBaxterStarAlgHom P₁ P₂ π₁) (h₂ : IsRotaBaxterStarAlgHom P'₁ P'₂ π₂) :
    IsRotaBaxterStarAlgHom (linearMapProdMap P₁ P'₁) (linearMapProdMap P₂ P'₂)
      (starAlgHomProdMap π₁ π₂) := by
  rw [isRotaBaxterStarAlgHom_iff] at h₁ h₂ ⊢
  intro x
  simp only [starAlgHomProdMap_apply, linearMapProdMap_apply, h₁ x.1, h₂ x.2]

end EmbeddingAndProductHom

/-! ### Section 3: Direct-Sum Characterization (Theorem 3.16) -/

section DirectSumRepresentation

variable (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Left canonical inclusion $\mathcal{H}_1 \toL[\mathbb{C}] \mathcal{H}_1 \oplus_2
\mathcal{H}_2$. -/
noncomputable def inlProdL2 : H₁ →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ H₁ H₂

/-- Right canonical inclusion $\mathcal{H}_2 \toL[\mathbb{C}] \mathcal{H}_1 \oplus_2
\mathcal{H}_2$. -/
noncomputable def inrProdL2 : H₂ →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ H₁ H₂

/-- First coordinate projection $\mathcal{H}_1 \oplus_2 \mathcal{H}_2 \toL[\mathbb{C}]
\mathcal{H}_1$. -/
noncomputable def fstProdL2 : WithLp 2 (H₁ × H₂) →L[ℂ] H₁ :=
  ContinuousLinearMap.fst ℂ H₁ H₂ ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap

/-- Second coordinate projection $\mathcal{H}_1 \oplus_2 \mathcal{H}_2 \toL[\mathbb{C}]
\mathcal{H}_2$. -/
noncomputable def sndProdL2 : WithLp 2 (H₁ × H₂) →L[ℂ] H₂ :=
  ContinuousLinearMap.snd ℂ H₁ H₂ ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap

/-- Orthogonal projection $p(h_1, h_2) = (h_1, 0)$ of $\mathcal{H}_1 \oplus_2 \mathcal{H}_2$
onto $\mathcal{H}_1$. -/
noncomputable def fstProjProdL2 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂) :=
  inlProdL2 H₁ H₂ ∘L fstProdL2 H₁ H₂

@[simp] lemma fstProdL2_inlProdL2 (x : H₁) : fstProdL2 H₁ H₂ (inlProdL2 H₁ H₂ x) = x := by rfl
@[simp] lemma fstProdL2_inrProdL2 (y : H₂) : fstProdL2 H₁ H₂ (inrProdL2 H₁ H₂ y) = 0 := by rfl
@[simp] lemma sndProdL2_inlProdL2 (x : H₁) : sndProdL2 H₁ H₂ (inlProdL2 H₁ H₂ x) = 0 := by rfl
@[simp] lemma sndProdL2_inrProdL2 (y : H₂) : sndProdL2 H₁ H₂ (inrProdL2 H₁ H₂ y) = y := by rfl

@[simp] lemma fstProdL2_fstProjProdL2 (h : WithLp 2 (H₁ × H₂)) :
    fstProdL2 H₁ H₂ (fstProjProdL2 H₁ H₂ h) = fstProdL2 H₁ H₂ h := by rfl

@[simp] lemma sndProdL2_fstProjProdL2 (h : WithLp 2 (H₁ × H₂)) :
    sndProdL2 H₁ H₂ (fstProjProdL2 H₁ H₂ h) = 0 := by rfl

lemma prodL2_decomp (h : WithLp 2 (H₁ × H₂)) :
    inlProdL2 H₁ H₂ (fstProdL2 H₁ H₂ h) + inrProdL2 H₁ H₂ (sndProdL2 H₁ H₂ h) = h := by
  apply WithLp.ofLp_injective
  ext <;> simp [inlProdL2, inrProdL2, fstProdL2, sndProdL2]

/-- `fstProjProdL2 H₁ H₂` is an orthogonal projection ($p^2 = p = p^{\ast}$). -/
theorem isStarProjection_fstProjProdL2 [CompleteSpace H₁] [CompleteSpace H₂] :
    IsStarProjection (fstProjProdL2 H₁ H₂) := by
  refine ⟨?_, ?_⟩
  · ext h
    apply WithLp.ofLp_injective
    ext <;> simp [fstProjProdL2, inlProdL2, fstProdL2]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [WithLp.prod_inner_apply]
    change ⟪x.fst, y.fst⟫_ℂ + ⟪(0 : H₂), y.snd⟫_ℂ =
      ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, (0 : H₂)⟫_ℂ
    simp

/-- Top-left block extraction $B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2) \to_{\mathbb{C}}
B(\mathcal{H}_1)$. -/
noncomputable def extractH1ProdL2 :
    (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) →ₗ[ℂ] (H₁ →L[ℂ] H₁) where
  toFun T := fstProdL2 H₁ H₂ ∘L T ∘L inlProdL2 H₁ H₂
  map_add' T S := by ext x; simp
  map_smul' c T := by ext x; simp

/-- Bottom-right block extraction $B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2) \to_{\mathbb{C}}
B(\mathcal{H}_2)$. -/
noncomputable def extractH2ProdL2 :
    (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) →ₗ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := sndProdL2 H₁ H₂ ∘L T ∘L inrProdL2 H₁ H₂
  map_add' T S := by ext y; simp
  map_smul' c T := by ext y; simp

/-- Top-right block extraction $B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2) \to_{\mathbb{C}}
B(\mathcal{H}_2, \mathcal{H}_1)$. -/
noncomputable def extractOff12ProdL2 :
    (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) →ₗ[ℂ] (H₂ →L[ℂ] H₁) where
  toFun T := fstProdL2 H₁ H₂ ∘L T ∘L inrProdL2 H₁ H₂
  map_add' T S := by ext y; simp
  map_smul' c T := by ext y; simp

/-- Weight-$-1$ Rota–Baxter operator $P'$ on $B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2)$ induced by
$P'_1 \times P'_2$ on $B(\mathcal{H}_1) \times B(\mathcal{H}_2)$ via Theorem 3.6 and
Lemma 3.8:
$P'\begin{bmatrix} T_{11} & T_{12} \\ T_{21} & T_{22} \end{bmatrix} =
\begin{bmatrix} P'_1(T_{11}) & T_{12} \\ 0 & P'_2(T_{22}) \end{bmatrix}$. -/
noncomputable def prodL2MatchingOpLinear
    (P'₁ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₁ →L[ℂ] H₁))
    (P'₂ : (H₂ →L[ℂ] H₂) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) →ₗ[ℂ]
      (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) where
  toFun T :=
    inlProdL2 H₁ H₂ ∘L P'₁ (extractH1ProdL2 H₁ H₂ T) ∘L fstProdL2 H₁ H₂ +
    inrProdL2 H₁ H₂ ∘L P'₂ (extractH2ProdL2 H₁ H₂ T) ∘L sndProdL2 H₁ H₂ +
    inlProdL2 H₁ H₂ ∘L extractOff12ProdL2 H₁ H₂ T ∘L sndProdL2 H₁ H₂
  map_add' T S := by
    simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel
  map_smul' c T := by
    simp only [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_add]

/-- `prodL2MatchingOpLinear P'₁ P'₂` is a Rota–Baxter operator of weight $-1$ on
$B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2)$ whenever $P'_1$ and $P'_2$ have weight $-1$. -/
theorem isRotaBaxterOperator_prodL2MatchingOpLinear
    {P'₁ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₁ →L[ℂ] H₁)}
    {P'₂ : (H₂ →L[ℂ] H₂) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (hP'₁ : IsRotaBaxterOperator (-1 : ℂ) P'₁)
    (hP'₂ : IsRotaBaxterOperator (-1 : ℂ) P'₂) :
    IsRotaBaxterOperator (-1 : ℂ) (prodL2MatchingOpLinear H₁ H₂ P'₁ P'₂) := by
  intro T S
  set Q := prodL2MatchingOpLinear H₁ H₂ P'₁ P'₂
  have h11 : ∀ U, extractH1ProdL2 H₁ H₂ (Q U) = P'₁ (extractH1ProdL2 H₁ H₂ U) := fun U ↦ by
    ext x; simp [Q, prodL2MatchingOpLinear, extractH1ProdL2]
  have h22 : ∀ U, extractH2ProdL2 H₁ H₂ (Q U) = P'₂ (extractH2ProdL2 H₁ H₂ U) := fun U ↦ by
    ext y; simp [Q, prodL2MatchingOpLinear, extractH2ProdL2]
  have h12 : ∀ U, extractOff12ProdL2 H₁ H₂ (Q U) = extractOff12ProdL2 H₁ H₂ U := fun U ↦ by
    ext y; simp [Q, prodL2MatchingOpLinear, extractOff12ProdL2]
  have hmul11 : ∀ U V, extractH1ProdL2 H₁ H₂ (U * V) =
      extractH1ProdL2 H₁ H₂ U * extractH1ProdL2 H₁ H₂ V +
      extractOff12ProdL2 H₁ H₂ U ∘L (sndProdL2 H₁ H₂ ∘L V ∘L inlProdL2 H₁ H₂) := fun U V ↦ by
    ext x
    simp only [extractH1ProdL2, extractOff12ProdL2, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp, add_apply]
    conv_lhs => rw [← prodL2_decomp H₁ H₂ (V (inlProdL2 H₁ H₂ x)), map_add, map_add]
  have hmul22 : ∀ U V, extractH2ProdL2 H₁ H₂ (U * V) =
      (sndProdL2 H₁ H₂ ∘L U ∘L inlProdL2 H₁ H₂) ∘L extractOff12ProdL2 H₁ H₂ V +
      extractH2ProdL2 H₁ H₂ U * extractH2ProdL2 H₁ H₂ V := fun U V ↦ by
    ext y
    simp only [extractH2ProdL2, extractOff12ProdL2, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp, add_apply]
    conv_lhs => rw [← prodL2_decomp H₁ H₂ (V (inrProdL2 H₁ H₂ y)), map_add, map_add]
  have hmul12 : ∀ U V, extractOff12ProdL2 H₁ H₂ (U * V) =
      extractH1ProdL2 H₁ H₂ U ∘L extractOff12ProdL2 H₁ H₂ V +
      extractOff12ProdL2 H₁ H₂ U ∘L extractH2ProdL2 H₁ H₂ V := fun U V ↦ by
    ext y
    simp only [extractH1ProdL2, extractH2ProdL2, extractOff12ProdL2, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, add_apply]
    conv_lhs => rw [← prodL2_decomp H₁ H₂ (V (inrProdL2 H₁ H₂ y)), map_add, map_add]
  have h21_Q : ∀ U, sndProdL2 H₁ H₂ ∘L Q U ∘L inlProdL2 H₁ H₂ = 0 := fun U ↦ by
    ext x; simp [Q, prodL2MatchingOpLinear]
  have hrb1 := hP'₁ (extractH1ProdL2 H₁ H₂ T) (extractH1ProdL2 H₁ H₂ S)
  have hrb2 := hP'₂ (extractH2ProdL2 H₁ H₂ T) (extractH2ProdL2 H₁ H₂ S)
  have heq1 : extractH1ProdL2 H₁ H₂ (Q T * S + T * Q S + (-1 : ℂ) • (T * S)) =
      P'₁ (extractH1ProdL2 H₁ H₂ T) * extractH1ProdL2 H₁ H₂ S +
      extractH1ProdL2 H₁ H₂ T * P'₁ (extractH1ProdL2 H₁ H₂ S) +
      (-1 : ℂ) • (extractH1ProdL2 H₁ H₂ T * extractH1ProdL2 H₁ H₂ S) := by
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul, hmul11, hmul11, hmul11,
      h11 T, h11 S, h12 T, h21_Q]
    simp only [ContinuousLinearMap.comp_zero, add_zero, neg_one_smul, ← sub_eq_add_neg]
    abel
  have heq2 : extractH2ProdL2 H₁ H₂ (Q T * S + T * Q S + (-1 : ℂ) • (T * S)) =
      P'₂ (extractH2ProdL2 H₁ H₂ T) * extractH2ProdL2 H₁ H₂ S +
      extractH2ProdL2 H₁ H₂ T * P'₂ (extractH2ProdL2 H₁ H₂ S) +
      (-1 : ℂ) • (extractH2ProdL2 H₁ H₂ T * extractH2ProdL2 H₁ H₂ S) := by
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul, hmul22, hmul22, hmul22,
      h22 T, h22 S, h12 S, h21_Q]
    ext y
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, neg_one_smul, neg_apply, zero_add]
    abel
  have heq12 : extractOff12ProdL2 H₁ H₂ (Q T * S + T * Q S + (-1 : ℂ) • (T * S)) =
      P'₁ (extractH1ProdL2 H₁ H₂ T) ∘L extractOff12ProdL2 H₁ H₂ S +
      extractOff12ProdL2 H₁ H₂ T ∘L P'₂ (extractH2ProdL2 H₁ H₂ S) := by
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_smul, hmul12, hmul12, hmul12,
      h11, h12 S, h12 T, h22]
    ext y
    simp only [add_apply, ContinuousLinearMap.comp_apply, neg_one_smul, neg_apply]
    abel
  ext h
  have hL : (Q T * Q S) h =
      inlProdL2 H₁ H₂ ((P'₁ (extractH1ProdL2 H₁ H₂ T) * P'₁ (extractH1ProdL2 H₁ H₂ S))
        (fstProdL2 H₁ H₂ h) +
        (P'₁ (extractH1ProdL2 H₁ H₂ T) ∘L extractOff12ProdL2 H₁ H₂ S +
          extractOff12ProdL2 H₁ H₂ T ∘L P'₂ (extractH2ProdL2 H₁ H₂ S)) (sndProdL2 H₁ H₂ h)) +
      inrProdL2 H₁ H₂ ((P'₂ (extractH2ProdL2 H₁ H₂ T) * P'₂ (extractH2ProdL2 H₁ H₂ S))
        (sndProdL2 H₁ H₂ h)) := by
    apply WithLp.ofLp_injective
    ext
    · suffices (P'₁ (extractH1ProdL2 H₁ H₂ T)) ((P'₁ (extractH1ProdL2 H₁ H₂ S)) h.fst +
          (extractOff12ProdL2 H₁ H₂ S) h.snd) +
          (extractOff12ProdL2 H₁ H₂ T) ((P'₂ (extractH2ProdL2 H₁ H₂ S)) h.snd) =
          (P'₁ (extractH1ProdL2 H₁ H₂ T)) ((P'₁ (extractH1ProdL2 H₁ H₂ S)) h.fst) +
          ((P'₁ (extractH1ProdL2 H₁ H₂ T)) ((extractOff12ProdL2 H₁ H₂ S) h.snd) +
            (extractOff12ProdL2 H₁ H₂ T) ((P'₂ (extractH2ProdL2 H₁ H₂ S)) h.snd)) by
        simpa [Q, prodL2MatchingOpLinear, inlProdL2, inrProdL2, fstProdL2, sndProdL2]
      rw [map_add, add_assoc]
    · simp [Q, prodL2MatchingOpLinear, inlProdL2, inrProdL2, fstProdL2, sndProdL2]
  have hR : Q (Q T * S + T * Q S + (-1 : ℂ) • (T * S)) h =
      inlProdL2 H₁ H₂ ((P'₁ (extractH1ProdL2 H₁ H₂ T) * P'₁ (extractH1ProdL2 H₁ H₂ S))
        (fstProdL2 H₁ H₂ h) +
        (P'₁ (extractH1ProdL2 H₁ H₂ T) ∘L extractOff12ProdL2 H₁ H₂ S +
          extractOff12ProdL2 H₁ H₂ T ∘L P'₂ (extractH2ProdL2 H₁ H₂ S)) (sndProdL2 H₁ H₂ h)) +
      inrProdL2 H₁ H₂ ((P'₂ (extractH2ProdL2 H₁ H₂ T) * P'₂ (extractH2ProdL2 H₁ H₂ S))
        (sndProdL2 H₁ H₂ h)) := by
    have hQdef : Q (Q T * S + T * Q S + (-1 : ℂ) • (T * S)) =
        inlProdL2 H₁ H₂ ∘L P'₁ (extractH1ProdL2 H₁ H₂ (Q T * S + T * Q S + (-1 : ℂ) • (T * S))) ∘L
          fstProdL2 H₁ H₂ +
        inrProdL2 H₁ H₂ ∘L P'₂ (extractH2ProdL2 H₁ H₂ (Q T * S + T * Q S + (-1 : ℂ) • (T * S))) ∘L
          sndProdL2 H₁ H₂ +
        inlProdL2 H₁ H₂ ∘L extractOff12ProdL2 H₁ H₂ (Q T * S + T * Q S + (-1 : ℂ) • (T * S)) ∘L
          sndProdL2 H₁ H₂ := rfl
    rw [hQdef, heq1, ← hrb1, heq2, ← hrb2, heq12]
    apply WithLp.ofLp_injective
    ext <;> simp [inlProdL2, inrProdL2]
  rw [hL, hR]

/-- `prodL2MatchingOpLinear P'₁ P'₂` matches `fstProjProdL2 H₁ H₂` on
$B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2)$ at weight $-1$. -/
theorem matchesProj_prodL2MatchingOpLinear
    (P'₁ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₁ →L[ℂ] H₁))
    (P'₂ : (H₂ →L[ℂ] H₂) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    MatchesOp (-1) (fstProjProdL2 H₁ H₂).toLinearMap (prodL2MatchingOpLinear H₁ H₂ P'₁ P'₂) := by
  rw [matchesOp_iff]
  intro T h
  apply WithLp.ofLp_injective
  ext
  · suffices (P'₁ (extractH1ProdL2 H₁ H₂ T)) h.fst + (T (WithLp.toLp 2 (0, 0))).fst =
        (P'₁ (extractH1ProdL2 H₁ H₂ T)) h.fst + (T (WithLp.toLp 2 (0, h.snd))).fst +
          (T (WithLp.toLp 2 (h.fst, 0))).fst + -(T h).fst by
      simpa [prodL2MatchingOpLinear, fstProjProdL2, inlProdL2, inrProdL2, fstProdL2, sndProdL2,
        extractH1ProdL2, extractH2ProdL2, extractOff12ProdL2]
    have h00 : WithLp.toLp 2 ((0 : H₁), (0 : H₂)) = 0 := rfl
    have h0fst : ((0 : WithLp 2 (H₁ × H₂)).fst) = 0 := rfl
    have hT := congr_arg (fun v : WithLp 2 (H₁ × H₂) ↦ (T v).fst) (prodL2_decomp H₁ H₂ h)
    rw [map_add] at hT
    change (T (WithLp.toLp 2 (h.fst, 0))).fst + (T (WithLp.toLp 2 (0, h.snd))).fst =
      (T h).fst at hT
    rw [h00, map_zero, h0fst, add_zero, ← hT]
    abel
  · simp [prodL2MatchingOpLinear, fstProjProdL2, inlProdL2, inrProdL2, fstProdL2, sndProdL2]

@[simp] lemma extractH1ProdL2_one :
    extractH1ProdL2 H₁ H₂ (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) = 1 := by
  ext x; simp [extractH1ProdL2, inlProdL2, fstProdL2]

@[simp] lemma extractH2ProdL2_one :
    extractH2ProdL2 H₁ H₂ (1 : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) = 1 := by
  ext y; simp [extractH2ProdL2, inrProdL2, sndProdL2]

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Corner $\ast$-embedding $B(\mathcal{H}_1) \to^{\ast} B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2)$,
$T_1 \mapsto \mathrm{diag}(T_1, 0)$. -/
noncomputable def embedH1ProdL2 :
    (H₁ →L[ℂ] H₁) →⋆ₙₐ[ℂ] (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) where
  toFun T₁ := inlProdL2 H₁ H₂ ∘L T₁ ∘L fstProdL2 H₁ H₂
  map_mul' T₁ S₁ := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inlProdL2, fstProdL2]
  map_zero' := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inlProdL2, fstProdL2]
  map_add' T₁ S₁ := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inlProdL2, fstProdL2]
  map_smul' c T₁ := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inlProdL2, fstProdL2]
  map_star' T₁ := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    simp only [WithLp.prod_inner_apply]
    change ⟪y.fst, T₁.adjoint x.fst⟫_ℂ + ⟪y.snd, (0 : H₂)⟫_ℂ =
      ⟪T₁ y.fst, x.fst⟫_ℂ + ⟪(0 : H₂), x.snd⟫_ℂ
    simp [ContinuousLinearMap.adjoint_inner_right]

/-- Corner $\ast$-embedding $B(\mathcal{H}_2) \to^{\ast} B(\mathcal{H}_1 \oplus_2 \mathcal{H}_2)$,
$T_2 \mapsto \mathrm{diag}(0, T_2)$. -/
noncomputable def embedH2ProdL2 :
    (H₂ →L[ℂ] H₂) →⋆ₙₐ[ℂ] (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) where
  toFun T₂ := inrProdL2 H₁ H₂ ∘L T₂ ∘L sndProdL2 H₁ H₂
  map_mul' T₂ S₂ := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inrProdL2, sndProdL2]
  map_zero' := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inrProdL2, sndProdL2]
  map_add' T₂ S₂ := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inrProdL2, sndProdL2]
  map_smul' c T₂ := by ext h; apply WithLp.ofLp_injective; ext <;> simp [inrProdL2, sndProdL2]
  map_star' T₂ := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    simp only [WithLp.prod_inner_apply]
    change ⟪y.fst, (0 : H₁)⟫_ℂ + ⟪y.snd, T₂.adjoint x.snd⟫_ℂ =
      ⟪(0 : H₁), x.fst⟫_ℂ + ⟪T₂ y.snd, x.snd⟫_ℂ
    simp [ContinuousLinearMap.adjoint_inner_right]

@[simp] lemma embedH1ProdL2_apply_fst (T₁ : H₁ →L[ℂ] H₁) (h : WithLp 2 (H₁ × H₂)) :
    (embedH1ProdL2 H₁ H₂ T₁ h).fst = T₁ h.fst := by
  simp [embedH1ProdL2, inlProdL2, fstProdL2]

@[simp] lemma embedH1ProdL2_apply_snd (T₁ : H₁ →L[ℂ] H₁) (h : WithLp 2 (H₁ × H₂)) :
    (embedH1ProdL2 H₁ H₂ T₁ h).snd = 0 := by
  simp [embedH1ProdL2, inlProdL2, fstProdL2]

@[simp] lemma embedH2ProdL2_apply_fst (T₂ : H₂ →L[ℂ] H₂) (h : WithLp 2 (H₁ × H₂)) :
    (embedH2ProdL2 H₁ H₂ T₂ h).fst = 0 := by
  simp [embedH2ProdL2, inrProdL2, sndProdL2]

@[simp] lemma embedH2ProdL2_apply_snd (T₂ : H₂ →L[ℂ] H₂) (h : WithLp 2 (H₁ × H₂)) :
    (embedH2ProdL2 H₁ H₂ T₂ h).snd = T₂ h.snd := by
  simp [embedH2ProdL2, inrProdL2, sndProdL2]

@[simp] lemma extractH1ProdL2_embedH1ProdL2 (T₁ : H₁ →L[ℂ] H₁) :
    extractH1ProdL2 H₁ H₂ (embedH1ProdL2 H₁ H₂ T₁) = T₁ := by
  ext x; simp [extractH1ProdL2, inlProdL2, fstProdL2]

@[simp] lemma extractH2ProdL2_embedH2ProdL2 (T₂ : H₂ →L[ℂ] H₂) :
    extractH2ProdL2 H₁ H₂ (embedH2ProdL2 H₁ H₂ T₂) = T₂ := by
  ext y; simp [extractH2ProdL2, inrProdL2, sndProdL2]

@[simp] lemma extractH1ProdL2_embedH2ProdL2 (T₂ : H₂ →L[ℂ] H₂) :
    extractH1ProdL2 H₁ H₂ (embedH2ProdL2 H₁ H₂ T₂) = 0 := by
  ext x; simp [extractH1ProdL2, inlProdL2, fstProdL2]

@[simp] lemma extractH2ProdL2_embedH1ProdL2 (T₁ : H₁ →L[ℂ] H₁) :
    extractH2ProdL2 H₁ H₂ (embedH1ProdL2 H₁ H₂ T₁) = 0 := by
  ext y; simp [extractH2ProdL2, inrProdL2, sndProdL2]

@[simp] lemma extractOff12ProdL2_embedH1ProdL2 (T₁ : H₁ →L[ℂ] H₁) :
    extractOff12ProdL2 H₁ H₂ (embedH1ProdL2 H₁ H₂ T₁) = 0 := by
  ext y; simp [extractOff12ProdL2, inrProdL2, fstProdL2]

@[simp] lemma extractOff12ProdL2_embedH2ProdL2 (T₂ : H₂ →L[ℂ] H₂) :
    extractOff12ProdL2 H₁ H₂ (embedH2ProdL2 H₁ H₂ T₂) = 0 := by
  ext y; simp [extractOff12ProdL2, inrProdL2, fstProdL2]

/-- Theorem 3.16: Let $\mathcal{H}_1, \mathcal{H}_2$ be Hilbert spaces,
$\mathcal{H} = \mathcal{H}_1 \oplus_2 \mathcal{H}_2$, $p$ the orthogonal projection of
$\mathcal{H}$ onto $\mathcal{H}_1$, $P'_i$ weight-$-1$ Rota–Baxter operators on
$B(\mathcal{H}_i)$, $P'$ the induced weight-$-1$ Rota–Baxter operator on $B(\mathcal{H})$
matching $p$, and $(A_i, P_i)$ (not necessarily unital) Rota–Baxter $C^{\ast}$-algebras
($i = 1, 2$). Then:
(a) there exist Rota–Baxter $\ast$-representations $\{\pi_i, \mathcal{H}_i,
\mathrm{id}_{\mathcal{H}_i}\}$ of $(A_i, P_i)$ into $(B(\mathcal{H}_i), P'_i)$ for $i = 1, 2$,
if and only if
(b) there exists a Rota–Baxter $\ast$-representation $\{\pi, \mathcal{H}, p\}$ of
$(A_1 \times A_2, P_1 \times P_2)$ into $(B(\mathcal{H}), P')$ such that
$\pi(a_1, 0) \in B(\mathcal{H}_1)$ and $\pi(0, a_2) \in B(\mathcal{H}_2)$ for all
$a_1 \in A_1, a_2 \in A_2$. -/
theorem rotaBaxterStarRep_prod_iff_exists_factors
    {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (P₁ : RotaBaxterOperator (-1 : ℂ) A₁) (P₂ : RotaBaxterOperator (-1 : ℂ) A₂)
    (P'₁ : RotaBaxterOperator (-1 : ℂ) (H₁ →L[ℂ] H₁))
    (P'₂ : RotaBaxterOperator (-1 : ℂ) (H₂ →L[ℂ] H₂)) :
    (∃ (π₁ : A₁ →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A₂ →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
      IsRotaBaxterStarRep (-1) P₁.toLinearMap P'₁.toLinearMap π₁ LinearMap.id ∧
      IsRotaBaxterStarRep (-1) P₂.toLinearMap P'₂.toLinearMap π₂ LinearMap.id) ↔
    (∃ π : (A₁ × A₂) →⋆ₙₐ[ℂ] (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)),
      IsRotaBaxterStarRep (-1)
        (linearMapProdMap P₁.toLinearMap P₂.toLinearMap)
        (prodL2MatchingOpLinear H₁ H₂ P'₁.toLinearMap P'₂.toLinearMap)
        π (fstProjProdL2 H₁ H₂).toLinearMap ∧
      (∀ a₁ : A₁, π (a₁, 0) ∈ Set.range (embedH1ProdL2 H₁ H₂)) ∧
      (∀ a₂ : A₂, π (0, a₂) ∈ Set.range (embedH2ProdL2 H₁ H₂))) := by
  constructor
  · rintro ⟨π₁, π₂, ⟨hhom₁, _⟩, ⟨hhom₂, _⟩⟩
    rw [isRotaBaxterNonUnitalStarAlgHom_iff] at hhom₁ hhom₂
    let π : (A₁ × A₂) →⋆ₙₐ[ℂ] (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :=
      { toFun := fun a ↦ embedH1ProdL2 H₁ H₂ (π₁ a.1) + embedH2ProdL2 H₁ H₂ (π₂ a.2)
        map_mul' := fun a b ↦ by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_zero' := by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_add' := fun a b ↦ by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_smul' := fun c a ↦ by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_star' := fun a ↦ by
          simp only [Prod.fst_star, Prod.snd_star, star_add, ← map_star] }
    refine ⟨π, ⟨?_, (matchesProj_prodL2MatchingOpLinear H₁ H₂
        P'₁.toLinearMap P'₂.toLinearMap).matchesOpOn _⟩, ?_, ?_⟩
    · rw [isRotaBaxterNonUnitalStarAlgHom_iff]
      intro a
      ext h
      apply WithLp.ofLp_injective
      ext
      · suffices (π₁ (P₁ a.1)) h.fst = (P'₁ (π₁ a.1)) h.fst by
          simpa [π, prodL2MatchingOpLinear, inlProdL2, inrProdL2, fstProdL2, sndProdL2]
        exact congr_arg (fun T : H₁ →L[ℂ] H₁ ↦ T h.fst) (hhom₁ a.1)
      · suffices (π₂ (P₂ a.2)) h.snd = (P'₂ (π₂ a.2)) h.snd by
          simpa [π, prodL2MatchingOpLinear, inlProdL2, inrProdL2, fstProdL2, sndProdL2]
        exact congr_arg (fun T : H₂ →L[ℂ] H₂ ↦ T h.snd) (hhom₂ a.2)
    · intro a₁
      refine ⟨π₁ a₁, ?_⟩
      ext h; apply WithLp.ofLp_injective; ext <;> simp [π]
    · intro a₂
      refine ⟨π₂ a₂, ?_⟩
      ext h; apply WithLp.ofLp_injective; ext <;> simp [π]
  · rintro ⟨π, ⟨hhom, _⟩, hrange₁, hrange₂⟩
    rw [isRotaBaxterNonUnitalStarAlgHom_iff] at hhom
    have hπ10 : ∀ a₁ : A₁,
        π (a₁, 0) = embedH1ProdL2 H₁ H₂ (extractH1ProdL2 H₁ H₂ (π (a₁, 0))) := by
      intro a₁
      obtain ⟨T₁, hT₁⟩ := hrange₁ a₁
      rw [← hT₁, extractH1ProdL2_embedH1ProdL2]
    have hπ02 : ∀ a₂ : A₂,
        π (0, a₂) = embedH2ProdL2 H₁ H₂ (extractH2ProdL2 H₁ H₂ (π (0, a₂))) := by
      intro a₂
      obtain ⟨T₂, hT₂⟩ := hrange₂ a₂
      rw [← hT₂, extractH2ProdL2_embedH2ProdL2]
    let π₁ : A₁ →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁) :=
      { toFun := fun a₁ ↦ extractH1ProdL2 H₁ H₂ (π (a₁, 0))
        map_mul' := fun a₁ b₁ ↦ by
          have hm : π (a₁ * b₁, 0) = π (a₁, 0) * π (b₁, 0) := by
            rw [← map_mul]; congr 1; ext <;> simp
          conv_lhs => rw [hm, hπ10 a₁, hπ10 b₁, ← map_mul, extractH1ProdL2_embedH1ProdL2]
        map_zero' := by
          have h0 : ((0 : A₁), (0 : A₂)) = 0 := rfl
          rw [h0, map_zero, map_zero]
        map_add' := fun a₁ b₁ ↦ by
          have ha : (a₁ + b₁, (0 : A₂)) = (a₁, 0) + (b₁, 0) := by ext <;> simp
          rw [ha, map_add, map_add]
        map_smul' := fun r a₁ ↦ by
          have hr : (r • a₁, (0 : A₂)) = r • (a₁, 0) := by ext <;> simp
          rw [hr, map_smul, map_smul]; rfl
        map_star' := fun a₁ ↦ by
          have hs : (star a₁, (0 : A₂)) = star (a₁, 0) := by ext <;> simp
          conv_lhs => rw [hs, map_star, hπ10 a₁, ← map_star, extractH1ProdL2_embedH1ProdL2] }
    let π₂ : A₂ →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂) :=
      { toFun := fun a₂ ↦ extractH2ProdL2 H₁ H₂ (π (0, a₂))
        map_mul' := fun a₂ b₂ ↦ by
          have hm : π (0, a₂ * b₂) = π (0, a₂) * π (0, b₂) := by
            rw [← map_mul]; congr 1; ext <;> simp
          conv_lhs => rw [hm, hπ02 a₂, hπ02 b₂, ← map_mul, extractH2ProdL2_embedH2ProdL2]
        map_zero' := by
          have h0 : ((0 : A₁), (0 : A₂)) = 0 := rfl
          rw [h0, map_zero, map_zero]
        map_add' := fun a₂ b₂ ↦ by
          have ha : ((0 : A₁), a₂ + b₂) = (0, a₂) + (0, b₂) := by ext <;> simp
          rw [ha, map_add, map_add]
        map_smul' := fun r a₂ ↦ by
          have hr : ((0 : A₁), r • a₂) = r • (0, a₂) := by ext <;> simp
          rw [hr, map_smul, map_smul]; rfl
        map_star' := fun a₂ ↦ by
          have hs : ((0 : A₁), star a₂) = star (0, a₂) := by ext <;> simp
          conv_lhs => rw [hs, map_star, hπ02 a₂, ← map_star, extractH2ProdL2_embedH2ProdL2] }
    refine ⟨π₁, π₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [isRotaBaxterNonUnitalStarAlgHom_iff]
      intro a₁
      have h := hhom (a₁, 0)
      simp only [linearMapProdMap_apply, map_zero] at h
      have h1 := congr_arg (extractH1ProdL2 H₁ H₂) h
      ext x
      have hx := congr_arg (fun T : H₁ →L[ℂ] H₁ ↦ T x) h1
      simpa [π₁, prodL2MatchingOpLinear, extractH1ProdL2] using hx
    · rw [matchesOpOn_iff]
      rintro _ ⟨a₁, rfl⟩ x
      simp
    · rw [isRotaBaxterNonUnitalStarAlgHom_iff]
      intro a₂
      have h := hhom (0, a₂)
      simp only [linearMapProdMap_apply, map_zero] at h
      have h2 := congr_arg (extractH2ProdL2 H₁ H₂) h
      ext y
      have hy := congr_arg (fun T : H₂ →L[ℂ] H₂ ↦ T y) h2
      simpa [π₂, prodL2MatchingOpLinear, extractH2ProdL2] using hy
    · rw [matchesOpOn_iff]
      rintro _ ⟨a₂, rfl⟩ y
      simp

/-- Unital specialization of Theorem 3.16 (`rotaBaxterStarRep_prod_iff_exists_factors`) for
unital $C^{\ast}$-algebras $A_1, A_2$ and unital $\ast$-representations. -/
theorem rotaBaxterUnitalStarRep_prod_iff_exists_factors
    {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (P₁ : RotaBaxterOperator (-1 : ℂ) A₁) (P₂ : RotaBaxterOperator (-1 : ℂ) A₂)
    (P'₁ : RotaBaxterOperator (-1 : ℂ) (H₁ →L[ℂ] H₁))
    (P'₂ : RotaBaxterOperator (-1 : ℂ) (H₂ →L[ℂ] H₂)) :
    (∃ (π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)),
      IsRotaBaxterUnitalStarRep (-1) P₁.toLinearMap P'₁.toLinearMap π₁ LinearMap.id ∧
      IsRotaBaxterUnitalStarRep (-1) P₂.toLinearMap P'₂.toLinearMap π₂ LinearMap.id) ↔
    (∃ π : (A₁ × A₂) →⋆ₐ[ℂ] (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)),
      IsRotaBaxterUnitalStarRep (-1)
        (linearMapProdMap P₁.toLinearMap P₂.toLinearMap)
        (prodL2MatchingOpLinear H₁ H₂ P'₁.toLinearMap P'₂.toLinearMap)
        π (fstProjProdL2 H₁ H₂).toLinearMap ∧
      (∀ a₁ : A₁, π (a₁, 0) ∈ Set.range (embedH1ProdL2 H₁ H₂)) ∧
      (∀ a₂ : A₂, π (0, a₂) ∈ Set.range (embedH2ProdL2 H₁ H₂))) := by
  constructor
  · rintro ⟨π₁, π₂, ⟨hhom₁, _⟩, ⟨hhom₂, _⟩⟩
    rw [isRotaBaxterNonUnitalStarAlgHom_iff] at hhom₁ hhom₂
    let π : (A₁ × A₂) →⋆ₐ[ℂ] (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) :=
      { toFun := fun a ↦ embedH1ProdL2 H₁ H₂ (π₁ a.1) + embedH2ProdL2 H₁ H₂ (π₂ a.2)
        map_one' := by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_mul' := fun a b ↦ by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_zero' := by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        map_add' := fun a b ↦ by
          ext h; apply WithLp.ofLp_injective; ext <;> simp
        commutes' := fun r ↦ by
          ext h; apply WithLp.ofLp_injective
          ext <;> simp [Algebra.algebraMap_eq_smul_one]
        map_star' := fun a ↦ by
          simp only [Prod.fst_star, Prod.snd_star, star_add, ← map_star] }
    refine ⟨π, ⟨?_, (matchesProj_prodL2MatchingOpLinear H₁ H₂
        P'₁.toLinearMap P'₂.toLinearMap).matchesOpOn _⟩, ?_, ?_⟩
    · rw [isRotaBaxterNonUnitalStarAlgHom_iff]
      intro a
      ext h
      apply WithLp.ofLp_injective
      ext
      · suffices (π₁ (P₁ a.1)) h.fst = (P'₁ (π₁ a.1)) h.fst by
          simpa [π, prodL2MatchingOpLinear, inlProdL2, inrProdL2, fstProdL2, sndProdL2]
        exact congr_arg (fun T : H₁ →L[ℂ] H₁ ↦ T h.fst) (hhom₁ a.1)
      · suffices (π₂ (P₂ a.2)) h.snd = (P'₂ (π₂ a.2)) h.snd by
          simpa [π, prodL2MatchingOpLinear, inlProdL2, inrProdL2, fstProdL2, sndProdL2]
        exact congr_arg (fun T : H₂ →L[ℂ] H₂ ↦ T h.snd) (hhom₂ a.2)
    · intro a₁
      refine ⟨π₁ a₁, ?_⟩
      ext h; apply WithLp.ofLp_injective; ext <;> simp [π]
    · intro a₂
      refine ⟨π₂ a₂, ?_⟩
      ext h; apply WithLp.ofLp_injective; ext <;> simp [π]
  · rintro ⟨π, ⟨hhom, _⟩, hrange₁, hrange₂⟩
    rw [isRotaBaxterNonUnitalStarAlgHom_iff] at hhom
    have hπ10 : ∀ a₁ : A₁,
        π (a₁, 0) = embedH1ProdL2 H₁ H₂ (extractH1ProdL2 H₁ H₂ (π (a₁, 0))) := by
      intro a₁
      obtain ⟨T₁, hT₁⟩ := hrange₁ a₁
      rw [← hT₁, extractH1ProdL2_embedH1ProdL2]
    have hπ02 : ∀ a₂ : A₂,
        π (0, a₂) = embedH2ProdL2 H₁ H₂ (extractH2ProdL2 H₁ H₂ (π (0, a₂))) := by
      intro a₂
      obtain ⟨T₂, hT₂⟩ := hrange₂ a₂
      rw [← hT₂, extractH2ProdL2_embedH2ProdL2]
    have h1_sum : π (1, 0) + π (0, 1) = 1 := by
      have h10 : (1, 0) + (0, 1) = (1 : A₁ × A₂) := by ext <;> simp
      rw [← map_add, h10, map_one]
    have h1_fst : extractH1ProdL2 H₁ H₂ (π (1, 0)) = 1 := by
      obtain ⟨T₁, hT₁⟩ := hrange₁ 1
      obtain ⟨T₂, hT₂⟩ := hrange₂ 1
      have hsum : embedH1ProdL2 H₁ H₂ T₁ + embedH2ProdL2 H₁ H₂ T₂ = 1 := by
        rw [hT₁, hT₂]; exact h1_sum
      have hx := congr_arg (extractH1ProdL2 H₁ H₂) hsum
      rw [← hT₁]
      simpa using hx
    have h1_snd : extractH2ProdL2 H₁ H₂ (π (0, 1)) = 1 := by
      obtain ⟨T₁, hT₁⟩ := hrange₁ 1
      obtain ⟨T₂, hT₂⟩ := hrange₂ 1
      have hsum : embedH1ProdL2 H₁ H₂ T₁ + embedH2ProdL2 H₁ H₂ T₂ = 1 := by
        rw [hT₁, hT₂]; exact h1_sum
      have hy := congr_arg (extractH2ProdL2 H₁ H₂) hsum
      rw [← hT₂]
      simpa using hy
    let π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) :=
      { toFun := fun a₁ ↦ extractH1ProdL2 H₁ H₂ (π (a₁, 0))
        map_one' := h1_fst
        map_mul' := fun a₁ b₁ ↦ by
          have hm : π (a₁ * b₁, 0) = π (a₁, 0) * π (b₁, 0) := by
            rw [← map_mul]; congr 1; ext <;> simp
          conv_lhs => rw [hm, hπ10 a₁, hπ10 b₁, ← map_mul, extractH1ProdL2_embedH1ProdL2]
        map_zero' := by
          have h0 : ((0 : A₁), (0 : A₂)) = 0 := rfl
          rw [h0, map_zero, map_zero]
        map_add' := fun a₁ b₁ ↦ by
          have ha : (a₁ + b₁, (0 : A₂)) = (a₁, 0) + (b₁, 0) := by ext <;> simp
          rw [ha, map_add, map_add]
        commutes' := fun r ↦ by
          have hr : (algebraMap ℂ A₁ r, (0 : A₂)) = r • (1, 0) := by
            ext <;> simp [Algebra.algebraMap_eq_smul_one]
          rw [hr, map_smul, map_smul, h1_fst, Algebra.algebraMap_eq_smul_one]
        map_star' := fun a₁ ↦ by
          have hs : (star a₁, (0 : A₂)) = star (a₁, 0) := by ext <;> simp
          conv_lhs => rw [hs, map_star, hπ10 a₁, ← map_star, extractH1ProdL2_embedH1ProdL2] }
    let π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) :=
      { toFun := fun a₂ ↦ extractH2ProdL2 H₁ H₂ (π (0, a₂))
        map_one' := h1_snd
        map_mul' := fun a₂ b₂ ↦ by
          have hm : π (0, a₂ * b₂) = π (0, a₂) * π (0, b₂) := by
            rw [← map_mul]; congr 1; ext <;> simp
          conv_lhs => rw [hm, hπ02 a₂, hπ02 b₂, ← map_mul, extractH2ProdL2_embedH2ProdL2]
        map_zero' := by
          have h0 : ((0 : A₁), (0 : A₂)) = 0 := rfl
          rw [h0, map_zero, map_zero]
        map_add' := fun a₂ b₂ ↦ by
          have ha : ((0 : A₁), a₂ + b₂) = (0, a₂) + (0, b₂) := by ext <;> simp
          rw [ha, map_add, map_add]
        commutes' := fun r ↦ by
          have hr : ((0 : A₁), algebraMap ℂ A₂ r) = r • (0, 1) := by
            ext <;> simp [Algebra.algebraMap_eq_smul_one]
          rw [hr, map_smul, map_smul, h1_snd, Algebra.algebraMap_eq_smul_one]
        map_star' := fun a₂ ↦ by
          have hs : ((0 : A₁), star a₂) = star (0, a₂) := by ext <;> simp
          conv_lhs => rw [hs, map_star, hπ02 a₂, ← map_star, extractH2ProdL2_embedH2ProdL2] }
    refine ⟨π₁, π₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [isRotaBaxterNonUnitalStarAlgHom_iff]
      intro a₁
      have h := hhom (a₁, 0)
      simp only [linearMapProdMap_apply, map_zero] at h
      have h1 := congr_arg (extractH1ProdL2 H₁ H₂) h
      ext x
      have hx := congr_arg (fun T : H₁ →L[ℂ] H₁ ↦ T x) h1
      simpa [π₁, prodL2MatchingOpLinear, extractH1ProdL2] using hx
    · rw [matchesOpOn_iff]
      rintro _ ⟨a₁, rfl⟩ x
      simp
    · rw [isRotaBaxterNonUnitalStarAlgHom_iff]
      intro a₂
      have h := hhom (0, a₂)
      simp only [linearMapProdMap_apply, map_zero] at h
      have h2 := congr_arg (extractH2ProdL2 H₁ H₂) h
      ext y
      have hy := congr_arg (fun T : H₂ →L[ℂ] H₂ ↦ T y) h2
      simpa [π₂, prodL2MatchingOpLinear, extractH2ProdL2] using hy
    · rw [matchesOpOn_iff]
      rintro _ ⟨a₂, rfl⟩ y
      simp

end DirectSumRepresentation

end Papers.arxiv_2109_07572
