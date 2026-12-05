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

public import Papers.arxiv_2109_07572.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Rota–Baxter Operators Matching Projections on Hilbert Spaces

This module formalizes the core structural theory of Section 3.1 of Zhonghua Li and Shukun Wang,
*Rota-Baxter $C^{\ast}$-algebras* (`arXiv:2109.07572`, Example 3.1 through Corollary 3.11):

1. Orthogonal projections $p \in B(\mathcal{H})$ (`IsStarProjection p`), orthogonal complements
   $p^{\perp} = 1 - p$, closedness and orthogonality of $\mathcal{H}_1 = p\mathcal{H}$ and
   $\mathcal{H}_2 = p^{\perp}\mathcal{H}$, and left multiplication $L_p(a) = p a$ as a weight-$-1$
   Rota–Baxter operator on $B(\mathcal{H})$.
2. Rota–Baxter operators matching a linear operator $f$ on a subset $\mathcal{A}_1 \subseteq
   B(\mathcal{H})$, invariant-subspace characterization for weight-$-1$ operators matching a
   projection $p$, and duality with conjugate operators $\widetilde{P} = \mathrm{id} - P$ matching
   $p^{\perp}$.
3. The $2 \times 2$ block matrix decomposition of $B(\mathcal{H})$ with respect to
   $\mathcal{H} = p\mathcal{H} \oplus p^{\perp}\mathcal{H}$ (algebra multiplication, $\ast$-adjoint,
   and block-diagonal $\ast$-embedding), the block characterization of matching operators, the
   restriction/extension correspondence between weight-$-1$ Rota–Baxter operators on
   $B(\mathcal{H})$ matching $p$ and weight-$-1$ Rota–Baxter operators on
   $B(\mathcal{H}_1) \oplus B(\mathcal{H}_2)$, and upper-triangular block constructions.
4. Block-diagonalization of $\ast$-invariant sets under symmetric weight-$-1$ Rota–Baxter operators
   matching $p$ (Proposition 3.10) and the topological irreducibility criterion for
   $\ast$-representations (Corollary 3.11). (The counterexample to $\Psi \circ \Phi = \mathrm{id}$
   in Theorem 3.6 and the GNS pure-state application in Example 3.12 are formalized in
   `Papers.arxiv_2109_07572.IrreducibleMatching`.)

## Main declarations

- `Papers.arxiv_2109_07572.pOrth`, `Papers.arxiv_2109_07572.projRange`,
  `Papers.arxiv_2109_07572.orthRange`: orthogonal complement projection $p^{\perp} = 1 - p$ and
  range subspaces $\mathcal{H}_1 = p\mathcal{H}$, $\mathcal{H}_2 = p^{\perp}\mathcal{H}$.
- `Papers.arxiv_2109_07572.leftMulProjOp`,
  `Papers.arxiv_2109_07572.isRotaBaxterOperator_leftMulProjOp`: left multiplication $L_p(a) = p a$
  as a Rota–Baxter operator of weight $-1$ on $B(\mathcal{H})$.
- `Papers.arxiv_2109_07572.MatchesOpOn`, `Papers.arxiv_2109_07572.MatchesOp`,
  `Papers.arxiv_2109_07572.matchesProjOn_iff_invariant`,
  `Papers.arxiv_2109_07572.matchesProjOn_iff_conj`: matching condition, invariant-range
  characterization, and conjugate-projection equivalence.
- `Papers.arxiv_2109_07572.block11`, `Papers.arxiv_2109_07572.block12`,
  `Papers.arxiv_2109_07572.block21`, `Papers.arxiv_2109_07572.block22`,
  `Papers.arxiv_2109_07572.embed11`, `Papers.arxiv_2109_07572.embed12`,
  `Papers.arxiv_2109_07572.embed21`, `Papers.arxiv_2109_07572.embed22`,
  `Papers.arxiv_2109_07572.blockDiagEmbed`: $2 \times 2$ block decomposition of $B(\mathcal{H})$.
- `Papers.arxiv_2109_07572.matchesProjOn_iff_block`,
  `Papers.arxiv_2109_07572.matchingProjToProd`, `Papers.arxiv_2109_07572.prodToMatchingProj`,
  `Papers.arxiv_2109_07572.matchingProjRotaBaxterEquivProd`,
  `Papers.arxiv_2109_07572.upperTriangularBlockOp`: block matrix characterizations, restriction
  and extension maps, and upper-triangular Rota–Baxter operators.
- `Papers.arxiv_2109_07572.IsSymmetricOn`,
  `Papers.arxiv_2109_07572.subalgebra_le_blockDiag_of_isSymmetric_matchesProjOn`,
  `Papers.arxiv_2109_07572.isTopologicallyIrreducible_iff_no_symmetric_matchingProj`,
  `Papers.arxiv_2109_07572.isTopologicallyIrreducibleUnital_iff_no_symmetric_matchingProj`:
  symmetry block-diagonalization and topological irreducibility criterion.

## Source correspondence

- `main.tex` (`arXiv:2109.07572`, Section 3.1):
  - Example `\label{eg2}` (Example 3.1): `leftMulProjOp`, `isRotaBaxterOperator_leftMulProjOp`,
    `leftMulProjOperator`
  - Definition 3.2 (unlabelled definition): `MatchesOpOn`, `MatchesOp`
  - Lemma `\label{lem match}` (Lemma 3.3): `matchesProjOn_iff_invariant`
  - Corollary 3.4 (unlabelled corollary): `matchesProjOn_iff_conj`
  - Proposition `\label{prop divide matrix}` (Proposition 3.5): `matchesProjOn_iff_block`
  - Theorem `\label{th}` (Theorem 3.6): `matchingProjToProd`, `prodToMatchingProj`,
    `matchingProjToProd_prodToMatchingProj`, `matchingProjRotaBaxterEquivProd`
  - Lemma `\label{lem direct sum}` (Lemma 3.8): `IsRotaBaxterOperator.prod`,
    `RotaBaxterOperator.prod`
  - Corollary `\label{3.8}` (Corollary 3.9): `upperTriangularBlockOp`,
    `isRotaBaxterOperator_upperTriangularBlockOp`, `matchesProj_upperTriangularBlockOp`,
    `upperTriangularBlockOperator`
  - Proposition `\label{sym}` (Proposition 3.10): `IsSymmetricOn`,
    `subalgebra_le_blockDiag_of_isSymmetric_matchesProjOn`
  - Corollary `\label{3.11}` (Corollary 3.11):
    `isTopologicallyIrreducible_iff_no_symmetric_matchingProj`,
    `isTopologicallyIrreducibleUnital_iff_no_symmetric_matchingProj`

## Formalization notes

- In Theorem 3.6 (`\label{th}`, Section 3.1), the extension map $\Psi$ (`prodToMatchingProj`) is
  a right inverse to the restriction map $\Phi$ (`matchingProjToProd`), as proved in
  `matchingProjToProd_prodToMatchingProj`, so $\Psi$ is injective and $\Phi$ is surjective, while
  $\Psi \circ \Phi = \mathrm{id}$ fails on operators whose diagonal blocks do not vanish on
  off-diagonal inputs; `matchingProjRotaBaxterEquivProd` establishes the sharp bijection on
  operators satisfying $P(a_{12} + a_{21}) = a_{12}$, and an explicit counterexample on
  $\mathcal{H} = \mathbb{C}^2$ is formalized in
  `Papers.arxiv_2109_07572.prodToMatchingProj_matchingProjToProd_ne`.
-/

set_option linter.style.longFile 1700

@[expose] public section

namespace Papers.arxiv_2109_07572

open scoped InnerProductSpace

/-! ### Section 1: Orthogonal Projections and Left Multiplication on $B(\mathcal{H})$ -/

section OrthogonalProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal complement projection $p^{\perp} = 1 - p$ of an operator $p \in B(\mathcal{H})$. -/
def pOrth (p : H →L[ℂ] H) : H →L[ℂ] H := 1 - p

omit [CompleteSpace H] in
lemma pOrth_def (p : H →L[ℂ] H) : pOrth p = 1 - p := rfl

omit [CompleteSpace H] in
@[simp, grind =]
lemma pOrth_apply (p : H →L[ℂ] H) (x : H) : pOrth p x = x - p x := rfl

/-- If $p \in B(\mathcal{H})$ is a star projection, then $p^{\perp} = 1 - p$ is also a star
projection. -/
theorem isStarProjection_pOrth {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsStarProjection (pOrth p) :=
  isStarProjection_one_sub_iff.mpr hp

/-- Range subspace $\mathcal{H}_1 = p\mathcal{H}$ of a projection $p \in B(\mathcal{H})$. -/
abbrev projRange (p : H →L[ℂ] H) : Submodule ℂ H := LinearMap.range p.toLinearMap

/-- Range subspace $\mathcal{H}_2 = p^{\perp}\mathcal{H} = (1 - p)\mathcal{H}$. -/
abbrev orthRange (p : H →L[ℂ] H) : Submodule ℂ H := LinearMap.range (1 - p).toLinearMap

/-- Idempotence of a star projection $p \in B(\mathcal{H})$ evaluated on vectors:
$p(p(x)) = p(x)$. -/
@[simp]
lemma proj_apply_proj {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    p (p x) = p x :=
  congr_arg (fun T : H →L[ℂ] H ↦ T x) hp.isIdempotentElem.eq

/-- Idempotence of $1 - p$ evaluated on vectors: $(1 - p)((1 - p)(x)) = (1 - p)(x)$. -/
lemma one_sub_proj_apply_one_sub_proj {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    (1 - p) ((1 - p) x) = (1 - p) x :=
  proj_apply_proj (isStarProjection_one_sub_iff.mpr hp) x

/-- Annihilation $p((1 - p)(x)) = 0$ for a star projection $p \in B(\mathcal{H})$. -/
private lemma proj_apply_one_sub_proj {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    p ((1 - p) x) = 0 := by
  simp only [sub_apply, one_apply_eq_self, map_sub, proj_apply_proj hp, sub_self]

/-- Annihilation $(1 - p)(p(x)) = 0$ for a star projection $p \in B(\mathcal{H})$. -/
private lemma one_sub_proj_apply_proj {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    (1 - p) (p x) = 0 := by
  simp only [sub_apply, one_apply_eq_self, proj_apply_proj hp, sub_self]

/-- Membership in $p\mathcal{H}$ is equivalent to $p(x) = x$. -/
theorem mem_projRange_iff {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    x ∈ projRange p ↔ p x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact proj_apply_proj hp y, fun hx ↦ ⟨x, hx⟩⟩

/-- Membership in $(1 - p)\mathcal{H}$ is equivalent to $(1 - p)(x) = x$. -/
theorem mem_orthRange_iff {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    x ∈ orthRange p ↔ (1 - p) x = x :=
  mem_projRange_iff (isStarProjection_one_sub_iff.mpr hp) x

/-- Membership in $(1 - p)\mathcal{H}$ is equivalent to $p(x) = 0$. -/
theorem mem_orthRange_iff_apply_eq_zero {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    x ∈ orthRange p ↔ p x = 0 := by
  rw [mem_orthRange_iff hp]
  simp only [sub_apply, one_apply_eq_self, sub_eq_self]

/-- The range subspace $\mathcal{H}_1 = p\mathcal{H}$ of a star projection is norm-closed. -/
theorem isClosed_projRange {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (projRange p : Set H) := by
  have hset : (projRange p : Set H) = (fun x : H ↦ p x - x) ⁻¹' {(0 : H)} := by
    ext x
    simp only [SetLike.mem_coe, mem_projRange_iff hp, Set.mem_preimage, Set.mem_singleton_iff,
      sub_eq_zero]
  rw [hset]
  exact isClosed_singleton.preimage (p.continuous.sub continuous_id)

/-- The range subspace $\mathcal{H}_2 = (1 - p)\mathcal{H}$ of a star projection is
norm-closed. -/
theorem isClosed_orthRange {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (orthRange p : Set H) :=
  isClosed_projRange (isStarProjection_one_sub_iff.mpr hp)

/-- Completeness (`CompleteSpace`) of $\mathcal{H}_1 = p\mathcal{H}$. -/
theorem completeSpace_projRange {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    CompleteSpace (projRange p) :=
  (isClosed_projRange hp).completeSpace_coe

/-- Completeness (`CompleteSpace`) of $\mathcal{H}_2 = (1 - p)\mathcal{H}$. -/
theorem completeSpace_orthRange {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    CompleteSpace (orthRange p) :=
  (isClosed_orthRange hp).completeSpace_coe

/-- The subspaces $\mathcal{H}_1 = p\mathcal{H}$ and $\mathcal{H}_2 = (1 - p)\mathcal{H}$ are
orthogonal. -/
theorem projRange_isOrtho_orthRange {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    projRange p ⟂ orthRange p := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  have hpu : p u = u := (mem_projRange_iff hp u).mp hu
  have hqv : (1 - p) v = v := (mem_orthRange_iff hp v).mp hv
  have hadj : p.adjoint = p := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hp.isSelfAdjoint.star_eq
  calc ⟪u, v⟫_ℂ
      = ⟪p u, (1 - p) v⟫_ℂ := by rw [hpu, hqv]
    _ = ⟪u, p.adjoint ((1 - p) v)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right p u _).symm
    _ = ⟪u, p ((1 - p) v)⟫_ℂ := by rw [hadj]
    _ = 0 := by rw [proj_apply_one_sub_proj hp v, inner_zero_right]

/-- The subspaces $\mathcal{H}_1 = p\mathcal{H}$ and $\mathcal{H}_2 = (1 - p)\mathcal{H}$ are
complementary in $\mathcal{H}$: $\mathcal{H} = \mathcal{H}_1 \oplus \mathcal{H}_2$. -/
theorem isCompl_projRange_orthRange {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsCompl (projRange p) (orthRange p) where
  disjoint := (projRange_isOrtho_orthRange hp).disjoint
  codisjoint := Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦
    ⟨p x, (1 - p) x, ⟨x, rfl⟩, ⟨x, rfl⟩, by simp⟩

/-- Left multiplication $L_p(a) = p a$ on $B(\mathcal{H})$ associated to $p \in B(\mathcal{H})$. -/
def leftMulProjOp (p : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  LinearMap.mul ℂ (H →L[ℂ] H) p

omit [CompleteSpace H] in
lemma leftMulProjOp_def (p : H →L[ℂ] H) :
    leftMulProjOp p = LinearMap.mul ℂ (H →L[ℂ] H) p := rfl

omit [CompleteSpace H] in
@[simp, grind =]
lemma leftMulProjOp_apply (p a : H →L[ℂ] H) : leftMulProjOp p a = p * a := rfl

/-- Example 3.1: For any star projection $p \in B(\mathcal{H})$, left multiplication $L_p(a) = p a$
is a Rota–Baxter operator of weight $-1$ on $B(\mathcal{H})$. -/
theorem isRotaBaxterOperator_leftMulProjOp {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsRotaBaxterOperator (-1 : ℂ) (leftMulProjOp p) := by
  intro a b
  simp only [leftMulProjOp_apply, neg_one_smul, ← sub_eq_add_neg, mul_sub, mul_add, ← mul_assoc,
    hp.isIdempotentElem.eq]
  abel

/-- Bundled weight-$-1$ Rota–Baxter operator $L_p(a) = p a$ on $B(\mathcal{H})$. -/
def leftMulProjOperator {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) :=
  ⟨leftMulProjOp p, isRotaBaxterOperator_leftMulProjOp hp⟩

end OrthogonalProjections

/-! ### Section 2: Operators Matching Projections and Conjugate Duality -/

section MatchingOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definition 3.2: An operator $P : B(\mathcal{H}) \to B(\mathcal{H})$ matches a linear operator
$f : \mathcal{H} \to_{\mathbb{C}} \mathcal{H}$ on a subset $S \subseteq B(\mathcal{H})$ at weight
$w \in \mathbb{C}$ if $P(a)(f(x)) = f(P(a)(x)) + f(a(f(x))) + w f(a(x))$ for all $a \in S$ and
$x \in \mathcal{H}$. -/
def MatchesOpOn (w : ℂ) (f : H →ₗ[ℂ] H) (S : Set (H →L[ℂ] H))
    (P : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ a ∈ S, ∀ x : H, P a (f x) = f (P a x) + f (a (f x)) + w • f (a x)

/-- Definitional characterization of `MatchesOpOn`. -/
@[simp, grind =]
lemma matchesOpOn_iff (w : ℂ) (f : H →ₗ[ℂ] H) (S : Set (H →L[ℂ] H))
    (P : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    MatchesOpOn w f S P ↔
      ∀ a ∈ S, ∀ x : H, P a (f x) = f (P a x) + f (a (f x)) + w • f (a x) := Iff.rfl

/-- An operator $P : B(\mathcal{H}) \to B(\mathcal{H})$ matches $f$ on all of $B(\mathcal{H})$
at weight $w \in \mathbb{C}$. -/
def MatchesOp (w : ℂ) (f : H →ₗ[ℂ] H) (P : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  MatchesOpOn w f Set.univ P

lemma matchesOp_def (w : ℂ) (f : H →ₗ[ℂ] H) (P : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    MatchesOp w f P = MatchesOpOn w f Set.univ P := rfl

@[simp, grind =]
lemma matchesOp_iff (w : ℂ) (f : H →ₗ[ℂ] H) (P : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    MatchesOp w f P ↔
      ∀ a : H →L[ℂ] H, ∀ x : H, P a (f x) = f (P a x) + f (a (f x)) + w • f (a x) := by
  simp [MatchesOp, MatchesOpOn]

lemma MatchesOp.matchesOpOn {w : ℂ} {f : H →ₗ[ℂ] H} {P : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hP : MatchesOp w f P) (S : Set (H →L[ℂ] H)) : MatchesOpOn w f S P :=
  fun a _ x ↦ hP a trivial x

/-- Lemma 3.3: For a star projection $p \in B(\mathcal{H})$ and a $\mathbb{C}$-linear operator
$P$ on $B(\mathcal{H})$, $P$ matches $p$ on $S$ at weight $-1$ if and only if
$P(a)(p(x)) \in p\mathcal{H}$ and $\widetilde{P}(a)(p^{\perp}(x)) \in p^{\perp}\mathcal{H}$ for
all $a \in S$ and $x \in \mathcal{H}$, where $\widetilde{P} = \mathrm{id} - P$. -/
theorem matchesProjOn_iff_invariant [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (S : Set (H →L[ℂ] H)) (P : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    MatchesOpOn (-1) p.toLinearMap S P ↔
      ∀ a ∈ S, ∀ x : H,
        P a (p x) ∈ projRange p ∧
          (RotaBaxter.conj (-1 : ℂ) P a) ((1 - p) x) ∈ orthRange p := by
  constructor
  · intro hP a ha x
    refine ⟨?_, ?_⟩
    · rw [mem_projRange_iff hp]
      have h1 := hP a ha (p x)
      simp only [ContinuousLinearMap.coe_coe, proj_apply_proj hp, neg_one_smul,
        ← sub_eq_add_neg, add_sub_cancel_right] at h1
      exact h1.symm
    · rw [mem_orthRange_iff_apply_eq_zero hp]
      have h2 := hP a ha ((1 - p) x)
      simp only [ContinuousLinearMap.coe_coe, proj_apply_one_sub_proj hp, map_zero, add_zero,
        neg_one_smul, ← sub_eq_add_neg] at h2
      have heq : p (P a ((1 - p) x)) = p (a ((1 - p) x)) := sub_eq_zero.mp h2.symm
      rw [RotaBaxter.conj_neg_one]
      change p (a ((1 - p) x) - P a ((1 - p) x)) = 0
      rw [map_sub, heq, sub_self]
  · intro h a ha x
    obtain ⟨h1, h2⟩ := h a ha x
    have hp1 : p (P a (p x)) = P a (p x) := (mem_projRange_iff hp _).mp h1
    have hp2 : p ((RotaBaxter.conj (-1 : ℂ) P a) ((1 - p) x)) = 0 :=
      (mem_orthRange_iff_apply_eq_zero hp _).mp h2
    rw [RotaBaxter.conj_neg_one] at hp2
    change p (a ((1 - p) x) - P a ((1 - p) x)) = 0 at hp2
    rw [map_sub, sub_eq_zero] at hp2
    have hx : x = p x + (1 - p) x := by simp
    have hPa : p (P a x) = P a (p x) + p (P a ((1 - p) x)) := by
      conv_lhs => rw [hx]
      rw [map_add, map_add, hp1]
    have ha' : p (a x) = p (a (p x)) + p (a ((1 - p) x)) := by
      conv_lhs => rw [hx]
      rw [map_add, map_add]
    simp only [ContinuousLinearMap.coe_coe, neg_one_smul, ← sub_eq_add_neg]
    rw [hPa, ha', hp2]
    abel

/-- Corollary 3.4: For a star projection $p \in B(\mathcal{H})$ and a $\mathbb{C}$-linear operator
$P$ on $B(\mathcal{H})$, $P$ matches $p$ on $S$ at weight $-1$ if and only if
$\widetilde{P} = \mathrm{id} - P$ matches $p^{\perp} = 1 - p$ on $S$ at weight $-1$. -/
theorem matchesProjOn_iff_conj [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (S : Set (H →L[ℂ] H)) (P : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    MatchesOpOn (-1) p.toLinearMap S P ↔
      MatchesOpOn (-1) (1 - p).toLinearMap S (RotaBaxter.conj (-1 : ℂ) P) := by
  have horth : orthRange (1 - p) = projRange p := by simp [orthRange, projRange]
  have hproj : projRange (1 - p) = orthRange p := rfl
  rw [matchesProjOn_iff_invariant hp S P,
    matchesProjOn_iff_invariant (isStarProjection_one_sub_iff.mpr hp) S
      (RotaBaxter.conj (-1 : ℂ) P), horth, hproj]
  simp only [RotaBaxter.conj_conj, sub_sub_cancel]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ and_comm

end MatchingOperators

/-! ### Section 3: $2 \times 2$ Block Matrix Decomposition of $B(\mathcal{H})$ -/

section BlockDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous projection onto $\mathcal{H}_1 = p\mathcal{H}$ restricting the codomain of $p$. -/
def projOnto (p : H →L[ℂ] H) : H →L[ℂ] projRange p :=
  p.codRestrict (projRange p) fun x ↦ ⟨x, rfl⟩

/-- Continuous projection onto $\mathcal{H}_2 = (1 - p)\mathcal{H}$ restricting the codomain of
$1 - p$. -/
def orthOnto (p : H →L[ℂ] H) : H →L[ℂ] orthRange p :=
  (1 - p).codRestrict (orthRange p) fun x ↦ ⟨x, rfl⟩

@[simp, grind =]
lemma coe_projOnto_apply (p : H →L[ℂ] H) (x : H) : (projOnto p x : H) = p x := rfl

@[simp, grind =]
lemma coe_orthOnto_apply (p : H →L[ℂ] H) (x : H) : (orthOnto p x : H) = (1 - p) x := rfl

@[simp]
lemma subtypeL_comp_projOnto (p : H →L[ℂ] H) : (projRange p).subtypeL ∘L projOnto p = p :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp]
lemma subtypeL_comp_orthOnto (p : H →L[ℂ] H) : (orthRange p).subtypeL ∘L orthOnto p = 1 - p :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp]
lemma projOnto_comp_subtypeL [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    projOnto p ∘L (projRange p).subtypeL = 1 :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext ((mem_projRange_iff hp u).mp u.2)

@[simp]
lemma orthOnto_comp_subtypeL [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    orthOnto p ∘L (orthRange p).subtypeL = 1 :=
  ContinuousLinearMap.ext fun v ↦ Subtype.ext ((mem_orthRange_iff hp v).mp v.2)

@[simp]
lemma projOnto_comp_orthSubtypeL [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    projOnto p ∘L (orthRange p).subtypeL = 0 := by
  ext v
  obtain ⟨y, hy⟩ := v.2
  change p (v : H) = 0
  rw [← hy]
  exact proj_apply_one_sub_proj hp y

@[simp]
lemma orthOnto_comp_projSubtypeL [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    orthOnto p ∘L (projRange p).subtypeL = 0 := by
  ext u
  obtain ⟨y, hy⟩ := u.2
  change (1 - p) (u : H) = 0
  rw [← hy]
  exact one_sub_proj_apply_proj hp y

lemma subtypeL_projOnto_add_orthOnto (p : H →L[ℂ] H) :
    (projRange p).subtypeL ∘L projOnto p + (orthRange p).subtypeL ∘L orthOnto p = 1 := by
  rw [subtypeL_comp_projOnto, subtypeL_comp_orthOnto, add_sub_cancel]

/-- Top-left block $a_{11} = p a p|_{\mathcal{H}_1} : \mathcal{H}_1 \to \mathcal{H}_1$. -/
def block11 (p : H →L[ℂ] H) (a : H →L[ℂ] H) : projRange p →L[ℂ] projRange p :=
  projOnto p ∘L a ∘L (projRange p).subtypeL

/-- Top-right block $a_{12} = p a p^{\perp}|_{\mathcal{H}_2} : \mathcal{H}_2 \to \mathcal{H}_1$. -/
def block12 (p : H →L[ℂ] H) (a : H →L[ℂ] H) : orthRange p →L[ℂ] projRange p :=
  projOnto p ∘L a ∘L (orthRange p).subtypeL

/-- Bottom-left block $a_{21} = p^{\perp} a p|_{\mathcal{H}_1} : \mathcal{H}_1 \to
\mathcal{H}_2$. -/
def block21 (p : H →L[ℂ] H) (a : H →L[ℂ] H) : projRange p →L[ℂ] orthRange p :=
  orthOnto p ∘L a ∘L (projRange p).subtypeL

/-- Bottom-right block $a_{22} = p^{\perp} a p^{\perp}|_{\mathcal{H}_2} : \mathcal{H}_2 \to
\mathcal{H}_2$. -/
def block22 (p : H →L[ℂ] H) (a : H →L[ℂ] H) : orthRange p →L[ℂ] orthRange p :=
  orthOnto p ∘L a ∘L (orthRange p).subtypeL

/-- Top-left block embedding $\mathcal{H}_1 \to \mathcal{H}_1$ into $B(\mathcal{H})$. -/
def embed11 (p : H →L[ℂ] H) (b : projRange p →L[ℂ] projRange p) : H →L[ℂ] H :=
  (projRange p).subtypeL ∘L b ∘L projOnto p

/-- Top-right block embedding $\mathcal{H}_2 \to \mathcal{H}_1$ into $B(\mathcal{H})$. -/
def embed12 (p : H →L[ℂ] H) (b : orthRange p →L[ℂ] projRange p) : H →L[ℂ] H :=
  (projRange p).subtypeL ∘L b ∘L orthOnto p

/-- Bottom-left block embedding $\mathcal{H}_1 \to \mathcal{H}_2$ into $B(\mathcal{H})$. -/
def embed21 (p : H →L[ℂ] H) (b : projRange p →L[ℂ] orthRange p) : H →L[ℂ] H :=
  (orthRange p).subtypeL ∘L b ∘L projOnto p

/-- Bottom-right block embedding $\mathcal{H}_2 \to \mathcal{H}_2$ into $B(\mathcal{H})$. -/
def embed22 (p : H →L[ℂ] H) (b : orthRange p →L[ℂ] orthRange p) : H →L[ℂ] H :=
  (orthRange p).subtypeL ∘L b ∘L orthOnto p

@[simp] lemma block11_add (p a b : H →L[ℂ] H) :
    block11 p (a + b) = block11 p a + block11 p b := by
  simp [block11, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma block12_add (p a b : H →L[ℂ] H) :
    block12 p (a + b) = block12 p a + block12 p b := by
  simp [block12, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma block21_add (p a b : H →L[ℂ] H) :
    block21 p (a + b) = block21 p a + block21 p b := by
  simp [block21, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma block22_add (p a b : H →L[ℂ] H) :
    block22 p (a + b) = block22 p a + block22 p b := by
  simp [block22, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma block11_sub (p a b : H →L[ℂ] H) :
    block11 p (a - b) = block11 p a - block11 p b := by
  simp [block11, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

@[simp] lemma block12_sub (p a b : H →L[ℂ] H) :
    block12 p (a - b) = block12 p a - block12 p b := by
  simp [block12, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

@[simp] lemma block21_sub (p a b : H →L[ℂ] H) :
    block21 p (a - b) = block21 p a - block21 p b := by
  simp [block21, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

@[simp] lemma block22_sub (p a b : H →L[ℂ] H) :
    block22 p (a - b) = block22 p a - block22 p b := by
  simp [block22, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

@[simp] lemma block11_smul (p : H →L[ℂ] H) (c : ℂ) (a : H →L[ℂ] H) :
    block11 p (c • a) = c • block11 p a := by
  simp [block11, ContinuousLinearMap.smul_comp]

@[simp] lemma block12_smul (p : H →L[ℂ] H) (c : ℂ) (a : H →L[ℂ] H) :
    block12 p (c • a) = c • block12 p a := by
  simp [block12, ContinuousLinearMap.smul_comp]

@[simp] lemma block21_smul (p : H →L[ℂ] H) (c : ℂ) (a : H →L[ℂ] H) :
    block21 p (c • a) = c • block21 p a := by
  simp [block21, ContinuousLinearMap.smul_comp]

@[simp] lemma block22_smul (p : H →L[ℂ] H) (c : ℂ) (a : H →L[ℂ] H) :
    block22 p (c • a) = c • block22 p a := by
  simp [block22, ContinuousLinearMap.smul_comp]

@[simp] lemma embed11_zero (p : H →L[ℂ] H) : embed11 p 0 = 0 := by simp [embed11]
@[simp] lemma embed12_zero (p : H →L[ℂ] H) : embed12 p 0 = 0 := by simp [embed12]
@[simp] lemma embed21_zero (p : H →L[ℂ] H) : embed21 p 0 = 0 := by simp [embed21]
@[simp] lemma embed22_zero (p : H →L[ℂ] H) : embed22 p 0 = 0 := by simp [embed22]

@[simp] lemma embed11_add (p : H →L[ℂ] H) (b c : projRange p →L[ℂ] projRange p) :
    embed11 p (b + c) = embed11 p b + embed11 p c := by
  simp [embed11, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma embed12_add (p : H →L[ℂ] H) (b c : orthRange p →L[ℂ] projRange p) :
    embed12 p (b + c) = embed12 p b + embed12 p c := by
  simp [embed12, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma embed21_add (p : H →L[ℂ] H) (b c : projRange p →L[ℂ] orthRange p) :
    embed21 p (b + c) = embed21 p b + embed21 p c := by
  simp [embed21, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma embed22_add (p : H →L[ℂ] H) (b c : orthRange p →L[ℂ] orthRange p) :
    embed22 p (b + c) = embed22 p b + embed22 p c := by
  simp [embed22, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

@[simp] lemma embed11_smul (p : H →L[ℂ] H) (c : ℂ) (b : projRange p →L[ℂ] projRange p) :
    embed11 p (c • b) = c • embed11 p b := by
  simp [embed11, ContinuousLinearMap.smul_comp]

@[simp] lemma embed12_smul (p : H →L[ℂ] H) (c : ℂ) (b : orthRange p →L[ℂ] projRange p) :
    embed12 p (c • b) = c • embed12 p b := by
  simp [embed12, ContinuousLinearMap.smul_comp]

@[simp] lemma embed21_smul (p : H →L[ℂ] H) (c : ℂ) (b : projRange p →L[ℂ] orthRange p) :
    embed21 p (c • b) = c • embed21 p b := by
  simp [embed21, ContinuousLinearMap.smul_comp]

@[simp] lemma embed22_smul (p : H →L[ℂ] H) (c : ℂ) (b : orthRange p →L[ℂ] orthRange p) :
    embed22 p (c • b) = c • embed22 p b := by
  simp [embed22, ContinuousLinearMap.smul_comp]

lemma embed11_block11 (p a : H →L[ℂ] H) : embed11 p (block11 p a) = p * a * p := by
  simp only [embed11, block11, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
    subtypeL_comp_projOnto]
  simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_projOnto]

lemma embed22_block22 (p a : H →L[ℂ] H) : embed22 p (block22 p a) = (1 - p) * a * (1 - p) := by
  simp only [embed22, block22, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
    subtypeL_comp_orthOnto]
  simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_orthOnto]

lemma embed12_block12 (p a : H →L[ℂ] H) : embed12 p (block12 p a) = p * a * (1 - p) := by
  simp only [embed12, block12, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
    subtypeL_comp_projOnto]
  simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_orthOnto]

@[simp] lemma block11_embed11 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] projRange p) : block11 p (embed11 p b) = b := by
  simp only [block11, embed11, ContinuousLinearMap.comp_assoc, projOnto_comp_subtypeL hp]
  ext u; simp [(mem_projRange_iff hp _).mp (b u).2]

@[simp] lemma block11_embed12 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] projRange p) : block11 p (embed12 p b) = 0 := by
  simp only [block11, embed12, ContinuousLinearMap.comp_assoc, orthOnto_comp_projSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block11_embed21 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] orthRange p) : block11 p (embed21 p b) = 0 := by
  simp only [block11, embed21, ContinuousLinearMap.comp_assoc, projOnto_comp_subtypeL hp]
  rw [← ContinuousLinearMap.comp_assoc, projOnto_comp_orthSubtypeL hp,
    ContinuousLinearMap.zero_comp]

@[simp] lemma block11_embed22 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] orthRange p) : block11 p (embed22 p b) = 0 := by
  simp only [block11, embed22, ContinuousLinearMap.comp_assoc, orthOnto_comp_projSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block12_embed11 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] projRange p) : block12 p (embed11 p b) = 0 := by
  simp only [block12, embed11, ContinuousLinearMap.comp_assoc, projOnto_comp_orthSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block12_embed12 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] projRange p) : block12 p (embed12 p b) = b := by
  simp only [block12, embed12, ContinuousLinearMap.comp_assoc, orthOnto_comp_subtypeL hp]
  ext u; simp [(mem_projRange_iff hp _).mp (b u).2]

@[simp] lemma block12_embed21 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] orthRange p) : block12 p (embed21 p b) = 0 := by
  simp only [block12, embed21, ContinuousLinearMap.comp_assoc, projOnto_comp_orthSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block12_embed22 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] orthRange p) : block12 p (embed22 p b) = 0 := by
  simp only [block12, embed22, ContinuousLinearMap.comp_assoc, orthOnto_comp_subtypeL hp]
  rw [← ContinuousLinearMap.comp_assoc, projOnto_comp_orthSubtypeL hp,
    ContinuousLinearMap.zero_comp]

@[simp] lemma block21_embed11 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] projRange p) : block21 p (embed11 p b) = 0 := by
  simp only [block21, embed11, ContinuousLinearMap.comp_assoc, projOnto_comp_subtypeL hp]
  rw [← ContinuousLinearMap.comp_assoc, orthOnto_comp_projSubtypeL hp,
    ContinuousLinearMap.zero_comp]

@[simp] lemma block21_embed12 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] projRange p) : block21 p (embed12 p b) = 0 := by
  simp only [block21, embed12, ContinuousLinearMap.comp_assoc, orthOnto_comp_projSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block21_embed21 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] orthRange p) : block21 p (embed21 p b) = b := by
  simp only [block21, embed21, ContinuousLinearMap.comp_assoc, projOnto_comp_subtypeL hp]
  ext u; simp [(mem_orthRange_iff_apply_eq_zero hp _).mp (b u).2]

@[simp] lemma block21_embed22 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] orthRange p) : block21 p (embed22 p b) = 0 := by
  simp only [block21, embed22, ContinuousLinearMap.comp_assoc, orthOnto_comp_projSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block22_embed11 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] projRange p) : block22 p (embed11 p b) = 0 := by
  simp only [block22, embed11, ContinuousLinearMap.comp_assoc, projOnto_comp_orthSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block22_embed12 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] projRange p) : block22 p (embed12 p b) = 0 := by
  simp only [block22, embed12, ContinuousLinearMap.comp_assoc, orthOnto_comp_subtypeL hp]
  rw [← ContinuousLinearMap.comp_assoc, orthOnto_comp_projSubtypeL hp,
    ContinuousLinearMap.zero_comp]

@[simp] lemma block22_embed21 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : projRange p →L[ℂ] orthRange p) : block22 p (embed21 p b) = 0 := by
  simp only [block22, embed21, ContinuousLinearMap.comp_assoc, projOnto_comp_orthSubtypeL hp,
    ContinuousLinearMap.comp_zero]

@[simp] lemma block22_embed22 [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : orthRange p →L[ℂ] orthRange p) : block22 p (embed22 p b) = b := by
  simp only [block22, embed22, ContinuousLinearMap.comp_assoc, orthOnto_comp_subtypeL hp]
  ext u; simp [(mem_orthRange_iff_apply_eq_zero hp _).mp (b u).2]

/-- $2 \times 2$ block matrix decomposition of any operator $a \in B(\mathcal{H})$:
$a = a_{11} + a_{12} + a_{21} + a_{22}$. -/
theorem block_decomposition (p a : H →L[ℂ] H) :
    embed11 p (block11 p a) + embed12 p (block12 p a) +
      embed21 p (block21 p a) + embed22 p (block22 p a) = a := by
  have h11 : embed11 p (block11 p a) = p ∘L a ∘L p := by
    simp only [embed11, block11, ← ContinuousLinearMap.comp_assoc, subtypeL_comp_projOnto]
    simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_projOnto]
  have h12 : embed12 p (block12 p a) = p ∘L a ∘L (1 - p) := by
    simp only [embed12, block12, ← ContinuousLinearMap.comp_assoc, subtypeL_comp_projOnto]
    simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_orthOnto]
  have h21 : embed21 p (block21 p a) = (1 - p) ∘L a ∘L p := by
    simp only [embed21, block21, ← ContinuousLinearMap.comp_assoc, subtypeL_comp_orthOnto]
    simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_projOnto]
  have h22 : embed22 p (block22 p a) = (1 - p) ∘L a ∘L (1 - p) := by
    simp only [embed22, block22, ← ContinuousLinearMap.comp_assoc, subtypeL_comp_orthOnto]
    simp only [ContinuousLinearMap.comp_assoc, subtypeL_comp_orthOnto]
  have hp1 : p ∘L a ∘L p + p ∘L a ∘L (1 - p) = p ∘L a := by
    rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_add, add_sub_cancel]
    exact mul_one (p ∘L a)
  have hp2 : (1 - p) ∘L a ∘L p + (1 - p) ∘L a ∘L (1 - p) = (1 - p) ∘L a := by
    rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_add, add_sub_cancel]
    exact mul_one ((1 - p) ∘L a)
  rw [h11, h12, h21, h22, hp1, add_assoc, hp2, ← ContinuousLinearMap.add_comp, add_sub_cancel]
  exact one_mul a

/-- Top-left block of a product: $(a b)_{11} = a_{11} b_{11} + a_{12} b_{21}$. -/
theorem block11_mul (p a b : H →L[ℂ] H) :
    block11 p (a * b) = block11 p a * block11 p b + block12 p a ∘L block21 p b := by
  have h : block11 p (a ∘L (1 ∘L b)) =
      block11 p a ∘L block11 p b + block12 p a ∘L block21 p b := by
    rw [← subtypeL_projOnto_add_orthOnto p]
    simp only [block11, block12, block21, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
  rw [show (1 : H →L[ℂ] H) ∘L b = b from one_mul b] at h
  exact h

/-- Top-right block of a product: $(a b)_{12} = a_{11} b_{12} + a_{12} b_{22}$. -/
theorem block12_mul (p a b : H →L[ℂ] H) :
    block12 p (a * b) = block11 p a ∘L block12 p b + block12 p a ∘L block22 p b := by
  have h : block12 p (a ∘L (1 ∘L b)) =
      block11 p a ∘L block12 p b + block12 p a ∘L block22 p b := by
    rw [← subtypeL_projOnto_add_orthOnto p]
    simp only [block11, block12, block22, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
  rw [show (1 : H →L[ℂ] H) ∘L b = b from one_mul b] at h
  exact h

/-- Bottom-left block of a product: $(a b)_{21} = a_{21} b_{11} + a_{22} b_{21}$. -/
theorem block21_mul (p a b : H →L[ℂ] H) :
    block21 p (a * b) = block21 p a ∘L block11 p b + block22 p a ∘L block21 p b := by
  have h : block21 p (a ∘L (1 ∘L b)) =
      block21 p a ∘L block11 p b + block22 p a ∘L block21 p b := by
    rw [← subtypeL_projOnto_add_orthOnto p]
    simp only [block11, block21, block22, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
  rw [show (1 : H →L[ℂ] H) ∘L b = b from one_mul b] at h
  exact h

/-- Bottom-right block of a product: $(a b)_{22} = a_{21} b_{12} + a_{22} b_{22}$. -/
theorem block22_mul (p a b : H →L[ℂ] H) :
    block22 p (a * b) = block21 p a ∘L block12 p b + block22 p a * block22 p b := by
  have h : block22 p (a ∘L (1 ∘L b)) =
      block21 p a ∘L block12 p b + block22 p a ∘L block22 p b := by
    rw [← subtypeL_projOnto_add_orthOnto p]
    simp only [block12, block21, block22, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
  rw [show (1 : H →L[ℂ] H) ∘L b = b from one_mul b] at h
  exact h

private lemma adjoint_eq_self_of_isStarProjection [CompleteSpace H] {p : H →L[ℂ] H}
    (hp : IsStarProjection p) : p.adjoint = p := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact hp.isSelfAdjoint.star_eq

/-- Top-left block of $a^{\ast}$: $(a^{\ast})_{11} = a_{11}^{\ast}$. -/
theorem block11_star [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) (a : H →L[ℂ] H) :
    have := completeSpace_projRange hp
    block11 p (star a) = star (block11 p a) := by
  have := completeSpace_projRange hp
  ext u
  refine ext_inner_left ℂ fun w ↦ ?_
  simp only [ContinuousLinearMap.star_eq_adjoint]
  have hw : ⟪w, ((block11 p a).adjoint u : H)⟫_ℂ =
      ⟪(⟨p w, ⟨w, rfl⟩⟩ : projRange p), (block11 p a).adjoint u⟫_ℂ := by
    rw [Submodule.coe_inner]
    change ⟪w, ((block11 p a).adjoint u : H)⟫_ℂ = ⟪p w, ((block11 p a).adjoint u : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right p, adjoint_eq_self_of_isStarProjection hp,
      (mem_projRange_iff hp _).mp ((block11 p a).adjoint u).2]
  rw [hw, ContinuousLinearMap.adjoint_inner_right]
  change ⟪w, p (a.adjoint u)⟫_ℂ = ⟪p (a (p w)), (u : H)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left p, adjoint_eq_self_of_isStarProjection hp,
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right p,
    adjoint_eq_self_of_isStarProjection hp, (mem_projRange_iff hp u).mp u.2]

/-- Top-right block of $a^{\ast}$: $(a^{\ast})_{12} = a_{21}^{\ast}$. -/
theorem block12_star [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) (a : H →L[ℂ] H) :
    have := completeSpace_projRange hp
    have := completeSpace_orthRange hp
    block12 p (star a) = (block21 p a).adjoint := by
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  ext v
  refine ext_inner_left ℂ fun w ↦ ?_
  simp only [ContinuousLinearMap.star_eq_adjoint]
  have hw : ⟪w, ((block21 p a).adjoint v : H)⟫_ℂ =
      ⟪(⟨p w, ⟨w, rfl⟩⟩ : projRange p), (block21 p a).adjoint v⟫_ℂ := by
    rw [Submodule.coe_inner]
    change ⟪w, ((block21 p a).adjoint v : H)⟫_ℂ = ⟪p w, ((block21 p a).adjoint v : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right p, adjoint_eq_self_of_isStarProjection hp,
      (mem_projRange_iff hp _).mp ((block21 p a).adjoint v).2]
  rw [hw, ContinuousLinearMap.adjoint_inner_right]
  change ⟪w, p (a.adjoint v)⟫_ℂ = ⟪(1 - p) (a (p w)), (v : H)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left p, adjoint_eq_self_of_isStarProjection hp,
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right (1 - p),
    adjoint_eq_self_of_isStarProjection (isStarProjection_one_sub_iff.mpr hp),
    (mem_orthRange_iff hp v).mp v.2]

/-- Bottom-left block of $a^{\ast}$: $(a^{\ast})_{21} = a_{12}^{\ast}$. -/
theorem block21_star [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) (a : H →L[ℂ] H) :
    have := completeSpace_projRange hp
    have := completeSpace_orthRange hp
    block21 p (star a) = (block12 p a).adjoint := by
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  ext u
  refine ext_inner_left ℂ fun w ↦ ?_
  simp only [ContinuousLinearMap.star_eq_adjoint]
  have hw : ⟪w, ((block12 p a).adjoint u : H)⟫_ℂ =
      ⟪(⟨(1 - p) w, ⟨w, rfl⟩⟩ : orthRange p), (block12 p a).adjoint u⟫_ℂ := by
    rw [Submodule.coe_inner]
    change ⟪w, ((block12 p a).adjoint u : H)⟫_ℂ = ⟪(1 - p) w, ((block12 p a).adjoint u : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right (1 - p),
      adjoint_eq_self_of_isStarProjection (isStarProjection_one_sub_iff.mpr hp),
      (mem_orthRange_iff hp _).mp ((block12 p a).adjoint u).2]
  rw [hw, ContinuousLinearMap.adjoint_inner_right]
  change ⟪w, (1 - p) (a.adjoint u)⟫_ℂ = ⟪p (a ((1 - p) w)), (u : H)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left (1 - p),
    adjoint_eq_self_of_isStarProjection (isStarProjection_one_sub_iff.mpr hp),
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right p,
    adjoint_eq_self_of_isStarProjection hp, (mem_projRange_iff hp u).mp u.2]

/-- Bottom-right block of $a^{\ast}$: $(a^{\ast})_{22} = a_{22}^{\ast}$. -/
theorem block22_star [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) (a : H →L[ℂ] H) :
    have := completeSpace_orthRange hp
    block22 p (star a) = star (block22 p a) := by
  have := completeSpace_orthRange hp
  ext v
  refine ext_inner_left ℂ fun w ↦ ?_
  simp only [ContinuousLinearMap.star_eq_adjoint]
  have hw : ⟪w, ((block22 p a).adjoint v : H)⟫_ℂ =
      ⟪(⟨(1 - p) w, ⟨w, rfl⟩⟩ : orthRange p), (block22 p a).adjoint v⟫_ℂ := by
    rw [Submodule.coe_inner]
    change ⟪w, ((block22 p a).adjoint v : H)⟫_ℂ = ⟪(1 - p) w, ((block22 p a).adjoint v : H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right (1 - p),
      adjoint_eq_self_of_isStarProjection (isStarProjection_one_sub_iff.mpr hp),
      (mem_orthRange_iff hp _).mp ((block22 p a).adjoint v).2]
  rw [hw, ContinuousLinearMap.adjoint_inner_right]
  change ⟪w, (1 - p) (a.adjoint v)⟫_ℂ = ⟪(1 - p) (a ((1 - p) w)), (v : H)⟫_ℂ
  have h1p := isStarProjection_one_sub_iff.mpr hp
  rw [← ContinuousLinearMap.adjoint_inner_left (1 - p),
    adjoint_eq_self_of_isStarProjection h1p, ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right (1 - p),
    adjoint_eq_self_of_isStarProjection h1p, (mem_orthRange_iff hp v).mp v.2]

/-- Block-diagonal $\ast$-algebra embedding
$\iota : B(\mathcal{H}_1) \times B(\mathcal{H}_2) \to^{\ast} B(\mathcal{H})$,
$(a_1, a_2) \mapsto \mathrm{diag}(a_1, a_2)$. -/
noncomputable def blockDiagEmbed [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    have := completeSpace_projRange hp
    have := completeSpace_orthRange hp
    (projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p) →⋆ₐ[ℂ] (H →L[ℂ] H) := by
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  refine
    { toFun := fun b ↦ embed11 p b.1 + embed22 p b.2
      map_one' := by
        ext x
        change p x + (1 - p) x = x
        simp
      map_mul' := fun b c ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
        have h11 : embed11 p (b.1 ∘L c.1) = embed11 p b.1 ∘L embed11 p c.1 := by
          ext x
          change (b.1 (c.1 (projOnto p x)) : H) = (b.1 (projOnto p (c.1 (projOnto p x))) : H)
          have h := congr_arg (fun T : projRange p →L[ℂ] projRange p ↦ T (c.1 (projOnto p x)))
            (projOnto_comp_subtypeL hp)
          exact congr_arg (fun u : projRange p ↦ (b.1 u : H)) h.symm
        have h22 : embed22 p (b.2 ∘L c.2) = embed22 p b.2 ∘L embed22 p c.2 := by
          ext x
          change (b.2 (c.2 (orthOnto p x)) : H) = (b.2 (orthOnto p (c.2 (orthOnto p x))) : H)
          have h := congr_arg (fun T : orthRange p →L[ℂ] orthRange p ↦ T (c.2 (orthOnto p x)))
            (orthOnto_comp_subtypeL hp)
          exact congr_arg (fun v : orthRange p ↦ (b.2 v : H)) h.symm
        have h12 : embed11 p b.1 ∘L embed22 p c.2 = 0 := by
          ext x
          change (b.1 (projOnto p (c.2 (orthOnto p x))) : H) = 0
          have h := congr_arg (fun T : orthRange p →L[ℂ] projRange p ↦ T (c.2 (orthOnto p x)))
            (projOnto_comp_orthSubtypeL hp)
          change projOnto p (c.2 (orthOnto p x)) = 0 at h
          rw [h, map_zero, Submodule.coe_zero]
        have h21 : embed22 p b.2 ∘L embed11 p c.1 = 0 := by
          ext x
          change (b.2 (orthOnto p (c.1 (projOnto p x))) : H) = 0
          have h := congr_arg (fun T : projRange p →L[ℂ] orthRange p ↦ T (c.1 (projOnto p x)))
            (orthOnto_comp_projSubtypeL hp)
          change orthOnto p (c.1 (projOnto p x)) = 0 at h
          rw [h, map_zero, Submodule.coe_zero]
        rw [h11, h22, h12, h21, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun b c ↦ by
        simp only [Prod.fst_add, Prod.snd_add, embed11_add, embed22_add]
        abel
      commutes' := fun r ↦ by
        ext x
        change r • p x + r • (1 - p) x = r • x
        rw [← smul_add, sub_apply, one_apply_eq_self, add_sub_cancel]
      map_star' := fun b ↦ by
        simp only [Prod.fst_star, Prod.snd_star, star_add]
        congr 1
        · rw [← block_decomposition p (star (embed11 p b.1)), block11_star hp, block12_star hp,
            block21_star hp, block22_star hp, block11_embed11 hp, block21_embed11 hp,
            block12_embed11 hp, block22_embed11 hp]
          simp
        · rw [← block_decomposition p (star (embed22 p b.2)), block11_star hp, block12_star hp,
            block21_star hp, block22_star hp, block11_embed22 hp, block21_embed22 hp,
            block12_embed22 hp, block22_embed22 hp]
          simp }

@[simp, grind =]
lemma blockDiagEmbed_apply [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (b : (projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p)) :
    blockDiagEmbed hp b = embed11 p b.1 + embed22 p b.2 := rfl

end BlockDecomposition

/-! ### Section 4: Block Characterization, Extension/Restriction, and Upper-Triangular Operators -/

section BlockMatchingAndEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Proposition 3.5: For a star projection $p \in B(\mathcal{H})$ and a $\mathbb{C}$-linear
operator $P$ on $B(\mathcal{H})$, $P$ matches $p$ on $S$ at weight $-1$ if and only if
$P(a)_{21} = 0$ and $P(a)_{12} = a_{12}$ for all $a \in S$. -/
theorem matchesProjOn_iff_block {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (S : Set (H →L[ℂ] H)) (P : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    MatchesOpOn (-1) p.toLinearMap S P ↔
      ∀ a ∈ S, block21 p (P a) = 0 ∧ block12 p (P a) = block12 p a := by
  rw [matchesProjOn_iff_invariant hp S P]
  refine forall₂_congr fun a _ ↦ ?_
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext u
      obtain ⟨x, hx⟩ := u.2
      have hp_eq := (mem_projRange_iff hp _).mp (h x).1
      change (1 - p) (P a u) = 0
      rw [← hx]
      change P a (p x) - p (P a (p x)) = 0
      rw [hp_eq, sub_self]
    · ext v
      obtain ⟨x, hx⟩ := v.2
      have h2 := (mem_orthRange_iff_apply_eq_zero hp _).mp (h x).2
      rw [RotaBaxter.conj_neg_one] at h2
      change p (a ((1 - p) x) - P a ((1 - p) x)) = 0 at h2
      rw [map_sub, sub_eq_zero] at h2
      change p (P a (v : H)) = p (a (v : H))
      rw [← hx]
      exact h2.symm
  · rintro ⟨h21, h12⟩ x
    refine ⟨?_, ?_⟩
    · rw [mem_projRange_iff hp]
      have h0 : (block21 p (P a) (projOnto p x) : H) = 0 := by rw [h21]; rfl
      change P a (p x) - p (P a (p x)) = 0 at h0
      rw [sub_eq_zero] at h0
      exact h0.symm
    · rw [mem_orthRange_iff_apply_eq_zero hp]
      have h0 : (block12 p (P a) (orthOnto p x) : H) = (block12 p a (orthOnto p x) : H) := by
        rw [h12]
      change p (P a ((1 - p) x)) = p (a ((1 - p) x)) at h0
      rw [RotaBaxter.conj_neg_one]
      change p (a ((1 - p) x) - P a ((1 - p) x)) = 0
      rw [map_sub, h0, sub_self]

/-- Forward restriction map $\Phi$ in Theorem 3.6: restricting a weight-$-1$ Rota–Baxter operator
$P$ on $B(\mathcal{H})$ matching $p$ to $B(\mathcal{H}_1) \times B(\mathcal{H}_2)$. -/
def matchingProjToProd {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (P : { P : RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) //
      MatchesOp (-1) p.toLinearMap P.toLinearMap }) :
    RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p)) where
  toFun b :=
    (block11 p (P.1 (embed11 p b.1 + embed22 p b.2)),
      block22 p (P.1 (embed11 p b.1 + embed22 p b.2)))
  map_add' b c := by
    simp only [Prod.fst_add, Prod.snd_add, embed11_add, embed22_add,
      show embed11 p b.1 + embed11 p c.1 + (embed22 p b.2 + embed22 p c.2) =
        (embed11 p b.1 + embed22 p b.2) + (embed11 p c.1 + embed22 p c.2) by abel,
      map_add, block11_add, block22_add, Prod.mk_add_mk]
  map_smul' r b := by
    simp only [Prod.smul_fst, Prod.smul_snd, embed11_smul, embed22_smul, ← smul_add,
      map_smul, RingHom.id_apply, block11_smul, block22_smul, Prod.smul_mk]
  map_mul_map' b c := by
    let ι (u : (projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p)) : H →L[ℂ] H :=
      embed11 p u.1 + embed22 p u.2
    have hι_P : ∀ u, ι (block11 p (P.1 (ι u)), block22 p (P.1 (ι u))) = P.1 (ι u) := by
      intro u
      have hb := (matchesProjOn_iff_block hp Set.univ P.1.toLinearMap).mp P.2 (ι u) trivial
      have hb21 : block21 p (P.1 (ι u)) = 0 := hb.1
      have hb12 : block12 p (P.1 (ι u)) = block12 p (ι u) := hb.2
      have h12 : block12 p (ι u) = 0 := by simp [ι, block12_embed11 hp, block12_embed22 hp]
      have hde := block_decomposition p (P.1 (ι u))
      rw [hb21, hb12, h12, embed12_zero, embed21_zero, add_zero, add_zero] at hde
      exact hde
    have hι_mul : ∀ u v, ι (u * v) = ι u * ι v := by
      intro u v
      simp only [ι, Prod.fst_mul, Prod.snd_mul, mul_add, add_mul]
      have h11 : embed11 p u.1 * embed11 p v.1 = embed11 p (u.1 * v.1) := by
        ext x
        change (u.1 (projOnto p (v.1 (projOnto p x))) : H) = (u.1 (v.1 (projOnto p x)) : H)
        congr 2
        ext
        exact (mem_projRange_iff hp _).mp (v.1 (projOnto p x)).2
      have h22 : embed22 p u.2 * embed22 p v.2 = embed22 p (u.2 * v.2) := by
        ext x
        change (u.2 (orthOnto p (v.2 (orthOnto p x))) : H) = (u.2 (v.2 (orthOnto p x)) : H)
        congr 2
        ext
        exact (mem_orthRange_iff hp _).mp (v.2 (orthOnto p x)).2
      have h12 : embed11 p u.1 * embed22 p v.2 = 0 := by
        ext x
        change (u.1 (projOnto p (v.2 (orthOnto p x))) : H) = 0
        have h0 : projOnto p (v.2 (orthOnto p x) : H) = 0 := by
          ext
          exact (mem_orthRange_iff_apply_eq_zero hp _).mp (v.2 (orthOnto p x)).2
        rw [h0, map_zero, Submodule.coe_zero]
      have h21 : embed22 p u.2 * embed11 p v.1 = 0 := by
        ext x
        change (u.2 (orthOnto p (v.1 (projOnto p x))) : H) = 0
        have h0 : orthOnto p (v.1 (projOnto p x) : H) = 0 := by
          ext
          change (1 - p) (v.1 (projOnto p x) : H) = 0
          have hp0 := (mem_projRange_iff hp _).mp (v.1 (projOnto p x)).2
          simp [hp0]
        rw [h0, map_zero, Submodule.coe_zero]
      rw [h11, h12, h21, h22, add_zero, zero_add]
    have hι_add : ∀ u v, ι (u + v) = ι u + ι v := fun u v ↦ by
      simp only [ι, Prod.fst_add, Prod.snd_add, embed11_add, embed22_add]; abel
    have hι_smul : ∀ (r : ℂ) u, ι (r • u) = r • ι u := fun r u ↦ by
      simp only [ι, Prod.smul_fst, Prod.smul_snd, embed11_smul, embed22_smul, ← smul_add]
    set Pb := (block11 p (P.1 (ι b)), block22 p (P.1 (ι b)))
    set Pc := (block11 p (P.1 (ι c)), block22 p (P.1 (ι c)))
    have hmain : ι (Pb * Pc) = ι (block11 p (P.1 (ι (Pb * c + b * Pc + (-1 : ℂ) • (b * c)))),
        block22 p (P.1 (ι (Pb * c + b * Pc + (-1 : ℂ) • (b * c))))) := by
      rw [hι_mul, hι_P b, hι_P c, P.1.map_mul_map, hι_P, hι_add, hι_add, hι_smul,
        hι_mul, hι_mul, hι_mul, hι_P b, hι_P c]
    ext x
    · have h1 := congr_arg (block11 p) hmain
      simp only [ι, block11_add, block11_embed11 hp, block11_embed22 hp, add_zero] at h1
      exact congr_arg Subtype.val (DFunLike.congr_fun h1 x)
    · have h2 := congr_arg (block22 p) hmain
      simp only [ι, block22_add, block22_embed11 hp, block22_embed22 hp, zero_add] at h2
      exact congr_arg Subtype.val (DFunLike.congr_fun h2 x)

/-- Underlying $\mathbb{C}$-linear map of the backward extension $\Psi(P')$ in Theorem 3.6. -/
def prodToMatchingProjLinear {p : H →L[ℂ] H}
    (P' : RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p))) :
    (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a :=
    embed11 p (P' (block11 p a, block22 p a)).1 +
      embed22 p (P' (block11 p a, block22 p a)).2 +
      embed12 p (block12 p a)
  map_add' a b := by
    simp only [block11_add, block22_add, block12_add, ← Prod.mk_add_mk, map_add,
      Prod.fst_add, Prod.snd_add, embed11_add, embed22_add, embed12_add]
    abel
  map_smul' c a := by
    simp only [block11_smul, block22_smul, block12_smul, ← Prod.smul_mk, map_smul,
      RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, embed11_smul, embed22_smul, embed12_smul,
      ← smul_add]

omit [CompleteSpace H] in
lemma prodToMatchingProjLinear_apply {p : H →L[ℂ] H}
    (P' : RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p)))
    (a : H →L[ℂ] H) :
    prodToMatchingProjLinear P' a =
      embed11 p (P' (block11 p a, block22 p a)).1 +
        embed22 p (P' (block11 p a, block22 p a)).2 +
        embed12 p (block12 p a) := rfl

/-- Backward extension map $\Psi$ in Theorem 3.6: extending a weight-$-1$ Rota–Baxter operator $P'$
on $B(\mathcal{H}_1) \times B(\mathcal{H}_2)$ to a weight-$-1$ Rota–Baxter operator on
$B(\mathcal{H})$ matching $p$. -/
def prodToMatchingProj {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (P' : RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p))) :
    { P : RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) //
      MatchesOp (-1) p.toLinearMap P.toLinearMap } := by
  let Q := prodToMatchingProjLinear (p := p) P'
  have hQ_apply : ∀ a, Q a =
      embed11 p (P' (block11 p a, block22 p a)).1 +
        embed22 p (P' (block11 p a, block22 p a)).2 +
        embed12 p (block12 p a) := fun _ ↦ rfl
  have hQ_blocks : ∀ a,
      block11 p (Q a) = (P' (block11 p a, block22 p a)).1 ∧
      block12 p (Q a) = block12 p a ∧
      block21 p (Q a) = 0 ∧
      block22 p (Q a) = (P' (block11 p a, block22 p a)).2 := by
    intro a
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQ_apply a]
      simp [block11_embed11 hp, block11_embed12 hp, block11_embed22 hp]
    · rw [hQ_apply a]
      simp [block12_embed11 hp, block12_embed12 hp, block12_embed22 hp]
    · rw [hQ_apply a]
      simp [block21_embed11 hp, block21_embed12 hp, block21_embed22 hp]
    · rw [hQ_apply a]
      simp [block22_embed11 hp, block22_embed12 hp, block22_embed22 hp]
  have hQ_rb : IsRotaBaxterOperator (-1 : ℂ) Q := by
    intro a b
    obtain ⟨ha11, ha12, ha21, ha22⟩ := hQ_blocks a
    obtain ⟨hb11, hb12, hb21, hb22⟩ := hQ_blocks b
    set da := (block11 p a, block22 p a)
    set db := (block11 p b, block22 p b)
    have hdiag :
        (block11 p (Q a * b + a * Q b + (-1 : ℂ) • (a * b)),
          block22 p (Q a * b + a * Q b + (-1 : ℂ) • (a * b))) =
          P' da * db + da * P' db + (-1 : ℂ) • (da * db) := by
      refine Prod.ext ?_ ?_
      · rw [block11_add, block11_add, block11_smul, block11_mul, block11_mul, block11_mul,
          ha11, ha12, hb11, hb21]
        simp only [ContinuousLinearMap.comp_zero, add_zero, neg_one_smul, ← sub_eq_add_neg,
          Prod.fst_sub, Prod.fst_add, Prod.fst_mul, da, db]
        abel
      · rw [block22_add, block22_add, block22_smul, block22_mul, block22_mul, block22_mul,
          ha21, ha22, hb12, hb22]
        simp only [ContinuousLinearMap.zero_comp, zero_add, neg_one_smul, ← sub_eq_add_neg,
          Prod.snd_sub, Prod.snd_add, Prod.snd_mul, da, db]
        abel
    have hP'_mul := P'.map_mul_map da db
    rw [← hdiag] at hP'_mul
    have h12 :
        block12 p (Q a * b + a * Q b + (-1 : ℂ) • (a * b)) =
          (P' da).1 ∘L block12 p b + block12 p a ∘L (P' db).2 := by
      rw [block12_add, block12_add, block12_smul, block12_mul, block12_mul, block12_mul,
        ha11, ha12, hb12, hb22]
      simp only [neg_one_smul, ← sub_eq_add_neg, da, db]
      abel
    have hQ_rhs : Q (Q a * b + a * Q b + (-1 : ℂ) • (a * b)) =
        embed11 p (P' da * P' db).1 +
          embed22 p (P' da * P' db).2 +
          embed12 p ((P' da).1 ∘L block12 p b + block12 p a ∘L (P' db).2) := by
      rw [hQ_apply, ← hP'_mul, h12]
    rw [hQ_rhs, hQ_apply a, hQ_apply b]
    ext x
    have hp1 : ∀ u : projRange p, projOnto p (u : H) = u := fun u ↦
      Subtype.ext ((mem_projRange_iff hp _).mp u.2)
    have hp0 : ∀ v : orthRange p, projOnto p (v : H) = 0 := fun v ↦
      Subtype.ext ((mem_orthRange_iff_apply_eq_zero hp _).mp v.2)
    have ho1 : ∀ v : orthRange p, orthOnto p (v : H) = v := fun v ↦
      Subtype.ext ((mem_orthRange_iff hp _).mp v.2)
    have ho0 : ∀ u : projRange p, orthOnto p (u : H) = 0 := fun u ↦ by
      ext
      change (1 - p) (u : H) = 0
      have hu := (mem_projRange_iff hp _).mp u.2
      simp [hu]
    change (((P' da).1 (projOnto p (((P' db).1 (projOnto p x) : H) +
          ((P' db).2 (orthOnto p x) : H) + (block12 p b (orthOnto p x) : H))) : H) +
        ((P' da).2 (orthOnto p (((P' db).1 (projOnto p x) : H) +
          ((P' db).2 (orthOnto p x) : H) + (block12 p b (orthOnto p x) : H))) : H) +
        (block12 p a (orthOnto p (((P' db).1 (projOnto p x) : H) +
          ((P' db).2 (orthOnto p x) : H) + (block12 p b (orthOnto p x) : H))) : H)) =
      (((P' da).1 ((P' db).1 (projOnto p x)) : H) +
        ((P' da).2 ((P' db).2 (orthOnto p x)) : H) +
        (((P' da).1 (block12 p b (orthOnto p x)) : H) +
          (block12 p a ((P' db).2 (orthOnto p x)) : H)))
    simp only [map_add, hp1, hp0, ho1, ho0, Submodule.coe_add, add_zero, zero_add]
    abel
  refine ⟨⟨Q, hQ_rb⟩, ?_⟩
  rw [matchesOp_def, matchesProjOn_iff_block hp Set.univ Q]
  intro a _
  exact ⟨(hQ_blocks a).2.2.1, (hQ_blocks a).2.1⟩

lemma prodToMatchingProj_apply {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (P' : RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p)))
    (a : H →L[ℂ] H) :
    (prodToMatchingProj hp P').1 a =
      embed11 p (P' (block11 p a, block22 p a)).1 +
        embed22 p (P' (block11 p a, block22 p a)).2 +
        embed12 p (block12 p a) := rfl

/-- Right-inverse identity $\Phi \circ \Psi = \mathrm{id}$ in Theorem 3.6. -/
theorem matchingProjToProd_prodToMatchingProj {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (P' : RotaBaxterOperator (-1 : ℂ)
      ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p))) :
    matchingProjToProd hp (prodToMatchingProj hp P') = P' := by
  ext ⟨b₁, b₂⟩
  · simp [matchingProjToProd, prodToMatchingProj_apply,
      block11_embed11 hp, block11_embed22 hp,
      block12_embed11 hp, block12_embed22 hp, block22_embed11 hp, block22_embed22 hp]
    rfl
  · simp [matchingProjToProd, prodToMatchingProj_apply,
      block11_embed11 hp, block11_embed22 hp, block12_embed11 hp, block12_embed22 hp,
      block22_embed11 hp, block22_embed22 hp]
    rfl

/-- Sharp equivalence in Theorem 3.6 between weight-$-1$ Rota–Baxter operators $P$ on
$B(\mathcal{H})$ matching $p$ that vanish on bottom-left blocks and fix top-right blocks, and
weight-$-1$ Rota–Baxter operators on $B(\mathcal{H}_1) \times B(\mathcal{H}_2)$. -/
def matchingProjRotaBaxterEquivProd {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    { P : { P : RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) //
        MatchesOp (-1) p.toLinearMap P.toLinearMap } //
      ∀ a : H →L[ℂ] H,
        P.1 (embed12 p (block12 p a) + embed21 p (block21 p a)) = embed12 p (block12 p a) } ≃
      RotaBaxterOperator (-1 : ℂ)
        ((projRange p →L[ℂ] projRange p) × (orthRange p →L[ℂ] orthRange p)) where
  toFun P := matchingProjToProd hp P.1
  invFun P' := ⟨prodToMatchingProj hp P', fun a ↦ by
    simp only [prodToMatchingProj_apply, block11_add, block11_embed12 hp, block11_embed21 hp,
      block22_add, block22_embed12 hp, block22_embed21 hp, block12_add, block12_embed12 hp,
      block12_embed21 hp, add_zero]
    have h0 : ((0 : projRange p →L[ℂ] projRange p), (0 : orthRange p →L[ℂ] orthRange p)) = 0 :=
      rfl
    rw [h0, map_zero, Prod.fst_zero, Prod.snd_zero, embed11_zero, embed22_zero, zero_add,
      zero_add]⟩
  left_inv P := Subtype.ext <| Subtype.ext <| RotaBaxterOperator.ext fun a ↦ by
    have ha := block_decomposition p a
    have hPa : P.1.1 a =
        P.1.1 (embed11 p (block11 p a) + embed22 p (block22 p a)) +
          P.1.1 (embed12 p (block12 p a) + embed21 p (block21 p a)) := by
      conv_lhs => rw [← ha]
      rw [show embed11 p (block11 p a) + embed12 p (block12 p a) +
          embed21 p (block21 p a) + embed22 p (block22 p a) =
        (embed11 p (block11 p a) + embed22 p (block22 p a)) +
          (embed12 p (block12 p a) + embed21 p (block21 p a)) by abel, map_add]
    rw [P.2 a] at hPa
    change embed11 p (block11 p (P.1.1 (embed11 p (block11 p a) + embed22 p (block22 p a)))) +
      embed22 p (block22 p (P.1.1 (embed11 p (block11 p a) + embed22 p (block22 p a)))) +
      embed12 p (block12 p a) = P.1.1 a
    rw [hPa]
    congr 1
    set d := embed11 p (block11 p a) + embed22 p (block22 p a)
    have hbd := (matchesProjOn_iff_block hp Set.univ P.1.1.toLinearMap).mp P.1.2 d trivial
    have hb21 : block21 p (P.1.1 d) = 0 := hbd.1
    have hb12 : block12 p (P.1.1 d) = block12 p d := hbd.2
    have hd12 : block12 p d = 0 := by simp [d, block12_embed11 hp, block12_embed22 hp]
    have hde := block_decomposition p (P.1.1 d)
    rw [hb21, hb12, hd12, embed12_zero, embed21_zero, add_zero, add_zero] at hde
    exact hde
  right_inv P' := matchingProjToProd_prodToMatchingProj hp P'

end BlockMatchingAndEquiv

/-! ### Section 5: Direct Sums and Upper-Triangular Block Rota–Baxter Operators -/

section DirectSumAndUpperTriangular

/-- Lemma 3.8: If $P_1$ and $P_2$ are Rota–Baxter operators of weight $w \in R$ on $A_1$ and
$A_2$, respectively, then $(a_1, a_2) \mapsto (P_1(a_1), P_2(a_2))$ is a Rota–Baxter operator of
weight $w$ on $A_1 \times A_2$. -/
theorem IsRotaBaxterOperator.prod {R A₁ A₂ : Type*} [CommSemiring R]
    [NonUnitalSemiring A₁] [Module R A₁] [NonUnitalSemiring A₂] [Module R A₂]
    {w : R} {P₁ : A₁ →ₗ[R] A₁} {P₂ : A₂ →ₗ[R] A₂}
    (hP₁ : IsRotaBaxterOperator w P₁) (hP₂ : IsRotaBaxterOperator w P₂) :
    IsRotaBaxterOperator w (P₁.prodMap P₂) := by
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  ext
  · exact hP₁ a₁ b₁
  · exact hP₂ a₂ b₂

/-- Bundled product Rota–Baxter operator $P_1 \times P_2$ of weight $w$ on $A_1 \times A_2$. -/
def RotaBaxterOperator.prod {R A₁ A₂ : Type*} [CommSemiring R]
    [NonUnitalSemiring A₁] [Module R A₁] [NonUnitalSemiring A₂] [Module R A₂]
    {w : R} (P₁ : RotaBaxterOperator w A₁) (P₂ : RotaBaxterOperator w A₂) :
    RotaBaxterOperator w (A₁ × A₂) :=
  ⟨P₁.toLinearMap.prodMap P₂.toLinearMap,
    IsRotaBaxterOperator.prod P₁.isRotaBaxterOperator P₂.isRotaBaxterOperator⟩

@[simp, grind =]
lemma RotaBaxterOperator.prod_apply {R A₁ A₂ : Type*} [CommSemiring R]
    [NonUnitalSemiring A₁] [Module R A₁] [NonUnitalSemiring A₂] [Module R A₂]
    {w : R} (P₁ : RotaBaxterOperator w A₁) (P₂ : RotaBaxterOperator w A₂) (x : A₁ × A₂) :
    RotaBaxterOperator.prod P₁ P₂ x = (P₁ x.1, P₂ x.2) := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Upper-triangular block operator
$a \mapsto \begin{bmatrix} P_1(a_{11}) & a_{12} \\ 0 & P_2(a_{22}) \end{bmatrix}$ on
$B(\mathcal{H})$ built from operators $P_1$ on $B(\mathcal{H}_1)$ and $P_2$ on
$B(\mathcal{H}_2)$. -/
def upperTriangularBlockOp (p : H →L[ℂ] H)
    (P₁ : (projRange p →L[ℂ] projRange p) →ₗ[ℂ] (projRange p →L[ℂ] projRange p))
    (P₂ : (orthRange p →L[ℂ] orthRange p) →ₗ[ℂ] (orthRange p →L[ℂ] orthRange p)) :
    (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a :=
    embed11 p (P₁ (block11 p a)) + embed12 p (block12 p a) + embed22 p (P₂ (block22 p a))
  map_add' a b := by
    simp only [block11_add, block12_add, block22_add, map_add, embed11_add, embed12_add,
      embed22_add]
    abel
  map_smul' c a := by
    simp only [block11_smul, block12_smul, block22_smul, map_smul, RingHom.id_apply,
      embed11_smul, embed12_smul, embed22_smul, ← smul_add]

lemma upperTriangularBlockOp_apply (p : H →L[ℂ] H)
    (P₁ : (projRange p →L[ℂ] projRange p) →ₗ[ℂ] (projRange p →L[ℂ] projRange p))
    (P₂ : (orthRange p →L[ℂ] orthRange p) →ₗ[ℂ] (orthRange p →L[ℂ] orthRange p))
    (a : H →L[ℂ] H) :
    upperTriangularBlockOp p P₁ P₂ a =
      embed11 p (P₁ (block11 p a)) + embed12 p (block12 p a) + embed22 p (P₂ (block22 p a)) :=
  rfl

private lemma upperTriangularBlockOp_eq_prodToMatchingProj [CompleteSpace H] {p : H →L[ℂ] H}
    (hp : IsStarProjection p)
    {P₁ : (projRange p →L[ℂ] projRange p) →ₗ[ℂ] (projRange p →L[ℂ] projRange p)}
    {P₂ : (orthRange p →L[ℂ] orthRange p) →ₗ[ℂ] (orthRange p →L[ℂ] orthRange p)}
    (hP₁ : IsRotaBaxterOperator (-1 : ℂ) P₁) (hP₂ : IsRotaBaxterOperator (-1 : ℂ) P₂) :
    upperTriangularBlockOp p P₁ P₂ =
      (prodToMatchingProj hp (RotaBaxterOperator.prod ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩)).1.toLinearMap := by
  ext a : 1
  simp only [upperTriangularBlockOp_apply, RotaBaxterOperator.toLinearMap_apply,
    prodToMatchingProj_apply, RotaBaxterOperator.prod_apply, RotaBaxterOperator.mk_apply]
  abel

/-- Corollary 3.9 (Rota–Baxter property): For weight-$-1$ Rota–Baxter operators $P_1$ on
$B(\mathcal{H}_1)$ and $P_2$ on $B(\mathcal{H}_2)$, `upperTriangularBlockOp p P₁ P₂` is a
Rota–Baxter operator of weight $-1$ on $B(\mathcal{H})$. -/
theorem isRotaBaxterOperator_upperTriangularBlockOp [CompleteSpace H] {p : H →L[ℂ] H}
    (hp : IsStarProjection p)
    {P₁ : (projRange p →L[ℂ] projRange p) →ₗ[ℂ] (projRange p →L[ℂ] projRange p)}
    {P₂ : (orthRange p →L[ℂ] orthRange p) →ₗ[ℂ] (orthRange p →L[ℂ] orthRange p)}
    (hP₁ : IsRotaBaxterOperator (-1 : ℂ) P₁) (hP₂ : IsRotaBaxterOperator (-1 : ℂ) P₂) :
    IsRotaBaxterOperator (-1 : ℂ) (upperTriangularBlockOp p P₁ P₂) := by
  rw [upperTriangularBlockOp_eq_prodToMatchingProj hp hP₁ hP₂]
  exact (prodToMatchingProj hp (RotaBaxterOperator.prod ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩)).1.isRotaBaxterOperator

/-- Corollary 3.9 (matching property): `upperTriangularBlockOp p P₁ P₂` matches $p$ on
$B(\mathcal{H})$ at weight $-1$. -/
theorem matchesProj_upperTriangularBlockOp [CompleteSpace H] {p : H →L[ℂ] H}
    (hp : IsStarProjection p)
    {P₁ : (projRange p →L[ℂ] projRange p) →ₗ[ℂ] (projRange p →L[ℂ] projRange p)}
    {P₂ : (orthRange p →L[ℂ] orthRange p) →ₗ[ℂ] (orthRange p →L[ℂ] orthRange p)}
    (hP₁ : IsRotaBaxterOperator (-1 : ℂ) P₁) (hP₂ : IsRotaBaxterOperator (-1 : ℂ) P₂) :
    MatchesOp (-1) p.toLinearMap (upperTriangularBlockOp p P₁ P₂) := by
  rw [upperTriangularBlockOp_eq_prodToMatchingProj hp hP₁ hP₂]
  exact (prodToMatchingProj hp (RotaBaxterOperator.prod ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩)).2

/-- Bundled upper-triangular weight-$-1$ Rota–Baxter operator on $B(\mathcal{H})$ matching $p$. -/
def upperTriangularBlockOperator [CompleteSpace H] {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (P₁ : RotaBaxterOperator (-1 : ℂ) (projRange p →L[ℂ] projRange p))
    (P₂ : RotaBaxterOperator (-1 : ℂ) (orthRange p →L[ℂ] orthRange p)) :
    RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) :=
  ⟨upperTriangularBlockOp p P₁.toLinearMap P₂.toLinearMap,
    isRotaBaxterOperator_upperTriangularBlockOp hp P₁.isRotaBaxterOperator P₂.isRotaBaxterOperator⟩

end DirectSumAndUpperTriangular

/-! ### Section 6: Symmetric Matching Operators and Topological Irreducibility -/

section SymmetryAndIrreducibility

/-- Predicate asserting that an operator $P : A \to A$ commutes with the $\ast$-involution on a
subset $S \subseteq A$: $P(a^{\ast}) = P(a)^{\ast}$ for all $a \in S$. -/
def IsSymmetricOn {A : Type*} [Star A] (S : Set A) (P : A → A) : Prop :=
  ∀ a ∈ S, P (star a) = star (P a)

lemma isSymmetricOn_def {A : Type*} [Star A] (S : Set A) (P : A → A) :
    IsSymmetricOn S P = ∀ a ∈ S, P (star a) = star (P a) := rfl

@[simp, grind =]
lemma isSymmetricOn_iff {A : Type*} [Star A] (S : Set A) (P : A → A) :
    IsSymmetricOn S P ↔ ∀ a ∈ S, P (star a) = star (P a) := Iff.rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Proposition 3.10: If a $\mathbb{C}$-linear operator $P$ on $B(\mathcal{H})$ is symmetric on a
$\ast$-closed subset $S \subseteq B(\mathcal{H})$ and matches a star projection $p$ on $S$ at
weight $-1$, then every $a \in S$ has $a_{12} = 0$ and $a_{21} = 0$, i.e.,
$S \subseteq B(\mathcal{H}_1) \oplus B(\mathcal{H}_2)$. -/
theorem subalgebra_le_blockDiag_of_isSymmetric_matchesProjOn {p : H →L[ℂ] H}
    (hp : IsStarProjection p) (S : Set (H →L[ℂ] H)) (hS_star : ∀ a ∈ S, star a ∈ S)
    (P : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (hmatch : MatchesOpOn (-1) p.toLinearMap S P) (hsym : IsSymmetricOn S P) :
    ∀ a ∈ S, block12 p a = 0 ∧ block21 p a = 0 ∧ a ∈ Set.range (blockDiagEmbed hp) := by
  have := completeSpace_projRange hp
  have := completeSpace_orthRange hp
  have hb := (matchesProjOn_iff_block hp S P).mp hmatch
  have h12_eq_zero : ∀ b ∈ S, block12 p b = 0 := by
    intro b hbS
    have hstar21 : block21 p (P (star b)) = 0 := (hb (star b) (hS_star b hbS)).1
    rw [hsym b hbS, block21_star hp (P b)] at hstar21
    have hadj : (block12 p (P b)).adjoint.adjoint = (0 : projRange p →L[ℂ] orthRange p).adjoint :=
      congr_arg ContinuousLinearMap.adjoint hstar21
    rw [ContinuousLinearMap.adjoint_adjoint, map_zero, (hb b hbS).2] at hadj
    exact hadj
  intro a ha
  have ha12 : block12 p a = 0 := h12_eq_zero a ha
  have ha21 : block21 p a = 0 := by
    have hstar12 : block12 p (star a) = 0 := h12_eq_zero (star a) (hS_star a ha)
    rw [block12_star hp a] at hstar12
    have hadj : (block21 p a).adjoint.adjoint = (0 : orthRange p →L[ℂ] projRange p).adjoint :=
      congr_arg ContinuousLinearMap.adjoint hstar12
    rw [ContinuousLinearMap.adjoint_adjoint, map_zero] at hadj
    exact hadj
  refine ⟨ha12, ha21, ⟨(block11 p a, block22 p a), ?_⟩⟩
  have hde := block_decomposition p a
  rw [ha12, ha21, embed12_zero, embed21_zero, add_zero, add_zero] at hde
  exact hde

/-- A non-unital $\ast$-representation $\pi : A \to^{\ast} B(\mathcal{H})$ is topologically
irreducible if there is no proper nontrivial closed $\pi(A)$-invariant subspace $K \subseteq
\mathcal{H}$ ($K \neq \{0\}$, $K \neq \mathcal{H}$, and $\pi(a)(K) \subseteq K$ for all
$a \in A$). -/
def IsTopologicallyIrreducible {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ¬ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ ∀ a : A, ∀ x ∈ K, π a x ∈ K

lemma isTopologicallyIrreducible_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsTopologicallyIrreducible (A := A) π ↔
      ¬ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ ∀ a : A, ∀ x ∈ K, π a x ∈ K :=
  Iff.rfl

/-- Unital wrapper for topological irreducibility of a unital $\ast$-representation
$\pi : A \to^{\ast} B(\mathcal{H})$. -/
def IsTopologicallyIrreducibleUnital {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  IsTopologicallyIrreducible (A := A) π.toNonUnitalStarAlgHom

lemma isTopologicallyIrreducibleUnital_iff {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsTopologicallyIrreducibleUnital (A := A) π ↔
      IsTopologicallyIrreducible (A := A) π.toNonUnitalStarAlgHom :=
  Iff.rfl

/-- Corollary 3.11: A $\ast$-representation $\pi : A \to^{\ast} B(\mathcal{H})$ is topologically
irreducible if and only if there is no nontrivial star projection $p \in B(\mathcal{H})$
($p \neq 0$, $p \neq 1$) and weight-$-1$ Rota–Baxter operator $P$ on $B(\mathcal{H})$ that matches
$p$ on $\pi(A)$ and is symmetric on $\pi(A)$. -/
theorem isTopologicallyIrreducible_iff_no_symmetric_matchingProj
    {A : Type*} [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsTopologicallyIrreducible (A := A) π ↔
      ¬ ∃ (p : H →L[ℂ] H) (P : RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H)),
        IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
        MatchesOpOn (-1) p.toLinearMap (Set.range π) P ∧
        IsSymmetricOn (Set.range π) P := by
  constructor
  · rintro hirr ⟨p, P, hp, hp0, hp1, hmatch, hsym⟩
    apply hirr
    have hstar : ∀ b ∈ Set.range π, star b ∈ Set.range π := by
      rintro _ ⟨a, rfl⟩
      exact ⟨star a, map_star π a⟩
    have hdiag := subalgebra_le_blockDiag_of_isSymmetric_matchesProjOn hp (Set.range π) hstar
      P.toLinearMap hmatch hsym
    refine ⟨projRange p, isClosed_projRange hp, ?_, ?_, ?_⟩
    · intro hbot
      apply hp0
      ext x
      have hx : p x ∈ (⊥ : Submodule ℂ H) := hbot ▸ (⟨x, rfl⟩ : p x ∈ projRange p)
      exact hx
    · intro htop
      apply hp1
      ext x
      have hx : x ∈ projRange p := htop ▸ Submodule.mem_top
      exact (mem_projRange_iff hp x).mp hx
    · intro a x hx
      have h21 := (hdiag (π a) ⟨a, rfl⟩).2.1
      have hpx : p x = x := (mem_projRange_iff hp x).mp hx
      have h0 : (block21 p (π a) ⟨x, hx⟩ : H) = 0 := by rw [h21]; rfl
      change (1 - p) (π a x) = 0 at h0
      have hsub : π a x - p (π a x) = 0 := h0
      rw [mem_projRange_iff hp]
      exact (sub_eq_zero.mp hsub).symm
  · intro hno hirr
    apply hno
    obtain ⟨K, hK_closed, hK_bot, hK_top, hK_inv⟩ := hirr
    have := hK_closed.completeSpace_coe
    have := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    let p : H →L[ℂ] H := K.starProjection
    have hp : IsStarProjection p := isStarProjection_starProjection
    have := completeSpace_projRange hp
    have := completeSpace_orthRange hp
    have hp0 : p ≠ 0 := by
      intro hp0
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_bot
      have hpx : p x = x := Submodule.starProjection_eq_self_iff.mpr hxK
      simp [hp0] at hpx
      exact hx0 hpx.symm
    have hp1 : p ≠ 1 := by
      intro hp1
      apply hK_top
      rw [eq_top_iff]
      intro x _
      rw [← Submodule.starProjection_eq_self_iff]
      exact congr_arg (fun T : H →L[ℂ] H ↦ T x) hp1
    let P : RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H) :=
      upperTriangularBlockOperator hp
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _)
        (RotaBaxterOperator.negSmulId (-1 : ℂ) _)
    refine ⟨p, P, hp, hp0, hp1, ?_, ?_⟩
    · exact (matchesProj_upperTriangularBlockOp hp
        (isRotaBaxterOperator_neg_smul_id (-1 : ℂ))
        (isRotaBaxterOperator_neg_smul_id (-1 : ℂ))).matchesOpOn (Set.range π)
    · have h21_zero : ∀ a : A, block21 p (π a) = 0 := by
        intro a
        ext u
        have huK : (u : H) ∈ K := by
          have hu' : (u : H) ∈ projRange p := u.2
          simp only [projRange, p, Submodule.range_starProjection] at hu'
          exact hu'
        have hπuK : π a (u : H) ∈ K := hK_inv a (u : H) huK
        have hpπu : p (π a (u : H)) = π a (u : H) := Submodule.starProjection_eq_self_iff.mpr hπuK
        change (1 - p) (π a (u : H)) = 0
        change π a (u : H) - p (π a (u : H)) = 0
        rw [hpπu, sub_self]
      have hPb_eq : ∀ a : A, P (π a) = π a := by
        intro a
        have ha21 : block21 p (π a) = 0 := h21_zero a
        have ha12 : block12 p (π a) = 0 := by
          have hstar21 : block21 p (star (π a)) = 0 := by
            rw [← map_star]
            exact h21_zero (star a)
          rw [block21_star hp (π a)] at hstar21
          have hadj : (block12 p (π a)).adjoint.adjoint =
              (0 : projRange p →L[ℂ] orthRange p).adjoint :=
            congr_arg ContinuousLinearMap.adjoint hstar21
          rw [ContinuousLinearMap.adjoint_adjoint, map_zero] at hadj
          exact hadj
        have hde := block_decomposition p (π a)
        rw [ha12, ha21, embed12_zero, embed21_zero, add_zero, add_zero] at hde
        change upperTriangularBlockOp p
          (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap
          (RotaBaxterOperator.negSmulId (-1 : ℂ) _).toLinearMap (π a) = π a
        simpa [upperTriangularBlockOp_apply, RotaBaxterOperator.negSmulId_apply,
          ha12, embed12_zero] using hde
      rintro _ ⟨a, rfl⟩
      rw [← map_star, hPb_eq (star a), hPb_eq a, map_star]

/-- Corollary 3.11 (unital case): Topological irreducibility of a unital $\ast$-representation
$\pi : A \to^{\ast} B(\mathcal{H})$ characterized via symmetric matching projections. -/
theorem isTopologicallyIrreducibleUnital_iff_no_symmetric_matchingProj
    {A : Type*} [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsTopologicallyIrreducibleUnital (A := A) π ↔
      ¬ ∃ (p : H →L[ℂ] H) (P : RotaBaxterOperator (-1 : ℂ) (H →L[ℂ] H)),
        IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
        MatchesOpOn (-1) p.toLinearMap (Set.range π) P ∧
        IsSymmetricOn (Set.range π) P := by
  have hrange : Set.range π.toNonUnitalStarAlgHom = Set.range π := by
    ext b; rfl
  rw [IsTopologicallyIrreducibleUnital, isTopologicallyIrreducible_iff_no_symmetric_matchingProj,
    hrange]

end SymmetryAndIrreducibility

end Papers.arxiv_2109_07572
