module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction
public import TauCeti.RepresentationTheory.CharacterTable.Completeness
public import TauCeti.RepresentationTheory.CharacterTable.Determined
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Irreducible

/-!
# Finite Group Representations: General Theory and Theorem 1

This module formalizes the finite-group representation theory and Theorem 1 (`\label{Th1}`) of
Section 2.4 of Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem via group
representations* (`arXiv:2106.06346`), in Lean under standard Lean axioms.

## Main declarations

* `MatRep`, `RealMatRep`, `RealMatRep.toComplex`: complex and real matrix representations of
  degree $n$ and scalar extension $\mathrm{GL}_n(\mathbb{R}) \to \mathrm{GL}_n(\mathbb{C})$.
* `MatRep.toRepresentation`, `MatRep.toFDRep`: canonical bridges from matrix representations to
  module-level and finite-dimensional bundled representations.
* `matRepDirectSum`, `matRepSigmaSum`, `matRepMultiSum`: binary, indexed-family, and
  multiplicity-weighted block-diagonal direct sums of matrix representations.
* `MatRepEquiv`, `MatRepEquivHet`, `IsReducibleMatRep`, `IsIrreducibleMatRep`: matrix similarity
  equivalence and reducibility/irreducibility of matrix representations, proved equivalent to
  `Representation.Equiv` and `Representation.IsIrreducible` for finite groups.
* `matCharacter`, `charInner`: matrix trace character and normalized Hermitian inner product on
  group functions, together with character invariance, determination of representations by their
  characters, Kronecker orthonormality, dimension of the character span, and the complete
  irreducible decomposition theorem (`exists_irreducible_matRep_family_conjClasses` and
  `matRep_decomposition_of_irreducible_family`).

## Source correspondence

* Section 2.4 (`main_rev.tex`, lines 224–291, including Theorem 1 `\label{Th1}`):
  `MatRep`, `matRepDirectSum`, `matRepSigmaSum`, `matRepMultiSum`, `MatRepEquiv`,
  `MatRepEquivHet`, `IsReducibleMatRep`, `IsIrreducibleMatRep`, `matCharacter`, `charInner`,
  `charInner_irreducible`, `finrank_span_characters_eq_card_conjClasses`,
  `exists_irreducible_matRep_family_conjClasses`, `matRep_decomposition_of_irreducible_family`.
-/

@[expose] public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators Matrix Polynomial

/-! ### Section 2.4: Complex and Real Matrix Representations -/

/-- A complex matrix representation of a group `G` of degree `n`, modeled as a group homomorphism
into $\mathrm{GL}_n(\mathbb{C})$. -/
abbrev MatRep (G : Type*) [Group G] (n : ℕ) :=
  G →* Matrix.GeneralLinearGroup (Fin n) ℂ

/-- A real matrix representation of a group `G` of degree `n`, modeled as a group homomorphism
into $\mathrm{GL}_n(\mathbb{R})$. -/
abbrev RealMatRep (G : Type*) [Group G] (n : ℕ) :=
  G →* Matrix.GeneralLinearGroup (Fin n) ℝ

/-- Scalar extension of a real matrix representation of degree `n` to a complex matrix
representation of degree `n` along $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
noncomputable def RealMatRep.toComplex {G : Type*} [Group G] {n : ℕ}
    (D : RealMatRep G n) : MatRep G n :=
  (Matrix.GeneralLinearGroup.map Complex.ofRealHom).comp D

@[simp]
theorem RealMatRep.toComplex_apply_val {G : Type*} [Group G] {n : ℕ}
    (D : RealMatRep G n) (A : G) :
    (D.toComplex A).1 = (D A).1.map Complex.ofRealHom :=
  rfl

@[simp]
theorem RealMatRep.toComplex_apply_entry {G : Type*} [Group G] {n : ℕ}
    (D : RealMatRep G n) (A : G) (i j : Fin n) :
    (D.toComplex A).1 i j = ((D A).1 i j : ℂ) :=
  rfl

/-- View a complex matrix representation `D` of degree `n` as a linear representation of `G` on
the coordinate space `Fin n → ℂ` acting by matrix-vector multiplication. -/
noncomputable def MatRep.toRepresentation {G : Type*} [Group G] {n : ℕ}
    (D : MatRep G n) : Representation ℂ G (Fin n → ℂ) where
  toFun A := Matrix.mulVecLin (D A).1
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' A B := by simp [Module.End.mul_eq_comp, Matrix.mulVecLin_mul]

@[simp]
theorem MatRep.toRepresentation_apply {G : Type*} [Group G] {n : ℕ}
    (D : MatRep G n) (A : G) :
    D.toRepresentation A = Matrix.mulVecLin (D A).1 :=
  rfl

/-- View a complex matrix representation `D` of degree `n` as a bundled finite-dimensional
representation in `FDRep ℂ G`. -/
noncomputable def MatRep.toFDRep {G : Type*} [Group G] {n : ℕ}
    (D : MatRep G n) : FDRep ℂ G :=
  FDRep.of D.toRepresentation

@[simp]
theorem MatRep.toFDRep_character {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) :
    D.toFDRep.character = D.toRepresentation.character :=
  rfl

/-- Turn a `ℂ`-linear representation on `Fin n → ℂ` back into a matrix representation in
$\mathrm{GL}_n(\mathbb{C})$. -/
private noncomputable def matRepOfRepresentation {G : Type*} [Group G] {n : ℕ}
    (ρ : Representation ℂ G (Fin n → ℂ)) : MatRep G n :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.toHomUnits

private theorem matRepOfRepresentation_apply_val {G : Type*} [Group G] {n : ℕ}
    (ρ : Representation ℂ G (Fin n → ℂ)) (A : G) :
    (matRepOfRepresentation ρ A).1 = LinearMap.toMatrix' (ρ A) :=
  rfl

private theorem toRepresentation_matRepOfRepresentation {G : Type*} [Group G] {n : ℕ}
    (ρ : Representation ℂ G (Fin n → ℂ)) :
    MatRep.toRepresentation (matRepOfRepresentation ρ) = ρ := by
  ext A v i
  simp [MatRep.toRepresentation, matRepOfRepresentation_apply_val]

/-! ### Direct Sums of Matrix Representations -/

/-- Reindexing of general linear groups induced by a bijection of finite index types. -/
def glReindex {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    [CommRing R] (e : ι ≃ κ) :
    Matrix.GeneralLinearGroup ι R ≃* Matrix.GeneralLinearGroup κ R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv

@[simp]
theorem glReindex_apply_val {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    [Fintype ι] [Fintype κ] [CommRing R] (e : ι ≃ κ) (M : Matrix.GeneralLinearGroup ι R) :
    (glReindex e M).1 = Matrix.reindex e e M.1 :=
  rfl

/-- Canonical equivalence `(Σ i : Fin k, Fin (deg i)) ≃ Fin (∑ i, deg i)` used to index
block-diagonal sums of matrix representations. -/
def sigmaFinEquiv : ∀ {k : ℕ} (deg : Fin k → ℕ),
    (Σ i : Fin k, Fin (deg i)) ≃ Fin (∑ i, deg i)
  | 0, _ =>
    { toFun := fun x => Fin.elim0 x.1
      invFun := fun x => Fin.elim0 x
      left_inv := fun x => Fin.elim0 x.1
      right_inv := fun x => Fin.elim0 x }
  | k + 1, deg =>
    let e1 : (Σ i : Fin (k + 1), Fin (deg i)) ≃
        Fin (deg 0) ⊕ (Σ i : Fin k, Fin (deg i.succ)) :=
      { toFun := fun ⟨i, j⟩ =>
          Fin.cases (motive := fun i => Fin (deg i) →
              Fin (deg 0) ⊕ (Σ s : Fin k, Fin (deg s.succ)))
            (fun j0 => Sum.inl j0) (fun s js => Sum.inr ⟨s, js⟩) i j
        invFun := Sum.elim (fun j0 => ⟨0, j0⟩) (fun x => ⟨x.1.succ, x.2⟩)
        left_inv := fun ⟨i, j⟩ => by
          refine Fin.cases (motive := fun i => ∀ j : Fin (deg i),
            Sum.elim (fun j0 => (⟨0, j0⟩ : Σ t, Fin (deg t)))
              (fun (x : Σ s : Fin k, Fin (deg s.succ)) =>
                (⟨x.1.succ, x.2⟩ : Σ t, Fin (deg t)))
              (Fin.cases (fun j0 => Sum.inl j0) (fun s js => Sum.inr ⟨s, js⟩) i j) = ⟨i, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i j
        right_inv := fun x => by rcases x with j0 | ⟨s, js⟩ <;> rfl }
    e1.trans (((Equiv.refl (Fin (deg 0))).sumCongr (sigmaFinEquiv (fun i => deg i.succ))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ deg).symm)))

/-- Binary block-diagonal direct sum $D_1 \oplus D_2$ of complex matrix representations of degrees
$n_1$ and $n_2$, yielding a matrix representation of degree $n_1 + n_2$. -/
noncomputable def matRepDirectSum {G : Type*} [Group G] {n₁ n₂ : ℕ}
    (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) : MatRep G (n₁ + n₂) :=
  (glReindex finSumFinEquiv).toMonoidHom.comp
    { toFun := fun A =>
        ⟨Matrix.fromBlocks (D₁ A).1 0 0 (D₂ A).1,
         Matrix.fromBlocks (D₁ A⁻¹).1 0 0 (D₂ A⁻¹).1,
         by simp [Matrix.fromBlocks_multiply],
         by simp [Matrix.fromBlocks_multiply]⟩
      map_one' := by
        apply Units.ext
        simp
      map_mul' := fun A B => by
        apply Units.ext
        simp [Matrix.fromBlocks_multiply] }

@[simp]
theorem matRepDirectSum_apply_val {G : Type*} [Group G] {n₁ n₂ : ℕ}
    (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) (A : G) :
    (matRepDirectSum D₁ D₂ A).1 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (D₁ A).1 0 0 (D₂ A).1) :=
  rfl

/-- Finite indexed block-diagonal direct sum $D_1 \oplus \dots \oplus D_k$ of complex matrix
representations of degrees $\mathrm{deg}(i)$, yielding a representation of degree
$\sum_i \mathrm{deg}(i)$. -/
noncomputable def matRepSigmaSum {G : Type*} [Group G] {k : ℕ} {deg : Fin k → ℕ}
    (D : ∀ i : Fin k, MatRep G (deg i)) : MatRep G (∑ i, deg i) :=
  (glReindex (sigmaFinEquiv deg)).toMonoidHom.comp
    ((Units.map (Matrix.blockDiagonal'RingHom (fun i => Fin (deg i)) ℂ).toMonoidHom).comp
      (MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.pi D)))

@[simp]
theorem matRepSigmaSum_apply_val {G : Type*} [Group G] {k : ℕ} {deg : Fin k → ℕ}
    (D : ∀ i : Fin k, MatRep G (deg i)) (A : G) :
    (matRepSigmaSum D A).1 =
      Matrix.reindex (sigmaFinEquiv deg) (sigmaFinEquiv deg)
        (Matrix.blockDiagonal' (fun i => (D i A).1)) :=
  rfl

/-- Canonical equivalence `(Σ i : Fin h, Fin (deg i) × Fin (mult i)) ≃ Fin (∑ i, mult i * deg i)`
for multiplicity-weighted direct sums. -/
def sigmaMultFinEquiv {h : ℕ} (mult deg : Fin h → ℕ) :
    (Σ i : Fin h, Fin (deg i) × Fin (mult i)) ≃ Fin (∑ i, mult i * deg i) :=
  (Equiv.sigmaCongrRight fun _ => (Equiv.prodComm _ _).trans finProdFinEquiv).trans
    (sigmaFinEquiv fun i => mult i * deg i)

/-- Multiplicity-weighted direct sum $n_1 D_1 \oplus \dots \oplus n_h D_h$ of a family of matrix
representations, of total degree $\sum_i \mathrm{mult}(i) \cdot \mathrm{deg}(i)$. -/
noncomputable def matRepMultiSum {G : Type*} [Group G] {h : ℕ} {deg : Fin h → ℕ}
    (mult : Fin h → ℕ) (D : ∀ i : Fin h, MatRep G (deg i)) :
    MatRep G (∑ i, mult i * deg i) :=
  (glReindex (sigmaMultFinEquiv mult deg)).toMonoidHom.comp
    ((Units.map
      (Matrix.blockDiagonal'RingHom (fun i => Fin (deg i) × Fin (mult i)) ℂ).toMonoidHom).comp
      (MulEquiv.piUnits.symm.toMonoidHom.comp
        (MonoidHom.pi fun i =>
          (Units.map
            (Matrix.blockDiagonalRingHom (Fin (deg i)) (Fin (mult i)) ℂ).toMonoidHom).comp
            (MulEquiv.piUnits.symm.toMonoidHom.comp
              (MonoidHom.pi fun _ : Fin (mult i) => D i)))))

@[simp]
theorem matRepMultiSum_apply_val {G : Type*} [Group G] {h : ℕ} {deg : Fin h → ℕ}
    (mult : Fin h → ℕ) (D : ∀ i : Fin h, MatRep G (deg i)) (A : G) :
    (matRepMultiSum mult D A).1 =
      Matrix.reindex (sigmaMultFinEquiv mult deg) (sigmaMultFinEquiv mult deg)
        (Matrix.blockDiagonal'
          (fun i => Matrix.blockDiagonal (fun _ : Fin (mult i) => (D i A).1))) :=
  rfl

/-! ### Equivalence, Reducibility, and Irreducibility of Matrix Representations -/

/-- Two complex matrix representations `D₁` and `D₂` of the same degree `n` are equivalent if
there exists $P \in \mathrm{GL}_n(\mathbb{C})$ such that $D_2(A) = P D_1(A) P^{-1}$ for all
$A \in G$. -/
def MatRepEquiv {G : Type*} [Group G] {n : ℕ} (D₁ D₂ : MatRep G n) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ A : G, (D₂ A).1 = P.1 * (D₁ A).1 * (P⁻¹).1

theorem MatRepEquiv.refl {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) : MatRepEquiv D D :=
  ⟨1, fun A => by simp⟩

theorem MatRepEquiv.symm {G : Type*} [Group G] {n : ℕ} {D₁ D₂ : MatRep G n}
    (h : MatRepEquiv D₁ D₂) : MatRepEquiv D₂ D₁ := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P⁻¹, fun A => ?_⟩
  rw [hP A]
  simp [Matrix.mul_assoc]

theorem MatRepEquiv.trans {G : Type*} [Group G] {n : ℕ} {D₁ D₂ D₃ : MatRep G n}
    (h₁₂ : MatRepEquiv D₁ D₂) (h₂₃ : MatRepEquiv D₂ D₃) : MatRepEquiv D₁ D₃ := by
  obtain ⟨P, hP⟩ := h₁₂
  obtain ⟨Q, hQ⟩ := h₂₃
  refine ⟨Q * P, fun A => ?_⟩
  rw [hQ A, hP A, mul_inv_rev]
  simp [Matrix.mul_assoc]

/-- Heterogeneous-degree equivalence of matrix representations: `D₁` of degree `n₁` and `D₂` of
degree `n₂` are equivalent when `n₁ = n₂` and the degree-cast of `D₁` is matrix-equivalent to
`D₂`. -/
def MatRepEquivHet {G : Type*} [Group G] {n₁ n₂ : ℕ}
    (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) : Prop :=
  ∃ h : n₁ = n₂, MatRepEquiv (h ▸ D₁) D₂

theorem MatRepEquivHet.refl {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) :
    MatRepEquivHet D D :=
  ⟨rfl, MatRepEquiv.refl D⟩

theorem MatRepEquivHet.symm {G : Type*} [Group G] {n₁ n₂ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂} (h : MatRepEquivHet D₁ D₂) :
    MatRepEquivHet D₂ D₁ := by
  obtain ⟨rfl, h'⟩ := h
  exact ⟨rfl, h'.symm⟩

theorem MatRepEquivHet.trans {G : Type*} [Group G] {n₁ n₂ n₃ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂} {D₃ : MatRep G n₃}
    (h₁₂ : MatRepEquivHet D₁ D₂) (h₂₃ : MatRepEquivHet D₂ D₃) :
    MatRepEquivHet D₁ D₃ := by
  obtain ⟨rfl, h₁₂'⟩ := h₁₂
  obtain ⟨rfl, h₂₃'⟩ := h₂₃
  exact ⟨rfl, h₁₂'.trans h₂₃'⟩

@[simp]
theorem matRepEquivHet_same_iff {G : Type*} [Group G] {n : ℕ} (D₁ D₂ : MatRep G n) :
    MatRepEquivHet D₁ D₂ ↔ MatRepEquiv D₁ D₂ :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- Matrix equivalence of degree-`n` representations coincides with module-level equivalence of
their induced representations on `Fin n → ℂ`. -/
theorem matRepEquiv_iff_nonempty_equiv {G : Type*} [Group G] {n : ℕ} (D₁ D₂ : MatRep G n) :
    MatRepEquiv D₁ D₂ ↔ Nonempty (D₁.toRepresentation.Equiv D₂.toRepresentation) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨Representation.Equiv.mk (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv fun A => ?_⟩
    apply LinearMap.ext
    intro v
    have hmul : (D₂ A).1 * P.1 = P.1 * (D₁ A).1 := by
      rw [hP A, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    change P.1 *ᵥ ((D₁ A).1 *ᵥ v) = (D₂ A).1 *ᵥ (P.1 *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul]
  · rintro ⟨φ⟩
    let P : Matrix.GeneralLinearGroup (Fin n) ℂ :=
      Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv φ.toLinearEquiv)
    have hP_lin : Matrix.mulVecLin P.1 = φ.toLinearEquiv.toLinearMap := by
      change (Matrix.GeneralLinearGroup.toLin P : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) =
        φ.toLinearEquiv.toLinearMap
      rw [MulEquiv.apply_symm_apply]
      rfl
    refine ⟨P, fun A => ?_⟩
    have hint : Matrix.toLin' ((D₂ A).1 * P.1) = Matrix.toLin' (P.1 * (D₁ A).1) := by
      change Matrix.mulVecLin ((D₂ A).1 * P.1) = Matrix.mulVecLin (P.1 * (D₁ A).1)
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hP_lin]
      exact (φ.toIntertwiningMap.isIntertwining' A).symm
    have hmul : (D₂ A).1 * P.1 = P.1 * (D₁ A).1 := Matrix.toLin'.injective hint
    calc
      (D₂ A).1 = (D₂ A).1 * (P.1 * (P⁻¹).1) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = ((D₂ A).1 * P.1) * (P⁻¹).1 := (Matrix.mul_assoc _ _ _).symm
      _ = P.1 * (D₁ A).1 * (P⁻¹).1 := by rw [hmul]

/-- Heterogeneous matrix equivalence coincides with module-level equivalence of the induced
coordinate-space representations. -/
theorem matRepEquivHet_iff_nonempty_equiv {G : Type*} [Group G] {n₁ n₂ : ℕ}
    (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) :
    MatRepEquivHet D₁ D₂ ↔ Nonempty (D₁.toRepresentation.Equiv D₂.toRepresentation) := by
  constructor
  · rintro ⟨rfl, h⟩
    exact (matRepEquiv_iff_nonempty_equiv D₁ D₂).mp h
  · rintro ⟨φ⟩
    have hn : n₁ = n₂ := by
      have hfr := φ.toLinearEquiv.finrank_eq
      simpa [Module.finrank_fin_fun] using hfr
    subst hn
    exact ⟨rfl, (matRepEquiv_iff_nonempty_equiv D₁ D₂).mpr ⟨φ⟩⟩

/-- Direct sum of matrix representations corresponds to the product of module representations. -/
private noncomputable def matRepDirectSumEquivProd {G : Type*} [Group G] {n₁ n₂ : ℕ}
    (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) :
    (matRepDirectSum D₁ D₂).toRepresentation.Equiv
      (D₁.toRepresentation.prod D₂.toRepresentation) := by
  let e : ((Fin n₁ → ℂ) × (Fin n₂ → ℂ)) ≃ₗ[ℂ] (Fin (n₁ + n₂) → ℂ) :=
    { toFun := fun p k => Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
      invFun := fun v => (fun i => v (finSumFinEquiv (Sum.inl i)),
                          fun j => v (finSumFinEquiv (Sum.inr j)))
      map_add' := fun p q => by
        funext k
        change Sum.elim (p.1 + q.1) (p.2 + q.2) (finSumFinEquiv.symm k) =
          Sum.elim p.1 p.2 (finSumFinEquiv.symm k) + Sum.elim q.1 q.2 (finSumFinEquiv.symm k)
        rcases finSumFinEquiv.symm k with i | j <;> rfl
      map_smul' := fun c p => by
        funext k
        change Sum.elim (c • p.1) (c • p.2) (finSumFinEquiv.symm k) =
          c • Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
        rcases finSumFinEquiv.symm k with i | j <;> rfl
      left_inv := fun p => by
        ext i <;> simp
      right_inv := fun v => by
        funext k
        change Sum.elim (fun i => v (finSumFinEquiv (Sum.inl i)))
          (fun j => v (finSumFinEquiv (Sum.inr j))) (finSumFinEquiv.symm k) = v k
        rcases h : finSumFinEquiv.symm k with i | j
        · exact congrArg v ((finSumFinEquiv.eq_symm_apply).mp h.symm)
        · exact congrArg v ((finSumFinEquiv.eq_symm_apply).mp h.symm) }
  refine (Representation.Equiv.mk e fun A => ?_).symm
  apply LinearMap.ext
  intro p
  funext k
  change Sum.elim ((D₁ A).1 *ᵥ p.1) ((D₂ A).1 *ᵥ p.2) (finSumFinEquiv.symm k) =
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (D₁ A).1 0 0 (D₂ A).1) *ᵥ
      fun m => Sum.elim p.1 p.2 (finSumFinEquiv.symm m)) k
  have hsum :
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (D₁ A).1 0 0 (D₂ A).1) *ᵥ
        fun m => Sum.elim p.1 p.2 (finSumFinEquiv.symm m)) k =
      (Matrix.fromBlocks (D₁ A).1 0 0 (D₂ A).1 *ᵥ Sum.elim p.1 p.2) (finSumFinEquiv.symm k) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
  rw [hsum, Matrix.fromBlocks_mulVec]
  rcases finSumFinEquiv.symm k with i | j <;> simp

/-- A matrix representation `D` of degree `n` is reducible if it is equivalent to a direct sum
$D_1 \oplus D_2$ of two matrix representations of positive degrees $n_1, n_2 > 0$. -/
def IsReducibleMatRep {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) : Prop :=
  ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧
    ∃ (D₁ : MatRep G n₁) (D₂ : MatRep G n₂), MatRepEquivHet D (matRepDirectSum D₁ D₂)

/-- A matrix representation `D` of degree `n` is irreducible if it has positive degree (`0 < n`)
and is not reducible. -/
def IsIrreducibleMatRep {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) : Prop :=
  0 < n ∧ ¬ IsReducibleMatRep D

/-- For a finite group `G`, matrix irreducibility of `D` is equivalent to module-level
irreducibility of `D.toRepresentation` (by Maschke's complete reducibility theorem). -/
theorem isIrreducibleMatRep_iff_isIrreducible {G : Type*} [Group G] [Finite G] {n : ℕ}
    (D : MatRep G n) :
    IsIrreducibleMatRep D ↔ D.toRepresentation.IsIrreducible := by
  constructor
  · rintro ⟨hn, hnotred⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Fin n → ℂ) := inferInstance
    have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    refine ⟨fun S => ?_⟩
    by_contra! hS
    obtain ⟨hS_bot, hS_top⟩ := hS
    obtain ⟨T, hST⟩ := exists_isCompl S
    have hT_bot : T ≠ ⊥ := by
      rintro rfl
      exact hS_top (eq_top_of_isCompl_bot hST)
    have hS_pos : 0 < Module.finrank ℂ S.toSubmodule := by
      have hsub : S.toSubmodule ≠ ⊥ := fun h =>
        hS_bot (Subrepresentation.toSubmodule_injective
          (h.trans Subrepresentation.toSubmodule_bot.symm))
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvS⟩, Subtype.coe_ne_coe.mp hv0⟩
    have hT_pos : 0 < Module.finrank ℂ T.toSubmodule := by
      have hsub : T.toSubmodule ≠ ⊥ := fun h =>
        hT_bot (Subrepresentation.toSubmodule_injective
          (h.trans Subrepresentation.toSubmodule_bot.symm))
      obtain ⟨v, hvT, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvT⟩, Subtype.coe_ne_coe.mp hv0⟩
    set n₁ := Module.finrank ℂ S.toSubmodule
    set n₂ := Module.finrank ℂ T.toSubmodule
    let bS : S.toSubmodule ≃ₗ[ℂ] (Fin n₁ → ℂ) := (Module.finBasis ℂ S.toSubmodule).equivFun
    let bT : T.toSubmodule ≃ₗ[ℂ] (Fin n₂ → ℂ) := (Module.finBasis ℂ T.toSubmodule).equivFun
    let ρ₁ : Representation ℂ G (Fin n₁ → ℂ) :=
      { toFun g := bS.conj (S.toRepresentation g)
        map_one' := by simp [Module.End.one_eq_id, LinearEquiv.conj_id]
        map_mul' g h := by simp [Module.End.mul_eq_comp, LinearEquiv.conj_comp] }
    let ρ₂ : Representation ℂ G (Fin n₂ → ℂ) :=
      { toFun g := bT.conj (T.toRepresentation g)
        map_one' := by simp [Module.End.one_eq_id, LinearEquiv.conj_id]
        map_mul' g h := by simp [Module.End.mul_eq_comp, LinearEquiv.conj_comp] }
    let eProd : (S.toRepresentation.prod T.toRepresentation).Equiv (ρ₁.prod ρ₂) :=
      Representation.Equiv.mk (bS.prodCongr bT) fun g => LinearMap.ext fun v => by
        ext <;> simp [ρ₁, ρ₂, LinearEquiv.conj_apply_apply]
    let D₁ := matRepOfRepresentation ρ₁
    let D₂ := matRepOfRepresentation ρ₂
    have hρ₁ : D₁.toRepresentation = ρ₁ := toRepresentation_matRepOfRepresentation ρ₁
    have hρ₂ : D₂.toRepresentation = ρ₂ := toRepresentation_matRepOfRepresentation ρ₂
    have hequiv : Nonempty (D.toRepresentation.Equiv (matRepDirectSum D₁ D₂).toRepresentation) := by
      refine ⟨(Subrepresentation.equivProdOfIsCompl hST).trans
        (eProd.trans ?_)⟩
      rw [← hρ₁, ← hρ₂]
      exact (matRepDirectSumEquivProd D₁ D₂).symm
    exact hnotred ⟨n₁, n₂, hS_pos, hT_pos, D₁, D₂,
      (matRepEquivHet_iff_nonempty_equiv D (matRepDirectSum D₁ D₂)).mpr hequiv⟩
  · intro hirr
    have hn : 0 < n := by
      simpa [Module.finrank_fin_fun] using hirr.finrank_pos
    refine ⟨hn, ?_⟩
    rintro ⟨n₁, n₂, hn₁, hn₂, D₁, D₂, heq⟩
    obtain ⟨φ⟩ := (matRepEquivHet_iff_nonempty_equiv D (matRepDirectSum D₁ D₂)).mp heq
    let ψ := φ.trans (matRepDirectSumEquivProd D₁ D₂)
    have hirr_prod : (D₁.toRepresentation.prod D₂.toRepresentation).IsIrreducible :=
      Representation.isIrreducible_of_linearEquiv ψ.toLinearEquiv
        (fun g v => by simpa using LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) v)
        hirr
    let S : Subrepresentation (D₁.toRepresentation.prod D₂.toRepresentation) :=
      { toSubmodule := LinearMap.ker (LinearMap.snd ℂ (Fin n₁ → ℂ) (Fin n₂ → ℂ))
        apply_mem_toSubmodule := fun g v hv => by
          simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hv ⊢
          simp [hv] }
    rcases eq_bot_or_eq_top S with hbot | htop
    · have : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
      let v : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) := (fun _ => 1, 0)
      have hvS : v ∈ S.toSubmodule := by simp [S, v]
      rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvS
      have h10 : (1 : ℂ) = 0 := congrFun (congrArg Prod.fst hvS) ⟨0, hn₁⟩
      exact one_ne_zero h10
    · have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
      let w : (Fin n₁ → ℂ) × (Fin n₂ → ℂ) := (0, fun _ => 1)
      have hwS : w ∈ S.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]
        exact Submodule.mem_top
      simp only [S, LinearMap.mem_ker, LinearMap.snd_apply, w] at hwS
      have h10 : (1 : ℂ) = 0 := congrFun hwS ⟨0, hn₂⟩
      exact one_ne_zero h10

/-! ### Characters, Hermitian Inner Product, and Theorem 1 -/

private theorem trace_reindex {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (e : ι ≃ κ) (M : Matrix ι ι R) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp fun i => M i i

private theorem trace_fromBlocks {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- The character $\chi(A) = \mathrm{Tr}(D(A))$ of a complex matrix representation `D`. -/
noncomputable def matCharacter {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) (A : G) : ℂ :=
  Matrix.trace (D A).1

@[simp]
theorem matCharacter_apply {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) (A : G) :
    matCharacter D A = Matrix.trace (D A).1 :=
  rfl

/-- The matrix trace character agrees with `Representation.character` on the induced module
representation. -/
theorem matCharacter_eq_character {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) :
    matCharacter D = D.toRepresentation.character := by
  ext A
  change Matrix.trace (D A).1 = LinearMap.trace ℂ (Fin n → ℂ) (D A).1.toLin'
  exact (Matrix.trace_toLin'_eq (D A).1).symm

theorem matCharacter_one {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) :
    matCharacter D 1 = n := by
  simp [matCharacter]

theorem matCharacter_toComplex {G : Type*} [Group G] {n : ℕ} (D : RealMatRep G n) (A : G) :
    matCharacter D.toComplex A = ((Matrix.trace (D A).1 : ℝ) : ℂ) := by
  rw [matCharacter_apply, RealMatRep.toComplex_apply_val]
  exact (AddMonoidHom.map_trace Complex.ofRealHom (D A).1).symm

theorem matCharacter_directSum {G : Type*} [Group G] {n₁ n₂ : ℕ}
    (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) (A : G) :
    matCharacter (matRepDirectSum D₁ D₂) A = matCharacter D₁ A + matCharacter D₂ A := by
  rw [matCharacter_apply, matRepDirectSum_apply_val, trace_reindex, trace_fromBlocks]
  rfl

theorem matCharacter_sigmaSum {G : Type*} [Group G] {k : ℕ} {deg : Fin k → ℕ}
    (D : ∀ i : Fin k, MatRep G (deg i)) (A : G) :
    matCharacter (matRepSigmaSum D) A = ∑ i, matCharacter (D i) A := by
  rw [matCharacter_apply, matRepSigmaSum_apply_val, trace_reindex, Matrix.trace_blockDiagonal']
  rfl

theorem matCharacter_multiSum {G : Type*} [Group G] {h : ℕ} {deg : Fin h → ℕ}
    (mult : Fin h → ℕ) (D : ∀ i : Fin h, MatRep G (deg i)) (A : G) :
    matCharacter (matRepMultiSum mult D) A = ∑ i, (mult i : ℂ) * matCharacter (D i) A := by
  rw [matCharacter_apply, matRepMultiSum_apply_val, trace_reindex, Matrix.trace_blockDiagonal']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_blockDiagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, matCharacter_apply]

/-- Equivalent matrix representations have identical characters. -/
theorem matCharacter_eq_of_equiv {G : Type*} [Group G] {n₁ n₂ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂} (h : MatRepEquivHet D₁ D₂) :
    matCharacter D₁ = matCharacter D₂ := by
  obtain ⟨φ⟩ := (matRepEquivHet_iff_nonempty_equiv D₁ D₂).mp h
  rw [matCharacter_eq_character, matCharacter_eq_character]
  exact Representation.char_iso φ

/-- Over $\mathbb{C}$, finite-group matrix representations with the same character are
equivalent. -/
theorem matRepEquivHet_of_matCharacter_eq {G : Type*} [Group G] [Finite G] {n₁ n₂ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂} (h : matCharacter D₁ = matCharacter D₂) :
    MatRepEquivHet D₁ D₂ := by
  rw [matCharacter_eq_character, matCharacter_eq_character] at h
  exact (matRepEquivHet_iff_nonempty_equiv D₁ D₂).mpr
    (Representation.nonempty_equiv_of_character_eq D₁.toRepresentation D₂.toRepresentation h)

/-- Characters of matrix representations are class functions (invariant under conjugation). -/
theorem matCharacter_conj {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) (A B : G) :
    matCharacter D (B * A * B⁻¹) = matCharacter D A := by
  rw [matCharacter_eq_character]
  exact D.toRepresentation.char_conj A B

theorem matCharacter_mem_classFunction {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) :
    matCharacter D ∈ TauCeti.ClassFunction ℂ G :=
  TauCeti.ClassFunction.mem_iff.mpr (matCharacter_conj D)

theorem matCharacter_mem_virtualCharacters {G : Type*} [Group G] {n : ℕ} (D : MatRep G n) :
    matCharacter D ∈ TauCeti.virtualCharacters ℂ G := by
  rw [matCharacter_eq_character, ← D.toFDRep_character]
  exact TauCeti.character_mem_virtualCharacters D.toFDRep

/-- For any finite group `G`, complex conjugation of a matrix character evaluates the character at
the inverse group element: $\overline{\chi(A)} = \chi(A^{-1})$. -/
theorem star_matCharacter_apply {G : Type*} [Group G] [Finite G] {n : ℕ}
    (D : MatRep G n) (A : G) :
    star (matCharacter D A) = matCharacter D A⁻¹ :=
  TauCeti.conj_apply_of_mem_virtualCharacters (matCharacter_mem_virtualCharacters D) A

/-- Normalized Hermitian inner product $(\chi_1, \chi_2) = \frac{1}{|G|} \sum_{A \in G}
\overline{\chi_1(A)} \chi_2(A)$ on complex-valued functions on a finite group `G`. -/
noncomputable def charInner {G : Type*} [Fintype G] (χ₁ χ₂ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ A : G, star (χ₁ A) * χ₂ A

@[simp]
theorem charInner_apply {G : Type*} [Fintype G] (χ₁ χ₂ : G → ℂ) :
    charInner χ₁ χ₂ = (Fintype.card G : ℂ)⁻¹ * ∑ A : G, star (χ₁ A) * χ₂ A :=
  rfl

/-- On genuine matrix characters, the Hermitian inner product `charInner` agrees with the
symmetric bilinear `TauCeti.ClassFunction.characterPairing`. -/
theorem charInner_matCharacter_eq_characterPairing {G : Type*} [Group G] [Fintype G]
    {n₁ n₂ : ℕ} (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) :
    charInner (matCharacter D₁) (matCharacter D₂) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofCharacter D₁.toRepresentation)
        (TauCeti.ClassFunction.ofCharacter D₂.toRepresentation) := by
  rw [TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_ofCharacter, charInner_apply,
    Fintype.card_eq_nat_card]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [star_matCharacter_apply, matCharacter_eq_character, matCharacter_eq_character, mul_comm]

/-- On genuine matrix characters, `charInner` is symmetric because the character pairing of two
complex characters is real (in fact a natural number, the dimension of the intertwiner space). -/
theorem charInner_matCharacter_symm {G : Type*} [Group G] [Fintype G]
    {n₁ n₂ : ℕ} (D₁ : MatRep G n₁) (D₂ : MatRep G n₂) :
    charInner (matCharacter D₁) (matCharacter D₂) =
      charInner (matCharacter D₂) (matCharacter D₁) := by
  rw [charInner_matCharacter_eq_characterPairing, charInner_matCharacter_eq_characterPairing,
    TauCeti.ClassFunction.characterPairing_symm]

/-- Kronecker orthonormality of irreducible matrix characters: for irreducible representations
`D₁` and `D₂` of a finite group `G`, $(\chi_1, \chi_2) = 1$ if $D_1 \sim D_2$ and $0$ otherwise. -/
theorem charInner_irreducible {G : Type*} [Group G] [Fintype G] {n₁ n₂ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂}
    (h₁ : IsIrreducibleMatRep D₁) (h₂ : IsIrreducibleMatRep D₂) :
    charInner (matCharacter D₁) (matCharacter D₂) =
      @ite ℂ (MatRepEquivHet D₁ D₂) (Classical.propDecidable _) 1 0 := by
  have : D₁.toRepresentation.IsIrreducible := (isIrreducibleMatRep_iff_isIrreducible D₁).mp h₁
  have : D₂.toRepresentation.IsIrreducible := (isIrreducibleMatRep_iff_isIrreducible D₂).mp h₂
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [charInner_matCharacter_eq_characterPairing,
    TauCeti.ClassFunction.characterPairing_symm]
  classical
  by_cases h : MatRepEquivHet D₁ D₂
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter_orthonormal,
      ite_eq_left ((matRepEquivHet_iff_nonempty_equiv D₁ D₂).mp h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero _ _
      (not_nonempty_iff.mp (mt (matRepEquivHet_iff_nonempty_equiv D₁ D₂).mpr h))

theorem charInner_irreducible_self {G : Type*} [Group G] [Fintype G] {n : ℕ}
    {D : MatRep G n} (h : IsIrreducibleMatRep D) :
    charInner (matCharacter D) (matCharacter D) = 1 := by
  classical
  rw [charInner_irreducible h h, ite_eq_left (MatRepEquivHet.refl D)]

theorem charInner_irreducible_of_not_equiv {G : Type*} [Group G] [Fintype G] {n₁ n₂ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂}
    (h₁ : IsIrreducibleMatRep D₁) (h₂ : IsIrreducibleMatRep D₂)
    (hne : ¬ MatRepEquivHet D₁ D₂) :
    charInner (matCharacter D₁) (matCharacter D₂) = 0 := by
  classical
  rw [charInner_irreducible h₁ h₂, ite_eq_right hne]

/-- Norm-$1$ criterion for irreducibility of a matrix representation: a representation `D` of
positive degree is irreducible if and only if $(\chi, \chi) = 1$. -/
theorem isIrreducibleMatRep_iff_charInner_self_eq_one {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (D : MatRep G n) :
    IsIrreducibleMatRep D ↔ 0 < n ∧ charInner (matCharacter D) (matCharacter D) = 1 := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  constructor
  · intro hirr
    exact ⟨hirr.1, charInner_irreducible_self hirr⟩
  · rintro ⟨hn, hnorm⟩
    rw [isIrreducibleMatRep_iff_isIrreducible]
    rw [charInner_matCharacter_eq_characterPairing,
      TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at hnorm
    have hfin : Module.finrank ℂ
        (Representation.IntertwiningMap D.toRepresentation D.toRepresentation) = 1 := by
      exact_mod_cast hnorm
    exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin

/-- Two matrix representations with distinct characters are inequivalent. -/
theorem not_matRepEquivHet_of_matCharacter_ne {G : Type*} [Group G] {n₁ n₂ : ℕ}
    {D₁ : MatRep G n₁} {D₂ : MatRep G n₂}
    (h : matCharacter D₁ ≠ matCharacter D₂) : ¬ MatRepEquivHet D₁ D₂ :=
  fun heq => h (matCharacter_eq_of_equiv heq)

/-- Degree-$1$ complex matrix representations are automatically irreducible. -/
theorem isIrreducibleMatRep_of_deg_one {G : Type*} [Group G] [Finite G] (D : MatRep G 1) :
    IsIrreducibleMatRep D := by
  rw [isIrreducibleMatRep_iff_isIrreducible]
  exact Representation.isIrreducible_of_finrank_eq_one _ (by simp)

/-- The $\mathbb{C}$-linear span of all matrix representation characters of a finite group `G`
equals the space of class functions, and therefore has dimension equal to the number of conjugacy
classes of `G`. -/
theorem span_matCharacters_eq_classFunction (G : Type*) [Group G] [Finite G] :
    Submodule.span ℂ {χ : G → ℂ | ∃ (n : ℕ) (D : MatRep G n), matCharacter D = χ} =
      TauCeti.ClassFunction ℂ G := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨n, D, rfl⟩
    exact matCharacter_mem_classFunction D
  · refine (TauCeti.ClassFunction.le_span_irreducibleCharacters ℂ G).trans
      (Submodule.span_mono ?_)
    rintro _ ⟨n, ρ, -, rfl⟩
    refine ⟨n, matRepOfRepresentation ρ, ?_⟩
    rw [matCharacter_eq_character, toRepresentation_matRepOfRepresentation]

/-- The complex vector space spanned by all characters of matrix representations of a finite group
`G` has dimension equal to the number of conjugacy classes of `G`. -/
theorem finrank_span_characters_eq_card_conjClasses (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] :
    Module.finrank ℂ
      (Submodule.span ℂ {χ : G → ℂ | ∃ (n : ℕ) (D : MatRep G n), matCharacter D = χ}) =
      Fintype.card (ConjClasses G) := by
  rw [span_matCharacters_eq_classFunction, TauCeti.ClassFunction.finrank_eq_card_conjClasses,
    Fintype.card_eq_nat_card]

/-- Existence and completeness of irreducible matrix representations: for any finite group `G`
with $h = |\mathrm{ConjClasses}(G)|$ conjugacy classes, there exist $h$ pairwise non-equivalent
irreducible matrix representations exhausting all irreducible matrix representations of `G` up to
equivalence. -/
theorem exists_irreducible_matRep_family_conjClasses (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] :
    ∃ (deg : Fin (Fintype.card (ConjClasses G)) → ℕ)
      (D_fam : ∀ i, MatRep G (deg i)),
      (∀ i, IsIrreducibleMatRep (D_fam i)) ∧
      (Pairwise fun i j => ¬ MatRepEquivHet (D_fam i) (D_fam j)) ∧
      (∀ {m : ℕ} (D : MatRep G m), IsIrreducibleMatRep D →
        ∃ i, MatRepEquivHet D (D_fam i)) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨d, ρ, hirr, hind, -⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  let eC : Fin (Fintype.card (ConjClasses G)) ≃ ConjClasses G :=
    (Fintype.equivFin (ConjClasses G)).symm
  let deg : Fin (Fintype.card (ConjClasses G)) → ℕ := fun i => d (eC i)
  let D_fam : ∀ i, MatRep G (deg i) := fun i => matRepOfRepresentation (ρ (eC i))
  have hρ_eq : ∀ i, (D_fam i).toRepresentation = ρ (eC i) :=
    fun i => toRepresentation_matRepOfRepresentation (ρ (eC i))
  have hirr' : ∀ i, (D_fam i).toRepresentation.IsIrreducible := by
    intro i
    rw [hρ_eq i]
    exact hirr (eC i)
  have hind' : Pairwise fun i j =>
      IsEmpty (((D_fam i).toRepresentation).Equiv ((D_fam j).toRepresentation)) := by
    intro i j hij
    rw [hρ_eq i, hρ_eq j]
    exact hind (eC.injective.ne hij)
  refine ⟨deg, D_fam,
    fun i => (isIrreducibleMatRep_iff_isIrreducible (D_fam i)).mpr (hirr' i),
    fun i j hij heq => (hind' hij).elim
      ((matRepEquivHet_iff_nonempty_equiv _ _).mp heq).some,
    fun {m} D hD => ?_⟩
  have hD_irr : D.toRepresentation.IsIrreducible :=
    (isIrreducibleMatRep_iff_isIrreducible D).mp hD
  have hcard : Nat.card (Fin (Fintype.card (ConjClasses G))) = Nat.card (ConjClasses G) := by
    rw [Nat.card_fin, Fintype.card_eq_nat_card]
  obtain ⟨i, hi⟩ := TauCeti.ClassFunction.exists_nonempty_equiv
    (fun i => (D_fam i).toRepresentation) hind' hcard D.toRepresentation
  exact ⟨i, (matRepEquivHet_iff_nonempty_equiv D (D_fam i)).mpr hi⟩

/-- Any family of $h = |\mathrm{ConjClasses}(G)|$ pairwise non-equivalent irreducible matrix
representations of a finite group `G` exhausts all irreducible matrix representations of `G`. -/
theorem exists_equiv_of_irreducible_matRep_family {G : Type*} [Group G] [Finite G]
    [Fintype (ConjClasses G)] {h : ℕ} {deg : Fin h → ℕ}
    (D_fam : ∀ i : Fin h, MatRep G (deg i))
    (hh : h = Fintype.card (ConjClasses G))
    (hirr : ∀ i, IsIrreducibleMatRep (D_fam i))
    (hind : Pairwise fun i j => ¬ MatRepEquivHet (D_fam i) (D_fam j))
    {m : ℕ} (D : MatRep G m) (hD : IsIrreducibleMatRep D) :
    ∃ i : Fin h, MatRepEquivHet D (D_fam i) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hirr' : ∀ i, (D_fam i).toRepresentation.IsIrreducible :=
    fun i => (isIrreducibleMatRep_iff_isIrreducible (D_fam i)).mp (hirr i)
  have hind' : Pairwise fun i j =>
      IsEmpty (((D_fam i).toRepresentation).Equiv ((D_fam j).toRepresentation)) :=
    fun i j hij => ⟨fun φ => hind hij ((matRepEquivHet_iff_nonempty_equiv _ _).mpr ⟨φ⟩)⟩
  have hD' : D.toRepresentation.IsIrreducible :=
    (isIrreducibleMatRep_iff_isIrreducible D).mp hD
  have hcard : Nat.card (Fin h) = Nat.card (ConjClasses G) := by
    rw [Nat.card_fin, hh, Fintype.card_eq_nat_card]
  obtain ⟨i, hi⟩ := TauCeti.ClassFunction.exists_nonempty_equiv
    (fun i => (D_fam i).toRepresentation) hind' hcard D.toRepresentation
  exact ⟨i, (matRepEquivHet_iff_nonempty_equiv D (D_fam i)).mpr hi⟩

/-- Complete irreducible decomposition of matrix representations of a finite group: given a
complete family $D_1, \dots, D_h$ of pairwise non-equivalent irreducible matrix representations
with $h = |\mathrm{ConjClasses}(G)|$ and characters $\chi_i$, any matrix representation $D$ with
character $\chi$ admits a unique multiplicity tuple $n_1, \dots, n_h \in \mathbb{N}$ such that
$n_i = (\chi, \chi_i) \in \mathbb{Z}$, $\chi = \sum_i n_i \chi_i$, and
$D \sim n_1 D_1 \oplus \dots \oplus n_h D_h$. -/
theorem matRep_decomposition_of_irreducible_family {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] {h : ℕ} {deg : Fin h → ℕ}
    (D_fam : ∀ i : Fin h, MatRep G (deg i))
    (hh : h = Fintype.card (ConjClasses G))
    (hirr : ∀ i, IsIrreducibleMatRep (D_fam i))
    (hind : Pairwise fun i j => ¬ MatRepEquivHet (D_fam i) (D_fam j))
    {n : ℕ} (D : MatRep G n) :
    ∃! mult : Fin h → ℕ,
      (∀ i, charInner (matCharacter D) (matCharacter (D_fam i)) = (mult i : ℂ)) ∧
      (∀ i, charInner (matCharacter D) (matCharacter (D_fam i)) ∈
        Set.range (Int.cast : ℤ → ℂ)) ∧
      matCharacter D = (∑ i, (mult i : ℂ) • matCharacter (D_fam i)) ∧
      MatRepEquivHet D (matRepMultiSum mult D_fam) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hirr' : ∀ i, (D_fam i).toRepresentation.IsIrreducible :=
    fun i => (isIrreducibleMatRep_iff_isIrreducible (D_fam i)).mp (hirr i)
  have hind' : Pairwise fun i j =>
      IsEmpty (((D_fam i).toRepresentation).Equiv ((D_fam j).toRepresentation)) :=
    fun i j hij => ⟨fun φ => hind hij ((matRepEquivHet_iff_nonempty_equiv _ _).mpr ⟨φ⟩)⟩
  have hcard : Nat.card (Fin h) = Nat.card (ConjClasses G) := by
    rw [Nat.card_fin, hh, Fintype.card_eq_nat_card]
  let mult : Fin h → ℕ := fun i =>
    Module.finrank ℂ (Representation.IntertwiningMap D.toRepresentation (D_fam i).toRepresentation)
  have hmult_eq : ∀ i, charInner (matCharacter D) (matCharacter (D_fam i)) = (mult i : ℂ) := by
    intro i
    rw [charInner_matCharacter_eq_characterPairing,
      TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank]
  have hchar_sum : matCharacter D = ∑ i, (mult i : ℂ) • matCharacter (D_fam i) := by
    ext A
    have hexp := TauCeti.ClassFunction.apply_eq_sum_characterPairing_mul_character
      (fun i => (D_fam i).toRepresentation) hind' hcard
      (TauCeti.ClassFunction.ofCharacter D.toRepresentation) A
    rw [TauCeti.ClassFunction.ofCharacter_apply, ← matCharacter_eq_character] at hexp
    rw [hexp, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank,
      ← matCharacter_eq_character, Pi.smul_apply, smul_eq_mul]
  have hmulti_char : matCharacter (matRepMultiSum mult D_fam) = matCharacter D := by
    ext A
    rw [matCharacter_multiSum, hchar_sum, Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul]
  refine ⟨mult, ⟨hmult_eq,
    fun i => ⟨(mult i : ℤ), by rw [hmult_eq i]; norm_cast⟩,
    hchar_sum,
    matRepEquivHet_of_matCharacter_eq hmulti_char.symm⟩, ?_⟩
  rintro mult' ⟨hmult', -, -, -⟩
  ext i
  exact Nat.cast_injective (R := ℂ) ((hmult' i).symm.trans (hmult_eq i))

end Papers.arxiv_2106_06346
