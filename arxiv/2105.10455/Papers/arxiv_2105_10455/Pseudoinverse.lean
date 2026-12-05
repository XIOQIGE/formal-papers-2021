module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "An analogue of the relationship
   between SVD and pseudoinverse over double-complex matrices", arXiv:2105.10455,
   https://arxiv.org/abs/2105.10455. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2105_10455.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Foundations of the Double / Double-Complex Pseudoinverse

This module formalizes Section 6 (`\label{introduction-to-the-double-double-complex-pseudoinverse}`,
lines 426–626) of Ran Gutin, *"An analogue of the relationship between SVD and pseudoinverse over
double-complex matrices"* (`arXiv:2105.10455`).

## Main definitions and results

- `HasDoublePseudoinverse`: existence of a Moore–Penrose pseudoinverse $M^+$ (`∃ G,
  Matrix.IsMoorePenroseInverse M G`) for a matrix $M$ over `SplitComplex K`.
- `doublePseudoinverse_unique`: uniqueness of the Moore–Penrose pseudoinverse over any star-semiring
  (in particular over `SplitComplex K`, L455–457).
- `not_hasDoublePseudoinverse_eIdem_fin_one`: the $1 \times 1$ double-complex matrix
  $M = \frac{1 + j}{2} = [1, 0]$ has no Moore–Penrose pseudoinverse (L450–454).
- `isMoorePenroseInverse_doubleMatrix_iff`: componentwise expansion of the four Moore–Penrose axioms
  for $M = [A, B]$ and $M^+ = [C, D]$ into
  $(ACA = A \wedge BDB = B) \wedge (CAC = C \wedge DBD = D) \wedge DB = AC \wedge BD = CA$
  (L465–472).
- `range_and_rank_of_hasDoublePseudoinverse` (**Lemma 6.1**,
  L461–481): if $M = [A, B]$ has a pseudoinverse, then
  $\mathrm{Im}(AB) = \mathrm{Im}(A) \cong \mathrm{Im}(B) = \mathrm{Im}(BA)$ and
  $\mathrm{rank}(A) = \mathrm{rank}(B)$.
- `MatchesForwardDiagram`, `MatchesReverseDiagram`, `MatchesFourDiagrams`: the four direct-sum
  block diagrams on $\mathrm{Im}(B) \oplus \ker(A)$ and $\mathrm{Im}(A) \oplus \ker(B)$
  characterizing $A$, $B$, $C$, and $D$ (L489–533).
- `matchesFourDiagrams_of_isMoorePenroseInverse` (**Theorem 6.2**, L534–567): if $M^+ = [C, D]$ is
  the Moore–Penrose pseudoinverse of $M = [A, B]$, then $(A, B, C, D)$ match the four diagrams.
- `isMoorePenroseInverse_of_matchesFourDiagrams` (**Theorem 6.3**, L571–593): conversely, if
  $(A, B, C, D)$ match the four
  diagrams, then $[C, D]$ is the Moore–Penrose pseudoinverse of $[A, B]$.
- `hasDoublePseudoinverse_doubleMatrix_iff_range` (**Theorem 6.4**, L598–623): $M = [A, B]$ has a
  Moore–Penrose pseudoinverse if and only if
  $\mathrm{Im}(AB) = \mathrm{Im}(A) \cong \mathrm{Im}(B) = \mathrm{Im}(BA)$.
- `hasDoublePseudoinverse_doubleMatrix_iff_rank` (**Corollary 6.4.1**, L625): $M = [A, B]$ has a
  Moore–Penrose pseudoinverse if
  and only if $\mathrm{rank}(AB) = \mathrm{rank}(A) = \mathrm{rank}(B) = \mathrm{rank}(BA)$.
-/

public section

namespace Papers.arxiv_2105_10455

open Matrix QuadraticAlgebra

section PseudoinverseDefs

variable {K : Type*} [Field K]
variable {m n : Type*}

/-- A double / double-complex matrix $M$ has a Moore–Penrose pseudoinverse if there exists a matrix
$G$ satisfying the four Moore–Penrose equations `Matrix.IsMoorePenroseInverse M G`
(Section 6, L429–448). -/
def HasDoublePseudoinverse [Fintype m] [Fintype n] (M : Matrix m n (SplitComplex K)) : Prop :=
  ∃ G : Matrix n m (SplitComplex K), Matrix.IsMoorePenroseInverse M G

theorem hasDoublePseudoinverse_def [Fintype m] [Fintype n] (M : Matrix m n (SplitComplex K)) :
    HasDoublePseudoinverse M =
      ∃ G : Matrix n m (SplitComplex K), Matrix.IsMoorePenroseInverse M G := by rfl

@[simp]
theorem hasDoublePseudoinverse_iff [Fintype m] [Fintype n] {M : Matrix m n (SplitComplex K)} :
    HasDoublePseudoinverse M ↔
      ∃ G : Matrix n m (SplitComplex K), Matrix.IsMoorePenroseInverse M G := Iff.rfl

omit [Field K] in
/-- The Moore–Penrose pseudoinverse of a matrix over any star-semiring (and in particular over the
double / double-complex numbers `SplitComplex K`), when it exists, is unique
(Section 6, L455–457). -/
theorem doublePseudoinverse_unique {R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]
    {M : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : Matrix.IsMoorePenroseInverse M G₁) (h₂ : Matrix.IsMoorePenroseInverse M G₂) :
    G₁ = G₂ := by
  have hMG : M * G₁ = M * G₂ := by
    calc M * G₁ = (M * G₂ * M) * G₁ := by rw [h₂.1]
      _ = (M * G₂) * (M * G₁) := by rw [Matrix.mul_assoc]
      _ = (M * G₂)ᴴ * (M * G₁)ᴴ := by rw [h₂.2.2.1.eq, h₁.2.2.1.eq]
      _ = (M * G₁ * M * G₂)ᴴ := by rw [← conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (M * G₂)ᴴ := by rw [h₁.1]
      _ = M * G₂ := h₂.2.2.1.eq
  have hGM : G₁ * M = G₂ * M := by
    calc G₁ * M = (G₁ * M)ᴴ := h₁.2.2.2.eq.symm
      _ = (G₁ * (M * G₂ * M))ᴴ := by rw [h₂.1]
      _ = ((G₁ * M) * (G₂ * M))ᴴ := by simp only [Matrix.mul_assoc]
      _ = (G₂ * M)ᴴ * (G₁ * M)ᴴ := by rw [conjTranspose_mul]
      _ = (G₂ * M) * (G₁ * M) := by rw [h₂.2.2.2.eq, h₁.2.2.2.eq]
      _ = G₂ * (M * G₁ * M) := by simp only [Matrix.mul_assoc]
      _ = G₂ * M := by rw [h₁.1]
  calc G₁ = G₁ * M * G₁ := h₁.2.1.symm
    _ = G₂ * M * G₁ := by rw [hGM]
    _ = G₂ * (M * G₁) := by rw [Matrix.mul_assoc]
    _ = G₂ * (M * G₂) := by rw [hMG]
    _ = G₂ * M * G₂ := by rw [← Matrix.mul_assoc]
    _ = G₂ := h₂.2.1

end PseudoinverseDefs

section PseudoinverseFoundations

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {m n : Type*}

/-- Componentwise expansion of the four Moore–Penrose pseudoinverse axioms for $M = [A, B]$ and
$M^+ = [C, D]$ (Section 6, L465–472):
1. $A C A = A$ and $B D B = B$,
2. $C A C = C$ and $D B D = D$,
3. $D B = A C$,
4. $B D = C A$. -/
theorem isMoorePenroseInverse_doubleMatrix_iff [Fintype m] [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) (C : Matrix n m K) (D : Matrix m n K) :
    Matrix.IsMoorePenroseInverse (doubleMatrix A B) (doubleMatrix C D) ↔
      (A * C * A = A ∧ B * D * B = B) ∧
        (C * A * C = C ∧ D * B * D = D) ∧
        D * B = A * C ∧ B * D = C * A := by
  rw [Matrix.isMoorePenroseInverse_iff]
  simp only [doubleMatrix_mul, doubleMatrix_inj, isHermitian_doubleMatrix_iff, ← Matrix.mul_assoc]
  tauto

/-- The single entry of the $1 \times 1$ matrix `doubleMatrix 1 0` is $e = \frac{1 + j}{2}$
(Section 6, L451). -/
@[simp]
theorem doubleMatrix_one_zero_fin_one_apply (i j : Fin 1) :
    doubleMatrix (1 : Matrix (Fin 1) (Fin 1) K) 0 i j = eIdem := by
  fin_cases i; fin_cases j
  rw [doubleMatrix_apply_eq_smul_eIdem_add]
  simp

/-- The $1 \times 1$ double / double-complex matrix $M = \frac{1 + j}{2} = [1, 0]$ does not have a
Moore–Penrose pseudoinverse (Section 6, L450–454). -/
theorem not_hasDoublePseudoinverse_eIdem_fin_one :
    ¬ HasDoublePseudoinverse (doubleMatrix (1 : Matrix (Fin 1) (Fin 1) K) 0) := by
  rintro ⟨G, hG⟩
  rw [← doubleMatrix_fstMat_sndMat G, isMoorePenroseInverse_doubleMatrix_iff] at hG
  rcases hG with ⟨⟨hACA, _⟩, _, hDB_AC, _⟩
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero] at hACA hDB_AC
  have h01 : (0 : Matrix (Fin 1) (Fin 1) K) = 1 := hDB_AC.trans hACA
  exact zero_ne_one (congr_fun (congr_fun h01 0) 0)

/-! ### Lemma 6.1: Necessary conditions for the existence of the pseudoinverse -/

/-- Part 1 of **Lemma 6.1** (`\label{necessary-condition}`, L476): if $M = [A, B]$ has a
Moore–Penrose pseudoinverse, then $\mathrm{Im}(AB) = \mathrm{Im}(A)$. -/
theorem range_mul_left_eq_of_hasDoublePseudoinverse [Fintype n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin := by
  rcases h with ⟨G, hG⟩
  rw [← doubleMatrix_fstMat_sndMat G, isMoorePenroseInverse_doubleMatrix_iff] at hG
  rcases hG with ⟨⟨hACA, _⟩, _, _, hBD_CA⟩
  refine le_antisymm ?_ ?_
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin
  · rintro _ ⟨u, rfl⟩
    refine ⟨sndMat G *ᵥ u, ?_⟩
    change (A * B) *ᵥ (sndMat G *ᵥ u) = A *ᵥ u
    rw [mulVec_mulVec, Matrix.mul_assoc, hBD_CA, ← Matrix.mul_assoc, hACA]

/-- Part 2 of **Lemma 6.1** (`\label{necessary-condition}`, L474): if $M = [A, B]$ has a
Moore–Penrose pseudoinverse, then $\mathrm{rank}(A) = \mathrm{rank}(B)$. -/
theorem rank_eq_of_hasDoublePseudoinverse [Fintype n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    A.rank = B.rank := by
  rcases h with ⟨G, hG⟩
  rw [← doubleMatrix_fstMat_sndMat G, isMoorePenroseInverse_doubleMatrix_iff] at hG
  rcases hG with ⟨⟨hACA, hBDB⟩, _, hDB_AC, hBD_CA⟩
  have hAB : A.rank ≤ B.rank :=
    calc A.rank = (A * fstMat G * A).rank := by rw [hACA]
      _ ≤ (A * fstMat G).rank := Matrix.rank_mul_le_left (A * fstMat G) A
      _ = (sndMat G * B).rank := by rw [hDB_AC]
      _ ≤ B.rank := Matrix.rank_mul_le_right (sndMat G) B
  have hBA : B.rank ≤ A.rank :=
    calc B.rank = (B * sndMat G * B).rank := by rw [hBDB]
      _ ≤ (B * sndMat G).rank := Matrix.rank_mul_le_left (B * sndMat G) B
      _ = (fstMat G * A).rank := by rw [hBD_CA]
      _ ≤ A.rank := Matrix.rank_mul_le_right (fstMat G) A
  exact le_antisymm hAB hBA

/-- Part 3 of **Lemma 6.1** (`\label{necessary-condition}`, L461 & L474): if $M = [A, B]$ has a
Moore–Penrose pseudoinverse, then $\mathrm{Im}(A) \cong \mathrm{Im}(B)$. -/
theorem nonempty_range_equiv_of_hasDoublePseudoinverse [Fintype n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    Nonempty (LinearMap.range A.mulVecLin ≃ₗ[K] LinearMap.range B.mulVecLin) :=
  ⟨LinearEquiv.ofFinrankEq _ _ (rank_eq_of_hasDoublePseudoinverse h)⟩

/-- Part 4 of **Lemma 6.1** (`\label{necessary-condition}`, L478): if $M = [A, B]$ has a
Moore–Penrose pseudoinverse, then $\mathrm{Im}(B) = \mathrm{Im}(BA)$. -/
theorem range_mul_right_eq_of_hasDoublePseudoinverse [Fintype n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    LinearMap.range B.mulVecLin = LinearMap.range (B * A).mulVecLin := by
  rcases h with ⟨G, hG⟩
  rw [← doubleMatrix_fstMat_sndMat G, isMoorePenroseInverse_doubleMatrix_iff] at hG
  rcases hG with ⟨⟨_, hBDB⟩, _, hDB_AC, _⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨fstMat G *ᵥ u, ?_⟩
    change (B * A) *ᵥ (fstMat G *ᵥ u) = B *ᵥ u
    rw [mulVec_mulVec, Matrix.mul_assoc, ← hDB_AC, ← Matrix.mul_assoc, hBDB]
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range A.mulVecLin B.mulVecLin

/-- **Lemma 6.1** (`\label{necessary-condition}`, L461–481): if $M = [A, B]$ has a Moore–Penrose
pseudoinverse, then $\mathrm{Im}(AB) = \mathrm{Im}(A) \cong \mathrm{Im}(B) = \mathrm{Im}(BA)$ and
$\mathrm{rank}(A) = \mathrm{rank}(B)$. -/
theorem range_and_rank_of_hasDoublePseudoinverse [Fintype n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin ∧
      A.rank = B.rank ∧
      Nonempty (LinearMap.range A.mulVecLin ≃ₗ[K] LinearMap.range B.mulVecLin) ∧
      LinearMap.range B.mulVecLin = LinearMap.range (B * A).mulVecLin :=
  ⟨range_mul_left_eq_of_hasDoublePseudoinverse h,
    rank_eq_of_hasDoublePseudoinverse h,
    nonempty_range_equiv_of_hasDoublePseudoinverse h,
    range_mul_right_eq_of_hasDoublePseudoinverse h⟩

end PseudoinverseFoundations

/-! ### Section 6: The Four Diagrams and Theorems 6.2, 6.3, 6.4, and Corollary 6.4.1 -/

section FourDiagrams

variable {K : Type*} [Field K]
variable {n : Type*}

/-- The forward direct-sum diagram condition for $A$ relative to $B$ (Section 6, L491–502):
$V = \mathrm{Im}(B) \oplus \ker(A)$, $V = \mathrm{Im}(A) \oplus \ker(B)$, and the restriction
$f : \mathrm{Im}(B) \to \mathrm{Im}(A)$ of $A$ is a linear isomorphism (while $g : \ker(A) \to
\ker(B)$ is the zero map). -/
def MatchesForwardDiagram [Fintype n] (A B : Matrix n n K) : Prop :=
  IsCompl (LinearMap.range B.mulVecLin) (LinearMap.ker A.mulVecLin) ∧
    IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
    Function.Bijective
      (A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
        LinearMap.mem_range_self A.mulVecLin x)

theorem matchesForwardDiagram_def [Fintype n] (A B : Matrix n n K) :
    MatchesForwardDiagram A B =
      (IsCompl (LinearMap.range B.mulVecLin) (LinearMap.ker A.mulVecLin) ∧
        IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
        Function.Bijective
          (A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
            LinearMap.mem_range_self A.mulVecLin x)) := by rfl

@[simp]
theorem matchesForwardDiagram_iff [Fintype n] {A B : Matrix n n K} :
    MatchesForwardDiagram A B ↔
      IsCompl (LinearMap.range B.mulVecLin) (LinearMap.ker A.mulVecLin) ∧
        IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker B.mulVecLin) ∧
        Function.Bijective
          (A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
            LinearMap.mem_range_self A.mulVecLin x) := Iff.rfl

/-- Along the decomposition $\mathrm{Im}(B) \oplus \ker(A)$, $A(v + w) = A v + 0 = f(v) + g(w)$ for
every $v \in \mathrm{Im}(B)$ and $w \in \ker(A)$ (Section 6, L498–500 & L552). -/
theorem forall_mem_range_forall_mem_ker_mulVecLin_add [Fintype n] (A B : Matrix n n K) :
    ∀ v ∈ LinearMap.range B.mulVecLin, ∀ w ∈ LinearMap.ker A.mulVecLin,
      A.mulVecLin (v + w) = A.mulVecLin v := by
  intro v _ w hw
  rw [map_add, LinearMap.mem_ker.mp hw, add_zero]

/-- If $(A, B)$ matches the forward diagram, every vector $u$ decomposes as $u = v + w$ with
$v \in \mathrm{Im}(B)$ and $w \in \ker(A)$ satisfying $A u = A(v + w) = A v$
(Section 6, L552). -/
theorem MatchesForwardDiagram.exists_mem_range_add_mem_ker [Fintype n]
    {A B : Matrix n n K} (h : MatchesForwardDiagram A B) (u : n → K) :
    ∃ v ∈ LinearMap.range B.mulVecLin, ∃ w ∈ LinearMap.ker A.mulVecLin,
      v + w = u ∧ A.mulVecLin u = A.mulVecLin v := by
  have hu : u ∈ LinearMap.range B.mulVecLin ⊔ LinearMap.ker A.mulVecLin := by
    rw [h.1.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hu with ⟨v, hv, w, hw, rfl⟩
  exact ⟨v, hv, w, hw, rfl, forall_mem_range_forall_mem_ker_mulVecLin_add A B v hv w hw⟩

/-- The reverse diagram condition for $C$ relative to $(A, B)$ (Section 6, L518–523):
$C$ restricts on $\mathrm{Im}(A)$ to the inverse $f^{-1} : \mathrm{Im}(A) \xrightarrow{\sim}
\mathrm{Im}(B)$ of $f = A|_{\mathrm{Im}(B)}$ and vanishes on $\ker(B)$ ($g^+(w) = 0$). -/
def MatchesReverseDiagram [Fintype n] (A B C : Matrix n n K) : Prop :=
  (∀ y ∈ LinearMap.range A.mulVecLin,
      C.mulVecLin y ∈ LinearMap.range B.mulVecLin ∧ A.mulVecLin (C.mulVecLin y) = y) ∧
    (∀ x ∈ LinearMap.range B.mulVecLin, C.mulVecLin (A.mulVecLin x) = x) ∧
    (∀ w ∈ LinearMap.ker B.mulVecLin, C.mulVecLin w = 0)

theorem matchesReverseDiagram_def [Fintype n] (A B C : Matrix n n K) :
    MatchesReverseDiagram A B C =
      ((∀ y ∈ LinearMap.range A.mulVecLin,
          C.mulVecLin y ∈ LinearMap.range B.mulVecLin ∧ A.mulVecLin (C.mulVecLin y) = y) ∧
        (∀ x ∈ LinearMap.range B.mulVecLin, C.mulVecLin (A.mulVecLin x) = x) ∧
        (∀ w ∈ LinearMap.ker B.mulVecLin, C.mulVecLin w = 0)) := by rfl

@[simp]
theorem matchesReverseDiagram_iff [Fintype n] {A B C : Matrix n n K} :
    MatchesReverseDiagram A B C ↔
      (∀ y ∈ LinearMap.range A.mulVecLin,
          C.mulVecLin y ∈ LinearMap.range B.mulVecLin ∧ A.mulVecLin (C.mulVecLin y) = y) ∧
        (∀ x ∈ LinearMap.range B.mulVecLin, C.mulVecLin (A.mulVecLin x) = x) ∧
        (∀ w ∈ LinearMap.ker B.mulVecLin, C.mulVecLin w = 0) := Iff.rfl

/-- The combined four-diagram condition for $M = [A, B]$ and $M^+ = [C, D]$ (Section 6, L491–533):
$A$ and $B$ match the two forward diagrams, while $C$ and $D$ match the two reverse diagrams. -/
def MatchesFourDiagrams [Fintype n] (A B C D : Matrix n n K) : Prop :=
  MatchesForwardDiagram A B ∧
    MatchesForwardDiagram B A ∧
    MatchesReverseDiagram A B C ∧
    MatchesReverseDiagram B A D

theorem matchesFourDiagrams_def [Fintype n] (A B C D : Matrix n n K) :
    MatchesFourDiagrams A B C D =
      (MatchesForwardDiagram A B ∧
        MatchesForwardDiagram B A ∧
        MatchesReverseDiagram A B C ∧
        MatchesReverseDiagram B A D) := by rfl

@[simp]
theorem matchesFourDiagrams_iff [Fintype n] {A B C D : Matrix n n K} :
    MatchesFourDiagrams A B C D ↔
      MatchesForwardDiagram A B ∧
        MatchesForwardDiagram B A ∧
        MatchesReverseDiagram A B C ∧
        MatchesReverseDiagram B A D := Iff.rfl

private theorem bijective_restrict_of_range_mul_eq [Fintype n]
    {A B : Matrix n n K}
    (hAB : LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin)
    (hrank : A.rank = B.rank) :
    Function.Bijective
      (A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
        LinearMap.mem_range_self A.mulVecLin x) := by
  let f := A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
    LinearMap.mem_range_self A.mulVecLin x
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← hAB] at hy
    rcases hy with ⟨u, rfl⟩
    refine ⟨⟨B.mulVecLin u, LinearMap.mem_range_self B.mulVecLin u⟩, ?_⟩
    ext
    simp [f, mulVec_mulVec]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrf : Module.finrank K (LinearMap.range f) = A.rank := by
    rw [hrange, finrank_top]
    rfl
  have hdom : Module.finrank K (LinearMap.range B.mulVecLin) = B.rank := rfl
  have hsum := f.finrank_range_add_finrank_ker
  rw [hrf, hdom, hrank] at hsum
  have hker0 : Module.finrank K (LinearMap.ker f) = 0 := by omega
  have hinj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  exact ⟨hinj, hsurj⟩

private theorem isCompl_range_ker_of_bijective_restrict [Fintype n]
    {A B : Matrix n n K}
    (hf : Function.Bijective
      (A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
        LinearMap.mem_range_self A.mulVecLin x)) :
    IsCompl (LinearMap.range B.mulVecLin) (LinearMap.ker A.mulVecLin) := by
  let f := A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
    LinearMap.mem_range_self A.mulVecLin x
  have hdisj : Disjoint (LinearMap.range B.mulVecLin) (LinearMap.ker A.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro v hvB hvA
    have hfv : f ⟨v, hvB⟩ = 0 := Subtype.ext (LinearMap.mem_ker.mp hvA)
    have hv0 : (⟨v, hvB⟩ : LinearMap.range B.mulVecLin) = 0 :=
      hf.1 (hfv.trans (map_zero f).symm)
    exact congrArg Subtype.val hv0
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  rw [Submodule.eq_top_iff']
  intro u
  rcases hf.2 ⟨A.mulVecLin u, LinearMap.mem_range_self A.mulVecLin u⟩ with ⟨⟨v, hvB⟩, hfv⟩
  have hAv : A.mulVecLin v = A.mulVecLin u := congrArg Subtype.val hfv
  refine Submodule.mem_sup.mpr ⟨v, hvB, u - v, ?_, add_sub_cancel v u⟩
  rw [LinearMap.mem_ker, map_sub, hAv, sub_self]

/-- If $\mathrm{Im}(AB) = \mathrm{Im}(A)$, $\mathrm{rank}(A) = \mathrm{rank}(B)$, and
$\mathrm{Im}(B) = \mathrm{Im}(BA)$, then $(A, B)$ matches the forward diagram
(Section 6, L548–554 & L604–623). -/
theorem matchesForwardDiagram_of_range_eq [Fintype n]
    {A B : Matrix n n K}
    (hAB : LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin)
    (hrank : A.rank = B.rank)
    (hBA : LinearMap.range B.mulVecLin = LinearMap.range (B * A).mulVecLin) :
    MatchesForwardDiagram A B := by
  have hfA := bijective_restrict_of_range_mul_eq hAB hrank
  have hfB := bijective_restrict_of_range_mul_eq hBA.symm hrank.symm
  exact ⟨isCompl_range_ker_of_bijective_restrict hfA,
    isCompl_range_ker_of_bijective_restrict hfB, hfA⟩

private theorem matrix_eq_of_isCompl_mulVecLin [Fintype n]
    {M₁ M₂ : Matrix n n K} {p q : Submodule K (n → K)} (hpq : IsCompl p q)
    (hp : ∀ v ∈ p, M₁.mulVecLin v = M₂.mulVecLin v)
    (hq : ∀ w ∈ q, M₁.mulVecLin w = M₂.mulVecLin w) :
    M₁ = M₂ := by
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun u ↦ ?_)
  have hu : u ∈ p ⊔ q := by
    rw [hpq.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hu with ⟨v, hv, w, hw, rfl⟩
  change M₁.mulVecLin (v + w) = M₂.mulVecLin (v + w)
  rw [map_add, map_add, hp v hv, hq w hw]

private theorem exists_matchesReverseDiagram_of_matchesForwardDiagram [Fintype n]
    {A B : Matrix n n K} (hAB : MatchesForwardDiagram A B) :
    ∃ C : Matrix n n K, MatchesReverseDiagram A B C := by
  classical
  let f := A.mulVecLin.restrict fun x (_ : x ∈ LinearMap.range B.mulVecLin) ↦
    LinearMap.mem_range_self A.mulVecLin x
  let i : LinearMap.range B.mulVecLin →ₗ[K] (n → K) :=
    (LinearMap.range A.mulVecLin).subtype.comp f
  have hi : Function.Injective i :=
    (Submodule.injective_subtype (LinearMap.range A.mulVecLin)).comp hAB.2.2.1
  have hrange_i : LinearMap.range i = LinearMap.range A.mulVecLin := by
    ext y
    simp only [i, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨x, rfl⟩
      exact (f x).2
    · intro hy
      rcases hAB.2.2.2 ⟨y, hy⟩ with ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  have hCompl_i : IsCompl (LinearMap.range i) (LinearMap.ker B.mulVecLin) :=
    hrange_i.symm ▸ hAB.2.1
  let P : (n → K) →ₗ[K] LinearMap.range B.mulVecLin :=
    LinearMap.linearProjOfIsCompl (LinearMap.ker B.mulVecLin) i hi hCompl_i
  let cLin : (n → K) →ₗ[K] (n → K) := (LinearMap.range B.mulVecLin).subtype.comp P
  refine ⟨LinearMap.toMatrix' cLin, ?_⟩
  have hC : (LinearMap.toMatrix' cLin).mulVecLin = cLin := Matrix.toLin'_toMatrix' cLin
  rw [MatchesReverseDiagram, hC]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases hAB.2.2.2 ⟨y, hy⟩ with ⟨x, hx⟩
    have hix : i x = y := congrArg Subtype.val hx
    have hPy : P y = x := by
      rw [← hix]
      exact LinearMap.linearProjOfIsCompl_apply_left (LinearMap.ker B.mulVecLin) i hi hCompl_i x
    refine ⟨?_, ?_⟩
    · simp only [cLin, LinearMap.comp_apply, Submodule.coe_subtype, hPy]
      exact x.2
    · simp only [cLin, LinearMap.comp_apply, Submodule.coe_subtype, hPy]
      exact hix
  · intro x hx
    have hix : i ⟨x, hx⟩ = A.mulVecLin x := rfl
    have hPx : P (A.mulVecLin x) = ⟨x, hx⟩ := by
      rw [← hix]
      exact LinearMap.linearProjOfIsCompl_apply_left
        (LinearMap.ker B.mulVecLin) i hi hCompl_i ⟨x, hx⟩
    simp only [cLin, LinearMap.comp_apply, Submodule.coe_subtype, hPx]
  · intro w hw
    have hPw : P w = 0 :=
      LinearMap.linearProjOfIsCompl_apply_right' (LinearMap.ker B.mulVecLin) i hi hCompl_i w hw
    simp only [cLin, LinearMap.comp_apply, hPw, map_zero]

end FourDiagrams

section FourDiagramsPseudoinverse

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {n : Type*}

private theorem matchesReverseDiagram_of_isMoorePenroseInverse [Fintype n]
    {A B C D : Matrix n n K}
    (hMP : Matrix.IsMoorePenroseInverse (doubleMatrix A B) (doubleMatrix C D)) :
    MatchesReverseDiagram A B C := by
  rw [isMoorePenroseInverse_doubleMatrix_iff] at hMP
  rcases hMP with ⟨⟨hACA, hBDB⟩, ⟨hCAC, _⟩, hDB_AC, hBD_CA⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨⟨D *ᵥ u, ?_⟩, ?_⟩
    · change B *ᵥ (D *ᵥ u) = C *ᵥ (A *ᵥ u)
      rw [mulVec_mulVec, mulVec_mulVec, hBD_CA]
    · change A *ᵥ (C *ᵥ (A *ᵥ u)) = A *ᵥ u
      rw [mulVec_mulVec, mulVec_mulVec, hACA]
  · rintro _ ⟨u, rfl⟩
    change C *ᵥ (A *ᵥ (B *ᵥ u)) = B *ᵥ u
    rw [mulVec_mulVec, mulVec_mulVec, ← hBD_CA, hBDB]
  · intro w hw
    have hBw : B *ᵥ w = 0 := LinearMap.mem_ker.mp hw
    change C *ᵥ w = 0
    calc C *ᵥ w = (C * A * C) *ᵥ w := by rw [hCAC]
      _ = (C * (A * C)) *ᵥ w := by rw [Matrix.mul_assoc]
      _ = (C * (D * B)) *ᵥ w := by rw [hDB_AC]
      _ = C *ᵥ (D *ᵥ (B *ᵥ w)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = 0 := by rw [hBw, mulVec_zero, mulVec_zero]

/-- **Theorem 6.2** (Section 6, L534–567): if $M = [A, B]$ has Moore–Penrose pseudoinverse
$M^+ = [C, D]$, then $A$ and $B$ match the two forward diagrams and $C$ and $D$ match the two
reverse diagrams. -/
theorem matchesFourDiagrams_of_isMoorePenroseInverse [Fintype n]
    {A B C D : Matrix n n K}
    (hMP : Matrix.IsMoorePenroseInverse (doubleMatrix A B) (doubleMatrix C D)) :
    MatchesFourDiagrams A B C D := by
  have hHas : HasDoublePseudoinverse (doubleMatrix A B) := ⟨doubleMatrix C D, hMP⟩
  have hAB := range_mul_left_eq_of_hasDoublePseudoinverse hHas
  have hrank := rank_eq_of_hasDoublePseudoinverse hHas
  have hBA := range_mul_right_eq_of_hasDoublePseudoinverse hHas
  have hMP_symm : Matrix.IsMoorePenroseInverse (doubleMatrix B A) (doubleMatrix D C) := by
    rw [← doubleMatrix_conjTranspose A B, ← doubleMatrix_conjTranspose C D,
      Matrix.isMoorePenroseInverse_conjTranspose_iff]
    exact hMP
  exact ⟨matchesForwardDiagram_of_range_eq hAB hrank hBA,
    matchesForwardDiagram_of_range_eq hBA.symm hrank.symm hAB.symm,
    matchesReverseDiagram_of_isMoorePenroseInverse hMP,
    matchesReverseDiagram_of_isMoorePenroseInverse hMP_symm⟩

/-- **Theorem 6.3** (`\label{diagram-implies-pseudoinverse}`, L571–593): if $M = [A, B]$ and
$G = [C, D]$ match the four diagrams, then $G$ is the Moore–Penrose pseudoinverse of $M$. -/
theorem isMoorePenroseInverse_of_matchesFourDiagrams [Fintype n]
    {A B C D : Matrix n n K} (h : MatchesFourDiagrams A B C D) :
    Matrix.IsMoorePenroseInverse (doubleMatrix A B) (doubleMatrix C D) := by
  rcases h with ⟨hAB, hBA, hC, hD⟩
  rw [isMoorePenroseInverse_doubleMatrix_iff]
  have hmul (X Y : Matrix n n K) (u : n → K) :
      (X * Y).mulVecLin u = X.mulVecLin (Y.mulVecLin u) := by
    simp only [mulVecLin_apply, mulVec_mulVec]
  have hACA : A * C * A = A := by
    refine matrix_eq_of_isCompl_mulVecLin hAB.1 ?_ ?_
    · intro v _
      rw [hmul, hmul]
      exact (hC.1 (A.mulVecLin v) (LinearMap.mem_range_self A.mulVecLin v)).2
    · intro w hw
      have hAw : A.mulVecLin w = 0 := LinearMap.mem_ker.mp hw
      rw [hmul, hmul, hAw, map_zero, map_zero]
  have hBDB : B * D * B = B := by
    refine matrix_eq_of_isCompl_mulVecLin hBA.1 ?_ ?_
    · intro v _
      rw [hmul, hmul]
      exact (hD.1 (B.mulVecLin v) (LinearMap.mem_range_self B.mulVecLin v)).2
    · intro w hw
      have hBw : B.mulVecLin w = 0 := LinearMap.mem_ker.mp hw
      rw [hmul, hmul, hBw, map_zero, map_zero]
  have hCAC : C * A * C = C := by
    refine matrix_eq_of_isCompl_mulVecLin hAB.2.1 ?_ ?_
    · intro v hv
      rw [hmul, hmul, (hC.1 v hv).2]
    · intro w hw
      have hCw : C.mulVecLin w = 0 := hC.2.2 w hw
      rw [hmul, hmul, hCw, map_zero, map_zero]
  have hDBD : D * B * D = D := by
    refine matrix_eq_of_isCompl_mulVecLin hBA.2.1 ?_ ?_
    · intro v hv
      rw [hmul, hmul, (hD.1 v hv).2]
    · intro w hw
      have hDw : D.mulVecLin w = 0 := hD.2.2 w hw
      rw [hmul, hmul, hDw, map_zero, map_zero]
  have hDB_AC : D * B = A * C := by
    refine matrix_eq_of_isCompl_mulVecLin hAB.2.1 ?_ ?_
    · intro v hv
      rw [hmul, hmul, hD.2.1 v hv, (hC.1 v hv).2]
    · intro w hw
      have hBw : B.mulVecLin w = 0 := LinearMap.mem_ker.mp hw
      have hCw : C.mulVecLin w = 0 := hC.2.2 w hw
      rw [hmul, hmul, hBw, hCw, map_zero, map_zero]
  have hBD_CA : B * D = C * A := by
    refine matrix_eq_of_isCompl_mulVecLin hAB.1 ?_ ?_
    · intro v hv
      rw [hmul, hmul, (hD.1 v hv).2, hC.2.1 v hv]
    · intro w hw
      have hAw : A.mulVecLin w = 0 := LinearMap.mem_ker.mp hw
      have hDw : D.mulVecLin w = 0 := hD.2.2 w hw
      rw [hmul, hmul, hAw, hDw, map_zero, map_zero]
  exact ⟨⟨hACA, hBDB⟩, ⟨hCAC, hDBD⟩, hDB_AC, hBD_CA⟩

/-- Equivalence of the axiomatic definition of the Moore–Penrose pseudoinverse and the four-diagram
characterization for double / double-complex matrices (**Theorems 6.2 and 6.3**, L530–593). -/
theorem isMoorePenroseInverse_doubleMatrix_iff_matchesFourDiagrams [Fintype n]
    (A B C D : Matrix n n K) :
    Matrix.IsMoorePenroseInverse (doubleMatrix A B) (doubleMatrix C D) ↔
      MatchesFourDiagrams A B C D :=
  ⟨matchesFourDiagrams_of_isMoorePenroseInverse, isMoorePenroseInverse_of_matchesFourDiagrams⟩

/-- **Theorem 6.4** (Section 6, L598–623): the double / double-complex matrix $M = [A, B]$ has a
Moore–Penrose pseudoinverse if and only if
$\mathrm{Im}(AB) = \mathrm{Im}(A) \cong \mathrm{Im}(B) = \mathrm{Im}(BA)$. -/
theorem hasDoublePseudoinverse_doubleMatrix_iff_range [Fintype n] (A B : Matrix n n K) :
    HasDoublePseudoinverse (doubleMatrix A B) ↔
      LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin ∧
        Nonempty (LinearMap.range A.mulVecLin ≃ₗ[K] LinearMap.range B.mulVecLin) ∧
        LinearMap.range B.mulVecLin = LinearMap.range (B * A).mulVecLin := by
  refine ⟨fun h ↦ ⟨range_mul_left_eq_of_hasDoublePseudoinverse h,
    nonempty_range_equiv_of_hasDoublePseudoinverse h,
    range_mul_right_eq_of_hasDoublePseudoinverse h⟩, ?_⟩
  rintro ⟨hAB, ⟨e⟩, hBA⟩
  have hrank : A.rank = B.rank := e.finrank_eq
  have hFwdAB : MatchesForwardDiagram A B := matchesForwardDiagram_of_range_eq hAB hrank hBA
  have hFwdBA : MatchesForwardDiagram B A :=
    matchesForwardDiagram_of_range_eq hBA.symm hrank.symm hAB.symm
  rcases exists_matchesReverseDiagram_of_matchesForwardDiagram hFwdAB with ⟨C, hC⟩
  rcases exists_matchesReverseDiagram_of_matchesForwardDiagram hFwdBA with ⟨D, hD⟩
  exact ⟨doubleMatrix C D,
    isMoorePenroseInverse_of_matchesFourDiagrams ⟨hFwdAB, hFwdBA, hC, hD⟩⟩

/-- **Corollary 6.4.1** (`\label{rank-necessary-and-sufficient}`, L625): the double /
double-complex matrix $M = [A, B]$ has a Moore–Penrose pseudoinverse if and only if
$\mathrm{rank}(AB) = \mathrm{rank}(A) = \mathrm{rank}(B) = \mathrm{rank}(BA)$. -/
theorem hasDoublePseudoinverse_doubleMatrix_iff_rank [Fintype n] (A B : Matrix n n K) :
    HasDoublePseudoinverse (doubleMatrix A B) ↔
      (A * B).rank = A.rank ∧ A.rank = B.rank ∧ B.rank = (B * A).rank := by
  rw [hasDoublePseudoinverse_doubleMatrix_iff_range]
  have hleAB : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin
  have hleBA : LinearMap.range (B * A).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range A.mulVecLin B.mulVecLin
  have hrank_of_range {M₁ M₂ : Matrix n n K}
      (h : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) :
      M₁.rank = M₂.rank := by
    change Module.finrank K (LinearMap.range M₁.mulVecLin) =
      Module.finrank K (LinearMap.range M₂.mulVecLin)
    rw [h]
  refine ⟨?_, ?_⟩
  · rintro ⟨hAB, ⟨e⟩, hBA⟩
    exact ⟨hrank_of_range hAB, e.finrank_eq, hrank_of_range hBA⟩
  · rintro ⟨hAB, hrank, hBA⟩
    refine ⟨Submodule.eq_of_le_of_finrank_eq hleAB hAB,
      ⟨LinearEquiv.ofFinrankEq _ _ hrank⟩,
      (Submodule.eq_of_le_of_finrank_eq hleBA hBA.symm).symm⟩

end FourDiagramsPseudoinverse

end Papers.arxiv_2105_10455
