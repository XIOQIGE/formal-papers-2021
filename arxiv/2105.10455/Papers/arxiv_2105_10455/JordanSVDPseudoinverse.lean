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

public import Papers.arxiv_2105_10455.OrthonormalExtension

/-!
# Block Pseudoinverses, Jordan Block Pseudoinverses, and the Main Theorem

This module formalizes the second part of Section 7
(`\label{relationship-between-the-pseudoinverse-and-the-jordan-svd}`, lines 742–810) and the
Section 8 rank sufficient condition (lines 845–848) of Ran Gutin,
*"An analogue of the relationship between SVD and pseudoinverse over double-complex matrices"*
(`arXiv:2105.10455`).

## Main definitions and results

- `isMoorePenroseInverse_fromBlocks`, `exists_isMoorePenroseInverse_fromBlocks_iff`,
  `eq_fromBlocks_of_isMoorePenroseInverse_fromBlocks`, `isMoorePenroseInverse_sigmaBlockDiag`,
  `exists_isMoorePenroseInverse_sigmaBlockDiag_iff` (**Lemma 7.3**, L742–770): block-diagonal
  Moore–Penrose pseudoinverses over
  arbitrary star-semirings, including the direct-sum formula $(L \oplus M)^+ = L^+ \oplus M^+$.
- `isUnit_upperJordanBlock_iff`, `isMoorePenroseInverse_upperJordanBlock`,
  `hasDoublePseudoinverse_doubleMatrix_upperJordanBlock_iff`, `jordanNormalMatrixPinv`,
  `isMoorePenroseInverse_jordanNormalMatrix`,
  `hasDoublePseudoinverse_doubleMatrix_jordanNormalMatrix_iff`,
  `isMoorePenroseInverse_doubleMatrix_jordanNormalMatrix` (**Lemma 7.4**, L772–781): complex and
  double-complex pseudoinverses of
  Jordan blocks and Jordan normal matrices.
- `ker_conjTranspose_mul_self_of_hasDoublePseudoinverse`,
  `ker_mulVecLin_eq_of_hasDoublePseudoinverse` (**Lemma 7.5**, L783–788):
  if $M = [A, B]$ has a pseudoinverse, then $\ker(M^* M) = \ker(M)$.
- `exists_isJordanSVD_and_isMoorePenroseInverse_of_hasDoublePseudoinverse`,
  `hasJordanSVD_of_hasDoublePseudoinverse` (**Theorem 7.6**, L790–809 & L636–639): if the
  Moore–Penrose pseudoinverse of $M$ exists, then so does its Jordan SVD $M = U [J, J] V^*$, with
  $J^+$ the complex Moore–Penrose pseudoinverse of $J$, $[J, J]^+ = [J^+, J^+]$, and
  $M^+ = V [J^+, J^+] U^*$.
- `hasJordanSVD_doubleMatrix_of_rank_eq` (Section 8, L845–848): the sufficient rank condition
  $\mathrm{rank}(A) = \mathrm{rank}(B) = \mathrm{rank}(AB) = \mathrm{rank}(BA)$ for the
  existence of the Jordan SVD of $[A, B]$.
-/

public section

namespace Papers.arxiv_2105_10455

open Matrix QuadraticAlgebra

/-! ### Lemma 7.3 (`\label{block-matrix-condition}`, L742–770): Block-diagonal pseudoinverses -/

section BlockPseudoinverse

variable {R : Type*} [Semiring R] [StarRing R]

/-- Forward direction of **Lemma 7.3** (`\label{block-matrix-condition}`, L752): if $L^+$ is a
Moore–Penrose pseudoinverse of $L$ and $M^+$ is a Moore–Penrose pseudoinverse of $M$, then
$L^+ \oplus M^+$ is a Moore–Penrose pseudoinverse of $L \oplus M$. -/
theorem isMoorePenroseInverse_fromBlocks {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    {L : Matrix m₁ n₁ R} {L_pinv : Matrix n₁ m₁ R}
    {M : Matrix m₂ n₂ R} {M_pinv : Matrix n₂ m₂ R}
    (hL : Matrix.IsMoorePenroseInverse L L_pinv)
    (hM : Matrix.IsMoorePenroseInverse M M_pinv) :
    Matrix.IsMoorePenroseInverse
      (Matrix.fromBlocks L 0 0 M) (Matrix.fromBlocks L_pinv 0 0 M_pinv) :=
  ⟨by simp [Matrix.fromBlocks_multiply, hL.1, hM.1],
   by simp [Matrix.fromBlocks_multiply, hL.2.1, hM.2.1],
   by simp [Matrix.IsHermitian, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
     hL.2.2.1.eq, hM.2.2.1.eq],
   by simp [Matrix.IsHermitian, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
     hL.2.2.2.eq, hM.2.2.2.eq]⟩

private theorem isMoorePenroseInverse_mul_self_mul {m n : Type*} [Fintype m] [Fintype n]
    {L : Matrix m n R} {A : Matrix n m R}
    (h1 : L * A * L = L) (h3 : (L * A).IsHermitian) (h4 : (A * L).IsHermitian) :
    Matrix.IsMoorePenroseInverse L (A * L * A) := by
  have hLA : L * (A * L * A) = L * A := by
    calc L * (A * L * A) = (L * A * L) * A := by simp only [Matrix.mul_assoc]
      _ = L * A := by rw [h1]
  have hAL : (A * L * A) * L = A * L := by
    calc (A * L * A) * L = A * (L * A * L) := by simp only [Matrix.mul_assoc]
      _ = A * L := by rw [h1]
  have h2 : (A * L * A) * L * (A * L * A) = A * L * A := by
    calc (A * L * A) * L * (A * L * A) = A * (L * A * L) * A := by
          rw [hAL]; simp only [Matrix.mul_assoc]
      _ = A * L * A := by rw [h1]
  exact ⟨by rw [hLA, h1], h2, hLA.symm ▸ h3, hAL.symm ▸ h4⟩

/-- **Lemma 7.3 (`\label{block-matrix-condition}`, L742–770)**: Over any star-semiring $R$, a block
direct sum $L \oplus M = \mathrm{fromBlocks}\,L\,0\,0\,M$ has a Moore–Penrose pseudoinverse if and
only if $L$ and $M$ have Moore–Penrose pseudoinverses. -/
theorem exists_isMoorePenroseInverse_fromBlocks_iff {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (L : Matrix m₁ n₁ R) (M : Matrix m₂ n₂ R) :
    (∃ G, Matrix.IsMoorePenroseInverse (Matrix.fromBlocks L 0 0 M) G) ↔
      (∃ L_pinv, Matrix.IsMoorePenroseInverse L L_pinv) ∧
        (∃ M_pinv, Matrix.IsMoorePenroseInverse M M_pinv) := by
  constructor
  · rintro ⟨G, hG⟩
    let A := G.toBlocks₁₁; let B := G.toBlocks₁₂; let C := G.toBlocks₂₁; let D := G.toBlocks₂₂
    rw [← Matrix.fromBlocks_toBlocks G] at hG
    have h1 := hG.1
    have h3 : (Matrix.fromBlocks L 0 0 M * Matrix.fromBlocks A B C D)ᴴ =
        Matrix.fromBlocks L 0 0 M * Matrix.fromBlocks A B C D := hG.2.2.1.eq
    have h4 : (Matrix.fromBlocks A B C D * Matrix.fromBlocks L 0 0 M)ᴴ =
        Matrix.fromBlocks A B C D * Matrix.fromBlocks L 0 0 M := hG.2.2.2.eq
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1 h3 h4
    exact ⟨⟨A * L * A, isMoorePenroseInverse_mul_self_mul
        (by simpa [Matrix.mul_assoc] using congrArg Matrix.toBlocks₁₁ h1)
        (congrArg Matrix.toBlocks₁₁ h3) (congrArg Matrix.toBlocks₁₁ h4)⟩,
      ⟨D * M * D, isMoorePenroseInverse_mul_self_mul
        (by simpa [Matrix.mul_assoc] using congrArg Matrix.toBlocks₂₂ h1)
        (congrArg Matrix.toBlocks₂₂ h3) (congrArg Matrix.toBlocks₂₂ h4)⟩⟩
  · rintro ⟨⟨L_pinv, hL⟩, ⟨M_pinv, hM⟩⟩
    exact ⟨Matrix.fromBlocks L_pinv 0 0 M_pinv, isMoorePenroseInverse_fromBlocks hL hM⟩

/-- Explicit direct-sum formula of **Lemma 7.3** (`\label{block-matrix-condition}`, L744 & L754):
over any star-semiring $R$, if $G$ is the Moore–Penrose pseudoinverse of $L \oplus M$, then its
off-diagonal blocks vanish, its diagonal blocks are $L^+$ and $M^+$, and
$G = L^+ \oplus M^+$. -/
theorem eq_fromBlocks_of_isMoorePenroseInverse_fromBlocks {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    {L : Matrix m₁ n₁ R} {M : Matrix m₂ n₂ R} {G : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) R}
    (hG : Matrix.IsMoorePenroseInverse (Matrix.fromBlocks L 0 0 M) G) :
    G.toBlocks₁₂ = 0 ∧ G.toBlocks₂₁ = 0 ∧
      Matrix.IsMoorePenroseInverse L G.toBlocks₁₁ ∧
      Matrix.IsMoorePenroseInverse M G.toBlocks₂₂ ∧
      G = Matrix.fromBlocks G.toBlocks₁₁ 0 0 G.toBlocks₂₂ := by
  obtain ⟨⟨L_pinv, hL⟩, ⟨M_pinv, hM⟩⟩ :=
    (exists_isMoorePenroseInverse_fromBlocks_iff L M).mp ⟨G, hG⟩
  have hEq : G = Matrix.fromBlocks L_pinv 0 0 M_pinv :=
    doublePseudoinverse_unique hG (isMoorePenroseInverse_fromBlocks hL hM)
  have h11 : G.toBlocks₁₁ = L_pinv := by rw [hEq, Matrix.toBlocks_fromBlocks₁₁]
  have h12 : G.toBlocks₁₂ = 0 := by rw [hEq, Matrix.toBlocks_fromBlocks₁₂]
  have h21 : G.toBlocks₂₁ = 0 := by rw [hEq, Matrix.toBlocks_fromBlocks₂₁]
  have h22 : G.toBlocks₂₂ = M_pinv := by rw [hEq, Matrix.toBlocks_fromBlocks₂₂]
  exact ⟨h12, h21, h11 ▸ hL, h22 ▸ hM, by rw [h11, h22]; exact hEq⟩

private theorem sigmaBlockDiag_conjTranspose {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (Matrix.sigmaBlockDiag r hsum B)ᴴ = Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᴴ) := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  refine Matrix.ext fun a b ↦ ?_
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a; obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  change star (Matrix.sigmaBlockDiag r hsum B
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))) =
    Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᴴ)
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same,
      Matrix.conjTranspose_apply]
  · rw [Matrix.sigmaBlockDiag_apply_ne r hsum B (Ne.symm hk),
      Matrix.sigmaBlockDiag_apply_ne r hsum _ hk, star_zero]

private def extractDiagBlock {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (G : Matrix (Fin d) (Fin d) R) (k : Fin p) : Matrix (Fin (r k)) (Fin (r k)) R :=
  Matrix.of fun i j ↦
    G (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))

omit [StarRing R] in
private theorem extractDiagBlock_sigmaBlockDiag {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (k : Fin p) :
    extractDiagBlock r hsum (Matrix.sigmaBlockDiag r hsum B) k = B k :=
  Matrix.ext (Matrix.sigmaBlockDiag_apply_same r hsum B k)

private theorem extractDiagBlock_conjTranspose {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (G : Matrix (Fin d) (Fin d) R) (k : Fin p) :
    extractDiagBlock r hsum Gᴴ k = (extractDiagBlock r hsum G k)ᴴ := rfl

omit [StarRing R] in
private theorem extractDiagBlock_sigmaBlockDiag_mul {p d : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = d) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)
    (G : Matrix (Fin d) (Fin d) R) (k : Fin p) :
    extractDiagBlock r hsum (Matrix.sigmaBlockDiag r hsum B * G) k =
      B k * extractDiagBlock r hsum G k := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  refine Matrix.ext fun i j ↦ ?_
  simp only [extractDiagBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, l⟩)) * _ = _
    rw [Matrix.sigmaBlockDiag_apply_same]; rfl
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k', l⟩)) * _ = 0
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hk'.symm, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ k))

omit [StarRing R] in
private theorem extractDiagBlock_mul_sigmaBlockDiag {p d : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = d) (G : Matrix (Fin d) (Fin d) R)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (k : Fin p) :
    extractDiagBlock r hsum (G * Matrix.sigmaBlockDiag r hsum B) k =
      extractDiagBlock r hsum G k * B k := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  refine Matrix.ext fun i j ↦ ?_
  simp only [extractDiagBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    change _ * Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, l⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) = _
    rw [Matrix.sigmaBlockDiag_apply_same]; rfl
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    change _ * Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k', l⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) = 0
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hk', mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ k))

/-- Indexed block-diagonal version of **Lemma 7.3**: if each block $B_i$ has Moore–Penrose
pseudoinverse $B_i^+$, then `Matrix.sigmaBlockDiag r hsum B` has Moore–Penrose pseudoinverse
`Matrix.sigmaBlockDiag r hsum B_pinv`. -/
theorem isMoorePenroseInverse_sigmaBlockDiag {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    {B B_pinv : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R}
    (hB : ∀ i, Matrix.IsMoorePenroseInverse (B i) (B_pinv i)) :
    Matrix.IsMoorePenroseInverse
      (Matrix.sigmaBlockDiag r hsum B) (Matrix.sigmaBlockDiag r hsum B_pinv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_mul]
    congr 1; funext i; exact (hB i).1
  · rw [← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_mul]
    congr 1; funext i; exact (hB i).2.1
  · rw [Matrix.IsHermitian, ← Matrix.sigmaBlockDiag_mul, sigmaBlockDiag_conjTranspose]
    congr 1; funext i; exact (hB i).2.2.1.eq
  · rw [Matrix.IsHermitian, ← Matrix.sigmaBlockDiag_mul, sigmaBlockDiag_conjTranspose]
    congr 1; funext i; exact (hB i).2.2.2.eq

/-- Indexed block-diagonal equivalence of **Lemma 7.3**:
`Matrix.sigmaBlockDiag r hsum B` has a Moore–Penrose pseudoinverse if and only if every block $B_i$
has a Moore–Penrose pseudoinverse. -/
theorem exists_isMoorePenroseInverse_sigmaBlockDiag_iff {p d : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = d) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (∃ G, Matrix.IsMoorePenroseInverse (Matrix.sigmaBlockDiag r hsum B) G) ↔
      ∀ i, ∃ G_i, Matrix.IsMoorePenroseInverse (B i) G_i := by
  constructor
  · rintro ⟨G, hG⟩ i
    let A_i := extractDiagBlock r hsum G i
    have h1 : B i * A_i * B i = B i := by
      have h := congrArg (fun M ↦ extractDiagBlock r hsum M i) hG.1
      rwa [extractDiagBlock_mul_sigmaBlockDiag, extractDiagBlock_sigmaBlockDiag_mul,
        extractDiagBlock_sigmaBlockDiag] at h
    have h3 : (B i * A_i).IsHermitian := by
      have h := congrArg (fun M ↦ extractDiagBlock r hsum M i) hG.2.2.1.eq
      rwa [extractDiagBlock_conjTranspose, extractDiagBlock_sigmaBlockDiag_mul] at h
    have h4 : (A_i * B i).IsHermitian := by
      have h := congrArg (fun M ↦ extractDiagBlock r hsum M i) hG.2.2.2.eq
      rwa [extractDiagBlock_conjTranspose, extractDiagBlock_mul_sigmaBlockDiag] at h
    exact ⟨A_i * B i * A_i, isMoorePenroseInverse_mul_self_mul h1 h3 h4⟩
  · intro h; choose G_i hG_i using h
    exact ⟨Matrix.sigmaBlockDiag r hsum G_i, isMoorePenroseInverse_sigmaBlockDiag r hsum hG_i⟩

end BlockPseudoinverse

/-- `doubleMatrix` commutes with `Matrix.sigmaBlockDiag`. -/
theorem doubleMatrix_sigmaBlockDiag {K : Type*} [Field K] [NeZero (2 : K)] {p d : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (A B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K) :
    doubleMatrix (Matrix.sigmaBlockDiag r hsum A) (Matrix.sigmaBlockDiag r hsum B) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ doubleMatrix (A i) (B i)) := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  refine Matrix.ext fun a b ↦ ?_
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a; obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  change doubleMatrix (Matrix.sigmaBlockDiag r hsum A) (Matrix.sigmaBlockDiag r hsum B)
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)) =
    Matrix.sigmaBlockDiag r hsum (fun i ↦ doubleMatrix (A i) (B i))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Matrix.sigmaBlockDiag_apply_same, doubleMatrix_apply,
      Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same, doubleMatrix_apply]
  · rw [Matrix.sigmaBlockDiag_apply_ne r hsum _ hk, doubleMatrix_apply,
      Matrix.sigmaBlockDiag_apply_ne r hsum A hk,
      Matrix.sigmaBlockDiag_apply_ne r hsum B (Ne.symm hk)]
    exact _root_.map_zero SplitComplex.toNullCoordsFieldAlgEquiv.symm

/-- For double / double-complex block-diagonal matrices,
`[sigmaBlockDiag r hsum A, sigmaBlockDiag r hsum B]` has a Moore–Penrose pseudoinverse if and only
if each block `[A i, B i]` has a Moore–Penrose pseudoinverse. -/
theorem hasDoublePseudoinverse_doubleMatrix_sigmaBlockDiag_iff {K : Type*}
    [Field K] [NeZero (2 : K)] {p d : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (A B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K) :
    HasDoublePseudoinverse
        (doubleMatrix (Matrix.sigmaBlockDiag r hsum A) (Matrix.sigmaBlockDiag r hsum B)) ↔
      ∀ i, HasDoublePseudoinverse (doubleMatrix (A i) (B i)) := by
  simp only [hasDoublePseudoinverse_iff, doubleMatrix_sigmaBlockDiag]
  exact exists_isMoorePenroseInverse_sigmaBlockDiag_iff r hsum (fun i ↦ doubleMatrix (A i) (B i))

/-! ### Lemma 7.4 (`\label{pseudoinverse-jordan-blocks}`, L772–781): Jordan block pseudoinverses -/

private theorem upperJordanBlock_zero_of_eq_one {R : Type*} [Semiring R] {r : ℕ} (hr : r = 1) :
    Matrix.upperJordanBlock r (0 : R) = 0 := by
  subst hr; refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
  simp [Matrix.upperJordanBlock_apply]

/-- An upper Jordan block `Matrix.upperJordanBlock m μ` of positive size $m > 0$ over a field is
invertible if and only if its eigenvalue $\mu$ is nonzero. -/
theorem isUnit_upperJordanBlock_iff {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) (μ : K) :
    IsUnit (Matrix.upperJordanBlock m μ) ↔ μ ≠ 0 := by
  classical
  refine ⟨fun hunit hμ ↦ ?_, fun hμ ↦ by simpa using Matrix.isUnit_upperJordanBlock_sub_of_ne m hμ⟩
  subst hμ
  have h1 := Matrix.finrank_ker_upperJordanBlock_sub_pow m (0 : K) (0 : K) 1
  rw [_root_.map_zero, sub_zero, pow_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hunit), finrank_bot] at h1
  omega

/-- If $A \in M_n(K)$ is invertible, then $[A^{-1}, A^{-1}]$ is the Moore–Penrose pseudoinverse of
$[A, A]$ (Section 7, L780). -/
theorem isMoorePenroseInverse_doubleMatrix_inv {K n : Type*} [Field K] [NeZero (2 : K)]
    [Fintype n] [DecidableEq n] {A : Matrix n n K} (hA : IsUnit A) :
    Matrix.IsMoorePenroseInverse (doubleMatrix A A) (doubleMatrix A⁻¹ A⁻¹) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  rw [isMoorePenroseInverse_doubleMatrix_iff]
  simp [A.mul_nonsing_inv hdet, A.nonsing_inv_mul hdet]

/-- For a complex Jordan block $J = J_m(\mu)$ that is invertible or $1 \times 1$ zero
($\mu \neq 0 \vee m = 1$), its complex Moore–Penrose pseudoinverse $J^+$ is $J^{-1}$ when
$\mu \neq 0$ and $0$ when $\mu = 0$ (Lemma 7.4, L774 & L780). -/
theorem isMoorePenroseInverse_upperJordanBlock {m : ℕ} {μ : ℂ} (h : μ ≠ 0 ∨ m = 1) :
    Matrix.IsMoorePenroseInverse (Matrix.upperJordanBlock m μ)
      (if μ ≠ 0 then (Matrix.upperJordanBlock m μ)⁻¹ else 0) := by
  by_cases hμ : μ = 0
  · rcases h with hne | hm1
    · exact absurd hμ hne
    · subst hμ
      rw [ite_eq_right_iff.mpr (fun hne ↦ absurd rfl hne),
        upperJordanBlock_zero_of_eq_one hm1]
      exact Matrix.isMoorePenroseInverse_zero
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot)]
    exact Matrix.IsUnit.isMoorePenroseInverse_inv
      (by simpa using Matrix.isUnit_upperJordanBlock_sub_of_ne m hμ)

/-- For a single complex Jordan block $J = J_m(\mu)$ with $m > 0$, the double-complex matrix
$[J, J]$ has a Moore–Penrose pseudoinverse if and only if $J$ is invertible or $m = 1 \wedge
\mu = 0$ (equivalently $\mu \neq 0 \vee m = 1$), in which case its Moore–Penrose pseudoinverse is
$[J^{-1}, J^{-1}]$ when $\mu \neq 0$ and $[0, 0]$ when $\mu = 0$ (Lemma 7.4, L772–781). -/
theorem isMoorePenroseInverse_doubleMatrix_upperJordanBlock {m : ℕ} {μ : ℂ}
    (h : μ ≠ 0 ∨ m = 1) :
    Matrix.IsMoorePenroseInverse
      (doubleMatrix (Matrix.upperJordanBlock m μ) (Matrix.upperJordanBlock m μ))
      (doubleMatrix
        (if μ ≠ 0 then (Matrix.upperJordanBlock m μ)⁻¹ else 0)
        (if μ ≠ 0 then (Matrix.upperJordanBlock m μ)⁻¹ else 0)) := by
  by_cases hμ : μ = 0
  · rcases h with hne | hm1
    · exact absurd hμ hne
    · subst hμ
      rw [ite_eq_right_iff.mpr (fun hne ↦ absurd rfl hne),
        upperJordanBlock_zero_of_eq_one hm1, doubleMatrix_zero]
      exact Matrix.isMoorePenroseInverse_zero
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot)]
    exact isMoorePenroseInverse_doubleMatrix_inv
      (by simpa using Matrix.isUnit_upperJordanBlock_sub_of_ne m hμ)

/-- Single-block characterization of **Lemma 7.4** (`\label{pseudoinverse-jordan-blocks}`,
L774–781): for $J = J_m(\mu)$ with $m > 0$, $[J, J]$ has a Moore–Penrose pseudoinverse if and only
if $J$ is invertible or $(m = 1 \wedge \mu = 0)$ (equivalently $\mu \neq 0 \vee m = 1$). -/
theorem hasDoublePseudoinverse_doubleMatrix_upperJordanBlock_iff {m : ℕ} (hm : 0 < m) (μ : ℂ) :
    HasDoublePseudoinverse
        (doubleMatrix (Matrix.upperJordanBlock m μ) (Matrix.upperJordanBlock m μ)) ↔
      IsUnit (Matrix.upperJordanBlock m μ) ∨ (m = 1 ∧ μ = 0) := by
  rw [isUnit_upperJordanBlock_iff hm μ]
  refine ⟨fun h ↦ ?_, fun h ↦ hasDoublePseudoinverse_iff.mpr
    ⟨_, isMoorePenroseInverse_doubleMatrix_upperJordanBlock (h.elim Or.inl fun h1 ↦ Or.inr h1.1)⟩⟩
  by_cases hμ : μ = 0
  · subst hμ
    by_cases hm1 : m = 1
    · exact Or.inr ⟨hm1, rfl⟩
    · exact False.elim
        (not_hasDoublePseudoinverse_doubleMatrix_upperJordanBlock_zero (by omega) h)
  · exact Or.inl hμ

/-- The blockwise pseudoinverse $J^+ = \bigoplus_i J_i^+$ of a complex Jordan normal matrix
$J = \mathrm{jordanNormalMatrix}\,r\,\mu\,h_{\mathrm{sum}}$, where $J_i^+ = J_i^{-1}$ if
$\mu_i \neq 0$ and $J_i^+ = 0$ if $\mu_i = 0$ (Lemma 7.4, L774–781). -/
noncomputable def jordanNormalMatrixPinv {p d : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.sigmaBlockDiag r hsum fun i ↦
    if μ i ≠ 0 then (Matrix.upperJordanBlock (r i) (μ i))⁻¹ else 0

theorem jordanNormalMatrixPinv_def {p d : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = d) :
    jordanNormalMatrixPinv r μ hsum =
      Matrix.sigmaBlockDiag r hsum fun i ↦
        if μ i ≠ 0 then (Matrix.upperJordanBlock (r i) (μ i))⁻¹ else 0 := by rfl

/-- When $\forall i,\, \mu_i \neq 0 \vee r_i = 1$, `jordanNormalMatrixPinv r μ hsum` is the
complex Moore–Penrose pseudoinverse $J^+$ of
$J = \mathrm{jordanNormalMatrix}\,r\,\mu\,h_{\mathrm{sum}}$ (Lemma 7.4, L774 & L780). -/
theorem isMoorePenroseInverse_jordanNormalMatrix {p d : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d)
    (h : ∀ i, μ i ≠ 0 ∨ r i = 1) :
    Matrix.IsMoorePenroseInverse
      (Matrix.jordanNormalMatrix r μ hsum) (jordanNormalMatrixPinv r μ hsum) := by
  rw [Matrix.jordanNormalMatrix_def, jordanNormalMatrixPinv_def]
  exact isMoorePenroseInverse_sigmaBlockDiag r hsum fun i ↦
    isMoorePenroseInverse_upperJordanBlock (h i)

/-- **Lemma 7.4 (`\label{pseudoinverse-jordan-blocks}`, L772–781)**: For
$J = \mathrm{jordanNormalMatrix}\,r\,\mu\,h_{\mathrm{sum}}$ with $r_i > 0$, the double-complex
matrix $S = [J, J] = \bigoplus_i [J_i, J_i]$ has a Moore–Penrose pseudoinverse if and only if every
Jordan block $J_i$ is invertible or $1 \times 1$ zero ($r_i = 1 \wedge \mu_i = 0$), equivalently
$\forall i,\, \mu_i \neq 0 \vee r_i = 1$. -/
theorem hasDoublePseudoinverse_doubleMatrix_jordanNormalMatrix_iff {p d : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d) (hr : ∀ i, 0 < r i) :
    HasDoublePseudoinverse
        (doubleMatrix (Matrix.jordanNormalMatrix r μ hsum)
          (Matrix.jordanNormalMatrix r μ hsum)) ↔
      ∀ i, IsUnit (Matrix.upperJordanBlock (r i) (μ i)) ∨ (r i = 1 ∧ μ i = 0) := by
  rw [Matrix.jordanNormalMatrix_def, hasDoublePseudoinverse_doubleMatrix_sigmaBlockDiag_iff]
  exact forall_congr' fun i ↦ hasDoublePseudoinverse_doubleMatrix_upperJordanBlock_iff (hr i) (μ i)

/-- Explicit pseudoinverse formula of **Lemma 7.4** (`\label{pseudoinverse-jordan-blocks}`,
L774–781): when $\forall i,\, \mu_i \neq 0 \vee r_i = 1$, the Moore–Penrose pseudoinverse of
$S = [J, J]$ is $[J^+, J^+]$ with
$J^+ = \mathrm{jordanNormalMatrixPinv}\,r\,\mu\,h_{\mathrm{sum}}$. -/
theorem isMoorePenroseInverse_doubleMatrix_jordanNormalMatrix {p d : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d)
    (h : ∀ i, μ i ≠ 0 ∨ r i = 1) :
    Matrix.IsMoorePenroseInverse
      (doubleMatrix (Matrix.jordanNormalMatrix r μ hsum) (Matrix.jordanNormalMatrix r μ hsum))
      (doubleMatrix (jordanNormalMatrixPinv r μ hsum) (jordanNormalMatrixPinv r μ hsum)) := by
  rw [Matrix.jordanNormalMatrix_def, jordanNormalMatrixPinv_def,
    doubleMatrix_sigmaBlockDiag, doubleMatrix_sigmaBlockDiag]
  exact isMoorePenroseInverse_sigmaBlockDiag r hsum fun i ↦
    isMoorePenroseInverse_doubleMatrix_upperJordanBlock (h i)

/-- The diagonal indicator vector $e \in \{0, 1\}^d$ of the invertible Jordan blocks of
`Matrix.jordanNormalMatrix r μ hsum`, equal to $1$ on blocks with $\mu_i \neq 0$ and $0$ on blocks
with $\mu_i = 0$ (Section 7, L803–806). -/
noncomputable def jordanBlockUnitIndicator {p d : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = d) : Fin d → ℂ :=
  fun a ↦ if μ ((finSigmaFinEquiv.trans (finCongr hsum)).symm a).1 ≠ 0 then 1 else 0

theorem jordanBlockUnitIndicator_def {p d : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = d) :
    jordanBlockUnitIndicator r μ hsum =
      fun a ↦ if μ ((finSigmaFinEquiv.trans (finCongr hsum)).symm a).1 ≠ 0 then 1 else 0 := by rfl

/-- Each entry of `jordanBlockUnitIndicator r μ hsum` is $1$ or $0$, and when
$\forall i,\, \mu_i \neq 0 \vee r_i = 1$, the products $J J^+$, $J^+ J$, and $J^+ J^2 J^+$ all
equal $\mathrm{diag}(e)$ while $J\,\mathrm{diag}(e) = \mathrm{diag}(e)\,J = J$ and
$J^+\,\mathrm{diag}(e) = \mathrm{diag}(e)\,J^+ = J^+$ (Section 7, L803–808). -/
theorem jordanNormalMatrix_mul_pinv_eq_diagonal {p d : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d)
    (h : ∀ i, μ i ≠ 0 ∨ r i = 1) :
    let J := Matrix.jordanNormalMatrix r μ hsum
    let J_pinv := jordanNormalMatrixPinv r μ hsum
    let e := jordanBlockUnitIndicator r μ hsum
    (∀ a, e a = 1 ∨ e a = 0) ∧
      J * J_pinv = Matrix.diagonal e ∧ J_pinv * J = Matrix.diagonal e ∧
      J_pinv * J ^ 2 * J_pinv = Matrix.diagonal e ∧
      J * Matrix.diagonal e = J ∧ Matrix.diagonal e * J = J ∧
      J_pinv * Matrix.diagonal e = J_pinv ∧ Matrix.diagonal e * J_pinv = J_pinv := by
  intro J J_pinv e
  have he (a : Fin d) : e a = 1 ∨ e a = 0 := by
    by_cases hμ : μ ((finSigmaFinEquiv.trans (finCongr hsum)).symm a).1 = 0
    · right; dsimp [e, jordanBlockUnitIndicator]
      exact ite_eq_right_iff.mpr fun hne ↦ absurd hμ hne
    · left; dsimp [e, jordanBlockUnitIndicator]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hμ hnot
  have hdiag_sigma : Matrix.sigmaBlockDiag r hsum
      (fun i ↦ if μ i ≠ 0 then (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ) else 0) =
      Matrix.diagonal e := by
    let eqv := finSigmaFinEquiv.trans (finCongr hsum)
    refine Matrix.ext fun a b ↦ ?_
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := eqv.surjective a; obtain ⟨⟨k₂, i₂⟩, rfl⟩ := eqv.surjective b
    have he_k : e (eqv ⟨k₁, i₁⟩) = if μ k₁ ≠ 0 then 1 else 0 := by
      change (if μ (eqv.symm (eqv ⟨k₁, i₁⟩)).1 ≠ 0 then (1 : ℂ) else 0) = _
      rw [eqv.symm_apply_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      change Matrix.sigmaBlockDiag r hsum _
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩)) =
        Matrix.diagonal e (eqv ⟨k₁, i₁⟩) (eqv ⟨k₁, i₂⟩)
      rw [Matrix.sigmaBlockDiag_apply_same]
      by_cases hμ : μ k₁ = 0
      · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hμ hne), Matrix.zero_apply]
        by_cases hi : i₁ = i₂
        · subst hi; rw [Matrix.diagonal_apply_eq, he_k,
            ite_eq_right_iff.mpr (fun hne ↦ absurd hμ hne)]
        · rw [Matrix.diagonal_apply_ne _ fun h ↦
            hi (eq_of_heq (Sigma.mk.inj_iff.mp (eqv.injective h)).2)]
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot)]
        by_cases hi : i₁ = i₂
        · subst hi; rw [Matrix.diagonal_apply_eq, he_k,
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot), Matrix.one_apply_eq]
        · rw [Matrix.diagonal_apply_ne _ fun h ↦
            hi (eq_of_heq (Sigma.mk.inj_iff.mp (eqv.injective h)).2), Matrix.one_apply_ne hi]
    · change Matrix.sigmaBlockDiag r hsum _
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)) =
        Matrix.diagonal e (eqv ⟨k₁, i₁⟩) (eqv ⟨k₂, i₂⟩)
      rw [Matrix.sigmaBlockDiag_apply_ne r hsum _ hk,
        Matrix.diagonal_apply_ne _ fun h ↦ hk (Sigma.mk.inj_iff.mp (eqv.injective h)).1]
  have hJJp : J * J_pinv = Matrix.diagonal e := by
    rw [← hdiag_sigma]
    change Matrix.sigmaBlockDiag r hsum _ * Matrix.sigmaBlockDiag r hsum _ = _
    rw [← Matrix.sigmaBlockDiag_mul]; congr 1; funext i
    by_cases hμ : μ i = 0
    · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hμ hne),
        ite_eq_right_iff.mpr (fun hne ↦ absurd hμ hne), Matrix.mul_zero]
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot)]
      have hunit : IsUnit (Matrix.upperJordanBlock (r i) (μ i)) := by
        simpa using Matrix.isUnit_upperJordanBlock_sub_of_ne (r i) hμ
      exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)
  have hJpJ : J_pinv * J = Matrix.diagonal e := by
    rw [← hdiag_sigma]
    change Matrix.sigmaBlockDiag r hsum _ * Matrix.sigmaBlockDiag r hsum _ = _
    rw [← Matrix.sigmaBlockDiag_mul]; congr 1; funext i
    by_cases hμ : μ i = 0
    · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hμ hne),
        ite_eq_right_iff.mpr (fun hne ↦ absurd hμ hne), Matrix.zero_mul]
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hμ hnot)]
      have hunit : IsUnit (Matrix.upperJordanBlock (r i) (μ i)) := by
        simpa using Matrix.isUnit_upperJordanBlock_sub_of_ne (r i) hμ
      exact Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)
  have hMP := (isMoorePenroseInverse_doubleMatrix_iff J J J_pinv J_pinv).mp
    (isMoorePenroseInverse_doubleMatrix_jordanNormalMatrix r μ hsum h)
  have hJ_e : J * Matrix.diagonal e = J := by rw [← hJpJ, ← Matrix.mul_assoc, hMP.1.1]
  have he_J : Matrix.diagonal e * J = J := by rw [← hJJp, hMP.1.1]
  have hJp_e : J_pinv * Matrix.diagonal e = J_pinv := by rw [← hJJp, ← Matrix.mul_assoc, hMP.2.1.1]
  have he_Jp : Matrix.diagonal e * J_pinv = J_pinv := by rw [← hJpJ, hMP.2.1.1]
  have hJpJ2Jp : J_pinv * J ^ 2 * J_pinv = Matrix.diagonal e := by
    calc J_pinv * J ^ 2 * J_pinv = J_pinv * (J * (J * J_pinv)) := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal e := by rw [hJJp, hJ_e, hJpJ]
  exact ⟨he, hJJp, hJpJ, hJpJ2Jp, hJ_e, he_J, hJp_e, he_Jp⟩

/-! ### Lemma 7.5 (`\label{kernel-pinv}`, L783–788): $\ker(M^* M) = \ker(M)$ -/

/-- If $G$ is a Moore–Penrose pseudoinverse of $M$ over any star-semiring, then
$G^* M^* M = M$ (since $G^* M^* M = (M G)^* M = M G M = M$). -/
theorem conjTranspose_mul_conjTranspose_mul_self_of_isMoorePenroseInverse
    {R m n : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]
    {M : Matrix m n R} {G : Matrix n m R} (hG : Matrix.IsMoorePenroseInverse M G) :
    Gᴴ * (Mᴴ * M) = M := by
  rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hG.2.2.1.eq, hG.1]

/-- **Lemma 7.5 (`\label{kernel-pinv}`, L783–788)**: If $M$ has a Moore–Penrose pseudoinverse, then
$\ker(M^* M) = \ker(M)$. -/
theorem ker_conjTranspose_mul_self_of_hasDoublePseudoinverse
    {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {M : Matrix m n (SplitComplex K)} (hM : HasDoublePseudoinverse M) :
    LinearMap.ker (Mᴴ * M).mulVecLin = LinearMap.ker M.mulVecLin := by
  rcases hasDoublePseudoinverse_iff.mp hM with ⟨G, hG⟩
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [← mulVec_mulVec, hx, mulVec_zero]⟩
  rw [← conjTranspose_mul_conjTranspose_mul_self_of_isMoorePenroseInverse hG,
    ← mulVec_mulVec, hx, mulVec_zero]

private theorem doubleMatrix_mulVec_nullCoords_eq_zero_iff
    {K m n : Type*} [Field K] [NeZero (2 : K)] [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) (u w : n → K) :
    (doubleMatrix A B *ᵥ
      fun k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm (w k, u k)) = 0 ↔
      Bᵀ *ᵥ w = 0 ∧ A *ᵥ u = 0 := by
  rw [funext_iff, funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [← SplitComplex.toNullCoordsFieldAlgEquiv.injective.eq_iff, Pi.zero_apply,
    _root_.map_zero, toNullCoordsFieldAlgEquiv_doubleMatrix_mulVec, Prod.mk_eq_zero]
  rfl

/-- Componentwise form of **Lemma 7.5** (L787): if $M = [A, B]$ has a Moore–Penrose pseudoinverse,
then $\ker(A) = \ker(BA)$ and $\ker(B^T) = \ker(A^T B^T)$. -/
theorem ker_mulVecLin_eq_of_hasDoublePseudoinverse
    {K n : Type*} [Field K] [NeZero (2 : K)] [Fintype n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    LinearMap.ker A.mulVecLin = LinearMap.ker (B * A).mulVecLin ∧
      LinearMap.ker Bᵀ.mulVecLin = LinearMap.ker (Aᵀ * Bᵀ).mulVecLin := by
  have hker := ker_conjTranspose_mul_self_of_hasDoublePseudoinverse h
  rw [doubleMatrix_conjTranspose, doubleMatrix_mul] at hker
  constructor
  · ext u
    let v : n → SplitComplex K :=
      fun k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm ((0 : n → K) k, u k)
    have hv : v ∈ LinearMap.ker (doubleMatrix (B * A) (B * A)).mulVecLin ↔
        v ∈ LinearMap.ker (doubleMatrix A B).mulVecLin := by rw [hker]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
      doubleMatrix_mulVec_nullCoords_eq_zero_iff, doubleMatrix_mulVec_nullCoords_eq_zero_iff] at hv
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    simpa only [mulVec_zero, true_and] using hv.symm
  · ext w
    let v : n → SplitComplex K :=
      fun k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm (w k, (0 : n → K) k)
    have hv : v ∈ LinearMap.ker (doubleMatrix (B * A) (B * A)).mulVecLin ↔
        v ∈ LinearMap.ker (doubleMatrix A B).mulVecLin := by rw [hker]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
      doubleMatrix_mulVec_nullCoords_eq_zero_iff, doubleMatrix_mulVec_nullCoords_eq_zero_iff,
      Matrix.transpose_mul] at hv
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    simpa only [mulVec_zero, and_true] using hv.symm

/-! ### Theorem 7.6 (Main theorem, L790–809 & L636–639): Pseudoinverse implies Jordan SVD -/

/-- If $M = U S V^*$ with double-unitary $U, V$ and $S^+$ is the Moore–Penrose pseudoinverse of
$S$, then $M^+ = V S^+ U^*$ is the Moore–Penrose pseudoinverse of $M$ (Section 7, L637–638). -/
theorem isMoorePenroseInverse_of_unitary_mul_conjTranspose {K n : Type*}
    [Field K] [Fintype n] [DecidableEq n]
    {M U S S_pinv V : Matrix n n (SplitComplex K)}
    (hU : IsDoubleUnitary U) (hV : IsDoubleUnitary V)
    (hS : Matrix.IsMoorePenroseInverse S S_pinv) (hM : M = U * S * Vᴴ) :
    Matrix.IsMoorePenroseInverse M (V * S_pinv * Uᴴ) := by
  subst hM
  have hMG : (U * S * Vᴴ) * (V * S_pinv * Uᴴ) = U * (S * S_pinv) * Uᴴ := by
    calc (U * S * Vᴴ) * (V * S_pinv * Uᴴ) = U * S * (Vᴴ * V) * S_pinv * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (S * S_pinv) * Uᴴ := by
          rw [isDoubleUnitary_iff.mp hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGM : (V * S_pinv * Uᴴ) * (U * S * Vᴴ) = V * (S_pinv * S) * Vᴴ := by
    calc (V * S_pinv * Uᴴ) * (U * S * Vᴴ) = V * S_pinv * (Uᴴ * U) * S * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (S_pinv * S) * Vᴴ := by
          rw [isDoubleUnitary_iff.mp hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * S * Vᴴ) * (V * S_pinv * Uᴴ) * (U * S * Vᴴ) =
          U * (S * S_pinv) * (Uᴴ * U) * S * Vᴴ := by rw [hMG]; simp only [Matrix.mul_assoc]
      _ = U * (S * S_pinv * S) * Vᴴ := by
          rw [isDoubleUnitary_iff.mp hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * S * Vᴴ := by rw [hS.1]
  · calc (V * S_pinv * Uᴴ) * (U * S * Vᴴ) * (V * S_pinv * Uᴴ) =
          V * (S_pinv * S) * (Vᴴ * V) * S_pinv * Uᴴ := by rw [hGM]; simp only [Matrix.mul_assoc]
      _ = V * (S_pinv * S * S_pinv) * Uᴴ := by
          rw [isDoubleUnitary_iff.mp hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * S_pinv * Uᴴ := by rw [hS.2.1]
  · rw [hMG, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.2.2.1.eq]; simp only [Matrix.mul_assoc]
  · rw [hGM, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.2.2.2.eq]; simp only [Matrix.mul_assoc]

/-- **Theorem 7.6 (Constructive main theorem, L636–639 & L790–809)**: If a double-complex matrix
$M \in M_d(\mathrm{DoubleComplex})$ has a Moore–Penrose pseudoinverse, then there exist
double-unitary matrices $U, V$ and complex matrices $J, J^+$ such that $J$ is a complex Jordan
matrix with no non-trivially nilpotent Jordan blocks, $M = U [J, J] V^*$ is a Jordan SVD of $M$,
$J^+$ is the complex Moore–Penrose pseudoinverse of $J$, $[J^+, J^+]$ is the Moore–Penrose
pseudoinverse of $[J, J]$, and $M^+ = V [J^+, J^+] U^*$ is the Moore–Penrose pseudoinverse
of $M$. -/
theorem exists_isJordanSVD_and_isMoorePenroseInverse_of_hasDoublePseudoinverse {d : ℕ}
    {M : Matrix (Fin d) (Fin d) DoubleComplex} (hM : HasDoublePseudoinverse M) :
    ∃ (U V : Matrix (Fin d) (Fin d) DoubleComplex) (J J_pinv : Matrix (Fin d) (Fin d) ℂ),
      HasNoNontrivialNilpotentJordanBlocks J ∧ IsJordanSVD M U J V ∧
        Matrix.IsMoorePenroseInverse J J_pinv ∧
        Matrix.IsMoorePenroseInverse (doubleMatrix J J) (doubleMatrix J_pinv J_pinv) ∧
        Matrix.IsMoorePenroseInverse M (V * doubleMatrix J_pinv J_pinv * Uᴴ) := by
  rcases hasDoublePseudoinverse_iff.mp hM with ⟨G, hG⟩
  let A := fstMat M; let B := sndMat M
  have hM_eq : doubleMatrix A B = M := doubleMatrix_fstMat_sndMat M
  have hBA_pinv : HasDoublePseudoinverse (doubleMatrix B A) := by
    rw [← doubleMatrix_conjTranspose A B, hM_eq]
    exact hasDoublePseudoinverse_iff.mpr ⟨Gᴴ, Matrix.isMoorePenroseInverse_conjTranspose_iff.mpr hG⟩
  obtain ⟨R, P, J, hR2, hP, hJ_nil, hR⟩ :=
    exists_sqrt_mul_with_noNontrivialNilpotentJordanBlocks hBA_pinv
  have hJ_jordan : IsComplexJordanMatrix J := hJ_nil.isComplexJordanMatrix
  rcases hasNoNontrivialNilpotentJordanBlocks_iff.mp hJ_nil with ⟨p, r, μ, hsum, hr, hμ_or, rfl⟩
  let J := Matrix.jordanNormalMatrix r μ hsum
  let J_pinv := jordanNormalMatrixPinv r μ hsum
  let e := jordanBlockUnitIndicator r μ hsum
  have hdiag : (∀ a, e a = 1 ∨ e a = 0) ∧
      J * J_pinv = Matrix.diagonal e ∧ J_pinv * J = Matrix.diagonal e ∧
      J_pinv * J ^ 2 * J_pinv = Matrix.diagonal e ∧
      J * Matrix.diagonal e = J ∧ Matrix.diagonal e * J = J ∧
      J_pinv * Matrix.diagonal e = J_pinv ∧ Matrix.diagonal e * J_pinv = J_pinv :=
    jordanNormalMatrix_mul_pinv_eq_diagonal r μ hsum hμ_or
  rcases hdiag with ⟨he, hJJp, hJpJ, hJpJ2Jp, hJ_e, he_J, hJp_e, he_Jp⟩
  let V : Matrix (Fin d) (Fin d) DoubleComplex := doubleMatrix P P⁻¹
  let S : Matrix (Fin d) (Fin d) DoubleComplex := doubleMatrix J J
  let S_pinv : Matrix (Fin d) (Fin d) DoubleComplex := doubleMatrix J_pinv J_pinv
  let E : Matrix (Fin d) (Fin d) DoubleComplex :=
    doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e)
  have hV : IsDoubleUnitary V := isDoubleUnitary_doubleMatrix_inv hP
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPJ2 : P * J ^ 2 * P⁻¹ = B * A := by
    rw [← hR2, hR, sq, sq]
    calc P * (J * J) * P⁻¹ = P * J * (P⁻¹ * P) * J * P⁻¹ := by
          rw [P.nonsing_inv_mul hPdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * J * P⁻¹ * (P * J * P⁻¹) := by simp only [Matrix.mul_assoc]
  have hMM : Mᴴ * M = V * doubleMatrix (J ^ 2) (J ^ 2) * Vᴴ := by
    rw [← hM_eq, doubleMatrix_conjTranspose, doubleMatrix_mul]
    simp only [V, doubleMatrix_conjTranspose, doubleMatrix_mul, ← hPJ2, Matrix.mul_assoc]
  let U' : Matrix (Fin d) (Fin d) DoubleComplex := M * V * S_pinv
  have hU'1 : (U')ᴴ * U' = E := by
    calc (U')ᴴ * U' = S_pinvᴴ * (Vᴴ * (Mᴴ * M) * V) * S_pinv := by
          simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = S_pinv * ((Vᴴ * V) * doubleMatrix (J ^ 2) (J ^ 2) * (Vᴴ * V)) * S_pinv := by
          have hSp_herm : S_pinvᴴ = S_pinv := doubleMatrix_conjTranspose J_pinv J_pinv
          rw [hSp_herm, hMM]; simp only [Matrix.mul_assoc]
      _ = S_pinv * doubleMatrix (J ^ 2) (J ^ 2) * S_pinv := by
          rw [isDoubleUnitary_iff.mp hV, Matrix.one_mul, Matrix.mul_one]
      _ = E := by simp only [S_pinv, E, doubleMatrix_mul, ← Matrix.mul_assoc, hJpJ2Jp]
  have hU'2 : U' * E = U' := by
    have hSpE : S_pinv * E = S_pinv := by simp only [S_pinv, E, doubleMatrix_mul, hJp_e, he_Jp]
    rw [Matrix.mul_assoc, hSpE]
  obtain ⟨U, hU, hUE⟩ := exists_isDoubleUnitary_mul_diagonal_eq U' e he hU'1 hU'2
  have hES : E * S = S := by simp only [E, S, doubleMatrix_mul, he_J, hJ_e]
  have hJ2E : doubleMatrix (J ^ 2) (J ^ 2) * E = doubleMatrix (J ^ 2) (J ^ 2) := by
    have h1 : J ^ 2 * Matrix.diagonal e = J ^ 2 := by rw [sq, Matrix.mul_assoc, hJ_e]
    have h2 : Matrix.diagonal e * J ^ 2 = J ^ 2 := by rw [sq, ← Matrix.mul_assoc, he_J]
    simp only [E, doubleMatrix_mul, h1, h2]
  have hSpS : S_pinv * S = E := by simp only [S_pinv, S, E, doubleMatrix_mul, hJpJ, hJJp]
  have hM_svd : M = U * S * Vᴴ := by
    calc M = Gᴴ * (Mᴴ * M) :=
          (conjTranspose_mul_conjTranspose_mul_self_of_isMoorePenroseInverse hG).symm
      _ = Gᴴ * (V * (doubleMatrix (J ^ 2) (J ^ 2) * E) * Vᴴ) := by rw [hMM, hJ2E]
      _ = Gᴴ * (V * doubleMatrix (J ^ 2) (J ^ 2) * (Vᴴ * V) * E * Vᴴ) := by
          rw [isDoubleUnitary_iff.mp hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Gᴴ * (Mᴴ * M)) * V * E * Vᴴ := by rw [hMM]; simp only [Matrix.mul_assoc]
      _ = M * V * (S_pinv * S) * Vᴴ := by
          rw [conjTranspose_mul_conjTranspose_mul_self_of_isMoorePenroseInverse hG, hSpS]
      _ = U' * S * Vᴴ := by simp only [U', Matrix.mul_assoc]
      _ = U * (E * S) * Vᴴ := by rw [← hUE, Matrix.mul_assoc U E S]
      _ = U * S * Vᴴ := by rw [hES]
  have hJ_pinv : Matrix.IsMoorePenroseInverse J J_pinv :=
    isMoorePenroseInverse_jordanNormalMatrix r μ hsum hμ_or
  have hS_pinv : Matrix.IsMoorePenroseInverse S S_pinv :=
    isMoorePenroseInverse_doubleMatrix_jordanNormalMatrix r μ hsum hμ_or
  exact ⟨U, V, J, J_pinv,
    hasNoNontrivialNilpotentJordanBlocks_iff.mpr ⟨p, r, μ, hsum, hr, hμ_or, rfl⟩,
    isJordanSVD_iff.mpr ⟨hU, hV, hJ_jordan, hM_svd⟩, hJ_pinv, hS_pinv,
    isMoorePenroseInverse_of_unitary_mul_conjTranspose hU hV hS_pinv hM_svd⟩

/-- **Theorem 7.6 (Main theorem, L790)**: If the Moore–Penrose pseudoinverse of a double-complex
matrix $M$ exists, then so does its Jordan SVD. -/
theorem hasJordanSVD_of_hasDoublePseudoinverse {d : ℕ}
    {M : Matrix (Fin d) (Fin d) DoubleComplex} (hM : HasDoublePseudoinverse M) :
    HasJordanSVD M := by
  obtain ⟨U, V, J, _, _, hSVD, _, _, _⟩ :=
    exists_isJordanSVD_and_isMoorePenroseInverse_of_hasDoublePseudoinverse hM
  exact hasJordanSVD_iff.mpr ⟨U, J, V, hSVD⟩

/-- **Section 8 sufficient rank condition (L845–848)**: If a pair of $d \times d$ complex matrices
$(A, B)$ satisfies $\mathrm{rank}(AB) = \mathrm{rank}(A) = \mathrm{rank}(B) = \mathrm{rank}(BA)$,
then $[A, B]$ has a Jordan SVD. -/
theorem hasJordanSVD_doubleMatrix_of_rank_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hAB : (A * B).rank = A.rank) (hrank : A.rank = B.rank) (hBA : B.rank = (B * A).rank) :
    HasJordanSVD (doubleMatrix A B) :=
  hasJordanSVD_of_hasDoublePseudoinverse
    ((hasDoublePseudoinverse_doubleMatrix_iff_rank A B).mpr ⟨hAB, hrank, hBA⟩)

end Papers.arxiv_2105_10455
