module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import Papers.arxiv_2104_01043.Prop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert-Space and Completely Positive Map Props (`FHilb₂` and `CPM₂`)

This module formalizes the semantic target categories of Section 1.4 of T. Carette, Y. D'Anello,
and S. Perdrix, *Quantum Algorithms and Oracles with the Scalable ZX-calculus* (`arXiv:2104.01043`,
`main.tex` lines 254–267 and 361–367), building directly on
`Cslib.BitString`, `Cslib.Quantum.densityConj`, `Cslib.Quantum.pureState`, `Cslib.Quantum.ket`,
`Cslib.Quantum.IsDensityMatrix`, and `Cslib.Quantum.partialTraceLeft`/`partialTraceRight`.

## Main definitions

- `Papers.arxiv_2104_01043.splitBits`, `Papers.arxiv_2104_01043.joinBits`,
  `Papers.arxiv_2104_01043.swapBits`: canonical register-splitting and wire-swap equivalences on
  `Cslib.BitString n = Fin n → Bool`.
- `Papers.arxiv_2104_01043.fhilbProp`: the symmetric compact-closed monochromatic prop `FHilb₂`
  of complex matrices `Matrix (BitString m) (BitString n) ℂ`.
- `Papers.arxiv_2104_01043.CPMMap`: completely positive `ℂ`-linear maps
  `Matrix (BitString n) (BitString n) ℂ →ₗ[ℂ] Matrix (BitString m) (BitString m) ℂ`.
- `Papers.arxiv_2104_01043.cpmProp`: the symmetric compact-closed monochromatic prop `CPM₂`.
- `Papers.arxiv_2104_01043.CPMMap.ofMatrix`, `CPMMap.ofKraus`: pure (`densityConj V`) and
  general Kraus constructors.
- `Papers.arxiv_2104_01043.CPMMap.discard`, `CPMMap.completelyMixed`: the discard (`trace`) and
  unnormalized completely mixed state maps (`main.tex:361-365`).

## Main results

- `Papers.arxiv_2104_01043.CPMMap.ofMatrix_comp_discard_of_isometry`: causality of isometries
  (`main.tex:367`, `isom0 = isom1 → causal0 = causal1`).
- `Papers.arxiv_2104_01043.CPMMap.ofMatrix_eq_ofMatrix_of_nonneg`: faithfulness of `densityConj`
  on nonnegative real matrices.
- `Papers.arxiv_2104_01043.literal_cup_cap_snake_false`: counterexample showing that the literal
  off-diagonal-free cup/cap formulas at `main.tex:259` fail the snake equation on `|0⟩⟨1|`,
  whereas the pure compact-closed cup/cap in `cpmProp` satisfy both snake equations.
-/

public section

namespace Papers.arxiv_2104_01043

open Matrix Finset Cslib Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Bitstring register splitting, joining, and swapping -/

/-- Concatenate two bitstrings `x : BitString n` and `y : BitString m` into `BitString (n + m)`. -/
@[expose] def joinBits {n m : ℕ} (x : BitString n) (y : BitString m) : BitString (n + m) :=
  Fin.addCases x y

@[simp] theorem joinBits_castAdd {n m : ℕ} (x : BitString n) (y : BitString m) (i : Fin n) :
    joinBits x y (Fin.castAdd m i) = x i :=
  Fin.addCases_left i

@[simp] theorem joinBits_natAdd {n m : ℕ} (x : BitString n) (y : BitString m) (j : Fin m) :
    joinBits x y (Fin.natAdd n j) = y j :=
  Fin.addCases_right j

/-- Canonical equivalence splitting `BitString (n + m)` into `BitString n × BitString m`. -/
@[expose] def splitBits (n m : ℕ) : BitString (n + m) ≃ BitString n × BitString m where
  toFun z := (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))
  invFun p := joinBits p.1 p.2
  left_inv z := by
    funext i
    by_cases h : i.val < n
    · have hi : i = Fin.castAdd m ⟨i.val, h⟩ := by ext; rfl
      rw [hi]
      exact Fin.addCases_left _
    · have hj : i.val - n < m := by omega
      have hi : i = Fin.natAdd n ⟨i.val - n, hj⟩ := by ext; simp; omega
      rw [hi]
      exact Fin.addCases_right _
  right_inv p := by
    ext i
    · dsimp only [joinBits]; exact Fin.addCases_left i
    · dsimp only [joinBits]; exact Fin.addCases_right i

@[simp] theorem splitBits_fst {n m : ℕ} (z : BitString (n + m)) (i : Fin n) :
    (splitBits n m z).1 i = z (Fin.castAdd m i) := rfl

@[simp] theorem splitBits_snd {n m : ℕ} (z : BitString (n + m)) (j : Fin m) :
    (splitBits n m z).2 j = z (Fin.natAdd n j) := rfl

@[simp] theorem splitBits_symm_apply {n m : ℕ} (p : BitString n × BitString m) :
    (splitBits n m).symm p = joinBits p.1 p.2 := rfl

@[simp] theorem splitBits_joinBits {n m : ℕ} (x : BitString n) (y : BitString m) :
    splitBits n m (joinBits x y) = (x, y) :=
  (splitBits n m).apply_symm_apply (x, y)

@[simp] theorem joinBits_splitBits {n m : ℕ} (z : BitString (n + m)) :
    joinBits (splitBits n m z).1 (splitBits n m z).2 = z :=
  (splitBits n m).symm_apply_apply z

/-- Reindex a bitstring along an equality of bitlengths. -/
@[expose] def castBits {n m : ℕ} (h : n = m) (x : BitString n) : BitString m :=
  fun i ↦ x (Fin.cast h.symm i)

@[simp] theorem castBits_rfl {n : ℕ} (x : BitString n) : castBits rfl x = x := rfl

theorem castBits_apply {n m : ℕ} (h : n = m) (x : BitString n) (i : Fin m) :
    castBits h x i = x (Fin.cast h.symm i) := by
  rfl

theorem castBits_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : BitString a) :
    castBits h2 (castBits h1 x) = castBits (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem castBits_joinBits_assoc {a b c : ℕ} (x : BitString a) (y : BitString b) (z : BitString c) :
    castBits (Nat.add_assoc a b c) (joinBits (joinBits x y) z) =
      joinBits x (joinBits y z) := by
  funext i
  simp only [castBits]
  by_cases h1 : i.val < a
  · have hi1 : i = Fin.castAdd (b + c) ⟨i.val, h1⟩ := by ext; rfl
    have hi2 : Fin.cast (Nat.add_assoc a b c).symm i =
        Fin.castAdd c (Fin.castAdd b ⟨i.val, h1⟩) := by ext; rfl
    rw [hi2, joinBits_castAdd, joinBits_castAdd]
    conv_rhs => rw [hi1]
    rw [joinBits_castAdd]
  · by_cases h2 : i.val < a + b
    · have hb : i.val - a < b := by omega
      have hi1 : i = Fin.natAdd a (Fin.castAdd c ⟨i.val - a, hb⟩) := by ext; simp; omega
      have hi2 : Fin.cast (Nat.add_assoc a b c).symm i =
          Fin.castAdd c (Fin.natAdd a ⟨i.val - a, hb⟩) := by ext; simp; omega
      rw [hi2, joinBits_castAdd, joinBits_natAdd]
      conv_rhs => rw [hi1]
      rw [joinBits_natAdd, joinBits_castAdd]
    · have hc : i.val - (a + b) < c := by omega
      have hi1 : i = Fin.natAdd a (Fin.natAdd b ⟨i.val - (a + b), hc⟩) := by ext; simp; omega
      have hi2 : Fin.cast (Nat.add_assoc a b c).symm i =
          Fin.natAdd (a + b) ⟨i.val - (a + b), hc⟩ := by ext; simp; omega
      rw [hi2, joinBits_natAdd]
      conv_rhs => rw [hi1]
      rw [joinBits_natAdd, joinBits_natAdd]

theorem castBits_joinBits_zero_left {n : ℕ} (x : BitString 0) (y : BitString n) :
    castBits (Nat.zero_add n) (joinBits x y) = y := by
  funext i
  have hi : Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := by ext; simp
  simp only [castBits, joinBits, hi, Fin.addCases_right]

theorem castBits_joinBits_zero_right {n : ℕ} (x : BitString n) (y : BitString 0) :
    castBits (Nat.add_zero n) (joinBits x y) = x := by
  funext i
  have hi : Fin.cast (Nat.add_zero n).symm i = Fin.castAdd 0 i := by ext; simp
  simp only [castBits, joinBits, hi, Fin.addCases_left]

private theorem splitBits_zero_left_snd {n : ℕ} (x : BitString n) :
    (splitBits 0 n (castBits (Nat.zero_add n).symm x)).2 = x := by
  funext i; exact congrArg x (by ext; simp)

private theorem splitBits_zero_right_fst {n : ℕ} (x : BitString n) :
    (splitBits n 0 (castBits (Nat.add_zero n).symm x)).1 = x := by
  funext i; exact congrArg x (by ext; rfl)

theorem joinBits_inj {a b : ℕ} {x₁ x₂ : BitString a} {y₁ y₂ : BitString b} :
    joinBits x₁ y₁ = joinBits x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have := congrArg (splitBits a b) h
    simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem eq_joinBits_of_split {a b : ℕ} {z : BitString (a + b)}
    {x : BitString a} {y : BitString b} (h : splitBits a b z = (x, y)) :
    z = joinBits x y := by
  rw [← joinBits_splitBits (n := a) (m := b) z, h]

/-- Wire-block swap equivalence `BitString (a + b) ≃ BitString (b + a)`. -/
@[expose] def swapBits (a b : ℕ) : BitString (a + b) ≃ BitString (b + a) :=
  (splitBits a b).trans ((Equiv.prodComm _ _).trans (splitBits b a).symm)

@[simp] theorem swapBits_joinBits {a b : ℕ} (x : BitString a) (y : BitString b) :
    swapBits a b (joinBits x y) = joinBits y x := by
  simp [swapBits]

@[simp] theorem splitBits_swapBits {a b : ℕ} (z : BitString (a + b)) :
    splitBits b a (swapBits a b z) = ((splitBits a b z).2, (splitBits a b z).1) := by
  simp [swapBits]

@[simp] theorem swapBits_symm (a b : ℕ) : (swapBits a b).symm = swapBits b a := by
  ext z i; simp [swapBits]

@[simp] theorem swapBits_swapBits {a b : ℕ} (z : BitString (a + b)) :
    swapBits b a (swapBits a b z) = z := by
  rw [← swapBits_symm]; exact (swapBits a b).symm_apply_apply z

theorem eq_bitString_zero (x y : BitString 0) : x = y := by
  funext i; exact Fin.elim0 i

/-! ### The compact-closed prop `FHilb₂` of complex qubit matrices -/

/-- Tensor product of complex matrices on bitstring registers. -/
def fhilbTensor {a₁ b₁ a₂ b₂ : ℕ}
    (f : Matrix (BitString b₁) (BitString a₁) ℂ)
    (g : Matrix (BitString b₂) (BitString a₂) ℂ) :
    Matrix (BitString (b₁ + b₂)) (BitString (a₁ + a₂)) ℂ :=
  Matrix.of fun y x ↦ f (splitBits b₁ b₂ y).1 (splitBits a₁ a₂ x).1 *
    g (splitBits b₁ b₂ y).2 (splitBits a₁ a₂ x).2

theorem fhilbTensor_apply {a₁ b₁ a₂ b₂ : ℕ}
    (f : Matrix (BitString b₁) (BitString a₁) ℂ)
    (g : Matrix (BitString b₂) (BitString a₂) ℂ)
    (y : BitString (b₁ + b₂)) (x : BitString (a₁ + a₂)) :
    fhilbTensor f g y x =
      f (splitBits b₁ b₂ y).1 (splitBits a₁ a₂ x).1 *
        g (splitBits b₁ b₂ y).2 (splitBits a₁ a₂ x).2 := by
  rfl

theorem fhilbTensor_eq_submatrix_kronecker {a₁ b₁ a₂ b₂ : ℕ}
    (f : Matrix (BitString b₁) (BitString a₁) ℂ)
    (g : Matrix (BitString b₂) (BitString a₂) ℂ) :
    fhilbTensor f g = (f ⊗ₖ g).submatrix (splitBits b₁ b₂) (splitBits a₁ a₂) := by
  rfl

theorem fhilbTensor_conjTranspose {a₁ b₁ a₂ b₂ : ℕ}
    (f : Matrix (BitString b₁) (BitString a₁) ℂ)
    (g : Matrix (BitString b₂) (BitString a₂) ℂ) :
    (fhilbTensor f g)ᴴ = fhilbTensor fᴴ gᴴ := by
  ext x y
  simp [fhilbTensor, conjTranspose_apply]

theorem fhilbTensor_one (a b : ℕ) :
    fhilbTensor (1 : Matrix (BitString a) (BitString a) ℂ)
      (1 : Matrix (BitString b) (BitString b) ℂ) = 1 := by
  ext y x
  simp only [fhilbTensor_apply, Matrix.one_apply]
  have hiff : y = x ↔ (splitBits a b y).1 = (splitBits a b x).1 ∧
      (splitBits a b y).2 = (splitBits a b x).2 := by
    rw [← Prod.ext_iff, (splitBits a b).injective.eq_iff]
  simp only [hiff]
  split_ifs <;> simp_all

theorem fhilbTensor_mul {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (g₁ : Matrix (BitString c₁) (BitString b₁) ℂ)
    (f₁ : Matrix (BitString b₁) (BitString a₁) ℂ)
    (g₂ : Matrix (BitString c₂) (BitString b₂) ℂ)
    (f₂ : Matrix (BitString b₂) (BitString a₂) ℂ) :
    fhilbTensor g₁ g₂ * fhilbTensor f₁ f₂ = fhilbTensor (g₁ * f₁) (g₂ * f₂) := by
  ext y x
  simp only [Matrix.mul_apply, fhilbTensor_apply]
  rw [Fintype.sum_equiv (splitBits b₁ b₂) _
      (fun p ↦ (g₁ (splitBits c₁ c₂ y).1 p.1 * g₂ (splitBits c₁ c₂ y).2 p.2) *
        (f₁ p.1 (splitBits a₁ a₂ x).1 * f₂ p.2 (splitBits a₁ a₂ x).2)) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

/-- Wire-block swap matrix `σ_{a,b}` on qubit registers. -/
def fhilbSwap (a b : ℕ) : Matrix (BitString (b + a)) (BitString (a + b)) ℂ :=
  Matrix.of fun y x ↦ if y = swapBits a b x then 1 else 0

theorem fhilbSwap_apply (a b : ℕ) (y : BitString (b + a)) (x : BitString (a + b)) :
    fhilbSwap a b y x = if y = swapBits a b x then 1 else 0 := by
  rfl

theorem fhilbSwap_conjTranspose (a b : ℕ) : (fhilbSwap a b)ᴴ = fhilbSwap b a := by
  ext x y
  simp only [conjTranspose_apply, fhilbSwap_apply]
  have hiff : y = swapBits a b x ↔ x = swapBits b a y := by
    constructor <;> intro h <;> subst h <;> simp
  simp only [hiff]
  split_ifs <;> simp

theorem fhilbSwap_mul_fhilbSwap (a b : ℕ) : fhilbSwap b a * fhilbSwap a b = 1 := by
  ext y x
  simp only [Matrix.mul_apply, fhilbSwap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (swapBits a b x)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pure cup vector `η_n = ∑_{x ∈ 2^n} |xx⟩ : ℂ → ℂ^{2^{2n}}`. -/
def fhilbCup (n : ℕ) : Matrix (BitString (n + n)) (BitString 0) ℂ :=
  Matrix.of fun y _ ↦ if (splitBits n n y).1 = (splitBits n n y).2 then 1 else 0

/-- Pure cap covector `ε_n = ∑_{x ∈ 2^n} ⟨xx| : ℂ^{2^{2n}} → ℂ`. -/
def fhilbCap (n : ℕ) : Matrix (BitString 0) (BitString (n + n)) ℂ :=
  Matrix.of fun _ x ↦ if (splitBits n n x).1 = (splitBits n n x).2 then 1 else 0

theorem fhilbCup_apply (n : ℕ) (y : BitString (n + n)) (u : BitString 0) :
    fhilbCup n y u = if (splitBits n n y).1 = (splitBits n n y).2 then 1 else 0 := by
  rfl

theorem fhilbCap_apply (n : ℕ) (u : BitString 0) (x : BitString (n + n)) :
    fhilbCap n u x = if (splitBits n n x).1 = (splitBits n n x).2 then 1 else 0 := by
  rfl

theorem fhilbCup_conjTranspose (n : ℕ) : (fhilbCup n)ᴴ = fhilbCap n := by
  ext u y; simp only [conjTranspose_apply, fhilbCup_apply, fhilbCap_apply]; split_ifs <;> simp

theorem cast_matrix_apply {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (M : Matrix (BitString b) (BitString a) ℂ) (y : BitString b') (x : BitString a') :
    (ha ▸ hb ▸ M : Matrix (BitString b') (BitString a') ℂ) y x =
      M (castBits hb.symm y) (castBits ha.symm x) := by
  subst ha; subst hb; rfl

private theorem homCast_matrix_apply {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (M : Matrix (BitString b) (BitString a) ℂ) (y : BitString b') (x : BitString a') :
    (homCast (Hom := fun n m ↦ Matrix (BitString m) (BitString n) ℂ) ha hb M) y x =
      M (castBits hb.symm y) (castBits ha.symm x) := by
  subst ha; subst hb; rfl

private theorem homCast_matrix_conjTranspose {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (M : Matrix (BitString b) (BitString a) ℂ) :
    (homCast (Hom := fun n m ↦ Matrix (BitString m) (BitString n) ℂ) ha hb M)ᴴ =
      homCast (Hom := fun n m ↦ Matrix (BitString m) (BitString n) ℂ) hb ha Mᴴ := by
  subst ha; subst hb; rfl

private theorem fhilbCup_add (n m : ℕ) :
    fhilbCup (n + m) =
      (homCast (Hom := fun n m ↦ Matrix (BitString m) (BitString n) ℂ)
        (show n + (n + m) + m = n + ((n + m) + m) by omega)
        (show n + (m + n) + m = (n + m) + (n + m) by omega)
        (fhilbTensor (fhilbTensor (1 : Matrix (BitString n) (BitString n) ℂ) (fhilbSwap n m))
          (1 : Matrix (BitString m) (BitString m) ℂ))) *
      (homCast (Hom := fun n m ↦ Matrix (BitString m) (BitString n) ℂ)
        (Nat.zero_add 0) (show (n + n) + (m + m) = n + ((n + m) + m) by omega)
        (fhilbTensor (fhilbCup n) (fhilbCup m))) := by
  ext y u
  simp only [Matrix.mul_apply, homCast_matrix_apply, fhilbTensor_apply,
    fhilbSwap_apply, fhilbCup_apply, Matrix.one_apply]
  rcases hy_s : splitBits (n + m) (n + m) y with ⟨y1, y2⟩
  rcases hy1_s : splitBits n m y1 with ⟨a1, b1⟩
  rcases hy2_s : splitBits n m y2 with ⟨a2, b2⟩
  have hy : y = joinBits (joinBits a1 b1) (joinBits a2 b2) := by
    rw [eq_joinBits_of_split hy_s, eq_joinBits_of_split hy1_s, eq_joinBits_of_split hy2_s]
  have hy_mid : castBits (show (n + m) + (n + m) = n + (m + n) + m by omega) y =
      joinBits (joinBits a1 (joinBits b1 a2)) b2 := by
    rw [hy]
    funext i
    simp only [castBits]
    by_cases h1 : i.val < n
    · have hi1 : i = Fin.castAdd m (Fin.castAdd (m + n) ⟨i.val, h1⟩) := by ext; rfl
      have hi2 : Fin.cast (show n + (m + n) + m = (n + m) + (n + m) by omega) i =
          Fin.castAdd (n + m) (Fin.castAdd m ⟨i.val, h1⟩) := by ext; rfl
      rw [hi2, joinBits_castAdd, joinBits_castAdd]
      conv_rhs => rw [hi1]
      rw [joinBits_castAdd, joinBits_castAdd]
    · by_cases h2 : i.val < n + m
      · have hm : i.val - n < m := by omega
        have hi1 : i = Fin.castAdd m (Fin.natAdd n (Fin.castAdd n ⟨i.val - n, hm⟩)) := by
          ext; simp; omega
        have hi2 : Fin.cast (show n + (m + n) + m = (n + m) + (n + m) by omega) i =
            Fin.castAdd (n + m) (Fin.natAdd n ⟨i.val - n, hm⟩) := by
          ext; simp; omega
        rw [hi2, joinBits_castAdd, joinBits_natAdd]
        conv_rhs => rw [hi1]
        rw [joinBits_castAdd, joinBits_natAdd, joinBits_castAdd]
      · by_cases h3 : i.val < n + (m + n)
        · have hn : i.val - (n + m) < n := by omega
          have hi1 : i = Fin.castAdd m (Fin.natAdd n (Fin.natAdd m ⟨i.val - (n + m), hn⟩)) := by
            ext; simp; omega
          have hi2 : Fin.cast (show n + (m + n) + m = (n + m) + (n + m) by omega) i =
              Fin.natAdd (n + m) (Fin.castAdd m ⟨i.val - (n + m), hn⟩) := by
            ext; simp; omega
          rw [hi2, joinBits_natAdd, joinBits_castAdd]
          conv_rhs => rw [hi1]
          rw [joinBits_castAdd, joinBits_natAdd, joinBits_natAdd]
        · have hm : i.val - (n + (m + n)) < m := by omega
          have hi1 : i = Fin.natAdd (n + (m + n)) ⟨i.val - (n + (m + n)), hm⟩ := by
            ext; simp; omega
          have hi2 : Fin.cast (show n + (m + n) + m = (n + m) + (n + m) by omega) i =
              Fin.natAdd (n + m) (Fin.natAdd n ⟨i.val - (n + (m + n)), hm⟩) := by
            ext; simp; omega
          rw [hi2, joinBits_natAdd, joinBits_natAdd]
          conv_rhs => rw [hi1]
          rw [joinBits_natAdd]
  let z0 : BitString (n + ((n + m) + m)) := joinBits a1 (joinBits (joinBits a2 b1) b2)
  rw [Finset.sum_eq_single z0]
  · have hz0_left : castBits (show n + ((n + m) + m) = (n + n) + (m + m) by omega) z0 =
        joinBits (joinBits a1 a2) (joinBits b1 b2) := by
      funext i
      simp only [z0, castBits]
      by_cases h1 : i.val < n
      · have hi1 : i = Fin.castAdd (m + m) (Fin.castAdd n ⟨i.val, h1⟩) := by ext; rfl
        have hi2 : Fin.cast (show (n + n) + (m + m) = n + ((n + m) + m) by omega) i =
            Fin.castAdd ((n + m) + m) ⟨i.val, h1⟩ := by ext; rfl
        rw [hi2, joinBits_castAdd]
        conv_rhs => rw [hi1]
        rw [joinBits_castAdd, joinBits_castAdd]
      · by_cases h2 : i.val < n + n
        · have hn : i.val - n < n := by omega
          have hi1 : i = Fin.castAdd (m + m) (Fin.natAdd n ⟨i.val - n, hn⟩) := by
            ext; simp; omega
          have hi2 : Fin.cast (show (n + n) + (m + m) = n + ((n + m) + m) by omega) i =
              Fin.natAdd n (Fin.castAdd m (Fin.castAdd m ⟨i.val - n, hn⟩)) := by
            ext; simp; omega
          rw [hi2, joinBits_natAdd, joinBits_castAdd, joinBits_castAdd]
          conv_rhs => rw [hi1]
          rw [joinBits_castAdd, joinBits_natAdd]
        · by_cases h3 : i.val < (n + n) + m
          · have hm : i.val - (n + n) < m := by omega
            have hi1 : i = Fin.natAdd (n + n) (Fin.castAdd m ⟨i.val - (n + n), hm⟩) := by
              ext; simp; omega
            have hi2 : Fin.cast (show (n + n) + (m + m) = n + ((n + m) + m) by omega) i =
                Fin.natAdd n (Fin.castAdd m (Fin.natAdd n ⟨i.val - (n + n), hm⟩)) := by
              ext; simp; omega
            rw [hi2, joinBits_natAdd, joinBits_castAdd, joinBits_natAdd]
            conv_rhs => rw [hi1]
            rw [joinBits_natAdd, joinBits_castAdd]
          · have hm : i.val - ((n + n) + m) < m := by omega
            have hi1 : i = Fin.natAdd (n + n) (Fin.natAdd m ⟨i.val - ((n + n) + m), hm⟩) := by
              ext; simp; omega
            have hi2 : Fin.cast (show (n + n) + (m + m) = n + ((n + m) + m) by omega) i =
                Fin.natAdd n (Fin.natAdd (n + m) ⟨i.val - ((n + n) + m), hm⟩) := by
              ext; simp; omega
            rw [hi2, joinBits_natAdd, joinBits_natAdd]
            conv_rhs => rw [hi1]
            rw [joinBits_natAdd, joinBits_natAdd]
    have hz0_mid : castBits (show n + ((n + m) + m) = n + (n + m) + m by omega) z0 =
        joinBits (joinBits a1 (joinBits a2 b1)) b2 := by
      have h := congrArg (castBits (Nat.add_assoc n (n + m) m).symm)
        (castBits_joinBits_assoc a1 (joinBits a2 b1) b2)
      rw [castBits_trans, castBits_rfl] at h
      exact h.symm
    have hy1_eq : y1 = joinBits a1 b1 := eq_joinBits_of_split hy1_s
    have hy2_eq : y2 = joinBits a2 b2 := eq_joinBits_of_split hy2_s
    rw [hz0_left, hz0_mid, hy_mid, hy1_eq, hy2_eq]
    simp only [splitBits_joinBits, swapBits_joinBits, ↓reduceIte, one_mul, mul_one, joinBits_inj]
    by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
  · intro z _ hz
    rcases hz_s : splitBits n ((n + m) + m) z with ⟨z1, zrest⟩
    rcases hzrest_s : splitBits (n + m) m zrest with ⟨z23, z4⟩
    rcases hz23_s : splitBits n m z23 with ⟨z2, z3⟩
    have hzeq : z = joinBits z1 (joinBits (joinBits z2 z3) z4) := by
      rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hzrest_s, eq_joinBits_of_split hz23_s]
    have hz_mid : castBits (show n + ((n + m) + m) = n + (n + m) + m by omega) z =
        joinBits (joinBits z1 (joinBits z2 z3)) z4 := by
      rw [hzeq]
      have h := congrArg (castBits (Nat.add_assoc n (n + m) m).symm)
        (castBits_joinBits_assoc z1 (joinBits z2 z3) z4)
      rw [castBits_trans, castBits_rfl] at h
      exact h.symm
    rw [hy_mid, hz_mid]
    simp only [splitBits_joinBits, swapBits_joinBits]
    by_cases h1 : a1 = z1
    · by_cases h2 : joinBits b1 a2 = joinBits z3 z2
      · have h2' : b1 = z3 ∧ a2 = z2 := joinBits_inj.mp h2
        by_cases h3 : b2 = z4
        · exact absurd (by rw [hzeq, ← h1, ← h2'.1, ← h2'.2, ← h3]) hz
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The symmetric compact-closed monochromatic prop `FHilb₂` of complex qubit matrices. -/
@[expose] def fhilbProp : CompactMonoProp.{0} where
  Hom n m := Matrix (BitString m) (BitString n) ℂ
  id n := 1
  comp f g := g * f
  tensor f g := fhilbTensor f g
  swap a b := fhilbSwap a b
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  comp_assoc f g h := (Matrix.mul_assoc h g f).symm
  tensor_id a b := fhilbTensor_one a b
  tensor_comp f₁ g₁ f₂ g₂ := fhilbTensor_mul g₁ f₁ g₂ f₂
  tensor_assoc {a₁ b₁ a₂ b₂ a₃ b₃} f₁ f₂ f₃ := by
    ext y x
    rw [homCast_matrix_apply]
    simp only [fhilbTensor_apply]
    rcases hy_s : splitBits b₁ (b₂ + b₃) y with ⟨y₁, y₂₃⟩
    rcases hy₂₃_s : splitBits b₂ b₃ y₂₃ with ⟨y₂, y₃⟩
    rcases hx_s : splitBits a₁ (a₂ + a₃) x with ⟨x₁, x₂₃⟩
    rcases hx₂₃_s : splitBits a₂ a₃ x₂₃ with ⟨x₂, x₃⟩
    have hy : y = joinBits y₁ (joinBits y₂ y₃) := by
      rw [eq_joinBits_of_split hy_s, eq_joinBits_of_split hy₂₃_s]
    have hx : x = joinBits x₁ (joinBits x₂ x₃) := by
      rw [eq_joinBits_of_split hx_s, eq_joinBits_of_split hx₂₃_s]
    have hyc : castBits (Nat.add_assoc b₁ b₂ b₃).symm y = joinBits (joinBits y₁ y₂) y₃ := by
      have h := castBits_joinBits_assoc y₁ y₂ y₃
      have h' := congrArg (castBits (Nat.add_assoc b₁ b₂ b₃).symm) h
      rw [castBits_trans, castBits_rfl] at h'
      rw [hy, ← h']
    have hxc : castBits (Nat.add_assoc a₁ a₂ a₃).symm x = joinBits (joinBits x₁ x₂) x₃ := by
      have h := castBits_joinBits_assoc x₁ x₂ x₃
      have h' := congrArg (castBits (Nat.add_assoc a₁ a₂ a₃).symm) h
      rw [castBits_trans, castBits_rfl] at h'
      rw [hx, ← h']
    rw [hyc, hxc, eq_joinBits_of_split hy₂₃_s, eq_joinBits_of_split hx₂₃_s]
    simp [mul_assoc]
  zero_tensor {a b} f := by
    ext y x
    rw [homCast_matrix_apply]
    simp only [fhilbTensor_apply, Matrix.one_apply]
    have h0y : (splitBits 0 b (castBits (Nat.zero_add b).symm y)).1 =
        (splitBits 0 a (castBits (Nat.zero_add a).symm x)).1 := eq_bitString_zero _ _
    rw [h0y, splitBits_zero_left_snd, splitBits_zero_left_snd]
    simp
  tensor_zero {a b} f := by
    ext y x
    rw [homCast_matrix_apply]
    simp only [fhilbTensor_apply, Matrix.one_apply]
    have h0y : (splitBits b 0 (castBits (Nat.add_zero b).symm y)).2 =
        (splitBits a 0 (castBits (Nat.add_zero a).symm x)).2 := eq_bitString_zero _ _
    rw [h0y, splitBits_zero_right_fst, splitBits_zero_right_fst]
    simp
  swap_swap a b := fhilbSwap_mul_fhilbSwap a b
  swap_natural {a₁ b₁ a₂ b₂} f g := by
    ext y x
    simp only [Matrix.mul_apply, fhilbSwap_apply, fhilbTensor_apply]
    rw [Finset.sum_eq_single (swapBits b₂ b₁ y), Finset.sum_eq_single (swapBits a₁ a₂ x)]
    · simp [swapBits, mul_comm]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      have : y ≠ swapBits b₁ b₂ z := by
        intro hy; exact hz (by rw [hy, swapBits_swapBits])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  swap_zero_left a := by
    ext y x
    rw [homCast_matrix_apply]
    simp only [fhilbSwap_apply, Matrix.one_apply]
    have hiff : castBits (Nat.add_zero a).symm y = swapBits 0 a (castBits (Nat.zero_add a).symm x) ↔
        y = x := by
      constructor <;> intro h
      · funext i
        have h1 := congrFun h (Fin.castAdd 0 i)
        simp only [castBits, swapBits, Equiv.trans_apply, Equiv.prodComm_apply,
          splitBits_symm_apply, joinBits, Fin.addCases_left] at h1
        exact (congrArg y (by ext; rfl)).symm.trans (h1.trans (congrArg x (by ext; simp)))
      · subst h
        funext i
        have hi : i.val < a := by omega
        have hi' : i = Fin.castAdd 0 ⟨i.val, hi⟩ := by ext; rfl
        rw [hi']
        simp only [castBits, swapBits, Equiv.trans_apply, Equiv.prodComm_apply,
          splitBits_symm_apply]
        dsimp only [joinBits]
        rw [Fin.addCases_left]
        exact congrArg y (by ext; simp)
    simp only [hiff]
  swap_add_left a b c := by
    ext y x
    simp only [Matrix.mul_apply, homCast_matrix_apply, fhilbTensor_apply, fhilbSwap_apply,
      Matrix.one_apply]
    rcases hy_s : splitBits c (a + b) y with ⟨y_c, y_ab⟩
    rcases hyab_s : splitBits a b y_ab with ⟨y_a, y_b⟩
    rcases hx_s : splitBits a (b + c) x with ⟨x_a, x_bc⟩
    rcases hxbc_s : splitBits b c x_bc with ⟨x_b, x_c⟩
    have hy : y = joinBits y_c (joinBits y_a y_b) := by
      rw [eq_joinBits_of_split hy_s, eq_joinBits_of_split hyab_s]
    have hx : x = joinBits x_a (joinBits x_b x_c) := by
      rw [eq_joinBits_of_split hx_s, eq_joinBits_of_split hxbc_s]
    have hxbc_eq : x_bc = joinBits x_b x_c := eq_joinBits_of_split hxbc_s
    have hsum : ∑ z : BitString (a + (c + b)),
        (if (splitBits (c + a) b (castBits (Nat.add_assoc c a b).symm y)).1 =
            swapBits a c (splitBits (a + c) b (castBits (Nat.add_assoc a c b).symm z)).1
          then (1 : ℂ) else 0) *
        (if (splitBits (c + a) b (castBits (Nat.add_assoc c a b).symm y)).2 =
            (splitBits (a + c) b (castBits (Nat.add_assoc a c b).symm z)).2 then 1 else 0) *
        ((if (splitBits a (c + b) z).1 = x_a then 1 else 0) *
          if (splitBits a (c + b) z).2 = swapBits b c x_bc then 1 else 0) =
        if y_c = x_c ∧ y_a = x_a ∧ y_b = x_b then 1 else 0 := by
      rw [Finset.sum_eq_single (joinBits x_a (joinBits x_c x_b))]
      · have hyc : castBits (Nat.add_assoc c a b).symm y = joinBits (joinBits y_c y_a) y_b := by
          have h := congrArg (castBits (Nat.add_assoc c a b).symm)
            (castBits_joinBits_assoc y_c y_a y_b)
          rw [castBits_trans, castBits_rfl] at h
          rw [hy, ← h]
        have hzc : castBits (Nat.add_assoc a c b).symm (joinBits x_a (joinBits x_c x_b)) =
            joinBits (joinBits x_a x_c) x_b := by
          have h := congrArg (castBits (Nat.add_assoc a c b).symm)
            (castBits_joinBits_assoc x_a x_c x_b)
          rw [castBits_trans, castBits_rfl] at h
          exact h.symm
        rw [hyc, hzc, hxbc_eq]
        simp only [splitBits_joinBits, swapBits_joinBits, joinBits_inj, ↓reduceIte, mul_one]
        by_cases h1 : y_c = x_c <;> by_cases h2 : y_a = x_a <;>
          by_cases h3 : y_b = x_b <;> simp [h1, h2, h3]
      · intro z _ hz
        have hne : ¬((splitBits a (c + b) z).1 = x_a ∧
            (splitBits a (c + b) z).2 = swapBits b c x_bc) := by
          intro ⟨h1, h2⟩
          apply hz
          rw [← joinBits_splitBits (n := a) (m := c + b) z, h1, h2, hxbc_eq, swapBits_joinBits]
        by_cases h1 : (splitBits a (c + b) z).1 = x_a
        · have h2 : (splitBits a (c + b) z).2 ≠ swapBits b c x_bc :=
            fun h2 ↦ hne ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : (if y =
          swapBits (a + b) c (castBits (Nat.add_assoc a b c).symm x) then (1 : ℂ) else 0) =
        if y_c = x_c ∧ y_a = x_a ∧ y_b = x_b then 1 else 0 := by
      have hxc : castBits (Nat.add_assoc a b c).symm x = joinBits (joinBits x_a x_b) x_c := by
        have h := congrArg (castBits (Nat.add_assoc a b c).symm)
          (castBits_joinBits_assoc x_a x_b x_c)
        rw [castBits_trans, castBits_rfl] at h
        rw [hx, ← h]
      rw [hy, hxc, swapBits_joinBits]
      simp only [joinBits_inj]
    exact hsum.trans hrhs.symm
  cup n := fhilbCup n
  cap n := fhilbCap n
  cup_zero := by
    ext y x
    have h1 : y = x := eq_bitString_zero y x
    have h2 : (splitBits 0 0 x).1 = (splitBits 0 0 x).2 := eq_bitString_zero _ _
    simp [fhilbCup_apply, Matrix.one_apply, h1, h2]
  cap_zero := by
    ext y x
    simp [fhilbCap_apply, Matrix.one_apply, eq_bitString_zero y x,
      eq_bitString_zero (splitBits 0 0 x).1 (splitBits 0 0 x).2]
  cup_swap n := by
    ext y u
    simp only [Matrix.mul_apply, fhilbSwap_apply, fhilbCup_apply]
    rw [Finset.sum_eq_single (swapBits n n y)]
    · rw [swapBits_swapBits]
      simp only [↓reduceIte, one_mul, splitBits_swapBits]
      by_cases h : (splitBits n n y).1 = (splitBits n n y).2 <;> simp [h, eq_comm]
    · intro z _ hz
      have : y ≠ swapBits n n z := fun hy ↦ hz (by rw [hy, swapBits_swapBits])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  swap_cap n := by
    ext u x
    simp only [Matrix.mul_apply, fhilbSwap_apply, fhilbCap_apply]
    rw [Finset.sum_eq_single (swapBits n n x)]
    · simp only [↓reduceIte, mul_one, splitBits_swapBits]
      by_cases h : (splitBits n n x).1 = (splitBits n n x).2 <;> simp [h, eq_comm]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  snake_left n := by
    ext y x
    simp only [Matrix.mul_apply, homCast_matrix_apply, fhilbTensor_apply,
      fhilbCup_apply, fhilbCap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (joinBits (joinBits x x) y)]
    · have hc : castBits (Nat.add_assoc n n n) (joinBits (joinBits x x) y) =
          joinBits x (joinBits x y) := castBits_joinBits_assoc x x y
      rw [hc, splitBits_zero_left_snd, splitBits_zero_right_fst]
      simp only [splitBits_joinBits, ↓reduceIte, one_mul]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro z _ hz
      rcases hz_s : splitBits (n + n) n z with ⟨z12, z3⟩
      rcases hz12_s : splitBits n n z12 with ⟨z1, z2⟩
      have hz_eq : z = joinBits (joinBits z1 z2) z3 := by
        rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hz12_s]
      rw [hz_eq, castBits_joinBits_assoc, splitBits_zero_left_snd, splitBits_zero_right_fst]
      simp only [splitBits_joinBits]
      by_cases h1 : z1 = z2
      · by_cases h2 : y = z3
        · by_cases h3 : z1 = x
          · exact absurd (by rw [hz_eq, ← h1, h3, ← h2]) hz
          · simp [h3]
        · simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  snake_right n := by
    ext y x
    simp only [Matrix.mul_apply, homCast_matrix_apply, fhilbTensor_apply,
      fhilbCup_apply, fhilbCap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (joinBits y (joinBits x x))]
    · have hc : castBits (Nat.add_assoc n n n).symm (joinBits y (joinBits x x)) =
          joinBits (joinBits y x) x := by
        have h := congrArg (castBits (Nat.add_assoc n n n).symm) (castBits_joinBits_assoc y x x)
        rw [castBits_trans, castBits_rfl] at h
        exact h.symm
      rw [hc, splitBits_zero_right_fst, splitBits_zero_left_snd]
      simp only [splitBits_joinBits, ↓reduceIte, mul_one]
      by_cases h : y = x <;> simp [h]
    · intro z _ hz
      rcases hz_s : splitBits n (n + n) z with ⟨z1, z23⟩
      rcases hz23_s : splitBits n n z23 with ⟨z2, z3⟩
      have hz_eq : z = joinBits z1 (joinBits z2 z3) := by
        rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hz23_s]
      have hc : castBits (Nat.add_assoc n n n).symm (joinBits z1 (joinBits z2 z3)) =
          joinBits (joinBits z1 z2) z3 := by
        have h := congrArg (castBits (Nat.add_assoc n n n).symm) (castBits_joinBits_assoc z1 z2 z3)
        rw [castBits_trans, castBits_rfl] at h
        exact h.symm
      rw [hz_eq, hc, splitBits_zero_right_fst, splitBits_zero_left_snd]
      simp only [splitBits_joinBits]
      by_cases h1 : y = z1
      · by_cases h2 : z2 = z3
        · by_cases h3 : z3 = x
          · exact absurd (by rw [hz_eq, h1, h2, h3]) hz
          · simp [h3]
        · simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  cup_add n m := by exact fhilbCup_add n m
  cap_add n m := by
    have h := congrArg Matrix.conjTranspose (fhilbCup_add n m)
    rw [fhilbCup_conjTranspose, Matrix.conjTranspose_mul, homCast_matrix_conjTranspose,
      homCast_matrix_conjTranspose, fhilbTensor_conjTranspose, fhilbTensor_conjTranspose,
      fhilbTensor_conjTranspose, fhilbCup_conjTranspose, fhilbCup_conjTranspose,
      fhilbSwap_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_one] at h
    ext u x
    have hx := congrFun (congrFun h u) x
    simp only [Matrix.mul_apply, homCast_matrix_apply, fhilbTensor_apply, fhilbCap_apply,
      fhilbSwap_apply, Matrix.one_apply] at hx ⊢
    refine hx.trans ?_
    let e : BitString (n + ((n + m) + m)) ≃ BitString ((n + n) + (m + m)) :=
      { toFun := castBits (show n + ((n + m) + m) = (n + n) + (m + m) by omega)
        invFun := castBits (show (n + n) + (m + m) = n + ((n + m) + m) by omega)
        left_inv := fun z ↦ by rw [castBits_trans, castBits_rfl]
        right_inv := fun w ↦ by rw [castBits_trans, castBits_rfl] }
    refine Fintype.sum_equiv e _ _ fun z ↦ ?_
    simp only [e, Equiv.coe_fn_mk, castBits_trans]

/-! ### The compact-closed prop `CPM₂` of completely positive superoperators (`main.tex:254-262`) -/

/-- Block-wise application `(id_k ⊗ Φ)(ρ)` of a linear map `Φ` on `k × k` block matrices. -/
def idTensorMap (k : ℕ) {n m : ℕ}
    (Φ : Matrix (BitString n) (BitString n) ℂ →ₗ[ℂ] Matrix (BitString m) (BitString m) ℂ)
    (ρ : Matrix (Fin k × BitString n) (Fin k × BitString n) ℂ) :
    Matrix (Fin k × BitString m) (Fin k × BitString m) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.of fun x x' ↦ ρ (p.1, x) (q.1, x')) p.2 q.2

theorem idTensorMap_apply (k : ℕ) {n m : ℕ}
    (Φ : Matrix (BitString n) (BitString n) ℂ →ₗ[ℂ] Matrix (BitString m) (BitString m) ℂ)
    (ρ : Matrix (Fin k × BitString n) (Fin k × BitString n) ℂ)
    (i j : Fin k) (y y' : BitString m) :
    idTensorMap k Φ ρ (i, y) (j, y') =
      Φ (Matrix.of fun x x' ↦ ρ (i, x) (j, x')) y y' := by
  rfl

/-- Complete positivity of a linear map on qubit matrices: `(id_k ⊗ Φ)` preserves positive
semidefiniteness for every ancilla dimension `k : ℕ`. -/
def IsCompletelyPositive {n m : ℕ}
    (Φ : Matrix (BitString n) (BitString n) ℂ →ₗ[ℂ] Matrix (BitString m) (BitString m) ℂ) :
    Prop :=
  ∀ (k : ℕ) (ρ : Matrix (Fin k × BitString n) (Fin k × BitString n) ℂ),
    ρ.PosSemidef → (idTensorMap k Φ ρ).PosSemidef

/-- A morphism `n → m` in `CPM₂`: a completely positive `ℂ`-linear map from `2^n × 2^n`
matrices to `2^m × 2^m` matrices (`main.tex:254-262`). -/
@[ext]
structure CPMMap (n m : ℕ) where
  /-- Underlying `ℂ`-linear superoperator. -/
  toLinearMap : Matrix (BitString n) (BitString n) ℂ →ₗ[ℂ] Matrix (BitString m) (BitString m) ℂ
  /-- Complete positivity witness. -/
  completelyPositive : IsCompletelyPositive toLinearMap

/-- Apply a `CPMMap` to a matrix. -/
def CPMMap.apply {n m : ℕ} (Φ : CPMMap n m) (ρ : Matrix (BitString n) (BitString n) ℂ) :
    Matrix (BitString m) (BitString m) ℂ :=
  Φ.toLinearMap ρ

theorem CPMMap.ext_apply {n m : ℕ} {Φ Ψ : CPMMap n m}
    (h : ∀ ρ, Φ.apply ρ = Ψ.apply ρ) : Φ = Ψ :=
  CPMMap.ext (LinearMap.ext h)

theorem idTensorMap_densityConj (k : ℕ) {n m : ℕ} (V : Matrix (BitString m) (BitString n) ℂ)
    (ρ : Matrix (Fin k × BitString n) (Fin k × BitString n) ℂ) :
    idTensorMap k (densityConj V) ρ =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V) * ρ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V)ᴴ := by
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp only [idTensorMap_apply, densityConj_apply, Matrix.mul_apply, Matrix.of_apply,
    conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pure superoperator `ρ ↦ V ρ Vᴴ` (`Cslib.Quantum.densityConj V`) as a morphism in `CPM₂`
(`main.tex:257`). -/
noncomputable def CPMMap.ofMatrix {n m : ℕ} (V : Matrix (BitString m) (BitString n) ℂ) :
    CPMMap n m where
  toLinearMap := densityConj V
  completelyPositive k ρ hρ := by
    rw [idTensorMap_densityConj]
    exact hρ.mul_mul_conjTranspose_same _

theorem CPMMap.ofMatrix_apply {n m : ℕ} (V : Matrix (BitString m) (BitString n) ℂ)
    (ρ : Matrix (BitString n) (BitString n) ℂ) :
    (CPMMap.ofMatrix V).apply ρ = V * ρ * Vᴴ :=
  densityConj_apply V ρ

/-- General Kraus superoperator `ρ ↦ ∑ r, K r * ρ * (K r)ᴴ` as a morphism in `CPM₂`. -/
noncomputable def CPMMap.ofKraus {n m : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Matrix (BitString m) (BitString n) ℂ) : CPMMap n m where
  toLinearMap := ∑ r : ι, densityConj (K r)
  completelyPositive k ρ hρ := by
    have hsum : idTensorMap k (∑ r : ι, densityConj (K r)) ρ =
        ∑ r : ι, idTensorMap k (densityConj (K r)) ρ := by
      ext ⟨i, y⟩ ⟨j, y'⟩
      simp [idTensorMap_apply, LinearMap.sum_apply, Matrix.sum_apply]
    rw [hsum]
    exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
      (CPMMap.ofMatrix (K r)).completelyPositive k ρ hρ

theorem CPMMap.ofKraus_apply {n m : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Matrix (BitString m) (BitString n) ℂ)
    (ρ : Matrix (BitString n) (BitString n) ℂ) :
    (CPMMap.ofKraus K).apply ρ = ∑ r : ι, K r * ρ * (K r)ᴴ := by
  simp [CPMMap.apply, CPMMap.ofKraus, LinearMap.sum_apply, densityConj_apply]

/-- Sequential composition `Φ ≫ Ψ` in `CPM₂` (diagrammatic order: apply `Φ`, then `Ψ`). -/
def CPMMap.comp {a b c : ℕ} (Φ : CPMMap a b) (Ψ : CPMMap b c) : CPMMap a c where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  completelyPositive k ρ hρ := by
    have hcomp : idTensorMap k (Ψ.toLinearMap.comp Φ.toLinearMap) ρ =
        idTensorMap k Ψ.toLinearMap (idTensorMap k Φ.toLinearMap ρ) := rfl
    rw [hcomp]
    exact Ψ.completelyPositive k _ (Φ.completelyPositive k ρ hρ)

theorem CPMMap.comp_apply {a b c : ℕ} (Φ : CPMMap a b) (Ψ : CPMMap b c)
    (ρ : Matrix (BitString a) (BitString a) ℂ) :
    (Φ.comp Ψ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  rfl

theorem CPMMap.ofMatrix_comp {a b c : ℕ}
    (V : Matrix (BitString b) (BitString a) ℂ) (W : Matrix (BitString c) (BitString b) ℂ) :
    (CPMMap.ofMatrix V).comp (CPMMap.ofMatrix W) = CPMMap.ofMatrix (W * V) := by
  apply CPMMap.ext_apply
  intro ρ
  exact (densityConj_mul W V ρ).symm

/-- Linear map `Φ ⊗ id_c` acting on the first `a` qubits and leaving `c` qubits unchanged. -/
private def whiskerRightLinear {a b : ℕ}
    (Φ : Matrix (BitString a) (BitString a) ℂ →ₗ[ℂ] Matrix (BitString b) (BitString b) ℂ)
    (c : ℕ) :
    Matrix (BitString (a + c)) (BitString (a + c)) ℂ →ₗ[ℂ]
      Matrix (BitString (b + c)) (BitString (b + c)) ℂ where
  toFun ρ := Matrix.of fun y y' ↦
    Φ (Matrix.of fun x x' ↦ ρ (joinBits x (splitBits b c y).2) (joinBits x' (splitBits b c y').2))
      (splitBits b c y).1 (splitBits b c y').1
  map_add' ρ σ := by
    ext y y'
    have hblock : (Matrix.of fun x x' ↦
        (ρ + σ) (joinBits x (splitBits b c y).2) (joinBits x' (splitBits b c y').2)) =
        (Matrix.of fun x x' ↦
          ρ (joinBits x (splitBits b c y).2) (joinBits x' (splitBits b c y').2)) +
        (Matrix.of fun x x' ↦
          σ (joinBits x (splitBits b c y).2) (joinBits x' (splitBits b c y').2)) := by
      ext x x'; rfl
    change Φ _ _ _ = Φ _ _ _ + Φ _ _ _
    rw [hblock, map_add]
    rfl
  map_smul' r ρ := by
    ext y y'
    have hblock : (Matrix.of fun x x' ↦
        (r • ρ) (joinBits x (splitBits b c y).2) (joinBits x' (splitBits b c y').2)) =
        r • (Matrix.of fun x x' ↦
          ρ (joinBits x (splitBits b c y).2) (joinBits x' (splitBits b c y').2)) := by
      ext x x'; rfl
    change Φ _ _ _ = r • Φ _ _ _
    rw [hblock, map_smul]
    rfl

/-- Linear map `id_c ⊗ Ψ` leaving the first `c` qubits unchanged and acting on the last `a`
qubits. -/
private def whiskerLeftLinear (c : ℕ) {a b : ℕ}
    (Ψ : Matrix (BitString a) (BitString a) ℂ →ₗ[ℂ] Matrix (BitString b) (BitString b) ℂ) :
    Matrix (BitString (c + a)) (BitString (c + a)) ℂ →ₗ[ℂ]
      Matrix (BitString (c + b)) (BitString (c + b)) ℂ where
  toFun ρ := Matrix.of fun y y' ↦
    Ψ (Matrix.of fun x x' ↦ ρ (joinBits (splitBits c b y).1 x) (joinBits (splitBits c b y').1 x'))
      (splitBits c b y).2 (splitBits c b y').2
  map_add' ρ σ := by
    ext y y'
    have hblock : (Matrix.of fun x x' ↦
        (ρ + σ) (joinBits (splitBits c b y).1 x) (joinBits (splitBits c b y').1 x')) =
        (Matrix.of fun x x' ↦
          ρ (joinBits (splitBits c b y).1 x) (joinBits (splitBits c b y').1 x')) +
        (Matrix.of fun x x' ↦
          σ (joinBits (splitBits c b y).1 x) (joinBits (splitBits c b y').1 x')) := by
      ext x x'; rfl
    change Ψ _ _ _ = Ψ _ _ _ + Ψ _ _ _
    rw [hblock, map_add]
    rfl
  map_smul' r ρ := by
    ext y y'
    have hblock : (Matrix.of fun x x' ↦
        (r • ρ) (joinBits (splitBits c b y).1 x) (joinBits (splitBits c b y').1 x')) =
        r • (Matrix.of fun x x' ↦
          ρ (joinBits (splitBits c b y).1 x) (joinBits (splitBits c b y').1 x')) := by
      ext x x'; rfl
    change Ψ _ _ _ = r • Ψ _ _ _
    rw [hblock, map_smul]
    rfl

private theorem isCompletelyPositive_whiskerRight {a b : ℕ}
    {Φ : Matrix (BitString a) (BitString a) ℂ →ₗ[ℂ] Matrix (BitString b) (BitString b) ℂ}
    (hΦ : IsCompletelyPositive Φ) (c : ℕ) :
    IsCompletelyPositive (whiskerRightLinear Φ c) := by
  intro k ρ hρ
  let e : Fin k × BitString c ≃ Fin (Fintype.card (Fin k × BitString c)) :=
    Fintype.equivFin (Fin k × BitString c)
  let σ : Matrix (Fin (Fintype.card (Fin k × BitString c)) × BitString a)
      (Fin (Fintype.card (Fin k × BitString c)) × BitString a) ℂ :=
    ρ.submatrix
      (fun p ↦ ((e.symm p.1).1, joinBits p.2 (e.symm p.1).2))
      (fun p ↦ ((e.symm p.1).1, joinBits p.2 (e.symm p.1).2))
  have hσ : σ.PosSemidef := hρ.submatrix _
  have hpos := hΦ (Fintype.card (Fin k × BitString c)) σ hσ
  have heq : idTensorMap k (whiskerRightLinear Φ c) ρ =
      (idTensorMap (Fintype.card (Fin k × BitString c)) Φ σ).submatrix
        (fun p ↦ (e (p.1, (splitBits b c p.2).2), (splitBits b c p.2).1))
        (fun p ↦ (e (p.1, (splitBits b c p.2).2), (splitBits b c p.2).1)) := by
    ext ⟨i, y⟩ ⟨j, y'⟩
    simp only [idTensorMap_apply, whiskerRightLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Matrix.submatrix_apply, σ, Equiv.symm_apply_apply]
  rw [heq]
  exact hpos.submatrix _

private theorem isCompletelyPositive_whiskerLeft (c : ℕ) {a b : ℕ}
    {Ψ : Matrix (BitString a) (BitString a) ℂ →ₗ[ℂ] Matrix (BitString b) (BitString b) ℂ}
    (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (whiskerLeftLinear c Ψ) := by
  intro k ρ hρ
  let e : Fin k × BitString c ≃ Fin (Fintype.card (Fin k × BitString c)) :=
    Fintype.equivFin (Fin k × BitString c)
  let σ : Matrix (Fin (Fintype.card (Fin k × BitString c)) × BitString a)
      (Fin (Fintype.card (Fin k × BitString c)) × BitString a) ℂ :=
    ρ.submatrix
      (fun p ↦ ((e.symm p.1).1, joinBits (e.symm p.1).2 p.2))
      (fun p ↦ ((e.symm p.1).1, joinBits (e.symm p.1).2 p.2))
  have hσ : σ.PosSemidef := hρ.submatrix _
  have hpos := hΨ (Fintype.card (Fin k × BitString c)) σ hσ
  have heq : idTensorMap k (whiskerLeftLinear c Ψ) ρ =
      (idTensorMap (Fintype.card (Fin k × BitString c)) Ψ σ).submatrix
        (fun p ↦ (e (p.1, (splitBits c b p.2).1), (splitBits c b p.2).2))
        (fun p ↦ (e (p.1, (splitBits c b p.2).1), (splitBits c b p.2).2)) := by
    ext ⟨i, y⟩ ⟨j, y'⟩
    simp only [idTensorMap_apply, whiskerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Matrix.submatrix_apply, σ, Equiv.symm_apply_apply]
  rw [heq]
  exact hpos.submatrix _

/-- Monoidal tensor product `Φ ⊗ Ψ` of completely positive superoperators in `CPM₂`. -/
def CPMMap.tensor {a₁ b₁ a₂ b₂ : ℕ} (Φ : CPMMap a₁ b₁) (Ψ : CPMMap a₂ b₂) :
    CPMMap (a₁ + a₂) (b₁ + b₂) where
  toLinearMap := (whiskerLeftLinear b₁ Ψ.toLinearMap).comp (whiskerRightLinear Φ.toLinearMap a₂)
  completelyPositive k ρ hρ := by
    have hcomp : idTensorMap k
        ((whiskerLeftLinear b₁ Ψ.toLinearMap).comp (whiskerRightLinear Φ.toLinearMap a₂)) ρ =
        idTensorMap k (whiskerLeftLinear b₁ Ψ.toLinearMap)
          (idTensorMap k (whiskerRightLinear Φ.toLinearMap a₂) ρ) := rfl
    rw [hcomp]
    exact isCompletelyPositive_whiskerLeft b₁ Ψ.completelyPositive k _
      (isCompletelyPositive_whiskerRight Φ.completelyPositive a₂ k ρ hρ)

private theorem whiskerRightLinear_fhilbTensor {a b c : ℕ}
    (Φ : Matrix (BitString a) (BitString a) ℂ →ₗ[ℂ] Matrix (BitString b) (BitString b) ℂ)
    (A : Matrix (BitString a) (BitString a) ℂ) (B : Matrix (BitString c) (BitString c) ℂ) :
    whiskerRightLinear Φ c (fhilbTensor A B) = fhilbTensor (Φ A) B := by
  ext y y'
  simp only [whiskerRightLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    fhilbTensor_apply, splitBits_joinBits]
  have hmat : (Matrix.of fun x x' ↦ A x x' * B (splitBits b c y).2 (splitBits b c y').2) =
      B (splitBits b c y).2 (splitBits b c y').2 • A := by
    ext x x'; simp [mul_comm]
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem whiskerLeftLinear_fhilbTensor (c : ℕ) {a b : ℕ}
    (Ψ : Matrix (BitString a) (BitString a) ℂ →ₗ[ℂ] Matrix (BitString b) (BitString b) ℂ)
    (A : Matrix (BitString c) (BitString c) ℂ) (B : Matrix (BitString a) (BitString a) ℂ) :
    whiskerLeftLinear c Ψ (fhilbTensor A B) = fhilbTensor A (Ψ B) := by
  ext y y'
  simp only [whiskerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    fhilbTensor_apply, splitBits_joinBits]
  have hmat : (Matrix.of fun x x' ↦ A (splitBits c b y).1 (splitBits c b y').1 * B x x') =
      A (splitBits c b y).1 (splitBits c b y').1 • B := by
    ext x x'; rfl
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul]

theorem CPMMap.tensor_apply_fhilbTensor {a₁ b₁ a₂ b₂ : ℕ}
    (Φ : CPMMap a₁ b₁) (Ψ : CPMMap a₂ b₂)
    (A : Matrix (BitString a₁) (BitString a₁) ℂ)
    (B : Matrix (BitString a₂) (BitString a₂) ℂ) :
    (Φ.tensor Ψ).apply (fhilbTensor A B) = fhilbTensor (Φ.apply A) (Ψ.apply B) := by
  change whiskerLeftLinear b₁ Ψ.toLinearMap
      (whiskerRightLinear Φ.toLinearMap a₂ (fhilbTensor A B)) =
    fhilbTensor (Φ.toLinearMap A) (Ψ.toLinearMap B)
  rw [whiskerRightLinear_fhilbTensor, whiskerLeftLinear_fhilbTensor]

private theorem matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M = ∑ x : ι, ∑ x' : ι, M x x' • Matrix.single x x' (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro x' _ hx'; simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun x' _ ↦ by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem single_joinBits_eq_fhilbTensor {a b : ℕ}
    (x₁ x₁' : BitString a) (x₂ x₂' : BitString b) :
    Matrix.single (joinBits x₁ x₂) (joinBits x₁' x₂') (1 : ℂ) =
      fhilbTensor (Matrix.single x₁ x₁' (1 : ℂ)) (Matrix.single x₂ x₂' (1 : ℂ)) := by
  ext y y'
  simp only [fhilbTensor_apply, Matrix.single_apply]
  have h1 : joinBits x₁ x₂ = y ↔ x₁ = (splitBits a b y).1 ∧ x₂ = (splitBits a b y).2 := by
    conv_lhs => rw [← joinBits_splitBits y]
    exact joinBits_inj
  have h2 : joinBits x₁' x₂' = y' ↔ x₁' = (splitBits a b y').1 ∧ x₂' = (splitBits a b y').2 := by
    conv_lhs => rw [← joinBits_splitBits y']
    exact joinBits_inj
  simp only [h1, h2]
  split_ifs <;> simp_all

/-- Extensionality for `CPMMap`s on a bipartite register: agreement on product matrices suffices. -/
theorem CPMMap.ext_fhilbTensor {a₁ a₂ b : ℕ} {Φ Ψ : CPMMap (a₁ + a₂) b}
    (h : ∀ (A : Matrix (BitString a₁) (BitString a₁) ℂ)
      (B : Matrix (BitString a₂) (BitString a₂) ℂ),
      Φ.apply (fhilbTensor A B) = Ψ.apply (fhilbTensor A B)) : Φ = Ψ := by
  apply CPMMap.ext_apply
  intro ρ
  conv_lhs => rw [matrix_eq_sum_single ρ]
  conv_rhs => rw [matrix_eq_sum_single ρ]
  simp only [CPMMap.apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  congr 1
  have hx : x = joinBits (splitBits a₁ a₂ x).1 (splitBits a₁ a₂ x).2 := (joinBits_splitBits x).symm
  have hx' : x' = joinBits (splitBits a₁ a₂ x').1 (splitBits a₁ a₂ x').2 :=
    (joinBits_splitBits x').symm
  rw [hx, hx', single_joinBits_eq_fhilbTensor]
  exact h _ _

/-- Extensionality for `CPMMap`s on a tripartite register `(a₁ + a₂) + a₃`. -/
private theorem CPMMap.ext_fhilbTensor3 {a₁ a₂ a₃ b : ℕ} {Φ Ψ : CPMMap (a₁ + (a₂ + a₃)) b}
    (h : ∀ (A : Matrix (BitString a₁) (BitString a₁) ℂ)
      (B : Matrix (BitString a₂) (BitString a₂) ℂ)
      (C : Matrix (BitString a₃) (BitString a₃) ℂ),
      Φ.apply (fhilbTensor A (fhilbTensor B C)) = Ψ.apply (fhilbTensor A (fhilbTensor B C))) :
    Φ = Ψ := by
  apply CPMMap.ext_fhilbTensor
  intro A BC
  conv_lhs => rw [matrix_eq_sum_single BC]
  conv_rhs => rw [matrix_eq_sum_single BC]
  have hsum : ∀ (S : Finset (BitString (a₂ + a₃)))
      (f : BitString (a₂ + a₃) → Matrix (BitString (a₂ + a₃)) (BitString (a₂ + a₃)) ℂ),
      fhilbTensor A (∑ i ∈ S, f i) = ∑ i ∈ S, fhilbTensor A (f i) := by
    intro S f; ext y y'; simp [fhilbTensor_apply, Matrix.sum_apply, Finset.mul_sum]
  have hsmul : ∀ (r : ℂ) (M : Matrix (BitString (a₂ + a₃)) (BitString (a₂ + a₃)) ℂ),
      fhilbTensor A (r • M) = r • fhilbTensor A M := by
    intro r M; ext y y'; simp [fhilbTensor_apply, mul_left_comm]
  simp only [hsum, hsmul, CPMMap.apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  congr 1
  have hx : x = joinBits (splitBits a₂ a₃ x).1 (splitBits a₂ a₃ x).2 := (joinBits_splitBits x).symm
  have hx' : x' = joinBits (splitBits a₂ a₃ x').1 (splitBits a₂ a₃ x').2 :=
    (joinBits_splitBits x').symm
  rw [hx, hx', single_joinBits_eq_fhilbTensor]
  exact h A _ _

theorem CPMMap.ofMatrix_tensor {a₁ b₁ a₂ b₂ : ℕ}
    (V : Matrix (BitString b₁) (BitString a₁) ℂ) (W : Matrix (BitString b₂) (BitString a₂) ℂ) :
    (CPMMap.ofMatrix V).tensor (CPMMap.ofMatrix W) = CPMMap.ofMatrix (fhilbTensor V W) := by
  apply CPMMap.ext_fhilbTensor
  intro A B
  rw [CPMMap.tensor_apply_fhilbTensor, CPMMap.ofMatrix_apply, CPMMap.ofMatrix_apply,
    CPMMap.ofMatrix_apply, fhilbTensor_conjTranspose, fhilbTensor_mul, fhilbTensor_mul]

/-- Identity completely positive map `id_n` on `n` qubits. -/
@[expose] noncomputable def CPMMap.id (n : ℕ) : CPMMap n n :=
  CPMMap.ofMatrix (1 : Matrix (BitString n) (BitString n) ℂ)

theorem CPMMap.id_eq_ofMatrix (n : ℕ) :
    CPMMap.id n = CPMMap.ofMatrix (1 : Matrix (BitString n) (BitString n) ℂ) := by
  rfl

private theorem CPMMap.ofMatrix_cast {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (V : Matrix (BitString b) (BitString a) ℂ) :
    (homCast (Hom := CPMMap) ha hb (CPMMap.ofMatrix V)) =
      CPMMap.ofMatrix
        (homCast (Hom := fun n m ↦ Matrix (BitString m) (BitString n) ℂ) ha hb V) := by
  subst ha; subst hb; rfl

private theorem CPMMap.cast_apply {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (Φ : CPMMap a b) (ρ : Matrix (BitString a') (BitString a') ℂ) :
    (homCast (Hom := CPMMap) ha hb Φ).apply ρ =
      homCast (Hom := fhilbProp.Hom) hb hb
        (Φ.apply (homCast (Hom := fhilbProp.Hom) ha.symm ha.symm ρ)) := by
  subst ha; subst hb; rfl

/-- The symmetric compact-closed monochromatic prop `CPM₂` of completely positive superoperators
on qubit density matrices (`main.tex:254-262`). -/
@[expose] noncomputable def cpmProp : CompactMonoProp.{0} where
  Hom := CPMMap
  id n := CPMMap.ofMatrix (1 : Matrix (BitString n) (BitString n) ℂ)
  comp Φ Ψ := Φ.comp Ψ
  tensor Φ Ψ := Φ.tensor Ψ
  swap a b := CPMMap.ofMatrix (fhilbSwap a b)
  id_comp Φ := CPMMap.ext_apply fun ρ ↦ by simp [CPMMap.comp_apply, CPMMap.ofMatrix_apply]
  comp_id Φ := CPMMap.ext_apply fun ρ ↦ by simp [CPMMap.comp_apply, CPMMap.ofMatrix_apply]
  comp_assoc _ _ _ := by exact CPMMap.ext_apply fun _ ↦ rfl
  tensor_id a b := by rw [CPMMap.ofMatrix_tensor, fhilbTensor_one]
  tensor_comp Φ₁ Ψ₁ Φ₂ Ψ₂ := by
    apply CPMMap.ext_fhilbTensor
    intro A B
    simp only [CPMMap.comp_apply, CPMMap.tensor_apply_fhilbTensor]
  tensor_assoc {a₁ b₁ a₂ b₂ a₃ b₃} Φ₁ Φ₂ Φ₃ := by
    apply CPMMap.ext_fhilbTensor3
    intro A B C
    rw [CPMMap.cast_apply, CPMMap.tensor_apply_fhilbTensor, CPMMap.tensor_apply_fhilbTensor]
    have hA : homCast (Hom := fhilbProp.Hom) (Nat.add_assoc a₁ a₂ a₃).symm
          (Nat.add_assoc a₁ a₂ a₃).symm (fhilbTensor A (fhilbTensor B C)) =
        fhilbTensor (fhilbTensor A B) C := by
      have h := fhilbProp.tensor_assoc A B C
      have h' := congrArg (homCast (Hom := fhilbProp.Hom)
        (Nat.add_assoc a₁ a₂ a₃).symm (Nat.add_assoc a₁ a₂ a₃).symm) h
      rw [homCast_trans, homCast_rfl] at h'
      exact h'.symm
    rw [hA, CPMMap.tensor_apply_fhilbTensor, CPMMap.tensor_apply_fhilbTensor]
    exact fhilbProp.tensor_assoc (Φ₁.apply A) (Φ₂.apply B) (Φ₃.apply C)
  zero_tensor {a b} Φ := by
    apply CPMMap.ext_apply
    intro ρ
    rw [CPMMap.cast_apply]
    have hρ : homCast (Hom := fhilbProp.Hom) (Nat.zero_add a).symm (Nat.zero_add a).symm ρ =
        fhilbTensor (1 : Matrix (BitString 0) (BitString 0) ℂ) ρ := by
      have h := fhilbProp.zero_tensor ρ
      have h' := congrArg (homCast (Hom := fhilbProp.Hom)
        (Nat.zero_add a).symm (Nat.zero_add a).symm) h
      rw [homCast_trans, homCast_rfl] at h'
      exact h'.symm
    rw [hρ, CPMMap.tensor_apply_fhilbTensor, CPMMap.ofMatrix_apply, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
    exact fhilbProp.zero_tensor (Φ.apply ρ)
  tensor_zero {a b} Φ := by
    apply CPMMap.ext_apply
    intro ρ
    rw [CPMMap.cast_apply]
    have hρ : homCast (Hom := fhilbProp.Hom) (Nat.add_zero a).symm (Nat.add_zero a).symm ρ =
        fhilbTensor ρ (1 : Matrix (BitString 0) (BitString 0) ℂ) := by
      have h := fhilbProp.tensor_zero ρ
      have h' := congrArg (homCast (Hom := fhilbProp.Hom)
        (Nat.add_zero a).symm (Nat.add_zero a).symm) h
      rw [homCast_trans, homCast_rfl] at h'
      exact h'.symm
    rw [hρ, CPMMap.tensor_apply_fhilbTensor, CPMMap.ofMatrix_apply, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
    exact fhilbProp.tensor_zero (Φ.apply ρ)
  swap_swap a b := by
    rw [CPMMap.ofMatrix_comp, fhilbSwap_mul_fhilbSwap]
  swap_natural {a₁ b₁ a₂ b₂} Φ Ψ := by
    apply CPMMap.ext_fhilbTensor
    intro A B
    simp only [CPMMap.comp_apply, CPMMap.tensor_apply_fhilbTensor, CPMMap.ofMatrix_apply]
    have hsw : ∀ {x y : ℕ} (M : Matrix (BitString x) (BitString x) ℂ)
        (N : Matrix (BitString y) (BitString y) ℂ),
        fhilbSwap x y * fhilbTensor M N * (fhilbSwap x y)ᴴ = fhilbTensor N M := by
      intro x y M N
      rw [fhilbSwap_conjTranspose]
      have hnat := fhilbProp.swap_natural M N
      change fhilbSwap x y * fhilbTensor M N = fhilbTensor N M * fhilbSwap x y at hnat
      rw [hnat, Matrix.mul_assoc, fhilbSwap_mul_fhilbSwap, Matrix.mul_one]
    rw [hsw (Φ.apply A) (Ψ.apply B), hsw A B, CPMMap.tensor_apply_fhilbTensor]
  swap_zero_left a := by
    rw [CPMMap.ofMatrix_cast]
    exact congrArg CPMMap.ofMatrix (fhilbProp.swap_zero_left a)
  swap_add_left a b c := by
    rw [CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_cast,
      CPMMap.ofMatrix_cast, CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.swap_add_left a b c)
  cup n := CPMMap.ofMatrix (fhilbCup n)
  cap n := CPMMap.ofMatrix (fhilbCap n)
  cup_zero := congrArg CPMMap.ofMatrix fhilbProp.cup_zero
  cap_zero := congrArg CPMMap.ofMatrix fhilbProp.cap_zero
  cup_swap n := by
    rw [CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.cup_swap n)
  swap_cap n := by
    rw [CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.swap_cap n)
  snake_left n := by
    rw [CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_cast,
      CPMMap.ofMatrix_cast, CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.snake_left n)
  snake_right n := by
    rw [CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_cast,
      CPMMap.ofMatrix_cast, CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.snake_right n)
  cup_add n m := by
    rw [CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor,
      CPMMap.ofMatrix_cast, CPMMap.ofMatrix_cast, CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.cup_add n m)
  cap_add n m := by
    rw [CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor, CPMMap.ofMatrix_tensor,
      CPMMap.ofMatrix_cast, CPMMap.ofMatrix_cast, CPMMap.ofMatrix_comp]
    exact congrArg CPMMap.ofMatrix (fhilbProp.cap_add n m)

/-! ### Discard, completely mixed state, causality, and global-phase faithfulness -/

/-- Discard map `Tr : n → 0` in `CPM₂` (`main.tex:361-365`), constructed via Kraus operators
`⟨x|` for `x : BitString n`. -/
noncomputable def CPMMap.discard (n : ℕ) : CPMMap n 0 :=
  CPMMap.ofKraus (fun x : BitString n ↦
    Matrix.of fun (_ : BitString 0) (y : BitString n) ↦ if y = x then (1 : ℂ) else 0)

theorem CPMMap.discard_apply (n : ℕ) (ρ : Matrix (BitString n) (BitString n) ℂ)
    (u v : BitString 0) :
    (CPMMap.discard n).apply ρ u v = ρ.trace := by
  rw [CPMMap.discard, CPMMap.ofKraus_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
    Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unnormalized completely mixed state `I_{2^n} : 0 → n` in `CPM₂` (`main.tex:361-365`),
constructed via Kraus operators `|x⟩` for `x : BitString n`. -/
noncomputable def CPMMap.completelyMixed (n : ℕ) : CPMMap 0 n :=
  CPMMap.ofKraus (fun x : BitString n ↦
    Matrix.of fun (y : BitString n) (_ : BitString 0) ↦ if y = x then (1 : ℂ) else 0)

theorem CPMMap.completelyMixed_apply (n : ℕ) (ρ : Matrix (BitString 0) (BitString 0) ℂ) :
    (CPMMap.completelyMixed n).apply ρ =
      ρ Fin.elim0 Fin.elim0 • (1 : Matrix (BitString n) (BitString n) ℂ) := by
  ext y y'
  rw [CPMMap.completelyMixed, CPMMap.ofKraus_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single (Fin.elim0 : BitString 0),
      Finset.sum_eq_single (Fin.elim0 : BitString 0)]
    · by_cases h : y = y' <;> simp [h, eq_comm]
    · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun u _ ↦ by simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Discarding the left register in `CPM₂` agrees with `Cslib.Quantum.partialTraceLeft`. -/
theorem CPMMap.discard_tensor_id_eq_partialTraceLeft (n m : ℕ)
    (ρ : Matrix (BitString (n + m)) (BitString (n + m)) ℂ) (y y' : BitString m) :
    ((CPMMap.discard n).tensor (CPMMap.id m)).apply ρ
        (joinBits Fin.elim0 y) (joinBits Fin.elim0 y') =
      partialTraceLeft (ρ.submatrix (splitBits n m).symm (splitBits n m).symm) y y' := by
  change whiskerLeftLinear 0 (densityConj (1 : Matrix (BitString m) (BitString m) ℂ))
      (whiskerRightLinear (CPMMap.discard n).toLinearMap m ρ)
      (joinBits Fin.elim0 y) (joinBits Fin.elim0 y') = _
  simp only [whiskerLeftLinear, whiskerRightLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, densityConj_one, splitBits_joinBits, partialTraceLeft_apply,
    Matrix.submatrix_apply, splitBits_symm_apply]
  have hd := CPMMap.discard_apply n
    (Matrix.of fun x x' ↦ ρ (joinBits x y) (joinBits x' y')) Fin.elim0 Fin.elim0
  simpa [CPMMap.apply, Matrix.trace, Matrix.diag_apply] using hd

/-- Discarding the right register in `CPM₂` agrees with `Cslib.Quantum.partialTraceRight`. -/
theorem CPMMap.id_tensor_discard_eq_partialTraceRight (n m : ℕ)
    (ρ : Matrix (BitString (n + m)) (BitString (n + m)) ℂ) (y y' : BitString n) :
    ((CPMMap.id n).tensor (CPMMap.discard m)).apply ρ
        (joinBits y Fin.elim0) (joinBits y' Fin.elim0) =
      partialTraceRight (ρ.submatrix (splitBits n m).symm (splitBits n m).symm) y y' := by
  change whiskerLeftLinear n (CPMMap.discard m).toLinearMap
      (whiskerRightLinear (densityConj (1 : Matrix (BitString n) (BitString n) ℂ)) m ρ)
      (joinBits y Fin.elim0) (joinBits y' Fin.elim0) = _
  simp only [whiskerLeftLinear, whiskerRightLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, densityConj_one, splitBits_joinBits, partialTraceRight_apply,
    Matrix.submatrix_apply, splitBits_symm_apply]
  have hd := CPMMap.discard_apply m
    (Matrix.of fun x x' ↦ ρ (joinBits y x) (joinBits y' x')) Fin.elim0 Fin.elim0
  simpa [CPMMap.apply, Matrix.trace, Matrix.diag_apply] using hd

/-- **Causality of isometries (`main.tex:367`)**: if `Vᴴ * V = 1`, then discarding the output
of `ofMatrix V` equals discarding the input (`Tr ∘ (V · Vᴴ) = Tr`). -/
theorem CPMMap.ofMatrix_comp_discard_of_isometry {n m : ℕ}
    {V : Matrix (BitString m) (BitString n) ℂ} (hV : Vᴴ * V = 1) :
    (CPMMap.ofMatrix V).comp (CPMMap.discard m) = CPMMap.discard n := by
  apply CPMMap.ext_apply
  intro ρ
  ext u v
  rw [CPMMap.comp_apply, CPMMap.discard_apply, CPMMap.discard_apply, CPMMap.ofMatrix_apply,
    Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- **Global-phase characterization of `CPM₂` (`main.tex:257`)**: two linear maps `V, W` induce
the same pure superoperator in `CPM₂` if and only if they differ by a unit-modulus global phase. -/
theorem CPMMap.ofMatrix_eq_ofMatrix_iff_unit_scalar {n m : ℕ}
    (V W : Matrix (BitString m) (BitString n) ℂ) :
    CPMMap.ofMatrix V = CPMMap.ofMatrix W ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ V = c • W := by
  constructor
  · intro h
    have hentry : ∀ y x y' x', V y x * star (V y' x') = W y x * star (W y' x') := by
      intro y x y' x'
      have h1 := congrFun (congrFun
        (congrArg (fun Φ ↦ Φ.apply (Matrix.single x x' (1 : ℂ))) h) y) y'
      simp only [CPMMap.ofMatrix_apply, Matrix.mul_apply, Matrix.single_apply,
        conjTranspose_apply] at h1
      have hL : ∑ b, (∑ a, V y a * if x = a ∧ x' = b then 1 else 0) * star (V y' b) =
          V y x * star (V y' x') := by
        rw [Finset.sum_eq_single x']
        · rw [Finset.sum_eq_single x]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro b _ hb
          have : ∑ a, V y a * (if x = a ∧ x' = b then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hb]
          rw [this, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hR : ∑ b, (∑ a, W y a * if x = a ∧ x' = b then 1 else 0) * star (W y' b) =
          W y x * star (W y' x') := by
        rw [Finset.sum_eq_single x']
        · rw [Finset.sum_eq_single x]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro b _ hb
          have : ∑ a, W y a * (if x = a ∧ x' = b then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hb]
          rw [this, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hL, hR] at h1
      exact h1
    by_cases hW0 : ∃ y₀ x₀, W y₀ x₀ ≠ 0
    · obtain ⟨y₀, x₀, hne⟩ := hW0
      refine ⟨V y₀ x₀ / W y₀ x₀, ?_, ?_⟩
      · have hsq := hentry y₀ x₀ y₀ x₀
        have hnorm : ‖V y₀ x₀‖ = ‖W y₀ x₀‖ := by
          have hre := congrArg Complex.re hsq
          simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re] at hre
          nlinarith [norm_nonneg (V y₀ x₀), norm_nonneg (W y₀ x₀)]
        rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hne)]
      · ext y x
        have he := hentry y x y₀ x₀
        have hV0_ne : V y₀ x₀ ≠ 0 := by
          intro hV0
          have hsq := hentry y₀ x₀ y₀ x₀
          rw [hV0, zero_mul] at hsq
          have h0 : W y₀ x₀ = 0 ∨ star (W y₀ x₀) = 0 := mul_eq_zero.mp hsq.symm
          rcases h0 with h0 | h0
          · exact hne h0
          · exact hne (star_eq_zero.mp h0)
        have hsq := hentry y₀ x₀ y₀ x₀
        have hstar : star (V y₀ x₀) ≠ 0 := fun hs ↦ hV0_ne (star_eq_zero.mp hs)
        have hratio : star (W y₀ x₀) / star (V y₀ x₀) = V y₀ x₀ / W y₀ x₀ := by
          rw [div_eq_div_iff hstar hne]
          linear_combination -hsq
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [← hratio, div_mul_eq_mul_div, eq_div_iff hstar, he, mul_comm]
    · push Not at hW0
      refine ⟨1, norm_one, ?_⟩
      ext y x
      have hsq := hentry y x y x
      rw [hW0 y x, zero_mul] at hsq
      have hV0 : V y x = 0 := by
        rcases mul_eq_zero.mp hsq with h0 | h0
        · exact h0
        · exact star_eq_zero.mp h0
      simp [hV0, hW0 y x]
  · rintro ⟨c, hc, rfl⟩
    apply CPMMap.ext_apply
    intro ρ
    have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    simp only [CPMMap.ofMatrix_apply, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm (star c) c, hcc, one_smul]

/-- Faithfulness of `ofMatrix` on nonnegative real matrices: equality in `CPM₂` implies equality
in `FHilb₂`. -/
theorem CPMMap.ofMatrix_eq_ofMatrix_of_nonneg {n m : ℕ}
    {V W : Matrix (BitString m) (BitString n) ℂ}
    (hV : ∀ y x, (V y x).im = 0 ∧ 0 ≤ (V y x).re)
    (hW : ∀ y x, (W y x).im = 0 ∧ 0 ≤ (W y x).re)
    (h : CPMMap.ofMatrix V = CPMMap.ofMatrix W) : V = W := by
  obtain ⟨c, hc, hVW⟩ := (CPMMap.ofMatrix_eq_ofMatrix_iff_unit_scalar V W).mp h
  by_cases hW0 : ∃ y₀ x₀, W y₀ x₀ ≠ 0
  · obtain ⟨y₀, x₀, hne⟩ := hW0
    have hWpos : 0 < (W y₀ x₀).re := by
      rcases lt_or_eq_of_le (hW y₀ x₀).2 with hlt | heq
      · exact hlt
      · exfalso; apply hne
        exact Complex.ext heq.symm (hW y₀ x₀).1
    have hVeq : V y₀ x₀ = c * W y₀ x₀ := by
      simpa using congrFun (congrFun hVW y₀) x₀
    have hc_im : c.im = 0 := by
      have him := congrArg Complex.im hVeq
      rw [(hV y₀ x₀).1, Complex.mul_im, (hW y₀ x₀).1, mul_zero, zero_add] at him
      exact (mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hWpos)
    have hc_re_nn : 0 ≤ c.re := by
      have hre := congrArg Complex.re hVeq
      rw [Complex.mul_re, (hW y₀ x₀).1, mul_zero, sub_zero] at hre
      nlinarith [(hV y₀ x₀).2, hWpos]
    have hc1 : c = 1 := by
      have hnorm : ‖c‖ ^ 2 = 1 := by rw [hc]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc_im, mul_zero, add_zero] at hnorm
      have hre1 : c.re = 1 := by nlinarith
      exact Complex.ext hre1 hc_im
    rw [hVW, hc1, one_smul]
  · push Not at hW0
    ext y x
    have h1 := congrFun (congrFun hVW y) x
    rw [Matrix.smul_apply, smul_eq_mul, hW0 y x, mul_zero] at h1
    rw [h1, hW0 y x]

/-! ### Counterexample to the literal off-diagonal-free `CPM₂` cup/cap (`main.tex:259`) -/

/-- Literal off-diagonal-free cup `1 ↦ ∑_x |xx⟩⟨xx|` written at `main.tex:259`. -/
def literalCPMCup1 :
    Matrix (BitString 0) (BitString 0) ℂ →ₗ[ℂ] Matrix (BitString 2) (BitString 2) ℂ where
  toFun ρ := Matrix.of fun y y' ↦
    if y = y' ∧ (splitBits 1 1 y).1 = (splitBits 1 1 y).2 then ρ Fin.elim0 Fin.elim0 else 0
  map_add' ρ σ := by ext y y'; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
  map_smul' r ρ := by
    ext y y'
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Literal off-diagonal-free cap `ρ ↦ ∑_x ⟨xx|ρ|xx⟩` written at `main.tex:259`. -/
def literalCPMCap1 :
    Matrix (BitString 2) (BitString 2) ℂ →ₗ[ℂ] Matrix (BitString 0) (BitString 0) ℂ where
  toFun ρ := Matrix.of fun _ _ ↦ ∑ x : BitString 1, ρ (joinBits x x) (joinBits x x)
  map_add' ρ σ := by ext u v; simp [Finset.sum_add_distrib]
  map_smul' r ρ := by ext u v; simp [Finset.mul_sum]

/-- **Formalization note witness (`main.tex:259`)**: the literal off-diagonal-free formulas
`η(1) = ∑_x |xx⟩⟨xx|` and `ε(ρ) = ∑_x ⟨xx|ρ|xx|` at `main.tex:259` fail the compact-closed snake
equation on the off-diagonal operator `|0⟩⟨1|`, sending it to `0 ≠ |0⟩⟨1|`. The true compact-closed
cup/cap in `cpmProp` are `CPMMap.ofMatrix (fhilbCup n)` and `CPMMap.ofMatrix (fhilbCap n)`. -/
theorem literal_cup_cap_snake_false :
    let e01 : Matrix (BitString 1) (BitString 1) ℂ :=
      Matrix.single (fun _ ↦ false) (fun _ ↦ true) 1
    let step1 : Matrix (BitString 3) (BitString 3) ℂ :=
      fhilbTensor e01 (literalCPMCup1 1)
    let out : Matrix (BitString 1) (BitString 1) ℂ :=
      Matrix.of fun y y' ↦
        (literalCPMCap1 (Matrix.of fun x x' ↦
          step1 (joinBits (splitBits 1 1 x).1 (joinBits (splitBits 1 1 x).2 y))
                (joinBits (splitBits 1 1 x').1 (joinBits (splitBits 1 1 x').2 y'))))
          Fin.elim0 Fin.elim0
    out ≠ e01 := by
  intro e01 step1 out h
  have hval := congrFun (congrFun h (fun _ ↦ false)) (fun _ ↦ true)
  have hR : e01 (fun _ ↦ false) (fun _ ↦ true) = 1 := by simp [e01]
  have hL : out (fun _ ↦ false) (fun _ ↦ true) = 0 := by
    simp only [out, literalCPMCap1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, step1,
      fhilbTensor_apply, splitBits_joinBits]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have he : e01 x x = 0 := by
      simp only [e01, Matrix.single_apply]
      split_ifs with h1
      · have h0 : false = true := (congrFun h1.1 0).trans (congrFun h1.2 0).symm
        exact absurd h0 Bool.false_ne_true
      · rfl
    rw [he, zero_mul]
  rw [hL, hR] at hval
  exact zero_ne_one hval

end Papers.arxiv_2104_01043
