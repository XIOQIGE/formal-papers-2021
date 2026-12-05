module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Vector
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspaces of `ℤ₂ⁿ`, Subspace States, Hadamard QFT, and Full Verification

This module develops the linear-algebraic and quantum-information preliminaries from Section 2
and Section 4 of Roberts–Zhandry ("Franchised Quantum Money", arXiv:2110.09733):

* Binary vector space `Vec n := Fin n → ZMod 2` and orthogonal complement `orthComplement A`,
  reusing `Cslib.BitString.orthogonal`, together with dimension identity
  `finrank A + finrank A⊥ = n` and involution `(A⊥)⊥ = A`.
* Subspace membership oracle `subspaceOracle A` and normalized subspace state `subspaceState A`.
* Quantum Fourier transform over `ℤ₂ⁿ` (`qftZ2 n`), realized via `Cslib.Quantum.hadamardTransform`,
  with `qftZ2_subspaceState : qftZ2 n (subspaceState A) = subspaceState (orthComplement A)`.
* The two-step franchised verification branches (`verBranch V W b₁ b₂`), accepting operator
  `verAcceptOp V W`, exact acceptance of valid subspace states, conjugation by
  `GL (Fin n) (ZMod 2)`, and an unconditional proof of [AC12, Lemma 21]
  (`ac12_lemma21_accept`, `ac12_lemma21_reject`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Binary vector space and orthogonal complements -/

/-- The ambient `n`-dimensional binary vector space `ℤ₂ⁿ`. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

theorem card_vec (n : ℕ) : Fintype.card (Vec n) = 2 ^ n := by
  simp [Vec]

/-- Subspaces of `ℤ₂ⁿ`. -/
abbrev SubspaceZ2 (n : ℕ) := Submodule (ZMod 2) (Vec n)

/-- The orthogonal complement `A⊥ = {x ∈ ℤ₂ⁿ | ∀ a ∈ A, ⟨x, a⟩ = 0}` with respect to the standard
dot product over `ℤ₂`, directly reusing `Cslib.BitString.orthogonal`. -/
abbrev orthComplement {n : ℕ} (A : SubspaceZ2 n) : SubspaceZ2 n :=
  Cslib.BitString.orthogonal A

theorem mem_orthComplement_iff {n : ℕ} {A : SubspaceZ2 n} {x : Vec n} :
    x ∈ orthComplement A ↔ ∀ a ∈ A, dotProduct x a = 0 := by
  rw [orthComplement, Cslib.BitString.mem_orthogonal]
  exact ⟨fun h a ha => by rw [dotProduct_comm]; exact h a ha,
    fun h a ha => by rw [dotProduct_comm]; exact h a ha⟩

theorem orthComplement_antitone {n : ℕ} {A B : SubspaceZ2 n} (h : A ≤ B) :
    orthComplement B ≤ orthComplement A :=
  fun _ hx => mem_orthComplement_iff.mpr fun a ha => mem_orthComplement_iff.mp hx a (h ha)

/-- Dimension identity for orthogonal complements in `ℤ₂ⁿ`: `dim(A) + dim(A⊥) = n`. -/
theorem finrank_add_finrank_orthComplement {n : ℕ} (A : SubspaceZ2 n) :
    Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) (orthComplement A) = n := by
  rw [add_comm]
  exact (Cslib.BitString.finrank_orthogonal_add_finrank A).trans (Fintype.card_fin n)

theorem finrank_orthComplement {n : ℕ} (A : SubspaceZ2 n) :
    Module.finrank (ZMod 2) (orthComplement A) = n - Module.finrank (ZMod 2) A := by
  have h := finrank_add_finrank_orthComplement A
  omega

/-- Double orthogonal complement is the identity: `(A⊥)⊥ = A`. -/
theorem orthComplement_orthComplement {n : ℕ} (A : SubspaceZ2 n) :
    orthComplement (orthComplement A) = A :=
  Cslib.BitString.orthogonal_orthogonal A

theorem orthComplement_sup {n : ℕ} (A B : SubspaceZ2 n) :
    orthComplement (A ⊔ B) = orthComplement A ⊓ orthComplement B := by
  ext x
  simp only [mem_orthComplement_iff, Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun a ha => hx a (Submodule.mem_sup_left ha),
      fun b hb => hx b (Submodule.mem_sup_right hb)⟩
  · rintro ⟨hxA, hxB⟩ v hv
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
    rw [dotProduct_add, hxA a ha, hxB b hb, add_zero]

theorem orthComplement_inf {n : ℕ} (A B : SubspaceZ2 n) :
    orthComplement (A ⊓ B) = orthComplement A ⊔ orthComplement B := by
  have h := congrArg orthComplement (orthComplement_sup (orthComplement A) (orthComplement B))
  simpa only [orthComplement_orthComplement] using h.symm

theorem orthComplement_top (n : ℕ) : orthComplement (⊤ : SubspaceZ2 n) = ⊥ := by
  have h := finrank_add_finrank_orthComplement (⊤ : SubspaceZ2 n)
  rw [finrank_top, Module.finrank_fin_fun] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem orthComplement_bot (n : ℕ) : orthComplement (⊥ : SubspaceZ2 n) = ⊤ := by
  rw [← orthComplement_top n, orthComplement_orthComplement]

theorem natCard_subspaceZ2 {n : ℕ} (A : SubspaceZ2 n) :
    Nat.card A = 2 ^ Module.finrank (ZMod 2) A := by
  classical
  rw [Nat.card_eq_fintype_card]
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := A)

theorem card_filter_mem_subspaceZ2 {n : ℕ} (A : SubspaceZ2 n) [DecidablePred (· ∈ A)] :
    #{x : Vec n | x ∈ A} = 2 ^ Module.finrank (ZMod 2) A := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_subspaceZ2 A]

theorem two_pow_finrank_mul_orthComplement {n : ℕ} (A : SubspaceZ2 n) :
    2 ^ Module.finrank (ZMod 2) A * 2 ^ Module.finrank (ZMod 2) (orthComplement A) = 2 ^ n := by
  rw [← pow_add, finrank_add_finrank_orthComplement]

/-! ### Action of `GL (Fin n) (ZMod 2)` on subspaces -/

/-- The inverse-transpose of an invertible matrix in `GL (Fin n) (ZMod 2)`. -/
def glInvTranspose {n : ℕ} (M : GL (Fin n) (ZMod 2)) : GL (Fin n) (ZMod 2) where
  val := (M⁻¹).valᵀ
  inv := M.valᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, Units.mul_inv]
    simp
  inv_val := by
    rw [← Matrix.transpose_mul, Units.inv_mul]
    simp

@[simp] theorem glInvTranspose_val {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (glInvTranspose M).val = (M⁻¹).valᵀ := by rfl

theorem glInvTranspose_inv {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (glInvTranspose M)⁻¹.val = M.valᵀ := by rfl

/-- Image of a subspace `A` under `M ∈ GL (Fin n) (ZMod 2)`. -/
def mapSubspace {n : ℕ} (M : GL (Fin n) (ZMod 2)) (A : SubspaceZ2 n) : SubspaceZ2 n :=
  A.map (Matrix.toLin' M.val)

theorem mem_mapSubspace_iff {n : ℕ} (M : GL (Fin n) (ZMod 2)) (A : SubspaceZ2 n) (x : Vec n) :
    x ∈ mapSubspace M A ↔ (M⁻¹).val *ᵥ x ∈ A := by
  simp only [mapSubspace, Submodule.mem_map, Matrix.toLin'_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ha
  · intro hx
    refine ⟨(M⁻¹).val *ᵥ x, hx, ?_⟩
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

theorem finrank_mapSubspace {n : ℕ} (M : GL (Fin n) (ZMod 2)) (A : SubspaceZ2 n) :
    Module.finrank (ZMod 2) (mapSubspace M A) = Module.finrank (ZMod 2) A := by
  have hinj : Function.Injective (Matrix.toLin' M.val) := by
    intro x y hxy
    have h := congrArg (fun v => (M⁻¹).val *ᵥ v) hxy
    simpa [Matrix.toLin'_apply, mulVec_mulVec] using h
  exact (Submodule.equivMapOfInjective (Matrix.toLin' M.val) hinj A).finrank_eq.symm

theorem mapSubspace_mul {n : ℕ} (M₁ M₂ : GL (Fin n) (ZMod 2)) (A : SubspaceZ2 n) :
    mapSubspace (M₁ * M₂) A = mapSubspace M₁ (mapSubspace M₂ A) := by
  ext x
  simp [mem_mapSubspace_iff, _root_.mul_inv_rev, mulVec_mulVec]

@[simp] theorem mapSubspace_one {n : ℕ} (A : SubspaceZ2 n) :
    mapSubspace (1 : GL (Fin n) (ZMod 2)) A = A := by
  ext x
  simp [mem_mapSubspace_iff]

/-- Orthogonal complement transforms contravariantly: `(M · A)⊥ = (M⁻¹)ᵀ · A⊥`. -/
theorem orthComplement_mapSubspace {n : ℕ} (M : GL (Fin n) (ZMod 2)) (A : SubspaceZ2 n) :
    orthComplement (mapSubspace M A) = mapSubspace (glInvTranspose M) (orthComplement A) := by
  ext y
  simp only [mem_orthComplement_iff, mem_mapSubspace_iff, glInvTranspose_inv]
  constructor
  · intro hy a ha
    have hMa : (M⁻¹).val *ᵥ (M.val *ᵥ a) ∈ A := by
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      exact ha
    have h0 := hy (M.val *ᵥ a) hMa
    rw [dotProduct_mulVec] at h0
    rwa [mulVec_transpose]
  · intro hy x hx
    have h0 := hy ((M⁻¹).val *ᵥ x) hx
    have h1 : dotProduct (M.valᵀ *ᵥ y) ((M⁻¹).val *ᵥ x) = dotProduct y x := by
      rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, Units.mul_inv, vecMul_one]
    rw [← h1]
    exact h0

/-! ### Equivalence between `ZMod 2` vectors and bitstrings -/

/-- Coordinatewise equivalence `(Fin n → ZMod 2) ≃ (Fin n → Bool)` via
`Cslib.BitString.toZModSpace`. -/
def vecEquivBool (n : ℕ) : Vec n ≃ (Fin n → Bool) :=
  (Cslib.BitString.toZModSpace (Fin n)).toEquiv.symm

theorem dotProduct_vecEquivBool {n : ℕ} (x y : Vec n) :
    (vecEquivBool n x ⬝ᵥ vecEquivBool n y) = Cslib.BitString.bitEquiv (dotProduct x y) := by
  have h := Cslib.BitString.toZModSpace_dotProduct (vecEquivBool n x) (vecEquivBool n y)
  have hx : Cslib.BitString.toZModSpace (Fin n) (vecEquivBool n x) = x :=
    (Cslib.BitString.toZModSpace (Fin n)).apply_symm_apply x
  have hy : Cslib.BitString.toZModSpace (Fin n) (vecEquivBool n y) = y :=
    (Cslib.BitString.toZModSpace (Fin n)).apply_symm_apply y
  rw [hx, hy] at h
  have h2 := congrArg Cslib.BitString.bitEquiv h
  simpa using h2.symm

theorem signVal_dotProduct_vecEquivBool {n : ℕ} (x y : Vec n) :
    signVal (vecEquivBool n x ⬝ᵥ vecEquivBool n y) =
      if dotProduct x y = 0 then (1 : ℝ) else -1 := by
  rw [dotProduct_vecEquivBool]
  generalize dotProduct x y = z
  fin_cases z
  · change signVal (decide ((0 : ZMod 2) = 1)) = if (0 : ZMod 2) = 0 then 1 else -1
    norm_num [signVal]
  · change signVal (decide ((1 : ZMod 2) = 1)) = if (1 : ZMod 2) = 0 then 1 else -1
    norm_num [signVal]

/-! ### Subspace oracle, subspace states, and Hadamard QFT over `ℤ₂ⁿ` -/

/-- Classical membership oracle `O_A : ℤ₂ⁿ → Bool`. -/
noncomputable def subspaceOracle {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) : Bool :=
  @decide (x ∈ A) (Classical.propDecidable _)

@[simp] theorem subspaceOracle_eq_true {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) :
    subspaceOracle A x = true ↔ x ∈ A := by
  classical
  simp [subspaceOracle]

@[simp] theorem subspaceOracle_eq_false {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) :
    subspaceOracle A x = false ↔ x ∉ A := by
  classical
  simp [subspaceOracle]

/-- The subspace state `|A⟩ = |A|^{-1/2} ∑_{x ∈ A} |x⟩` in `EuclideanSpace ℂ (Vec n)`. -/
noncomputable def subspaceState {n : ℕ} (A : SubspaceZ2 n) : EuclideanSpace ℂ (Vec n) :=
  WithLp.toLp 2 fun x =>
    @ite _ (x ∈ A) (Classical.propDecidable _)
      (((Real.sqrt (2 ^ Module.finrank (ZMod 2) A))⁻¹ : ℝ) : ℂ) 0

theorem subspaceState_apply {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) [Decidable (x ∈ A)] :
    (subspaceState A).ofLp x =
      if x ∈ A then (((Real.sqrt (2 ^ Module.finrank (ZMod 2) A))⁻¹ : ℝ) : ℂ) else 0 := by
  by_cases h : x ∈ A <;> simp [subspaceState, h]

theorem subspaceState_eq_sum_ket {n : ℕ} (A : SubspaceZ2 n) [DecidablePred (· ∈ A)] :
    subspaceState A =
      (((Real.sqrt (2 ^ Module.finrank (ZMod 2) A))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ Finset.univ.filter (· ∈ A), ket x := by
  ext y
  simp only [subspaceState_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ x ∈ Finset.univ.filter (· ∈ A), ket x).ofLp y =
      ∑ x ∈ Finset.univ.filter (· ∈ A), (ket x).ofLp y := by
    induction (Finset.univ.filter (· ∈ A)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  by_cases hy : y ∈ A
  · simp only [hy, ↓reduceIte]
    rw [sum_eq_single y]
    · simp [ket_apply]
    · intro x _ hxy; simp [ket_apply, hxy.symm]
    · intro hny; exact absurd (mem_filter.mpr ⟨mem_univ _, hy⟩) hny
  · simp only [hy, ↓reduceIte]
    rw [sum_eq_zero]
    · simp
    · intro x hx
      have hxy : y ≠ x := fun h => hy (h ▸ (mem_filter.mp hx).2)
      simp [ket_apply, hxy]

/-- Every subspace state is a unit vector. -/
@[simp] theorem norm_subspaceState {n : ℕ} (A : SubspaceZ2 n) :
    ‖subspaceState A‖ = 1 := by
  classical
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) A := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hsum : ∑ x : Vec n, ‖(subspaceState A).ofLp x‖ ^ 2 =
      ∑ _x ∈ Finset.univ.filter (· ∈ A), ((2 : ℝ) ^ Module.finrank (ZMod 2) A)⁻¹ := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [subspaceState_apply]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    · simp
  rw [hsum, sum_const, nsmul_eq_mul]
  have hcard : (#(Finset.univ.filter (· ∈ A)) : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) A := by
    rw [card_filter_mem_subspaceZ2]; norm_cast
  rw [hcard, mul_inv_cancel₀ hpos.ne']

/-- Inner product between two subspace states: `⟨A | B⟩ = |A ∩ B| / √(|A| · |B|)`. -/
theorem inner_subspaceState {n : ℕ} (A B : SubspaceZ2 n) :
    inner ℂ (subspaceState A) (subspaceState B) =
      ((((2 : ℝ) ^ Module.finrank (ZMod 2) (A ⊓ B : SubspaceZ2 n)) /
        Real.sqrt (((2 : ℝ) ^ Module.finrank (ZMod 2) A) *
          ((2 : ℝ) ^ Module.finrank (ZMod 2) B))) : ℂ) := by
  classical
  rw [PiLp.inner_apply]
  have hsum : ∑ x : Vec n, inner ℂ ((subspaceState A).ofLp x) ((subspaceState B).ofLp x) =
      ∑ _x ∈ Finset.univ.filter (fun x : Vec n => x ∈ (A ⊓ B : SubspaceZ2 n)),
        ((((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) A))⁻¹ *
          (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) B))⁻¹) : ℝ) : ℂ) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [subspaceState_apply, Submodule.mem_inf, RCLike.inner_apply']
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  rw [hsum, sum_const, nsmul_eq_mul]
  have hcard : (#(Finset.univ.filter (fun x : Vec n => x ∈ (A ⊓ B : SubspaceZ2 n))) : ℝ) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) (A ⊓ B : SubspaceZ2 n) := by
    rw [card_filter_mem_subspaceZ2]; norm_cast
  rw [← Complex.ofReal_natCast, hcard, ← Complex.ofReal_mul, Real.sqrt_mul (by positivity)]
  push_cast
  rw [div_eq_mul_inv, mul_inv]

/-- The quantum Fourier transform over `ℤ₂ⁿ`, realized via `Cslib.Quantum.hadamardTransform`. -/
noncomputable def qftZ2 (n : ℕ) :
    EuclideanSpace ℂ (Vec n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Vec n) :=
  hadamardTransform ((vecEquivBool n).trans (Equiv.prodPUnit.{0, 0} _).symm)

theorem qftZ2_apply {n : ℕ} (ψ : EuclideanSpace ℂ (Vec n)) (y : Vec n) :
    (qftZ2 n ψ).ofLp y =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ∑ x : Vec n, (if dotProduct x y = 0 then (1 : ℂ) else -1) * ψ.ofLp x := by
  rw [qftZ2, hadamardTransform_apply]
  simp only [Fintype.card_fin, Equiv.trans_apply, Equiv.prodPUnit_symm_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodPUnit_apply]
  congr 1
  refine Fintype.sum_equiv (vecEquivBool n).symm _ _ fun b => ?_
  have hbx : vecEquivBool n ((vecEquivBool n).symm b) = b := (vecEquivBool n).apply_symm_apply b
  have hsign := signVal_dotProduct_vecEquivBool ((vecEquivBool n).symm b) y
  rw [hbx] at hsign
  rw [hsign]
  split_ifs <;> simp

/-- Character sum over a subspace `A ≤ ℤ₂ⁿ`: equals `|A|` if `y ∈ A⊥` and `0` otherwise. -/
theorem sum_sign_subspace {n : ℕ} (A : SubspaceZ2 n) (y : Vec n)
    [DecidablePred (· ∈ A)] [Decidable (y ∈ orthComplement A)] :
    ∑ x ∈ Finset.univ.filter (· ∈ A), (if dotProduct x y = 0 then (1 : ℂ) else -1) =
      if y ∈ orthComplement A then ((2 ^ Module.finrank (ZMod 2) A : ℕ) : ℂ) else 0 := by
  by_cases hy : y ∈ orthComplement A
  · simp only [hy, ↓reduceIte]
    have h1 : ∀ x ∈ Finset.univ.filter (· ∈ A),
        (if dotProduct x y = 0 then (1 : ℂ) else -1) = 1 := by
      intro x hx
      have h0 : dotProduct x y = 0 := by
        rw [dotProduct_comm]
        exact mem_orthComplement_iff.mp hy x (mem_filter.mp hx).2
      simp [h0]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_filter_mem_subspaceZ2]
  · simp only [hy, ↓reduceIte]
    rw [mem_orthComplement_iff] at hy
    push Not at hy
    obtain ⟨a, ha, hay⟩ := hy
    have hay1 : dotProduct a y = 1 := by
      rw [dotProduct_comm] at hay
      generalize dotProduct a y = z at hay ⊢
      fin_cases z
      · exact absurd rfl hay
      · rfl
    set S := ∑ x ∈ Finset.univ.filter (· ∈ A), (if dotProduct x y = 0 then (1 : ℂ) else -1)
    have hS : S = -S := by
      dsimp only [S]
      rw [← sum_neg_distrib]
      refine Finset.sum_bij (fun x _ => x + a) ?_ ?_ ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, A.add_mem (mem_filter.mp hx).2 ha⟩
      · intro x₁ _ x₂ _ h
        exact add_right_cancel h
      · intro x hx
        refine ⟨x + a, mem_filter.mpr ⟨mem_univ _, A.add_mem (mem_filter.mp hx).2 ha⟩, ?_⟩
        ext i
        change x i + a i + a i = x i
        have : a i + a i = 0 := CharTwo.add_self_eq_zero (a i)
        rw [add_assoc, this, add_zero]
      · intro x _
        rw [add_dotProduct, hay1]
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz2 (dotProduct x y) with h | h
        · simp [h, h10]
        · simp [h, h11, h10]
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = (-S) + S := by rw [← hS]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Quantum Fourier transform of a subspace state: `QFT |A⟩ = |A⊥⟩` ([AC12]). -/
theorem qftZ2_subspaceState {n : ℕ} (A : SubspaceZ2 n) :
    qftZ2 n (subspaceState A) = subspaceState (orthComplement A) := by
  classical
  ext y
  rw [qftZ2_apply, subspaceState_apply]
  have hsum : ∑ x : Vec n, (if dotProduct x y = 0 then (1 : ℂ) else -1) *
        (subspaceState A).ofLp x =
      (((Real.sqrt (2 ^ Module.finrank (ZMod 2) A))⁻¹ : ℝ) : ℂ) *
        ∑ x ∈ Finset.univ.filter (· ∈ A), (if dotProduct x y = 0 then (1 : ℂ) else -1) := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [subspaceState_apply]
    split_ifs <;> ring
  rw [hsum, sum_sign_subspace]
  by_cases hy : y ∈ orthComplement A
  · simp only [hy, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hApos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) A := by positivity
    have hprod : ((2 : ℝ) ^ Module.finrank (ZMod 2) A) *
        ((2 : ℝ) ^ Module.finrank (ZMod 2) (orthComplement A)) = (2 : ℝ) ^ n := by
      exact_mod_cast two_pow_finrank_mul_orthComplement A
    rw [← hprod, Real.sqrt_mul hApos.le, mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    calc (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) A))⁻¹ *
          (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) (orthComplement A)))⁻¹ *
          (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) A))⁻¹ *
          (2 : ℝ) ^ Module.finrank (ZMod 2) A
        = (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) (orthComplement A)))⁻¹ *
            ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) A) *
              Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) A))⁻¹ *
              (2 : ℝ) ^ Module.finrank (ZMod 2) A) := by ring
      _ = (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) (orthComplement A)))⁻¹ *
            (((2 : ℝ) ^ Module.finrank (ZMod 2) A)⁻¹ * (2 : ℝ) ^ Module.finrank (ZMod 2) A) := by
          rw [Real.mul_self_sqrt hApos.le]
      _ = (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) (orthComplement A)))⁻¹ := by
          rw [inv_mul_cancel₀ hApos.ne', mul_one]
  · simp [hy]

/-- `qftZ2 n` is an involution: `H^{\otimes n} (H^{\otimes n} ψ) = ψ`. -/
@[simp] theorem qftZ2_involutive {n : ℕ} (ψ : EuclideanSpace ℂ (Vec n)) :
    qftZ2 n (qftZ2 n ψ) = ψ := by
  classical
  ext z
  rw [qftZ2_apply]
  simp_rw [qftZ2_apply]
  have h1 : ∑ y : Vec n, (if dotProduct y z = 0 then (1 : ℂ) else -1) *
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ∑ x : Vec n, (if dotProduct x y = 0 then (1 : ℂ) else -1) * ψ.ofLp x) =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ∑ x : Vec n, (∑ y : Vec n,
          (if dotProduct y (x + z) = 0 then (1 : ℂ) else -1)) * ψ.ofLp x := by
    rw [mul_sum]
    have hmove : ∀ y : Vec n,
        (if dotProduct y z = 0 then (1 : ℂ) else -1) *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
            ∑ x : Vec n, (if dotProduct x y = 0 then (1 : ℂ) else -1) * ψ.ofLp x) =
        (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ∑ x : Vec n, (if dotProduct y z = 0 then (1 : ℂ) else -1) *
            ((if dotProduct x y = 0 then (1 : ℂ) else -1) * ψ.ofLp x) := by
      intro y
      rw [mul_left_comm, mul_sum]
    simp_rw [hmove, ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [dotProduct_add, dotProduct_comm x y]
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases hz2 (dotProduct y x) with ha | ha <;> rcases hz2 (dotProduct y z) with hb | hb
    · simp [ha, hb]
    · simp [ha, hb, h10]
    · simp [ha, hb, h10]
    · simp [ha, hb, h11, h10]
  rw [h1, ← mul_assoc]
  have hchar : ∀ x : Vec n,
      (∑ y : Vec n, (if dotProduct y (x + z) = 0 then (1 : ℂ) else -1)) =
        if x = z then ((2 ^ n : ℕ) : ℂ) else 0 := by
    intro x
    have htop := sum_sign_subspace (⊤ : SubspaceZ2 n) (x + z)
    have hfilt : (Finset.univ.filter (· ∈ (⊤ : SubspaceZ2 n))) = Finset.univ := by
      ext v; simp
    rw [hfilt, orthComplement_top, Submodule.mem_bot, finrank_top, Module.finrank_fin_fun] at htop
    have hxz : x + z = 0 ↔ x = z := by
      constructor
      · intro h
        ext i
        exact CharTwo.add_eq_zero.mp (congrFun h i)
      · rintro rfl
        ext i
        exact CharTwo.add_self_eq_zero (x i)
    simpa [hxz] using htop
  simp_rw [hchar]
  rw [sum_eq_single z (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv : ((Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ : ℝ) * ((2 ^ n : ℕ) : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h2pos.le, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ h2pos.ne']
  have hinvC : ((((Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹) : ℝ) : ℂ) *
      ((2 ^ n : ℕ) : ℂ) = 1 := by
    exact_mod_cast hinv
  rw [hinvC, one_mul]

/-- `qftZ2 n` is Hermitian (self-adjoint). -/
theorem inner_qftZ2_left {n : ℕ} (ψ φ : EuclideanSpace ℂ (Vec n)) :
    inner ℂ (qftZ2 n ψ) φ = inner ℂ ψ (qftZ2 n φ) := by
  have h := (qftZ2 n).inner_map_map ψ (qftZ2 n φ)
  rwa [qftZ2_involutive] at h

/-! ### Subspace projections and two-step verification -/

/-- Orthogonal projection onto the computational basis states belonging to a subspace `S ≤ ℤ₂ⁿ`. -/
noncomputable def subspaceProj {n : ℕ} (S : SubspaceZ2 n) :
    EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n) where
  toFun ψ := WithLp.toLp 2 fun x => @ite _ (x ∈ S) (Classical.propDecidable _) (ψ.ofLp x) 0
  map_add' ψ φ := by
    classical
    ext x
    change (if x ∈ S then (ψ + φ).ofLp x else 0) =
      (if x ∈ S then ψ.ofLp x else 0) + (if x ∈ S then φ.ofLp x else 0)
    split_ifs <;> simp
  map_smul' c ψ := by
    classical
    ext x
    change (if x ∈ S then (c • ψ).ofLp x else 0) = c * (if x ∈ S then ψ.ofLp x else 0)
    split_ifs <;> simp

@[simp] theorem subspaceProj_apply {n : ℕ} (S : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) (x : Vec n) [Decidable (x ∈ S)] :
    (subspaceProj S ψ).ofLp x = if x ∈ S then ψ.ofLp x else 0 := by
  by_cases h : x ∈ S <;> simp [subspaceProj, h]

/-- Complementary projection `I - P_S` onto vectors outside `S`. -/
noncomputable def subspaceProjCompl {n : ℕ} (S : SubspaceZ2 n) :
    EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n) :=
  LinearMap.id - subspaceProj S

@[simp] theorem subspaceProjCompl_apply {n : ℕ} (S : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) (x : Vec n) [Decidable (x ∈ S)] :
    (subspaceProjCompl S ψ).ofLp x = if x ∈ S then 0 else ψ.ofLp x := by
  simp only [subspaceProjCompl, LinearMap.sub_apply, LinearMap.id_apply, PiLp.sub_apply,
    subspaceProj_apply]
  split_ifs <;> simp

theorem norm_sq_subspaceProj_add_compl {n : ℕ} (S : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) :
    ‖subspaceProj S ψ‖ ^ 2 + ‖subspaceProjCompl S ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [subspaceProj_apply, subspaceProjCompl_apply]
  split_ifs <;> simp

theorem subspaceProj_subspaceState_of_le {n : ℕ} {A S : SubspaceZ2 n} (hAS : A ≤ S) :
    subspaceProj S (subspaceState A) = subspaceState A := by
  classical
  ext x
  simp only [subspaceProj_apply, subspaceState_apply]
  by_cases hxA : x ∈ A
  · simp [hxA, hAS hxA]
  · simp [hxA]

theorem subspaceProjCompl_subspaceState_of_le {n : ℕ} {A S : SubspaceZ2 n} (hAS : A ≤ S) :
    subspaceProjCompl S (subspaceState A) = 0 := by
  simp [subspaceProjCompl, subspaceProj_subspaceState_of_le hAS]

/-- Single verification branch `(b₁, b₂)` for subspaces `(V, W)`:
`b₁ = true` projects onto `W⊥` in the computational basis (else `(W⊥)ᶜ`);
`b₂ = true` projects onto `V⊥` in the Fourier basis (else `(V⊥)ᶜ`). -/
noncomputable def verBranch {n : ℕ} (V W : SubspaceZ2 n) (b₁ b₂ : Bool) :
    EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n) :=
  (qftZ2 n).toLinearMap ∘ₗ
    (if b₂ then subspaceProj (orthComplement V) else subspaceProjCompl (orthComplement V)) ∘ₗ
    (qftZ2 n).toLinearMap ∘ₗ
    (if b₁ then subspaceProj (orthComplement W) else subspaceProjCompl (orthComplement W))

/-- The accepting verification operator `(b₁ = true, b₂ = true)`:
`H^{\otimes n} P_{V⊥} H^{\otimes n} P_{W⊥}`. -/
noncomputable def verAcceptOp {n : ℕ} (V W : SubspaceZ2 n) :
    EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n) :=
  verBranch V W true true

theorem verBranch_apply {n : ℕ} (V W : SubspaceZ2 n) (b₁ b₂ : Bool)
    (ψ : EuclideanSpace ℂ (Vec n)) :
    verBranch V W b₁ b₂ ψ =
      qftZ2 n ((if b₂ then subspaceProj (orthComplement V)
        else subspaceProjCompl (orthComplement V))
        (qftZ2 n ((if b₁ then subspaceProj (orthComplement W)
          else subspaceProjCompl (orthComplement W)) ψ))) := by
  simp [verBranch]

theorem verAcceptOp_eq_verBranch {n : ℕ} (V W : SubspaceZ2 n) :
    verAcceptOp V W = verBranch V W true true := by
  rfl

/-- Probability that two-step verification with subspaces `(V, W)` accepts `ψ`. -/
noncomputable def verAcceptProb {n : ℕ} (V W : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) : ℝ :=
  ‖verAcceptOp V W ψ‖ ^ 2

/-- Post-verification density matrix after running the two-step measurement `(V, W)` on `ψ`
and tracing out the classical test outcomes `(b₁, b₂)`. -/
noncomputable def verPostDensity {n : ℕ} (V W : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) : Matrix (Vec n) (Vec n) ℂ :=
  ∑ b : Bool × Bool, pureState (verBranch V W b.1 b.2 ψ)

theorem sum_norm_sq_verBranch {n : ℕ} (V W : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n)) :
    ∑ b : Bool × Bool, ‖verBranch V W b.1 b.2 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b₁ : Bool,
      ∑ b₂ : Bool, ‖verBranch V W b₁ b₂ ψ‖ ^ 2 =
        ‖(if b₁ then subspaceProj (orthComplement W) else subspaceProjCompl (orthComplement W))
          ψ‖ ^ 2 := by
    intro b₁
    rw [Fintype.sum_bool]
    simp only [verBranch, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.norm_map, ↓reduceIte, Bool.false_eq_true]
    rw [norm_sq_subspaceProj_add_compl, LinearIsometry.norm_map]
  simp_rw [hinner]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact norm_sq_subspaceProj_add_compl (orthComplement W) ψ

theorem verAcceptProb_nonneg {n : ℕ} (V W : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n)) :
    0 ≤ verAcceptProb V W ψ :=
  sq_nonneg _

theorem verAcceptProb_le_norm_sq {n : ℕ} (V W : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n)) :
    verAcceptProb V W ψ ≤ ‖ψ‖ ^ 2 := by
  have hsum := sum_norm_sq_verBranch V W ψ
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hsum
  rw [verAcceptProb, verAcceptOp, ← hsum]
  have h1 : 0 ≤ ‖verBranch V W true false ψ‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖verBranch V W false true ψ‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖verBranch V W false false ψ‖ ^ 2 := sq_nonneg _
  linarith

/-- Correctness of franchised verification on a valid subspace state `|A⟩`:
when `V ≤ A` and `W ≤ A⊥`, `verAcceptOp V W |A⟩ = |A⟩`. -/
theorem verAcceptOp_subspaceState_of_le {n : ℕ} {A V W : SubspaceZ2 n}
    (hVA : V ≤ A) (hWA : W ≤ orthComplement A) :
    verAcceptOp V W (subspaceState A) = subspaceState A := by
  have hAW : A ≤ orthComplement W := by
    calc A = orthComplement (orthComplement A) := (orthComplement_orthComplement A).symm
      _ ≤ orthComplement W := orthComplement_antitone hWA
  have hApV : orthComplement A ≤ orthComplement V := orthComplement_antitone hVA
  simp only [verAcceptOp, verBranch, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    ↓reduceIte]
  rw [subspaceProj_subspaceState_of_le hAW, qftZ2_subspaceState,
    subspaceProj_subspaceState_of_le hApV, qftZ2_subspaceState, orthComplement_orthComplement]

theorem verAcceptProb_subspaceState_of_le {n : ℕ} {A V W : SubspaceZ2 n}
    (hVA : V ≤ A) (hWA : W ≤ orthComplement A) :
    verAcceptProb V W (subspaceState A) = 1 := by
  rw [verAcceptProb, verAcceptOp_subspaceState_of_le hVA hWA, norm_subspaceState, one_pow]

theorem verBranch_subspaceState_eq_zero_of_ne {n : ℕ} {A V W : SubspaceZ2 n}
    (hVA : V ≤ A) (hWA : W ≤ orthComplement A) {b₁ b₂ : Bool} (hb : (b₁, b₂) ≠ (true, true)) :
    verBranch V W b₁ b₂ (subspaceState A) = 0 := by
  have hAW : A ≤ orthComplement W := by
    calc A = orthComplement (orthComplement A) := (orthComplement_orthComplement A).symm
      _ ≤ orthComplement W := orthComplement_antitone hWA
  have hApV : orthComplement A ≤ orthComplement V := orthComplement_antitone hVA
  have h0W : subspaceProjCompl (orthComplement W) (subspaceState A) = 0 :=
    subspaceProjCompl_subspaceState_of_le hAW
  have h1W : subspaceProj (orthComplement W) (subspaceState A) = subspaceState A :=
    subspaceProj_subspaceState_of_le hAW
  have h0V : subspaceProjCompl (orthComplement V) (subspaceState (orthComplement A)) = 0 :=
    subspaceProjCompl_subspaceState_of_le hApV
  cases b₁ <;> cases b₂
  · rw [verBranch]
    change qftZ2 n (subspaceProjCompl (orthComplement V)
      (qftZ2 n (subspaceProjCompl (orthComplement W) (subspaceState A)))) = 0
    rw [h0W, map_zero, map_zero, map_zero]
  · rw [verBranch]
    change qftZ2 n (subspaceProj (orthComplement V)
      (qftZ2 n (subspaceProjCompl (orthComplement W) (subspaceState A)))) = 0
    rw [h0W, map_zero, map_zero, map_zero]
  · rw [verBranch]
    change qftZ2 n (subspaceProjCompl (orthComplement V)
      (qftZ2 n (subspaceProj (orthComplement W) (subspaceState A)))) = 0
    rw [h1W, qftZ2_subspaceState, h0V, map_zero]
  · exact absurd rfl hb

/-- Valid subspace states are completely undisturbed by franchised verification:
the post-verification density matrix equals `|A⟩⟨A|` and has trace distance `0`. -/
theorem verPostDensity_subspaceState_of_le {n : ℕ} {A V W : SubspaceZ2 n}
    (hVA : V ≤ A) (hWA : W ≤ orthComplement A) :
    verPostDensity V W (subspaceState A) = pureState (subspaceState A) := by
  rw [verPostDensity, sum_eq_single (true, true)]
  · rw [show verBranch V W true true = verAcceptOp V W from rfl,
      verAcceptOp_subspaceState_of_le hVA hWA]
  · intro b _ hb
    rw [verBranch_subspaceState_eq_zero_of_ne hVA hWA hb]
    ext i j
    simp [pureState_apply]
  · intro h; exact absurd (mem_univ _) h

theorem traceDistance_verPostDensity_subspaceState_of_le {n : ℕ} {A V W : SubspaceZ2 n}
    (hVA : V ≤ A) (hWA : W ≤ orthComplement A) :
    traceDistance (pureState (subspaceState A)) (verPostDensity V W (subspaceState A)) = 0 := by
  rw [verPostDensity_subspaceState_of_le hVA hWA, traceDistance_self]

/-! ### [AC12, Lemma 21]: Full verification projects onto `|A⟩` -/

/-- **Aaronson–Christiano [AC12, Lemma 21] (accepting branch)**:
full verification `(V = A, W = A⊥)` projects any state `ψ` onto `|A⟩`:
`H^{\otimes n} P_{A⊥} H^{\otimes n} P_A ψ = ⟨A | ψ⟩ |A⟩`. -/
theorem ac12_lemma21_accept {n : ℕ} (A : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n)) :
    verAcceptOp A (orthComplement A) ψ = inner ℂ (subspaceState A) ψ • subspaceState A := by
  classical
  have hinner : subspaceProj (orthComplement A) (qftZ2 n (subspaceProj A ψ)) =
      inner ℂ (subspaceState A) ψ • subspaceState (orthComplement A) := by
    ext y
    simp only [subspaceProj_apply, PiLp.smul_apply, smul_eq_mul, subspaceState_apply]
    by_cases hy : y ∈ orthComplement A
    · simp only [hy, ↓reduceIte, qftZ2_apply]
      have hsum : ∑ x : Vec n, (if dotProduct x y = 0 then (1 : ℂ) else -1) *
            (subspaceProj A ψ).ofLp x =
          ∑ x ∈ Finset.univ.filter (· ∈ A), ψ.ofLp x := by
        rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        rw [subspaceProj_apply]
        by_cases hx : x ∈ A
        · have hxy : dotProduct x y = 0 := by
            rw [dotProduct_comm]; exact mem_orthComplement_iff.mp hy x hx
          simp [hx, hxy]
        · simp [hx]
      rw [hsum]
      have hprod : ((2 : ℝ) ^ Module.finrank (ZMod 2) A) *
          ((2 : ℝ) ^ Module.finrank (ZMod 2) (orthComplement A)) = (2 : ℝ) ^ n := by
        exact_mod_cast two_pow_finrank_mul_orthComplement A
      have hApos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) A := by positivity
      rw [PiLp.inner_apply]
      have hinner_eq : ∑ x : Vec n, inner ℂ ((subspaceState A).ofLp x) (ψ.ofLp x) =
          (((Real.sqrt (2 ^ Module.finrank (ZMod 2) A))⁻¹ : ℝ) : ℂ) *
            ∑ x ∈ Finset.univ.filter (· ∈ A), ψ.ofLp x := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        simp only [subspaceState_apply, RCLike.inner_apply']
        split_ifs <;> simp
      rw [hinner_eq, mul_right_comm, ← Complex.ofReal_mul]
      congr 1
      congr 1
      rw [← hprod, Real.sqrt_mul hApos.le, mul_inv]
    · simp [hy]
  simp only [verAcceptOp, verBranch, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    ↓reduceIte, orthComplement_orthComplement]
  rw [hinner, map_smul, qftZ2_subspaceState, orthComplement_orthComplement]

/-- **Aaronson–Christiano [AC12, Lemma 21] (rejecting branches)**:
every rejecting branch `(b₁, b₂) ≠ (true, true)` of full verification produces a state orthogonal
to `|A⟩`. -/
theorem ac12_lemma21_reject {n : ℕ} (A : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n))
    {b₁ b₂ : Bool} (hb : (b₁, b₂) ≠ (true, true)) :
    inner ℂ (subspaceState A) (verBranch A (orthComplement A) b₁ b₂ ψ) = 0 := by
  classical
  have horth_proj : ∀ (S : SubspaceZ2 n) (φ₁ φ₂ : EuclideanSpace ℂ (Vec n)),
      subspaceProj S φ₁ = φ₁ → inner ℂ φ₁ (subspaceProjCompl S φ₂) = 0 := by
    intro S φ₁ φ₂ h1
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun x _ => ?_
    have hx := congrArg (fun v : EuclideanSpace ℂ (Vec n) => v.ofLp x) h1
    simp only [subspaceProj_apply] at hx
    simp only [subspaceProjCompl_apply, RCLike.inner_apply']
    by_cases h : x ∈ S
    · simp [h]
    · simp only [h, ↓reduceIte] at hx ⊢
      simp [← hx]
  have hself_proj : ∀ (S : SubspaceZ2 n) (φ₁ φ₂ : EuclideanSpace ℂ (Vec n)),
      subspaceProj S φ₁ = φ₁ → inner ℂ φ₁ (subspaceProj S φ₂) = inner ℂ φ₁ φ₂ := by
    intro S φ₁ φ₂ h1
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun x _ => ?_
    have hx := congrArg (fun v : EuclideanSpace ℂ (Vec n) => v.ofLp x) h1
    simp only [subspaceProj_apply] at hx
    simp only [subspaceProj_apply, RCLike.inner_apply']
    by_cases h : x ∈ S
    · simp [h]
    · simp only [h, ↓reduceIte] at hx ⊢
      simp [← hx]
  simp only [verBranch, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    orthComplement_orthComplement]
  rw [← inner_qftZ2_left, qftZ2_subspaceState]
  cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact horth_proj (orthComplement A) _ _ (subspaceProj_subspaceState_of_le le_rfl)
  · simp only [↓reduceIte]
    rw [hself_proj (orthComplement A) _ _ (subspaceProj_subspaceState_of_le le_rfl),
      ← inner_qftZ2_left, qftZ2_subspaceState, orthComplement_orthComplement]
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact horth_proj A _ _ (subspaceProj_subspaceState_of_le le_rfl)
    · exact absurd rfl hb

/-- Acceptance probability of full verification on `ψ` equals `|⟨A | ψ⟩|²`. -/
theorem verAcceptProb_full {n : ℕ} (A : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n)) :
    verAcceptProb A (orthComplement A) ψ = ‖inner ℂ (subspaceState A) ψ‖ ^ 2 := by
  rw [verAcceptProb, ac12_lemma21_accept, norm_smul, norm_subspaceState, mul_one]

/-- Zero sabotage in full verification: if the first full verification accepts `ψ`, the second
full verification accepts the resulting state with zero rejection amplitude. -/
theorem ac12_lemma21_no_sabotage {n : ℕ} (A : SubspaceZ2 n) (ψ : EuclideanSpace ℂ (Vec n))
    {b₁ b₂ : Bool} (hb : (b₁, b₂) ≠ (true, true)) :
    verBranch A (orthComplement A) b₁ b₂ (verAcceptOp A (orthComplement A) ψ) = 0 := by
  rw [ac12_lemma21_accept, map_smul,
    verBranch_subspaceState_eq_zero_of_ne le_rfl le_rfl hb, smul_zero]

/-! ### Unitary action of `GL (Fin n) (ZMod 2)` on quantum states -/

/-- Basis-permutation unitary `|x⟩ ↦ |M x⟩` induced by `M ∈ GL (Fin n) (ZMod 2)`. -/
noncomputable def matrixUnitary {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    EuclideanSpace ℂ (Vec n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Vec n) where
  toFun ψ := WithLp.toLp 2 fun x => ψ.ofLp ((M⁻¹).val *ᵥ x)
  invFun ψ := WithLp.toLp 2 fun x => ψ.ofLp (M.val *ᵥ x)
  left_inv ψ := by
    ext x
    simp [mulVec_mulVec]
  right_inv ψ := by
    ext x
    simp [mulVec_mulVec]
  map_add' ψ φ := by ext x; rfl
  map_smul' c ψ := by ext x; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : Vec n ≃ Vec n :=
      { toFun := fun x => (M⁻¹).val *ᵥ x
        invFun := fun x => M.val *ᵥ x
        left_inv := fun x => by simp [mulVec_mulVec]
        right_inv := fun x => by simp [mulVec_mulVec] }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

@[simp] theorem matrixUnitary_apply {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (ψ : EuclideanSpace ℂ (Vec n)) (x : Vec n) :
    (matrixUnitary M ψ).ofLp x = ψ.ofLp ((M⁻¹).val *ᵥ x) := by rfl

@[simp] theorem matrixUnitary_symm_apply {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (ψ : EuclideanSpace ℂ (Vec n)) (x : Vec n) :
    ((matrixUnitary M).symm ψ).ofLp x = ψ.ofLp (M.val *ᵥ x) := by rfl

theorem matrixUnitary_symm_eq {n : ℕ} (M : GL (Fin n) (ZMod 2)) :
    (matrixUnitary M).symm = matrixUnitary M⁻¹ := by
  ext ψ x
  simp

theorem matrixUnitary_ket {n : ℕ} (M : GL (Fin n) (ZMod 2)) (x : Vec n) :
    matrixUnitary M (ket x) = ket (M.val *ᵥ x) := by
  ext y
  simp only [matrixUnitary_apply, ket_apply]
  congr 1
  exact propext ⟨fun h => by rw [← h, mulVec_mulVec, Units.mul_inv, one_mulVec],
    fun h => by rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩

theorem matrixUnitary_subspaceState {n : ℕ} (M : GL (Fin n) (ZMod 2)) (A : SubspaceZ2 n) :
    matrixUnitary M (subspaceState A) = subspaceState (mapSubspace M A) := by
  classical
  ext x
  simp only [matrixUnitary_apply, subspaceState_apply, mem_mapSubspace_iff, finrank_mapSubspace]

/-- Fourier conjugation of linear basis permutations:
`H^{\otimes n} (M ψ) = (M⁻¹)ᵀ (H^{\otimes n} ψ)`. -/
theorem qftZ2_matrixUnitary {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (ψ : EuclideanSpace ℂ (Vec n)) :
    qftZ2 n (matrixUnitary M ψ) = matrixUnitary (glInvTranspose M) (qftZ2 n ψ) := by
  ext y
  simp only [qftZ2_apply, matrixUnitary_apply, glInvTranspose_inv]
  congr 1
  let e : Vec n ≃ Vec n :=
    { toFun := fun x => (M⁻¹).val *ᵥ x
      invFun := fun x => M.val *ᵥ x
      left_inv := fun x => by simp [mulVec_mulVec]
      right_inv := fun x => by simp [mulVec_mulVec] }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hdot : dotProduct x y = dotProduct ((M⁻¹).val *ᵥ x) (M.valᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hdot]
  rfl

theorem matrixUnitary_subspaceProj {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) :
    matrixUnitary M (subspaceProj S ψ) = subspaceProj (mapSubspace M S) (matrixUnitary M ψ) := by
  classical
  ext x
  simp [mem_mapSubspace_iff]

theorem matrixUnitary_subspaceProjCompl {n : ℕ} (M : GL (Fin n) (ZMod 2)) (S : SubspaceZ2 n)
    (ψ : EuclideanSpace ℂ (Vec n)) :
    matrixUnitary M (subspaceProjCompl S ψ) =
      subspaceProjCompl (mapSubspace M S) (matrixUnitary M ψ) := by
  classical
  ext x
  simp [mem_mapSubspace_iff]

/-- Conjugating a verification branch by `M ∈ GL (Fin n) (ZMod 2)` maps `(V, W)` to
`(M · V, (M⁻¹)ᵀ · W)`. -/
theorem matrixUnitary_verBranch {n : ℕ} (M : GL (Fin n) (ZMod 2)) (V W : SubspaceZ2 n)
    (b₁ b₂ : Bool) (ψ : EuclideanSpace ℂ (Vec n)) :
    matrixUnitary M (verBranch V W b₁ b₂ ψ) =
      verBranch (mapSubspace M V) (mapSubspace (glInvTranspose M) W) b₁ b₂
        (matrixUnitary M ψ) := by
  have hV : orthComplement (mapSubspace M V) =
      mapSubspace (glInvTranspose M) (orthComplement V) :=
    orthComplement_mapSubspace M V
  have hW : orthComplement (mapSubspace (glInvTranspose M) W) =
      mapSubspace M (orthComplement W) := by
    rw [orthComplement_mapSubspace]
    have hinv : glInvTranspose (glInvTranspose M) = M := by
      ext i j
      simp [glInvTranspose]
    rw [hinv]
  simp only [verBranch, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, hV, hW]
  have h1 : ∀ (φ : EuclideanSpace ℂ (Vec n)),
      matrixUnitary M (qftZ2 n φ) = qftZ2 n (matrixUnitary (glInvTranspose M) φ) := by
    intro φ
    have h := congrArg (qftZ2 n) (qftZ2_matrixUnitary M (qftZ2 n φ))
    simp only [qftZ2_involutive] at h
    exact h
  rw [h1]
  congr 1
  cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, matrixUnitary_subspaceProjCompl]
    congr 1
    rw [← qftZ2_matrixUnitary]
    congr 1
    cases b₁ <;> simp [matrixUnitary_subspaceProj, matrixUnitary_subspaceProjCompl]
  · simp only [↓reduceIte, matrixUnitary_subspaceProj]
    congr 1
    rw [← qftZ2_matrixUnitary]
    congr 1
    cases b₁ <;> simp [matrixUnitary_subspaceProj, matrixUnitary_subspaceProjCompl]

end Papers.arxiv_2110_09733
