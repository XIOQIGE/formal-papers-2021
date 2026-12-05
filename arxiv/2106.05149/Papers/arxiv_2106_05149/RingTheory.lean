module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravin Bhandari, Miguel Córdoba, Jamie
   Henderson, Scott Warrander, "On the extraordinary construction of cycle sets by Wolfgang
   Rump", arXiv:2106.05149 (v1), https://arxiv.org/abs/2106.05149. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.YangBaxter.JacobsonRadical
public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ring Theory: Nil, Nilpotent, and Jacobson Radical Rings

Formalization of Section 1 ("Ring Theory") of Bhandari, Córdoba Esteve, Henderson, and
Warrander, *On the extraordinary construction of cycle sets by Wolfgang Rump*
(`arXiv:2106.05149v1`, `main.tex`, lines 64–237) on canonical
`Mathlib` and `PaperLib` carriers (`NonUnitalRing`, `Unitization ℤ R`, `PowerSeries ℝ`,
`Matrix.FinSuppMatrix`, `NonUnitalRing.IsNil`, `NonUnitalRing.IsJacobsonRadicalRing`, and
`YangBaxter.AdjointBrace`). All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.HasRingIdentity`,
  `Papers.arxiv_2106_05149.hasRingIdentity_iff_exists_ring`,
  `Papers.arxiv_2106_05149.IsCommutativeRing`,
  `Papers.arxiv_2106_05149.isCommutativeRing_iff_exists_nonUnitalCommRing`.
- `Papers.arxiv_2106_05149.IsNilpotentElem`, `Papers.arxiv_2106_05149.nonEmptyProd`,
  `Papers.arxiv_2106_05149.IsNilpotentRing`,
  `Papers.arxiv_2106_05149.isNil_of_isNilpotentRing`,
  `Papers.arxiv_2106_05149.exists_isNil_and_not_isNilpotentRing`.
- `Papers.arxiv_2106_05149.strictUpperTri3`, `Matrix.FinSuppMatrix`,
  `Papers.arxiv_2106_05149.StrictUpperFinsupp`, `Papers.arxiv_2106_05149.StrictUpperFinsuppNat`,
  `Papers.arxiv_2106_05149.not_nonUnitalRing_strictUpperFinsuppNat`,
  `Papers.arxiv_2106_05149.isNil_and_not_isNilpotentRing_strictUpperFinsupp_int`.
- `Papers.arxiv_2106_05149.unitizationInrHom`,
  `Papers.arxiv_2106_05149.isJacobsonRadicalRing_iff_unitization_mul_eq_one`,
  `Papers.arxiv_2106_05149.isJacobsonRadicalRing_of_isNil_or_isNilpotentRing`,
  `Papers.arxiv_2106_05149.powerSeriesZeroConst`.
- `Papers.arxiv_2106_05149.adjointMul`, `Papers.arxiv_2106_05149.adjointGroup`,
  `Papers.arxiv_2106_05149.adjointGroup_one_eq_zero`,
  `Papers.arxiv_2106_05149.isJacobsonRadicalRing_iff_adjointGroup`.

## Source correspondence (`main.tex`, lines 64–237)

- Def 1.1.1 (lines 69–80): `NonUnitalRing`, `HasRingIdentity`, `existsUnique_ringIdentity`,
  `hasRingIdentity_iff_exists_ring`, `IsCommutativeRing`,
  `isCommutativeRing_iff_exists_nonUnitalCommRing`.
- Def 1.1.2–1.1.4 (lines 84–94): `IsNilpotentElem`, `isNil_iff_forall_isNilpotentElem`,
  `NonUnitalRing.IsNil`, `nonEmptyProd`, `IsNilpotentRing`.
- Ex 1.1.5 & line 141 (lines 96–141): `strictUpperTri3`, `strictUpperTri3_mul_mul_eq_zero`,
  `isNilpotentRing_strictUpperTri3`, `isNil_strictUpperTri3`, `isNil_of_isNilpotentRing`,
  `exists_isNil_and_not_isNilpotentRing`.
- Ex 1.1.6 (lines 143–145): `Matrix.FinSuppMatrix`, `StrictUpperFinsupp`, `StrictUpperFinsuppNat`,
  `strictUpperE01Nat_no_add_inv`, `not_nonUnitalRing_strictUpperFinsuppNat`,
  `isNil_strictUpperFinsupp`, `not_isNilpotentRing_strictUpperFinsupp`,
  `isNil_and_not_isNilpotentRing_strictUpperFinsupp_int`.
- Def 1.2.1 & line 153 (lines 149–153): `NonUnitalRing.IsJacobsonRadicalRing`,
  `neg_one_add_add_neg_one_mul`, `not_isJacobsonRadicalRing_of_ring`,
  `not_hasRingIdentity_of_isJacobsonRadicalRing`.
- Prop 1.2.2 (lines 155–174): `unitizationInrHom`, `unitizationInrHom_injective`,
  `unitization_one_fst_snd`, `isJacobsonRadicalRing_iff_unitization_mul_eq_one`,
  `isJacobsonRadicalRing_iff_unitization_twoSided`.
- Prop 1.2.3 & Ex 1.2.4 (lines 178–199): `alternatingPowSum`, `alternatingPowSum_quasiInverse`,
  `isJacobsonRadicalRing_of_isNil_or_isNilpotentRing`, `powerSeriesZeroConst`,
  `isJacobsonRadicalRing_powerSeriesZeroConst`, `not_isNil_powerSeriesZeroConst`,
  `not_isNilpotentRing_powerSeriesZeroConst`.
- Def 1.2.5, Lem 1.2.6, Thm 1.2.7 (lines 203–236): `adjointMul`, `adjointMul_zero`,
  `zero_adjointMul`, `adjointMul_assoc`, `existsUnique_adjointMul_inv`,
  `existsUnique_right_adjointMul_inv`, `adjointGroup`, `adjointGroup_one_eq_zero`,
  `isJacobsonRadicalRing_iff_adjointGroup`.

## Formalization notes

- Ex 1.1.6 (line 144) states that finitely supported strictly upper triangular matrices with
  entries in $\mathbb{N}$ form a ring. Entrywise addition over $\mathbb{N}$ lacks additive
  inverses (`strictUpperE01Nat_no_add_inv`, `not_nonUnitalRing_strictUpperFinsuppNat`), yielding
  only a `NonUnitalSemiring` (`StrictUpperFinsuppNat`). Taking entries in $\mathbb{Z}$ (or any
  nontrivial unital ring $A$) gives the nil, non-nilpotent non-unital ring `StrictUpperFinsupp A`.
-/

public section

namespace Papers.arxiv_2106_05149

open NonUnitalRing PaperLib.NonUnitalRing YangBaxter PaperLib.YangBaxter

section RingDefinitions

/-- A multiplicative type $R$ has a **two-sided identity** if there exists $e \in R$ satisfying
$e \cdot a = a$ and $a \cdot e = a$ for all $a \in R$. -/
def HasRingIdentity (R : Type*) [Mul R] : Prop := ∃ e : R, ∀ a : R, e * a = a ∧ a * e = a
theorem hasRingIdentity_def (R : Type*) [Mul R] :
    HasRingIdentity R = (∃ e : R, ∀ a : R, e * a = a ∧ a * e = a) := by rfl
@[simp, grind =] theorem hasRingIdentity_iff (R : Type*) [Mul R] :
    HasRingIdentity R ↔ ∃ e : R, ∀ a : R, e * a = a ∧ a * e = a := Iff.rfl

/-- Any two-sided multiplicative identity on $R$ is unique. -/
theorem existsUnique_ringIdentity {R : Type*} [Mul R] (h : HasRingIdentity R) :
    ∃! e : R, ∀ a : R, e * a = a ∧ a * e = a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he, fun e' he' ↦ ((he e').1).symm.trans (he' e).2⟩

/-- Every unital ring satisfies `HasRingIdentity` via $1$. -/
theorem hasRingIdentity_of_ring (R : Type*) [Ring R] : HasRingIdentity R :=
  ⟨1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩

/-- A non-unital ring $R$ admits a two-sided multiplicative identity if and only if its
`NonUnitalRing` structure extends to a unital `Ring` structure on $R$. -/
theorem hasRingIdentity_iff_exists_ring (R : Type*) [instR : NonUnitalRing R] :
    HasRingIdentity R ↔ ∃ inst : Ring R, inst.toNonUnitalRing = instR := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨{ instR with one := e, one_mul := fun a ↦ (he a).1, mul_one := fun a ↦ (he a).2 }, rfl⟩
  · rintro ⟨inst, hinst⟩
    subst hinst
    exact ⟨@One.one R inst.toOne, fun a ↦
      ⟨@one_mul R inst.toMulOneClass a, @mul_one R inst.toMulOneClass a⟩⟩

/-- A ring or multiplicative structure $R$ is **commutative** if $a \cdot b = b \cdot a$ for all
$a, b \in R$. -/
def IsCommutativeRing (R : Type*) [Mul R] : Prop := ∀ a b : R, a * b = b * a
theorem isCommutativeRing_def (R : Type*) [Mul R] :
    IsCommutativeRing R = (∀ a b : R, a * b = b * a) := by rfl
@[simp, grind =] theorem isCommutativeRing_iff (R : Type*) [Mul R] :
    IsCommutativeRing R ↔ ∀ a b : R, a * b = b * a := Iff.rfl

/-- A non-unital ring $R$ satisfies `IsCommutativeRing` if and only if its `NonUnitalRing`
structure extends to a `NonUnitalCommRing` structure. -/
theorem isCommutativeRing_iff_exists_nonUnitalCommRing (R : Type*) [instR : NonUnitalRing R] :
    IsCommutativeRing R ↔ ∃ inst : NonUnitalCommRing R, inst.toNonUnitalRing = instR := by
  constructor
  · intro h; rw [isCommutativeRing_iff] at h; exact ⟨{ instR with mul_comm := h }, rfl⟩
  · rintro ⟨inst, hinst⟩; subst hinst; rw [isCommutativeRing_iff]
    exact @mul_comm R inst.toCommMagma

end RingDefinitions

section NilAndNilpotent

/-- An element $a$ of a non-unital semiring $R$ is **nilpotent** if some positive power
`Nat.iterate (a * ·) n a` (representing $a^{n+1}$) equals $0$. -/
def IsNilpotentElem {R : Type*} [NonUnitalSemiring R] (a : R) : Prop :=
  ∃ n : ℕ, Nat.iterate (a * ·) n a = 0
theorem isNilpotentElem_def {R : Type*} [NonUnitalSemiring R] :
    IsNilpotentElem (R := R) = fun a ↦ ∃ n : ℕ, Nat.iterate (a * ·) n a = 0 := by rfl
@[simp, grind =] theorem isNilpotentElem_iff {R : Type*} [NonUnitalSemiring R] (a : R) :
    IsNilpotentElem a ↔ ∃ n : ℕ, Nat.iterate (a * ·) n a = 0 := Iff.rfl

/-- In a unital semiring $R$, `Nat.iterate (a * ·) n a` equals $a^{n+1}$. -/
theorem iterate_mul_eq_pow_succ {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    Nat.iterate (a * ·) n a = a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_succ']

/-- Over a nontrivial unital semiring $R$, `IsNilpotentElem a` agrees with `IsNilpotent a`. -/
theorem isNilpotentElem_iff_isNilpotent {R : Type*} [Semiring R] [Nontrivial R] (a : R) :
    IsNilpotentElem a ↔ IsNilpotent a := by
  rw [isNilpotentElem_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by rwa [← iterate_mul_eq_pow_succ]⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  rcases n with _ | n
  · rw [pow_zero] at hn; exact absurd hn one_ne_zero
  · exact ⟨n, by rwa [iterate_mul_eq_pow_succ]⟩

/-- A non-unital ring $R$ is nil (`NonUnitalRing.IsNil R`) iff every element is nilpotent. -/
theorem isNil_iff_forall_isNilpotentElem (R : Type*) [NonUnitalRing R] :
    IsNil R ↔ ∀ a : R, IsNilpotentElem a := by rw [isNil_iff]; simp [isNilpotentElem_iff]

/-- Right-associated non-empty product $f(0) \cdot (f(1) \cdots f(n))$ of `f : Fin (n + 1) → R`. -/
def nonEmptyProd {R : Type*} [Mul R] : ∀ {n : ℕ}, (Fin (n + 1) → R) → R
  | 0, f => f 0
  | _ + 1, f => f 0 * nonEmptyProd (fun i ↦ f i.succ)

@[simp, grind =] theorem nonEmptyProd_zero {R : Type*} [Mul R] (f : Fin 1 → R) :
    nonEmptyProd f = f 0 := by rfl
@[simp, grind =] theorem nonEmptyProd_succ {R : Type*} [Mul R] {n : ℕ} (f : Fin (n + 2) → R) :
    nonEmptyProd f = f 0 * nonEmptyProd (fun i ↦ f i.succ) := by rfl
@[simp] theorem nonEmptyProd_const {R : Type*} [Mul R] (n : ℕ) (a : R) :
    nonEmptyProd (fun _ : Fin (n + 1) ↦ a) = Nat.iterate (a * ·) n a := by
  induction n with
  | zero => exact nonEmptyProd_zero _
  | succ _ ih => rw [nonEmptyProd_succ, ih, Function.iterate_succ_apply']

/-- In a monoid $R$, `nonEmptyProd f` agrees with `(List.ofFn f).prod`. -/
theorem nonEmptyProd_eq_list_prod {R : Type*} [Monoid R] {n : ℕ} (f : Fin (n + 1) → R) :
    nonEmptyProd f = (List.ofFn f).prod := by
  induction n with
  | zero => simp [nonEmptyProd_zero]
  | succ n ih =>
    rw [nonEmptyProd_succ, ih (fun i ↦ f i.succ)]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]

/-- A non-unital semiring $R$ is a **nilpotent ring** if there exists $n \in \mathbb{N}$ such that
every product of $n + 1$ elements of $R$ equals $0$. -/
def IsNilpotentRing (R : Type*) [NonUnitalSemiring R] : Prop :=
  ∃ n : ℕ, ∀ f : Fin (n + 1) → R, nonEmptyProd f = 0
theorem isNilpotentRing_def (R : Type*) [NonUnitalSemiring R] :
    IsNilpotentRing R = (∃ n : ℕ, ∀ f : Fin (n + 1) → R, nonEmptyProd f = 0) := by rfl
@[simp, grind =] theorem isNilpotentRing_iff (R : Type*) [NonUnitalSemiring R] :
    IsNilpotentRing R ↔ ∃ n : ℕ, ∀ f : Fin (n + 1) → R, nonEmptyProd f = 0 := Iff.rfl

/-- In any nilpotent non-unital semiring, every element is nilpotent. -/
theorem isNilpotentElem_of_isNilpotentRing {R : Type*} [NonUnitalSemiring R]
    (h : IsNilpotentRing R) (a : R) : IsNilpotentElem a := by
  rw [isNilpotentRing_iff] at h; obtain ⟨n, hn⟩ := h
  exact (isNilpotentElem_iff a).mpr ⟨n, by simpa only [nonEmptyProd_const] using hn (fun _ ↦ a)⟩

/-- Every nilpotent non-unital ring is a nil ring. -/
theorem isNil_of_isNilpotentRing {R : Type*} [NonUnitalRing R] (h : IsNilpotentRing R) :
    IsNil R := (isNil_iff_forall_isNilpotentElem R).mpr (isNilpotentElem_of_isNilpotentRing h)

end NilAndNilpotent

section StrictUpperTri3

/-- The non-unital subring of strictly upper triangular $3 \times 3$ matrices over a ring $F$. -/
def strictUpperTri3 (F : Type*) [Ring F] : NonUnitalSubring (Matrix (Fin 3) (Fin 3) F) where
  carrier := {A | ∀ i j : Fin 3, j ≤ i → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  neg_mem' {A} hA i j hij := by simp [hA i j hij]
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k j (le_trans hij (le_of_lt hik)), mul_zero]

@[simp, grind =] theorem mem_strictUpperTri3_iff {F : Type*} [Ring F]
    {A : Matrix (Fin 3) (Fin 3) F} :
    A ∈ strictUpperTri3 F ↔ ∀ i j : Fin 3, j ≤ i → A i j = 0 := Iff.rfl

/-- Every product of three strictly upper triangular $3 \times 3$ matrices vanishes. -/
theorem strictUpperTri3_mul_mul_eq_zero {F : Type*} [Ring F] (A B C : strictUpperTri3 F) :
    A * (B * C) = 0 := by
  apply Subtype.ext; ext i j
  change (A.1 * (B.1 * C.1)) i j = 0
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hki : k ≤ i
  · rw [A.2 i k hki, zero_mul]
  · by_cases hlk : l ≤ k
    · rw [B.2 k l hlk, zero_mul, mul_zero]
    · rw [C.2 l j (by omega), mul_zero, mul_zero]

/-- Strictly upper triangular $3 \times 3$ matrices over a field $F$ form a nilpotent ring. -/
theorem isNilpotentRing_strictUpperTri3 (F : Type*) [Field F] :
    IsNilpotentRing (strictUpperTri3 F) := by
  rw [isNilpotentRing_iff]
  refine ⟨2, fun f ↦ ?_⟩
  rw [nonEmptyProd_succ, nonEmptyProd_succ, nonEmptyProd_zero]
  exact strictUpperTri3_mul_mul_eq_zero (f 0) (f 1) (f 2)

/-- Strictly upper triangular $3 \times 3$ matrices over a field $F$ form a nil ring. -/
theorem isNil_strictUpperTri3 (F : Type*) [Field F] : IsNil (strictUpperTri3 F) :=
  isNil_of_isNilpotentRing (isNilpotentRing_strictUpperTri3 F)

/-- Strictly upper triangular $3 \times 3$ matrices over a field $F$ form a Jacobson radical
ring. -/
theorem isJacobsonRadicalRing_strictUpperTri3 (F : Type*) [Field F] :
    IsJacobsonRadicalRing (strictUpperTri3 F) :=
  IsJacobsonRadicalRing.of_isNil (isNil_strictUpperTri3 F)

end StrictUpperTri3

section StrictUpperFinsuppMatrices

/-- Non-unital subsemiring of finitely supported strictly upper triangular
$\mathbb{N} \times \mathbb{N}$ matrices over a non-unital semiring $A$. -/
noncomputable def strictUpperSubsemiring (A : Type*) [NonUnitalSemiring A] :
    NonUnitalSubsemiring (Matrix.FinSuppMatrix ℕ A) where
  carrier := {M | ∀ i j : ℕ, j ≤ i → M.entry i j = 0}
  zero_mem' _ _ _ := by simp
  add_mem' {M N} hM hN i j hij := by simp [hM i j hij, hN i j hij]
  mul_mem' {M N} hM hN i j hij := by
    rw [Matrix.FinSuppMatrix.entry_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt k i with hki | hik
    · rw [hM i k hki, zero_mul]
    · rw [hN k j (le_trans hij (le_of_lt hik)), mul_zero]

/-- Non-unital subring of finitely supported strictly upper triangular
$\mathbb{N} \times \mathbb{N}$ matrices over a non-unital ring $A$. -/
noncomputable def strictUpperFinsupp (A : Type*) [NonUnitalRing A] :
    NonUnitalSubring (Matrix.FinSuppMatrix ℕ A) where
  toNonUnitalSubsemiring := strictUpperSubsemiring A
  neg_mem' {M} hM i j hij := by
    change (-M).entry i j = 0; simp [hM i j hij]

/-- Type of finitely supported strictly upper triangular $\mathbb{N} \times \mathbb{N}$ matrices
over a non-unital ring $A$. -/
abbrev StrictUpperFinsupp (A : Type*) [NonUnitalRing A] : Type _ := strictUpperFinsupp A

/-- Type of finitely supported strictly upper triangular $\mathbb{N} \times \mathbb{N}$ matrices
with $\mathbb{N}$-valued entries (literal semiring carrier). -/
abbrev StrictUpperFinsuppNat : Type := strictUpperSubsemiring ℕ

private theorem isNilpotentElem_of_strictUpperSub {A : Type*} [NonUnitalSemiring A]
    {S : Type*} [SetLike S (Matrix.FinSuppMatrix ℕ A)]
    [NonUnitalSubsemiringClass S (Matrix.FinSuppMatrix ℕ A)]
    {s : S} (hs : ∀ M ∈ s, ∀ i j : ℕ, j ≤ i → M.entry i j = 0) (M : s) :
    IsNilpotentElem M := by
  have hM := hs M.1 M.2; set B := M.1.toFinsupp.support.sup Prod.snd
  have hshift : ∀ m i j : ℕ,
      (Nat.iterate (M.1 * ·) m M.1).entry i j ≠ 0 → i + m < j ∧ j ≤ B := by
    intro m; induction m with
    | zero =>
      intro i j hij
      exact ⟨by by_contra hle; exact hij (hM i j (by omega)),
        Finset.le_sup (f := Prod.snd)
          (Finsupp.mem_support_iff.mpr (by simpa [Matrix.FinSuppMatrix.entry_def] using hij))⟩
    | succ m ih =>
      intro i j hij
      rw [Function.iterate_succ_apply', Matrix.FinSuppMatrix.entry_mul] at hij
      obtain ⟨k, _, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have hik : i < k := by by_contra hle; exact hknz (by rw [hM i k (by omega), zero_mul])
      obtain ⟨hkj, hjB⟩ := ih k j fun h0 ↦ hknz (by rw [h0, mul_zero]); exact ⟨by omega, hjB⟩
  have hcoe : ∀ k, (Nat.iterate (M * ·) k M).1 = Nat.iterate (M.1 * ·) k M.1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  rw [isNilpotentElem_iff]; refine ⟨B, Subtype.ext ?_⟩; rw [hcoe]; ext i j
  rw [ZeroMemClass.coe_zero, Matrix.FinSuppMatrix.entry_zero]
  by_contra hij; obtain ⟨h1, h2⟩ := hshift B i j hij; omega

private theorem not_isNilpotentRing_of_strictUpperSub {A : Type*} [Semiring A] [Nontrivial A]
    {S : Type*} [SetLike S (Matrix.FinSuppMatrix ℕ A)]
    [NonUnitalSubsemiringClass S (Matrix.FinSuppMatrix ℕ A)]
    {s : S} (helem : ∀ i j : ℕ, i < j → Matrix.FinSuppMatrix.single i j (1 : A) ∈ s) :
    ¬ IsNilpotentRing s := by
  rw [isNilpotentRing_iff]; rintro ⟨n, hn⟩
  let E : ℕ → s := fun k ↦
    ⟨Matrix.FinSuppMatrix.single k (k + 1) (1 : A), helem k (k + 1) (Nat.lt_succ_self k)⟩
  have hstep : ∀ k m : ℕ, (nonEmptyProd (fun t : Fin (k + 1) ↦ E (m + t.1))).1 =
      Matrix.FinSuppMatrix.single m (m + k + 1) (1 : A) := by
    intro k; induction k with
    | zero => intro m; rw [nonEmptyProd_zero]; simp [E]
    | succ k ih =>
      intro m; rw [nonEmptyProd_succ]
      change (E (m + 0)).1 * (nonEmptyProd fun t : Fin (k + 1) ↦ E (m + t.succ.1)).1 = _
      have hsub : (fun t : Fin (k + 1) ↦ E (m + t.succ.1)) =
          fun t : Fin (k + 1) ↦ E ((m + 1) + t.1) := by
        ext1 t; congr 1; simp only [Fin.val_succ]; omega
      rw [hsub, ih (m + 1), Nat.add_zero]
      change Matrix.FinSuppMatrix.single m (m + 1) (1 : A) * _ = _
      rw [Matrix.FinSuppMatrix.single_mul_single_same, one_mul]; congr 1; omega
  have hval := congrArg (fun M : s ↦ M.1.entry 0 (n + 1)) (hn fun t ↦ E t.1)
  have hprod := hstep n 0; simp only [Nat.zero_add] at hprod
  rw [ZeroMemClass.coe_zero, Matrix.FinSuppMatrix.entry_zero] at hval
  rw [hprod, Matrix.FinSuppMatrix.entry_single_same] at hval; exact one_ne_zero hval

/-- If $i < j$, then the elementary matrix $E_{i, j}$ is strictly upper triangular. -/
theorem elem_strictUpper {A : Type*} [Semiring A] {i j : ℕ} (hij : i < j) :
    ∀ a b : ℕ, b ≤ a → (Matrix.FinSuppMatrix.single i j (1 : A)).entry a b = 0 := by
  intro a b hle
  rw [Matrix.FinSuppMatrix.entry_single]
  split_ifs with h
  · exfalso; obtain ⟨rfl, rfl⟩ := h; omega
  · rfl

/-- `StrictUpperFinsupp A` is a nil ring for any non-unital ring $A$. -/
theorem isNil_strictUpperFinsupp (A : Type*) [NonUnitalRing A] : IsNil (StrictUpperFinsupp A) :=
  (isNil_iff_forall_isNilpotentElem _).mpr (isNilpotentElem_of_strictUpperSub fun _ hM ↦ hM)

/-- `StrictUpperFinsupp A` is a Jacobson radical ring for any non-unital ring $A$. -/
theorem isJacobsonRadicalRing_strictUpperFinsupp (A : Type*) [NonUnitalRing A] :
    IsJacobsonRadicalRing (StrictUpperFinsupp A) :=
  IsJacobsonRadicalRing.of_isNil (isNil_strictUpperFinsupp A)

/-- Over any nontrivial unital ring $A$, `StrictUpperFinsupp A` is not a nilpotent ring. -/
theorem not_isNilpotentRing_strictUpperFinsupp (A : Type*) [Ring A] [Nontrivial A] :
    ¬ IsNilpotentRing (StrictUpperFinsupp A) :=
  not_isNilpotentRing_of_strictUpperSub fun _ _ hij ↦ elem_strictUpper hij

/-- Over $\mathbb{Z}$, `StrictUpperFinsupp ℤ` is a nil ring that is not a nilpotent ring. -/
theorem isNil_and_not_isNilpotentRing_strictUpperFinsupp_int :
    IsNil (StrictUpperFinsupp ℤ) ∧ ¬ IsNilpotentRing (StrictUpperFinsupp ℤ) :=
  ⟨isNil_strictUpperFinsupp ℤ, not_isNilpotentRing_strictUpperFinsupp ℤ⟩

/-- Not every nil ring is a nilpotent ring. -/
theorem exists_isNil_and_not_isNilpotentRing :
    ∃ (R : Type) (inst : NonUnitalRing R), @IsNil R inst ∧ ¬ @IsNilpotentRing R _ :=
  ⟨StrictUpperFinsupp ℤ, inferInstance, isNil_strictUpperFinsupp ℤ,
    not_isNilpotentRing_strictUpperFinsupp ℤ⟩

/-- Every element of `StrictUpperFinsuppNat` is nilpotent. -/
theorem isNil_strictUpperFinsuppNat : ∀ M : StrictUpperFinsuppNat, IsNilpotentElem M :=
  isNilpotentElem_of_strictUpperSub fun _ hM ↦ hM

/-- `StrictUpperFinsuppNat` is not a nilpotent non-unital semiring. -/
theorem not_isNilpotentRing_strictUpperFinsuppNat : ¬ IsNilpotentRing StrictUpperFinsuppNat :=
  not_isNilpotentRing_of_strictUpperSub fun _ _ hij ↦ elem_strictUpper hij

/-- Elementary matrix $E_{0, 1}$ in `StrictUpperFinsuppNat`. -/
noncomputable def strictUpperE01Nat : StrictUpperFinsuppNat :=
  ⟨Matrix.FinSuppMatrix.single 0 1 (1 : ℕ), elem_strictUpper zero_lt_one⟩

/-- The element $E_{0, 1}$ of `StrictUpperFinsuppNat` admits no additive inverse. -/
theorem strictUpperE01Nat_no_add_inv :
    ∀ x : StrictUpperFinsuppNat, strictUpperE01Nat + x ≠ 0 := by
  intro x hx
  have h01 := congrArg (fun M : StrictUpperFinsuppNat ↦ M.1.entry 0 1) hx
  change (Matrix.FinSuppMatrix.single 0 1 (1 : ℕ)).entry 0 1 + x.1.entry 0 1 = 0 at h01
  simp only [Matrix.FinSuppMatrix.entry_single_same] at h01; omega

/-- No `NonUnitalRing` structure on `StrictUpperFinsuppNat` is compatible with entrywise addition
on the underlying `Matrix.FinSuppMatrix ℕ ℕ`. -/
theorem not_nonUnitalRing_strictUpperFinsuppNat :
    ∀ inst : NonUnitalRing StrictUpperFinsuppNat,
      ¬ ∀ a b : StrictUpperFinsuppNat,
        (@HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd) a b).1 = a.1 + b.1 := by
  intro inst hadd
  have h1 := congrArg (fun M : Matrix.FinSuppMatrix ℕ ℕ ↦ M.entry 0 1)
    (congrArg Subtype.val (inst.add_zero strictUpperE01Nat))
  rw [hadd, Matrix.FinSuppMatrix.entry_add] at h1
  have hz : (@Zero.zero _ inst.toZero).1.entry 0 1 = 0 := Nat.add_left_cancel h1
  have hinv := congrArg (fun M : Matrix.FinSuppMatrix ℕ ℕ ↦ M.entry 0 1)
    (congrArg Subtype.val (inst.neg_add_cancel strictUpperE01Nat))
  rw [inst.add_comm, hadd, Matrix.FinSuppMatrix.entry_add] at hinv
  change (Matrix.FinSuppMatrix.single 0 1 (1 : ℕ)).entry 0 1 +
      (@Neg.neg _ inst.toNeg strictUpperE01Nat).1.entry 0 1 =
      (@Zero.zero _ inst.toZero).1.entry 0 1 at hinv
  rw [Matrix.FinSuppMatrix.entry_single_same, hz] at hinv; omega

end StrictUpperFinsuppMatrices

section JacobsonRadicalAndUnitization

/-- In any unital ring $R$, $-1 + b + (-1) \cdot b = -1$ for all $b \in R$. -/
theorem neg_one_add_add_neg_one_mul {R : Type*} [Ring R] (b : R) :
    (-1 : R) + b + (-1) * b = -1 := by rw [neg_one_mul]; abel

/-- No nontrivial non-unital ring admitting a two-sided multiplicative identity is a Jacobson
radical ring. -/
theorem not_hasRingIdentity_of_isJacobsonRadicalRing {R : Type*} [NonUnitalRing R] [Nontrivial R]
    (hR : IsJacobsonRadicalRing R) : ¬ HasRingIdentity R := by
  intro hid; obtain ⟨inst, hinst⟩ := (hasRingIdentity_iff_exists_ring R).mp hid
  have hJ : @IsJacobsonRadicalRing R inst.toNonUnitalRing := by rwa [hinst]
  exact @not_isJacobsonRadicalRing_of_ring R inst ‹Nontrivial R› hJ

/-- The canonical injective non-unital ring homomorphism $a \mapsto (0, a)$ embedding $R$ into its
external unitization `Unitization ℤ R`. -/
def unitizationInrHom (R : Type*) [NonUnitalRing R] : R →ₙ+* Unitization ℤ R :=
  (Unitization.inrNonUnitalAlgHom ℤ R : R →ₙ+* Unitization ℤ R)
theorem unitizationInrHom_def (R : Type*) [NonUnitalRing R] :
    unitizationInrHom R = (Unitization.inrNonUnitalAlgHom ℤ R : R →ₙ+* Unitization ℤ R) := by rfl
@[simp, grind =] theorem unitizationInrHom_apply {R : Type*} [NonUnitalRing R] (a : R) :
    unitizationInrHom R a = (a : Unitization ℤ R) := by rfl

/-- The natural embedding `unitizationInrHom R : R →ₙ+* Unitization ℤ R` is injective. -/
theorem unitizationInrHom_injective (R : Type*) [NonUnitalRing R] :
    Function.Injective (unitizationInrHom R) := by
  intro a b hab; rw [unitizationInrHom_apply, unitizationInrHom_apply] at hab
  exact Unitization.inr_injective hab

/-- In `Unitization ℤ R`, the multiplicative identity $1$ has components $(1, 0)$. -/
theorem unitization_one_fst_snd (R : Type*) [NonUnitalRing R] :
    (1 : Unitization ℤ R).fst = 1 ∧ (1 : Unitization ℤ R).snd = 0 :=
  ⟨Unitization.fst_one, Unitization.snd_one⟩

/-- A non-unital ring $R$ is Jacobson radical if and only if for every $a \in R$ there exists
$b \in R$ such that $(1 + a)(1 + b) = 1$ in `Unitization ℤ R`. -/
theorem isJacobsonRadicalRing_iff_unitization_mul_eq_one (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔
      ∀ a : R, ∃ b : R, (1 + (a : Unitization ℤ R)) * (1 + (b : Unitization ℤ R)) = 1 := by
  constructor
  · intro hR a
    obtain ⟨b, hb, _⟩ := (isJacobsonRadicalRing_iff_unitization R).mp hR a
    exact ⟨b, hb⟩
  · intro h; rw [isJacobsonRadicalRing_iff]; intro a; obtain ⟨b, hb⟩ := h a
    have hs := congrArg (fun x : Unitization ℤ R ↦ x.snd) hb
    simp only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one,
      Unitization.fst_inr, add_zero, Unitization.snd_add, Unitization.snd_one,
      Unitization.snd_inr, zero_add, one_smul] at hs
    exact ⟨b, by rwa [add_comm b a] at hs⟩

/-- Two-sided inverse form of the unitization characterization of Jacobson radical rings. -/
theorem isJacobsonRadicalRing_iff_unitization_twoSided (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔
      ∀ a : R, ∃ b : R,
        (1 + (a : Unitization ℤ R)) * (1 + (b : Unitization ℤ R)) = 1 ∧
        (1 + (b : Unitization ℤ R)) * (1 + (a : Unitization ℤ R)) = 1 :=
  isJacobsonRadicalRing_iff_unitization R

/-- Finite alternating power sum $\sum_{k=0}^{N-1} (-1)^{k+1} a^{k+1}$ in a non-unital ring $R$. -/
def alternatingPowSum {R : Type*} [NonUnitalRing R] (a : R) (N : ℕ) : R :=
  ∑ k ∈ Finset.range N, ((-1 : ℤ) ^ (k + 1)) • Nat.iterate (a * ·) k a
theorem alternatingPowSum_def {R : Type*} [NonUnitalRing R] :
    alternatingPowSum (R := R) =
      fun a N ↦ ∑ k ∈ Finset.range N, ((-1 : ℤ) ^ (k + 1)) • Nat.iterate (a * ·) k a := by rfl
@[simp, grind =] theorem alternatingPowSum_apply {R : Type*} [NonUnitalRing R] (a : R) (N : ℕ) :
    alternatingPowSum a N =
      ∑ k ∈ Finset.range N, ((-1 : ℤ) ^ (k + 1)) • Nat.iterate (a * ·) k a := by rfl

/-- Telescoping identity $a + b + a b = (-1)^N a^{N+1}$ for $b = \mathrm{alternatingPowSum}(a, N)$,
so $a + b + a b = 0$ whenever `Nat.iterate (a * ·) N a = 0`. -/
theorem alternatingPowSum_quasiInverse {R : Type*} [NonUnitalRing R] (a : R) (N : ℕ) :
    a + alternatingPowSum a N + a * alternatingPowSum a N =
      ((-1 : ℤ) ^ N) • Nat.iterate (a * ·) N a := by
  induction N with
  | zero => simp [alternatingPowSum_apply]
  | succ N ih =>
    rw [alternatingPowSum_apply, Finset.sum_range_succ, ← alternatingPowSum_apply, mul_add,
      mul_smul_comm, ← Function.iterate_succ_apply' (a * ·) N a]
    calc
      a + (alternatingPowSum a N + (-1 : ℤ) ^ (N + 1) • (a * ·)^[N] a) +
          (a * alternatingPowSum a N + (-1 : ℤ) ^ (N + 1) • (a * ·)^[N + 1] a)
        = (a + alternatingPowSum a N + a * alternatingPowSum a N) +
            (-1 : ℤ) ^ (N + 1) • (a * ·)^[N] a +
            (-1 : ℤ) ^ (N + 1) • (a * ·)^[N + 1] a := by abel
      _ = ((-1 : ℤ) ^ N + (-1 : ℤ) ^ (N + 1)) • (a * ·)^[N] a +
            (-1 : ℤ) ^ (N + 1) • (a * ·)^[N + 1] a := by rw [ih, add_zsmul]
      _ = (-1 : ℤ) ^ (N + 1) • (a * ·)^[N + 1] a := by
            have hz : (-1 : ℤ) ^ N + (-1 : ℤ) ^ (N + 1) = 0 := by ring
            rw [hz, zero_zsmul, zero_add]

/-- Every nilpotent non-unital ring is a Jacobson radical ring. -/
theorem isJacobsonRadicalRing_of_isNilpotentRing {R : Type*} [NonUnitalRing R]
    (h : IsNilpotentRing R) : IsJacobsonRadicalRing R :=
  IsJacobsonRadicalRing.of_isNil (isNil_of_isNilpotentRing h)

/-- If $R$ is either a nil ring or a nilpotent ring, then $R$ is a Jacobson radical ring. -/
theorem isJacobsonRadicalRing_of_isNil_or_isNilpotentRing {R : Type*} [NonUnitalRing R]
    (h : IsNil R ∨ IsNilpotentRing R) : IsJacobsonRadicalRing R :=
  h.elim IsJacobsonRadicalRing.of_isNil isJacobsonRadicalRing_of_isNilpotentRing

/-- The non-unital subring of formal power series over $\mathbb{R}$ with zero constant term. -/
noncomputable def powerSeriesZeroConst : NonUnitalSubring (PowerSeries ℝ) where
  carrier := {f : PowerSeries ℝ | PowerSeries.constantCoeff f = 0}
  zero_mem' := PowerSeries.constantCoeff_zero
  add_mem' {f g} hf hg := by rw [Set.mem_ofPred_eq] at hf hg ⊢; rw [map_add, hf, hg, add_zero]
  neg_mem' {f} hf := by rw [Set.mem_ofPred_eq] at hf ⊢; rw [map_neg, hf, neg_zero]
  mul_mem' {f g} hf hg := by rw [Set.mem_ofPred_eq] at hf hg ⊢; rw [map_mul, hf, hg, mul_zero]

/-- Formal power series over $\mathbb{R}$ with zero constant term form a Jacobson radical ring. -/
theorem isJacobsonRadicalRing_powerSeriesZeroConst :
    IsJacobsonRadicalRing powerSeriesZeroConst := by
  rw [isJacobsonRadicalRing_iff]; intro f
  have hf : PowerSeries.constantCoeff f.1 = 0 := f.2
  have hne : PowerSeries.constantCoeff (1 + f.1) ≠ 0 := by
    rw [map_add, map_one, hf, add_zero]; exact one_ne_zero
  have hg : (1 + f.1)⁻¹ - 1 ∈ powerSeriesZeroConst := by
    change PowerSeries.constantCoeff ((1 + f.1)⁻¹ - 1) = 0
    rw [map_sub, map_one, PowerSeries.constantCoeff_inv, map_add, map_one, hf, add_zero,
      inv_one, sub_self]
  refine ⟨⟨(1 + f.1)⁻¹ - 1, hg⟩, Subtype.ext ?_⟩
  change f.1 + ((1 + f.1)⁻¹ - 1) + f.1 * ((1 + f.1)⁻¹ - 1) = 0
  calc f.1 + ((1 + f.1)⁻¹ - 1) + f.1 * ((1 + f.1)⁻¹ - 1) = (1 + f.1) * (1 + f.1)⁻¹ - 1 := by ring
    _ = 0 := by rw [PowerSeries.mul_inv_cancel (1 + f.1) hne, sub_self]

/-- `powerSeriesZeroConst` is not a nil ring, witnessed by $X \in \mathbb{R}[\![X]\!]$. -/
theorem not_isNil_powerSeriesZeroConst : ¬ IsNil powerSeriesZeroConst := by
  rw [isNil_iff]; intro h
  let xElt : powerSeriesZeroConst := ⟨PowerSeries.X, PowerSeries.constantCoeff_X⟩
  obtain ⟨n, hn⟩ := h xElt
  have hpow : ∀ k : ℕ, (Nat.iterate (xElt * ·) k xElt).1 = PowerSeries.X ^ (k + 1) := by
    intro k; induction k with
    | zero => simp [xElt]
    | succ k ih => rw [Function.iterate_succ_apply']; change xElt.1 * _ = _; rw [ih, ← pow_succ']
  have hc := congrArg (PowerSeries.coeff (n + 1)) (show PowerSeries.X ^ (n + 1) = 0 by
    rw [← hpow n, hn]; rfl)
  rw [PowerSeries.coeff_X_pow_self, map_zero] at hc; exact one_ne_zero hc

/-- `powerSeriesZeroConst` is not a nilpotent ring. -/
theorem not_isNilpotentRing_powerSeriesZeroConst : ¬ IsNilpotentRing powerSeriesZeroConst :=
  fun h ↦ not_isNil_powerSeriesZeroConst (isNil_of_isNilpotentRing h)

end JacobsonRadicalAndUnitization

section AdjointGroup

/-- The **adjoint multiplication** (circle operation) $a \circ b := a + b + a \cdot b$ on $R$. -/
def adjointMul {R : Type*} [Add R] [Mul R] (a b : R) : R := a + b + a * b
theorem adjointMul_def {R : Type*} [Add R] [Mul R] :
    adjointMul (R := R) = fun a b ↦ a + b + a * b := by rfl
@[grind =] theorem adjointMul_apply {R : Type*} [Add R] [Mul R] (a b : R) :
    adjointMul a b = a + b + a * b := by rfl
@[simp, grind =] theorem adjointMul_zero {R : Type*} [NonUnitalNonAssocSemiring R] (a : R) :
    adjointMul a 0 = a := by rw [adjointMul_apply, add_zero, mul_zero, add_zero]
@[simp, grind =] theorem zero_adjointMul {R : Type*} [NonUnitalNonAssocSemiring R] (a : R) :
    adjointMul 0 a = a := by rw [adjointMul_apply, zero_add, zero_mul, add_zero]

/-- Associativity of the adjoint multiplication on any non-unital semiring. -/
theorem adjointMul_assoc {R : Type*} [NonUnitalSemiring R] (a b c : R) :
    adjointMul (adjointMul a b) c = adjointMul a (adjointMul b c) := by
  simp only [adjointMul_apply, left_distrib, right_distrib, mul_assoc]; abel

/-- Characterization of Jacobson radical rings in terms of `adjointMul`. -/
theorem isJacobsonRadicalRing_iff_forall_adjointMul (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔ ∀ a : R, ∃ b : R, adjointMul a b = 0 := by
  rw [isJacobsonRadicalRing_iff]; simp [adjointMul_apply]

/-- Unique two-sided adjoint inverse in a Jacobson radical ring. -/
theorem existsUnique_adjointMul_inv {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R)
    (a : R) : ∃! b : R, adjointMul a b = 0 ∧ adjointMul b a = 0 := by
  simpa only [adjointMul_apply] using existsUnique_adjoint_inv hR a

/-- Unique one-sided right adjoint inverse in a Jacobson radical ring. -/
theorem existsUnique_right_adjointMul_inv {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) (a : R) : ∃! b : R, adjointMul a b = 0 := by
  refine ⟨adjointInv hR a, by dsimp only; rw [adjointMul_apply]; exact add_adjointInv_add_mul hR a,
    fun b hb ↦ ?_⟩
  calc
    b = adjointMul (adjointMul (adjointInv hR a) a) b := by
      rw [adjointMul_apply (adjointInv hR a) a, adjointInv_add_add_mul hR a, zero_adjointMul]
    _ = adjointMul (adjointInv hR a) (adjointMul a b) := adjointMul_assoc _ _ _
    _ = adjointInv hR a := by rw [hb, adjointMul_zero]

@[simp, grind =] theorem adjointMul_adjointInv {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) (a : R) : adjointMul a (adjointInv hR a) = 0 := by
  rw [adjointMul_apply]; exact add_adjointInv_add_mul hR a

@[simp, grind =] theorem adjointInv_adjointMul {R : Type*} [NonUnitalRing R]
    (hR : IsJacobsonRadicalRing R) (a : R) : adjointMul (adjointInv hR a) a = 0 := by
  rw [adjointMul_apply]; exact adjointInv_add_add_mul hR a

/-- The **adjoint group** $(R, \circ)$ of a Jacobson radical ring $R$, with identity $0$,
multiplication `adjointMul`, and inverse `adjointInv hR`. -/
@[instance_reducible]
noncomputable def adjointGroup {R : Type*} [NonUnitalRing R] (hR : IsJacobsonRadicalRing R) :
    Group R where
  one := 0; mul := adjointMul; inv := adjointInv hR; mul_assoc := adjointMul_assoc
  one_mul := zero_adjointMul; mul_one := adjointMul_zero; inv_mul_cancel := adjointInv_adjointMul hR

/-- Multiplication in `AdjointBrace R` agrees on the underlying ring with `adjointMul`. -/
theorem adjointBrace_mul_toRing {R : Type*} [NonUnitalRing R] [Fact (IsJacobsonRadicalRing R)]
    (x y : AdjointBrace R) : (x * y).toRing = adjointMul x.toRing y.toRing := by
  rw [adjointMul_apply]; exact AdjointBrace.toRing_mul x y

/-- In any group structure on $R$ whose multiplication is `adjointMul`, the group identity
automatically equals $0$. -/
theorem adjointGroup_one_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R] (inst : Group R)
    (hmul : ∀ a b : R, @HMul.hMul R R R (@instHMul R inst.toMul) a b = adjointMul a b) :
    @One.one R inst.toOne = 0 := by
  let e : R := @One.one R inst.toOne
  have he0 : @HMul.hMul R R R (@instHMul R inst.toMul) e 0 = e := by
    rw [hmul e 0, adjointMul_zero]
  have hee : @HMul.hMul R R R (@instHMul R inst.toMul) e e = e := @mul_one R inst.toMulOneClass e
  calc
    e = @HMul.hMul R R R (@instHMul R inst.toMul) (@Inv.inv R inst.toInv e)
          (@HMul.hMul R R R (@instHMul R inst.toMul) e e) :=
        (@inv_mul_cancel_left R inst e e).symm
    _ = @HMul.hMul R R R (@instHMul R inst.toMul) (@Inv.inv R inst.toInv e)
          (@HMul.hMul R R R (@instHMul R inst.toMul) e 0) := by rw [hee, he0]
    _ = 0 := @inv_mul_cancel_left R inst e 0

/-- A non-unital ring $R$ is a Jacobson radical ring if and only if $(R, \circ)$ is a group under
`adjointMul`. -/
theorem isJacobsonRadicalRing_iff_adjointGroup (R : Type*) [NonUnitalRing R] :
    IsJacobsonRadicalRing R ↔
      ∃ inst : Group R,
        ∀ a b : R, @HMul.hMul R R R (@instHMul R inst.toMul) a b = adjointMul a b := by
  refine ⟨fun hR ↦ ⟨adjointGroup hR, fun _ _ ↦ adjointMul_apply _ _ |>.symm⟩, ?_⟩
  rintro ⟨inst, hmul⟩
  have hone : @One.one R inst.toOne = 0 := adjointGroup_one_eq_zero inst hmul
  rw [isJacobsonRadicalRing_iff_forall_adjointMul]
  intro a; refine ⟨@Inv.inv R inst.toInv a, ?_⟩
  rw [← hmul a (@Inv.inv R inst.toInv a)]
  exact (@mul_inv_cancel R inst a).trans hone

end AdjointGroup

end Papers.arxiv_2106_05149
