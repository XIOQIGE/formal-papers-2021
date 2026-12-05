module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2102_03181.Semigroups

/-!
# Counterexample to Free-Semigroup Automorphism Dichotomy Without a Rank-`≥ 2` Object

This module formalizes a concrete counterexample on the single-object full subcategory
`C = {FreeSemigroup PUnit}` of `SEM` showing that the dichotomy in the first example of Grigori
Zhitomirski's *On automorphisms of categories* (`arXiv:2102.03181v1`, `\begin{examples*}` item 1,
`main.tex:530–540`) fails when `C` contains a monogenic free semigroup `A₀` but no free semigroup
of rank at least `2`.

## Main declarations

- `Papers.«arxiv-2102.03181».swap23`: prime-exponent transposition `2 ↔ 3` on `ℕ`.
- `Papers.«arxiv-2102.03181».monogenicSemigroupProp`,
  `Papers.«arxiv-2102.03181».monogenicBase`,
  `Papers.«arxiv-2102.03181».monogenicBase_isFreeBasis`,
  `Papers.«arxiv-2102.03181».monogenicSemigroup_no_rank2`: the full subcategory
  `{FreeSemigroup PUnit}` of `SEM`, satisfying `(1Q)` and `(2Q)` while containing no rank-`≥ 2`
  free semigroup.
- `Papers.«arxiv-2102.03181».primeSwapAut`: involutive automorphism of `{FreeSemigroup PUnit}`
  swapping prime multipliers `2 ↔ 3` on endomorphisms.
- `Papers.«arxiv-2102.03181».primeSwapAut_not_inner`,
  `Papers.«arxiv-2102.03181».primeSwapAut_mainFunc_not_hom_not_antiHom`,
  `Papers.«arxiv-2102.03181».primeSwapAut_no_natural_iso_or_antiIso`: proofs that
  `primeSwapAut` is not inner, its `freeMainFunc` is neither a semigroup homomorphism nor an
  anti-homomorphism, and no natural family of bijections makes `t_{A₀}` a semigroup isomorphism or
  anti-isomorphism.

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`, `\begin{examples*}` item 1,
  `main.tex:530–540`): counterexample witnessing necessity of the rank-`≥ 2` object hypothesis used
  in the proof (`F = F(x₁, x₂) ∈ Ob C`).

## Formalization notes

- See `README.md#formalization-notes` for the statement discrepancy in `\begin{examples*}`
  item 1 (`main.tex:532–540`) witnessed by `primeSwapAut`.
-/

@[expose] public section

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_2102_03181

/-! ### Prime-Exponent Transposition `2 ↔ 3` on `ℕ` -/

section PrimeSwap

/-- Transposition on `ℕ` swapping the exponents of primes `2` and `3` (`0 ↦ 0`, `1 ↦ 1`). -/
def swap23 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    2 ^ n.factorization 3 * 3 ^ n.factorization 2 *
      (n / (2 ^ n.factorization 2 * 3 ^ n.factorization 3))

/-- Evaluating `swap23` at `0`. -/
@[simp] theorem swap23_zero : swap23 0 = 0 := by simp [swap23]

/-- Evaluating `swap23` at `1`. -/
@[simp] theorem swap23_one : swap23 1 = 1 := by
  simp [swap23]

private theorem two_three_pow_dvd (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.factorization 2 * 3 ^ n.factorization 3 ∣ n := by
  have hp2 : 2 ^ n.factorization 2 ≠ 0 := pow_ne_zero (n.factorization 2) (by decide)
  have hp3 : 3 ^ n.factorization 3 ≠ 0 := pow_ne_zero (n.factorization 3) (by decide)
  have hd : 2 ^ n.factorization 2 * 3 ^ n.factorization 3 ≠ 0 := mul_ne_zero hp2 hp3
  refine (Nat.factorization_le_iff_dvd hd hn).mp fun p ↦ ?_
  simp only [Nat.factorization_mul hp2 hp3, Nat.factorization_pow,
    Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  by_cases hp2' : 2 = p
  · subst hp2'; simp
  · by_cases hp3' : 3 = p
    · subst hp3'; simp [hp2']
    · simp [hp2', hp3']

private theorem div_two_three_pow_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n / (2 ^ n.factorization 2 * 3 ^ n.factorization 3) ≠ 0 := by
  intro hzero
  have hdvd := two_three_pow_dvd n hn
  have hmul := Nat.mul_div_cancel' hdvd
  rw [hzero, mul_zero] at hmul
  exact hn hmul.symm

/-- `swap23` preserves nonzeroness. -/
theorem swap23_ne_zero {n : ℕ} (hn : n ≠ 0) : swap23 n ≠ 0 := by
  simp only [swap23, hn, ↓reduceIte]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero (n.factorization 3) (by decide))
      (pow_ne_zero (n.factorization 2) (by decide)))
    (div_two_three_pow_ne_zero hn)

/-- Prime factorization exponents of `swap23 n`. -/
theorem factorization_swap23 {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (swap23 n).factorization p =
      if p = 2 then n.factorization 3
      else if p = 3 then n.factorization 2
      else n.factorization p := by
  have hc := div_two_three_pow_ne_zero hn
  have hp2s : 2 ^ n.factorization 3 ≠ 0 := pow_ne_zero (n.factorization 3) (by decide)
  have hp3s : 3 ^ n.factorization 2 ≠ 0 := pow_ne_zero (n.factorization 2) (by decide)
  have h23 : 2 ^ n.factorization 3 * 3 ^ n.factorization 2 ≠ 0 := mul_ne_zero hp2s hp3s
  have hdvd := two_three_pow_dvd n hn
  have hp2 : 2 ^ n.factorization 2 ≠ 0 := pow_ne_zero (n.factorization 2) (by decide)
  have hp3 : 3 ^ n.factorization 3 ≠ 0 := pow_ne_zero (n.factorization 3) (by decide)
  simp only [swap23, hn, ↓reduceIte, Nat.factorization_mul h23 hc,
    Nat.factorization_mul hp2s hp3s, Nat.factorization_div hdvd,
    Nat.factorization_mul hp2 hp3, Nat.factorization_pow,
    Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
    Finsupp.coe_add, Finsupp.coe_tsub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hp : p = 2
  · subst hp; simp
  · by_cases hq : p = 3
    · subst hq; simp [hp]
    · simp [hp, hq, Ne.symm hp, Ne.symm hq]

/-- `swap23` is an involution on `ℕ`. -/
@[simp] theorem swap23_invol (n : ℕ) : swap23 (swap23 n) = n := by
  by_cases hn : n = 0
  · subst hn; simp
  · apply Nat.eq_of_factorization_eq (swap23_ne_zero (swap23_ne_zero hn)) hn
    intro p
    simp only [factorization_swap23 (swap23_ne_zero hn), factorization_swap23 hn]
    by_cases hp2 : p = 2
    · subst hp2; simp
    · by_cases hp3 : p = 3
      · subst hp3; simp
      · simp [hp2, hp3]

/-- `swap23` is multiplicative on `ℕ`. -/
theorem swap23_mul (a b : ℕ) : swap23 (a * b) = swap23 a * swap23 b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  apply Nat.eq_of_factorization_eq (swap23_ne_zero (mul_ne_zero ha hb))
    (mul_ne_zero (swap23_ne_zero ha) (swap23_ne_zero hb))
  intro p
  simp only [Nat.factorization_mul (swap23_ne_zero ha) (swap23_ne_zero hb),
    factorization_swap23 (mul_ne_zero ha hb), factorization_swap23 ha, factorization_swap23 hb,
    Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> omega

/-- `swap23` sends `2` to `3`. -/
@[simp] theorem swap23_two : swap23 2 = 3 := by
  apply Nat.eq_of_factorization_eq (swap23_ne_zero (by decide)) (by decide)
  intro p
  rw [factorization_swap23 (by decide), (Nat.prime_two).factorization,
    (Nat.prime_three).factorization]
  simp only [Finsupp.single_apply]
  split_ifs <;> omega

/-- `swap23` sends `3` to `2`. -/
@[simp] theorem swap23_three : swap23 3 = 2 := by
  simpa [swap23_two] using swap23_invol 2

/-- `swap23` sends `4` to `9`. -/
@[simp] theorem swap23_four : swap23 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, swap23_mul, swap23_two]

end PrimeSwap

/-! ### Single-Object Full Subcategory `{FreeSemigroup PUnit}` -/

section MonogenicCategory

private theorem fs_punit_mul_comm (x y : FreeSemigroup PUnit.{1}) : x * y = y * x := by
  rw [freeSemigroup_punit_eq_spow x, freeSemigroup_punit_eq_spow y]
  have hx : 1 ≤ x.length := Nat.succ_le_of_lt (Nat.succ_pos _)
  have hy : 1 ≤ y.length := Nat.succ_le_of_lt (Nat.succ_pos _)
  have h1 : (x.length - 1) + (y.length - 1) + 1 = (y.length - 1) + (x.length - 1) + 1 := by omega
  rw [← spow_add, h1, spow_add]

/-- Single-object full subcategory `{FreeSemigroup PUnit}` of `SEM`. -/
def monogenicSemigroupProp : ObjectProperty (Variety.ModelCat.{0, 0, 0} semigroupVariety) :=
  fun A ↦ A = freeSemigroupObj PUnit.{1}

/-- Every object of `monogenicSemigroupProp` is a positive-rank finitely generated free
semigroup. -/
theorem monogenicSemigroupProp_isFinGenFree
    (A : Variety.ModelCat.{0, 0, 0} semigroupVariety) (hA : monogenicSemigroupProp A) :
    IsFinGenFree semigroupVariety A := by
  have h : A = freeSemigroupObj PUnit.{1} := hA
  rw [h]
  exact freeSemigroup_isFinGenFree PUnit.{1}

/-- The unique object `A₀ = FreeSemigroup PUnit` of `monogenicSemigroupProp.FullSubcategory`. -/
def monogenicBase : monogenicSemigroupProp.FullSubcategory :=
  ⟨freeSemigroupObj PUnit.{1}, rfl⟩

/-- Canonical free generator `x₀` of `monogenicBase`. -/
def monogenicBaseGen : monogenicBase.obj :=
  FreeSemigroup.of PUnit.unit

/-- `{monogenicBaseGen}` is a free basis of `monogenicBase.obj`. -/
theorem monogenicBase_isFreeBasis :
    IsFreeBasis semigroupVariety monogenicBase.obj {monogenicBaseGen} := by
  dsimp only [monogenicBase, monogenicBaseGen]
  convert freeSemigroup_isFreeBasis PUnit.{1} using 1
  ext z
  exact ⟨fun hz ↦ ⟨PUnit.unit, hz.symm⟩, fun ⟨_, hy⟩ ↦ hy.symm⟩

/-- `monogenicSemigroupProp.FullSubcategory` contains no free semigroup of rank `≥ 2`. -/
theorem monogenicSemigroup_no_rank2 :
    ¬ ∃ (F : monogenicSemigroupProp.FullSubcategory) (X : Set F.obj),
      X.Finite ∧ IsFreeBasis semigroupVariety F.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂ := by
  rintro ⟨⟨F, hF⟩, X, _, hX, y₁, hy₁, y₂, hy₂, hne⟩
  dsimp only at X hX y₁ hy₁ y₂ hy₂
  have hFeq : F = freeSemigroupObj PUnit.{1} := hF
  subst hFeq
  let x₀ : freeSemigroupObj PUnit.{1} := FreeSemigroup.of PUnit.unit
  have hmem : ∀ y ∈ X, y = x₀ := by
    intro y hy
    let φ : freeSemigroupObj PUnit.{1} ⟶ freeSemigroupObj PUnit.{1} :=
      hX.extend (fun _ ↦ x₀)
    let f : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} :=
      { toFun := fun z ↦ φ.hom z
        map_mul' := fun a b ↦ map_sgMul φ.hom a b }
    have hge := length_end_freeSemigroup_ge f y
    have hfy : f y = x₀ := hX.extend_mem (fun _ ↦ x₀) hy
    rw [hfy, FreeSemigroup.length_of] at hge
    have hpos : 1 ≤ y.length := Nat.succ_le_of_lt (Nat.succ_pos _)
    have hlen1 : y.length = 1 := by omega
    have hsp := freeSemigroup_punit_eq_spow y
    rw [hlen1, Nat.sub_self, spow_zero] at hsp
    exact hsp
  exact hne ((hmem y₁ hy₁).trans (hmem y₂ hy₂).symm)

/-! ### Prime-Swap Automorphism on `{FreeSemigroup PUnit}` -/

/-- Constant-power endomorphism `x₀ ↦ x₀^n` on `FreeSemigroup PUnit`. -/
def fsPowHom (n : ℕ) :
    FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} :=
  FreeSemigroup.lift fun _ ↦ spow (FreeSemigroup.of PUnit.unit) (n - 1)

@[simp] private theorem fsPowHom_of (n : ℕ) :
    fsPowHom n (FreeSemigroup.of PUnit.unit) = spow (FreeSemigroup.of PUnit.unit) (n - 1) :=
  FreeSemigroup.lift_of _ PUnit.unit

private theorem fsPowHom_length {n : ℕ} (hn : 1 ≤ n) :
    (fsPowHom n (FreeSemigroup.of PUnit.unit)).length = n := by
  rw [fsPowHom_of, length_freeSemigroup_spow]
  omega

private theorem fsPowHom_spow (n : ℕ) (z : FreeSemigroup PUnit.{1}) (k : ℕ) :
    fsPowHom n (spow z k) = spow (fsPowHom n z) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spow_succ, map_mul, ih, spow_succ]

private theorem fsPowHom_comp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (fsPowHom m).comp (fsPowHom n) = fsPowHom (m * n) := by
  apply FreeSemigroup.hom_ext
  funext ⟨⟩
  change fsPowHom m (fsPowHom n (FreeSemigroup.of PUnit.unit)) =
    fsPowHom (m * n) (FreeSemigroup.of PUnit.unit)
  rw [fsPowHom_of, fsPowHom_spow, fsPowHom_of, fsPowHom_of, spow_spow]
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hm1, hn1]

private theorem eq_fsPowHom (f : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1}) :
    f = fsPowHom (f (FreeSemigroup.of PUnit.unit)).length := by
  apply FreeSemigroup.hom_ext
  funext ⟨⟩
  change f (FreeSemigroup.of PUnit.unit) =
    fsPowHom (f (FreeSemigroup.of PUnit.unit)).length (FreeSemigroup.of PUnit.unit)
  rw [fsPowHom_of]
  exact freeSemigroup_punit_eq_spow (f (FreeSemigroup.of PUnit.unit))

private theorem comp_length_fs (f g : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1}) :
    (g.comp f (FreeSemigroup.of PUnit.unit)).length =
      (g (FreeSemigroup.of PUnit.unit)).length * (f (FreeSemigroup.of PUnit.unit)).length := by
  have hf := eq_fsPowHom f
  have hg := eq_fsPowHom g
  have hc : g.comp f = fsPowHom
      ((g (FreeSemigroup.of PUnit.unit)).length * (f (FreeSemigroup.of PUnit.unit)).length) := by
    conv_lhs => rw [hf, hg]
    exact fsPowHom_comp (Nat.succ_le_of_lt (Nat.succ_pos _)) (Nat.succ_le_of_lt (Nat.succ_pos _))
  have hpos : 1 ≤ (g (FreeSemigroup.of PUnit.unit)).length *
      (f (FreeSemigroup.of PUnit.unit)).length := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change ((g.comp f) (FreeSemigroup.of PUnit.unit)).length = _
  rw [hc, fsPowHom_length hpos]

/-- Transport a morphism in `monogenicSemigroupProp.FullSubcategory` to a `MulHom` on
`FreeSemigroup PUnit`. -/
def mulHomOfMor {A B : monogenicSemigroupProp.FullSubcategory} (μ : A ⟶ B) :
    FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} where
  toFun (x : FreeSemigroup PUnit.{1}) :=
    let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
    let eqB : B.obj = freeSemigroupObj PUnit.{1} := B.property
    (eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom x))
  map_mul' (a b : FreeSemigroup PUnit.{1}) := by
    let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
    let eqB : B.obj = freeSemigroupObj PUnit.{1} := B.property
    let a' : (freeSemigroupObj PUnit.{1}).carrier := a
    let b' : (freeSemigroupObj PUnit.{1}).carrier := b
    change (eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom (sgMul a' b'))) =
      sgMul ((eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom a')))
        ((eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom b')))
    rw [map_sgMul, map_sgMul, map_sgMul]

/-- Lift a `MulHom` on `FreeSemigroup PUnit` back to a morphism in
`monogenicSemigroupProp.FullSubcategory`. -/
def morOfMulHom {A B : monogenicSemigroupProp.FullSubcategory}
    (f : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1}) : A ⟶ B :=
  let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
  let eqB : B.obj = freeSemigroupObj PUnit.{1} := B.property
  ObjectProperty.homMk (eqToHom eqA ≫ homOfMulHom f ≫ eqToHom eqB.symm)

private theorem mulHomOfMor_morOfMulHom {A B : monogenicSemigroupProp.FullSubcategory}
    (f : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1}) :
    mulHomOfMor (A := A) (B := B) (morOfMulHom f) = f := by
  apply DFunLike.ext
  intro x
  let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
  let eqB : B.obj = freeSemigroupObj PUnit.{1} := B.property
  let x' : (freeSemigroupObj PUnit.{1}).carrier := x
  have h1 : (eqToHom eqA.symm ≫ eqToHom eqA).hom x' = x' := by simp
  have h2 : (eqToHom eqB.symm ≫ eqToHom eqB).hom
      ((homOfMulHom f).hom x') = (homOfMulHom f).hom x' := by simp; rfl
  have h3 : (eqToHom eqB.symm ≫ eqToHom eqB).hom
      ((homOfMulHom f).hom ((eqToHom eqA.symm ≫ eqToHom eqA).hom x')) = f x :=
    (congrArg (fun z : (freeSemigroupObj PUnit.{1}).carrier ↦
      (eqToHom eqB.symm ≫ eqToHom eqB).hom ((homOfMulHom f).hom z)) h1).trans h2
  exact h3

private theorem morOfMulHom_mulHomOfMor {A B : monogenicSemigroupProp.FullSubcategory}
    (μ : A ⟶ B) : morOfMulHom (mulHomOfMor μ) = μ := by
  apply ObjectProperty.hom_ext monogenicSemigroupProp
  apply Quasivariety.ModelCat.hom_ext
  intro (a : A.obj.carrier)
  let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
  let eqB : B.obj = freeSemigroupObj PUnit.{1} := B.property
  have hA : (eqToHom eqA ≫ eqToHom eqA.symm).hom a = a := by simp
  have hB : ∀ y : B.obj.carrier, (eqToHom eqB ≫ eqToHom eqB.symm).hom y = y := fun y ↦ by simp
  change (eqToHom eqB.symm).hom ((eqToHom eqB).hom
    (μ.hom.hom ((eqToHom eqA.symm).hom ((eqToHom eqA).hom a)))) = μ.hom.hom a
  change (eqToHom eqB ≫ eqToHom eqB.symm).hom
    (μ.hom.hom ((eqToHom eqA ≫ eqToHom eqA.symm).hom a)) = μ.hom.hom a
  rw [hA, hB]

private theorem mulHomOfMor_id (A : monogenicSemigroupProp.FullSubcategory) :
    mulHomOfMor (𝟙 A) = MulHom.id (FreeSemigroup PUnit.{1}) := by
  apply DFunLike.ext
  intro x
  let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
  let x' : (freeSemigroupObj PUnit.{1}).carrier := x
  change (eqToHom eqA.symm ≫ eqToHom eqA).hom x' = x'
  simp

private theorem mulHomOfMor_comp {A B C : monogenicSemigroupProp.FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    mulHomOfMor (f ≫ g) = (mulHomOfMor g).comp (mulHomOfMor f) := by
  apply DFunLike.ext
  intro x
  let eqA : A.obj = freeSemigroupObj PUnit.{1} := A.property
  let eqB : B.obj = freeSemigroupObj PUnit.{1} := B.property
  let eqC : C.obj = freeSemigroupObj PUnit.{1} := C.property
  let x' : (freeSemigroupObj PUnit.{1}).carrier := x
  have hB : (eqToHom eqB ≫ eqToHom eqB.symm).hom (f.hom.hom ((eqToHom eqA.symm).hom x')) =
      f.hom.hom ((eqToHom eqA.symm).hom x') := by simp
  change (eqToHom eqC).hom (g.hom.hom (f.hom.hom ((eqToHom eqA.symm).hom x'))) =
    (eqToHom eqC).hom (g.hom.hom ((eqToHom eqB ≫ eqToHom eqB.symm).hom
      (f.hom.hom ((eqToHom eqA.symm).hom x'))))
  rw [hB]

private theorem morOfMulHom_id (A : monogenicSemigroupProp.FullSubcategory) :
    morOfMulHom (A := A) (B := A) (MulHom.id _) = 𝟙 A := by
  rw [← mulHomOfMor_id A, morOfMulHom_mulHomOfMor]

private theorem morOfMulHom_comp {A B C : monogenicSemigroupProp.FullSubcategory}
    (f g : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1}) :
    morOfMulHom (A := A) (B := C) (g.comp f) =
      morOfMulHom (A := A) (B := B) f ≫ morOfMulHom (A := B) (B := C) g := by
  have hf := mulHomOfMor_morOfMulHom (A := A) (B := B) f
  have hg := mulHomOfMor_morOfMulHom (A := B) (B := C) g
  have hc : (g.comp f) =
      (mulHomOfMor (morOfMulHom (A := B) (B := C) g)).comp
        (mulHomOfMor (morOfMulHom (A := A) (B := B) f)) := by
    rw [hf, hg]
  rw [hc, ← mulHomOfMor_comp, morOfMulHom_mulHomOfMor]

private theorem fs_length_ne_zero {α : Type*} (z : FreeSemigroup α) : z.length ≠ 0 := by
  change z.tail.length + 1 ≠ 0
  omega

/-- Swap-prime morphism action on `monogenicSemigroupProp.FullSubcategory`. -/
def primeSwapMap {A B : monogenicSemigroupProp.FullSubcategory} (μ : A ⟶ B) : A ⟶ B :=
  let k := (mulHomOfMor μ (FreeSemigroup.of PUnit.unit)).length
  morOfMulHom (A := A) (B := B) (fsPowHom (swap23 k))

/-- `primeSwapMap` preserves identity morphisms. -/
theorem primeSwapMap_id (A : monogenicSemigroupProp.FullSubcategory) :
    primeSwapMap (𝟙 A) = 𝟙 A := by
  dsimp only [primeSwapMap]
  rw [mulHomOfMor_id]
  have hlen : ((MulHom.id (FreeSemigroup PUnit.{1})) (FreeSemigroup.of PUnit.unit)).length = 1 :=
    rfl
  rw [hlen, swap23_one]
  have h1 : fsPowHom 1 = MulHom.id (FreeSemigroup PUnit.{1}) := by
    apply FreeSemigroup.hom_ext
    funext ⟨⟩
    change fsPowHom 1 (FreeSemigroup.of PUnit.unit) = FreeSemigroup.of PUnit.unit
    rw [fsPowHom_of]
    rfl
  rw [h1, morOfMulHom_id]

/-- `primeSwapMap` preserves morphism composition. -/
theorem primeSwapMap_comp {A B C : monogenicSemigroupProp.FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    primeSwapMap (f ≫ g) = primeSwapMap f ≫ primeSwapMap g := by
  dsimp only [primeSwapMap]
  have hg : 1 ≤ swap23 (mulHomOfMor g (FreeSemigroup.of PUnit.unit)).length :=
    Nat.one_le_iff_ne_zero.mpr (swap23_ne_zero (fs_length_ne_zero _))
  have hf : 1 ≤ swap23 (mulHomOfMor f (FreeSemigroup.of PUnit.unit)).length :=
    Nat.one_le_iff_ne_zero.mpr (swap23_ne_zero (fs_length_ne_zero _))
  rw [mulHomOfMor_comp, comp_length_fs, swap23_mul, ← fsPowHom_comp hg hf, morOfMulHom_comp]

/-- `primeSwapMap` is an involution. -/
theorem primeSwapMap_invol {A B : monogenicSemigroupProp.FullSubcategory} (μ : A ⟶ B) :
    primeSwapMap (primeSwapMap μ) = μ := by
  dsimp only [primeSwapMap]
  have hpos : 1 ≤ swap23 ((mulHomOfMor μ) (FreeSemigroup.of PUnit.unit)).length :=
    Nat.one_le_iff_ne_zero.mpr (swap23_ne_zero (fs_length_ne_zero _))
  rw [mulHomOfMor_morOfMulHom, fsPowHom_length hpos, swap23_invol, ← eq_fsPowHom,
    morOfMulHom_mulHomOfMor]

/-- Functor on `{FreeSemigroup PUnit}` sending a morphism of multiplier `k` to multiplier
`swap23 k`. -/
def primeSwapFunctor :
    monogenicSemigroupProp.FullSubcategory ⥤ monogenicSemigroupProp.FullSubcategory where
  obj A := A
  map := primeSwapMap
  map_id := primeSwapMap_id
  map_comp := primeSwapMap_comp

/-- `primeSwapFunctor` is self-inverse on the nose. -/
theorem primeSwapFunctor_comp :
    primeSwapFunctor ⋙ primeSwapFunctor = 𝟭 monogenicSemigroupProp.FullSubcategory := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun A B μ ↦ ?_
  simp only [Functor.comp_map, Functor.id_map]
  exact primeSwapMap_invol μ

/-- Involutive automorphism of `monogenicSemigroupProp.FullSubcategory` swapping the primes `2`
and `3` on endomorphism multipliers. -/
def primeSwapAut :
    IsoCat monogenicSemigroupProp.FullSubcategory monogenicSemigroupProp.FullSubcategory where
  functor := primeSwapFunctor
  inverse := primeSwapFunctor
  unit_eq := primeSwapFunctor_comp.symm
  counit_eq := primeSwapFunctor_comp

private theorem nat_mul_eq_one_pair {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all

/-- `primeSwapAut` is not an inner automorphism of `{FreeSemigroup PUnit}`. -/
theorem primeSwapAut_not_inner : ¬ IsInner primeSwapAut := by
  rintro ⟨σ⟩
  let σhom : monogenicBase ⟶ monogenicBase := σ.hom.app monogenicBase
  let σinv : monogenicBase ⟶ monogenicBase := σ.inv.app monogenicBase
  let f : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} := mulHomOfMor σhom
  let g : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} := mulHomOfMor σinv
  have hcomp : g.comp f = MulHom.id _ := by
    rw [← mulHomOfMor_comp]
    have hid : σhom ≫ σinv = 𝟙 monogenicBase := σ.hom_inv_id_app monogenicBase
    rw [hid, mulHomOfMor_id]
  have hlen : (g (FreeSemigroup.of PUnit.unit)).length *
      (f (FreeSemigroup.of PUnit.unit)).length = 1 := by
    rw [← comp_length_fs, hcomp]
    rfl
  have hlen1 : (f (FreeSemigroup.of PUnit.unit)).length = 1 :=
    (nat_mul_eq_one_pair hlen).2
  have hf : f = MulHom.id _ := by
    rw [eq_fsPowHom f, hlen1]
    apply FreeSemigroup.hom_ext
    funext ⟨⟩
    change fsPowHom 1 (FreeSemigroup.of PUnit.unit) = FreeSemigroup.of PUnit.unit
    rw [fsPowHom_of]
    rfl
  have hσ : σhom = 𝟙 monogenicBase := by
    rw [← morOfMulHom_mulHomOfMor σhom]
    change morOfMulHom f = _
    rw [hf, morOfMulHom_id]
  let μ₂ : monogenicBase ⟶ monogenicBase := morOfMulHom (fsPowHom 2)
  have hnat := σ.hom.naturality μ₂
  dsimp at hnat
  change μ₂ ≫ σhom = σhom ≫ primeSwapAut.functor.map μ₂ at hnat
  rw [hσ] at hnat
  change μ₂ = primeSwapMap μ₂ at hnat
  have heq := congrArg (fun ν : monogenicBase ⟶ monogenicBase ↦
    (mulHomOfMor ν (FreeSemigroup.of PUnit.unit)).length) hnat
  dsimp only [primeSwapMap] at heq
  rw [mulHomOfMor_morOfMulHom, mulHomOfMor_morOfMulHom,
    fsPowHom_length (by decide),
    fsPowHom_length (Nat.one_le_iff_ne_zero.mpr (swap23_ne_zero (by decide))),
    swap23_two] at heq
  omega

/-- For `primeSwapAut`, `freeMainFunc` is neither a semigroup homomorphism nor an
anti-homomorphism on `monogenicBase`. -/
theorem primeSwapAut_mainFunc_not_hom_not_antiHom :
    (¬ ∀ a b : monogenicBase.obj,
        freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
          primeSwapAut monogenicBase (sgMul a b) =
          sgMul
            (freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
              primeSwapAut monogenicBase a)
            (freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
              primeSwapAut monogenicBase b)) ∧
    (¬ ∀ a b : monogenicBase.obj,
        freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
          primeSwapAut monogenicBase (sgMul a b) =
          sgMul
            (freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
              primeSwapAut monogenicBase b)
            (freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
              primeSwapAut monogenicBase a)) := by
  let s : FreeSemigroup PUnit.{1} → FreeSemigroup PUnit.{1} := fun a ↦
    freeMainFunc monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
      primeSwapAut monogenicBase a
  have hs_len : ∀ a : FreeSemigroup PUnit.{1}, (s a).length = swap23 a.length := by
    intro a
    have hepi : freeMainEpi monogenicSemigroupProp_isFinGenFree monogenicBaseGen primeSwapAut =
        𝟙 monogenicBase :=
      freeMainEpi_of_obj_eq monogenicSemigroupProp_isFinGenFree monogenicBaseGen primeSwapAut rfl
    let a' : monogenicBase.obj := a
    let μ := alphaMor (A := monogenicBase)
      (hasRepFunctor_of_monogenic (P := monogenicSemigroupProp) monogenicBase_isFreeBasis) a'
    have hs_eq : s a = (primeSwapAut.functor.map μ).hom.hom monogenicBaseGen := by
      have h0 : s a =
          (freeMainEpi monogenicSemigroupProp_isFinGenFree monogenicBaseGen primeSwapAut ≫
            primeSwapAut.functor.map μ).hom.hom monogenicBaseGen :=
        freeMainFunc_def monogenicSemigroupProp_isFinGenFree monogenicBase_isFreeBasis
          primeSwapAut monogenicBase a'
      rw [hepi] at h0
      exact h0
    rw [hs_eq]
    have hμa : μ.hom.hom monogenicBaseGen = a :=
      alphaMor_apply (Q := forgetObjFunctor monogenicSemigroupProp) (A := monogenicBase)
        (hasRepFunctor_of_monogenic monogenicBase_isFreeBasis) a'
    have hmul : mulHomOfMor μ (FreeSemigroup.of PUnit.unit) = a := hμa
    have hmap : mulHomOfMor (primeSwapAut.functor.map μ) (FreeSemigroup.of PUnit.unit) =
        (primeSwapAut.functor.map μ).hom.hom monogenicBaseGen := rfl
    have hpos : 1 ≤ swap23 a.length :=
      Nat.one_le_iff_ne_zero.mpr (swap23_ne_zero (fs_length_ne_zero a))
    have hlen : (mulHomOfMor (primeSwapAut.functor.map μ) (FreeSemigroup.of PUnit.unit)).length =
        swap23 a.length := by
      change (mulHomOfMor (primeSwapMap μ) (FreeSemigroup.of PUnit.unit)).length = swap23 a.length
      dsimp only [primeSwapMap]
      rw [mulHomOfMor_morOfMulHom, hmul, fsPowHom_length hpos]
    rwa [hmap] at hlen
  let x₂ : FreeSemigroup PUnit.{1} := spow (FreeSemigroup.of PUnit.unit) 1
  have hx₂_len : x₂.length = 2 := length_freeSemigroup_spow PUnit.unit 1
  have hmul_len : (x₂ * x₂).length = 4 := by
    rw [FreeSemigroup.length_mul, hx₂_len]
  have hcontra : s (x₂ * x₂) ≠ s x₂ * s x₂ := by
    intro heq
    have hlen := congrArg FreeSemigroup.length heq
    have hL : (s (x₂ * x₂)).length = 9 := by
      rw [hs_len, hmul_len, swap23_four]
    have hR : (s x₂ * s x₂).length = 6 := by
      rw [FreeSemigroup.length_mul, hs_len x₂, hx₂_len, swap23_two]
    omega
  exact ⟨fun h ↦ hcontra (h x₂ x₂), fun h ↦ hcontra (h x₂ x₂)⟩

/-- No natural family of bijections determining `primeSwapAut` acts on `monogenicBase` as a
semigroup isomorphism or anti-isomorphism. -/
theorem primeSwapAut_no_natural_iso_or_antiIso :
    ¬ ∃ t : ∀ A : monogenicSemigroupProp.FullSubcategory,
        A.obj.carrier → (primeSwapAut.functor.obj A).obj.carrier,
      (∀ A, Function.Bijective (t A)) ∧
      (∀ ⦃A B : monogenicSemigroupProp.FullSubcategory⦄ (μ : A ⟶ B) (a : A.obj),
        (primeSwapAut.functor.map μ).hom.hom (t A a) = t B (μ.hom.hom a)) ∧
      ((∀ a b : monogenicBase.obj,
          t monogenicBase (sgMul a b) =
            sgMul (t monogenicBase a) (t monogenicBase b)) ∨
       (∀ a b : monogenicBase.obj,
          t monogenicBase (sgMul a b) =
            sgMul (t monogenicBase b) (t monogenicBase a))) := by
  rintro ⟨t, hbij, hnat, hmul_or_anti⟩
  let t₀ : FreeSemigroup PUnit.{1} → FreeSemigroup PUnit.{1} := fun a ↦ t monogenicBase a
  have hbij₀ : Function.Bijective t₀ := hbij monogenicBase
  have hmul : ∀ a b : FreeSemigroup PUnit.{1}, t₀ (a * b) = t₀ a * t₀ b := by
    rcases hmul_or_anti with hhom | hanti
    · exact fun a b ↦ hhom a b
    · exact fun a b ↦ (hanti a b).trans (fs_punit_mul_comm (t₀ b) (t₀ a))
  let f : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} :=
    { toFun := t₀
      map_mul' := hmul }
  obtain ⟨y, hy⟩ := hbij₀.2 (FreeSemigroup.of PUnit.unit)
  have heq : f = fsPowHom (f (FreeSemigroup.of PUnit.unit)).length := eq_fsPowHom f
  have hfy : f y = fsPowHom (f (FreeSemigroup.of PUnit.unit)).length y :=
    congrArg (fun g ↦ g y) heq
  have hpos : 1 ≤ (f (FreeSemigroup.of PUnit.unit)).length := Nat.succ_le_of_lt (Nat.succ_pos _)
  have hlen : (f y).length =
      (f (FreeSemigroup.of PUnit.unit)).length * y.length := by
    have hf_len : ∀ z : FreeSemigroup PUnit.{1},
        (fsPowHom (f (FreeSemigroup.of PUnit.unit)).length z).length =
          (f (FreeSemigroup.of PUnit.unit)).length * z.length := by
      intro z
      induction z using FreeSemigroup.recOnMul with
      | ih1 _ =>
        change (fsPowHom _ (FreeSemigroup.of PUnit.unit)).length = _
        rw [FreeSemigroup.length_of, Nat.mul_one, fsPowHom_length hpos]
      | ih2 _ b _ ihb =>
        rw [map_mul, FreeSemigroup.length_mul]
        change (fsPowHom _ (FreeSemigroup.of PUnit.unit)).length +
            (fsPowHom _ b).length = _
        rw [fsPowHom_length hpos, ihb, FreeSemigroup.length_mul,
          FreeSemigroup.length_of, Nat.mul_add, Nat.mul_one]
    rw [hfy, hf_len]
  have hy1 : (f y).length = 1 := by
    change (t₀ y).length = 1
    rw [hy, FreeSemigroup.length_of]
  rw [hy1] at hlen
  have hfx1 : (f (FreeSemigroup.of PUnit.unit)).length = 1 :=
    (nat_mul_eq_one_pair hlen.symm).1
  have hfid : f = MulHom.id _ := by
    rw [heq, hfx1]
    apply FreeSemigroup.hom_ext
    funext ⟨⟩
    change fsPowHom 1 (FreeSemigroup.of PUnit.unit) = FreeSemigroup.of PUnit.unit
    rw [fsPowHom_of]
    rfl
  have hid : ∀ a : FreeSemigroup PUnit.{1}, t₀ a = a :=
    fun a ↦ congrArg (fun g : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup PUnit.{1} ↦ g a) hfid
  let μ₂ : monogenicBase ⟶ monogenicBase := morOfMulHom (fsPowHom 2)
  have hnat2 := hnat μ₂ monogenicBaseGen
  have hL_eq : (primeSwapAut.functor.map μ₂).hom.hom (t monogenicBase monogenicBaseGen) =
      (primeSwapAut.functor.map μ₂).hom.hom monogenicBaseGen :=
    congrArg (primeSwapAut.functor.map μ₂).hom.hom (hid monogenicBaseGen)
  have hR_eq : t monogenicBase (μ₂.hom.hom monogenicBaseGen) = μ₂.hom.hom monogenicBaseGen :=
    hid (μ₂.hom.hom monogenicBaseGen)
  rw [hL_eq, hR_eq] at hnat2
  have hlen2 := congrArg FreeSemigroup.length hnat2
  have hL : ((primeSwapAut.functor.map μ₂).hom.hom monogenicBaseGen).length = 3 := by
    change (mulHomOfMor (primeSwapMap μ₂) (FreeSemigroup.of PUnit.unit)).length = 3
    dsimp only [primeSwapMap]
    rw [mulHomOfMor_morOfMulHom,
      fsPowHom_length (Nat.one_le_iff_ne_zero.mpr (swap23_ne_zero (by decide))),
      mulHomOfMor_morOfMulHom, fsPowHom_length (by decide), swap23_two]
  have hR : (μ₂.hom.hom monogenicBaseGen).length = 2 := by
    change (mulHomOfMor μ₂ (FreeSemigroup.of PUnit.unit)).length = 2
    rw [mulHomOfMor_morOfMulHom, fsPowHom_length (by decide)]
  omega

end MonogenicCategory

end Papers.arxiv_2102_03181
