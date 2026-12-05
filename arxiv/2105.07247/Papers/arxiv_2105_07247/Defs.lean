module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dokchitser and Vladimir Dokchitser,
   "Character formula for conjugacy classes in a coset", arXiv:2105.07247v2,
   https://arxiv.org/abs/2105.07247 (also published in Arithmetic of L-Functions, Proceedings
   of an International Conference held at ICMAT, Madrid, May 2023, EMS Congress Reports, 2024,
   doi:10.4171/ECR/20). Original paper copyright (c) 2021-2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.Character.Twist

/-!
# Core definitions for conjugacy classes in a coset

This module establishes the foundational definitions and API for studying conjugacy classes of a
finite group `G` lying inside a coset `qN` of a normal subgroup `N ⊴ G` with abelian quotient
`Q = G / N`, together with the dual action of `QuotientDual N = (G ⧸ N) →* ℂˣ` on the irreducible
complex characters of `G`.

## Main declarations

* `Papers.arxiv_2105_07247.hermitianPairing`, `Papers.arxiv_2105_07247.IsHermitianOrthonormal`,
  `Papers.arxiv_2105_07247.linearIndependent_of_isHermitianOrthonormal`,
  `Papers.arxiv_2105_07247.basisOfIsHermitianOrthonormal`: Hermitian inner product and
  orthonormal bases on `TauCeti.ClassFunction ℂ G`.
* `Papers.arxiv_2105_07247.classFunctionMul`, `Papers.arxiv_2105_07247.irrepClassFunction`,
  `Papers.arxiv_2105_07247.linearCharClassFunction`: pointwise multiplication on
  `TauCeti.ClassFunction` and embeddings of irreducible and linear characters.
* `Papers.arxiv_2105_07247.QuotientDual`, `Papers.arxiv_2105_07247.inflateLinearChar`,
  `Papers.arxiv_2105_07247.IrrepOrbit`, `Papers.arxiv_2105_07247.orbitCard`,
  `Papers.arxiv_2105_07247.commonKer`: the character group of `G ⧸ N`, its action on
  `TauCeti.irreducibleCharacters ℂ G` by character twisting, orbit cardinalities, and stabilizer
  common kernels.
* `Papers.arxiv_2105_07247.conjClassQuotientMap`,
  `Papers.arxiv_2105_07247.cosetConjClasses`, `Papers.arxiv_2105_07247.cosetNonzeroOrbits`,
  `Papers.arxiv_2105_07247.cosetIndicatorChar`,
  `Papers.arxiv_2105_07247.cosetCharacterMatrix`,
  `Papers.arxiv_2105_07247.cosetCharacterMatrixDefault`:
  conjugacy classes in a coset `qN`, orbits of irreducible characters not vanishing on `qN`, the
  coset indicator class function `π_q`, and the modified coset character matrix `M_q`.

## Source correspondence

* Definitions and preliminary structures for Theorem 1 (`clifford.tex`, lines 76–224) and
  Lemma 5 (`clifford.tex`, lines 294–329) in `clifford.tex` (`arXiv:2105.07247v2`).
-/

public section

namespace Papers.arxiv_2105_07247

open scoped Pointwise

/-! ### Hermitian class-function inner product and orthonormal bases -/

section HermitianPairing

variable {G : Type*} [Group G] [Fintype G]

/-- The Hermitian inner product on complex class functions of a finite group `G`, normalized by
`|G|⁻¹` and conjugate-linear in the second argument. -/
noncomputable def hermitianPairing (f₁ f₂ : TauCeti.ClassFunction ℂ G) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, f₁.1 g * star (f₂.1 g)

theorem hermitianPairing_def (f₁ f₂ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing f₁ f₂ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, f₁.1 g * star (f₂.1 g) :=
  (rfl)

@[simp, grind =]
theorem hermitianPairing_add_left (f₁ f₂ f₃ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing (f₁ + f₂) f₃ = hermitianPairing f₁ f₃ + hermitianPairing f₂ f₃ := by
  simp only [hermitianPairing_def, Submodule.coe_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, mul_add]

@[simp, grind =]
theorem hermitianPairing_add_right (f₁ f₂ f₃ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing f₁ (f₂ + f₃) = hermitianPairing f₁ f₂ + hermitianPairing f₁ f₃ := by
  simp only [hermitianPairing_def, Submodule.coe_add, Pi.add_apply, star_add, mul_add,
    Finset.sum_add_distrib]

@[simp, grind =]
theorem hermitianPairing_smul_left (c : ℂ) (f₁ f₂ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing (c • f₁) f₂ = c * hermitianPairing f₁ f₂ := by
  simp only [hermitianPairing_def, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

@[simp, grind =]
theorem hermitianPairing_smul_right (c : ℂ) (f₁ f₂ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing f₁ (c • f₂) = star c * hermitianPairing f₁ f₂ := by
  simp only [hermitianPairing_def, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [show (∑ g : G, f₁.1 g * (star c * star (f₂.1 g))) =
      ∑ g : G, star c * (f₁.1 g * star (f₂.1 g)) from Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.mul_sum]
  ring

@[simp, grind =]
theorem hermitianPairing_zero_left (f : TauCeti.ClassFunction ℂ G) :
    hermitianPairing 0 f = 0 := by
  simp [hermitianPairing_def]

@[simp, grind =]
theorem hermitianPairing_zero_right (f : TauCeti.ClassFunction ℂ G) :
    hermitianPairing f 0 = 0 := by
  simp [hermitianPairing_def]

@[simp]
theorem hermitianPairing_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.ClassFunction ℂ G) (h : TauCeti.ClassFunction ℂ G) :
    hermitianPairing (∑ i ∈ s, f i) h = ∑ i ∈ s, hermitianPairing (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
theorem hermitianPairing_sum_right {ι : Type*} (s : Finset ι)
    (f : TauCeti.ClassFunction ℂ G) (h : ι → TauCeti.ClassFunction ℂ G) :
    hermitianPairing f (∑ i ∈ s, h i) = ∑ i ∈ s, hermitianPairing f (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Conjugate symmetry of the Hermitian class-function pairing. -/
theorem hermitianPairing_conj_symm (f₁ f₂ : TauCeti.ClassFunction ℂ G) :
    star (hermitianPairing f₁ f₂) = hermitianPairing f₂ f₁ := by
  simp only [hermitianPairing_def, Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_comm, Complex.conj_conj]

@[simp]
theorem hermitianPairing_self_eq_zero_iff (f : TauCeti.ClassFunction ℂ G) :
    hermitianPairing f f = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by simp [hf]⟩
  have hG : (Nat.card G : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hermitianPairing_def, mul_eq_zero] at hf
  have hsum : ∑ g : G, f.1 g * star (f.1 g) = 0 := hf.resolve_left hG
  have hnorm : ((∑ g : G, Complex.normSq (f.1 g) : ℝ) : ℂ) = 0 := by
    push_cast
    rw [← hsum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj]
  have hreal : ∑ g : G, Complex.normSq (f.1 g) = 0 := Complex.ofReal_eq_zero.mp hnorm
  have hzero : ∀ g ∈ (Finset.univ : Finset G), Complex.normSq (f.1 g) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ Complex.normSq_nonneg _).mp hreal
  ext g
  exact Complex.normSq_eq_zero.mp (hzero g (Finset.mem_univ g))

/-- The Hermitian pairing expressed as a sum over conjugacy classes weighted by class sizes. -/
theorem hermitianPairing_eq_sum_conjClasses [Fintype (ConjClasses G)]
    (f₁ f₂ : TauCeti.ClassFunction ℂ G) :
    hermitianPairing f₁ f₂ =
      (Nat.card G : ℂ)⁻¹ * ∑ C : ConjClasses G,
        (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses f₁ C *
          star (TauCeti.ClassFunction.toConjClasses f₂ C) := by
  rw [hermitianPairing_def]
  congr 1
  let prodFun : TauCeti.ClassFunction ℂ G :=
    TauCeti.ClassFunction.ofConjClasses fun C ↦
      TauCeti.ClassFunction.toConjClasses f₁ C * star (TauCeti.ClassFunction.toConjClasses f₂ C)
  have hsum := TauCeti.ClassFunction.sum_eq_sum_conjClasses prodFun
  have hleft : ∑ g : G, f₁.1 g * star (f₂.1 g) = ∑ g : G, prodFun.1 g := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [prodFun]
  rw [hleft, hsum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp [prodFun, mul_assoc]

/-- On virtual characters, the Hermitian pairing coincides with `TauCeti`'s bilinear
character pairing. -/
theorem hermitianPairing_eq_characterPairing_of_mem_virtualCharacters
    (f₁ : TauCeti.ClassFunction ℂ G) {f₂ : TauCeti.ClassFunction ℂ G}
    (hf₂ : f₂.1 ∈ TauCeti.virtualCharacters ℂ G) :
    hermitianPairing f₁ f₂ = TauCeti.ClassFunction.characterPairing f₁ f₂ := by
  rw [hermitianPairing_def, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Complex.star_def, TauCeti.conj_apply_of_mem_virtualCharacters hf₂ g]

/-- For bundled finite-dimensional complex representations, the Hermitian pairing coincides with
`TauCeti`'s character pairing. -/
theorem hermitianPairing_ofFDRep (V W : FDRep ℂ G) :
    hermitianPairing (TauCeti.ClassFunction.ofFDRep V) (TauCeti.ClassFunction.ofFDRep W) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep V) (TauCeti.ClassFunction.ofFDRep W) := by
  have hw : (TauCeti.ClassFunction.ofFDRep W).1 ∈ TauCeti.virtualCharacters ℂ G := by
    have hcoe : (TauCeti.ClassFunction.ofFDRep W).1 = W.character :=
      funext fun g ↦ TauCeti.ClassFunction.ofFDRep_apply W g
    exact hcoe ▸ TauCeti.character_mem_virtualCharacters W
  exact hermitianPairing_eq_characterPairing_of_mem_virtualCharacters _ hw

/-- For bundled finite-dimensional complex representations, the Hermitian pairing computes the
dimension of the space of equivariant morphisms. -/
theorem hermitianPairing_ofFDRep_eq_finrank (V W : FDRep ℂ G) :
    hermitianPairing (TauCeti.ClassFunction.ofFDRep V) (TauCeti.ClassFunction.ofFDRep W) =
      (Module.finrank ℂ (W ⟶ V) : ℂ) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  rw [hermitianPairing_ofFDRep, TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]

end HermitianPairing

section OrthonormalBasis

variable {G : Type*} [Group G] [Fintype G]

/-- A family of complex class functions is Hermitian orthonormal when distinct members pair to `0`
and every member pairs to `1` with itself. -/
def IsHermitianOrthonormal {ι : Type*} (b : ι → TauCeti.ClassFunction ℂ G) : Prop :=
  (∀ i, hermitianPairing (b i) (b i) = 1) ∧ ∀ i j, i ≠ j → hermitianPairing (b i) (b j) = 0

theorem isHermitianOrthonormal_def {ι : Type*} (b : ι → TauCeti.ClassFunction ℂ G) :
    IsHermitianOrthonormal b ↔
      (∀ i, hermitianPairing (b i) (b i) = 1) ∧
        ∀ i j, i ≠ j → hermitianPairing (b i) (b j) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isHermitianOrthonormal_iff {ι : Type*} [DecidableEq ι]
    (b : ι → TauCeti.ClassFunction ℂ G) :
    IsHermitianOrthonormal b ↔
      ∀ i j, hermitianPairing (b i) (b j) = if i = j then 1 else 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · split_ifs with hij
    · subst hij
      exact h.1 i
    · exact h.2 i j hij
  · simpa using h i i
  · simpa [hij] using h i j

/-- A Hermitian orthonormal family of class functions is linearly independent over `ℂ`. -/
theorem linearIndependent_of_isHermitianOrthonormal {ι : Type*}
    {b : ι → TauCeti.ClassFunction ℂ G} (hb : IsHermitianOrthonormal b) :
    LinearIndependent ℂ b := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have hpair : hermitianPairing (∑ i ∈ s, g i • b i) (b j) = 0 := by
    rw [hg, hermitianPairing_zero_left]
  rw [hermitianPairing_sum_left] at hpair
  have hsum : ∑ i ∈ s, hermitianPairing (g i • b i) (b j) = g j := by
    rw [Finset.sum_eq_single j]
    · rw [hermitianPairing_smul_left, hb.1 j, mul_one]
    · intro i _ hij
      rw [hermitianPairing_smul_left, hb.2 i j hij, mul_zero]
    · intro hnot
      exact absurd hj hnot
  exact hsum.symm.trans hpair

/-- A Hermitian orthonormal family of class functions indexed by a type whose cardinality equals
the number of conjugacy classes of `G` forms a `ℂ`-basis of `TauCeti.ClassFunction ℂ G`. -/
noncomputable def basisOfIsHermitianOrthonormal {ι : Type*} [Fintype ι]
    (b : ι → TauCeti.ClassFunction ℂ G) (hb : IsHermitianOrthonormal b)
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) :
    Module.Basis ι ℂ (TauCeti.ClassFunction ℂ G) :=
  have : FiniteDimensional ℂ (TauCeti.ClassFunction ℂ G) :=
    TauCeti.ClassFunction.equivConjClasses.symm.finiteDimensional
  basisOfLinearIndependentOfCardEqFinrank' b (linearIndependent_of_isHermitianOrthonormal hb)
    (by rw [TauCeti.ClassFunction.finrank_eq_card_conjClasses, hcard])

@[simp]
theorem coe_basisOfIsHermitianOrthonormal {ι : Type*} [Fintype ι]
    (b : ι → TauCeti.ClassFunction ℂ G) (hb : IsHermitianOrthonormal b)
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) :
    ⇑(basisOfIsHermitianOrthonormal b hb hcard) = b :=
  have : FiniteDimensional ℂ (TauCeti.ClassFunction ℂ G) :=
    TauCeti.ClassFunction.equivConjClasses.symm.finiteDimensional
  coe_basisOfLinearIndependentOfCardEqFinrank' b (linearIndependent_of_isHermitianOrthonormal hb)
    (by rw [TauCeti.ClassFunction.finrank_eq_card_conjClasses, hcard])

theorem basisOfIsHermitianOrthonormal_apply {ι : Type*} [Fintype ι]
    (b : ι → TauCeti.ClassFunction ℂ G) (hb : IsHermitianOrthonormal b)
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) (i : ι) :
    basisOfIsHermitianOrthonormal b hb hcard i = b i :=
  congrFun (coe_basisOfIsHermitianOrthonormal b hb hcard) i

@[simp]
theorem repr_basisOfIsHermitianOrthonormal {ι : Type*} [Fintype ι]
    (b : ι → TauCeti.ClassFunction ℂ G) (hb : IsHermitianOrthonormal b)
    (hcard : Fintype.card ι = Nat.card (ConjClasses G))
    (f : TauCeti.ClassFunction ℂ G) (i : ι) :
    (basisOfIsHermitianOrthonormal b hb hcard).repr f i = hermitianPairing f (b i) := by
  classical
  set B := basisOfIsHermitianOrthonormal b hb hcard
  conv_rhs => rw [← B.sum_repr f]
  rw [hermitianPairing_sum_left, Finset.sum_eq_single i]
  · rw [hermitianPairing_smul_left, basisOfIsHermitianOrthonormal_apply, hb.1 i, mul_one]
  · intro j _ hji
    rw [hermitianPairing_smul_left, basisOfIsHermitianOrthonormal_apply, hb.2 j i hji, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end OrthonormalBasis

/-! ### Pointwise product and character-to-class-function bridges -/

section ClassFunctionMul

variable {k G : Type*} [CommSemiring k] [Group G]

/-- Pointwise multiplication on `TauCeti.ClassFunction k G`, avoiding conflicting global `Mul`
instances on `TauCeti.ClassFunction`. -/
def classFunctionMul (f₁ f₂ : TauCeti.ClassFunction k G) : TauCeti.ClassFunction k G :=
  ⟨fun g ↦ f₁.1 g * f₂.1 g, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    rw [TauCeti.ClassFunction.mem_iff.mp f₁.2 g h, TauCeti.ClassFunction.mem_iff.mp f₂.2 g h]⟩

theorem classFunctionMul_def (f₁ f₂ : TauCeti.ClassFunction k G) :
    (classFunctionMul f₁ f₂).1 = fun g ↦ f₁.1 g * f₂.1 g :=
  (rfl)

@[simp, grind =]
theorem classFunctionMul_apply (f₁ f₂ : TauCeti.ClassFunction k G) (g : G) :
    (classFunctionMul f₁ f₂).1 g = f₁.1 g * f₂.1 g :=
  (rfl)

theorem classFunctionMul_comm (f₁ f₂ : TauCeti.ClassFunction k G) :
    classFunctionMul f₁ f₂ = classFunctionMul f₂ f₁ := by
  ext g
  simp [mul_comm]

theorem classFunctionMul_assoc (f₁ f₂ f₃ : TauCeti.ClassFunction k G) :
    classFunctionMul (classFunctionMul f₁ f₂) f₃ =
      classFunctionMul f₁ (classFunctionMul f₂ f₃) := by
  ext g
  simp [mul_assoc]

theorem classFunctionMul_add (f₁ f₂ f₃ : TauCeti.ClassFunction k G) :
    classFunctionMul f₁ (f₂ + f₃) = classFunctionMul f₁ f₂ + classFunctionMul f₁ f₃ := by
  ext g
  simp [mul_add]

theorem add_classFunctionMul (f₁ f₂ f₃ : TauCeti.ClassFunction k G) :
    classFunctionMul (f₁ + f₂) f₃ = classFunctionMul f₁ f₃ + classFunctionMul f₂ f₃ := by
  ext g
  simp [add_mul]

theorem classFunctionMul_smul (c : k) (f₁ f₂ : TauCeti.ClassFunction k G) :
    classFunctionMul f₁ (c • f₂) = c • classFunctionMul f₁ f₂ := by
  ext g
  simp [mul_left_comm]

theorem smul_classFunctionMul (c : k) (f₁ f₂ : TauCeti.ClassFunction k G) :
    classFunctionMul (c • f₁) f₂ = c • classFunctionMul f₁ f₂ := by
  ext g
  simp [mul_assoc]

@[simp, grind =]
theorem classFunctionMul_zero (f : TauCeti.ClassFunction k G) :
    classFunctionMul f 0 = 0 := by
  ext g
  simp

@[simp, grind =]
theorem zero_classFunctionMul (f : TauCeti.ClassFunction k G) :
    classFunctionMul 0 f = 0 := by
  ext g
  simp

@[simp]
theorem toConjClasses_classFunctionMul (f₁ f₂ : TauCeti.ClassFunction k G) (C : ConjClasses G) :
    TauCeti.ClassFunction.toConjClasses (classFunctionMul f₁ f₂) C =
      TauCeti.ClassFunction.toConjClasses f₁ C * TauCeti.ClassFunction.toConjClasses f₂ C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  simp

theorem classFunctionMul_sum {ι : Type*} (s : Finset ι) (f : TauCeti.ClassFunction k G)
    (g : ι → TauCeti.ClassFunction k G) :
    classFunctionMul f (∑ i ∈ s, g i) = ∑ i ∈ s, classFunctionMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, classFunctionMul_add, ih]

theorem sum_classFunctionMul {ι : Type*} (s : Finset ι) (f : ι → TauCeti.ClassFunction k G)
    (g : TauCeti.ClassFunction k G) :
    classFunctionMul (∑ i ∈ s, f i) g = ∑ i ∈ s, classFunctionMul (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, add_classFunctionMul, ih]

end ClassFunctionMul

section CharacterBridges

variable {G : Type*} [Group G]

/-- Embed an irreducible complex character as a `TauCeti.ClassFunction ℂ G`. -/
def irrepClassFunction (ρ : TauCeti.irreducibleCharacters ℂ G) : TauCeti.ClassFunction ℂ G :=
  ⟨ρ.1, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    obtain ⟨_, r, -, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ρ.2
    rw [← hchar]
    exact r.char_conj g h⟩

theorem irrepClassFunction_def (ρ : TauCeti.irreducibleCharacters ℂ G) :
    (irrepClassFunction ρ).1 = ρ.1 :=
  (rfl)

@[simp, grind =]
theorem irrepClassFunction_apply (ρ : TauCeti.irreducibleCharacters ℂ G) (g : G) :
    (irrepClassFunction ρ).1 g = ρ.1 g :=
  (rfl)

/-- Distinct irreducible characters define distinct class functions. -/
theorem irrepClassFunction_injective :
    Function.Injective (irrepClassFunction (G := G)) := fun _ _ h ↦
  Subtype.ext (congrArg (fun f : TauCeti.ClassFunction ℂ G ↦ f.1) h)

/-- Every irreducible complex character lies in `TauCeti.virtualCharacters ℂ G`. -/
theorem irrepClassFunction_mem_virtualCharacters (ρ : TauCeti.irreducibleCharacters ℂ G) :
    (irrepClassFunction ρ).1 ∈ TauCeti.virtualCharacters ℂ G := by
  obtain ⟨V, hV⟩ := TauCeti.irreducibleCharacters_subset_range ρ.2
  rw [irrepClassFunction_def, ← hV]
  exact TauCeti.character_mem_virtualCharacters V

@[simp, grind =]
theorem hermitianPairing_irrepClassFunction [Fintype G]
    [DecidableEq (TauCeti.irreducibleCharacters ℂ G)]
    (ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G) :
    hermitianPairing (irrepClassFunction ρ₁) (irrepClassFunction ρ₂) =
      if ρ₁ = ρ₂ then 1 else 0 := by
  classical
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  obtain ⟨n₁, r₁, hr₁, hchar₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ρ₁.2
  obtain ⟨n₂, r₂, hr₂, hchar₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ρ₂.2
  have h₁ : irrepClassFunction ρ₁ = TauCeti.ClassFunction.ofCharacter r₁ :=
    Subtype.ext (funext fun g ↦ by simp [hchar₁])
  have h₂ : irrepClassFunction ρ₂ = TauCeti.ClassFunction.ofCharacter r₂ :=
    Subtype.ext (funext fun g ↦ by simp [hchar₂])
  have hv₂ : (TauCeti.ClassFunction.ofCharacter r₂).1 ∈ TauCeti.virtualCharacters ℂ G :=
    h₂ ▸ irrepClassFunction_mem_virtualCharacters ρ₂
  rw [h₁, h₂, hermitianPairing_eq_characterPairing_of_mem_virtualCharacters _ hv₂,
    TauCeti.ClassFunction.characterPairing_ofCharacter_orthonormal]
  by_cases hρ : ρ₁ = ρ₂
  · rw [ite_eq_left hρ, ite_eq_left]
    refine Representation.nonempty_equiv_of_character_eq_of_isIrreducible r₁ r₂ ?_
    rw [hchar₁, hchar₂, hρ]
  · rw [ite_eq_right hρ, ite_eq_right]
    rintro ⟨e⟩
    apply hρ
    apply Subtype.ext
    rw [← hchar₁, ← hchar₂]
    exact (Representation.char_iso e).symm

theorem hermitianPairing_irrepClassFunction_self [Fintype G]
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    hermitianPairing (irrepClassFunction ρ) (irrepClassFunction ρ) = 1 := by
  classical
  simp

theorem hermitianPairing_irrepClassFunction_of_ne [Fintype G]
    {ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G} (h : ρ₁ ≠ ρ₂) :
    hermitianPairing (irrepClassFunction ρ₁) (irrepClassFunction ρ₂) = 0 := by
  classical
  simp [h]

/-- Embed a linear character `χ : G →* ℂˣ` as a `TauCeti.ClassFunction ℂ G`. -/
def linearCharClassFunction (χ : G →* ℂˣ) : TauCeti.ClassFunction ℂ G :=
  ⟨fun g ↦ (χ g : ℂ), MonoidHom.comp_mem_classFunction χ Units.val⟩

theorem linearCharClassFunction_def (χ : G →* ℂˣ) :
    (linearCharClassFunction χ).1 = fun g ↦ (χ g : ℂ) :=
  (rfl)

@[simp, grind =]
theorem linearCharClassFunction_apply (χ : G →* ℂˣ) (g : G) :
    (linearCharClassFunction χ).1 g = (χ g : ℂ) :=
  (rfl)

/-- Every linear complex character lies in `TauCeti.virtualCharacters ℂ G`. -/
theorem linearCharClassFunction_mem_virtualCharacters (χ : G →* ℂˣ) :
    (linearCharClassFunction χ).1 ∈ TauCeti.virtualCharacters ℂ G := by
  have hchar : (FDRep.ofLinearCharacter (k := ℂ) χ).character = (linearCharClassFunction χ).1 :=
    funext fun g ↦ FDRep.char_ofLinearCharacter χ g
  rw [← hchar]
  exact TauCeti.character_mem_virtualCharacters _

end CharacterBridges

/-! ### Quotient dual group and its action on irreducible characters -/

/-- The group of linear characters of the quotient `G ⧸ N`. -/
abbrev QuotientDual {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :=
  (G ⧸ N) →* ℂˣ

section QuotientDual

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Inflation of a linear character of `G ⧸ N` to a linear character of `G`. -/
def inflateLinearChar (χ : QuotientDual N) : G →* ℂˣ :=
  χ.comp (QuotientGroup.mk' N)

theorem inflateLinearChar_def (χ : QuotientDual N) :
    inflateLinearChar N χ = χ.comp (QuotientGroup.mk' N) :=
  (rfl)

@[simp, grind =]
theorem inflateLinearChar_apply (χ : QuotientDual N) (g : G) :
    inflateLinearChar N χ g = χ (QuotientGroup.mk g) :=
  (rfl)

theorem inflateLinearChar_apply_of_mem (χ : QuotientDual N) {g : G} (hg : g ∈ N) :
    inflateLinearChar N χ g = 1 := by
  rw [inflateLinearChar_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]

@[simp, grind =]
theorem inflateLinearChar_one : inflateLinearChar N (1 : QuotientDual N) = 1 := by
  ext g
  simp

@[simp, grind =]
theorem inflateLinearChar_mul (χ₁ χ₂ : QuotientDual N) :
    inflateLinearChar N (χ₁ * χ₂) = inflateLinearChar N χ₁ * inflateLinearChar N χ₂ := by
  ext g
  simp

/-- Inflation from `G ⧸ N` to `G` is injective on linear characters. -/
theorem inflateLinearChar_injective : Function.Injective (inflateLinearChar N) := by
  intro χ₁ χ₂ h
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact DFunLike.congr_fun h g

/-- For a normal subgroup `N` of a finite group `G` with abelian quotient, the dual group
`QuotientDual N` has the same cardinality as `G ⧸ N`. -/
theorem card_quotientDual [Finite G] {N : Subgroup G} [N.Normal] [IsMulCommutative (G ⧸ N)] :
    Nat.card (QuotientDual N) = Nat.card (G ⧸ N) := by
  open scoped IsMulCommutative in
  have : NeZero (Monoid.exponent (G ⧸ N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  open scoped IsMulCommutative in
  have : NeZero ((Monoid.exponent (G ⧸ N) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  open scoped IsMulCommutative in
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ N) ℂ

/-- For a normal subgroup `N` of a finite group `G` with abelian quotient, the cardinality of
`QuotientDual N` equals the index `N.index`. -/
theorem card_quotientDual_eq_index [Finite G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative (G ⧸ N)] :
    Nat.card (QuotientDual N) = N.index := by
  rw [card_quotientDual, Subgroup.index_eq_card]

/-- Scalar action of `QuotientDual N` on `TauCeti.irreducibleCharacters ℂ G` by twisting with the
inflated linear character. -/
instance instSMulQuotientDualIrreducibleCharacters :
    SMul (QuotientDual N) (TauCeti.irreducibleCharacters ℂ G) where
  smul χ ρ :=
    ⟨fun g ↦ (χ (QuotientGroup.mk g) : ℂ) * ρ.1 g, by
      obtain ⟨n, r, hr, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ρ.2
      let r' := Representation.charTwist (inflateLinearChar N χ) r
      have : r'.IsIrreducible := Representation.isIrreducible_charTwist _ _
      have hmem : r'.character ∈ TauCeti.irreducibleCharacters ℂ G :=
        TauCeti.character_mem_irreducibleCharacters r'
      have heq : r'.character = fun g : G ↦ (χ (QuotientGroup.mk g) : ℂ) * ρ.1 g := by
        funext g
        simp [r', Representation.char_charTwist, hchar]
      exact heq ▸ hmem⟩

@[simp, grind =]
theorem smul_irreducibleCharacters_apply (χ : QuotientDual N)
    (ρ : TauCeti.irreducibleCharacters ℂ G) (g : G) :
    (χ • ρ).1 g = (χ (QuotientGroup.mk g) : ℂ) * ρ.1 g :=
  (rfl)

/-- Multiplicative group action of `QuotientDual N` on `TauCeti.irreducibleCharacters ℂ G`. -/
instance instMulActionQuotientDualIrreducibleCharacters :
    MulAction (QuotientDual N) (TauCeti.irreducibleCharacters ℂ G) where
  one_smul ρ := Subtype.ext (funext fun g ↦ by simp)
  mul_smul χ₁ χ₂ ρ := Subtype.ext (funext fun g ↦ by simp [mul_assoc])

theorem mem_stabilizer_quotientDual_iff (χ : QuotientDual N)
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    χ ∈ MulAction.stabilizer (QuotientDual N) ρ ↔
      ∀ g : G, (χ (QuotientGroup.mk g) : ℂ) * ρ.1 g = ρ.1 g := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, funext_iff]
  simp only [smul_irreducibleCharacters_apply]

theorem mem_orbit_quotientDual_iff (ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G) :
    ρ₁ ∈ MulAction.orbit (QuotientDual N) ρ₂ ↔
      ∃ χ : QuotientDual N, ∀ g : G, (χ (QuotientGroup.mk g) : ℂ) * ρ₂.1 g = ρ₁.1 g := by
  rw [MulAction.mem_orbit_iff]
  refine exists_congr fun χ ↦ ?_
  rw [Subtype.ext_iff, funext_iff]
  simp only [smul_irreducibleCharacters_apply]

@[simp, grind =]
theorem irrepClassFunction_smul (χ : QuotientDual N) (ρ : TauCeti.irreducibleCharacters ℂ G) :
    irrepClassFunction (χ • ρ) =
      classFunctionMul (linearCharClassFunction (inflateLinearChar N χ))
        (irrepClassFunction ρ) := by
  ext g
  simp

end QuotientDual

/-- The set of `QuotientDual N`-orbits on the irreducible complex characters of `G`. -/
abbrev IrrepOrbit (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :=
  MulAction.orbitRel.Quotient (QuotientDual N) (TauCeti.irreducibleCharacters ℂ G)

section Orbits

variable {G : Type*} [Group G]

/-- Finite instance on `TauCeti.irreducibleCharacters ℂ G` for a finite group `G`. -/
instance instFiniteIrreducibleCharacters [Finite G] :
    Finite (TauCeti.irreducibleCharacters ℂ G) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  infer_instance

/-- The cardinality of an orbit `o : IrrepOrbit G N`. -/
noncomputable def orbitCard {N : Subgroup G} [N.Normal] (o : IrrepOrbit G N) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient.orbit o)

theorem orbitCard_def {N : Subgroup G} [N.Normal] (o : IrrepOrbit G N) :
    orbitCard o = Nat.card (MulAction.orbit (QuotientDual N) o.out) := by
  rw [orbitCard, MulAction.orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq']

@[simp, grind =]
theorem orbitCard_mk {N : Subgroup G} [N.Normal]
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) =
      Nat.card (MulAction.orbit (QuotientDual N) ρ) := by
  rw [orbitCard, MulAction.orbitRel.Quotient.orbit_mk]

/-- Every `QuotientDual N`-orbit on irreducible characters of a finite group is nonempty and
finite, hence has positive cardinality. -/
theorem orbitCard_pos [Finite G] {N : Subgroup G} [N.Normal] (o : IrrepOrbit G N) :
    0 < orbitCard o := by
  rw [orbitCard_def]
  have : Nonempty (MulAction.orbit (QuotientDual N) o.out) :=
    ⟨⟨o.out, MulAction.mem_orbit_self _⟩⟩
  exact Nat.card_pos

/-- Orbit-stabilizer cardinality identity for the action of `QuotientDual N` on
`TauCeti.irreducibleCharacters ℂ G`. -/
theorem orbitCard_mul_card_stabilizer {N : Subgroup G} [N.Normal]
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) *
        Nat.card (MulAction.stabilizer (QuotientDual N) ρ) =
      Nat.card (QuotientDual N) := by
  rw [orbitCard_mk, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (QuotientDual N) ρ)]
  exact Subgroup.index_mul_card (MulAction.stabilizer (QuotientDual N) ρ)

/-- The cardinality of each `QuotientDual N`-orbit divides the index `N.index`. -/
theorem orbitCard_dvd_index [Finite G] {N : Subgroup G} [N.Normal] [IsMulCommutative (G ⧸ N)]
    (o : IrrepOrbit G N) :
    orbitCard o ∣ N.index := by
  induction o using Quotient.inductionOn' with | _ ρ =>
  refine ⟨Nat.card (MulAction.stabilizer (QuotientDual N) ρ), ?_⟩
  rw [orbitCard_mul_card_stabilizer, card_quotientDual_eq_index]

/-- The sum of orbit cardinalities over `IrrepOrbit G N` equals the number of conjugacy classes
of `G`. -/
theorem sum_orbitCard_eq_card_conjClasses [Finite G] {N : Subgroup G} [N.Normal]
    [Fintype (IrrepOrbit G N)] :
    ∑ o : IrrepOrbit G N, orbitCard o = Nat.card (ConjClasses G) := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  let _ : Fintype (TauCeti.irreducibleCharacters ℂ G) := Fintype.ofFinite _
  let _ (o : IrrepOrbit G N) :
      Fintype {ρ : TauCeti.irreducibleCharacters ℂ G // Quotient.mk'' ρ = o} :=
    Fintype.ofFinite _
  have hfiber (o : IrrepOrbit G N) :
      orbitCard o = Nat.card {ρ : TauCeti.irreducibleCharacters ℂ G // Quotient.mk'' ρ = o} := by
    rw [orbitCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ ↦ ?_)
    exact MulAction.orbitRel.Quotient.mem_orbit
  calc
    ∑ o : IrrepOrbit G N, orbitCard o =
        ∑ o : IrrepOrbit G N,
          Fintype.card {ρ : TauCeti.irreducibleCharacters ℂ G // Quotient.mk'' ρ = o} := by
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [hfiber o, Nat.card_eq_fintype_card]
    _ = Fintype.card (TauCeti.irreducibleCharacters ℂ G) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        (Equiv.sigmaFiberEquiv (Quotient.mk'' : TauCeti.irreducibleCharacters ℂ G → IrrepOrbit G N))
    _ = Nat.card (ConjClasses G) := by
      rw [← Nat.card_eq_fintype_card, TauCeti.card_irreducibleCharacters ℂ G]

/-- The common kernel in `G ⧸ N` of all characters in the stabilizer of `ρ` under
`QuotientDual N`. -/
def commonKer (N : Subgroup G) [N.Normal] (ρ : TauCeti.irreducibleCharacters ℂ G) :
    Subgroup (G ⧸ N) :=
  ⨅ χ ∈ MulAction.stabilizer (QuotientDual N) ρ, χ.ker

theorem commonKer_def (N : Subgroup G) [N.Normal] (ρ : TauCeti.irreducibleCharacters ℂ G) :
    commonKer N ρ = ⨅ χ ∈ MulAction.stabilizer (QuotientDual N) ρ, χ.ker :=
  (rfl)

@[simp, grind =]
theorem mem_commonKer_iff (N : Subgroup G) [N.Normal]
    (ρ : TauCeti.irreducibleCharacters ℂ G) (x : G ⧸ N) :
    x ∈ commonKer N ρ ↔ ∀ χ ∈ MulAction.stabilizer (QuotientDual N) ρ, χ x = 1 := by
  simp [commonKer_def]

theorem mem_commonKer_mk_iff (N : Subgroup G) [N.Normal]
    (ρ : TauCeti.irreducibleCharacters ℂ G) (q : G) :
    QuotientGroup.mk q ∈ commonKer N ρ ↔
      ∀ χ ∈ MulAction.stabilizer (QuotientDual N) ρ, χ (QuotientGroup.mk q) = 1 :=
  mem_commonKer_iff N ρ (QuotientGroup.mk q)

/-- The common stabilizer kernel depends only on the `QuotientDual N`-orbit of `ρ`. -/
theorem commonKer_eq_of_mk_eq {N : Subgroup G} [N.Normal]
    {ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G}
    (h : (Quotient.mk'' ρ₁ : IrrepOrbit G N) = Quotient.mk'' ρ₂) :
    commonKer N ρ₁ = commonKer N ρ₂ := by
  obtain ⟨ψ, hψ⟩ := Quotient.exact' h
  have hstab :
      MulAction.stabilizer (QuotientDual N) ρ₁ = MulAction.stabilizer (QuotientDual N) ρ₂ := by
    ext χ
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← hψ, ← mul_smul,
      mul_comm χ ψ, mul_smul]
    exact smul_left_cancel_iff ψ
  rw [commonKer_def, commonKer_def, hstab]

/-- For a finite group `G` with abelian quotient `G ⧸ N`, the cardinality of the common stabilizer
kernel of `ρ` equals the cardinality of the `QuotientDual N`-orbit of `ρ`. -/
theorem card_commonKer [Finite G] {N : Subgroup G} [N.Normal] [IsMulCommutative (G ⧸ N)]
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    Nat.card (commonKer N ρ) = orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) := by
  open scoped IsMulCommutative in
  have : NeZero (Monoid.exponent (G ⧸ N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  open scoped IsMulCommutative in
  have : NeZero ((Monoid.exponent (G ⧸ N) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  open scoped IsMulCommutative in
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QuotientDual N)) := by
    rw [Monoid.exponent_eq_of_mulEquiv
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G ⧸ N) ℂ).some]
    infer_instance
  open scoped IsMulCommutative in
  let e : (QuotientDual N →* ℂˣ) ≃* (G ⧸ N) := CommGroup.monoidHomMonoidHomEquiv (G ⧸ N) ℂ
  let H := MulAction.stabilizer (QuotientDual N) ρ
  let D := (CommGroup.subgroupOrderIsoSubgroupMonoidHom (QuotientDual N) ℂ H).ofDual
  have hmem (x : G ⧸ N) : x ∈ commonKer N ρ ↔ e.symm x ∈ D := by
    rw [mem_commonKer_iff, CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
    refine forall₂_congr fun χ _ ↦ ?_
    have happly := CommGroup.apply_monoidHomMonoidHomEquiv (G := G ⧸ N) (M := ℂ) χ (e.symm x)
    rw [MulEquiv.apply_symm_apply] at happly
    rw [happly]
  have hequiv : commonKer N ρ ≃ D :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e.symm x, (hmem x).mp hx⟩
      invFun := fun ⟨φ, hφ⟩ ↦ ⟨e φ, (hmem (e φ)).mpr (by simpa using hφ)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.apply_symm_apply x)
      right_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (e.symm_apply_apply φ) }
  rw [Nat.card_congr hequiv]
  open scoped IsMulCommutative in
  rw [CommGroup.card_subgroupOrderIsoSubgroupMonoidHom (M := ℂ) H,
    orbitCard_mk, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (QuotientDual N) ρ)]

end Orbits

/-! ### Coset conjugacy classes, non-vanishing orbits, indicator, and character matrix -/

section Cosets

variable {G : Type*} [Group G]

/-- The canonical projection from conjugacy classes of `G` to `G ⧸ N` when `G ⧸ N` is abelian. -/
def conjClassQuotientMap (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)] :
    ConjClasses G → G ⧸ N :=
  Quotient.lift (QuotientGroup.mk' N) fun _ _ hab ↦ by
    open scoped IsMulCommutative in
    exact isConj_iff_eq.1 ((QuotientGroup.mk' N).map_isConj hab)

theorem conjClassQuotientMap_def (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (C : ConjClasses G) :
    conjClassQuotientMap N C = QuotientGroup.mk C.exists_rep.choose := by
  conv_lhs => rw [← C.exists_rep.choose_spec]
  rfl

@[simp, grind =]
theorem conjClassQuotientMap_mk (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (g : G) :
    conjClassQuotientMap N (ConjClasses.mk g) = QuotientGroup.mk g := by
  rw [conjClassQuotientMap]
  rfl

theorem conjClassQuotientMap_eq_mk_of_mem {N : Subgroup G} [N.Normal] [IsMulCommutative (G ⧸ N)]
    {C : ConjClasses G} {g : G} (hg : g ∈ C.carrier) :
    conjClassQuotientMap N C = QuotientGroup.mk g := by
  rw [← ConjClasses.mem_carrier_iff_mk_eq.mp hg, conjClassQuotientMap_mk]

/-- The set `J_q` of conjugacy classes of `G` contained in the coset `qN`. -/
def cosetConjClasses (N : Subgroup G) (q : G) : Set (ConjClasses G) :=
  {C | C.carrier ⊆ q • (N : Set G)}

theorem cosetConjClasses_def (N : Subgroup G) (q : G) :
    cosetConjClasses N q = {C : ConjClasses G | C.carrier ⊆ q • (N : Set G)} :=
  (rfl)

theorem mem_cosetConjClasses_iff_subset (N : Subgroup G) (q : G)
    (C : ConjClasses G) :
    C ∈ cosetConjClasses N q ↔ C.carrier ⊆ q • (N : Set G) :=
  Iff.rfl

private theorem mem_smul_subgroup_iff (N : Subgroup G) (q x : G) :
    x ∈ q • (N : Set G) ↔ (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk q := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact QuotientGroup.eq.mpr (by simpa using N.inv_mem hn)
  · intro h
    refine ⟨q⁻¹ * x, QuotientGroup.eq.mp h.symm, by simp⟩

@[simp, grind =]
theorem mem_cosetConjClasses_iff (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (q : G) (C : ConjClasses G) :
    C ∈ cosetConjClasses N q ↔ conjClassQuotientMap N C = QuotientGroup.mk q := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [mem_cosetConjClasses_iff_subset, conjClassQuotientMap_mk]
  constructor
  · intro h
    exact (mem_smul_subgroup_iff N q g).mp (h ConjClasses.mem_carrier_mk)
  · intro h x hx
    rw [mem_smul_subgroup_iff]
    rw [← conjClassQuotientMap_eq_mk_of_mem hx, conjClassQuotientMap_mk]
    exact h

@[simp 1100, grind =]
theorem mk_mem_cosetConjClasses_iff (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (q g : G) :
    ConjClasses.mk g ∈ cosetConjClasses N q ↔
      (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk q := by
  simp

/-- Coset conjugacy classes `J_q` depend only on the coset `qN`. -/
theorem cosetConjClasses_eq_of_mk_eq {N : Subgroup G} {q₁ q₂ : G}
    (h : (QuotientGroup.mk q₁ : G ⧸ N) = QuotientGroup.mk q₂) :
    cosetConjClasses N q₁ = cosetConjClasses N q₂ := by
  have hcoset : q₁ • (N : Set G) = q₂ • (N : Set G) := by
    ext x
    simp only [mem_smul_subgroup_iff, h]
  simp only [cosetConjClasses_def, hcoset]

/-- The set `R_q` of `QuotientDual N`-orbits `[ρ]` on `TauCeti.irreducibleCharacters ℂ G` such that
`ρ` is not identically zero on `qN`. -/
def cosetNonzeroOrbits (N : Subgroup G) [N.Normal] (q : G) : Set (IrrepOrbit G N) :=
  {o | ∃ g ∈ q • (N : Set G), o.out.1 g ≠ 0}

private theorem exists_ne_zero_iff_of_mk_eq {N : Subgroup G} [N.Normal] (q : G)
    {ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G}
    (h : (Quotient.mk'' ρ₁ : IrrepOrbit G N) = Quotient.mk'' ρ₂) :
    (∃ g ∈ q • (N : Set G), ρ₁.1 g ≠ 0) ↔ ∃ g ∈ q • (N : Set G), ρ₂.1 g ≠ 0 := by
  obtain ⟨χ, rfl⟩ := Quotient.exact' h
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
  rw [smul_irreducibleCharacters_apply, mul_ne_zero_iff, and_iff_right (Units.ne_zero _)]

theorem cosetNonzeroOrbits_def (N : Subgroup G) [N.Normal] (q : G) :
    cosetNonzeroOrbits N q =
      {o : IrrepOrbit G N | ∃ g ∈ q • (N : Set G), o.out.1 g ≠ 0} :=
  (rfl)

@[simp, grind =]
theorem mk_mem_cosetNonzeroOrbits_iff (N : Subgroup G) [N.Normal] (q : G)
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    (Quotient.mk'' ρ : IrrepOrbit G N) ∈ cosetNonzeroOrbits N q ↔
      ∃ g ∈ q • (N : Set G), ρ.1 g ≠ 0 := by
  rw [cosetNonzeroOrbits_def, Set.mem_ofPred_eq]
  exact exists_ne_zero_iff_of_mk_eq q (Quotient.out_eq' (Quotient.mk'' ρ : IrrepOrbit G N))

theorem mem_cosetNonzeroOrbits_iff_exists (N : Subgroup G) [N.Normal] (q : G)
    (o : IrrepOrbit G N) :
    o ∈ cosetNonzeroOrbits N q ↔
      ∃ ρ : TauCeti.irreducibleCharacters ℂ G,
        Quotient.mk'' ρ = o ∧ ∃ g ∈ q • (N : Set G), ρ.1 g ≠ 0 := by
  induction o using Quotient.inductionOn' with | _ ρ =>
  rw [mk_mem_cosetNonzeroOrbits_iff]
  constructor
  · intro h
    exact ⟨ρ, rfl, h⟩
  · rintro ⟨ρ', hρ', h⟩
    exact (exists_ne_zero_iff_of_mk_eq q hρ').mp h

/-- Non-vanishing orbits `R_q` depend only on the coset `qN`. -/
theorem cosetNonzeroOrbits_eq_of_mk_eq {N : Subgroup G} [N.Normal] {q₁ q₂ : G}
    (h : (QuotientGroup.mk q₁ : G ⧸ N) = QuotientGroup.mk q₂) :
    cosetNonzeroOrbits N q₁ = cosetNonzeroOrbits N q₂ := by
  have hcoset : q₁ • (N : Set G) = q₂ • (N : Set G) := by
    ext x
    simp only [mem_smul_subgroup_iff, h]
  simp only [cosetNonzeroOrbits_def, hcoset]

/-- The coset indicator class function `π_q`, defined as the normalized Fourier sum over
`QuotientDual N`. -/
noncomputable def cosetIndicatorChar [Finite G] (N : Subgroup G) [N.Normal] (q : G) :
    TauCeti.ClassFunction ℂ G :=
  (Nat.card (QuotientDual N) : ℂ)⁻¹ •
    ∑ χ : QuotientDual N,
      star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) •
        linearCharClassFunction (inflateLinearChar N χ)

theorem cosetIndicatorChar_def [Finite G] (N : Subgroup G) [N.Normal] (q : G) :
    cosetIndicatorChar N q =
      (Nat.card (QuotientDual N) : ℂ)⁻¹ •
        ∑ χ : QuotientDual N,
          star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) •
            linearCharClassFunction (inflateLinearChar N χ) :=
  (rfl)

theorem cosetIndicatorChar_apply [Finite G] (N : Subgroup G) [N.Normal] (q g : G) :
    (cosetIndicatorChar N q).1 g =
      (Nat.card (QuotientDual N) : ℂ)⁻¹ *
        ∑ χ : QuotientDual N,
          star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) * ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ) := by
  rw [cosetIndicatorChar_def]
  simp only [SetLike.val_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, linearCharClassFunction_apply, inflateLinearChar_apply]

/-- The coset indicator class function `π_q` depends only on the coset `qN`. -/
theorem cosetIndicatorChar_eq_of_mk_eq [Finite G] {N : Subgroup G} [N.Normal] {q₁ q₂ : G}
    (h : (QuotientGroup.mk q₁ : G ⧸ N) = QuotientGroup.mk q₂) :
    cosetIndicatorChar N q₁ = cosetIndicatorChar N q₂ := by
  rw [cosetIndicatorChar_def, cosetIndicatorChar_def, h]

/-- The modified coset character matrix `M_q` indexed by non-vanishing `QuotientDual N`-orbits
`R_q` and coset conjugacy classes `J_q`, with respect to a chosen section `rep` of orbit
representatives. -/
noncomputable def cosetCharacterMatrix {N : Subgroup G} [N.Normal] (q : G)
    (rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G) :
    Matrix (cosetNonzeroOrbits N q) (cosetConjClasses N q) ℂ :=
  Matrix.of fun o C ↦
    ((Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o.1 : ℝ)) / Nat.card G)) : ℂ) *
      TauCeti.ClassFunction.toConjClasses (irrepClassFunction (rep o)) C.1

theorem cosetCharacterMatrix_def {N : Subgroup G} [N.Normal] (q : G)
    (rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G) :
    cosetCharacterMatrix q rep =
      Matrix.of fun o C ↦
        ((Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o.1 : ℝ)) / Nat.card G)) : ℂ) *
          TauCeti.ClassFunction.toConjClasses (irrepClassFunction (rep o)) C.1 :=
  (rfl)

@[simp, grind =]
theorem cosetCharacterMatrix_apply {N : Subgroup G} [N.Normal] (q : G)
    (rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G)
    (o : cosetNonzeroOrbits N q) (C : cosetConjClasses N q) :
    cosetCharacterMatrix q rep o C =
      ((Real.sqrt (((Nat.card C.1.carrier : ℝ) * (orbitCard o.1 : ℝ)) / Nat.card G)) : ℂ) *
        TauCeti.ClassFunction.toConjClasses (irrepClassFunction (rep o)) C.1 :=
  (rfl)

theorem cosetCharacterMatrix_apply_mk {N : Subgroup G} [N.Normal] (q : G)
    (rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G)
    (o : cosetNonzeroOrbits N q) {g : G} (hg : ConjClasses.mk g ∈ cosetConjClasses N q) :
    cosetCharacterMatrix q rep o ⟨ConjClasses.mk g, hg⟩ =
      ((Real.sqrt (((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o.1 : ℝ)) /
        Nat.card G)) : ℂ) * (rep o).1 g := by
  simp only [cosetCharacterMatrix_apply, TauCeti.ClassFunction.toConjClasses_mk,
    irrepClassFunction_apply]

/-- The default modified coset character matrix `M_q` using `Quotient.out` orbit representatives. -/
noncomputable def cosetCharacterMatrixDefault (N : Subgroup G) [N.Normal] (q : G) :
    Matrix (cosetNonzeroOrbits N q) (cosetConjClasses N q) ℂ :=
  cosetCharacterMatrix q fun o ↦ Quotient.out o.1

theorem cosetCharacterMatrixDefault_def (N : Subgroup G) [N.Normal] (q : G) :
    cosetCharacterMatrixDefault N q = cosetCharacterMatrix q (fun o ↦ Quotient.out o.1) :=
  (rfl)

@[simp, grind =]
theorem cosetCharacterMatrixDefault_apply (N : Subgroup G) [N.Normal] (q : G)
    (o : cosetNonzeroOrbits N q) (C : cosetConjClasses N q) :
    cosetCharacterMatrixDefault N q o C =
      cosetCharacterMatrix q (fun o ↦ Quotient.out o.1) o C :=
  (rfl)

end Cosets

end Papers.arxiv_2105_07247
