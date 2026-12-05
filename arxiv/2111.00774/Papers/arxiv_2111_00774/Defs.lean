module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Section 1 & Section 2 Foundations: $q$-ary Codes, Equivalence, and First-Order Reed–Muller Codes

This module formalizes Section 1 (*Introduction*) and the foundational definitions of Section 2
(*Generalized Reed–Muller codes*) of Alexander M. Romanov, *"On the number of $q$-ary
quasi-perfect codes with covering radius 2"* (`arXiv:2111.00774v1`):

1. **Section 1 code concepts on canonical carriers**:
   - Linear vs. nonlinear codes (`IsLinearCode`, `IsNonlinearCode`), even codewords and even codes
     (`IsEvenWord`, `IsEvenCode`, bridged over `ZMod 2` to `TauCeti.BinaryCode.IsEven`), perfect
     and quasi-perfect codes (`IsPerfectByRadii`, `IsQuasiPerfectCode`, bridged to
     `TauCeti.IsPerfectCode`), $(n, M, d; \rho)_q$ code parameter bundles (`HasCodeParameters`),
     affine-monomial equivalence of arbitrary $q$-ary codes (`AreEquivalentCodes`, bridged to
     right-multiplication `c ᵥ* M` by invertible monomial matrices), and `Pi.single` basis-word
     sum helpers.
2. **Section 2 generalized Reed–Muller code foundations**:
   - Polynomial evaluation characterization of `TauCeti.reedMullerCode`
     (`reedMullerCode_eq_image_eval_totalDegree_le`).
   - First-order Reed–Muller code ${RM}_q(1, m)$: reduced exponent characterization
     `reducedExponentsLE_one_eq`, dimension `finrank_reedMullerCode_one`
     ($\dim {RM}_q(1, m) = m + 1$), affine-linear form `mem_reedMullerCode_one_iff`, and two-weight
     characterization `hammingNorm_of_mem_reedMullerCode_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

/-! ### 1. Section 1: $q$-ary Codes, Parameters, Quasi-Perfectness, and Equivalence -/

section CodeDefinitions

variable {ι : Type*}

/-- A $q$-ary code `C ⊆ ι → F` is *linear* if it is the underlying set of an $F$-submodule
`L : LinearCode F ι` (Section 1, p. 1). -/
def IsLinearCode (F : Type*) [Semiring F] (C : Set (ι → F)) : Prop :=
  ∃ L : LinearCode F ι, (L : Set (ι → F)) = C

/-- Definitional expansion of `IsLinearCode`. -/
theorem isLinearCode_def (F : Type*) [Semiring F] (C : Set (ι → F)) :
    IsLinearCode F C ↔ ∃ L : LinearCode F ι, (L : Set (ι → F)) = C :=
  Iff.rfl

/-- Every `L : LinearCode F ι` satisfies `IsLinearCode F (L : Set (ι → F))`. -/
theorem isLinearCode_coe (F : Type*) [Semiring F] (L : LinearCode F ι) :
    IsLinearCode F (L : Set (ι → F)) :=
  ⟨L, rfl⟩

/-- A $q$-ary code `C ⊆ ι → F` is *nonlinear* if it is not a linear subspace of `ι → F`
(Section 1, p. 1). -/
def IsNonlinearCode (F : Type*) [Semiring F] (C : Set (ι → F)) : Prop :=
  ¬IsLinearCode F C

/-- Definitional expansion of `IsNonlinearCode`. -/
theorem isNonlinearCode_def (F : Type*) [Semiring F] (C : Set (ι → F)) :
    IsNonlinearCode F C ↔ ¬IsLinearCode F C :=
  Iff.rfl

/-- A codeword `c : ι → F` is *even* if the sum of its coordinates is zero:
$\sum_{i} c_i = 0$ (Section 1, p. 1). -/
def IsEvenWord [Fintype ι] {F : Type*} [AddCommMonoid F] (c : ι → F) : Prop :=
  ∑ i : ι, c i = 0

/-- Definitional expansion of `IsEvenWord`. -/
@[simp]
theorem isEvenWord_iff [Fintype ι] {F : Type*} [AddCommMonoid F] {c : ι → F} :
    IsEvenWord c ↔ ∑ i : ι, c i = 0 :=
  Iff.rfl

/-- A code `C ⊆ ι → F` is *even* if it contains only even codewords (Section 1, p. 1). -/
def IsEvenCode [Fintype ι] {F : Type*} [AddCommMonoid F] (C : Set (ι → F)) : Prop :=
  ∀ c ∈ C, IsEvenWord c

/-- Definitional expansion of `IsEvenCode`. -/
theorem isEvenCode_def [Fintype ι] {F : Type*} [AddCommMonoid F] (C : Set (ι → F)) :
    IsEvenCode C ↔ ∀ c ∈ C, IsEvenWord c :=
  Iff.rfl

/-- Over `ZMod 2`, a linear code `L` satisfies `IsEvenCode` if and only if it satisfies
`TauCeti.BinaryCode.IsEven L`. -/
theorem isEvenCode_coe_zmodTwo_iff [Fintype ι] (L : LinearCode (ZMod 2) ι) :
    IsEvenCode (L : Set (ι → ZMod 2)) ↔ BinaryCode.IsEven L := by
  rw [isEvenCode_def, BinaryCode.isEven_iff_one_mem_euclideanDual, Submodule.mem_euclideanDual]
  constructor
  · intro h c hc
    simpa [dotProduct] using h c hc
  · intro h c hc
    simpa [dotProduct] using h c hc

/-- A code `C ⊆ ι → F` is *perfect* in the radii sense of Section 1 if its covering radius equals
its packing radius: $\rho(\mathcal{C}) = e(\mathcal{C})$ (Section 1, p. 1). -/
def IsPerfectByRadii [Fintype ι] {F : Type*} [Fintype F] [DecidableEq F]
    (C : Set (ι → F)) : Prop :=
  coveringRadius C = packingRadius C

/-- Definitional expansion of `IsPerfectByRadii`. -/
theorem isPerfectByRadii_def [Fintype ι] {F : Type*} [Fintype F] [DecidableEq F]
    (C : Set (ι → F)) :
    IsPerfectByRadii C ↔ coveringRadius C = packingRadius C :=
  Iff.rfl

/-- Any nontrivial `t`-perfect code (`TauCeti.IsPerfectCode C t`) over a nontrivial alphabet with
`t < Fintype.card ι` satisfies `IsPerfectByRadii C` with `packingRadius C = t`. -/
theorem isPerfectByRadii_of_isPerfectCode [Fintype ι] {F : Type*} [Fintype F] [Nontrivial F]
    [DecidableEq F] {C : Set (ι → F)} {t : ℕ} (hperf : IsPerfectCode C t)
    (hC : C.Nontrivial) (ht : t < Fintype.card ι) :
    IsPerfectByRadii C ∧ packingRadius C = t := by
  have hd : C.hammingMinDist = 2 * t + 1 := hperf.hammingMinDist_eq hC ht
  have hcov : coveringRadius C = t := hperf.coveringRadius_eq hC ht
  have hpack : packingRadius C = t := by
    rw [packingRadius_def, hd]
    omega
  exact ⟨by rw [isPerfectByRadii_def, hcov, hpack], hpack⟩

/-- For a nontrivial code over a nontrivial alphabet with `packingRadius C < Fintype.card ι`,
`IsPerfectByRadii C` coincides with `TauCeti.IsPerfectCode C (packingRadius C)`. -/
theorem isPerfectByRadii_iff_isPerfectCode [Fintype ι] {F : Type*} [Fintype F] [Nontrivial F]
    [DecidableEq F] {C : Set (ι → F)} (hC : C.Nontrivial)
    (ht : packingRadius C < Fintype.card ι) :
    IsPerfectByRadii C ↔ IsPerfectCode C (packingRadius C) := by
  constructor
  · intro hperf
    rw [isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint]
    have hmin_pos : 1 ≤ C.hammingMinDist := by
      obtain ⟨a, _, b, _, hab, heq⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
      have had : 0 < hammingDist a b := hammingDist_pos.mpr hab
      omega
    have h2e : 2 * packingRadius C + 1 ≤ C.hammingMinDist := by
      rw [packingRadius_def]
      omega
    refine ⟨hC.nonempty, hperf.le,
      pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist h2e⟩
  · intro hperf
    exact (isPerfectByRadii_of_isPerfectCode hperf hC ht).1

/-- A code `C ⊆ ι → F` is *quasi-perfect* if its covering radius exceeds its packing radius by one:
$\rho(\mathcal{C}) = e(\mathcal{C}) + 1$ (Section 1, p. 1). -/
def IsQuasiPerfectCode [Fintype ι] {F : Type*} [Fintype F] [DecidableEq F]
    (C : Set (ι → F)) : Prop :=
  coveringRadius C = packingRadius C + 1

/-- Definitional expansion of `IsQuasiPerfectCode`. -/
@[simp]
theorem isQuasiPerfectCode_iff [Fintype ι] {F : Type*} [Fintype F] [DecidableEq F]
    {C : Set (ι → F)} :
    IsQuasiPerfectCode C ↔ coveringRadius C = packingRadius C + 1 :=
  Iff.rfl

/-- A code `C ⊆ ι → F` has parameters $(n, M, d; \rho)_q$ if the coordinate space has length
$n = |\iota|$, the code has cardinality $M = |C|$, minimum distance $d = d(C)$, and covering
radius $\rho = \rho(C)$ (Section 1, p. 2). -/
structure HasCodeParameters (F : Type*) [Fintype F] [Fintype ι] [DecidableEq F]
    (C : Set (ι → F)) (n M d ρ : ℕ) : Prop where
  length_eq : Fintype.card ι = n
  card_eq : C.ncard = M
  minDist_eq : C.hammingMinDist = d
  coveringRadius_eq : coveringRadius C = ρ

/-- Two $q$-ary codes `C₁, C₂ ⊆ ι → F` are *equivalent* if there exist a translation vector
`v : ι → F` and a monomial transformation `M ∈ monomialGroup F ι` such that
`C₂ = {v + M c | c ∈ C₁}` (Section 1, p. 1). -/
def AreEquivalentCodes (F : Type*) [CommSemiring F] (C₁ C₂ : Set (ι → F)) : Prop :=
  ∃ (v : ι → F) (M : monomialGroup F ι), C₂ = (fun c ↦ v + M.1 c) '' C₁

/-- Definitional expansion of `AreEquivalentCodes`. -/
theorem areEquivalentCodes_def (F : Type*) [CommSemiring F] (C₁ C₂ : Set (ι → F)) :
    AreEquivalentCodes F C₁ C₂ ↔
      ∃ (v : ι → F) (M : monomialGroup F ι), C₂ = (fun c ↦ v + M.1 c) '' C₁ :=
  Iff.rfl

/-- Matrix formulation of `AreEquivalentCodes` matching Section 1: `C₁` and `C₂` are equivalent
if and only if there exist `v : ι → F` and an invertible monomial matrix `M : Matrix ι ι F` such
that `C₂ = {v + c ᵥ* M | c ∈ C₁}`. -/
theorem areEquivalentCodes_iff_exists_monomialMatrix [Fintype ι] [DecidableEq ι]
    {F : Type*} [CommRing F] (C₁ C₂ : Set (ι → F)) :
    AreEquivalentCodes F C₁ C₂ ↔
      ∃ (v : ι → F) (M : Matrix ι ι F),
        (∃ (u : ι → Fˣ) (σ : Equiv.Perm ι),
          ∀ i j, M i j = if σ j = i then (u i : F) else 0) ∧
        C₂ = (fun c ↦ v + c ᵥ* M) '' C₁ := by
  rw [areEquivalentCodes_def]
  constructor
  · rintro ⟨v, g, hC⟩
    obtain ⟨u, e, hg⟩ := mem_monomialGroup.mp g.2
    let M : Matrix ι ι F := Matrix.of fun i j ↦ if e.symm j = i then (u i : F) else 0
    refine ⟨v, M, ⟨u, e.symm, fun i j ↦ rfl⟩, ?_⟩
    rw [hC]
    congr 1
    ext c j
    have hmul : (c ᵥ* M) j = (u (e.symm j) : F) * c (e.symm j) := by
      simp [vecMul, dotProduct, M, mul_comm]
    rw [← hg]
    simp [hmul, monomialEquiv_apply]
  · rintro ⟨v, M, ⟨u, σ, hM⟩, hC⟩
    refine ⟨v, ⟨monomialEquiv u σ.symm, monomialEquiv_mem_monomialGroup u σ.symm⟩, ?_⟩
    rw [hC]
    congr 1
    ext c j
    have hmul : (c ᵥ* M) j = (u (σ j) : F) * c (σ j) := by
      simp [vecMul, dotProduct, hM, mul_comm]
    simp [hmul, monomialEquiv_apply]

/-- `AreEquivalentCodes F` is reflexive. -/
theorem areEquivalentCodes_refl (F : Type*) [CommRing F] (C : Set (ι → F)) :
    AreEquivalentCodes F C C := by
  refine ⟨0, 1, ?_⟩
  ext x
  simp

/-- `AreEquivalentCodes F` is symmetric. -/
theorem areEquivalentCodes_symm {F : Type*} [CommRing F] {C₁ C₂ : Set (ι → F)}
    (h : AreEquivalentCodes F C₁ C₂) :
    AreEquivalentCodes F C₂ C₁ := by
  rcases h with ⟨v, M, rfl⟩
  refine ⟨-(M⁻¹.1 v), M⁻¹, ?_⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · intro hx
    refine ⟨v + M.1 x, ⟨x, hx, rfl⟩, ?_⟩
    change -(M.1.symm v) + M.1.symm (v + M.1 x) = x
    rw [map_add, LinearEquiv.symm_apply_apply, neg_add_cancel_left]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change -(M.1.symm v) + M.1.symm (v + M.1 y) ∈ C₁
    rwa [map_add, LinearEquiv.symm_apply_apply, neg_add_cancel_left]

/-- `AreEquivalentCodes F` is transitive. -/
theorem areEquivalentCodes_trans {F : Type*} [CommRing F] {C₁ C₂ C₃ : Set (ι → F)}
    (h₁₂ : AreEquivalentCodes F C₁ C₂) (h₂₃ : AreEquivalentCodes F C₂ C₃) :
    AreEquivalentCodes F C₁ C₃ := by
  rcases h₁₂ with ⟨v₁, M₁, rfl⟩
  rcases h₂₃ with ⟨v₂, M₂, rfl⟩
  refine ⟨v₂ + M₂.1 v₁, M₂ * M₁, ?_⟩
  ext x
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  have hmul : v₂ + M₂.1 (v₁ + M₁.1 c) = (v₂ + M₂.1 v₁) + (M₂ * M₁).1 c := by
    change v₂ + M₂.1 (v₁ + M₁.1 c) = (v₂ + M₂.1 v₁) + (M₂.1 * M₁.1) c
    rw [map_add, add_assoc, mul_apply_eq_comp]
  rw [hmul]

/-- `AreEquivalentCodes F` is an equivalence relation on `Set (ι → F)`. -/
theorem areEquivalentCodes_equivalence (F : Type*) [CommRing F] :
    Equivalence (AreEquivalentCodes F (ι := ι)) :=
  ⟨areEquivalentCodes_refl F, areEquivalentCodes_symm, areEquivalentCodes_trans⟩

/-- If `C₁` is a linear code, `AreEquivalentCodes F C₁ C₂`, and `0 ∈ C₂`, then `C₂` is also a
linear code. -/
theorem AreEquivalentCodes.isLinearCode_of_zero_mem {F : Type*} [CommRing F]
    {C₁ C₂ : Set (ι → F)} (hlin : IsLinearCode F C₁) (heq : AreEquivalentCodes F C₁ C₂)
    (h0 : (0 : ι → F) ∈ C₂) :
    IsLinearCode F C₂ := by
  rcases hlin with ⟨L, rfl⟩
  rcases heq with ⟨v, M, rfl⟩
  rcases h0 with ⟨c₀, hc₀, hc₀_eq⟩
  have hv : v = -(M.1 c₀) := eq_neg_of_add_eq_zero_left hc₀_eq
  refine ⟨L.map (M.1 : (ι → F) →ₗ[F] (ι → F)), ?_⟩
  ext y
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + c₀, Submodule.add_mem _ hx hc₀, ?_⟩
    rw [hv, map_add]
    abel
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - c₀, Submodule.sub_mem _ hx hc₀, ?_⟩
    rw [hv, map_sub]
    abel

/-- Translating a nonempty code `C` by any chosen codeword `c₀ ∈ C` yields an equivalent code
containing `0`. -/
theorem exists_areEquivalentCodes_zero_mem {F : Type*} [CommRing F] {C : Set (ι → F)}
    (hC : C.Nonempty) :
    ∃ C' : Set (ι → F), AreEquivalentCodes F C C' ∧ (0 : ι → F) ∈ C' := by
  obtain ⟨c₀, hc₀⟩ := hC
  refine ⟨(fun c ↦ -c₀ + c) '' C, ⟨-c₀, 1, rfl⟩, ⟨c₀, hc₀, by simp⟩⟩

/-- An affine-monomial transformation `c ↦ v + M c` is bijective and preserves Hamming distance. -/
theorem hammingDist_add_monomial [Fintype ι] {F : Type*} [CommRing F] [DecidableEq F]
    (v : ι → F) (M : monomialGroup F ι) (x y : ι → F) :
    hammingDist (v + M.1 x) (v + M.1 y) = hammingDist x y := by
  obtain ⟨u, e, hM⟩ := mem_monomialGroup.mp M.2
  rw [← hM, hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
  have hsub : -(v + monomialEquiv u e x) + (v + monomialEquiv u e y) =
      monomialEquiv u e (-x + y) := by
    rw [map_add, map_neg]
    abel
  rw [hsub, hammingNorm_monomialEquiv]

/-- An affine-monomial transformation `c ↦ v + M c` is an equivalence `(ι → F) ≃ (ι → F)`. -/
@[expose]
def affineMonomialEquiv {F : Type*} [CommRing F] (v : ι → F) (M : monomialGroup F ι) :
    (ι → F) ≃ (ι → F) where
  toFun c := v + M.1 c
  invFun c := M.1.symm (-v + c)
  left_inv c := by simp
  right_inv c := by simp

@[simp]
theorem affineMonomialEquiv_apply {F : Type*} [CommRing F] (v : ι → F) (M : monomialGroup F ι)
    (c : ι → F) :
    affineMonomialEquiv v M c = v + M.1 c :=
  rfl

@[simp]
theorem affineMonomialEquiv_symm_apply {F : Type*} [CommRing F] (v : ι → F)
    (M : monomialGroup F ι) (c : ι → F) :
    (affineMonomialEquiv v M).symm c = M.1.symm (-v + c) :=
  rfl

/-- Equivalent codes have the same cardinality, minimum distance, packing radius, and covering
radius. -/
theorem AreEquivalentCodes.hasCodeParameters_iff [Fintype ι] {F : Type*} [CommRing F]
    [Fintype F] [DecidableEq F] {C₁ C₂ : Set (ι → F)} (heq : AreEquivalentCodes F C₁ C₂)
    {n M d ρ : ℕ} :
    HasCodeParameters F C₁ n M d ρ ↔ HasCodeParameters F C₂ n M d ρ := by
  suffices ∀ {A B : Set (ι → F)}, AreEquivalentCodes F A B →
      HasCodeParameters F A n M d ρ → HasCodeParameters F B n M d ρ from
    ⟨this heq, this (areEquivalentCodes_symm heq)⟩
  rintro A B ⟨v, g, rfl⟩ ⟨hlen, hcard, hdist, hcov⟩
  let φ := affineMonomialEquiv v g
  have hφ_inj : Function.Injective φ := φ.injective
  have hdist_eq : ((fun c ↦ v + g.1 c) '' A).hammingMinDist = A.hammingMinDist :=
    Set.hammingMinDist_image (fun c ↦ v + g.1 c) (fun x _ y _ _ ↦ hammingDist_add_monomial v g x y)
  have hinf_eq : ∀ y : ι → F,
      hammingDistInf (φ y) ((fun c ↦ v + g.1 c) '' A) = hammingDistInf y A := by
    intro y
    rw [hammingDistInf_def, hammingDistInf_def, Set.image_image]
    congr 1
    ext k
    simp only [Set.mem_image]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    rw [affineMonomialEquiv_apply, hammingDist_add_monomial]
  have hcov_eq : coveringRadius ((fun c ↦ v + g.1 c) '' A) = coveringRadius A := by
    classical
    rw [coveringRadius_def, coveringRadius_def]
    by_cases hA : A.Nonempty
    · have hA' : ((fun c ↦ v + g.1 c) '' A).Nonempty := hA.image _
      rw [ite_eq_left hA, ite_eq_left hA']
      congr 1
      ext k
      simp only [Set.mem_range]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨y, rfl⟩ := φ.surjective z
        exact ⟨y, (hinf_eq y).symm⟩
      · rintro ⟨y, rfl⟩
        exact ⟨φ y, hinf_eq y⟩
    · have hA' : ¬((fun c ↦ v + g.1 c) '' A).Nonempty := by simp [hA]
      rw [ite_eq_right hA, ite_eq_right hA']
  exact ⟨hlen, (Set.ncard_image_of_injective A hφ_inj).trans hcard,
    hdist_eq.trans hdist, hcov_eq.trans hcov⟩

/-- Equivalent codes are simultaneously quasi-perfect. -/
theorem AreEquivalentCodes.isQuasiPerfectCode_iff [Fintype ι] {F : Type*} [CommRing F]
    [Fintype F] [DecidableEq F] {C₁ C₂ : Set (ι → F)} (heq : AreEquivalentCodes F C₁ C₂) :
    IsQuasiPerfectCode C₁ ↔ IsQuasiPerfectCode C₂ := by
  have hparams : HasCodeParameters F C₁ (Fintype.card ι) C₁.ncard C₁.hammingMinDist
      (coveringRadius C₁) := ⟨rfl, rfl, rfl, rfl⟩
  have h₂ := (heq.hasCodeParameters_iff).mp hparams
  simp only [IsQuasiPerfectCode, packingRadius_def, h₂.minDist_eq, h₂.coveringRadius_eq]

/-- Summing `a * Pi.single P 1` scaled against a vector-valued function `f` selects `a • f P`. -/
theorem sum_smul_piSingle_one [Fintype ι] [DecidableEq ι] {F V : Type*} [Semiring F]
    [AddCommMonoid V] [Module F V] (P : ι) (a : F) (f : ι → V) :
    ∑ Q : ι, (a * (Pi.single P (1 : F) : ι → F) Q) • f Q = a • f P := by
  rw [Finset.sum_eq_single P]
  · simp
  · intro Q _ hQP
    simp [Pi.single_eq_of_ne hQP]
  · simp

end CodeDefinitions

/-! ### 2. Section 2: Generalized Reed–Muller Code Foundations and ${RM}_q(1, m)$ -/

section ReedMullerFoundations

variable (F : Type*) [Field F] [Fintype F]

/-- The generalized Reed–Muller code `TauCeti.reedMullerCode F (r : ℤ) m` coincides with the set of
evaluations `(f(P))_{P ∈ F^m}` of multivariate polynomials `f ∈ F[X₁, …, Xₘ]` of total degree at
most `r` (Section 2, p. 2). -/
theorem reedMullerCode_eq_image_eval_totalDegree_le (r m : ℕ) :
    (reedMullerCode F (r : ℤ) m : Set ((Fin m → F) → F)) =
      (evalFuncLinearMap F m) '' {f : MvPolynomial (Fin m) F | f.totalDegree ≤ r} := by
  let S : Submodule F (MvPolynomial (Fin m) F) :=
    { carrier := {f : MvPolynomial (Fin m) F | f.totalDegree ≤ r}
      add_mem' := fun {a b} ha hb ↦ (MvPolynomial.totalDegree_add a b).trans (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ (MvPolynomial.totalDegree_smul_le c a).trans ha }
  change (reedMullerCode F (r : ℤ) m : Set ((Fin m → F) → F)) =
    ((S.map (evalFuncLinearMap F m) : Submodule F ((Fin m → F) → F)) : Set ((Fin m → F) → F))
  congr 1
  refine le_antisymm ?_ ?_
  · rw [reedMullerCode_def, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨_, hisum⟩
    let d : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm i
    refine ⟨MvPolynomial.monomial d 1, ?_, evalFuncLinearMap_monomial_one F d⟩
    change (MvPolynomial.monomial d (1 : F)).totalDegree ≤ r
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    have hsum : (d.sum fun _ e ↦ e) = ∑ j : Fin m, i j :=
      Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
    rw [hsum]
    exact Int.le_of_ofNat_le_ofNat (by simpa using hisum)
  · rintro _ ⟨f, hf, rfl⟩
    exact eval_mem_reedMullerCode_of_totalDegree_le F hf

omit [Fintype F] in
/-- At a standard basis exponent `Pi.single j 1`, `monomialFun F (Pi.single j 1)` is the $j$-th
coordinate projection `P ↦ P j`. -/
theorem monomialFun_single_one {m : ℕ} (j : Fin m) :
    monomialFun F (Pi.single j 1 : Fin m → ℕ) = fun P : Fin m → F ↦ P j := by
  ext P
  rw [monomialFun_apply]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · simp

/-- The reduced exponent tuples of sum at most `1` in `m` variables over a finite field `F` are
precisely `0` and the standard unit tuples `Pi.single j 1` (`j : Fin m`). -/
theorem reducedExponentsLE_one_eq (m : ℕ) :
    reducedExponentsLE (Fintype.card F) 1 m =
      insert (0 : Fin m → ℕ) (Finset.univ.image fun j : Fin m ↦ (Pi.single j 1 : Fin m → ℕ)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  ext i
  simp only [mem_reducedExponentsLE_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, hsum⟩
    have hsum_nat : ∑ j : Fin m, i j ≤ 1 := by
      have : ((∑ j : Fin m, i j : ℕ) : ℤ) ≤ 1 := by simpa using hsum
      exact Int.le_of_ofNat_le_ofNat this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum_nat with h0 | h1
    · left
      ext j
      exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
    · right
      have hex : ∃ j : Fin m, i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin m, i j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
        omega
      rcases hex with ⟨j₀, hj₀⟩
      refine ⟨j₀, ?_⟩
      have hrest : ∑ j ∈ Finset.univ.erase j₀, i j + i j₀ = 1 := by
        rwa [Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
      have hj₀_eq : i j₀ = 1 := by omega
      have hrest_zero : ∑ j ∈ Finset.univ.erase j₀, i j = 0 := by omega
      ext j
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp [hj₀_eq]
      · rw [Pi.single_eq_of_ne hjj₀]
        exact (Finset.sum_eq_zero_iff.mp hrest_zero j
          (Finset.mem_erase.mpr ⟨hjj₀, mem_univ j⟩)).symm
  · rintro (rfl | ⟨j₀, rfl⟩)
    · refine ⟨fun _ ↦ by simpa using lt_of_lt_of_le zero_lt_two hq, by simp⟩
    · refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hjj₀ : j = j₀
        · subst hjj₀; simpa using lt_of_lt_of_le one_lt_two hq
        · simp [Pi.single_eq_of_ne hjj₀, lt_of_lt_of_le zero_lt_two hq]
      · rw [← Nat.cast_sum, Fintype.sum_pi_single']
        decide

/-- The dimension of the first-order generalized Reed–Muller code ${RM}_q(1, m)$ is $m + 1$. -/
theorem finrank_reedMullerCode_one (m : ℕ) :
    Module.finrank F (reedMullerCode F 1 m) = m + 1 := by
  rw [finrank_reedMullerCode, ← reducedExponentsLE_def, reducedExponentsLE_one_eq]
  have hnotMem : (0 : Fin m → ℕ) ∉
      Finset.univ.image (fun j : Fin m ↦ (Pi.single j 1 : Fin m → ℕ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have := congrFun hj j
    simp at this
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have := congrFun h j₁
    by_contra hne
    simp [Pi.single_eq_of_ne hne] at this

/-- Every word in the first-order generalized Reed–Muller code ${RM}_q(1, m)$ has the affine-linear
form `P ↦ c₀ + v ⬝ᵥ P` for some `c₀ : F` and `v : Fin m → F`. -/
theorem mem_reedMullerCode_one_iff {m : ℕ} {g : (Fin m → F) → F} :
    g ∈ reedMullerCode F 1 m ↔
      ∃ (c₀ : F) (v : Fin m → F), g = fun P ↦ c₀ + v ⬝ᵥ P := by
  rw [reedMullerCode_def, reducedExponentsLE_one_eq]
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.image_insert_eq, ← Set.range_comp, monomialFun_zero]
  have hfun : (monomialFun F ∘ fun x : Fin m ↦ (Pi.single x 1 : Fin m → ℕ)) =
      fun j (P : Fin m → F) ↦ P j := by
    ext j P
    exact congrFun (monomialFun_single_one F j) P
  rw [hfun]
  constructor
  · intro hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ (rfl | ⟨j, rfl⟩)
      · refine ⟨1, 0, ?_⟩; ext P; simp
      · refine ⟨0, Pi.single j 1, ?_⟩; ext P; simp
    · exact ⟨0, 0, by ext P; simp⟩
    · rintro _ _ _ _ ⟨c₁, v₁, rfl⟩ ⟨c₂, v₂, rfl⟩
      refine ⟨c₁ + c₂, v₁ + v₂, ?_⟩; ext P; simp [add_dotProduct]; ring
    · rintro a _ _ ⟨c₀, v, rfl⟩
      refine ⟨a * c₀, a • v, ?_⟩; ext P; simp [smul_dotProduct]; ring
  · rintro ⟨c₀, v, rfl⟩
    have hconst : (fun _ : Fin m → F ↦ c₀) ∈
        Submodule.span F
          (insert (1 : (Fin m → F) → F) (Set.range fun j (P : Fin m → F) ↦ P j)) := by
      have : (fun _ : Fin m → F ↦ c₀) = c₀ • (1 : (Fin m → F) → F) := by ext P; simp
      rw [this]
      exact Submodule.smul_mem _ c₀ (Submodule.subset_span (Set.mem_insert _ _))
    have hlin : (fun P : Fin m → F ↦ v ⬝ᵥ P) ∈
        Submodule.span F
          (insert (1 : (Fin m → F) → F) (Set.range fun j (P : Fin m → F) ↦ P j)) := by
      have : (fun P : Fin m → F ↦ v ⬝ᵥ P) =
          ∑ j : Fin m, v j • (fun P : Fin m → F ↦ P j) := by
        ext P; simp [dotProduct]
      rw [this]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (v j) (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
    exact Submodule.add_mem _ hconst hlin

/-- The first-order generalized Reed–Muller code ${RM}_q(1, m)$ is a linear two-weight code: every
nonzero codeword has Hamming weight either $q^m$ or $q^m - q^{m - 1}$ (Section 2, proof of
Proposition 2, p. 3). -/
theorem hammingNorm_of_mem_reedMullerCode_one [DecidableEq F] {m : ℕ} {g : (Fin m → F) → F}
    (hg : g ∈ reedMullerCode F 1 m) (hg0 : g ≠ 0) :
    hammingNorm g = Fintype.card F ^ m ∨
      hammingNorm g = Fintype.card F ^ m - Fintype.card F ^ (m - 1) := by
  obtain ⟨c₀, v, rfl⟩ := (mem_reedMullerCode_one_iff F).mp hg
  by_cases hv : v = 0
  · subst hv
    have hc₀ : c₀ ≠ 0 := by
      intro h0; subst h0; apply hg0; ext P; simp
    left
    have hfilter :
        Finset.univ.filter (fun P : Fin m → F ↦ c₀ + (0 : Fin m → F) ⬝ᵥ P ≠ 0) = Finset.univ := by
      ext P; simp [hc₀]
    change #(Finset.univ.filter fun P : Fin m → F ↦ c₀ + (0 : Fin m → F) ⬝ᵥ P ≠ 0) = _
    rw [hfilter, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · right
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, v j₀ ≠ 0 := Function.ne_iff.mp hv
    have hm : 1 ≤ m := Fin.pos j₀
    let φ : (Fin m → F) ≃ ({j : Fin m // j ≠ j₀} → F) × F :=
      { toFun := fun P ↦ (fun j ↦ P j.1, P j₀)
        invFun := fun p j ↦ if h : j = j₀ then p.2 else p.1 ⟨j, h⟩
        left_inv := fun P ↦ by ext j; by_cases h : j = j₀ <;> simp [h]
        right_inv := fun ⟨f, a⟩ ↦ by
          ext ⟨j, hj⟩
          · simp [hj]
          · simp }
    have hzero_count :
        #(Finset.univ.filter fun P : Fin m → F ↦ c₀ + v ⬝ᵥ P = 0) =
          Fintype.card F ^ (m - 1) := by
      have hbij :
          #(Finset.univ.filter fun P : Fin m → F ↦ c₀ + v ⬝ᵥ P = 0) =
            #(Finset.univ : Finset ({j : Fin m // j ≠ j₀} → F)) := by
        refine Finset.card_bij
          (fun P _ (j : {j : Fin m // j ≠ j₀}) ↦ P j.1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_)
          (fun f _ ↦ ?_)
        · have h₁ := (Finset.mem_filter.mp hP₁).2
          have h₂ := (Finset.mem_filter.mp hP₂).2
          have hrest : ∑ j ∈ Finset.univ.erase j₀, v j * P₁ j =
              ∑ j ∈ Finset.univ.erase j₀, v j * P₂ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            rw [congrFun heq ⟨j, hne⟩]
          have hdot₁ : v ⬝ᵥ P₁ = (∑ j ∈ Finset.univ.erase j₀, v j * P₁ j) + v j₀ * P₁ j₀ := by
            rw [dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
          have hdot₂ : v ⬝ᵥ P₂ = (∑ j ∈ Finset.univ.erase j₀, v j * P₂ j) + v j₀ * P₂ j₀ := by
            rw [dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
          have hj₀_eq : P₁ j₀ = P₂ j₀ := by
            apply mul_left_cancel₀ hj₀
            linear_combination h₁ - h₂ - hdot₁ + hdot₂ - hrest
          ext j
          by_cases h : j = j₀
          · subst h; exact hj₀_eq
          · exact congrFun heq ⟨j, h⟩
        · let s : F := ∑ j : {j : Fin m // j ≠ j₀}, v j.1 * f j
          let a : F := -(v j₀)⁻¹ * (c₀ + s)
          let P : Fin m → F := φ.symm (f, a)
          refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, ?_⟩, ?_⟩
          · have hdot : v ⬝ᵥ P = s + v j₀ * a := by
              rw [dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
              have hPj₀ : P j₀ = a := by simp [P, φ]
              rw [hPj₀]
              congr 1
              refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
                (fun j hj ↦ ?_)
              have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              simp [P, φ, hne]
            rw [hdot]
            dsimp [a]
            linear_combination -(c₀ + s) * mul_inv_cancel₀ hj₀
          · ext ⟨j, hj⟩
            simp [P, φ, hj]
      have hcard_sub : Fintype.card {j : Fin m // j ≠ j₀} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have huniq : Fintype.card {x : Fin m // x = j₀} = 1 := Fintype.card_unique
        rw [huniq]
      rw [hbij, Finset.card_univ, Fintype.card_fun, hcard_sub]
    have htotal :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → F)))
        (p := fun P : Fin m → F ↦ c₀ + v ⬝ᵥ P ≠ 0)
    simp only [not_not, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin] at htotal
    change #(Finset.univ.filter fun P : Fin m → F ↦ c₀ + v ⬝ᵥ P ≠ 0) = _
    rw [hzero_count] at htotal
    omega

end ReedMullerFoundations

end Papers.arxiv_2111_00774
