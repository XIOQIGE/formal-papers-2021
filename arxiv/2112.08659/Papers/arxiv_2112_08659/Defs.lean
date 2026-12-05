module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import TauCeti.InformationTheory.Coding.EuclideanDual

import TauCeti.InformationTheory.Hamming

/-!
# Propelinear Perfect Codes, Regular Affine Subgroups, Mollard Codes, and Distension

This module develops the foundational algebraic and coding-theoretic definitions and identities
under standard Lean axioms for Ivan Mogilnykh, *"q-ary propelinear perfect codes from the regular
subgroups of the GA(r,q) and their ranks"*, `arXiv:2112.08659v1` (2021; CC0 1.0 public-domain
dedication):

1. **Projective coordinate cardinality and geometric lengths**: `instFintypeProjectivization` on
   `Projectivization F V` and exact identities for `(q ^ r - 1) / (q - 1)`
   (`geomLength_eq_sum_range`, `geomLength_add_pow`, `le_geomLength`, `card_projectivization_fin`,
   `card_mollardCoord`).
2. **Word/code concatenation, Hamming automorphisms, propelinearity, and rank**: `wordConcat`
   (`x | y`), `codeConcat` (`C × D`), `HammingAut` and `hammingAutOfIsometry`, setwise stabilizer
   `codeAut`, `IsRegularAction`, `IsPropelinear` (with additive/linear positive benchmarks and the
   non-propelinear witness `asymmetricTripleCode`), `codeSpan`, and `codeRank`.
3. **General affine group `GA(r, F)`, regular subgroups, and induced permutations**:
   `GeneralAffineGroup r F`, its isomorphism `GeneralAffineGroup.toAffineEquivMulEquiv` with
   `(Fin r → F) ≃ᵃ[F] (Fin r → F)`, `translationSubgroup`, `IsRegularSubgroup`, canonical vector
   indexing `IsRegularSubgroup.elemOfVec` ($g_a$), and `IsRegularSubgroup.inducedPerm` ($\tau$)
   with its equivariance law `IsRegularSubgroup.inducedPerm_add_mulVec`.
4. **Component codes, cosets, Mollard codes $S_\tau$, and distension**: `hammingParityCheck`
   ($H_C$), `hammingComp` ($C$), `hammingCoset` ($C_a$), `affineParityCheck` ($H_D$), `affineComp`
   ($D$), `cosetLeader` ($y_a = e_0 - e_a$), `affineCoset` ($D_a$), `blockHammingParityCheck`,
   `mollardCode` ($S_\tau$), `mollardCoordEquiv`, `mollardFinCode`, `permWordEquiv`,
   `permAffineComp` ($\tau(D)$), and `distension` with stacked parity-check rank formulas
   `distension_eq_rank_fromRows_sub` and `distension_eq_rank_fromRows_sub'`.

## Main declarations

* `Papers.arxiv_2112_08659.instFintypeProjectivization`,
  `Papers.arxiv_2112_08659.geomLength_eq_sum_range`,
  `Papers.arxiv_2112_08659.geomLength_add_pow`,
  `Papers.arxiv_2112_08659.le_geomLength`,
  `Papers.arxiv_2112_08659.card_projectivization_fin`,
  `Papers.arxiv_2112_08659.card_mollardCoord`.
* `Papers.arxiv_2112_08659.wordConcat`, `Papers.arxiv_2112_08659.codeConcat`,
  `Papers.arxiv_2112_08659.HammingAut`,
  `Papers.arxiv_2112_08659.hammingDist_hammingAut`,
  `Papers.arxiv_2112_08659.hammingAutOfIsometry`, `Papers.arxiv_2112_08659.codeAut`,
  `Papers.arxiv_2112_08659.IsRegularAction`, `Papers.arxiv_2112_08659.IsPropelinear`,
  `Papers.arxiv_2112_08659.isPropelinear_coe_addSubgroup`,
  `Papers.arxiv_2112_08659.isPropelinear_coe_submodule`,
  `Papers.arxiv_2112_08659.asymmetricTripleCode`,
  `Papers.arxiv_2112_08659.not_isPropelinear_asymmetricTripleCode`,
  `Papers.arxiv_2112_08659.codeSpan`, `Papers.arxiv_2112_08659.codeRank`.
* `Papers.arxiv_2112_08659.GeneralAffineGroup`,
  `Papers.arxiv_2112_08659.GeneralAffineGroup.toAffineEquivMulEquiv`,
  `Papers.arxiv_2112_08659.translationSubgroup`,
  `Papers.arxiv_2112_08659.translationSubgroupMulEquiv`,
  `Papers.arxiv_2112_08659.IsRegularSubgroup`,
  `Papers.arxiv_2112_08659.isRegularSubgroup_translationSubgroup`,
  `Papers.arxiv_2112_08659.IsRegularSubgroup.elemOfVec`,
  `Papers.arxiv_2112_08659.IsRegularSubgroup.inducedPerm`,
  `Papers.arxiv_2112_08659.IsRegularSubgroup.inducedPerm_add_mulVec`.
* `Papers.arxiv_2112_08659.hammingParityCheck`, `Papers.arxiv_2112_08659.hammingComp`,
  `Papers.arxiv_2112_08659.hammingCoset`, `Papers.arxiv_2112_08659.affineParityCheck`,
  `Papers.arxiv_2112_08659.affineComp`, `Papers.arxiv_2112_08659.cosetLeader`,
  `Papers.arxiv_2112_08659.affineCoset`,
  `Papers.arxiv_2112_08659.blockHammingParityCheck`,
  `Papers.arxiv_2112_08659.mollardCode`, `Papers.arxiv_2112_08659.mollardCoordEquiv`,
  `Papers.arxiv_2112_08659.mollardFinCode`, `Papers.arxiv_2112_08659.permWordEquiv`,
  `Papers.arxiv_2112_08659.permAffineComp`, `Papers.arxiv_2112_08659.distension`,
  `Papers.arxiv_2112_08659.distension_eq_rank_fromRows_sub`,
  `Papers.arxiv_2112_08659.distension_eq_rank_fromRows_sub'`.

## Source correspondence

* `main.tex` (Section 2, lines 80–106): `wordConcat`, `codeConcat`,
  `HammingAut`, `codeAut`, `IsRegularAction`, `IsPropelinear`, `codeSpan`, `codeRank`,
  `GeneralAffineGroup`, `GeneralAffineGroup.mul_def`, `translationSubgroup`,
  `IsRegularSubgroup`.
* `main.tex` (Section 3.1, lines 110–160): `hammingParityCheck`,
  `hammingComp`, `hammingCoset`, `affineParityCheck`, `affineComp`,
  `cosetLeader`, `affineCoset`, `blockHammingParityCheck`, `mollardCode`,
  `mollardFinCode`, `checkedBy_blockHammingParityCheck`.
* `main.tex` (Section 3.2, lines 161–175):
  `IsRegularSubgroup.elemOfVec`, `IsRegularSubgroup.inducedPerm`,
  `IsRegularSubgroup.inducedPerm_zero`, `IsRegularSubgroup.inducedPerm_add_mulVec`.
* `main.tex` (Section 4, lines 181–209): `permWordEquiv`,
  `permWordEquiv_cosetLeader`, `permAffineComp`, `distension`, `distension_eq_rank_fromRows_sub`,
  `distension_eq_rank_fromRows_sub'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08659

open Finset Function Matrix

/-! ### 1. Projectivization fintype and geometric length identities -/

section GeometricLength

/-- Canonical `Fintype` instance on `Projectivization F V` for any finite `F`-vector space `V`. -/
noncomputable scoped instance instFintypeProjectivization (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V] [Finite V] : Fintype (Projectivization F V) :=
  Fintype.ofFinite (Projectivization F V)

private lemma sub_one_mul_sum_range_pow {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range r, q ^ i = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, ← pow_succ']
    have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q hq
    have h2 : q ^ r ≤ q ^ (r + 1) := Nat.pow_le_pow_right hq (Nat.le_succ r)
    omega

/-- For `2 ≤ q`, `(q ^ r - 1) / (q - 1)` equals $\sum_{i = 0}^{r - 1} q^i$ without truncation. -/
theorem geomLength_eq_sum_range {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    (q ^ r - 1) / (q - 1) = ∑ i ∈ Finset.range r, q ^ i := by
  rw [← sub_one_mul_sum_range_pow (by omega : 1 ≤ q) r, Nat.mul_div_cancel_left _ (by omega)]

/-- Recursive length identity $\frac{q^r - 1}{q - 1} + q^r = \frac{q^{r + 1} - 1}{q - 1}$ for
`2 ≤ q`. -/
theorem geomLength_add_pow {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    (q ^ r - 1) / (q - 1) + q ^ r = (q ^ (r + 1) - 1) / (q - 1) := by
  rw [geomLength_eq_sum_range hq r, geomLength_eq_sum_range hq (r + 1), Finset.sum_range_succ]

/-- For `2 ≤ q`, the redundancy `r` never exceeds `(q ^ r - 1) / (q - 1)`. -/
theorem le_geomLength {q : ℕ} (hq : 2 ≤ q) (r : ℕ) : r ≤ (q ^ r - 1) / (q - 1) := by
  rw [geomLength_eq_sum_range hq r]
  calc
    r = ∑ _i ∈ Finset.range r, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range r, q ^ i := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q (by omega)

/-- Over a finite field `F` of order `q`, `Projectivization F (Fin r → F)` has cardinality
`(q ^ r - 1) / (q - 1)`. -/
theorem card_projectivization_fin (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Fintype.card (Projectivization F (Fin r → F)) =
      (Fintype.card F ^ r - 1) / (Fintype.card F - 1) := by
  rw [Fintype.card_eq_nat_card, Projectivization.card'' F (Fin r → F)]
  simp [Nat.card_eq_fintype_card]

/-- Over a finite field `F` of order `q`, `Projectivization F (Fin r → F) ⊕ (Fin r → F)` has
cardinality `(q ^ (r + 1) - 1) / (q - 1)`. -/
theorem card_mollardCoord (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Fintype.card (Projectivization F (Fin r → F) ⊕ (Fin r → F)) =
      (Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) := by
  rw [Fintype.card_sum, card_projectivization_fin, Fintype.card_fun, Fintype.card_fin,
    geomLength_add_pow Fintype.one_lt_card r]

end GeometricLength

/-! ### 2. Concatenation, Hamming automorphisms, propelinearity, and rank -/

section Concatenation

variable {ι κ α : Type*}

/-- Concatenation $(x \mid y)$ of words `x : ι → α` and `y : κ → α` on `ι ⊕ κ → α`. -/
def wordConcat (x : ι → α) (y : κ → α) : ι ⊕ κ → α := Sum.elim x y

theorem wordConcat_def (x : ι → α) (y : κ → α) : wordConcat x y = Sum.elim x y := by rfl
@[simp, grind =] theorem wordConcat_inl (x : ι → α) (y : κ → α) (i : ι) :
    wordConcat x y (Sum.inl i) = x i := by rfl
@[simp, grind =] theorem wordConcat_inr (x : ι → α) (y : κ → α) (k : κ) :
    wordConcat x y (Sum.inr k) = y k := by rfl
@[simp] theorem wordConcat_zero_zero [Zero α] :
    wordConcat (0 : ι → α) (0 : κ → α) = 0 := by ext (_ | _) <;> rfl

/-- Coordinatewise addition commutes with `wordConcat`. -/
theorem wordConcat_add [Add α] (x₁ x₂ : ι → α) (y₁ y₂ : κ → α) :
    wordConcat (x₁ + x₂) (y₁ + y₂) = wordConcat x₁ y₁ + wordConcat x₂ y₂ := by ext (_ | _) <;> rfl

/-- Coordinatewise subtraction commutes with `wordConcat`. -/
theorem wordConcat_sub [Sub α] (x₁ x₂ : ι → α) (y₁ y₂ : κ → α) :
    wordConcat (x₁ - x₂) (y₁ - y₂) = wordConcat x₁ y₁ - wordConcat x₂ y₂ := by ext (_ | _) <;> rfl

/-- Coordinatewise negation commutes with `wordConcat`. -/
theorem wordConcat_neg [Neg α] (x : ι → α) (y : κ → α) :
    wordConcat (-x) (-y) = -wordConcat x y := by ext (_ | _) <;> rfl

/-- Scalar multiplication commutes with `wordConcat`. -/
theorem wordConcat_smul {R : Type*} [SMul R α] (c : R) (x : ι → α) (y : κ → α) :
    wordConcat (c • x) (c • y) = c • wordConcat x y := by ext (_ | _) <;> rfl

@[simp, grind =] theorem wordConcat_inj {x₁ x₂ : ι → α} {y₁ y₂ : κ → α} :
    wordConcat x₁ y₁ = wordConcat x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
    funext fun k ↦ congrFun h (Sum.inr k)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Two concatenated words are equal only when both left and right component words agree. -/
theorem wordConcat_injective {x₁ x₂ : ι → α} {y₁ y₂ : κ → α}
    (h : wordConcat x₁ y₁ = wordConcat x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := wordConcat_inj.mp h

/-- Every word on `ι ⊕ κ` decomposes as the concatenation of its left and right restrictions. -/
@[simp] theorem wordConcat_surjective (w : ι ⊕ κ → α) :
    wordConcat (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by ext (_ | _) <;> rfl

@[simp] theorem hammingDist_wordConcat [Fintype ι] [Fintype κ] [DecidableEq α]
    (x₁ x₂ : ι → α) (y₁ y₂ : κ → α) :
    hammingDist (wordConcat x₁ y₁) (wordConcat x₂ y₂) = hammingDist x₁ x₂ + hammingDist y₁ y₂ :=
  TauCeti.hammingDist_sumElim x₁ x₂ y₁ y₂

@[simp] theorem hammingNorm_wordConcat [Fintype ι] [Fintype κ] [Zero α] [DecidableEq α]
    (x : ι → α) (y : κ → α) :
    hammingNorm (wordConcat x y) = hammingNorm x + hammingNorm y :=
  TauCeti.hammingNorm_sumElim x y

/-- Concatenation product $C \times D = \{(x \mid y) : x \in C,\, y \in D\}$ of two codes. -/
def codeConcat (C : Set (ι → α)) (D : Set (κ → α)) : Set (ι ⊕ κ → α) :=
  {w | ∃ x ∈ C, ∃ y ∈ D, w = wordConcat x y}

theorem codeConcat_def (C : Set (ι → α)) (D : Set (κ → α)) :
    codeConcat C D = {w | ∃ x ∈ C, ∃ y ∈ D, w = wordConcat x y} := by rfl

@[grind =] theorem mem_codeConcat_iff {C : Set (ι → α)} {D : Set (κ → α)} {w : ι ⊕ κ → α} :
    w ∈ codeConcat C D ↔ ∃ x ∈ C, ∃ y ∈ D, w = wordConcat x y := by rfl

@[simp, grind =] theorem wordConcat_mem_codeConcat_iff {C : Set (ι → α)} {D : Set (κ → α)}
    {x : ι → α} {y : κ → α} : wordConcat x y ∈ codeConcat C D ↔ x ∈ C ∧ y ∈ D := by
  rw [mem_codeConcat_iff]
  refine ⟨?_, fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, rfl⟩⟩
  rintro ⟨x', hx', y', hy', heq⟩
  obtain ⟨rfl, rfl⟩ := wordConcat_inj.mp heq; exact ⟨hx', hy'⟩

/-- Projection characterization of membership in `codeConcat C D`. -/
theorem mem_codeConcat_iff_comp {C : Set (ι → α)} {D : Set (κ → α)} {w : ι ⊕ κ → α} :
    w ∈ codeConcat C D ↔ w ∘ Sum.inl ∈ C ∧ w ∘ Sum.inr ∈ D := by
  conv_lhs => rw [← wordConcat_surjective w]
  exact wordConcat_mem_codeConcat_iff

/-- Canonical bijection between `C × D` and `codeConcat C D`. -/
def codeConcatEquivProd (C : Set (ι → α)) (D : Set (κ → α)) : (C × D) ≃ codeConcat C D where
  toFun p := ⟨wordConcat p.1.1 p.2.1, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
  invFun w := (⟨w.1 ∘ Sum.inl, (mem_codeConcat_iff_comp.mp w.2).1⟩,
    ⟨w.1 ∘ Sum.inr, (mem_codeConcat_iff_comp.mp w.2).2⟩)
  left_inv p := by ext <;> rfl
  right_inv w := Subtype.ext (wordConcat_surjective w.1)

/-- The cardinality of `codeConcat C D` equals `Nat.card C * Nat.card D`. -/
theorem natCard_codeConcat (C : Set (ι → α)) (D : Set (κ → α)) :
    Nat.card (codeConcat C D) = Nat.card C * Nat.card D := by
  rw [← Nat.card_congr (codeConcatEquivProd C D), Nat.card_prod]

end Concatenation

section PropelinearAndRank

/-- The Hamming automorphism group $\mathrm{Aut}(\alpha^\iota)$ of the Hamming graph. -/
abbrev HammingAut (ι α : Type*) := SimpleGraph.hammingGraph ι α ≃g SimpleGraph.hammingGraph ι α

/-- Every automorphism of the Hamming graph over a finite coordinate set is a metric isometry. -/
@[simp] theorem hammingDist_hammingAut {ι α : Type*} [Fintype ι] [DecidableEq α]
    (φ : HammingAut ι α) (x y : ι → α) : hammingDist (φ x) (φ y) = hammingDist x y := by
  rw [← SimpleGraph.dist_hammingGraph, ← SimpleGraph.dist_hammingGraph, φ.dist_eq]

/-- Bundles any Hamming-distance-preserving bijection on `ι → α` as a `HammingAut ι α`. -/
def hammingAutOfIsometry {ι α : Type*} [Fintype ι] [DecidableEq α] (e : (ι → α) ≃ (ι → α))
    (he : ∀ x y, hammingDist (e x) (e y) = hammingDist x y) : HammingAut ι α where
  toEquiv := e
  map_rel_iff' {x y} := by
    rw [SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one,
      SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one, he]

@[simp, grind =] theorem hammingAutOfIsometry_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : (ι → α) ≃ (ι → α)) (he : ∀ x y, hammingDist (e x) (e y) = hammingDist x y) (x : ι → α) :
    hammingAutOfIsometry e he x = e x := by rfl

@[simp, grind =] theorem hammingAutOfIsometry_symm_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : (ι → α) ≃ (ι → α)) (he : ∀ x y, hammingDist (e x) (e y) = hammingDist x y) (x : ι → α) :
    (hammingAutOfIsometry e he).symm x = e.symm x := by rfl

@[simp] theorem hammingAutOfIsometry_refl {ι α : Type*} [Fintype ι] [DecidableEq α] :
    hammingAutOfIsometry (Equiv.refl (ι → α)) (fun _ _ ↦ rfl) = (1 : HammingAut ι α) := by rfl

/-- `hammingAutOfIsometry` commutes with equivalence composition (`SimpleGraph.Iso.trans`). -/
theorem hammingAutOfIsometry_trans {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e₁ e₂ : (ι → α) ≃ (ι → α)) (he₁ : ∀ x y, hammingDist (e₁ x) (e₁ y) = hammingDist x y)
    (he₂ : ∀ x y, hammingDist (e₂ x) (e₂ y) = hammingDist x y) :
    hammingAutOfIsometry (e₁.trans e₂) (fun x y ↦ (he₂ _ _).trans (he₁ x y)) =
      (hammingAutOfIsometry e₁ he₁).trans (hammingAutOfIsometry e₂ he₂) := by rfl

/-- The automorphism group $\mathrm{Aut}(C)$ of a code `C : Set (ι → α)`, defined as its setwise
stabilizer inside `HammingAut ι α`. -/
def codeAut {ι α : Type*} (C : Set (ι → α)) : Subgroup (HammingAut ι α) where
  carrier := {φ : HammingAut ι α | (φ : (ι → α) → (ι → α)) '' C = C}
  one_mem' := Set.image_id C
  mul_mem' {φ ψ} hφ hψ := by
    change ((φ : (ι → α) → (ι → α)) ∘ (ψ : (ι → α) → (ι → α))) '' C = C
    rw [Set.image_comp, hψ, hφ]
  inv_mem' {φ} hφ := by
    change (φ.symm : (ι → α) → (ι → α)) '' C = C
    calc
      (φ.symm : (ι → α) → (ι → α)) '' C =
          (φ.symm : (ι → α) → (ι → α)) '' ((φ : (ι → α) → (ι → α)) '' C) := by rw [hφ]
      _ = C := by ext x; simp

theorem codeAut_def {ι α : Type*} (C : Set (ι → α)) :
    (codeAut C : Set (HammingAut ι α)) =
      {φ : HammingAut ι α | (φ : (ι → α) → (ι → α)) '' C = C} := by rfl

theorem mem_codeAut_iff_image {ι α : Type*} {C : Set (ι → α)} {φ : HammingAut ι α} :
    φ ∈ codeAut C ↔ (φ : (ι → α) → (ι → α)) '' C = C := by rfl

@[simp, grind =] theorem mem_codeAut_iff {ι α : Type*} {C : Set (ι → α)} {φ : HammingAut ι α} :
    φ ∈ codeAut C ↔ ∀ x, φ x ∈ C ↔ x ∈ C := by
  rw [mem_codeAut_iff_image]; constructor
  · intro h x; refine ⟨fun hx ↦ ?_, fun hx ↦ h ▸ ⟨x, hx, rfl⟩⟩
    rw [← h] at hx; obtain ⟨y, hy, hyx⟩ := hx; exact φ.injective hyx ▸ hy
  · intro h; ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (h x).mpr hx,
      fun hy ↦ ⟨φ.symm y, (h (φ.symm y)).mp (by simpa using hy), by simp⟩⟩

/-- Natural left action of `codeAut C` on `C`. -/
instance instMulActionCodeAut {ι α : Type*} (C : Set (ι → α)) : MulAction (codeAut C) C where
  smul g c := ⟨(g.1 : HammingAut ι α) c.1, (mem_codeAut_iff.mp g.2 c.1).mpr c.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp, grind =] theorem coe_smul_codeAut {ι α : Type*} {C : Set (ι → α)} (g : codeAut C) (c : C) :
    ((g • c : C) : ι → α) = (g.1 : HammingAut ι α) c.1 := by rfl

/-- A group `G` acts *regularly* on a nonempty type `X` when for every `x, y : X` there exists a
unique `g : G` such that `g • x = y`. -/
def IsRegularAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y

theorem isRegularAction_def (G X : Type*) [Group G] [MulAction G X] :
    IsRegularAction G X = (Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y) := by rfl

/-- Every carrier admitting a regular group action is nonempty. -/
theorem IsRegularAction.nonempty {G X : Type*} [Group G] [MulAction G X]
    (h : IsRegularAction G X) : Nonempty X := h.1

/-- Sharp transitivity projection of `IsRegularAction`. -/
theorem IsRegularAction.existsUnique_smul_eq {G X : Type*} [Group G] [MulAction G X]
    (h : IsRegularAction G X) (x y : X) : ∃! g : G, g • x = y := h.2 x y

/-- Basepoint criterion for `IsRegularAction`: given `x₀ : X`, `G` acts regularly on `X` iff every
`y : X` equals `g • x₀` for a unique `g : G`. -/
theorem isRegularAction_iff_existsUnique_base {G X : Type*} [Group G] [MulAction G X] (x₀ : X) :
    IsRegularAction G X ↔ ∀ y : X, ∃! g : G, g • x₀ = y := by
  refine ⟨fun h y ↦ h.2 x₀ y, fun h ↦ ⟨⟨x₀⟩, fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx, _⟩ := h x
  obtain ⟨gy, hgy, hgy_uniq⟩ := h y
  refine ⟨gy * gx⁻¹, ?_, fun k hk ↦ ?_⟩
  · dsimp only; rw [← hgx, mul_smul, inv_smul_smul, hgy]
  · have hkx : (k * gx) • x₀ = y := by rw [mul_smul, hgx, hk]
    exact eq_mul_inv_of_mul_eq (hgy_uniq (k * gx) hkx)

/-- A group action on `X` is regular iff `X` is nonempty, the action is pretransitive, and scalar
multiplication is cancellative. -/
theorem isRegularAction_iff_pretransitive_and_free (G X : Type*) [Group G] [MulAction G X] :
    IsRegularAction G X ↔ Nonempty X ∧ MulAction.IsPretransitive G X ∧ IsCancelSMul G X := by
  refine ⟨fun ⟨hne, hreg⟩ ↦ ⟨hne, ⟨fun x y ↦ let ⟨g, hg, _⟩ := hreg x y; ⟨g, hg⟩⟩, ?_⟩,
    fun ⟨hne, htrans, _⟩ ↦ ⟨hne, fun x y ↦ ?_⟩⟩
  · refine { right_cancel' := fun g₁ g₂ x heq ↦ ?_ }
    obtain ⟨_, -, huniq⟩ := hreg x (g₂ • x)
    exact (huniq g₁ heq).trans (huniq g₂ rfl).symm
  · obtain ⟨g, hg⟩ := htrans.exists_smul_eq x y
    exact ⟨g, hg, fun g' hg' ↦ IsCancelSMul.right_cancel g' g x (hg'.trans hg.symm)⟩

/-- Orbit bijection `G ≃ X` determined by a regular action and basepoint `x₀ : X`. -/
noncomputable def IsRegularAction.orbitEquiv {G X : Type*} [Group G] [MulAction G X]
    (h : IsRegularAction G X) (x₀ : X) : G ≃ X where
  toFun g := g • x₀
  invFun y := (h.existsUnique_smul_eq x₀ y).choose
  left_inv g := ((h.existsUnique_smul_eq x₀ (g • x₀)).choose_spec.2 g rfl).symm
  right_inv y := (h.existsUnique_smul_eq x₀ y).choose_spec.1

@[simp, grind =] theorem IsRegularAction.orbitEquiv_apply {G X : Type*} [Group G] [MulAction G X]
    (h : IsRegularAction G X) (x₀ : X) (g : G) : h.orbitEquiv x₀ g = g • x₀ := by rfl

/-- If `G` acts regularly on `X`, then `Nat.card G = Nat.card X`. -/
theorem IsRegularAction.natCard_eq {G X : Type*} [Group G] [MulAction G X]
    (h : IsRegularAction G X) : Nat.card G = Nat.card X :=
  let ⟨x₀⟩ := h.nonempty; Nat.card_congr (h.orbitEquiv x₀)

/-- No group acts regularly on an empty type. -/
theorem not_isRegularAction_of_isEmpty (G X : Type*) [Group G] [MulAction G X] [IsEmpty X] :
    ¬ IsRegularAction G X := fun h ↦ not_nonempty_iff.mpr ‹IsEmpty X› h.nonempty

/-- Transports `IsRegularAction` across an equivariant group isomorphism and carrier bijection. -/
theorem IsRegularAction.of_equiv {G G' X X' : Type*} [Group G] [Group G']
    [MulAction G X] [MulAction G' X'] (eG : G ≃* G') (eX : X ≃ X')
    (heq : ∀ (g : G) (x : X), eG g • eX x = eX (g • x))
    (h : IsRegularAction G X) : IsRegularAction G' X' := by
  obtain ⟨x₀⟩ := h.nonempty
  rw [isRegularAction_iff_existsUnique_base (eX x₀)]; intro y'
  obtain ⟨g, hg, huniq⟩ := h.existsUnique_smul_eq x₀ (eX.symm y')
  refine ⟨eG g, ?_, fun g' hg' ↦ ?_⟩
  · dsimp only; rw [heq, hg, eX.apply_symm_apply]
  · have h1 : g' = eG (eG.symm g') := (eG.apply_symm_apply g').symm
    rw [h1, heq] at hg'
    rw [h1, huniq (eG.symm g') (eX.eq_symm_apply.mpr hg')]

/-- A code `C : Set (ι → α)` is *propelinear* if `codeAut C` contains a subgroup acting regularly
on `C`. -/
def IsPropelinear {ι α : Type*} (C : Set (ι → α)) : Prop :=
  ∃ H : Subgroup (codeAut C), IsRegularAction H C

theorem isPropelinear_def {ι α : Type*} (C : Set (ι → α)) :
    IsPropelinear C = ∃ H : Subgroup (codeAut C), IsRegularAction H C := by rfl

/-- Every propelinear code is nonempty. -/
theorem IsPropelinear.nonempty {ι α : Type*} {C : Set (ι → α)} (hC : IsPropelinear C) :
    C.Nonempty := by
  obtain ⟨_, hH⟩ := hC; obtain ⟨⟨c, hc⟩⟩ := hH.nonempty; exact ⟨c, hc⟩

/-- The empty code is never propelinear. -/
theorem not_isPropelinear_empty (ι α : Type*) : ¬ IsPropelinear (∅ : Set (ι → α)) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

private def hammingAutCongrCoord {ι κ α : Type*} (e : ι ≃ κ) :
    HammingAut ι α ≃* HammingAut κ α where
  toFun φ := (SimpleGraph.hammingGraphCongr e.symm (Equiv.refl α)).trans
    (φ.trans (SimpleGraph.hammingGraphCongr e (Equiv.refl α)))
  invFun ψ := (SimpleGraph.hammingGraphCongr e (Equiv.refl α)).trans
    (ψ.trans (SimpleGraph.hammingGraphCongr e.symm (Equiv.refl α)))
  left_inv φ := RelIso.ext fun x ↦ funext fun i ↦ by simp
  right_inv ψ := RelIso.ext fun y ↦ funext fun k ↦ by simp
  map_mul' φ₁ φ₂ := RelIso.ext fun y ↦ funext fun k ↦ by simp [RelIso.mul_apply]

private lemma mem_coordImage_iff {ι κ α : Type*} (e : ι ≃ κ) {C : Set (ι → α)} {z : κ → α} :
    z ∈ (fun w k ↦ w (e.symm k)) '' C ↔ (fun i ↦ z (e i)) ∈ C := by
  simp only [Set.mem_image]
  exact ⟨fun ⟨w, hw, hz⟩ ↦ by
      have hzw : (fun i ↦ z (e i)) = w := funext fun i ↦ by simpa using (congrFun hz (e i)).symm
      rwa [hzw],
    fun hz ↦ ⟨fun i ↦ z (e i), hz, funext fun k ↦ by simp⟩⟩

private lemma hammingAutCongrCoord_mem_codeAut {ι κ α : Type*} (e : ι ≃ κ) {C : Set (ι → α)}
    {φ : HammingAut ι α} (hφ : φ ∈ codeAut C) :
    hammingAutCongrCoord e φ ∈ codeAut ((fun w k ↦ w (e.symm k)) '' C) := by
  rw [mem_codeAut_iff]; intro y
  rw [mem_coordImage_iff e, mem_coordImage_iff e]
  have heval : (fun i ↦ hammingAutCongrCoord e φ y (e i)) = φ (fun i ↦ y (e i)) :=
    funext fun i ↦ by simp [hammingAutCongrCoord]
  rw [heval]; exact mem_codeAut_iff.mp hφ _

private def codeAutCongrCoord {ι κ α : Type*} (e : ι ≃ κ) (C : Set (ι → α)) :
    codeAut C ≃* codeAut ((fun w k ↦ w (e.symm k)) '' C) where
  toFun g := ⟨hammingAutCongrCoord e g.1, hammingAutCongrCoord_mem_codeAut e g.2⟩
  invFun g' := ⟨(hammingAutCongrCoord e).symm g'.1, by
    have hmem : hammingAutCongrCoord e.symm g'.1 ∈
        codeAut ((fun w i ↦ w (e i)) '' ((fun w k ↦ w (e.symm k)) '' C)) :=
      hammingAutCongrCoord_mem_codeAut e.symm g'.2
    have himg : (fun w i ↦ w (e i)) '' ((fun w k ↦ w (e.symm k)) '' C) = C := by
      ext x; exact (mem_coordImage_iff e.symm).trans ((mem_coordImage_iff e).trans (by simp))
    rw [himg] at hmem; exact hmem⟩
  left_inv g := Subtype.ext ((hammingAutCongrCoord e).left_inv g.1)
  right_inv g' := Subtype.ext ((hammingAutCongrCoord e).right_inv g'.1)
  map_mul' g₁ g₂ := Subtype.ext ((hammingAutCongrCoord e).map_mul' g₁.1 g₂.1)

/-- Propelinearity is preserved under arbitrary coordinate relabellings `e : ι ≃ κ`. -/
theorem IsPropelinear.of_coordEquiv {ι κ α : Type*} (e : ι ≃ κ) {C : Set (ι → α)}
    (hC : IsPropelinear C) : IsPropelinear ((fun w k ↦ w (e.symm k)) '' C) := by
  obtain ⟨H, hH⟩ := hC
  let eAut := codeAutCongrCoord e C
  let eCode : C ≃ ((fun w k ↦ w (e.symm k)) '' C) :=
    { toFun := fun c ↦ ⟨fun k ↦ c.1 (e.symm k), c.1, c.2, rfl⟩
      invFun := fun c' ↦ ⟨fun i ↦ c'.1 (e i), (mem_coordImage_iff e).mp c'.2⟩
      left_inv := fun c ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun c' ↦ Subtype.ext (funext fun k ↦ by simp) }
  refine ⟨H.map eAut.toMonoidHom, IsRegularAction.of_equiv (eAut.subgroupMap H) eCode ?_ hH⟩
  intro h c; refine Subtype.ext (funext fun k ↦ ?_)
  change hammingAutCongrCoord e h.1.1 (fun k' ↦ c.1 (e.symm k')) k = (h.1.1 c.1) (e.symm k)
  simp [hammingAutCongrCoord]

/-- Coordinate relabelling preserves and reflects propelinearity. -/
theorem isPropelinear_coordEquiv_iff {ι κ α : Type*} (e : ι ≃ κ) {C : Set (ι → α)} :
    IsPropelinear ((fun w k ↦ w (e.symm k)) '' C) ↔ IsPropelinear C := by
  refine ⟨fun h ↦ ?_, IsPropelinear.of_coordEquiv e⟩
  have himg : (fun w i ↦ w (e i)) '' ((fun w k ↦ w (e.symm k)) '' C) = C := by
    ext x; exact (mem_coordImage_iff e.symm).trans ((mem_coordImage_iff e).trans (by simp))
  simpa [himg] using h.of_coordEquiv e.symm

/-- Left translation `x ↦ a + x` on words as a Hamming graph automorphism. -/
def wordTranslateAut {ι α : Type*} [AddCommGroup α] (a : ι → α) : HammingAut ι α where
  toEquiv := Equiv.addLeft a
  map_rel_iff' {x y} := by simp [SimpleGraph.hammingGraph_adj]

@[simp, grind =] theorem wordTranslateAut_apply {ι α : Type*} [AddCommGroup α] (a x : ι → α) :
    wordTranslateAut a x = a + x := by rfl

private def addSubgroupTranslateHom {ι α : Type*} [AddCommGroup α] (A : AddSubgroup (ι → α)) :
    Multiplicative A →* codeAut (A : Set (ι → α)) where
  toFun a := ⟨wordTranslateAut (Multiplicative.toAdd a).1, by
    rw [mem_codeAut_iff]; intro x; exact A.add_mem_cancel_left (Multiplicative.toAdd a).2⟩
  map_one' := Subtype.ext <| RelIso.ext fun x ↦ funext fun i ↦ by simp [toAdd_one]
  map_mul' a b := Subtype.ext <| RelIso.ext fun x ↦ funext fun i ↦ by
    simp [RelIso.mul_apply, add_assoc]

/-- Every additive code (`AddSubgroup (ι → α)`) is propelinear via pure codeword translations. -/
theorem isPropelinear_coe_addSubgroup {ι α : Type*} [AddCommGroup α] (A : AddSubgroup (ι → α)) :
    IsPropelinear (A : Set (ι → α)) := by
  refine ⟨(addSubgroupTranslateHom A).range, ?_⟩
  rw [isRegularAction_iff_existsUnique_base ⟨0, A.zero_mem⟩]; intro y
  let ay : Multiplicative A := Multiplicative.ofAdd (⟨y.1, y.2⟩ : A)
  refine ⟨⟨addSubgroupTranslateHom A ay, ay, rfl⟩,
    Subtype.ext (by change y.1 + 0 = y.1; exact add_zero y.1), ?_⟩
  rintro ⟨_, a, rfl⟩ ha
  have hval : (Multiplicative.toAdd a).1 + 0 = y.1 := congrArg Subtype.val ha
  rw [add_zero] at hval
  have heq : a = ay := Multiplicative.toAdd.injective (Subtype.ext hval)
  subst heq; rfl

/-- Every linear code (`Submodule F (ι → F)`) is propelinear. -/
theorem isPropelinear_coe_submodule {ι F : Type*} [Ring F] (C : Submodule F (ι → F)) :
    IsPropelinear (C : Set (ι → F)) := isPropelinear_coe_addSubgroup C.toAddSubgroup

/-- Concrete `3`-word binary code `{000, 001, 111}` of length `3`. -/
def asymmetricTripleCode : Set (Fin 3 → ZMod 2) := {![0, 0, 0], ![0, 0, 1], ![1, 1, 1]}

theorem asymmetricTripleCode_def :
    asymmetricTripleCode = {![0, 0, 0], ![0, 0, 1], ![1, 1, 1]} := by rfl

/-- The `3`-element code `asymmetricTripleCode` on `Fin 3 → ZMod 2` is not propelinear, since
`000` has a distance-`1` neighbor in the code whereas `111` has none. -/
theorem not_isPropelinear_asymmetricTripleCode : ¬ IsPropelinear asymmetricTripleCode := by
  rintro ⟨H, hH⟩
  let c₀ : Fin 3 → ZMod 2 := ![0, 0, 0]
  let c₁ : Fin 3 → ZMod 2 := ![0, 0, 1]
  let c₂ : Fin 3 → ZMod 2 := ![1, 1, 1]
  have hc₀ : c₀ ∈ asymmetricTripleCode := by simp [asymmetricTripleCode, c₀]
  have hc₁ : c₁ ∈ asymmetricTripleCode := by simp [asymmetricTripleCode, c₁]
  have hc₂ : c₂ ∈ asymmetricTripleCode := by simp [asymmetricTripleCode, c₂]
  obtain ⟨g, hg, -⟩ := hH.existsUnique_smul_eq ⟨c₀, hc₀⟩ ⟨c₂, hc₂⟩
  let φ : HammingAut (Fin 3) (ZMod 2) := g.1.1
  have hφ₀ : φ c₀ = c₂ := congrArg Subtype.val hg
  have hφ₁_mem : φ c₁ ∈ asymmetricTripleCode := (mem_codeAut_iff.mp g.1.2 c₁).mpr hc₁
  have hdist : hammingDist c₂ (φ c₁) = 1 := by
    rw [← hφ₀, hammingDist_hammingAut]; decide
  rcases hφ₁_mem with h_eq | h_eq | h_eq
  · rw [h_eq] at hdist; exact absurd hdist (by decide)
  · rw [h_eq] at hdist; exact absurd hdist (by decide)
  · rw [Set.mem_singleton_iff.mp h_eq] at hdist; exact absurd hdist (by decide)

/-- The $F$-linear span $\langle C \rangle \le F^\iota$ of a code `C : Set (ι → F)`. -/
def codeSpan (F : Type*) [Semiring F] {ι : Type*} (C : Set (ι → F)) : Submodule F (ι → F) :=
  Submodule.span F C

theorem codeSpan_def (F : Type*) [Semiring F] {ι : Type*} (C : Set (ι → F)) :
    codeSpan F C = Submodule.span F C := by rfl

/-- The rank $\mathrm{rank}(C) = \dim_F \langle C \rangle$ of a code `C : Set (ι → F)`. -/
noncomputable def codeRank (F : Type*) [Ring F] {ι : Type*} (C : Set (ι → F)) : ℕ :=
  Module.finrank F (Submodule.span F C)

theorem codeRank_def (F : Type*) [Ring F] {ι : Type*} (C : Set (ι → F)) :
    codeRank F C = Module.finrank F (Submodule.span F C) := by rfl

@[simp] theorem codeSpan_coe_submodule (F : Type*) [Semiring F] {ι : Type*}
    (C : Submodule F (ι → F)) : codeSpan F (C : Set (ι → F)) = C := Submodule.span_eq C

@[simp] theorem codeRank_coe_submodule (F : Type*) [Ring F] {ι : Type*}
    (C : Submodule F (ι → F)) : codeRank F (C : Set (ι → F)) = Module.finrank F C := by
  rw [codeRank_def, Submodule.span_eq]

/-- Coordinate relabelling preserves `codeRank`. -/
theorem codeRank_coordEquiv (F : Type*) [Ring F] {ι κ : Type*} (e : ι ≃ κ) (C : Set (ι → F)) :
    codeRank F ((fun w k ↦ w (e.symm k)) '' C) = codeRank F C := by
  rw [codeRank_def, codeRank_def]
  have himg : (fun w k ↦ w (e.symm k)) '' C =
      ((LinearEquiv.funCongrLeft F F e.symm).toLinearMap : (ι → F) → (κ → F)) '' C := rfl
  rw [himg, ← LinearMap.map_span]
  exact LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft F F e.symm) (Submodule.span F C)

end PropelinearAndRank

/-! ### 3. General affine group `GA(r, F)`, regular subgroups, and induced permutations -/

/-- Elements $(a, M)$ of the general affine group $\mathrm{GA}(r, F)$, consisting of a translation
vector $a \in F^r$ and an invertible matrix $M \in \mathrm{GL}(r, F)$. -/
@[ext]
structure GeneralAffineGroup (r : ℕ) (F : Type*) [CommRing F] where
  /-- The translation part $a \in F^r$ of $(a, M)$. -/
  transVec : Fin r → F
  /-- The invertible linear part $M \in \mathrm{GL}(r, F)$ of $(a, M)$. -/
  linearMat : Matrix.GeneralLinearGroup (Fin r) F

namespace GeneralAffineGroup

section GroupAndAction

variable {r : ℕ} {F : Type*} [CommRing F]

/-- Identity element `(0, 1)` in `GeneralAffineGroup r F`. -/
instance instOne : One (GeneralAffineGroup r F) where one := ⟨0, 1⟩

/-- Composition `(a, M) * (b, M') = (a + M b, M M')` in `GeneralAffineGroup r F`. -/
instance instMul : Mul (GeneralAffineGroup r F) where
  mul g h := ⟨g.transVec + g.linearMat.1 *ᵥ h.transVec, g.linearMat * h.linearMat⟩

/-- Inverse `(a, M)⁻¹ = (-M⁻¹ a, M⁻¹)` in `GeneralAffineGroup r F`. -/
instance instInv : Inv (GeneralAffineGroup r F) where
  inv g := ⟨-(g.linearMat⁻¹.1 *ᵥ g.transVec), g.linearMat⁻¹⟩

theorem one_def : (1 : GeneralAffineGroup r F) = ⟨0, 1⟩ := by rfl

/-- Semidirect-product multiplication `(a, M) * (b, M') = (a + M b, M M')` in
`GeneralAffineGroup r F`. -/
theorem mul_def (g h : GeneralAffineGroup r F) :
    g * h = ⟨g.transVec + g.linearMat.1 *ᵥ h.transVec, g.linearMat * h.linearMat⟩ := by rfl

theorem inv_def (g : GeneralAffineGroup r F) :
    g⁻¹ = ⟨-(g.linearMat⁻¹.1 *ᵥ g.transVec), g.linearMat⁻¹⟩ := by rfl

@[simp, grind =] theorem one_transVec : (1 : GeneralAffineGroup r F).transVec = 0 := by rfl
@[simp, grind =] theorem one_linearMat : (1 : GeneralAffineGroup r F).linearMat = 1 := by rfl
@[simp, grind =] theorem mul_transVec (g h : GeneralAffineGroup r F) :
    (g * h).transVec = g.transVec + g.linearMat.1 *ᵥ h.transVec := by rfl
@[simp, grind =] theorem mul_linearMat (g h : GeneralAffineGroup r F) :
    (g * h).linearMat = g.linearMat * h.linearMat := by rfl
@[simp, grind =] theorem inv_transVec (g : GeneralAffineGroup r F) :
    g⁻¹.transVec = -(g.linearMat⁻¹.1 *ᵥ g.transVec) := by rfl
@[simp, grind =] theorem inv_linearMat (g : GeneralAffineGroup r F) :
    g⁻¹.linearMat = g.linearMat⁻¹ := by rfl

/-- Semidirect-product group structure on `GeneralAffineGroup r F`. -/
instance instGroup : Group (GeneralAffineGroup r F) where
  mul_assoc g h k := GeneralAffineGroup.ext
    (by simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc])
    (mul_assoc g.linearMat h.linearMat k.linearMat)
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by ext1 <;> simp

/-- Natural affine action $(a, M) \cdot b = a + M b$ of `GeneralAffineGroup r F` on `Fin r → F`. -/
instance instMulActionVec : MulAction (GeneralAffineGroup r F) (Fin r → F) where
  smul g b := g.transVec + g.linearMat.1 *ᵥ b
  one_smul b := by change 0 + (1 : Matrix (Fin r) (Fin r) F) *ᵥ b = b; simp
  mul_smul g h b := by
    change (g * h).transVec + (g * h).linearMat.1 *ᵥ b =
      g.transVec + g.linearMat.1 *ᵥ (h.transVec + h.linearMat.1 *ᵥ b)
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

@[simp, grind =] theorem smul_vec_eq (g : GeneralAffineGroup r F) (b : Fin r → F) :
    g • b = g.transVec + g.linearMat.1 *ᵥ b := by rfl

/-- Acting by an affine transformation `g` on the zero vector yields its translation vector. -/
theorem smul_zero_eq_transVec (g : GeneralAffineGroup r F) :
    g • (0 : Fin r → F) = g.transVec := by simp

end GroupAndAction

/-- Projection homomorphism $\mathrm{GA}(r, F) \to \mathrm{GL}(r, F)$ sending $(a, M) \mapsto M$. -/
def linearMatHom (r : ℕ) (F : Type*) [CommRing F] :
    GeneralAffineGroup r F →* Matrix.GeneralLinearGroup (Fin r) F where
  toFun := linearMat
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem linearMatHom_apply {r : ℕ} {F : Type*} [CommRing F] (g : GeneralAffineGroup r F) :
    linearMatHom r F g = g.linearMat := by rfl

/-- Canonical group isomorphism `GeneralAffineGroup r F ≃* ((Fin r → F) ≃ᵃ[F] (Fin r → F))`. -/
def toAffineEquivMulEquiv (r : ℕ) (F : Type*) [CommRing F] :
    GeneralAffineGroup r F ≃* ((Fin r → F) ≃ᵃ[F] (Fin r → F)) :=
  let glEquiv := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F))
  { toFun := fun g ↦ AffineEquiv.ofLinearEquiv (glEquiv g.linearMat) 0 g.transVec
    invFun := fun f ↦ ⟨f 0, glEquiv.symm f.linear⟩
    left_inv := fun g ↦ GeneralAffineGroup.ext (by simp) (glEquiv.left_inv g.linearMat)
    right_inv := fun f ↦ by
      ext x; have hx : f x = f (x +ᵥ (0 : Fin r → F)) := by simp
      rw [hx, AffineEquiv.map_vadd]; simp [glEquiv]
    map_mul' := fun g h ↦ by
      ext x i
      simp only [glEquiv, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.ofLinearEquiv_apply,
        vsub_eq_sub, sub_zero, vadd_eq_add, mul_transVec, mul_linearMat, MulEquiv.trans_apply,
        LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
        Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec, Pi.add_apply]
      abel }

@[simp] theorem toAffineEquivMulEquiv_apply {r : ℕ} {F : Type*} [CommRing F]
    (g : GeneralAffineGroup r F) (b : Fin r → F) :
    toAffineEquivMulEquiv r F g b = g.transVec + g.linearMat.1 *ᵥ b := by
  simp [toAffineEquivMulEquiv, add_comm]

@[simp] theorem toAffineEquivMulEquiv_symm_transVec {r : ℕ} {F : Type*} [CommRing F]
    (f : (Fin r → F) ≃ᵃ[F] (Fin r → F)) :
    ((toAffineEquivMulEquiv r F).symm f).transVec = f 0 := by rfl

end GeneralAffineGroup

section RegularSubgroups

/-- The pure translation subgroup $\{(a, I_r) : a \in F^r\} \trianglelefteq \mathrm{GA}(r, F)$. -/
def translationSubgroup (r : ℕ) (F : Type*) [CommRing F] : Subgroup (GeneralAffineGroup r F) :=
  (GeneralAffineGroup.linearMatHom r F).ker

@[simp, grind =] theorem mem_translationSubgroup_iff {r : ℕ} {F : Type*} [CommRing F]
    {g : GeneralAffineGroup r F} : g ∈ translationSubgroup r F ↔ g.linearMat = 1 := by rfl

/-- The translation subgroup is normal in `GeneralAffineGroup r F`. -/
instance instNormalTranslationSubgroup (r : ℕ) (F : Type*) [CommRing F] :
    (translationSubgroup r F).Normal :=
  MonoidHom.normal_ker (GeneralAffineGroup.linearMatHom r F)

/-- Canonical group isomorphism `translationSubgroup r F ≃* Multiplicative (Fin r → F)`. -/
def translationSubgroupMulEquiv (r : ℕ) (F : Type*) [CommRing F] :
    translationSubgroup r F ≃* Multiplicative (Fin r → F) where
  toFun g := Multiplicative.ofAdd g.1.transVec
  invFun a := ⟨⟨Multiplicative.toAdd a, 1⟩, rfl⟩
  left_inv g := Subtype.ext <| GeneralAffineGroup.ext rfl (mem_translationSubgroup_iff.mp g.2).symm
  right_inv _ := rfl
  map_mul' g h := by simp [mem_translationSubgroup_iff.mp g.2, ofAdd_add]

@[simp] theorem translationSubgroupMulEquiv_apply {r : ℕ} {F : Type*} [CommRing F]
    (g : translationSubgroup r F) :
    translationSubgroupMulEquiv r F g = Multiplicative.ofAdd g.1.transVec := by rfl

@[simp] theorem coe_translationSubgroupMulEquiv_symm_apply {r : ℕ} {F : Type*} [CommRing F]
    (a : Multiplicative (Fin r → F)) :
    ((translationSubgroupMulEquiv r F).symm a : GeneralAffineGroup r F) =
      ⟨Multiplicative.toAdd a, 1⟩ := by rfl

/-- A subgroup `G ≤ GeneralAffineGroup r F` is *regular* when its induced affine action on
`Fin r → F` is regular. -/
def IsRegularSubgroup {r : ℕ} {F : Type*} [CommRing F]
    (G : Subgroup (GeneralAffineGroup r F)) : Prop := IsRegularAction G (Fin r → F)

theorem isRegularSubgroup_def {r : ℕ} {F : Type*} [CommRing F]
    (G : Subgroup (GeneralAffineGroup r F)) :
    IsRegularSubgroup G = IsRegularAction G (Fin r → F) := by rfl

/-- `G ≤ GeneralAffineGroup r F` is regular iff every `a : Fin r → F` is `g.1.transVec` for a
unique `g : G`. -/
theorem isRegularSubgroup_iff_forall_existsUnique_transVec {r : ℕ} {F : Type*} [CommRing F]
    {G : Subgroup (GeneralAffineGroup r F)} :
    IsRegularSubgroup G ↔ ∀ a : Fin r → F, ∃! g : G, g.1.transVec = a := by
  rw [isRegularSubgroup_def, isRegularAction_iff_existsUnique_base (0 : Fin r → F)]
  exact forall_congr' fun a ↦ existsUnique_congr fun g ↦ by
    rw [Subgroup.smul_def, GeneralAffineGroup.smul_zero_eq_transVec]

/-- `translationSubgroup r F` is a regular subgroup of `GeneralAffineGroup r F`. -/
theorem isRegularSubgroup_translationSubgroup (r : ℕ) (F : Type*) [CommRing F] :
    IsRegularSubgroup (translationSubgroup r F) := by
  rw [isRegularSubgroup_iff_forall_existsUnique_transVec]; intro a
  refine ⟨⟨⟨a, 1⟩, rfl⟩, rfl, ?_⟩
  rintro ⟨⟨b, M⟩, hM⟩ rfl
  exact Subtype.ext (GeneralAffineGroup.ext rfl (mem_translationSubgroup_iff.mp hM))

namespace IsRegularSubgroup

variable {r : ℕ} {F : Type*} [CommRing F] {G : Subgroup (GeneralAffineGroup r F)}

/-- The unique element $g_a = (a, M_a) \in G$ of `G` with translation part `a`. -/
noncomputable def elemOfVec (hG : IsRegularSubgroup G) (a : Fin r → F) : G :=
  ((isRegularSubgroup_iff_forall_existsUnique_transVec.mp hG) a).choose

@[simp, grind =] theorem transVec_elemOfVec (hG : IsRegularSubgroup G) (a : Fin r → F) :
    (hG.elemOfVec a).1.transVec = a :=
  ((isRegularSubgroup_iff_forall_existsUnique_transVec.mp hG) a).choose_spec.1

/-- Uniqueness characterization of `hG.elemOfVec a` by its translation part. -/
theorem elemOfVec_eq_iff (hG : IsRegularSubgroup G) {a : Fin r → F} {g : G} :
    hG.elemOfVec a = g ↔ g.1.transVec = a := by
  refine ⟨?_, fun hg ↦
    (((isRegularSubgroup_iff_forall_existsUnique_transVec.mp hG) a).choose_spec.2 g hg).symm⟩
  rintro rfl; exact hG.transVec_elemOfVec a

@[simp] theorem elemOfVec_transVec (hG : IsRegularSubgroup G) (g : G) :
    hG.elemOfVec g.1.transVec = g := hG.elemOfVec_eq_iff.mpr rfl
@[simp] theorem elemOfVec_zero (hG : IsRegularSubgroup G) : hG.elemOfVec 0 = 1 :=
  hG.elemOfVec_eq_iff.mpr rfl

/-- Group multiplication law $g_a g_b = g_{a + M_a b}$ in a regular subgroup `G`. -/
theorem elemOfVec_mul (hG : IsRegularSubgroup G) (a b : Fin r → F) :
    hG.elemOfVec a * hG.elemOfVec b =
      hG.elemOfVec (a + (hG.elemOfVec a).1.linearMat.1 *ᵥ b) := by
  symm; rw [hG.elemOfVec_eq_iff]; simp

/-- Cocycle identity $M_{a + M_a b} = M_a M_b$ for the linear parts in `G`. -/
theorem linearMat_elemOfVec_mul (hG : IsRegularSubgroup G) (a b : Fin r → F) :
    (hG.elemOfVec (a + (hG.elemOfVec a).1.linearMat.1 *ᵥ b)).1.linearMat =
      (hG.elemOfVec a).1.linearMat * (hG.elemOfVec b).1.linearMat := by
  rw [← hG.elemOfVec_mul a b]; rfl

/-- The permutation $\tau \in \mathrm{Sym}(F^r)$ induced by `T : G ≃* G`, characterized by
$g_{\tau(a)} = T(g_a)$. -/
noncomputable def inducedPerm (hG : IsRegularSubgroup G) (T : G ≃* G) :
    Equiv.Perm (Fin r → F) where
  toFun a := (T (hG.elemOfVec a)).1.transVec
  invFun a := (T.symm (hG.elemOfVec a)).1.transVec
  left_inv a := by simp
  right_inv a := by simp

theorem inducedPerm_apply (hG : IsRegularSubgroup G) (T : G ≃* G) (a : Fin r → F) :
    hG.inducedPerm T a = (T (hG.elemOfVec a)).1.transVec := by rfl
theorem inducedPerm_symm_apply (hG : IsRegularSubgroup G) (T : G ≃* G) (a : Fin r → F) :
    (hG.inducedPerm T).symm a = (T.symm (hG.elemOfVec a)).1.transVec := by rfl
@[simp, grind =] theorem elemOfVec_inducedPerm (hG : IsRegularSubgroup G) (T : G ≃* G)
    (a : Fin r → F) : hG.elemOfVec (hG.inducedPerm T a) = T (hG.elemOfVec a) :=
  hG.elemOfVec_transVec (T (hG.elemOfVec a))

/-- Every automorphism-induced permutation fixes `0 : Fin r → F`. -/
@[simp, grind =] theorem inducedPerm_zero (hG : IsRegularSubgroup G) (T : G ≃* G) :
    hG.inducedPerm T 0 = 0 := by rw [inducedPerm_apply, elemOfVec_zero, map_one]; rfl

@[simp] theorem inducedPerm_refl (hG : IsRegularSubgroup G) :
    hG.inducedPerm (MulEquiv.refl G) = Equiv.refl (Fin r → F) := by ext a; simp [inducedPerm_apply]

/-- Semilinear equivariance identity $\tau(a + M_a b) = \tau(a) + M_{\tau(a)} \tau(b)$ for
`inducedPerm`. -/
theorem inducedPerm_add_mulVec (hG : IsRegularSubgroup G) (T : G ≃* G) (a b : Fin r → F) :
    hG.inducedPerm T (a + (hG.elemOfVec a).1.linearMat.1 *ᵥ b) =
      hG.inducedPerm T a +
        (hG.elemOfVec (hG.inducedPerm T a)).1.linearMat.1 *ᵥ hG.inducedPerm T b := by
  calc
    hG.inducedPerm T (a + (hG.elemOfVec a).1.linearMat.1 *ᵥ b) =
        (T (hG.elemOfVec (a + (hG.elemOfVec a).1.linearMat.1 *ᵥ b))).1.transVec := by
        rw [inducedPerm_apply]
    _ = (T (hG.elemOfVec a) * T (hG.elemOfVec b)).1.transVec := by
        rw [← hG.elemOfVec_mul, map_mul]
    _ = hG.inducedPerm T a +
          (hG.elemOfVec (hG.inducedPerm T a)).1.linearMat.1 *ᵥ hG.inducedPerm T b := by
        simp [inducedPerm_apply]

end IsRegularSubgroup

end RegularSubgroups

/-! ### 4. Component codes, cosets, Mollard code $S_\tau$, and distension -/

section HammingComponent

/-- Canonical parity-check matrix $H_C$ of the projective Hamming code on
`Projectivization F (Fin r → F)`, whose column at `p` is `p.rep`. -/
noncomputable def hammingParityCheck (F : Type*) [Field F] (r : ℕ) :
    Matrix (Fin r) (Projectivization F (Fin r → F)) F := fun i p ↦ p.rep i

theorem hammingParityCheck_def (F : Type*) [Field F] (r : ℕ) :
    hammingParityCheck F r = fun i p ↦ p.rep i := by rfl
@[simp, grind =] theorem hammingParityCheck_apply (F : Type*) [Field F] (r : ℕ) (i : Fin r)
    (p : Projectivization F (Fin r → F)) : hammingParityCheck F r i p = p.rep i := by rfl

/-- Syndrome evaluation `hammingParityCheck F r *ᵥ x = ∑ p, x p • p.rep`. -/
theorem mulVec_hammingParityCheck (F : Type*) [Field F] [Finite F] (r : ℕ)
    (x : Projectivization F (Fin r → F) → F) :
    hammingParityCheck F r *ᵥ x = ∑ p : Projectivization F (Fin r → F), x p • p.rep := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The projective Hamming component code $C = \mathcal{H}(F, F^r)$. -/
noncomputable abbrev hammingComp (F : Type*) [Field F] [Finite F] (r : ℕ) :
    TauCeti.LinearCode F (Projectivization F (Fin r → F)) :=
  TauCeti.projectiveHammingCode F (Fin r → F)

/-- The linear code checked by `hammingParityCheck F r` equals `hammingComp F r`. -/
theorem checkedBy_hammingParityCheck (F : Type*) [Field F] [Finite F] (r : ℕ) :
    (hammingParityCheck F r).checkedBy = hammingComp F r := by
  ext x
  rw [Matrix.mem_checkedBy_iff, mulVec_hammingParityCheck, TauCeti.mem_projectiveHammingCode_iff]

/-- Over a finite field `F`, `(hammingParityCheck F r).mulVecLin` is surjective onto `Fin r → F`. -/
theorem mulVec_hammingParityCheck_surjective (F : Type*) [Field F] [Finite F] (r : ℕ) :
    Function.Surjective (hammingParityCheck F r).mulVecLin := by
  intro a; rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, map_zero _⟩
  · classical
    let p : Projectivization F (Fin r → F) := Projectivization.mk F a ha
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F a ha
    refine ⟨Pi.single p (u⁻¹ : F), ?_⟩
    rw [Matrix.mulVecLin_apply, mulVec_hammingParityCheck,
      Fintype.sum_eq_single p fun q hq ↦ by simp [hq], Pi.single_eq_same]
    have hrep : p.rep = (u : F) • a := by simpa [p, Units.smul_def] using hu.symm
    rw [hrep, inv_smul_smul₀ u.ne_zero]

/-- Dimension formula $\dim_F(C) = \frac{q^r - 1}{q - 1} - r$ for `hammingComp F r`. -/
theorem finrank_hammingComp (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Module.finrank F (hammingComp F r) =
      (Fintype.card F ^ r - 1) / (Fintype.card F - 1) - r := by
  rw [hammingComp, TauCeti.finrank_projectiveHammingCode, card_projectivization_fin,
    Module.finrank_fin_fun]

/-- Syndrome coset $C_a = \{x : H_C x^T = a\}$ of `hammingComp F r`. -/
noncomputable def hammingCoset (F : Type*) [Field F] [Finite F] (r : ℕ) (a : Fin r → F) :
    Set (Projectivization F (Fin r → F) → F) := {x | hammingParityCheck F r *ᵥ x = a}

theorem hammingCoset_def (F : Type*) [Field F] [Finite F] (r : ℕ) (a : Fin r → F) :
    hammingCoset F r a = {x | hammingParityCheck F r *ᵥ x = a} := by rfl
@[simp, grind =] theorem mem_hammingCoset_iff {F : Type*} [Field F] [Finite F] {r : ℕ}
    {a : Fin r → F} {x : Projectivization F (Fin r → F) → F} :
    x ∈ hammingCoset F r a ↔ hammingParityCheck F r *ᵥ x = a := by rfl

@[simp] theorem hammingCoset_zero (F : Type*) [Field F] [Finite F] (r : ℕ) :
    hammingCoset F r 0 = (hammingComp F r : Set (Projectivization F (Fin r → F) → F)) := by
  ext x; rw [mem_hammingCoset_iff, SetLike.mem_coe, ← checkedBy_hammingParityCheck,
    Matrix.mem_checkedBy_iff]

/-- Every syndrome coset `hammingCoset F r a` is nonempty. -/
theorem hammingCoset_nonempty (F : Type*) [Field F] [Finite F] (r : ℕ) (a : Fin r → F) :
    (hammingCoset F r a).Nonempty := mulVec_hammingParityCheck_surjective F r a

/-- The difference of any two words in `hammingCoset F r a` belongs to `hammingComp F r`. -/
theorem sub_mem_hammingComp_of_mem_hammingCoset {F : Type*} [Field F] [Finite F] {r : ℕ}
    {a : Fin r → F} {x₁ x₂ : Projectivization F (Fin r → F) → F}
    (hx₁ : x₁ ∈ hammingCoset F r a) (hx₂ : x₂ ∈ hammingCoset F r a) :
    x₁ - x₂ ∈ hammingComp F r := by
  rw [← checkedBy_hammingParityCheck, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub,
    mem_hammingCoset_iff.mp hx₁, mem_hammingCoset_iff.mp hx₂, sub_self]

/-- Translating `x ∈ hammingCoset F r a` by `z` stays in `hammingCoset F r a` iff
`z ∈ hammingComp F r`. -/
theorem add_mem_hammingCoset_iff {F : Type*} [Field F] [Finite F] {r : ℕ} {a : Fin r → F}
    {x z : Projectivization F (Fin r → F) → F} (hx : x ∈ hammingCoset F r a) :
    x + z ∈ hammingCoset F r a ↔ z ∈ hammingComp F r := by
  rw [mem_hammingCoset_iff, Matrix.mulVec_add, mem_hammingCoset_iff.mp hx,
    ← checkedBy_hammingParityCheck, Matrix.mem_checkedBy_iff, add_eq_left]

end HammingComponent

section AffineComponent

/-- Parity-check matrix $H_D = \binom{\mathbf{1}}{H'}$ with rows `Unit ⊕ Fin r` and columns
`a : Fin r → F`. -/
def affineParityCheck (F : Type*) [CommRing F] (r : ℕ) : Matrix (Unit ⊕ Fin r) (Fin r → F) F :=
  fun row a ↦ match row with | Sum.inl () => 1 | Sum.inr i => a i

theorem affineParityCheck_def (F : Type*) [CommRing F] (r : ℕ) :
    affineParityCheck F r = fun row a ↦ match row with | Sum.inl () => 1 | Sum.inr i => a i := by
  rfl
@[simp, grind =] theorem affineParityCheck_inl (F : Type*) [CommRing F] (r : ℕ) (u : Unit)
    (a : Fin r → F) : affineParityCheck F r (Sum.inl u) a = 1 := by rfl
@[simp, grind =] theorem affineParityCheck_inr (F : Type*) [CommRing F] (r : ℕ) (i : Fin r)
    (a : Fin r → F) : affineParityCheck F r (Sum.inr i) a = a i := by rfl

@[simp] theorem mulVec_affineParityCheck_inl (F : Type*) [CommRing F] [Fintype F] (r : ℕ)
    (y : (Fin r → F) → F) (u : Unit) :
    (affineParityCheck F r *ᵥ y) (Sum.inl u) = ∑ a : Fin r → F, y a := by
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem mulVec_affineParityCheck_inr (F : Type*) [CommRing F] [Fintype F] (r : ℕ)
    (y : (Fin r → F) → F) (i : Fin r) :
    (affineParityCheck F r *ᵥ y) (Sum.inr i) = ∑ a : Fin r → F, y a * a i := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The extended-affine linear component code $D = \ker(H_D) \le F^{F^r}$ of length $q^r$. -/
noncomputable def affineComp (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    TauCeti.LinearCode F (Fin r → F) := (affineParityCheck F r).checkedBy

theorem affineComp_def (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    affineComp F r = (affineParityCheck F r).checkedBy := by rfl

@[simp, grind =] theorem mem_affineComp_iff {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {y : (Fin r → F) → F} :
    y ∈ affineComp F r ↔ (∑ a : Fin r → F, y a = 0) ∧ (∑ a : Fin r → F, y a • a = 0) := by
  rw [affineComp_def, Matrix.mem_checkedBy_iff]
  refine ⟨fun h ↦ ⟨by simpa using congrFun h (Sum.inl ()),
    funext fun i ↦ by simpa [Finset.sum_apply] using congrFun h (Sum.inr i)⟩, ?_⟩
  rintro ⟨hsum, hvec⟩; ext (u | i)
  · simpa using hsum
  · simpa [Finset.sum_apply] using congrFun hvec i

/-- Weight-$\le 2$ coset leader $y_a = e_0 - e_a$ on `Fin r → F`. -/
noncomputable def cosetLeader (F : Type*) [Ring F] (r : ℕ) (a : Fin r → F) : (Fin r → F) → F := by
  classical exact Pi.single 0 1 - Pi.single a 1

theorem cosetLeader_def (F : Type*) [Ring F] [DecidableEq F] (r : ℕ) (a : Fin r → F) :
    cosetLeader F r a = Pi.single 0 1 - Pi.single a 1 := by
  ext b; unfold cosetLeader
  simp only [Pi.sub_apply, Pi.single_apply]; congr 1 <;> split_ifs <;> rfl

theorem cosetLeader_apply (F : Type*) [Ring F] [DecidableEq F] (r : ℕ) (a b : Fin r → F) :
    cosetLeader F r a b = (if b = 0 then 1 else 0) - (if b = a then 1 else 0) := by
  rw [cosetLeader_def]; simp [Pi.single_apply]

@[simp] theorem cosetLeader_zero (F : Type*) [Ring F] (r : ℕ) : cosetLeader F r 0 = 0 := by
  unfold cosetLeader; exact sub_self _

/-- Every coset leader `cosetLeader F r a` has zero coordinate sum. -/
theorem sum_cosetLeader (F : Type*) [Ring F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    ∑ b : Fin r → F, cosetLeader F r a b = 0 := by classical rw [cosetLeader_def]; simp

/-- Weighted vector sum $\sum_b (y_a)_b b = -a$ for `cosetLeader F r a`. -/
theorem sum_smul_cosetLeader (F : Type*) [Ring F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    ∑ b : Fin r → F, cosetLeader F r a b • b = -a := by
  classical rw [cosetLeader_def]; simp [sub_smul]

/-- Syndrome formula $H_D y_a^T = -\binom{0}{a}$ for `cosetLeader F r a`. -/
theorem mulVec_affineParityCheck_cosetLeader (F : Type*) [CommRing F] [Fintype F] (r : ℕ)
    (a : Fin r → F) :
    affineParityCheck F r *ᵥ cosetLeader F r a = -Sum.elim (fun _ : Unit ↦ (0 : F)) a := by
  ext (u | i)
  · simp [sum_cosetLeader]
  · simpa [Finset.sum_apply] using congrFun (sum_smul_cosetLeader F r a) i

/-- Hamming weight of `cosetLeader F r a`: `0` when `a = 0` and `2` when `a ≠ 0`. -/
theorem hammingNorm_cosetLeader (F : Type*) [Ring F] [Nontrivial F] [Fintype F] [DecidableEq F]
    (r : ℕ) (a : Fin r → F) :
    hammingNorm (cosetLeader F r a) = if a = 0 then 0 else 2 := by
  split_ifs with ha
  · simp [ha]
  · have hfilter : (Finset.univ.filter fun b : Fin r → F ↦ cosetLeader F r a b ≠ 0) = {0, a} := by
      ext b; rw [Finset.mem_filter, cosetLeader_apply]
      by_cases hb0 : b = 0 <;> by_cases hba : b = a <;> simp_all
    rw [hammingNorm, hfilter, Finset.card_pair (Ne.symm ha)]

/-- Over any finite field `F` and `r : ℕ`, `(affineParityCheck F r).mulVecLin` is surjective. -/
theorem mulVec_affineParityCheck_surjective (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Function.Surjective (affineParityCheck F r).mulVecLin := by
  intro s; classical
  refine ⟨Pi.single 0 (s (Sum.inl ())) - cosetLeader F r (fun i ↦ s (Sum.inr i)), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub, mulVec_affineParityCheck_cosetLeader]
  ext (u | i)
  · cases u; simp
  · simp

private lemma le_pow_card_add_one (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    r + 1 ≤ Fintype.card F ^ r := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow_pos : 1 ≤ Fintype.card F ^ r := Nat.one_le_pow r _ (by omega)
    calc
      (r + 1) + 1 ≤ Fintype.card F ^ r + Fintype.card F ^ r := by omega
      _ = 2 * Fintype.card F ^ r := (two_mul _).symm
      _ ≤ Fintype.card F * Fintype.card F ^ r := Nat.mul_le_mul_right _ hq
      _ = Fintype.card F ^ (r + 1) := (pow_succ' _ _).symm

/-- Dimension formula $\dim_F(D) = q^r - (r + 1)$ for `affineComp F r`. -/
theorem finrank_affineComp (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Module.finrank F (affineComp F r) = Fintype.card F ^ r - (r + 1) := by
  rw [affineComp_def, Matrix.finrank_checkedBy, Fintype.card_fun, Fintype.card_fin]
  have hrk : (affineParityCheck F r).rank = r + 1 := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr (mulVec_affineParityCheck_surjective F r),
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin, add_comm]
  rw [hrk]

/-- Dimension formula $\dim_F(D^\perp) = r + 1$ for the Euclidean dual of `affineComp F r`. -/
theorem finrank_euclideanDual_affineComp (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Module.finrank F (Submodule.euclideanDual (affineComp F r)) = r + 1 := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (affineComp F r)
  rw [finrank_affineComp, Fintype.card_fun, Fintype.card_fin] at hsum
  have hle := le_pow_card_add_one F r; omega

/-- Every nonzero codeword in `affineComp F r` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_affineComp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {y : (Fin r → F) → F} (hy : y ∈ affineComp F r) (hy0 : y ≠ 0) :
    3 ≤ hammingNorm y := by
  by_contra hlt; push Not at hlt
  obtain ⟨hsum, hvec⟩ := mem_affineComp_iff.mp hy
  let S := Finset.univ.filter fun a : Fin r → F ↦ y a ≠ 0
  have hS_card : S.card = hammingNorm y := rfl
  have hS_pos : 0 < S.card := by rwa [hS_card, hammingNorm_pos_iff]
  have hS_sum : ∑ a ∈ S, y a = 0 := by
    rw [← hsum]; exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by
      have hya : y a = 0 := by simpa [S] using ha
      simp [hya]
  have hS_vec : ∑ a ∈ S, y a • a = 0 := by
    rw [← hvec]; exact Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by
      have hya : y a = 0 := by simpa [S] using ha
      simp [hya]
  by_cases h1 : S.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have haS : a ∈ S := by rw [ha]; exact Finset.mem_singleton_self a
    rw [ha, Finset.sum_singleton] at hS_sum
    exact (Finset.mem_filter.mp haS).2 hS_sum
  · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
    have haS : a ∈ S := by rw [hab_eq]; exact Finset.mem_insert_self a {b}
    have hya : y a ≠ 0 := (Finset.mem_filter.mp haS).2
    rw [hab_eq, Finset.sum_pair hab] at hS_sum hS_vec
    rw [eq_neg_of_add_eq_zero_right hS_sum, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hS_vec
    exact hab (sub_eq_zero.mp ((smul_eq_zero.mp hS_vec).resolve_left hya))

/-- Extended-affine coset $D_a = D + e_0 - e_a$ of `affineComp F r`. -/
noncomputable def affineCoset (F : Type*) [Field F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    Set ((Fin r → F) → F) := {y | y - cosetLeader F r a ∈ affineComp F r}

theorem affineCoset_def (F : Type*) [Field F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    affineCoset F r a = {y | y - cosetLeader F r a ∈ affineComp F r} := by rfl

theorem mem_affineCoset_iff_sub {F : Type*} [Field F] [Fintype F] {r : ℕ} {a : Fin r → F}
    {y : (Fin r → F) → F} : y ∈ affineCoset F r a ↔ y - cosetLeader F r a ∈ affineComp F r := by
  rfl

@[simp, grind =] theorem mem_affineCoset_iff {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {a : Fin r → F} {y : (Fin r → F) → F} :
    y ∈ affineCoset F r a ↔ (∑ b : Fin r → F, y b = 0) ∧ (∑ b : Fin r → F, y b • b = -a) := by
  rw [mem_affineCoset_iff_sub, mem_affineComp_iff]
  have h1 : ∑ b : Fin r → F, (y - cosetLeader F r a) b = ∑ b : Fin r → F, y b := by
    simp [Finset.sum_sub_distrib, sum_cosetLeader]
  have h2 : ∑ b : Fin r → F, (y - cosetLeader F r a) b • b = (∑ b : Fin r → F, y b • b) + a := by
    simp [sub_smul, Finset.sum_sub_distrib, sum_smul_cosetLeader]
  rw [h1, h2, add_eq_zero_iff_eq_neg]

/-- Every word in `affineCoset F r a` satisfies the overall parity check $\sum_b y_b = 0$. -/
theorem sum_eq_zero_of_mem_affineCoset {F : Type*} [Field F] [Fintype F] {r : ℕ} {a : Fin r → F}
    {y : (Fin r → F) → F} (hy : y ∈ affineCoset F r a) : ∑ b : Fin r → F, y b = 0 :=
  (mem_affineCoset_iff.mp hy).1

@[simp] theorem affineCoset_zero (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    affineCoset F r 0 = (affineComp F r : Set ((Fin r → F) → F)) := by
  ext y; simp [mem_affineCoset_iff, mem_affineComp_iff]

/-- The coset leader `cosetLeader F r a` belongs to `affineCoset F r a`. -/
theorem cosetLeader_mem_affineCoset (F : Type*) [Field F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    cosetLeader F r a ∈ affineCoset F r a := by
  rw [mem_affineCoset_iff_sub, sub_self]; exact (affineComp F r).zero_mem

/-- Every coset `affineCoset F r a` is nonempty. -/
theorem affineCoset_nonempty (F : Type*) [Field F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    (affineCoset F r a).Nonempty := ⟨cosetLeader F r a, cosetLeader_mem_affineCoset F r a⟩

/-- The difference of any two words in `affineCoset F r a` belongs to `affineComp F r`. -/
theorem sub_mem_affineComp_of_mem_affineCoset {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {a : Fin r → F} {y₁ y₂ : (Fin r → F) → F}
    (hy₁ : y₁ ∈ affineCoset F r a) (hy₂ : y₂ ∈ affineCoset F r a) :
    y₁ - y₂ ∈ affineComp F r := by
  have hsub : y₁ - y₂ = (y₁ - cosetLeader F r a) - (y₂ - cosetLeader F r a) := by abel
  rw [hsub]
  exact (affineComp F r).sub_mem (mem_affineCoset_iff_sub.mp hy₁) (mem_affineCoset_iff_sub.mp hy₂)

/-- Block Hamming parity-check matrix $\begin{pmatrix} 0 & 1 \\ H_C & H' \end{pmatrix}$. -/
noncomputable def blockHammingParityCheck (F : Type*) [Field F] (r : ℕ) :
    Matrix (Unit ⊕ Fin r) (Projectivization F (Fin r → F) ⊕ (Fin r → F)) F :=
  Matrix.fromCols
    (Matrix.fromRows (0 : Matrix Unit (Projectivization F (Fin r → F)) F) (hammingParityCheck F r))
    (affineParityCheck F r)

@[simp] theorem blockHammingParityCheck_inl_inl (F : Type*) [Field F] (r : ℕ) (u : Unit)
    (p : Projectivization F (Fin r → F)) :
    blockHammingParityCheck F r (Sum.inl u) (Sum.inl p) = 0 := by rfl
@[simp] theorem blockHammingParityCheck_inl_inr (F : Type*) [Field F] (r : ℕ) (u : Unit)
    (a : Fin r → F) : blockHammingParityCheck F r (Sum.inl u) (Sum.inr a) = 1 := by rfl
@[simp] theorem blockHammingParityCheck_inr_inl (F : Type*) [Field F] (r : ℕ) (i : Fin r)
    (p : Projectivization F (Fin r → F)) :
    blockHammingParityCheck F r (Sum.inr i) (Sum.inl p) = hammingParityCheck F r i p := by rfl
@[simp] theorem blockHammingParityCheck_inr_inr (F : Type*) [Field F] (r : ℕ) (i : Fin r)
    (a : Fin r → F) : blockHammingParityCheck F r (Sum.inr i) (Sum.inr a) = a i := by rfl

/-- Canonical coordinate equivalence identifying `Projectivization F (Fin r → F) ⊕ (Fin r → F)`
with `Fin ((|F| ^ (r + 1) - 1) / (|F| - 1))`. -/
noncomputable def mollardCoordEquiv (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    (Projectivization F (Fin r → F) ⊕ (Fin r → F)) ≃
      Fin ((Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1)) :=
  Fintype.equivFinOfCardEq (card_mollardCoord F r)

end AffineComponent

section MollardAndDistension

/-- Left coordinate-permutation linear equivalence $(\tau(y))_b = y_{\tau^{-1}(b)}$ on
`(Fin r → F) → F`. -/
def permWordEquiv (F : Type*) [Semiring F] {r : ℕ} (τ : Equiv.Perm (Fin r → F)) :
    ((Fin r → F) → F) ≃ₗ[F] ((Fin r → F) → F) := LinearEquiv.funCongrLeft F F τ.symm

theorem permWordEquiv_def (F : Type*) [Semiring F] {r : ℕ} (τ : Equiv.Perm (Fin r → F)) :
    permWordEquiv F τ = LinearEquiv.funCongrLeft F F τ.symm := by rfl
@[simp, grind =] theorem permWordEquiv_apply (F : Type*) [Semiring F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) (y : (Fin r → F) → F) (b : Fin r → F) :
    permWordEquiv F τ y b = y (τ.symm b) := by rfl
@[simp, grind =] theorem permWordEquiv_symm_apply (F : Type*) [Semiring F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) (y : (Fin r → F) → F) (b : Fin r → F) :
    (permWordEquiv F τ).symm y b = y (τ b) := by rfl

/-- `permWordEquiv F τ` maps `Pi.single a c` to `Pi.single (τ a) c`. -/
theorem permWordEquiv_single (F : Type*) [Semiring F] {r : ℕ} [DecidableEq (Fin r → F)]
    (τ : Equiv.Perm (Fin r → F)) (a : Fin r → F) (c : F) :
    permWordEquiv F τ (Pi.single a c) = Pi.single (τ a) c := by
  ext b; simp [Pi.single_apply, τ.symm_apply_eq]

/-- When `τ 0 = 0`, `permWordEquiv F τ` sends `cosetLeader F r a` to `cosetLeader F r (τ a)`. -/
theorem permWordEquiv_cosetLeader {F : Type*} [Ring F] {r : ℕ} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) (a : Fin r → F) :
    permWordEquiv F τ (cosetLeader F r a) = cosetLeader F r (τ a) := by
  classical
  change permWordEquiv F τ (Pi.single 0 1 - Pi.single a 1) = Pi.single 0 1 - Pi.single (τ a) 1
  rw [map_sub, permWordEquiv_single, permWordEquiv_single, hτ]

private lemma checkedBy_fromRows_eq_inf {F ρ₁ ρ₂ ι : Type*} [Field F] [Fintype ι]
    (H₁ : Matrix ρ₁ ι F) (H₂ : Matrix ρ₂ ι F) :
    (Matrix.fromRows H₁ H₂).checkedBy = H₁.checkedBy ⊓ H₂.checkedBy := by
  ext x; simp only [Matrix.mem_checkedBy_iff, Submodule.mem_inf, Matrix.fromRows_mulVec]
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h₁, h₂⟩ ↦ by ext (_ | _) <;> simp [h₁, h₂]⟩

section FieldFintype

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- The Mollard code $S_\tau = \bigcup_{a \in F^r} C_a \times D_{\tau(a)}$ associated to a
permutation `τ : Equiv.Perm (Fin r → F)`. -/
noncomputable def mollardCode (τ : Equiv.Perm (Fin r → F)) :
    Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :=
  ⋃ a : Fin r → F, codeConcat (hammingCoset F r a) (affineCoset F r (τ a))

theorem mollardCode_def (τ : Equiv.Perm (Fin r → F)) :
    mollardCode τ = ⋃ a : Fin r → F, codeConcat (hammingCoset F r a) (affineCoset F r (τ a)) := by
  rfl

@[grind =] theorem mem_mollardCode_iff {τ : Equiv.Perm (Fin r → F)}
    {w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F} :
    w ∈ mollardCode τ ↔
      ∃ a : Fin r → F, w ∈ codeConcat (hammingCoset F r a) (affineCoset F r (τ a)) :=
  Set.mem_iUnion

@[simp, grind =] theorem wordConcat_mem_mollardCode_iff {τ : Equiv.Perm (Fin r → F)}
    {x : Projectivization F (Fin r → F) → F} {y : (Fin r → F) → F} :
    wordConcat x y ∈ mollardCode τ ↔
      y ∈ affineCoset F r (τ (hammingParityCheck F r *ᵥ x)) := by
  rw [mem_mollardCode_iff]; simp only [wordConcat_mem_codeConcat_iff, mem_hammingCoset_iff]
  exact ⟨fun ⟨_, ha, hy⟩ ↦ ha ▸ hy, fun hy ↦ ⟨_, rfl, hy⟩⟩

/-- When `τ 0 = 0`, the all-zeros word belongs to `mollardCode τ`. -/
theorem zero_mem_mollardCode {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) :
    (0 : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ∈ mollardCode τ := by
  rw [← wordConcat_zero_zero, wordConcat_mem_mollardCode_iff, Matrix.mulVec_zero, hτ,
    affineCoset_zero]
  exact (affineComp F r).zero_mem

/-- Standard `Fin`-indexed realization of `mollardCode τ` in `Fin n → F`. -/
noncomputable def mollardFinCode (τ : Equiv.Perm (Fin r → F)) :
    Set (Fin ((Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1)) → F) :=
  (fun w i ↦ w ((mollardCoordEquiv F r).symm i)) '' mollardCode τ

theorem mollardFinCode_def (τ : Equiv.Perm (Fin r → F)) :
    mollardFinCode τ = (fun w i ↦ w ((mollardCoordEquiv F r).symm i)) '' mollardCode τ := by rfl

@[simp] theorem mem_mollardFinCode_iff {τ : Equiv.Perm (Fin r → F)}
    {u : Fin ((Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1)) → F} :
    u ∈ mollardFinCode τ ↔ (fun c ↦ u (mollardCoordEquiv F r c)) ∈ mollardCode τ := by
  rw [mollardFinCode_def, Set.mem_image]
  refine ⟨?_, fun hu ↦ ⟨fun c ↦ u (mollardCoordEquiv F r c), hu, funext fun i ↦ by simp⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hwu : (fun c ↦ w ((mollardCoordEquiv F r).symm (mollardCoordEquiv F r c))) = w :=
    funext fun c ↦ by simp
  rwa [hwu]

@[simp] theorem codeRank_mollardFinCode_eq (τ : Equiv.Perm (Fin r → F)) :
    codeRank F (mollardFinCode τ) = codeRank F (mollardCode τ) :=
  codeRank_coordEquiv F (mollardCoordEquiv F r) (mollardCode τ)

@[simp] theorem isPropelinear_mollardFinCode_iff (τ : Equiv.Perm (Fin r → F)) :
    IsPropelinear (mollardFinCode τ) ↔ IsPropelinear (mollardCode τ) :=
  isPropelinear_coordEquiv_iff (mollardCoordEquiv F r)

/-- Coordinate-permuted component code $\tau(D) \le F^{F^r}$. -/
noncomputable def permAffineComp (τ : Equiv.Perm (Fin r → F)) :
    TauCeti.LinearCode F (Fin r → F) :=
  (affineComp F r).map (permWordEquiv F τ).toLinearMap

theorem permAffineComp_def (τ : Equiv.Perm (Fin r → F)) :
    permAffineComp τ = (affineComp F r).map (permWordEquiv F τ).toLinearMap := by rfl

@[simp, grind =] theorem mem_permAffineComp_iff {τ : Equiv.Perm (Fin r → F)}
    {z : (Fin r → F) → F} :
    z ∈ permAffineComp τ ↔ (permWordEquiv F τ).symm z ∈ affineComp F r := by
  rw [permAffineComp_def]; exact Submodule.mem_map_equiv (affineComp F r) (e := permWordEquiv F τ)

/-- `permWordEquiv F τ` preserves and reflects membership between `affineComp F r` and
`permAffineComp τ`. -/
theorem permWordEquiv_mem_permAffineComp_iff {τ : Equiv.Perm (Fin r → F)} {y : (Fin r → F) → F} :
    permWordEquiv F τ y ∈ permAffineComp τ ↔ y ∈ affineComp F r := by
  rw [mem_permAffineComp_iff, LinearEquiv.symm_apply_apply]

/-- The *distension* $\dim_F(D) - \dim_F(D \cap \tau(D))$ of `τ : Equiv.Perm (Fin r → F)`. -/
noncomputable def distension (τ : Equiv.Perm (Fin r → F)) : ℕ :=
  Module.finrank F (affineComp F r) - Module.finrank F ↥(affineComp F r ⊓ permAffineComp τ)

theorem distension_def (τ : Equiv.Perm (Fin r → F)) :
    distension τ = Module.finrank F (affineComp F r) -
      Module.finrank F ↥(affineComp F r ⊓ permAffineComp τ) := by rfl

/-- Distension is invariant under inverting `τ`. -/
@[simp] theorem distension_symm (τ : Equiv.Perm (Fin r → F)) :
    distension τ.symm = distension τ := by
  rw [distension_def, distension_def]
  have hmap : (affineComp F r ⊓ permAffineComp τ.symm).map (permWordEquiv F τ).toLinearMap =
      affineComp F r ⊓ permAffineComp τ := by
    ext z
    rw [Submodule.mem_map_equiv _ (e := permWordEquiv F τ), Submodule.mem_inf, Submodule.mem_inf,
      mem_permAffineComp_iff, mem_permAffineComp_iff]
    have hinv : (permWordEquiv F τ.symm).symm ((permWordEquiv F τ).symm z) = z := by ext b; simp
    rw [hinv, and_comm]
  rw [← LinearEquiv.finrank_map_eq (permWordEquiv F τ) (affineComp F r ⊓ permAffineComp τ.symm),
    hmap]

/-- Stacked parity-check rank formula with `submatrix id τ.symm`:
$\mathrm{distension}(\tau) = \mathrm{rank}\binom{H_D}{H_D \circ \tau^{-1}} - \dim_F(D^\perp)$. -/
theorem distension_eq_rank_fromRows_sub (τ : Equiv.Perm (Fin r → F)) :
    distension τ =
      (Matrix.fromRows (affineParityCheck F r)
        ((affineParityCheck F r).submatrix id τ.symm)).rank -
        Module.finrank F (Submodule.euclideanDual (affineComp F r)) := by
  set M := Matrix.fromRows (affineParityCheck F r) ((affineParityCheck F r).submatrix id τ.symm)
  have hchk : M.checkedBy = affineComp F r ⊓ permAffineComp τ := by
    rw [checkedBy_fromRows_eq_inf, Matrix.checkedBy_submatrix_equiv, ← affineComp_def,
      permAffineComp_def, permWordEquiv_def]
  have hdim_inf : Module.finrank F ↥(affineComp F r ⊓ permAffineComp τ) =
      Fintype.card (Fin r → F) - M.rank := by rw [← hchk, Matrix.finrank_checkedBy]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (affineComp F r)
  have hmono : Module.finrank F ↥(affineComp F r ⊓ permAffineComp τ) ≤
      Module.finrank F (affineComp F r) := Submodule.finrank_mono inf_le_left
  have hrk_le : M.rank ≤ Fintype.card (Fin r → F) := Matrix.rank_le_card_width M
  rw [distension_def, hdim_inf]; omega

/-- Stacked parity-check rank formula with `submatrix id τ`:
$\mathrm{distension}(\tau) = \mathrm{rank}\binom{H_D}{H_D \circ \tau} - \dim_F(D^\perp)$. -/
theorem distension_eq_rank_fromRows_sub' (τ : Equiv.Perm (Fin r → F)) :
    distension τ =
      (Matrix.fromRows (affineParityCheck F r)
        ((affineParityCheck F r).submatrix id τ)).rank -
        Module.finrank F (Submodule.euclideanDual (affineComp F r)) := by
  rw [← distension_symm τ]; simpa using distension_eq_rank_fromRows_sub τ.symm

end FieldFintype

/-- For the identity permutation, `mollardCode (Equiv.refl _)` equals the linear Hamming code
checked by `blockHammingParityCheck F r`. -/
theorem checkedBy_blockHammingParityCheck (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    ((blockHammingParityCheck F r).checkedBy :
        Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F)) =
      mollardCode (Equiv.refl (Fin r → F)) := by
  ext w; conv_lhs => rw [← wordConcat_surjective w]
  conv_rhs => rw [← wordConcat_surjective w]
  rw [SetLike.mem_coe, Matrix.mem_checkedBy_iff, wordConcat_mem_mollardCode_iff, Equiv.refl_apply,
    mem_affineCoset_iff]
  have hmul : blockHammingParityCheck F r *ᵥ wordConcat (w ∘ Sum.inl) (w ∘ Sum.inr) =
      Matrix.fromRows (0 : Matrix Unit _ F) (hammingParityCheck F r) *ᵥ (w ∘ Sum.inl) +
        affineParityCheck F r *ᵥ (w ∘ Sum.inr) := Matrix.fromCols_mulVec _ _ _
  rw [hmul]; constructor
  · intro h; refine ⟨by simpa using congrFun h (Sum.inl ()), funext fun i ↦ ?_⟩
    have hi := congrFun h (Sum.inr i)
    simp only [Pi.add_apply, Matrix.fromRows_mulVec, Sum.elim_inr, mulVec_affineParityCheck_inr,
      Pi.zero_apply] at hi
    simpa [Finset.sum_apply, eq_neg_iff_add_eq_zero, add_comm] using hi
  · rintro ⟨hsum, hvec⟩; ext (u | i); · simpa using hsum
    have hi := congrFun hvec i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.add_apply,
      Matrix.fromRows_mulVec, Sum.elim_inr, mulVec_affineParityCheck_inr, Pi.zero_apply,
      Function.comp_apply] at hi ⊢
    rw [hi, add_neg_cancel]

@[simp] theorem permAffineComp_refl {F : Type*} [Field F] [Fintype F] (r : ℕ) :
    permAffineComp (Equiv.refl (Fin r → F)) = affineComp F r := by
  ext y; simp [mem_permAffineComp_iff]

@[simp] theorem distension_refl {F : Type*} [Field F] [Fintype F] (r : ℕ) :
    distension (Equiv.refl (Fin r → F)) = 0 := by
  rw [distension_def, permAffineComp_refl, inf_idem, Nat.sub_self]

end MollardAndDistension

end Papers.arxiv_2112_08659
