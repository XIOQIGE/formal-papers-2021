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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2105_07247.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Coset conjugacy classes and unitary coset character matrices

This module proves Theorem 1 of Tim Dokchitser and Vladimir Dokchitser,
*Character formula for conjugacy classes in a coset* (`arXiv:2105.07247v2`), together with its six
intermediate claims, the classical trivial-coset special case, and the full-group specialization
(Remark 4) recovering the unitarity of the modified character table.

## Main declarations

* `Papers.arxiv_2105_07247.cosetIndicatorChar_apply_ite`,
  `Papers.arxiv_2105_07247.classFunctionMul_cosetIndicatorChar_apply_ite`: Claim (i), identifying
  `π_q` as the indicator of `qN` and `π_q ⊗ ρ` as the restriction of `ρ` to `qN` extended by `0`.
* `Papers.arxiv_2105_07247.cosetIndicatorChar_mul_irrep_eq_zero_of_notMem`,
  `Papers.arxiv_2105_07247.cosetIndicatorChar_mul_irrep_eq_sum_quotient`,
  `Papers.arxiv_2105_07247.hermitianPairing_cosetIndicatorChar_mul_irrep_self_of_mem`: Claim (ii)
  and equation `(\dagger)`, characterizing vanishing and norm squared `1 / #[ρ]` of `π_q ⊗ ρ`.
* `Papers.arxiv_2105_07247.mk_mem_cosetNonzeroOrbits_iff_mem_commonKer`,
  `Papers.arxiv_2105_07247.mem_cosetNonzeroOrbits_iff_mem_commonKer`: Claim (iii), showing
  `[ρ] ∈ R_q ↔ qN ∈ ⋂_{χ ∈ Stab(ρ)} ker χ`.
* `Papers.arxiv_2105_07247.OrthonormalCosetIndex`,
  `Papers.arxiv_2105_07247.cosetBasisFun`,
  `Papers.arxiv_2105_07247.isHermitianOrthonormal_cosetBasisFun`,
  `Papers.arxiv_2105_07247.card_orthonormalCosetIndex`, `Papers.arxiv_2105_07247.cosetBasis`:
  Claim (iv), constructing the orthonormal basis `{√#[ρ] (π_q ⊗ ρ)}` of complex class functions.
* `Papers.arxiv_2105_07247.card_cosetConjClasses_eq_card_cosetNonzeroOrbits`: Claim (v) and the
  first assertion of Theorem 1, `#J_q = #R_q`.
* `Papers.arxiv_2105_07247.cosetCharacterMatrix_mul_conjTranspose`,
  `Papers.arxiv_2105_07247.conjTranspose_mul_cosetCharacterMatrix`,
  `Papers.arxiv_2105_07247.cosetCharacterMatrix_submatrix_mem_unitaryGroup`,
  `Papers.arxiv_2105_07247.cosetCharacterMatrixDefault_submatrix_mem_unitaryGroup`: Claim (vi)
  and the second assertion of Theorem 1, unitarity of `M_q` for arbitrary orbit representatives.
* `Papers.arxiv_2105_07247.card_cosetConjClasses_one_eq_card_irrepOrbit`,
  `Papers.arxiv_2105_07247.cosetCharacterMatrix_top_submatrix_mem_unitaryGroup`: the trivial-coset
  (`q = 1`) and full-group (`N = ⊤`, Remark 4) specializations.

## Source correspondence

* Introductory identity (Tappe's theorem for `N`, `clifford.tex`, lines 68–70), Theorem 1
  (Claims (i)–(vi), `clifford.tex`, lines 76–224), and Remark 4 (`N = G`, `clifford.tex`,
  lines 289–291) in `clifford.tex` (`arXiv:2105.07247v2`).
-/

public section

namespace Papers.arxiv_2105_07247

open scoped Pointwise Matrix

/-! ### Claim (i): Evaluation of the coset indicator `π_q` and `π_q ⊗ ρ` -/

section ClaimOne

private theorem mem_smul_subgroup_iff' {G : Type*} [Group G] (N : Subgroup G) (q g : G) :
    g ∈ q • (N : Set G) ↔ (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk q := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact QuotientGroup.eq.mpr (by simpa using N.inv_mem hn)
  · intro h
    exact ⟨q⁻¹ * g, QuotientGroup.eq.mp h.symm, by simp⟩

private theorem star_unit_eq_inv_of_isOfFinOrder {M : Type*} [Group M] [Finite M]
    (χ : M →* ℂˣ) (x : M) :
    star ((χ x : ℂˣ) : ℂ) = (((χ x)⁻¹ : ℂˣ) : ℂ) := by
  let _ : Fintype M := Fintype.ofFinite M
  have hpow : ((χ x : ℂˣ) : ℂ) ^ Fintype.card M = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm_pow : ‖((χ x : ℂˣ) : ℂ)‖ ^ Fintype.card M = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖((χ x : ℂˣ) : ℂ)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnorm_pow
  have hnormSq : Complex.normSq ((χ x : ℂˣ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hmul : ((χ x : ℂˣ) : ℂ) * star ((χ x : ℂˣ) : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hnormSq, Complex.ofReal_one]
  have hinv : ((χ x : ℂˣ) : ℂ) * (((χ x)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact mul_left_cancel₀ (Units.ne_zero (χ x)) (hmul.trans hinv.symm)

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

/-- The coset indicator class function `π_q` takes value `1` on `qN` and `0` outside `qN`. -/
@[simp]
theorem cosetIndicatorChar_apply_ite [IsMulCommutative (G ⧸ N)] (q g : G)
    [Decidable (g ∈ q • (N : Set G))] :
    (cosetIndicatorChar N q).1 g = if g ∈ q • (N : Set G) then (1 : ℂ) else 0 := by
  classical
  open scoped IsMulCommutative in
  have : NeZero (Monoid.exponent (G ⧸ N)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  open scoped IsMulCommutative in
  have : NeZero ((Monoid.exponent (G ⧸ N) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  rw [cosetIndicatorChar_apply]
  have hsum :
      (∑ χ : QuotientDual N,
          star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) * ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ)) =
        if (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk q then (Nat.card (G ⧸ N) : ℂ)
        else 0 := by
    have hrewrite :
        (∑ χ : QuotientDual N,
            star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) * ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ)) =
          ∑ χ : QuotientDual N,
            (((χ (QuotientGroup.mk q))⁻¹ : ℂˣ) : ℂ) * ((χ (QuotientGroup.mk g) : ℂˣ) : ℂ) :=
      Finset.sum_congr rfl fun χ _ ↦ by
        rw [star_unit_eq_inv_of_isOfFinOrder χ (QuotientGroup.mk q)]
    rw [hrewrite]
    open scoped IsMulCommutative in
    exact CommGroup.sum_inv_mul_monoidHom_apply_eq_ite
      (QuotientGroup.mk q : G ⧸ N) (QuotientGroup.mk g)
  rw [hsum]
  by_cases hg : g ∈ q • (N : Set G)
  · have hmk : (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk q :=
      (mem_smul_subgroup_iff' N q g).mp hg
    rw [ite_eq_left hmk, ite_eq_left hg, card_quotientDual,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  · have hmk : (QuotientGroup.mk g : G ⧸ N) ≠ QuotientGroup.mk q := fun h ↦
      hg ((mem_smul_subgroup_iff' N q g).mpr h)
    rw [ite_eq_right hmk, ite_eq_right hg, mul_zero]

/-- On elements `g ∈ qN`, the coset indicator `π_q` evaluates to `1`. -/
theorem cosetIndicatorChar_apply_of_mem [IsMulCommutative (G ⧸ N)] {q g : G}
    (hg : g ∈ q • (N : Set G)) :
    (cosetIndicatorChar N q).1 g = 1 := by
  classical
  rw [cosetIndicatorChar_apply_ite, ite_eq_left hg]

/-- On elements `g ∉ qN`, the coset indicator `π_q` evaluates to `0`. -/
theorem cosetIndicatorChar_apply_of_notMem [IsMulCommutative (G ⧸ N)] {q g : G}
    (hg : g ∉ q • (N : Set G)) :
    (cosetIndicatorChar N q).1 g = 0 := by
  classical
  rw [cosetIndicatorChar_apply_ite, ite_eq_right hg]

/-- The twisted character `π_q ⊗ ρ` agrees with `ρ` on `qN` and vanishes outside `qN`. -/
theorem classFunctionMul_cosetIndicatorChar_apply_ite [IsMulCommutative (G ⧸ N)] (q : G)
    (ρ : TauCeti.irreducibleCharacters ℂ G) (g : G) [Decidable (g ∈ q • (N : Set G))] :
    (classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ)).1 g =
      if g ∈ q • (N : Set G) then ρ.1 g else 0 := by
  rw [classFunctionMul_apply, irrepClassFunction_apply]
  by_cases hg : g ∈ q • (N : Set G)
  · rw [cosetIndicatorChar_apply_of_mem N hg, ite_eq_left hg, one_mul]
  · rw [cosetIndicatorChar_apply_of_notMem N hg, ite_eq_right hg, zero_mul]

end ClaimOne

/-! ### Claim (ii) and Claim (iii): Orbit decomposition of `π_q ⊗ ρ` and non-vanishing criterion -/

section ClaimTwoThree

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

private theorem cosetIndicatorChar_mul_irrep_sum_cosets (q : G)
    (ρ : TauCeti.irreducibleCharacters ℂ G)
    [Fintype (QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ)]
    [Fintype (MulAction.stabilizer (QuotientDual N) ρ)] :
    classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ) =
      (Nat.card (QuotientDual N) : ℂ)⁻¹ •
        ∑ t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ,
          (star ((t.out (QuotientGroup.mk q) : ℂˣ) : ℂ) *
            ∑ s : MulAction.stabilizer (QuotientDual N) ρ,
              star (((s : QuotientDual N) (QuotientGroup.mk q) : ℂˣ) : ℂ)) •
            irrepClassFunction (t.out • ρ) := by
  classical
  let S := MulAction.stabilizer (QuotientDual N) ρ
  have hexp :
      classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ) =
        (Nat.card (QuotientDual N) : ℂ)⁻¹ •
          ∑ χ : QuotientDual N,
            star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) • irrepClassFunction (χ • ρ) := by
    rw [cosetIndicatorChar_def, smul_classFunctionMul, sum_classFunctionMul]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [smul_classFunctionMul, irrepClassFunction_smul]
  rw [hexp]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ
    (QuotientGroup.mk : QuotientDual N → QuotientDual N ⧸ S)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfiber :
      (∑ χ ∈ Finset.univ.filter (fun χ : QuotientDual N ↦
            (QuotientGroup.mk χ : QuotientDual N ⧸ S) = t),
          star ((χ (QuotientGroup.mk q) : ℂˣ) : ℂ) • irrepClassFunction (χ • ρ)) =
        ∑ s : S,
          (star ((t.out (QuotientGroup.mk q) : ℂˣ) : ℂ) *
            star (((s : QuotientDual N) (QuotientGroup.mk q) : ℂˣ) : ℂ)) •
            irrepClassFunction (t.out • ρ) := by
    refine (Finset.sum_bij (fun (s : S) _ ↦ t.out * (s : QuotientDual N))
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr s.2, mul_one,
          QuotientGroup.out_eq']⟩)
      (fun s₁ _ s₂ _ h ↦ Subtype.ext (mul_left_cancel h))
      (fun χ hχ ↦ by
        have hmk : (QuotientGroup.mk χ : QuotientDual N ⧸ S) = QuotientGroup.mk t.out :=
          (Finset.mem_filter.mp hχ).2.trans (QuotientGroup.out_eq' t).symm
        have hmem : t.out⁻¹ * χ ∈ S := QuotientGroup.eq.mp hmk.symm
        exact ⟨⟨t.out⁻¹ * χ, hmem⟩, Finset.mem_univ _, by simp⟩)
      fun s _ ↦ by
        have hsmul : (t.out * (s : QuotientDual N)) • ρ = t.out • ρ := by
          rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]
        rw [hsmul, MonoidHom.mul_apply, Units.val_mul, star_mul', mul_comm]).symm
  rw [hfiber, ← Finset.sum_smul, Finset.mul_sum]

private theorem sum_stabilizer_star_eq_zero_of_notMem (q : G)
    (ρ : TauCeti.irreducibleCharacters ℂ G)
    (hq : QuotientGroup.mk q ∉ commonKer N ρ)
    [Fintype (MulAction.stabilizer (QuotientDual N) ρ)] :
    (∑ s : MulAction.stabilizer (QuotientDual N) ρ,
        star (((s : QuotientDual N) (QuotientGroup.mk q) : ℂˣ) : ℂ)) = 0 := by
  let S := MulAction.stabilizer (QuotientDual N) ρ
  have hne : ∃ s₀ : S, (s₀ : QuotientDual N) (QuotientGroup.mk q) ≠ 1 := by
    rw [mem_commonKer_mk_iff] at hq
    push Not at hq
    obtain ⟨χ, hχ, hne⟩ := hq
    exact ⟨⟨χ, hχ⟩, hne⟩
  obtain ⟨s₀, hs₀⟩ := hne
  let φ : S →* ℂˣ :=
    { toFun := fun s ↦ ((s : QuotientDual N) (QuotientGroup.mk q))⁻¹
      map_one' := by simp
      map_mul' := fun s₁ s₂ ↦ by simp [mul_comm] }
  have hφ_ne : ((Units.coeHom ℂ).comp φ) ≠ 1 := by
    intro h1
    have hval := DFunLike.congr_fun h1 s₀
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply, φ] at hval
    exact hs₀ (inv_eq_one.mp (Units.ext hval))
  have hsum := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp φ) hφ_ne
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MonoidHom.comp_apply, Units.coeHom_apply]
  exact star_unit_eq_inv_of_isOfFinOrder (s : QuotientDual N) (QuotientGroup.mk q)

/-- Vanishing of `π_q ⊗ ρ`: if `q` lies outside the common stabilizer kernel of `ρ`, then
`π_q ⊗ ρ = 0`. -/
theorem cosetIndicatorChar_mul_irrep_eq_zero_of_notMem {q : G}
    {ρ : TauCeti.irreducibleCharacters ℂ G} (hq : QuotientGroup.mk q ∉ commonKer N ρ) :
    classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ) = 0 := by
  classical
  let _ : Fintype (MulAction.stabilizer (QuotientDual N) ρ) := Fintype.ofFinite _
  let _ : Fintype (QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ) :=
    Fintype.ofFinite _
  rw [cosetIndicatorChar_mul_irrep_sum_cosets, sum_stabilizer_star_eq_zero_of_notMem N q ρ hq]
  simp

/-- Orbit expansion of `π_q ⊗ ρ`: if `q` lies in the common stabilizer kernel of `ρ`, then
`π_q ⊗ ρ` equals `#[ρ]⁻¹` times the sum of `star (s.out q) • (s.out • ρ)` over cosets `s` of
the stabilizer of `ρ`. -/
theorem cosetIndicatorChar_mul_irrep_eq_sum_quotient {q : G}
    {ρ : TauCeti.irreducibleCharacters ℂ G} (hq : QuotientGroup.mk q ∈ commonKer N ρ)
    [Fintype (QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ)] :
    classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ) =
      (orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ)⁻¹ •
        ∑ t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ,
          star ((t.out (QuotientGroup.mk q) : ℂˣ) : ℂ) • irrepClassFunction (t.out • ρ) := by
  classical
  let _ : Fintype (MulAction.stabilizer (QuotientDual N) ρ) := Fintype.ofFinite _
  rw [cosetIndicatorChar_mul_irrep_sum_cosets]
  have hstab :
      (∑ s : MulAction.stabilizer (QuotientDual N) ρ,
          star (((s : QuotientDual N) (QuotientGroup.mk q) : ℂˣ) : ℂ)) =
        Nat.card (MulAction.stabilizer (QuotientDual N) ρ) := by
    have h1 :
        ∀ s : MulAction.stabilizer (QuotientDual N) ρ,
          star (((s : QuotientDual N) (QuotientGroup.mk q) : ℂˣ) : ℂ) = 1 := fun s ↦ by
      rw [(mem_commonKer_mk_iff N ρ q).mp hq s.1 s.2]
      simp
    simp [h1, Nat.card_eq_fintype_card]
  have hcard_dual :
      (Nat.card (QuotientDual N) : ℂ) =
        (orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ) *
          (Nat.card (MulAction.stabilizer (QuotientDual N) ρ) : ℂ) := by
    exact_mod_cast (orbitCard_mul_card_stabilizer (N := N) ρ).symm
  have hstab_ne : (Nat.card (MulAction.stabilizer (QuotientDual N) ρ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hstab]
  have hsum :
      (∑ t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ,
          (star ((t.out (QuotientGroup.mk q) : ℂˣ) : ℂ) *
            (Nat.card (MulAction.stabilizer (QuotientDual N) ρ) : ℂ)) •
            irrepClassFunction (t.out • ρ)) =
        (Nat.card (MulAction.stabilizer (QuotientDual N) ρ) : ℂ) •
          ∑ t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ,
            star ((t.out (QuotientGroup.mk q) : ℂˣ) : ℂ) • irrepClassFunction (t.out • ρ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hsum, smul_smul, hcard_dual, mul_inv, mul_assoc, inv_mul_cancel₀ hstab_ne, mul_one]

omit [Finite G] in
private theorem out_smul_injective (ρ : TauCeti.irreducibleCharacters ℂ G) :
    Function.Injective
      (fun t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ ↦ t.out • ρ) := by
  intro t₁ t₂ h
  dsimp only at h
  have hmem : t₁.out⁻¹ * t₂.out ∈ MulAction.stabilizer (QuotientDual N) ρ := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  have hmk :
      (QuotientGroup.mk t₁.out : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ) =
        QuotientGroup.mk t₂.out :=
    QuotientGroup.eq.mpr hmem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmk

private theorem unit_mul_star_eq_one_of_isOfFinOrder {M : Type*} [Group M] [Finite M]
    (χ : M →* ℂˣ) (x : M) :
    ((χ x : ℂˣ) : ℂ) * star ((χ x : ℂˣ) : ℂ) = 1 := by
  rw [star_unit_eq_inv_of_isOfFinOrder χ x, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem star_mul_self_of_unit_isOfFinOrder {M : Type*} [Group M] [Finite M]
    (χ : M →* ℂˣ) (x : M) :
    star ((χ x : ℂˣ) : ℂ) * star (star ((χ x : ℂˣ) : ℂ)) = 1 := by
  rw [star_star, mul_comm]
  exact unit_mul_star_eq_one_of_isOfFinOrder χ x

end ClaimTwoThree

section ClaimTwoThreeHermitian

variable {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]

/-- Norm-squared formula: if `q` lies in the common stabilizer kernel of `ρ`, then
`⟨π_q ⊗ ρ, π_q ⊗ ρ⟩ = 1 / #[ρ]`. -/
theorem hermitianPairing_cosetIndicatorChar_mul_irrep_self_of_mem {q : G}
    {ρ : TauCeti.irreducibleCharacters ℂ G} (hq : QuotientGroup.mk q ∈ commonKer N ρ) :
    hermitianPairing
        (classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ))
        (classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ)) =
      (orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ)⁻¹ := by
  classical
  let _ : Fintype (QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ) :=
    Fintype.ofFinite _
  rw [cosetIndicatorChar_mul_irrep_eq_sum_quotient N hq, hermitianPairing_smul_left,
    hermitianPairing_smul_right]
  have hstar_real :
      star ((orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ)⁻¹) =
        (orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ)⁻¹ := by
    simp
  rw [hstar_real, hermitianPairing_sum_left]
  have hterm :
      ∀ t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ,
        hermitianPairing
            (star ((t.out (QuotientGroup.mk q) : ℂˣ) : ℂ) • irrepClassFunction (t.out • ρ))
            (∑ t' : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ,
              star ((t'.out (QuotientGroup.mk q) : ℂˣ) : ℂ) •
                irrepClassFunction (t'.out • ρ)) = 1 := by
    intro t
    rw [hermitianPairing_smul_left, hermitianPairing_sum_right, Finset.sum_eq_single t]
    · rw [hermitianPairing_smul_right, hermitianPairing_irrepClassFunction_self, mul_one]
      exact star_mul_self_of_unit_isOfFinOrder t.out (QuotientGroup.mk q)
    · intro t' _ ht'
      have hne : t'.out • ρ ≠ t.out • ρ := fun h ↦ ht' (out_smul_injective N ρ h)
      rw [hermitianPairing_smul_right, hermitianPairing_irrepClassFunction_of_ne hne.symm,
        mul_zero]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hsum_card :
      (∑ _t : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ, (1 : ℂ)) =
        (orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    congr 1
    rw [← Nat.card_eq_fintype_card, orbitCard_mk]
    exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (QuotientDual N) ρ)).symm
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, hsum_card]
  have horb_ne : (orbitCard (Quotient.mk'' ρ : IrrepOrbit G N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (orbitCard_pos (Quotient.mk'' ρ : IrrepOrbit G N)).ne'
  rw [← mul_assoc, mul_comm ((orbitCard _ : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ horb_ne, mul_one]

/-- Orthogonality of `π_{q₁} ⊗ ρ₁` and `π_{q₂} ⊗ ρ₂` when `ρ₁` and `ρ₂` lie in distinct
`QuotientDual N`-orbits. -/
theorem hermitianPairing_cosetIndicatorChar_mul_irrep_eq_zero_of_ne_orbit (q₁ q₂ : G)
    {ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G}
    (hne : (Quotient.mk'' ρ₁ : IrrepOrbit G N) ≠ Quotient.mk'' ρ₂) :
    hermitianPairing
        (classFunctionMul (cosetIndicatorChar N q₁) (irrepClassFunction ρ₁))
        (classFunctionMul (cosetIndicatorChar N q₂) (irrepClassFunction ρ₂)) = 0 := by
  classical
  let _ : Fintype (QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ₁) :=
    Fintype.ofFinite _
  let _ : Fintype (QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ₂) :=
    Fintype.ofFinite _
  by_cases h₁ : QuotientGroup.mk q₁ ∈ commonKer N ρ₁
  · by_cases h₂ : QuotientGroup.mk q₂ ∈ commonKer N ρ₂
    · rw [cosetIndicatorChar_mul_irrep_eq_sum_quotient N h₁,
        cosetIndicatorChar_mul_irrep_eq_sum_quotient N h₂,
        hermitianPairing_smul_left, hermitianPairing_smul_right,
        hermitianPairing_sum_left]
      have hzero :
          ∀ t₁ : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ₁,
            hermitianPairing
                (star ((t₁.out (QuotientGroup.mk q₁) : ℂˣ) : ℂ) •
                  irrepClassFunction (t₁.out • ρ₁))
                (∑ t₂ : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ₂,
                  star ((t₂.out (QuotientGroup.mk q₂) : ℂˣ) : ℂ) •
                    irrepClassFunction (t₂.out • ρ₂)) = 0 := by
        intro t₁
        rw [hermitianPairing_smul_left, hermitianPairing_sum_right]
        have hinner :
            ∀ t₂ : QuotientDual N ⧸ MulAction.stabilizer (QuotientDual N) ρ₂,
              hermitianPairing (irrepClassFunction (t₁.out • ρ₁))
                (star ((t₂.out (QuotientGroup.mk q₂) : ℂˣ) : ℂ) •
                  irrepClassFunction (t₂.out • ρ₂)) = 0 := by
          intro t₂
          have hchar_ne : t₁.out • ρ₁ ≠ t₂.out • ρ₂ := by
            intro heq
            apply hne
            have hmk := congrArg (fun ρ : TauCeti.irreducibleCharacters ℂ G ↦
              (Quotient.mk'' ρ : IrrepOrbit G N)) heq
            have ho₁ : (Quotient.mk'' (t₁.out • ρ₁) : IrrepOrbit G N) = Quotient.mk'' ρ₁ :=
              Quotient.sound' ⟨t₁.out, rfl⟩
            have ho₂ : (Quotient.mk'' (t₂.out • ρ₂) : IrrepOrbit G N) = Quotient.mk'' ρ₂ :=
              Quotient.sound' ⟨t₂.out, rfl⟩
            exact ho₁.symm.trans (hmk.trans ho₂)
          rw [hermitianPairing_smul_right, hermitianPairing_irrepClassFunction_of_ne hchar_ne,
            mul_zero]
        rw [Finset.sum_congr rfl fun t₂ _ ↦ hinner t₂, Finset.sum_const_zero, mul_zero]
      rw [Finset.sum_congr rfl fun t₁ _ ↦ hzero t₁, Finset.sum_const_zero, mul_zero, mul_zero]
    · rw [cosetIndicatorChar_mul_irrep_eq_zero_of_notMem N h₂, hermitianPairing_zero_right]
  · rw [cosetIndicatorChar_mul_irrep_eq_zero_of_notMem N h₁, hermitianPairing_zero_left]

/-- Orthogonality of `π_{q₁} ⊗ ρ₁` and `π_{q₂} ⊗ ρ₂` when `q₁` and `q₂` represent distinct cosets
of `N`. -/
theorem hermitianPairing_cosetIndicatorChar_mul_irrep_eq_zero_of_mk_ne [IsMulCommutative (G ⧸ N)]
    {q₁ q₂ : G} (hne : (QuotientGroup.mk q₁ : G ⧸ N) ≠ QuotientGroup.mk q₂)
    (ρ₁ ρ₂ : TauCeti.irreducibleCharacters ℂ G) :
    hermitianPairing
        (classFunctionMul (cosetIndicatorChar N q₁) (irrepClassFunction ρ₁))
        (classFunctionMul (cosetIndicatorChar N q₂) (irrepClassFunction ρ₂)) = 0 := by
  classical
  rw [hermitianPairing_def]
  have hsum :
      (∑ g : G,
          (classFunctionMul (cosetIndicatorChar N q₁) (irrepClassFunction ρ₁)).1 g *
            star ((classFunctionMul (cosetIndicatorChar N q₂) (irrepClassFunction ρ₂)).1 g)) =
        0 := by
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    by_cases h1 : g ∈ q₁ • (N : Set G)
    · have h2 : g ∉ q₂ • (N : Set G) := fun h2 ↦ hne <| by
        rw [← (mem_smul_subgroup_iff' N q₁ g).mp h1, (mem_smul_subgroup_iff' N q₂ g).mp h2]
      rw [classFunctionMul_cosetIndicatorChar_apply_ite,
        classFunctionMul_cosetIndicatorChar_apply_ite, ite_eq_left h1, ite_eq_right h2,
        star_zero, mul_zero]
    · rw [classFunctionMul_cosetIndicatorChar_apply_ite, ite_eq_right h1, zero_mul]
  rw [hsum, mul_zero]

end ClaimTwoThreeHermitian

section ClaimThree

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

/-- Characterization of nonvanishing orbits on `qN`: `[ρ] ∈ R_q` if and only if
`q ∈ ⋂_{χ ∈ Stab(ρ)} ker χ`. -/
theorem mk_mem_cosetNonzeroOrbits_iff_mem_commonKer [IsMulCommutative (G ⧸ N)] (q : G)
    (ρ : TauCeti.irreducibleCharacters ℂ G) :
    (Quotient.mk'' ρ : IrrepOrbit G N) ∈ cosetNonzeroOrbits N q ↔
      QuotientGroup.mk q ∈ commonKer N ρ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  constructor
  · intro hmem
    rw [mk_mem_cosetNonzeroOrbits_iff] at hmem
    obtain ⟨g, hg, hne⟩ := hmem
    rw [mem_commonKer_mk_iff]
    intro χ hχ
    have hsmul := (mem_stabilizer_quotientDual_iff N χ ρ).mp hχ g
    have hmul : (χ (QuotientGroup.mk g) : ℂ) = 1 :=
      mul_right_cancel₀ hne (by simpa using hsmul)
    have hmk : (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk q :=
      (mem_smul_subgroup_iff' N q g).mp hg
    rw [← hmk]
    exact Units.ext hmul
  · intro hker
    have hpair := hermitianPairing_cosetIndicatorChar_mul_irrep_self_of_mem N hker
    have hne0 : classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ) ≠ 0 := by
      intro h0
      rw [h0, hermitianPairing_zero_left] at hpair
      exact inv_ne_zero (Nat.cast_ne_zero.mpr
        (orbitCard_pos (Quotient.mk'' ρ : IrrepOrbit G N)).ne') hpair.symm
    have hex : ∃ g : G,
        (classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction ρ)).1 g ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne0 (Subtype.ext (funext hcon))
    obtain ⟨g, hg⟩ := hex
    rw [classFunctionMul_cosetIndicatorChar_apply_ite] at hg
    by_cases hmem : g ∈ q • (N : Set G)
    · rw [ite_eq_left hmem] at hg
      exact (mk_mem_cosetNonzeroOrbits_iff N q ρ).mpr ⟨g, hmem, hg⟩
    · rw [ite_eq_right hmem] at hg
      exact absurd rfl hg

/-- Orbit-level characterization of `R_q` relative to an arbitrary representative `ρ` of `o`. -/
theorem mem_cosetNonzeroOrbits_iff_mem_commonKer [IsMulCommutative (G ⧸ N)] (q : G)
    {o : IrrepOrbit G N} {ρ : TauCeti.irreducibleCharacters ℂ G} (hρ : Quotient.mk'' ρ = o) :
    o ∈ cosetNonzeroOrbits N q ↔ QuotientGroup.mk q ∈ commonKer N ρ := by
  rw [← hρ]
  exact mk_mem_cosetNonzeroOrbits_iff_mem_commonKer N q ρ

end ClaimThree

/-! ### Claim (iv): Orthonormal basis of class functions -/

section ClaimFour

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Index type for the orthonormal basis of `TauCeti.ClassFunction ℂ G` associated to a section `u`
of `QuotientDual N`-orbits on `TauCeti.irreducibleCharacters ℂ G`. -/
abbrev OrthonormalCosetIndex (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G) :=
  Σ o : IrrepOrbit G N, commonKer N (u o)

/-- The orthonormal basis class function `√#[ρ] (π_q ⊗ ρ)` indexed by `(o, qN)` with
`qN ∈ commonKer N (u o)`. -/
noncomputable def cosetBasisFun [Finite G]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (p : OrthonormalCosetIndex N u) : TauCeti.ClassFunction ℂ G :=
  ((Real.sqrt (orbitCard p.1 : ℝ)) : ℂ) •
    classFunctionMul (cosetIndicatorChar N (Quotient.out (p.2.1 : G ⧸ N)))
      (irrepClassFunction (u p.1))

theorem cosetBasisFun_def [Finite G]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (p : OrthonormalCosetIndex N u) :
    cosetBasisFun N u p =
      ((Real.sqrt (orbitCard p.1 : ℝ)) : ℂ) •
        classFunctionMul (cosetIndicatorChar N (Quotient.out (p.2.1 : G ⧸ N)))
          (irrepClassFunction (u p.1)) :=
  (rfl)

/-- The family `cosetBasisFun N u` is Hermitian orthonormal. -/
theorem isHermitianOrthonormal_cosetBasisFun [Fintype G] [IsMulCommutative (G ⧸ N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) :
    IsHermitianOrthonormal (cosetBasisFun N u) := by
  classical
  rw [isHermitianOrthonormal_def]
  constructor
  · rintro ⟨o, ⟨qbar, hqbar⟩⟩
    rw [cosetBasisFun_def, hermitianPairing_smul_left, hermitianPairing_smul_right]
    have hmem : QuotientGroup.mk qbar.out ∈ commonKer N (u o) := by
      rwa [QuotientGroup.out_eq']
    rw [hermitianPairing_cosetIndicatorChar_mul_irrep_self_of_mem N hmem, hu o]
    have hstar :
        star ((Real.sqrt (orbitCard o : ℝ) : ℂ)) = (Real.sqrt (orbitCard o : ℝ) : ℂ) := by
      simp
    have hsq : (Real.sqrt (orbitCard o : ℝ) : ℂ) * (Real.sqrt (orbitCard o : ℝ) : ℂ) =
        (orbitCard o : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hne : (orbitCard o : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orbitCard_pos o).ne'
    rw [hstar, ← mul_assoc, hsq, mul_inv_cancel₀ hne]
  · rintro ⟨o₁, ⟨q₁, hq₁⟩⟩ ⟨o₂, ⟨q₂, hq₂⟩⟩ hne
    rw [cosetBasisFun_def, cosetBasisFun_def, hermitianPairing_smul_left,
      hermitianPairing_smul_right]
    by_cases ho : o₁ = o₂
    · subst ho
      have hqne : (QuotientGroup.mk q₁.out : G ⧸ N) ≠ QuotientGroup.mk q₂.out := by
        rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
        intro heq
        apply hne
        congr 1
        exact Subtype.ext heq
      rw [hermitianPairing_cosetIndicatorChar_mul_irrep_eq_zero_of_mk_ne N hqne, mul_zero,
        mul_zero]
    · have hu_ne : (Quotient.mk'' (u o₁) : IrrepOrbit G N) ≠ Quotient.mk'' (u o₂) := by
        rw [hu o₁, hu o₂]
        exact ho
      rw [hermitianPairing_cosetIndicatorChar_mul_irrep_eq_zero_of_ne_orbit N _ _ hu_ne,
        mul_zero, mul_zero]

/-- The orthonormal coset index has cardinality equal to `Nat.card (ConjClasses G)`. -/
theorem card_orthonormalCosetIndex [Finite G] [IsMulCommutative (G ⧸ N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o) :
    Nat.card (OrthonormalCosetIndex N u) = Nat.card (ConjClasses G) := by
  classical
  let _ : Fintype (IrrepOrbit G N) := Fintype.ofFinite _
  let _ (o : IrrepOrbit G N) : Fintype (commonKer N (u o)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm (o : IrrepOrbit G N) : Fintype.card (commonKer N (u o)) = orbitCard o := by
    rw [← Nat.card_eq_fintype_card, card_commonKer, hu o]
  rw [Finset.sum_congr rfl fun o _ ↦ hterm o, sum_orbitCard_eq_card_conjClasses]

/-- The family `{√#[ρ] (π_q ⊗ ρ)}` forms a `ℂ`-basis of `TauCeti.ClassFunction ℂ G`. -/
noncomputable def cosetBasis [Fintype G] [IsMulCommutative (G ⧸ N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o)
    [Fintype (OrthonormalCosetIndex N u)] :
    Module.Basis (OrthonormalCosetIndex N u) ℂ (TauCeti.ClassFunction ℂ G) :=
  basisOfIsHermitianOrthonormal (cosetBasisFun N u)
    (isHermitianOrthonormal_cosetBasisFun N u hu)
    (by rw [← Nat.card_eq_fintype_card, card_orthonormalCosetIndex N u hu])

@[simp]
theorem coe_cosetBasis [Fintype G] [IsMulCommutative (G ⧸ N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o)
    [Fintype (OrthonormalCosetIndex N u)] :
    ⇑(cosetBasis N u hu) = cosetBasisFun N u :=
  coe_basisOfIsHermitianOrthonormal _ _ _

theorem cosetBasis_apply [Fintype G] [IsMulCommutative (G ⧸ N)]
    (u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G)
    (hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o)
    [Fintype (OrthonormalCosetIndex N u)]
    (p : OrthonormalCosetIndex N u) :
    cosetBasis N u hu p = cosetBasisFun N u p :=
  congrFun (coe_cosetBasis N u hu) p

end ClaimFour

/-! ### Claim (v) and Claim (vi): Main theorem (`#J_q = #R_q` and unitarity of `M_q`) -/

section ClaimFiveSix

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

/-- The `ℂ`-submodule of class functions on `G` vanishing outside the coset `qN`. -/
private def cosetSupportedClassFun (q : G) : Submodule ℂ (TauCeti.ClassFunction ℂ G) where
  carrier := {f | ∀ g ∉ q • (N : Set G), f.1 g = 0}
  zero_mem' _ _ := rfl
  add_mem' hf₁ hf₂ g hg := by simp [hf₁ g hg, hf₂ g hg]
  smul_mem' c f hf g hg := by simp [hf g hg]

private noncomputable def cosetSupportedEquivFun [IsMulCommutative (G ⧸ N)] (q : G) :
    cosetSupportedClassFun N q ≃ₗ[ℂ] (cosetConjClasses N q → ℂ) where
  toFun f C := TauCeti.ClassFunction.toConjClasses f.1 C.1
  invFun φ :=
    ⟨TauCeti.ClassFunction.ofConjClasses (fun C ↦
        let _ := Classical.propDecidable
        if hC : C ∈ cosetConjClasses N q then φ ⟨C, hC⟩ else 0), by
      classical
      intro g hg
      simp only [TauCeti.ClassFunction.ofConjClasses_apply]
      have hnot : ConjClasses.mk g ∉ cosetConjClasses N q := by
        rw [mk_mem_cosetConjClasses_iff]
        intro hmk
        exact hg ((mem_smul_subgroup_iff' N q g).mpr hmk)
      rw [dite_eq_right hnot]⟩
  map_add' f₁ f₂ := funext fun C ↦ by
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.1
    simp [← hg]
  map_smul' c f := funext fun C ↦ by
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.1
    simp [← hg]
  left_inv f := by
    classical
    ext g
    simp only [TauCeti.ClassFunction.ofConjClasses_apply]
    by_cases hg : g ∈ q • (N : Set G)
    · have hmem : ConjClasses.mk g ∈ cosetConjClasses N q :=
        (mk_mem_cosetConjClasses_iff N q g).mpr ((mem_smul_subgroup_iff' N q g).mp hg)
      rw [dite_eq_left hmem, TauCeti.ClassFunction.toConjClasses_mk]
    · have hnot : ConjClasses.mk g ∉ cosetConjClasses N q := by
        rw [mk_mem_cosetConjClasses_iff]
        intro hmk
        exact hg ((mem_smul_subgroup_iff' N q g).mpr hmk)
      rw [dite_eq_right hnot, f.2 g hg]
  right_inv φ := funext fun C ↦ by
    classical
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.1
    have hC : C = ⟨ConjClasses.mk g, hg ▸ C.2⟩ := Subtype.ext hg.symm
    rw [hC]
    simp only [TauCeti.ClassFunction.toConjClasses_mk, TauCeti.ClassFunction.ofConjClasses_apply]
    rw [dite_eq_left (hg ▸ C.2)]

/-- Equality of coset conjugacy classes and nonvanishing character orbits (`#J_q = #R_q`),
i.e., the number of conjugacy classes of `G` inside `qN` equals the number of
`QuotientDual N`-orbits on irreducible characters not identically zero on `qN`. -/
theorem card_cosetConjClasses_eq_card_cosetNonzeroOrbits [IsMulCommutative (G ⧸ N)] (q : G) :
    Nat.card (cosetConjClasses N q) = Nat.card (cosetNonzeroOrbits N q) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (cosetConjClasses N q) := Fintype.ofFinite _
  let _ : Fintype (cosetNonzeroOrbits N q) := Fintype.ofFinite _
  let _ : Fintype (IrrepOrbit G N) := Fintype.ofFinite _
  let u : IrrepOrbit G N → TauCeti.irreducibleCharacters ℂ G := Quotient.out
  have hu : ∀ o, (Quotient.mk'' (u o) : IrrepOrbit G N) = o := Quotient.out_eq'
  let _ : Fintype (OrthonormalCosetIndex N u) := Fintype.ofFinite _
  let B := cosetBasis N u hu
  let I_q := {o : IrrepOrbit G N // QuotientGroup.mk q ∈ commonKer N (u o)}
  let _ : Fintype I_q := Fintype.ofFinite _
  let embed : I_q → OrthonormalCosetIndex N u := fun o ↦ ⟨o.1, QuotientGroup.mk q, o.2⟩
  have hembed_inj : Function.Injective embed := fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)
  let bq : I_q → cosetSupportedClassFun N q := fun o ↦
    ⟨cosetBasisFun N u (embed o), by
      intro g hg
      rw [cosetBasisFun_def, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        cosetIndicatorChar_eq_of_mk_eq (QuotientGroup.out_eq' (QuotientGroup.mk q)),
        classFunctionMul_cosetIndicatorChar_apply_ite, ite_eq_right hg, mul_zero]⟩
  have hbq_li : LinearIndependent ℂ bq := by
    have hcomp : ((cosetSupportedClassFun N q).subtype ∘ bq) = (B ∘ embed) := by
      funext o
      change cosetBasisFun N u (embed o) = B (embed o)
      exact (cosetBasis_apply N u hu (embed o)).symm
    have hli : LinearIndependent ℂ (B ∘ embed) := B.linearIndependent.comp embed hembed_inj
    rw [← hcomp] at hli
    exact LinearIndependent.of_comp (cosetSupportedClassFun N q).subtype hli
  have hbq_span : ⊤ ≤ Submodule.span ℂ (Set.range bq) := by
    intro f _
    have hexp : f.1 = ∑ p : OrthonormalCosetIndex N u, B.repr f.1 p • B p := (B.sum_repr f.1).symm
    have hkill :
        ∀ p : OrthonormalCosetIndex N u,
          p.2.1 ≠ QuotientGroup.mk q → B.repr f.1 p = 0 := by
      intro p hp
      change (cosetBasis N u hu).repr f.1 p = 0
      rw [cosetBasis, repr_basisOfIsHermitianOrthonormal, cosetBasisFun_def,
        hermitianPairing_smul_right, hermitianPairing_def]
      have hsum0 :
          (∑ g : G,
              f.1.1 g *
                star ((classFunctionMul
                  (cosetIndicatorChar N (Quotient.out (p.2.1 : G ⧸ N)))
                  (irrepClassFunction (u p.1))).1 g)) = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        by_cases hg : g ∈ q • (N : Set G)
        · have hnot : g ∉ (Quotient.out (p.2.1 : G ⧸ N)) • (N : Set G) := by
            intro hg'
            apply hp
            rw [← QuotientGroup.out_eq' p.2.1, ← (mem_smul_subgroup_iff' N _ g).mp hg',
              (mem_smul_subgroup_iff' N q g).mp hg]
          rw [classFunctionMul_cosetIndicatorChar_apply_ite, ite_eq_right hnot, star_zero,
            mul_zero]
        · rw [f.2 g hg, zero_mul]
      rw [hsum0, mul_zero, mul_zero]
    let gsum : cosetSupportedClassFun N q := ∑ o : I_q, B.repr f.1 (embed o) • bq o
    have heq : f = gsum := by
      apply Subtype.ext
      rw [hexp, Submodule.coe_sum]
      have hsplit :
          (∑ p : OrthonormalCosetIndex N u, B.repr f.1 p • B p) =
            ∑ p ∈ Finset.univ.filter (fun p : OrthonormalCosetIndex N u ↦
              p.2.1 = QuotientGroup.mk q), B.repr f.1 p • B p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : OrthonormalCosetIndex N u ↦ p.2.1 = QuotientGroup.mk q)]
        have hzero :
            (∑ p ∈ Finset.univ.filter (fun p : OrthonormalCosetIndex N u ↦
              ¬ p.2.1 = QuotientGroup.mk q), B.repr f.1 p • B p) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            rw [hkill p (Finset.mem_filter.mp hp).2, zero_smul]
        rw [hzero, add_zero]
      rw [hsplit]
      refine (Finset.sum_bij (fun o _ ↦ embed o)
        (fun o _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ hembed_inj h)
        (fun p hp ↦ by
          rcases p with ⟨o, ⟨qbar, hqbar⟩⟩
          have hqeq : qbar = QuotientGroup.mk q := (Finset.mem_filter.mp hp).2
          subst hqeq
          exact ⟨⟨o, hqbar⟩, Finset.mem_univ _, rfl⟩)
        fun o _ ↦ by
          change B.repr f.1 (embed o) • (bq o : TauCeti.ClassFunction ℂ G) =
            B.repr f.1 (embed o) • B (embed o)
          congr 1
          exact (cosetBasis_apply N u hu (embed o)).symm).symm
    rw [heq]
    exact Submodule.sum_mem _ fun o _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  let Bq : Module.Basis I_q ℂ (cosetSupportedClassFun N q) := Module.Basis.mk hbq_li hbq_span
  have hdim_conj :
      Module.finrank ℂ (cosetSupportedClassFun N q) = Fintype.card (cosetConjClasses N q) := by
    rw [LinearEquiv.finrank_eq (cosetSupportedEquivFun N q), Module.finrank_pi_fintype]
    simp
  have hdim_orb : Module.finrank ℂ (cosetSupportedClassFun N q) = Fintype.card I_q :=
    Module.finrank_eq_card_basis Bq
  have hequiv : I_q ≃ cosetNonzeroOrbits N q :=
    Equiv.subtypeEquivRight fun o ↦ by
      rw [mem_cosetNonzeroOrbits_iff_mem_commonKer N q (hu o)]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hdim_conj, hdim_orb,
    Fintype.card_congr hequiv]

private theorem cosetCharacterMatrix_mul_conjTranspose_summand [IsMulCommutative (G ⧸ N)]
    {q : G} {rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G}
    (o₁ o₂ : cosetNonzeroOrbits N q) (C : ConjClasses G)
    [Decidable (C ∈ cosetConjClasses N q)] :
    (if hC : C ∈ cosetConjClasses N q then
        cosetCharacterMatrix q rep o₁ ⟨C, hC⟩ *
          star (cosetCharacterMatrix q rep o₂ ⟨C, hC⟩)
      else 0) =
      (Nat.card G : ℂ)⁻¹ *
        ((Nat.card C.carrier : ℂ) *
          TauCeti.ClassFunction.toConjClasses
            ((Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) •
              classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction (rep o₁))) C *
          star (TauCeti.ClassFunction.toConjClasses
            ((Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ) •
              classFunctionMul (cosetIndicatorChar N q) (irrepClassFunction (rep o₂))) C)) := by
  classical
  by_cases hC : C ∈ cosetConjClasses N q
  · rw [dite_eq_left hC, cosetCharacterMatrix_apply, cosetCharacterMatrix_apply]
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    have hg : g ∈ q • (N : Set G) :=
      (mem_smul_subgroup_iff' N q g).mpr ((mk_mem_cosetConjClasses_iff N q g).mp hC)
    simp only [TauCeti.ClassFunction.toConjClasses_mk, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, classFunctionMul_cosetIndicatorChar_apply_ite, ite_eq_left hg, star_mul',
      irrepClassFunction_apply]
    have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have hC_nn : (0 : ℝ) ≤ Nat.card (ConjClasses.mk g).carrier := Nat.cast_nonneg _
    have hsqrt :
        Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) /
            Nat.card G) *
          Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
            Nat.card G) =
          (Nat.card G : ℝ)⁻¹ * (Nat.card (ConjClasses.mk g).carrier : ℝ) *
            Real.sqrt (orbitCard o₁.1 : ℝ) * Real.sqrt (orbitCard o₂.1 : ℝ) := by
      rw [show (Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) / Nat.card G =
          ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G) * (orbitCard o₁.1 : ℝ)
          by ring,
        show (Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) / Nat.card G =
          ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G) * (orbitCard o₂.1 : ℝ)
          by ring,
        Real.sqrt_mul (div_nonneg hC_nn hG.le),
        Real.sqrt_mul (div_nonneg hC_nn hG.le)]
      calc
        Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G) *
              Real.sqrt (orbitCard o₁.1 : ℝ) *
            (Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G) *
              Real.sqrt (orbitCard o₂.1 : ℝ)) =
            (Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G) *
              Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G)) *
              Real.sqrt (orbitCard o₁.1 : ℝ) * Real.sqrt (orbitCard o₂.1 : ℝ) := by ring
        _ = ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card G) *
              Real.sqrt (orbitCard o₁.1 : ℝ) * Real.sqrt (orbitCard o₂.1 : ℝ) := by
            rw [Real.mul_self_sqrt (div_nonneg hC_nn hG.le)]
        _ = (Nat.card G : ℝ)⁻¹ * (Nat.card (ConjClasses.mk g).carrier : ℝ) *
              Real.sqrt (orbitCard o₁.1 : ℝ) * Real.sqrt (orbitCard o₂.1 : ℝ) := by ring
    have hsqrtC :
        ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) /
            Nat.card G) : ℝ) : ℂ) *
          star ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
            Nat.card G) : ℝ) : ℂ) =
          (Nat.card G : ℂ)⁻¹ * (Nat.card (ConjClasses.mk g).carrier : ℂ) *
            (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) *
            star (Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ) := by
      have hst₁ :
          star ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
            Nat.card G) : ℝ) : ℂ) =
            ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
              Nat.card G) : ℝ) : ℂ) := by simp
      have hst₂ : star (Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ) =
          (Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ) := by simp
      calc
        ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) /
              Nat.card G) : ℝ) : ℂ) *
            star ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
              Nat.card G) : ℝ) : ℂ) =
            ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) /
                Nat.card G) *
              Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
                Nat.card G) : ℝ) : ℂ) := by rw [hst₁]; push_cast; rfl
        _ = (((Nat.card G : ℝ)⁻¹ * (Nat.card (ConjClasses.mk g).carrier : ℝ) *
              Real.sqrt (orbitCard o₁.1 : ℝ) * Real.sqrt (orbitCard o₂.1 : ℝ) : ℝ) : ℂ) := by
            rw [hsqrt]
        _ = (Nat.card G : ℂ)⁻¹ * (Nat.card (ConjClasses.mk g).carrier : ℂ) *
              (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) *
              star (Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ) := by
            rw [hst₂]; push_cast; rfl
    calc
      ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) /
            Nat.card G) : ℝ) : ℂ) * (rep o₁).1 g *
          (star ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
              Nat.card G) : ℝ) : ℂ) *
            star ((rep o₂).1 g)) =
          (((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₁.1 : ℝ) /
              Nat.card G) : ℝ) : ℂ) *
            star ((Real.sqrt ((Nat.card (ConjClasses.mk g).carrier : ℝ) * (orbitCard o₂.1 : ℝ) /
              Nat.card G) : ℝ) : ℂ)) *
            ((rep o₁).1 g * star ((rep o₂).1 g)) := by ring
      _ = ((Nat.card G : ℂ)⁻¹ * (Nat.card (ConjClasses.mk g).carrier : ℂ) *
            (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) *
            star (Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ)) *
            ((rep o₁).1 g * star ((rep o₂).1 g)) := by rw [hsqrtC]
      _ = (Nat.card G : ℂ)⁻¹ *
            ((Nat.card (ConjClasses.mk g).carrier : ℂ) *
              ((Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) * (rep o₁).1 g) *
              (star (Real.sqrt (orbitCard o₂.1 : ℝ) : ℂ) * star ((rep o₂).1 g))) := by ring
  · rw [dite_eq_right hC]
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    have hg : g ∉ q • (N : Set G) := fun hg ↦ hC <|
      (mk_mem_cosetConjClasses_iff N q g).mpr ((mem_smul_subgroup_iff' N q g).mp hg)
    simp only [TauCeti.ClassFunction.toConjClasses_mk, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, classFunctionMul_cosetIndicatorChar_apply_ite, ite_eq_right hg, mul_zero,
      star_zero]

private theorem cosetCharacterMatrix_mul_conjTranspose_entry [IsMulCommutative (G ⧸ N)] {q : G}
    {rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G}
    (hrep : ∀ o, (Quotient.mk'' (rep o) : IrrepOrbit G N) = o.1)
    [Fintype (cosetConjClasses N q)] [DecidableEq (cosetNonzeroOrbits N q)]
    (o₁ o₂ : cosetNonzeroOrbits N q) :
    (cosetCharacterMatrix q rep * (cosetCharacterMatrix q rep)ᴴ) o₁ o₂ =
      if o₁ = o₂ then 1 else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [Matrix.mul_apply]
  have hsum :
      (∑ C : cosetConjClasses N q,
          cosetCharacterMatrix q rep o₁ C * (cosetCharacterMatrix q rep)ᴴ C o₂) =
        ∑ C : ConjClasses G,
          if hC : C ∈ cosetConjClasses N q then
            cosetCharacterMatrix q rep o₁ ⟨C, hC⟩ * star (cosetCharacterMatrix q rep o₂ ⟨C, hC⟩)
          else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ cosetConjClasses N q)]
    have hfalse :
        (∑ C ∈ Finset.univ.filter (· ∉ cosetConjClasses N q),
            if hC : C ∈ cosetConjClasses N q then
              cosetCharacterMatrix q rep o₁ ⟨C, hC⟩ *
                star (cosetCharacterMatrix q rep o₂ ⟨C, hC⟩)
            else 0) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ dite_eq_right (Finset.mem_filter.mp hC).2
    rw [hfalse, add_zero]
    refine Finset.sum_bij (fun C _ ↦ C.1)
      (fun C _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun C hC ↦ ⟨⟨C, (Finset.mem_filter.mp hC).2⟩, Finset.mem_univ _, rfl⟩)
      fun C _ ↦ by rw [Matrix.conjTranspose_apply, dite_eq_left C.2]
  rw [hsum, Finset.sum_congr rfl fun C _ ↦
      cosetCharacterMatrix_mul_conjTranspose_summand N o₁ o₂ C,
    ← Finset.mul_sum, ← hermitianPairing_eq_sum_conjClasses, hermitianPairing_smul_left,
    hermitianPairing_smul_right]
  by_cases ho : o₁ = o₂
  · subst ho
    rw [ite_eq_left rfl]
    have hker : QuotientGroup.mk q ∈ commonKer N (rep o₁) :=
      (mem_cosetNonzeroOrbits_iff_mem_commonKer N q (hrep o₁)).mp o₁.2
    rw [hermitianPairing_cosetIndicatorChar_mul_irrep_self_of_mem N hker, hrep o₁]
    have hst :
        star (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) = (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) := by
      simp
    have hsq : (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) * (Real.sqrt (orbitCard o₁.1 : ℝ) : ℂ) =
        (orbitCard o₁.1 : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hne : (orbitCard o₁.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orbitCard_pos o₁.1).ne'
    rw [hst, ← mul_assoc, hsq, mul_inv_cancel₀ hne]
  · rw [ite_eq_right ho]
    have hne_orb : (Quotient.mk'' (rep o₁) : IrrepOrbit G N) ≠ Quotient.mk'' (rep o₂) := by
      rw [hrep o₁, hrep o₂]
      exact fun h ↦ ho (Subtype.ext h)
    rw [hermitianPairing_cosetIndicatorChar_mul_irrep_eq_zero_of_ne_orbit N q q hne_orb,
      mul_zero, mul_zero]

/-- Row orthonormality of the modified coset character matrix `M_q * M_qᴴ = 1` for any choice of
orbit representatives `rep`. -/
theorem cosetCharacterMatrix_mul_conjTranspose [IsMulCommutative (G ⧸ N)] {q : G}
    {rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G}
    (hrep : ∀ o, (Quotient.mk'' (rep o) : IrrepOrbit G N) = o.1)
    [Fintype (cosetConjClasses N q)] [DecidableEq (cosetNonzeroOrbits N q)] :
    cosetCharacterMatrix q rep * (cosetCharacterMatrix q rep)ᴴ = 1 := by
  ext o₁ o₂
  rw [cosetCharacterMatrix_mul_conjTranspose_entry N hrep, Matrix.one_apply]

/-- Unitarity of the modified coset character matrix in `Matrix.unitaryGroup` after transporting
columns along any bijection `e : R_q ≃ J_q`. -/
theorem cosetCharacterMatrix_submatrix_mem_unitaryGroup [IsMulCommutative (G ⧸ N)]
    {q : G} {rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G}
    (hrep : ∀ o, (Quotient.mk'' (rep o) : IrrepOrbit G N) = o.1)
    [Fintype (cosetNonzeroOrbits N q)] [DecidableEq (cosetNonzeroOrbits N q)]
    (e : cosetNonzeroOrbits N q ≃ cosetConjClasses N q) :
    (cosetCharacterMatrix q rep).submatrix id e ∈
      Matrix.unitaryGroup (cosetNonzeroOrbits N q) ℂ := by
  classical
  let _ : Fintype (cosetConjClasses N q) := Fintype.ofFinite _
  rw [Matrix.mem_unitaryGroup_iff]
  ext o₁ o₂
  change (∑ o₃ : cosetNonzeroOrbits N q,
      cosetCharacterMatrix q rep o₁ (e o₃) *
        star (cosetCharacterMatrix q rep o₂ (e o₃))) =
    (1 : Matrix (cosetNonzeroOrbits N q) (cosetNonzeroOrbits N q) ℂ) o₁ o₂
  rw [Fintype.sum_equiv e _
      (fun C ↦ cosetCharacterMatrix q rep o₁ C * star (cosetCharacterMatrix q rep o₂ C))
      fun _ ↦ rfl]
  have hmul := cosetCharacterMatrix_mul_conjTranspose N hrep
  have hentry := congrArg (fun M ↦ M o₁ o₂) hmul
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hentry

/-- Column orthonormality of the modified coset character matrix `M_qᴴ * M_q = 1` for any choice
of orbit representatives `rep`. -/
theorem conjTranspose_mul_cosetCharacterMatrix [IsMulCommutative (G ⧸ N)] {q : G}
    {rep : cosetNonzeroOrbits N q → TauCeti.irreducibleCharacters ℂ G}
    (hrep : ∀ o, (Quotient.mk'' (rep o) : IrrepOrbit G N) = o.1)
    [Fintype (cosetNonzeroOrbits N q)] [DecidableEq (cosetConjClasses N q)] :
    (cosetCharacterMatrix q rep)ᴴ * cosetCharacterMatrix q rep = 1 := by
  classical
  let _ : Fintype (cosetConjClasses N q) := Fintype.ofFinite _
  have hcard : Fintype.card (cosetNonzeroOrbits N q) = Fintype.card (cosetConjClasses N q) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_cosetConjClasses_eq_card_cosetNonzeroOrbits]
  let e : cosetNonzeroOrbits N q ≃ cosetConjClasses N q := Fintype.equivOfCardEq hcard
  have hU := Matrix.mem_unitaryGroup_iff'.mp
    (cosetCharacterMatrix_submatrix_mem_unitaryGroup N hrep e)
  ext C₁ C₂
  have hentry := congrArg (fun M ↦ M (e.symm C₁) (e.symm C₂)) hU
  change (∑ o : cosetNonzeroOrbits N q,
      star (cosetCharacterMatrix q rep o (e (e.symm C₁))) *
        cosetCharacterMatrix q rep o (e (e.symm C₂))) =
    (1 : Matrix (cosetNonzeroOrbits N q) (cosetNonzeroOrbits N q) ℂ)
      (e.symm C₁) (e.symm C₂) at hentry
  simp only [Equiv.apply_symm_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq] at hentry
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry

/-- Row orthonormality of the default coset character matrix `M_q`. -/
theorem cosetCharacterMatrixDefault_mul_conjTranspose [IsMulCommutative (G ⧸ N)]
    (q : G) [Fintype (cosetConjClasses N q)] [DecidableEq (cosetNonzeroOrbits N q)] :
    cosetCharacterMatrixDefault N q * (cosetCharacterMatrixDefault N q)ᴴ = 1 := by
  rw [cosetCharacterMatrixDefault_def]
  exact cosetCharacterMatrix_mul_conjTranspose N fun o ↦ Quotient.out_eq' o.1

/-- Column orthonormality of the default coset character matrix `M_q`. -/
theorem conjTranspose_mul_cosetCharacterMatrixDefault [IsMulCommutative (G ⧸ N)]
    (q : G) [Fintype (cosetNonzeroOrbits N q)] [DecidableEq (cosetConjClasses N q)] :
    (cosetCharacterMatrixDefault N q)ᴴ * cosetCharacterMatrixDefault N q = 1 := by
  rw [cosetCharacterMatrixDefault_def]
  exact conjTranspose_mul_cosetCharacterMatrix N fun o ↦ Quotient.out_eq' o.1

/-- Unitarity in `Matrix.unitaryGroup` of the default coset character matrix `M_q`. -/
theorem cosetCharacterMatrixDefault_submatrix_mem_unitaryGroup
    [IsMulCommutative (G ⧸ N)] (q : G) [Fintype (cosetNonzeroOrbits N q)]
    [DecidableEq (cosetNonzeroOrbits N q)]
    (e : cosetNonzeroOrbits N q ≃ cosetConjClasses N q) :
    (cosetCharacterMatrixDefault N q).submatrix id e ∈
      Matrix.unitaryGroup (cosetNonzeroOrbits N q) ℂ := by
  rw [cosetCharacterMatrixDefault_def]
  exact cosetCharacterMatrix_submatrix_mem_unitaryGroup N (fun o ↦ Quotient.out_eq' o.1) e

end ClaimFiveSix

/-! ### Trivial-coset (`q = 1`) and full-group (`N = G`) specializations -/

section SpecialCases

variable {G : Type*} [Group G] [Finite G]

/-- For `N ⊴ G` with `G / N` abelian, the number of conjugacy classes of `G` inside `N` equals
the number of `QuotientDual N`-orbits on `Irr G`. -/
theorem card_cosetConjClasses_one_eq_card_irrepOrbit (N : Subgroup G) [N.Normal]
    [IsMulCommutative (G ⧸ N)] :
    Nat.card (cosetConjClasses N (1 : G)) = Nat.card (IrrepOrbit G N) := by
  rw [card_cosetConjClasses_eq_card_cosetNonzeroOrbits]
  have huniv : cosetNonzeroOrbits N (1 : G) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro o
    induction o using Quotient.inductionOn' with | _ ρ =>
    rw [mk_mem_cosetNonzeroOrbits_iff]
    refine ⟨1, Set.mem_smul_set.mpr ⟨1, N.one_mem, by simp⟩, ?_⟩
    obtain ⟨n, r, hr, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ρ.2
    have hpos : 0 < n := by
      have := hr.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → ℂ)
      exact Fin.pos (Classical.choose (Function.ne_iff.mp hv))
    rw [← hchar, Representation.char_one, Module.finrank_pi, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ]

/-- For `N = ⊤`, the coset conjugacy classes identify with all conjugacy classes of `G`. -/
noncomputable def cosetConjClassesTopEquiv (q : G) :
    cosetConjClasses (⊤ : Subgroup G) q ≃ ConjClasses G where
  toFun C := C.1
  invFun C := ⟨C, by
    rw [mem_cosetConjClasses_iff_subset]
    intro g _
    exact Set.mem_smul_set.mpr ⟨q⁻¹ * g, Subgroup.mem_top _, by simp⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For `N = ⊤`, the non-vanishing orbits identify with `TauCeti.irreducibleCharacters ℂ G`. -/
noncomputable def cosetNonzeroOrbitsTopEquiv (q : G) :
    cosetNonzeroOrbits (⊤ : Subgroup G) q ≃ TauCeti.irreducibleCharacters ℂ G where
  toFun o := o.1.out
  invFun ρ := ⟨Quotient.mk'' ρ, by
    rw [mk_mem_cosetNonzeroOrbits_iff]
    refine ⟨1, Set.mem_smul_set.mpr ⟨q⁻¹, Subgroup.mem_top _, by simp⟩, ?_⟩
    obtain ⟨n, r, hr, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ρ.2
    have hpos : 0 < n := by
      have := hr.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → ℂ)
      exact Fin.pos (Classical.choose (Function.ne_iff.mp hv))
    rw [← hchar, Representation.char_one, Module.finrank_pi, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr hpos.ne'⟩
  left_inv o := Subtype.ext (Quotient.out_eq' o.1)
  right_inv ρ := by
    have hsub : Subsingleton (QuotientDual (⊤ : Subgroup G)) :=
      ⟨fun χ₁ χ₂ ↦ MonoidHom.ext fun x ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        have h1 : (QuotientGroup.mk g : G ⧸ (⊤ : Subgroup G)) = 1 :=
          (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_top g)
        rw [h1, map_one, map_one]⟩
    obtain ⟨χ, hχ⟩ := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' ρ : IrrepOrbit G ⊤))
    have hχ' : χ • ρ = (Quotient.mk'' ρ : IrrepOrbit G ⊤).out := hχ
    rw [Subsingleton.elim χ 1, one_smul] at hχ'
    exact hχ'.symm

/-- When `N = ⊤`, the modified coset character matrix is unitary, recovering the unitarity of the
classical modified character table `(√(#[g] / #G) · ρ(g))`. -/
theorem cosetCharacterMatrix_top_submatrix_mem_unitaryGroup (q : G)
    {rep : cosetNonzeroOrbits (G := G) ⊤ q → TauCeti.irreducibleCharacters ℂ G}
    (hrep : ∀ o, (Quotient.mk'' (rep o) : IrrepOrbit G ⊤) = o.1)
    [Fintype (cosetNonzeroOrbits (G := G) ⊤ q)]
    [DecidableEq (cosetNonzeroOrbits (G := G) ⊤ q)]
    (e : cosetNonzeroOrbits (G := G) ⊤ q ≃ cosetConjClasses (G := G) ⊤ q) :
    (cosetCharacterMatrix q rep).submatrix id e ∈
      Matrix.unitaryGroup (cosetNonzeroOrbits (G := G) ⊤ q) ℂ := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : IsMulCommutative (G ⧸ (⊤ : Subgroup G)) := ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact cosetCharacterMatrix_submatrix_mem_unitaryGroup (⊤ : Subgroup G) hrep e

end SpecialCases

end Papers.arxiv_2105_07247
