module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, James Dixon, "The equivalence
   of linear codes implies semi-linear equivalence", arXiv:2107.07912 (v1),
   https://arxiv.org/abs/2107.07912. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SymplecticAdditive
public import Papers.arxiv_2107_07912.LinearizedPolynomials

/-!
# Additive Equivalence of Additive MDS Codes

This module formalizes Section 3 ("Additive MDS codes") of Simeon Ball and James Dixon,
*The equivalence of linear codes implies semi-linear equivalence* (`arXiv:2107.07912v1`),
proved under standard Lean axioms using the canonical additive-code equivalence carrier
`TauCeti.AdditiveCode.IsAdditiveEquivalent`:

1. **Bridges for additive equivalence (`isCodeEquivalent_of_isAdditivelyEquivalent`,
   `isAdditivelyEquivalent_of_isSemilinearEquivalent`,
   `isAdditivelyEquivalent_of_isMonomialEquivalent`)**:
   embedding canonical `TauCeti.AdditiveCode.IsAdditiveEquivalent` (coordinate relabelling
   combined with coordinatewise additive group automorphisms $\sigma_i \in \mathrm{Aut}_+(F)$)
   into general code equivalence `IsCodeEquivalent`, and transporting semilinear and monomial
   equivalence of linear codes to additive equivalence of their underlying additive codes.
2. **Additive MDS codes and systematic non-singular operator-block generators (`IsAdditiveMDS`,
   `additiveMDSRestrictEquiv`, `additiveMDSBlockHom`, `additiveMDSBlockEquiv`)**:
   additive codes attaining the Singleton bound $|C| = |F|^{n - d + 1}$ with $d \ge 1$, equivalence
   with `TauCeti.IsMDS` for linear codes over finite fields, bijectivity of restriction to any
   $k = n - d + 1$ coordinates, systematic decomposition matching the block generator matrix
   $(I_h \mid \alpha_{r, j})$, and non-singularity (bijectivity) of every parity block operator
   $\alpha_{r, j} \in \mathrm{Aut}_+(F)$.
3. **Equivalence of additive MDS codes implies additive equivalence**:
   full proof that two additive MDS codes over a finite additive group / finite field are
   equivalent as codes (`IsCodeEquivalent`) if and only if they are additively equivalent
   (`TauCeti.AdditiveCode.IsAdditiveEquivalent`), together with the linearized-$p$-polynomial
   characterization over $\mathbb{F}_{p^h}$ (`isAdditiveEquivalent_iff_linearizedPoly`,
   `isCodeEquivalent_iff_linearizedPoly_of_isAdditiveMDS`) and a standing-hypothesis non-vacuity
   witness (`nonvacuity_addmdsthm`).

For the $(8, 9^3, 6)_9$ MDS classification example (Example 5 of Section 3), see `Example5F9.lean`
and `Papers/arxiv_2107_07912/README.md`.

## Main declarations

* `Papers.arxiv_2107_07912.isCodeEquivalent_of_isAdditivelyEquivalent`,
  `Papers.arxiv_2107_07912.unitMulLeftAddEquiv`,
  `Papers.arxiv_2107_07912.isAdditivelyEquivalent_of_isSemilinearEquivalent`,
  `Papers.arxiv_2107_07912.isAdditivelyEquivalent_of_isMonomialEquivalent`: bridges between
  monomial, semilinear, canonical additive (`TauCeti.AdditiveCode.IsAdditiveEquivalent`), and
  general code equivalence.
* `Papers.arxiv_2107_07912.IsAdditiveMDS`,
  `Papers.arxiv_2107_07912.isAdditiveMDS_iff_of_isAdditiveEquivalent`,
  `Papers.arxiv_2107_07912.isAdditiveMDS_toAddSubgroup_iff_isMDS`: additive MDS predicate,
  invariance under additive equivalence, and equivalence with `TauCeti.IsMDS` for linear codes.
* `Papers.arxiv_2107_07912.additiveMDSRestrictEquiv`,
  `Papers.arxiv_2107_07912.additiveMDSBlockHom`,
  `Papers.arxiv_2107_07912.bijective_additiveMDSBlockHom`,
  `Papers.arxiv_2107_07912.additiveMDSBlockEquiv`: systematic encoding on any $k$-coordinate
  information set and non-singular parity block automorphisms $\alpha_{r, j} \in \mathrm{Aut}_+(F)$.
* `Papers.arxiv_2107_07912.isAdditivelyEquivalent_of_isCodeEquivalent_of_isAdditiveMDS`,
  `Papers.arxiv_2107_07912.isCodeEquivalent_iff_isAdditivelyEquivalent_of_isAdditiveMDS`,
  `Papers.arxiv_2107_07912.isAdditiveEquivalent_iff_linearizedPoly`,
  `Papers.arxiv_2107_07912.isCodeEquivalent_iff_linearizedPoly_of_isAdditiveMDS`,
  `Papers.arxiv_2107_07912.nonvacuity_addmdsthm`: Theorem 4, its
  linearized-$p$-polynomial formulation over $\mathbb{F}_{p^h}$, and standing-hypothesis witness.

## Source correspondence

* `main.tex` (`arXiv:2107.07912v1`):
  * Section 3, lines 321–354 (additive codes, linearized-$p$-polynomial additive equivalence,
    additive MDS codes, and systematic non-singular block generator representation
    $(I_h \mid \alpha_{r, j})$).
  * Section 3, lines 355–358 (Theorem 4 `\label{addmdsthm}`).
-/

public section

open Function Matrix TauCeti

namespace Papers.arxiv_2107_07912

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Section 3.1: Bridges for canonical additive equivalence -/

section AdditiveEquivalence

variable {ι F : Type*} [AddCommGroup F]

/-- If two additive codes `A` and `B` are additively equivalent
(`TauCeti.AdditiveCode.IsAdditiveEquivalent`), then they are equivalent as codes
(`IsCodeEquivalent`). -/
theorem isCodeEquivalent_of_isAdditivelyEquivalent {A B : AdditiveCode F ι}
    (h : AdditiveCode.IsAdditiveEquivalent A B) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) := by
  rcases AdditiveCode.isAdditiveEquivalent_iff.mp h with ⟨α, σ, rfl⟩
  rw [isCodeEquivalent_iff]
  refine ⟨α, fun i ↦ (σ i).toEquiv, ?_⟩
  rw [AdditiveCode.coe_mapAdditiveMonomial,
    AdditiveCode.coe_additiveMonomialEquiv_eq_hammingIsometry]

end AdditiveEquivalence

section SemilinearToAdditive

variable {ι F : Type*} [Field F]

/-- Left multiplication by a unit `u : Fˣ` as an additive automorphism of `F`. -/
def unitMulLeftAddEquiv (u : Fˣ) : F ≃+ F :=
  { Units.mulLeft u with
    map_add' := fun x y ↦ by exact mul_add (u : F) x y }

/-- Pointwise evaluation of `unitMulLeftAddEquiv`. -/
@[simp]
theorem unitMulLeftAddEquiv_apply (u : Fˣ) (x : F) :
    unitMulLeftAddEquiv u x = (u : F) * x := by rfl

/-- If two linear codes `A` and `B` are semilinearly equivalent, then their underlying additive
codes are additively equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`). -/
theorem isAdditivelyEquivalent_of_isSemilinearEquivalent
    {A B : LinearCode F ι} (h : IsSemilinearEquivalent A B) :
    AdditiveCode.IsAdditiveEquivalent A.toAddSubgroup B.toAddSubgroup := by
  rcases isSemilinearEquivalent_iff.mp h with ⟨β, u, e, rfl⟩
  rw [AdditiveCode.isAdditiveEquivalent_iff]
  refine ⟨e.symm, fun i ↦ β.toAddEquiv.trans (unitMulLeftAddEquiv (u (e.symm i))), ?_⟩
  apply SetLike.ext'
  rw [AdditiveCode.coe_mapAdditiveMonomial]
  change (AdditiveCode.additiveMonomialEquiv e.symm
        (fun i ↦ β.toAddEquiv.trans (unitMulLeftAddEquiv (u (e.symm i)))) :
        (ι → F) → (ι → F)) '' (A : Set (ι → F)) =
      (semilinearMonomialEquiv u e β : (ι → F) → (ι → F)) '' (A : Set (ι → F))
  congr 1
  ext x i
  simp [semilinearMonomialEquiv_apply]

/-- If two linear codes `A` and `B` are monomially equivalent, then their underlying additive
codes are additively equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`). -/
theorem isAdditivelyEquivalent_of_isMonomialEquivalent
    {A B : LinearCode F ι} (h : IsMonomialEquivalent A B) :
    AdditiveCode.IsAdditiveEquivalent A.toAddSubgroup B.toAddSubgroup :=
  isAdditivelyEquivalent_of_isSemilinearEquivalent h.isSemilinearEquivalent

end SemilinearToAdditive

/-! ### Section 3.2: Additive MDS codes and systematic non-singular operator blocks -/

section AdditiveMDS

variable {ι F : Type*} [Fintype ι] [Fintype F] [DecidableEq F] [AddCommGroup F]

/-- An additive code `C : AddSubgroup (ι → F)` is an **additive MDS code** (`IsAdditiveMDS C`) if
its minimum distance is at least $1$ (so `C` is nontrivial) and it attains the Singleton bound
$|C| = |F|^{n - d + 1}$. -/
def IsAdditiveMDS (C : AddSubgroup (ι → F)) : Prop :=
  1 ≤ (C : Set (ι → F)).hammingMinDist ∧
    Nat.card C = Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)

/-- Explicit conjunction defining `IsAdditiveMDS`. -/
theorem isAdditiveMDS_def (C : AddSubgroup (ι → F)) :
    IsAdditiveMDS C ↔
      1 ≤ (C : Set (ι → F)).hammingMinDist ∧
        Nat.card C =
          Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) :=
  Iff.rfl

/-- Every additive MDS code has minimum distance at least $1$. -/
theorem IsAdditiveMDS.one_le_hammingMinDist {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C) :
    1 ≤ (C : Set (ι → F)).hammingMinDist := hC.1

/-- Every additive MDS code has positive minimum distance. -/
theorem IsAdditiveMDS.hammingMinDist_pos {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C) :
    0 < (C : Set (ι → F)).hammingMinDist := hC.1

/-- Every additive MDS code has at least two distinct codewords. -/
theorem IsAdditiveMDS.nontrivial {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C) :
    (C : Set (ι → F)).Nontrivial :=
  Set.hammingMinDist_pos_iff.mp hC.hammingMinDist_pos

/-- Every additive MDS code is nonzero (`C ≠ ⊥`). -/
theorem IsAdditiveMDS.ne_bot {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C) :
    C ≠ ⊥ := by
  intro hbot
  subst hbot
  have hsub : ((⊥ : AddSubgroup (ι → F)) : Set (ι → F)).Subsingleton := by
    simp
  exact Set.not_nontrivial_iff.mpr hsub hC.nontrivial

/-- The minimum distance of an additive MDS code is at most `Fintype.card ι`. -/
theorem IsAdditiveMDS.hammingMinDist_le_card {C : AddSubgroup (ι → F)} (_ : IsAdditiveMDS C) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι :=
  Set.hammingMinDist_le_card

/-- Exact Singleton-bound cardinality formula for an additive MDS code. -/
theorem IsAdditiveMDS.card_eq {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C) :
    Nat.card C = Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) :=
  hC.2

/-- Over any nontrivial finite alphabet `F` (in particular any finite field), an additive code `C`
satisfies `IsAdditiveMDS C` if and only if it attains the Singleton cardinality equation
`Nat.card C = Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)`. -/
theorem isAdditiveMDS_iff_card_eq_of_nontrivial [Nontrivial F] (C : AddSubgroup (ι → F)) :
    IsAdditiveMDS C ↔
      Nat.card C = Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) := by
  refine ⟨fun h ↦ h.card_eq, fun hcard ↦ ⟨?_, hcard⟩⟩
  by_contra hd0
  have hd_eq : (C : Set (ι → F)).hammingMinDist = 0 := by omega
  have h1lt : 1 < Nat.card C := by
    rw [hcard, hd_eq, Nat.sub_zero]
    exact one_lt_pow₀ Fintype.one_lt_card (Nat.succ_ne_zero _)
  let _ := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card] at h1lt
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp h1lt
  have hpos : 0 < (C : Set (ι → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ⟨x.1, x.2, y.1, y.2, Subtype.coe_ne_coe.mpr hxy⟩
  omega

/-- General code equivalence preserves the `IsAdditiveMDS` property. -/
theorem IsCodeEquivalent.isAdditiveMDS_iff {A B : AddSubgroup (ι → F)}
    (h : IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F))) :
    IsAdditiveMDS A ↔ IsAdditiveMDS B := by
  have hcard : Nat.card A = Nat.card B := h.card_eq
  rw [isAdditiveMDS_def, isAdditiveMDS_def, hcard, h.hammingMinDist_eq]

/-- Canonical additive equivalence preserves the `IsAdditiveMDS` property. -/
theorem isAdditiveMDS_iff_of_isAdditiveEquivalent {A B : AdditiveCode F ι}
    (h : AdditiveCode.IsAdditiveEquivalent A B) :
    IsAdditiveMDS A ↔ IsAdditiveMDS B :=
  (isCodeEquivalent_of_isAdditivelyEquivalent h).isAdditiveMDS_iff

omit [Fintype ι] [Fintype F] [DecidableEq F] in
/-- Coordinate restriction of an additive code `C` to `s : Set ι` as an additive homomorphism
`C →+ (s → F)`. -/
def additiveMDSRestrictHom (C : AddSubgroup (ι → F)) (s : Set ι) : C →+ (s → F) where
  toFun x i := (x : ι → F) i.1
  map_zero' := by rfl
  map_add' _ _ := by rfl

omit [Fintype ι] [Fintype F] [DecidableEq F] in
/-- Pointwise evaluation of `additiveMDSRestrictHom`. -/
@[simp, grind =]
theorem additiveMDSRestrictHom_apply (C : AddSubgroup (ι → F)) (s : Set ι) (x : C) (i : s) :
    additiveMDSRestrictHom C s x i = (x : ι → F) i.1 := by rfl

/-- For an additive MDS code `C`, coordinate restriction to any subset `s : Set ι` of cardinality
`k = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1` is bijective. -/
theorem bijective_additiveMDSRestrictHom {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) :
    Function.Bijective (additiveMDSRestrictHom C s) := by
  have hd_pos := hC.one_le_hammingMinDist
  have hd_le := hC.hammingMinDist_le_card
  have hsc : sᶜ.ncard < (C : Set (ι → F)).hammingMinDist := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs] at hsum
    omega
  have hinj : Function.Injective (additiveMDSRestrictHom C s) :=
    Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  classical
  let _ := Fintype.ofFinite s
  let _ : Fintype C := Fintype.ofFinite C
  have hcard : Fintype.card C = Fintype.card (s → F) := by
    rw [← Nat.card_eq_fintype_card, hC.card_eq, Fintype.card_fun, Set.fintypeCard_eq_ncard, hs]
  exact (Fintype.bijective_iff_injective_and_card (additiveMDSRestrictHom C s)).mpr ⟨hinj, hcard⟩

/-- The systematic coordinate-restriction additive equivalence `C ≃+ (s → F)` for an additive MDS
code `C` on any coordinate subset `s : Set ι` of cardinality
`Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1`. -/
noncomputable def additiveMDSRestrictEquiv {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1) :
    C ≃+ (s → F) :=
  AddEquiv.ofBijective (additiveMDSRestrictHom C s) (bijective_additiveMDSRestrictHom hC hs)

/-- Evaluation of `additiveMDSRestrictEquiv` restricts a codeword to `s`. -/
@[simp, grind =]
theorem additiveMDSRestrictEquiv_apply {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (x : C) (i : s) :
    additiveMDSRestrictEquiv hC hs x i = (x : ι → F) i.1 := by rfl

/-- The systematic encoder `(additiveMDSRestrictEquiv hC hs).symm` reproduces `a j` at every
information coordinate `j : s`. -/
@[simp]
theorem coe_additiveMDSRestrictEquiv_symm_apply_mem
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (a : s → F) (j : s) :
    ((additiveMDSRestrictEquiv hC hs).symm a : ι → F) j.1 = a j :=
  congrFun ((additiveMDSRestrictEquiv hC hs).apply_symm_apply a) j

/-- A codeword `u ∈ C` is determined by its restriction to `s`:
`(additiveMDSRestrictEquiv hC hs).symm (fun j : s ↦ u j.1) = ⟨u, hu⟩`. -/
@[simp]
theorem additiveMDSRestrictEquiv_symm_restrict
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    {u : ι → F} (hu : u ∈ C) :
    (additiveMDSRestrictEquiv hC hs).symm (fun j : s ↦ u j.1) = ⟨u, hu⟩ :=
  (additiveMDSRestrictEquiv hC hs).symm_apply_apply ⟨u, hu⟩

/-- The systematic parity block operator $\alpha_{r, j} : F \to_+ F$ of an additive MDS code `C`
associated to information coordinate `j : s` and parity coordinate `r : ↥(sᶜ)`, sending `x : F` to
the `r`-th coordinate of the unique codeword in `C` taking value `x` at `j` and `0` on `s \ {j}`. -/
noncomputable def additiveMDSBlockHom
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (j : s) (r : ↥(sᶜ)) : F →+ F :=
  let _ : DecidableEq s := Classical.decEq s
  { toFun := fun x ↦ ((additiveMDSRestrictEquiv hC hs).symm (Pi.single j x) : ι → F) r.1
    map_zero' := by
      have h0 : (Pi.single j (0 : F) : s → F) = 0 := Pi.single_zero j
      rw [h0, map_zero]
      rfl
    map_add' := fun x y ↦ by
      rw [Pi.single_add, map_add]
      rfl }

/-- Defining evaluation formula for `additiveMDSBlockHom`. -/
theorem additiveMDSBlockHom_apply
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} [DecidableEq s]
    (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (j : s) (r : ↥(sᶜ)) (x : F) :
    additiveMDSBlockHom hC hs j r x =
      ((additiveMDSRestrictEquiv hC hs).symm (Pi.single j x) : ι → F) r.1 := by
  unfold additiveMDSBlockHom
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr!

/-- **Systematic operator-block decomposition** matching the block generator matrix
$(I_h \mid \alpha_{r, j})$: for every message `a : s → F` and parity coordinate `r : ↥(sᶜ)`, the
`r`-th coordinate of the encoded codeword equals
`∑ j : s, additiveMDSBlockHom hC hs j r (a j)`. -/
theorem coe_additiveMDSRestrictEquiv_symm_apply_compl
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} [Fintype s]
    (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (a : s → F) (r : ↥(sᶜ)) :
    ((additiveMDSRestrictEquiv hC hs).symm a : ι → F) r.1 =
      ∑ j : s, additiveMDSBlockHom hC hs j r (a j) := by
  classical
  let evalR : C →+ F :=
    { toFun := fun u ↦ (u : ι → F) r.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have ha : a = ∑ j : s, Pi.single j (a j) := (Finset.univ_sum_single a).symm
  simp_rw [additiveMDSBlockHom_apply]
  change evalR ((additiveMDSRestrictEquiv hC hs).symm a) =
    ∑ j : s, evalR ((additiveMDSRestrictEquiv hC hs).symm (Pi.single j (a j)))
  conv_lhs => rw [ha]
  rw [map_sum, map_sum]

/-- For every codeword `u ∈ C` of an additive MDS code `C` and every parity coordinate `r : ↥(sᶜ)`,
`u r.1 = ∑ j : s, additiveMDSBlockHom hC hs j r (u j.1)`. -/
theorem mem_compl_eq_sum_additiveMDSBlockHom
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} [Fintype s]
    (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    {u : ι → F} (hu : u ∈ C) (r : ↥(sᶜ)) :
    u r.1 = ∑ j : s, additiveMDSBlockHom hC hs j r (u j.1) := by
  have h := coe_additiveMDSRestrictEquiv_symm_apply_compl hC hs (fun j : s ↦ u j.1) r
  rwa [additiveMDSRestrictEquiv_symm_restrict hC hs hu] at h

/-- **Non-singularity of the parity block operators**: for an additive MDS code `C`, every block
operator `additiveMDSBlockHom hC hs j r : F →+ F` is bijective. If
`additiveMDSBlockHom hC hs j r x = 0`, the codeword encoding `Pi.single j x` vanishes on
`(s \ {j.1}) ∪ {r.1}` and thus has Hamming weight at most `d - 1 < d`, forcing `x = 0`. -/
theorem bijective_additiveMDSBlockHom
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (j : s) (r : ↥(sᶜ)) :
    Function.Bijective (additiveMDSBlockHom hC hs j r) := by
  classical
  refine Finite.injective_iff_bijective.mp ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [additiveMDSBlockHom_apply] at hx
  let u := (additiveMDSRestrictEquiv hC hs).symm (Pi.single j x)
  have hu_r : (u : ι → F) r.1 = 0 := hx
  have hu_j : (u : ι → F) j.1 = x := by
    simp [u]
  by_contra hx0
  have hu0 : (u : ι → F) ≠ 0 := fun h ↦ hx0 (by simpa [h] using hu_j.symm)
  have hsupp : Function.support (u : ι → F) ⊆ insert j.1 (sᶜ \ {r.1}) := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases his : i ∈ s
    · by_cases hij : (⟨i, his⟩ : s) = j
      · exact Or.inl (congrArg Subtype.val hij)
      · exfalso
        have hzero : (u : ι → F) i = 0 := by
          simpa [u, Pi.single_eq_of_ne hij] using
            coe_additiveMDSRestrictEquiv_symm_apply_mem hC hs (Pi.single j x) ⟨i, his⟩
        exact hi hzero
    · refine Or.inr ⟨his, ?_⟩
      intro hir
      exact hi (hir ▸ hu_r)
  have hsc_card : sᶜ.ncard = (C : Set (ι → F)).hammingMinDist - 1 := by
    have hsum := Set.ncard_add_ncard_compl s
    have hd_pos := hC.one_le_hammingMinDist
    have hd_le := hC.hammingMinDist_le_card
    rw [Nat.card_eq_fintype_card, hs] at hsum
    omega
  have hr_mem : r.1 ∈ sᶜ := r.2
  have hdiff_card : (sᶜ \ {r.1}).ncard + 1 = sᶜ.ncard :=
    Set.ncard_sdiff_singleton_add_one hr_mem
  have hwt : hammingNorm (u : ι → F) < (C : Set (ι → F)).hammingMinDist := by
    rw [hammingNorm_eq_ncard_support]
    have hle1 : (Function.support (u : ι → F)).ncard ≤ (insert j.1 (sᶜ \ {r.1})).ncard :=
      Set.ncard_le_ncard hsupp
    have hle2 : (insert j.1 (sᶜ \ {r.1})).ncard ≤ (sᶜ \ {r.1}).ncard + 1 :=
      Set.ncard_insert_le _ _
    have hd_pos := hC.one_le_hammingMinDist
    omega
  exact not_le_of_gt hwt (Set.hammingMinDist_le_hammingNorm C.zero_mem u.2 hu0)

/-- The non-singular parity block operator $\alpha_{r, j} \in \mathrm{Aut}_+(F)$ of an additive MDS
code `C` bundled as an additive equivalence `F ≃+ F`. -/
noncomputable def additiveMDSBlockEquiv
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (j : s) (r : ↥(sᶜ)) : F ≃+ F :=
  AddEquiv.ofBijective (additiveMDSBlockHom hC hs j r) (bijective_additiveMDSBlockHom hC hs j r)

/-- Evaluation of `additiveMDSBlockEquiv` agrees with `additiveMDSBlockHom`. -/
@[simp, grind =]
theorem additiveMDSBlockEquiv_apply
    {C : AddSubgroup (ι → F)} (hC : IsAdditiveMDS C)
    {s : Set ι} (hs : s.ncard = Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)
    (j : s) (r : ↥(sᶜ)) (x : F) :
    additiveMDSBlockEquiv hC hs j r x = additiveMDSBlockHom hC hs j r x := by rfl

end AdditiveMDS

section LinearMDSBridge

variable {ι F : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

omit [DecidableEq F] [Fintype ι] in
private lemma natCard_linearCode_eq [Finite ι] (C : LinearCode F ι) :
    Nat.card C = Fintype.card F ^ Module.finrank F C := by
  calc Nat.card C = Nat.card (Fin (Module.finrank F C) → F) :=
        Nat.card_congr (Module.finBasis F C).equivFun.toEquiv
    _ = Fintype.card F ^ Module.finrank F C := by
        simp [Nat.card_eq_fintype_card]

/-- A linear code `C : LinearCode F ι` over a finite field `F` is an additive MDS code
(`IsAdditiveMDS C.toAddSubgroup`) if and only if it is a Maximum Distance Separable linear code
(`TauCeti.IsMDS C`). -/
theorem isAdditiveMDS_toAddSubgroup_iff_isMDS (C : LinearCode F ι) :
    IsAdditiveMDS C.toAddSubgroup ↔ TauCeti.IsMDS C := by
  rw [isAdditiveMDS_def, isMDS_def]
  change (1 ≤ (C : Set (ι → F)).hammingMinDist ∧
      Nat.card C = Fintype.card F ^ (Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 1)) ↔
    (C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι + 1)
  rw [natCard_linearCode_eq C, (Nat.pow_right_injective Fintype.one_lt_card).eq_iff]
  have h1 : 1 ≤ (C : Set (ι → F)).hammingMinDist ↔ C ≠ ⊥ := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Set.hammingMinDist_eq_zero_iff]
    constructor
    · intro hnt hbot
      subst hbot
      exact hnt (by simp)
    · intro hbot hsub
      have hbot' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
      obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hbot'
      exact hx0 (hsub hx C.zero_mem)
  rw [h1]
  refine and_congr_right fun hbot ↦ ?_
  have hd_le : (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  omega

end LinearMDSBridge

/-! ### Section 3.3: Equivalence of additive MDS codes implies additive equivalence -/

section AdditiveMDSTheorem

variable {ι F : Type*} [Fintype ι] [Fintype F] [DecidableEq F] [AddCommGroup F]

omit [Fintype ι] [Fintype F] [DecidableEq F] in
private lemma coordShiftMap_eq_shiftPerm (σ : ι → Equiv.Perm F) (u : ι → F) (i : ι) :
    coordShiftMap σ u i = shiftPerm (σ i) (u i) := by
  simp [coordShiftMap_apply, shiftPerm_apply]

omit [Fintype ι] [Fintype F] [DecidableEq F] in
private lemma isAdditivelyEquivalent_of_forall_mem_of_card_eq [Finite ι] [Finite F]
    {A B : AdditiveCode F ι} (hcard : Nat.card A = Nat.card B)
    (α : Equiv.Perm ι) (ψ : ι → (F ≃+ F))
    (hmem : ∀ u ∈ A, AdditiveCode.additiveMonomialEquiv α ψ u ∈ B) :
    AdditiveCode.IsAdditiveEquivalent A B := by
  rw [AdditiveCode.isAdditiveEquivalent_iff]
  refine ⟨α, ψ, ?_⟩
  apply SetLike.ext'
  rw [AdditiveCode.coe_mapAdditiveMonomial]
  have hsub : (AdditiveCode.additiveMonomialEquiv α ψ : (ι → F) → (ι → F)) ''
      (A : Set (ι → F)) ⊆ (B : Set (ι → F)) := Set.image_subset_iff.mpr hmem
  apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite (B : Set (ι → F)))
  rw [Set.ncard_image_of_injective (A : Set (ι → F))
      (AdditiveCode.additiveMonomialEquiv α ψ).injective,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  change Nat.card B ≤ Nat.card A
  omega

/-- **Operator-block shift sum identity for additive MDS codes**: if `coordShiftMap σ` maps an
additive MDS code `A` into an additive MDS code `B` with the same information set `s`, then for
every message `a : s → F` and parity coordinate `r : ↥(sᶜ)`,
`∑ j : s, additiveMDSBlockHom hB hsB j r (shiftPerm (σ j.1) (a j)) =
  shiftPerm (σ r.1) (∑ j : s, additiveMDSBlockHom hA hsA j r (a j))`. -/
theorem sum_additiveMDSBlockHom_shiftPerm_eq
    {A B : AddSubgroup (ι → F)} (hA : IsAdditiveMDS A) (hB : IsAdditiveMDS B)
    {s : Set ι} [Fintype s]
    (hsA : s.ncard = Fintype.card ι - (A : Set (ι → F)).hammingMinDist + 1)
    (hsB : s.ncard = Fintype.card ι - (B : Set (ι → F)).hammingMinDist + 1)
    {σ : ι → Equiv.Perm F} (hshift : ∀ u ∈ A, coordShiftMap σ u ∈ B)
    (a : s → F) (r : ↥(sᶜ)) :
    ∑ j : s, additiveMDSBlockHom hB hsB j r (shiftPerm (σ j.1) (a j)) =
      shiftPerm (σ r.1) (∑ j : s, additiveMDSBlockHom hA hsA j r (a j)) := by
  let u := (additiveMDSRestrictEquiv hA hsA).symm a
  have hw : coordShiftMap σ (u : ι → F) ∈ B := hshift (u : ι → F) u.2
  have hB_decomp := mem_compl_eq_sum_additiveMDSBlockHom hB hsB hw r
  have hA_decomp := coe_additiveMDSRestrictEquiv_symm_apply_compl hA hsA a r
  have hinl : ∀ j : s, coordShiftMap σ (u : ι → F) j.1 = shiftPerm (σ j.1) (a j) := by
    intro j
    rw [coordShiftMap_eq_shiftPerm, coe_additiveMDSRestrictEquiv_symm_apply_mem]
  have hinr : coordShiftMap σ (u : ι → F) r.1 =
      shiftPerm (σ r.1) (∑ j : s, additiveMDSBlockHom hA hsA j r (a j)) := by
    rw [coordShiftMap_eq_shiftPerm, hA_decomp]
  rw [hinr] at hB_decomp
  simpa only [hinl] using hB_decomp.symm

/-- **Single-entry operator shift identity for additive MDS codes**: setting `a = Pi.single j x` in
`sum_additiveMDSBlockHom_shiftPerm_eq` yields
`additiveMDSBlockHom hB hsB j r (shiftPerm (σ j.1) x) =
  shiftPerm (σ r.1) (additiveMDSBlockHom hA hsA j r x)`. -/
theorem additiveMDSBlockHom_shiftPerm_eq
    {A B : AddSubgroup (ι → F)} (hA : IsAdditiveMDS A) (hB : IsAdditiveMDS B)
    {s : Set ι}
    (hsA : s.ncard = Fintype.card ι - (A : Set (ι → F)).hammingMinDist + 1)
    (hsB : s.ncard = Fintype.card ι - (B : Set (ι → F)).hammingMinDist + 1)
    {σ : ι → Equiv.Perm F} (hshift : ∀ u ∈ A, coordShiftMap σ u ∈ B)
    (j : s) (r : ↥(sᶜ)) (x : F) :
    additiveMDSBlockHom hB hsB j r (shiftPerm (σ j.1) x) =
      shiftPerm (σ r.1) (additiveMDSBlockHom hA hsA j r x) := by
  classical
  let _ := Fintype.ofFinite s
  let a : s → F := Pi.single j x
  have h := sum_additiveMDSBlockHom_shiftPerm_eq hA hB hsA hsB hshift a r
  have hL : ∑ i : s, additiveMDSBlockHom hB hsB i r (shiftPerm (σ i.1) (a i)) =
      additiveMDSBlockHom hB hsB j r (shiftPerm (σ j.1) x) := by
    rw [Fintype.sum_eq_single j]
    · simp [a]
    · intro i hij
      simp [a, Pi.single_eq_of_ne hij]
  have hR : ∑ i : s, additiveMDSBlockHom hA hsA i r (a i) =
      additiveMDSBlockHom hA hsA j r x := by
    rw [Fintype.sum_eq_single j]
    · simp [a]
    · intro i hij
      simp [a, Pi.single_eq_of_ne hij]
  rw [hL, hR] at h
  exact h

/-- **Additivity of all shifted coordinate permutations for additive MDS codes of parameters
$2 \le k < n$**: if `coordShiftMap σ` maps an additive MDS code `A` into an additive MDS code `B`
with `2 ≤ (A : Set (ι → F)).hammingMinDist` and
`2 ≤ Fintype.card ι - (A : Set (ι → F)).hammingMinDist + 1`, then `shiftPerm (σ i)` is additive at
every coordinate `i : ι`. -/
theorem shiftPerm_add_of_isAdditiveMDS
    {A B : AddSubgroup (ι → F)} (hA : IsAdditiveMDS A) (hB : IsAdditiveMDS B)
    (hdist : (A : Set (ι → F)).hammingMinDist = (B : Set (ι → F)).hammingMinDist)
    (hd : 2 ≤ (A : Set (ι → F)).hammingMinDist)
    (hk : 2 ≤ Fintype.card ι - (A : Set (ι → F)).hammingMinDist + 1)
    {σ : ι → Equiv.Perm F} (hshift : ∀ u ∈ A, coordShiftMap σ u ∈ B)
    (i : ι) (x y : F) :
    shiftPerm (σ i) (x + y) = shiftPerm (σ i) x + shiftPerm (σ i) y := by
  classical
  have hd_le := hA.hammingMinDist_le_card
  have hk_le : Fintype.card ι - (A : Set (ι → F)).hammingMinDist + 1 ≤
      (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨s, -, hsA⟩ := Set.exists_subset_card_eq hk_le
  have hsB : s.ncard = Fintype.card ι - (B : Set (ι → F)).hammingMinDist + 1 := by
    rwa [← hdist]
  let _ := Fintype.ofFinite s
  have hs_nt : s.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := hs_nt
  let j₁ : s := ⟨i₁, hi₁⟩
  let j₂ : s := ⟨i₂, hi₂⟩
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hi₁₂ (congrArg Subtype.val h)
  have hcompl_add : ∀ r : ↥(sᶜ), ∀ u v : F,
      shiftPerm (σ r.1) (u + v) = shiftPerm (σ r.1) u + shiftPerm (σ r.1) v := by
    intro r u v
    let a : s → F := fun j ↦
      if j = j₁ then (additiveMDSBlockEquiv hA hsA j₁ r).symm u
      else if j = j₂ then (additiveMDSBlockEquiv hA hsA j₂ r).symm v
      else 0
    have hsum := sum_additiveMDSBlockHom_shiftPerm_eq hA hB hsA hsB hshift a r
    have hsingle := fun j : s ↦ additiveMDSBlockHom_shiftPerm_eq hA hB hsA hsB hshift j r (a j)
    simp_rw [hsingle] at hsum
    have hval : ∀ j : s, additiveMDSBlockHom hA hsA j r (a j) =
        if j = j₁ then u else if j = j₂ then v else 0 := by
      intro j
      by_cases h1 : j = j₁
      · subst h1
        change additiveMDSBlockEquiv hA hsA j₁ r (a j₁) = _
        simp [a]
      · by_cases h2 : j = j₂
        · subst h2
          change additiveMDSBlockEquiv hA hsA j₂ r (a j₂) = _
          simp [a, h1]
        · simp [a, h1, h2]
    simp_rw [hval] at hsum
    have hR : ∑ j : s, (if j = j₁ then u else if j = j₂ then v else 0) = u + v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
          (if j = j₁ then u else if j = j₂ then v else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hj1, hj2]
      simp only [↓reduceIte, hj₁₂.symm, hrest, add_zero]
    have hL : ∑ j : s, shiftPerm (σ r.1) (if j = j₁ then u else if j = j₂ then v else 0) =
        shiftPerm (σ r.1) u + shiftPerm (σ r.1) v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
          shiftPerm (σ r.1) (if j = j₁ then u else if j = j₂ then v else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hj1, hj2]
      simp only [↓reduceIte, hj₁₂.symm, hrest, add_zero]
    rw [hL, hR] at hsum
    exact hsum.symm
  by_cases his : i ∈ s
  · have hsc_pos : 0 < sᶜ.ncard := by
      have hsum := Set.ncard_add_ncard_compl s
      rw [Nat.card_eq_fintype_card, hsA] at hsum
      omega
    obtain ⟨r₀, hr₀⟩ := (Set.ncard_pos (Set.toFinite sᶜ)).mp hsc_pos
    let j : s := ⟨i, his⟩
    let r : ↥(sᶜ) := ⟨r₀, hr₀⟩
    apply (bijective_additiveMDSBlockHom hB hsB j r).1
    rw [map_add, additiveMDSBlockHom_shiftPerm_eq hA hB hsA hsB hshift j r (x + y),
      additiveMDSBlockHom_shiftPerm_eq hA hB hsA hsB hshift j r x,
      additiveMDSBlockHom_shiftPerm_eq hA hB hsA hsB hshift j r y,
      map_add, hcompl_add r]
  · exact hcompl_add ⟨i, his⟩ x y

/-- If two additive MDS codes `A` and `B` are equivalent as codes (`IsCodeEquivalent`), then they
are additively equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`). -/
theorem isAdditivelyEquivalent_of_isCodeEquivalent_of_isAdditiveMDS
    {A B : AdditiveCode F ι} (hA : IsAdditiveMDS A)
    (hAB : IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F))) :
    AdditiveCode.IsAdditiveEquivalent A B := by
  classical
  rcases isCodeEquivalent_iff.mp hAB with ⟨α, σ, hα⟩
  let A' : AdditiveCode F ι :=
    AdditiveCode.mapAdditiveMonomial A α (fun _ ↦ AddEquiv.refl F)
  have hAA' : AdditiveCode.IsAdditiveEquivalent A A' :=
    AdditiveCode.isAdditiveEquivalent_iff.mpr ⟨α, fun _ ↦ AddEquiv.refl F, rfl⟩
  have hA' : IsAdditiveMDS A' := (isAdditiveMDS_iff_of_isAdditiveEquivalent hAA').mp hA
  have hσ : coordPermMap σ '' (A' : Set (ι → F)) = (B : Set (ι → F)) := by
    rw [← hα, AdditiveCode.coe_mapAdditiveMonomial, ← Set.image_comp]
    congr 1
    ext u i
    simp [coordPermMap_apply]
  have hA'B : IsCodeEquivalent (A' : Set (ι → F)) (B : Set (ι → F)) :=
    isCodeEquivalent_iff.mpr ⟨1, σ, by simpa using hσ⟩
  have hB : IsAdditiveMDS B := hA'B.isAdditiveMDS_iff.mp hA'
  have hcard : Nat.card A' = Nat.card B := hA'B.card_eq
  have hdist : (A' : Set (ι → F)).hammingMinDist = (B : Set (ι → F)).hammingMinDist :=
    hA'B.hammingMinDist_eq
  refine hAA'.trans ?_
  have hd_pos := hA'.one_le_hammingMinDist
  have hd_le := hA'.hammingMinDist_le_card
  by_cases hd1 : (A' : Set (ι → F)).hammingMinDist = 1
  · have hB_univ : (B : Set (ι → F)) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite Set.univ)
      rw [Set.ncard_univ, ← Nat.card_coe_set_eq]
      change Nat.card (ι → F) ≤ Nat.card B
      rw [← hcard, hA'.card_eq, hd1, Nat.sub_add_cancel (hd_pos.trans hd_le),
        Nat.card_eq_fintype_card, Fintype.card_fun]
    refine isAdditivelyEquivalent_of_forall_mem_of_card_eq hcard 1
      (fun _ ↦ AddEquiv.refl F) (fun u _ ↦ ?_)
    change AdditiveCode.additiveMonomialEquiv 1 (fun _ ↦ AddEquiv.refl F) u ∈
      (B : Set (ι → F))
    rw [hB_univ]
    exact Set.mem_univ _
  · have hd2 : 2 ≤ (A' : Set (ι → F)).hammingMinDist := by omega
    by_cases hk1 : Fintype.card ι - (A' : Set (ι → F)).hammingMinDist + 1 = 1
    · have hk_le : (1 : ℕ) ≤ (Set.univ : Set ι).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        omega
      obtain ⟨s, -, hs1⟩ := Set.exists_subset_card_eq hk_le
      have hsA' : s.ncard = Fintype.card ι - (A' : Set (ι → F)).hammingMinDist + 1 :=
        hs1.trans hk1.symm
      have hsB : s.ncard = Fintype.card ι - (B : Set (ι → F)).hammingMinDist + 1 := by
        rwa [← hdist]
      let _ := Fintype.ofFinite s
      obtain ⟨i₀, hs_eq⟩ := Set.ncard_eq_one.mp hs1
      let j₀ : s := ⟨i₀, hs_eq ▸ Set.mem_singleton i₀⟩
      have hs_sub : ∀ j : s, j = j₀ := by
        rintro ⟨i, hi⟩
        ext
        simpa [hs_eq] using hi
      let ψ : ι → (F ≃+ F) := fun i ↦
        if hi : i ∈ s then AddEquiv.refl F
        else (additiveMDSBlockEquiv hA' hsA' j₀ ⟨i, hi⟩).symm.trans
          (additiveMDSBlockEquiv hB hsB j₀ ⟨i, hi⟩)
      refine isAdditivelyEquivalent_of_forall_mem_of_card_eq hcard 1 ψ (fun u hu ↦ ?_)
      let v := (additiveMDSRestrictEquiv hB hsB).symm (fun j : s ↦ u j.1)
      have huv : AdditiveCode.additiveMonomialEquiv 1 ψ u = (v : ι → F) := by
        ext i
        by_cases hi : i ∈ s
        · have hv_i := coe_additiveMDSRestrictEquiv_symm_apply_mem hB hsB (fun j : s ↦ u j.1)
            ⟨i, hi⟩
          simp [ψ, hi, v, hv_i]
        · let r : ↥(sᶜ) := ⟨i, hi⟩
          have hu_r := mem_compl_eq_sum_additiveMDSBlockHom hA' hsA' hu r
          have hv_r := coe_additiveMDSRestrictEquiv_symm_apply_compl hB hsB (fun j : s ↦ u j.1) r
          rw [Fintype.sum_eq_single j₀ (fun j hj ↦ (hj (hs_sub j)).elim)] at hu_r hv_r
          have hsymm :
              (additiveMDSBlockEquiv hA' hsA' j₀ r).symm
                (additiveMDSBlockHom hA' hsA' j₀ r (u j₀.1)) = u j₀.1 :=
            (additiveMDSBlockEquiv hA' hsA' j₀ r).symm_apply_apply (u j₀.1)
          simp [ψ, hi, v, r, hu_r, hv_r, hsymm]
      rw [huv]
      exact v.2
    · have hk2 : 2 ≤ Fintype.card ι - (A' : Set (ι → F)).hammingMinDist + 1 := by omega
      have hshift_eq := coordShiftMap_image_eq hσ
      have hshift_mem : ∀ u ∈ A', coordShiftMap σ u ∈ B := by
        intro u hu
        have : coordShiftMap σ u ∈ (B : Set (ι → F)) := by
          rw [← hshift_eq]
          exact Set.mem_image_of_mem _ hu
        exact this
      let ψ : ι → (F ≃+ F) := fun i ↦
        { shiftPermEquiv (σ i) with
          map_add' := fun x y ↦ by
            simpa only [Equiv.toFun_as_coe, shiftPermEquiv_apply] using
              shiftPerm_add_of_isAdditiveMDS hA' hB hdist hd2 hk2 hshift_mem i x y }
      refine isAdditivelyEquivalent_of_forall_mem_of_card_eq hcard 1 ψ (fun u hu ↦ ?_)
      have heq : AdditiveCode.additiveMonomialEquiv 1 ψ u = coordShiftMap σ u := by
        ext i
        simp [ψ, coordShiftMap_apply, shiftPerm_apply]
      rw [heq]
      exact hshift_mem u hu

/-- **Code Equivalence vs. Additive Equivalence for Additive MDS Codes**: two additive MDS codes
`A` and `B` are equivalent as codes (`IsCodeEquivalent`) if and only if they are additively
equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`). -/
theorem isCodeEquivalent_iff_isAdditivelyEquivalent_of_isAdditiveMDS
    {A B : AdditiveCode F ι} (hA : IsAdditiveMDS A) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ↔
      AdditiveCode.IsAdditiveEquivalent A B :=
  ⟨isAdditivelyEquivalent_of_isCodeEquivalent_of_isAdditiveMDS hA,
    isCodeEquivalent_of_isAdditivelyEquivalent⟩

end AdditiveMDSTheorem

section AdditiveLinearizedPoly

variable {ι F : Type*} [Field F] [Fintype F]

/-- **Linearized $p$-polynomial characterization of additive equivalence (`main.tex:327–334`)**:
over a finite field `F` of characteristic `p` and order `p ^ h`, two additive codes
`A, B : AdditiveCode F ι` are additively equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`)
if and only if there exist a coordinate permutation `α : Equiv.Perm ι` and coefficient vectors
`c : ι → Fin h → F` such that each linearized $p$-polynomial
`x ↦ linearizedPolyEval p (c i) x = ∑ l, c i l * x ^ (p ^ (l : ℕ))` is bijective and
`u ↦ fun i ↦ linearizedPolyEval p (c i) (u (α i))` maps `A` onto `B`. -/
theorem isAdditiveEquivalent_iff_linearizedPoly
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h)
    (A B : AdditiveCode F ι) :
    AdditiveCode.IsAdditiveEquivalent A B ↔
      ∃ (α : Equiv.Perm ι) (c : ι → Fin h → F),
        (∀ i : ι, Function.Bijective (fun x : F ↦ linearizedPolyEval p (c i) x)) ∧
          (fun u : ι → F ↦ fun i : ι ↦ linearizedPolyEval p (c i) (u (α i))) ''
              (A : Set (ι → F)) = (B : Set (ι → F)) := by
  classical
  constructor
  · intro hAB
    rcases AdditiveCode.isAdditiveEquivalent_iff.mp hAB with ⟨α, σ, rfl⟩
    have hsurj : ∀ i : ι, ∃ cᵢ : Fin h → F,
        linearizedPolyAddMonoidHom p cᵢ = (σ i).toAddMonoidHom :=
      fun i ↦ (bijective_linearizedPolyAddMonoidHom p hcard).2 (σ i).toAddMonoidHom
    choose c hc using hsurj
    refine ⟨α, c, ?_, ?_⟩
    · intro i
      have heq : (fun x : F ↦ linearizedPolyEval p (c i) x) = ⇑(σ i) := by
        ext x
        have hx := congrArg (fun f : F →+ F ↦ f x) (hc i)
        simpa [linearizedPolyAddMonoidHom_apply, linearizedPolyEval_apply] using hx
      rw [heq]
      exact (σ i).bijective
    · rw [AdditiveCode.coe_mapAdditiveMonomial]
      congr 1
      ext u i
      have hx := congrArg (fun f : F →+ F ↦ f (u (α i))) (hc i)
      simpa [AdditiveCode.additiveMonomialEquiv_apply, linearizedPolyAddMonoidHom_apply,
        linearizedPolyEval_apply] using hx
  · rintro ⟨α, c, hbij, himg⟩
    have hbij_hom : ∀ i : ι, Function.Bijective (linearizedPolyAddMonoidHom p (c i)) := by
      intro i
      have heq : ⇑(linearizedPolyAddMonoidHom p (c i)) =
          fun x : F ↦ linearizedPolyEval p (c i) x := by
        ext x
        simp [linearizedPolyAddMonoidHom_apply, linearizedPolyEval_apply]
      rw [heq]
      exact hbij i
    let σ : ι → (F ≃+ F) := fun i ↦
      AddEquiv.ofBijective (linearizedPolyAddMonoidHom p (c i)) (hbij_hom i)
    rw [AdditiveCode.isAdditiveEquivalent_iff]
    refine ⟨α, σ, SetLike.coe_injective ?_⟩
    rw [AdditiveCode.coe_mapAdditiveMonomial, ← himg]
    congr 1
    ext u i
    simp [σ, AdditiveCode.additiveMonomialEquiv_apply, linearizedPolyAddMonoidHom_apply,
      linearizedPolyEval_apply]

/-- **Theorem 4 (`\label{addmdsthm}`, `main.tex:327–358`) in linearized-$p$-polynomial form**:
over a finite field `F` of characteristic `p` and order `p ^ h`, two additive codes
`A, B : AdditiveCode F ι` with `A` an additive MDS code (`IsAdditiveMDS A`) are equivalent as
codes (`IsCodeEquivalent`) if and only if there exist a coordinate permutation `α : Equiv.Perm ι`
and bijective linearized $p$-polynomials `x ↦ ∑ l, c i l * x ^ (p ^ (l : ℕ))` mapping `A` onto
`B`. -/
theorem isCodeEquivalent_iff_linearizedPoly_of_isAdditiveMDS [Fintype ι] [DecidableEq F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h)
    {A B : AdditiveCode F ι} (hA : IsAdditiveMDS A) :
    IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ↔
      ∃ (α : Equiv.Perm ι) (c : ι → Fin h → F),
        (∀ i : ι, Function.Bijective (fun x : F ↦ linearizedPolyEval p (c i) x)) ∧
          (fun u : ι → F ↦ fun i : ι ↦ linearizedPolyEval p (c i) (u (α i))) ''
              (A : Set (ι → F)) = (B : Set (ι → F)) :=
  (isCodeEquivalent_iff_isAdditivelyEquivalent_of_isAdditiveMDS hA).trans
    (isAdditiveEquivalent_iff_linearizedPoly p hcard A B)

/-- Standing-hypothesis non-vacuity witness for Theorem 4 (`\label{addmdsthm}`,
`main.tex:327–358`): over `ZMod 2` at length `3`, `singleParityCheckCode (ZMod 2) (Fin 3)` gives a
non-degenerate additive MDS code of minimum distance `2` and dimension `2` (`2 ≤ d` and `2 ≤ k`)
satisfying both `IsCodeEquivalent` and `TauCeti.AdditiveCode.IsAdditiveEquivalent`. -/
theorem nonvacuity_addmdsthm :
    ∃ (ι F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Fintype ι)
      (A B : AdditiveCode F ι),
      IsAdditiveMDS A ∧ IsAdditiveMDS B ∧
        2 ≤ (A : Set (ι → F)).hammingMinDist ∧
        2 ≤ Fintype.card ι - (A : Set (ι → F)).hammingMinDist + 1 ∧
        IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ∧
        AdditiveCode.IsAdditiveEquivalent A B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hmds : TauCeti.IsMDS C :=
    TauCeti.isMDS_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by decide)
  have haddMDS : IsAdditiveMDS C.toAddSubgroup :=
    (isAdditiveMDS_toAddSubgroup_iff_isMDS C).mpr hmds
  have hdist : (C.toAddSubgroup : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
    TauCeti.hammingMinDist_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by decide)
  refine ⟨Fin 3, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    C.toAddSubgroup, C.toAddSubgroup, haddMDS, haddMDS, ?_, ?_,
    IsCodeEquivalent.refl _, AdditiveCode.IsAdditiveEquivalent.refl _⟩
  · omega
  · rw [hdist, Fintype.card_fin]

end AdditiveLinearizedPoly

end Papers.arxiv_2107_07912

end
