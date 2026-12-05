module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.PrimeInt
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2109_12620.Idempotents
public import Papers.arxiv_2109_12620.PrimeIdeals

import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Primitive Idempotents and Connected Components of $(B_n(G))_{(p)}$

This module formalizes Remark 5.5(2) (lines 955–957) of Ibrahima Tounkara,
*Simplicial Burnside ring* (`arXiv:2109.12620`), under standard Lean axioms:

- Construction of $\tilde{e}_o = \sum_{o'^{\to}_p = o} e^G_{o'} \in \mathbb{Q} B_n(G)$
  (`tildeIdempotentRat`) and its lift `locPrimitiveIdempotent` to $(B_n(G))_{(p)}$.
- Orthogonal idempotency, completeness $\sum_{o \in [(\Pi_n(G))_{(p)}]} \tilde{e}_o = 1$,
  primitivity, distinctness (`injective_locPrimitiveIdempotent_subtype`), and exhaustiveness
  among all nonzero primitive idempotents of $(B_n(G))_{(p)}$
  (`existsUnique_eq_locPrimitiveIdempotent_of_isPrimitive`).
- General commutative-ring connected component criterion
  (`connectedComponent_eq_basicOpen_of_isPrimitive`) and the connected-component characterization of
  $\mathrm{Spec}((B_n(G))_{(p)})$.

## Main declarations

In `Papers.arxiv_2109_12620`:
- `tildeIdempotentRat`, `tildeIdempotentRat_eq_sum_ratPrimitiveIdempotent`,
  `tildeIdempotentRat_eq_zero_iff`, `injective_tildeIdempotentRat_subtype`,
  `locPrimitiveIdempotent`, `locPrimitiveIdempotent_ne_zero`, `locPrimitiveIdempotent_eq_zero_iff`,
  `injective_locPrimitiveIdempotent_subtype`,
  `locPrimitiveIdempotent_eq_iff_of_isPrimeCoprimeSlice`, `locPrimitiveIdempotent_mul_eq_zero`,
  `sum_locPrimitiveIdempotent_eq_one`, `exists_finset_eq_sum_locPrimitiveIdempotent`,
  `isPrimitive_locPrimitiveIdempotent`, `existsUnique_eq_locPrimitiveIdempotent_of_isPrimitive`,
  `isPrimitive_iff_exists_locPrimitiveIdempotent`, `mem_basicOpen_iff_one_sub_mem`,
  `connectedComponent_eq_basicOpen_of_isPrimitive`, `connectedComponent_loc_eq_iff`,
  `mem_connectedComponent_locSlicePrimeIdeal_iff`,
  `one_sub_mem_locSlicePrimeIdeal_zero_iff_of_isPrimitive`.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, §5,
  Remark 5.5(2), L955–957).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open scoped TensorProduct Pointwise Papers.arxiv_2109_12620

universe u

private abbrev ZLoc (p : ℕ) [Fact p.Prime] := Localization.AtPrime (Ideal.span {(p : ℤ)})

private abbrev BurnsideLoc (p n : ℕ) (G : Type u) [Group G] [Fact p.Prime] :=
  SimplicialBurnsideAtPrime p n G

private lemma sliceOrbit_mk_out {n : ℕ} {G : Type u} [Group G] (o : SliceOrbit n G) :
    SliceOrbit.mk o.out = o := Quotient.out_eq o

section IdempotentsAndComponents

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

private noncomputable def zLocToRat (p : ℕ) [Fact p.Prime] : ZLoc p →ₐ[ℤ] ℚ :=
  IsLocalization.liftAlgHom (M := (Ideal.span {(p : ℤ)}).primeCompl) (f := Algebra.ofId ℤ ℚ)
    fun ⟨z, hz⟩ ↦ isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr fun h0 ↦ by
      rw [h0] at hz; exact hz (Ideal.zero_mem _))

private noncomputable def zLocToBurnsideLoc (p : ℕ) [Fact p.Prime] :
    ZLoc p →+* BurnsideLoc p n G :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl)
    (g := Int.castRingHom (BurnsideLoc p n G)) fun ⟨z, hz⟩ ↦ by
      let m : Algebra.algebraMapSubmonoid (SimplicialBurnside n G)
          (Ideal.span {(p : ℤ)}).primeCompl :=
        ⟨(z : SimplicialBurnside n G), ⟨z, hz, eq_intCast _ z⟩⟩
      have hcast : Int.castRingHom (BurnsideLoc p n G) z =
          algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) m.1 := by simp [m, eq_intCast]
      rw [hcast]; exact IsLocalization.map_units (BurnsideLoc p n G) m

private noncomputable def tensorToBurnsideLoc (p : ℕ) [Fact p.Prime] :
    (ZLoc p ⊗[ℤ] SimplicialBurnside n G) →ₗ[ℤ] BurnsideLoc p n G :=
  TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun x ↦ zLocToBurnsideLoc p s * algebraMap (SimplicialBurnside n G) _ x
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun z x ↦ by simp [zsmul_eq_mul]; ring }
      map_add' := fun s₁ s₂ ↦ by ext x; simp [map_add, add_mul]
      map_smul' := fun z s ↦ by ext x; simp [zsmul_eq_mul]; ring }

omit [Finite G] in
private lemma tensorToBurnsideLoc_tmul (p : ℕ) [Fact p.Prime] (s : ZLoc p)
    (x : SimplicialBurnside n G) : tensorToBurnsideLoc p (s ⊗ₜ[ℤ] x) =
      zLocToBurnsideLoc p s * algebraMap (SimplicialBurnside n G) _ x := by rfl

omit [Finite G] in
private lemma locEmbeddingRat_zLocToBurnsideLoc (p : ℕ) [Fact p.Prime] (s : ZLoc p) :
    locEmbeddingRat p n G (zLocToBurnsideLoc p s) =
      zLocToRat p s ⊗ₜ[ℤ] (1 : SimplicialBurnside n G) := by
  have hcomp :
      (locEmbeddingRat p n G).toRingHom.comp (zLocToBurnsideLoc p) =
        Algebra.TensorProduct.includeLeftRingHom.comp (zLocToRat p).toRingHom := by
    apply IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl
    ext z; simp [eq_intCast, Algebra.TensorProduct.intCast_def]
  exact RingHom.congr_fun hcomp s

omit [Finite G] in
private lemma locEmbeddingRat_tensorToBurnsideLoc_tmul (p : ℕ) [Fact p.Prime] (s : ZLoc p)
    (x : SimplicialBurnside n G) :
    locEmbeddingRat p n G (tensorToBurnsideLoc p (s ⊗ₜ[ℤ] x)) = zLocToRat p s ⊗ₜ[ℤ] x := by
  rw [tensorToBurnsideLoc_tmul, map_mul, locEmbeddingRat_zLocToBurnsideLoc,
    locEmbeddingRat_algebraMap, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The rational sum $\tilde{e}_o = \sum_{\bar{\mathcal{S}}'^{\to}_p = o} e^G_{\bar{\mathcal{S}}'}$
in $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ associated to a prime $p$ and slice orbit
$o \in [\Pi_n(G)]$. -/
noncomputable def tildeIdempotentRat (p : ℕ) (hp : p.Prime) (o : SliceOrbit n G) :
    ℚ ⊗[ℤ] SimplicialBurnside n G := by
  classical
  let _ : Fintype (SliceOrbit n G) := Fintype.ofFinite _
  exact ∑ o' ∈ Finset.univ.filter (fun o' : SliceOrbit n G ↦ sliceArrowPrime p hp o'.out = o),
    (ghostMapRatAlgEquiv n G).symm (Pi.single o' 1)

theorem ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq (p : ℕ) (hp : p.Prime)
    {o o' : SliceOrbit n G} (h : sliceArrowPrime p hp o'.out = o) :
    ghostMapRatAlgEquiv n G (tildeIdempotentRat p hp o) o' = 1 := by
  classical
  dsimp only [tildeIdempotentRat]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single o'
    (fun a _ hne ↦ by simp [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hne.symm])
    (fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim),
    AlgEquiv.apply_symm_apply, Pi.single_eq_same]

theorem ghostMapRatAlgEquiv_tildeIdempotentRat_of_ne (p : ℕ) (hp : p.Prime)
    {o o' : SliceOrbit n G} (h : sliceArrowPrime p hp o'.out ≠ o) :
    ghostMapRatAlgEquiv n G (tildeIdempotentRat p hp o) o' = 0 := by
  classical
  dsimp only [tildeIdempotentRat]; rw [map_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ by
    have hne : a ≠ o' := fun haeq ↦ h (haeq ▸ (Finset.mem_filter.mp ha).2)
    rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hne.symm]

@[simp]
theorem ghostMapRatAlgEquiv_tildeIdempotentRat
    (p : ℕ) (hp : p.Prime) (o o' : SliceOrbit n G) :
    ghostMapRatAlgEquiv n G (tildeIdempotentRat p hp o) o' =
      @ite ℚ (sliceArrowPrime p hp o'.out = o) (Classical.propDecidable _) 1 0 := by
  by_cases h : sliceArrowPrime p hp o'.out = o
  · simp [h, ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq p hp h]
  · simp [h, ghostMapRatAlgEquiv_tildeIdempotentRat_of_ne p hp h]

theorem isIdempotentElem_tildeIdempotentRat (p : ℕ) (hp : p.Prime) (o : SliceOrbit n G) :
    IsIdempotentElem (tildeIdempotentRat p hp o) := by
  classical
  apply (ghostMapRatAlgEquiv n G).injective; ext o'
  rw [map_mul, Pi.mul_apply, ghostMapRatAlgEquiv_tildeIdempotentRat]; split_ifs <;> simp

private noncomputable def cLocToRat (p : ℕ) [Fact p.Prime] :
    (ZLoc p ⊗[ℤ] (SliceOrbit n G → ℤ)) →ₗ[ℤ] (SliceOrbit n G → ℚ) :=
  TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun f o ↦ zLocToRat p s * (f o : ℚ)
          map_add' := fun f g ↦ by ext o; simp [mul_add]
          map_smul' := fun z f ↦ by ext o; simp [zsmul_eq_mul]; ring }
      map_add' := fun s₁ s₂ ↦ by ext f o; simp [map_add, add_mul]
      map_smul' := fun z s ↦ by ext f o; simp [zsmul_eq_mul]; ring }

omit [Finite G] in
private lemma cLocToRat_tmul (p : ℕ) [Fact p.Prime] (s : ZLoc p) (f : SliceOrbit n G → ℤ)
    (o : SliceOrbit n G) : cLocToRat p (s ⊗ₜ[ℤ] f) o = zLocToRat p s * (f o : ℚ) := by rfl

private lemma cLocToRat_ghostMapAtPrime (p : ℕ) [Fact p.Prime]
    (z : ZLoc p ⊗[ℤ] SimplicialBurnside n G) :
    cLocToRat p (ghostMapAtPrime p n G z) =
      ghostMapRatAlgEquiv n G (locEmbeddingRat p n G (tensorToBurnsideLoc p z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    ext o
    rw [ghostMapAtPrime_tmul, cLocToRat_tmul, locEmbeddingRat_tensorToBurnsideLoc_tmul,
      ghostMapRatAlgEquiv_apply, ghostMapRatAlgHom_tmul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma weylOrbitSlice_eq_mulSubgroupSlice_pGroup {p : ℕ} (hp : p.Prime)
    (o : SliceOrbit n G) (w : (weylSylow p o : Subgroup (SliceWeylGroup o.out))) :
    ∃ (P : Subgroup G), IsPGroup p P ∧
      ∃ hPN : P ≤ sliceNormalizer o.out, weylOrbitSlice w.1 = mulSubgroupSlice hPN := by
  have : Fact p.Prime := ⟨hp⟩
  let r : sliceNormalizer o.out := Quotient.out w.1
  have hrq : (QuotientGroup.mk r : SliceWeylGroup o.out) = w.1 := Quotient.out_eq w.1
  obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf).mp (weylSylow p o).isPGroup ⟨w.1, w.2⟩
  have hordw : orderOf w.1 = p ^ m := by simpa [Subgroup.orderOf_coe] using hm
  have : Finite (sliceNormalizer o.out) := Subtype.finite
  let a := multiplicity p (orderOf r)
  let b := (orderOf r).divMaxPow p
  have hcop : Nat.Coprime b (p ^ m) := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_divMaxPow hp.one_lt (orderOf_pos r).ne')).symm.pow_right m
  let u : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime b hcop
  let c : ℕ := (u⁻¹ : (ZMod (p ^ m))ˣ).val.val
  have hbc : b * c ≡ 1 [MOD p ^ m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← ZMod.coe_unitOfCoprime b hcop,
      ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Nat.cast_one]
  let r' : sliceNormalizer o.out := r ^ (b * c)
  have hr'q : (QuotientGroup.mk r' : SliceWeylGroup o.out) = w.1 := by
    have hpow : (QuotientGroup.mk r' : SliceWeylGroup o.out) = w.1 ^ (b * c) := hrq ▸ rfl
    rw [hpow]; conv_rhs => rw [← pow_one w.1]
    rw [pow_eq_pow_iff_modEq, hordw]; exact hbc
  have hr'ord : r' ^ (p ^ a) = 1 := by
    change (r ^ (b * c)) ^ (p ^ a) = 1
    rw [← pow_mul, mul_assoc b c (p ^ a), mul_comm c (p ^ a), ← mul_assoc, mul_comm b (p ^ a),
      Nat.pow_multiplicity_mul_divMaxPow p (orderOf r), pow_mul, pow_orderOf_eq_one, one_pow]
  let P : Subgroup G := Subgroup.closure {(r'.1 : G)}
  have hP : IsPGroup p P := fun ⟨y, hy⟩ ↦ ⟨a, Subtype.ext <| by
    obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp hy
    change ((r'.1 : G) ^ k) ^ (p ^ a : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm k (p ^ a : ℕ), zpow_mul, zpow_natCast,
      show (r'.1 : G) ^ (p ^ a) = 1 from congrArg Subtype.val hr'ord, one_zpow]⟩
  refine ⟨P, hP, (Subgroup.closure_le (sliceNormalizer o.out)).mpr (Set.singleton_subset_iff.mpr
    r'.2), ?_⟩
  rw [← hr'q]; exact DFunLike.ext _ _ fun i ↦ by rw [weylOrbitSlice_mk, mulSubgroupSlice_apply]

private lemma sliceArrowPrime_weylOrbitSlice {p : ℕ} (hp : p.Prime) (o : SliceOrbit n G)
    (w : (weylSylow p o : Subgroup (SliceWeylGroup o.out))) :
    sliceArrowPrime p hp (weylOrbitSlice w.1) = sliceArrowPrime p hp o.out := by
  obtain ⟨P, hP, hPN, heq⟩ := weylOrbitSlice_eq_mulSubgroupSlice_pGroup hp o w
  rw [sliceArrowPrime_eq_iff]
  refine ⟨?_, isPrimeCoprimeSlice_sliceArrowPrime p hp o.out⟩
  rw [← slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime p hp o.out]
  ext x; rw [mem_slicePrimeIdeal_iff, mem_slicePrimeIdeal_iff]
  suffices h : ∀ y : SimplicialBurnside n G, (simplexMarkRingHom o.out y : ZMod p) =
      (simplexMarkRingHom (weylOrbitSlice w.1) y : ZMod p) by rw [h x]
  intro y; induction y using SimplicialBurnside.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pi_mem X =>
    simp only [simplexMarkRingHom_pi, Int.cast_natCast, heq]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (simplexMark_modEq_mulSubgroupSlice hp hP hPN X)

private noncomputable def indSlice (p : ℕ) (hp : p.Prime) (o : SliceOrbit n G) :
    SliceOrbit n G → ℤ := by
  classical
  exact fun o' ↦ if sliceArrowPrime p hp o'.out = o then 1 else 0

private lemma obsMapAtPrime_indSlice_eq_zero (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    obsMapAtPrime p n G ((1 : ZLoc p) ⊗ₜ[ℤ] indSlice p hp.out o) = 0 := by
  classical
  ext o₁
  rw [obsMapAtPrime_tmul, one_smul, Pi.zero_apply]
  have hterm : ∀ w : (weylSylow p o₁ : Subgroup (SliceWeylGroup o₁.out)),
      ((indSlice p hp.out o (SliceOrbit.mk (weylOrbitSlice w.1)) : ℤ) :
        ZMod (Nat.card (weylSylow p o₁ : Subgroup (SliceWeylGroup o₁.out)))) =
      ((indSlice p hp.out o o₁ : ℤ) :
        ZMod (Nat.card (weylSylow p o₁ : Subgroup (SliceWeylGroup o₁.out)))) := fun w ↦ by
    dsimp only [indSlice]
    have hconj : IsConjSlice (SliceOrbit.mk (weylOrbitSlice w.1)).out (weylOrbitSlice w.1) :=
      SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)
    rw [sliceArrowPrime_eq_of_isConjSlice hp.out hconj, sliceArrowPrime_weylOrbitSlice]
  let _ : Fintype (weylSylow p o₁ : Subgroup (SliceWeylGroup o₁.out)) := Fintype.ofFinite _
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The primitive idempotent $\tilde{e}_o \in (B_n(G))_{(p)}$ lifting $\tilde{e}_o \in
\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ along `locEmbeddingRat`. -/
noncomputable def locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    SimplicialBurnsideAtPrime p n G :=
  tensorToBurnsideLoc p ((exact_ghostMapAtPrime_obsMapAtPrime p).2.1.ge
    (LinearMap.mem_ker.mpr (obsMapAtPrime_indSlice_eq_zero p o))).choose

theorem locEmbeddingRat_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    locEmbeddingRat p n G (locPrimitiveIdempotent p o) = tildeIdempotentRat p hp.out o := by
  classical
  let hspec := ((exact_ghostMapAtPrime_obsMapAtPrime (n := n) (G := G) p).2.1.ge
    (LinearMap.mem_ker.mpr (obsMapAtPrime_indSlice_eq_zero p o))).choose_spec
  apply (ghostMapRatAlgEquiv n G).injective
  rw [locPrimitiveIdempotent, ← cLocToRat_ghostMapAtPrime p, hspec]
  ext o'; rw [cLocToRat_tmul, map_one, one_mul, ghostMapRatAlgEquiv_tildeIdempotentRat]
  dsimp only [indSlice]; split_ifs <;> simp

theorem exists_unique_eq_tildeIdempotentRat (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    ∃! e : SimplicialBurnsideAtPrime p n G,
      IsIdempotentElem e ∧ locEmbeddingRat p n G e = tildeIdempotentRat p hp.out o := by
  refine ⟨locPrimitiveIdempotent p o, ⟨?_, locEmbeddingRat_locPrimitiveIdempotent p o⟩,
    fun e ⟨_, he⟩ ↦ locEmbeddingRat_injective p n G
      (he.trans (locEmbeddingRat_locPrimitiveIdempotent p o).symm)⟩
  apply locEmbeddingRat_injective p n G
  rw [map_mul, locEmbeddingRat_locPrimitiveIdempotent]
  exact (isIdempotentElem_tildeIdempotentRat p hp.out o).eq

theorem isIdempotentElem_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    IsIdempotentElem (locPrimitiveIdempotent p o) :=
  (exists_unique_eq_tildeIdempotentRat p o).exists.choose_spec.1 |> fun _ ↦ by
    apply locEmbeddingRat_injective p n G; rw [map_mul, locEmbeddingRat_locPrimitiveIdempotent]
    exact (isIdempotentElem_tildeIdempotentRat p hp.out o).eq

theorem locPrimitiveIdempotent_ne_zero {p : ℕ} [hp : Fact p.Prime] {o : SliceOrbit n G}
    (ho : IsPrimeCoprimeSlice p o.out) : locPrimitiveIdempotent p o ≠ 0 := fun h0 ↦ by
  have hrat := congrArg (fun z ↦ ghostMapRatAlgEquiv n G (locEmbeddingRat p n G z) o) h0
  rw [locEmbeddingRat_locPrimitiveIdempotent, map_zero, map_zero,
    ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq p hp.out
      (sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp.out ho)] at hrat
  exact one_ne_zero hrat

theorem locPrimitiveIdempotent_mul_eq_zero {p : ℕ} [hp : Fact p.Prime] {o₁ o₂ : SliceOrbit n G}
    (hne : o₁ ≠ o₂) : locPrimitiveIdempotent p o₁ * locPrimitiveIdempotent p o₂ = 0 := by
  classical
  apply locEmbeddingRat_injective p n G; apply (ghostMapRatAlgEquiv n G).injective; ext o'
  rw [map_mul, map_mul, locEmbeddingRat_locPrimitiveIdempotent,
    locEmbeddingRat_locPrimitiveIdempotent, Pi.mul_apply, ghostMapRatAlgEquiv_tildeIdempotentRat,
    ghostMapRatAlgEquiv_tildeIdempotentRat, map_zero, map_zero, Pi.zero_apply]
  by_cases h1 : sliceArrowPrime p hp.out o'.out = o₁ <;> simp [h1, hne]

theorem sum_locPrimitiveIdempotent_eq_one (p : ℕ) [hp : Fact p.Prime] :
    let _ : Fintype { o : SliceOrbit n G // IsPrimeCoprimeSlice p o.out } := Fintype.ofFinite _
    (∑ o : { o : SliceOrbit n G // IsPrimeCoprimeSlice p o.out },
      locPrimitiveIdempotent p o.1) = 1 := by
  classical
  intro _
  apply locEmbeddingRat_injective p n G; apply (ghostMapRatAlgEquiv n G).injective; ext o'
  rw [map_sum, map_sum, Finset.sum_apply, map_one, map_one, Pi.one_apply]
  let target : { o : SliceOrbit n G // IsPrimeCoprimeSlice p o.out } :=
    ⟨sliceArrowPrime p hp.out o'.out, isPrimeCoprimeSlice_sliceArrowPrime p hp.out o'.out⟩
  rw [Finset.sum_eq_single target
    (fun o _ hne ↦ by
      rw [locEmbeddingRat_locPrimitiveIdempotent, ghostMapRatAlgEquiv_tildeIdempotentRat_of_ne]
      exact fun h ↦ hne (Subtype.ext h.symm))
    (fun h ↦ (h (Finset.mem_univ target)).elim),
    locEmbeddingRat_locPrimitiveIdempotent, ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq _ _ rfl]

private noncomputable def evalRatAtOrbit (p : ℕ) [Fact p.Prime] (o : SliceOrbit n G) :
    BurnsideLoc p n G →+* ℚ :=
  (simplexMarkOrbitRatAlgHom o).toRingHom.comp (locEmbeddingRat p n G).toRingHom

private lemma evalRatAtOrbit_algebraMap (p : ℕ) [Fact p.Prime] (o : SliceOrbit n G)
    (x : SimplicialBurnside n G) :
    evalRatAtOrbit p o (algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) x) =
      (simplexMarkOrbitRingHom o x : ℚ) := by simp [evalRatAtOrbit]

private lemma ker_evalRatAtOrbit (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    RingHom.ker (evalRatAtOrbit p o) = locSlicePrimeIdeal p o.out 0 := by
  apply le_antisymm
  · intro y hy; rw [RingHom.mem_ker] at hy
    let M := Algebra.algebraMapSubmonoid (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl
    obtain ⟨x, m, hy_eq⟩ := IsLocalization.exists_mk'_eq M y
    have hmul : algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) m.1 * y =
        algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) x := by
      rw [← hy_eq, mul_comm]; exact IsLocalization.mk'_spec (BurnsideLoc p n G) x m
    have hxz : evalRatAtOrbit p o (algebraMap _ (BurnsideLoc p n G) x) = 0 := by
      rw [← hmul, map_mul, hy, mul_zero]
    rw [evalRatAtOrbit_algebraMap, Int.cast_eq_zero] at hxz
    have hxmem : x ∈ slicePrimeIdeal o.out 0 := by
      rw [mem_slicePrimeIdeal_iff, ← simplexMarkOrbitRingHom_def, hxz, Int.cast_zero]
    rw [locSlicePrimeIdeal_def]
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (BurnsideLoc p n G) m)).mp
      (hmul ▸ Ideal.mem_map_of_mem _ hxmem)
  · rw [locSlicePrimeIdeal_def, Ideal.map_le_iff_le_comap]; intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, evalRatAtOrbit_algebraMap]
    rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff] at hx
    rw [simplexMarkOrbitRingHom_def, hx, Int.cast_zero]

private lemma simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv (o : SliceOrbit n G)
    (z : ℚ ⊗[ℤ] SimplicialBurnside n G) :
    simplexMarkOrbitRatAlgHom o z = ghostMapRatAlgEquiv n G z o := by
  induction z using TensorProduct.inductionOn with
  | tmul q x =>
    rw [simplexMarkOrbitRatAlgHom_tmul, ghostMapRatAlgEquiv_apply, ghostMapRatAlgHom_tmul,
      ghostMap_apply]
  | add _ _ hx hy => simp only [map_add, hx, hy, Pi.add_apply]

/-- Characterization of minimal primes containing $1 - \tilde{e}_o$:
$1 - \tilde{e}_o \in \mathbb{Z}_{(p)} I_{o', 0}$ if and only if $o'^{\to}_p = o$. -/
theorem one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_zero_iff (p : ℕ) [hp : Fact p.Prime]
    (o o' : SliceOrbit n G) :
    1 - locPrimitiveIdempotent p o ∈ locSlicePrimeIdeal p o'.out 0 ↔
      sliceArrowPrime p hp.out o'.out = o := by
  rw [← ker_evalRatAtOrbit p o', RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  change 1 = simplexMarkOrbitRatAlgHom o' (locEmbeddingRat p n G (locPrimitiveIdempotent p o)) ↔ _
  rw [locEmbeddingRat_locPrimitiveIdempotent, simplexMarkOrbitRatAlgHom_eq_ghostMapRatAlgEquiv]
  by_cases h : sliceArrowPrime p hp.out o'.out = o
  · simp [h, ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq p hp.out h]
  · simp [h, ghostMapRatAlgEquiv_tildeIdempotentRat_of_ne p hp.out h]

theorem one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_prime_iff (p : ℕ) [hp : Fact p.Prime]
    (o : SliceOrbit n G) (S : Slice n G) :
    1 - locPrimitiveIdempotent p o ∈ locSlicePrimeIdeal p S p ↔
      sliceArrowPrime p hp.out S = o := by
  have hsub : locSlicePrimeIdeal p (sliceArrowPrime p hp.out S).out 0 ≤
      locSlicePrimeIdeal p S p := by
    rw [locSlicePrimeIdeal_eq_sliceArrowPrime p S]
    refine (locSlicePrimeIdeal_le_iff p (.inl rfl) (.inr rfl) (isAdmissiblePrimePair_zero _)
      ((isAdmissiblePrimePair_prime_iff hp.out).mpr
        (isPrimeCoprimeSlice_sliceArrowPrime p hp.out S))).mpr (Or.inr ⟨rfl, rfl, ?_⟩)
    rw [sliceOrbit_mk_out]
    exact sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp.out
      (isPrimeCoprimeSlice_sliceArrowPrime p hp.out S)
  have hmem_of : ∀ {e}, sliceArrowPrime p hp.out S = e →
      1 - locPrimitiveIdempotent p e ∈ locSlicePrimeIdeal p S p := by
    intro e he; rw [← he]
    exact hsub ((one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_zero_iff p _ _).mpr
      (sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp.out
        (isPrimeCoprimeSlice_sliceArrowPrime p hp.out S)))
  have hnot_top : ∀ {e}, 1 - e ∈ locSlicePrimeIdeal p S p →
      e ∈ locSlicePrimeIdeal p S p → False := fun h1 h2 ↦
    (isMaximal_locSlicePrimeIdeal p S).ne_top (Ideal.eq_top_of_isUnit_mem _
      (sub_add_cancel (1 : BurnsideLoc p n G) _ ▸ (locSlicePrimeIdeal p S p).add_mem h1 h2)
      isUnit_one)
  refine ⟨fun hmem ↦ ?_, hmem_of⟩
  by_contra hne
  let o₁ := sliceArrowPrime p hp.out S
  have he₁_not : locPrimitiveIdempotent p o₁ ∉ locSlicePrimeIdeal p S p :=
    fun he₁ ↦ hnot_top (hmem_of rfl) he₁
  have hmul : locPrimitiveIdempotent p o * locPrimitiveIdempotent p o₁ = 0 :=
    locPrimitiveIdempotent_mul_eq_zero fun h ↦ hne h.symm
  have he_mem := ((isMaximal_locSlicePrimeIdeal p S).isPrime.mem_or_mem
    (hmul ▸ (locSlicePrimeIdeal p S p).zero_mem)).resolve_right he₁_not
  exact hnot_top hmem he_mem

/-- For an idempotent element $e$ of a commutative ring $R$, a prime ideal $Q \in \mathrm{Spec}\,R$
belongs to $D(e)$ if and only if $1 - e \in Q$. -/
theorem mem_basicOpen_iff_one_sub_mem {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (Q : PrimeSpectrum R) :
    Q ∈ PrimeSpectrum.basicOpen e ↔ 1 - e ∈ Q.asIdeal := by
  rw [PrimeSpectrum.mem_basicOpen]
  refine ⟨fun henot ↦ ?_, fun h1e hemem ↦ Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    (sub_add_cancel (1 : R) e ▸ Q.asIdeal.add_mem h1e hemem) isUnit_one)⟩
  have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  exact (Q.isPrime.mem_or_mem (hmul ▸ Q.asIdeal.zero_mem)).resolve_left henot

/-- In any commutative ring $R$, if $e$ is a primitive idempotent, then the basic open set $D(e)$
is preconnected, and hence any connected component meeting $D(e)$ equals
$\{Q \in \mathrm{Spec}\,R \mid 1 - e \in Q\}$. -/
theorem connectedComponent_eq_basicOpen_of_isPrimitive {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (hprim : ∀ v : R, IsIdempotentElem v → v * e = v → v = 0 ∨ v = e)
    {Q₀ : PrimeSpectrum R} (hQ₀ : 1 - e ∈ Q₀.asIdeal) :
    (connectedComponent Q₀ : Set (PrimeSpectrum R)) =
      { Q : PrimeSpectrum R | 1 - e ∈ Q.asIdeal } := by
  let b : Set (PrimeSpectrum R) := PrimeSpectrum.basicOpen e
  have hbcl : IsClopen b := PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  have hbpre : IsPreconnected b := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hbcl.isClosed]
    intro u v hu hv hb hdisj
    have hbu_clopen : IsClopen (b ∩ u) := by
      refine ⟨hbcl.isClosed.inter hu, ?_⟩
      have heq : b ∩ u = b ∩ vᶜ := by
        ext x; refine ⟨fun ⟨hxb, hxu⟩ ↦ ⟨hxb, fun hxv ↦ hdisj.notMem_of_mem_left hxu hxv⟩,
          fun ⟨hxb, hxn⟩ ↦ ⟨hxb, (hb hxb).resolve_right hxn⟩⟩
      rw [heq]; exact hbcl.isOpen.inter hv.isOpen_compl
    obtain ⟨f, hf, hbf⟩ := PrimeSpectrum.isClopen_iff.mp hbu_clopen
    have hfe_idem : IsIdempotentElem (f * e) := by
      rw [isIdempotentElem_iff, mul_mul_mul_comm, hf.eq, he.eq]
    have hfe_sub : (f * e) * e = f * e := by rw [mul_assoc, he.eq]
    have hbfe : (PrimeSpectrum.basicOpen (f * e) : Set (PrimeSpectrum R)) = b ∩ u := by
      rw [PrimeSpectrum.basicOpen_mul, TopologicalSpace.Opens.coe_inf, ← hbf]
      exact Set.inter_eq_left.mpr Set.inter_subset_left
    rcases hprim (f * e) hfe_idem hfe_sub with h0 | heq
    · right; intro x hxb
      have hxnot : x ∉ b ∩ u := by
        rw [← hbfe, h0]; simp
      exact (hb hxb).resolve_left fun hxu ↦ hxnot ⟨hxb, hxu⟩
    · left
      have hsub : b ⊆ b ∩ u := by rw [← hbfe, heq]
      exact hsub.trans Set.inter_subset_right
  have hQ₀b : Q₀ ∈ b := (mem_basicOpen_iff_one_sub_mem he Q₀).mpr hQ₀
  have hset : (connectedComponent Q₀ : Set (PrimeSpectrum R)) = b :=
    Set.Subset.antisymm (hbcl.connectedComponent_subset hQ₀b)
      (hbpre.subset_connectedComponent hQ₀b)
  rw [hset]; ext Q; exact mem_basicOpen_iff_one_sub_mem he Q

private lemma mem_basicOpen_locPrimitiveIdempotent_iff (p : ℕ) [hp : Fact p.Prime]
    (o : SliceOrbit n G) (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G))
    {S : Slice n G} {q : ℕ} (hq : q = 0 ∨ q = p) (hQ : Q.asIdeal = locSlicePrimeIdeal p S q) :
    Q ∈ PrimeSpectrum.basicOpen (locPrimitiveIdempotent p o) ↔
      sliceArrowPrime p hp.out S = o := by
  rw [mem_basicOpen_iff_one_sub_mem (isIdempotentElem_locPrimitiveIdempotent p o), hQ]
  rcases hq with rfl | hq
  · have hconj : IsConjSlice S (SliceOrbit.mk S).out :=
      isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq (SliceOrbit.mk S)))
    rw [locSlicePrimeIdeal_eq_of_isConjSlice p hconj 0,
      one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_zero_iff,
      sliceArrowPrime_eq_of_isConjSlice hp.out (isConjSlice_symm hconj)]
  · rw [hq]; exact one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_prime_iff p o S

private noncomputable def locMaximalPoint (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    PrimeSpectrum (SimplicialBurnsideAtPrime p n G) :=
  ⟨locSlicePrimeIdeal p o.out p, isPrime_locSlicePrimeIdeal p o.out (.inr rfl)⟩

private lemma specializes_locMaximalPoint (p : ℕ) [hp : Fact p.Prime]
    (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G))
    {S : Slice n G} {q : ℕ} (hq : q = 0 ∨ q = p) (hadm : IsAdmissiblePrimePair S q)
    (hQ : Q.asIdeal = locSlicePrimeIdeal p S q) :
    Q ⤳ locMaximalPoint p (sliceArrowPrime p hp.out S) := by
  rw [← PrimeSpectrum.le_iff_specializes]
  change Q.asIdeal ≤ locSlicePrimeIdeal p (sliceArrowPrime p hp.out S).out p
  rw [hQ]
  have hadm' : IsAdmissiblePrimePair (sliceArrowPrime p hp.out S).out p :=
    (isAdmissiblePrimePair_prime_iff hp.out).mpr (isPrimeCoprimeSlice_sliceArrowPrime p hp.out S)
  refine (locSlicePrimeIdeal_le_iff p hq (.inr rfl) hadm hadm').mpr ?_
  rcases hq with rfl | hq
  · refine Or.inr ⟨rfl, rfl, ?_⟩; rw [sliceOrbit_mk_out]
  · rw [hq] at hadm ⊢
    exact Or.inl ⟨rfl, SliceOrbit.mk_eq_mk_iff.mp ((sliceArrowPrime_eq_mk_of_isPrimeCoprimeSlice
      hp.out ((isAdmissiblePrimePair_prime_iff hp.out).mp hadm)).symm.trans
      (sliceOrbit_mk_out _).symm)⟩

private lemma connectedComponent_eq_locMaximalPoint_of_ideal (p : ℕ) [hp : Fact p.Prime]
    (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G))
    {S : Slice n G} {q : ℕ} (hq : q = 0 ∨ q = p) (hQ : Q.asIdeal = locSlicePrimeIdeal p S q) :
    connectedComponent Q = connectedComponent (locMaximalPoint p (sliceArrowPrime p hp.out S)) := by
  obtain ⟨T, r, hr, hadm, hT, _⟩ := primeSpectrum_loc_eq_slicePrimeIdeal p Q
  have hmemQ : Q ∈ PrimeSpectrum.basicOpen
      (locPrimitiveIdempotent p (sliceArrowPrime p hp.out S)) :=
    (mem_basicOpen_locPrimitiveIdempotent_iff p _ Q hq hQ).mpr rfl
  rw [← (mem_basicOpen_locPrimitiveIdempotent_iff p _ Q hr hT).mp hmemQ]
  exact connectedComponent_eq <|
    (isClosed_connectedComponent.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr mem_connectedComponent))
      (specializes_iff_mem_closure.mp (specializes_locMaximalPoint p Q hr hadm hT))

/-- Two prime ideals $Q_1, Q_2 \in \mathrm{Spec}((B_n(G))_{(p)})$ lying over
$I_{\bar{\mathcal{S}}_1, q_1}$ and $I_{\bar{\mathcal{S}}_2, q_2}$ ($q_1, q_2 \in \{0, p\}$) lie
in the same connected component of $\mathrm{Spec}((B_n(G))_{(p)})$ if and only if
$\bar{\mathcal{S}}_1^{\to}_p = \bar{\mathcal{S}}_2^{\to}_p$. -/
theorem connectedComponent_loc_eq_iff (p : ℕ) [hp : Fact p.Prime]
    {Q₁ Q₂ : PrimeSpectrum (SimplicialBurnsideAtPrime p n G)}
    {S₁ S₂ : Slice n G} {q₁ q₂ : ℕ} (hq₁ : q₁ = 0 ∨ q₁ = p) (hq₂ : q₂ = 0 ∨ q₂ = p)
    (h₁ : (PrimeSpectrum.comap
      (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G)) Q₁).asIdeal =
      slicePrimeIdeal S₁ q₁)
    (h₂ : (PrimeSpectrum.comap
      (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G)) Q₂).asIdeal =
      slicePrimeIdeal S₂ q₂) :
    connectedComponent Q₁ = connectedComponent Q₂ ↔
      sliceArrowPrime p hp.out S₁ = sliceArrowPrime p hp.out S₂ := by
  let M := Algebra.algebraMapSubmonoid (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl
  have hQ₁ : Q₁.asIdeal = locSlicePrimeIdeal p S₁ q₁ := by
    rw [locSlicePrimeIdeal_def, ← h₁]
    exact (IsLocalization.map_under M (BurnsideLoc p n G) Q₁.asIdeal).symm
  have hQ₂ : Q₂.asIdeal = locSlicePrimeIdeal p S₂ q₂ := by
    rw [locSlicePrimeIdeal_def, ← h₂]
    exact (IsLocalization.map_under M (BurnsideLoc p n G) Q₂.asIdeal).symm
  constructor
  · intro hcc; let o := sliceArrowPrime p hp.out S₁
    have hcl : IsClopen (PrimeSpectrum.basicOpen (locPrimitiveIdempotent p o) :
        Set (PrimeSpectrum (BurnsideLoc p n G))) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨_, isIdempotentElem_locPrimitiveIdempotent p o, rfl⟩
    have hQ₁_mem := (mem_basicOpen_locPrimitiveIdempotent_iff p o Q₁ hq₁ hQ₁).mpr rfl
    have hQ₂_mem :=
      hcl.connectedComponent_subset hQ₁_mem (by rw [hcc]; exact mem_connectedComponent)
    exact ((mem_basicOpen_locPrimitiveIdempotent_iff p o Q₂ hq₂ hQ₂).mp hQ₂_mem).symm
  · intro har
    rw [connectedComponent_eq_locMaximalPoint_of_ideal p Q₁ hq₁ hQ₁, har,
      ← connectedComponent_eq_locMaximalPoint_of_ideal p Q₂ hq₂ hQ₂]

theorem mem_connectedComponent_locSlicePrimeIdeal_iff (p : ℕ) [hp : Fact p.Prime]
    {o : SliceOrbit n G} (ho : IsPrimeCoprimeSlice p o.out)
    (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G)) :
    Q ∈ connectedComponent (⟨locSlicePrimeIdeal p o.out p,
      isPrime_locSlicePrimeIdeal p o.out (.inr rfl)⟩ :
        PrimeSpectrum (SimplicialBurnsideAtPrime p n G)) ↔
      Q.asIdeal = locSlicePrimeIdeal p o.out p ∨
        ∃ o' : SliceOrbit n G, sliceArrowPrime p hp.out o'.out = o ∧
          Q.asIdeal = locSlicePrimeIdeal p o'.out 0 := by
  let M : PrimeSpectrum (BurnsideLoc p n G) :=
    ⟨locSlicePrimeIdeal p o.out p, isPrime_locSlicePrimeIdeal p o.out (.inr rfl)⟩
  have hM : (PrimeSpectrum.comap
      (algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G)) M).asIdeal =
      slicePrimeIdeal o.out p := comap_locSlicePrimeIdeal p o.out (.inr rfl)
  have haro : sliceArrowPrime p hp.out o.out = o :=
    sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp.out ho
  constructor
  · intro hmem
    obtain ⟨S, q, hq, _, hQ, hQ₀⟩ := primeSpectrum_loc_eq_slicePrimeIdeal p Q
    have har : sliceArrowPrime p hp.out S = o := by
      simpa [haro] using (connectedComponent_loc_eq_iff p hq (.inr rfl) hQ₀ hM).mp
        (connectedComponent_eq hmem).symm
    rcases hq with rfl | hq
    · have hconj : IsConjSlice (SliceOrbit.mk S).out S :=
        SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)
      exact Or.inr ⟨SliceOrbit.mk S,
        (sliceArrowPrime_eq_of_isConjSlice hp.out hconj).trans har,
        hQ.trans (locSlicePrimeIdeal_eq_of_isConjSlice p (isConjSlice_symm hconj) 0)⟩
    · rw [hq] at hQ
      exact Or.inl (hQ.trans ((locSlicePrimeIdeal_eq_sliceArrowPrime p S).trans (by rw [har])))
  · rintro (hQ | ⟨o', har', hQ⟩)
    · have hQM : Q = M := PrimeSpectrum.ext hQ; rw [hQM]; exact mem_connectedComponent
    · have hQ₀ : (PrimeSpectrum.comap
          (algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G)) Q).asIdeal =
          slicePrimeIdeal o'.out 0 := by
        change Q.asIdeal.comap _ = _; rw [hQ, comap_locSlicePrimeIdeal p o'.out (.inl rfl)]
      rw [← (connectedComponent_loc_eq_iff p (.inl rfl) (.inr rfl) hQ₀ hM).mpr
        (har'.trans haro.symm)]
      exact mem_connectedComponent

private lemma isIdempotentElem_sum_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime]
    (s : Finset (SliceOrbit n G)) :
    IsIdempotentElem (∑ o ∈ s, locPrimitiveIdempotent p o) := by
  classical
  apply locEmbeddingRat_injective p n G; apply (ghostMapRatAlgEquiv n G).injective; ext o'
  have heval : ∑ o ∈ s, ghostMapRatAlgEquiv n G
      (locEmbeddingRat p n G (locPrimitiveIdempotent p o)) o' =
      if sliceArrowPrime p hp.out o'.out ∈ s then 1 else 0 := by
    by_cases hm : sliceArrowPrime p hp.out o'.out ∈ s
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single (sliceArrowPrime p hp.out o'.out)
        (fun o _ hne ↦ by
          rw [locEmbeddingRat_locPrimitiveIdempotent,
            ghostMapRatAlgEquiv_tildeIdempotentRat_of_ne p hp.out (fun h ↦ hne h.symm)])
        (fun hnot ↦ (hnot hm).elim), locEmbeddingRat_locPrimitiveIdempotent,
        ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq p hp.out rfl]
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun o ho ↦ by
        rw [locEmbeddingRat_locPrimitiveIdempotent,
          ghostMapRatAlgEquiv_tildeIdempotentRat_of_ne p hp.out (fun h ↦ hm (h ▸ ho))]
  rw [map_mul, map_mul, Pi.mul_apply, map_sum, map_sum, Finset.sum_apply, heval]
  split_ifs <;> simp

private lemma mem_basicOpen_sum_locPrimitiveIdempotent_iff (p : ℕ) [hp : Fact p.Prime]
    (s : Finset (SliceOrbit n G)) (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G))
    {S : Slice n G} {q : ℕ} (hq : q = 0 ∨ q = p) (hQ : Q.asIdeal = locSlicePrimeIdeal p S q) :
    Q ∈ PrimeSpectrum.basicOpen (∑ o ∈ s, locPrimitiveIdempotent p o) ↔
      sliceArrowPrime p hp.out S ∈ s := by
  rw [PrimeSpectrum.mem_basicOpen]; constructor
  · intro hnot; by_contra har_not; apply hnot; refine Submodule.sum_mem _ fun o ho ↦ ?_
    by_contra ho_not
    have heq := (mem_basicOpen_locPrimitiveIdempotent_iff p o Q hq hQ).mp
      ((PrimeSpectrum.mem_basicOpen _ _).mpr ho_not)
    exact har_not (heq.symm ▸ ho)
  · intro hm hsum; let o₁ := sliceArrowPrime p hp.out S
    have hmul : locPrimitiveIdempotent p o₁ * ∑ o ∈ s, locPrimitiveIdempotent p o =
        locPrimitiveIdempotent p o₁ := by
      rw [Finset.mul_sum, Finset.sum_eq_single o₁
        (fun o _ hne ↦ locPrimitiveIdempotent_mul_eq_zero hne.symm) (fun h ↦ (h hm).elim)]
      exact (isIdempotentElem_locPrimitiveIdempotent p o₁).eq
    exact (PrimeSpectrum.mem_basicOpen _ _).mp
      ((mem_basicOpen_locPrimitiveIdempotent_iff p o₁ Q hq hQ).mpr rfl)
      (hmul ▸ Q.asIdeal.mul_mem_left _ hsum)

/-- Every idempotent element of $(B_n(G))_{(p)}$ is a finite sum of the primitive idempotents
$\tilde{e}_o$ indexed by $o \in [(\Pi_n(G))_{(p)}]$. -/
theorem exists_finset_eq_sum_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime]
    {u : SimplicialBurnsideAtPrime p n G} (hu : IsIdempotentElem u) :
    ∃ s : Finset (SliceOrbit n G), (∀ o ∈ s, IsPrimeCoprimeSlice p o.out) ∧
      u = ∑ o ∈ s, locPrimitiveIdempotent p o := by
  classical
  let _ : Fintype (SliceOrbit n G) := Fintype.ofFinite _
  let s : Finset (SliceOrbit n G) := Finset.univ.filter fun o ↦
    IsPrimeCoprimeSlice p o.out ∧ locMaximalPoint p o ∈ PrimeSpectrum.basicOpen u
  refine ⟨s, fun o ho ↦ (Finset.mem_filter.mp ho).2.1, ?_⟩
  have hcl : IsClopen (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum (BurnsideLoc p n G))) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨u, hu, rfl⟩
  refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem hu
    (isIdempotentElem_sum_locPrimitiveIdempotent p s) ?_
  ext Q; obtain ⟨S, q, hq, _, hQ, _⟩ := primeSpectrum_loc_eq_slicePrimeIdeal p Q
  have hcc := connectedComponent_eq_locMaximalPoint_of_ideal p Q hq hQ
  have hQ_iff : Q ∈ PrimeSpectrum.basicOpen u ↔
      locMaximalPoint p (sliceArrowPrime p hp.out S) ∈ PrimeSpectrum.basicOpen u :=
    ⟨fun hQu ↦ hcl.connectedComponent_subset hQu (hcc ▸ mem_connectedComponent),
     fun hMu ↦ hcl.connectedComponent_subset hMu (hcc.symm ▸ mem_connectedComponent)⟩
  change Q ∈ PrimeSpectrum.basicOpen u ↔ Q ∈ PrimeSpectrum.basicOpen _
  rw [hQ_iff, mem_basicOpen_sum_locPrimitiveIdempotent_iff p s Q hq hQ]
  exact ⟨fun hMu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isPrimeCoprimeSlice_sliceArrowPrime p hp.out S, hMu⟩,
    fun ho₁ ↦ (Finset.mem_filter.mp ho₁).2.2⟩

/-- Every primitive idempotent $\tilde{e}_o$ of $(B_n(G))_{(p)}$ is primitive: any idempotent
$u \in (B_n(G))_{(p)}$ with $u \tilde{e}_o = u$ satisfies $u = 0$ or $u = \tilde{e}_o$. -/
theorem isPrimitive_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime] {o : SliceOrbit n G}
    {u : SimplicialBurnsideAtPrime p n G}
    (hu : IsIdempotentElem u) (hle : u * locPrimitiveIdempotent p o = u) :
    u = 0 ∨ u = locPrimitiveIdempotent p o := by
  classical
  obtain ⟨s, _, rfl⟩ := exists_finset_eq_sum_locPrimitiveIdempotent p hu
  rw [← hle, Finset.sum_mul]
  by_cases ho : o ∈ s
  · right
    rw [Finset.sum_eq_single o (fun o' _ hne ↦ locPrimitiveIdempotent_mul_eq_zero hne)
      (fun h ↦ (h ho).elim), (isIdempotentElem_locPrimitiveIdempotent p o).eq]
  · left; exact Finset.sum_eq_zero fun o' ho' ↦
      locPrimitiveIdempotent_mul_eq_zero (fun h ↦ ho (h ▸ ho'))

/-- The rational element `tildeIdempotentRat p hp o` equals the sum of the rational primitive
idempotents `ratPrimitiveIdempotent o'` over all slice orbits $o' \in [\Pi_n(G)]$ satisfying
$o'^{\to}_p = o$. -/
theorem tildeIdempotentRat_eq_sum_ratPrimitiveIdempotent (p : ℕ) (hp : p.Prime)
    [DecidableEq (SliceOrbit n G)] (o : SliceOrbit n G) :
    tildeIdempotentRat p hp o =
      ∑ o' ∈ Finset.univ.filter (fun o' : SliceOrbit n G ↦ sliceArrowPrime p hp o'.out = o),
        ratPrimitiveIdempotent o' := by
  classical
  apply (ghostMapRatAlgEquiv n G).injective
  ext o''
  rw [ghostMapRatAlgEquiv_tildeIdempotentRat, map_sum, Finset.sum_apply]
  simp only [ghostMapRatAlgEquiv_ratPrimitiveIdempotent]
  by_cases h : sliceArrowPrime p hp o''.out = o
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single o''
      (fun a _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim)]
    simp
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
    have hne : o'' ≠ a := fun heq ↦ h (heq ▸ (Finset.mem_filter.mp ha).2)
    simp [hne]

/-- $\tilde{e}_o = 0$ in $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$ if and only if
$o \notin [(\Pi_n(G))_{(p)}]$. -/
theorem tildeIdempotentRat_eq_zero_iff (p : ℕ) (hp : p.Prime) (o : SliceOrbit n G) :
    tildeIdempotentRat p hp o = 0 ↔ ¬ IsPrimeCoprimeSlice p o.out := by
  classical
  constructor
  · intro h0 hcop
    have h1 := congrArg (fun z ↦ ghostMapRatAlgEquiv n G z o) h0
    rw [ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq p hp
        (sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp hcop), map_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  · intro hnot
    apply (ghostMapRatAlgEquiv n G).injective
    rw [map_zero]; ext o'
    rw [ghostMapRatAlgEquiv_tildeIdempotentRat, Pi.zero_apply, ite_eq_right_iff]
    intro heq
    exact (hnot (heq ▸ isPrimeCoprimeSlice_sliceArrowPrime p hp o'.out)).elim

/-- Distinct orbits in $[(\Pi_n(G))_{(p)}]$ yield distinct elements `tildeIdempotentRat`. -/
theorem injective_tildeIdempotentRat_subtype (p : ℕ) (hp : p.Prime) :
    Function.Injective
      (fun o : { o : SliceOrbit n G // IsPrimeCoprimeSlice p o.out } ↦
        tildeIdempotentRat p hp o.1) := by
  rintro ⟨o₁, ho₁⟩ ⟨o₂, _⟩ heq
  have h1 := congrArg (fun z ↦ ghostMapRatAlgEquiv n G z o₁) heq
  rw [ghostMapRatAlgEquiv_tildeIdempotentRat_of_eq p hp
      (sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp ho₁),
    ghostMapRatAlgEquiv_tildeIdempotentRat] at h1
  by_cases har : sliceArrowPrime p hp o₁.out = o₂
  · exact Subtype.ext ((sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp ho₁).symm.trans har)
  · simp [har] at h1

theorem tildeIdempotentRat_injOn_isPrimeCoprimeSlice (p : ℕ) (hp : p.Prime) :
    Set.InjOn (tildeIdempotentRat (n := n) (G := G) p hp)
      { o : SliceOrbit n G | IsPrimeCoprimeSlice p o.out } :=
  fun o₁ ho₁ o₂ ho₂ heq ↦ congrArg Subtype.val
    (injective_tildeIdempotentRat_subtype p hp (a₁ := ⟨o₁, ho₁⟩) (a₂ := ⟨o₂, ho₂⟩) heq)

/-- $\tilde{e}_o = 0$ in $(B_n(G))_{(p)}$ if and only if $o \notin [(\Pi_n(G))_{(p)}]$. -/
theorem locPrimitiveIdempotent_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] (o : SliceOrbit n G) :
    locPrimitiveIdempotent p o = 0 ↔ ¬ IsPrimeCoprimeSlice p o.out := by
  rw [← (locEmbeddingRat_injective p n G).eq_iff, locEmbeddingRat_locPrimitiveIdempotent, map_zero]
  exact tildeIdempotentRat_eq_zero_iff p hp.out o

/-- Distinct orbits in $[(\Pi_n(G))_{(p)}]$ determine distinct primitive idempotents
`locPrimitiveIdempotent p o` in $(B_n(G))_{(p)}$ (Remark 5.5(2)). -/
theorem injective_locPrimitiveIdempotent_subtype (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective
      (fun o : { o : SliceOrbit n G // IsPrimeCoprimeSlice p o.out } ↦
        locPrimitiveIdempotent p o.1) := by
  intro o₁ o₂ heq
  apply injective_tildeIdempotentRat_subtype p hp.out
  have hrat := congrArg (locEmbeddingRat p n G) heq
  simpa [locEmbeddingRat_locPrimitiveIdempotent] using hrat

theorem locPrimitiveIdempotent_injOn_isPrimeCoprimeSlice (p : ℕ) [hp : Fact p.Prime] :
    Set.InjOn (locPrimitiveIdempotent (n := n) (G := G) p)
      { o : SliceOrbit n G | IsPrimeCoprimeSlice p o.out } :=
  fun o₁ ho₁ o₂ ho₂ heq ↦ congrArg Subtype.val
    (injective_locPrimitiveIdempotent_subtype p (a₁ := ⟨o₁, ho₁⟩) (a₂ := ⟨o₂, ho₂⟩) heq)

/-- For $o_1, o_2 \in [(\Pi_n(G))_{(p)}]$, $\tilde{e}_{o_1} = \tilde{e}_{o_2}$ in
$(B_n(G))_{(p)}$ if and only if $o_1 = o_2$. -/
theorem locPrimitiveIdempotent_eq_iff_of_isPrimeCoprimeSlice {p : ℕ} [hp : Fact p.Prime]
    {o₁ o₂ : SliceOrbit n G} (ho₁ : IsPrimeCoprimeSlice p o₁.out)
    (ho₂ : IsPrimeCoprimeSlice p o₂.out) :
    locPrimitiveIdempotent p o₁ = locPrimitiveIdempotent p o₂ ↔ o₁ = o₂ :=
  ⟨fun h ↦ congrArg Subtype.val
      (injective_locPrimitiveIdempotent_subtype p (a₁ := ⟨o₁, ho₁⟩) (a₂ := ⟨o₂, ho₂⟩) h),
    fun h ↦ h ▸ rfl⟩

/-- Exhaustiveness and uniqueness of the primitive idempotents of $(B_n(G))_{(p)}$: every
nonzero primitive idempotent of $(B_n(G))_{(p)}$ equals `locPrimitiveIdempotent p o` for a
unique $o \in [\Pi_n(G)]$ satisfying `IsPrimeCoprimeSlice p o.out` (Remark 5.5(2)). -/
theorem existsUnique_eq_locPrimitiveIdempotent_of_isPrimitive (p : ℕ) [hp : Fact p.Prime]
    {u : SimplicialBurnsideAtPrime p n G} (hu : IsIdempotentElem u) (hne : u ≠ 0)
    (hprim : ∀ v : SimplicialBurnsideAtPrime p n G,
      IsIdempotentElem v → v * u = v → v = 0 ∨ v = u) :
    ∃! o : SliceOrbit n G, IsPrimeCoprimeSlice p o.out ∧ u = locPrimitiveIdempotent p o := by
  classical
  obtain ⟨s, hs, rfl⟩ := exists_finset_eq_sum_locPrimitiveIdempotent p hu
  have hne_s : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    hne (by rw [h0, Finset.sum_empty])
  obtain ⟨o, ho⟩ := hne_s
  have hmul : locPrimitiveIdempotent p o * ∑ o' ∈ s, locPrimitiveIdempotent p o' =
      locPrimitiveIdempotent p o := by
    rw [Finset.mul_sum, Finset.sum_eq_single o
      (fun o' _ hne' ↦ locPrimitiveIdempotent_mul_eq_zero hne'.symm)
      (fun hnot ↦ (hnot ho).elim), (isIdempotentElem_locPrimitiveIdempotent p o).eq]
  have hueq : ∑ o' ∈ s, locPrimitiveIdempotent p o' = locPrimitiveIdempotent p o :=
    ((hprim (locPrimitiveIdempotent p o) (isIdempotentElem_locPrimitiveIdempotent p o)
      hmul).resolve_left (locPrimitiveIdempotent_ne_zero (hs o ho))).symm
  refine ⟨o, ⟨hs o ho, hueq⟩, fun o' ⟨ho', hu'⟩ ↦ ?_⟩
  exact (locPrimitiveIdempotent_eq_iff_of_isPrimeCoprimeSlice ho' (hs o ho)).mp
    (hu'.symm.trans hueq)

/-- Complete classification of the primitive idempotents of $(B_n(G))_{(p)}$: an element $u$ is a
nonzero primitive idempotent if and only if $u = \tilde{e}_o$ for some
$o \in [(\Pi_n(G))_{(p)}]$ (Remark 5.5(2)). -/
theorem isPrimitive_iff_exists_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime]
    (u : SimplicialBurnsideAtPrime p n G) :
    (IsIdempotentElem u ∧ u ≠ 0 ∧ ∀ v : SimplicialBurnsideAtPrime p n G,
      IsIdempotentElem v → v * u = v → v = 0 ∨ v = u) ↔
      ∃ o : SliceOrbit n G, IsPrimeCoprimeSlice p o.out ∧ u = locPrimitiveIdempotent p o := by
  refine ⟨fun ⟨hu, hne, hprim⟩ ↦ (existsUnique_eq_locPrimitiveIdempotent_of_isPrimitive p hu
      hne hprim).exists, ?_⟩
  rintro ⟨o, ho, rfl⟩
  exact ⟨isIdempotentElem_locPrimitiveIdempotent p o, locPrimitiveIdempotent_ne_zero ho,
    fun _ hv hle ↦ isPrimitive_locPrimitiveIdempotent p hv hle⟩

/-- For $o \in [(\Pi_n(G))_{(p)}]$, the connected component of $\mathrm{Spec}((B_n(G))_{(p)})$
containing the maximal ideal $\mathbb{Z}_{(p)} I_{o, p}$ equals the basic open set
$D(\tilde{e}_o) = \{Q \mid 1 - \tilde{e}_o \in Q\}$. -/
theorem connectedComponent_eq_basicOpen_locPrimitiveIdempotent (p : ℕ) [hp : Fact p.Prime]
    {o : SliceOrbit n G} (ho : IsPrimeCoprimeSlice p o.out) :
    (connectedComponent
        (⟨locSlicePrimeIdeal p o.out p, isPrime_locSlicePrimeIdeal p o.out (.inr rfl)⟩ :
          PrimeSpectrum (SimplicialBurnsideAtPrime p n G)) :
        Set (PrimeSpectrum (SimplicialBurnsideAtPrime p n G))) =
      { Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G) |
        1 - locPrimitiveIdempotent p o ∈ Q.asIdeal } :=
  connectedComponent_eq_basicOpen_of_isPrimitive (isIdempotentElem_locPrimitiveIdempotent p o)
    (fun _ hv hle ↦ isPrimitive_locPrimitiveIdempotent p hv hle)
    ((one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_prime_iff p o o.out).mpr
      (sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice hp.out ho))

/-- Connected-component criterion for primitive idempotents of $(B_n(G))_{(p)}$ (Remark 5.5(2)):
if $e$ is a nonzero primitive idempotent of $(B_n(G))_{(p)}$ corresponding to the connected
component indexed by $(\bar{\mathcal{S}}, p)$ with $\bar{\mathcal{S}} \in (\Pi_n(G))_{(p)}$,
then for any $n$-slice $\bar{\mathcal{S}}'$,
$1 - e \in \mathbb{Z}_{(p)} I_{\bar{\mathcal{S}}', 0}$ if and only if
$\bar{\mathcal{S}}'^{\to}_p =_G \bar{\mathcal{S}}$. -/
theorem one_sub_mem_locSlicePrimeIdeal_zero_iff_of_isPrimitive (p : ℕ) [hp : Fact p.Prime]
    {e : SimplicialBurnsideAtPrime p n G} (he : IsIdempotentElem e) (hne : e ≠ 0)
    (hprim : ∀ v : SimplicialBurnsideAtPrime p n G,
      IsIdempotentElem v → v * e = v → v = 0 ∨ v = e)
    {S : Slice n G} (hS : IsPrimeCoprimeSlice p S)
    (heS : 1 - e ∈ locSlicePrimeIdeal p S p) (S' : Slice n G) :
    1 - e ∈ locSlicePrimeIdeal p S' 0 ↔ sliceArrowPrime p hp.out S' = SliceOrbit.mk S := by
  obtain ⟨o, ⟨_, rfl⟩, _⟩ := existsUnique_eq_locPrimitiveIdempotent_of_isPrimitive p he hne hprim
  have harS : sliceArrowPrime p hp.out S = o :=
    (one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_prime_iff p o S).mp heS
  have ho_eq : o = SliceOrbit.mk S :=
    harS.symm.trans (sliceArrowPrime_eq_mk_of_isPrimeCoprimeSlice hp.out hS)
  have hconj : IsConjSlice S' (SliceOrbit.mk S').out :=
    isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq (SliceOrbit.mk S')))
  rw [locSlicePrimeIdeal_eq_of_isConjSlice p hconj 0,
    one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_zero_iff,
    sliceArrowPrime_eq_of_isConjSlice hp.out (isConjSlice_symm hconj), ho_eq]

/-- Equivalent `SliceArrowEquiv` form of `one_sub_mem_locSlicePrimeIdeal_zero_iff_of_isPrimitive`
without requiring `IsPrimeCoprimeSlice p S`. -/
theorem one_sub_mem_locSlicePrimeIdeal_zero_iff_sliceArrowEquiv_of_isPrimitive
    (p : ℕ) [hp : Fact p.Prime] {e : SimplicialBurnsideAtPrime p n G}
    (he : IsIdempotentElem e) (hne : e ≠ 0)
    (hprim : ∀ v : SimplicialBurnsideAtPrime p n G,
      IsIdempotentElem v → v * e = v → v = 0 ∨ v = e)
    {S : Slice n G} (heS : 1 - e ∈ locSlicePrimeIdeal p S p) (S' : Slice n G) :
    1 - e ∈ locSlicePrimeIdeal p S' 0 ↔ SliceArrowEquiv p hp.out S' S := by
  obtain ⟨o, ⟨_, rfl⟩, _⟩ := existsUnique_eq_locPrimitiveIdempotent_of_isPrimitive p he hne hprim
  have harS : sliceArrowPrime p hp.out S = o :=
    (one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_prime_iff p o S).mp heS
  have hconj : IsConjSlice S' (SliceOrbit.mk S').out :=
    isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq (SliceOrbit.mk S')))
  rw [locSlicePrimeIdeal_eq_of_isConjSlice p hconj 0,
    one_sub_locPrimitiveIdempotent_mem_locSlicePrimeIdeal_zero_iff,
    sliceArrowPrime_eq_of_isConjSlice hp.out (isConjSlice_symm hconj), ← harS,
    sliceArrowEquiv_iff]

end IdempotentsAndComponents

end Papers.arxiv_2109_12620
