module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.PowerGaussSum
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Fiber Characters of Finite Fields and Characteristic Polynomial Algebras

This module formalizes the shared finite-field setup, canonical power basis and coordinates,
complex roots of unity, multiplicative fiber characters and character fibers (reusing
`Units.nthPowerSubgroup` from `PaperLib.NumberTheory.ExponentialSum.PowerGaussSum`),
multivariate fiber characteristic polynomials, and the ambient polynomial quotient algebra from
Section 2 of Michele Elia, *On the Fiber Characters of $\mathbb F^*_{p^m}$ and related Polynomial
Algebras* (`arXiv:2102.07411v1`).

## Main declarations

- **Primitive generators and power coordinates**:
  `Papers.arxiv_2102_07411.natCard_units`, `Papers.arxiv_2102_07411.one_le_natCard_sub_one`,
  `Papers.arxiv_2102_07411.pos_of_dvd_natCard_sub_one`,
  `Papers.arxiv_2102_07411.div_pos_of_dvd_natCard_sub_one`,
  `Papers.arxiv_2102_07411.exists_zpowers_eq_top`,
  `Papers.arxiv_2102_07411.orderOf_eq_natCard_sub_one`,
  `Papers.arxiv_2102_07411.exists_pow_lt_eq_of_ne_zero`,
  `Papers.arxiv_2102_07411.adjoin_zmod_eq_top`, `Papers.arxiv_2102_07411.finrank_zmod_pos`,
  `Papers.arxiv_2102_07411.natCard_eq_pow_of_finrank`,
  `Papers.arxiv_2102_07411.finrank_zmod_eq_of_natCard`,
  `Papers.arxiv_2102_07411.monic_minpoly_primitive`,
  `Papers.arxiv_2102_07411.irreducible_minpoly_primitive`,
  `Papers.arxiv_2102_07411.natDegree_minpoly_primitive`,
  `Papers.arxiv_2102_07411.primitivePowerBasis`,
  `Papers.arxiv_2102_07411.primitivePowerBasis_apply`,
  `Papers.arxiv_2102_07411.powerCoords`, `Papers.arxiv_2102_07411.powerCoords_def`,
  `Papers.arxiv_2102_07411.powerCoords_eq_equivFun`,
  `Papers.arxiv_2102_07411.powerCoords_apply`, `Papers.arxiv_2102_07411.powerCoords_zero`.
- **Multiplicative complex characters and character fibers**:
  `Papers.arxiv_2102_07411.primitiveRootUnity`,
  `Papers.arxiv_2102_07411.primitiveRootUnity_def`,
  `Papers.arxiv_2102_07411.primitiveRootUnity_ne_zero`,
  `Papers.arxiv_2102_07411.isPrimitiveRoot_primitiveRootUnity`,
  `Papers.arxiv_2102_07411.primitiveRootUnity_pow_self`,
  `Papers.arxiv_2102_07411.aeval_cyclotomic_primitiveRootUnity`,
  `Papers.arxiv_2102_07411.fiberMulChar`, `Papers.arxiv_2102_07411.fiberMulChar_zero`,
  `Papers.arxiv_2102_07411.fiberMulChar_one`, `Papers.arxiv_2102_07411.fiberMulChar_apply_gen`,
  `Papers.arxiv_2102_07411.fiberMulChar_zpow_gen`,
  `Papers.arxiv_2102_07411.fiberMulChar_pow_gen`,
  `Papers.arxiv_2102_07411.fiberMulChar_gen_mul_add`,
  `Papers.arxiv_2102_07411.charFiber`, `Papers.arxiv_2102_07411.charFiber_def`,
  `Papers.arxiv_2102_07411.mem_charFiber_iff`,
  `Papers.arxiv_2102_07411.ne_zero_of_mem_charFiber`,
  `Papers.arxiv_2102_07411.zero_notMem_charFiber`,
  `Papers.arxiv_2102_07411.pow_gen_mem_charFiber`,
  `Papers.arxiv_2102_07411.nonempty_charFiber`,
  `Papers.arxiv_2102_07411.pairwise_disjoint_charFiber`.
- **Characteristic polynomials, quotient algebra, and fiber subspace**:
  `Papers.arxiv_2102_07411.elemMonomialInt`, `Papers.arxiv_2102_07411.elemMonomialInt_def`,
  `Papers.arxiv_2102_07411.elemMonomial`, `Papers.arxiv_2102_07411.elemMonomial_def`,
  `Papers.arxiv_2102_07411.elemMonomial_eq_prod`,
  `Papers.arxiv_2102_07411.elemMonomialInt_zero`, `Papers.arxiv_2102_07411.elemMonomial_zero`,
  `Papers.arxiv_2102_07411.fiberCharPolyInt`,
  `Papers.arxiv_2102_07411.fiberCharPolyInt_def`,
  `Papers.arxiv_2102_07411.fiberCharPoly`, `Papers.arxiv_2102_07411.fiberCharPoly_def`,
  `Papers.arxiv_2102_07411.fiberCharPoly_eq_sum_toFinset`,
  `Papers.arxiv_2102_07411.fiberBasisPoly`, `Papers.arxiv_2102_07411.fiberBasisPoly_def`,
  `Papers.arxiv_2102_07411.fiberBasisPoly_zero`, `Papers.arxiv_2102_07411.fiberBasisPoly_succ`,
  `Papers.arxiv_2102_07411.charPolyIdeal`, `Papers.arxiv_2102_07411.charPolyIdeal_def`,
  `Papers.arxiv_2102_07411.X_pow_sub_one_mem_charPolyIdeal`,
  `Papers.arxiv_2102_07411.CharPolyQuotient`,
  `Papers.arxiv_2102_07411.charPolyQuotientMk`,
  `Papers.arxiv_2102_07411.charPolyQuotientMk_def`,
  `Papers.arxiv_2102_07411.charPolyQuotientMk_surjective`,
  `Papers.arxiv_2102_07411.charPolyQuotientMk_X_pow`,
  `Papers.arxiv_2102_07411.charPolyQuotientEval`,
  `Papers.arxiv_2102_07411.charPolyQuotientEval_mk`,
  `Papers.arxiv_2102_07411.fiberBasisQuot`, `Papers.arxiv_2102_07411.fiberBasisQuot_def`,
  `Papers.arxiv_2102_07411.fiberBasisQuot_zero`, `Papers.arxiv_2102_07411.fiberBasisQuot_succ`,
  `Papers.arxiv_2102_07411.fiberSubspace`, `Papers.arxiv_2102_07411.fiberSubspace_def`,
  `Papers.arxiv_2102_07411.fiberBasisQuot_mem_fiberSubspace`.

## Source correspondence

- Section 2, preliminary setup (`main.tex`, lines 128–175): `primitivePowerBasis`, `powerCoords`,
  `primitiveRootUnity`, `fiberMulChar`, `Units.nthPowerSubgroup`, `charFiber`, `elemMonomialInt`,
  `elemMonomial`, `fiberCharPolyInt`, `fiberCharPoly`, `fiberBasisPoly`.
- Section 2, `` setup (`main.tex`, lines 176–183): `charPolyIdeal`,
  `CharPolyQuotient`, `charPolyQuotientMk`, `charPolyQuotientEval`, `fiberBasisQuot`,
  `fiberSubspace`.
-/

public section

namespace Papers.arxiv_2102_07411

open Function

/-! ### Primitive generators and canonical power basis -/

section PrimitiveGenerator

/-- The multiplicative group of units of a finite field `F` has cardinality `Nat.card F - 1`. -/
theorem natCard_units (F : Type*) [Field F] [Finite F] : Nat.card Fˣ = Nat.card F - 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Every finite field `F` satisfies `1 ≤ Nat.card F - 1`. -/
theorem one_le_natCard_sub_one (F : Type*) [Field F] [Finite F] : 1 ≤ Nat.card F - 1 := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega

/-- Any divisor `n` of `Nat.card F - 1` for a finite field `F` is strictly positive. -/
theorem pos_of_dvd_natCard_sub_one {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : 0 < n :=
  Nat.pos_of_dvd_of_pos hn (one_le_natCard_sub_one F)

/-- For any divisor `n` of `Nat.card F - 1` on a finite field `F`, the quotient
`(Nat.card F - 1) / n` is strictly positive. -/
theorem div_pos_of_dvd_natCard_sub_one {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : 0 < (Nat.card F - 1) / n :=
  Nat.div_pos (Nat.le_of_dvd (one_le_natCard_sub_one F) hn) (pos_of_dvd_natCard_sub_one hn)

/-- The multiplicative group `Fˣ` of a finite field `F` admits a cyclic generator. -/
theorem exists_zpowers_eq_top (F : Type*) [Field F] [Finite F] :
    ∃ γ : Fˣ, Subgroup.zpowers γ = ⊤ := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨γ, by ext u; simp [hγ u]⟩

/-- Any generator `γ` of `Fˣ` has multiplicative order `Nat.card F - 1`. -/
theorem orderOf_eq_natCard_sub_one {F : Type*} [Field F] [Finite F] {γ : Fˣ}
    (hγ : Subgroup.zpowers γ = ⊤) : orderOf γ = Nat.card F - 1 := by
  rw [← Nat.card_zpowers, hγ, Subgroup.card_top, natCard_units]

/-- Every nonzero element of a finite field `F` is a natural power `(γ : F) ^ h` with
`h < Nat.card F - 1` for any generator `γ` of `Fˣ`. -/
theorem exists_pow_lt_eq_of_ne_zero {F : Type*} [Field F] [Finite F] {γ : Fˣ}
    (hγ : Subgroup.zpowers γ = ⊤) {β : F} (hβ : β ≠ 0) :
    ∃ h < Nat.card F - 1, (γ : F) ^ h = β := by
  have hmem : Units.mk0 β hβ ∈ Subgroup.zpowers γ := hγ ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hord : 0 < orderOf γ := orderOf_eq_natCard_sub_one hγ ▸ one_le_natCard_sub_one F
  have hord_int : (0 : ℤ) < orderOf γ := Int.natCast_pos.mpr hord
  let h : ℕ := (k % (orderOf γ : ℤ)).toNat
  have hh_lt : h < orderOf γ := by
    have hlt := Int.emod_lt_of_pos k hord_int
    have hnonneg := Int.emod_nonneg k hord_int.ne'
    omega
  refine ⟨h, orderOf_eq_natCard_sub_one hγ ▸ hh_lt, ?_⟩
  have hk_eq : (h : ℤ) = k % (orderOf γ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hord_int.ne')
  have hpow : γ ^ h = Units.mk0 β hβ := by rw [← zpow_natCast, hk_eq, zpow_mod_orderOf, hk]
  simpa using congrArg (Units.val : Fˣ → F) hpow

end PrimitiveGenerator

section PowerBasis

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- Any generator `γ` of `Fˣ` generates `F` as an algebra over `ZMod p`. -/
theorem adjoin_zmod_eq_top {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) :
    Algebra.adjoin (ZMod p) {(γ : F)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · exact hx ▸ zero_mem _
  · obtain ⟨h, _, rfl⟩ := exists_pow_lt_eq_of_ne_zero hγ hx
    exact pow_mem (Algebra.self_mem_adjoin_singleton (ZMod p) (γ : F)) h

variable (F) in
/-- The dimension of a finite field `F` over `ZMod p` is strictly positive. -/
theorem finrank_zmod_pos : 0 < Module.finrank (ZMod p) F :=
  Module.finrank_pos

/-- A finite field `F` of degree `m` over `ZMod p` has cardinality `p ^ m`. -/
theorem natCard_eq_pow_of_finrank {m : ℕ} (hm : Module.finrank (ZMod p) F = m) :
    Nat.card F = p ^ m := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hm]

/-- If a finite field `F` over `ZMod p` has cardinality `p ^ m`, then its degree over `ZMod p`
equals `m`. -/
theorem finrank_zmod_eq_of_natCard {m : ℕ} (hcard : Nat.card F = p ^ m) :
    Module.finrank (ZMod p) F = m := by
  have heq : p ^ Module.finrank (ZMod p) F = p ^ m :=
    (natCard_eq_pow_of_finrank p rfl).symm.trans hcard
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt heq

/-- The minimal polynomial over `ZMod p` of a unit `(γ : F)` in a finite field is monic. -/
theorem monic_minpoly_primitive (γ : Fˣ) : (minpoly (ZMod p) (γ : F)).Monic :=
  minpoly.monic (Algebra.IsIntegral.isIntegral (γ : F))

/-- The minimal polynomial over `ZMod p` of a unit `(γ : F)` in a finite field is irreducible. -/
theorem irreducible_minpoly_primitive (γ : Fˣ) : Irreducible (minpoly (ZMod p) (γ : F)) :=
  minpoly.irreducible (Algebra.IsIntegral.isIntegral (γ : F))

/-- For any generator `γ` of `Fˣ`, the minimal polynomial of `(γ : F)` over `ZMod p` has degree
`m = Module.finrank (ZMod p) F`. -/
theorem natDegree_minpoly_primitive {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) : (minpoly (ZMod p) (γ : F)).natDegree = m := by
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (γ : F))
    (adjoin_zmod_eq_top p hγ)
  have hdim : Module.finrank (ZMod p) F = pb.dim := pb.finrank
  rw [PowerBasis.ofAdjoinEqTop_dim] at hdim
  exact hdim.symm.trans hm

section PowerCoords

variable (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- The canonical `ZMod p`-power basis `{1, γ, …, γ ^ (m - 1)}` of a finite field `F` of
degree `m` generated by a primitive unit `γ : Fˣ`. -/
noncomputable def primitivePowerBasis : Module.Basis (Fin m) (ZMod p) F :=
  (PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (γ : F))
    (adjoin_zmod_eq_top p hγ)).basis.reindex (finCongr (natDegree_minpoly_primitive p hγ hm))

@[simp, grind =]
theorem primitivePowerBasis_apply (i : Fin m) :
    primitivePowerBasis p γ hγ hm i = (γ : F) ^ (i : ℕ) := by
  rw [primitivePowerBasis, Module.Basis.reindex_apply, PowerBasis.coe_basis,
    PowerBasis.ofAdjoinEqTop_gen]; rfl

/-- Coordinate vector `(b_0, …, b_{m-1}) : Fin m → ZMod p` of `β : F` in the canonical power
basis `primitivePowerBasis p γ hγ hm`. -/
noncomputable def powerCoords (β : F) : Fin m → ZMod p :=
  ⇑((primitivePowerBasis p γ hγ hm).repr β)

theorem powerCoords_def (β : F) :
    powerCoords p γ hγ hm β = ⇑((primitivePowerBasis p γ hγ hm).repr β) := by rw [powerCoords]

/-- Identification of `powerCoords` with `(primitivePowerBasis p γ hγ hm).equivFun`. -/
theorem powerCoords_eq_equivFun (β : F) :
    powerCoords p γ hγ hm β = (primitivePowerBasis p γ hγ hm).equivFun β := by rw [powerCoords]; rfl

theorem powerCoords_apply (β : F) (i : Fin m) :
    powerCoords p γ hγ hm β i = (primitivePowerBasis p γ hγ hm).repr β i := by rw [powerCoords]

@[simp, grind =]
theorem powerCoords_zero : powerCoords p γ hγ hm 0 = 0 := by
  rw [powerCoords_eq_equivFun, map_zero]

end PowerCoords

end PowerBasis

/-! ### Multiplicative complex character $\chi_n$ and its fibers -/

section PrimitiveRoot

/-- The canonical complex $n$-th root of unity $\zeta_n = e^{2 \pi i / n}$. -/
noncomputable def primitiveRootUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

theorem primitiveRootUnity_def (n : ℕ) :
    primitiveRootUnity n = Complex.exp (2 * Real.pi * Complex.I / n) := by
  rw [primitiveRootUnity]

@[simp]
theorem primitiveRootUnity_ne_zero (n : ℕ) : primitiveRootUnity n ≠ 0 := by
  rw [primitiveRootUnity]; exact Complex.exp_ne_zero _

/-- For `0 < n`, `primitiveRootUnity n` is a primitive $n$-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_primitiveRootUnity {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (primitiveRootUnity n) n := by
  rw [primitiveRootUnity]; exact Complex.isPrimitiveRoot_exp n hn.ne'

@[simp, grind =]
theorem primitiveRootUnity_pow_self (n : ℕ) : primitiveRootUnity n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (isPrimitiveRoot_primitiveRootUnity hn).pow_eq_one

/-- For `0 < n`, `primitiveRootUnity n` is a root of the $n$-th cyclotomic polynomial
over `ℤ`. -/
theorem aeval_cyclotomic_primitiveRootUnity {n : ℕ} (hn : 0 < n) :
    Polynomial.aeval (primitiveRootUnity n) (Polynomial.cyclotomic n ℤ) = 0 := by
  have hroot := (isPrimitiveRoot_primitiveRootUnity hn).isRoot_cyclotomic hn
  rwa [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic n (algebraMap ℤ ℂ),
    Polynomial.eval_map, ← Polynomial.aeval_def] at hroot

end PrimitiveRoot

section MulCharAndFibers

variable {F : Type*} [Field F] [Finite F]

private noncomputable def primitiveRootUnityUnit (n : ℕ) : ℂˣ :=
  Units.mk0 (primitiveRootUnity n) (primitiveRootUnity_ne_zero n)

private lemma forall_mem_zpowers_of_eq_top {G : Type*} [Group G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) (x : G) : x ∈ Subgroup.zpowers g :=
  hg ▸ Subgroup.mem_top x

private lemma orderOf_primitiveRootUnityUnit_dvd {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : orderOf (primitiveRootUnityUnit n) ∣ orderOf γ := by
  have hpow : primitiveRootUnityUnit n ^ n = 1 := by ext; simp [primitiveRootUnityUnit]
  exact (orderOf_dvd_of_pow_eq_one hpow).trans (orderOf_eq_natCard_sub_one hγ ▸ hn)

/-- The multiplicative complex character $\chi_n : F \to \mathbb C$ sending the primitive
generator `γ : Fˣ` to $\zeta_n = e^{2\pi i / n}$, for any divisor `n` of `Nat.card F - 1`. -/
noncomputable def fiberMulChar (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) : MulChar F ℂ :=
  MulChar.ofUnitHom (monoidHomOfForallMemZpowers (forall_mem_zpowers_of_eq_top hγ)
    (orderOf_primitiveRootUnityUnit_dvd hγ hn))

@[simp, grind =]
theorem fiberMulChar_zero (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) : fiberMulChar γ hγ n hn 0 = 0 :=
  (fiberMulChar γ hγ n hn).map_zero

@[simp, grind =]
theorem fiberMulChar_one (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) : fiberMulChar γ hγ n hn 1 = 1 :=
  (fiberMulChar γ hγ n hn).map_one

@[simp, grind =]
theorem fiberMulChar_apply_gen (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) : fiberMulChar γ hγ n hn (γ : F) = primitiveRootUnity n := by
  rw [fiberMulChar, MulChar.ofUnitHom_coe, monoidHomOfForallMemZpowers_apply_gen]; rfl

/-- Evaluation of `fiberMulChar` on integer powers `(γ ^ a : Fˣ)` of the primitive generator. -/
@[grind =]
theorem fiberMulChar_zpow_gen (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) (a : ℤ) :
    fiberMulChar γ hγ n hn ((γ ^ a : Fˣ) : F) = primitiveRootUnity n ^ a := by
  rw [fiberMulChar, MulChar.ofUnitHom_coe, map_zpow,
    monoidHomOfForallMemZpowers_apply_gen, Units.val_zpow_eq_zpow_val]; rfl

@[simp, grind =]
theorem fiberMulChar_pow_gen (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) (a : ℕ) :
    fiberMulChar γ hγ n hn ((γ : F) ^ a) = primitiveRootUnity n ^ a := by
  rw [map_pow, fiberMulChar_apply_gen]

/-- Explicit periodic evaluation formula $\chi_n(\gamma^{n t + h}) = \zeta_n^h$ for all `t : ℤ`
and `h : ℕ`. -/
theorem fiberMulChar_gen_mul_add (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) (t : ℤ) (h : ℕ) :
    fiberMulChar γ hγ n hn ((γ ^ ((n : ℤ) * t + h) : Fˣ) : F) = primitiveRootUnity n ^ h := by
  rw [fiberMulChar_zpow_gen, zpow_add₀ (primitiveRootUnity_ne_zero n), zpow_mul,
    zpow_natCast, primitiveRootUnity_pow_self, one_zpow, one_mul, zpow_natCast]

/-- The $k$-th character fiber $\mathcal A_{k+1} = \{ \beta \in F^\times \mid \chi_n(\beta) =
\zeta_n^k \}$ for `k : Fin n`. -/
def charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1)
    (k : Fin n) : Set F :=
  {β : F | β ≠ 0 ∧ fiberMulChar γ hγ n hn β = primitiveRootUnity n ^ (k : ℕ)}

theorem charFiber_def (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1)
    (k : Fin n) :
    charFiber γ hγ hn k =
      {β : F | β ≠ 0 ∧ fiberMulChar γ hγ n hn β = primitiveRootUnity n ^ (k : ℕ)} := by
  rw [charFiber]

@[simp, grind =]
theorem mem_charFiber_iff (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (k : Fin n) {β : F} :
    β ∈ charFiber γ hγ hn k ↔
      β ≠ 0 ∧ fiberMulChar γ hγ n hn β = primitiveRootUnity n ^ (k : ℕ) := by
  rw [charFiber]; rfl

/-- Every element of a character fiber `charFiber γ hγ hn k` is nonzero. -/
theorem ne_zero_of_mem_charFiber {γ : Fˣ} {hγ : Subgroup.zpowers γ = ⊤} {n : ℕ}
    {hn : n ∣ Nat.card F - 1} {k : Fin n} {β : F} (hβ : β ∈ charFiber γ hγ hn k) : β ≠ 0 :=
  (mem_charFiber_iff γ hγ hn k).mp hβ |>.1

/-- Zero does not belong to any character fiber `charFiber γ hγ hn k`. -/
theorem zero_notMem_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (k : Fin n) : (0 : F) ∉ charFiber γ hγ hn k :=
  fun h ↦ (ne_zero_of_mem_charFiber h) rfl

/-- The generator power `(γ : F) ^ (k : ℕ)` lies in `charFiber γ hγ hn k`. -/
theorem pow_gen_mem_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (k : Fin n) : (γ : F) ^ (k : ℕ) ∈ charFiber γ hγ hn k := by
  rw [mem_charFiber_iff]
  exact ⟨pow_ne_zero _ γ.ne_zero, fiberMulChar_pow_gen γ hγ n hn k⟩

/-- Every character fiber `charFiber γ hγ hn k` is nonempty. -/
theorem nonempty_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (k : Fin n) : (charFiber γ hγ hn k).Nonempty :=
  ⟨(γ : F) ^ (k : ℕ), pow_gen_mem_charFiber γ hγ hn k⟩

/-- Distinct character fibers of `fiberMulChar` are pairwise disjoint. -/
theorem pairwise_disjoint_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : Pairwise (Disjoint on charFiber γ hγ hn) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro β hβi hβj
  rw [mem_charFiber_iff] at hβi hβj
  have hinj := (isPrimitiveRoot_primitiveRootUnity (pos_of_dvd_natCard_sub_one hn)).injOn_pow
  exact hij (Fin.ext (hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) (hβi.2.symm.trans hβj.2)))

end MulCharAndFibers

/-! ### Characteristic polynomials and fiber family -/

section CharacteristicPolynomials

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- The integral multivariate monomial $\prod_{i=0}^{m-1} X_i^{b_i} \in \mathbb Z[X_0,\ldots,
X_{m-1}]$ associated to the coordinate vector `(b_0, …, b_{m-1})` of `β : F`. -/
noncomputable def elemMonomialInt (β : F) : MvPolynomial (Fin m) ℤ :=
  ∏ i : Fin m, MvPolynomial.X i ^ (powerCoords p γ hγ hm β i).val

theorem elemMonomialInt_def (β : F) :
    elemMonomialInt p γ hγ hm β =
      ∏ i : Fin m, MvPolynomial.X i ^ (powerCoords p γ hγ hm β i).val := by rw [elemMonomialInt]

/-- The rational multivariate monomial $\prod_{i=0}^{m-1} X_i^{b_i} \in \mathbb Q[X_0,\ldots,
X_{m-1}]$ associated to `β : F`. -/
noncomputable def elemMonomial (β : F) : MvPolynomial (Fin m) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (elemMonomialInt p γ hγ hm β)

theorem elemMonomial_def (β : F) :
    elemMonomial p γ hγ hm β =
      MvPolynomial.map (Int.castRingHom ℚ) (elemMonomialInt p γ hγ hm β) := by rw [elemMonomial]

/-- Product expansion of `elemMonomial` in $\mathbb Q[X_0, \ldots, X_{m-1}]$. -/
theorem elemMonomial_eq_prod (β : F) :
    elemMonomial p γ hγ hm β =
      ∏ i : Fin m, MvPolynomial.X i ^ (powerCoords p γ hγ hm β i).val := by
  rw [elemMonomial_def, elemMonomialInt_def, map_prod]; simp

@[simp, grind =]
theorem elemMonomialInt_zero : elemMonomialInt p γ hγ hm 0 = 1 := by
  rw [elemMonomialInt_def, powerCoords_zero]; simp

@[simp, grind =]
theorem elemMonomial_zero : elemMonomial p γ hγ hm 0 = 1 := by
  rw [elemMonomial_def, elemMonomialInt_zero, map_one]

/-- Integral characteristic polynomial $q_{k+1}(\mathbf x) = \sum_{\beta \in \mathcal A_{k+1}}
\prod_{i=0}^{m-1} X_i^{b_i} \in \mathbb Z[X_0,\ldots,X_{m-1}]$ of the $k$-th character fiber. -/
noncomputable def fiberCharPolyInt {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    MvPolynomial (Fin m) ℤ :=
  ∑ β ∈ (charFiber γ hγ hn k).toFinite.toFinset, elemMonomialInt p γ hγ hm β

theorem fiberCharPolyInt_def {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPolyInt p γ hγ hm hn k =
      ∑ β ∈ (charFiber γ hγ hn k).toFinite.toFinset, elemMonomialInt p γ hγ hm β := by
  rw [fiberCharPolyInt]

/-- Rational characteristic polynomial $q_{k+1}(\mathbf x) \in \mathbb Q[X_0,\ldots,X_{m-1}]$
of the $k$-th character fiber. -/
noncomputable def fiberCharPoly {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    MvPolynomial (Fin m) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (fiberCharPolyInt p γ hγ hm hn k)

theorem fiberCharPoly_def {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPoly p γ hγ hm hn k =
      MvPolynomial.map (Int.castRingHom ℚ) (fiberCharPolyInt p γ hγ hm hn k) := by
  rw [fiberCharPoly]

/-- Sum expansion of `fiberCharPoly` over `(charFiber γ hγ hn k).toFinite.toFinset`. -/
theorem fiberCharPoly_eq_sum_toFinset {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPoly p γ hγ hm hn k =
      ∑ β ∈ (charFiber γ hγ hn k).toFinite.toFinset, elemMonomial p γ hγ hm β := by
  rw [fiberCharPoly_def, fiberCharPolyInt_def, map_sum]; rfl

/-- The $(n + 1)$-element family $(q_0, q_1, \ldots, q_n)$ in
$\mathbb Q[X_0,\ldots,X_{m-1}]$ with $q_0 = 1$ and $q_{k+1}$ equal to the $k$-th fiber
characteristic polynomial. -/
noncomputable def fiberBasisPoly {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    Fin (n + 1) → MvPolynomial (Fin m) ℚ :=
  Fin.cases 1 (fiberCharPoly p γ hγ hm hn)

theorem fiberBasisPoly_def {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    fiberBasisPoly p γ hγ hm hn = Fin.cases 1 (fiberCharPoly p γ hγ hm hn) := by
  ext j; rw [fiberBasisPoly]

@[simp, grind =]
theorem fiberBasisPoly_zero {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    fiberBasisPoly p γ hγ hm hn 0 = 1 := by
  rw [fiberBasisPoly]; rfl

@[simp, grind =]
theorem fiberBasisPoly_succ {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberBasisPoly p γ hγ hm hn k.succ = fiberCharPoly p γ hγ hm hn k := by
  rw [fiberBasisPoly]; rfl

end CharacteristicPolynomials

/-! ### Ambient polynomial quotient algebra and fiber subspace -/

section QuotientAlgebra

/-- The ideal $\langle X_0^p - 1, \ldots, X_{m-1}^p - 1 \rangle \subseteq
\mathbb Q[X_0, \ldots, X_{m-1}]$. -/
noncomputable def charPolyIdeal (p m : ℕ) : Ideal (MvPolynomial (Fin m) ℚ) :=
  Ideal.span (Set.range fun i : Fin m ↦ MvPolynomial.X i ^ p - 1)

theorem charPolyIdeal_def (p m : ℕ) :
    charPolyIdeal p m = Ideal.span (Set.range fun i : Fin m ↦ MvPolynomial.X i ^ p - 1) := by
  rw [charPolyIdeal]

/-- Each relation `X i ^ p - 1` lies in `charPolyIdeal p m`. -/
theorem X_pow_sub_one_mem_charPolyIdeal (p : ℕ) {m : ℕ} (i : Fin m) :
    MvPolynomial.X i ^ p - 1 ∈ charPolyIdeal p m := by
  rw [charPolyIdeal_def]; exact Ideal.subset_span ⟨i, rfl⟩

/-- The ambient residue algebra $\mathbb Q[X_0, \ldots, X_{m-1}] / \langle X_0^p - 1, \ldots,
X_{m-1}^p - 1 \rangle$. -/
abbrev CharPolyQuotient (p m : ℕ) : Type :=
  MvPolynomial (Fin m) ℚ ⧸ charPolyIdeal p m

/-- The canonical $\mathbb Q$-algebra quotient map onto `CharPolyQuotient p m`. -/
noncomputable def charPolyQuotientMk (p m : ℕ) :
    MvPolynomial (Fin m) ℚ →ₐ[ℚ] CharPolyQuotient p m :=
  Ideal.Quotient.mkₐ ℚ (charPolyIdeal p m)

theorem charPolyQuotientMk_def (p m : ℕ) :
    charPolyQuotientMk p m = Ideal.Quotient.mkₐ ℚ (charPolyIdeal p m) := by
  rw [charPolyQuotientMk]

/-- The quotient map `charPolyQuotientMk p m` is surjective. -/
theorem charPolyQuotientMk_surjective (p m : ℕ) :
    Function.Surjective (charPolyQuotientMk p m) := by
  rw [charPolyQuotientMk_def]; exact Ideal.Quotient.mkₐ_surjective ℚ (charPolyIdeal p m)

@[simp, grind =]
theorem charPolyQuotientMk_X_pow (p : ℕ) {m : ℕ} (i : Fin m) :
    charPolyQuotientMk p m (MvPolynomial.X i) ^ p = 1 := by
  rw [← map_pow, charPolyQuotientMk_def, Ideal.Quotient.mkₐ_eq_mk, ← sub_eq_zero, ← map_one
    (Ideal.Quotient.mk (charPolyIdeal p m)), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact X_pow_sub_one_mem_charPolyIdeal p i

/-- Evaluation $\mathbb Q$-algebra homomorphism out of `CharPolyQuotient p m` induced by any
tuple `u : Fin m → A` of $p$-th roots of unity in a commutative $\mathbb Q$-algebra `A`. -/
noncomputable def charPolyQuotientEval {p m : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    (u : Fin m → A) (hu : ∀ i : Fin m, u i ^ p = 1) :
    CharPolyQuotient p m →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ (charPolyIdeal p m) (MvPolynomial.aeval u) (by
    have hle : charPolyIdeal p m ≤ RingHom.ker (MvPolynomial.aeval u).toRingHom := by
      rw [charPolyIdeal_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, hu i]
    exact fun a ha ↦ RingHom.mem_ker.mp (hle ha))

@[simp, grind =]
theorem charPolyQuotientEval_mk {p m : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    (u : Fin m → A) (hu : ∀ i : Fin m, u i ^ p = 1) (f : MvPolynomial (Fin m) ℚ) :
    charPolyQuotientEval u hu (charPolyQuotientMk p m f) = MvPolynomial.aeval u f := by
  rw [charPolyQuotientEval, charPolyQuotientMk_def]; rfl

end QuotientAlgebra

section FiberSubspace

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- Image in `CharPolyQuotient p m` of the $(n + 1)$-element family `fiberBasisPoly`. -/
noncomputable def fiberBasisQuot (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1)
    (j : Fin (n + 1)) : CharPolyQuotient p m :=
  charPolyQuotientMk p m (fiberBasisPoly p γ hγ hm hn j)

theorem fiberBasisQuot_def (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) (j : Fin (n + 1)) :
    fiberBasisQuot p γ hγ hm hn j = charPolyQuotientMk p m (fiberBasisPoly p γ hγ hm hn j) := by
  rw [fiberBasisQuot]

@[simp, grind =]
theorem fiberBasisQuot_zero (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    fiberBasisQuot p γ hγ hm hn 0 = 1 := by
  rw [fiberBasisQuot_def, fiberBasisPoly_zero, map_one]

@[simp, grind =]
theorem fiberBasisQuot_succ (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberBasisQuot p γ hγ hm hn k.succ =
      charPolyQuotientMk p m (fiberCharPoly p γ hγ hm hn k) := by
  rw [fiberBasisQuot_def, fiberBasisPoly_succ]

/-- The $\mathbb Q$-subspace $\mathbf V_{n+1} \subseteq \mathrm{CharPolyQuotient}\ p\ m$ spanned by
the classes of $q_0 = 1, q_1, \ldots, q_n$. -/
noncomputable def fiberSubspace (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    Submodule ℚ (CharPolyQuotient p m) :=
  Submodule.span ℚ (Set.range (fiberBasisQuot p γ hγ hm hn))

theorem fiberSubspace_def (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    fiberSubspace p γ hγ hm hn = Submodule.span ℚ (Set.range (fiberBasisQuot p γ hγ hm hn)) := by
  rw [fiberSubspace]

/-- Each generator `fiberBasisQuot p γ hγ hm hn j` belongs to `fiberSubspace p γ hγ hm hn`. -/
theorem fiberBasisQuot_mem_fiberSubspace (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) (j : Fin (n + 1)) :
    fiberBasisQuot p γ hγ hm hn j ∈ fiberSubspace p γ hγ hm hn := by
  rw [fiberSubspace_def]; exact Submodule.subset_span ⟨j, rfl⟩

end FiberSubspace

end Papers.arxiv_2102_07411
