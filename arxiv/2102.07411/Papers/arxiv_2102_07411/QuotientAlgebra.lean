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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2102_07411.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quotient Polynomial Algebra and Fiber Subspace Basis (Proposition 1)

This module formalizes the group-algebra isomorphism for the multivariate quotient algebra
$\mathrm{CharPolyQuotient}\ p\ m = \mathbb Q[X_0,\ldots,X_{m-1}] / \langle X_0^p - 1, \ldots,
X_{m-1}^p - 1 \rangle$, its dimension $p^m$, unique canonical polynomial representatives of
degree at most $p - 1$ in each variable, the linear independence of the $(n + 1)$-element fiber
polynomial family `{q_0, q_1, ..., q_n}`, Proposition 1 (``, `main.tex`, lines
176–183), and concrete dimension counterexamples when $n \neq m$.

## Main declarations

- **Group-algebra isomorphisms and dimension**:
  `Papers.arxiv_2102_07411.charPolyQuotientEquivPiZMod`,
  `Papers.arxiv_2102_07411.charPolyQuotientEquivPiZMod_mk_X`,
  `Papers.arxiv_2102_07411.charPolyQuotientEquivPiZMod_symm_single`,
  `Papers.arxiv_2102_07411.instModuleFreeCharPolyQuotient`,
  `Papers.arxiv_2102_07411.instModuleFiniteCharPolyQuotient`,
  `Papers.arxiv_2102_07411.finrank_charPolyQuotient`,
  `Papers.arxiv_2102_07411.charPolyQuotientAlgEquiv`,
  `Papers.arxiv_2102_07411.charPolyQuotientAlgEquiv_def`,
  `Papers.arxiv_2102_07411.charPolyQuotientAlgEquiv_elemMonomial`,
  `Papers.arxiv_2102_07411.charPolyQuotientAlgEquiv_symm_single`,
  `Papers.arxiv_2102_07411.charPolyQuotientMk_elemMonomial_mul`,
  `Papers.arxiv_2102_07411.elemMonomialBasis`,
  `Papers.arxiv_2102_07411.elemMonomialBasis_def`,
  `Papers.arxiv_2102_07411.elemMonomialBasis_apply`.
- **Canonical reduced representatives**:
  `Papers.arxiv_2102_07411.existsUnique_degreeOf_lt_charPolyQuotientMk`,
  `Papers.arxiv_2102_07411.existsUnique_degreeOf_le_pred_charPolyQuotientMk`.
- **Fiber subspace basis and Proposition 1**:
  `Papers.arxiv_2102_07411.elemMonomialBasis_repr_one`,
  `Papers.arxiv_2102_07411.elemMonomialBasis_repr_fiberCharPoly_of_mem`,
  `Papers.arxiv_2102_07411.elemMonomialBasis_repr_fiberCharPoly_of_notMem`,
  `Papers.arxiv_2102_07411.linearIndependent_fiberBasisQuot`,
  `Papers.arxiv_2102_07411.fiberSubspaceBasis`,
  `Papers.arxiv_2102_07411.coe_fiberSubspaceBasis`,
  `Papers.arxiv_2102_07411.finrank_fiberSubspace`,
  `Papers.arxiv_2102_07411.proposition1_fiberSubspace_basis`.
- **Variable-count discrepancy counterexamples**:
  `Papers.arxiv_2102_07411.finrank_charPolyQuotient_ne_of_ne`,
  `Papers.arxiv_2102_07411.finrank_charPolyQuotient_two_three_ne_sixteen`,
  `Papers.arxiv_2102_07411.finrank_charPolyQuotient_three_four_ne_nine`.

## Source correspondence

- Section 2, `` (`main.tex`, lines 176–183): `charPolyQuotientEquivPiZMod`,
  `finrank_charPolyQuotient`, `charPolyQuotientAlgEquiv`, `elemMonomialBasis`,
  `existsUnique_degreeOf_lt_charPolyQuotientMk`,
  `existsUnique_degreeOf_le_pred_charPolyQuotientMk`, `linearIndependent_fiberBasisQuot`,
  `fiberSubspaceBasis`, `finrank_fiberSubspace`, `proposition1_fiberSubspace_basis`.
- Section 2, variable-count discrepancy (`main.tex`, lines 79, 158, 166, 181):
  `finrank_charPolyQuotient_ne_of_ne`, `finrank_charPolyQuotient_two_three_ne_sixteen`,
  `finrank_charPolyQuotient_three_four_ne_nine`.
-/

public section

namespace Papers.arxiv_2102_07411

open Function

/-! ### Group-algebra isomorphism and canonical reduced representatives -/

section QuotientAlgebra

private lemma prod_X_pow_eq_monomial {R : Type*} [CommSemiring R] {m : ℕ} (e : Fin m → ℕ) :
    (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ e i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype]
  · rfl
  · exact fun _ ↦ pow_zero _

private lemma pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {u : M} {p : ℕ}
    (hu : u ^ p = 1) (k : ℕ) : u ^ (k % p) = u ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, hu, one_pow, one_mul]

private noncomputable def piZModToCharPolyQuotientMonoidHom (p m : ℕ) [NeZero p] :
    Multiplicative (Fin m → ZMod p) →* CharPolyQuotient p m where
  toFun v := ∏ i : Fin m, charPolyQuotientMk p m (MvPolynomial.X i) ^
    (Multiplicative.toAdd v i).val
  map_one' := by simp [toAdd_one]
  map_mul' v w := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [toAdd_mul, Pi.add_apply, ZMod.val_add,
      pow_mod_eq_pow_of_pow_eq_one (charPolyQuotientMk_X_pow p i), pow_add]

/-- Canonical $\mathbb Q$-algebra isomorphism between `CharPolyQuotient p m` and the group algebra
`MonoidAlgebra ℚ (Multiplicative (Fin m → ZMod p))` for any `p ≠ 0` and `m : ℕ`. -/
noncomputable def charPolyQuotientEquivPiZMod (p m : ℕ) [NeZero p] :
    CharPolyQuotient p m ≃ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative (Fin m → ZMod p)) := by
  let e : Fin m → Fin m → ZMod p := fun i ↦ Pi.single i 1
  let gen : Fin m → MonoidAlgebra ℚ (Multiplicative (Fin m → ZMod p)) :=
    fun i ↦ MonoidAlgebra.single (Multiplicative.ofAdd (e i)) 1
  have hgen : ∀ i : Fin m, gen i ^ p = 1 := fun i ↦ by
    dsimp only [gen, e]
    rw [MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul]
    have hzero : p • (Pi.single i (1 : ZMod p) : Fin m → ZMod p) = 0 := by
      ext j; simp [nsmul_eq_mul]
    rw [hzero, ofAdd_zero, MonoidAlgebra.one_def]
  let fwd := charPolyQuotientEval gen hgen
  let bwd := MonoidAlgebra.lift ℚ (CharPolyQuotient p m) (Multiplicative (Fin m → ZMod p))
    (piZModToCharPolyQuotientMonoidHom p m)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · ext v
    simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, MonoidAlgebra.lift_single, one_smul,
      piZModToCharPolyQuotientMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_pow]
    have hX : ∀ i : Fin m, fwd (charPolyQuotientMk p m (MvPolynomial.X i)) = gen i :=
      fun i ↦ by rw [charPolyQuotientEval_mk, MvPolynomial.aeval_X]
    simp_rw [hX, gen, MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul]
    have hprod : ∀ s : Finset (Fin m),
        (∏ i ∈ s, MonoidAlgebra.single
          (Multiplicative.ofAdd ((Multiplicative.toAdd v i).val • e i)) (1 : ℚ)) =
        MonoidAlgebra.single
          (Multiplicative.ofAdd (∑ i ∈ s, (Multiplicative.toAdd v i).val • e i)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MonoidAlgebra.one_def]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MonoidAlgebra.single_mul_single, ← ofAdd_add, one_mul]
    rw [hprod Finset.univ]
    congr 2
    have hsum : (∑ i : Fin m, (Multiplicative.toAdd v i).val • e i) =
        Multiplicative.toAdd v := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [e]
      · exact fun i _ hij ↦ by simp [e, Pi.single_eq_of_ne hij.symm]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    rw [hsum, ofAdd_toAdd]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hf : fwd (Ideal.Quotient.mk (charPolyIdeal p m) (MvPolynomial.X i)) = gen i := by
      simpa [charPolyQuotientMk_def] using charPolyQuotientEval_mk gen hgen (MvPolynomial.X i)
    rw [hf]
    simp only [gen, e, bwd, MonoidAlgebra.lift_single, one_smul, piZModToCharPolyQuotientMonoidHom,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, ← Nat.cast_one, ZMod.val_natCast,
        pow_mod_eq_pow_of_pow_eq_one (charPolyQuotientMk_X_pow p i), pow_one,
        charPolyQuotientMk_def, Ideal.Quotient.mkₐ_eq_mk]
    · exact fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, ZMod.val_zero, pow_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi

@[simp, grind =]
theorem charPolyQuotientEquivPiZMod_mk_X (p : ℕ) [NeZero p] {m : ℕ} (i : Fin m) :
    charPolyQuotientEquivPiZMod p m (charPolyQuotientMk p m (MvPolynomial.X i)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ZMod p))) 1 := by
  rw [charPolyQuotientEquivPiZMod, AlgEquiv.ofAlgHom_apply, charPolyQuotientEval_mk,
    MvPolynomial.aeval_X]

@[simp, grind =]
theorem charPolyQuotientEquivPiZMod_symm_single (p m : ℕ) [NeZero p] (v : Fin m → ZMod p)
    (c : ℚ) :
    (charPolyQuotientEquivPiZMod p m).symm (MonoidAlgebra.single (Multiplicative.ofAdd v) c) =
      c • ∏ i : Fin m, charPolyQuotientMk p m (MvPolynomial.X i) ^ (v i).val := by
  rw [charPolyQuotientEquivPiZMod, AlgEquiv.ofAlgHom_symm_apply, MonoidAlgebra.lift_single]; rfl

/-- `CharPolyQuotient p m` is a free $\mathbb Q$-module for all `p ≠ 0` and `m : ℕ`. -/
scoped instance instModuleFreeCharPolyQuotient (p m : ℕ) [NeZero p] :
    Module.Free ℚ (CharPolyQuotient p m) :=
  have _ : Module.Free ℚ (MonoidAlgebra ℚ (Multiplicative (Fin m → ZMod p))) :=
    Module.Free.of_basis (MonoidAlgebra.basis (Multiplicative (Fin m → ZMod p)) ℚ)
  Module.Free.of_equiv (charPolyQuotientEquivPiZMod p m).symm.toLinearEquiv

/-- `CharPolyQuotient p m` is a finite $\mathbb Q$-module for all `p ≠ 0` and `m : ℕ`. -/
scoped instance instModuleFiniteCharPolyQuotient (p m : ℕ) [NeZero p] :
    Module.Finite ℚ (CharPolyQuotient p m) :=
  have _ : Module.Finite ℚ (MonoidAlgebra ℚ (Multiplicative (Fin m → ZMod p))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (Fin m → ZMod p)) ℚ)
  Module.Finite.equiv (charPolyQuotientEquivPiZMod p m).symm.toLinearEquiv

/-- For any `p ≠ 0` and `m : ℕ`, the quotient algebra `CharPolyQuotient p m` has
$\mathbb Q$-dimension $p^m$. -/
theorem finrank_charPolyQuotient (p m : ℕ) [NeZero p] :
    Module.finrank ℚ (CharPolyQuotient p m) = p ^ m := by
  let b := (MonoidAlgebra.basis (Multiplicative (Fin m → ZMod p)) ℚ).map
    (charPolyQuotientEquivPiZMod p m).symm.toLinearEquiv
  rw [Module.finrank_eq_card_basis b]; simp [ZMod.card]

section FieldQuotientAlgebra

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- Canonical $\mathbb Q$-algebra isomorphism between `CharPolyQuotient p m` and the additive
group algebra `MonoidAlgebra ℚ (Multiplicative F)` induced by `primitivePowerBasis`. -/
noncomputable def charPolyQuotientAlgEquiv (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) :
    CharPolyQuotient p m ≃ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative F) :=
  (charPolyQuotientEquivPiZMod p m).trans
    (MonoidAlgebra.domCongr ℚ ℚ
      (AddEquiv.toMultiplicative (primitivePowerBasis p γ hγ hm).equivFun.toAddEquiv).symm)

theorem charPolyQuotientAlgEquiv_def (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) :
    charPolyQuotientAlgEquiv p γ hγ hm =
      (charPolyQuotientEquivPiZMod p m).trans
        (MonoidAlgebra.domCongr ℚ ℚ
          (AddEquiv.toMultiplicative
            (primitivePowerBasis p γ hγ hm).equivFun.toAddEquiv).symm) := by
  rw [charPolyQuotientAlgEquiv]

@[simp, grind =]
theorem charPolyQuotientAlgEquiv_elemMonomial (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (β : F) :
    charPolyQuotientAlgEquiv p γ hγ hm (charPolyQuotientMk p m (elemMonomial p γ hγ hm β)) =
      MonoidAlgebra.single (Multiplicative.ofAdd β) 1 := by
  apply (charPolyQuotientAlgEquiv p γ hγ hm).symm.injective
  rw [AlgEquiv.symm_apply_apply, charPolyQuotientAlgEquiv_def, AlgEquiv.symm_trans_apply,
    MonoidAlgebra.domCongr_symm, MonoidAlgebra.domCongr_single, MulEquiv.symm_symm]
  have heq : (AddEquiv.toMultiplicative (primitivePowerBasis p γ hγ hm).equivFun.toAddEquiv)
      (Multiplicative.ofAdd β) = Multiplicative.ofAdd (powerCoords p γ hγ hm β) := by
    rw [powerCoords_eq_equivFun]; rfl
  rw [heq, charPolyQuotientEquivPiZMod_symm_single, one_smul, elemMonomial_eq_prod, map_prod]
  simp

@[simp, grind =]
theorem charPolyQuotientAlgEquiv_symm_single (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (β : F) (c : ℚ) :
    (charPolyQuotientAlgEquiv p γ hγ hm).symm (MonoidAlgebra.single (Multiplicative.ofAdd β) c) =
      c • charPolyQuotientMk p m (elemMonomial p γ hγ hm β) := by
  apply (charPolyQuotientAlgEquiv p γ hγ hm).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, charPolyQuotientAlgEquiv_elemMonomial,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Multiplication of monomials in `CharPolyQuotient p m` corresponds to addition in `F`. -/
@[simp, grind =]
theorem charPolyQuotientMk_elemMonomial_mul (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (α β : F) :
    charPolyQuotientMk p m (elemMonomial p γ hγ hm α) *
        charPolyQuotientMk p m (elemMonomial p γ hγ hm β) =
      charPolyQuotientMk p m (elemMonomial p γ hγ hm (α + β)) := by
  apply (charPolyQuotientAlgEquiv p γ hγ hm).injective
  rw [map_mul, charPolyQuotientAlgEquiv_elemMonomial, charPolyQuotientAlgEquiv_elemMonomial,
    charPolyQuotientAlgEquiv_elemMonomial, MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]

/-- The $\mathbb Q$-basis of `CharPolyQuotient p m` indexed by `F` via the classes of the
associated monomials `elemMonomial p γ hγ hm β`. -/
noncomputable def elemMonomialBasis (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) : Module.Basis F ℚ (CharPolyQuotient p m) :=
  ((MonoidAlgebra.basis (Multiplicative F) ℚ).reindex Multiplicative.ofAdd.symm).map
    (charPolyQuotientAlgEquiv p γ hγ hm).symm.toLinearEquiv

theorem elemMonomialBasis_def (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) :
    elemMonomialBasis p γ hγ hm =
      ((MonoidAlgebra.basis (Multiplicative F) ℚ).reindex Multiplicative.ofAdd.symm).map
        (charPolyQuotientAlgEquiv p γ hγ hm).symm.toLinearEquiv := by rw [elemMonomialBasis]

@[simp, grind =]
theorem elemMonomialBasis_apply (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) (β : F) :
    elemMonomialBasis p γ hγ hm β = charPolyQuotientMk p m (elemMonomial p γ hγ hm β) := by
  rw [elemMonomialBasis_def, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, MonoidAlgebra.basis_apply, AlgEquiv.toLinearEquiv_apply,
    charPolyQuotientAlgEquiv_symm_single, one_smul]

end FieldQuotientAlgebra

private noncomputable def zmodExpOf {p m : ℕ} (v : Fin m → ZMod p) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).val)

private lemma zmodExpOf_eq_iff {p m : ℕ} [NeZero p] {v : Fin m → ZMod p} {d : Fin m →₀ ℕ}
    (hd : ∀ i : Fin m, d i < p) : zmodExpOf v = d ↔ v = fun i ↦ (d i : ZMod p) := by
  constructor
  · intro h
    ext i
    have hi : (v i).val = d i := congrArg (fun u : Fin m →₀ ℕ ↦ u i) h
    rw [← hi, ZMod.natCast_zmod_val]
  · rintro rfl
    ext i
    simpa [zmodExpOf] using ZMod.val_natCast_of_lt (hd i)

private lemma zmodExpOf_ne_of_not_lt {p m : ℕ} [NeZero p] (v : Fin m → ZMod p) {d : Fin m →₀ ℕ}
    (hd : ¬ ∀ i : Fin m, d i < p) : zmodExpOf v ≠ d := by
  intro h
  apply hd
  intro i
  have hi : (v i).val = d i := congrArg (fun u : Fin m →₀ ℕ ↦ u i) h
  exact hi ▸ ZMod.val_lt (v i)

/-- Every residue class `r : CharPolyQuotient p m` admits a unique polynomial representative
`f : MvPolynomial (Fin m) ℚ` of degree strictly less than `p` in each variable `X i`. -/
theorem existsUnique_degreeOf_lt_charPolyQuotientMk (p m : ℕ) [NeZero p]
    (r : CharPolyQuotient p m) :
    ∃! f : MvPolynomial (Fin m) ℚ,
      (∀ i : Fin m, MvPolynomial.degreeOf i f < p) ∧ charPolyQuotientMk p m f = r := by
  have hp_pos : 0 < p := NeZero.pos p
  let g := charPolyQuotientEquivPiZMod p m r
  let f₀ : MvPolynomial (Fin m) ℚ :=
    ∑ v : Fin m → ZMod p, MvPolynomial.monomial (zmodExpOf v) (g.coeff (Multiplicative.ofAdd v))
  have hf₀_coeff (d : Fin m →₀ ℕ) : f₀.coeff d = if ∀ i : Fin m, d i < p
      then g.coeff (Multiplicative.ofAdd (fun i ↦ (d i : ZMod p))) else 0 := by
    classical
    simp only [f₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    split_ifs with hd
    · rw [Finset.sum_eq_single (fun i : Fin m ↦ (d i : ZMod p))]
      · simp [(zmodExpOf_eq_iff hd).mpr rfl]
      · exact fun v _ hv ↦ by simp [mt (zmodExpOf_eq_iff hd).mp hv]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun v _ ↦ by simp [zmodExpOf_ne_of_not_lt v hd]
  have hf₀_deg (i : Fin m) : MvPolynomial.degreeOf i f₀ < p := by
    rw [MvPolynomial.degreeOf_lt_iff hp_pos]
    intro d hd
    rw [MvPolynomial.mem_support_iff, hf₀_coeff d] at hd
    by_contra hge
    have hnot : ¬ ∀ j : Fin m, d j < p := fun hall ↦ hge (hall i)
    simp [hnot] at hd
  have hmk_mon (v : Fin m → ZMod p) (c : ℚ) :
      charPolyQuotientEquivPiZMod p m (charPolyQuotientMk p m
        (MvPolynomial.monomial (zmodExpOf v) c)) =
      MonoidAlgebra.single (Multiplicative.ofAdd v) c := by
    apply (charPolyQuotientEquivPiZMod p m).symm.injective
    rw [AlgEquiv.symm_apply_apply, charPolyQuotientEquivPiZMod_symm_single]
    have hmon : MvPolynomial.monomial (zmodExpOf v) c =
        c • ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) ^ (v i).val := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, prod_X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one]; rfl
    rw [hmon, map_smul, map_prod]; simp
  have hf₀_mk : charPolyQuotientMk p m f₀ = r := by
    apply (charPolyQuotientEquivPiZMod p m).injective
    simp only [f₀, map_sum, hmk_mon]
    ext w
    induction w with
    | ofAdd v => classical simp [g, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine ⟨f₀, ⟨hf₀_deg, hf₀_mk⟩, fun f₁ ⟨hf₁_deg, hf₁_mk⟩ ↦ ?_⟩
  have hf₁_decomp : f₁ = ∑ v : Fin m → ZMod p,
      MvPolynomial.monomial (zmodExpOf v) (f₁.coeff (zmodExpOf v)) := by
    ext d
    classical
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : ∀ i : Fin m, d i < p
    · rw [Finset.sum_eq_single (fun i : Fin m ↦ (d i : ZMod p))]
      · simp [(zmodExpOf_eq_iff hd).mpr rfl]
      · exact fun v _ hv ↦ by simp [mt (zmodExpOf_eq_iff hd).mp hv]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · have hsup : d ∉ f₁.support := by
        intro hmem
        exact hd fun i ↦ (MvPolynomial.degreeOf_lt_iff hp_pos).mp (hf₁_deg i) d hmem
      rw [MvPolynomial.notMem_support_iff.mp hsup]
      exact (Finset.sum_eq_zero fun v _ ↦ by simp [zmodExpOf_ne_of_not_lt v hd]).symm
  have hcoeff_eq (v : Fin m → ZMod p) :
      f₁.coeff (zmodExpOf v) = g.coeff (Multiplicative.ofAdd v) := by
    have hmap := congrArg (charPolyQuotientEquivPiZMod p m) hf₁_mk
    rw [hf₁_decomp, map_sum, map_sum] at hmap
    simp only [hmk_mon] at hmap
    have hv := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (Fin m → ZMod p)) ↦
      x.coeff (Multiplicative.ofAdd v)) hmap
    classical simpa [g, MonoidAlgebra.coeff_single, Finsupp.single_apply] using hv
  rw [hf₁_decomp]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hcoeff_eq v]

/-- Every residue class `r : CharPolyQuotient p m` admits a unique polynomial representative
`f : MvPolynomial (Fin m) ℚ` of degree at most `p - 1` in each variable `X i`. -/
theorem existsUnique_degreeOf_le_pred_charPolyQuotientMk (p m : ℕ) [NeZero p]
    (r : CharPolyQuotient p m) :
    ∃! f : MvPolynomial (Fin m) ℚ,
      (∀ i : Fin m, MvPolynomial.degreeOf i f ≤ p - 1) ∧ charPolyQuotientMk p m f = r := by
  have hp_pos : 0 < p := NeZero.pos p
  simpa only [Nat.lt_iff_le_pred hp_pos] using existsUnique_degreeOf_lt_charPolyQuotientMk p m r

end QuotientAlgebra

/-! ### The subspace $\mathbf V_{n+1}$ and Proposition 1 -/

section FiberSubspace

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- Coordinate of `1 : CharPolyQuotient p m` in `elemMonomialBasis`. -/
theorem elemMonomialBasis_repr_one [DecidableEq F] (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
    {m : ℕ} (hm : Module.finrank (ZMod p) F = m) (β : F) :
    (elemMonomialBasis p γ hγ hm).repr 1 β = if β = 0 then 1 else 0 := by
  have h1 : (1 : CharPolyQuotient p m) = elemMonomialBasis p γ hγ hm 0 := by
    rw [elemMonomialBasis_apply, elemMonomial_zero, map_one]
  rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
  aesop

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- The `β`-coordinate of `charPolyQuotientMk p m (fiberCharPoly ... k)` in `elemMonomialBasis` is
`1` when `β ∈ charFiber γ hγ hn k`. -/
theorem elemMonomialBasis_repr_fiberCharPoly_of_mem (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
    {m : ℕ} (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1)
    {k : Fin n} {β : F} (hβ : β ∈ charFiber γ hγ hn k) :
    (elemMonomialBasis p γ hγ hm).repr
      (charPolyQuotientMk p m (fiberCharPoly p γ hγ hm hn k)) β = 1 := by
  classical
  rw [fiberCharPoly_eq_sum_toFinset, map_sum]
  simp_rw [← elemMonomialBasis_apply, map_sum, finsupp_sum_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single β]
  · simp
  · exact fun α _ hαβ ↦ by simp [hαβ]
  · exact fun hnot ↦ absurd (by simpa using hβ) hnot

/-- The `β`-coordinate of `charPolyQuotientMk p m (fiberCharPoly ... k)` in `elemMonomialBasis` is
`0` when `β ∉ charFiber γ hγ hn k`. -/
theorem elemMonomialBasis_repr_fiberCharPoly_of_notMem (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤)
    {m : ℕ} (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1)
    {k : Fin n} {β : F} (hβ : β ∉ charFiber γ hγ hn k) :
    (elemMonomialBasis p γ hγ hm).repr
      (charPolyQuotientMk p m (fiberCharPoly p γ hγ hm hn k)) β = 0 := by
  classical
  rw [fiberCharPoly_eq_sum_toFinset, map_sum]
  simp_rw [← elemMonomialBasis_apply, map_sum, finsupp_sum_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hαβ : α ≠ β := fun heq ↦ hβ (heq ▸ by simpa using hα)
  simp [hαβ]

/-- The $(n + 1)$-element family `fiberBasisQuot p γ hγ hm hn` is linearly independent over
$\mathbb Q$ in `CharPolyQuotient p m`. -/
theorem linearIndependent_fiberBasisQuot (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    LinearIndependent ℚ (fiberBasisQuot p γ hγ hm hn) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hr := congrArg (elemMonomialBasis p γ hγ hm).repr hc
  rw [map_sum, map_zero] at hr
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have h0 := congrArg (fun f : F →₀ ℚ ↦ f 0) hr
    rw [finsupp_sum_apply, Fin.sum_univ_succ, Finsupp.zero_apply] at h0
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, fiberBasisQuot_zero,
      fiberBasisQuot_succ, elemMonomialBasis_repr_one, ↓reduceIte, mul_one] at h0
    have hrest : ∑ k : Fin n, c k.succ *
        (elemMonomialBasis p γ hγ hm).repr
          (charPolyQuotientMk p m (fiberCharPoly p γ hγ hm hn k)) 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [elemMonomialBasis_repr_fiberCharPoly_of_notMem p γ hγ hm hn
          (zero_notMem_charFiber γ hγ hn k), mul_zero]
    linarith
  · obtain ⟨β, hβ⟩ := nonempty_charFiber γ hγ hn k
    have hβ0 : β ≠ 0 := ne_zero_of_mem_charFiber hβ
    have hcoord := congrArg (fun f : F →₀ ℚ ↦ f β) hr
    rw [finsupp_sum_apply, Fin.sum_univ_succ, Finsupp.zero_apply] at hcoord
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, fiberBasisQuot_zero,
      fiberBasisQuot_succ, elemMonomialBasis_repr_one, hβ0, ↓reduceIte, mul_zero, zero_add]
      at hcoord
    rw [Finset.sum_eq_single k] at hcoord
    · rwa [elemMonomialBasis_repr_fiberCharPoly_of_mem p γ hγ hm hn hβ, mul_one] at hcoord
    · intro k' _ hk'
      have hnot : β ∉ charFiber γ hγ hn k' := fun hβ' ↦
        Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hk') hβ' hβ
      rw [elemMonomialBasis_repr_fiberCharPoly_of_notMem p γ hγ hm hn hnot, mul_zero]
    · exact fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem

/-- The family $\{q_0, q_1, \ldots, q_n\}$ forms a $\mathbb Q$-basis of the subspace
`fiberSubspace p γ hγ hm hn`. -/
noncomputable def fiberSubspaceBasis (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    Module.Basis (Fin (n + 1)) ℚ (fiberSubspace p γ hγ hm hn) :=
  (Module.Basis.span (linearIndependent_fiberBasisQuot p γ hγ hm hn)).map
    (LinearEquiv.ofEq _ _ (fiberSubspace_def p γ hγ hm hn).symm)

@[simp, grind =]
theorem coe_fiberSubspaceBasis (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) (j : Fin (n + 1)) :
    (fiberSubspaceBasis p γ hγ hm hn j : CharPolyQuotient p m) =
      fiberBasisQuot p γ hγ hm hn j := by
  rw [fiberSubspaceBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

/-- The subspace `fiberSubspace p γ hγ hm hn` has $\mathbb Q$-dimension $n + 1$. -/
theorem finrank_fiberSubspace (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    Module.finrank ℚ (fiberSubspace p γ hγ hm hn) = n + 1 := by
  rw [Module.finrank_eq_card_basis (fiberSubspaceBasis p γ hγ hm hn), Fintype.card_fin]

/-- Bundled statement of Proposition 1: the $(n + 1)$-element family `fiberBasisQuot` is
$\mathbb Q$-linearly independent, spans the $(n + 1)$-dimensional subspace `fiberSubspace` inside
the $p^m$-dimensional quotient algebra `CharPolyQuotient p m`, and every residue class in
`CharPolyQuotient p m` has a unique polynomial representative of degree at most `p - 1` in each
variable. -/
theorem proposition1_fiberSubspace_basis (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    LinearIndependent ℚ (fiberBasisQuot p γ hγ hm hn) ∧
      Module.finrank ℚ (fiberSubspace p γ hγ hm hn) = n + 1 ∧
      Module.finrank ℚ (CharPolyQuotient p m) = p ^ m ∧
      ∀ r : CharPolyQuotient p m,
        ∃! f : MvPolynomial (Fin m) ℚ,
          (∀ i : Fin m, MvPolynomial.degreeOf i f ≤ p - 1) ∧ charPolyQuotientMk p m f = r :=
  ⟨linearIndependent_fiberBasisQuot p γ hγ hm hn,
    finrank_fiberSubspace p γ hγ hm hn,
    finrank_charPolyQuotient p m,
    existsUnique_degreeOf_le_pred_charPolyQuotientMk p m⟩

end FiberSubspace

/-! ### Counterexamples for variable-count discrepancy (`n ≠ m`) -/

section DiscrepancyCounterexamples

/-- Whenever `n ≠ m` and `p` is prime, the $n$-variable quotient `CharPolyQuotient p n` does not
have $\mathbb Q$-dimension $p^m$. -/
theorem finrank_charPolyQuotient_ne_of_ne {p m n : ℕ} [Fact p.Prime] (hmn : n ≠ m) :
    Module.finrank ℚ (CharPolyQuotient p n) ≠ p ^ m := by
  rw [finrank_charPolyQuotient p n]
  exact fun h ↦ hmn (Nat.pow_right_injective (Fact.out : p.Prime).one_lt h)

/-- Concrete instance of `finrank_charPolyQuotient_ne_of_ne` for the parameters $p = 2, m = 4,
n = 3$ of $\mathbb F_{16}$ (`CharPolyQuotient 2 3` has dimension $8 \neq 16$). -/
theorem finrank_charPolyQuotient_two_three_ne_sixteen :
    Module.finrank ℚ (CharPolyQuotient 2 3) ≠ 2 ^ 4 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact finrank_charPolyQuotient_ne_of_ne (by decide)

/-- Concrete instance of `finrank_charPolyQuotient_ne_of_ne` for the parameters $p = 3, m = 2,
n = 4$ of $\mathbb F_9$ (`CharPolyQuotient 3 4` has dimension $81 \neq 9$). -/
theorem finrank_charPolyQuotient_three_four_ne_nine :
    Module.finrank ℚ (CharPolyQuotient 3 4) ≠ 3 ^ 2 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact finrank_charPolyQuotient_ne_of_ne (by decide)

end DiscrepancyCounterexamples

end Papers.arxiv_2102_07411
