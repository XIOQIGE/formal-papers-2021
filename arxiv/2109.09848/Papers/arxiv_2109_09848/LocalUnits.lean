module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848 (v1), https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.Classification
public import PaperLib.NumberTheory.LocalField.PrincipalLogarithm
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2109_09848.Defs
public import TauCeti.NumberTheory.LocalField.DeepUnits.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.LocalField.Unramified.Reduction
public import TauCeti.NumberTheory.LocalField.Unramified.Rigidity
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.IntegerRing.Padic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.LocalField.UnitsDecomposition

/-!
# Local Units and Extensions of Local Fields

This module formalizes Sections 2 and 3 of Alexandr Beneš, *Counting extensions of imaginary
quadratic fields* (`arXiv:2109.09848v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* **Theorem `\label{mod}`** (`unitsEquivProdUnitZero`, `unitsEquivZPowersProdUnitZero`,
  `unitsEquivProdGradedZeroProdUnitOne`, `unitsEquivZPowersProdGradedZeroProdUnitOne`,
  `unitFiltrationZeroQuotientEquivQuotientUnits`, `unitFiltrationGradedSuccEquivQuotient`):
  multiplicative decompositions of $A^\times$ and $\mathcal{U} = \mathcal{O}_A^\times$ via a
  uniformizer and the unit filtration, together with the quotient identifications
  $\mathcal{U}/\mathcal{U}^{(n)} \cong (\mathcal{O}_A/\mathfrak{m}_A^n)^\times$ and
  $\mathcal{U}^{(n)}/\mathcal{U}^{(n+1)} \cong \mathcal{O}_A/\mathfrak{m}_A$ for $n \ge 1$,
  plus `residueQuotientErratumWitness` documenting the source typo $\mathcal{U}/\mathfrak{m}$.
* **Theorem `\label{log}`** (`deepUnitExpEquiv`, `deepUnitExpEquiv_hasSum_exp`,
  `deepUnitExpEquiv_symm_hasSum_log`, and erratum counterexamples
  `triadicExpDomainErratumCounterexample`, `triadicLogSeriesErratumCounterexample`):
  for a characteristic-`0` non-archimedean local field $A$ and $n > e / (p - 1)$, the continuous
  multiplicative isomorphism $\exp : \mathfrak{m}_A^n \xrightarrow{\sim} \mathcal{U}_A^{(n)}$
  with inverse $\log$ given by convergent $p$-adic power series, together with `ℚ_[3]`
  counterexamples to the source's swapped $\exp$ domain/codomain and $\sum_{k=0}^\infty (-1)^k
  x^k / k$ formula.
* **Theorem `\label{unit}`** (`unitFiltrationOneStructure`, `integerUnitsStructure`,
  `unitsStructure`): for a characteristic-`0` non-archimedean local field $A$ of degree $d$ over
  $\mathbb{Q}_p$ with residue field of order $q$, the multiplicative group decompositions of
  $\mathcal{U}_A^{(1)}$, $\mathcal{O}_A^\times$, and $A^\times$.
* **Section 3 Definition & Theorem `\label{extension}`** (`inertiaDegree_eq_finrank_residueField`,
  `ramificationIndex_eq_toAdd_normalizedValuation`, `isUnramified_iff_ramificationIndex`,
  `localCompletion_inertiaDegree_eq`, `localCompletion_ramificationIndex_eq`,
  `tensorProductEquivPiAdicCompletion`):
  local inertia degrees and ramification indices, compatibility with completions of number-field
  extensions, and $L \otimes_K K_{\mathfrak{p}} \cong \prod_{\mathfrak{q} \mid \mathfrak{p}}
  L_{\mathfrak{q}}$.
* **Theorem `\label{unram}`** (`unramifiedResidueCorrespondence`,
  `unramifiedExtension_equiv_adjoinRoot_of_monic_lift`,
  `unramifiedExtension_equiv_adjoinRoot_lift`): the correspondence between finite unramified
  extensions of $K$ and finite extensions of $\kappa_K$, and lifting a residue-field generator
  polynomial $f(X) \in \kappa_K[X]$ to $K[X]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Topology Filter NumberField
open TauCeti

/-! ### Section 2, Theorem `\label{mod}`: Unit filtration decompositions and quotients -/

section UnitFiltrationMod

variable {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
  [IsNonarchimedeanLocalField A]

/-- Multiplicative splitting $A^\times \cong \mathbb{Z} \times \mathcal{U}_A$ induced by a
uniformizer $\pi \in \mathcal{O}_A$ (`thesis.tex`, line 90). -/
def unitsEquivProdUnitZero {π : 𝒪[A]} (hπ : Irreducible π) :
    Aˣ ≃* Multiplicative ℤ × TauCeti.unitFiltration A 0 :=
  (TauCeti.unitsEquivProd hπ).trans
    (MulEquiv.prodCongr (MulEquiv.refl (Multiplicative ℤ))
      (TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm)

/-- Multiplicative splitting $A^\times \cong (\pi) \times \mathcal{U}_A$ using the subgroup
generated by a uniformizer $\pi \in A^\times$ (`thesis.tex`, line 90). -/
def unitsEquivZPowersProdUnitZero {ϖ : Aˣ} (hϖ : TauCeti.IsUniformizer A ϖ) :
    Aˣ ≃* Subgroup.zpowers ϖ × TauCeti.unitFiltration A 0 :=
  let hval : TauCeti.normalizedValuation A ϖ = .ofAdd 1 :=
    (TauCeti.isUniformizer_def (K := A) ϖ).mp hϖ
  let hzpow : Multiplicative ℤ ≃* Subgroup.zpowers ϖ :=
    { toFun := fun n ↦ ⟨ϖ ^ n.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨n.toAdd, rfl⟩⟩
      invFun := fun g ↦ TauCeti.normalizedValuation A g.1
      left_inv := fun n ↦ by
        simp [map_zpow, hval, ← ofAdd_zsmul]
      right_inv := by
        rintro ⟨_, k, rfl⟩
        ext
        simp [map_zpow, hval, ← ofAdd_zsmul]
      map_mul' := fun m n ↦ by
        ext
        simp [toAdd_mul, zpow_add] }
  (TauCeti.unitsEquivIntProd A ϖ hval).toMulEquiv.trans
    (MulEquiv.prodCongr hzpow (MulEquiv.refl _))

/-- Multiplicative splitting
$A^\times \cong \mathbb{Z} \times (\mathcal{U}_A/\mathcal{U}_A^{(1)}) \times \mathcal{U}_A^{(1)}$
(`thesis.tex`, line 90). -/
def unitsEquivProdGradedZeroProdUnitOne {π : 𝒪[A]} (hπ : Irreducible π) :
    Aˣ ≃* Multiplicative ℤ × TauCeti.UnitFiltrationGraded A 0 × TauCeti.unitFiltration A 1 :=
  (TauCeti.unitsEquivProd hπ).trans
    (MulEquiv.prodCongr (MulEquiv.refl (Multiplicative ℤ))
      ((TauCeti.integerUnitsEquivProd (K := A)).trans
        (MulEquiv.prodCongr
          (TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits (K := A)).symm
          (MulEquiv.refl (TauCeti.unitFiltration A 1)))))

/-- Multiplicative splitting
$A^\times \cong (\pi) \times (\mathcal{U}_A/\mathcal{U}_A^{(1)}) \times \mathcal{U}_A^{(1)}$
(`thesis.tex`, line 90). -/
def unitsEquivZPowersProdGradedZeroProdUnitOne {ϖ : Aˣ} (hϖ : TauCeti.IsUniformizer A ϖ) :
    Aˣ ≃* Subgroup.zpowers ϖ × TauCeti.UnitFiltrationGraded A 0 × TauCeti.unitFiltration A 1 :=
  let e01 : TauCeti.unitFiltration A 0 ≃*
      TauCeti.UnitFiltrationGraded A 0 × TauCeti.unitFiltration A 1 :=
    (TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).trans
      ((TauCeti.integerUnitsEquivProd (K := A)).trans
        (MulEquiv.prodCongr
          (TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits (K := A)).symm
          (MulEquiv.refl (TauCeti.unitFiltration A 1))))
  (unitsEquivZPowersProdUnitZero hϖ).trans
    (MulEquiv.prodCongr (MulEquiv.refl (Subgroup.zpowers ϖ)) e01)

private def unitFiltrationZeroToQuotientUnits (n : ℕ) :
    TauCeti.unitFiltration A 0 →* (𝒪[A] ⧸ (𝓂[A] ^ n : Ideal 𝒪[A]))ˣ :=
  (Units.map (Ideal.Quotient.mk (𝓂[A] ^ n : Ideal 𝒪[A])).toMonoidHom).comp
    (TauCeti.unitFiltrationToIntegerUnits 0)

private lemma ker_unitFiltrationZeroToQuotientUnits {n : ℕ} (hn : 1 ≤ n) :
    (unitFiltrationZeroToQuotientUnits (A := A) n).ker =
      (TauCeti.unitFiltration A n).subgroupOf (TauCeti.unitFiltration A 0) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, unitFiltrationZeroToQuotientUnits,
    MonoidHom.comp_apply, Units.ext_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Units.val_one, ← (Ideal.Quotient.mk (𝓂[A] ^ (m + 1))).map_one,
    Ideal.Quotient.eq]
  have hsub : Units.map (Subring.subtype 𝒪[A]).toMonoidHom
      (TauCeti.unitFiltrationToIntegerUnits 0 u) = (u : Aˣ) :=
    TauCeti.unitsMap_subtype_unitFiltrationToIntegerUnits 0 u
  rw [← hsub, TauCeti.mem_unitFiltration_succ_congr]

private lemma surjective_unitFiltrationZeroToQuotientUnits {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (unitFiltrationZeroToQuotientUnits (A := A) n) := by
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := (𝓂[A] ^ n : Ideal 𝒪[A])) (y : _)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := (𝓂[A] ^ n : Ideal 𝒪[A])) ((y⁻¹ : _) : _)
  have hab : a * b - 1 ∈ (𝓂[A] ^ n : Ideal 𝒪[A]) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ha, hb,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  have habm : a * b - 1 ∈ 𝓂[A] := Ideal.pow_le_self (by omega) hab
  have ha_not : a ∉ 𝓂[A] := by
    intro ham
    have h1 : (1 : 𝒪[A]) ∈ 𝓂[A] := by
      simpa using 𝓂[A].sub_mem (𝓂[A].mul_mem_right b ham) habm
    exact Ideal.IsMaximal.ne_top (inferInstance : 𝓂[A].IsMaximal)
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hua : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp ha_not
  refine ⟨(TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm hua.unit, ?_⟩
  apply Units.ext
  change Ideal.Quotient.mk (𝓂[A] ^ n)
    (TauCeti.unitFiltrationToIntegerUnits 0
      ((TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm hua.unit) : 𝒪[A]) = (y : _)
  have hcoe : (TauCeti.unitFiltrationToIntegerUnits 0
      ((TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm hua.unit) : 𝒪[A]) = a := by
    apply Subtype.coe_injective
    change (((TauCeti.unitFiltrationToIntegerUnits 0
      ((TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm hua.unit) : 𝒪[A]) : A)) =
      ((a : 𝒪[A]) : A)
    rw [TauCeti.coe_unitFiltrationToIntegerUnits,
      TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm]
    exact congrArg (fun z : 𝒪[A] ↦ (z : A)) hua.unit_spec
  rw [hcoe, ha]

/-- For every $n \ge 1$, reduction modulo $\mathfrak{m}_A^n$ identifies
$\mathcal{U}_A / \mathcal{U}_A^{(n)} \cong (\mathcal{O}_A / \mathfrak{m}_A^n)^\times$
(`thesis.tex`, line 92). -/
def unitFiltrationZeroQuotientEquivQuotientUnits {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.unitFiltration A 0 ⧸
        (TauCeti.unitFiltration A n).subgroupOf (TauCeti.unitFiltration A 0) ≃*
      (𝒪[A] ⧸ (𝓂[A] ^ n : Ideal 𝒪[A]))ˣ :=
  QuotientGroup.liftEquiv ((TauCeti.unitFiltration A n).subgroupOf (TauCeti.unitFiltration A 0))
    (surjective_unitFiltrationZeroToQuotientUnits hn)
    (ker_unitFiltrationZeroToQuotientUnits hn).symm

/-- For every $n \ge 1$, the graded piece $\mathcal{U}_A^{(n)} / \mathcal{U}_A^{(n+1)}$ is
isomorphic to the additive group of $\mathcal{O}_A / \mathfrak{m}_A = \kappa_A$, written
multiplicatively (`thesis.tex`, line 92). -/
def unitFiltrationGradedSuccEquivQuotient (m : ℕ) :
    TauCeti.UnitFiltrationGraded A (m + 1) ≃* Multiplicative (𝒪[A] ⧸ 𝓂[A]) :=
  (TauCeti.unitFiltrationGradedSuccEquivResidueField m).toMultiplicative

/-- **Erratum check (`thesis.tex`, line 92)**: the source writes $\mathcal{U}/\mathfrak{m}$ in
place of $\mathcal{O}_A/\mathfrak{m}_A$, even though $0 \in \mathfrak{m}_A$ is not a unit in
$\mathcal{O}_A$, $\mathfrak{m}_A$ is not contained in $\mathcal{U} = \mathcal{O}_A^\times$, and
the graded piece $\mathcal{U}^{(m+1)}/\mathcal{U}^{(m+2)}$ has the cardinality of
$\mathcal{O}_A/\mathfrak{m}_A$. -/
theorem residueQuotientErratumWitness (m : ℕ) :
    (0 : 𝒪[A]) ∈ 𝓂[A] ∧
      (0 : 𝒪[A]) ∉ Set.range ((↑) : 𝒪[A]ˣ → 𝒪[A]) ∧
      ¬ ((𝓂[A] : Set 𝒪[A]) ⊆ Set.range ((↑) : 𝒪[A]ˣ → 𝒪[A])) ∧
      Nat.card (TauCeti.UnitFiltrationGraded A (m + 1)) = Nat.card (𝒪[A] ⧸ 𝓂[A]) := by
  refine ⟨𝓂[A].zero_mem, ?_, ?_, TauCeti.natCard_unitFiltrationGraded_succ m⟩
  · rintro ⟨u, hu⟩
    exact u.ne_zero hu
  · intro hsub
    obtain ⟨u, hu⟩ := hsub 𝓂[A].zero_mem
    exact u.ne_zero hu

end UnitFiltrationMod

/-! ### Section 2, Theorem `\label{log}`: Exponential and logarithm on deep units -/

section ExpLogSection

variable {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
  [IsNonarchimedeanLocalField A]

/-- Continuous multiplicative isomorphism
$\exp : \mathfrak{m}_A^n \xrightarrow{\sim} \mathcal{U}_A^{(n)}$ for $n > e / (p - 1)$, with
inverse $\log$ given by `TauCeti.deepUnitExpLogEquiv` (`thesis.tex`, lines 100–109). -/
def deepUnitExpEquiv {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension A p] {n : ℕ}
    (hn : TauCeti.absoluteRamificationIndex A p < (p - 1) * n) :
    Multiplicative (𝓂[A] ^ n : Ideal 𝒪[A]) ≃ₜ* TauCeti.unitFiltration A n :=
  (TauCeti.deepUnitExpLogEquiv A hn).symm

theorem deepUnitExpEquiv_symm_eq {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension A p] {n : ℕ}
    (hn : TauCeti.absoluteRamificationIndex A p < (p - 1) * n) :
    (deepUnitExpEquiv hn).symm = TauCeti.deepUnitExpLogEquiv A hn := by
  rw [deepUnitExpEquiv, ContinuousMulEquiv.symm_symm]

@[simp]
theorem coe_deepUnitExpEquiv_apply {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension A p]
    {n : ℕ} (hn : TauCeti.absoluteRamificationIndex A p < (p - 1) * n)
    (x : Multiplicative (𝓂[A] ^ n : Ideal 𝒪[A])) :
    ((deepUnitExpEquiv hn x : Aˣ) : A) = NormedSpace.exp ((x.toAdd : 𝒪[A]) : A) :=
  TauCeti.coe_deepUnitExpLogEquiv_symm_apply hn x

@[simp]
theorem coe_deepUnitExpEquiv_symm_apply {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension A p]
    {n : ℕ} (hn : TauCeti.absoluteRamificationIndex A p < (p - 1) * n)
    (u : TauCeti.unitFiltration A n) :
    ((((deepUnitExpEquiv hn).symm u).toAdd : 𝒪[A]) : A) = NormedSpace.log ((u : Aˣ) : A) :=
  TauCeti.coe_deepUnitExpLogEquiv_apply hn u

/-- Power-series expansion $\exp(x) = \sum_{k=0}^\infty x^k / k!$ on $\mathfrak{m}_A^n$ for
$n > e / (p - 1)$ (`thesis.tex`, line 107). -/
theorem deepUnitExpEquiv_hasSum_exp {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension A p]
    {n : ℕ} (hn : TauCeti.absoluteRamificationIndex A p < (p - 1) * n)
    (x : (𝓂[A] ^ n : Ideal 𝒪[A])) :
    HasSum (fun k : ℕ ↦ (x : A) ^ k / (k.factorial : A))
      ((deepUnitExpEquiv hn (Multiplicative.ofAdd x) : Aˣ) : A) := by
  simpa [coe_deepUnitExpEquiv_apply] using TauCeti.hasSum_exp_of_mem_maximalIdeal_pow x hn

/-- Power-series expansion $\log(1 + x) = \sum_{k=1}^\infty (-1)^{k-1} x^k / k$ on
$\mathcal{U}_A^{(n)}$ for $n > e / (p - 1)$ (`thesis.tex`, line 107, corrected for starting index
and sign). -/
theorem deepUnitExpEquiv_symm_hasSum_log {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension A p]
    {n : ℕ} (hn : TauCeti.absoluteRamificationIndex A p < (p - 1) * n)
    (u : TauCeti.unitFiltration A n) :
    HasSum (fun k : ℕ ↦ (-1 : A) ^ k * ((u : Aˣ) - 1 : A) ^ (k + 1) / ((k + 1 : ℕ) : A))
      ((((deepUnitExpEquiv hn).symm u).toAdd : 𝒪[A]) : A) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hu1 : (u : Aˣ) ∈ TauCeti.unitFiltration A 1 := TauCeti.unitFiltration_antitone hn1 u.2
  have hsum := TauCeti.hasSum_log_of_mem_unitFiltration_one p hu1
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
    (-1 : A) ^ (k + 1) / (k : A) * ((u : Aˣ) - 1 : A) ^ k) 1).mpr hsum
  rw [Finset.sum_range_one, pow_one, Nat.cast_zero, div_zero, zero_mul, sub_zero] at hshift
  rw [coe_deepUnitExpEquiv_symm_apply]
  refine hshift.congr_fun fun k ↦ ?_
  rw [pow_succ (-1 : A) (k + 1), pow_succ (-1 : A) k]
  ring

/-- Characteristic-`0` formulation of Theorem `\label{log}` without an explicit
`[FinitePadicExtension]` typeclass parameter (`thesis.tex`, lines 100–109). -/
theorem exists_deepUnitExpEquiv_of_charZero [CharZero A] {n : ℕ}
    (hn : let _ : Fact (TauCeti.residueChar A).Prime := TauCeti.fact_prime_residueChar A
      let _ : TauCeti.FinitePadicExtension A (TauCeti.residueChar A) :=
        TauCeti.finitePadicExtensionOfCharZero A (TauCeti.residueChar A)
      TauCeti.absoluteRamificationIndex A (TauCeti.residueChar A) <
        (TauCeti.residueChar A - 1) * n) :
    Nonempty (Multiplicative (𝓂[A] ^ n : Ideal 𝒪[A]) ≃ₜ* TauCeti.unitFiltration A n) := by
  let _ : Fact (TauCeti.residueChar A).Prime := TauCeti.fact_prime_residueChar A
  let _ : TauCeti.FinitePadicExtension A (TauCeti.residueChar A) :=
    TauCeti.finitePadicExtensionOfCharZero A (TauCeti.residueChar A)
  exact ⟨deepUnitExpEquiv hn⟩

/-- **Erratum counterexample (`thesis.tex`, line 103)**: the source swaps domain and codomain,
writing $\exp : \mathcal{U}^{(n)} \to \mathfrak{m}^n$ with inverse $\log$. On $\mathbb{Q}_3$
($p = 3$, $e = 1$, $n = 1 > 1/2$), the principal unit $u = 1 + 3 = 4 \in \mathcal{U}^{(1)}$
does not lie in $\mathfrak{m}_{\mathbb{Q}_3}$, its exponential series $\sum 4^k / k!$ diverges,
while $\log(4) \in \mathfrak{m}_{\mathbb{Q}_3}$. -/
theorem triadicExpDomainErratumCounterexample :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : TauCeti.FinitePadicExtension ℚ_[3] 3 :=
      TauCeti.FinitePadicExtension.ofInstances ℚ_[3] 3
    ∃ (u : TauCeti.unitFiltration ℚ_[3] 1)
      (hn : TauCeti.absoluteRamificationIndex ℚ_[3] 3 < (3 - 1) * 1),
      ((u : ℚ_[3]ˣ) : ℚ_[3]) = 4 ∧
      (¬ ∃ m ∈ 𝓂[ℚ_[3]], (m : ℚ_[3]) = ((u : ℚ_[3]ˣ) : ℚ_[3])) ∧
      ¬ Summable (fun k : ℕ ↦ ((u : ℚ_[3]ˣ) : ℚ_[3]) ^ k / (k.factorial : ℚ_[3])) ∧
      ((((deepUnitExpEquiv (A := ℚ_[3]) hn).symm u).toAdd : 𝒪[ℚ_[3]]) : ℚ_[3]) =
        NormedSpace.log ((u : ℚ_[3]ˣ) : ℚ_[3]) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : TauCeti.FinitePadicExtension ℚ_[3] 3 :=
    TauCeti.FinitePadicExtension.ofInstances ℚ_[3] 3
  have hn : TauCeti.absoluteRamificationIndex ℚ_[3] 3 < (3 - 1) * 1 := by
    rw [TauCeti.absoluteRamificationIndex_padic]
    norm_num
  have h4_ne : (4 : ℚ_[3]) ≠ 0 := by norm_num
  let u₀ : ℚ_[3]ˣ := Units.mk0 4 h4_ne
  have hu1 : u₀ ∈ TauCeti.unitFiltration ℚ_[3] 1 := by
    rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero
      (TauCeti.Padic.irreducible_natCast_self 3)]
    have h4sub : ((u₀ : ℚ_[3]ˣ) : ℚ_[3]) - 1 = (((3 : ℕ) : 𝒪[ℚ_[3]]) : ℚ_[3]) := by
      rw [show (((3 : ℕ) : 𝒪[ℚ_[3]]) : ℚ_[3]) = (3 : ℚ_[3]) by norm_cast]
      simp [u₀]
      norm_num
    rw [h4sub, pow_one]
  let u : TauCeti.unitFiltration ℚ_[3] 1 := ⟨u₀, hu1⟩
  have hnorm4 : ‖(4 : ℚ_[3])‖ = 1 := by
    have hcop : Nat.Coprime 3 4 := by decide
    rw [show (4 : ℚ_[3]) = (((4 : ℕ) : ℤ_[3]) : ℚ_[3]) by norm_cast, PadicInt.norm_coe]
    exact (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 4)).mpr hcop
  refine ⟨u, hn, rfl, ?_, ?_, coe_deepUnitExpEquiv_symm_apply hn u⟩
  · rintro ⟨m, hm, hm4⟩
    have hle := (TauCeti.Padic.mem_maximalIdeal_pow_iff_norm_le (p := 3) (i := 1)).mp
      (by simpa [pow_one] using hm)
    have hm4' : (m : ℚ_[3]) = 4 := hm4
    rw [hm4', hnorm4] at hle
    norm_num at hle
  · intro hsum
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      ((continuous_norm.tendsto 0).comp hsum.tendsto_atTop_zero) 1 one_pos
    have hK0 := hK K le_rfl
    rw [Real.dist_eq, norm_zero, sub_zero] at hK0
    change |‖(4 : ℚ_[3]) ^ K / (K.factorial : ℚ_[3])‖| < 1 at hK0
    rw [abs_of_nonneg (norm_nonneg _)] at hK0
    have hfac_le : ‖(K.factorial : ℚ_[3])‖ ≤ 1 := by
      rw [show (K.factorial : ℚ_[3]) = (((K.factorial : ℕ) : ℤ_[3]) : ℚ_[3]) by norm_cast,
        PadicInt.norm_coe]
      exact PadicInt.norm_le_one (K.factorial : ℤ_[3])
    have hfac_pos : 0 < ‖(K.factorial : ℚ_[3])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr K.factorial_ne_zero)
    have hge : 1 ≤ ‖(4 : ℚ_[3]) ^ K / (K.factorial : ℚ_[3])‖ := by
      rw [norm_div, norm_pow, hnorm4, one_pow]
      exact (one_le_div hfac_pos).mpr hfac_le
    exact hge.not_gt hK0

/-- **Erratum counterexample (`thesis.tex`, line 107)**: the source writes
$\log(1+x) = \sum_{k=0}^\infty (-1)^k x^k / k$, which has a zero denominator at $k = 0$ and the
opposite sign $(-1)^k$ instead of $(-1)^{k-1}$ for $k \ge 1$. On $\mathbb{Q}_3$ with $x = 3 \in
\mathfrak{m}_{\mathbb{Q}_3}$, the series with $k \ge 1$ and $(-1)^k$ sums to $-\log(4) \ne
\log(4)$. -/
theorem triadicLogSeriesErratumCounterexample :
    ((0 : ℕ) : ℚ_[3]) = 0 ∧
      HasSum (fun k : ℕ ↦
          if k = 0 then (0 : ℚ_[3]) else (-1 : ℚ_[3]) ^ k * (3 : ℚ_[3]) ^ k / k)
        (-NormedSpace.log (1 + (3 : ℚ_[3]))) ∧
      -NormedSpace.log (1 + (3 : ℚ_[3])) ≠ NormedSpace.log (1 + (3 : ℚ_[3])) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : TauCeti.FinitePadicExtension ℚ_[3] 3 :=
    TauCeti.FinitePadicExtension.ofInstances ℚ_[3] 3
  have h4_ne : (4 : ℚ_[3]) ≠ 0 := by norm_num
  let u₀ : ℚ_[3]ˣ := Units.mk0 4 h4_ne
  have hu1 : u₀ ∈ TauCeti.unitFiltration ℚ_[3] 1 := by
    rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero
      (TauCeti.Padic.irreducible_natCast_self 3)]
    have h4sub : ((u₀ : ℚ_[3]ˣ) : ℚ_[3]) - 1 = (((3 : ℕ) : 𝒪[ℚ_[3]]) : ℚ_[3]) := by
      rw [show (((3 : ℕ) : 𝒪[ℚ_[3]]) : ℚ_[3]) = (3 : ℚ_[3]) by norm_cast]
      simp [u₀]
      norm_num
    rw [h4sub, pow_one]
  have hlog := (TauCeti.hasSum_log_of_mem_unitFiltration_one (K := ℚ_[3]) 3 hu1).neg
  have hsum : HasSum (fun k : ℕ ↦
      if k = 0 then (0 : ℚ_[3]) else (-1 : ℚ_[3]) ^ k * (3 : ℚ_[3]) ^ k / k)
      (-NormedSpace.log (1 + (3 : ℚ_[3]))) := by
    rw [show (1 + (3 : ℚ_[3])) = (u₀ : ℚ_[3]) by simp [u₀]; norm_num]
    refine hlog.congr_fun fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [hk, ↓reduceIte, u₀, Units.val_mk0]
      rw [show (4 : ℚ_[3]) - 1 = 3 by norm_num, pow_succ, mul_neg, mul_one, neg_div, neg_mul,
        neg_neg, div_mul_eq_mul_div]
  have hn : TauCeti.absoluteRamificationIndex ℚ_[3] 3 < (3 - 1) * 1 := by
    rw [TauCeti.absoluteRamificationIndex_padic]; norm_num
  have hlog_ne : NormedSpace.log (1 + (3 : ℚ_[3])) ≠ 0 := by
    have hv := TauCeti.valuation_log (K := ℚ_[3]) (p := 3) hn hu1
    intro h0
    have h4sub : ((u₀ : ℚ_[3]ˣ) : ℚ_[3]) - 1 = 3 := by simp [u₀]; norm_num
    have h4eq : ((u₀ : ℚ_[3]ˣ) : ℚ_[3]) = 1 + 3 := by simp [u₀]; norm_num
    rw [h4sub, h4eq, h0, map_zero] at hv
    have h3 : (3 : ℚ_[3]) = 0 := (Valuation.zero_iff _).mp hv.symm
    norm_num at h3
  refine ⟨Nat.cast_zero, hsum, fun heq ↦ hlog_ne ?_⟩
  have h2 : (2 : ℚ_[3]) * NormedSpace.log (1 + (3 : ℚ_[3])) = 0 := by
    linear_combination -heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end ExpLogSection

/-! ### Section 2, Theorem `\label{unit}`: Multiplicative structure of unit groups -/

section UnitStructure

variable {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
  [IsNonarchimedeanLocalField A]

/-- Additive isomorphism $\mathfrak{m}_A^n \cong \mathcal{O}_A$ induced by multiplication by
$\pi^n$ for a uniformizer $\pi \in \mathcal{O}_A$ (`thesis.tex`, line 114). -/
def maximalIdealPowAddEquivIntegerRing {π : 𝒪[A]} (hπ : Irreducible π) (n : ℕ) :
    (𝓂[A] ^ n : Ideal 𝒪[A]) ≃+ 𝒪[A] :=
  let hpow : (𝓂[A] ^ n : Ideal 𝒪[A]) = Ideal.span {π ^ n} := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let mem_span : ∀ x : (𝓂[A] ^ n : Ideal 𝒪[A]), (x : 𝒪[A]) ∈ Ideal.span {π ^ n} :=
    fun x ↦ by rw [← hpow]; exact x.2
  { toFun := fun x ↦ (Ideal.mem_span_singleton.mp (mem_span x)).choose
    invFun := fun y ↦ ⟨π ^ n * y, by rw [hpow]; exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩⟩
    left_inv := fun x ↦
      Subtype.ext ((Ideal.mem_span_singleton.mp (mem_span x)).choose_spec).symm
    right_inv := fun y ↦ by
      apply mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero)
      let hy : (𝓂[A] ^ n : Ideal 𝒪[A]) :=
        ⟨π ^ n * y, by rw [hpow]; exact Ideal.mem_span_singleton.mpr ⟨y, rfl⟩⟩
      exact ((Ideal.mem_span_singleton.mp (mem_span hy)).choose_spec).symm
    map_add' := fun x y ↦ by
      apply mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero)
      have hx := (Ideal.mem_span_singleton.mp (mem_span x)).choose_spec
      have hy := (Ideal.mem_span_singleton.mp (mem_span y)).choose_spec
      have hxy := (Ideal.mem_span_singleton.mp (mem_span (x + y))).choose_spec
      rw [mul_add, ← hx, ← hy, ← hxy]
      rfl }

/-- Additive isomorphism $\mathcal{O}_A \cong \mathbb{Z}_p^{[A : \mathbb{Q}_p]}$
(`thesis.tex`, line 114). -/
theorem nonempty_integerRingAddEquivPiPadicInt {p : ℕ} [Fact p.Prime]
    [TauCeti.FinitePadicExtension A p] :
    Nonempty (𝒪[A] ≃+ (Fin (Module.finrank ℚ_[p] A) → ℤ_[p])) := by
  let _ : Module ℤ_[p] (⊤ : Ideal 𝒪[A]) := TauCeti.integerIdealPadicIntModule A p (⊤ : Ideal 𝒪[A])
  obtain ⟨e⟩ := TauCeti.nonempty_integerIdealEquivPiPadicInt A p (⊤ : Ideal 𝒪[A]) top_ne_bot
  let eTop : 𝒪[A] ≃+ (⊤ : Ideal 𝒪[A]) :=
    { toFun := fun x ↦ ⟨x, Submodule.mem_top⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨eTop.trans e.toLinearEquiv.toAddEquiv⟩

private lemma exists_cyclic_mulEquiv_zmod_pPowerRootsOfUnity (p : ℕ) [Fact p.Prime]
    [TauCeti.FinitePadicExtension A p] :
    ∃ a : ℕ, Nonempty (TauCeti.pPowerRootsOfUnity p A ≃* Multiplicative (ZMod (p ^ a))) := by
  have _ := TauCeti.FinitePadicExtension.charZero A p
  have hpA : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hfin := TauCeti.finite_pPowerRootsOfUnity (K := A) hpA
  obtain ⟨a, ha⟩ := TauCeti.localRootOfUnityOrder_isPow p A hfin
  have hcard : Nat.card (TauCeti.pPowerRootsOfUnity p A) = p ^ a := by
    rw [← TauCeti.localRootOfUnityOrder_def p A hfin, ha]
  have hcyc : IsCyclic (TauCeti.pPowerRootsOfUnity p A) := by
    have heq := TauCeti.pPowerRootsOfUnity_eq_rootsOfUnity_order p A hfin
    rw [heq]
    have : NeZero (TauCeti.localRootOfUnityOrder p A hfin) :=
      ⟨(TauCeti.localRootOfUnityOrder_pos p A hfin).ne'⟩
    infer_instance
  refine ⟨a, ⟨?_⟩⟩
  have e := zmodCyclicMulEquiv hcyc
  rw [hcard] at e
  exact e.symm

private lemma nonempty_range_unitFiltrationOneLogLinearMap_linearEquiv (p : ℕ) [Fact p.Prime]
    [TauCeti.FinitePadicExtension A p] :
    let _ : Module ℤ_[p] (Additive (TauCeti.unitFiltration A 1)) :=
      (TauCeti.isProP_unitFiltration_one A p).module
    let _ : Module ℤ_[p] A := TauCeti.localFieldPadicIntModule A p
    Nonempty (LinearMap.range (TauCeti.unitFiltrationOneLogLinearMap A p) ≃ₗ[ℤ_[p]]
      (Fin (Module.finrank ℚ_[p] A) → ℤ_[p])) := by
  let _ := TauCeti.FinitePadicExtension.charZero A p
  let _ : Module ℤ_[p] (Additive (TauCeti.unitFiltration A 1)) :=
    (TauCeti.isProP_unitFiltration_one A p).module
  let _ : Module ℤ_[p] A := TauCeti.localFieldPadicIntModule A p
  let _ : CharP 𝓀[A] p := TauCeti.charP_residueField A p
  set e := TauCeti.absoluteRamificationIndex A p
  set i := e + 1
  have hi : e < (p - 1) * i :=
    TauCeti.absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self e)
  have hi1 : 1 ≤ i := Nat.le_add_left 1 e
  set I : Ideal 𝒪[A] := 𝓂[A] ^ i
  have hI : I ≠ ⊥ := pow_ne_zero i (IsDiscreteValuationRing.not_a_field 𝒪[A])
  let _ : Module ℤ_[p] I := TauCeti.integerIdealPadicIntModule A p I
  obtain ⟨eI⟩ := TauCeti.nonempty_integerIdealEquivPiPadicInt A p I hI
  let toA : I →ₗ[ℤ_[p]] A :=
    { toFun := fun x ↦ ((x : 𝒪[A]) : A)
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [TauCeti.coe_padicInt_smul_integerIdeal, TauCeti.padicInt_smul_localField] }
  have htoA_inj : Function.Injective toA := fun x y hxy ↦
    Subtype.ext (Subtype.ext hxy)
  let Isub : Submodule ℤ_[p] A := LinearMap.range toA
  let eIsub : Isub ≃ₗ[ℤ_[p]] (Fin (Module.finrank ℚ_[p] A) → ℤ_[p]) :=
    (LinearEquiv.ofInjective toA htoA_inj).symm.trans eI.toLinearEquiv
  let bI : Module.Basis (Fin (Module.finrank ℚ_[p] A)) ℤ_[p] Isub :=
    (Pi.basisFun ℤ_[p] (Fin (Module.finrank ℚ_[p] A))).map eIsub.symm
  have hI_le : Isub ≤ LinearMap.range (TauCeti.unitFiltrationOneLogLinearMap A p) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, hux⟩ := TauCeti.exists_mem_unitFiltration_eq_exp hi x
    have hu1 : u ∈ TauCeti.unitFiltration A 1 := TauCeti.unitFiltration_antitone hi1 hu
    refine ⟨Additive.ofMul ⟨u, hu1⟩, ?_⟩
    rw [TauCeti.unitFiltrationOneLogLinearMap_apply]
    change NormedSpace.log (u : A) = ((x : 𝒪[A]) : A)
    rw [hux, TauCeti.log_exp_of_mem_maximalIdeal_pow hi x]
  let _ := Fintype.ofFinite 𝓀[A]
  obtain ⟨k, -, hcard_k⟩ := FiniteField.card 𝓀[A] p
  set N := (k : ℕ) * e
  have hrel : (TauCeti.unitFiltration A i).relIndex (TauCeti.unitFiltration A 1) = p ^ N := by
    have h0 := TauCeti.relIndex_unitFiltration_add_succ_succ (K := A) 0 e
    simpa [Nat.zero_add, Nat.card_eq_fintype_card, hcard_k, ← pow_mul, N] using h0
  have hmul_mem : ∀ y ∈ LinearMap.range (TauCeti.unitFiltrationOneLogLinearMap A p),
      ((p ^ N : ℕ) : ℤ_[p]) • y ∈ Isub := by
    rintro y ⟨u, rfl⟩
    have hu_pow : (u.toMul : Aˣ) ^ (p ^ N) ∈ TauCeti.unitFiltration A i := by
      rw [← hrel]
      exact Subgroup.pow_relIndex_mem _ u.toMul.2
    obtain ⟨z, hz, hlog⟩ := TauCeti.exists_mem_maximalIdeal_pow_eq_log hi hu_pow
    refine ⟨⟨z, hz⟩, ?_⟩
    change ((z : 𝒪[A]) : A) = ((p ^ N : ℕ) : ℤ_[p]) •
      TauCeti.unitFiltrationOneLogLinearMap A p u
    rw [TauCeti.unitFiltrationOneLogLinearMap_apply, TauCeti.padicInt_smul_localField,
      PadicInt.coe_natCast, map_natCast, ← TauCeti.log_pow_of_mem_unitFiltration_one p u.toMul.2,
      ← Units.val_pow_eq_pow_val, hlog]
  let mulP : LinearMap.range (TauCeti.unitFiltrationOneLogLinearMap A p) →ₗ[ℤ_[p]] Isub :=
    { toFun := fun y ↦ ⟨((p ^ N : ℕ) : ℤ_[p]) • (y : A), hmul_mem y.1 y.2⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun c y ↦ Subtype.ext (smul_comm _ _ _) }
  have hpN_ne : ((p ^ N : ℕ) : A) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
  have hmulP_inj : Function.Injective mulP := by
    intro x y hxy
    have hxyA : ((p ^ N : ℕ) : A) * (x : A) = ((p ^ N : ℕ) : A) * (y : A) := by
      have h := congrArg (fun z : Isub ↦ (z : A)) hxy
      simpa [mulP, TauCeti.padicInt_smul_localField, PadicInt.coe_natCast, map_natCast] using h
    exact Subtype.ext (mul_left_cancel₀ hpN_ne hxyA)
  let S : Submodule ℤ_[p] Isub := LinearMap.range mulP
  obtain ⟨n, bS⟩ := Submodule.basisOfPid bI S
  have h_le : n ≤ Module.finrank ℚ_[p] A := by
    simpa [Fintype.card_fin] using Module.Basis.card_le_card_of_submodule S bI bS
  let _ : Module.Finite ℤ_[p] S := Module.Finite.of_basis bS
  let mulP_from_I : Isub →ₗ[ℤ_[p]] S :=
    { toFun := fun x ↦ ⟨mulP ⟨x.1, hI_le x.2⟩, ⟨⟨x.1, hI_le x.2⟩, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mulP.map_add ⟨x.1, hI_le x.2⟩ ⟨y.1, hI_le y.2⟩)
      map_smul' := fun c x ↦ Subtype.ext (mulP.map_smul c ⟨x.1, hI_le x.2⟩) }
  have hmulP_from_I_inj : Function.Injective mulP_from_I := fun x y hxy ↦
    Subtype.ext (congrArg
      (fun z : LinearMap.range (TauCeti.unitFiltrationOneLogLinearMap A p) ↦ (z : A))
      (hmulP_inj (congrArg Subtype.val hxy)))
  have h_ge : Module.finrank ℚ_[p] A ≤ n := by
    have hfin := LinearMap.finrank_le_finrank_of_injective hmulP_from_I_inj
    rwa [Module.finrank_eq_card_basis bI, Module.finrank_eq_card_basis bS,
      Fintype.card_fin, Fintype.card_fin] at hfin
  have hnd : n = Module.finrank ℚ_[p] A := le_antisymm h_le h_ge
  let bS' : Module.Basis (Fin (Module.finrank ℚ_[p] A)) ℤ_[p] S := bS.reindex (finCongr hnd)
  let eS : S ≃ₗ[ℤ_[p]] (Fin (Module.finrank ℚ_[p] A) → ℤ_[p]) := bS'.equivFun
  exact ⟨(LinearEquiv.ofInjective mulP hmulP_inj).trans eS⟩

/-- Structure theorem for principal units:
$\mathcal{U}_A^{(1)} \cong \mathbb{Z}/(p^a)\mathbb{Z} \times \mathbb{Z}_p^d$
(`thesis.tex`, lines 118–122). -/
theorem unitFiltrationOneStructure (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension A p] :
    ∃ a : ℕ, Nonempty (TauCeti.unitFiltration A 1 ≃*
      Multiplicative (ZMod (p ^ a)) × Multiplicative (Fin (Module.finrank ℚ_[p] A) → ℤ_[p])) := by
  let _ : Module ℤ_[p] (Additive (TauCeti.unitFiltration A 1)) :=
    (TauCeti.isProP_unitFiltration_one A p).module
  let _ : Module ℤ_[p] A := TauCeti.localFieldPadicIntModule A p
  let φ := TauCeti.unitFiltrationOneLogLinearMap A p
  obtain ⟨eR⟩ := nonempty_range_unitFiltrationOneLogLinearMap_linearEquiv (A := A) p
  let bR : Module.Basis (Fin (Module.finrank ℚ_[p] A)) ℤ_[p] (LinearMap.range φ) :=
    (Pi.basisFun ℤ_[p] (Fin (Module.finrank ℚ_[p] A))).map eR.symm
  have hpre : ∀ j : Fin (Module.finrank ℚ_[p] A),
      ∃ u : Additive (TauCeti.unitFiltration A 1), φ.rangeRestrict u = bR j :=
    fun j ↦ by
      obtain ⟨u, hu⟩ := (bR j).2
      exact ⟨u, Subtype.ext hu⟩
  choose u hu using hpre
  let s : LinearMap.range φ →ₗ[ℤ_[p]] Additive (TauCeti.unitFiltration A 1) :=
    bR.constr ℤ_[p] u
  have hs : φ.rangeRestrict.comp s = LinearMap.id := by
    apply bR.ext
    intro j
    apply Subtype.ext
    change φ (s (bR j)) = (bR j : A)
    rw [bR.constr_basis]
    exact congrArg Subtype.val (hu j)
  have hcomp : ∀ y : LinearMap.range φ, φ.rangeRestrict (s y) = y := LinearMap.congr_fun hs
  have hsplit : Additive (TauCeti.unitFiltration A 1) ≃ₗ[ℤ_[p]]
      LinearMap.ker φ × LinearMap.range φ :=
    { toFun := fun x ↦
        (⟨x - s (φ.rangeRestrict x), by
          rw [LinearMap.mem_ker, map_sub]
          have hval : (φ.rangeRestrict (s (φ.rangeRestrict x)) : A) = φ x :=
            congrArg Subtype.val (hcomp (φ.rangeRestrict x))
          change φ x - φ (s (φ.rangeRestrict x)) = 0
          exact sub_eq_zero.mpr hval.symm⟩,
        φ.rangeRestrict x)
      invFun := fun q ↦ q.1.1 + s q.2
      left_inv := fun x ↦ sub_add_cancel x _
      right_inv := by
        rintro ⟨⟨k, hk⟩, y⟩
        have hk' : φ.rangeRestrict k = 0 := Subtype.ext (LinearMap.mem_ker.mp hk)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change k + s y - s (φ.rangeRestrict (k + s y)) = k
          rw [map_add, hk', zero_add, hcomp y, add_sub_cancel_right]
        · change φ (k + s y) = (y : A)
          rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
          exact congrArg Subtype.val (hcomp y)
      map_add' := fun x y ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change x + y - s (φ.rangeRestrict (x + y)) =
            (x - s (φ.rangeRestrict x)) + (y - s (φ.rangeRestrict y))
          rw [map_add, map_add]
          abel
        · exact congrArg Subtype.val ((φ.rangeRestrict).map_add x y)
      map_smul' := fun c x ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change c • x - s (φ.rangeRestrict (c • x)) = c • (x - s (φ.rangeRestrict x))
          rw [map_smul, map_smul, smul_sub]
        · exact congrArg Subtype.val ((φ.rangeRestrict).map_smul c x) }
  have hker_iff : ∀ v : TauCeti.unitFiltration A 1,
      Additive.ofMul v ∈ LinearMap.ker φ ↔ (v : Aˣ) ∈ TauCeti.pPowerRootsOfUnity p A := by
    intro v
    rw [LinearMap.mem_ker]
    change TauCeti.unitFiltrationOneLogLinearMap A p (Additive.ofMul v) = 0 ↔ _
    rw [TauCeti.unitFiltrationOneLogLinearMap_apply]
    exact TauCeti.log_eq_zero_iff_mem_pPowerRootsOfUnity v.2
  have eKer : Multiplicative (LinearMap.ker φ) ≃* TauCeti.pPowerRootsOfUnity p A :=
    let e1 : Multiplicative (LinearMap.ker φ) ≃*
        (TauCeti.pPowerRootsOfUnity p A).subgroupOf (TauCeti.unitFiltration A 1) :=
      { toFun := fun x ↦ ⟨x.toAdd.1.toMul, Subgroup.mem_subgroupOf.mpr
          ((hker_iff x.toAdd.1.toMul).mp x.toAdd.2)⟩
        invFun := fun x ↦ Multiplicative.ofAdd
          ⟨Additive.ofMul x.1, (hker_iff x.1).mpr (Subgroup.mem_subgroupOf.mp x.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let _ : CharP 𝓀[A] p := TauCeti.charP_residueField A p
    e1.trans (Subgroup.subgroupOfEquivOfLe TauCeti.pPowerRootsOfUnity_le_unitFiltration_one)
  obtain ⟨a, ⟨eZMod⟩⟩ := exists_cyclic_mulEquiv_zmod_pPowerRootsOfUnity (A := A) p
  let eProd : Multiplicative (LinearMap.ker φ × LinearMap.range φ) ≃*
      Multiplicative (LinearMap.ker φ) × Multiplicative (LinearMap.range φ) :=
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun x ↦ Multiplicative.ofAdd (x.1.toAdd, x.2.toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eMul : TauCeti.unitFiltration A 1 ≃*
      Multiplicative (LinearMap.ker φ) × Multiplicative (LinearMap.range φ) :=
    (MulEquiv.multiplicativeAdditive (TauCeti.unitFiltration A 1)).symm.trans
      ((hsplit.toAddEquiv.toMultiplicative).trans eProd)
  exact ⟨a, ⟨eMul.trans (MulEquiv.prodCongr (eKer.trans eZMod) eR.toAddEquiv.toMultiplicative)⟩⟩

/-- Structure theorem for the integer unit group:
$\mathcal{O}_A^\times \cong \mathbb{Z}/(q-1)\mathbb{Z} \times \mathbb{Z}/(p^a)\mathbb{Z} \times
\mathbb{Z}_p^d$ (`thesis.tex`, lines 118–122). -/
theorem integerUnitsStructure (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension A p] :
    ∃ a : ℕ, Nonempty (𝒪[A]ˣ ≃*
      Multiplicative (ZMod (Nat.card 𝓀[A] - 1)) × Multiplicative (ZMod (p ^ a)) ×
        Multiplicative (Fin (Module.finrank ℚ_[p] A) → ℤ_[p])) := by
  obtain ⟨a, ⟨e1⟩⟩ := unitFiltrationOneStructure (A := A) p
  have hcard : Nat.card 𝓀[A]ˣ = Nat.card 𝓀[A] - 1 := Nat.card_units 𝓀[A]
  have eRes : 𝓀[A]ˣ ≃* Multiplicative (ZMod (Nat.card 𝓀[A] - 1)) := by
    have e := (zmodCyclicMulEquiv (inferInstance : IsCyclic 𝓀[A]ˣ)).symm
    rwa [hcard] at e
  exact ⟨a, ⟨(TauCeti.integerUnitsEquivProd (K := A)).trans (MulEquiv.prodCongr eRes e1)⟩⟩

/-- Structure theorem for the multiplicative group of a characteristic-`0` local field:
$A^\times \cong \mathbb{Z} \times \mathbb{Z}/(q-1)\mathbb{Z} \times \mathbb{Z}/(p^a)\mathbb{Z}
\times \mathbb{Z}_p^d$ (`thesis.tex`, lines 118–122). -/
theorem unitsStructure (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension A p] :
    ∃ a : ℕ, Nonempty (Aˣ ≃*
      Multiplicative ℤ × Multiplicative (ZMod (Nat.card 𝓀[A] - 1)) ×
        Multiplicative (ZMod (p ^ a)) ×
        Multiplicative (Fin (Module.finrank ℚ_[p] A) → ℤ_[p])) := by
  obtain ⟨a, ⟨eO⟩⟩ := integerUnitsStructure (A := A) p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[A]
  exact ⟨a, ⟨(TauCeti.unitsEquivProd hπ).trans
    (MulEquiv.prodCongr (MulEquiv.refl (Multiplicative ℤ)) eO)⟩⟩

end UnitStructure

/-! ### Section 3: Extensions of local fields (`\label{extension}` and `\label{unram}`) -/

section LocalExtensions

/-- Section 3 Definition (`thesis.tex`, lines 133–135): characterization of the inertia degree
$f_{A/B} = [\kappa_A : \kappa_B]$, the ramification index $e_{A/B} = \nu_A(\pi_B)$, and
unramifiedness $e_{A/B} = 1$. -/
theorem localExtensionInvariants {B A : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] [Algebra B A] [ValuativeExtension B A] [Module.Finite B A]
    {πB : Bˣ} (hπB : TauCeti.IsUniformizer B πB) :
    TauCeti.inertiaDegree B A = Module.finrank 𝓀[B] 𝓀[A] ∧
      (TauCeti.normalizedValuation A (Units.map (algebraMap B A : B →* A) πB)).toAdd =
        (TauCeti.ramificationIndex B A : ℤ) ∧
      (TauCeti.IsUnramified B A ↔ TauCeti.ramificationIndex B A = 1) := by
  refine ⟨TauCeti.inertiaDegree_def B A, ?_,
    TauCeti.isUnramified_iff_ramificationIndex_eq_one B A⟩
  rw [TauCeti.toAdd_normalizedValuation_algebraMap,
    (TauCeti.isUniformizer_def (K := B) πB).mp hπB, toAdd_ofAdd, mul_one]

section NumberFieldCompletions

open scoped TensorProduct NumberField AdicCompletionExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Theorem `\label{extension}` (`thesis.tex`, lines 136–138)**: for a number-field extension
$L/K$ and nonzero primes $\mathfrak{p} \subset \mathcal{O}_K$, $\mathfrak{q} \subset
\mathcal{O}_L$ with $\mathfrak{q} \cap \mathcal{O}_K = \mathfrak{p}$, the completion extension
$L_{\mathfrak{q}}/K_{\mathfrak{p}}$ is a finite extension of non-archimedean local fields whose
inertia degree and ramification index equal $f(\mathfrak{q}/\mathfrak{p})$ and
$e(\mathfrak{q}/\mathfrak{p})$, and $L \otimes_K K_{\mathfrak{p}} \cong
\prod_{\mathfrak{q} \mid \mathfrak{p}} L_{\mathfrak{q}}$. -/
def tensorProductEquivPiAdicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    L ⊗[K] v.adicCompletion K ≃ₐ[v.adicCompletion K]
      (∀ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
        w.1.adicCompletion L) :=
  (Algebra.TensorProduct.commRight K (v.adicCompletion K) L).symm.trans
    (v.adicCompletionSemilocalEquiv K (𝓞 L) L)

theorem localCompletion_inertiaDegree_eq (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    TauCeti.inertiaDegree (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.inertiaDeg (𝓞 K) := by
  rw [TauCeti.inertiaDegree_def,
    IsDedekindDomain.HeightOneSpectrum.finrank_residueField_adicCompletion]

theorem localCompletion_ramificationIndex_eq (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    TauCeti.ramificationIndex (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx (𝓞 K) :=
  IsDedekindDomain.HeightOneSpectrum.ramificationIndex_adicCompletion v w

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem localCompletion_extension_properties (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    Nonempty (v.adicCompletion K →ₐ[K] w.adicCompletion L) ∧
      ValuativeExtension (v.adicCompletion K) (w.adicCompletion L) ∧
      Module.Finite (v.adicCompletion K) (w.adicCompletion L) ∧
      TauCeti.inertiaDegree (v.adicCompletion K) (w.adicCompletion L) =
        w.asIdeal.inertiaDeg (𝓞 K) ∧
      TauCeti.ramificationIndex (v.adicCompletion K) (w.adicCompletion L) =
        w.asIdeal.ramificationIdx (𝓞 K) ∧
      Nonempty (L ⊗[K] v.adicCompletion K ≃ₐ[v.adicCompletion K]
        (∀ q : {q : HeightOneSpectrum (𝓞 L) // q.asIdeal.LiesOver v.asIdeal},
          q.1.adicCompletion L)) :=
  ⟨⟨completionAlgHom v w⟩, inferInstance, inferInstance,
    localCompletion_inertiaDegree_eq v w,
    localCompletion_ramificationIndex_eq v w,
    ⟨tensorProductEquivPiAdicCompletion v⟩⟩

end NumberFieldCompletions

section UnramifiedCorrespondence

open Polynomial

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Theorem `\label{unram}` (correspondence part, `thesis.tex`, lines 142–145)**: finite
unramified extensions of $K$ inside a separable closure correspond bijectively to finite
extensions of $\kappa_K$ by degree and residue field, and $K$-embeddings correspond to
$\kappa_K$-embeddings of residue fields. -/
theorem unramifiedResidueCorrespondence (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] :
    (∀ (k : Type) [Field k] [Algebra 𝓀[K] k] [Module.Finite 𝓀[K] k],
      let f := Module.finrank 𝓀[K] k
      let L := TauCeti.unramifiedExtension K Ω f
      let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L
      let _ := TauCeti.finiteIntermediateFieldTopology K Ω L
      have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L
      have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L
      TauCeti.IsUnramified K L ∧ Nonempty (𝓀[L] ≃ₐ[𝓀[K]] k)) ∧
      (∀ (f : ℕ), f ≠ 0 → ∃! E : IntermediateField K Ω, ∃ _ : FiniteDimensional K E,
        let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω E
        let _ := TauCeti.finiteIntermediateFieldTopology K Ω E
        have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω E
        have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω E
        TauCeti.IsUnramified K E ∧ Module.finrank K E = f) ∧
      (∀ (L M : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
          [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
          [Module.Finite K L] [TauCeti.IsUnramified K L] [Field M] [ValuativeRel M]
          [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M]
          [ValuativeExtension K M] [Module.Finite K M] [TauCeti.IsUnramified K M]
          (φ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[M]),
        ∃! e : L ≃ₐ[K] M, e.toAlgHom.residueFieldHom = φ.toAlgHom) := by
  refine ⟨fun k _ _ _ ↦ ?_, fun f hf ↦ TauCeti.existsUnique_isUnramified_finrank_eq K Ω hf,
    fun L M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ ↦
      TauCeti.IsUnramified.existsUnique_algEquiv_residueFieldHom_eq φ⟩
  dsimp only
  let f := Module.finrank 𝓀[K] k
  let L := TauCeti.unramifiedExtension K Ω f
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K Ω L
  let _ := TauCeti.finiteIntermediateFieldTopology K Ω L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K Ω L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K Ω L
  exact ⟨TauCeti.isUnramified_unramifiedExtension,
    TauCeti.nonempty_residueFieldAlgEquiv_unramifiedExtension K Ω k⟩

private lemma exists_monic_lift_polynomial (R S : Type*) [CommRing R] [Nontrivial R] [CommRing S]
    (σ : R →+* S) (hσ : Function.Surjective σ) {f : S[X]} (hf : f.Monic) :
    ∃ g : R[X], g.Monic ∧ g.map σ = f := by
  classical
  let s : S → R := fun y ↦ if y = 0 then 0 else Function.surjInv hσ y
  have hs : ∀ y, σ (s y) = y := fun y ↦ by
    dsimp only [s]
    split_ifs with hy
    · rw [hy, map_zero]
    · exact Function.surjInv_eq hσ y
  let g : R[X] := ∑ i ∈ Finset.range f.natDegree, C (s (f.coeff i)) * X ^ i + X ^ f.natDegree
  have hg_deg : (∑ i ∈ Finset.range f.natDegree, C (s (f.coeff i)) * X ^ i).natDegree <
      f.natDegree ∨ f.natDegree = 0 := by
    by_cases h0 : f.natDegree = 0
    · exact Or.inr h0
    · left
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero h0, fun i hi ↦ ?_⟩
      rw [Finset.mem_range] at hi
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt hi
  have hg_monic : g.Monic := by
    rcases hg_deg with hlt | h0
    · have hlt_pow : (∑ i ∈ Finset.range f.natDegree, C (s (f.coeff i)) * X ^ i).natDegree <
          (X ^ f.natDegree : R[X]).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        exact hlt
      exact (Polynomial.monic_X_pow f.natDegree).add_of_right
        (Polynomial.degree_lt_degree hlt_pow)
    · simp [g, h0, Polynomial.monic_one]
  have hg_map : g.map σ = f := by
    simp only [g, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, hs]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
    rw [Finset.sum_range_succ, hf.coeff_natDegree, map_one, one_mul]
  exact ⟨g, hg_monic, hg_map⟩

private lemma irreducible_of_adjoinRoot_algEquiv {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    [Algebra k₁ k₂] {f : Polynomial k₁} (e : AdjoinRoot f ≃ₐ[k₁] k₂) :
    Irreducible f :=
  AdjoinRoot.isField_iff_irreducible.mp
    { exists_pair_ne := ⟨0, 1, fun h ↦
        zero_ne_one ((map_zero e).symm.trans ((congrArg e h).trans (map_one e)))⟩
      mul_comm := mul_comm
      mul_inv_cancel := @fun a ha ↦ ⟨e.symm (e a)⁻¹, by
        apply e.injective
        rw [map_mul, map_one, e.apply_symm_apply]
        exact mul_inv_cancel₀ (fun h ↦ ha (e.injective (h.trans (map_zero e).symm)))⟩ }

/-- **Theorem `\label{unram}` (explicit monic lift, `thesis.tex`, lines 142–145)**: if
$L/K$ is a finite unramified extension whose residue field is $\kappa_K[X]/(f(X))$ with $f$ monic,
then for every monic lift $\overline{f}(X) \in \mathcal{O}_K[X]$ of $f$,
$L \cong K[X]/(\overline{f}(X))$. -/
theorem unramifiedExtension_equiv_adjoinRoot_of_monic_lift {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [TauCeti.IsUnramified K L] {f : 𝓀[K][X]} (_hf : f.Monic)
    (e : AdjoinRoot f ≃ₐ[𝓀[K]] 𝓀[L]) {f0 : 𝒪[K][X]} (hf0_monic : f0.Monic)
    (hf0_map : f0.map (IsLocalRing.residue 𝒪[K]) = f) :
    Nonempty (AdjoinRoot (f0.map (algebraMap 𝒪[K] K)) ≃ₐ[K] L) := by
  have hirr_f : Irreducible f := irreducible_of_adjoinRoot_algEquiv e
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hirr_f.squarefree
  let α : 𝓀[L] := e (AdjoinRoot.root f)
  have hα_root : f.aeval α = 0 := by
    change f.aeval (e.toAlgHom (AdjoinRoot.root f)) = 0
    rw [Polynomial.aeval_algHom, AlgHom.comp_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      map_zero]
  have hα_deriv : f.derivative.aeval α ≠ 0 := by
    intro hder
    have hcop : IsCoprime f f.derivative := (Polynomial.separable_def f).mp hsep
    obtain ⟨u, v, huv⟩ := hcop
    have heval := congrArg (aeval α) huv
    rw [map_add, map_mul, map_mul, map_one, hα_root, hder, mul_zero, mul_zero, add_zero] at heval
    exact zero_ne_one heval
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective (R := 𝒪[L]) α
  let g : 𝒪[L][X] := f0.map (algebraMap 𝒪[K] 𝒪[L])
  have hcomp : (IsLocalRing.residue 𝒪[L]).comp (algebraMap 𝒪[K] 𝒪[L]) =
      (algebraMap 𝓀[K] 𝓀[L]).comp (IsLocalRing.residue 𝒪[K]) := by
    ext x
    exact (IsLocalRing.ResidueField.algebraMap_residue x).symm
  have hg_map : g.map (IsLocalRing.residue 𝒪[L]) = f.map (algebraMap 𝓀[K] 𝓀[L]) := by
    simp only [g, Polynomial.map_map]
    rw [← hf0_map, Polynomial.map_map, hcomp]
  have hg_eval : g.eval a₀ ∈ 𝓂[L] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    change (IsLocalRing.residue 𝒪[L]) (g.eval₂ (RingHom.id 𝒪[L]) a₀) = 0
    rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hg_map, ha₀,
      Polynomial.eval_map_algebraMap]
    exact hα_root
  have hg_deriv : IsUnit (Ideal.Quotient.mk 𝓂[L] (g.derivative.eval a₀)) := by
    change IsUnit (IsLocalRing.residue 𝒪[L] (g.derivative.eval₂ (RingHom.id 𝒪[L]) a₀))
    rw [isUnit_iff_ne_zero, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map,
      ← Polynomial.derivative_map, hg_map, ha₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact hα_deriv
  obtain ⟨a, ha_root, ha_sub⟩ := Polynomial.exists_isRoot_sub_mem g hg_eval hg_deriv
  have ha_res : IsLocalRing.residue 𝒪[L] a = α := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact ha_sub
  have hf0_aeval : f0.aeval (a : L) = 0 := by
    have h1 : f0.aeval a = 0 := by
      rwa [← Polynomial.eval_map_algebraMap f0 a]
    change f0.aeval ((IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L) a) = 0
    rw [Polynomial.aeval_algHom, AlgHom.comp_apply, h1, map_zero]
  have ha_int : IsIntegral 𝒪[K] (a : L) := ⟨f0, hf0_monic, hf0_aeval⟩
  let P : 𝒪[K][X] := minpoly 𝒪[K] (a : L)
  have hP_monic : P.Monic := minpoly.monic ha_int
  have hP_dvd : P ∣ f0 := minpoly.isIntegrallyClosed_dvd ha_int hf0_aeval
  have hP_red_dvd : P.map (IsLocalRing.residue 𝒪[K]) ∣ f := by
    rw [← hf0_map]
    exact Polynomial.map_dvd _ hP_dvd
  have hP_red_eval : (P.map (IsLocalRing.residue 𝒪[K])).aeval α = 0 := by
    have hP_aevalO : P.aeval a = 0 := by
      apply Subtype.coe_injective
      change (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L) (P.aeval a) = 0
      rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom]
      exact minpoly.aeval 𝒪[K] (a : L)
    have hmap := Polynomial.map_aeval_eq_aeval_map hcomp.symm P a
    rw [hP_aevalO, map_zero, ha_res] at hmap
    exact hmap.symm
  have hP_red_not_unit : ¬ IsUnit (P.map (IsLocalRing.residue 𝒪[K])) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hmonic : (P.map (IsLocalRing.residue 𝒪[K])).Monic :=
      hP_monic.map (IsLocalRing.residue 𝒪[K])
    have h1 : P.map (IsLocalRing.residue 𝒪[K]) = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
    rw [h1, map_one] at hP_red_eval
    exact one_ne_zero hP_red_eval
  have hP_red_eq : P.map (IsLocalRing.residue 𝒪[K]) = f := by
    rcases hirr_f.dvd_iff.mp hP_red_dvd with hu | hass
    · exact absurd hu hP_red_not_unit
    · exact Polynomial.eq_of_monic_of_associated (hP_monic.map _) _hf hass.symm
  have hP_deg : P.natDegree = f.natDegree := by
    rw [← hP_red_eq, hP_monic.natDegree_map (IsLocalRing.residue 𝒪[K])]
  have hP_eq_f0 : P = f0 := by
    have hf0_deg : f0.natDegree = f.natDegree := by
      rw [← hf0_map, hf0_monic.natDegree_map (IsLocalRing.residue 𝒪[K])]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hP_monic hf0_monic hP_dvd (by omega)).symm
  have hmin : minpoly K (a : L) = f0.map (algebraMap 𝒪[K] K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K ha_int, ← hP_eq_f0]
  have hfin_f : f.natDegree = Module.finrank K L := by
    rw [← AdjoinRoot.powerBasis_dim hirr_f.ne_zero,
      ← (AdjoinRoot.powerBasis hirr_f.ne_zero).finrank, e.toLinearEquiv.finrank_eq,
      ← TauCeti.inertiaDegree_def K L, TauCeti.IsUnramified.inertiaDegree_eq_finrank]
  have hdeg_a : (minpoly K (a : L)).natDegree = Module.finrank K L := by
    rw [hmin, hf0_monic.natDegree_map (algebraMap 𝒪[K] K), ← hP_eq_f0, hP_deg, hfin_f]
  have hadj_top : IntermediateField.adjoin K {(a : L)} = ⊤ := by
    have hle : IntermediateField.adjoin K {(a : L)} ≤ ⊤ := le_top
    apply IntermediateField.eq_of_le_of_finrank_eq hle
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K (a : L)), hdeg_a,
      IntermediateField.finrank_top']
  have hadj_alg_top : Algebra.adjoin K {(a : L)} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (a : L))).mp hadj_top
  let e1 := minpoly.equivAdjoin (R := K) (IsIntegral.of_finite K (a : L))
  let e2 : Algebra.adjoin K {(a : L)} ≃ₐ[K] L :=
    (Subalgebra.equivOfEq _ _ hadj_alg_top).trans Subalgebra.topEquiv
  exact ⟨(AdjoinRoot.algEquivOfEq K (f0.map (algebraMap 𝒪[K] K))
    (minpoly K (a : L)) hmin.symm).trans (e1.trans e2)⟩

/-- **Theorem `\label{unram}` (polynomial lift, `thesis.tex`, lines 142–145)**: if $L/K$ is a
finite unramified extension with $\kappa_L \cong \kappa_K[X]/(f(X))$, then there exists a lift
$\overline{f}(X) \in K[X]$ of $f(X)$ (coming from a degree-preserving lift in $\mathcal{O}_K[X]$)
such that $L \cong K[X]/(\overline{f}(X))$. -/
theorem unramifiedExtension_equiv_adjoinRoot_lift {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [TauCeti.IsUnramified K L] {f : 𝓀[K][X]}
    (e : AdjoinRoot f ≃ₐ[𝓀[K]] 𝓀[L]) :
    ∃ (f0 : 𝒪[K][X]),
      f0.map (IsLocalRing.residue 𝒪[K]) = f ∧
      f0.natDegree = f.natDegree ∧
      Nonempty (AdjoinRoot (f0.map (algebraMap 𝒪[K] K)) ≃ₐ[K] L) := by
  have hirr_f : Irreducible f := irreducible_of_adjoinRoot_algEquiv e
  have hf_ne : f ≠ 0 := hirr_f.ne_zero
  let c : 𝓀[K] := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  let f₁ : 𝓀[K][X] := f * C c⁻¹
  have hf₁_monic : f₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hf_ne
  have hf_eq : f = f₁ * C c := by
    simp only [f₁, mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one]
  have hass : Associated f₁ f :=
    ⟨IsUnit.unit (Polynomial.isUnit_C.mpr (Ne.isUnit hc)), hf_eq.symm⟩
  let e₁ : AdjoinRoot f₁ ≃ₐ[𝓀[K]] 𝓀[L] :=
    (AdjoinRoot.algEquivOfAssociated 𝓀[K] f₁ f hass).trans e
  obtain ⟨g₀, hg₀_monic, hg₀_map⟩ :=
    exists_monic_lift_polynomial 𝒪[K] 𝓀[K] (IsLocalRing.residue 𝒪[K])
      IsLocalRing.residue_surjective hf₁_monic
  obtain ⟨c₀, hc₀⟩ := IsLocalRing.residue_surjective c
  have hc₀_unit : IsUnit c₀ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hc₀]
    exact hc
  let f₀ : 𝒪[K][X] := C c₀ * g₀
  have hf₀_map : f₀.map (IsLocalRing.residue 𝒪[K]) = f := by
    simp [f₀, hc₀, hg₀_map, hf_eq, mul_comm]
  have hf₀_deg : f₀.natDegree = f.natDegree := by
    have h1 : f₀.natDegree = g₀.natDegree :=
      Polynomial.natDegree_C_mul hc₀_unit.ne_zero
    have h2 : g₀.natDegree = f₁.natDegree := by
      rw [← hg₀_map, hg₀_monic.natDegree_map (IsLocalRing.residue 𝒪[K])]
    have h3 : f₁.natDegree = f.natDegree := by
      dsimp only [f₁]
      rw [mul_comm, Polynomial.natDegree_C_mul (inv_ne_zero hc)]
    omega
  obtain ⟨eL⟩ := unramifiedExtension_equiv_adjoinRoot_of_monic_lift hf₁_monic e₁ hg₀_monic hg₀_map
  have hc₀K : algebraMap 𝒪[K] K c₀ ≠ 0 :=
    (map_ne_zero_iff _ Subtype.coe_injective).mpr hc₀_unit.ne_zero
  have hassK : Associated (f₀.map (algebraMap 𝒪[K] K)) (g₀.map (algebraMap 𝒪[K] K)) :=
    ⟨IsUnit.unit (Polynomial.isUnit_C.mpr (Ne.isUnit hc₀K).inv), by
      simp only [f₀, Polynomial.map_mul, Polynomial.map_C, IsUnit.unit_spec]
      rw [mul_comm (C (algebraMap 𝒪[K] K c₀)), mul_assoc, ← C_mul, mul_inv_cancel₀ hc₀K,
        C_1, mul_one]⟩
  exact ⟨f₀, hf₀_map, hf₀_deg,
    ⟨(AdjoinRoot.algEquivOfAssociated K _ _ hassK).trans eL⟩⟩

end UnramifiedCorrespondence

end LocalExtensions

end Papers.arxiv_2109_09848
