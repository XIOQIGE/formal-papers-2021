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

public import Papers.arxiv_2109_09848.IdelesExtensions
public import Papers.arxiv_2109_09848.LocalCharEuler
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Papers.arxiv_2109_09848.ConductorsDiscriminant
import Papers.arxiv_2109_09848.OddPrimeCharacters
import Papers.arxiv_2109_09848.UnramifiedTwoCharacters
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormSubgroup
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Signed Counting Series $f_-(s)$ and Counting-Function Identities

This module formalizes the second half of Section 7 ("Counting function", `thesis.tex`,
lines 451–522) of Alexandr Beneš, *Counting extensions of imaginary quadratic fields*
(`arXiv:2109.09848v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Unit-twisted counting series**: for any global unit $u \in \mathcal{O}_K^\times$ on a totally
  complex field $K$, `unitSignedCountingFunction K u s` converges absolutely on $\mathrm{Re}(s) > 1$
  and equals $\prod_v g_u(s)_v$ (`unitSignedCountingFunction_hasProd`). Specializing to $u = -1$
  recovers $f_-(s)$.
* **Signed counting function theorem** (`thesis.tex`, lines 497–503): Euler product of $f_-(s)$
  and decomposition over primes above $2$, $\mathfrak{p} \notin C$, and $\mathfrak{p} \in C$
  (`signedCountingFunction_summable`, `signedCountingFunction_hasProd`,
  `signedCountingFunction_eq_eulerProduct`, `signedCountingFunction_eq_split_oddSignPrimeSet`),
  together with `signedCountingFunction_firstConditionSet_counterexample` documenting the
  prime-set $C$ complement slip at `thesis.tex`, line 477.
* **Counting function identity** (`thesis.tex`, lines 510–516):
  $f_K(s) = \mathfrak{d}_K^{-2s} \frac{1}{2}(f_0(s) + f_-(s)) - \mathfrak{d}_K^{-2s}$
  (`countingFunction_eq_of_isTotallyComplex_of_odd_classNumber`, plus the general cyclic
  unit-character version `countingFunction_eq_of_unitSignGenerator` covering $\mathbb{Q}(i)$ and
  $\mathbb{Q}(\sqrt{-3})$).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti
open scoped nonZeroDivisors Topology

/-! ### General global-unit-twisted counting series and signed counting function $f_-(s)$ -/

theorem absNorm_eq_pow_inertiaDeg_of_liesOver {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ :=
  (v.natCard_residueField_adicCompletion_eq_absNorm (K := K)).symm.trans
    (natCard_residueField_adicCompletion_eq_pow_inertiaDeg (K := K) hp)

section UnitTwistedCounting

/-- Local unit evaluation sign $\sigma_{u, v}(\chi_v) \in \{+1, -1\} \subset \mathbb{C}$ of a
global unit $u \in \mathcal{O}_K^\times$ at a finite place $v$. -/
def localUnitEvalSign {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) : ℂ :=
  (quadSignHom (χ (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) : ℂ)

theorem localUnitEvalSign_def {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    localUnitEvalSign u v χ =
      (quadSignHom (χ (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) : ℂ) := by
  rfl

/-- Local Euler factor $g_u(s)_v = \sum_\chi \sigma_{u, v}(\chi) N(\mathfrak{p}_v)^{-f_\chi s}$
twisted by a global unit $u \in \mathcal{O}_K^\times$. -/
def unitTwistedLocalFactor {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
    localUnitEvalSign u v χ * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s)

theorem unitTwistedLocalFactor_def {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    unitTwistedLocalFactor u v s =
      ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
        localUnitEvalSign u v χ *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s) := by
  rfl

/-- Signed character count $b_n^{(u)}$ of continuous characters $\chi : \mathbb{I}_K^\infty \to
\mathbb{Z}/2\mathbb{Z}$ of absolute conductor $n$ sending $u \mapsto 0$ minus those sending
$u \mapsto 1$. -/
def unitSignedCharCountExact (K : Type*) [Field K] [NumberField K] (u : (𝓞 K)ˣ) (n : ℕ) : ℤ :=
  (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      absIntegralIdeleConductor χ = n ∧ χ.toMul (unitToIntegralIdele K u) = 1} : ℤ) -
    (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      absIntegralIdeleConductor χ = n ∧ χ.toMul (unitToIntegralIdele K u) ≠ 1} : ℤ)

/-- Unit-twisted counting series $f_u(s) = \sum_{n \ge 1} b_n^{(u)} n^{-s}$. -/
def unitSignedCountingFunction (K : Type*) [Field K] [NumberField K] (u : (𝓞 K)ˣ) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (unitSignedCharCountExact K u n : ℂ)) s

@[simp]
theorem localUnitEvalSign_neg_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    localUnitEvalSign (-1 : (𝓞 K)ˣ) v χ = localCharParitySign χ := by
  rw [localUnitEvalSign, localCharParitySign_def]
  have hu : integralIdeleUnitCoord K v (unitToIntegralIdele K (-1)) =
      negOneLocalUnit (v.adicCompletion K) := by
    apply Subtype.ext; apply Units.ext
    rw [coe_integralIdeleUnitCoord_apply, coe_unitToIntegralIdele_apply, coe_negOneLocalUnit,
      Units.val_neg, Units.val_one]
    change (((v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K (-1)) :
      (v.adicCompletion K)ˣ) : v.adicCompletion K)) = -1
    simp
  rw [hu]

@[simp]
theorem unitTwistedLocalFactor_neg_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    unitTwistedLocalFactor (-1 : (𝓞 K)ˣ) v s = oddLocalFactor v s := by
  simp [unitTwistedLocalFactor, oddLocalFactor_def]

@[simp]
theorem unitSignedCharCountExact_neg_one (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    unitSignedCharCountExact K (-1) n = signedCharCountExact K n := by
  simp only [unitSignedCharCountExact, signedCharCountExact_def, isEvenIntegralIdeleChar_iff, ne_eq]

@[simp]
theorem unitSignedCountingFunction_neg_one (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    unitSignedCountingFunction K (-1) s = signedCountingFunction K s := by
  simp only [unitSignedCountingFunction, signedCountingFunction_def,
    unitSignedCharCountExact_neg_one]

theorem localUnitEvalSign_one {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    localUnitEvalSign u v 1 = 1 := by
  simp [localUnitEvalSign]

theorem norm_localUnitEvalSign_le_one {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    ‖localUnitEvalSign u v χ‖ ≤ 1 := by
  rw [localUnitEvalSign, quadSignHom_apply]
  split_ifs <;> simp

private lemma finprod_localUnitEvalSign_eq {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (u : (𝓞 K)ˣ)
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), localUnitEvalSign u v (localComponent K v χ)) =
      if χ.toMul (unitToIntegralIdele K u) = 1 then 1 else -1 := by
  classical
  have hsupp : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ localUnitEvalSign u v (localComponent K v χ)) ⊆
      (finite_support_localComponent χ).toFinset := by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1; apply hv; dsimp only; rw [h1, localUnitEvalSign_one]
  have hsupp_zmod : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        localComponent K v χ (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) ⊆
      (finite_support_localComponent χ).toFinset := by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1; apply hv; dsimp only; rw [h1, MonoidHom.one_apply]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    integralIdeleChar_eq_finprod_localComponent χ (unitToIntegralIdele K u),
    finprod_eq_prod_of_mulSupport_subset _ hsupp_zmod]
  have hhom : (∏ v ∈ (finite_support_localComponent χ).toFinset,
        localUnitEvalSign u v (localComponent K v χ)) =
      ((quadSignHom (∏ v ∈ (finite_support_localComponent χ).toFinset,
        localComponent K v χ (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) : ℂˣ) :
        ℂ) := by
    rw [map_prod, Units.coe_prod]
    rfl
  rw [hhom, quadSignHom_apply]
  split_ifs <;> simp

private lemma normCoeff_unitEval_eq_unitSignedCharCountExact (K : Type*) [Field K]
    [NumberField K] [IsTotallyComplex K] (u : (𝓞 K)ˣ) (n : ℕ) :
    TauCeti.normCoeff K
        (weightedCharEulerData (localUnitEvalSign (K := K) u)
          (localUnitEvalSign_one u)).toIdealArithmeticFunction n =
      (unitSignedCharCountExact K u n : ℂ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [ArithmeticFunction.map_zero, unitSignedCharCountExact]
    have he1 : IsEmpty {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        absIntegralIdeleConductor χ = 0 ∧ χ.toMul (unitToIntegralIdele K u) = 1} :=
      ⟨fun ⟨χ, h0, _⟩ ↦ (absIntegralIdeleConductor_pos χ).ne' h0⟩
    have he2 : IsEmpty {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        absIntegralIdeleConductor χ = 0 ∧ χ.toMul (unitToIntegralIdele K u) ≠ 1} :=
      ⟨fun ⟨χ, h0, _⟩ ↦ (absIntegralIdeleConductor_pos χ).ne' h0⟩
    simp
  · rw [TauCeti.normCoeff_eq_sum_normFiber]
    let D := weightedCharEulerData (localUnitEvalSign (K := K) u) (localUnitEvalSign_one u)
    let E := integralIdeleDualEquivLocalChars K
    have hterm : ∀ I ∈ TauCeti.normFiber K n,
        D.toIdealArithmeticFunction I =
          ∑ᶠ (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
            (_ : integralIdeleConductor χ = (I : Ideal (𝓞 K))),
            (if χ.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1) := by
      intro I _
      obtain ⟨hfin, heq⟩ := weightedCharEulerData_eq_sum_localCharFamily
        (ω := localUnitEvalSign (K := K) u) (localUnitEvalSign_one u) I
      rw [heq]
      let subEqv : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I : Ideal (𝓞 K))} ≃
          {f : LocalCharFamily K // localCharFamilyConductor f = (I : Ideal (𝓞 K))} :=
        Equiv.subtypeEquiv E fun χ ↦ by rw [integralIdeleConductor_eq_localCharFamilyConductor]
      let _ := Fintype.ofFinite {f : LocalCharFamily K //
        localCharFamilyConductor f = (I : Ideal (𝓞 K))}
      let _ := Fintype.ofEquiv _ subEqv.symm
      rw [← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond,
        finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      refine (Fintype.sum_equiv subEqv _ _ fun χ ↦ ?_).symm
      simpa only [subEqv, E, Equiv.subtypeEquiv_apply,
        integralIdeleDualEquivLocalChars_apply] using (finprod_localUnitEvalSign_eq u χ.1).symm
    rw [Finset.sum_congr rfl hterm]
    let CharFib := {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      absIntegralIdeleConductor χ = n}
    let toSig : CharFib → Σ I : TauCeti.normFiber K n,
        {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))} :=
      fun ⟨χ, hχn⟩ ↦
        ⟨⟨⟨integralIdeleConductor χ,
            mem_nonZeroDivisors_of_ne_zero (integralIdeleConductor_ne_bot χ)⟩,
          (TauCeti.mem_normFiber K).mpr (absIntegralIdeleConductor_def χ ▸ hχn)⟩, ⟨χ, rfl⟩⟩
    let ofSig : (Σ I : TauCeti.normFiber K n,
        {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))}) → CharFib :=
      fun ⟨I, ⟨χ, hχI⟩⟩ ↦ ⟨χ, by
        rw [absIntegralIdeleConductor_def, hχI]
        exact (TauCeti.mem_normFiber K).mp I.2⟩
    let eqvSig : CharFib ≃ Σ I : TauCeti.normFiber K n,
        {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))} :=
      { toFun := toSig
        invFun := ofSig
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, hχI⟩⟩ ↦ by dsimp only at hχI; subst hχI; rfl }
    have _ : ∀ I : TauCeti.normFiber K n,
        Finite {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))} := fun I ↦ by
      have _ := (weightedCharEulerData_eq_sum_localCharFamily
        (ω := localUnitEvalSign (K := K) u) (localUnitEvalSign_one u) I.1).1
      let subI : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))} ≃
          {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
        Equiv.subtypeEquiv E fun χ ↦ by rw [integralIdeleConductor_eq_localCharFamilyConductor]
      exact Finite.of_equiv _ subI.symm
    let _ : ∀ I : TauCeti.normFiber K n,
        Fintype {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))} := fun _ ↦ Fintype.ofFinite _
    let _ : Fintype CharFib := Fintype.ofEquiv _ eqvSig.symm
    have hlhs_sum : (∑ I ∈ TauCeti.normFiber K n,
          ∑ᶠ (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
            (_ : integralIdeleConductor χ = (I : Ideal (𝓞 K))),
            (if χ.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1)) =
        ∑ χ : CharFib, (if χ.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1) := by
      rw [← Finset.sum_coe_sort (TauCeti.normFiber K n)]
      have hinner : ∀ I : TauCeti.normFiber K n,
          (∑ᶠ (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
              (_ : integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))),
              (if χ.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1)) =
            ∑ χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
              integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))},
              (if χ.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1) := fun _ ↦ by
        rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
      simp_rw [hinner]
      rw [← Fintype.sum_sigma
        (f := fun p : Σ I : TauCeti.normFiber K n,
            {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
              integralIdeleConductor χ = (I.1 : Ideal (𝓞 K))} ↦
          if p.2.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1)]
      exact Fintype.sum_equiv eqvSig.symm _ _ fun ⟨_, _⟩ ↦ rfl
    rw [hlhs_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset CharFib))
      (p := fun χ : CharFib ↦ χ.1.toMul (unitToIntegralIdele K u) = 1)]
    have hp : (∑ χ ∈ Finset.univ.filter
          (fun χ : CharFib ↦ χ.1.toMul (unitToIntegralIdele K u) = 1),
          (if χ.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1)) =
        (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = n ∧ χ.toMul (unitToIntegralIdele K u) = 1} : ℂ) := by
      have hc : ∀ χ ∈ Finset.univ.filter
          (fun χ : CharFib ↦ χ.1.toMul (unitToIntegralIdele K u) = 1),
          (if χ.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1) = 1 :=
        fun χ hχ ↦ ite_eq_left (Finset.mem_filter.mp hχ).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Fintype.card_subtype]
      have eq1 : {χ : CharFib // χ.1.toMul (unitToIntegralIdele K u) = 1} ≃
          {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
            absIntegralIdeleConductor χ = n ∧ χ.toMul (unitToIntegralIdele K u) = 1} :=
        ⟨fun ⟨⟨χ, h1⟩, h2⟩ ↦ ⟨χ, h1, h2⟩, fun ⟨χ, h1, h2⟩ ↦ ⟨⟨χ, h1⟩, h2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eq1]
    have hn : (∑ χ ∈ Finset.univ.filter
          (fun χ : CharFib ↦ ¬ χ.1.toMul (unitToIntegralIdele K u) = 1),
          (if χ.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1)) =
        -(Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = n ∧ χ.toMul (unitToIntegralIdele K u) ≠ 1} : ℂ) := by
      have hc : ∀ χ ∈ Finset.univ.filter
          (fun χ : CharFib ↦ ¬ χ.1.toMul (unitToIntegralIdele K u) = 1),
          (if χ.1.toMul (unitToIntegralIdele K u) = 1 then (1 : ℂ) else -1) = -1 :=
        fun χ hχ ↦ ite_eq_right (Finset.mem_filter.mp hχ).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
        ← Fintype.card_subtype]
      have eq2 : {χ : CharFib // ¬ χ.1.toMul (unitToIntegralIdele K u) = 1} ≃
          {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
            absIntegralIdeleConductor χ = n ∧ χ.toMul (unitToIntegralIdele K u) ≠ 1} :=
        ⟨fun ⟨⟨χ, h1⟩, h2⟩ ↦ ⟨χ, h1, h2⟩, fun ⟨χ, h1, h2⟩ ↦ ⟨⟨χ, h1⟩, h2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eq2]
    rw [hp, hn, unitSignedCharCountExact]
    push_cast; ring

/-- Euler-product convergence for `unitSignedCountingFunction K u` on $\mathrm{Re}(s) > 1$. -/
theorem unitSignedCountingFunction_hasProd {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (u : (𝓞 K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (unitSignedCharCountExact K u n : ℂ)) s ∧
      HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ unitTwistedLocalFactor u v s)
        (unitSignedCountingFunction K u s) := by
  let D := weightedCharEulerData (localUnitEvalSign (K := K) u) (localUnitEvalSign_one u)
  have hsum_ideal := summable_idealTerm_weightedCharEulerData
    (localUnitEvalSign_one u) (norm_localUnitEvalSign_le_one u) hs
  have hLsum : LSeriesSummable (TauCeti.normCoeff K D.toIdealArithmeticFunction) s :=
    TauCeti.LSeriesSummable_normCoeff K hsum_ideal
  have hhp := hasProd_weightedCharEulerData
    (localUnitEvalSign_one u) (norm_localUnitEvalSign_le_one u) hs
  have hcongr_coeff : (⇑(TauCeti.normCoeff K D.toIdealArithmeticFunction) : ℕ → ℂ) =
      fun n ↦ (unitSignedCharCountExact K u n : ℂ) :=
    funext (normCoeff_unitEval_eq_unitSignedCharCountExact K u)
  rw [hcongr_coeff] at hLsum hhp
  refine ⟨hLsum, ?_⟩
  rw [unitSignedCountingFunction]
  simpa only [← unitTwistedLocalFactor_def] using hhp

/-- **Signed counting function theorem (`thesis.tex`, lines 497–503)**: on a totally complex
number field $K$ and $\mathrm{Re}(s) > 1$, $f_-(s)$ converges absolutely and equals
$\prod_{\mathfrak{p}} g_-(s)_{\mathfrak{p}}$. -/
theorem signedCountingFunction_summable {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (signedCharCountExact K n : ℂ)) s := by
  simpa using (unitSignedCountingFunction_hasProd (-1 : (𝓞 K)ˣ) hs).1

theorem signedCountingFunction_hasProd {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ oddLocalFactor v s)
      (signedCountingFunction K s) := by
  simpa using (unitSignedCountingFunction_hasProd (-1 : (𝓞 K)ˣ) hs).2

theorem signedCountingFunction_eq_eulerProduct {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    signedCountingFunction K s = ∏' v : HeightOneSpectrum (𝓞 K), oddLocalFactor v s :=
  (signedCountingFunction_hasProd hs).tprod_eq.symm

/-- The set $C$ of odd finite primes of a quadratic field $K$ whose nontrivial local quadratic
character is odd (not inert and lying over $p \equiv 3 \pmod 4$; `thesis.tex`, lines 469–471,
500, and 577–579). -/
def oddSignPrimeSet (K : Type*) [Field K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {v : HeightOneSpectrum (𝓞 K) |
    (2 : 𝓞 K) ∉ v.asIdeal ∧ v.asIdeal.inertiaDeg ℤ = 1 ∧
      ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ p % 4 = 3}

/-- Three-factor decomposition of $f_-(s)$ (`thesis.tex`, lines 500–501, with $C =$
`oddSignPrimeSet K`). -/
theorem signedCountingFunction_eq_split_oddSignPrimeSet {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {s : ℂ} (hs : 1 < s.re) :
    signedCountingFunction K s =
      (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal), oddLocalFactor v s) *
        (∏' v : {v : HeightOneSpectrum (𝓞 K) //
            v ∉ oddSignPrimeSet K ∧ (2 : 𝓞 K) ∉ v.asIdeal},
          (1 + (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))) *
        (∏' v : oddSignPrimeSet K, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))) := by
  classical
  have hsum_odd : Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ‖oddLocalFactor v s - 1‖ :=
    summable_norm_sub_one_of_notMem_two_le hs fun v hv2 ↦ by
      obtain ⟨p, hp, hp2, hvlies⟩ := exists_prime_ne_two_liesOver_of_notMem_two hv2
      let _ := hvlies
      rw [oddLocalFactor_of_liesOver_odd hK hp hp2 s]
      split_ifs
      · rw [add_sub_cancel_left]
      · rw [sub_sub_cancel_left, norm_neg]
  let S₂ : Set (HeightOneSpectrum (𝓞 K)) := {v | (2 : 𝓞 K) ∈ v.asIdeal}
  rw [signedCountingFunction_eq_eulerProduct hs,
    tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_odd S₂]
  have hdyadic : (∏' v : S₂, oddLocalFactor v.1 s) =
      ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal), oddLocalFactor v s := by
    have hfin : Finite S₂ := (finite_primes_above_two K).to_subtype
    let _ := Fintype.ofFinite S₂
    rw [tprod_fintype, ← finprod_eq_prod_of_fintype]
    exact finprod_subtype_eq_finprod_cond (f := fun v ↦ oddLocalFactor v s)
      (fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal)
  rw [hdyadic]
  let OddSub := (S₂ᶜ : Set (HeightOneSpectrum (𝓞 K)))
  have hsum_sub : Summable fun v : OddSub ↦ ‖oddLocalFactor v.1 s - 1‖ :=
    hsum_odd.subtype (· ∈ S₂ᶜ)
  let subC : Set OddSub := {v : OddSub | v.1 ∈ oddSignPrimeSet K}
  rw [tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_sub subC, mul_assoc]
  congr 1
  rw [mul_comm]
  congr 1
  · let eqv1 : (subCᶜ : Set OddSub) ≃
        {v : HeightOneSpectrum (𝓞 K) // v ∉ oddSignPrimeSet K ∧ (2 : 𝓞 K) ∉ v.asIdeal} :=
      ⟨fun ⟨⟨v, hv2⟩, hvc⟩ ↦ ⟨v, hvc, hv2⟩, fun ⟨v, hvc, hv2⟩ ↦ ⟨⟨v, hv2⟩, hvc⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← eqv1.tprod_eq]
    refine tprod_congr fun ⟨⟨v, hv2⟩, hvc⟩ ↦ ?_
    obtain ⟨p, hp, hp2, hvlies⟩ := exists_prime_ne_two_liesOver_of_notMem_two hv2
    let _ := hvlies
    rw [oddLocalFactor_of_liesOver_odd hK hp hp2 s]
    have hcond : v.asIdeal.inertiaDeg ℤ = 2 ∨ p % 4 = 1 := by
      by_contra hnot
      push Not at hnot
      have hi := inertiaDeg_eq_one_or_two_of_finrank_eq_two hK hp (v := v)
      have hi1 : v.asIdeal.inertiaDeg ℤ = 1 := hi.resolve_right hnot.1
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
      have hp3 : p % 4 = 3 := by omega
      exact hvc ⟨hv2, hi1, p, hp, mem_of_liesOver_span_natCast (p := p) (v := v), hp3⟩
    exact ite_eq_left hcond
  · let eqv2 : subC ≃ oddSignPrimeSet K :=
      ⟨fun ⟨⟨v, _⟩, hvC⟩ ↦ ⟨v, hvC⟩, fun ⟨v, hvC⟩ ↦ ⟨⟨v, hvC.1⟩, hvC⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← eqv2.tprod_eq]
    refine tprod_congr fun ⟨⟨v, _⟩, hvC⟩ ↦ ?_
    obtain ⟨_, hi1, p, hp, hpv, hp3⟩ := hvC
    have hp2 : p ≠ 2 := by omega
    have _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_natCast_of_mem hp hpv
    rw [oddLocalFactor_of_liesOver_odd hK hp hp2 s]
    have hnot : ¬ (v.asIdeal.inertiaDeg ℤ = 2 ∨ p % 4 = 1) := by
      rw [hi1, hp3]; decide
    exact ite_eq_right hnot

private lemma signedCountingFunction_firstConditionSet_ne_of_discr_neg_seven
    (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -7) :
    let C_first : Set (HeightOneSpectrum (𝓞 K)) :=
      {v | (2 : 𝓞 K) ∉ v.asIdeal ∧
        (v.asIdeal.inertiaDeg ℤ = 2 ∨ ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ p % 4 = 1)}
    ∃ σ : ℝ, 1 < σ ∧
      signedCountingFunction K (σ : ℂ) ≠
        (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
            oddLocalFactor v (σ : ℂ)) *
          (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ C_first ∧ (2 : 𝓞 K) ∉ v.asIdeal},
            (1 + (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(σ : ℂ)))) *
          (∏' v : C_first, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(σ : ℂ)))) := by
  classical
  intro C_first
  by_contra hall
  push Not at hall
  let S₂ : Set (HeightOneSpectrum (𝓞 K)) := {v | (2 : 𝓞 K) ∈ v.asIdeal}
  let D_true : TauCeti.EulerProductData K :=
    (weightedCharEulerData (localUnitEvalSign (K := K) (-1)) (localUnitEvalSign_one (-1)))
      |>.restrictAway S₂
  let ω_flip : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ :=
    fun _ χ ↦ if χ = 1 then 1 else -localCharParitySign χ
  have hω_flip1 : ∀ v, ω_flip v 1 = 1 := fun _ ↦ ite_eq_left rfl
  have hω_flip_le : ∀ v χ, ‖ω_flip v χ‖ ≤ 1 := fun _ χ ↦ by
    dsimp only [ω_flip]
    split_ifs
    · simp
    · rw [norm_neg, localCharParitySign_def, quadSignHom_apply]
      split_ifs <;> simp
  let D_flip : TauCeti.EulerProductData K :=
    (weightedCharEulerData ω_flip hω_flip1).restrictAway S₂
  have hsum_restrict : ∀ (D : TauCeti.EulerProductData K) {z : ℂ},
      Summable (TauCeti.idealTerm K D.toIdealArithmeticFunction z) →
      Summable (TauCeti.idealTerm K (D.restrictAway S₂).toIdealArithmeticFunction z) := by
    intro D z hD
    refine Summable.of_norm_bounded hD.norm fun I ↦ ?_
    rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def, TauCeti.EulerProductData.restrictAway_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_div, norm_zero]; positivity
  have h7_ram : 7 ∈ NumberField.ramifiedPrimes K := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr (by decide : Nat.Prime 7), hdisc]
    decide
  have hncard7 := NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK h7_ram
  obtain ⟨v7, hv7_mem7, hv7_uniq⟩ :=
    existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one (by decide : Nat.Prime 7) hncard7
  have hvlies7 : v7.asIdeal.LiesOver (Ideal.span {((7 : ℕ) : ℤ)}) :=
    liesOver_span_natCast_of_mem (by decide : Nat.Prime 7) hv7_mem7
  have _ := hvlies7
  have hN7 : Ideal.absNorm v7.asIdeal = 7 :=
    NumberField.absNorm_eq_of_mem_ramifiedPrimes hK h7_ram v7.asIdeal
  have hv7_not2 : (2 : 𝓞 K) ∉ v7.asIdeal := fun h2 ↦ by
    have hvlies2 : v7.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) :=
      liesOver_span_natCast_of_mem Nat.prime_two h2
    have heq_span : Ideal.span {(2 : ℤ)} = Ideal.span {(7 : ℤ)} :=
      (Ideal.LiesOver.over (p := Ideal.span {((2 : ℕ) : ℤ)}) (P := v7.asIdeal)).trans
        (Ideal.LiesOver.over (p := Ideal.span {((7 : ℕ) : ℤ)}) (P := v7.asIdeal)).symm
    have h72 : (7 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
      heq_span.symm ▸ Ideal.subset_span (Set.mem_singleton (7 : ℤ))
    rw [Ideal.mem_span_singleton] at h72
    omega
  have hv7_primeTo : Ideal.IsPrimeTo v7.asIdeal S₂ :=
    Ideal.isPrimeTo_iff.mpr ⟨v7.ne_bot, fun w hw hdvd ↦ hv7_not2 (by
      have hle : v7.asIdeal ≤ w.asIdeal := Ideal.dvd_iff_le.mp hdvd
      have heq := (v7.isPrime.isMaximal v7.ne_bot).eq_of_le w.isPrime.ne_top hle
      rwa [heq])⟩
  have hfib7 : TauCeti.normFiber K 7 = {v7.primeIdealPow 1} := by
    ext I
    rw [TauCeti.mem_normFiber, Finset.mem_singleton]
    constructor
    · intro hNI
      have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
      have hI_nt : (I : Ideal (𝓞 K)) ≠ ⊤ := fun ht ↦ by
        rw [ht, Ideal.absNorm_top] at hNI; omega
      obtain ⟨P, hP_prime, hle⟩ := Ideal.exists_le_maximal (I : Ideal (𝓞 K)) hI_nt
      have hP_dvd : P ∣ (I : Ideal (𝓞 K)) := Ideal.dvd_iff_le.mpr hle
      obtain ⟨J, hIJ⟩ := hP_dvd
      have hP_ne : P ≠ ⊥ := fun hb ↦ hI_ne (by simp [hIJ, hb])
      have hNP_dvd : Ideal.absNorm P ∣ 7 := by
        rw [← hNI, hIJ, map_mul]; exact dvd_mul_right _ _
      let wP : HeightOneSpectrum (𝓞 K) := ⟨P, hP_prime.isPrime, hP_ne⟩
      have hNP_gt1 : 1 < Ideal.absNorm P := NumberField.HeightOneSpectrum.one_lt_absNorm wP
      have hNP7 : Ideal.absNorm P = 7 :=
        ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 7) hNP_gt1.ne').mp hNP_dvd).symm
      have hNJ1 : Ideal.absNorm J = 1 := by
        have hm := congrArg Ideal.absNorm hIJ
        rw [hNI, map_mul, hNP7] at hm; omega
      have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hNJ1
      rw [hJ_top, Ideal.mul_top] at hIJ
      have h7P : ((7 : ℕ) : 𝓞 K) ∈ wP.asIdeal := by
        have hm := Ideal.absNorm_mem P
        rw [hNP7] at hm
        exact hm
      have hwP_eq : wP = v7 := hv7_uniq wP h7P
      apply Subtype.ext
      rw [v7.coe_primeIdealPow, pow_one, hIJ, ← hwP_eq]
    · rintro rfl
      rw [v7.absNorm_primeIdealPow, pow_one]
      exact hN7
  obtain ⟨χ7, hχ7_ne, hχ7_uniq⟩ := existsUnique_nontrivial_char_of_notMem_two hv7_not2
  have hv7_odd : ¬ IsEvenLocalChar χ7 := by
    rw [not_isEvenLocalChar_nontrivial_iff_of_finrank_eq_two hK (by decide : Nat.Prime 7)
      (by decide) hχ7_ne]
    refine ⟨?_, by decide⟩
    have hN_pow := absNorm_eq_pow_inertiaDeg_of_liesOver (by decide : Nat.Prime 7) v7
    rw [hN7] at hN_pow
    have h1 : 7 ^ 1 = 7 ^ v7.asIdeal.inertiaDeg ℤ := by simpa using hN_pow
    exact (Nat.pow_right_injective (by decide : 2 ≤ 7) h1).symm
  have hsum_chi7 : ∀ ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ,
      localConductorSum ω v7 1 = ω v7 χ7 := fun ω ↦ by
    have _ : CharZero (v7.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v7.adicCompletion K)).injective
    let _ := Fintype.ofFinite
      (TauCeti.unitFiltration (v7.adicCompletion K) 0 →* Multiplicative (ZMod 2))
    have huniv : (Finset.univ :
        Finset (TauCeti.unitFiltration (v7.adicCompletion K) 0 →* Multiplicative (ZMod 2))) =
        {1, χ7} := by
      ext χ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact eq_or_ne χ 1 |>.imp_right (hχ7_uniq χ)
    rw [localConductorSum_def]
    have h1 : (∑ᶠ (χ : TauCeti.unitFiltration (v7.adicCompletion K) 0 →* Multiplicative (ZMod 2))
          (_ : localArtinConductor χ = 1), ω v7 χ) =
        ∑ χ : TauCeti.unitFiltration (v7.adicCompletion K) 0 →* Multiplicative (ZMod 2),
          if localArtinConductor χ = 1 then ω v7 χ else 0 := by
      rw [← finsum_eq_sum_of_fintype]
      refine finsum_congr fun χ ↦ ?_
      by_cases hc : localArtinConductor χ = 1 <;> simp [hc]
    rw [h1, huniv, Finset.sum_pair hχ7_ne.symm, localArtinConductor_one,
      localArtinConductor_eq_one_of_notMem_two hv7_not2 hχ7_ne]
    simp
  have hc_true : TauCeti.normCoeff K D_true.toIdealArithmeticFunction 7 = -1 := by
    rw [TauCeti.normCoeff_eq_sum_normFiber, hfib7, Finset.sum_singleton]
    have hp2 : Ideal.IsPrimeTo (v7.primeIdealPow 1 : Ideal (𝓞 K)) S₂ := by
      rw [v7.coe_primeIdealPow, pow_one]; exact hv7_primeTo
    rw [TauCeti.EulerProductData.restrictAway_apply, ite_eq_left hp2,
      weightedCharEulerData_primeIdealPow (localUnitEvalSign_one (-1)),
      hsum_chi7, localUnitEvalSign_neg_one, localCharParitySign_eq_neg_one_of_not_isEven hv7_odd]
  have hc_flip : TauCeti.normCoeff K D_flip.toIdealArithmeticFunction 7 = 1 := by
    rw [TauCeti.normCoeff_eq_sum_normFiber, hfib7, Finset.sum_singleton]
    have hp2 : Ideal.IsPrimeTo (v7.primeIdealPow 1 : Ideal (𝓞 K)) S₂ := by
      rw [v7.coe_primeIdealPow, pow_one]; exact hv7_primeTo
    rw [TauCeti.EulerProductData.restrictAway_apply, ite_eq_left hp2,
      weightedCharEulerData_primeIdealPow hω_flip1, hsum_chi7]
    dsimp only [ω_flip]
    rw [ite_eq_right hχ7_ne, localCharParitySign_eq_neg_one_of_not_isEven hv7_odd, neg_neg]
  have habs_true : LSeries.abscissaOfAbsConv
      (TauCeti.normCoeff K D_true.toIdealArithmeticFunction) < ⊤ := by
    have hs2 := hsum_restrict _
      (summable_idealTerm_weightedCharEulerData (localUnitEvalSign_one (-1))
        (norm_localUnitEvalSign_le_one (-1)) (by norm_num : 1 < (2 : ℂ).re))
    exact lt_of_le_of_lt (TauCeti.LSeriesSummable_normCoeff K hs2).abscissaOfAbsConv_le (by simp)
  have habs_flip : LSeries.abscissaOfAbsConv
      (TauCeti.normCoeff K D_flip.toIdealArithmeticFunction) < ⊤ := by
    have hs2 := hsum_restrict _
      (summable_idealTerm_weightedCharEulerData hω_flip1 hω_flip_le
        (by norm_num : 1 < (2 : ℂ).re))
    exact lt_of_le_of_lt (TauCeti.LSeriesSummable_normCoeff K hs2).abscissaOfAbsConv_le (by simp)
  have hev_eq :
      (fun σ : ℝ ↦ LSeries (TauCeti.normCoeff K D_true.toIdealArithmeticFunction) σ) =ᶠ[atTop]
        fun σ : ℝ ↦ LSeries (TauCeti.normCoeff K D_flip.toIdealArithmeticFunction) σ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
    have hσC : 1 < (σ : ℂ).re := by simpa using hσ
    have h2_unram : 2 ∉ NumberField.ramifiedPrimes K := by
      rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hdisc]; decide
    have h2_prod_ne : (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        oddLocalFactor v (σ : ℂ)) ≠ 0 := by
      let S₂f : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
      have hfprod : (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          oddLocalFactor v (σ : ℂ)) = ∏ v ∈ S₂f, oddLocalFactor v (σ : ℂ) :=
        finprod_cond_eq_prod_of_cond_iff _ fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
      rw [hfprod]
      refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ ?_
      have hv2 : (2 : 𝓞 K) ∈ v.asIdeal := (finite_primes_above_two K).mem_toFinset.mp hv
      have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
        liesOver_span_natCast_of_mem Nat.prime_two hv2
      have hunram : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) := by
        rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at h2_unram
        exact h2_unram Nat.prime_two
      have _ := PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
      have _ : Algebra.IsUnramifiedAt ℤ v.asIdeal := hunram v.asIdeal v.isPrime inferInstance
      have he1 : v.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one (R := ℤ) v.asIdeal
      have hval : oddLocalFactor v (σ : ℂ) =
          1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * (σ : ℂ)) := by
        rcases inertiaDeg_eq_one_or_two_of_finrank_eq_two hK Nat.prime_two (v := v) with hf1 | hf2
        · exact oddLocalFactor_split_two hv2 he1 hf1 (σ : ℂ)
        · exact oddLocalFactor_inert_two hv2 he1 hf2 (σ : ℂ)
      rw [hval, show -2 * (σ : ℂ) = -(2 * (σ : ℂ)) by ring]
      intro h0
      have h1 : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * (σ : ℂ))) = 1 := (sub_eq_zero.mp h0).symm
      have hgt := v.one_lt_norm_absNorm_cpow (s := 2 * (σ : ℂ)) (by simp; linarith)
      have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * (σ : ℂ)))‖ < 1 := by
        rw [Complex.cpow_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hef_restrict : ∀ (D : TauCeti.EulerProductData K) (v : HeightOneSpectrum (𝓞 K)),
        (D.restrictAway S₂).eulerFactor v (σ : ℂ) =
          if (2 : 𝓞 K) ∈ v.asIdeal then 1 else D.eulerFactor v (σ : ℂ) := by
      intro D v
      rw [TauCeti.EulerProductData.eulerFactor_eq_tsum]
      by_cases hv2 : (2 : 𝓞 K) ∈ v.asIdeal
      · rw [ite_eq_left hv2, tsum_eq_single 0]
        · rw [v.primeIdealPow_zero, TauCeti.idealTerm_def]
          have h1_one : (D.restrictAway S₂).toIdealArithmeticFunction 1 = 1 :=
            (D.restrictAway S₂).isMultiplicative.1
          rw [h1_one, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top]
          simp
        · intro e he0
          have hnot_pt : ¬ Ideal.IsPrimeTo (v.primeIdealPow e : Ideal (𝓞 K)) S₂ := fun hpt ↦
            (Ideal.isPrimeTo_iff.mp hpt).2 v hv2
              (by rw [v.coe_primeIdealPow]; exact dvd_pow_self _ he0)
          rw [TauCeti.idealTerm_def]
          change ((D.restrictAway S₂) (v.primeIdealPow e) : ℂ) / _ = 0
          rw [TauCeti.EulerProductData.restrictAway_apply, ite_eq_right hnot_pt, zero_div]
      · rw [ite_eq_right hv2, TauCeti.EulerProductData.eulerFactor_eq_tsum]
        refine tsum_congr fun e ↦ ?_
        have hpt : Ideal.IsPrimeTo (v.primeIdealPow e : Ideal (𝓞 K)) S₂ := by
          rw [v.coe_primeIdealPow]
          exact (Ideal.isPrimeTo_iff.mpr ⟨v.ne_bot, fun w hw hdvd ↦ hv2 (by
            have heq := (v.isPrime.isMaximal v.ne_bot).eq_of_le w.isPrime.ne_top
              (Ideal.dvd_iff_le.mp hdvd)
            rwa [heq])⟩).pow e
        rw [TauCeti.idealTerm_def, TauCeti.idealTerm_def]
        change ((D.restrictAway S₂) (v.primeIdealPow e) : ℂ) / _ = (D (v.primeIdealPow e) : ℂ) / _
        rw [TauCeti.EulerProductData.restrictAway_apply, ite_eq_left hpt]
    have hef_true : ∀ v : HeightOneSpectrum (𝓞 K),
        D_true.eulerFactor v (σ : ℂ) =
          if (2 : 𝓞 K) ∈ v.asIdeal then 1 else oddLocalFactor v (σ : ℂ) := fun v ↦ by
      rw [hef_restrict, eulerFactor_weightedCharEulerData (localUnitEvalSign_one (-1)),
        ← unitTwistedLocalFactor_def, unitTwistedLocalFactor_neg_one]
    have hef_flip : ∀ v : HeightOneSpectrum (𝓞 K),
        D_flip.eulerFactor v (σ : ℂ) =
          if (2 : 𝓞 K) ∈ v.asIdeal then 1
          else if v ∈ C_first then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))
          else 1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)) := fun v ↦ by
      rw [hef_restrict]
      by_cases hv2 : (2 : 𝓞 K) ∈ v.asIdeal
      · rw [ite_eq_left hv2, ite_eq_left hv2]
      · rw [ite_eq_right hv2, ite_eq_right hv2, eulerFactor_weightedCharEulerData hω_flip1]
        have _ : CharZero (v.adicCompletion K) :=
          charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
        let _ := Fintype.ofFinite
          (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
        obtain ⟨χ₁, hχ₁_ne, hχ₁_uniq⟩ := existsUnique_nontrivial_char_of_notMem_two hv2
        have huniv : (Finset.univ :
            Finset (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))) =
            {1, χ₁} := by
          ext χ
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact eq_or_ne χ 1 |>.imp_right (hχ₁_uniq χ)
        rw [finsum_eq_sum_of_fintype, huniv, Finset.sum_pair hχ₁_ne.symm, localArtinConductor_one,
          localArtinConductor_eq_one_of_notMem_two hv2 hχ₁_ne]
        dsimp only [ω_flip]
        rw [ite_eq_left rfl, ite_eq_right hχ₁_ne]
        simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one,
          Nat.cast_one, neg_one_mul]
        obtain ⟨p, hp, hp2, hvlies⟩ := exists_prime_ne_two_liesOver_of_notMem_two hv2
        let _ := hvlies
        have hC_iff : v ∈ C_first ↔ (v.asIdeal.inertiaDeg ℤ = 2 ∨ p % 4 = 1) := by
          constructor
          · rintro ⟨_, hi2 | ⟨q, hq, hqv, hq1⟩⟩
            · exact Or.inl hi2
            · have hqlies := liesOver_span_natCast_of_mem hq hqv
              have heq_span : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} :=
                (Ideal.LiesOver.over (p := Ideal.span {((p : ℕ) : ℤ)}) (P := v.asIdeal)).trans
                  (Ideal.LiesOver.over (p := Ideal.span {((q : ℕ) : ℤ)}) (P := v.asIdeal)).symm
              have hpq_dvd : p ∣ q := Int.natCast_dvd_natCast.mp
                (Ideal.mem_span_singleton.mp (heq_span ▸ Ideal.subset_span rfl))
              have hpq : p = q := ((Nat.Prime.dvd_iff_eq hq hp.ne_one).mp hpq_dvd).symm
              exact Or.inr (hpq ▸ hq1)
          · intro hc
            refine ⟨hv2, hc.imp_right fun hp1 ↦
              ⟨p, hp, mem_of_liesOver_span_natCast (p := p) (v := v), hp1⟩⟩
        by_cases hvC : v ∈ C_first
        · have hev : IsEvenLocalChar χ₁ :=
            (isEvenLocalChar_nontrivial_iff_of_finrank_eq_two hK hp hp2 hχ₁_ne).mpr
              (hC_iff.mp hvC)
          rw [ite_eq_left hvC, localCharParitySign_eq_one_of_isEven hev]; ring
        · have hnev : ¬ IsEvenLocalChar χ₁ := fun hev ↦
            hvC (hC_iff.mpr
              ((isEvenLocalChar_nontrivial_iff_of_finrank_eq_two hK hp hp2 hχ₁_ne).mp hev))
          rw [ite_eq_right hvC, localCharParitySign_eq_neg_one_of_not_isEven hnev]; ring
    have hprod_true := D_true.hasProd_eulerFactor
      (hsum_restrict _
        (summable_idealTerm_weightedCharEulerData (localUnitEvalSign_one (-1))
          (norm_localUnitEvalSign_le_one (-1)) hσC))
    have hprod_flip := D_flip.hasProd_eulerFactor
      (hsum_restrict _
        (summable_idealTerm_weightedCharEulerData hω_flip1 hω_flip_le hσC))
    rw [← hprod_true.tprod_eq, ← hprod_flip.tprod_eq]
    refine mul_left_cancel₀ h2_prod_ne ?_
    have hsum_odd : Summable fun v : HeightOneSpectrum (𝓞 K) ↦
        ‖oddLocalFactor v (σ : ℂ) - 1‖ :=
      summable_norm_sub_one_of_notMem_two_le hσC fun v hv2 ↦ by
        obtain ⟨p, hp, hp2, hvlies⟩ := exists_prime_ne_two_liesOver_of_notMem_two hv2
        let _ := hvlies
        rw [oddLocalFactor_of_liesOver_odd hK hp hp2 (σ : ℂ)]
        split_ifs
        · rw [add_sub_cancel_left]
        · rw [sub_sub_cancel_left, norm_neg]
    have hsum_dtrue : Summable fun v : HeightOneSpectrum (𝓞 K) ↦
        ‖D_true.eulerFactor v (σ : ℂ) - 1‖ :=
      summable_norm_sub_one_of_notMem_two_le hσC fun v hv2 ↦ by
        obtain ⟨p, hp, hp2, hvlies⟩ := exists_prime_ne_two_liesOver_of_notMem_two hv2
        let _ := hvlies
        rw [hef_true v, ite_eq_right hv2, oddLocalFactor_of_liesOver_odd hK hp hp2 (σ : ℂ)]
        split_ifs
        · rw [add_sub_cancel_left]
        · rw [sub_sub_cancel_left, norm_neg]
    have hsum_dflip : Summable fun v : HeightOneSpectrum (𝓞 K) ↦
        ‖D_flip.eulerFactor v (σ : ℂ) - 1‖ :=
      summable_norm_sub_one_of_notMem_two_le hσC fun v hv2 ↦ by
        rw [hef_flip v, ite_eq_right hv2]
        split_ifs
        · rw [sub_sub_cancel_left, norm_neg]
        · rw [add_sub_cancel_left]
    have hlhs_mul : (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          oddLocalFactor v (σ : ℂ)) * (∏' v, D_true.eulerFactor v (σ : ℂ)) =
        signedCountingFunction K (σ : ℂ) := by
      rw [signedCountingFunction_eq_eulerProduct hσC,
        tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_odd S₂]
      congr 1
      · have hfin : Finite S₂ := (finite_primes_above_two K).to_subtype
        let _ := Fintype.ofFinite S₂
        rw [tprod_fintype, ← finprod_eq_prod_of_fintype]
        exact (finprod_subtype_eq_finprod_cond
          (f := fun v ↦ oddLocalFactor v (σ : ℂ))
          (fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal)).symm
      · rw [tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_dtrue S₂,
          show (∏' v : S₂, D_true.eulerFactor v.1 (σ : ℂ)) = 1 from
            (tprod_congr fun v ↦ by
              have hv2 : (2 : 𝓞 K) ∈ v.1.asIdeal := v.2
              rw [hef_true, ite_eq_left hv2]).trans tprod_one, one_mul]
        exact tprod_congr fun v ↦ by
          have hv2 : (2 : 𝓞 K) ∉ v.1.asIdeal := v.2
          rw [hef_true, ite_eq_right hv2]
    have hrhs_mul : (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          oddLocalFactor v (σ : ℂ)) * (∏' v, D_flip.eulerFactor v (σ : ℂ)) =
        (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
            oddLocalFactor v (σ : ℂ)) *
          (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ C_first ∧ (2 : 𝓞 K) ∉ v.asIdeal},
            (1 + (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(σ : ℂ)))) *
          (∏' v : C_first, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(σ : ℂ)))) := by
      rw [mul_assoc]
      congr 1
      rw [tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_dflip S₂,
        show (∏' v : S₂, D_flip.eulerFactor v.1 (σ : ℂ)) = 1 from
          (tprod_congr fun v ↦ by
            have hv2 : (2 : 𝓞 K) ∈ v.1.asIdeal := v.2
            rw [hef_flip, ite_eq_left hv2]).trans tprod_one, one_mul]
      let OddSub := (S₂ᶜ : Set (HeightOneSpectrum (𝓞 K)))
      have hsum_sub : Summable fun v : OddSub ↦ ‖D_flip.eulerFactor v.1 (σ : ℂ) - 1‖ :=
        hsum_dflip.subtype (· ∈ S₂ᶜ)
      let subCf : Set OddSub := {v : OddSub | v.1 ∈ C_first}
      rw [tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_sub subCf, mul_comm]
      congr 1
      · let eq1 : (subCfᶜ : Set OddSub) ≃
            {v : HeightOneSpectrum (𝓞 K) // v ∉ C_first ∧ (2 : 𝓞 K) ∉ v.asIdeal} :=
          ⟨fun ⟨⟨v, hv2⟩, hvc⟩ ↦ ⟨v, hvc, hv2⟩, fun ⟨v, hvc, hv2⟩ ↦ ⟨⟨v, hv2⟩, hvc⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← eq1.tprod_eq]
        exact tprod_congr fun ⟨⟨v, hv2⟩, hvc⟩ ↦ by
          have hv2' : (2 : 𝓞 K) ∉ v.asIdeal := hv2
          have hvc' : v ∉ C_first := hvc
          rw [hef_flip, ite_eq_right hv2', ite_eq_right hvc']
          rfl
      · let eq2 : subCf ≃ C_first :=
          ⟨fun ⟨⟨v, _⟩, hvc⟩ ↦ ⟨v, hvc⟩, fun ⟨v, hvc⟩ ↦ ⟨⟨v, hvc.1⟩, hvc⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← eq2.tprod_eq]
        exact tprod_congr fun ⟨⟨v, hv2⟩, hvc⟩ ↦ by
          have hv2' : (2 : 𝓞 K) ∉ v.asIdeal := hv2
          have hvc' : v ∈ C_first := hvc
          rw [hef_flip, ite_eq_right hv2', ite_eq_left hvc']
          rfl
    rw [hlhs_mul, hrhs_mul]
    exact hall σ hσ
  have heq7 := LSeries.eq_of_LSeries_eventually_eq habs_true habs_flip hev_eq (by decide : 7 ≠ 0)
  change TauCeti.normCoeff K D_true.toIdealArithmeticFunction 7 =
    TauCeti.normCoeff K D_flip.toIdealArithmeticFunction 7 at heq7
  rw [hc_true, hc_flip] at heq7
  norm_num at heq7

/-- **Source erratum counterexample (`thesis.tex`, lines 477 and 500)**: line 477 defines $C$ as
the odd primes satisfying the *first* condition (inert or $p \equiv 1 \pmod 4$), whereas line 500
places $(1 - N(\mathfrak{p})^{-s})$ on $C$ and $(1 + N(\mathfrak{p})^{-s})$ outside $C$. On
$K = \mathbb{Q}(\sqrt{-7})$ ($h_K = 1$, $\mathrm{disc}(K) = -7$), there exists $\sigma > 1$ at
which the formula with the first-condition set differs from $f_-(\sigma)$. -/
theorem signedCountingFunction_firstConditionSet_counterexample :
    let _ : Fact (¬ IsSquare (((-7 : ℤ) : ℚ))) := ⟨by norm_num⟩
    let K := QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0
    let C_first : Set (HeightOneSpectrum (𝓞 K)) :=
      {v | (2 : 𝓞 K) ∉ v.asIdeal ∧
        (v.asIdeal.inertiaDeg ℤ = 2 ∨ ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ p % 4 = 1)}
    IsTotallyComplex K ∧ Module.finrank ℚ K = 2 ∧ NumberField.classNumber K = 1 ∧
      NumberField.discr K = -7 ∧
      ∃ σ : ℝ, 1 < σ ∧
        signedCountingFunction K (σ : ℂ) ≠
          (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
              oddLocalFactor v (σ : ℂ)) *
            (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ C_first ∧ (2 : 𝓞 K) ∉ v.asIdeal},
              (1 + (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(σ : ℂ)))) *
            (∏' v : C_first, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(σ : ℂ)))) := by
  have _ : Fact (¬ IsSquare (((-7 : ℤ) : ℚ))) := ⟨by norm_num⟩
  have _ : Fact (¬ IsSquare (-7 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  let K := QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0
  let θ : 𝓞 K := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -7))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-7 : ℤ) :=
    QuadraticAlgebra.minpoly_integralSqrt_omega
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := QuadraticAlgebra.adjoin_integralSqrt_omega
  have hsf : Squarefree (-7 : ℤ) :=
    Int.squarefree_natAbs.mp (by decide : Nat.Prime 7).squarefree
  have htc : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hcl : NumberField.classNumber K = 1 :=
    QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
      (by decide) (by decide)
  have hdisc : NumberField.discr K = -7 :=
    NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf (by decide)
  exact ⟨htc, hK, hcl, hdisc,
    signedCountingFunction_firstConditionSet_ne_of_discr_neg_seven K hK hdisc⟩
end UnitTwistedCounting

/-! ### Section 7 Counting Function Formula (`thesis.tex`, lines 510–522) -/

section CountingFunctionIdentity

private lemma quadExtIntegralIdeleZModChar_eq_bijection {K : Type} [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) (L : QuadraticExtensions K) :
    quadExtIntegralIdeleZModChar K L =
      (integralIdelesQuotDualEquivVanishing K
        (ideleClassDualEquivIntegralIdelesQuotDual K hodd
          (quadraticExtensionsEquivDual K L).1)).1 := by
  apply Additive.toMul.injective
  ext x
  rw [quadExtIntegralIdeleZModChar_apply, integralIdelesQuotDualEquivVanishing_apply_apply]
  congr 1
  rw [ideleClassDualEquivIntegralIdelesQuotDual_apply, quadraticExtensionsEquivDual_apply]
  have h1 := eq_quadGaloisZModChar_comp_ideleClassArtinMap L
    (quadraticExtensionToDual K L).1.toMul.toMonoidHom
    (fun h ↦ (quadraticExtensionToDual K L).2
      (Additive.toMul.injective (ContinuousMonoidHom.toMonoidHom_injective h)))
    (by
      have _ : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
      have hker := ker_quadraticExtensionToDual K L
      rw [TauCeti.ClassFieldTheory.globalNormSubgroup_fixingOpenNormalSubgroup] at hker
      exact hker.symm.le)
  rw [quadExtIdeleClassZModChar_apply]
  exact (DFunLike.congr_fun h1 (x : IdeleClassGroup (𝓞 K) K)).symm

/-- Bijection between `QuadraticExtensions K` and nonzero continuous characters
$\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ vanishing on $\mathcal{O}_K^\times$, for
any number field $K$ with odd class number, preserving $\mathfrak{d}_L = N(\mathfrak{f}_\chi)
\mathfrak{d}_K^2$. -/
def quadraticExtensionsEquivUnitVanishingDual (K : Type) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) :
    QuadraticExtensions K ≃
      {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        χ ≠ 0 ∧ ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
  let e1 := quadraticExtensionsEquivDual K
  let e2 : {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) // χ ≠ 0} ≃
      {ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) //
        ξ ≠ 0} :=
    { toFun χ := ⟨ideleClassDualEquivIntegralIdelesQuotDual K hodd χ.1, fun h ↦
        χ.2 ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).map_eq_zero_iff.mp h)⟩
      invFun ξ := ⟨(ideleClassDualEquivIntegralIdelesQuotDual K hodd).symm ξ.1, fun h ↦
        ξ.2 ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).symm.map_eq_zero_iff.mp h)⟩
      left_inv χ :=
        Subtype.ext ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).symm_apply_apply χ.1)
      right_inv ξ :=
        Subtype.ext ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).apply_symm_apply ξ.1) }
  have hz0 : (integralIdelesQuotDualEquivVanishing K 0).1 = 0 := by
    apply Additive.toMul.injective
    ext x
    rw [integralIdelesQuotDualEquivVanishing_apply_apply]
    rfl
  let e3 : {ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) //
        ξ ≠ 0} ≃
      {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        χ ≠ 0 ∧ ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
    { toFun ξ :=
        let χ := integralIdelesQuotDualEquivVanishing K ξ.1
        ⟨χ.1, fun h0 ↦ ξ.2 ((integralIdelesQuotDualEquivVanishing K).injective
          (Subtype.ext (h0.trans hz0.symm))), χ.2⟩
      invFun χ :=
        ⟨(integralIdelesQuotDualEquivVanishing K).symm ⟨χ.1, χ.2.2⟩, fun h0 ↦
          χ.2.1 (by
            have h := congrArg (fun z ↦ (integralIdelesQuotDualEquivVanishing K z).1) h0
            rw [(integralIdelesQuotDualEquivVanishing K).apply_symm_apply, hz0] at h
            exact h)⟩
      left_inv ξ := by
        dsimp only
        exact Subtype.ext ((integralIdelesQuotDualEquivVanishing K).symm_apply_apply ξ.1)
      right_inv χ := by
        have h := (integralIdelesQuotDualEquivVanishing K).apply_symm_apply ⟨χ.1, χ.2.2⟩
        exact Subtype.ext (congrArg (fun z ↦ z.1) h) }
  e1.trans (e2.trans e3)

theorem quadExtAbsDiscr_eq_of_unitVanishingDual {K : Type} [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) (L : QuadraticExtensions K) :
    quadExtAbsDiscr L =
      absIntegralIdeleConductor (quadraticExtensionsEquivUnitVanishingDual K hodd L).1 *
        (NumberField.discr K).natAbs ^ 2 := by
  rw [quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul]
  congr 2
  exact quadExtIntegralIdeleZModChar_eq_bijection hodd L

theorem absIntegralIdeleConductor_eq_one_iff_zero {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    absIntegralIdeleConductor χ = 1 ↔ χ = 0 := by
  constructor
  · intro h1
    have htop : localCharFamilyConductor (integralIdeleDualEquivLocalChars K χ) =
        ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [Submonoid.coe_one, Ideal.one_eq_top,
        ← integralIdeleConductor_eq_localCharFamilyConductor]
      exact Ideal.absNorm_eq_one_iff.mp (absIntegralIdeleConductor_def χ ▸ h1)
    have hmult := (localCharFamilyConductor_eq_iff (integralIdeleDualEquivLocalChars K χ) 1).mp
      htop
    have hf1 : (integralIdeleDualEquivLocalChars K χ).1 = 1 := by
      ext v u
      have _ : CharZero (v.adicCompletion K) :=
        charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
      have hm0 : multiplicity v.asIdeal ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 0 :=
        multiplicity_eq_zero_of_not_dvd fun h ↦
          v.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp (Ideal.one_eq_top (R := 𝓞 K) ▸ h)))
      have hc0 := (hmult v).trans hm0
      rw [(localArtinConductor_eq_zero_iff_zmod _).mp hc0, MonoidHom.one_apply,
        Pi.one_apply, MonoidHom.one_apply]
    exact (integralIdeleDualEquivLocalChars_eq_one_iff K χ).mp hf1
  · rintro rfl
    have htop : integralIdeleConductor (0 : TauCeti.continuousZModDual 2 (integralIdeles K)) = ⊤ :=
      by
        rw [integralIdeleConductor_def, ← Ideal.one_eq_top]
        refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
        simp
    rw [absIntegralIdeleConductor_def, htop, Ideal.absNorm_top]

/-- General counting-function formula for a totally complex number field $K$ with odd class number
whenever global-unit vanishing is tested by a single unit $u_0 \in \mathcal{O}_K^\times$
(applicable with $u_0 = -1$ for $\mathrm{disc}(K) \neq -4$ including $\mathbb{Q}(\sqrt{-3})$, and
with $u_0 = i$ for $\mathbb{Q}(i)$). -/
theorem countingFunction_eq_of_unitSignGenerator {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] (hodd : Odd (NumberField.classNumber K)) (u₀ : (𝓞 K)ˣ)
    (hu₀ : ∀ χ : TauCeti.continuousZModDual 2 (integralIdeles K),
      (∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1) ↔
        χ.toMul (unitToIntegralIdele K u₀) = 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (quadExtCountExact K n : ℂ)) s ∧
      countingFunction K s =
        ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * (1 / 2 : ℂ) *
          (simplifiedCountingFunction K s + unitSignedCountingFunction K u₀ s) -
          ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) := by
  classical
  let d2 : ℕ := (NumberField.discr K).natAbs ^ 2
  have hd_pos : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hd2_pos : 0 < d2 := pow_pos hd_pos 2
  let E := quadraticExtensionsEquivUnitVanishingDual K hodd
  have hcount_k : ∀ k : ℕ, 1 ≤ k →
      (quadExtCountExact K (k * d2) : ℂ) =
        (1 / 2 : ℂ) * ((charCountExact K k : ℂ) + (unitSignedCharCountExact K u₀ k : ℂ)) -
          if k = 1 then 1 else 0 := by
    intro k hk1
    have hcard_even : (1 / 2 : ℂ) *
          ((charCountExact K k : ℂ) + (unitSignedCharCountExact K u₀ k : ℂ)) =
        (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = k ∧ χ.toMul (unitToIntegralIdele K u₀) = 1} : ℂ) := by
      let CharFib := {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        absIntegralIdeleConductor χ = k}
      have _ : Finite CharFib := by
        have _ : ∀ I : TauCeti.normFiber K k,
            Finite {f : LocalCharFamily K //
              localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
          fun I ↦ (weightedCharEulerData_eq_sum_localCharFamily
            (ω := fun _ _ ↦ (1 : ℂ)) (fun _ ↦ rfl) I.1).1
        let _ : ∀ I : TauCeti.normFiber K k,
            Fintype {f : LocalCharFamily K //
              localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} := fun _ ↦ Fintype.ofFinite _
        have hk0 : k ≠ 0 := by omega
        let toSig : {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} →
            Σ I : TauCeti.normFiber K k,
              {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
          fun ⟨f, hfk⟩ ↦
            ⟨⟨⟨localCharFamilyConductor f, mem_nonZeroDivisors_of_ne_zero fun hb ↦
              hk0 (hfk.symm.trans
                (absLocalCharFamilyConductor_def f ▸ Ideal.absNorm_eq_zero_iff.mpr hb))⟩,
              (TauCeti.mem_normFiber K).mpr (absLocalCharFamilyConductor_def f ▸ hfk)⟩, ⟨f, rfl⟩⟩
        have hinj : Function.Injective toSig := fun ⟨f₁, _⟩ ⟨f₂, _⟩ h ↦ by
          have h2 := congrArg (fun x ↦ x.2.1) h
          exact Subtype.ext h2
        have _ : Finite {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} :=
          Finite.of_injective toSig hinj
        let eqvCF : CharFib ≃ {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} :=
          Equiv.subtypeEquiv (integralIdeleDualEquivLocalChars K) fun χ ↦ by
            rw [absIntegralIdeleConductor_eq_absLocalCharFamilyConductor]
        exact Finite.of_equiv _ eqvCF.symm
      let _ := Fintype.ofFinite CharFib
      have htot : charCountExact K k =
          Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
            absIntegralIdeleConductor χ = k ∧ χ.toMul (unitToIntegralIdele K u₀) = 1} +
          Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
            absIntegralIdeleConductor χ = k ∧ χ.toMul (unitToIntegralIdele K u₀) ≠ 1} := by
        have hsplit_card : Fintype.card CharFib =
            Fintype.card {χ : CharFib // χ.1.toMul (unitToIntegralIdele K u₀) = 1} +
              Fintype.card {χ : CharFib // ¬ χ.1.toMul (unitToIntegralIdele K u₀) = 1} := by
          have hc := Fintype.card_subtype_compl
            (fun χ : CharFib ↦ χ.1.toMul (unitToIntegralIdele K u₀) = 1)
          have hle := Fintype.card_subtype_le
            (fun χ : CharFib ↦ χ.1.toMul (unitToIntegralIdele K u₀) = 1)
          omega
        rw [charCountExact_def, Nat.card_eq_fintype_card, hsplit_card]
        congr 1
        · rw [← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            ⟨fun ⟨⟨χ, h1⟩, h2⟩ ↦ ⟨χ, h1, h2⟩, fun ⟨χ, h1, h2⟩ ↦ ⟨⟨χ, h1⟩, h2⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
        · rw [← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            ⟨fun ⟨⟨χ, h1⟩, h2⟩ ↦ ⟨χ, h1, h2⟩, fun ⟨χ, h1, h2⟩ ↦ ⟨⟨χ, h1⟩, h2⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [htot, unitSignedCharCountExact]
      push_cast; ring
    rw [hcard_even]
    have hquad_eq : quadExtCountExact K (k * d2) =
        Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          χ ≠ 0 ∧ absIntegralIdeleConductor χ = k ∧
            χ.toMul (unitToIntegralIdele K u₀) = 1} := by
      rw [quadExtCountExact_def]
      refine Nat.card_congr
        { toFun := fun ⟨L, hL⟩ ↦
            have hdisc_eq := (quadExtAbsDiscr_eq_of_unitVanishingDual hodd L).symm.trans hL
            ⟨(E L).1, (E L).2.1, Nat.mul_right_cancel hd2_pos hdisc_eq,
              (hu₀ (E L).1).mp (E L).2.2⟩
          invFun := fun ⟨χ, hne, hcond, hu_eq⟩ ↦
            ⟨E.symm ⟨χ, hne, (hu₀ χ).mpr hu_eq⟩, by
              rw [quadExtAbsDiscr_eq_of_unitVanishingDual hodd, E.apply_symm_apply]
              exact congrArg (· * d2) hcond⟩
          left_inv := fun ⟨L, _⟩ ↦ by
            dsimp only
            exact Subtype.ext (E.symm_apply_apply L)
          right_inv := fun ⟨χ, hne, _, hu_eq⟩ ↦ by
            have h := E.apply_symm_apply ⟨χ, hne, (hu₀ χ).mpr hu_eq⟩
            exact Subtype.ext (congrArg (fun z ↦ z.1) h) }
    rw [hquad_eq]
    by_cases hk_one : k = 1
    · subst hk_one
      simp only [↓reduceIte]
      have hempty : IsEmpty {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          χ ≠ 0 ∧ absIntegralIdeleConductor χ = 1 ∧
            χ.toMul (unitToIntegralIdele K u₀) = 1} :=
        ⟨fun ⟨χ, hne, h1, _⟩ ↦ hne ((absIntegralIdeleConductor_eq_one_iff_zero χ).mp h1)⟩
      have huniq : Unique {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = 1 ∧ χ.toMul (unitToIntegralIdele K u₀) = 1} :=
        { default := ⟨0, (absIntegralIdeleConductor_eq_one_iff_zero 0).mpr rfl, rfl⟩
          uniq := fun ⟨χ, h1, _⟩ ↦
            Subtype.ext ((absIntegralIdeleConductor_eq_one_iff_zero χ).mp h1) }
      simp
    · simp only [hk_one, ↓reduceIte, sub_zero]
      congr 1
      refine Nat.card_congr
        { toFun := fun ⟨χ, _, h1, h2⟩ ↦ ⟨χ, h1, h2⟩
          invFun := fun ⟨χ, h1, h2⟩ ↦
            ⟨χ, fun h0 ↦ hk_one (h1.symm.trans
              ((absIntegralIdeleConductor_eq_one_iff_zero χ).mpr h0)), h1, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
  have hcount_not_dvd : ∀ n : ℕ, ¬ d2 ∣ n → quadExtCountExact K n = 0 := by
    intro n hndvd
    rw [quadExtCountExact_def]
    have hempty : IsEmpty {L : QuadraticExtensions K // quadExtAbsDiscr L = n} :=
      ⟨fun ⟨L, hL⟩ ↦ hndvd ⟨absIntegralIdeleConductor (quadExtIntegralIdeleZModChar K L),
        by rw [← hL, quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul, mul_comm]⟩⟩
    exact @Nat.card_of_isEmpty _ hempty
  let c_even : ℕ → ℂ := fun k ↦
    if k = 0 then 0
    else (1 / 2 : ℂ) * ((charCountExact K k : ℂ) + (unitSignedCharCountExact K u₀ k : ℂ)) -
      if k = 1 then 1 else 0
  have hsum_f0 := simplifiedCountingFunction_summable (K := K) hs
  have hsum_fu := (unitSignedCountingFunction_hasProd (K := K) u₀ hs).1
  have hsum_delta : LSeriesSummable LSeries.delta s := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [LSeries.term_delta, hn]
  have hsum_ceven : LSeriesSummable c_even s := by
    have hcomb := ((hsum_f0.add hsum_fu).smul (1 / 2 : ℂ)).sub hsum_delta
    refine (LSeriesSummable_congr s ?_).mp hcomb
    intro k hk0
    simp only [c_even, hk0, ite_false, LSeries.delta, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
  have hval_ceven : LSeries c_even s =
      (1 / 2 : ℂ) * (simplifiedCountingFunction K s + unitSignedCountingFunction K u₀ s) - 1 := by
    have h1 := LSeries_add hsum_f0 hsum_fu
    have h2 := LSeries_smul ((fun n ↦ (charCountExact K n : ℂ)) +
      fun n ↦ (unitSignedCharCountExact K u₀ n : ℂ)) (1 / 2 : ℂ) s
    have h3 := LSeries_sub ((hsum_f0.add hsum_fu).smul (1 / 2 : ℂ)) hsum_delta
    have hcongr : LSeries c_even s =
        LSeries ((1 / 2 : ℂ) • ((fun n ↦ (charCountExact K n : ℂ)) +
          fun n ↦ (unitSignedCharCountExact K u₀ n : ℂ)) - LSeries.delta) s := by
      refine LSeries_congr (fun {k} hk0 ↦ ?_) s
      simp only [c_even, hk0, ite_false, LSeries.delta, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
    rw [hcongr, h3, h2, h1, LSeries_delta, Pi.one_apply,
      simplifiedCountingFunction_def, unitSignedCountingFunction]
  have hinj_mul : Function.Injective (fun k : ℕ ↦ k * d2) :=
    fun a b hab ↦ Nat.mul_right_cancel hd2_pos hab
  have hterm_comp : ∀ k : ℕ,
      LSeries.term (fun n ↦ (quadExtCountExact K n : ℂ)) s (k * d2) =
        ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * LSeries.term c_even s k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hkd_ne : k * d2 ≠ 0 := Nat.mul_ne_zero hk0 hd2_pos.ne'
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [LSeries.term_of_ne_zero hkd_ne, LSeries.term_of_ne_zero hk0, hcount_k k hk1]
      dsimp only [c_even, d2]
      rw [ite_eq_right hk0]
      have hd_pow : (((k * (NumberField.discr K).natAbs ^ 2 : ℕ) : ℂ) ^ s)⁻¹ =
          ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * ((k : ℂ) ^ s)⁻¹ := by
        let d : ℕ := (NumberField.discr K).natAbs
        let m : ℕ := d * d
        have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hm_pow : (m : ℂ) ^ s = (d : ℂ) ^ (2 * s) := by
          dsimp only [m]
          rw [Nat.cast_mul, ← Complex.ofReal_natCast d,
            Complex.mul_cpow_ofReal_nonneg hd_nn hd_nn, Complex.ofReal_natCast,
            ← Complex.cpow_add _ _ hd_ne, two_mul]
        have hmul_cpow : (((k * m : ℕ) : ℂ)) ^ s = (k : ℂ) ^ s * (d : ℂ) ^ (2 * s) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast k, ← Complex.ofReal_natCast m,
            Complex.mul_cpow_ofReal_nonneg hk_nn hm_nn, Complex.ofReal_natCast,
            Complex.ofReal_natCast, hm_pow]
        rw [show (NumberField.discr K).natAbs ^ 2 = m from sq d, hmul_cpow, mul_inv, mul_comm,
          show -2 * s = -(2 * s) by ring, Complex.cpow_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv, hd_pow]
      ring
  have hsupp_term : ∀ n ∉ Set.range (fun k : ℕ ↦ k * d2),
      LSeries.term (fun m ↦ (quadExtCountExact K m : ℂ)) s n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnd : ¬ d2 ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, by linarith⟩
      rw [LSeries.term_of_ne_zero hn0, hcount_not_dvd n hnd, Nat.cast_zero, zero_div]
  have hhas : LSeriesHasSum (fun n ↦ (quadExtCountExact K n : ℂ)) s
      (((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * LSeries c_even s) := by
    rw [LSeriesHasSum, ← hinj_mul.hasSum_iff hsupp_term]
    have hsm := LSeriesHasSum.smul (((NumberField.discr K).natAbs : ℂ) ^ (-2 * s))
      hsum_ceven.LSeriesHasSum
    rw [LSeriesHasSum] at hsm
    refine hsm.congr_fun fun k ↦ ?_
    rw [LSeries.term_smul_apply, Function.comp_apply, hterm_comp k]
  refine ⟨hhas.LSeriesSummable, ?_⟩
  rw [countingFunction_def, hhas.LSeries_eq, hval_ceven]
  ring

/-- **Counting function identity (`thesis.tex`, lines 510–516)**: for an imaginary quadratic
number field $K$ with odd class number and $\mathrm{disc}(K) \neq -4$ (covering both
$K \not\cong \mathbb{Q}(i), \mathbb{Q}(\sqrt{-2}), \mathbb{Q}(\sqrt{-3})$ and the special cases
$\mathbb{Q}(\sqrt{-2}), \mathbb{Q}(\sqrt{-3})$) and $\mathrm{Re}(s) > 1$,
$f_K(s) = \mathfrak{d}_K^{-2s} \frac{1}{2}(f_0(s) + f_-(s)) - \mathfrak{d}_K^{-2s}$. -/
theorem countingFunction_eq_of_isTotallyComplex_of_odd_classNumber {K : Type} [Field K]
    [NumberField K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hodd : Odd (NumberField.classNumber K)) (h4 : NumberField.discr K ≠ -4)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (quadExtCountExact K n : ℂ)) s ∧
      countingFunction K s =
        ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * (1 / 2 : ℂ) *
          (simplifiedCountingFunction K s + signedCountingFunction K s) -
          ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) := by
  have hu : ∀ χ : TauCeti.continuousZModDual 2 (integralIdeles K),
      (∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1) ↔
        χ.toMul (unitToIntegralIdele K (-1)) = 1 := by
    intro χ
    refine ⟨fun h ↦ h (-1), fun hm u ↦ ?_⟩
    by_cases h3 : NumberField.discr K = -3
    · have hcard6 : Nat.card (𝓞 K)ˣ = 6 := by
        simpa [h4, h3] using
          TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK
      have _ : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [hcard6]; decide)
      let _ := Fintype.ofFinite (𝓞 K)ˣ
      have hu6 : u ^ 6 = 1 := by
        rw [← hcard6, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hsq : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := fun z ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
        rw [← ofAdd_nsmul]; have h2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
        rw [h2 a, ofAdd_zero]
      have hu3_sq : (u ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact hu6
      have hu3_val : (((u ^ 3 : (𝓞 K)ˣ) : 𝓞 K)) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu3_sq, Units.val_one]
      have hu3_pm : u ^ 3 = 1 ∨ u ^ 3 = -1 :=
        (sq_eq_one_iff.mp hu3_val).imp Units.ext Units.ext
      have hmap_u3 : χ.toMul (unitToIntegralIdele K (u ^ 3)) = 1 := by
        rcases hu3_pm with h1 | hneg1
        · rw [h1, map_one, map_one]
        · rw [hneg1, hm]
      rw [map_pow, map_pow] at hmap_u3
      calc χ.toMul (unitToIntegralIdele K u)
          = (χ.toMul (unitToIntegralIdele K u)) ^ 3 *
              ((χ.toMul (unitToIntegralIdele K u)) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hmap_u3, hsq _, inv_one, mul_one]
    · rcases TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hK h4 h3 u with
        rfl | rfl
      · simp
      · exact hm
  simpa only [unitSignedCountingFunction_neg_one] using
    countingFunction_eq_of_unitSignGenerator hodd (-1) hu hs

end CountingFunctionIdentity

end Papers.arxiv_2109_09848

end
