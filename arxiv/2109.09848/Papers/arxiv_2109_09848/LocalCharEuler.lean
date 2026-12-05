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

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Papers.arxiv_2109_09848.Defs
public import Papers.arxiv_2109_09848.IdelesExtensions
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.DedekindDomain.Factorization
import Papers.arxiv_2109_09848.ConductorsDiscriminant
import Papers.arxiv_2109_09848.OddPrimeCharacters
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Weighted Local-Character Euler Products and Continuation of $f_0(s)$

This module establishes the general weighted local-character Euler-product engine and formalizes
the first half of Section 7 ("Counting function", `thesis.tex`, lines 370–450) of Alexandr Beneš,
*Counting extensions of imaginary quadratic fields* (`arXiv:2109.09848v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Weighted local-character Euler-product engine**: for any number field $K$ and local sign weight
  $\omega_v : \mathrm{Hom}(\mathcal{U}_v, \mathbb{Z}/2\mathbb{Z}) \to \mathbb{C}$ with
  $\omega_v(1) = 1$ and $\|\omega_v(\chi)\| \le 1$, the conductor-grouped Dirichlet series has an
  unconditionally convergent Euler product over `HeightOneSpectrum (𝓞 K)` on $\mathrm{Re}(s) > 1$
  (`weightedCharEulerData`, `summable_idealTerm_weightedCharEulerData`,
  `hasProd_weightedCharEulerData`).
* **Theorem `\label{ f0formula}`** (`thesis.tex`, lines 411–417): Euler-product and dyadic-odd
  factorization of $f_0(s)$ (`simplifiedCountingFunction_summable`,
  `simplifiedCountingFunction_hasProd`, `simplifiedCountingFunction_eq_eulerProduct`,
  `simplifiedCountingFunction_eq_two_mul_odd`).
* **Theorem `\label{real}`** (`thesis.tex`, lines 435–441): expression of $f_0(s)$ via
  $\zeta_K(s) / \zeta_K(2s)$ (`localFactor_eulerProduct_eq_dedekindZeta_div`,
  `simplifiedCountingFunction_eq_dedekindZeta_div`) and analytic continuation to
  $\{\mathrm{Re}(s) > 1/2, s \neq 1\}$ with a simple pole at $s = 1$
  (`simplifiedCountingCont`, `analyticOnNhd_simplifiedCountingCont`,
  `simplifiedCountingCont_eq_pole_add_analytic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti
open scoped nonZeroDivisors Topology

/-! ### Multiplicity and finitely supported local character families -/

section LocalCharEulerEngine

/-- Split a complex infinite product into a subset and its complement whenever `‖f x - 1‖` is
summable. -/
theorem tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one {β : Type*} {f : β → ℂ}
    (hsum : Summable fun x : β ↦ ‖f x - 1‖) (s : Set β) :
    (∏' x : β, f x) = (∏' x : s, f x.1) * ∏' x : ↑sᶜ, f x.1 := by
  have hsub : ∀ t : Set β, Multipliable (f ∘ (↑) : t → ℂ) := fun t ↦ by
    have ht : Summable fun x : t ↦ ‖f x.1 - 1‖ := hsum.subtype (· ∈ t)
    exact (multipliable_one_add_of_summable ht).congr fun x ↦ by simp
  exact ((hsub s).tprod_mul_tprod_compl (hsub sᶜ)).symm

theorem summable_norm_absNorm_cpow_neg (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by
  have h1 : Summable
      (TauCeti.idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction s) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact TauCeti.summable_idealTerm_one_iff.mpr hs
  exact (MultiplicativeIdealWeight.summable_div_of_summable_idealTerm
    (1 : MultiplicativeIdealWeight K) h1).norm.congr fun v ↦ by
      rw [MultiplicativeIdealWeight.one_apply, ite_eq_right v.ne_bot, Complex.cpow_neg, one_div]

/-- Finitely supported families $(f_v)_v$ of local quadratic characters
$\mathcal{U}_v \to \mathbb{Z}/2\mathbb{Z}$ across all finite places of $K$. -/
abbrev LocalCharFamily (K : Type*) [Field K] [NumberField K] : Type _ :=
  {f : ∀ v : HeightOneSpectrum (𝓞 K),
    TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
    Set.Finite {v | f v ≠ 1}}

/-- Conductor ideal $\prod_v \mathfrak{p}_v^{f_{\mathrm{cond}}(f_v)}$ of a local character family
$f$. -/
def localCharFamilyConductor {K : Type*} [Field K] [NumberField K]
    (f : LocalCharFamily K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (f.1 v)

theorem localCharFamilyConductor_def {K : Type*} [Field K] [NumberField K]
    (f : LocalCharFamily K) :
    localCharFamilyConductor f =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (f.1 v) := by
  rfl

/-- Absolute norm $N(\mathfrak{f}_f) \in \mathbb{N}$ of the conductor of a local character
family. -/
def absLocalCharFamilyConductor {K : Type*} [Field K] [NumberField K]
    (f : LocalCharFamily K) : ℕ :=
  Ideal.absNorm (localCharFamilyConductor f)

theorem absLocalCharFamilyConductor_def {K : Type*} [Field K] [NumberField K]
    (f : LocalCharFamily K) :
    absLocalCharFamilyConductor f = Ideal.absNorm (localCharFamilyConductor f) := by
  rfl

private lemma not_asIdeal_dvd_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) : ¬ v.asIdeal ∣ (1 : Ideal R) :=
  fun h ↦ v.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp (Ideal.one_eq_top (R := R) ▸ h)))

private lemma multiplicity_asIdeal_pow_self {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (e : ℕ) :
    multiplicity v.asIdeal (v.asIdeal ^ e) = e := by
  have hv_prime : Prime v.asIdeal := v.prime
  have hem : emultiplicity v.asIdeal (v.asIdeal ^ e) = e := by
    induction e with
    | zero =>
      rw [pow_zero]
      exact emultiplicity_eq_zero.mpr (not_asIdeal_dvd_one v)
    | succ k ih =>
      rw [pow_succ, emultiplicity_mul hv_prime, ih,
        (FiniteMultiplicity.of_prime_left hv_prime v.ne_bot).emultiplicity_self]
      push_cast; ring
  have hfin : FiniteMultiplicity v.asIdeal (v.asIdeal ^ e) :=
    FiniteMultiplicity.of_prime_left hv_prime (pow_ne_zero e v.ne_bot)
  exact ENat.natCast_inj.mp (hfin.emultiplicity_eq_multiplicity.symm.trans hem)

private lemma multiplicity_asIdeal_pow_of_ne {R : Type*} [CommRing R] [IsDedekindDomain R]
    {v w : HeightOneSpectrum R} (hvw : v ≠ w) (e : ℕ) :
    multiplicity v.asIdeal (w.asIdeal ^ e) = 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [pow_zero]
    exact multiplicity_eq_zero_of_not_dvd (not_asIdeal_dvd_one v)
  · refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
    have hvw_dvd : v.asIdeal ∣ w.asIdeal := v.prime.dvd_of_dvd_pow hdvd
    have heq : w.asIdeal = v.asIdeal :=
      (w.isPrime.isMaximal w.ne_bot).eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvw_dvd)
    exact hvw (HeightOneSpectrum.ext heq.symm)

private lemma multiplicity_finset_prod_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    [DecidableEq (HeightOneSpectrum R)]
    (S : Finset (HeightOneSpectrum R)) (e : HeightOneSpectrum R → ℕ) (v : HeightOneSpectrum R) :
    multiplicity v.asIdeal (∏ w ∈ S, w.asIdeal ^ e w) = if v ∈ S then e v else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    exact multiplicity_eq_zero_of_not_dvd (not_asIdeal_dvd_one v)
  | insert u s hu ih =>
    have hprod_ne : (∏ w ∈ s, w.asIdeal ^ e w) ≠ ⊥ := by
      rw [← Submodule.zero_eq_bot]
      exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ w.ne_bot
    have hu_ne : u.asIdeal ^ e u ≠ ⊥ := pow_ne_zero _ u.ne_bot
    have hmul : emultiplicity v.asIdeal ((u.asIdeal ^ e u) * ∏ w ∈ s, w.asIdeal ^ e w) =
        emultiplicity v.asIdeal (u.asIdeal ^ e u) +
          emultiplicity v.asIdeal (∏ w ∈ s, w.asIdeal ^ e w) :=
      emultiplicity_mul v.prime
    have hf1 : FiniteMultiplicity v.asIdeal (u.asIdeal ^ e u) :=
      FiniteMultiplicity.of_prime_left v.prime hu_ne
    have hf2 : FiniteMultiplicity v.asIdeal (∏ w ∈ s, w.asIdeal ^ e w) :=
      FiniteMultiplicity.of_prime_left v.prime hprod_ne
    have hf12 : FiniteMultiplicity v.asIdeal ((u.asIdeal ^ e u) * ∏ w ∈ s, w.asIdeal ^ e w) :=
      FiniteMultiplicity.of_prime_left v.prime (mul_ne_zero hu_ne hprod_ne)
    rw [Finset.prod_insert hu]
    have hnat : multiplicity v.asIdeal ((u.asIdeal ^ e u) * ∏ w ∈ s, w.asIdeal ^ e w) =
        multiplicity v.asIdeal (u.asIdeal ^ e u) +
          multiplicity v.asIdeal (∏ w ∈ s, w.asIdeal ^ e w) := by
      rw [← ENat.natCast_inj, ENat.natCast_add, ← hf12.emultiplicity_eq_multiplicity,
        ← hf1.emultiplicity_eq_multiplicity, ← hf2.emultiplicity_eq_multiplicity, hmul]
    rw [hnat, ih]
    rcases eq_or_ne v u with rfl | hvu
    · simp [hu, multiplicity_asIdeal_pow_self]
    · simp [hvu, multiplicity_asIdeal_pow_of_ne hvu]

theorem localCharFamilyConductor_eq_iff {K : Type*} [Field K] [NumberField K]
    (f : LocalCharFamily K) (I : (Ideal (𝓞 K))⁰) :
    localCharFamilyConductor f = (I : Ideal (𝓞 K)) ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        localArtinConductor (f.1 v) = multiplicity v.asIdeal (I : Ideal (𝓞 K)) := by
  classical
  have hsupp : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal ^ localArtinConductor (f.1 v)) ⊆
      f.2.toFinset := by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro hf1
    apply hv
    dsimp only
    rw [hf1, localArtinConductor_one, pow_zero]
  have hprod : localCharFamilyConductor f =
      ∏ v ∈ f.2.toFinset, v.asIdeal ^ localArtinConductor (f.1 v) :=
    finprod_eq_prod_of_mulSupport_subset _ hsupp
  constructor
  · intro hEq v
    rw [← hEq, hprod, multiplicity_finset_prod_pow]
    by_cases hv : v ∈ f.2.toFinset
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hf1 : f.1 v = 1 := by
        by_contra hne
        exact hv (f.2.mem_toFinset.mpr hne)
      rw [hf1, localArtinConductor_one]
  · intro hmult
    have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI_ne]
    rw [localCharFamilyConductor]
    exact finprod_congr fun v ↦ by rw [hmult v]

/-- Local prime-power coefficient $\sum_{\chi : f_\chi = e} \omega_v(\chi)$ at place $v$ and
conductor exponent $e$. -/
def localConductorSum {K : Type*} [Field K] [NumberField K]
    (ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (e : ℕ) : ℂ :=
  ∑ᶠ (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
    (_ : localArtinConductor χ = e), ω v χ

theorem localConductorSum_def {K : Type*} [Field K] [NumberField K]
    (ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    localConductorSum ω v e =
      ∑ᶠ (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
        (_ : localArtinConductor χ = e), ω v χ := by
  rfl

private lemma localConductorSum_zero {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (v : HeightOneSpectrum (𝓞 K)) :
    localConductorSum ω v 0 = 1 := by
  classical
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  rw [localConductorSum]
  have hcongr : (∑ᶠ (χ : X) (_ : localArtinConductor χ = 0), ω v χ) =
      ∑ χ : X, if localArtinConductor χ = 0 then ω v χ else 0 := by
    rw [← finsum_eq_sum_of_fintype]
    refine finsum_congr fun χ ↦ ?_
    by_cases h0 : localArtinConductor χ = 0 <;> simp [h0]
  rw [hcongr, Finset.sum_eq_single (1 : X)]
  · simp [hω1 v]
  · intro χ _ hχ1
    have hne0 : localArtinConductor χ ≠ 0 :=
      fun h0 ↦ hχ1 ((localArtinConductor_eq_zero_iff_zmod χ).mp h0)
    simp [hne0]
  · simp

private lemma multiplicity_eq_zero_or_of_isRelPrime {R : Type*} [CommRing R]
    {I J : (Ideal R)⁰} (hIJ : IsRelPrime (I : Ideal R) (J : Ideal R)) (v : HeightOneSpectrum R) :
    multiplicity v.asIdeal (I : Ideal R) = 0 ∨ multiplicity v.asIdeal (J : Ideal R) = 0 := by
  by_contra hnot
  push Not at hnot
  have hdvdI : v.asIdeal ∣ (I : Ideal R) := by
    by_contra hnd
    exact hnot.1 (multiplicity_eq_zero_of_not_dvd hnd)
  have hdvdJ : v.asIdeal ∣ (J : Ideal R) := by
    by_contra hnd
    exact hnot.2 (multiplicity_eq_zero_of_not_dvd hnd)
  exact v.isPrime.ne_top (Ideal.isUnit_iff.mp (hIJ hdvdI hdvdJ))

private lemma multiplicity_mul_asIdeal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : (Ideal R)⁰) (v : HeightOneSpectrum R) :
    multiplicity v.asIdeal ((I * J : (Ideal R)⁰) : Ideal R) =
      multiplicity v.asIdeal (I : Ideal R) + multiplicity v.asIdeal (J : Ideal R) := by
  have hI_ne : (I : Ideal R) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have hJ_ne : (J : Ideal R) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have hfI : FiniteMultiplicity v.asIdeal (I : Ideal R) :=
    FiniteMultiplicity.of_prime_left v.prime hI_ne
  have hfJ : FiniteMultiplicity v.asIdeal (J : Ideal R) :=
    FiniteMultiplicity.of_prime_left v.prime hJ_ne
  have hfIJ : FiniteMultiplicity v.asIdeal ((I : Ideal R) * (J : Ideal R)) :=
    FiniteMultiplicity.of_prime_left v.prime (mul_ne_zero hI_ne hJ_ne)
  rw [Submonoid.coe_mul, ← ENat.natCast_inj, ENat.natCast_add, ← hfIJ.emultiplicity_eq_multiplicity,
    ← hfI.emultiplicity_eq_multiplicity, ← hfJ.emultiplicity_eq_multiplicity,
    emultiplicity_mul v.prime]

private lemma finite_mulSupport_localConductorSum {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (I : (Ideal (𝓞 K))⁰) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K)))).Finite := by
  have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  refine (Ideal.finite_factors hI_ne).subset fun v hv ↦ ?_
  change v.asIdeal ∣ (I : Ideal (𝓞 K))
  by_contra hndvd
  apply hv
  dsimp only
  rw [multiplicity_eq_zero_of_not_dvd hndvd, localConductorSum_zero hω1]

/-- Bundled `TauCeti.EulerProductData` for local quadratic character sums weighted by $\omega$. -/
def weightedCharEulerData {K : Type*} [Field K] [NumberField K]
    (ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ)
    (hω1 : ∀ v, ω v 1 = 1) : TauCeti.EulerProductData K where
  toIdealArithmeticFunction I :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K)))
  isMultiplicative := by
    refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
    · refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
      have hm0 : multiplicity v.asIdeal ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 0 :=
        multiplicity_eq_zero_of_not_dvd (not_asIdeal_dvd_one v)
      rw [hm0, localConductorSum_zero hω1]
    · have hfI := finite_mulSupport_localConductorSum hω1 I
      have hfJ := finite_mulSupport_localConductorSum hω1 J
      rw [← finprod_mul_distrib hfI hfJ]
      refine finprod_congr fun v ↦ ?_
      rw [multiplicity_mul_asIdeal I J v]
      rcases multiplicity_eq_zero_or_of_isRelPrime hIJ v with h0 | h0
      · rw [h0, zero_add, localConductorSum_zero hω1, one_mul]
      · rw [h0, add_zero, localConductorSum_zero hω1, mul_one]

theorem weightedCharEulerData_primeIdealPow {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    weightedCharEulerData ω hω1 (P.primeIdealPow e) = localConductorSum ω P e := by
  change (∏ᶠ v : HeightOneSpectrum (𝓞 K),
    localConductorSum ω v (multiplicity v.asIdeal (P.primeIdealPow e : Ideal (𝓞 K)))) = _
  rw [P.coe_primeIdealPow]
  refine (finprod_eq_single _ P fun v hvP ↦ ?_).trans ?_
  · rw [multiplicity_asIdeal_pow_of_ne hvP, localConductorSum_zero hω1]
  · rw [multiplicity_asIdeal_pow_self]

/-- The canonical local Euler factor of `weightedCharEulerData ω hω1` at $v$ equals the finite
character sum $\sum_\chi \omega_v(\chi) N(\mathfrak{p}_v)^{-f_\chi s}$. -/
theorem eulerFactor_weightedCharEulerData {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (weightedCharEulerData ω hω1).eulerFactor v s =
      ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
        ω v χ * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s) := by
  classical
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ χ : X, localArtinConductor χ < M := by
    by_cases hne : Nonempty X
    · exact ⟨Finset.univ.sup localArtinConductor + 1,
        fun χ ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ χ))⟩
    · exact ⟨1, fun χ ↦ False.elim (hne ⟨χ⟩)⟩
  rw [TauCeti.EulerProductData.eulerFactor_eq_tsum]
  have hterm : ∀ e : ℕ,
      TauCeti.idealTerm K (weightedCharEulerData ω hω1).toIdealArithmeticFunction s
          (v.primeIdealPow e) =
        localConductorSum ω v e * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(e : ℂ) * s) := fun e ↦ by
    rw [TauCeti.IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
      show (weightedCharEulerData ω hω1).toIdealArithmeticFunction (v.primeIdealPow e) =
        weightedCharEulerData ω hω1 (v.primeIdealPow e) from rfl,
      weightedCharEulerData_primeIdealPow hω1, ← Complex.cpow_nat_mul]
    congr 2; ring
  simp_rw [hterm]
  have hvanish : ∀ e ∉ Finset.range M,
      localConductorSum ω v e * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(e : ℂ) * s) = 0 := by
    intro e he
    have hge : M ≤ e := not_lt.mp (mt Finset.mem_range.mpr he)
    have h0 : localConductorSum ω v e = 0 := by
      rw [localConductorSum]
      refine finsum_eq_zero_of_forall_eq_zero fun χ ↦ ?_
      have hne_e : localArtinConductor χ ≠ e := ne_of_lt (lt_of_lt_of_le (hM χ) hge)
      simp [hne_e]
    rw [h0, zero_mul]
  rw [tsum_eq_sum hvanish, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset X)) (t := Finset.range M)
      (g := localArtinConductor)
      (fun χ _ ↦ Finset.mem_range.mpr (hM χ))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsum_e : localConductorSum ω v e =
      ∑ χ ∈ Finset.univ.filter (fun χ : X ↦ localArtinConductor χ = e), ω v χ := by
    rw [localConductorSum, Finset.sum_filter, ← finsum_eq_sum_of_fintype]
    refine finsum_congr fun χ ↦ ?_
    by_cases hce : localArtinConductor χ = e <;> simp [hce]
  rw [hsum_e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun χ hχ ↦ by rw [(Finset.mem_filter.mp hχ).2]

/-- At each nonzero ideal $I$, `weightedCharEulerData ω hω1 I` equals the finite sum of
$\prod_v \omega_v(f_v)$ over all finitely supported local character families $f$ of conductor
ideal $I$. -/
theorem weightedCharEulerData_eq_sum_localCharFamily {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (I : (Ideal (𝓞 K))⁰) :
    Finite {f : LocalCharFamily K // localCharFamilyConductor f = (I : Ideal (𝓞 K))} ∧
      weightedCharEulerData ω hω1 I =
        ∑ᶠ (f : LocalCharFamily K) (_ : localCharFamilyConductor f = (I : Ideal (𝓞 K))),
          ∏ᶠ v : HeightOneSpectrum (𝓞 K), ω v (f.1 v) := by
  classical
  have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  let S : Finset (HeightOneSpectrum (𝓞 K)) := (Ideal.finite_factors hI_ne).toFinset
  let Fib (v : HeightOneSpectrum (𝓞 K)) :=
    {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = multiplicity v.asIdeal (I : Ideal (𝓞 K))}
  have hfin_fib : ∀ v, Finite (Fib v) := fun v ↦ by
    have _ : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    infer_instance
  let _ : ∀ v, Fintype (Fib v) := fun v ↦ Fintype.ofFinite (Fib v)
  have hout : ∀ v ∉ S, multiplicity v.asIdeal (I : Ideal (𝓞 K)) = 0 := fun v hv ↦
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦
      hv ((Ideal.finite_factors hI_ne).mem_toFinset.mpr hdvd)
  let toTuple : {f : LocalCharFamily K // localCharFamilyConductor f = (I : Ideal (𝓞 K))} →
      ∀ v : S, Fib v.1 :=
    fun f v ↦ ⟨f.1.1 v.1, (localCharFamilyConductor_eq_iff f.1 I).mp f.2 v.1⟩
  let ofTuple : (∀ v : S, Fib v.1) →
      {f : LocalCharFamily K // localCharFamilyConductor f = (I : Ideal (𝓞 K))} :=
    fun g ↦
      let fn : ∀ v : HeightOneSpectrum (𝓞 K),
          TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) :=
        fun v ↦ if hv : v ∈ S then (g ⟨v, hv⟩).1 else 1
      have hfn_fin : Set.Finite {v | fn v ≠ 1} := S.finite_toSet.subset fun v hv ↦ by
        rw [Finset.mem_coe]
        by_contra hnot
        exact hv (by simp [fn, hnot])
      ⟨⟨fn, hfn_fin⟩, (localCharFamilyConductor_eq_iff ⟨fn, hfn_fin⟩ I).mpr fun v ↦ by
        by_cases hv : v ∈ S
        · simp [fn, hv, (g ⟨v, hv⟩).2]
        · simp [fn, hv, hout v hv]⟩
  let eqv : {f : LocalCharFamily K // localCharFamilyConductor f = (I : Ideal (𝓞 K))} ≃
      ∀ v : S, Fib v.1 :=
    { toFun := toTuple
      invFun := ofTuple
      left_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext; funext v
        have hm := (localCharFamilyConductor_eq_iff f.1 I).mp f.2 v
        by_cases hv : v ∈ S
        · simp [toTuple, ofTuple, hv]
        · have _ : CharZero (v.adicCompletion K) :=
            charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
          have hf1 : f.1.1 v = 1 :=
            (localArtinConductor_eq_zero_iff_zmod (f.1.1 v)).mp (hm.trans (hout v hv))
          simp [ofTuple, hv, hf1]
      right_inv := fun g ↦ by
        funext ⟨v, hv⟩; apply Subtype.ext; simp [toTuple, ofTuple, hv] }
  have hfin_dom : Finite {f : LocalCharFamily K //
      localCharFamilyConductor f = (I : Ideal (𝓞 K))} := Finite.of_equiv _ eqv.symm
  refine ⟨hfin_dom, ?_⟩
  let _ := Fintype.ofEquiv (∀ v : S, Fib v.1) eqv.symm
  have hprod_S : weightedCharEulerData ω hω1 I =
      ∏ v ∈ S, localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K))) := by
    change (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K)))) = _
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    rw [Finset.mem_coe]
    by_contra hnot
    apply hv; dsimp only
    rw [hout v hnot, localConductorSum_zero hω1]
  have hfac_sum : ∀ v : S,
      localConductorSum ω v.1 (multiplicity v.1.asIdeal (I : Ideal (𝓞 K))) =
        ∑ χ : Fib v.1, ω v.1 χ.1 := fun v ↦ by
    rw [localConductorSum, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  have hlhs : weightedCharEulerData ω hω1 I =
      ∑ g : ∀ v : S, Fib v.1, ∏ v : S, ω v.1 (g v).1 := by
    rw [hprod_S, ← Finset.prod_coe_sort S]
    simp_rw [hfac_sum]
    exact Fintype.prod_sum fun (v : S) (χ : Fib v.1) ↦ ω v.1 χ.1
  have hrhs : (∑ᶠ (f : LocalCharFamily K) (_ : localCharFamilyConductor f = (I : Ideal (𝓞 K))),
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ω v (f.1 v)) =
      ∑ f : {f : LocalCharFamily K // localCharFamilyConductor f = (I : Ideal (𝓞 K))},
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ω v (f.1.1 v) := by
    rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv eqv.symm (fun g ↦ ∏ v : S, ω v.1 (g v).1)
    (fun f ↦ ∏ᶠ v : HeightOneSpectrum (𝓞 K), ω v (f.1.1 v)) fun g ↦ ?_
  have hsupp_g : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ ω v ((eqv.symm g).1.1 v)) ⊆ S := by
    intro v hv
    rw [Finset.mem_coe]
    by_contra hnot
    apply hv; dsimp only [eqv, ofTuple]
    simp [hnot, hω1 v]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_g, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  dsimp only [eqv, ofTuple]
  simp [v.2]

private lemma norm_localConductorSum_le_of_notMem_two {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω_le : ∀ v χ, ‖ω v χ‖ ≤ 1) {v : HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (e : ℕ) :
    ‖localConductorSum ω v e‖ ≤ 1 := by
  classical
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  obtain ⟨χ₁, hχ₁_ne, hχ₁_uniq⟩ := existsUnique_nontrivial_char_of_notMem_two hv2
  have huniv : (Finset.univ : Finset X) = {1, χ₁} := by
    ext χ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_or_ne χ 1 |>.imp_right (hχ₁_uniq χ)
  have hsum : localConductorSum ω v e =
      (if 0 = e then ω v 1 else 0) + (if 1 = e then ω v χ₁ else 0) := by
    rw [localConductorSum]
    have h1 : (∑ᶠ (χ : X) (_ : localArtinConductor χ = e), ω v χ) =
        ∑ χ : X, if localArtinConductor χ = e then ω v χ else 0 := by
      rw [← finsum_eq_sum_of_fintype]
      refine finsum_congr fun χ ↦ ?_
      by_cases hc : localArtinConductor χ = e <;> simp [hc]
    rw [h1, huniv, Finset.sum_pair hχ₁_ne.symm, localArtinConductor_one,
      localArtinConductor_eq_one_of_notMem_two hv2 hχ₁_ne]
  rw [hsum]
  rcases e with _ | _ | e
  · simp [hω_le v 1]
  · simp [hω_le v χ₁]
  · simp

private lemma norm_localConductorSum_le_card {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω_le : ∀ v χ, ‖ω v χ‖ ≤ 1) (v : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    ‖localConductorSum ω v e‖ ≤
      Nat.card (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) := by
  classical
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  have hsum : localConductorSum ω v e =
      ∑ χ : X, if localArtinConductor χ = e then ω v χ else 0 := by
    rw [localConductorSum, ← finsum_eq_sum_of_fintype]
    refine finsum_congr fun χ ↦ ?_
    by_cases hc : localArtinConductor χ = e <;> simp [hc]
  rw [hsum, Nat.card_eq_fintype_card]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ χ : X, ‖if localArtinConductor χ = e then ω v χ else 0‖
      ≤ ∑ _χ : X, (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
        split_ifs
        · exact hω_le v χ
        · simp
    _ = Fintype.card X := by simp

theorem finite_primes_above_two (K : Type*) [Field K] [NumberField K] :
    {v : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h2_ne : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact two_ne_zero
  refine (Ideal.finite_factors h2_ne).subset fun v hv ↦ ?_
  change v.asIdeal ∣ Ideal.span {(2 : 𝓞 K)}
  rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

theorem summable_norm_sub_one_of_notMem_two_le {K : Type*} [Field K] [NumberField K]
    {f : HeightOneSpectrum (𝓞 K) → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hodd : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∉ v.asIdeal →
      ‖f v - 1‖ ≤ ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖) :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ‖f v - 1‖ := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  have hg := summable_norm_absNorm_cpow_neg K hs
  have hfin : Summable fun v : HeightOneSpectrum (𝓞 K) ↦
      if v ∈ S₂ then ‖f v - 1‖ else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := S₂) fun v hv ↦ ite_eq_right hv
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) (hg.add hfin)
  by_cases hv : v ∈ S₂
  · simp only [hv, ite_true]
    linarith [norm_nonneg ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))]
  · simp only [hv, ite_false, add_zero]
    exact hodd v fun h2 ↦ hv ((finite_primes_above_two K).mem_toFinset.mpr h2)

/-- Uniform ideal-term summability for `weightedCharEulerData ω hω1` on $\mathrm{Re}(s) > 1$. -/
theorem summable_idealTerm_weightedCharEulerData {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (hω_le : ∀ v χ, ‖ω v χ‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (TauCeti.idealTerm K (weightedCharEulerData ω hω1).toIdealArithmeticFunction s) := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  let C : ℝ := ∏ v ∈ S₂,
    (Nat.card (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) : ℝ)
  refine TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := C) (fun I ↦ ?_) hs
  let T : Finset (HeightOneSpectrum (𝓞 K)) :=
    S₂ ∪ (finite_mulSupport_localConductorSum hω1 I).toFinset
  have hsub : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K)))) ⊆ T := by
    intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      ((finite_mulSupport_localConductorSum hω1 I).mem_toFinset.mpr hv))
  change ‖∏ᶠ v : HeightOneSpectrum (𝓞 K),
    localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K)))‖ ≤ C
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, norm_prod]
  calc ∏ v ∈ T, ‖localConductorSum ω v (multiplicity v.asIdeal (I : Ideal (𝓞 K)))‖
      ≤ ∏ v ∈ T, (if v ∈ S₂ then
          (Nat.card (TauCeti.unitFiltration (v.adicCompletion K) 0 →*
            Multiplicative (ZMod 2)) : ℝ) else 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
        by_cases hv : v ∈ S₂
        · simp only [hv, ↓reduceIte]
          exact norm_localConductorSum_le_card hω_le v _
        · simp only [hv, ↓reduceIte]
          have hv2 : (2 : 𝓞 K) ∉ v.asIdeal := fun h2 ↦
            hv ((finite_primes_above_two K).mem_toFinset.mpr h2)
          exact norm_localConductorSum_le_of_notMem_two hω_le hv2 _
    _ = C := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_left]

/-- General Euler product for `weightedCharEulerData ω hω1` on $\mathrm{Re}(s) > 1$. -/
theorem hasProd_weightedCharEulerData {K : Type*} [Field K] [NumberField K]
    {ω : ∀ v : HeightOneSpectrum (𝓞 K),
      (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → ℂ}
    (hω1 : ∀ v, ω v 1 = 1) (hω_le : ∀ v χ, ‖ω v χ‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
        ω v χ * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s))
      (LSeries
        (TauCeti.normCoeff K (weightedCharEulerData ω hω1).toIdealArithmeticFunction) s) := by
  have h := (weightedCharEulerData ω hω1).hasProd_eulerFactor
    (summable_idealTerm_weightedCharEulerData hω1 hω_le hs)
  simpa only [eulerFactor_weightedCharEulerData hω1] using h

end LocalCharEulerEngine

/-! ### Unsigned local-factor Euler product and Dedekind zeta (`\label{ f0formula}`, `real`) -/

section UnsignedEulerProduct

/-- Number of finitely supported local character families on $K$ of absolute conductor $n$. -/
def localCharFamilyCountExact (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {f : LocalCharFamily K // absLocalCharFamilyConductor f = n}

theorem localCharFamilyCountExact_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    localCharFamilyCountExact K n =
      Nat.card {f : LocalCharFamily K // absLocalCharFamilyConductor f = n} := by
  rfl

/-- Generating Dirichlet series $\sum_{n \ge 1} c_n n^{-s}$ of `localCharFamilyCountExact K`. -/
def localCharFamilyCountingFunction (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (localCharFamilyCountExact K n : ℂ)) s

theorem localCharFamilyCountingFunction_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    localCharFamilyCountingFunction K s =
      LSeries (fun n ↦ (localCharFamilyCountExact K n : ℂ)) s := by
  rfl

private lemma normCoeff_const_one_eq_localCharFamilyCountExact (K : Type*) [Field K]
    [NumberField K] (n : ℕ) :
    TauCeti.normCoeff K
        (weightedCharEulerData (K := K) (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ rfl)).toIdealArithmeticFunction
        n =
      (localCharFamilyCountExact K n : ℂ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [ArithmeticFunction.map_zero, localCharFamilyCountExact]
    have hempty : IsEmpty {f : LocalCharFamily K // absLocalCharFamilyConductor f = 0} := by
      refine ⟨fun ⟨f, hf0⟩ ↦ ?_⟩
      have hne : localCharFamilyConductor f ≠ ⊥ := by
        rw [localCharFamilyConductor]
        have hsub : Function.mulSupport
            (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal ^ localArtinConductor (f.1 v)) ⊆
            f.2.toFinset := fun v hv ↦ by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          intro h1; apply hv; dsimp only; rw [h1, localArtinConductor_one, pow_zero]
        rw [finprod_eq_prod_of_mulSupport_subset _ hsub, ← Submodule.zero_eq_bot]
        exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ v.ne_bot
      exact hne (Ideal.absNorm_eq_zero_iff.mp hf0)
    simp
  · rw [TauCeti.normCoeff_eq_sum_normFiber]
    let D := weightedCharEulerData (K := K) (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ rfl)
    have hterm : ∀ I ∈ TauCeti.normFiber K n,
        D.toIdealArithmeticFunction I =
          (Nat.card {f : LocalCharFamily K //
            localCharFamilyConductor f = (I : Ideal (𝓞 K))} : ℂ) := by
      intro I _
      obtain ⟨hfin, heq⟩ :=
        weightedCharEulerData_eq_sum_localCharFamily (K := K) (ω := fun _ _ ↦ (1 : ℂ))
          (fun _ ↦ rfl) I
      let _ := Fintype.ofFinite {f : LocalCharFamily K //
        localCharFamilyConductor f = (I : Ideal (𝓞 K))}
      change D I = _
      rw [heq]
      simp only [finprod_one]
      rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
    congr 1
    let Total := {f : LocalCharFamily K // absLocalCharFamilyConductor f = n}
    let toSigma : Total → Σ I : TauCeti.normFiber K n,
        {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun ⟨f, hfn⟩ ↦
        have hne : localCharFamilyConductor f ≠ ⊥ :=
          fun hb ↦ hn0 (hfn.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hb))
        ⟨⟨⟨localCharFamilyConductor f, mem_nonZeroDivisors_of_ne_zero hne⟩,
          (TauCeti.mem_normFiber K).mpr hfn⟩, ⟨f, rfl⟩⟩
    let ofSigma : (Σ I : TauCeti.normFiber K n,
        {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))}) → Total :=
      fun ⟨I, ⟨f, hfI⟩⟩ ↦ ⟨f, by
        rw [absLocalCharFamilyConductor, hfI]
        exact (TauCeti.mem_normFiber K).mp I.2⟩
    let eqvSigma : Total ≃ Σ I : TauCeti.normFiber K n,
        {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      { toFun := toSigma
        invFun := ofSigma
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, hfI⟩⟩ ↦ by dsimp only at hfI; subst hfI; rfl }
    have _ : ∀ I : TauCeti.normFiber K n,
        Finite {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun I ↦ (weightedCharEulerData_eq_sum_localCharFamily (K := K) (ω := fun _ _ ↦ (1 : ℂ))
        (fun _ ↦ rfl) I.1).1
    let _ : ∀ I : TauCeti.normFiber K n,
        Fintype {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun _ ↦ Fintype.ofFinite _
    let _ : Fintype Total := Fintype.ofEquiv _ eqvSigma.symm
    rw [localCharFamilyCountExact, Nat.card_congr eqvSigma, Nat.card_eq_fintype_card,
      Fintype.card_sigma, ← Finset.sum_coe_sort (TauCeti.normFiber K n)]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card

/-- For any number field $K$ and $\mathrm{Re}(s) > 1$, `localCharFamilyCountingFunction K`
converges absolutely and has Euler product $\prod_v g_v(s)$. -/
theorem localCharFamilyCountingFunction_hasProd (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (localCharFamilyCountExact K n : ℂ)) s ∧
      HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ localFactor v s)
        (localCharFamilyCountingFunction K s) := by
  let D := weightedCharEulerData (K := K) (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ rfl)
  have hsum_ideal := summable_idealTerm_weightedCharEulerData (K := K) (ω := fun _ _ ↦ (1 : ℂ))
    (fun _ ↦ rfl) (fun _ _ ↦ by simp) hs
  have hLsum : LSeriesSummable (TauCeti.normCoeff K D.toIdealArithmeticFunction) s :=
    TauCeti.LSeriesSummable_normCoeff K hsum_ideal
  have hhp := hasProd_weightedCharEulerData (K := K) (ω := fun _ _ ↦ (1 : ℂ))
    (fun _ ↦ rfl) (fun _ _ ↦ by simp) hs
  have hcongr_coeff : (⇑(TauCeti.normCoeff K D.toIdealArithmeticFunction) : ℕ → ℂ) =
      fun n ↦ (localCharFamilyCountExact K n : ℂ) :=
    funext (normCoeff_const_one_eq_localCharFamilyCountExact K)
  rw [hcongr_coeff] at hLsum hhp
  refine ⟨hLsum, ?_⟩
  rw [localCharFamilyCountingFunction]
  simpa only [one_mul, ← localFactor_def] using hhp

theorem integralIdeleConductor_eq_localCharFamilyConductor {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    integralIdeleConductor χ = localCharFamilyConductor (integralIdeleDualEquivLocalChars K χ) := by
  rw [integralIdeleConductor_def, localCharFamilyConductor]
  exact finprod_congr fun v ↦ by rw [integralIdeleDualEquivLocalChars_apply]

theorem absIntegralIdeleConductor_eq_absLocalCharFamilyConductor {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    absIntegralIdeleConductor χ =
      absLocalCharFamilyConductor (integralIdeleDualEquivLocalChars K χ) := by
  rw [absIntegralIdeleConductor_def, absLocalCharFamilyConductor,
    integralIdeleConductor_eq_localCharFamilyConductor]

/-- On any totally complex number field $K$, `charCountExact K n` coincides with
`localCharFamilyCountExact K n`. -/
theorem charCountExact_eq_localCharFamilyCountExact (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (n : ℕ) :
    charCountExact K n = localCharFamilyCountExact K n := by
  rw [charCountExact_def, localCharFamilyCountExact]
  refine Nat.card_congr (Equiv.subtypeEquiv (integralIdeleDualEquivLocalChars K) fun χ ↦ ?_)
  rw [absIntegralIdeleConductor_eq_absLocalCharFamilyConductor]

/-- **Theorem `\label{ f0formula}` (`thesis.tex`, lines 411–417)**: on a totally complex number
field $K$ and $\mathrm{Re}(s) > 1$, $f_0(s)$ converges absolutely and equals the Euler product
$\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$. -/
theorem simplifiedCountingFunction_summable {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (charCountExact K n : ℂ)) s := by
  simpa only [charCountExact_eq_localCharFamilyCountExact] using
    (localCharFamilyCountingFunction_hasProd K hs).1

theorem simplifiedCountingFunction_hasProd {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ localFactor v s)
      (simplifiedCountingFunction K s) := by
  have h := (localCharFamilyCountingFunction_hasProd K hs).2
  rw [localCharFamilyCountingFunction] at h
  rw [simplifiedCountingFunction_def]
  rwa [show (fun n ↦ (localCharFamilyCountExact K n : ℂ)) = fun n ↦ (charCountExact K n : ℂ) from
    funext fun n ↦ by rw [charCountExact_eq_localCharFamilyCountExact]] at h

theorem simplifiedCountingFunction_eq_eulerProduct {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    simplifiedCountingFunction K s = ∏' v : HeightOneSpectrum (𝓞 K), localFactor v s :=
  (simplifiedCountingFunction_hasProd hs).tprod_eq.symm

/-- Dyadic-odd decomposition of Theorem `\label{ f0formula}` (`thesis.tex`, line 414):
$f_0(s) = \prod_{\mathfrak{p} \mid 2} g_{\mathfrak{p}}(s) \times \prod_{\mathfrak{p} \nmid 2}
(1 + N(\mathfrak{p})^{-s})$ for $\mathrm{Re}(s) > 1$. -/
theorem simplifiedCountingFunction_eq_two_mul_odd {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    simplifiedCountingFunction K s =
      (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal), localFactor v s) *
        ∏' v : {v : HeightOneSpectrum (𝓞 K) // (2 : 𝓞 K) ∉ v.asIdeal},
          (1 + (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s)) := by
  classical
  have hsum_lf : Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ‖localFactor v s - 1‖ :=
    summable_norm_sub_one_of_notMem_two_le hs fun v hv2 ↦ by
      rw [localFactor_of_notMem_two hv2 s, add_sub_cancel_left]
  let S₂ : Set (HeightOneSpectrum (𝓞 K)) := {v | (2 : 𝓞 K) ∈ v.asIdeal}
  rw [simplifiedCountingFunction_eq_eulerProduct hs,
    tprod_eq_tprod_mul_tprod_compl_of_summable_norm_sub_one hsum_lf S₂]
  congr 1
  · have hfin : Finite S₂ := (finite_primes_above_two K).to_subtype
    let _ := Fintype.ofFinite S₂
    rw [tprod_fintype, ← finprod_eq_prod_of_fintype]
    exact finprod_subtype_eq_finprod_cond (f := fun v ↦ localFactor v s)
      (fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal)
  · exact tprod_congr fun v ↦ localFactor_of_notMem_two v.2 s

theorem one_add_absNorm_cpow_neg_ne_zero {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have hnorm1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by
    have heq : (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one]
  have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    have hgt := v.one_lt_norm_absNorm_cpow hs
    rw [Complex.cpow_neg, norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  exact hlt.ne hnorm1

/-- General Euler-product identity $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s) =
\frac{\zeta_K(s)}{\zeta_K(2s)} \prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(s)}{1 +
N(\mathfrak{p})^{-s}}$ on $\mathrm{Re}(s) > 1$ (`thesis.tex`, lines 435–449, 680–683). -/
theorem localFactor_eulerProduct_eq_dedekindZeta_div (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    (∏' v : HeightOneSpectrum (𝓞 K), localFactor v s) =
      (NumberField.dedekindZeta K s / NumberField.dedekindZeta K (2 * s)) *
        ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  classical
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hlf : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ localFactor v s)
      (∏' v : HeightOneSpectrum (𝓞 K), localFactor v s) :=
    (localCharFamilyCountingFunction_hasProd K hs).2.multipliable.hasProd
  have hζ1 := TauCeti.dedekindZeta_eulerProduct_hasProd (K := K) hs
  have hζ2 := TauCeti.dedekindZeta_eulerProduct_hasProd (K := K) hs2
  have hζ2_ne : NumberField.dedekindZeta K (2 * s) ≠ 0 :=
    TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs2
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  let corr : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦
    if (2 : 𝓞 K) ∈ v.asIdeal then
      localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
    else 1
  have hcorr_prod : HasProd corr (∏ v ∈ S₂, corr v) :=
    hasProd_prod_of_ne_finset_one fun v hv ↦ by
      have hnot : (2 : 𝓞 K) ∉ v.asIdeal :=
        fun h2 ↦ hv ((finite_primes_above_two K).mem_toFinset.mpr h2)
      simp [corr, hnot]
  have hprod_fin : ∏ v ∈ S₂, corr v =
      ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    rw [finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm]
    exact Finset.prod_congr rfl fun v hv ↦
      ite_eq_left ((finite_primes_above_two K).mem_toFinset.mp hv)
  have hfun_eq : (fun v : HeightOneSpectrum (𝓞 K) ↦
        localFactor v s * (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * s)))⁻¹) =
      fun v ↦ (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ * corr v := by
    funext v
    have hsub_ne : 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
      intro h0
      have hgt := v.one_lt_norm_absNorm_cpow hs0
      have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
        rw [Complex.cpow_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      have h1 : (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hlt
      exact lt_irrefl _ hlt
    have hadd_ne : 1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 :=
      one_add_absNorm_cpow_neg_ne_zero v hs0
    have hsq : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * s)) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have hsub2_ne : 1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 2 ≠ 0 := by
      rw [show 1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ 2 =
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) *
          (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) by ring]
      exact mul_ne_zero hsub_ne hadd_ne
    by_cases hv : (2 : 𝓞 K) ∈ v.asIdeal
    · simp only [corr, hv, ↓reduceIte]
      rw [hsq]
      field_simp [hsub_ne, hadd_ne, hsub2_ne]
      ring
    · simp only [corr, hv, ↓reduceIte, mul_one, localFactor_of_notMem_two hv s]
      rw [hsq]
      field_simp [hsub_ne, hsub2_ne]
      ring
  have hlhs := hlf.mul hζ2
  rw [hfun_eq] at hlhs
  have hmul_eq : (∏' v : HeightOneSpectrum (𝓞 K), localFactor v s) *
        NumberField.dedekindZeta K (2 * s) =
      NumberField.dedekindZeta K s * ∏ v ∈ S₂, corr v :=
    hlhs.unique (hζ1.mul hcorr_prod)
  rw [hprod_fin] at hmul_eq
  rw [div_mul_eq_mul_div, eq_div_iff_mul_eq hζ2_ne]
  exact hmul_eq

/-- **Theorem `\label{real}` (identity part, `thesis.tex`, lines 435–439)**: for a totally complex
number field $K$ and $\mathrm{Re}(s) > 1$,
$f_0(s) = \frac{\zeta_K(s)}{\zeta_K(2s)} \prod_{\mathfrak{p} \mid 2}
\frac{g_{\mathfrak{p}}(s)}{1 + N(\mathfrak{p})^{-s}}$. -/
theorem simplifiedCountingFunction_eq_dedekindZeta_div {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] {s : ℂ} (hs : 1 < s.re) :
    simplifiedCountingFunction K s =
      (NumberField.dedekindZeta K s / NumberField.dedekindZeta K (2 * s)) *
        ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  rw [simplifiedCountingFunction_eq_eulerProduct hs,
    localFactor_eulerProduct_eq_dedekindZeta_div K hs]

/-- Analytic continuation of $f_0(s)$ (and of $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$ for any
number field $K$) to $\{\mathrm{Re}(s) > 1/2, s \neq 1\}$ (`thesis.tex`, lines 438–440). -/
def simplifiedCountingCont (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (TauCeti.LFunctions.dedekindZetaC K s / TauCeti.LFunctions.dedekindZetaC K (2 * s)) *
    ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
      localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

theorem analyticOnNhd_localFactor {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    AnalyticOnNhd ℂ (localFactor v) Set.univ := by
  classical
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  have hfn : localFactor v = fun s : ℂ ↦
      ∑ χ : X, (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s) := by
    ext s; rw [localFactor_def, finsum_eq_sum_of_fintype]
  rw [hfn]
  have hdiff : Differentiable ℂ (fun s : ℂ ↦
      ∑ χ : X, (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s)) := by
    intro s
    refine DifferentiableAt.fun_sum fun χ _ ↦ ?_
    exact ((differentiableAt_const _).mul differentiableAt_id).const_cpow
      (Or.inl v.natCast_absNorm_ne_zero)
  exact hdiff.differentiableOn.analyticOnNhd isOpen_univ

theorem analyticOnNhd_dyadic_ratio (K : Type*) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      {s : ℂ | 0 < s.re} := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  have hfn : (fun s : ℂ ↦ ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      fun s : ℂ ↦ ∏ v ∈ S₂,
        localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    ext s
    exact finprod_cond_eq_prod_of_cond_iff _ fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
  rw [hfn]
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  refine (DifferentiableAt.fun_finsetProd fun v _ ↦ ?_).differentiableWithinAt
  have hlf : DifferentiableAt ℂ (localFactor v) s :=
    (analyticOnNhd_localFactor v s (Set.mem_univ s)).differentiableAt
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) s :=
    (differentiableAt_const 1).add
      (differentiableAt_id.neg.const_cpow (Or.inl v.natCast_absNorm_ne_zero))
  exact hlf.div hden (one_add_absNorm_cpow_neg_ne_zero v hs)

theorem analyticOnNhd_inv_dedekindZetaC_two_mul (K : Type*) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ (TauCeti.LFunctions.dedekindZetaC K (2 * s))⁻¹)
      {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs2 : 1 < (2 * s).re := by simp; linarith [show 1 / 2 < s.re from hs]
  have hanal : AnalyticAt ℂ (fun z : ℂ ↦ TauCeti.LFunctions.dedekindZetaC K (2 * z)) s :=
    (TauCeti.LFunctions.analyticOnNhd_dedekindZetaC (K := K) (2 * s) hs2).comp
      (analyticAt_const.mul analyticAt_id)
  have hne : TauCeti.LFunctions.dedekindZetaC K (2 * s) ≠ 0 := by
    have hs2_pos : 0 < (2 * s).re := zero_lt_one.trans hs2
    have hs2_ne1 : 2 * s ≠ 1 := fun h1 ↦ by rw [h1] at hs2; simp at hs2
    rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs2_pos hs2_ne1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K) hs2]
    exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs2
  exact hanal.inv hne

/-- `simplifiedCountingCont K` agrees with $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$ on
$\mathrm{Re}(s) > 1$. -/
theorem simplifiedCountingCont_eq_eulerProduct (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    simplifiedCountingCont K s = ∏' v : HeightOneSpectrum (𝓞 K), localFactor v s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at hs
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hs2_pos : 0 < (2 * s).re := zero_lt_one.trans hs2
  have hs2_ne1 : 2 * s ≠ 1 := fun h ↦ by rw [h] at hs2; simp at hs2
  rw [localFactor_eulerProduct_eq_dedekindZeta_div K hs, simplifiedCountingCont,
    NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs0 hs1,
    NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K) hs,
    NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs2_pos hs2_ne1,
    NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K) hs2]

/-- **Theorem `\label{real}` (holomorphic continuation and simple pole, `thesis.tex`,
lines 435–441)**: `simplifiedCountingCont K` agrees with $f_0(s)$ on $\mathrm{Re}(s) > 1$, is
analytic on a neighborhood of $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1/2 \wedge s \neq 1\}$,
and admits a simple-pole decomposition $r_0 / (s - 1) + h_0(s)$ with $h_0$ analytic on
$\{\mathrm{Re}(s) > 1/2\}$ and $r_0 \neq 0$. -/
theorem analyticOnNhd_simplifiedCountingCont (K : Type*) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (simplifiedCountingCont K) {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hcongr : Set.EqOn
      (fun s : ℂ ↦ (NumberField.Hecke.dedekindZetaCont K s *
        (TauCeti.LFunctions.dedekindZetaC K (2 * s))⁻¹) *
        ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      (simplifiedCountingCont K) {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
    intro s hs
    have hs0 : 0 < s.re := by linarith [hs.1]
    simp only [simplifiedCountingCont, div_eq_mul_inv,
      NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs0 hs.2]
  intro s hs
  have hs0 : 0 < s.re := by linarith [hs.1]
  have h1 : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaCont K) s :=
    NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one (K := K) s ⟨hs0, hs.2⟩
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (TauCeti.LFunctions.dedekindZetaC K (2 * z))⁻¹) s :=
    analyticOnNhd_inv_dedekindZetaC_two_mul K s hs.1
  have h3 : AnalyticAt ℂ
      (fun z : ℂ ↦ ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        localFactor v z / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))) s :=
    analyticOnNhd_dyadic_ratio K s hs0
  exact ((h1.mul h2).mul h3).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) hcongr)

/-- Residue of $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$ (and of $f_0(s)$) at $s = 1$. -/
def localFactorEulerResidue (K : Type*) [Field K] [NumberField K] : ℂ :=
  ((NumberField.dedekindZeta_residue K : ℂ) / NumberField.dedekindZeta K 2) *
    ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
      localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ))

theorem localFactorEulerResidue_def (K : Type*) [Field K] [NumberField K] :
    localFactorEulerResidue K =
      ((NumberField.dedekindZeta_residue K : ℂ) / NumberField.dedekindZeta K 2) *
        ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)) := by
  rfl

/-- Explicit simple-pole decomposition of `simplifiedCountingCont K` across $\mathrm{Re}(s) > 1/2$
with nonzero residue `localFactorEulerResidue K`. -/
theorem simplifiedCountingCont_eq_pole_add_analytic (K : Type*) [Field K] [NumberField K] :
    localFactorEulerResidue K ≠ 0 ∧
      ∃ h₀ : ℂ → ℂ,
        AnalyticOnNhd ℂ h₀ {s : ℂ | 1 / 2 < s.re} ∧
        ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 →
          simplifiedCountingCont K s = localFactorEulerResidue K / (s - 1) + h₀ s := by
  let g₀ : ℂ → ℂ := NumberField.Hecke.dedekindZetaMulSubOne K
  let Φ : ℂ → ℂ := fun s ↦ (TauCeti.LFunctions.dedekindZetaC K (2 * s))⁻¹ *
    ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
      localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hg₀_anal : AnalyticOnNhd ℂ g₀ {s : ℂ | 1 / 2 < s.re} := fun s hs ↦
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) s
      (show 0 < s.re by linarith [show 1 / 2 < s.re from hs])
  have hΦ_anal : AnalyticOnNhd ℂ Φ {s : ℂ | 1 / 2 < s.re} := fun s hs ↦
    (analyticOnNhd_inv_dedekindZetaC_two_mul K s hs).mul
      (analyticOnNhd_dyadic_ratio K s (show 0 < s.re by linarith [show 1 / 2 < s.re from hs]))
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by simp; norm_num
  have hdg₀_anal : AnalyticOnNhd ℂ (dslope g₀ 1) {s : ℂ | 1 / 2 < s.re} :=
    ((Complex.differentiableOn_dslope (hopen.mem_nhds h1_mem)).mpr
      hg₀_anal.differentiableOn).analyticOnNhd hopen
  have hdΦ_anal : AnalyticOnNhd ℂ (dslope Φ 1) {s : ℂ | 1 / 2 < s.re} :=
    ((Complex.differentiableOn_dslope (hopen.mem_nhds h1_mem)).mpr
      hΦ_anal.differentiableOn).analyticOnNhd hopen
  have hζ2_eq : TauCeti.LFunctions.dedekindZetaC K (2 * (1 : ℂ)) =
      NumberField.dedekindZeta K 2 := by
    rw [mul_one, NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K)
        (by norm_num : 0 < (2 : ℂ).re) (by norm_num : (2 : ℂ) ≠ 1),
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K)
        (by norm_num : 1 < (2 : ℂ).re)]
  have hres_eq : g₀ 1 * Φ 1 = localFactorEulerResidue K := by
    dsimp only [g₀, Φ, localFactorEulerResidue]
    rw [NumberField.Hecke.dedekindZetaMulSubOne_one, hζ2_eq, div_eq_mul_inv, mul_assoc]
  have hres_ne : localFactorEulerResidue K ≠ 0 := by
    classical
    rw [localFactorEulerResidue]
    have h1 : (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
    have h2 : NumberField.dedekindZeta K 2 ≠ 0 :=
      TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num : 1 < (2 : ℂ).re)
    refine mul_ne_zero (div_ne_zero h1 h2) ?_
    let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
    have hfin_eq : (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ))) =
        ∏ v ∈ S₂, localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)) :=
      finprod_cond_eq_prod_of_cond_iff _ fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
    rw [hfin_eq]
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ div_ne_zero ?_
      (one_add_absNorm_cpow_neg_ne_zero v (by norm_num))
    have _ : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
    let _ := Fintype.ofFinite X
    rw [localFactor_def, finsum_eq_sum_of_fintype]
    have hre_pos : 0 < (∑ χ : X,
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * (1 : ℂ))).re := by
      rw [Complex.re_sum]
      have hterm_pos : ∀ χ : X,
          0 < ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * (1 : ℂ))).re := by
        intro χ
        have hN_pos : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
          by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).trans_le' (by decide)
        have hreal : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * (1 : ℂ)) =
            (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(localArtinConductor χ : ℝ)) : ℝ) : ℂ) := by
          rw [mul_one, ← Complex.ofReal_natCast (Ideal.absNorm v.asIdeal),
            ← Complex.ofReal_natCast (localArtinConductor χ), ← Complex.ofReal_neg,
            Complex.ofReal_cpow hN_pos.le]
        rw [hreal, Complex.ofReal_re]
        exact Real.rpow_pos_of_pos hN_pos _
      exact Finset.sum_pos (fun χ _ ↦ hterm_pos χ) ⟨1, Finset.mem_univ 1⟩
    exact fun h0 ↦ by rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  refine ⟨hres_ne, fun s ↦ g₀ 1 * dslope Φ 1 s + Φ s * dslope g₀ 1 s, ?_, fun s hs hs1 ↦ ?_⟩
  · exact fun s hs ↦ ((analyticAt_const.mul (hdΦ_anal s hs)).add
      ((hΦ_anal s hs).mul (hdg₀_anal s hs)))
  · have hs0 : 0 < s.re := by linarith
    have hs_ne0 : s ≠ 0 := fun h0 ↦ by subst h0; simp at hs0
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζs : TauCeti.LFunctions.dedekindZetaC K s = g₀ s / (s - 1) := by
      rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs0 hs1,
        eq_div_iff hsub_ne, mul_comm]
      exact (NumberField.Hecke.dedekindZetaMulSubOne_eq_mul (K := K) hs_ne0 hs1).symm
    have hg₀_sub : (s - 1) * dslope g₀ 1 s = g₀ s - g₀ 1 := by
      simpa only [smul_eq_mul] using sub_smul_dslope g₀ 1 s
    have hΦ_sub : (s - 1) * dslope Φ 1 s = Φ s - Φ 1 := by
      simpa only [smul_eq_mul] using sub_smul_dslope Φ 1 s
    have hslhs : simplifiedCountingCont K s = (g₀ s / (s - 1)) * Φ s := by
      dsimp only [simplifiedCountingCont, Φ]
      rw [hζs, div_eq_mul_inv, mul_assoc]
    rw [hslhs, ← hres_eq]
    field_simp [hsub_ne]
    linear_combination -(Φ s * hg₀_sub) - (g₀ 1 * hΦ_sub)

end UnsignedEulerProduct

end Papers.arxiv_2109_09848

end
