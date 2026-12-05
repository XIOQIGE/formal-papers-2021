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
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2109_09848.CountingFunctions
public import Papers.arxiv_2109_09848.TauberianResidue
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.RingTheory.DedekindDomain.Factorization
import Papers.arxiv_2109_09848.OddPrimeCharacters
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Section 8 Continuation and Tauberian Bridge for Quadratic Extensions

This module formalizes the Dedekind-zeta Tauberian assembly and Section 8's $L$-function
factorization and holomorphic continuation of $f_-(s)$ (`\label{zeta}`, `thesis.tex`,
lines 555–611) from Alexandr Beneš, *Counting extensions of imaginary quadratic fields*
(`arXiv:2109.09848v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Positivity of $\zeta_K(2)$, dyadic Euler factor at $s = 1$, and Tauberian assembly**:
  `dedekindZeta_two_re_pos`, `dyadicEulerFactorAtOne_pos`,
  `quadExtCountLE_eq_sum_quadExtCountExact_of_finite`, and
  `quadExtCountLE_asymptotic_of_countingFunction_eq`.
* **Theorem `\label{zeta}`** (`thesis.tex`, lines 600–608): Dirichlet $L$-function factorization of
  $f_-(s)$ (`dirichletCharFourMulQuad`, `signedCountingFunction_eq_LFunction_mul`) and holomorphic
  continuation of $f_-(s)$ to $\mathrm{Re}(s) > 1/2$ whenever $\mathrm{disc}(K) \neq -4$
  (`signedCountingCont`, `analyticOnNhd_signedCountingCont`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.Units Polynomial
open ValuativeRel TauCeti TauCeti.Multiquadratic
open scoped nonZeroDivisors Topology

/-! ### Positivity of $\zeta_K(2)$, dyadic factor at $s = 1$, and Tauberian assembly -/

section TauberianBridge

theorem dedekindZeta_two_im_eq_zero (K : Type*) [Field K] [NumberField K] :
    (NumberField.dedekindZeta K 2).im = 0 := by
  have hsum : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) 2 :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by norm_num)
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries,
    Complex.im_tsum hsum]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hreal : LSeries.term (fun m ↦ (TauCeti.dedekindZetaCoeff K m : ℂ)) 2 n =
        (((TauCeti.dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) := by
      rw [LSeries.term_of_ne_zero hn0, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast]
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]

theorem dedekindZeta_two_re_pos (K : Type*) [Field K] [NumberField K] :
    0 < (NumberField.dedekindZeta K 2).re := by
  have hsum : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) 2 :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by norm_num)
  have hre_sum : Summable (fun n ↦
      (LSeries.term (fun m ↦ (TauCeti.dedekindZetaCoeff K m : ℂ)) 2 n).re) :=
    Complex.reCLM.summable hsum
  have hterm_nn : ∀ n : ℕ,
      0 ≤ (LSeries.term (fun m ↦ (TauCeti.dedekindZetaCoeff K m : ℂ)) 2 n).re := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hreal : LSeries.term (fun m ↦ (TauCeti.dedekindZetaCoeff K m : ℂ)) 2 n =
          (((TauCeti.dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hn0, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          Complex.cpow_natCast]
        push_cast; rfl
      rw [hreal, Complex.ofReal_re]
      positivity
  have h1_pos : 0 < (LSeries.term (fun m ↦ (TauCeti.dedekindZetaCoeff K m : ℂ)) 2 1).re := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    have hc1 : TauCeti.dedekindZetaCoeff K 1 = 1 := by
      have hfib1 : TauCeti.normFiber K 1 = {1} := by
        ext I
        rw [TauCeti.mem_normFiber, Finset.mem_singleton]
        exact ⟨fun hI ↦ Subtype.ext ((Ideal.absNorm_eq_one_iff.mp hI).trans Ideal.one_eq_top.symm),
          fun hI ↦ by rw [hI, Submonoid.coe_one, Ideal.one_eq_top]; exact Ideal.absNorm_top⟩
      rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K one_ne_zero, hfib1, Finset.card_singleton]
    rw [hc1]; simp
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries, Complex.re_tsum hsum]
  exact lt_of_lt_of_le h1_pos (hre_sum.le_tsum 1 fun m _ ↦ hterm_nn m)

theorem dedekindZeta_two_eq_ofReal_re (K : Type*) [Field K] [NumberField K] :
    NumberField.dedekindZeta K 2 = ((NumberField.dedekindZeta K 2).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [dedekindZeta_two_im_eq_zero]

/-- Real value of the dyadic Euler-factor ratio
$\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}$ at $s = 1$. -/
def dyadicEulerFactorAtOne (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
    (localFactor v 1).re / (1 + (Ideal.absNorm v.asIdeal : ℝ)⁻¹)

private lemma localFactor_one_eq_ofReal_re_and_pos {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    localFactor v 1 = ((localFactor v 1).re : ℂ) ∧ 0 < (localFactor v 1).re := by
  classical
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  have hN_pos : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
    by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).trans_le' (by decide)
  have hval : localFactor v 1 =
      ((∑ χ : X, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(localArtinConductor χ : ℝ)) : ℝ) : ℂ) := by
    rw [localFactor_def, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [mul_one, ← Complex.ofReal_natCast (Ideal.absNorm v.asIdeal),
      ← Complex.ofReal_natCast (localArtinConductor χ), ← Complex.ofReal_neg,
      Complex.ofReal_cpow hN_pos.le]
  have hre : (localFactor v 1).re =
      ∑ χ : X, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(localArtinConductor χ : ℝ)) := by
    rw [hval, Complex.ofReal_re]
  refine ⟨by rw [hre, hval], ?_⟩
  rw [hre]
  exact Finset.sum_pos (fun χ _ ↦ Real.rpow_pos_of_pos hN_pos _) ⟨1, Finset.mem_univ 1⟩

theorem dyadicEulerFactorAtOne_pos (K : Type*) [Field K] [NumberField K] :
    0 < dyadicEulerFactorAtOne K := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  have hfin : dyadicEulerFactorAtOne K =
      ∏ v ∈ S₂, (localFactor v 1).re / (1 + (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
    rw [dyadicEulerFactorAtOne]
    exact finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
  rw [hfin]
  refine Finset.prod_pos fun v _ ↦ div_pos (localFactor_one_eq_ofReal_re_and_pos v).2 ?_
  have hN_pos : 0 < (Ideal.absNorm v.asIdeal : ℝ) :=
    by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).trans_le' (by decide)
  positivity

theorem ofReal_dyadicEulerFactorAtOne_eq (K : Type*) [Field K] [NumberField K] :
    ((dyadicEulerFactorAtOne K : ℝ) : ℂ) =
      ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)) := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  have hlhs : dyadicEulerFactorAtOne K =
      ∏ v ∈ S₂, (localFactor v 1).re / (1 + (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
    rw [dyadicEulerFactorAtOne]
    exact finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
  have hrhs : (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ))) =
      ∏ v ∈ S₂, localFactor v 1 / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)) :=
    finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
  rw [hlhs, hrhs, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.ofReal_div, ← (localFactor_one_eq_ofReal_re_and_pos v).1, Complex.cpow_neg_one]
  push_cast; rfl

theorem localFactorEulerResidue_eq_ofReal (K : Type*) [Field K] [NumberField K] :
    localFactorEulerResidue K =
      (((NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
        dyadicEulerFactorAtOne K : ℝ) : ℂ) := by
  rw [localFactorEulerResidue_def, dedekindZeta_two_eq_ofReal_re K,
    ← ofReal_dyadicEulerFactorAtOne_eq]
  push_cast; rfl

theorem quadExtAbsDiscr_pos {K : Type*} [Field K] [NumberField K] (L : QuadraticExtensions K) :
    0 < quadExtAbsDiscr L := by
  rw [quadExtAbsDiscr_def]
  exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero L.1)

/-- Cumulative quadratic-extension count $a_K(N)$ equals $\sum_{n=1}^N a_n$ whenever each fiber of
`quadExtAbsDiscr` is finite. -/
theorem quadExtCountLE_eq_sum_quadExtCountExact_of_finite {K : Type*} [Field K] [NumberField K]
    (hfin : ∀ n : ℕ, n ≠ 0 → Finite {L : QuadraticExtensions K // quadExtAbsDiscr L = n})
    (N : ℕ) :
    quadExtCountLE K N = ∑ n ∈ Finset.Icc 1 N, quadExtCountExact K n := by
  classical
  have hfin0 : ∀ n : ℕ, Finite {L : QuadraticExtensions K // quadExtAbsDiscr L = n} := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty : IsEmpty {L : QuadraticExtensions K // quadExtAbsDiscr L = 0} :=
        ⟨fun ⟨L, h0⟩ ↦ (quadExtAbsDiscr_pos L).ne' h0⟩
      infer_instance
    · exact hfin n hn0
  let _ : ∀ n : ℕ, Fintype {L : QuadraticExtensions K // quadExtAbsDiscr L = n} :=
    fun n ↦ Fintype.ofFinite _
  let toSig : {L : QuadraticExtensions K // quadExtAbsDiscr L ≤ N} →
      Σ m : Finset.Icc 1 N, {L : QuadraticExtensions K // quadExtAbsDiscr L = m.1} :=
    fun ⟨L, hle⟩ ↦
      ⟨⟨quadExtAbsDiscr L, Finset.mem_Icc.mpr ⟨quadExtAbsDiscr_pos L, hle⟩⟩, ⟨L, rfl⟩⟩
  let ofSig : (Σ m : Finset.Icc 1 N,
      {L : QuadraticExtensions K // quadExtAbsDiscr L = m.1}) →
      {L : QuadraticExtensions K // quadExtAbsDiscr L ≤ N} :=
    fun ⟨m, ⟨L, hLm⟩⟩ ↦ ⟨L, hLm ▸ (Finset.mem_Icc.mp m.2).2⟩
  let eqv : {L : QuadraticExtensions K // quadExtAbsDiscr L ≤ N} ≃
      Σ m : Finset.Icc 1 N, {L : QuadraticExtensions K // quadExtAbsDiscr L = m.1} :=
    { toFun := toSig
      invFun := ofSig
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hLm⟩⟩ ↦ by dsimp only at hLm; subst hLm; rfl }
  let _ : Fintype {L : QuadraticExtensions K // quadExtAbsDiscr L ≤ N} :=
    Fintype.ofEquiv _ eqv.symm
  rw [quadExtCountLE_def, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma,
    ← Finset.sum_coe_sort (Finset.Icc 1 N)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [quadExtCountExact_def, Nat.card_eq_fintype_card]

theorem finite_quadExtAbsDiscr_fiber_of_isTotallyComplex {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] (hodd : Odd (NumberField.classNumber K)) (n : ℕ) (hn0 : n ≠ 0) :
    Finite {L : QuadraticExtensions K // quadExtAbsDiscr L = n} := by
  classical
  let d2 : ℕ := (NumberField.discr K).natAbs ^ 2
  have hd2_pos : 0 < d2 := pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) 2
  by_cases hdvd : d2 ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk0 : k ≠ 0 := fun h0 ↦ hn0 (by simp [h0])
    have _ : ∀ I : TauCeti.normFiber K k,
        Finite {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun I ↦ (weightedCharEulerData_eq_sum_localCharFamily
        (ω := fun _ _ ↦ (1 : ℂ)) (fun _ ↦ rfl) I.1).1
    let toSig : {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} →
        Σ I : TauCeti.normFiber K k,
          {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun ⟨f, hfk⟩ ↦
        ⟨⟨⟨localCharFamilyConductor f, mem_nonZeroDivisors_of_ne_zero fun hb ↦
          hk0 (hfk.symm.trans
            (absLocalCharFamilyConductor_def f ▸ Ideal.absNorm_eq_zero_iff.mpr hb))⟩,
          (TauCeti.mem_normFiber K).mpr (absLocalCharFamilyConductor_def f ▸ hfk)⟩, ⟨f, rfl⟩⟩
    have hinj_sig : Function.Injective toSig := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (fun x ↦ x.2.1) h)
    have _ : Finite {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} :=
      Finite.of_injective toSig hinj_sig
    let eqvCF : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        absIntegralIdeleConductor χ = k} ≃
        {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} :=
      Equiv.subtypeEquiv (integralIdeleDualEquivLocalChars K) fun χ ↦ by
        rw [absIntegralIdeleConductor_eq_absLocalCharFamilyConductor]
    have _ : Finite {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        absIntegralIdeleConductor χ = k} :=
      Finite.of_equiv _ eqvCF.symm
    let E := quadraticExtensionsEquivUnitVanishingDual K hodd
    let toChar : {L : QuadraticExtensions K // quadExtAbsDiscr L = d2 * k} →
        {χ : TauCeti.continuousZModDual 2 (integralIdeles K) // absIntegralIdeleConductor χ = k} :=
      fun ⟨L, hL⟩ ↦
        ⟨(E L).1, Nat.mul_right_cancel hd2_pos (by
          have h1 := quadExtAbsDiscr_eq_of_unitVanishingDual hodd L
          dsimp only [d2] at hL ⊢
          linarith)⟩
    refine Finite.of_injective toChar fun ⟨L₁, _⟩ ⟨L₂, _⟩ h ↦ ?_
    have hE : E L₁ = E L₂ := Subtype.ext (congrArg (fun z ↦ z.1) h)
    exact Subtype.ext (E.injective hE)
  · have hempty : IsEmpty {L : QuadraticExtensions K // quadExtAbsDiscr L = n} :=
      ⟨fun ⟨L, hL⟩ ↦ hdvd ⟨absIntegralIdeleConductor (quadExtIntegralIdeleZModChar K L), by
        rw [← hL, quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul, mul_comm]⟩⟩
    infer_instance

/-- Reusable Tauberian assembly turning a `countingFunction K` decomposition into the cumulative
asymptotic $a_K(n) = C n + o(n)$. -/
theorem quadExtCountLE_asymptotic_of_countingFunction_eq {K : Type} [Field K] [NumberField K]
    (hfin : ∀ n : ℕ, n ≠ 0 → Finite {L : QuadraticExtensions K // quadExtAbsDiscr L = n})
    {κ : ℝ} (hκ : 0 < κ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H {s : ℂ | 1 ≤ s.re})
    (hcount : ∀ s : ℂ, 1 < s.re →
      LSeriesSummable (fun n ↦ (quadExtCountExact K n : ℂ)) s ∧
        countingFunction K s =
          (κ : ℂ) * ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) *
            simplifiedCountingCont K s + H s) :
    let C : ℝ := κ * ((NumberField.discr K).natAbs : ℝ) ^ (-2 : ℝ) *
      (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
      dyadicEulerFactorAtOne K
    0 < C ∧
      (fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  intro C
  have hd_pos_nat : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hd_pos : 0 < ((NumberField.discr K).natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hres_pos : 0 < NumberField.dedekindZeta_residue K :=
      NumberField.dedekindZeta_residue_pos K
    have hζ2_pos : 0 < (NumberField.dedekindZeta K 2).re := dedekindZeta_two_re_pos K
    have hdy_pos : 0 < dyadicEulerFactorAtOne K := dyadicEulerFactorAtOne_pos K
    positivity
  obtain ⟨_, h₀, hh₀_anal, hh₀_eq⟩ := simplifiedCountingCont_eq_pole_add_analytic K
  let Ψ : ℂ → ℂ := fun s ↦ (κ : ℂ) * ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s)
  have hΨ_diff : Differentiable ℂ Ψ := fun s ↦
    (differentiableAt_const _).mul
      (((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr hd_pos_nat.ne')))
  have hΨ_anal : AnalyticOnNhd ℂ Ψ Set.univ := hΨ_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hdΨ_anal : AnalyticOnNhd ℂ (dslope Ψ 1) Set.univ :=
    ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ 1))).mpr
      hΨ_diff.differentiableOn).analyticOnNhd isOpen_univ
  let h_tot : ℂ → ℂ := fun s ↦ localFactorEulerResidue K * dslope Ψ 1 s + Ψ s * h₀ s + H s
  have hh_tot_anal : AnalyticOnNhd ℂ h_tot {s : ℂ | 1 ≤ s.re} := fun s hs ↦ by
    have hs12 : s ∈ {z : ℂ | 1 / 2 < z.re} :=
      show 1 / 2 < s.re by linarith [show 1 ≤ s.re from hs]
    exact (((analyticAt_const.mul (hdΨ_anal s (Set.mem_univ s))).add
      ((hΨ_anal s (Set.mem_univ s)).mul (hh₀_anal s hs12))).add (hH s hs))
  have hΨ1 : Ψ 1 = (((κ * ((NumberField.discr K).natAbs : ℝ) ^ (-2 : ℝ)) : ℝ) : ℂ) := by
    dsimp only [Ψ]
    rw [mul_one, ← Complex.ofReal_natCast ((NumberField.discr K).natAbs),
      show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hd_pos.le]
    push_cast; rfl
  have hr_eq : Ψ 1 * localFactorEulerResidue K = (C : ℂ) := by
    rw [hΨ1, localFactorEulerResidue_eq_ofReal]
    dsimp only [C]
    push_cast; ring
  have hL_has : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n ↦ (((quadExtCountExact K n : ℝ) : ℂ))) s
        ((C : ℂ) / (s - 1) + h_tot s) := by
    intro s hs
    have hs12 : 1 / 2 < s.re := by linarith
    have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at hs
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    obtain ⟨hsum, heq⟩ := hcount s hs
    have hhas := hsum.LSeriesHasSum
    rw [← countingFunction_def, heq] at hhas
    have hΨ_sub : (s - 1) * dslope Ψ 1 s = Ψ s - Ψ 1 := by
      simpa only [smul_eq_mul] using sub_smul_dslope Ψ 1 s
    have hval : Ψ s * simplifiedCountingCont K s + H s = (C : ℂ) / (s - 1) + h_tot s := by
      rw [hh₀_eq s hs12 hs1, ← hr_eq]
      dsimp only [h_tot]
      field_simp [hsub_ne]
      linear_combination -(localFactorEulerResidue K * hΨ_sub)
    rw [← hval]
    simpa only [Complex.ofReal_natCast] using hhas
  have ho := tauberian_simple_pole_nat (a := fun n ↦ (quadExtCountExact K n : ℝ))
    (fun n _ ↦ Nat.cast_nonneg _) hh_tot_anal hL_has
  rw [Complex.ofReal_re] at ho
  refine ⟨hC_pos, ?_⟩
  refine ho.congr_left fun n ↦ ?_
  rw [quadExtCountLE_eq_sum_quadExtCountExact_of_finite hfin n, Nat.cast_sum]

end TauberianBridge

/-! ### Section 8, Theorem `\label{zeta}`: $L$-function factorization and continuation -/

section TheoremZeta

theorem residueChar_eq_iff_mem_asIdeal {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.residueChar (v.adicCompletion K) = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  constructor
  · intro hrc
    have h1 : ringChar 𝓀[v.adicCompletion K] = p := by
      have _ := TauCeti.charP_residueField_residueChar (v.adicCompletion K)
      exact (ringChar.eq 𝓀[v.adicCompletion K] _).trans hrc
    exact (v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := p)).mp (h1 ▸ dvd_rfl)
  · intro hpv
    have _ := liesOver_span_natCast_of_mem hp hpv
    exact residueChar_adicCompletion_of_liesOver hp

theorem finite_primes_above_nat {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : n ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (n : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have hn_ne : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hn
  refine (Ideal.finite_factors hn_ne).subset fun v hv ↦ ?_
  change v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}
  rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

theorem hasProd_tprod_fiberwise_of_finite {α β γ : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [RegularSpace α] {f : β → α} {a : α} (hf : HasProd f a) (g : β → γ)
    (hfin : ∀ c : γ, Finite {b : β // g b = c}) :
    HasProd (fun c : γ ↦ ∏' b : {b : β // g b = c}, f b.1) a := by
  refine (((Equiv.sigmaFiberEquiv g).hasProd_iff).mpr hf).sigma fun c ↦ ?_
  have _ := hfin c
  let _ := Fintype.ofFinite {b : β // g b = c}
  rw [tprod_fintype]
  exact hasProd_fintype _

/-- General fiberwise Euler-product identity expressing a unit-twisted counting series $f_{u_0}(s)$
via a pair of Dirichlet $L$-functions and $\zeta_K(2s)$ on $\mathrm{Re}(s) > 1$. -/
theorem unitSignedCountingFunction_eq_LFunction_mul_of_oddFiber {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] (u₀ : (𝓞 K)ˣ) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (ψ₁ : DirichletCharacter ℂ N₁) (ψ₂ : DirichletCharacter ℂ N₂)
    (hψ₁_two : ψ₁ 2 = 0) (hψ₂_two : ψ₂ 2 = 0)
    (hodd_fiber : ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ {s : ℂ}, 1 < s.re →
      (∏' v : {v : HeightOneSpectrum (𝓞 K) // TauCeti.residueChar (v.adicCompletion K) = p},
          unitTwistedLocalFactor u₀ v.1 s) *
        (∏' v : {v : HeightOneSpectrum (𝓞 K) // TauCeti.residueChar (v.adicCompletion K) = p},
          (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(2 * s)))⁻¹) =
        (1 - ψ₁ p * (p : ℂ) ^ (-s))⁻¹ * (1 - ψ₂ p * (p : ℂ) ^ (-s))⁻¹)
    {s : ℂ} (hs : 1 < s.re) :
    unitSignedCountingFunction K u₀ s =
      (DirichletCharacter.LFunction ψ₁ s * DirichletCharacter.LFunction ψ₂ s /
          NumberField.dedekindZeta K (2 * s)) *
        (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          unitTwistedLocalFactor u₀ v s) *
        twoZetaFactor K s := by
  classical
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hζ2_ne : NumberField.dedekindZeta K (2 * s) ≠ 0 :=
    TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs2
  let twoP : Nat.Primes := ⟨2, Nat.prime_two⟩
  let g : HeightOneSpectrum (𝓞 K) → Nat.Primes :=
    fun v ↦ ⟨TauCeti.residueChar (v.adicCompletion K), TauCeti.prime_residueChar _⟩
  have hg_val : ∀ v : HeightOneSpectrum (𝓞 K),
      (g v : ℕ) = TauCeti.residueChar (v.adicCompletion K) := fun _ ↦ rfl
  have hg_two_iff : ∀ v : HeightOneSpectrum (𝓞 K),
      g v = twoP ↔ (2 : 𝓞 K) ∈ v.asIdeal := fun v ↦ by
    rw [← Nat.Primes.coe_nat_inj, hg_val]
    exact residueChar_eq_iff_mem_asIdeal Nat.prime_two v
  have hfin_g : ∀ P : Nat.Primes, Finite {v : HeightOneSpectrum (𝓞 K) // g v = P} := fun P ↦ by
    have hset : {v : HeightOneSpectrum (𝓞 K) | g v = P}.Finite :=
      (finite_primes_above_nat (K := K) P.2.ne_zero).subset fun v hv ↦ by
        change g v = P at hv
        rwa [← Nat.Primes.coe_nat_inj, hg_val, residueChar_eq_iff_mem_asIdeal P.2] at hv
    exact hset.to_subtype
  have hhp_fu := hasProd_tprod_fiberwise_of_finite
    (unitSignedCountingFunction_hasProd (K := K) u₀ hs).2 g hfin_g
  have hhp_ζ2 := hasProd_tprod_fiberwise_of_finite
    (TauCeti.dedekindZeta_eulerProduct_hasProd (K := K) hs2) g hfin_g
  have hhp_lhs := hhp_fu.mul hhp_ζ2
  let dyadVal : ℂ :=
    (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
      unitTwistedLocalFactor u₀ v s) * twoZetaFactor K s
  let dyadFactor : Nat.Primes → ℂ := fun P ↦ if P = twoP then dyadVal else 1
  have hhp_dyad : HasProd dyadFactor dyadVal :=
    hasProd_ite_eq twoP dyadVal (SummationFilter.unconditional Nat.Primes)
  have hhp_L1 := DirichletCharacter.LSeries_eulerProduct_hasProd ψ₁ hs
  have hhp_L2 := DirichletCharacter.LSeries_eulerProduct_hasProd ψ₂ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ₁ hs] at hhp_L1
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ₂ hs] at hhp_L2
  have hhp_rhs := (hhp_L1.mul hhp_L2).mul hhp_dyad
  have hcongr_primes :
      (fun P : Nat.Primes ↦
        (∏' v : {v // g v = P}, unitTwistedLocalFactor u₀ v.1 s) *
          ∏' v : {v // g v = P}, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(2 * s)))⁻¹) =
      fun P : Nat.Primes ↦
        (1 - ψ₁ P * (P : ℂ) ^ (-s))⁻¹ * (1 - ψ₂ P * (P : ℂ) ^ (-s))⁻¹ * dyadFactor P := by
    funext P
    by_cases hP2 : P = twoP
    · subst hP2
      have hpsi1 : ψ₁ ((twoP : ℕ) : ZMod N₁) = 0 := by simpa [twoP] using hψ₁_two
      have hpsi2 : ψ₂ ((twoP : ℕ) : ZMod N₂) = 0 := by simpa [twoP] using hψ₂_two
      dsimp only [dyadFactor, dyadVal]
      rw [ite_eq_left rfl, hpsi1, hpsi2, zero_mul, sub_zero, inv_one, one_mul, one_mul]
      let eqv2 : {v : HeightOneSpectrum (𝓞 K) // g v = twoP} ≃
          {v : HeightOneSpectrum (𝓞 K) // (2 : 𝓞 K) ∈ v.asIdeal} :=
        Equiv.subtypeEquivRight hg_two_iff
      have _ : Finite {v : HeightOneSpectrum (𝓞 K) // (2 : 𝓞 K) ∈ v.asIdeal} :=
        (finite_primes_above_two K).to_subtype
      let _ := Fintype.ofFinite {v : HeightOneSpectrum (𝓞 K) // (2 : 𝓞 K) ∈ v.asIdeal}
      congr 1
      · refine (eqv2.tprod_eq (fun v : {v : HeightOneSpectrum (𝓞 K) // (2 : 𝓞 K) ∈ v.asIdeal} ↦
          unitTwistedLocalFactor u₀ v.1 s)).trans ?_
        rw [tprod_fintype, ← finprod_eq_prod_of_fintype]
        exact finprod_subtype_eq_finprod_cond (f := fun v ↦ unitTwistedLocalFactor u₀ v s)
          (fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal)
      · refine (eqv2.tprod_eq (fun v : {v : HeightOneSpectrum (𝓞 K) // (2 : 𝓞 K) ∈ v.asIdeal} ↦
          (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(2 * s)))⁻¹)).trans ?_
        rw [tprod_fintype, ← finprod_eq_prod_of_fintype, twoZetaFactor_def]
        refine (finprod_subtype_eq_finprod_cond
          (f := fun v : HeightOneSpectrum (𝓞 K) ↦
            (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * s)))⁻¹)
          (fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal)).trans ?_
        exact finprod_congr fun v ↦ finprod_congr fun _ ↦ by
          rw [show -(2 * s) = -2 * s by ring]
    · have hp2 : (P : ℕ) ≠ 2 := fun h2 ↦ hP2 ((Nat.Primes.coe_nat_inj P twoP).mp h2)
      have hdy1 : dyadFactor P = 1 := ite_eq_right hP2
      have hrhs_dyad :
          (1 - ψ₁ P * (P : ℂ) ^ (-s))⁻¹ * (1 - ψ₂ P * (P : ℂ) ^ (-s))⁻¹ * dyadFactor P =
            (1 - ψ₁ (P : ℕ) * ((P : ℕ) : ℂ) ^ (-s))⁻¹ *
              (1 - ψ₂ (P : ℕ) * ((P : ℕ) : ℂ) ^ (-s))⁻¹ :=
        (congrArg _ hdy1).trans (mul_one _)
      let eqvp : {v : HeightOneSpectrum (𝓞 K) // g v = P} ≃
          {v : HeightOneSpectrum (𝓞 K) // TauCeti.residueChar (v.adicCompletion K) = (P : ℕ)} :=
        Equiv.subtypeEquivRight fun v ↦ by rw [← Nat.Primes.coe_nat_inj, hg_val]
      exact (congrArg₂ (· * ·)
        (eqvp.tprod_eq (fun v : {v : HeightOneSpectrum (𝓞 K) //
            TauCeti.residueChar (v.adicCompletion K) = (P : ℕ)} ↦
          unitTwistedLocalFactor u₀ v.1 s))
        (eqvp.tprod_eq (fun v : {v : HeightOneSpectrum (𝓞 K) //
            TauCeti.residueChar (v.adicCompletion K) = (P : ℕ)} ↦
          (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(2 * s)))⁻¹))).trans
        ((hodd_fiber (P : ℕ) P.2 hp2 hs).trans hrhs_dyad.symm)
  rw [hcongr_primes] at hhp_lhs
  have hmul_eq := hhp_lhs.unique hhp_rhs
  dsimp only [dyadVal] at hmul_eq
  field_simp [hζ2_ne]
  linear_combination hmul_eq

theorem isFundamentalDiscr_neg_four : Int.IsFundamentalDiscr (-4) :=
  IsPrimeDiscriminant.isFundamentalDiscr
    (isPrimeDiscriminant_iff.mpr (Or.inl isEvenPrimeDiscriminant_neg_four))

theorem isFundamentalDiscr_eight : Int.IsFundamentalDiscr 8 :=
  IsPrimeDiscriminant.isFundamentalDiscr
    (isPrimeDiscriminant_iff.mpr (Or.inl isEvenPrimeDiscriminant_eight))

theorem isFundamentalDiscr_neg_eight : Int.IsFundamentalDiscr (-8) :=
  IsPrimeDiscriminant.isFundamentalDiscr
    (isPrimeDiscriminant_iff.mpr (Or.inl isEvenPrimeDiscriminant_neg_eight))

theorem dirichletCharModFour_eq_fundamentalDiscriminantCharCast :
    dirichletCharModFour =
      fundamentalDiscriminantCharCast ℂ (-4) isFundamentalDiscr_neg_four := by
  refine MulChar.ext fun u ↦ ?_
  have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h4 (u : ZMod 4) with h | h | h | h
  · exact absurd (h ▸ u.isUnit) (by decide)
  · rw [h, dirichletCharModFour_one, map_one]
  · exact absurd (h ▸ u.isUnit) (by decide)
  · rw [h, dirichletCharModFour_three,
      show (3 : ZMod 4) = (-1 : ZMod 4) by decide,
      fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
      show Int.sign (-4) = -1 by decide]
    norm_num

instance instNeZeroLcmFourDiscr (K : Type*) [Field K] [NumberField K] :
    NeZero (Nat.lcm 4 (NumberField.discr K).natAbs) :=
  ⟨Nat.lcm_ne_zero (by decide) (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))⟩

/-- The product Dirichlet character $\chi_4 \chi_K$ modulo $\mathrm{lcm}(4, \mathfrak{d}_K)$
(`thesis.tex`, line 598). -/
def dirichletCharFourMulQuad (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    DirichletCharacter ℂ (Nat.lcm 4 (NumberField.discr K).natAbs) :=
  DirichletCharacter.changeLevel (Nat.dvd_lcm_left 4 (NumberField.discr K).natAbs)
      dirichletCharModFour *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right 4 (NumberField.discr K).natAbs)
      (quadraticDirichletChar K hK)

theorem dirichletCharFourMulQuad_apply_prime (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    dirichletCharFourMulQuad K hK p =
      dirichletCharModFour p * quadraticDirichletChar K hK p := by
  let D : ℕ := (NumberField.discr K).natAbs
  let M : ℕ := Nat.lcm 4 D
  have h4M : 4 ∣ M := Nat.dvd_lcm_left 4 D
  have hDM : D ∣ M := Nat.dvd_lcm_right 4 D
  by_cases hp2 : p = 2
  · subst hp2
    have h2M : 2 ∣ M := dvd_trans (by decide : 2 ∣ 4) h4M
    have hnu : ¬ IsUnit ((2 : ℕ) : ZMod M) := by
      rwa [ZMod.isUnit_prime_iff_not_dvd Nat.prime_two, not_not]
    rw [MulChar.map_nonunit _ hnu,
      show ((2 : ℕ) : ZMod 4) = (2 : ZMod 4) from rfl, dirichletCharModFour_two, zero_mul]
  · by_cases hpD : p ∣ D
    · have hpM : p ∣ M := dvd_trans hpD hDM
      have hnuM : ¬ IsUnit ((p : ℕ) : ZMod M) := by
        rwa [ZMod.isUnit_prime_iff_not_dvd hp, not_not]
      have hnuD : ¬ IsUnit ((p : ℕ) : ZMod D) := by
        rwa [ZMod.isUnit_prime_iff_not_dvd hp, not_not]
      rw [MulChar.map_nonunit _ hnuM, MulChar.map_nonunit _ hnuD, mul_zero]
    · have hp4 : ¬ p ∣ 4 := fun h4 ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)) |>.resolve_left hp.ne_one)
      have hpM : ¬ p ∣ M := fun hM ↦ by
        have hmul : p ∣ Nat.gcd 4 D * Nat.lcm 4 D := dvd_mul_of_dvd_right hM _
        rw [Nat.gcd_mul_lcm] at hmul
        exact (hp.dvd_mul.mp hmul).elim hp4 hpD
      have huM : IsUnit ((p : ℕ) : ZMod M) := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hpM
      rw [dirichletCharFourMulQuad, MulChar.mul_apply,
        ← huM.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd _ h4M huM.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd _ hDM huM.unit]
      simp only [IsUnit.unit_spec, ZMod.cast_natCast h4M, ZMod.cast_natCast hDM]

theorem dirichletCharModFour_ne_one : dirichletCharModFour ≠ 1 := by
  rw [dirichletCharModFour_eq_fundamentalDiscriminantCharCast]
  exact (fundamentalDiscriminantCharCast_eq_one_iff isFundamentalDiscr_neg_four).not.mpr
    (by decide)

/-- Nontriviality of $\chi_4 \chi_K$ whenever $\mathrm{disc}(K) \neq -4$ (`thesis.tex`,
line 610). -/
theorem dirichletCharFourMulQuad_ne_one (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h4 : NumberField.discr K ≠ -4) :
    dirichletCharFourMulQuad K hK ≠ 1 := by
  intro h1
  let D : ℤ := NumberField.discr K
  have hfund : Int.IsFundamentalDiscr D := isFundamentalDiscr_discr hK
  have _ : NeZero D.natAbs := hfund.neZero_natAbs
  let M : ℕ := Nat.lcm 4 D.natAbs
  have h4M : 4 ∣ M := Nat.dvd_lcm_left 4 D.natAbs
  have hDM : D.natAbs ∣ M := Nat.dvd_lcm_right 4 D.natAbs
  let ψ₁ : DirichletCharacter ℂ M :=
    DirichletCharacter.changeLevel h4M
      (fundamentalDiscriminantCharCast ℂ (-4) isFundamentalDiscr_neg_four)
  let ψ₂ : DirichletCharacter ℂ M :=
    DirichletCharacter.changeLevel hDM (fundamentalDiscriminantCharCast ℂ D hfund)
  have hquad_eq : quadraticDirichletChar K hK =
      fundamentalDiscriminantCharCast ℂ D hfund := by
    refine MulChar.ext' fun x ↦ ?_
    rw [quadraticDirichletChar_def, MulChar.ringHomComp_apply,
      fundamentalDiscriminantCharCast_apply, Int.coe_castRingHom]
  have hprod : ψ₁ * ψ₂ = 1 := by
    simpa only [ψ₁, ψ₂, dirichletCharFourMulQuad, hquad_eq,
      ← dirichletCharModFour_eq_fundamentalDiscriminantCharCast] using h1
  have hψ_eq : ψ₂ = ψ₁ := by
    refine MulChar.ext fun u ↦ ?_
    have hmul : ψ₁ u * ψ₂ u = 1 := by
      rw [← MulChar.mul_apply, hprod, MulChar.one_apply_coe]
    have hsq : ψ₁ u * ψ₁ u = 1 := by
      dsimp only [ψ₁]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ h4M u]
      have hquad := fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) isFundamentalDiscr_neg_four
        (u : ZMod M).cast
      have hu4 : IsUnit ((u : ZMod M).cast : ZMod 4) := by
        rw [← ZMod.castHom_apply (h := h4M) (R := ZMod 4)]
        exact u.isUnit.map (ZMod.castHom h4M (ZMod 4))
      rcases hquad with h0 | h1' | hm1
      · exfalso
        rw [← dirichletCharModFour_eq_fundamentalDiscriminantCharCast] at h0
        have h4cases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
        rcases h4cases ((u : ZMod M).cast : ZMod 4) with hx | hx | hx | hx
        · exact absurd (hx ▸ hu4) (by decide)
        · rw [hx, dirichletCharModFour_one] at h0; exact one_ne_zero h0
        · exact absurd (hx ▸ hu4) (by decide)
        · rw [hx, dirichletCharModFour_three] at h0; norm_num at h0
      · rw [h1', mul_one]
      · rw [hm1]; ring
    linear_combination hmul * ψ₁ u - hsq * ψ₂ u
  have hcond_eq := congrArg DirichletCharacter.conductor hψ_eq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    conductor_fundamentalDiscriminantCharCast,
    conductor_fundamentalDiscriminantCharCast] at hcond_eq
  have hDabs : D.natAbs = 4 := hcond_eq
  rcases Int.natAbs_eq_iff.mp hDabs with hD4 | hDm4
  · have h4_fund : Int.IsFundamentalDiscr (4 * 1) := by simpa [D, hD4] using hfund
    have hmod := (Int.isFundamentalDiscr_four_mul (m := 1)).mp h4_fund
    rcases hmod.2 with h | h <;> omega
  · exact h4 hDm4

theorem oddPrime_ModFour_sign {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    dirichletCharModFour p = if p % 4 = 1 then 1 else -1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  by_cases hp1 : p % 4 = 1
  · rw [ite_eq_left hp1]
    have hcast : ((p : ℕ) : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod p 4, hp1]; rfl
    rw [hcast, dirichletCharModFour_one]
  · rw [ite_eq_right hp1]
    have hp3 : p % 4 = 3 := by omega
    have hcast : ((p : ℕ) : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod p 4, hp3]; rfl
    rw [hcast, dirichletCharModFour_three]

theorem cpow_sub_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  have h1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hz
  exact lt_irrefl 1 hz

theorem norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-(k : ℂ) * s)‖ < 1 := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  have hre : (-(k : ℂ) * s).re < 0 := by
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
    have hre_eq : (-(k : ℂ) * s).re = -(k : ℝ) * s.re := by simp
    rw [hre_eq]
    nlinarith
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 hre

theorem nat_sq_cpow {p : ℕ} (hp : 0 < p) (z : ℂ) :
    (((p ^ 2 : ℕ) : ℂ)) ^ z = (p : ℂ) ^ (2 * z) := by
  have hp_nn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [sq, Nat.cast_mul, ← Complex.ofReal_natCast p,
    Complex.mul_cpow_ofReal_nonneg hp_nn hp_nn, Complex.ofReal_natCast,
    ← Complex.cpow_add _ _ hp_ne, two_mul]

/-- **Theorem `\label{zeta}` (Euler-product / $L$-function identity, `thesis.tex`,
lines 600–606)**: for any imaginary quadratic field $K$ and $\mathrm{Re}(s) > 1$,
$$f_-(s) = \frac{L(\chi_4, s) L(\chi_4 \chi_K, s)}{\zeta_K(2s)} \times
\prod_{\mathfrak{p} \mid 2} g_-(s)_{\mathfrak{p}} \times B(s).$$ -/
theorem signedCountingFunction_eq_LFunction_mul (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {s : ℂ} (hs : 1 < s.re) :
    signedCountingFunction K s =
      (DirichletCharacter.LFunction dirichletCharModFour s *
          DirichletCharacter.LFunction (dirichletCharFourMulQuad K hK) s /
          NumberField.dedekindZeta K (2 * s)) *
        (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal), oddLocalFactor v s) *
        twoZetaFactor K s := by
  classical
  have h2_zero1 : dirichletCharModFour (2 : ℕ) = 0 := dirichletCharModFour_two
  have h2_zero2 : dirichletCharFourMulQuad K hK (2 : ℕ) = 0 := by
    rw [dirichletCharFourMulQuad_apply_prime K hK Nat.prime_two, h2_zero1, zero_mul]
  have h := unitSignedCountingFunction_eq_LFunction_mul_of_oddFiber (K := K) (-1 : (𝓞 K)ˣ)
    dirichletCharModFour (dirichletCharFourMulQuad K hK) h2_zero1 h2_zero2
    (fun p hp hp2 {s} hs ↦ ?_) hs
  · simpa only [unitSignedCountingFunction_neg_one, unitTwistedLocalFactor_neg_one] using h
  · have _ : Fact p.Prime := ⟨hp⟩
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    rw [dirichletCharFourMulQuad_apply_prime K hK hp, oddPrime_ModFour_sign hp hp2]
    let Fib := {v : HeightOneSpectrum (𝓞 K) // TauCeti.residueChar (v.adicCompletion K) = p}
    have hfib_iff : ∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.residueChar (v.adicCompletion K) = p ↔ (p : 𝓞 K) ∈ v.asIdeal :=
      residueChar_eq_iff_mem_asIdeal hp
    have hsq_p : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have hfourth_p : (p : ℂ) ^ (-(4 * s)) = ((p : ℂ) ^ (-s)) ^ 4 := by
      rw [show -(4 * s) = (4 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have hps_ne1 : 1 - (p : ℂ) ^ (-s) ≠ 0 :=
      cpow_sub_ne_zero_of_norm_lt (by simpa using norm_prime_cpow_neg_lt_one hp le_rfl hs0)
    have hps_add_ne0 : 1 + (p : ℂ) ^ (-s) ≠ 0 := by
      rw [show 1 + (p : ℂ) ^ (-s) = 1 - (-(p : ℂ) ^ (-s)) by ring]
      exact cpow_sub_ne_zero_of_norm_lt (by
        rw [norm_neg]; simpa using norm_prime_cpow_neg_lt_one hp le_rfl hs0)
    have hp2s_ne1 : 1 - ((p : ℂ) ^ (-s)) ^ 2 ≠ 0 := by
      rw [← hsq_p]
      exact cpow_sub_ne_zero_of_norm_lt (by
        rw [show -(2 * s) = -(2 : ℂ) * s by ring]
        exact norm_prime_cpow_neg_lt_one hp (by decide : 1 ≤ 2) hs0)
    have hp4s_ne1 : 1 - ((p : ℂ) ^ (-s)) ^ 4 ≠ 0 := by
      rw [← hfourth_p]
      exact cpow_sub_ne_zero_of_norm_lt (by
        rw [show -(4 * s) = -(4 : ℂ) * s by ring]
        exact norm_prime_cpow_neg_lt_one hp (by decide : 1 ≤ 4) hs0)
    rcases fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr hK) p with
      hχ0 | hχ1 | hχm1
    · have hram : p ∈ ramifiedPrimes K :=
        (fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mp hχ0
      have hquad0 : quadraticDirichletChar K hK p = 0 := by
        rw [quadraticDirichletChar_def, MulChar.ringHomComp_apply, hχ0, map_zero]
      rw [hquad0, mul_zero, zero_mul, sub_zero, inv_one, mul_one]
      have hncard1 := NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK hram
      obtain ⟨v₀, hv₀_mem, hv₀_uniq⟩ := existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one
        hp hncard1
      let huniq_fib : Unique Fib :=
        { default := ⟨v₀, (hfib_iff v₀).mpr hv₀_mem⟩
          uniq := fun ⟨v, hv⟩ ↦ Subtype.ext (hv₀_uniq v ((hfib_iff v).mp hv)) }
      let _ : Fintype Fib := Fintype.ofSubsingleton default
      have _ : v₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_natCast_of_mem hp hv₀_mem
      have hNv₀ : Ideal.absNorm v₀.asIdeal = p :=
        NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hram v₀.asIdeal
      have hf1 : v₀.asIdeal.inertiaDeg ℤ = 1 := by
        have hN_pow := absNorm_eq_pow_inertiaDeg_of_liesOver hp v₀
        rw [hNv₀] at hN_pow
        exact (Nat.pow_right_injective hp.two_le (by simpa using hN_pow)).symm
      rw [tprod_fintype, tprod_fintype, Finset.univ_unique, Finset.prod_singleton,
        Finset.prod_singleton, show (default : Fib).1 = v₀ from rfl]
      rw [unitTwistedLocalFactor_neg_one, oddLocalFactor_of_liesOver_odd hK hp hp2 s, hNv₀, hf1]
      by_cases hp4 : p % 4 = 1
      · simp only [hp4, or_true, ↓reduceIte, one_mul]
        rw [hsq_p]; field_simp [hps_ne1, hp2s_ne1]; ring
      · simp only [hp4, (by decide : ¬ (1 = 2)), or_self, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
        rw [hsq_p]; field_simp [hps_add_ne0, hp2s_ne1]; ring
    · have hsplit := (fundamentalDiscriminantChar_discr_eq_one_iff hK p).mp hχ1
      have hquad1 : quadraticDirichletChar K hK p = 1 := by
        rw [quadraticDirichletChar_def, MulChar.ringHomComp_apply, hχ1, map_one]
      rw [hquad1, mul_one]
      obtain ⟨v₁, v₂, hne12, hv₁_mem, hv₂_mem, hall_mem⟩ :=
        exists_two_heightOneSpectrum_of_ncard_primesOver_eq_two hp hsplit
      let f1 : Fib := ⟨v₁, (hfib_iff v₁).mpr hv₁_mem⟩
      let f2 : Fib := ⟨v₂, (hfib_iff v₂).mpr hv₂_mem⟩
      have hf12 : f1 ≠ f2 := fun h ↦ hne12 (congrArg (fun z ↦ z.1) h)
      have hfin_fib : Finite Fib := by
        refine Finite.of_injective
          (fun x : Fib ↦ if x = f1 then (0 : Fin 2) else 1) fun x y hxy ↦ ?_
        rcases hall_mem x.1 ((hfib_iff x.1).mp x.2) with hx | hx <;>
          rcases hall_mem y.1 ((hfib_iff y.1).mp y.2) with hy | hy
        · exact Subtype.ext (hx.trans hy.symm)
        · exfalso
          have hx1 : x = f1 := Subtype.ext hx
          have hy2 : y ≠ f1 := fun h ↦
            hf12.symm (Subtype.ext (hy.symm.trans (congrArg (fun z ↦ z.1) h)))
          simp [hx1, hy2] at hxy
        · exfalso
          have hy1 : y = f1 := Subtype.ext hy
          have hx2 : x ≠ f1 := fun h ↦
            hf12.symm (Subtype.ext (hx.symm.trans (congrArg (fun z ↦ z.1) h)))
          simp [hy1, hx2] at hxy
        · exact Subtype.ext (hx.trans hy.symm)
      let _ := Fintype.ofFinite Fib
      have huniv_fib : (Finset.univ : Finset Fib) = {f1, f2} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact (hall_mem x.1 ((hfib_iff x.1).mp x.2)).imp (fun h ↦ Subtype.ext h)
          (fun h ↦ Subtype.ext h)
      have _ : v₁.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_natCast_of_mem hp hv₁_mem
      have _ : v₂.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_natCast_of_mem hp hv₂_mem
      have hi1 := (split_ramificationIdx_inertiaDeg_eq_one hK hp hsplit (v := v₁)).2
      have hi2 := (split_ramificationIdx_inertiaDeg_eq_one hK hp hsplit (v := v₂)).2
      have hN1 : Ideal.absNorm v₁.asIdeal = p := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₁, hi1, pow_one]
      have hN2 : Ideal.absNorm v₂.asIdeal = p := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₂, hi2, pow_one]
      rw [tprod_fintype, tprod_fintype, huniv_fib, Finset.prod_pair hf12, Finset.prod_pair hf12]
      dsimp only [f1, f2]
      rw [unitTwistedLocalFactor_neg_one, unitTwistedLocalFactor_neg_one,
        oddLocalFactor_of_liesOver_odd hK hp hp2 s, oddLocalFactor_of_liesOver_odd hK hp hp2 s,
        hi1, hi2, hN1, hN2]
      by_cases hp4 : p % 4 = 1
      · simp only [hp4, or_true, ↓reduceIte, one_mul]
        rw [hsq_p]; field_simp [hps_ne1, hp2s_ne1]; ring
      · simp only [hp4, (by decide : ¬ (1 = 2)), or_self, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
        rw [hsq_p]; field_simp [hps_add_ne0, hp2s_ne1]; ring
    · obtain ⟨hunram, hncard1⟩ := (fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).mp hχm1
      have hquadm1 : quadraticDirichletChar K hK p = -1 := by
        rw [quadraticDirichletChar_def, MulChar.ringHomComp_apply, hχm1, map_neg, map_one]
      rw [hquadm1]
      obtain ⟨v₀, hv₀_mem, hv₀_uniq⟩ := existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one
        hp hncard1
      let huniq_fib : Unique Fib :=
        { default := ⟨v₀, (hfib_iff v₀).mpr hv₀_mem⟩
          uniq := fun ⟨v, hv⟩ ↦ Subtype.ext (hv₀_uniq v ((hfib_iff v).mp hv)) }
      let _ : Fintype Fib := Fintype.ofSubsingleton default
      have _ : v₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_natCast_of_mem hp hv₀_mem
      have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
        rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hunram
        exact hunram hp
      have _ := PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp hp).irreducible
      have _ : Algebra.IsUnramifiedAt ℤ v₀.asIdeal := hunramIn v₀.asIdeal v₀.isPrime inferInstance
      have he1 : v₀.asIdeal.ramificationIdx ℤ = 1 :=
        Ideal.ramificationIdx_eq_one (R := ℤ) v₀.asIdeal
      have hf2 : v₀.asIdeal.inertiaDeg ℤ = 2 := by
        have hm := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK hp hncard1 (v := v₀)
        rwa [he1, one_mul] at hm
      have hNv₀ : Ideal.absNorm v₀.asIdeal = p ^ 2 := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₀, hf2]
      have hN_cpow : (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-s) = (p : ℂ) ^ (-(2 * s)) := by
        rw [hNv₀, nat_sq_cpow hp.pos (-s), show 2 * (-s) = -(2 * s) by ring]
      have hN_2cpow : (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-(2 * s)) = (p : ℂ) ^ (-(4 * s)) := by
        rw [hNv₀, nat_sq_cpow hp.pos (-(2 * s)), show 2 * (-(2 * s)) = -(4 * s) by ring]
      rw [tprod_fintype, tprod_fintype, Finset.univ_unique, Finset.prod_singleton,
        Finset.prod_singleton, show (default : Fib).1 = v₀ from rfl]
      rw [unitTwistedLocalFactor_neg_one, oddLocalFactor_of_liesOver_odd hK hp hp2 s, hf2,
        ite_eq_left (Or.inl rfl), hN_cpow, hN_2cpow]
      by_cases hp4 : p % 4 = 1
      · simp only [hp4, ↓reduceIte, one_mul, neg_one_mul, sub_neg_eq_add]
        rw [hsq_p, hfourth_p]; field_simp [hps_ne1, hps_add_ne0, hp4s_ne1]; ring
      · simp only [hp4, ↓reduceIte, neg_mul, one_mul, neg_neg, sub_neg_eq_add]
        rw [hsq_p, hfourth_p]; field_simp [hps_ne1, hps_add_ne0, hp4s_ne1]; ring

theorem analyticOnNhd_unitTwistedDyadic {K : Type*} [Field K] [NumberField K]
    (u₀ : (𝓞 K)ˣ) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        unitTwistedLocalFactor u₀ v s)
      Set.univ := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  have hfn : (fun s : ℂ ↦ ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        unitTwistedLocalFactor u₀ v s) =
      fun s : ℂ ↦ ∏ v ∈ S₂, unitTwistedLocalFactor u₀ v s := by
    ext s
    exact finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
  rw [hfn]
  refine (Differentiable.differentiableOn fun s ↦ ?_).analyticOnNhd isOpen_univ
  refine DifferentiableAt.fun_finsetProd fun v _ ↦ ?_
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  have hv_eq : unitTwistedLocalFactor u₀ v = fun z : ℂ ↦
      ∑ χ : X, localUnitEvalSign u₀ v χ *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * z) := by
    ext z; rw [unitTwistedLocalFactor_def, finsum_eq_sum_of_fintype]
  rw [hv_eq]
  refine DifferentiableAt.fun_sum fun χ _ ↦ (differentiableAt_const _).mul ?_
  exact ((differentiableAt_const _).mul differentiableAt_id).const_cpow
    (Or.inl v.natCast_absNorm_ne_zero)

theorem analyticOnNhd_twoZetaFactor (K : Type*) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (twoZetaFactor K) {s : ℂ | 0 < s.re} := by
  classical
  let S₂ : Finset (HeightOneSpectrum (𝓞 K)) := (finite_primes_above_two K).toFinset
  have hfn : twoZetaFactor K = fun s : ℂ ↦
      ∏ v ∈ S₂, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s))⁻¹ := by
    ext s
    rw [twoZetaFactor_def]
    exact finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm
  rw [hfn]
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  refine (DifferentiableAt.fun_finsetProd fun v _ ↦ ?_).differentiableWithinAt
  have hdiff : DifferentiableAt ℂ
      (fun z : ℂ ↦ 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * z)) s :=
    (differentiableAt_const 1).sub
      (((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
        (Or.inl v.natCast_absNorm_ne_zero))
  have hne : 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) ≠ 0 := by
    intro h0
    have h1 : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * s)) = 1 := by
      rw [show -(2 * s) = -2 * s by ring]; exact (sub_eq_zero.mp h0).symm
    have hgt := v.one_lt_norm_absNorm_cpow (s := 2 * s)
      (by simp; linarith [show 0 < s.re from hs])
    have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * s))‖ < 1 := by
      rw [Complex.cpow_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact hdiff.inv hne

/-- Analytic continuation of $f_-(s)$ to $\mathrm{Re}(s) > 1/2$ (`thesis.tex`, lines 605–611). -/
def signedCountingCont (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunction dirichletCharModFour s *
      DirichletCharacter.LFunction (dirichletCharFourMulQuad K hK) s *
      (TauCeti.LFunctions.dedekindZetaC K (2 * s))⁻¹) *
    (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal), oddLocalFactor v s) *
    twoZetaFactor K s

theorem signedCountingCont_eq_signedCountingFunction (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {s : ℂ} (hs : 1 < s.re) :
    signedCountingCont K hK s = signedCountingFunction K s := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hs2_pos : 0 < (2 * s).re := zero_lt_one.trans hs2
  have hs2_ne1 : 2 * s ≠ 1 := fun h ↦ by rw [h] at hs2; simp at hs2
  rw [signedCountingFunction_eq_LFunction_mul K hK hs, signedCountingCont,
    NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs2_pos hs2_ne1,
    NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K) hs2, div_eq_mul_inv]

/-- **Theorem `\label{zeta}` (holomorphic continuation, `thesis.tex`, lines 607–611)**: whenever
$\mathrm{disc}(K) \neq -4$, `signedCountingCont K hK` is complex-analytic on a neighborhood of
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1/2\}$ (and in particular on $\{s \mid 1 \le
\mathrm{Re}(s)\}$). -/
theorem analyticOnNhd_signedCountingCont (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h4 : NumberField.discr K ≠ -4) :
    AnalyticOnNhd ℂ (signedCountingCont K hK) {s : ℂ | 1 / 2 < s.re} := by
  have hL1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction dirichletCharModFour) Set.univ :=
    (DirichletCharacter.differentiable_LFunction dirichletCharModFour_ne_one)
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hL2 : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction (dirichletCharFourMulQuad K hK)) Set.univ :=
    (DirichletCharacter.differentiable_LFunction (dirichletCharFourMulQuad_ne_one K hK h4))
      |>.differentiableOn.analyticOnNhd isOpen_univ
  have hdy : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        oddLocalFactor v s)
      Set.univ := by
    simpa only [unitTwistedLocalFactor_neg_one] using
      analyticOnNhd_unitTwistedDyadic (K := K) (-1 : (𝓞 K)ˣ)
  intro s hs
  have hs0 : 0 < s.re := by linarith [show 1 / 2 < s.re from hs]
  exact (((((hL1 s (Set.mem_univ s)).mul (hL2 s (Set.mem_univ s))).mul
    (analyticOnNhd_inv_dedekindZetaC_two_mul K s hs)).mul (hdy s (Set.mem_univ s))).mul
    (analyticOnNhd_twoZetaFactor K s hs0))

end TheoremZeta

end Papers.arxiv_2109_09848

end
