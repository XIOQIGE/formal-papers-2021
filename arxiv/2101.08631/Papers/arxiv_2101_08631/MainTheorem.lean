module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_2101_08631.GaloisExtension
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Papers.arxiv_2101_08631.GlobalConstruction
import Papers.arxiv_2101_08631.HeightEstimates
import Papers.arxiv_2101_08631.Preliminaries
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField

/-!
# Effective Construction of Totally p-adic Numbers of Small Height

This module formalizes under standard Lean axioms the main theorem (`\label{mainthm}`) of
`arXiv:2101.08631` on algebraic numbers of small height with prescribed local splitting behavior
over finite Galois extensions of completions of a number field `K`.

## Main declarations

* `Papers.«arxiv-2101.08631».mainConstant`: the invariant
  `C = max { [K : ℚ], |Δ_K|, max_i (e_i * f_i), max_i q_i ^ f_i }`.
* `Papers.«arxiv-2101.08631».maxGaloisContainedCompletion`: the maximal Galois extension `L` of `K`
  contained in all local extensions `E_i / K_{v_i}`.
* `Papers.«arxiv-2101.08631».thm_main_effective`: effective existence of an algebraic integer
  `α ∈ 𝓞 L` satisfying the height bound `\label{eqn:thm1}` and degree bounds `\label{eqn:thm2}`
  for every `0 < ε < 1` and `ρ ≥ 3 * C ^ n`.
* `Papers.«arxiv-2101.08631».thm_main`: full main theorem combining the asymptotic `liminf` upper
  bound, infinitude of algebraic integers satisfying `\label{eqn:thm1}`, and effective degree
  bounds `\label{eqn:thm2}`.

## Source correspondence

* Theorem 1.3 (`\label{mainthm}`, `\label{eqn:thm1}`, `\label{eqn:thm2}`) and Section 3.4
  (`\label{b-root}`) of `arXiv:2101.08631`.

## Formalization Notes

See `README.md ## Formalization Notes`.
-/

public section

open scoped NumberField ValuativeRel
open Polynomial

namespace Papers.arxiv_2101_08631

/-! ### Main Constant and Maximal Galois Subextension -/

section MainDefinitions

/-- The invariant `C = max { [K : ℚ], |Δ_K|, max_i (e_i * f_i), max_i q_i ^ f_i }` governing
the effective height and degree bounds for a number field `K` and finite Galois extensions
`E_i / K_{v_i}`. -/
@[expose]
noncomputable def mainConstant (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)] : ℕ :=
  max (max (Module.finrank ℚ K) (NumberField.discr K).natAbs)
    (Finset.univ.sup fun i : Fin n ↦
      max (TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) *
          TauCeti.inertiaDegree ((v i).adicCompletion K) (E i))
        (Ideal.absNorm (v i).asIdeal ^
          TauCeti.inertiaDegree ((v i).adicCompletion K) (E i)))

/-- Unfolding identity for `mainConstant`. -/
theorem mainConstant_def (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)] :
    mainConstant K v E =
      max (max (Module.finrank ℚ K) (NumberField.discr K).natAbs)
        (Finset.univ.sup fun i : Fin n ↦
          max (TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) *
              TauCeti.inertiaDegree ((v i).adicCompletion K) (E i))
            (Ideal.absNorm (v i).asIdeal ^
              TauCeti.inertiaDegree ((v i).adicCompletion K) (E i))) :=
  rfl

/-- The maximal Galois extension of a number field `K` contained in all local extensions
`E_i / K_{v_i}`, realized as an intermediate field of `AlgebraicClosure K / K`. -/
noncomputable abbrev maxGaloisContainedCompletion {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)] :
    IntermediateField K (AlgebraicClosure K) :=
  maxGaloisContainedHom K (fun i ↦
    (algebraMap ((v i).adicCompletion K) (E i)).comp
      (algebraMap K ((v i).adicCompletion K)))

/-- Membership in `maxGaloisContainedCompletion v E` is equivalent to the minimal polynomial
over `K` splitting in `E_i` for every `i`. -/
theorem mem_maxGaloisContainedCompletion_iff {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)] (x : AlgebraicClosure K) :
    x ∈ maxGaloisContainedCompletion v E ↔
      ∀ i, ((minpoly K x).map
        ((algebraMap ((v i).adicCompletion K) (E i)).comp
          (algebraMap K ((v i).adicCompletion K)))).Splits :=
  Iff.rfl

/-- The maximal Galois extension `maxGaloisContainedCompletion v E` is Galois over `K`. -/
theorem isGalois_maxGaloisContainedCompletion {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)] :
    IsGalois K (maxGaloisContainedCompletion v E) :=
  isGalois_maxGaloisContainedHom _

/-- The maximal Galois extension `maxGaloisContainedCompletion v E` is infinite. -/
theorem infinite_maxGaloisContainedCompletion {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)] :
    Infinite (maxGaloisContainedCompletion v E) :=
  infinite_maxGaloisContainedHom _

private theorem absNorm_place_ge_two {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  rw [← v.natCard_residueField_adicCompletion_eq_absNorm (K := K)]
  exact Finite.one_lt_card

private theorem two_le_mainConstant {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)] :
    2 ≤ mainConstant K v E := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hq : 2 ≤ Ideal.absNorm (v i₀).asIdeal := absNorm_place_ge_two (v i₀)
  have hf : 1 ≤ TauCeti.inertiaDegree ((v i₀).adicCompletion K) (E i₀) :=
    TauCeti.inertiaDegree_pos
  have hpow : 2 ≤ Ideal.absNorm (v i₀).asIdeal ^
      TauCeti.inertiaDegree ((v i₀).adicCompletion K) (E i₀) :=
    (by norm_num : 2 ≤ 2 ^ 1).trans
      ((Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega) hf))
  let g : Fin n → ℕ := fun i ↦
    max (TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) *
        TauCeti.inertiaDegree ((v i).adicCompletion K) (E i))
      (Ideal.absNorm (v i).asIdeal ^
        TauCeti.inertiaDegree ((v i).adicCompletion K) (E i))
  have hsup : Ideal.absNorm (v i₀).asIdeal ^
      TauCeti.inertiaDegree ((v i₀).adicCompletion K) (E i₀) ≤ Finset.univ.sup g :=
    (le_max_right _ _).trans (Finset.le_sup (f := g) (Finset.mem_univ i₀))
  exact hpow.trans (hsup.trans (le_max_right _ _))

end MainDefinitions

/-! ### Main Effective and Asymptotic Theorems -/

section MainTheoremProofs

private theorem finset_one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem finset_prod_rpow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Effective construction of totally `p`-adic algebraic integers of small height**:
given a number field `K`, `n ≥ 1` distinct finite places `v_0, ..., v_{n-1}` of `𝓞 K`, finite
Galois extensions `E_i / K_{v_i}`, `0 < ε < 1`, and `ρ ≥ 3 * C ^ n` (`C = mainConstant K v E`),
there exists an algebraic integer `α ∈ 𝓞 L` in the maximal Galois extension `L` of `K` contained
in all `E_i` whose absolute logarithmic Weil height and degree `[K(α) : K]` satisfy explicit
effective upper and lower bounds. -/
theorem thm_main_effective (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v)
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)]
    [∀ i, Module.Finite ((v i).adicCompletion K) (E i)]
    [∀ i, IsGalois ((v i).adicCompletion K) (E i)]
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ρ : ℝ) (hρ : (3 * (mainConstant K v E : ℝ) ^ n) ≤ ρ) :
    ∃ α : NumberField.RingOfIntegers (maxGaloisContainedCompletion v E),
      let α_bar : AlgebraicClosure K :=
        ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K)
      let degα : ℕ := Module.finrank K (IntermediateField.adjoin K {α_bar})
      NumberField.absLogHeight₁ α_bar ≤
        (∑ i : Fin n,
          (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (Module.finrank ℚ K : ℝ)) *
            (Real.log (primeUnder (v i)) /
              ((TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) : ℝ) *
                ((Ideal.absNorm (v i).asIdeal : ℝ) ^
                  TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) - 1)))) +
        13 * (n : ℝ) * (mainConstant K v E : ℝ) ^ (2 * n + 2) *
          (Real.log (degα : ℝ) / (degα : ℝ)) +
        (if n = 1 then 0 else (n : ℝ) * ε) ∧
      ρ ≤ (degα : ℝ) ∧
      (n = 1 → (degα : ℝ) ≤ (mainConstant K v E : ℝ) * ρ) ∧
      (1 < n → (degα : ℝ) ≤
        ρ ^ ((4 * Real.log (mainConstant K v E : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n)) ∧
      (minpoly K α_bar).natDegree = degα := by
  classical
  let C : ℕ := mainConstant K v E
  have hC2 : 2 ≤ C := two_le_mainConstant hn v E
  have hKC : Module.finrank ℚ K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hDC : (NumberField.discr K).natAbs ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hsup_le : (Finset.univ.sup fun j : Fin n ↦
      max (TauCeti.ramificationIndex ((v j).adicCompletion K) (E j) *
          TauCeti.inertiaDegree ((v j).adicCompletion K) (E j))
        (Ideal.absNorm (v j).asIdeal ^
          TauCeti.inertiaDegree ((v j).adicCompletion K) (E j))) ≤ C :=
    le_max_right _ _
  have hefC : ∀ i : Fin n,
      TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) *
        TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) ≤ C := fun i ↦
    (le_max_left _ _).trans ((Finset.le_sup (Finset.mem_univ i)).trans hsup_le)
  have hqfC : ∀ i : Fin n,
      Ideal.absNorm (v i).asIdeal ^
        TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) ≤ C := fun i ↦
    (le_max_right _ _).trans ((Finset.le_sup (Finset.mem_univ i)).trans hsup_le)
  let d : ℕ := ∏ i : Fin n, Nat.card (AlgEquiv ((v i).adicCompletion K) (E i) (E i))
  have hcard_eq : ∀ i : Fin n,
      Nat.card (AlgEquiv ((v i).adicCompletion K) (E i) (E i)) =
        TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) *
          TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) := fun i ↦ by
    rw [IsGalois.card_aut_eq_finrank,
      ← TauCeti.ramificationIndex_mul_inertiaDegree ((v i).adicCompletion K) (E i)]
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦
    (hcard_eq i).symm ▸ Nat.mul_pos TauCeti.ramificationIndex_pos TauCeti.inertiaDegree_pos
  have hd_dvd : ∀ i : Fin n, Nat.card (AlgEquiv ((v i).adicCompletion K) (E i) (E i)) ∣ d :=
    fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have he_dvd : ∀ i : Fin n, TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) ∣ d :=
    fun i ↦ ((hcard_eq i).symm ▸ dvd_mul_right _ _).trans (hd_dvd i)
  have hdC : d ≤ C ^ n := by
    calc d
        = ∏ i : Fin n, Nat.card (AlgEquiv ((v i).adicCompletion K) (E i) (E i)) := rfl
      _ ≤ ∏ _i : Fin n, C := Finset.prod_le_prod fun i _ ↦ (hcard_eq i).symm ▸ hefC i
      _ = C ^ n := by simp
  let i₀ : Fin n := ⟨0, hn⟩
  let Pmax : ℕ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ primeUnder (v i))
  have hPmax : ∀ i : Fin n, primeUnder (v i) ≤ Pmax :=
    fun i ↦ Finset.le_sup' (fun j ↦ primeUnder (v j)) (Finset.mem_univ i)
  have hPmax_le_C : Pmax ≤ C := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hp_pos : 0 < primeUnder (v i) := (primeUnder_prime (v i)).pos
    have hfp1 : 1 ≤ (v i).asIdeal.inertiaDeg ℤ :=
      Ideal.inertiaDeg_pos (R := ℤ) (S := 𝓞 K) (q := (v i).asIdeal)
    have hq_pos : 0 < Ideal.absNorm (v i).asIdeal :=
      (absNorm_eq_primeUnder_pow_inertiaDeg (v i)).symm ▸ pow_pos hp_pos _
    have hf1 : 1 ≤ TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) :=
      TauCeti.inertiaDegree_pos
    calc primeUnder (v i)
        = primeUnder (v i) ^ 1 := (pow_one _).symm
      _ ≤ primeUnder (v i) ^ (v i).asIdeal.inertiaDeg ℤ := Nat.pow_le_pow_right hp_pos hfp1
      _ = Ideal.absNorm (v i).asIdeal := (absNorm_eq_primeUnder_pow_inertiaDeg (v i)).symm
      _ = Ideal.absNorm (v i).asIdeal ^ 1 := (pow_one _).symm
      _ ≤ Ideal.absNorm (v i).asIdeal ^
            TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) :=
          Nat.pow_le_pow_right hq_pos hf1
      _ ≤ C := hqfC i
  obtain ⟨r, k, p₀, v₀, g, hr_pos, _, _, hqfk_le, hρdr, hdr1, hdr_pow,
      hp₀, _, hp₀_le, _, hv₀_prime, hg_mon, hg_deg, hg_irr, hsplit, hg_bound⟩ :=
    construct_global_polynomial_local_splitting hn v hv E d hd_pos hd_dvd C Pmax hC2 hKC hdC
      hefC hqfC hPmax ρ hρ ε hε0 hε1
  let c : ℕ := 4 * C ^ (n + 1)
  let m : Fin n → ℕ := fun i ↦
    (d / TauCeti.ramificationIndex ((v i).adicCompletion K) (E i)) *
      (∑ l ∈ Finset.range (k i), Ideal.absNorm (v i).asIdeal ^
        (TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) * l) + k i + 2 * c)
  let M_K : ℕ := Module.finrank ℚ K
  let B_strict : ℝ := deltaK K * (2 * (C : ℝ)) *
    ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K)
  have hprod_ge1 : (1 : ℝ) ≤
      ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) := by
    refine finset_one_le_prod_real Finset.univ _ fun i _ ↦ ?_
    refine Real.one_le_rpow (one_le_pow₀ ?_) (by positivity)
    have hq2 := absNorm_place_ge_two (v i)
    exact_mod_cast (by omega : 1 ≤ Ideal.absNorm (v i).asIdeal)
  have hB_strict_ge1 : 1 ≤ B_strict := by
    have h1 := one_le_deltaK K
    have h2 : (1 : ℝ) ≤ 2 * (C : ℝ) := by
      have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC2
      linarith
    calc (1 : ℝ)
        = 1 * 1 * 1 := by ring
      _ ≤ deltaK K * (2 * (C : ℝ)) *
            ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) := by
          gcongr
  have hPmax2 : 2 ≤ Pmax := (primeUnder_prime (v i₀)).two_le.trans (hPmax i₀)
  have hv₀_lt : (Ideal.absNorm v₀.asIdeal : ℝ) ^ ((1 : ℝ) / M_K) < 2 * (C : ℝ) :=
    auxPlace_absNorm_rpow_lt v₀ hp₀ hPmax2 hp₀_le hPmax_le_C hv₀_prime
  have hg_strict : ∀ j < g.natDegree, ∀ σ : K →+* ℂ, ‖σ (g.coeff j : K)‖ < B_strict := by
    intro j hj σ
    rw [hg_deg] at hj
    have hbd := hg_bound j hj σ
    have hv₀_nonneg : (0 : ℝ) ≤ (Ideal.absNorm v₀.asIdeal : ℝ) := Nat.cast_nonneg _
    have hqi_nonneg : ∀ i : Fin n, (0 : ℝ) ≤ (Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i) :=
      fun _ ↦ by positivity
    have hrpow_split :
        ((Ideal.absNorm v₀.asIdeal : ℝ) *
          ∏ i : Fin n, (Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) =
        (Ideal.absNorm v₀.asIdeal : ℝ) ^ ((1 : ℝ) / M_K) *
          ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) := by
      rw [Real.mul_rpow hv₀_nonneg (Finset.prod_nonneg fun i _ ↦ hqi_nonneg i),
        finset_prod_rpow_real Finset.univ _ _ (fun i _ ↦ hqi_nonneg i)]
    have hprod_pos : (0 : ℝ) <
        ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) := by
      linarith
    have hlt_mul : deltaK K * ((Ideal.absNorm v₀.asIdeal : ℝ) ^ ((1 : ℝ) / M_K) *
          ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K)) <
        B_strict := by
      have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hv₀_lt hprod_pos) (deltaK_pos K)
      simpa [B_strict, mul_assoc] using h1
    rw [hrpow_split] at hbd
    exact hbd.trans_lt hlt_mul
  obtain ⟨α_bar, hroot, hheight⟩ :=
    prop_min_root_height g hg_mon (hg_deg ▸ Nat.mul_pos hd_pos hr_pos)
      B_strict hB_strict_ge1 hg_strict
  let φ : ∀ i, K →+* E i := fun i ↦
    (algebraMap ((v i).adicCompletion K) (E i)).comp (algebraMap K ((v i).adicCompletion K))
  have hsplit_φ : ∀ i, (g.map ((φ i).comp (algebraMap (𝓞 K) K))).Splits := by
    intro i
    obtain ⟨_, _, _, hsp⟩ := hsplit i
    have hcomp : (φ i).comp (algebraMap (𝓞 K) K) =
        (algebraMap ((v i).adicCompletion K) (E i)).comp
          (algebraMap (𝓞 K) ((v i).adicCompletion K)) := by
      ext x
      simp only [φ, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    rwa [hcomp]
  obtain ⟨hα_mem, hα_int⟩ :=
    root_mem_ringOfIntegers_maxGaloisContainedHom φ g hg_mon hsplit_φ α_bar hroot
  let α : NumberField.RingOfIntegers (maxGaloisContainedCompletion v E) :=
    ⟨⟨α_bar, hα_mem⟩, hα_int⟩
  let gK : K[X] := g.map (algebraMap (𝓞 K) K)
  have haeval : aeval α_bar gK = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_map, ← IsScalarTower.algebraMap_eq]
    exact hroot
  have hminpoly_eq : minpoly K α_bar = gK :=
    (minpoly.eq_of_irreducible_of_monic hg_irr haeval (hg_mon.map _)).symm
  have hdeg_eq : Module.finrank K (IntermediateField.adjoin K {α_bar}) = d * r := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α_bar),
      hminpoly_eq, hg_mon.natDegree_map, hg_deg]
  have hD6 : (6 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
    have hCn6 : 6 ≤ 3 * C ^ n := by
      have hC_ge2n : 2 ≤ C ^ n := (by norm_num : 2 ≤ 2 ^ 1).trans
        ((Nat.pow_le_pow_left hC2 1).trans (Nat.pow_le_pow_right (by omega) hn))
      omega
    have : (6 : ℝ) ≤ (3 * (C : ℝ) ^ n) := by exact_mod_cast hCn6
    linarith
  have hheight_dr : Real.log (B_strict * Real.sqrt ((g.natDegree : ℝ) + 1)) / (g.natDegree : ℝ) =
      Real.log (B_strict * Real.sqrt (((d * r : ℕ) : ℝ) + 1)) / ((d * r : ℕ) : ℝ) := by
    rw [hg_deg]
  have heff_bound := effective_log_height_bound hn v E hd_pos hr_pos hC2 hKC hDC hdC he_dvd
    hqfC k hε0 hε1 hqfk_le hD6
  refine ⟨α, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K) = α_bar from rfl,
      hdeg_eq]
    exact hheight.trans (hheight_dr ▸ heff_bound)
  · rw [show ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K) = α_bar from rfl,
      hdeg_eq]
    exact hρdr
  · intro hn1
    rw [show ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K) = α_bar from rfl,
      hdeg_eq]
    exact hdr1 hn1
  · intro hn1
    rw [show ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K) = α_bar from rfl,
      hdeg_eq]
    exact hdr_pow hn1
  · rw [show ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K) = α_bar from rfl]
    exact (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α_bar)).symm

private theorem infinite_of_unbounded_adjoin_finrank {K : Type*} [Field K]
    (L : IntermediateField K (AlgebraicClosure K)) {P : L → Prop}
    (hex : ∀ R : ℝ, ∃ x : L, P x ∧
      R ≤ (Module.finrank K (IntermediateField.adjoin K {(x : AlgebraicClosure K)}) : ℝ)) :
    {x : L | P x}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let deg : L → ℕ := fun x ↦
    Module.finrank K (IntermediateField.adjoin K {(x : AlgebraicClosure K)})
  let M : ℕ := hfin.toFinset.sup deg
  obtain ⟨x, hxP, hxR⟩ := hex ((M : ℝ) + 1)
  have hleR : (deg x : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup (f := deg) (hfin.mem_toFinset.mpr hxP))
  linarith

/-- **Main theorem (asymptotic and effective height bounds)**:
for a number field `K`, `n ≥ 1` distinct finite places `v_0, ..., v_{n-1}` of `𝓞 K`, and finite
Galois extensions `E_i / K_{v_i}`, the limit infimum of the absolute logarithmic Weil height on
`L = maxGaloisContainedCompletion v E` satisfies
`liminf_{α ∈ L} h(α) ≤ ∑ i, (f(v_i | p_i) / [K : ℚ]) * log (p_i) / (e_i * (q_i ^ f_i - 1))`,
and for every `0 < ε < 1` there exist infinitely many algebraic integers `α ∈ 𝓞 L` satisfying the
effective height and degree bounds. -/
theorem thm_main (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : Function.Injective v)
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)]
    [∀ i, Module.Finite ((v i).adicCompletion K) (E i)]
    [∀ i, IsGalois ((v i).adicCompletion K) (E i)] :
    let H₀ : ℝ := ∑ i : Fin n,
      (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (Module.finrank ℚ K : ℝ)) *
        (Real.log (primeUnder (v i)) /
          ((TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) : ℝ) *
            ((Ideal.absNorm (v i).asIdeal : ℝ) ^
              TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) - 1)))
    Filter.liminf
      (fun α : maxGaloisContainedCompletion v E ↦
        NumberField.absLogHeight₁ (α : AlgebraicClosure K))
      Filter.cofinite ≤ H₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      Set.Infinite
        {α : NumberField.RingOfIntegers (maxGaloisContainedCompletion v E) |
          let α_bar : AlgebraicClosure K :=
            ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K)
          let degα : ℕ := Module.finrank K (IntermediateField.adjoin K {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            H₀ + 13 * (n : ℝ) * (mainConstant K v E : ℝ) ^ (2 * n + 2) *
              (Real.log (degα : ℝ) / (degα : ℝ)) +
            (if n = 1 then 0 else (n : ℝ) * ε)} ∧
      ∀ ρ : ℝ, (3 * (mainConstant K v E : ℝ) ^ n) ≤ ρ →
        ∃ α : NumberField.RingOfIntegers (maxGaloisContainedCompletion v E),
          let α_bar : AlgebraicClosure K :=
            ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure K)
          let degα : ℕ := Module.finrank K (IntermediateField.adjoin K {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            H₀ + 13 * (n : ℝ) * (mainConstant K v E : ℝ) ^ (2 * n + 2) *
              (Real.log (degα : ℝ) / (degα : ℝ)) +
            (if n = 1 then 0 else (n : ℝ) * ε) ∧
          ρ ≤ (degα : ℝ) ∧
          (n = 1 → (degα : ℝ) ≤ (mainConstant K v E : ℝ) * ρ) ∧
          (1 < n → (degα : ℝ) ≤
            ρ ^ ((4 * Real.log (mainConstant K v E : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n)) ∧
          (minpoly K α_bar).natDegree = degα := by
  intro H₀
  let L := maxGaloisContainedCompletion v E
  let C := mainConstant K v E
  have heff : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Set.Infinite
        {α : NumberField.RingOfIntegers L |
          let α_bar : AlgebraicClosure K := ((α : L) : AlgebraicClosure K)
          let degα : ℕ := Module.finrank K (IntermediateField.adjoin K {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            H₀ + 13 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) *
              (Real.log (degα : ℝ) / (degα : ℝ)) +
            (if n = 1 then 0 else (n : ℝ) * ε)} ∧
      ∀ ρ : ℝ, (3 * (C : ℝ) ^ n) ≤ ρ →
        ∃ α : NumberField.RingOfIntegers L,
          let α_bar : AlgebraicClosure K := ((α : L) : AlgebraicClosure K)
          let degα : ℕ := Module.finrank K (IntermediateField.adjoin K {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            H₀ + 13 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) *
              (Real.log (degα : ℝ) / (degα : ℝ)) +
            (if n = 1 then 0 else (n : ℝ) * ε) ∧
          ρ ≤ (degα : ℝ) ∧
          (n = 1 → (degα : ℝ) ≤ (C : ℝ) * ρ) ∧
          (1 < n → (degα : ℝ) ≤
            ρ ^ ((4 * Real.log (C : ℝ)) ^ (n + 1) / (Real.log (1 + ε)) ^ n)) ∧
          (minpoly K α_bar).natDegree = degα := by
    intro ε hε0 hε1
    refine ⟨?_, fun ρ hρ ↦ thm_main_effective K hn v hv E ε hε0 hε1 ρ hρ⟩
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let deg : NumberField.RingOfIntegers L → ℕ := fun α ↦
      Module.finrank K (IntermediateField.adjoin K {((α : L) : AlgebraicClosure K)})
    let M : ℕ := hfin.toFinset.sup deg
    let ρ : ℝ := max (3 * (C : ℝ) ^ n) ((M : ℝ) + 1)
    obtain ⟨α, hht, hdeg, _⟩ := thm_main_effective K hn v hv E ε hε0 hε1 ρ (le_max_left _ _)
    have hht' : α ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by simpa [H₀, C] using hht)
    have hleR : (deg α : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.le_sup (f := deg) hht')
    have hltR : (M : ℝ) + 1 ≤ (deg α : ℝ) := (le_max_right _ _).trans hdeg
    linarith
  refine ⟨?_, heff⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hbdd : Filter.cofinite.IsBoundedUnder (· ≥ ·)
      (fun α : L ↦ NumberField.absLogHeight₁ (α : AlgebraicClosure K)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun α : L ↦
      NumberField.zero_le_absLogHeight₁ (α : AlgebraicClosure K))⟩
  refine Filter.liminf_le_of_frequently_le ?_ hbdd
  rw [Filter.Frequently, Filter.eventually_cofinite]
  simp only [not_not]
  let ε : ℝ := min (1 / 2) (δ / (2 * (n : ℝ)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let M_const : ℝ := 13 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2)
  have hM_nonneg : 0 ≤ M_const := by positivity
  refine infinite_of_unbounded_adjoin_finrank L fun R ↦ ?_
  let ρ : ℝ := max (max (3 * (C : ℝ) ^ n) ((4 * M_const / δ) ^ 2 + 1)) R
  have hρ3 : 3 * (C : ℝ) ^ n ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨α, hht, hdeg, _⟩ := thm_main_effective K hn v hv E ε hε0 hε1 ρ hρ3
  refine ⟨(α : L), ?_, (le_max_right _ _).trans hdeg⟩
  let degα : ℕ := Module.finrank K (IntermediateField.adjoin K {((α : L) : AlgebraicClosure K)})
  have hdeg_pos : (0 : ℝ) < (degα : ℝ) := by
    have h1 : (1 : ℝ) ≤ (4 * M_const / δ) ^ 2 + 1 := by linarith [sq_nonneg (4 * M_const / δ)]
    have h2 : (1 : ℝ) ≤ ρ := h1.trans ((le_max_right _ _).trans (le_max_left _ _))
    linarith
  have hsqrt_pos : 0 < Real.sqrt (degα : ℝ) := Real.sqrt_pos.mpr hdeg_pos
  have hsqrt_ge : 4 * M_const / δ ≤ Real.sqrt (degα : ℝ) := by
    have h1 : (4 * M_const / δ) ^ 2 ≤ (degα : ℝ) := by
      have ha : (4 * M_const / δ) ^ 2 ≤ (4 * M_const / δ) ^ 2 + 1 := by linarith
      exact ha.trans (((le_max_right _ _).trans (le_max_left _ _)).trans hdeg)
    calc 4 * M_const / δ
        ≤ |4 * M_const / δ| := le_abs_self _
      _ = Real.sqrt ((4 * M_const / δ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (degα : ℝ) := Real.sqrt_le_sqrt h1
  have hlog_le_sqrt : Real.log (degα : ℝ) ≤ 2 * Real.sqrt (degα : ℝ) := by
    have hlog_eq : Real.log (degα : ℝ) = 2 * Real.log (Real.sqrt (degα : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hdeg_pos.le]
      rw [Real.log_pow]
      ring
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hdeg_term : M_const * (Real.log (degα : ℝ) / (degα : ℝ)) ≤ δ / 2 := by
    have hdiv_sq : (2 * Real.sqrt (degα : ℝ)) / (degα : ℝ) = 2 / Real.sqrt (degα : ℝ) := by
      rw [div_eq_div_iff hdeg_pos.ne' hsqrt_pos.ne']
      calc (2 * Real.sqrt (degα : ℝ)) * Real.sqrt (degα : ℝ)
          = 2 * (Real.sqrt (degα : ℝ) * Real.sqrt (degα : ℝ)) := by ring
        _ = 2 * (degα : ℝ) := by rw [Real.mul_self_sqrt hdeg_pos.le]
    have h1 : Real.log (degα : ℝ) / (degα : ℝ) ≤ 2 / Real.sqrt (degα : ℝ) :=
      (div_le_div_of_nonneg_right hlog_le_sqrt hdeg_pos.le).trans_eq hdiv_sq
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
    · rw [← hM0, zero_mul]
      linarith
    · have h4M_pos : 0 < 4 * M_const / δ := by positivity
      have h2 : 2 / Real.sqrt (degα : ℝ) ≤ 2 / (4 * M_const / δ) :=
        div_le_div_of_nonneg_left (by norm_num) h4M_pos hsqrt_ge
      calc M_const * (Real.log (degα : ℝ) / (degα : ℝ))
          ≤ M_const * (2 / (4 * M_const / δ)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hM_nonneg
        _ = δ / 2 := by field_simp [hMpos.ne', hδ.ne']; norm_num
  have heps_term : (if n = 1 then (0 : ℝ) else (n : ℝ) * ε) ≤ δ / 2 := by
    split_ifs
    · linarith
    · have hε_le : ε ≤ δ / (2 * (n : ℝ)) := min_le_right _ _
      calc (n : ℝ) * ε
          ≤ (n : ℝ) * (δ / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_left hε_le hn_pos.le
        _ = δ / 2 := by field_simp [hn_pos.ne']
  change NumberField.absLogHeight₁ ((α : L) : AlgebraicClosure K) ≤ H₀ + δ
  have hht' : NumberField.absLogHeight₁ ((α : L) : AlgebraicClosure K) ≤
      H₀ + M_const * (Real.log (degα : ℝ) / (degα : ℝ)) +
        (if n = 1 then 0 else (n : ℝ) * ε) := by
    simpa [H₀, M_const, degα] using hht
  linarith

end MainTheoremProofs

end Papers.arxiv_2101_08631
