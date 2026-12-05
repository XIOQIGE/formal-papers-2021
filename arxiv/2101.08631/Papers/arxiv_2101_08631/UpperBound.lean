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
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2101_08631.LowerBound
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Papers.arxiv_2101_08631.HeightEstimates
import Papers.arxiv_2101_08631.MainTheorem
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Bombieri–Zannier Upper Bound and Intended-Domain Instantiation

This module derives under standard Lean axioms the Bombieri–Zannier height upper bound over `ℚ`
(`\label{BZ_upper}`) as a specialization of `Papers.«arxiv-2101.08631».thm_main` (including
repeated primes and `n = 0`), together with a concrete joint intended-domain witness on the wildly
ramified dyadic extension `ℚ₂(√2) / ℚ₂`.

## Main declarations

* `Papers.«arxiv-2101.08631».thm_BZ_upper`: for any finite family of primes `p_0, ..., p_{n-1}`
  (not necessarily distinct), `liminf_{α ∈ L} h(α) ≤ ∑ i, log (p i) / (p i - 1)` on the maximal
  Galois extension `L` of `ℚ` contained in all `ℚ_{p_i}`.
* `Papers.«arxiv-2101.08631».dyadicSqrtTwo_main_witness`: joint instantiation of
  `Papers.«arxiv-2101.08631».thm_main` and `Papers.«arxiv-2101.08631».thm_BZ_lower` on
  `ℚ₂(√2) / ℚ₂` (`e = 2`, `f = 1`), establishing `log 2 / 12 ≤ liminf_{α ∈ L} h(α) ≤ log 2 / 2`
  together with effective integral elements of degree `ρ ≤ [ℚ(α) : ℚ] ≤ 2 * ρ` for all `ρ ≥ 6`.

## Source correspondence

* Theorem 1.2 (`\label{BZ_upper}`) and Section 1 discussion of `arXiv:2101.08631`.

## Formalization Notes

See `README.md ## Formalization Notes`.
-/

public section

open scoped NumberField ValuativeRel
open Polynomial

namespace Papers.arxiv_2101_08631

/-! ### Bombieri–Zannier Upper Bound over `ℚ` -/

section BombieriZannierUpper

private theorem frequently_absLogHeight₁_le_zero_of_fin_zero
    (p : Fin 0 → ℕ) [∀ i, Fact (p i).Prime] :
    ∃ᶠ α : maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) in Filter.cofinite,
      NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ) ≤ 0 := by
  classical
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_cofinite] at hnot
  simp only [not_not] at hnot
  let N : ℕ := hnot.toFinset.card
  have hex : ∀ k : ℕ, ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ (k + 1) := fun k ↦ by
    have hdeg : (cyclotomic (k + 1) (AlgebraicClosure ℚ)).degree ≠ 0 := by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.mpr (Nat.succ_pos k)).ne'
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic (k + 1) (AlgebraicClosure ℚ)) hdeg
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩
  choose ζ hζ using hex
  let φ : Fin (N + 1) → maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) :=
    fun k ↦ ⟨ζ k, fun i ↦ Fin.elim0 i⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have hord1 := (hζ k₁).eq_orderOf
    have hord2 := (hζ k₂).eq_orderOf
    have hval : ζ k₁ = ζ k₂ := congrArg Subtype.val h
    rw [hval] at hord1
    exact Fin.ext (by omega)
  let S : Finset (maxGaloisContainedPadic p (fun i ↦ ℚ_[p i])) := Finset.univ.image φ
  have hS_card : S.card = N + 1 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ hnot.toFinset := fun α hα ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hα
    rw [← hk, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hmul : NumberField.absMulHeight₁ (ζ k) = 1 :=
      (NumberField.absMulHeight₁_eq_one_iff (Algebra.IsIntegral.isIntegral _)).mpr
        (Or.inr ((hζ k).isOfFinOrder (Nat.succ_pos k).ne'))
    change Real.log (NumberField.absMulHeight₁ (ζ k)) ≤ 0
    rw [hmul, Real.log_one]
  have hle := Finset.card_le_card hS_sub
  omega

private theorem vle_iff_vle_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [ValuativeRel F₁] [ValuativeRel F₂] (e : F₁ ≃+* F₂)
    (he : ∀ x : F₁, e x ∈ 𝒪[F₂] ↔ x ∈ 𝒪[F₁]) (a b : F₁) :
    e a ≤ᵥ e b ↔ a ≤ᵥ b := by
  rw [Valuation.vle_iff_le (ValuativeRel.valuation F₂),
    Valuation.vle_iff_le (ValuativeRel.valuation F₁)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have heb : e b ≠ 0 := mt e.map_eq_zero_iff.mp hb
    have hvb : 0 < ValuativeRel.valuation F₁ b :=
      zero_lt_iff.mpr ((ValuativeRel.valuation F₁).ne_zero_iff.mpr hb)
    have hveb : 0 < ValuativeRel.valuation F₂ (e b) :=
      zero_lt_iff.mpr ((ValuativeRel.valuation F₂).ne_zero_iff.mpr heb)
    have h1 : ValuativeRel.valuation F₁ a ≤ ValuativeRel.valuation F₁ b ↔ a / b ∈ 𝒪[F₁] := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ hvb]
    have h2 : ValuativeRel.valuation F₂ (e a) ≤ ValuativeRel.valuation F₂ (e b) ↔
        e (a / b) ∈ 𝒪[F₂] := by
      rw [map_div₀, Valuation.mem_integer_iff, map_div₀, div_le_one₀ hveb]
    rw [h1, h2]
    exact he (a / b)

private noncomputable def padicCompletionRingEquivRat (p : ℕ) [hp : Fact p.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).adicCompletion ℚ ≃+*
      ℚ_[p] :=
  let q : Nat.Primes := ⟨p, hp.out⟩
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q
  let _ := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ) v
  (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm.toRingEquiv

private theorem padicCompletionRingEquivRat_spec (p : ℕ) [hp : Fact p.Prime] :
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩
    let e := padicCompletionRingEquivRat p
    (∀ x : v.adicCompletion ℚ, e x ∈ 𝒪[ℚ_[p]] ↔ x ∈ 𝒪[v.adicCompletion ℚ]) ∧
    Ideal.absNorm v.asIdeal = p ∧
    primeUnder v = p ∧
    v.asIdeal.inertiaDeg ℤ = 1 := by
  classical
  intro v e
  let q : Nat.Primes := ⟨p, hp.out⟩
  let _ := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ) v
  have he_int : ∀ x : v.adicCompletion ℚ, e x ∈ 𝒪[ℚ_[p]] ↔ x ∈ 𝒪[v.adicCompletion ℚ] := by
    intro x
    rw [v.integer_eq_adicCompletionIntegers, Padic.integerRing_eq_subring,
      ValuationSubring.mem_toSubring, PadicInt.mem_subring_iff]
    have hsymm : Padic.adicCompletionEquiv (𝓞 ℚ) q (e x) = x :=
      (Padic.adicCompletionEquiv (𝓞 ℚ) q).apply_symm_apply x
    constructor
    · intro hx
      have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) q ⟨e x, hx⟩
      have hmem := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q ⟨e x, hx⟩).2
      rw [hcoe] at hmem
      exact hsymm ▸ hmem
    · intro hx
      have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) q ⟨x, hx⟩
      have hmem := ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q).symm ⟨x, hx⟩).2
      rwa [hcoe] at hmem
  have hv_norm : Ideal.absNorm v.asIdeal = p := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply q)
  have hv_over : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    have : v.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have h := Rat.HeightOneSpectrum.liesOver_span_absNorm v v.asIdeal
    rwa [hv_norm] at h
  have hv_prime : primeUnder v = p := by
    have h1 : Ideal.span {((primeUnder v : ℕ) : ℤ)} = v.asIdeal.under ℤ :=
      (Ideal.liesOver_iff v.asIdeal _).mp (liesOver_span_primeUnder v)
    have h2 : Ideal.span {(p : ℤ)} = v.asIdeal.under ℤ :=
      (Ideal.liesOver_iff v.asIdeal _).mp hv_over
    simpa [Ideal.absNorm_span_singleton] using congrArg Ideal.absNorm (h1.trans h2.symm)
  have hinert_eq : v.asIdeal.inertiaDeg ℤ = 1 := by
    have hpos : 0 < v.asIdeal.inertiaDeg ℤ :=
      Ideal.inertiaDeg_pos (R := ℤ) (S := 𝓞 ℚ) (q := v.asIdeal)
    have hle : v.asIdeal.inertiaDeg ℤ ≤ 1 := by simpa using inertiaDeg_int_le_finrank v
    omega
  exact ⟨he_int, hv_norm, hv_prime, hinert_eq⟩

private theorem rat_ringHom_subsingleton {R : Type*} [Semiring R] (f g : ℚ →+* R) : f = g :=
  Subsingleton.elim f g

private theorem splits_padic_of_eq {q₁ q₂ : ℕ} [h₁ : Fact q₁.Prime] [h₂ : Fact q₂.Prime]
    (h : q₁ = q₂) (f : ℚ[X])
    (hs : (f.map ((algebraMap ℚ_[q₁] ℚ_[q₁]).comp (algebraMap ℚ ℚ_[q₁]))).Splits) :
    (f.map ((algebraMap ℚ_[q₂] ℚ_[q₂]).comp (algebraMap ℚ ℚ_[q₂]))).Splits := by
  subst h
  cases Subsingleton.elim h₁ h₂
  exact hs

private theorem liminf_absLogHeight₁_congr {K : Type*} [Field K] [CharZero K]
    {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ = L₂) :
    Filter.liminf (fun α : L₁ ↦ NumberField.absLogHeight₁ (α : AlgebraicClosure K))
        Filter.cofinite =
      Filter.liminf (fun α : L₂ ↦ NumberField.absLogHeight₁ (α : AlgebraicClosure K))
        Filter.cofinite := by
  subst h
  rfl

/-- **Bombieri–Zannier upper bound**: for any finite family of primes `p_0, ..., p_{n-1}` (not
necessarily distinct), the limit infimum of the absolute logarithmic Weil height on the maximal
Galois extension `L` of `ℚ` contained in all `ℚ_{p_i}` satisfies
`liminf_{α ∈ L} h(α) ≤ ∑ i, log (p i) / (p i - 1)`. -/
theorem thm_BZ_upper {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime] :
    Filter.liminf
      (fun α : maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) ↦
        NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
      Filter.cofinite ≤
      ∑ i : Fin n, Real.log (p i) / ((p i : ℝ) - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hbdd : Filter.cofinite.IsBoundedUnder (· ≥ ·)
        (fun α : maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) ↦
          NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall
        fun α : maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) ↦
          NumberField.zero_le_absLogHeight₁ (α : AlgebraicClosure ℚ))⟩
    exact Filter.liminf_le_of_frequently_le (frequently_absLogHeight₁_le_zero_of_fin_zero p) hbdd
  · let s : Finset ℕ := Finset.univ.image p
    have hs_ne : s.Nonempty := ⟨p ⟨0, hn⟩, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
    let m : ℕ := s.card
    have hm : 0 < m := Finset.card_pos.mpr hs_ne
    let e_idx : s ≃ Fin m := s.equivFinOfCardEq rfl
    let p' : Fin m → ℕ := fun j ↦ (e_idx.symm j).1
    have hp'_prime : ∀ j : Fin m, (p' j).Prime := by
      intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e_idx.symm j).2
      change ((e_idx.symm j).1).Prime
      rw [← hi]
      exact Fact.out
    let _ : ∀ j : Fin m, Fact (p' j).Prime := fun j ↦ ⟨hp'_prime j⟩
    have hp'_inj : Function.Injective p' := fun j₁ j₂ h ↦
      e_idx.symm.injective (Subtype.ext h)
    let v : Fin m → IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
      fun j ↦ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p' j, hp'_prime j⟩
    have hv : Function.Injective v := fun j₁ j₂ h ↦ by
      have hq := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h
      exact hp'_inj (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) hq)
    let E : Fin m → Type := fun j ↦ ℚ_[p' j]
    let e_ring : ∀ j : Fin m, (v j).adicCompletion ℚ ≃+* E j :=
      fun j ↦ padicCompletionRingEquivRat (p' j)
    let _ : ∀ j : Fin m, Algebra ((v j).adicCompletion ℚ) (E j) :=
      fun j ↦ (e_ring j).toRingHom.toAlgebra
    let _ : ∀ j : Fin m, ValuativeExtension ((v j).adicCompletion ℚ) (E j) := fun j ↦
      ⟨fun {a b} ↦ vle_iff_vle_of_ringEquiv (e_ring j)
        (padicCompletionRingEquivRat_spec (p' j)).1 a b⟩
    let e_alg : ∀ j : Fin m, (v j).adicCompletion ℚ ≃ₐ[(v j).adicCompletion ℚ] E j :=
      fun j ↦ { toRingEquiv := e_ring j, commutes' := fun _ ↦ rfl }
    let _ : ∀ j : Fin m, Module.Finite ((v j).adicCompletion ℚ) (E j) := fun j ↦
      Module.Finite.of_surjective (Algebra.linearMap ((v j).adicCompletion ℚ) (E j))
        (e_ring j).surjective
    let _ : ∀ j : Fin m, CharZero ((v j).adicCompletion ℚ) := fun j ↦
      charZero_of_injective_algebraMap (algebraMap ℚ ((v j).adicCompletion ℚ)).injective
    let _ : ∀ j : Fin m, IsGalois ((v j).adicCompletion ℚ) (E j) := fun j ↦ by
      rw [isGalois_iff]
      exact ⟨inferInstance, Normal.of_algEquiv (e_alg j)⟩
    obtain ⟨hlim, _⟩ := thm_main ℚ hm v hv E
    have hsum_main :
        (∑ j : Fin m,
          (((v j).asIdeal.inertiaDeg ℤ : ℝ) / (Module.finrank ℚ ℚ : ℝ)) *
            (Real.log (primeUnder (v j)) /
              ((TauCeti.ramificationIndex ((v j).adicCompletion ℚ) (E j) : ℝ) *
                ((Ideal.absNorm (v j).asIdeal : ℝ) ^
                  TauCeti.inertiaDegree ((v j).adicCompletion ℚ) (E j) - 1)))) =
        ∑ j : Fin m, Real.log (p' j) / ((p' j : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨_, hnorm, hprime, hinert⟩ := padicCompletionRingEquivRat_spec (p' j)
      have hfinrank : Module.finrank ((v j).adicCompletion ℚ) (E j) = 1 := by
        rw [← (e_alg j).toLinearEquiv.finrank_eq, Module.finrank_self]
      have hef : TauCeti.ramificationIndex ((v j).adicCompletion ℚ) (E j) *
          TauCeti.inertiaDegree ((v j).adicCompletion ℚ) (E j) = 1 := by
        rw [TauCeti.ramificationIndex_mul_inertiaDegree, hfinrank]
      obtain ⟨he1, hf1⟩ := mul_eq_one.mp hef
      have hnorm' : Ideal.absNorm (v j).asIdeal = p' j := hnorm
      have hprime' : primeUnder (v j) = p' j := hprime
      have hinert' : (v j).asIdeal.inertiaDeg ℤ = 1 := hinert
      rw [hinert', hprime', hnorm', he1, hf1]
      simp
    have hL_eq₁ :
        maxGaloisContainedCompletion v E =
          maxGaloisContainedPadic p' (fun j ↦ ℚ_[p' j]) := by
      ext x
      simp only [mem_maxGaloisContainedCompletion_iff, mem_maxGaloisContainedPadic_iff]
      refine forall_congr' fun j ↦ ?_
      exact Iff.of_eq (congrArg (fun f ↦ ((minpoly ℚ x).map f).Splits)
        (rat_ringHom_subsingleton _ _))
    have hL_eq₂ :
        maxGaloisContainedPadic p' (fun j ↦ ℚ_[p' j]) =
          maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) := by
      ext x
      simp only [mem_maxGaloisContainedPadic_iff]
      constructor
      · intro hx i
        let j : Fin m := e_idx ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
        have hpeq : p' j = p i := congrArg Subtype.val (e_idx.symm_apply_apply _)
        exact splits_padic_of_eq hpeq (minpoly ℚ x) (hx j)
      · intro hx j
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e_idx.symm j).2
        have hpeq : p i = p' j := hi
        exact splits_padic_of_eq hpeq (minpoly ℚ x) (hx i)
    have hlim_eq :
        Filter.liminf
          (fun α : maxGaloisContainedCompletion v E ↦
            NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
          Filter.cofinite =
        Filter.liminf
          (fun α : maxGaloisContainedPadic p (fun i ↦ ℚ_[p i]) ↦
            NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
          Filter.cofinite :=
      liminf_absLogHeight₁_congr (hL_eq₁.trans hL_eq₂)
    let g_term : ℕ → ℝ := fun q ↦ Real.log (q : ℝ) / ((q : ℝ) - 1)
    have hsum_dedup : (∑ j : Fin m, g_term (p' j)) ≤ ∑ i : Fin n, g_term (p i) := by
      have h1 : (∑ j : Fin m, g_term (p' j)) = ∑ q ∈ s, g_term q := by
        rw [← Finset.sum_attach s g_term, ← Finset.univ_eq_attach]
        exact (Fintype.sum_equiv e_idx (fun q : s ↦ g_term q.1)
          (fun j : Fin m ↦ g_term (p' j)) (fun q ↦ by simp [p'])).symm
      have h2 : (∑ q ∈ s, g_term q) ≤ ∑ i : Fin n, g_term (p i) := by
        have hfib : (∑ q ∈ s, ∑ i ∈ Finset.univ with p i = q, g_term (p i)) =
            ∑ i : Fin n, g_term (p i) :=
          Finset.sum_fiberwise_of_maps_to
            (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i)) (fun i ↦ g_term (p i))
        rw [← hfib]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hq
        have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i ↦ p i = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
        have hnonneg : ∀ i ∈ Finset.univ.filter (fun i ↦ p i = q), 0 ≤ g_term (p i) := by
          intro i _
          have hp2 : (2 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast (Fact.out : (p i).Prime).two_le
          exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
        exact hi₀ ▸ Finset.single_le_sum hnonneg hi₀_mem
      exact h1.trans_le h2
    change Filter.liminf
        (fun α : maxGaloisContainedCompletion v E ↦
          NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
        Filter.cofinite ≤ _ at hlim
    rw [hlim_eq, hsum_main] at hlim
    exact hlim.trans hsum_dedup

end BombieriZannierUpper

/-! ### Joint Intended-Domain Witness -/

section WorkedExample

private theorem ringOfIntegers_intermediateField_congr {K : Type*} [Field K]
    {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ = L₂)
    (P : AlgebraicClosure K → Prop) :
    (Set.Infinite {α : NumberField.RingOfIntegers L₁ |
        P ((α : L₁) : AlgebraicClosure K)}) =
      (Set.Infinite {α : NumberField.RingOfIntegers L₂ |
        P ((α : L₂) : AlgebraicClosure K)}) := by
  subst h
  rfl

private theorem exists_ringOfIntegers_intermediateField_congr {K : Type*} [Field K]
    {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ = L₂)
    (P : AlgebraicClosure K → Prop) :
    (∃ α : NumberField.RingOfIntegers L₁, P ((α : L₁) : AlgebraicClosure K)) =
      (∃ α : NumberField.RingOfIntegers L₂, P ((α : L₂) : AlgebraicClosure K)) := by
  subst h
  rfl

/-- **Joint intended-domain witness**: instantiating `thm_main` and `thm_BZ_lower` on `K = ℚ` and
the wildly ramified quadratic extension `ℚ₂(√2) / ℚ₂` (`e = 2`, `f = 1`) proves
`log 2 / 12 ≤ liminf_{α ∈ L} h(α) ≤ log 2 / 2`, along with infinitely many integral elements
`α ∈ 𝓞 L` and explicit effective height and degree bounds `ρ ≤ [ℚ(α) : ℚ] ≤ 2 * ρ` for all
`ρ ≥ 6`. -/
theorem dyadicSqrtTwo_main_witness :
    let _ : ∀ _ : Fin 1, Fact ((2 : ℕ).Prime) := fun _ ↦ ⟨Nat.prime_two⟩
    let L := maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2)
      (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo)
    (Real.log 2 / 12 ≤
      Filter.liminf (fun α : L ↦ NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
        Filter.cofinite ∧
    Filter.liminf (fun α : L ↦ NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
      Filter.cofinite ≤ Real.log 2 / 2) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Set.Infinite
        {α : NumberField.RingOfIntegers L |
          let α_bar : AlgebraicClosure ℚ := ((α : L) : AlgebraicClosure ℚ)
          let degα : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            Real.log 2 / 2 + 208 * (Real.log (degα : ℝ) / (degα : ℝ))} ∧
      ∀ ρ : ℝ, 6 ≤ ρ →
        ∃ α : NumberField.RingOfIntegers L,
          let α_bar : AlgebraicClosure ℚ := ((α : L) : AlgebraicClosure ℚ)
          let degα : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            Real.log 2 / 2 + 208 * (Real.log (degα : ℝ) / (degα : ℝ)) ∧
          ρ ≤ (degα : ℝ) ∧
          (degα : ℝ) ≤ 2 * ρ ∧
          (minpoly ℚ α_bar).natDegree = degα) := by
  classical
  let _ : ∀ _ : Fin 1, Fact ((2 : ℕ).Prime) := fun _ ↦ ⟨Nat.prime_two⟩
  let v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let e₂ : v₂.adicCompletion ℚ ≃+* ℚ_[2] := padicCompletionRingEquivRat 2
  obtain ⟨he₂_int, hv₂_norm_raw, hv₂_prime_raw, hinert_eq_raw⟩ := padicCompletionRingEquivRat_spec 2
  have hv₂_norm : Ideal.absNorm v₂.asIdeal = 2 := hv₂_norm_raw
  have hv₂_prime : primeUnder v₂ = 2 := hv₂_prime_raw
  have hinert_eq : v₂.asIdeal.inertiaDeg ℤ = 1 := hinert_eq_raw
  let _ : Algebra (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo :=
    ((algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo).comp e₂.toRingHom).toAlgebra
  have _ : ValuativeExtension (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo := ⟨fun {a b} ↦ by
    change algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo (e₂ a) ≤ᵥ
      algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo (e₂ b) ↔ a ≤ᵥ b
    rw [ValuativeExtension.vle_iff_vle, vle_iff_vle_of_ringEquiv e₂ he₂_int]⟩
  have hfin_eq : Module.finrank (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo = 2 := by
    rw [Algebra.finrank_eq_of_equiv_equiv e₂ (RingEquiv.refl TauCeti.DyadicSqrtTwo) rfl,
      TauCeti.DyadicSqrtTwo.finrank_eq_two]
  have _ : Algebra.IsQuadraticExtension (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo := ⟨hfin_eq⟩
  have _ : Module.Finite (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo := inferInstance
  have _ : IsGalois (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo :=
    Algebra.IsQuadraticExtension.isGalois (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo
  have hf_eq : TauCeti.inertiaDegree (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo = 1 := by
    have hres := TauCeti.natCard_residueField (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo
    rw [TauCeti.DyadicSqrtTwo.natCard_residueField,
      v₂.natCard_residueField_adicCompletion_eq_absNorm, hv₂_norm] at hres
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hres)).symm
  have he_eq : TauCeti.ramificationIndex (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo = 2 := by
    have hmul :=
      TauCeti.ramificationIndex_mul_inertiaDegree (v₂.adicCompletion ℚ) TauCeti.DyadicSqrtTwo
    rw [hf_eq, mul_one, hfin_eq] at hmul
    exact hmul
  let v : Fin 1 → IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := fun _ ↦ v₂
  let E : Fin 1 → Type := fun _ ↦ TauCeti.DyadicSqrtTwo
  have hC_eq : mainConstant ℚ v E = 2 := by
    rw [mainConstant_def]
    have hsup : (Finset.univ.sup fun i : Fin 1 ↦
        max (TauCeti.ramificationIndex ((v i).adicCompletion ℚ) (E i) *
            TauCeti.inertiaDegree ((v i).adicCompletion ℚ) (E i))
          (Ideal.absNorm (v i).asIdeal ^
            TauCeti.inertiaDegree ((v i).adicCompletion ℚ) (E i))) = 2 := by
      rw [Finset.univ_unique, Finset.sup_singleton]
      dsimp only [v, E]
      rw [he_eq, hf_eq, hv₂_norm]
      norm_num
    rw [hsup]
    simp
  have hsum_eq :
      (∑ i : Fin 1,
        (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (Module.finrank ℚ ℚ : ℝ)) *
          (Real.log (primeUnder (v i)) /
            ((TauCeti.ramificationIndex ((v i).adicCompletion ℚ) (E i) : ℝ) *
              ((Ideal.absNorm (v i).asIdeal : ℝ) ^
                TauCeti.inertiaDegree ((v i).adicCompletion ℚ) (E i) - 1)))) =
      Real.log 2 / 2 := by
    rw [Fin.sum_univ_one]
    dsimp only [v, E]
    rw [hinert_eq, hv₂_prime, he_eq, hf_eq, hv₂_norm]
    norm_num
  have hL_eq :
      maxGaloisContainedCompletion v E =
        maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo) := by
    ext x
    simp only [mem_maxGaloisContainedCompletion_iff, mem_maxGaloisContainedPadic_iff]
    refine forall_congr' fun _ ↦ ?_
    dsimp only [v, E]
    exact Iff.of_eq (congrArg (fun f ↦ ((minpoly ℚ x).map f).Splits)
      (rat_ringHom_subsingleton _ _))
  obtain ⟨hlim, heff⟩ := thm_main ℚ Nat.one_pos v (fun i j _ ↦ Subsingleton.elim i j) E
  change Filter.liminf
      (fun α : maxGaloisContainedCompletion v E ↦
        NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
      Filter.cofinite ≤ _ at hlim
  rw [hsum_eq, liminf_absLogHeight₁_congr hL_eq] at hlim
  refine ⟨⟨dyadicSqrtTwo_BZ_lower_witness, hlim⟩, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨hinf, hρ⟩ := heff ε hε0 hε1
  have hcoeff_eq : (13 : ℝ) * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ (2 * 1 + 2) = 208 := by
    norm_num
  have hinf_rw :
      Set.Infinite
        {α : NumberField.RingOfIntegers (maxGaloisContainedCompletion v E) |
          let α_bar : AlgebraicClosure ℚ :=
            ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure ℚ)
          let degα : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ {α_bar})
          NumberField.absLogHeight₁ α_bar ≤
            Real.log 2 / 2 + 208 * (Real.log (degα : ℝ) / (degα : ℝ))} := by
    convert hinf using 2
    ext α
    dsimp only
    rw [hsum_eq, hC_eq, hcoeff_eq]
    simp
  let P_inf : AlgebraicClosure ℚ → Prop := fun x ↦
    let degα : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ {x})
    NumberField.absLogHeight₁ x ≤ Real.log 2 / 2 + 208 * (Real.log (degα : ℝ) / (degα : ℝ))
  have hinf' :
      Set.Infinite
        {α : NumberField.RingOfIntegers (maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2)
            (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo)) |
          P_inf ((α : maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2)
            (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo)) : AlgebraicClosure ℚ)} := by
    rw [← ringOfIntegers_intermediateField_congr hL_eq P_inf]
    exact hinf_rw
  refine ⟨hinf', fun ρ hρ6 ↦ ?_⟩
  have hρ_bound : 3 * (mainConstant ℚ v E : ℝ) ^ 1 ≤ ρ := by
    rw [hC_eq]
    norm_num
    linarith
  obtain ⟨α, hht, hdeg_lo, hdeg_hi, _, hmin⟩ := hρ ρ hρ_bound
  have hht_rw :
      let α_bar : AlgebraicClosure ℚ :=
        ((α : maxGaloisContainedCompletion v E) : AlgebraicClosure ℚ)
      let degα : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ {α_bar})
      NumberField.absLogHeight₁ α_bar ≤
        Real.log 2 / 2 + 208 * (Real.log (degα : ℝ) / (degα : ℝ)) := by
    dsimp only
    rw [hsum_eq, hC_eq, hcoeff_eq] at hht
    simpa using hht
  have hdeg_hi' :
      (Module.finrank ℚ (IntermediateField.adjoin ℚ
        {((α : maxGaloisContainedCompletion v E) : AlgebraicClosure ℚ)}) : ℝ) ≤ 2 * ρ := by
    have h1 := hdeg_hi rfl
    rw [hC_eq] at h1
    simpa using h1
  let P_ex : AlgebraicClosure ℚ → Prop := fun x ↦
    let degα : ℕ := Module.finrank ℚ (IntermediateField.adjoin ℚ {x})
    NumberField.absLogHeight₁ x ≤ Real.log 2 / 2 + 208 * (Real.log (degα : ℝ) / (degα : ℝ)) ∧
    ρ ≤ (degα : ℝ) ∧
    (degα : ℝ) ≤ 2 * ρ ∧
    (minpoly ℚ x).natDegree = degα
  have hex :
      ∃ α : NumberField.RingOfIntegers (maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2)
          (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo)),
        P_ex ((α : maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2)
          (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo)) : AlgebraicClosure ℚ) := by
    rw [← exists_ringOfIntegers_intermediateField_congr hL_eq P_ex]
    exact ⟨α, hht_rw, hdeg_lo, hdeg_hi', hmin⟩
  exact hex

end WorkedExample

end Papers.arxiv_2101_08631
