module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848, https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Papers.arxiv_2109_09848.ConductorsDiscriminant
public import Papers.arxiv_2109_09848.Defs
public import Papers.arxiv_2109_09848.LocalUnits
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Padic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation
import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# Local Characters and Conductors at Odd Primes and Unramifiedness of $2$

This module formalizes the odd-prime and unramified-2 portion of Section 6 ("Conductors",
`thesis.tex`, lines 301–331) together with the odd-prime character parity results from Section 7
(`thesis.tex`, lines 462–476) of Alexandr Beneš, *Counting extensions of imaginary quadratic fields*
(`arXiv:2109.09848v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.«arxiv-2109.09848».unitFiltrationZero_structure_quadratic_odd` (**Lemma `\label{even}`**):
  for an odd prime $\mathfrak{p}$ of a quadratic field $K$, $\mathcal{U}_{\mathfrak{p}} \cong
  \mathbb{Z}/(p^i-1)\mathbb{Z} \times \mathbb{Z}/p^a\mathbb{Z} \times \mathbb{Z}_p^d$.
* `Papers.«arxiv-2109.09848».natCard_unitFiltrationZero_hom_zmodTwo_of_notMem_two`,
  `Papers.«arxiv-2109.09848».existsUnique_nontrivial_char_of_notMem_two`,
  `Papers.«arxiv-2109.09848».localArtinConductor_eq_one_of_notMem_two`,
  `Papers.«arxiv-2109.09848».localFactor_of_notMem_two`,
  `Papers.«arxiv-2109.09848».isEvenLocalChar_nontrivial_iff_of_finrank_eq_two`, and
  `Papers.«arxiv-2109.09848».oddLocalFactor_of_liesOver_odd` (**Odd-prime characters, Lemma
  `\label{cond}`, and Section 7 odd-prime parity**): for $\mathfrak{p} \nmid 2$, there are
  exactly two quadratic characters on $\mathcal{U}_{\mathfrak{p}}$ (trivial of conductor $0$,
  nontrivial of conductor $1$), giving $g_{\mathfrak{p}}(s) = 1 + N(\mathfrak{p})^{-s}$, and the
  nontrivial character is even iff $i = 2$ or $p \equiv 1 \pmod 4$.
* `Papers.«arxiv-2109.09848».two_notMem_ramifiedPrimes_of_isTotallyComplex_of_odd_classNumber` and
  `Papers.«arxiv-2109.09848».two_notMem_ramifiedPrimes_of_not_algEquiv` (**Section 6 unramified-2
  theorem**): for an imaginary quadratic field $K$ with odd class number and $K \not\cong
  \mathbb{Q}(i), \mathbb{Q}(\sqrt{-2})$, the prime $2$ is unramified in $K$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti

/-! ### Local completions at primes of number fields and quadratic splitting -/

section LocalCompletions

variable {K : Type*} [Field K]

private lemma isMaximal_span_natCast {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

/-- If `(p : 𝓞 K) ∈ v.asIdeal` for a prime `p : ℕ`, then `v.asIdeal` lies over
`Ideal.span {(p : ℤ)}`. -/
theorem liesOver_span_natCast_of_mem {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmax := isMaximal_span_natCast hp
  have hle : Ideal.span {(p : ℤ)} ≤ v.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact hv
  exact ⟨hmax.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top hle⟩

/-- If `v.asIdeal` lies over `Ideal.span {(p : ℤ)}`, then `(p : 𝓞 K) ∈ v.asIdeal`. -/
theorem mem_of_liesOver_span_natCast {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    [hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (p : 𝓞 K) ∈ v.asIdeal := by
  have hp : (p : ℤ) ∈ v.asIdeal.under ℤ :=
    hv.over ▸ Ideal.subset_span (Set.mem_singleton (p : ℤ))
  simpa only [Ideal.mem_comap, map_natCast] using hp

variable [NumberField K]

private instance instCharZeroAdicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

/-- When `v` lies over a prime `p : ℕ`, the residue field of `v.adicCompletion K` has
characteristic `p`. -/
theorem charP_residueField_adicCompletion_of_liesOver {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    CharP 𝓀[v.adicCompletion K] p := by
  have hdvd : ringChar 𝓀[v.adicCompletion K] ∣ p :=
    (v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := p)).mpr
      (mem_of_liesOver_span_natCast (p := p) (v := v))
  have hrc : (ringChar 𝓀[v.adicCompletion K]).Prime := CharP.prime_ringChar 𝓀[v.adicCompletion K]
  exact ((Nat.dvd_prime hp).mp hdvd |>.resolve_left hrc.ne_one) ▸
    ringChar.charP 𝓀[v.adicCompletion K]

/-- When `v` lies over a prime `p : ℕ`, `TauCeti.residueChar (v.adicCompletion K) = p`. -/
theorem residueChar_adicCompletion_of_liesOver {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    TauCeti.residueChar (v.adicCompletion K) = p := by
  let _ : CharP 𝓀[v.adicCompletion K] p := charP_residueField_adicCompletion_of_liesOver hp
  exact (TauCeti.eq_residueChar_of_charP_residueField (v.adicCompletion K) p).symm

/-- When `v` lies over a prime `p : ℕ`, the residue field of `v.adicCompletion K` has
cardinality `p ^ v.asIdeal.inertiaDeg ℤ`. -/
theorem natCard_residueField_adicCompletion_eq_pow_inertiaDeg {p : ℕ} (_hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card 𝓀[v.adicCompletion K] = p ^ v.asIdeal.inertiaDeg ℤ := by
  rw [v.natCard_residueField_adicCompletion_eq_absNorm, ← Ideal.pow_inertiaDeg p v.asIdeal]

/-- At any prime `v` lying over a prime `p : ℕ`, `v.asIdeal.ramificationIdx ℤ` equals the local
normalized valuation `TauCeti.natCastValuation (v.adicCompletion K) p`. -/
theorem ramificationIdx_int_eq_natCastValuation {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    v.asIdeal.ramificationIdx ℤ =
      TauCeti.natCastValuation (v.adicCompletion K) p (Nat.cast_ne_zero.mpr hp.ne_zero) := by
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap, ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) v.asIdeal hne,
    hmap, v.natCastValuation_completion_eq_multiplicity_span p (Nat.cast_ne_zero.mpr hp.ne_zero)]

/-- At any prime `v` lying over a prime `p : ℕ`, `v.asIdeal.inertiaDeg ℤ` equals
`TauCeti.absoluteInertiaDegree (v.adicCompletion K)`. -/
theorem inertiaDeg_int_eq_absoluteInertiaDegree {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    v.asIdeal.inertiaDeg ℤ = TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
  have h1 := natCard_residueField_adicCompletion_eq_pow_inertiaDeg hp (v := v)
  have h2 : Nat.card 𝓀[v.adicCompletion K] =
      p ^ TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
    rw [TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree,
      residueChar_adicCompletion_of_liesOver hp]
  exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)

/-- Canonical `TauCeti.FinitePadicExtension (v.adicCompletion K) p` structure when `v` lies over
a prime `p : ℕ`. -/
@[instance_reducible]
def finitePadicExtensionAdicCompletion {p : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    TauCeti.FinitePadicExtension (v.adicCompletion K) p :=
  let _ : CharP 𝓀[v.adicCompletion K] p :=
    charP_residueField_adicCompletion_of_liesOver Fact.out
  TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) p

/-- Local degree formula `[K_v : ℚ_p] = e(v/p) * f(v/p)` at a prime `v` lying over `p`. -/
theorem finrank_adicCompletion_over_padic {p : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) p :=
      finitePadicExtensionAdicCompletion v
    Module.finrank ℚ_[p] (v.adicCompletion K) =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ := by
  let _ : CharP 𝓀[v.adicCompletion K] p :=
    charP_residueField_adicCompletion_of_liesOver Fact.out
  dsimp only
  have heq := TauCeti.finrank_over_padic_eq (v.adicCompletion K) p
  dsimp only at heq
  rw [Subsingleton.elim (finitePadicExtensionAdicCompletion v)
    (TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) p)]
  exact heq.trans (congrArg₂ (· * ·) (ramificationIdx_int_eq_natCastValuation Fact.out).symm
    (inertiaDeg_int_eq_absoluteInertiaDegree (p := p) Fact.out).symm)

/-- Every finite prime `v` not dividing `2` lies over `Ideal.span {(p : ℤ)}` for an odd prime
`p : ℕ`. -/
theorem exists_prime_ne_two_liesOver_of_notMem_two {v : HeightOneSpectrum (𝓞 K)}
    (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let p := TauCeti.residueChar (v.adicCompletion K)
  have hp : p.Prime := TauCeti.prime_residueChar (v.adicCompletion K)
  have hrc : ringChar 𝓀[v.adicCompletion K] = p := by
    have _ := TauCeti.charP_residueField_residueChar (v.adicCompletion K)
    exact ringChar.eq 𝓀[v.adicCompletion K] p
  have hmem : (p : 𝓞 K) ∈ v.asIdeal :=
    (v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := p)).mp (hrc ▸ dvd_rfl)
  exact ⟨p, hp, fun h ↦ hv2 (by simpa [h] using hmem), liesOver_span_natCast_of_mem hp hmem⟩

private lemma sum_ramification_inertia_over_prime (hK : Module.finrank ℚ K = 2)
    {p : ℕ} [(Ideal.span {(p : ℤ)}).IsMaximal]
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = 2 := by
  rw [Ideal.sum_ramification_inertia_eq_finrank, (IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K).symm, hK]

/-- In a quadratic number field `K`, any prime `v` over `p` satisfies `e(v/p) * f(v/p) ≤ 2`. -/
theorem ramificationIdx_mul_inertiaDeg_le_two (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 K)}
    [hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ 2 := by
  have := isMaximal_span_natCast hp
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)).fintype
  calc v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
      ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
        Finset.single_le_sum
          (f := fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
            q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨v.asIdeal, v.isPrime, hv⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
    _ = 2 := sum_ramification_inertia_over_prime hK

/-- In a quadratic number field `K`, every prime `v` over `p` has inertia degree `1` or `2`. -/
theorem inertiaDeg_eq_one_or_two_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 K)}
    [hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    v.asIdeal.inertiaDeg ℤ = 1 ∨ v.asIdeal.inertiaDeg ℤ = 2 := by
  have := isMaximal_span_natCast hp
  have he_pos : 0 < v.asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := Ideal.span {(p : ℤ)}) (q := v.asIdeal)
      (by simp [hp.ne_zero])
  have hf_pos : 0 < v.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos (R := ℤ) (q := v.asIdeal)
  have hf_le : v.asIdeal.inertiaDeg ℤ ≤ 2 :=
    le_trans (Nat.le_mul_of_pos_left _ he_pos) (ramificationIdx_mul_inertiaDeg_le_two hK hp)
  omega

/-- If `p` splits in a quadratic field `K` (`primesOver` has cardinality `2`), then every prime `v`
above `p` has `e(v/p) = 1` and `f(v/p) = 1`. -/
theorem split_ramificationIdx_inertiaDeg_eq_one (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2)
    {v : HeightOneSpectrum (𝓞 K)} [hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1 := by
  have := isMaximal_span_natCast hp
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)).fintype
  have hsum := sum_ramification_inertia_over_prime hK (p := p)
  have hcard : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = 2 := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hpos : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      1 ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := fun q ↦ by
    have := q.2.1; have := q.2.2
    exact Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := Ideal.span {(p : ℤ)})
      (q := q.1) (by simp [hp.ne_zero])) (Ideal.inertiaDeg_pos (R := ℤ) (q := q.1))
  let q₀ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  obtain ⟨q₁, hq₁⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, hcard])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀), hq₁,
    Finset.sum_singleton] at hsum
  have h0 := hpos q₀
  have h1 := hpos q₁
  have hmul : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1 := by
    change q₀.1.ramificationIdx ℤ * q₀.1.inertiaDeg ℤ = 1; omega
  exact ⟨Nat.eq_one_of_mul_eq_one_right hmul, Nat.eq_one_of_mul_eq_one_left hmul⟩

/-- If `p` does not split in a quadratic field `K` (`primesOver` has cardinality `1`), then
`e(v/p) * f(v/p) = 2` for the unique prime `v` above `p`. -/
theorem nonsplit_ramificationIdx_mul_inertiaDeg_eq_two (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime)
    (hnonsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1)
    {v : HeightOneSpectrum (𝓞 K)} [hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 := by
  have := isMaximal_span_natCast hp
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)).fintype
  have hsum := sum_ramification_inertia_over_prime hK (p := p)
  have hcard : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = 1 := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let q₀ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  have hsub : Subsingleton ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ absurd (Subsingleton.elim q q₀) hq)
    (fun h ↦ absurd (Finset.mem_univ q₀) h)] at hsum
  exact hsum

/-- A prime `p : ℕ` has at least one and at most two primes above it in a quadratic field `K`. -/
theorem ncard_primesOver_eq_one_or_two (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 ∨
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  exact NumberField.ncard_primesOver_eq_one_or_eq_two hK p

/-- Build a `HeightOneSpectrum (𝓞 K)` from an ideal in `primesOver (Ideal.span {(p : ℤ)})`. -/
theorem heightOneOfMemPrimesOver {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hmem : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = P ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : ℤ) ∈ P.under ℤ :=
      hmem.2.over ▸ Ideal.subset_span (Set.mem_singleton (p : ℤ))
    rw [hbot] at hp_mem
    exact hp.ne_zero (Int.natCast_eq_zero.mp (Int.cast_injective
      (by simpa [Ideal.mem_comap] using hp_mem : ((p : ℤ) : 𝓞 K) = ((0 : ℤ) : 𝓞 K))))
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hmem.1, hP_ne_bot⟩
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hmem.2
  exact ⟨v, rfl, mem_of_liesOver_span_natCast (p := p) (v := v)⟩

/-- If `((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1`, there is a unique
`v : HeightOneSpectrum (𝓞 K)` containing `(p : 𝓞 K)`. -/
theorem existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one {p : ℕ} (hp : p.Prime)
    (h1 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1) :
    ∃! v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp h1
  obtain ⟨v₀, hv₀_eq, hv₀_mem⟩ :=
    heightOneOfMemPrimesOver hp (by rw [hP]; exact Set.mem_singleton P)
  refine ⟨v₀, hv₀_mem, fun v hv ↦ ?_⟩
  have hmem : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    ⟨v.isPrime, liesOver_span_natCast_of_mem hp hv⟩
  rw [hP, Set.mem_singleton_iff] at hmem
  exact HeightOneSpectrum.ext (hmem.trans hv₀_eq.symm)

/-- If `((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2`, there are two distinct primes
`v₁ ≠ v₂` containing `(p : 𝓞 K)`, and every prime containing `(p : 𝓞 K)` is one of them. -/
theorem exists_two_heightOneSpectrum_of_ncard_primesOver_eq_two {p : ℕ} (hp : p.Prime)
    (h2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2) :
    ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K),
      v₁ ≠ v₂ ∧ (p : 𝓞 K) ∈ v₁.asIdeal ∧ (p : 𝓞 K) ∈ v₂.asIdeal ∧
        ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v = v₁ ∨ v = v₂ := by
  obtain ⟨P₁, P₂, hne, hP⟩ := Set.ncard_eq_two.mp h2
  obtain ⟨v₁, hv₁_eq, hv₁_mem⟩ := heightOneOfMemPrimesOver hp (hP ▸ Set.mem_insert P₁ {P₂})
  obtain ⟨v₂, hv₂_eq, hv₂_mem⟩ :=
    heightOneOfMemPrimesOver hp (hP ▸ Set.mem_insert_of_mem P₁ (Set.mem_singleton P₂))
  refine ⟨v₁, v₂, fun heq ↦ hne (hv₁_eq ▸ hv₂_eq ▸ congrArg HeightOneSpectrum.asIdeal heq),
    hv₁_mem, hv₂_mem, fun v hv ↦ ?_⟩
  have hmem : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    ⟨v.isPrime, liesOver_span_natCast_of_mem hp hv⟩
  rw [hP, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.elim (fun h ↦ Or.inl (HeightOneSpectrum.ext (h.trans hv₁_eq.symm)))
    (fun h ↦ Or.inr (HeightOneSpectrum.ext (h.trans hv₂_eq.symm)))

end LocalCompletions

/-! ### Section 6 (`\label{even}`, `\label{cond}`) & Section 7 parity at odd primes -/

section OddPrimes

variable {K : Type*} [Field K] [NumberField K]

/-- General local unit structure at any prime `v` of a number field `K` lying over `p : ℕ`. -/
theorem unitFiltrationZero_structure_of_liesOver {p : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) p :=
      finitePadicExtensionAdicCompletion v
    let i := v.asIdeal.inertiaDeg ℤ
    let d := Module.finrank ℚ_[p] (v.adicCompletion K)
    ∃ a : ℕ, Nonempty (TauCeti.unitFiltration (v.adicCompletion K) 0 ≃*
      Multiplicative (ZMod (p ^ i - 1)) × Multiplicative (ZMod (p ^ a)) ×
        Multiplicative (Fin d → ℤ_[p])) := by
  let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) p :=
    finitePadicExtensionAdicCompletion v
  obtain ⟨a, ⟨eO⟩⟩ := integerUnitsStructure (A := v.adicCompletion K) p
  rw [natCard_residueField_adicCompletion_eq_pow_inertiaDeg (p := p) Fact.out] at eO
  exact ⟨a, ⟨(TauCeti.unitFiltrationZeroEquivIntegerUnits (K := v.adicCompletion K)).trans eO⟩⟩

/-- **Section 6, Lemma `\label{even}`**: For an odd prime `v` of a quadratic field `K` lying
over `p`, `U_v ≃* ZMod (p^i - 1) × ZMod (p^a) × ℤ_p^d`, where `i ∈ {1, 2}` is the inertia
degree and `d = 1` if `p` splits and `d = 2` if `p` is inert or ramified. -/
theorem unitFiltrationZero_structure_quadratic_odd (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) p :=
      finitePadicExtensionAdicCompletion v
    let i := v.asIdeal.inertiaDeg ℤ
    let d := Module.finrank ℚ_[p] (v.adicCompletion K)
    (i = 1 ∨ i = 2) ∧
      (d = if ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 then 1 else 2) ∧
      ∃ a : ℕ, Nonempty (TauCeti.unitFiltration (v.adicCompletion K) 0 ≃*
        Multiplicative (ZMod (p ^ i - 1)) × Multiplicative (ZMod (p ^ a)) ×
          Multiplicative (Fin d → ℤ_[p])) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) p :=
    finitePadicExtensionAdicCompletion v
  have hi := inertiaDeg_eq_one_or_two_of_finrank_eq_two hK hp (v := v)
  have hd_if : Module.finrank ℚ_[p] (v.adicCompletion K) =
      if ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 then 1 else 2 := by
    rw [finrank_adicCompletion_over_padic v]
    rcases ncard_primesOver_eq_one_or_two hK hp with h1 | h2
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK hp h1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      obtain ⟨he, hf⟩ := split_ramificationIdx_inertiaDeg_eq_one hK hp h2 (v := v)
      rw [he, hf, mul_one]
  exact ⟨hi, hd_if, unitFiltrationZero_structure_of_liesOver v⟩

private lemma valuation_eq_one_of_pow_eq_one {A : Type*} [Field A] [ValuativeRel A]
    {n : ℕ} (hn : n ≠ 0) {x : Aˣ} (hx : ValuativeRel.valuation A ((x ^ n : Aˣ) : A) = 1) :
    ValuativeRel.valuation A (x : A) = 1 := by
  have hpow : ValuativeRel.valuation A (x : A) ^ n = 1 := by
    simpa only [Units.val_pow_eq_pow_val, map_pow] using hx
  rcases lt_trichotomy (ValuativeRel.valuation A (x : A)) 1 with hlt | heq | hgt
  · exact False.elim ((pow_lt_one₀ zero_le hlt hn).ne hpow)
  · exact heq
  · exact False.elim ((one_lt_pow₀ hgt hn).ne' hpow)

/-- Every element `z : Multiplicative (ZMod 2)` satisfies `z ^ 2 = 1`. -/
theorem mul_zmod_two_sq_eq_one (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  rw [← ofAdd_nsmul]
  have h2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
  rw [h2 a, ofAdd_zero]

/-- If `U_A^(k)` is contained in squares of `Aˣ`, every quadratic character vanishes on
`U_A^(k)`. -/
theorem ker_of_unitFiltration_le_powTwo {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] {k : ℕ}
    (hle : TauCeti.unitFiltration A k ≤ (powMonoidHom 2 : Aˣ →* Aˣ).range)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) {u : Aˣ}
    (hu : u ∈ TauCeti.unitFiltration A k) :
    χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le k) hu⟩ = 1 := by
  obtain ⟨x, hx⟩ := hle hu
  have hu0 : u ∈ TauCeti.unitFiltration A 0 := TauCeti.unitFiltration_antitone (Nat.zero_le k) hu
  have hval : ValuativeRel.valuation A (((x ^ 2 : Aˣ) : A)) = 1 := by
    simpa only [powMonoidHom_apply] using
      (congrArg (fun z : Aˣ ↦ ValuativeRel.valuation A (z : A)) hx).trans
        ((TauCeti.mem_unitFiltration_zero u).mp hu0)
  have hx0 : x ∈ TauCeti.unitFiltration A 0 :=
    (TauCeti.mem_unitFiltration_zero x).mpr (valuation_eq_one_of_pow_eq_one two_ne_zero hval)
  have hsub : (⟨u, hu0⟩ : TauCeti.unitFiltration A 0) =
      (⟨x, hx0⟩ : TauCeti.unitFiltration A 0) ^ 2 :=
    Subtype.ext (by simpa only [SubgroupClass.coe_pow, powMonoidHom_apply] using hx.symm)
  rw [hsub, map_pow]
  exact mul_zmod_two_sq_eq_one _

/-- If `U_A^(k)` is contained in squares of `Aˣ`, then `localArtinConductor χ ≤ k`. -/
theorem localArtinConductor_le_of_unitFiltration_le_powTwo {A : Type*} [Field A]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A] {k : ℕ}
    (hle : TauCeti.unitFiltration A k ≤ (powMonoidHom 2 : Aˣ →* Aˣ).range)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ ≤ k :=
  (localArtinConductor_le_iff_of_exists
    ⟨k, fun _ hu ↦ ker_of_unitFiltration_le_powTwo hle χ hu⟩ k).mpr
    fun _ hu ↦ ker_of_unitFiltration_le_powTwo hle χ hu

private def zmodPowTwoHomEquiv (N : ℕ) (hN : Even N) (hN0 : N ≠ 0) :
    (Multiplicative (ZMod N) →* Multiplicative (ZMod 2)) ≃ ZMod 2 :=
  let _ : NeZero N := ⟨hN0⟩
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
  { toFun := fun f ↦ Multiplicative.toAdd (f (Multiplicative.ofAdd 1))
    invFun := fun c ↦ AddMonoidHom.toMultiplicative
      { toFun := fun x ↦ ZMod.castHom h2N (ZMod 2) x * c
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [map_add, add_mul] }
    left_inv := fun f ↦ by
      ext x
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective a
      have hf : Multiplicative.ofAdd (m : ZMod N) = (Multiplicative.ofAdd (1 : ZMod N)) ^ m := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      change ZMod.castHom h2N (ZMod 2) (m : ZMod N) *
          Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) =
        Multiplicative.toAdd (f (Multiplicative.ofAdd (m : ZMod N)))
      rw [map_natCast, hf, map_pow, toAdd_pow, nsmul_eq_mul]
    right_inv := fun c ↦ by
      change ZMod.castHom h2N (ZMod 2) (1 : ZMod N) * c = c
      rw [map_one, one_mul] }

/-- For a non-archimedean local field `A` in which `2` is a unit of `𝒪[A]`, every quadratic
character `χ : U_A →* ZMod 2` vanishes on `U_A^(1)`. -/
theorem unitFiltration_one_le_ker_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A]))
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) {u : Aˣ}
    (hu : u ∈ TauCeti.unitFiltration A 1) :
    χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le 1) hu⟩ = 1 :=
  ker_of_unitFiltration_le_powTwo (TauCeti.unitFiltration_one_le_range_powMonoidHom_of_isUnit h2)
    χ hu

/-- For `A` with `IsUnit (2 : 𝒪[A])`, every character `χ : U_A →* ZMod 2` has conductor `≤ 1`. -/
theorem localArtinConductor_le_one_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A]))
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ ≤ 1 :=
  localArtinConductor_le_of_unitFiltration_le_powTwo
    (TauCeti.unitFiltration_one_le_range_powMonoidHom_of_isUnit h2) χ

/-- For `A` with `IsUnit (2 : 𝒪[A])`, `localArtinConductor χ = 0 ↔ χ = 1`. -/
theorem localArtinConductor_eq_zero_iff_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A]))
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ = 0 ↔ χ = 1 := by
  rw [← Nat.le_zero, localArtinConductor_le_iff_of_exists ⟨1, fun _ hu ↦
    unitFiltration_one_le_ker_of_isUnit_two h2 χ hu⟩ 0]
  exact ⟨fun h ↦ by ext x; exact h x.1 x.2, fun h _ _ ↦ by rw [h]; rfl⟩

private def unitFiltrationZeroToResidueUnits (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] :
    TauCeti.unitFiltration A 0 →* 𝓀[A]ˣ :=
  TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits.toMonoidHom.comp
    (QuotientGroup.mk' ((TauCeti.unitFiltration A 1).subgroupOf (TauCeti.unitFiltration A 0)))

private lemma surjective_unitFiltrationZeroToResidueUnits (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] :
    Function.Surjective (unitFiltrationZeroToResidueUnits A) :=
  TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits.surjective.comp
    (QuotientGroup.mk'_surjective _)

private lemma ker_unitFiltrationZeroToResidueUnits (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] :
    (unitFiltrationZeroToResidueUnits A).ker =
      (TauCeti.unitFiltration A 1).subgroupOf (TauCeti.unitFiltration A 0) := by
  ext u
  rw [MonoidHom.mem_ker, unitFiltrationZeroToResidueUnits, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _
      TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits.injective,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- Image of `negOneLocalUnit A` in `𝒪[A]ˣ` is `-1`. -/
theorem unitFiltrationZeroToIntegerUnits_negOne (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] :
    TauCeti.unitFiltrationToIntegerUnits 0 (negOneLocalUnit A) = (-1 : 𝒪[A]ˣ) := by
  apply Units.ext; apply Subtype.coe_injective
  change (((TauCeti.unitFiltrationToIntegerUnits 0 (negOneLocalUnit A) : 𝒪[A]ˣ) : 𝒪[A]) : A) =
    (((-1 : 𝒪[A]ˣ) : 𝒪[A]) : A)
  rw [TauCeti.coe_unitFiltrationToIntegerUnits, coe_negOneLocalUnit]; simp

private lemma unitFiltrationZeroToResidueUnits_negOne (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] :
    unitFiltrationZeroToResidueUnits A (negOneLocalUnit A) = -1 := by
  apply Units.ext
  change ((TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits
    (QuotientGroup.mk (negOneLocalUnit A)) : 𝓀[A]ˣ) : 𝓀[A]) = (-1 : 𝓀[A])
  rw [TauCeti.coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
    unitFiltrationZeroToIntegerUnits_negOne, Units.val_neg, Units.val_one, map_neg, map_one]

private def residueUnitsHomEquivOfIsUnitTwo (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A])) :
    (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) ≃
      (𝓀[A]ˣ →* Multiplicative (ZMod 2)) :=
  let eQ := QuotientGroup.quotientKerEquivOfSurjective (unitFiltrationZeroToResidueUnits A)
    (surjective_unitFiltrationZeroToResidueUnits A)
  { toFun := fun χ ↦
      (QuotientGroup.lift _ χ (by
        rw [ker_unitFiltrationZeroToResidueUnits]
        exact fun x hx ↦ unitFiltration_one_le_ker_of_isUnit_two h2 χ hx)).comp
        eQ.symm.toMonoidHom
    invFun := fun ψ ↦ ψ.comp (unitFiltrationZeroToResidueUnits A)
    left_inv := fun χ ↦ by
      ext u; dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [show eQ.symm (unitFiltrationZeroToResidueUnits A u) = QuotientGroup.mk u from
        eQ.injective (by rw [eQ.apply_symm_apply]; rfl), QuotientGroup.lift_mk]
    right_inv := fun ψ ↦ by
      ext x; obtain ⟨u, rfl⟩ := surjective_unitFiltrationZeroToResidueUnits A x
      dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [show eQ.symm (unitFiltrationZeroToResidueUnits A u) = QuotientGroup.mk u from
        eQ.injective (by rw [eQ.apply_symm_apply]; rfl), QuotientGroup.lift_mk]; rfl }

private lemma two_ne_zero_residue_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A])) :
    (2 : 𝓀[A]) ≠ 0 := by
  simpa only [map_ofNat] using (h2.map (IsLocalRing.residue 𝒪[A])).ne_zero

private lemma even_natCard_residueField_units_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A])) :
    Even (Nat.card 𝓀[A]ˣ) ∧ 0 < Nat.card 𝓀[A]ˣ := by
  have h2k := two_ne_zero_residue_of_isUnit_two h2
  have hrc2 : ringChar 𝓀[A] ≠ 2 := fun h ↦ h2k (by simpa [h] using ringChar.spec 𝓀[A] 2)
  let _ := Fintype.ofFinite 𝓀[A]
  have _ : CharP 𝓀[A] (ringChar 𝓀[A]) := ringChar.charP 𝓀[A]
  obtain ⟨k, _, hk⟩ := FiniteField.card 𝓀[A] (ringChar 𝓀[A])
  have hcard_eq : Nat.card 𝓀[A] = (ringChar 𝓀[A]) ^ (k : ℕ) := by
    simpa [Nat.card_eq_fintype_card] using hk
  have hprime : (ringChar 𝓀[A]).Prime := CharP.prime_ringChar 𝓀[A]
  have hodd_card : Odd (Nat.card 𝓀[A]) := hcard_eq ▸ (hprime.odd_of_ne_two hrc2).pow
  have h3 : 3 ≤ Nat.card 𝓀[A] := by
    calc 3 ≤ ringChar 𝓀[A] := by have := hprime.two_le; omega
      _ = (ringChar 𝓀[A]) ^ 1 := (pow_one _).symm
      _ ≤ (ringChar 𝓀[A]) ^ (k : ℕ) := Nat.pow_le_pow_right hprime.pos k.pos
      _ = Nat.card 𝓀[A] := hcard_eq.symm
  rw [Nat.card_units]
  rcases hodd_card with ⟨m, hm⟩
  exact ⟨⟨m, by omega⟩, by omega⟩

/-- When `IsUnit (2 : 𝒪[A])`, there are exactly `2` homomorphisms
`TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)`. -/
theorem natCard_unitFiltrationZero_hom_zmodTwo_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A])) :
    Nat.card (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) = 2 := by
  obtain ⟨heven, hpos⟩ := even_natCard_residueField_units_of_isUnit_two h2
  let e1 := residueUnitsHomEquivOfIsUnitTwo A h2
  let e2 : (𝓀[A]ˣ →* Multiplicative (ZMod 2)) ≃
      (Multiplicative (ZMod (Nat.card 𝓀[A]ˣ)) →* Multiplicative (ZMod 2)) :=
    ((zmodCyclicMulEquiv (inferInstance : IsCyclic 𝓀[A]ˣ)).monoidHomCongrLeft).symm.toEquiv
  rw [Nat.card_congr (e1.trans (e2.trans (zmodPowTwoHomEquiv (Nat.card 𝓀[A]ˣ) heven hpos.ne'))),
    Nat.card_zmod]

/-- When `IsUnit (2 : 𝒪[A])`, there is a unique nontrivial quadratic character on `U_A`. -/
theorem existsUnique_nontrivial_char_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A])) :
    ∃! χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2), χ ≠ 1 := by
  classical
  have hcard := natCard_unitFiltrationZero_hom_zmodTwo_of_isUnit_two h2
  have _ : Finite (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2))
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨χ₀, hχ₀⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem
      (Finset.mem_univ (1 : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2))),
      Finset.card_univ, hcard])
  refine ⟨χ₀, (Finset.mem_erase.mp (hχ₀ ▸ Finset.mem_singleton_self _)).1, fun χ hχ ↦ ?_⟩
  have hmem : χ ∈ Finset.univ.erase (1 : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :=
    Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ _⟩
  rw [hχ₀, Finset.mem_singleton] at hmem; exact hmem

/-- **Parity criterion at odd residue characteristic**: for `IsUnit (2 : 𝒪[A])`, the nontrivial
quadratic character `χ : U_A →* ZMod 2` is even iff `4 ∣ Nat.card 𝓀[A] - 1`. -/
theorem isEvenLocalChar_iff_four_dvd_of_isUnit_two {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A]))
    {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) :
    IsEvenLocalChar χ ↔ 4 ∣ Nat.card 𝓀[A] - 1 := by
  obtain ⟨heven, hpos⟩ := even_natCard_residueField_units_of_isUnit_two h2
  let N := Nat.card 𝓀[A]ˣ
  have h2N : 2 ∣ N := even_iff_two_dvd.mp heven
  have _ : NeZero N := ⟨hpos.ne'⟩
  let eC : Multiplicative (ZMod N) ≃* 𝓀[A]ˣ := zmodCyclicMulEquiv (inferInstance : IsCyclic 𝓀[A]ˣ)
  let e1 := residueUnitsHomEquivOfIsUnitTwo A h2
  let e2 : (𝓀[A]ˣ →* Multiplicative (ZMod 2)) ≃
      (Multiplicative (ZMod N) →* Multiplicative (ZMod 2)) :=
    eC.monoidHomCongrLeft.symm.toEquiv
  let e3 := zmodPowTwoHomEquiv N heven hpos.ne'
  let ψ : 𝓀[A]ˣ →* Multiplicative (ZMod 2) := e1 χ
  have hχ_eq : χ = ψ.comp (unitFiltrationZeroToResidueUnits A) := (e1.symm_apply_apply χ).symm
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ hχ (by rw [hχ_eq, h1, MonoidHom.one_comp])
  have hc_ne : e3 (e2 ψ) ≠ 0 := fun hc0 ↦ hψ_ne <| by
    have he3_one : e3 1 = 0 := by simp [e3, zmodPowTwoHomEquiv]
    have h1 : e2 ψ = 1 := e3.injective (hc0.trans he3_one.symm)
    ext y; simpa [e2] using DFunLike.congr_fun h1 (eC.symm y)
  have hc_eq : e3 (e2 ψ) = (1 : ZMod 2) :=
    (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _ |>.resolve_left hc_ne
  have he2_eq : ∀ a : ZMod N,
      ψ (eC (Multiplicative.ofAdd a)) = Multiplicative.ofAdd (ZMod.castHom h2N (ZMod 2) a) := by
    intro a
    have hcomp : e2 ψ = e3.symm 1 := e3.injective (hc_eq.trans (e3.apply_symm_apply 1).symm)
    simpa [e2, e3, zmodPowTwoHomEquiv] using DFunLike.congr_fun hcomp (Multiplicative.ofAdd a)
  let a₀ : ZMod N := Multiplicative.toAdd (eC.symm (-1 : 𝓀[A]ˣ))
  have ha₀_eq : eC (Multiplicative.ofAdd a₀) = -1 := by simp [a₀]
  have hm1_ne : (-1 : 𝓀[A]ˣ) ≠ 1 := fun h ↦ two_ne_zero_residue_of_isUnit_two h2
    (by have h' : (-1 : 𝓀[A]) = 1 := congrArg Units.val h; linear_combination -h')
  have ha₀_ne : a₀ ≠ 0 := fun h ↦ hm1_ne (by rw [← ha₀_eq, h, ofAdd_zero, map_one])
  have h2a₀ : (2 : ℕ) • a₀ = 0 := by
    apply Multiplicative.ofAdd.injective; apply eC.injective
    rw [ofAdd_nsmul, map_pow, ha₀_eq, ofAdd_zero, map_one]; ext; simp
  have ha₀_pos : 0 < a₀.val :=
    Nat.pos_of_ne_zero fun h ↦ ha₀_ne (by rw [← ZMod.natCast_zmod_val a₀, h, Nat.cast_zero])
  have ha₀_lt : a₀.val < N := ZMod.val_lt a₀
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 * a₀.val) N).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h2a₀])
  have hq1 : q = 1 := by nlinarith
  have ha₀_val : N = 2 * a₀.val := by rw [hq, hq1, mul_one]
  rw [isEvenLocalChar_iff, hχ_eq, MonoidHom.comp_apply, unitFiltrationZeroToResidueUnits_negOne,
    ← ha₀_eq, he2_eq a₀]
  have hcast_eq : (ZMod.castHom h2N (ZMod 2) a₀ = 0) ↔ 2 ∣ a₀.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a₀]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  calc (Multiplicative.ofAdd (ZMod.castHom h2N (ZMod 2) a₀) = 1)
      ↔ ZMod.castHom h2N (ZMod 2) a₀ = 0 := by simp [← ofAdd_zero]
    _ ↔ 2 ∣ a₀.val := hcast_eq
    _ ↔ 4 ∣ N := ⟨fun ⟨t, ht⟩ ↦ ⟨t, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t, by omega⟩⟩
    _ ↔ 4 ∣ Nat.card 𝓀[A] - 1 := by dsimp only [N]; rw [Nat.card_units]

/-- At any prime `v` not above `2` (`(2 : 𝓞 K) ∉ v.asIdeal`), there are exactly `2` quadratic
characters on `U_v`. -/
theorem natCard_unitFiltrationZero_hom_zmodTwo_of_notMem_two
    {v : HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) = 2 :=
  natCard_unitFiltrationZero_hom_zmodTwo_of_isUnit_two
    ((v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr hv2)

/-- At any prime `v` not above `2`, there is a unique nontrivial quadratic character on `U_v`. -/
theorem existsUnique_nontrivial_char_of_notMem_two
    {v : HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃! χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2), χ ≠ 1 :=
  existsUnique_nontrivial_char_of_isUnit_two
    ((v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr hv2)

/-- **Section 6, Lemma `\label{cond}`**: At any prime `v` not above `2`, the trivial character on
`U_v` has conductor `0` and any nontrivial quadratic character has conductor `1`. -/
theorem localArtinConductor_eq_one_of_notMem_two
    {v : HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) :
    localArtinConductor χ = 1 := by
  have h2 := (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr hv2
  have hle := localArtinConductor_le_one_of_isUnit_two h2 χ
  have hne : localArtinConductor χ ≠ 0 :=
    fun h0 ↦ hχ ((localArtinConductor_eq_zero_iff_of_isUnit_two h2 χ).mp h0)
  omega

private lemma finset_univ_pair_of_existsUnique {α : Type*} [DecidableEq α] [Fintype α] [One α]
    {x₀ : α} (huniq : ∀ x : α, x ≠ 1 → x = x₀) : (Finset.univ : Finset α) = {1, x₀} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact eq_or_ne x 1 |>.imp_right (huniq x)

/-- Local Euler factor `g_v(s) = 1 + N(v)^{-s}` for any prime `v` not above `2`. -/
theorem localFactor_of_notMem_two {v : HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (s : ℂ) :
    localFactor v s = 1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  classical
  have _ : Finite (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by
      rw [natCard_unitFiltrationZero_hom_zmodTwo_of_notMem_two hv2]; decide)
  let _ := Fintype.ofFinite
    (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
  obtain ⟨χ₁, hχ₁_ne, hχ₁_uniq⟩ := existsUnique_nontrivial_char_of_notMem_two hv2
  rw [localFactor_def, finsum_eq_sum_of_fintype, finset_univ_pair_of_existsUnique hχ₁_uniq,
    Finset.sum_pair hχ₁_ne.symm, localArtinConductor_one,
    localArtinConductor_eq_one_of_notMem_two hv2 hχ₁_ne]
  simp

omit [NumberField K] in
private lemma notMem_two_of_liesOver_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2mem
  have hle : Ideal.span {(2 : ℤ)} ≤ v.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_ofNat]; exact h2mem
  have heq := (isMaximal_span_natCast Nat.prime_two).eq_of_le
    (Ideal.IsPrime.under ℤ v.asIdeal).ne_top hle
  have hp_mem : (p : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    change (p : ℤ) ∈ Ideal.span {((2 : ℕ) : ℤ)}
    rw [heq, Ideal.mem_comap, map_natCast]
    exact mem_of_liesOver_span_natCast (p := p) (v := v)
  rw [Ideal.mem_span_singleton] at hp_mem
  exact hp2 ((Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp hp_mem) |>.resolve_left
    (by decide)).symm

/-- **Section 7 parity at odd primes**: In a quadratic field `K`, for `v` lying over an odd prime
`p`, the nontrivial quadratic character `χ ≠ 1` on `U_v` is even iff `f(v/p) = 2 ∨ p % 4 = 1`. -/
theorem isEvenLocalChar_nontrivial_iff_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {v : HeightOneSpectrum (𝓞 K)}
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) :
    IsEvenLocalChar χ ↔ v.asIdeal.inertiaDeg ℤ = 2 ∨ p % 4 = 1 := by
  have h2u := (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr
    (notMem_two_of_liesOver_odd hp hp2)
  rw [isEvenLocalChar_iff_four_dvd_of_isUnit_two h2u hχ,
    natCard_residueField_adicCompletion_eq_pow_inertiaDeg hp]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  rcases inertiaDeg_eq_one_or_two_of_finrank_eq_two hK hp (v := v) with hf | hf
  · rw [hf, pow_one]
    exact ⟨fun ⟨t, ht⟩ ↦ Or.inr (by omega),
      fun h ↦ ⟨p / 4, by rcases h with h | h <;> omega⟩⟩
  · rw [hf]
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨k * (k + 1), ?_⟩⟩
    rw [hk]; zify [show 1 ≤ (2 * k + 1) ^ 2 by nlinarith]; ring

/-- **Section 7 parity at odd primes (odd character form)**:
`¬ IsEvenLocalChar χ ↔ f(v/p) = 1 ∧ p % 4 = 3`. -/
theorem not_isEvenLocalChar_nontrivial_iff_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {v : HeightOneSpectrum (𝓞 K)}
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1) :
    ¬ IsEvenLocalChar χ ↔ v.asIdeal.inertiaDeg ℤ = 1 ∧ p % 4 = 3 := by
  rw [isEvenLocalChar_nontrivial_iff_of_finrank_eq_two hK hp hp2 hχ]
  have hi := inertiaDeg_eq_one_or_two_of_finrank_eq_two hK hp (v := v)
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  rcases hi with h1 | h2 <;> omega

/-- Parity sign of an even local character is `1`. -/
theorem localCharParitySign_eq_one_of_isEven {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)} (h : IsEvenLocalChar χ) :
    localCharParitySign χ = 1 := by
  rw [localCharParitySign_def, quadSignHom_apply, (isEvenLocalChar_iff χ).mp h]; simp

/-- Parity sign of a non-even (odd) local character is `-1`. -/
theorem localCharParitySign_eq_neg_one_of_not_isEven {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)} (h : ¬ IsEvenLocalChar χ) :
    localCharParitySign χ = -1 := by
  rw [localCharParitySign_def, quadSignHom_apply,
    ite_eq_right_iff.mpr (fun he ↦ absurd ((isEvenLocalChar_iff χ).mpr he) h)]; simp

/-- Parity sign expressed as `if p then 1 else -1` for an equivalent decidable condition `p`. -/
theorem localCharParitySign_eq_ite {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)}
    {p : Prop} [Decidable p] (hp : IsEvenLocalChar χ ↔ p) :
    localCharParitySign χ = if p then 1 else -1 := by
  by_cases h : p
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), localCharParitySign_eq_one_of_isEven (hp.mpr h)]
  · rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h),
      localCharParitySign_eq_neg_one_of_not_isEven (fun he ↦ h (hp.mp he))]

/-- Signed local Euler factor `g_-(s)_v` at a prime `v` lying over an odd prime `p`. -/
theorem oddLocalFactor_of_liesOver_odd (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {v : HeightOneSpectrum (𝓞 K)}
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (s : ℂ) :
    oddLocalFactor v s =
      if v.asIdeal.inertiaDeg ℤ = 2 ∨ p % 4 = 1 then
        1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
      else
        1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  classical
  have hv2 : (2 : 𝓞 K) ∉ v.asIdeal := notMem_two_of_liesOver_odd hp hp2
  have _ : Finite (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by
      rw [natCard_unitFiltrationZero_hom_zmodTwo_of_notMem_two hv2]; decide)
  let _ := Fintype.ofFinite
    (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
  obtain ⟨χ₁, hχ₁_ne, hχ₁_uniq⟩ := existsUnique_nontrivial_char_of_notMem_two hv2
  rw [oddLocalFactor_def, finsum_eq_sum_of_fintype, finset_univ_pair_of_existsUnique hχ₁_uniq,
    Finset.sum_pair hχ₁_ne.symm, localArtinConductor_one,
    localArtinConductor_eq_one_of_notMem_two hv2 hχ₁_ne,
    localCharParitySign_eq_one_of_isEven ((isEvenLocalChar_iff _).mpr rfl)]
  simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one, Nat.cast_one,
    neg_one_mul]
  by_cases hev : IsEvenLocalChar χ₁
  · have hc := (isEvenLocalChar_nontrivial_iff_of_finrank_eq_two hK hp hp2 hχ₁_ne).mp hev
    rw [localCharParitySign_eq_one_of_isEven hev, ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]; ring
  · have hc : ¬ (v.asIdeal.inertiaDeg ℤ = 2 ∨ p % 4 = 1) := fun h ↦
      hev ((isEvenLocalChar_nontrivial_iff_of_finrank_eq_two hK hp hp2 hχ₁_ne).mpr h)
    rw [localCharParitySign_eq_neg_one_of_not_isEven hev,
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn hc)]; ring

end OddPrimes

/-! ### Section 6: Unramifiedness of $2$ in imaginary quadratic fields of odd class number -/

section UnramifiedTwo

/-- **Section 6, Unramified-2 Theorem**: If `K` is an imaginary quadratic number field with odd
class number and `discr K ≠ -4`, `discr K ≠ -8`, then `2` is unramified in `K`. -/
theorem two_notMem_ramifiedPrimes_of_isTotallyComplex_of_odd_classNumber
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hodd : Odd (NumberField.classNumber K))
    (h4 : NumberField.discr K ≠ -4) (h8 : NumberField.discr K ≠ -8) :
    2 ∉ NumberField.ramifiedPrimes K := by
  obtain ⟨θ, d, hmin, hgen, hsf, hd⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have htwo_dvd := ClassGroup.two_pow_twoRank_dvd_card (𝓞 K)
  rw [Nat.card_eq_fintype_card] at htwo_dvd
  have htwoRank : ClassGroup.twoRank (𝓞 K) = 0 := by
    by_contra hne
    have h2 : 2 ∣ NumberField.classNumber K := dvd_trans (dvd_pow_self 2 hne) htwo_dvd
    obtain ⟨m, hm⟩ := hodd; omega
  have hcard_eq := TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hd
  rw [htwoRank] at hcard_eq
  intro h2mem
  have hpos := (Set.ncard_pos (NumberField.finite_ramifiedPrimes (K := K))).mpr ⟨2, h2mem⟩
  obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp (show (NumberField.ramifiedPrimes K).ncard = 1 by omega)
  have hq2 : ramifiedPrimes K = {2} := by
    have : 2 = q := Set.mem_singleton_iff.mp (hq ▸ h2mem)
    exact this ▸ hq
  have hd_pf : ∀ p ∈ d.natAbs.primeFactors, p = 2 := fun p hp ↦ Set.mem_singleton_iff.mp
    (hq2 ▸ TauCeti.Multiquadratic.mem_ramifiedPrimes_of_mem_primeFactors hmin hgen hsf hp)
  have hd_le2 : d.natAbs ≤ 2 := by
    have hprod := Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hsf)
    by_cases h2in : 2 ∈ d.natAbs.primeFactors
    · have heq : d.natAbs.primeFactors = {2} := Finset.Subset.antisymm
        (fun p hp ↦ Finset.mem_singleton.mpr (hd_pf p hp)) (Finset.singleton_subset_iff.mpr h2in)
      rw [← hprod, heq, Finset.prod_singleton]
    · have hemp : d.natAbs.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun p hp ↦ h2in (hd_pf p hp ▸ hp)
      rw [← hprod, hemp, Finset.prod_empty]; decide
  have hdiscr_eq := TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
  rcases (by omega : d = -1 ∨ d = -2) with rfl | rfl
  · exact h4 (by rw [hdiscr_eq, TauCeti.Multiquadratic.fundamentalDiscriminant_def]; norm_num)
  · exact h8 (by rw [hdiscr_eq, TauCeti.Multiquadratic.fundamentalDiscriminant_def]; norm_num)

/-- Under the hypotheses above, `Ideal.span {(2 : ℤ)}` is unramified in `𝓞 K`. -/
theorem isUnramifiedIn_two_of_isTotallyComplex_of_odd_classNumber
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hodd : Odd (NumberField.classNumber K))
    (h4 : NumberField.discr K ≠ -4) (h8 : NumberField.discr K ≠ -8) :
    Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) := by
  have h2 := two_notMem_ramifiedPrimes_of_isTotallyComplex_of_odd_classNumber K hK hodd h4 h8
  rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at h2
  exact h2 Nat.prime_two

/-- Under the hypotheses above, every prime `v` of `𝓞 K` above `2` has ramification index `1`. -/
theorem ramificationIdx_two_eq_one_of_isTotallyComplex_of_odd_classNumber
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hodd : Odd (NumberField.classNumber K))
    (h4 : NumberField.discr K ≠ -4) (h8 : NumberField.discr K ≠ -8)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    v.asIdeal.ramificationIdx ℤ = 1 := by
  have hunram := isUnramifiedIn_two_of_isTotallyComplex_of_odd_classNumber K hK hodd h4 h8
  have hv_lies := liesOver_span_natCast_of_mem Nat.prime_two hv
  have := isMaximal_span_natCast Nat.prime_two
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := hunram v.asIdeal v.isPrime hv_lies
  exact Ideal.ramificationIdx_eq_one (R := ℤ) v.asIdeal

/-- Version of the unramified-2 theorem phrased directly as `K ≇ ℚ(i), ℚ(√-2)` (`thesis.tex`,
line 325). -/
theorem two_notMem_ramifiedPrimes_of_not_algEquiv
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hodd : Odd (NumberField.classNumber K))
    (hQi : IsEmpty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))
    (hQ2 : IsEmpty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ ((-2 : ℤ) : ℚ) 0)) :
    2 ∉ NumberField.ramifiedPrimes K := by
  obtain ⟨θ, d, hmin, hgen, hsf, _⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have hdisc := TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
  have h4 : NumberField.discr K ≠ -4 := fun hd4 ↦ by
    have hd_val : d = -1 := by
      rw [hd4, TauCeti.Multiquadratic.fundamentalDiscriminant_def] at hdisc
      split_ifs at hdisc <;> omega
    exact hQi.false (NumberField.nonempty_algEquiv_quadraticAlgebra hK (hd_val ▸ hmin)).some
  have h8 : NumberField.discr K ≠ -8 := fun hd8 ↦ by
    have hd_val : d = -2 := by
      rw [hd8, TauCeti.Multiquadratic.fundamentalDiscriminant_def] at hdisc
      split_ifs at hdisc <;> omega
    exact hQ2.false (NumberField.nonempty_algEquiv_quadraticAlgebra hK (hd_val ▸ hmin)).some
  exact two_notMem_ramifiedPrimes_of_isTotallyComplex_of_odd_classNumber K hK hodd h4 h8

end UnramifiedTwo

end Papers.arxiv_2109_09848
