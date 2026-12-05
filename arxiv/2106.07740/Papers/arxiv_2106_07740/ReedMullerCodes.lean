module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Papers.arxiv_2106_07740.MagicCodes
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational-Basis Formula and Reed–Muller Magic Code States

This module formalizes Eqs. (287)–(292) of Qassim–Pashayan–Gosset (2021),
`main.tex` lines 286–292:

* Exact computational-basis Fourier formula `|L̂⟩ = 2^{-(m-k)/2} ∑_{y ∈ L^⊥} e^{iπ|y|/4} |y⟩`
  (Eq. (287)) and stabilizer-state criterion when every dual codeword weight is divisible by `8`.
* Binary Reed–Muller Euclidean duality `R_{a,b}^⊥ = R_{b-a-1,b}` on
  `Cslib.Code.reedMuller (ZMod 2) b a`.
* Ax's weight divisibility theorem for binary Reed–Muller codes (`q * r < b → 2^q ∣ |f|`) and
  the stabilizer-state criterion when `⌈b / (b - a - 1)⌉ ≥ 4`.
* Self-duality of `R_{1,3}`, decomposition Eq. (290), and exact rank `χ(R̂_{1,3}) = 2` (Eq. (292)).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_rm (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sqrt_two_pow_rm (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-! ### 3. Computational-basis Fourier formula (Eq. (287)) & Reed–Muller codes -/

section ReedMullerExamples

/-- **Eq. (287)** (`main.tex:287`): exact computational-basis expansion of `|L̂⟩`:
`|L̂⟩ = 2^{-(m - k)/2} ∑_{y ∈ L^⊥} e^{iπ |y| / 4} |y⟩`. -/
theorem magicCodeState_apply {ι : Type*} [Fintype ι]
    (L : TauCeti.LinearCode (ZMod 2) ι) (y : ι → ZMod 2) :
    (magicCodeState L).ofLp y =
      @ite ℂ (y ∈ L.euclideanDual) (Classical.propDecidable _)
        (((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L.euclideanDual) : ℂ)⁻¹) *
          Complex.exp (Complex.I * Real.pi * (hammingNorm y : ℂ) / 4))
        0 := by
  classical
  let m := Fintype.card ι
  let k := Module.finrank (ZMod 2) L
  let d := Module.finrank (ZMod 2) L.euclideanDual
  have hkd : k + d = m := Submodule.finrank_add_finrank_euclideanDual L
  rw [magicCodeState_eq, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ x : ι → ZMod 2,
      (magicBasisState x).ofLp y =
        ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) *
          Complex.exp (Complex.I * Real.pi * (hammingNorm y : ℂ) / 4) *
          (-1 : ℂ) ^ (x ⬝ᵥ y).val := fun x ↦ by
    rw [magicBasisState_apply]
    have hfac : ∀ i : ι,
        (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i) =
          ((Real.sqrt 2 : ℂ)⁻¹) *
            Complex.exp (Complex.I * Real.pi / 4) ^ (y i).val *
            (-1 : ℂ) ^ (x i * y i).val := fun i ↦ by
      rcases zmod2_cases_rm (x i) with hx | hx <;> rcases zmod2_cases_rm (y i) with hy | hy <;>
        simp [hx, hy, magicT_eq, magicTPerp_eq, ZMod.val_one]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have h1 : ((Real.sqrt 2 : ℂ)⁻¹) ^ m = ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) := by
      rw [inv_pow, ← Complex.ofReal_pow, ← sqrt_two_pow_rm]
    have h2 : (∏ i : ι, Complex.exp (Complex.I * Real.pi / 4) ^ (y i).val) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm y : ℂ) / 4) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Complex.exp_nat_mul]
      have hsum_w : (∑ i : ι, (y i).val) = hammingNorm y := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ y i ≠ 0)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ y i ≠ 0), (y i).val = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := not_not.mp (Finset.mem_filter.mp hi).2; simp [this]
        have h1' : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ y i ≠ 0), (y i).val = hammingNorm y := by
          calc
            _ = ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ y i ≠ 0), 1 :=
                Finset.sum_congr rfl fun i hi ↦ by
                  rw [(zmod2_cases_rm (y i)).resolve_left (Finset.mem_filter.mp hi).2, ZMod.val_one]
            _ = _ := by simp [hammingNorm]
        rw [h0, add_zero, h1']
      rw [hsum_w]; congr 1; ring
    have h3 : (∏ i : ι, (-1 : ℂ) ^ (x i * y i).val) = (-1 : ℂ) ^ (x ⬝ᵥ y).val := by
      rw [Finset.prod_pow_eq_pow_sum]
      have hmod : (∑ i : ι, (x i * y i).val) % 2 = (x ⬝ᵥ y).val % 2 := by
        have hz : ((∑ i : ι, (x i * y i).val : ℕ) : ZMod 2) = x ⬝ᵥ y := by
          simp [dotProduct]
        rw [← ZMod.val_natCast, hz, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have hpow_mod : ∀ n : ℕ, (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := fun n ↦ by
        conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
        norm_num
      rw [hpow_mod (∑ i, _), hmod, ← hpow_mod]
    rw [h1, h2, h3]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hy : y ∈ L.euclideanDual
  · simp only [hy, ↓reduceIte]
    have hsum : (∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
        (-1 : ℂ) ^ (x ⬝ᵥ y).val) = (2 : ℂ) ^ k := by
      have h1 : ∀ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
          (-1 : ℂ) ^ (x ⬝ᵥ y).val = 1 := fun x hx ↦ by
        rw [Submodule.mem_euclideanDual.mp hy x ((Set.Finite.mem_toFinset _).mp hx),
          ZMod.val_zero, pow_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_linearCode]
      push_cast; rfl
    rw [hsum]
    have hcoef : ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) *
        (2 : ℂ) ^ k = ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) := by
      have hm_eq : (Real.sqrt ((2 : ℝ) ^ m) : ℂ) =
          (Real.sqrt ((2 : ℝ) ^ k) : ℂ) * (Real.sqrt ((2 : ℝ) ^ d) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), ← pow_add, hkd]
      have h2k : (2 : ℂ) ^ k = (Real.sqrt ((2 : ℝ) ^ k) : ℂ) * (Real.sqrt ((2 : ℝ) ^ k) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hne_k : (Real.sqrt ((2 : ℝ) ^ k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      rw [hm_eq, mul_inv, h2k]
      field_simp [hne_k]
    calc
      ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) *
          (((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) *
              Complex.exp (Complex.I * Real.pi * (hammingNorm y : ℂ) / 4) * (2 : ℂ) ^ k)
        = (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) * (2 : ℂ) ^ k) *
            Complex.exp (Complex.I * Real.pi * (hammingNorm y : ℂ) / 4) := by ring
      _ = _ := by rw [hcoef]
  · simp only [hy, ↓reduceIte]
    rw [Submodule.mem_euclideanDual] at hy
    push Not at hy
    obtain ⟨x₀, hx₀L, hx₀_ne⟩ := hy
    have hx₀_one : x₀ ⬝ᵥ y = 1 := (zmod2_cases_rm _).resolve_left hx₀_ne
    have hsum_zero : (∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
        (-1 : ℂ) ^ (x ⬝ᵥ y).val) = 0 := by
      have hshift : (∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
          (-1 : ℂ) ^ (x ⬝ᵥ y).val) =
          -(∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
            (-1 : ℂ) ^ (x ⬝ᵥ y).val) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun x _ ↦ x + x₀) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Set.Finite.mem_toFinset] at hx ⊢
          exact L.add_mem hx hx₀L
        · intro x₁ _ x₂ _ h; exact add_right_cancel h
        · intro x hx
          refine ⟨x + x₀, ?_, ?_⟩
          · rw [Set.Finite.mem_toFinset] at hx ⊢; exact L.add_mem hx hx₀L
          · ext i; simp only [Pi.add_apply]
            rcases zmod2_cases_rm (x i) with h1 | h1 <;>
              rcases zmod2_cases_rm (x₀ i) with h2 | h2 <;> (rw [h1, h2]; decide)
        · intro x _
          rw [add_dotProduct, hx₀_one]
          have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
          rcases zmod2_cases_rm (x ⬝ᵥ y) with h | h <;> simp [h, ZMod.val_one, h11]
      have h2 : (2 : ℂ) * ∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
          (-1 : ℂ) ^ (x ⬝ᵥ y).val = 0 := by
        calc
          (2 : ℂ) * _ = (∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
              (-1 : ℂ) ^ (x ⬝ᵥ y).val) + _ := by ring
          _ = 0 := by
              conv_rhs =>
                rw [← add_neg_cancel
                  (∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
                    (-1 : ℂ) ^ (x ⬝ᵥ y).val)]
              rw [← hshift]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hsum_zero, mul_zero, mul_zero]

/-- If every dual codeword `y ∈ L^⊥` has weight divisible by `8`, then `|L̂⟩ = subspaceState L^⊥`
is a stabilizer state (`main.tex:287`). -/
theorem isStabilizerState_magicCodeState_of_eight_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : TauCeti.LinearCode (ZMod 2) ι) (h8 : ∀ y ∈ L.euclideanDual, 8 ∣ hammingNorm y) :
    IsStabilizerState (magicCodeState L) := by
  have hEq : magicCodeState L = subspaceState L.euclideanDual := by
    ext y
    rw [magicCodeState_apply, subspaceState_apply]
    by_cases hy : y ∈ L.euclideanDual
    · simp only [hy, ↓reduceIte]
      obtain ⟨t, ht⟩ := h8 y hy
      have hexp : Complex.exp (Complex.I * Real.pi * (hammingNorm y : ℂ) / 4) = 1 := by
        rw [ht]
        push_cast
        have harg : Complex.I * Real.pi * (8 * (t : ℂ)) / 4 =
            ((t : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hexp, mul_one]
    · simp [hy]
  rw [hEq]
  exact isStabilizerState_subspaceState L.euclideanDual

/-- Binary monomial evaluation function `x ↦ ∏ i ∈ S, x i` on `Fin b → ZMod 2`. -/
private def binMonomEval {b : ℕ} (S : Finset (Fin b)) : (Fin b → ZMod 2) → ZMod 2 :=
  fun x ↦ ∏ i ∈ S, x i

private lemma binMonomEval_mem_reedMuller {b a : ℕ} {S : Finset (Fin b)} (hS : S.card ≤ a) :
    binMonomEval S ∈ Cslib.Code.reedMuller (ZMod 2) b a := by
  rw [Cslib.Code.mem_reedMuller]
  refine ⟨∏ i ∈ S, MvPolynomial.X i, ?_, funext fun x ↦ by simp [binMonomEval]⟩
  have hdeg : ∀ T : Finset (Fin b),
      (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin b) (ZMod 2))).totalDegree ≤ T.card := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX : (MvPolynomial.X i : MvPolynomial (Fin b) (ZMod 2)).totalDegree ≤ 1 := by
        simp [MvPolynomial.totalDegree_X]
      omega
  exact (hdeg S).trans hS

private lemma linearIndependent_binMonomEval (b : ℕ) :
    LinearIndependent (ZMod 2) (binMonomEval (b := b)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let supp : Finset (Finset (Fin b)) := Finset.univ.filter fun S ↦ c S ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, Finset.mem_filter.mpr ⟨mem_univ S, hS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := supp.exists_min_image Finset.card hsupp_ne
  let x₀ : Fin b → ZMod 2 := fun i ↦ if i ∈ S₀ then 1 else 0
  have heval := congrFun hc x₀
  rw [Finset.sum_apply, Pi.zero_apply] at heval
  have hterm : ∀ S : Finset (Fin b),
      (c S • binMonomEval S) x₀ = if S = S₀ then c S₀ else 0 := fun S ↦ by
    by_cases hS : c S = 0
    · by_cases heq : S = S₀
      · subst heq; exact absurd hS (Finset.mem_filter.mp hS₀_mem).2
      · simp [hS, heq]
    · have hS_supp : S ∈ supp := Finset.mem_filter.mpr ⟨mem_univ S, hS⟩
      by_cases hsub : S ⊆ S₀
      · have hcard_eq : S.card = S₀.card :=
          le_antisymm (Finset.card_le_card hsub) (hS₀_min S hS_supp)
        have heq : S = S₀ := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        subst heq
        simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, binMonomEval]
        have hprod : ∏ i ∈ S, x₀ i = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [x₀, hi]
        rw [hprod, mul_one]
      · have heq_ne : S ≠ S₀ := fun h ↦ hsub (h ▸ Subset.rfl)
        simp only [heq_ne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, binMonomEval]
        obtain ⟨i, hiS, hiS₀⟩ := Finset.not_subset.mp hsub
        rw [Finset.prod_eq_zero hiS (by simp [x₀, hiS₀]), mul_zero]
  simp_rw [hterm] at heval
  rw [Finset.sum_ite_eq' Finset.univ S₀] at heval
  simp only [mem_univ, ↓reduceIte] at heval
  exact (Finset.mem_filter.mp hS₀_mem).2 heval

private lemma mem_reedMuller_iff_mem_span_binMonomEval {b a : ℕ}
    {f : (Fin b → ZMod 2) → ZMod 2} :
    f ∈ Cslib.Code.reedMuller (ZMod 2) b a ↔
      f ∈ Submodule.span (ZMod 2) (binMonomEval '' { S : Finset (Fin b) | S.card ≤ a }) := by
  constructor
  · intro hf
    rw [Cslib.Code.mem_reedMuller] at hf
    obtain ⟨P, hdeg, rfl⟩ := hf
    have hP : (fun x : Fin b → ZMod 2 ↦ MvPolynomial.eval x P) =
        ∑ d ∈ P.support, P.coeff d • binMonomEval d.support := by
      ext x
      rw [MvPolynomial.eval_eq', Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, binMonomEval]
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ d.support)
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      rcases zmod2_cases_rm (x i) with h0 | h1
      · rw [h0, zero_pow (ne_of_gt hpos)]
      · rw [h1, one_pow]
    rw [hP]
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨d.support, ?_, rfl⟩
    have hd_le : (d.sum fun _ k ↦ k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    have hcard_le : d.support.card ≤ d.sum fun _ k ↦ k := by
      rw [Finsupp.sum]
      calc
        d.support.card = ∑ _i ∈ d.support, 1 := by simp
        _ ≤ ∑ i ∈ d.support, d i :=
            Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact (hcard_le.trans hd_le).trans hdeg
  · intro hf
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hf
    rintro _ ⟨S, hS, rfl⟩
    exact binMonomEval_mem_reedMuller hS

private lemma finrank_reedMuller (b a : ℕ) :
    Module.finrank (ZMod 2) (Cslib.Code.reedMuller (ZMod 2) b a) =
      (Finset.univ.filter fun S : Finset (Fin b) ↦ S.card ≤ a).card := by
  let s : Set (Finset (Fin b)) := { S : Finset (Fin b) | S.card ≤ a }
  have hRM : Cslib.Code.reedMuller (ZMod 2) b a =
      Submodule.span (ZMod 2) (binMonomEval '' s) := by
    ext f; exact mem_reedMuller_iff_mem_span_binMonomEval
  rw [hRM]
  have hli : LinearIndependent (ZMod 2) (fun S : s ↦ binMonomEval S.1) :=
    (linearIndependent_binMonomEval b).comp Subtype.val Subtype.val_injective
  rw [show binMonomEval '' s = Set.range (fun S : s ↦ binMonomEval S.1) by ext f; simp]
  rw [finrank_span_eq_card hli, Fintype.card_of_subtype
    (Finset.univ.filter fun S : Finset (Fin b) ↦ S.card ≤ a) (fun S ↦ by simp [s])]

/-- Euclidean duality of binary Reed–Muller codes: `R_{a, b}^⊥ = R_{b - a - 1, b}` for `a < b`. -/
theorem reedMuller_euclideanDual {b a : ℕ} (hab : a < b) :
    (Cslib.Code.reedMuller (ZMod 2) b a).euclideanDual =
      Cslib.Code.reedMuller (ZMod 2) b (b - a - 1) := by
  have hle : Cslib.Code.reedMuller (ZMod 2) b (b - a - 1) ≤
      (Cslib.Code.reedMuller (ZMod 2) b a).euclideanDual := by
    intro g hg
    rw [Submodule.mem_euclideanDual]
    intro f hf
    rw [mem_reedMuller_iff_mem_span_binMonomEval] at hf hg
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_dotProduct, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hf
    rintro _ ⟨S, hS, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [dotProduct_add, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [dotProduct_smul, hu, smul_zero]) hg
    rintro _ ⟨T, hT, rfl⟩
    have hunion_lt : (S ∪ T).card < b := by
      calc
        (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
        _ ≤ a + (b - a - 1) := Nat.add_le_add hS hT
        _ < b := by omega
    have hne_univ : S ∪ T ≠ Finset.univ := fun h ↦ by
      rw [h, Finset.card_univ, Fintype.card_fin] at hunion_lt; exact lt_irrefl b hunion_lt
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin b, j₀ ∉ S ∪ T := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hdot : binMonomEval S ⬝ᵥ binMonomEval T =
        ∑ x : Fin b → ZMod 2, binMonomEval (S ∪ T) x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [binMonomEval]
      by_cases h1 : ∀ i ∈ S ∪ T, x i = 1
      · have hS1 : ∏ i ∈ S, x i = 1 :=
          Finset.prod_eq_one fun i hi ↦ h1 i (Finset.mem_union_left T hi)
        have hT1 : ∏ i ∈ T, x i = 1 :=
          Finset.prod_eq_one fun i hi ↦ h1 i (Finset.mem_union_right S hi)
        have hU1 : ∏ i ∈ S ∪ T, x i = 1 := Finset.prod_eq_one h1
        rw [hS1, hT1, hU1, mul_one]
      · push Not at h1
        obtain ⟨i, hi, hne1⟩ := h1
        have hxi0 : x i = 0 := (zmod2_cases_rm (x i)).resolve_right hne1
        rw [Finset.prod_eq_zero hi hxi0]
        rcases Finset.mem_union.mp hi with hiS | hiT
        · rw [Finset.prod_eq_zero hiS hxi0, zero_mul]
        · rw [Finset.prod_eq_zero hiT hxi0, mul_zero]
    rw [hdot]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin b → ZMod 2 ↦ x j₀ = 0)]
    have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin b → ZMod 2 ↦ x j₀ = 0),
          binMonomEval (S ∪ T) x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin b → ZMod 2 ↦ ¬ x j₀ = 0),
          binMonomEval (S ∪ T) x := by
      refine Finset.sum_bij (fun x _ ↦ Function.update x j₀ 1) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x₁ hx₁ x₂ hx₂ h
        ext i
        by_cases hi : i = j₀
        · subst hi
          exact ((Finset.mem_filter.mp hx₁).2).trans ((Finset.mem_filter.mp hx₂).2).symm
        · have := congrFun h i; simpa [hi] using this
      · intro x hx
        have h1 : x j₀ = 1 := (zmod2_cases_rm (x j₀)).resolve_left (Finset.mem_filter.mp hx).2
        refine ⟨Function.update x j₀ 0, by simp, funext fun i ↦ ?_⟩
        by_cases hi : i = j₀
        · subst hi; simp [h1]
        · simp [hi]
      · intro x _
        simp only [binMonomEval]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ j₀ := fun h ↦ hj₀ (h ▸ hi)
        simp [hne]
    rw [hbij]
    set s := ∑ x ∈ Finset.univ.filter (fun x : Fin b → ZMod 2 ↦ ¬ x j₀ = 0),
      binMonomEval (S ∪ T) x
    rcases zmod2_cases_rm s with h | h <;> (rw [h]; decide)
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hsum_dual := Submodule.finrank_add_finrank_euclideanDual (Cslib.Code.reedMuller (ZMod 2) b a)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsum_dual
  have hsum_rm : Module.finrank (ZMod 2) (Cslib.Code.reedMuller (ZMod 2) b a) +
      Module.finrank (ZMod 2) (Cslib.Code.reedMuller (ZMod 2) b (b - a - 1)) = 2 ^ b := by
    rw [finrank_reedMuller, finrank_reedMuller]
    have hcompl : (Finset.univ.filter fun S : Finset (Fin b) ↦ S.card ≤ b - a - 1).card =
        (Finset.univ.filter fun S : Finset (Fin b) ↦ ¬ S.card ≤ a).card := by
      refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, mem_univ, true_and, Finset.card_compl,
          Fintype.card_fin] at hS ⊢
        omega
      · intro S₁ _ S₂ _ h; exact compl_injective h
      · intro S hS
        refine ⟨Sᶜ, ?_, compl_compl S⟩
        simp only [Finset.mem_filter, mem_univ, true_and, Finset.card_compl,
          Fintype.card_fin] at hS ⊢
        omega
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  omega

/-- Ax's weight divisibility theorem for binary Reed–Muller codes: if `1 ≤ r` and `q * r < b`,
then `2 ^ q ∣ hammingNorm f` for every codeword `f ∈ Cslib.Code.reedMuller (ZMod 2) b r`. -/
theorem reedMuller_hammingNorm_dvd {b r q : ℕ} (hr : 1 ≤ r) (hq : q * r < b)
    {f : (Fin b → ZMod 2) → ZMod 2} (hf : f ∈ Cslib.Code.reedMuller (ZMod 2) b r) :
    2 ^ q ∣ hammingNorm f := by
  rw [mem_reedMuller_iff_mem_span_binMonomEval] at hf
  have hrepr : ∃ ℱ : Finset (Finset (Fin b)),
      (∀ S ∈ ℱ, S.card ≤ r) ∧ f = ∑ S ∈ ℱ, binMonomEval S := by
    refine Submodule.span_induction ?_ ⟨∅, by simp, by simp⟩ ?_ ?_ hf
    · rintro _ ⟨S, hS, rfl⟩
      exact ⟨{S}, by simpa using hS, by simp⟩
    · rintro _ _ _ _ ⟨ℱ₁, h₁, rfl⟩ ⟨ℱ₂, h₂, rfl⟩
      refine ⟨symmDiff ℱ₁ ℱ₂, fun S hS ↦ ?_, ?_⟩
      · rcases Finset.mem_symmDiff.mp hS with ⟨h, _⟩ | ⟨h, _⟩
        · exact h₁ S h
        · exact h₂ S h
      · ext x
        simp only [Pi.add_apply, Finset.sum_apply]
        have h12 : (∑ S ∈ ℱ₁, binMonomEval S x) + ∑ S ∈ ℱ₂, binMonomEval S x =
            (∑ S ∈ ℱ₁ \ ℱ₂, binMonomEval S x) + (∑ S ∈ ℱ₂ \ ℱ₁, binMonomEval S x) +
              (∑ S ∈ ℱ₁ ∩ ℱ₂, (binMonomEval S x + binMonomEval S x)) := by
          have hs1 : ∑ S ∈ ℱ₁, binMonomEval S x =
              (∑ S ∈ ℱ₁ \ ℱ₂, binMonomEval S x) + ∑ S ∈ ℱ₁ ∩ ℱ₂, binMonomEval S x := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter ℱ₁ ℱ₂), Finset.sdiff_union_inter]
          have hs2 : ∑ S ∈ ℱ₂, binMonomEval S x =
              (∑ S ∈ ℱ₂ \ ℱ₁, binMonomEval S x) + ∑ S ∈ ℱ₂ ∩ ℱ₁, binMonomEval S x := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter ℱ₂ ℱ₁), Finset.sdiff_union_inter]
          rw [hs1, hs2, Finset.inter_comm ℱ₂ ℱ₁, Finset.sum_add_distrib]
          ring
        have hzero : ∑ S ∈ ℱ₁ ∩ ℱ₂, (binMonomEval S x + binMonomEval S x) = 0 :=
          Finset.sum_eq_zero fun S _ ↦ by
            rcases zmod2_cases_rm (binMonomEval S x) with h | h <;> (rw [h]; decide)
        rw [h12, hzero, add_zero, symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
    · rintro c _ _ ⟨ℱ, hℱ, rfl⟩
      rcases zmod2_cases_rm c with rfl | rfl
      · exact ⟨∅, by simp, by simp⟩
      · exact ⟨ℱ, hℱ, by simp⟩
  obtain ⟨ℱ, hℱ_deg, rfl⟩ := hrepr
  let mInt : Finset (Fin b) → (Fin b → ZMod 2) → ℤ := fun S x ↦ ∏ i ∈ S, ((x i).val : ℤ)
  have hmInt_val : ∀ S x, mInt S x = if ∀ i ∈ S, x i = 1 then 1 else 0 := fun S x ↦ by
    simp only [mInt]
    split_ifs with h1
    · exact Finset.prod_eq_one fun i hi ↦ by rw [h1 i hi, ZMod.val_one]; rfl
    · push Not at h1; obtain ⟨i, hi, hne⟩ := h1
      have h0 := (zmod2_cases_rm (x i)).resolve_right hne
      exact Finset.prod_eq_zero hi (by rw [h0, ZMod.val_zero]; rfl)
  have hpoint : ∀ x : Fin b → ZMod 2,
      (1 : ℤ) - 2 * (((∑ S ∈ ℱ, binMonomEval S x).val : ℕ) : ℤ) =
        ∏ S ∈ ℱ, (1 - 2 * mInt S x) := fun x ↦ by
    have hprod_neg : ∀ 𝒢 : Finset (Finset (Fin b)),
        (1 : ℤ) - 2 * (((∑ S ∈ 𝒢, binMonomEval S x).val : ℕ) : ℤ) =
          ∏ S ∈ 𝒢, (1 - 2 * mInt S x) := by
      intro 𝒢
      induction 𝒢 using Finset.induction with
      | empty => simp
      | @insert S 𝒢 hS ih =>
        rw [Finset.sum_insert hS, Finset.prod_insert hS, ← ih]
        have hbin : binMonomEval S x = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
          simp only [binMonomEval]
          split_ifs with h1
          · exact Finset.prod_eq_one h1
          · push Not at h1; obtain ⟨i, hi, hne⟩ := h1
            exact Finset.prod_eq_zero hi ((zmod2_cases_rm (x i)).resolve_right hne)
        rw [hmInt_val, hbin]
        have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
        split_ifs with h1
        · rcases zmod2_cases_rm (∑ T ∈ 𝒢, binMonomEval T x) with hs | hs
          · rw [hs, add_zero, ZMod.val_zero, ZMod.val_one]; norm_num
          · rw [hs, h11, ZMod.val_one]; norm_num
        · rcases zmod2_cases_rm (∑ T ∈ 𝒢, binMonomEval T x) with hs | hs
          · rw [hs, add_zero, ZMod.val_zero]; norm_num
          · rw [hs, zero_add, ZMod.val_one]; norm_num
    exact hprod_neg ℱ
  have hsum_lhs : (∑ x : Fin b → ZMod 2,
      ((1 : ℤ) - 2 * (((∑ S ∈ ℱ, binMonomEval S x).val : ℕ) : ℤ))) =
      (2 : ℤ) ^ b - 2 * (hammingNorm (∑ S ∈ ℱ, binMonomEval S) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    congr 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin b → ZMod 2 ↦ (∑ S ∈ ℱ, binMonomEval S) x ≠ 0)]
    have h0 : ∑ x ∈ Finset.univ.filter
        (fun x : Fin b → ZMod 2 ↦ ¬ (∑ S ∈ ℱ, binMonomEval S) x ≠ 0),
        (((∑ S ∈ ℱ, binMonomEval S x).val : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx0 : (∑ S ∈ ℱ, binMonomEval S) x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
        simp only [Finset.sum_apply] at hx0; simp [hx0]
    have h1 : ∑ x ∈ Finset.univ.filter
        (fun x : Fin b → ZMod 2 ↦ (∑ S ∈ ℱ, binMonomEval S) x ≠ 0),
        (((∑ S ∈ ℱ, binMonomEval S x).val : ℕ) : ℤ) =
        (hammingNorm (∑ S ∈ ℱ, binMonomEval S) : ℤ) := by
      calc
        _ = ∑ _x ∈ Finset.univ.filter
              (fun x : Fin b → ZMod 2 ↦ (∑ S ∈ ℱ, binMonomEval S) x ≠ 0), (1 : ℤ) :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hx1 := (zmod2_cases_rm _).resolve_left (Finset.mem_filter.mp hx).2
              simp only [Finset.sum_apply] at hx1; rw [hx1, ZMod.val_one]; rfl
        _ = _ := by simp [hammingNorm]
    rw [h0, add_zero, h1]
  have hsum_rhs : (∑ x : Fin b → ZMod 2, ∏ S ∈ ℱ, (1 - 2 * mInt S x)) =
      ∑ T ∈ ℱ.powerset, (-2 : ℤ) ^ T.card * (2 : ℤ) ^ (b - (T.biUnion id).card) := by
    have hexpand : ∀ x : Fin b → ZMod 2,
        ∏ S ∈ ℱ, (1 - 2 * mInt S x) =
          ∑ T ∈ ℱ.powerset, (-2 : ℤ) ^ T.card * mInt (T.biUnion id) x := fun x ↦ by
      have h1 : (∏ S ∈ ℱ, (1 - 2 * mInt S x)) = ∏ S ∈ ℱ, ((-2 : ℤ) * mInt S x + 1) :=
        Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [hmInt_val]
      split_ifs with hall
      · exact Finset.prod_eq_one fun S hS ↦ by
          rw [hmInt_val]
          split_ifs with hS1
          · rfl
          · exact absurd (fun i hi ↦ hall i (Finset.mem_biUnion.mpr ⟨S, hS, hi⟩)) hS1
      · push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        obtain ⟨S, hST, hiS⟩ := Finset.mem_biUnion.mp hi
        refine Finset.prod_eq_zero hST ?_
        rw [hmInt_val]
        split_ifs with hS1
        · exact absurd (hS1 i hiS) hne
        · rfl
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    let U := T.biUnion id
    have hsum_U : (∑ x : Fin b → ZMod 2, mInt U x) = (2 : ℤ) ^ (b - U.card) := by
      simp_rw [hmInt_val]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun x : Fin b → ZMod 2 ↦ ∀ i ∈ U, x i = 1)).card =
          2 ^ (b - U.card) := by
        have hbij : (Finset.univ.filter (fun x : Fin b → ZMod 2 ↦ ∀ i ∈ U, x i = 1)).card =
            Fintype.card ({ i : Fin b // i ∉ U } → ZMod 2) := by
          refine Finset.card_bij (fun x _ i ↦ x i.1) (fun _ _ ↦ mem_univ _) ?_ ?_
          · intro x₁ hx₁ x₂ hx₂ h
            ext i
            by_cases hi : i ∈ U
            · exact ((Finset.mem_filter.mp hx₁).2 i hi).trans
                ((Finset.mem_filter.mp hx₂).2 i hi).symm
            · exact congrFun h ⟨i, hi⟩
          · intro g _
            refine ⟨fun i ↦ if h : i ∈ U then 1 else g ⟨i, h⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_univ, true_and]
              intro i hi; simp [hi]
            · ext ⟨i, hi⟩; simp [hi]
        rw [hbij, Fintype.card_fun, ZMod.card,
          Fintype.card_of_subtype Uᶜ (fun _ ↦ Finset.mem_compl),
          Finset.card_compl, Fintype.card_fin]
      rw [hcard]; push_cast; rfl
    exact hsum_U
  have hdvd_rhs : ((2 : ℤ) ^ (q + 1)) ∣
      ∑ T ∈ ℱ.powerset, (-2 : ℤ) ^ T.card * (2 : ℤ) ^ (b - (T.biUnion id).card) := by
    refine Finset.dvd_sum fun T hT ↦ ?_
    have hTsub : T ⊆ ℱ := Finset.mem_powerset.mp hT
    have hu_le_b : (T.biUnion id).card ≤ b := by
      simpa using Finset.card_le_univ (T.biUnion id)
    have hu_le_tr : (T.biUnion id).card ≤ T.card * r := by
      calc
        (T.biUnion id).card ≤ ∑ S ∈ T, S.card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ T, r := Finset.sum_le_sum fun S hS ↦ hℱ_deg S (hTsub hS)
        _ = T.card * r := by simp
    have hexp_ge : q + 1 ≤ T.card + (b - (T.biUnion id).card) := by
      by_cases ht : q + 1 ≤ T.card
      · omega
      · have ht_le : T.card ≤ q := by omega
        have hmul : T.card * (r - 1) ≤ q * (r - 1) := Nat.mul_le_mul_right (r - 1) ht_le
        have htr1 : T.card * r = T.card + T.card * (r - 1) := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.mul_succ]; omega
        have hqr1 : q * r = q + q * (r - 1) := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.mul_succ]; omega
        omega
    have hterm_eq : (-2 : ℤ) ^ T.card * (2 : ℤ) ^ (b - (T.biUnion id).card) =
        (-1 : ℤ) ^ T.card * (2 : ℤ) ^ (T.card + (b - (T.biUnion id).card)) := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, mul_assoc, ← pow_add]
    rw [hterm_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hexp_ge) _
  have hdvd_eq : ((2 : ℤ) ^ (q + 1)) ∣
      (2 : ℤ) ^ b - 2 * (hammingNorm (∑ S ∈ ℱ, binMonomEval S) : ℤ) := by
    have hEq : (2 : ℤ) ^ b - 2 * (hammingNorm (∑ S ∈ ℱ, binMonomEval S) : ℤ) =
        ∑ T ∈ ℱ.powerset, (-2 : ℤ) ^ T.card * (2 : ℤ) ^ (b - (T.biUnion id).card) := by
      rw [← hsum_lhs, ← hsum_rhs]
      exact Finset.sum_congr rfl fun x _ ↦ hpoint x
    rw [hEq]; exact hdvd_rhs
  have hqb : q + 1 ≤ b := by
    have : q * 1 ≤ q * r := Nat.mul_le_mul_left q hr
    omega
  have hdvd_2w : ((2 : ℤ) ^ (q + 1)) ∣ 2 * (hammingNorm (∑ S ∈ ℱ, binMonomEval S) : ℤ) := by
    have hsub := dvd_sub (pow_dvd_pow (2 : ℤ) hqb) hdvd_eq
    simpa using hsub
  rw [pow_succ'] at hdvd_2w
  have hdvd_z : ((2 : ℤ) ^ q) ∣ (hammingNorm (∑ S ∈ ℱ, binMonomEval S) : ℤ) :=
    (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd_2w
  exact_mod_cast hdvd_z

/-- **Reed–Muller stabilizer-state criterion** (`main.tex:287`):
If `a + 1 < b` and `⌈b / (b - a - 1)⌉ ≥ 4`, then `|R̂_{a, b}⟩` is a stabilizer state. -/
theorem isStabilizerState_magicCodeState_reedMuller {b a : ℕ} (hab : a + 1 < b)
    (hceil : 4 ≤ Nat.ceil ((b : ℝ) / ((b - a - 1 : ℕ) : ℝ))) :
    IsStabilizerState (magicCodeState (Cslib.Code.reedMuller (ZMod 2) b a)) := by
  refine isStabilizerState_magicCodeState_of_eight_dvd _ fun y hy ↦ ?_
  rw [reedMuller_euclideanDual (by omega)] at hy
  have hr_pos : 1 ≤ b - a - 1 := by omega
  have h3r_lt : 3 * (b - a - 1) < b := by
    have hgt : (3 : ℝ) < (b : ℝ) / ((b - a - 1 : ℕ) : ℝ) := by
      by_contra hle
      push Not at hle
      have hle_ceil : Nat.ceil ((b : ℝ) / ((b - a - 1 : ℕ) : ℝ)) ≤ 3 :=
        Nat.ceil_le.mpr hle
      omega
    have hmul : (3 : ℝ) * ((b - a - 1 : ℕ) : ℝ) < (b : ℝ) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < ((b - a - 1 : ℕ) : ℝ))).mp hgt
    exact_mod_cast hmul
  simpa using reedMuller_hammingNorm_dvd (q := 3) hr_pos h3r_lt hy

/-- **Self-duality of `R_{1,3}`** (`main.tex:288`): `R_{1,3} = R_{1,3}^⊥`. -/
theorem reedMuller_one_three_selfDual :
    (Cslib.Code.reedMuller (ZMod 2) 3 1).IsSelfDual := by
  rw [Submodule.isSelfDual_iff, reedMuller_euclideanDual (by omega)]

private lemma reedMuller_one_three_weights (y : (Fin 3 → ZMod 2) → ZMod 2)
    (hy : y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1) :
    y = 0 ∨ y = (fun _ ↦ 1) ∨ hammingNorm y = 4 := by
  have hdvd4 : 4 ∣ hammingNorm y := by
    simpa using reedMuller_hammingNorm_dvd (q := 2) (by omega) (by omega) hy
  have hw_le : hammingNorm y ≤ 8 := by
    have h := Finset.card_le_univ (Finset.univ.filter fun i : Fin 3 → ZMod 2 ↦ y i ≠ 0)
    have hc : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
    simpa [hammingNorm, hc] using h
  obtain ⟨t, ht⟩ := hdvd4
  have ht_le : t ≤ 2 := by omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · left
    have hw0 : hammingNorm y = 0 := by omega
    exact hammingNorm_eq_zero.mp hw0
  · right; right; omega
  · right; left
    have hfull : Finset.univ.filter (fun i : Fin 3 → ZMod 2 ↦ y i ≠ 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        have hc : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by decide
        simpa [hammingNorm, hc] using ht)
    ext i
    have hi : i ∈ Finset.univ.filter (fun i : Fin 3 → ZMod 2 ↦ y i ≠ 0) := by
      rw [hfull]; exact mem_univ i
    exact (zmod2_cases_rm (y i)).resolve_left (Finset.mem_filter.mp hi).2

/-- **Eq. (290)** (`main.tex:290`):
`|R̂_{1,3}⟩ = (2^{-1/2}) (2^{-1/2}(|0^8⟩ + |1^8⟩)) - subspaceState R_{1,3}`. -/
theorem magicCodeState_reedMuller_one_three_decomp :
    magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (WithLp.toLp 2 fun x : (Fin 3 → ZMod 2) → ZMod 2 ↦
          if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
          else if x = fun _ ↦ 1 then ((Real.sqrt 2 : ℂ)⁻¹)
          else 0) +
      (-1 : ℂ) • subspaceState (Cslib.Code.reedMuller (ZMod 2) 3 1) := by
  have hsd : (Cslib.Code.reedMuller (ZMod 2) 3 1).euclideanDual =
      Cslib.Code.reedMuller (ZMod 2) 3 1 := reedMuller_one_three_selfDual.euclideanDual_eq
  have hfr : Module.finrank (ZMod 2) (Cslib.Code.reedMuller (ZMod 2) 3 1) = 4 := by
    rw [finrank_reedMuller]; decide
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp
  have h4 : (Real.sqrt ((2 : ℝ) ^ 4) : ℂ) = 4 := by
    have : Real.sqrt ((2 : ℝ) ^ 4) = 4 := by
      rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact_mod_cast this
  have h0_mem : (0 : (Fin 3 → ZMod 2) → ZMod 2) ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 :=
    Submodule.zero_mem _
  have h1_mem : (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 := by
    have heq : binMonomEval (∅ : Finset (Fin 3)) = fun _ ↦ 1 :=
      funext fun _ ↦ by simp [binMonomEval]
    rw [← heq]
    exact binMonomEval_mem_reedMuller (by simp)
  have hne01 : (0 : (Fin 3 → ZMod 2) → ZMod 2) ≠ fun _ ↦ 1 := fun h ↦ by
    have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
  ext y
  rw [magicCodeState_apply, hsd, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, subspaceState_apply, hfr, h4]
  by_cases hy : y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1
  · simp only [hy, ↓reduceIte]
    rcases reedMuller_one_three_weights y hy with rfl | rfl | hw4
    · have hw0 : hammingNorm (0 : (Fin 3 → ZMod 2) → ZMod 2) = 0 := by decide
      simp only [hw0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, ↓reduceIte]
      linear_combination -hsq2
    · have hw8 : hammingNorm (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) = 8 := by decide
      simp only [hw8, hne01.symm, ↓reduceIte]
      have hexp : Complex.exp (Complex.I * Real.pi * ((8 : ℕ) : ℂ) / 4) = 1 := by
        rw [show Complex.I * Real.pi * ((8 : ℕ) : ℂ) / 4 = 2 * Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_two_pi_mul_I
      rw [hexp, mul_one]
      linear_combination -hsq2
    · have hne0 : y ≠ 0 := fun h ↦ by
        subst h; rw [show hammingNorm (0 : (Fin 3 → ZMod 2) → ZMod 2) = 0 by decide] at hw4
        omega
      have hne1 : y ≠ fun _ ↦ 1 := fun h ↦ by
        subst h
        rw [show hammingNorm (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) = 8 by decide] at hw4
        omega
      simp only [hw4, hne0, hne1, ↓reduceIte, mul_zero, zero_add]
      have hexp : Complex.exp (Complex.I * Real.pi * ((4 : ℕ) : ℂ) / 4) = -1 := by
        rw [show Complex.I * Real.pi * ((4 : ℕ) : ℂ) / 4 = Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [hexp]; ring
  · have hne0 : y ≠ 0 := fun h ↦ hy (h ▸ h0_mem)
    have hne1 : y ≠ fun _ ↦ 1 := fun h ↦ hy (h ▸ h1_mem)
    simp [hy, hne0, hne1]

/-- **Eq. (292)** (`main.tex:292`): the 8-qubit first-order Reed–Muller magic code state has exact
stabilizer rank `χ(R̂_{1,3}) = 2`. -/
theorem stabilizerRank_magicCodeState_reedMuller_one_three :
    stabilizerRank (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1)) = 2 := by
  have hle : stabilizerRank (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1)) ≤ 2 := by
    let e : Fin 8 ≃ (Fin 3 → ZMod 2) := (Fintype.equivFinOfCardEq (by decide :
      Fintype.card (Fin 3 → ZMod 2) = 8)).symm
    let ghz8 : QubitHilbert ((Fin 3 → ZMod 2)) :=
      WithLp.toLp 2 fun x : (Fin 3 → ZMod 2) → ZMod 2 ↦
        if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
        else if x = fun _ ↦ 1 then ((Real.sqrt 2 : ℂ)⁻¹)
        else 0
    have hghz8 : IsStabilizerState ghz8 := by
      have hEq : ghz8 = reindexState e
          (WithLp.toLp 2 fun x : Fin 8 → ZMod 2 ↦
            if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
            else if x = fun _ ↦ 1 then Complex.I ^ (0 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
            else 0) := by
        ext x
        rw [reindexState_apply]
        simp only [ghz8, ZMod.val_zero, pow_zero, one_mul]
        have h0 : x ∘ e = 0 ↔ x = 0 :=
          ⟨fun h ↦ funext fun a ↦ by simpa using congrFun h (e.symm a), fun h ↦ by simp [h]⟩
        have h1 : (x ∘ e = fun _ ↦ 1) ↔ (x = fun _ ↦ 1) :=
          ⟨fun h ↦ funext fun a ↦ by simpa using congrFun h (e.symm a), fun h ↦ by subst h; rfl⟩
        simp only [h0, h1]
      rw [hEq]
      exact isStabilizerState_reindex e (isStabilizerState_ghzPhase (by omega) 0)
    refine stabilizerRank_le_of_decomp ![ghz8, subspaceState (Cslib.Code.reedMuller (ZMod 2) 3 1)]
      ![((Real.sqrt 2 : ℂ)⁻¹), -1]
      (fun i ↦ by
        fin_cases i
        · exact hghz8
        · exact isStabilizerState_subspaceState _) ?_
    rw [Fin.sum_univ_two]
    exact magicCodeState_reedMuller_one_three_decomp
  have hge : 2 ≤ stabilizerRank (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1)) := by
    classical
    let v : (Fin 3 → ZMod 2) → ZMod 2 := fun a ↦ a 0
    have hv_mem : v ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 := by
      have heq : binMonomEval ({0} : Finset (Fin 3)) = v :=
        funext fun _ ↦ by simp [binMonomEval, v]
      rw [← heq]
      exact binMonomEval_mem_reedMuller (by simp)
    let f : (Fin 3 → ZMod 2) → ZMod 2 × ZMod 2 := fun a ↦ (v a, 0)
    have hP : hermitianPauli f = PauliOp.pauliX v := by
      ext a
      · simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, PauliOp.phase_pauliX, f]
        decide
      · simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def, PauliOp.xVec_pauliX, f]
      · simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def, PauliOp.zVec_pauliX, f]
    have hsd : (Cslib.Code.reedMuller (ZMod 2) 3 1).euclideanDual =
        Cslib.Code.reedMuller (ZMod 2) 3 1 := reedMuller_one_three_selfDual.euclideanDual_eq
    have hfr : Module.finrank (ZMod 2) (Cslib.Code.reedMuller (ZMod 2) 3 1) = 4 := by
      rw [finrank_reedMuller]; decide
    have h4 : (Real.sqrt ((2 : ℝ) ^ 4) : ℂ) = 4 := by
      have : Real.sqrt ((2 : ℝ) ^ 4) = 4 := by
        rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact_mod_cast this
    have hval : ∀ y : (Fin 3 → ZMod 2) → ZMod 2,
        (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1)).ofLp y =
          if y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 then
            (4 : ℂ)⁻¹ * (if y = 0 ∨ y = fun _ ↦ 1 then 1 else -1)
          else 0 := fun y ↦ by
      rw [magicCodeState_apply, hsd, hfr, h4]
      by_cases hy : y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1
      · simp only [hy, ↓reduceIte]
        rcases reedMuller_one_three_weights y hy with rfl | rfl | hw4
        · have hw0 : hammingNorm (0 : (Fin 3 → ZMod 2) → ZMod 2) = 0 := by decide
          simp [hw0]
        · have hw8 : hammingNorm (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) = 8 := by decide
          rw [hw8, show Complex.I * Real.pi * ((8 : ℕ) : ℂ) / 4 = 2 * Real.pi * Complex.I by
            push_cast; ring, Complex.exp_two_pi_mul_I]
          simp
        · have hne0 : y ≠ 0 := fun h ↦ by
            subst h; rw [show hammingNorm (0 : (Fin 3 → ZMod 2) → ZMod 2) = 0 by decide] at hw4
            omega
          have hne1 : y ≠ fun _ ↦ 1 := fun h ↦ by
            subst h
            rw [show hammingNorm (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) = 8 by decide] at hw4
            omega
          rw [hw4, show Complex.I * Real.pi * ((4 : ℕ) : ℂ) / 4 = Real.pi * Complex.I by
            push_cast; ring, Complex.exp_pi_mul_I]
          simp [hne0, hne1]
      · simp [hy]
    have hexp : pauliExpectation (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1)) f =
        (2 : ℂ)⁻¹ := by
      rw [pauliExpectation_eq, PiLp.inner_apply]
      have hterm : ∀ y : (Fin 3 → ZMod 2) → ZMod 2,
          ⟪(magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1)).ofLp y,
            ((hermitianPauli f).toLin
              (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 3 1))).ofLp y⟫_ℂ =
            if y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 then
              (16 : ℂ)⁻¹ *
                ((if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) *
                  (if y + v = 0 ∨ y + v = fun _ ↦ 1 then (1 : ℂ) else -1))
            else 0 := fun y ↦ by
        rw [RCLike.inner_apply, hP, pauliOp_toLin_apply]
        simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
          pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
        rw [hval y, hval (y + v)]
        by_cases hy : y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1
        · have hyv : y + v ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 := Submodule.add_mem _ hy hv_mem
          simp only [hy, hyv, ↓reduceIte, map_mul, map_inv₀, map_ofNat]
          have hconj : (starRingEnd ℂ) (if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) =
              if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1 := by split_ifs <;> simp
          rw [hconj]; ring
        · simp [hy]
      simp_rw [hterm]
      let RMfin := (Set.toFinite (Cslib.Code.reedMuller (ZMod 2) 3 1 :
        Set ((Fin 3 → ZMod 2) → ZMod 2))).toFinset
      rw [← Finset.sum_subset (Finset.subset_univ RMfin) (fun y _ hy ↦ by
        have : y ∉ Cslib.Code.reedMuller (ZMod 2) 3 1 := fun h ↦
          hy ((Set.Finite.mem_toFinset _).mpr h)
        simp [this])]
      have hin : ∀ y ∈ RMfin,
          (if y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 then
            (16 : ℂ)⁻¹ *
              ((if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) *
                (if y + v = 0 ∨ y + v = fun _ ↦ 1 then (1 : ℂ) else -1))
          else 0) =
          (16 : ℂ)⁻¹ *
            ((if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) *
              (if y + v = 0 ∨ y + v = fun _ ↦ 1 then (1 : ℂ) else -1)) := fun y hy ↦ by
        have hy' : y ∈ Cslib.Code.reedMuller (ZMod 2) 3 1 := (Set.Finite.mem_toFinset _).mp hy
        simp only [hy', ↓reduceIte]
      rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]
      let bad : Finset ((Fin 3 → ZMod 2) → ZMod 2) := {0, fun _ ↦ 1, v, v + fun _ ↦ 1}
      have hbad_sub : bad ⊆ RMfin := by
        intro y hy
        rw [Set.Finite.mem_toFinset]
        have h1m : (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) ∈
            Cslib.Code.reedMuller (ZMod 2) 3 1 := by
          have heq : binMonomEval (∅ : Finset (Fin 3)) = fun _ ↦ 1 :=
            funext fun _ ↦ by simp [binMonomEval]
          rw [← heq]
          exact binMonomEval_mem_reedMuller (by simp)
        simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact Submodule.zero_mem _
        · exact h1m
        · exact hv_mem
        · exact Submodule.add_mem _ hv_mem h1m
      rw [← Finset.sum_sdiff hbad_sub]
      have hbad_sum : ∑ y ∈ bad,
          ((if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) *
            (if y + v = 0 ∨ y + v = fun _ ↦ 1 then (1 : ℂ) else -1)) = -4 := by
        have hd1 : (0 : (Fin 3 → ZMod 2) → ZMod 2) ∉
            ({fun _ ↦ 1, v, v + fun _ ↦ 1} : Finset _) := by
          decide
        have hd2 : (fun _ : Fin 3 → ZMod 2 ↦ (1 : ZMod 2)) ∉
            ({v, v + fun _ ↦ 1} : Finset _) := by
          decide
        have hd3 : v ≠ v + fun _ ↦ 1 := by decide
        have hne_v0 : v ≠ 0 := by decide
        have hne_v1 : v ≠ fun _ ↦ 1 := by decide
        have hne_v10 : v + (fun _ ↦ 1) ≠ 0 := by decide
        have hne_v11 : v + (fun _ ↦ 1) ≠ fun _ ↦ 1 := by decide
        have hvv : v + v = 0 := by decide
        have h1v : (fun _ ↦ 1) + v = v + fun _ ↦ 1 := by decide
        have hvv1 : (v + fun _ ↦ 1) + v = fun _ ↦ 1 := by decide
        simp only [bad, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3,
          zero_add, hvv, h1v, hvv1, hne_v0, hne_v1, hne_v10, hne_v11, true_or, or_true,
          or_self, ↓reduceIte]
        norm_num
      have hgood_sum : ∑ y ∈ RMfin \ bad,
          ((if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) *
            (if y + v = 0 ∨ y + v = fun _ ↦ 1 then (1 : ℂ) else -1)) = 12 := by
        have hterm1 : ∀ y ∈ RMfin \ bad,
            ((if y = 0 ∨ y = fun _ ↦ 1 then (1 : ℂ) else -1) *
              (if y + v = 0 ∨ y + v = fun _ ↦ 1 then (1 : ℂ) else -1)) = 1 := fun y hy ↦ by
          have hnot : y ∉ bad := (Finset.mem_sdiff.mp hy).2
          simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hnot_yv0 : y + v ≠ 0 := fun h ↦ hnot.2.2.1 (by
            ext a
            have ha := congrFun h a
            simp only [Pi.add_apply, Pi.zero_apply] at ha
            rcases zmod2_cases_rm (y a) with h1 | h1 <;>
              rcases zmod2_cases_rm (v a) with h2 | h2 <;> simp [h1, h2] at ha ⊢)
          have hnot_yv1 : y + v ≠ fun _ ↦ 1 := fun h ↦ hnot.2.2.2 (by
            ext a
            have ha := congrFun h a
            simp only [Pi.add_apply] at ha ⊢
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rcases zmod2_cases_rm (y a) with h1 | h1 <;>
              rcases zmod2_cases_rm (v a) with h2 | h2 <;> simp [h1, h2, h11] at ha ⊢)
          simp [hnot.1, hnot.2.1, hnot_yv0, hnot_yv1]
        rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hbad_sub]
        have hcard_rm : RMfin.card = 16 := by rw [card_linearCode, hfr]; norm_num
        have hcard_bad : bad.card = 4 := by decide
        rw [hcard_rm, hcard_bad]; norm_num
      rw [hgood_sum, hbad_sum]; norm_num
    refine two_le_stabilizerRank_of_pauliExpectation (norm_magicCodeState _) (f := f) ?_ ?_
    · rw [hexp]; norm_num
    · rw [hexp]; norm_num
  omega

end ReedMullerExamples

end Papers.arxiv_2106_07740
