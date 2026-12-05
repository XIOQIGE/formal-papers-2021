module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.NewtonPolyhedron
public import PaperLib.RingTheory.Filtration.IntegralClosure

import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
import PaperLib.RingTheory.IntegralClosure.Ideal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Order.PiLex

/-!
# Integral Closure of Monomial Ideals via Newton Polyhedra

This module formalizes Section 2.3 (Remark 2.4, equation `(2.4)`, and Lemma 2.5) of
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`), characterizing the
integral closure of a monomial ideal via lattice points in its Newton polyhedron and bounding the
lattice distance of minimal generators from the Newton polytope.

## Main declarations

- `exists_pow_mem_pow_of_mem_newtonPolyhedron`: lattice points in `NP(I)` satisfy `x^(n•α) ∈ I^n`.
- `isMonomialIdeal_integralClosureIdeal`: the integral closure of a monomial ideal over a domain is
  a monomial ideal.
- `newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure`: Lemma 2.5 (1),
  `NP(I) ∩ ℕ^d = L(I.integralClosureIdeal)`.
- `integralClosureIdeal_eq_span_pow_mem`: Remark 2.4 / equation `(2.4)`.
- `newtonPolyhedron_integralClosure`: Lemma 2.5 (2), `NP(I.integralClosureIdeal) = NP(I)`.
- `exists_mem_newtonPolytope_le_and_sum_sub_le`: Lemma 2.5 (3), bounded lattice distance `≤ d - 1`
  from `np(I)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 2 (`\label{s:NP}`), Definition 2.3, Remark 2.4 (`\label{rem:intclosure}`,
  `\label{eq:intclalt}`), Lemma 2.5 (`\label{lem:intclosure}`).

## Formalization notes

In Remark 2.4 (`\label{eq:intclalt}`), `n ∈ ℕ` is understood as `0 < n` (consistent with
Definition 2.3's `n ≥ 1`), since `n = 0` would include `1 = x^0 ∈ I^0 = R`.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

section IntegralClosure

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Rational Farkas lifting for `NP(I)`: any rational point in `NP(I)` is a rational convex
combination of minimal monomial generators plus a nonnegative rational vector. -/
private lemma exists_rat_comb_le_of_mem_newtonPolyhedron
    {I : Ideal (MvPolynomial (Fin d) K)} {a : Fin d → ℚ}
    (ha : (fun j ↦ (a j : ℝ)) ∈ newtonPolyhedron I) :
    ∃ (lam : minimalMonomialFinset I → ℚ),
      (∀ v, 0 ≤ lam v) ∧ (∑ v, lam v = 1) ∧
      ∀ j : Fin d, ∑ v, lam v * (v.1 j : ℚ) ≤ a j := by
  classical
  let G := minimalMonomialFinset I
  obtain ⟨b, hb, hba⟩ := mem_newtonPolyhedron_iff_exists_le.mp ha
  rw [newtonPolytope_def, convexHull_eq] at hb
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hb
  have hchoose : ∀ i ∈ t, ∃ α : G, expToReal α.1 = z i := by
    intro i hi
    obtain ⟨α, hα, hαz⟩ := hz i hi
    exact ⟨⟨α, mem_minimalMonomialFinset_iff.mpr hα⟩, hαz⟩
  choose g hg using hchoose
  let lamR : G → ℝ := fun v ↦ ∑ i ∈ t.attach, if g i.1 i.2 = v then w i.1 else 0
  have hlamR_nonneg : ∀ v : G, 0 ≤ lamR v := fun v ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw0 i.1 i.2, le_rfl]
  have hlamR_sum : ∑ v : G, lamR v = 1 := by
    calc ∑ v : G, lamR v
        = ∑ i ∈ t.attach, ∑ v : G, (if g i.1 i.2 = v then w i.1 else 0) := Finset.sum_comm
      _ = ∑ i ∈ t.attach, w i.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
      _ = ∑ i ∈ t, w i := Finset.sum_attach t w
      _ = 1 := hw1
  have hlamR_le : ∀ j : Fin d, ∑ v : G, lamR v * (v.1 j : ℝ) ≤ (a j : ℝ) := by
    intro j
    have hcomb : ∑ v : G, lamR v * (v.1 j : ℝ) = (t.centerMass w z) j := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ v : G, lamR v * (v.1 j : ℝ)
          = ∑ v : G, ∑ i ∈ t.attach, (if g i.1 i.2 = v then w i.1 else 0) * (v.1 j : ℝ) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_mul]
        _ = ∑ i ∈ t.attach, ∑ v : G, (if g i.1 i.2 = v then w i.1 else 0) * (v.1 j : ℝ) :=
              Finset.sum_comm
        _ = ∑ i ∈ t.attach, w i.1 * ((g i.1 i.2).1 j : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single (g i.1 i.2)]
              · simp
              · intro v _ hv; simp [Ne.symm hv]
              · intro hv; exact (hv (Finset.mem_univ _)).elim
        _ = ∑ i ∈ t.attach, w i.1 * z i.1 j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hgj := congr_fun (hg i.1 i.2) j
              simpa using congrArg (w i.1 * ·) hgj
        _ = ∑ i ∈ t, w i * z i j := Finset.sum_attach t (fun i ↦ w i * z i j)
    rw [hcomb]
    exact hba j
  let ιRow := G ⊕ Unit ⊕ Unit ⊕ Fin d
  let D : Matrix ιRow G ℚ := Matrix.of fun row v ↦
    match row with
    | Sum.inl v' => if v = v' then -1 else 0
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => -1
    | Sum.inr (Sum.inr (Sum.inr j)) => (v.1 j : ℚ)
  let rhs : ιRow → ℚ := fun row ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => -1
    | Sum.inr (Sum.inr (Sum.inr j)) => a j
  have hreal_sol : (D.map (Rat.cast : ℚ → ℝ)) *ᵥ lamR ≤ fun r ↦ (rhs r : ℝ) := by
    rintro (v' | ⟨⟩ | ⟨⟩ | j)
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, D, Matrix.of_apply, rhs,
        Rat.cast_zero]
      rw [Finset.sum_eq_single v']
      · simp [hlamR_nonneg v']
      · intro v _ hvv'; simp [hvv']
      · intro hv'; exact (hv' (Finset.mem_univ _)).elim
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, D, Matrix.of_apply, rhs,
        Rat.cast_one, one_mul]
      exact hlamR_sum.le
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, D, Matrix.of_apply, rhs,
        Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact hlamR_sum.ge
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, D, Matrix.of_apply, rhs,
        Rat.cast_natCast]
      simpa [mul_comm] using hlamR_le j
  have hrat_exists : ∃ lam : G → ℚ, D *ᵥ lam ≤ rhs := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨u, hu0, huD, hurhs⟩
    let uR : ιRow → ℝ := fun r ↦ (u r : ℝ)
    have huR0 : 0 ≤ uR := fun r ↦ Rat.cast_nonneg.mpr (hu0 r)
    have hdot_le : uR ⬝ᵥ ((D.map (Rat.cast : ℚ → ℝ)) *ᵥ lamR) ≤ uR ⬝ᵥ (fun r ↦ (rhs r : ℝ)) :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hreal_sol r) (huR0 r)
    have hdot_zero : uR ⬝ᵥ ((D.map (Rat.cast : ℚ → ℝ)) *ᵥ lamR) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hDT : (D.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ uR = 0 := by
        ext v
        have hv : (Dᵀ *ᵥ u) v = 0 := congr_fun huD v
        have hcast : ((Dᵀ *ᵥ u) v : ℝ) = ((D.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ uR) v := by
          simp [Matrix.mulVec, dotProduct, uR]
        rw [← hcast, hv]
        simp
      rw [hDT, zero_dotProduct]
    have hdot_neg : uR ⬝ᵥ (fun r ↦ (rhs r : ℝ)) < 0 := by
      have hcast : ((u ⬝ᵥ rhs : ℚ) : ℝ) = uR ⬝ᵥ (fun r ↦ (rhs r : ℝ)) := by
        simp [dotProduct, uR]
      rw [← hcast]
      exact_mod_cast hurhs
    linarith
  obtain ⟨lam, hlam⟩ := hrat_exists
  refine ⟨lam, ?_, ?_, ?_⟩
  · intro v'
    have h := hlam (Sum.inl v')
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, rhs] at h
    rw [Finset.sum_eq_single v'] at h
    · simp only [↓reduceIte, neg_mul, one_mul, neg_nonpos] at h
      exact h
    · intro v _ hvv'; simp [hvv']
    · intro hv'; exact (hv' (Finset.mem_univ _)).elim
  · have h1 := hlam (Sum.inr (Sum.inl ()))
    have h2 := hlam (Sum.inr (Sum.inr (Sum.inl ())))
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, rhs, one_mul, neg_mul,
      Finset.sum_neg_distrib] at h1 h2
    linarith
  · intro j
    have h := hlam (Sum.inr (Sum.inr (Sum.inr j)))
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, rhs] at h
    simpa [mul_comm] using h

/-- If `expToReal α ∈ NP(I)` for a monomial ideal `I`, then `(monomial α 1)^n ∈ I^n` for some
positive `n : ℕ`. -/
lemma exists_pow_mem_pow_of_mem_newtonPolyhedron {I : Ideal (MvPolynomial (Fin d) K)}
    {α : Fin d →₀ ℕ} (hα : expToReal α ∈ newtonPolyhedron I) :
    ∃ n : ℕ, 0 < n ∧ (monomial α (1 : K)) ^ n ∈ I ^ n := by
  classical
  have hα' : (fun j : Fin d ↦ ((α j : ℚ) : ℝ)) ∈ newtonPolyhedron I := by
    convert hα using 1
    ext j
    simp
  obtain ⟨lam, hlam0, hlam1, hlam_le⟩ := exists_rat_comb_le_of_mem_newtonPolyhedron hα'
  let G := minimalMonomialFinset I
  let N : ℕ := ∏ v : G, (lam v).den
  have hN_pos : 0 < N := Finset.prod_pos fun v _ ↦ (lam v).pos
  have hdvd : ∀ v : G, (lam v).den ∣ N := fun v ↦
    Finset.dvd_prod_of_mem (fun u : G ↦ (lam u).den) (Finset.mem_univ v)
  have hscaled_nat : ∀ v : G, ∃ k : ℕ, (k : ℚ) = (N : ℚ) * lam v := by
    intro v
    obtain ⟨m, hm⟩ := hdvd v
    have hnum_nonneg : 0 ≤ (lam v).num := Rat.num_nonneg.mpr (hlam0 v)
    refine ⟨m * (lam v).num.toNat, ?_⟩
    have hden_ne : ((lam v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lam v).den_nz
    have hnum_eq : ((lam v).num.toNat : ℚ) = ((lam v).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hrat_eq : ((lam v).num : ℚ) = lam v * ((lam v).den : ℚ) :=
      (div_eq_iff hden_ne).mp (Rat.num_div_den (lam v))
    rw [Nat.cast_mul, hnum_eq, hrat_eq, hm, Nat.cast_mul]
    ring
  choose k hk using hscaled_nat
  have hk_sum : ∑ v : G, k v = N := by
    have hq : ((∑ v : G, k v : ℕ) : ℚ) = (N : ℚ) := by
      rw [Nat.cast_sum]
      simp_rw [hk]
      rw [← Finset.mul_sum, hlam1, mul_one]
    exact Nat.cast_injective hq
  have hk_le : ∑ v : G, k v • v.1 ≤ N • α := by
    intro j
    have hsum_app : (∑ v : G, k v • v.1) j = ∑ v : G, k v * v.1 j := by
      have h1 : (∑ v : G, k v • v.1) j = ∑ v : G, (k v • v.1) j :=
        map_sum (Finsupp.applyAddHom j : (Fin d →₀ ℕ) →+ ℕ) (fun v : G ↦ k v • v.1) Finset.univ
      rw [h1]
      simp
    have hq : ((∑ v : G, k v • v.1) j : ℚ) ≤ ((N • α) j : ℚ) := by
      rw [hsum_app, Finsupp.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
      push_cast
      calc ∑ v : G, (k v : ℚ) * (v.1 j : ℚ)
          = ∑ v : G, (N : ℚ) * lam v * (v.1 j : ℚ) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [hk v]
        _ = (N : ℚ) * ∑ v : G, lam v * (v.1 j : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ ≤ (N : ℚ) * (α j : ℚ) := mul_le_mul_of_nonneg_left (hlam_le j) (Nat.cast_nonneg N)
    exact_mod_cast hq
  have hprod_mem : monomial (∑ v : G, k v • v.1) (1 : K) ∈ I ^ (∑ v : G, k v) := by
    have hgen : ∀ s : Finset G, monomial (∑ v ∈ s, k v • v.1) (1 : K) ∈ I ^ (∑ v ∈ s, k v) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert v s hvs ih =>
        rw [Finset.sum_insert hvs, Finset.sum_insert hvs, pow_add, ← mul_one (1 : K),
          ← MvPolynomial.monomial_mul_monomial]
        refine Ideal.mul_mem_mul ?_ ih
        have hvI : monomial v.1 (1 : K) ∈ I :=
          (mem_monomialUpperSet_iff).mp (minimalMonomialExponents_subset_monomialUpperSet I
            (mem_minimalMonomialFinset_iff.mp v.2))
        have hpow : (monomial v.1 (1 : K)) ^ k v = monomial (k v • v.1) (1 : K) := by
          rw [MvPolynomial.monomial_pow, one_pow]
        rw [← hpow]
        exact Ideal.pow_mem_pow hvI (k v)
    exact hgen Finset.univ
  refine ⟨N, hN_pos, ?_⟩
  rw [MvPolynomial.monomial_pow, one_pow]
  rw [hk_sum] at hprod_mem
  exact monomial_one_mem_of_le hk_le hprod_mem

/-- Monomial weight valuation on `MvPolynomial (Fin d) K` for an integral domain `K`:
if `f ^ q ∈ I.integralClosureIdeal` (`q > 0`) and `α ∈ f.support`, then
`(q : ℝ) • expToReal α ∈ newtonPolyhedron I`. -/
lemma mem_newtonPolyhedron_of_integralClosureIdeal_pow [IsDomain K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊥)
    {f : MvPolynomial (Fin d) K} {q : ℕ} (hf : f ^ q ∈ I.integralClosureIdeal)
    {α : Fin d →₀ ℕ} (hα : α ∈ f.support) :
    (q : ℝ) • expToReal α ∈ newtonPolyhedron I := by
  classical
  obtain ⟨k, A, b, hNP⟩ :=
    isRationalPolyhedron_iff_exists_int_matrix.mp (isRationalPolyhedron_newtonPolyhedron I)
  have hNP_ne : (newtonPolyhedron I).Nonempty := (newtonPolyhedron_nonempty_iff hI).mpr hne
  have hA_nonpos : ∀ i : Fin k, ∀ j : Fin d, (A i j : ℝ) ≤ 0 := by
    intro i j
    by_contra hpos
    push Not at hpos
    obtain ⟨x0, hx0⟩ := hNP_ne
    let t : ℝ := max 0 (((b i : ℝ) - ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x0) i) / (A i j : ℝ) + 1)
    have ht : 0 ≤ t := le_max_left _ _
    have hx1 : x0 + t • Pi.single j (1 : ℝ) ∈ newtonPolyhedron I := by
      refine newtonPolyhedron_upward_closed hx0 fun l ↦ ?_
      by_cases hlj : l = j <;> simp [hlj, ht]
    rw [hNP, Matrix.mem_halfspacePolyhedron_iff] at hx1
    have hi := hx1 i
    have hmul : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (x0 + t • Pi.single j (1 : ℝ))) i =
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x0) i + t * (A i j : ℝ) := by
      rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [hmul] at hi
    have ht_gt : (((b i : ℝ) - ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x0) i) / (A i j : ℝ)) < t :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hmul_gt : (b i : ℝ) - ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x0) i < t * (A i j : ℝ) :=
      (div_lt_iff₀ hpos).mp ht_gt
    linarith
  have hq_NP : expToReal (q • α) ∈ newtonPolyhedron I := by
    rw [hNP, Matrix.mem_halfspacePolyhedron_iff]
    intro i
    let w : Fin d → ℝ := fun j ↦ -(A i j : ℝ)
    have hw : ∀ j, 0 ≤ w j := fun j ↦ neg_nonneg.mpr (hA_nonpos i j)
    have hc : ∀ β ∈ monomialUpperSet I, -(b i : ℝ) ≤ w ⬝ᵥ expToReal β := by
      intro β hβ
      have hβNP : expToReal β ∈ newtonPolyhedron I := expToReal_mem_newtonPolyhedron hβ
      rw [hNP, Matrix.mem_halfspacePolyhedron_iff] at hβNP
      have hi := hβNP i
      have hneg : w ⬝ᵥ expToReal β = -(((A.map (Int.cast : ℤ → ℝ)) *ᵥ expToReal β) i) := by
        simp [w, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
      linarith
    let key : (Fin d →₀ ℕ) → ℝ ×ₗ Lex (Fin d → ℕ) :=
      fun γ ↦ toLex (w ⬝ᵥ expToReal γ, toLex (fun j ↦ γ j))
    have hkey_inj : Function.Injective key := by
      intro γ₁ γ₂ h
      have h2 : toLex (fun j ↦ γ₁ j) = toLex (fun j ↦ γ₂ j) :=
        congrArg (fun p ↦ (ofLex p).2) h
      ext j
      exact congrFun (congrArg ofLex h2) j
    have hkey_lt_add : ∀ {γ₁ γ₂ δ₁ δ₂ : Fin d →₀ ℕ},
        key γ₁ < key γ₂ → key δ₁ ≤ key δ₂ → key (γ₁ + δ₁) < key (γ₂ + δ₂) := by
      intro γ₁ γ₂ δ₁ δ₂ hγ hδ
      have hadd_lex : ∀ {u₁ u₂ v₁ v₂ : Lex (Fin d → ℕ)},
          u₁ < u₂ → v₁ ≤ v₂ → toLex (fun j ↦ ofLex u₁ j + ofLex v₁ j) <
            toLex (fun j ↦ ofLex u₂ j + ofLex v₂ j) := by
        intro u₁ u₂ v₁ v₂ hu hv
        rcases hv.eq_or_lt with rfl | hvlt
        · obtain ⟨k₀, hkeq, hklt⟩ := hu
          exact ⟨k₀, fun j hj ↦ by dsimp; rw [hkeq j hj],
            by dsimp; exact Nat.add_lt_add_right hklt _⟩
        · obtain ⟨k₁, hk₁eq, hk₁lt⟩ := hu
          obtain ⟨k₂, hk₂eq, hk₂lt⟩ := hvlt
          by_cases h12 : k₁ ≤ k₂
          · rcases h12.eq_or_lt with rfl | h12lt
            · exact ⟨k₁, fun j hj ↦ by dsimp; rw [hk₁eq j hj, hk₂eq j hj],
                by dsimp; exact Nat.add_lt_add hk₁lt hk₂lt⟩
            · exact ⟨k₁, fun j hj ↦ by dsimp; rw [hk₁eq j hj, hk₂eq j (lt_trans hj h12lt)],
                by dsimp; rw [hk₂eq k₁ h12lt]; exact Nat.add_lt_add_right hk₁lt _⟩
          · have h21lt : k₂ < k₁ := lt_of_not_ge h12
            exact ⟨k₂, fun j hj ↦ by dsimp; rw [hk₁eq j (lt_trans hj h21lt), hk₂eq j hj],
              by dsimp; rw [hk₁eq k₂ h21lt]; exact Nat.add_lt_add_left hk₂lt _⟩
      rw [Prod.Lex.lt_iff] at hγ
      rw [Prod.Lex.le_iff] at hδ
      have hdot_sum : ∀ a b : Fin d →₀ ℕ,
          (ofLex (key (a + b))).1 = (ofLex (key a)).1 + (ofLex (key b)).1 := by
        intro a b; simp [key, map_add, dotProduct_add]
      rw [Prod.Lex.lt_iff]
      rw [hdot_sum, hdot_sum]
      rcases hγ with hγ1 | ⟨hγ1, hγ2⟩
      · rcases hδ with hδ1 | ⟨hδ1, _⟩
        · exact Or.inl (add_lt_add hγ1 hδ1)
        · exact Or.inl (by linarith)
      · rcases hδ with hδ1 | ⟨hδ1, hδ2⟩
        · exact Or.inl (by linarith)
        · refine Or.inr ⟨by linarith, ?_⟩
          simpa [key, Finsupp.add_apply] using hadd_lex hγ2 hδ2
    obtain ⟨m, hm, hmin⟩ := f.support.exists_min_image key ⟨α, hα⟩
    have hpow_min : ∀ k₀ : ℕ, k₀ • m ∈ (f ^ k₀).support ∧
        ∀ β ∈ (f ^ k₀).support, key (k₀ • m) ≤ key β := by
      intro k₀
      induction k₀ with
      | zero => simp [MvPolynomial.support_one]
      | succ k₀ ih =>
        obtain ⟨hkm_mem, hkm_min⟩ := ih
        have hcoeff_km : (f ^ k₀).coeff (k₀ • m) ≠ 0 := mem_support_iff.mp hkm_mem
        have hcoeff_m : f.coeff m ≠ 0 := mem_support_iff.mp hm
        have hcoeff_succ : (f ^ (k₀ + 1)).coeff ((k₀ + 1) • m) =
            (f ^ k₀).coeff (k₀ • m) * f.coeff m := by
          rw [pow_succ, coeff_mul, add_smul, one_smul]
          rw [Finset.sum_eq_single (k₀ • m, m)]
          · intro ⟨u, v⟩ huv hne
            rw [Finset.mem_antidiagonal] at huv
            by_cases hu : u ∈ (f ^ k₀).support
            · by_cases hv : v ∈ f.support
              · have hku : key (k₀ • m) ≤ key u := hkm_min u hu
                have hmv : key m ≤ key v := hmin v hv
                have hlt : key (k₀ • m + m) < key (u + v) := by
                  rcases hku.eq_or_lt with hku_eq | hku_lt
                  · have hu_eq : k₀ • m = u := hkey_inj hku_eq
                    have hv_ne : m ≠ v := fun h ↦ hne (Prod.ext hu_eq.symm h.symm)
                    have hmv_lt : key m < key v :=
                      lt_of_le_of_ne hmv (fun h ↦ hv_ne (hkey_inj h))
                    simpa [add_comm] using hkey_lt_add hmv_lt hku
                  · exact hkey_lt_add hku_lt hmv
                rw [huv] at hlt
                exact (lt_irrefl _ hlt).elim
              · rw [notMem_support_iff.mp hv, mul_zero]
            · rw [notMem_support_iff.mp hu, zero_mul]
          · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
        refine ⟨mem_support_iff.mpr (by rw [hcoeff_succ]; exact mul_ne_zero hcoeff_km hcoeff_m), ?_⟩
        intro β hβ
        rw [pow_succ] at hβ
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hβ)
        rw [add_smul, one_smul]
        have hku : key (k₀ • m) ≤ key u := hkm_min u hu
        have hmv : key m ≤ key v := hmin v hv
        rcases hku.eq_or_lt with hku_eq | hku_lt
        · rcases hmv.eq_or_lt with hmv_eq | hmv_lt
          · rw [hkey_inj hku_eq, hkey_inj hmv_eq]
          · have hlt := hkey_lt_add hmv_lt hku
            rw [add_comm m (k₀ • m), add_comm v u] at hlt
            exact hlt.le
        · exact (hkey_lt_add hku_lt hmv).le
    have hpow_weight : ∀ (k₀ : ℕ) {g : MvPolynomial (Fin d) K}, g ∈ I ^ k₀ →
        ∀ β ∈ g.support, (k₀ : ℝ) * (-(b i : ℝ)) ≤ w ⬝ᵥ expToReal β := by
      intro k₀
      induction k₀ with
      | zero =>
        intro g _ β _
        simp only [Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (expToReal_nonneg β j)
      | succ k₀ ih =>
        intro g hg β hβ
        have hIk : IsMonomialIdeal (I ^ k₀) := hI.pow k₀
        have hmul : IsMonomialIdeal (I ^ k₀ * I) := hIk.mul hI
        rw [pow_succ] at hg
        have hβ_mem : β ∈ monomialUpperSet (I ^ k₀ * I) :=
          mem_monomialUpperSet_iff.mpr (isMonomialIdeal_iff.mp hmul hg β hβ)
        obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := (hIk.mem_monomialUpperSet_mul_iff hI).mp hβ_mem
        have h1 : (k₀ : ℝ) * (-(b i : ℝ)) ≤ w ⬝ᵥ expToReal γ₁ :=
          ih (mem_monomialUpperSet_iff.mp hγ₁) γ₁ (by simp)
        have h2 : -(b i : ℝ) ≤ w ⬝ᵥ expToReal γ₂ := hc γ₂ hγ₂
        have hmono : w ⬝ᵥ expToReal (γ₁ + γ₂) ≤ w ⬝ᵥ expToReal β := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw j)
          exact expToReal_le_iff.mpr hle j
        rw [map_add, dotProduct_add] at hmono
        push_cast
        linarith
    have hfq_wt : -(b i : ℝ) ≤ w ⬝ᵥ expToReal (q • m) := by
      rw [Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal,
        Ideal.isIntegralOverIdeal_iff] at hf
      obtain ⟨n, a, ha_mem, heq⟩ := hf
      have hterm_mem : (n + 1) • (q • m) ∈ ((f ^ q) ^ (n + 1)).support := by
        have hmul_pow : (f ^ q) ^ (n + 1) = f ^ (q * (n + 1)) := (pow_mul f q (n + 1)).symm
        rw [hmul_pow, show (n + 1) • (q • m) = (q * (n + 1)) • m by
          rw [smul_smul, mul_comm]]
        exact (hpow_min (q * (n + 1))).1
      have hsum_mem : (n + 1) • (q • m) ∈
          (∑ l ∈ Finset.range (n + 1), a l * (f ^ q) ^ (n - l)).support := by
        have hneg : (f ^ q) ^ (n + 1) =
            -(∑ l ∈ Finset.range (n + 1), a l * (f ^ q) ^ (n - l)) :=
          eq_neg_of_add_eq_zero_left heq
        rw [hneg, support_neg] at hterm_mem
        exact hterm_mem
      obtain ⟨l, hl_range, hl_mem⟩ := Finset.mem_biUnion.mp (support_sum hsum_mem)
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp (support_mul _ _ hl_mem)
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_range)
      have hu_wt : ((l + 1 : ℕ) : ℝ) * (-(b i : ℝ)) ≤ w ⬝ᵥ expToReal u :=
        hpow_weight (l + 1) (ha_mem l hl_le) u hu
      have hv_wt : ((n - l : ℕ) : ℝ) * (w ⬝ᵥ expToReal (q • m)) ≤ w ⬝ᵥ expToReal v := by
        have hv' : v ∈ (f ^ (q * (n - l))).support := by
          rw [pow_mul]; exact hv
        have hle := (hpow_min (q * (n - l))).2 v hv'
        rw [Prod.Lex.le_iff] at hle
        have h1 : w ⬝ᵥ expToReal ((q * (n - l)) • m) ≤ w ⬝ᵥ expToReal v := by
          rcases hle with hlt | ⟨heq', _⟩
          · exact hlt.le
          · exact heq'.le
        rw [show (q * (n - l)) • m = (n - l) • (q • m) by rw [smul_smul, mul_comm],
          expToReal_nsmul, dotProduct_smul, smul_eq_mul] at h1
        exact h1
      have huv_wt : ((n + 1 : ℕ) : ℝ) * (w ⬝ᵥ expToReal (q • m)) =
          w ⬝ᵥ expToReal u + w ⬝ᵥ expToReal v := by
        rw [← dotProduct_add, ← map_add, huv, expToReal_nsmul, dotProduct_smul, smul_eq_mul]
        simp only [Nat.cast_add, Nat.cast_one, expToReal_nsmul, dotProduct_smul, smul_eq_mul]
      have hnl : ((n + 1 : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) := by
        have : n + 1 = (n - l) + (l + 1) := by omega
        exact_mod_cast this
      have hl1_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
      have hmul_le : ((l + 1 : ℕ) : ℝ) * (-(b i : ℝ)) ≤
          ((l + 1 : ℕ) : ℝ) * (w ⬝ᵥ expToReal (q • m)) := by
        rw [hnl, add_mul] at huv_wt
        linarith
      exact le_of_mul_le_mul_left hmul_le hl1_pos
    have hm_le_α : w ⬝ᵥ expToReal m ≤ w ⬝ᵥ expToReal α := by
      have hle := hmin α hα
      rw [Prod.Lex.le_iff] at hle
      rcases hle with hlt | ⟨heq', _⟩
      · exact hlt.le
      · exact heq'.le
    have hq_le : w ⬝ᵥ expToReal (q • m) ≤ w ⬝ᵥ expToReal (q • α) := by
      simp only [expToReal_nsmul, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hm_le_α (Nat.cast_nonneg q)
    have hneg : w ⬝ᵥ expToReal (q • α) =
        -(((A.map (Int.cast : ℤ → ℝ)) *ᵥ expToReal (q • α)) i) := by
      simp [w, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    linarith
  rwa [expToReal_nsmul] at hq_NP

/-- If `I` is a monomial ideal in `K[x₁, ..., x_d]` over an integral domain `K`, then its integral
closure `I.integralClosureIdeal` is a monomial ideal. -/
theorem isMonomialIdeal_integralClosureIdeal [IsDomain K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    IsMonomialIdeal I.integralClosureIdeal := by
  by_cases hbot : I = ⊥
  · rw [hbot, Ideal.integralClosureIdeal_bot, nilradical_eq_zero]
    exact isMonomialIdeal_bot
  · rw [isMonomialIdeal_iff]
    intro f hf α hα
    have hf1 : f ^ 1 ∈ I.integralClosureIdeal := by simpa using hf
    have hNP := mem_newtonPolyhedron_of_integralClosureIdeal_pow hI hbot hf1 hα
    rw [Nat.cast_one, one_smul] at hNP
    obtain ⟨n, hn, hpow⟩ := exists_pow_mem_pow_of_mem_newtonPolyhedron hNP
    exact Ideal.pow_mem_pow_imp_mem_integralClosureIdeal hn hpow

/-- Lemma 2.5 (1) (`\label{lem:intclosure}`): for a monomial ideal `I` in `K[x₁, ..., x_d]` over
an integral domain `K`, `NP(I) ∩ ℕ^d = L(I.integralClosureIdeal)`. -/
theorem newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure [IsDomain K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    {α : Fin d →₀ ℕ | expToReal α ∈ newtonPolyhedron I} =
      (monomialUpperSet I.integralClosureIdeal : Set (Fin d →₀ ℕ)) := by
  classical
  ext α
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_monomialUpperSet_iff]
  constructor
  · intro hα
    obtain ⟨n, hn, hpow⟩ := exists_pow_mem_pow_of_mem_newtonPolyhedron hα
    exact Ideal.pow_mem_pow_imp_mem_integralClosureIdeal hn hpow
  · intro hα
    by_cases hbot : I = ⊥
    · rw [hbot, Ideal.integralClosureIdeal_bot, nilradical_eq_zero, Submodule.zero_eq_bot,
        Ideal.mem_bot] at hα
      exact absurd hα (by simp)
    · have h1 : (monomial α (1 : K)) ^ 1 ∈ I.integralClosureIdeal := by simpa using hα
      have hsupp : α ∈ (monomial α (1 : K)).support := by
        simp [support_monomial]
      have hNP := mem_newtonPolyhedron_of_integralClosureIdeal_pow hI hbot h1 hsupp
      simpa using hNP

/-- Remark 2.4 (`\label{rem:intclosure}`, `\label{eq:intclalt}`): for a monomial ideal `I`, its
integral closure is generated by all monomials `x^a` such that `x^(n•a) ∈ I^n` for some `n ≥ 1`. -/
theorem integralClosureIdeal_eq_span_pow_mem [IsDomain K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    I.integralClosureIdeal =
      Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        {α : Fin d →₀ ℕ | ∃ n : ℕ, 0 < n ∧ monomial (n • α) (1 : K) ∈ I ^ n}) := by
  have hmon : IsMonomialIdeal I.integralClosureIdeal := isMonomialIdeal_integralClosureIdeal hI
  have hRHS_mon : IsMonomialIdeal (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
      {α : Fin d →₀ ℕ | ∃ n : ℕ, 0 < n ∧ monomial (n • α) (1 : K) ∈ I ^ n})) :=
    isMonomialIdeal_span_monomial_image _
  rw [hmon.ext_iff hRHS_mon]
  intro α
  constructor
  · intro hα
    have hα_NP : expToReal α ∈ newtonPolyhedron I := by
      have hmem : α ∈ (monomialUpperSet I.integralClosureIdeal : Set (Fin d →₀ ℕ)) :=
        mem_monomialUpperSet_iff.mpr hα
      rw [← newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure hI] at hmem
      exact hmem
    obtain ⟨n, hn, hpow⟩ := exists_pow_mem_pow_of_mem_newtonPolyhedron hα_NP
    rw [MvPolynomial.monomial_pow, one_pow] at hpow
    exact Ideal.subset_span ⟨α, ⟨n, hn, hpow⟩, rfl⟩
  · intro hα
    have hle : Ideal.span ((fun β : Fin d →₀ ℕ ↦ monomial β (1 : K)) ''
        {β : Fin d →₀ ℕ | ∃ n : ℕ, 0 < n ∧ monomial (n • β) (1 : K) ∈ I ^ n}) ≤
        I.integralClosureIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨β, ⟨n, hn, hpow⟩, rfl⟩
      have hpow' : (monomial β (1 : K)) ^ n ∈ I ^ n := by
        rw [MvPolynomial.monomial_pow, one_pow]; exact hpow
      exact Ideal.pow_mem_pow_imp_mem_integralClosureIdeal hn hpow'
    exact hle hα

/-- Lemma 2.5 (2) (`\label{lem:intclosure}`): `NP(I.integralClosureIdeal) = NP(I)`. -/
theorem newtonPolyhedron_integralClosure [IsDomain K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    newtonPolyhedron I.integralClosureIdeal = newtonPolyhedron I := by
  apply Set.Subset.antisymm
  · rw [newtonPolyhedron_def]
    refine convexHull_min ?_ (convex_newtonPolyhedron I)
    rintro _ ⟨α, hα, rfl⟩
    rw [← newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure hI] at hα
    exact hα
  · exact newtonPolyhedron_mono (Ideal.le_integralClosureIdeal I)

/-- Lemma 2.5 (3) (`\label{lem:intclosure}`): if `0 < d` and `α` is a minimal monomial generator
exponent of `I.integralClosureIdeal`, then there exists `b ∈ np(I)` such that `b ≤ α` and
`∑ i, (α i - b i) ≤ d - 1`. -/
theorem exists_mem_newtonPolytope_le_and_sum_sub_le [IsDomain K] (hd : 0 < d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {α : Fin d →₀ ℕ} (hα : α ∈ minimalMonomialExponents I.integralClosureIdeal) :
    ∃ b ∈ newtonPolytope I, b ≤ expToReal α ∧ ∑ i : Fin d, (expToReal α i - b i) ≤ (d : ℝ) - 1 := by
  by_cases hα_in : expToReal α ∈ newtonPolytope I
  · refine ⟨expToReal α, hα_in, le_rfl, ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp [sub_nonneg.mpr hd1]
  · have hα_upper : α ∈ monomialUpperSet I.integralClosureIdeal :=
      minimalMonomialExponents_subset_monomialUpperSet _ hα
    have hα_NP : expToReal α ∈ newtonPolyhedron I := by
      have h := hα_upper
      rw [← SetLike.mem_coe,
        ← newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure hI] at h
      exact h
    obtain ⟨y, hy_np, hy_le⟩ := mem_newtonPolyhedron_iff_exists_le.mp hα_NP
    -- Every `b ∈ np(I)` with `b ≤ α` must satisfy `α i - 1 < b i` for all `i`.
    have hstrict_lower : ∀ b ∈ newtonPolytope I, b ≤ expToReal α →
        ∀ i : Fin d, expToReal α i - 1 < b i := by
      intro b hb hble i
      by_contra hnot
      push Not at hnot
      have hb0 : 0 ≤ b i := mem_nonnegOrthant_iff.mp (newtonPolytope_subset_nonnegOrthant I hb) i
      have hαi_pos : 1 ≤ α i := by
        have h1 : (1 : ℝ) ≤ (α i : ℝ) := by
          have := expToReal_apply α i
          linarith
        exact_mod_cast h1
      let α' : Fin d →₀ ℕ := α - Finsupp.single i 1
      have hα'_le : b ≤ expToReal α' := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hsub : ((α' j : ℕ) : ℝ) = ((α j : ℕ) : ℝ) - 1 := by
            simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same]
            rw [Nat.cast_sub hαi_pos, Nat.cast_one]
          rw [expToReal_apply, hsub]
          simpa [expToReal_apply] using hnot
        · have : α' j = α j := by simp [α', hji]
          rw [expToReal_apply, this]
          simpa [expToReal_apply] using hble j
      have hα'_NP : expToReal α' ∈ newtonPolyhedron I :=
        mem_newtonPolyhedron_iff_exists_le.mpr ⟨b, hb, hα'_le⟩
      have hα'_upper : α' ∈ monomialUpperSet I.integralClosureIdeal := by
        rw [← SetLike.mem_coe, ← newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure hI]
        exact hα'_NP
      have hα'_lt : α' ≤ α ∧ ¬ α ≤ α' := by
        refine ⟨tsub_le_self, fun hle ↦ ?_⟩
        have hi := hle i
        simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same] at hi
        omega
      exact hα'_lt.2 ((mem_minimalMonomialExponents_iff.mp hα).2 hα'_upper hα'_lt.1)
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      rw [hbot, newtonPolyhedron_bot] at hα_NP
      exact hα_NP
    obtain ⟨γ, hγ⟩ := (minimalMonomialFinset_nonempty_iff hI).mpr hI_ne
    rw [mem_minimalMonomialFinset_iff] at hγ
    let z : Fin d → ℝ := expToReal γ
    have hz_np : z ∈ newtonPolytope I := expToReal_mem_newtonPolytope hγ
    let Q : Set (Fin d → ℝ) := {x | ∀ i, expToReal α i - 1 ≤ x i ∧ x i ≤ expToReal α i}
    have hy_Q : y ∈ Q := fun i ↦ ⟨(hstrict_lower y hy_np hy_le i).le, hy_le i⟩
    have hz_notQ : z ∉ Q := by
      intro hzQ
      have hγ_le_α : γ ≤ α := expToReal_le_iff.mp (fun i ↦ (hzQ i).2)
      have hγ_ic : γ ∈ monomialUpperSet I.integralClosureIdeal :=
        monomialUpperSet_subset_of_le (Ideal.le_integralClosureIdeal I)
          (minimalMonomialExponents_subset_monomialUpperSet I hγ)
      have hα_eq_γ : α = γ := le_antisymm ((mem_minimalMonomialExponents_iff.mp hα).2 hγ_ic hγ_le_α)
        hγ_le_α
      exact hα_in (hα_eq_γ ▸ hz_np)
    let seg : ℝ → (Fin d → ℝ) := fun t ↦ (1 - t) • y + t • z
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∈ Q}
    have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa [seg] using hy_Q⟩⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    let tStar : ℝ := sSup S
    have htStar_ge0 : 0 ≤ tStar :=
      (le_csSup hS_bdd hS_ne.choose_spec).trans' hS_ne.choose_spec.1.1
    have htStar_le1 : tStar ≤ 1 := csSup_le hS_ne (fun _ ht ↦ ht.1.2)
    have hseg_cont : Continuous seg := by
      unfold seg
      fun_prop
    have hQ_closed : IsClosed Q := by
      have : Q = ⋂ i : Fin d, {x : Fin d → ℝ | expToReal α i - 1 ≤ x i ∧ x i ≤ expToReal α i} := by
        ext x; simp [Q]
      rw [this]
      refine isClosed_iInter fun i ↦ ?_
      exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    have hS_closed : IsClosed S := isClosed_Icc.inter (hQ_closed.preimage hseg_cont)
    have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htStar_lt1 : tStar < 1 := by
      refine lt_of_le_of_ne htStar_le1 fun h1 ↦ hz_notQ ?_
      have hQ := htStar_mem.2
      rw [h1] at hQ
      simpa [seg] using hQ
    let b : Fin d → ℝ := seg tStar
    have hb_np : b ∈ newtonPolytope I :=
      (convex_newtonPolytope I) hy_np hz_np (sub_nonneg.mpr htStar_le1) htStar_ge0 (by ring)
    have hb_le : b ≤ expToReal α := fun i ↦ (htStar_mem.2 i).2
    have hb_gt : ∀ i, expToReal α i - 1 < b i := hstrict_lower b hb_np hb_le
    have hex_hit : ∃ i : Fin d, b i = expToReal α i := by
      by_contra hno
      push Not at hno
      have hb_lt : ∀ i : Fin d, b i < expToReal α i :=
        fun i ↦ lt_of_le_of_ne (hb_le i) (hno i)
      have hopen : IsOpen {x : Fin d → ℝ | ∀ i, expToReal α i - 1 < x i ∧ x i < expToReal α i} := by
        have : {x : Fin d → ℝ | ∀ i, expToReal α i - 1 < x i ∧ x i < expToReal α i} =
            ⋂ i : Fin d, {x : Fin d → ℝ | expToReal α i - 1 < x i ∧ x i < expToReal α i} := by
          ext x; simp
        rw [this]
        refine isOpen_iInter_of_finite fun i ↦ ?_
        exact (isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_apply i) continuous_const)
      have hpre_open : IsOpen (seg ⁻¹' {x | ∀ i, expToReal α i - 1 < x i ∧ x i < expToReal α i}) :=
        hopen.preimage hseg_cont
      have ht_in : tStar ∈ seg ⁻¹' {x | ∀ i, expToReal α i - 1 < x i ∧ x i < expToReal α i} :=
        fun i ↦ ⟨hb_gt i, hb_lt i⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open tStar ht_in
      let t1 : ℝ := min 1 (tStar + δ / 2)
      have ht1_gt : tStar < t1 := lt_min htStar_lt1 (by linarith)
      have ht1_dist : dist t1 tStar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
        have : t1 ≤ tStar + δ / 2 := min_le_right _ _
        linarith
      have ht1_Q : seg t1 ∈ Q := fun i ↦
        let h := hball ht1_dist i
        ⟨h.1.le, h.2.le⟩
      have ht1_S : t1 ∈ S := ⟨⟨le_trans htStar_ge0 ht1_gt.le, min_le_left _ _⟩, ht1_Q⟩
      exact (not_lt_of_ge (le_csSup hS_bdd ht1_S)) ht1_gt
    obtain ⟨i0, hi0⟩ := hex_hit
    refine ⟨b, hb_np, hb_le, ?_⟩
    calc ∑ i : Fin d, (expToReal α i - b i)
        = (expToReal α i0 - b i0) + ∑ i ∈ Finset.univ.erase i0, (expToReal α i - b i) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      _ = ∑ i ∈ Finset.univ.erase i0, (expToReal α i - b i) := by rw [hi0, sub_self, zero_add]
      _ ≤ ∑ _i ∈ Finset.univ.erase i0, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            linarith [hb_gt i]
      _ = ((Finset.univ.erase i0).card : ℝ) := by simp
      _ = (d : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub hd, Nat.cast_one]

end IntegralClosure

end Papers.arxiv_2101_10462
