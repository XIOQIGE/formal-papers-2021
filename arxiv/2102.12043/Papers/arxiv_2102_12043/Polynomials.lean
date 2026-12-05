module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12043.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial Expansions of `f_q`, `A^a_t`, and `B^b_{n,t}`

This module establishes the algebraic polynomial identities from Sections 4.3, 4.5, and 4.6 of
`arXiv:2102.12043`:

- `fPoly`, `fCoeff`, `degTriples`: exact representation of `f_q(n_*)` as a degree-`≤ q` polynomial
  in `(n_{+-} - n_{-+}, n_{++} - n_{--}, n)` (Section 4.3, Eq. `eq:fqExpansion`, line 376).
- `homogeneousComponent_fPoly` and `fCoeff_top_degree`: exact top-degree homogeneous component of
  `f_q` and explicit coefficients `f_q^{abc} = 2 / (a! b!)` for `a + b = q`, `c = 0`, `a` odd,
  and `0` otherwise for `a + b + c = q` (Section 4.6, Eqs. `eq:FqProps`, `eq:fqabc-final`).
- `diffOp`, `binomial_diffOp_identity`: the differential operator identity
  `(x ∂_x - y ∂_y)^a (x + y)^u = ∑_{k=0}^u C(u, k) (2k - u)^a x^k y^{u-k}` (Section 4.5,
  line 416).
- `uvPoly`, `binomial_sum_eq_uvPoly`, `sketchTermA_eq_zero_of_lt`, `sketchTermA_self`, and
  `sketchTermB_eq_uvPoly`: exact evaluations of `A^a_t` (Eq. `eq:At`) and exact polynomial
  representation of `B^b_{n,t}` in `n - t` (Eq. `eq:Bt`).
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex MvPolynomial

/-! ### Part 1: Multivariate polynomial expansion and top-degree coefficients of `f_q` -/

/-- Monomial exponent `X^a Y^b N^c` in `Fin 3 →₀ ℕ`. -/
noncomputable def monom3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- Finite set of exponent triples `(a, b, c)` with `a + b + c ≤ q`. -/
def degTriples (q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (q + 1) ×ˢ Finset.range (q + 1) ×ˢ Finset.range (q + 1)).filter
    fun t ↦ t.1 + t.2.1 + t.2.2 ≤ q

/-- Membership characterization for `degTriples q`: `(a, b, c) ∈ degTriples q ↔ a + b + c ≤ q`. -/
theorem mem_degTriples_iff {q : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ degTriples q ↔ t.1 + t.2.1 + t.2.2 ≤ q := by
  simp only [degTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨⟨by omega, by omega, by omega⟩, h⟩

/-- Falling-factorial binomial polynomial `C(P, k) = (k!)⁻¹ ∏_{j=0}^{k-1} (P - j)` in
`MvPolynomial (Fin 3) ℝ`. -/
noncomputable def chooseMvPoly (k : ℕ) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
    ∏ j ∈ Finset.range k, (P - MvPolynomial.C (j : ℝ))

/-- Three-variable polynomial `F_q(X, Y, N)` representing `f_q(n_*)` with
`X = n_{+-} - n_{-+}`, `Y = n_{++} - n_{--}`, `N = n` (Eqs. `eq:fqDefinition`,
`eq:fqExpansion`). -/
noncomputable def fPoly (q : ℕ) : MvPolynomial (Fin 3) ℝ :=
  let X : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let N : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let half : MvPolynomial (Fin 3) ℝ := MvPolynomial.C ((2 : ℝ)⁻¹)
  ∑ k ∈ Finset.range (q + 1), MvPolynomial.C ((-1 : ℝ) ^ (q - k)) *
    (chooseMvPoly k (half * (N + X + Y)) * chooseMvPoly (q - k) (half * (N - X - Y)) -
     chooseMvPoly k (half * (N - X + Y)) * chooseMvPoly (q - k) (half * (N + X - Y)))

/-- Coefficient `f_q^{a,b,c}` of `X^a Y^b N^c` in `f_q` (Eq. `eq:fqExpansion`). -/
noncomputable def fCoeff (q a b c : ℕ) : ℝ :=
  (fPoly q).coeff (monom3 a b c)

private lemma monom3_apply_zero (a b c : ℕ) : monom3 a b c 0 = a := by
  simp [monom3]

private lemma monom3_apply_one (a b c : ℕ) : monom3 a b c 1 = b := by
  simp [monom3]

private lemma monom3_apply_two (a b c : ℕ) : monom3 a b c 2 = c := by
  simp [monom3]

private lemma monom3_eq_self (d : Fin 3 →₀ ℕ) : monom3 (d 0) (d 1) (d 2) = d := by
  ext i
  fin_cases i <;> simp [monom3]

private lemma finsupp_degree_fin3 (d : Fin 3 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ d.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_three]

private lemma monom3_degree (a b c : ℕ) : (monom3 a b c).degree = a + b + c := by
  rw [finsupp_degree_fin3, monom3_apply_zero, monom3_apply_one, monom3_apply_two]

private lemma totalDegree_sub_le' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hsupp : (-q).support = q.support := by
    ext d; simp [MvPolynomial.mem_support_iff]
  have hneg : (-q).totalDegree = q.totalDegree := by
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]
  exact (MvPolynomial.totalDegree_add _ _).trans (by rw [hneg])

private lemma totalDegree_prod_le' {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_sum_le' {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private lemma eval_chooseMvPoly_nat (k m : ℕ) (P : MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℝ)
    (hP : MvPolynomial.eval v P = (m : ℝ)) :
    MvPolynomial.eval v (chooseMvPoly k P) = (Nat.choose m k : ℝ) := by
  rw [chooseMvPoly, map_mul, eval_C, map_prod]
  have hprod : ∏ j ∈ Finset.range k, MvPolynomial.eval v (P - MvPolynomial.C (j : ℝ)) =
      (m.descFactorial k : ℝ) := by
    simp only [map_sub, hP, eval_C]
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
      by_cases hmr : r ≤ m
      · rw [Nat.cast_sub hmr]; ring
      · have h0 : m.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  rw [hprod]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose m k
  have hdescR : (m.descFactorial k : ℝ) = (Nat.factorial k : ℝ) * (Nat.choose m k : ℝ) := by
    exact_mod_cast hdesc
  rw [hdescR, inv_mul_cancel_left₀ hfac]

private lemma totalDegree_chooseMvPoly_le {k : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.totalDegree ≤ 1) : (chooseMvPoly k P).totalDegree ≤ k := by
  rw [chooseMvPoly]
  calc
    (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
        ∏ j ∈ Finset.range k, (P - MvPolynomial.C (j : ℝ))).totalDegree
      ≤ (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) : MvPolynomial (Fin 3) ℝ).totalDegree +
        (∏ j ∈ Finset.range k, (P - MvPolynomial.C (j : ℝ))).totalDegree := totalDegree_mul _ _
    _ = (∏ j ∈ Finset.range k, (P - MvPolynomial.C (j : ℝ))).totalDegree := by
        rw [totalDegree_C, zero_add]
    _ ≤ ∑ j ∈ Finset.range k, (P - MvPolynomial.C (j : ℝ)).totalDegree :=
        totalDegree_prod_le' _ _
    _ ≤ ∑ _j ∈ Finset.range k, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hCj : (MvPolynomial.C (j : ℝ) : MvPolynomial (Fin 3) ℝ).totalDegree = 0 :=
          totalDegree_C _
        calc
          (P - MvPolynomial.C (j : ℝ)).totalDegree
            ≤ max P.totalDegree (MvPolynomial.C (j : ℝ) : MvPolynomial (Fin 3) ℝ).totalDegree :=
              totalDegree_sub_le' _ _
          _ ≤ 1 := by rw [hCj]; exact max_le hP (Nat.zero_le 1)
    _ = k := by simp

private lemma isHomogeneous_lin (a b c : ℝ) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 3) +
      MvPolynomial.C c * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 1 := by
  have h0 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 3)).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 3) a).mul (isHomogeneous_X ℝ (0 : Fin 3))
  have h1 : (MvPolynomial.C b * MvPolynomial.X (1 : Fin 3)).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 3) b).mul (isHomogeneous_X ℝ (1 : Fin 3))
  have h2 : (MvPolynomial.C c * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 3) c).mul (isHomogeneous_X ℝ (2 : Fin 3))
  exact (h0.add h1).add h2

private lemma totalDegree_le_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) : p.totalDegree ≤ n := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  have hdeg := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply] at hdeg
  simpa using le_of_eq hdeg

/-- The total degree of `fPoly q` is at most `q`. -/
theorem totalDegree_fPoly_le (q : ℕ) : (fPoly q).totalDegree ≤ q := by
  unfold fPoly
  have hlin : ∀ (a b c : ℝ),
      (MvPolynomial.C ((2 : ℝ)⁻¹) *
        (MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) +
          MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) +
          MvPolynomial.C b * MvPolynomial.X (1 : Fin 3))).totalDegree ≤ 1 := by
    intro a b c
    have hH : (MvPolynomial.C ((2 : ℝ)⁻¹) *
        (MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) +
          MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) +
          MvPolynomial.C b * MvPolynomial.X (1 : Fin 3))).IsHomogeneous 1 := by
      have hsum : (MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) +
          MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) +
          MvPolynomial.C b * MvPolynomial.X (1 : Fin 3)) =
          (MvPolynomial.C a * MvPolynomial.X (0 : Fin 3) +
            MvPolynomial.C b * MvPolynomial.X (1 : Fin 3) +
            MvPolynomial.C c * MvPolynomial.X (2 : Fin 3)) := by ring
      rw [hsum]
      simpa using (isHomogeneous_C (Fin 3) ((2 : ℝ)⁻¹)).mul (isHomogeneous_lin a b c)
    exact totalDegree_le_of_isHomogeneous hH
  have h1 : (MvPolynomial.C ((2 : ℝ)⁻¹) *
      (MvPolynomial.X 2 + MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 1 := by
    simpa using hlin 1 1 1
  have h2 : (MvPolynomial.C ((2 : ℝ)⁻¹) *
      (MvPolynomial.X 2 - MvPolynomial.X 0 - MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 1 := by
    have : (MvPolynomial.X 2 - MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) =
        MvPolynomial.C 1 * MvPolynomial.X 2 + MvPolynomial.C (-1) * MvPolynomial.X 0 +
          MvPolynomial.C (-1) * MvPolynomial.X 1 := by
      simp [sub_eq_add_neg]
    rw [this]; exact hlin (-1) (-1) 1
  have h3 : (MvPolynomial.C ((2 : ℝ)⁻¹) *
      (MvPolynomial.X 2 - MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 1 := by
    have : (MvPolynomial.X 2 - MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) =
        MvPolynomial.C 1 * MvPolynomial.X 2 + MvPolynomial.C (-1) * MvPolynomial.X 0 +
          MvPolynomial.C 1 * MvPolynomial.X 1 := by
      simp [sub_eq_add_neg]
    rw [this]; exact hlin (-1) 1 1
  have h4 : (MvPolynomial.C ((2 : ℝ)⁻¹) *
      (MvPolynomial.X 2 + MvPolynomial.X 0 - MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 1 := by
    have : (MvPolynomial.X 2 + MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) =
        MvPolynomial.C 1 * MvPolynomial.X 2 + MvPolynomial.C 1 * MvPolynomial.X 0 +
          MvPolynomial.C (-1) * MvPolynomial.X 1 := by
      simp [sub_eq_add_neg]
    rw [this]; exact hlin 1 (-1) 1
  refine (totalDegree_sum_le' _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_chooseMvPoly_le (k := k) h1
    have := totalDegree_chooseMvPoly_le (k := q - k) h2
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_chooseMvPoly_le (k := k) h3
    have := totalDegree_chooseMvPoly_le (k := q - k) h4
    omega

/-- Exact polynomial expansion of `f_q(n_*)` in `(n_{+-} - n_{-+}, n_{++} - n_{--}, n)`
(Section 4.3, Eq. `eq:fqExpansion`, line 376). -/
theorem fSketch_eq_sum_fCoeff {n q : ℕ} {m : Sketch} (hm : m ∈ validSketches n) :
    fSketch q m = ∑ t ∈ degTriples q,
      fCoeff q t.1 t.2.1 t.2.2 *
        ((((m (false, true) : ℤ) - (m (true, false) : ℤ) : ℤ) : ℝ) ^ t.1) *
        ((((m (false, false) : ℤ) - (m (true, true) : ℤ) : ℤ) : ℝ) ^ t.2.1) *
        ((n : ℝ) ^ t.2.2) := by
  have hsum : m (false, false) + m (false, true) + m (true, false) + m (true, true) = n := by
    have := mem_validSketches_iff.mp hm
    rw [Fintype.sum_prod_type] at this
    simp only [Fintype.sum_bool] at this
    omega
  let v : Fin 3 → ℝ := ![
    (((m (false, true) : ℤ) - (m (true, false) : ℤ) : ℤ) : ℝ),
    (((m (false, false) : ℤ) - (m (true, true) : ℤ) : ℤ) : ℝ),
    (n : ℝ)]
  have hv0 : v 0 = (m (false, true) : ℝ) - (m (true, false) : ℝ) := by simp [v]
  have hv1 : v 1 = (m (false, false) : ℝ) - (m (true, true) : ℝ) := by simp [v]
  have hv2 : v 2 = (n : ℝ) := by simp [v]
  have hsumR : (m (false, false) : ℝ) + (m (false, true) : ℝ) +
      (m (true, false) : ℝ) + (m (true, true) : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have heval_fPoly : MvPolynomial.eval v (fPoly q) = fSketch q m := by
    rw [fPoly, fSketch_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, eval_C, map_sub]
    have ha1 : MvPolynomial.eval v (MvPolynomial.C ((2 : ℝ)⁻¹) *
        (MvPolynomial.X 2 + MvPolynomial.X 0 + MvPolynomial.X 1)) =
        ((m (false, false) + m (false, true) : ℕ) : ℝ) := by
      simp only [map_mul, map_add, eval_C, eval_X, hv0, hv1, hv2, Nat.cast_add]; linarith
    have ha2 : MvPolynomial.eval v (MvPolynomial.C ((2 : ℝ)⁻¹) *
        (MvPolynomial.X 2 - MvPolynomial.X 0 - MvPolynomial.X 1)) =
        ((m (true, false) + m (true, true) : ℕ) : ℝ) := by
      simp only [map_mul, map_sub, eval_C, eval_X, hv0, hv1, hv2, Nat.cast_add]; linarith
    have hb1 : MvPolynomial.eval v (MvPolynomial.C ((2 : ℝ)⁻¹) *
        (MvPolynomial.X 2 - MvPolynomial.X 0 + MvPolynomial.X 1)) =
        ((m (false, false) + m (true, false) : ℕ) : ℝ) := by
      simp only [map_mul, map_add, map_sub, eval_C, eval_X, hv0, hv1, hv2, Nat.cast_add]; linarith
    have hb2 : MvPolynomial.eval v (MvPolynomial.C ((2 : ℝ)⁻¹) *
        (MvPolynomial.X 2 + MvPolynomial.X 0 - MvPolynomial.X 1)) =
        ((m (false, true) + m (true, true) : ℕ) : ℝ) := by
      simp only [map_mul, map_add, map_sub, eval_C, eval_X, hv0, hv1, hv2, Nat.cast_add]; linarith
    rw [eval_chooseMvPoly_nat k _ _ v ha1, eval_chooseMvPoly_nat (q - k) _ _ v ha2,
      eval_chooseMvPoly_nat k _ _ v hb1, eval_chooseMvPoly_nat (q - k) _ _ v hb2]
    push_cast
    rfl
  rw [← heval_fPoly, MvPolynomial.eval_eq']
  have hsub : (fPoly q).support ⊆ (degTriples q).image (fun t ↦ monom3 t.1 t.2.1 t.2.2) := by
    intro d hd
    have hdeg : d.degree ≤ q := by
      have := totalDegree_fPoly_le q
      exact (MvPolynomial.le_totalDegree hd).trans this
    have hdsum : d 0 + d 1 + d 2 = d.degree := (finsupp_degree_fin3 d).symm
    rw [Finset.mem_image]
    refine ⟨(d 0, d 1, d 2), ?_, monom3_eq_self d⟩
    simp only [degTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [fCoeff, Fin.prod_univ_three, monom3_apply_zero, monom3_apply_one, monom3_apply_two,
        hv0, hv1, hv2]
      push_cast
      ring
    · intro t₁ _ t₂ _ hEq
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hEq
      simp only [monom3_apply_zero, monom3_apply_one, monom3_apply_two] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

private lemma homogeneousComponent_mul_of_totalDegree_le {σ R : Type*} [CommSemiring R]
    {A B : MvPolynomial σ R} {k l : ℕ} (hA : A.totalDegree ≤ k) (hB : B.totalDegree ≤ l) :
    homogeneousComponent (k + l) (A * B) = homogeneousComponent k A * homogeneousComponent l B := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hsum : x.1.degree + x.2.degree = k + l := by
      have hadd := Finset.mem_antidiagonal.mp hx
      rw [← hadd, map_add] at hd
      exact hd
    by_cases h1 : x.1.degree = k
    · have h2 : x.2.degree = l := by omega
      simp [h1, h2]
    · by_cases hA0 : A.coeff x.1 = 0
      · simp [hA0]
      · by_cases hB0 : B.coeff x.2 = 0
        · simp [hB0]
        · have hx1 : x.1.degree ≤ k :=
            (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hA0)).trans hA
          have hx2 : x.2.degree ≤ l :=
            (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hB0)).trans hB
          omega
  · symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hd
      rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2]
    · simp
    · simp
    · simp

private lemma homogeneousComponent_chooseMvPoly {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous 1) (k : ℕ) :
    homogeneousComponent k (chooseMvPoly k P) =
      MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) * P ^ k := by
  rw [chooseMvPoly, homogeneousComponent_C_mul]
  congr 1
  have hPdeg : P.totalDegree ≤ 1 := totalDegree_le_of_isHomogeneous hP
  induction k with
  | zero => simp [homogeneousComponent_zero]
  | succ r ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hprod_deg : (∏ j ∈ Finset.range r, (P - MvPolynomial.C (j : ℝ))).totalDegree ≤ r := by
      calc
        (∏ j ∈ Finset.range r, (P - MvPolynomial.C (j : ℝ))).totalDegree
          ≤ ∑ j ∈ Finset.range r, (P - MvPolynomial.C (j : ℝ)).totalDegree :=
            totalDegree_prod_le' _ _
        _ ≤ ∑ _j ∈ Finset.range r, 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := totalDegree_sub_le' P (MvPolynomial.C (j : ℝ))
            rw [totalDegree_C] at h1
            exact h1.trans (max_le hPdeg (Nat.zero_le 1))
        _ = r := by simp
    have hlin_deg : (P - MvPolynomial.C (r : ℝ)).totalDegree ≤ 1 :=
      (totalDegree_sub_le' _ _).trans (by rw [totalDegree_C]; exact max_le hPdeg (Nat.zero_le 1))
    rw [homogeneousComponent_mul_of_totalDegree_le hprod_deg hlin_deg, ih]
    congr 1
    rw [map_sub, homogeneousComponent_eq_self hP]
    have hC0 : homogeneousComponent 1 (MvPolynomial.C (r : ℝ) : MvPolynomial (Fin 3) ℝ) = 0 :=
      homogeneousComponent_eq_zero 1 _ (by rw [totalDegree_C]; omega)
    rw [hC0, sub_zero]

/-- Exact homogeneous degree-`q` part of `fPoly q` (Section 4.6, Eq. `eq:FqProps`, line 501):
`homogeneousComponent q (fPoly q) = ∑_{a odd, a ≤ q} (2 / (a! (q - a)!)) X^a Y^{q-a}`. -/
theorem homogeneousComponent_fPoly (q : ℕ) :
    homogeneousComponent q (fPoly q) =
      ∑ a ∈ (Finset.Icc 0 q).filter Odd,
        MvPolynomial.C (2 / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ))) *
          MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (q - a) := by
  let X : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let N : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let half : MvPolynomial (Fin 3) ℝ := MvPolynomial.C ((2 : ℝ)⁻¹)
  let P₁ : MvPolynomial (Fin 3) ℝ := half * (N + X + Y)
  let P₂ : MvPolynomial (Fin 3) ℝ := half * (N - X - Y)
  let Q₁ : MvPolynomial (Fin 3) ℝ := half * (N - X + Y)
  let Q₂ : MvPolynomial (Fin 3) ℝ := half * (N + X - Y)
  have hhom : ∀ a b c : ℝ,
      (half * (MvPolynomial.C c * N + MvPolynomial.C a * X +
        MvPolynomial.C b * Y)).IsHomogeneous 1 := by
    intro a b c
    have hsum : MvPolynomial.C c * N + MvPolynomial.C a * X + MvPolynomial.C b * Y =
        MvPolynomial.C a * X + MvPolynomial.C b * Y + MvPolynomial.C c * N := by ring
    rw [hsum]
    simpa [half] using (isHomogeneous_C (Fin 3) ((2 : ℝ)⁻¹)).mul (isHomogeneous_lin a b c)
  have hP₁ : P₁.IsHomogeneous 1 := by simpa [P₁, N, X, Y] using hhom 1 1 1
  have hP₂ : P₂.IsHomogeneous 1 := by
    have : P₂ = half * (MvPolynomial.C 1 * N + MvPolynomial.C (-1) * X +
        MvPolynomial.C (-1) * Y) := by simp [P₂, sub_eq_add_neg]
    rw [this]; exact hhom (-1) (-1) 1
  have hQ₁ : Q₁.IsHomogeneous 1 := by
    have : Q₁ = half * (MvPolynomial.C 1 * N + MvPolynomial.C (-1) * X +
        MvPolynomial.C 1 * Y) := by simp [Q₁, sub_eq_add_neg]
    rw [this]; exact hhom (-1) 1 1
  have hQ₂ : Q₂.IsHomogeneous 1 := by
    have : Q₂ = half * (MvPolynomial.C 1 * N + MvPolynomial.C 1 * X +
        MvPolynomial.C (-1) * Y) := by simp [Q₂, sub_eq_add_neg]
    rw [this]; exact hhom 1 (-1) 1
  have hstep1 : homogeneousComponent q (fPoly q) =
      MvPolynomial.C ((Nat.factorial q : ℝ)⁻¹) * ((X + Y) ^ q - (Y - X) ^ q) := by
    rw [fPoly, map_sum]
    have hterm : ∀ k ∈ Finset.range (q + 1),
        homogeneousComponent q (MvPolynomial.C ((-1 : ℝ) ^ (q - k)) *
          (chooseMvPoly k P₁ * chooseMvPoly (q - k) P₂ -
            chooseMvPoly k Q₁ * chooseMvPoly (q - k) Q₂)) =
        MvPolynomial.C ((Nat.factorial q : ℝ)⁻¹) *
          (((Nat.choose q k : ℕ) : MvPolynomial (Fin 3) ℝ) *
            (P₁ ^ k * (-P₂) ^ (q - k) - Q₁ ^ k * (-Q₂) ^ (q - k))) := by
      intro k hk
      have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [homogeneousComponent_C_mul, map_sub]
      have hqk : k + (q - k) = q := Nat.add_sub_of_le hkq
      have hmulP : homogeneousComponent q (chooseMvPoly k P₁ * chooseMvPoly (q - k) P₂) =
          homogeneousComponent k (chooseMvPoly k P₁) *
            homogeneousComponent (q - k) (chooseMvPoly (q - k) P₂) := by
        have h := homogeneousComponent_mul_of_totalDegree_le
          (totalDegree_chooseMvPoly_le (k := k) (totalDegree_le_of_isHomogeneous hP₁))
          (totalDegree_chooseMvPoly_le (k := q - k) (totalDegree_le_of_isHomogeneous hP₂))
        rwa [hqk] at h
      have hmulQ : homogeneousComponent q (chooseMvPoly k Q₁ * chooseMvPoly (q - k) Q₂) =
          homogeneousComponent k (chooseMvPoly k Q₁) *
            homogeneousComponent (q - k) (chooseMvPoly (q - k) Q₂) := by
        have h := homogeneousComponent_mul_of_totalDegree_le
          (totalDegree_chooseMvPoly_le (k := k) (totalDegree_le_of_isHomogeneous hQ₁))
          (totalDegree_chooseMvPoly_le (k := q - k) (totalDegree_le_of_isHomogeneous hQ₂))
        rwa [hqk] at h
      rw [hmulP, hmulQ, homogeneousComponent_chooseMvPoly hP₁,
        homogeneousComponent_chooseMvPoly hP₂, homogeneousComponent_chooseMvPoly hQ₁,
        homogeneousComponent_chooseMvPoly hQ₂]
      have hchoose : ((Nat.factorial k : ℝ)⁻¹ * (Nat.factorial (q - k) : ℝ)⁻¹) =
          (Nat.factorial q : ℝ)⁻¹ * (Nat.choose q k : ℝ) := by
        have hspec := Nat.choose_mul_factorial_mul_factorial hkq
        have hspecR : (Nat.choose q k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (q - k) : ℝ) =
            (Nat.factorial q : ℝ) := by exact_mod_cast hspec
        have hk0 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        have hqk0 : (Nat.factorial (q - k) : ℝ) ≠ 0 := by positivity
        have hq0 : (Nat.factorial q : ℝ) ≠ 0 := by positivity
        field_simp
        linarith
      have hneg : ∀ A : MvPolynomial (Fin 3) ℝ, (-A) ^ (q - k) =
          MvPolynomial.C ((-1 : ℝ) ^ (q - k)) * A ^ (q - k) := fun A ↦ by
        rw [neg_eq_neg_one_mul, mul_pow, ← map_one MvPolynomial.C, ← map_neg, ← map_pow]
      rw [hneg P₂, hneg Q₂]
      have hCchoose : ((Nat.choose q k : ℕ) : MvPolynomial (Fin 3) ℝ) =
          MvPolynomial.C (Nat.choose q k : ℝ) := by rw [map_natCast]
      rw [hCchoose]
      have hCmul : (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
          MvPolynomial.C ((Nat.factorial (q - k) : ℝ)⁻¹) : MvPolynomial (Fin 3) ℝ) =
          MvPolynomial.C ((Nat.factorial q : ℝ)⁻¹) * MvPolynomial.C (Nat.choose q k : ℝ) := by
        rw [← map_mul, ← map_mul, hchoose]
      calc
        MvPolynomial.C ((-1 : ℝ) ^ (q - k)) *
            (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) * P₁ ^ k *
                (MvPolynomial.C ((Nat.factorial (q - k) : ℝ)⁻¹) * P₂ ^ (q - k)) -
              MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) * Q₁ ^ k *
                (MvPolynomial.C ((Nat.factorial (q - k) : ℝ)⁻¹) * Q₂ ^ (q - k)))
          = (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
              MvPolynomial.C ((Nat.factorial (q - k) : ℝ)⁻¹)) *
            (P₁ ^ k * (MvPolynomial.C ((-1 : ℝ) ^ (q - k)) * P₂ ^ (q - k)) -
              Q₁ ^ k * (MvPolynomial.C ((-1 : ℝ) ^ (q - k)) * Q₂ ^ (q - k))) := by ring
        _ = MvPolynomial.C ((Nat.factorial q : ℝ)⁻¹) *
            (MvPolynomial.C (Nat.choose q k : ℝ) *
              (P₁ ^ k * (MvPolynomial.C ((-1 : ℝ) ^ (q - k)) * P₂ ^ (q - k)) -
                Q₁ ^ k * (MvPolynomial.C ((-1 : ℝ) ^ (q - k)) * Q₂ ^ (q - k)))) := by
            rw [hCmul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hsplit : ∑ k ∈ Finset.range (q + 1),
        ((Nat.choose q k : ℕ) : MvPolynomial (Fin 3) ℝ) *
          (P₁ ^ k * (-P₂) ^ (q - k) - Q₁ ^ k * (-Q₂) ^ (q - k)) =
        (P₁ + (-P₂)) ^ q - (Q₁ + (-Q₂)) ^ q := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [add_pow P₁ (-P₂) q, add_pow Q₁ (-Q₂) q]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have hPdiff : P₁ + (-P₂) = X + Y := by
      dsimp only [P₁, P₂, half]
      have h2 : (MvPolynomial.C ((2 : ℝ)⁻¹) : MvPolynomial (Fin 3) ℝ) * MvPolynomial.C (2 : ℝ) =
          1 := by
        rw [← map_mul]; norm_num
      have htwo : MvPolynomial.C (2 : ℝ) * (X + Y) = (X + Y) + (X + Y) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
      calc
        MvPolynomial.C ((2 : ℝ)⁻¹) * (N + X + Y) + -(MvPolynomial.C ((2 : ℝ)⁻¹) * (N - X - Y))
          = MvPolynomial.C ((2 : ℝ)⁻¹) * ((X + Y) + (X + Y)) := by ring
        _ = MvPolynomial.C ((2 : ℝ)⁻¹) * (MvPolynomial.C (2 : ℝ) * (X + Y)) := by rw [← htwo]
        _ = (MvPolynomial.C ((2 : ℝ)⁻¹) * MvPolynomial.C (2 : ℝ)) * (X + Y) := by ring
        _ = X + Y := by rw [h2, one_mul]
    have hQdiff : Q₁ + (-Q₂) = Y - X := by
      dsimp only [Q₁, Q₂, half]
      have h2 : (MvPolynomial.C ((2 : ℝ)⁻¹) : MvPolynomial (Fin 3) ℝ) * MvPolynomial.C (2 : ℝ) =
          1 := by
        rw [← map_mul]; norm_num
      have htwo : MvPolynomial.C (2 : ℝ) * (Y - X) = (Y - X) + (Y - X) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
      calc
        MvPolynomial.C ((2 : ℝ)⁻¹) * (N - X + Y) + -(MvPolynomial.C ((2 : ℝ)⁻¹) * (N + X - Y))
          = MvPolynomial.C ((2 : ℝ)⁻¹) * ((Y - X) + (Y - X)) := by ring
        _ = MvPolynomial.C ((2 : ℝ)⁻¹) * (MvPolynomial.C (2 : ℝ) * (Y - X)) := by rw [← htwo]
        _ = (MvPolynomial.C ((2 : ℝ)⁻¹) * MvPolynomial.C (2 : ℝ)) * (Y - X) := by ring
        _ = Y - X := by rw [h2, one_mul]
    rw [hPdiff, hQdiff]
  rw [hstep1]
  have hbinom : (X + Y) ^ q - (Y - X) ^ q =
      ∑ a ∈ (Finset.Icc 0 q).filter Odd,
        MvPolynomial.C (2 * (Nat.choose q a : ℝ)) * X ^ a * Y ^ (q - a) := by
    rw [add_pow X Y q, show Y - X = (-X) + Y by ring, add_pow (-X) Y q,
      ← Finset.sum_sub_distrib, show Finset.range (q + 1) = Finset.Icc 0 q by ext a; simp]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hneg : (-X) ^ a = MvPolynomial.C ((-1 : ℝ) ^ a) * X ^ a := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_one MvPolynomial.C, ← map_neg, ← map_pow]
    rw [hneg]
    have hCchoose : ((Nat.choose q a : ℕ) : MvPolynomial (Fin 3) ℝ) =
        MvPolynomial.C (Nat.choose q a : ℝ) := by rw [map_natCast]
    rw [hCchoose]
    by_cases hodd : Odd a
    · simp only [hodd, ↓reduceIte, hodd.neg_one_pow, map_neg, map_one, map_mul,
        show (2 : ℝ) = 1 + 1 by norm_num, map_add]
      ring
    · simp only [hodd, ↓reduceIte, (Nat.not_odd_iff_even.mp hodd).neg_one_pow, map_one]
      ring
  rw [hbinom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hcoef : (Nat.factorial q : ℝ)⁻¹ * (2 * (Nat.choose q a : ℝ)) =
      2 / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ)) := by
    have hspec : (Nat.choose q a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ) =
        (Nat.factorial q : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial haq
    have ha0 : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have hqa0 : (Nat.factorial (q - a) : ℝ) ≠ 0 := by positivity
    have hq0 : (Nat.factorial q : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  rw [← mul_assoc, ← mul_assoc, ← map_mul, hcoef]

/-- Exact top-degree coefficients `f_q^{a,b,c}` for `a + b + c = q` (Section 4.6, Eq.
`eq:fqabc-final`, lines 507–510). -/
theorem fCoeff_top_degree {q a b c : ℕ} (hsum : a + b + c = q) :
    fCoeff q a b c =
      if c = 0 ∧ Odd a then 2 / ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) else 0 := by
  have hdeg : (monom3 a b c).degree = q := by rw [monom3_degree, hsum]
  have hcoeff : fCoeff q a b c = (homogeneousComponent q (fPoly q)).coeff (monom3 a b c) := by
    rw [coeff_homogeneousComponent, fCoeff]
    simp [hdeg]
  rw [hcoeff, homogeneousComponent_fPoly, MvPolynomial.coeff_sum]
  have hmonom : ∀ k : ℕ,
      (MvPolynomial.C (2 / ((Nat.factorial k : ℝ) * (Nat.factorial (q - k) : ℝ))) *
          MvPolynomial.X (0 : Fin 3) ^ k * MvPolynomial.X (1 : Fin 3) ^ (q - k)).coeff
        (monom3 a b c) =
      if k = a ∧ q - k = b ∧ c = 0 then
        2 / ((Nat.factorial k : ℝ) * (Nat.factorial (q - k) : ℝ)) else 0 := by
    intro k
    have hterm : MvPolynomial.C (2 / ((Nat.factorial k : ℝ) * (Nat.factorial (q - k) : ℝ))) *
          MvPolynomial.X (0 : Fin 3) ^ k * MvPolynomial.X (1 : Fin 3) ^ (q - k) =
        MvPolynomial.monomial (monom3 k (q - k) 0)
          (2 / ((Nat.factorial k : ℝ) * (Nat.factorial (q - k) : ℝ))) := by
      rw [monom3, Finsupp.single_zero, add_zero, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one, mul_one]
    rw [hterm, MvPolynomial.coeff_monomial]
    have hiff : monom3 k (q - k) 0 = monom3 a b c ↔ k = a ∧ q - k = b ∧ c = 0 := by
      constructor
      · intro h
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
        have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
        simp only [monom3_apply_zero, monom3_apply_one, monom3_apply_two] at h0 h1 h2
        exact ⟨h0, h1, h2.symm⟩
      · rintro ⟨rfl, h1, rfl⟩
        rw [h1]
    simp [hiff]
  simp_rw [hmonom]
  by_cases hc : c = 0 ∧ Odd a
  · rcases hc with ⟨rfl, hodd⟩
    have ha_mem : a ∈ (Finset.Icc 0 q).filter Odd := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.zero_le a, by omega⟩, hodd⟩
    simp only [hodd, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · have hqa : q - a = b := by omega
      simp [hqa]
    · intro k _ hka
      simp [hka]
    · intro hnot; exact absurd ha_mem hnot
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    split_ifs with h
    · exfalso
      rcases h with ⟨rfl, _, rfl⟩
      exact hc ⟨rfl, (Finset.mem_filter.mp hk).2⟩
    · rfl

/-! ### Part 2: Differential operator identity and `(U, V)` expansion for `A^a_t`, `B^b_{n,t}` -/

/-- Algebraic differential operator `D = x ∂_x - y ∂_y` on `MvPolynomial Bool ℂ`
(Section 4.5, line 416), where `false` encodes `x` and `true` encodes `y`. -/
noncomputable def diffOp : MvPolynomial Bool ℂ →ₗ[ℂ] MvPolynomial Bool ℂ :=
  LinearMap.mulLeft ℂ (MvPolynomial.X false) ∘ₗ (MvPolynomial.pderiv false).toLinearMap -
  LinearMap.mulLeft ℂ (MvPolynomial.X true) ∘ₗ (MvPolynomial.pderiv true).toLinearMap

private lemma diffOp_apply (P : MvPolynomial Bool ℂ) :
    diffOp P = MvPolynomial.X false * MvPolynomial.pderiv false P -
      MvPolynomial.X true * MvPolynomial.pderiv true P := by rfl

private lemma diffOp_mul (P Q : MvPolynomial Bool ℂ) :
    diffOp (P * Q) = diffOp P * Q + P * diffOp Q := by
  simp only [diffOp_apply, Derivation.leibniz]
  ring

private lemma diffOp_X_false : diffOp (MvPolynomial.X false) = MvPolynomial.X false := by
  simp [diffOp_apply]

private lemma diffOp_X_true : diffOp (MvPolynomial.X true) = -MvPolynomial.X true := by
  simp [diffOp_apply]

private lemma diffOp_pow (P : MvPolynomial Bool ℂ) :
    ∀ k : ℕ, diffOp (P ^ k) = (k : MvPolynomial Bool ℂ) * P ^ (k - 1) * diffOp P
  | 0 => by simp [diffOp_apply]
  | k + 1 => by
    rw [pow_succ, diffOp_mul, diffOp_pow P k, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ P m]
      ring

private lemma diffOp_monom_xy (k l : ℕ) :
    diffOp (MvPolynomial.X false ^ k * MvPolynomial.X true ^ l) =
      (((k : ℤ) - (l : ℤ) : ℤ) : MvPolynomial Bool ℂ) *
        (MvPolynomial.X false ^ k * MvPolynomial.X true ^ l) := by
  rw [diffOp_mul, diffOp_pow, diffOp_pow, diffOp_X_false, diffOp_X_true]
  cases k with
  | zero =>
    cases l with
    | zero => simp
    | succ l' =>
      simp only [Nat.cast_zero, zero_mul, Nat.add_sub_cancel, pow_zero, one_mul, zero_sub,
        Int.cast_neg, Int.cast_natCast]
      rw [pow_succ (MvPolynomial.X true) l']
      ring
  | succ k' =>
    cases l with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, pow_zero, mul_one,
        Int.cast_natCast, sub_zero]
      rw [pow_succ (MvPolynomial.X false) k']
      ring
    | succ l' =>
      simp only [Nat.add_sub_cancel, Int.cast_sub, Int.cast_natCast]
      rw [pow_succ (MvPolynomial.X false) k', pow_succ (MvPolynomial.X true) l']
      ring

/-- Differential operator identity (Section 4.5, line 416):
`∑_{k=0}^u C(u, k) (2k - u)^a x^k y^{u-k} = ((x ∂_x - y ∂_y)^a (x + y)^u)|_{x, y}`. -/
theorem binomial_diffOp_identity (u a : ℕ) (x y : ℂ) :
    ∑ k ∈ Finset.range (u + 1),
        ((Nat.choose u k : ℕ) : ℂ) * (((k : ℤ) - ((u - k : ℕ) : ℤ) : ℤ) : ℂ) ^ a *
          x ^ k * y ^ (u - k) =
      MvPolynomial.eval (fun b ↦ if b then y else x)
        ((diffOp^[a]) ((MvPolynomial.X false + MvPolynomial.X true) ^ u)) := by
  suffices hpoly : (diffOp^[a]) ((MvPolynomial.X false + MvPolynomial.X true) ^ u) =
      ∑ k ∈ Finset.range (u + 1),
        ((Nat.choose u k : ℕ) : MvPolynomial Bool ℂ) *
          (((k : ℤ) - ((u - k : ℕ) : ℤ) : ℤ) : MvPolynomial Bool ℂ) ^ a *
          (MvPolynomial.X false ^ k * MvPolynomial.X true ^ (u - k)) by
    rw [hpoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, map_natCast, map_intCast, eval_X, Bool.false_eq_true, ↓reduceIte]
    ring
  induction a with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hC : ((Nat.choose u k : ℕ) : MvPolynomial Bool ℂ) *
        (((k : ℤ) - ((u - k : ℕ) : ℤ) : ℤ) : MvPolynomial Bool ℂ) ^ r =
        MvPolynomial.C (((Nat.choose u k : ℕ) : ℂ) *
          (((k : ℤ) - ((u - k : ℕ) : ℤ) : ℤ) : ℂ) ^ r) := by
      simp [map_mul, map_pow, map_natCast]
    rw [hC, ← smul_eq_C_mul, map_smul, diffOp_monom_xy, smul_eq_C_mul, ← hC, pow_succ]
    ring

/-- Polynomials `p_{a,j}(u) ∈ ℤ[u]` describing the exact `(U, V)` expansion
`(x ∂_x - y ∂_y)^a (x + y)^u = ∑_{j=0}^a p_{a,j}(u) (x + y)^{u - j} (x - y)^j`. -/
noncomputable def uvPoly : ℕ → ℕ → Polynomial ℤ
  | 0, j => if j = 0 then 1 else 0
  | a + 1, j =>
    (if j = 0 then 0 else (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℤ)) * uvPoly a (j - 1)) +
      Polynomial.C ((j + 1 : ℕ) : ℤ) * uvPoly a (j + 1)

/-- `uvPoly a j = 0` whenever `j > a`. -/
theorem uvPoly_eq_zero_of_lt {a j : ℕ} (h : a < j) : uvPoly a j = 0 := by
  induction a generalizing j with
  | zero =>
    have hj : j ≠ 0 := by omega
    simp [uvPoly, hj]
  | succ r ih =>
    have hj0 : j ≠ 0 := by omega
    simp only [uvPoly, hj0, ↓reduceIte]
    rw [ih (by omega), ih (by omega)]
    simp

/-- `uvPoly a j` vanishes at every natural number `u < j`. -/
theorem uvPoly_eval_eq_zero_of_lt (a : ℕ) :
    ∀ {j u : ℕ}, u < j → (uvPoly a j).eval (u : ℤ) = 0 := by
  induction a with
  | zero =>
    intro j u h
    have hj : j ≠ 0 := by omega
    simp [uvPoly, hj]
  | succ r ih =>
    intro j u h
    have hj0 : j ≠ 0 := by omega
    simp only [uvPoly, hj0, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h2 : (uvPoly r (j + 1)).eval (u : ℤ) = 0 := ih (by omega)
    rw [h2, mul_zero, add_zero]
    by_cases heq : j - 1 = u
    · rw [heq]; ring
    · have h1 : (uvPoly r (j - 1)).eval (u : ℤ) = 0 := ih (by omega)
      rw [h1, mul_zero]

/-- The diagonal polynomial `uvPoly a a` is the falling factorial `descPochhammer ℤ a`. -/
theorem uvPoly_diag (a : ℕ) : uvPoly a a = descPochhammer ℤ a := by
  induction a with
  | zero => simp [uvPoly, descPochhammer_zero]
  | succ r ih =>
    have hne : r + 1 ≠ 0 := Nat.add_one_ne_zero r
    simp only [uvPoly, hne, ↓reduceIte, Nat.add_sub_cancel]
    rw [uvPoly_eq_zero_of_lt (by omega : r < r + 1 + 1), mul_zero, add_zero, ih,
      descPochhammer_succ_right, Polynomial.C_eq_natCast]
    ring

/-- Degree bound `2 * (uvPoly a j).natDegree ≤ a + j`; in particular for `j < a`,
`(uvPoly a j).natDegree < a`. -/
theorem two_mul_natDegree_uvPoly_le (a : ℕ) :
    ∀ j : ℕ, 2 * (uvPoly a j).natDegree ≤ a + j := by
  induction a with
  | zero =>
    intro j
    by_cases hj : j = 0 <;> simp [uvPoly, hj]
  | succ r ih =>
    intro j
    rw [uvPoly]
    have hadd := Polynomial.natDegree_add_le
      (if j = 0 then (0 : Polynomial ℤ)
        else (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℤ)) * uvPoly r (j - 1))
      (Polynomial.C ((j + 1 : ℕ) : ℤ) * uvPoly r (j + 1))
    have h1 : 2 * (if j = 0 then (0 : Polynomial ℤ)
        else (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℤ)) * uvPoly r (j - 1)).natDegree ≤
        r + 1 + j := by
      split_ifs with hj
      · simp
      · have hmul := Polynomial.natDegree_mul_le
          (p := Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℤ)) (q := uvPoly r (j - 1))
        have hX : (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℤ)).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have hih := ih (j - 1)
        omega
    have h2 : 2 * (Polynomial.C ((j + 1 : ℕ) : ℤ) * uvPoly r (j + 1)).natDegree ≤ r + 1 + j := by
      have hmul := Polynomial.natDegree_mul_le
        (p := Polynomial.C ((j + 1 : ℕ) : ℤ)) (q := uvPoly r (j + 1))
      have hih := ih (j + 1)
      simp only [Polynomial.natDegree_C, zero_add] at hmul
      omega
    omega

private lemma diffOp_UV_step (u : ℕ) :
    ∀ a : ℕ, (diffOp^[a]) ((MvPolynomial.X false + MvPolynomial.X true) ^ u) =
      ∑ j ∈ Finset.range (a + 1),
        MvPolynomial.C (((uvPoly a j).eval (u : ℤ) : ℤ) : ℂ) *
          (MvPolynomial.X false + MvPolynomial.X true) ^ (u - j) *
          (MvPolynomial.X false - MvPolynomial.X true) ^ j := by
  let U : MvPolynomial Bool ℂ := MvPolynomial.X false + MvPolynomial.X true
  let V : MvPolynomial Bool ℂ := MvPolynomial.X false - MvPolynomial.X true
  have hDU : diffOp U = V := by
    simp only [U, V, map_add, diffOp_X_false, diffOp_X_true, sub_eq_add_neg]
  have hDV : diffOp V = U := by
    simp only [U, V, map_sub, diffOp_X_false, diffOp_X_true, sub_neg_eq_add]
  intro a
  induction a with
  | zero =>
    simp [uvPoly]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (r + 1),
        diffOp (MvPolynomial.C (((uvPoly r j).eval (u : ℤ) : ℤ) : ℂ) *
            U ^ (u - j) * V ^ j) =
          MvPolynomial.C (((((u : ℤ) - (j : ℤ)) * (uvPoly r j).eval (u : ℤ) : ℤ) : ℂ)) *
            U ^ (u - (j + 1)) * V ^ (j + 1) +
          MvPolynomial.C ((((j : ℤ) * (uvPoly r j).eval (u : ℤ) : ℤ) : ℂ)) *
            U ^ (u - (j - 1)) * V ^ (j - 1) := by
      intro j _
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, diffOp_mul, diffOp_pow, diffOp_pow, hDU, hDV,
        smul_eq_C_mul]
      by_cases hju : j < u
      · have hsub1 : u - j - 1 = u - (j + 1) := by omega
        have hCast : ((u - j : ℕ) : MvPolynomial Bool ℂ) =
            MvPolynomial.C (((u : ℤ) - (j : ℤ) : ℤ) : ℂ) := by
          rw [← Int.cast_natCast, Int.ofNat_sub (le_of_lt hju), map_intCast]
        have hCastJ : (j : MvPolynomial Bool ℂ) = MvPolynomial.C ((j : ℤ) : ℂ) := by simp
        have hCmul1 : (MvPolynomial.C (((((u : ℤ) - (j : ℤ)) *
            (uvPoly r j).eval (u : ℤ) : ℤ) : ℂ)) : MvPolynomial Bool ℂ) =
            MvPolynomial.C (((u : ℤ) - (j : ℤ) : ℤ) : ℂ) *
              MvPolynomial.C (((uvPoly r j).eval (u : ℤ) : ℤ) : ℂ) := by
          rw [Int.cast_mul, map_mul]
        have hCmul2 : (MvPolynomial.C ((((j : ℤ) *
            (uvPoly r j).eval (u : ℤ) : ℤ) : ℂ)) : MvPolynomial Bool ℂ) =
            MvPolynomial.C ((j : ℤ) : ℂ) *
              MvPolynomial.C (((uvPoly r j).eval (u : ℤ) : ℤ) : ℂ) := by
          rw [Int.cast_mul, map_mul]
        rw [hsub1, hCast, hCastJ, hCmul1, hCmul2]
        cases j with
        | zero =>
          simp only [Nat.cast_zero, Int.cast_zero, map_zero, zero_mul, zero_add, add_zero,
            pow_zero, mul_one, Nat.zero_sub, pow_one, mul_zero]
          ring
        | succ j' =>
          have hsub2 : u - j' = (u - (j' + 1)) + 1 := by omega
          rw [Nat.add_sub_cancel, hsub2, pow_succ U, pow_succ V (j' + 1)]
          ring
      · by_cases hjeq : j = u
        · subst hjeq
          have hCast0 : ((j : ℤ) - (j : ℤ) : ℤ) = 0 := sub_self _
          rw [Nat.sub_self, hCast0, zero_mul, Int.cast_zero, map_zero, zero_mul, zero_mul,
            zero_add, pow_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_add]
          cases j with
          | zero => simp
          | succ u' =>
            rw [Nat.add_sub_cancel, show u' + 1 - u' = 1 by omega, pow_one]
            have hCastJ : ((u' + 1 : ℕ) : MvPolynomial Bool ℂ) =
                MvPolynomial.C (((u' + 1 : ℕ) : ℤ) : ℂ) := by simp
            have hCmul2 : (MvPolynomial.C (((((u' + 1 : ℕ) : ℤ) *
                (uvPoly r (u' + 1)).eval ((u' + 1 : ℕ) : ℤ) : ℤ) : ℂ)) : MvPolynomial Bool ℂ) =
                MvPolynomial.C (((u' + 1 : ℕ) : ℤ) : ℂ) *
                  MvPolynomial.C (((uvPoly r (u' + 1)).eval ((u' + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
              rw [Int.cast_mul, map_mul]
            rw [hCastJ, hCmul2]
            ring
        · have huv0 : (uvPoly r j).eval (u : ℤ) = 0 := uvPoly_eval_eq_zero_of_lt r (by omega)
          simp [huv0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (r + 1),
        MvPolynomial.C (((((u : ℤ) - (j : ℤ)) * (uvPoly r j).eval (u : ℤ) : ℤ) : ℂ)) *
          U ^ (u - (j + 1)) * V ^ (j + 1) =
        ∑ j ∈ Finset.range (r + 2),
          MvPolynomial.C ((((if j = 0 then (0 : Polynomial ℤ) else
            (Polynomial.X - Polynomial.C ((j - 1 : ℕ) : ℤ)) *
              uvPoly r (j - 1)).eval (u : ℤ) : ℤ) : ℂ)) *
            U ^ (u - j) * V ^ j := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Polynomial.eval_zero, Int.cast_zero, map_zero, zero_mul, add_zero,
        Nat.add_one_ne_zero, Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have hsum2 : ∑ j ∈ Finset.range (r + 1),
        MvPolynomial.C ((((j : ℤ) * (uvPoly r j).eval (u : ℤ) : ℤ) : ℂ)) *
          U ^ (u - (j - 1)) * V ^ (j - 1) =
        ∑ j ∈ Finset.range (r + 2),
          MvPolynomial.C (((((Polynomial.C ((j + 1 : ℕ) : ℤ) *
            uvPoly r (j + 1)).eval (u : ℤ)) : ℤ) : ℂ)) *
            U ^ (u - j) * V ^ j := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Int.cast_zero, map_zero, zero_mul, add_zero,
        Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [uvPoly_eq_zero_of_lt (by omega : r < r + 1 + 1),
        uvPoly_eq_zero_of_lt (by omega : r < r + 1)]
      simp only [mul_zero, Polynomial.eval_zero, Int.cast_zero, map_zero, zero_mul, add_zero,
        Polynomial.eval_mul, Polynomial.eval_C]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [uvPoly, Polynomial.eval_add, Int.cast_add, map_add]
    ring

/-- Exact `(U, V)` polynomial expansion of the weighted binomial sum for all `u, a : ℕ` and
`x, y : ℂ`. -/
theorem binomial_sum_eq_uvPoly (u a : ℕ) (x y : ℂ) :
    ∑ k ∈ Finset.range (u + 1),
        ((Nat.choose u k : ℕ) : ℂ) * (((k : ℤ) - ((u - k : ℕ) : ℤ) : ℤ) : ℂ) ^ a *
          x ^ k * y ^ (u - k) =
      ∑ j ∈ Finset.range (a + 1),
        (((uvPoly a j).eval (u : ℤ) : ℤ) : ℂ) * (x + y) ^ (u - j) * (x - y) ^ j := by
  rw [binomial_diffOp_identity, diffOp_UV_step, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, map_add, map_sub, eval_C, eval_X, Bool.false_eq_true, ↓reduceIte]

/-- Exact vanishing `A^a_t = 0` for `t > a` (Section 4.5, Eq. `eq:At`, line 434). -/
theorem sketchTermA_eq_zero_of_lt (β : ℝ) {a t : ℕ} (h : a < t) :
    sketchTermA β a t = 0 := by
  rw [sketchTermA_eq_sum, binomial_sum_eq_uvPoly]
  have hU : qWeight β (false, true) + qWeight β (true, false) = 0 := by
    simp only [qWeight_false_true, qWeight_true_false]; ring
  rw [hU]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjt : t - j ≠ 0 := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    omega
  rw [zero_pow hjt, mul_zero, zero_mul]

/-- Exact evaluation `A^a_a = a! (-i)^a sin^a(2β)` (Section 4.5, Eq. `eq:At`, line 435). -/
theorem sketchTermA_self (β : ℝ) (a : ℕ) :
    sketchTermA β a a =
      (Nat.factorial a : ℂ) * (-Complex.I) ^ a * ((Real.sin (2 * β) : ℂ)) ^ a := by
  rw [sketchTermA_eq_sum, binomial_sum_eq_uvPoly]
  have hU : qWeight β (false, true) + qWeight β (true, false) = 0 := by
    simp only [qWeight_false_true, qWeight_true_false]; ring
  have hV : qWeight β (false, true) - qWeight β (true, false) =
      -Complex.I * (Real.sin (2 * β) : ℂ) := by
    simp only [qWeight_false_true, qWeight_true_false, Real.sin_two_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  rw [hU, hV, Finset.sum_eq_single a]
  · rw [Nat.sub_self, pow_zero, mul_one, uvPoly_diag]
    have hpoch : (descPochhammer ℤ a).eval (a : ℤ) = (Nat.factorial a : ℤ) := by
      have h := descPochhammer_eval_eq_descFactorial (R := ℤ) a a
      rw [Nat.descFactorial_self] at h
      simpa using h
    rw [hpoch, Int.cast_natCast, mul_pow]
    ring
  · intro j hj hja
    have hlt : j < a := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    rw [zero_pow (by omega : a - j ≠ 0), mul_zero, zero_mul]
  · intro ha; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) ha

/-- Exact polynomial representation of `B^b_{n,t}` in `n - t` (Section 4.5, Eq. `eq:Bt`,
lines 450–452). -/
theorem sketchTermB_eq_uvPoly (β : ℝ) (n b t : ℕ) :
    sketchTermB β n b t =
      ∑ j ∈ Finset.range (b + 1),
        (((uvPoly b j).eval ((n - t : ℕ) : ℤ) : ℤ) : ℂ) * ((Real.cos (2 * β) : ℂ)) ^ j := by
  rw [sketchTermB_eq_sum, binomial_sum_eq_uvPoly]
  have hU : qWeight β (false, false) + qWeight β (true, true) = 1 := by
    simp only [qWeight_false_false, qWeight_true_true]
    norm_cast
    exact Real.cos_sq_add_sin_sq β
  have hV : qWeight β (false, false) - qWeight β (true, true) = (Real.cos (2 * β) : ℂ) := by
    simp only [qWeight_false_false, qWeight_true_true, Real.cos_two_mul', Complex.ofReal_sub,
      Complex.ofReal_pow]
  rw [hU, hV]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]

end Papers.arxiv_2102_12043
