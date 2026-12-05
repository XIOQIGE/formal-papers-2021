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

public import Papers.arxiv_2101_10462.RealPowersDefs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max

/-!
# Bounded Distance Theorem and the Minkowski Algorithm

This module formalizes the bounded-distance geometry of Section 3 (unit simplex, taxicab
distance, Remark 3.3, Lemma 3.4, Theorem 3.5 / equation `(3.2)`, and Remark 3.6) and the
Minkowski sum algorithm of Section 4.1 (Algorithm 1 and Proposition 4.2) of
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`) under standard Lean
axioms.

## Main declarations

- `taxicabDist`, `unitSimplex`: the `ℓ¹` lattice distance on `ℝ^d` and the unit simplex `S_d`,
  with convexity, compactness, boundedness, scaling-additivity, and metric descriptions.
- `mem_newtonPolytope_add_smul_unitSimplex_of_mem_minimalMonomialExponents`: Remark 3.3, bounding
  minimal generators of `I.integralClosureIdeal` inside `np(I) + (d - 1) • S_d`.
- `exists_minimalMonomialExponents_pow_sub_mem`: Lemma 3.4, bounding minimal generators of
  `realPower I (p / q)` in terms of `realPower I p`.
- `newtonPolytope_pow_subset`: `np(I ^ p) ⊆ p • np(I)` for positive `p`.
- `minkowskiRegion`, `convex_minkowskiRegion`, `isBounded_minkowskiRegion`,
  `mem_minkowskiRegion_of_mem_minimalMonomialExponents_realPower`,
  `minkowskiRegion_subset_smul_newtonPolyhedron`,
  `monomial_one_mem_realPower_of_mem_minkowskiRegion`, `realPower_eq_span_minkowskiRegion`:
  Theorem 3.5, confining minimal generators of `realPower I (p / q)` to the bounded convex region
  `C(I, p / q) = (p / q) • np(I) + (d - 1 / q) • S_d`.
- `minkowskiRegion_mono_den`: Remark 3.6, monotonicity of `C(I, p / q)` under denominator scaling.
- `finite_expToReal_mem_minkowskiRegion`, `minkowskiGeneratorExponents`, `minkowskiGenerators`,
  `ideal_span_minkowskiGenerators_eq_realPower`,
  `minimalMonomialFinset_realPower_subset_minkowskiGeneratorExponents`: Algorithm 1 and
  Proposition 4.2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 2.3 (line 287): lattice/taxicab distance `dist(a, b)`.
- Section 3 (`\label{s:rp}`): unit simplex `S_d`, Remark 3.3 (`\label{rem:naturalboundeddistance}`),
  Lemma 3.4 (`\label{lem:rationalmingen}`), Theorem 3.5 (`\label{thm:boundeddistance}`,
  `\label{eq:C}`), and Remark 3.6.
- Section 4.1: Algorithm 1 (`\label{alg:Minkowski}`) and Proposition 4.2.

## Formalization notes

In Proposition 4.2 (`main.tex:487-493`), the source states `r ∈ ℝ_+` with ambient dimension `d`
left implicit, whereas Algorithm 1 (`\label{alg:Minkowski}`, `main.tex:455, 466`) and the proof
via Theorem 3.5 (`main.tex:492`) take a rational exponent `r = p / q` (`0 < q`) and positive
dimension `0 < d`. Accordingly, `ideal_span_minkowskiGenerators_eq_realPower` states `hd : 0 < d`,
`p : ℕ`, and `hq : 0 < q`.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise BigOperators

/-! ### 1. Taxicab distance and the unit simplex -/

section TaxicabAndSimplex

variable {d : ℕ}

/-- The taxicab (`ℓ¹`) distance `∑ i, |x i - y i|` between two points in `Fin d → ℝ`. -/
def taxicabDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i - y i|

lemma taxicabDist_def {d : ℕ} :
    (taxicabDist : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) = fun x y ↦ ∑ i : Fin d, |x i - y i| := by
  rfl

@[simp]
lemma taxicabDist_apply (x y : Fin d → ℝ) : taxicabDist x y = ∑ i : Fin d, |x i - y i| := by
  rfl

lemma taxicabDist_nonneg (x y : Fin d → ℝ) : 0 ≤ taxicabDist x y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma taxicabDist_self (x : Fin d → ℝ) : taxicabDist x x = 0 := by
  simp

lemma taxicabDist_comm (x y : Fin d → ℝ) : taxicabDist x y = taxicabDist y x := by
  simp only [taxicabDist_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_sub_comm]

lemma taxicabDist_zero_right (x : Fin d → ℝ) : taxicabDist x 0 = ∑ i : Fin d, |x i| := by
  simp

/-- The unit simplex `{a ∈ ℝ^d | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1}` in `Fin d → ℝ`. -/
def unitSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {a : Fin d → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i : Fin d, a i ≤ 1}

lemma unitSimplex_def (d : ℕ) :
    unitSimplex d = {a : Fin d → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i : Fin d, a i ≤ 1} := by
  rfl

@[simp]
lemma mem_unitSimplex_iff {a : Fin d → ℝ} :
    a ∈ unitSimplex d ↔ (∀ i, 0 ≤ a i) ∧ ∑ i : Fin d, a i ≤ 1 := by
  rfl

lemma zero_mem_unitSimplex (d : ℕ) : (0 : Fin d → ℝ) ∈ unitSimplex d := by
  simp

lemma unitSimplex_subset_nonnegOrthant (d : ℕ) : unitSimplex d ⊆ nonnegOrthant d :=
  fun _ ha ↦ mem_nonnegOrthant_iff.mpr (mem_unitSimplex_iff.mp ha).1

lemma convex_unitSimplex (d : ℕ) : Convex ℝ (unitSimplex d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ i : Fin d, x i + b * ∑ i : Fin d, y i
      ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

lemma smul_unitSimplex_add (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) • unitSimplex d = a • unitSimplex d + b • unitSimplex d :=
  (convex_unitSimplex d).add_smul ha hb

lemma smul_unitSimplex_mono (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a • unitSimplex d ⊆ b • unitSimplex d := by
  rintro _ hx
  rw [Set.mem_smul_set] at hx ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  rcases eq_or_lt_of_le (ha.trans hab) with rfl | hb_pos
  · have ha0 : a = 0 := le_antisymm hab ha
    subst ha0
    exact ⟨0, zero_mem_unitSimplex d, by simp⟩
  · refine ⟨(a / b) • u, ?_, ?_⟩
    · rw [mem_unitSimplex_iff] at hu ⊢
      have hdiv0 : 0 ≤ a / b := div_nonneg ha hb_pos.le
      have hdiv1 : a / b ≤ 1 := (div_le_one hb_pos).mpr hab
      refine ⟨fun i ↦ mul_nonneg hdiv0 (hu.1 i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc (a / b) * ∑ i : Fin d, u i ≤ (a / b) * 1 := mul_le_mul_of_nonneg_left hu.2 hdiv0
        _ ≤ 1 := by linarith
    · rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']

lemma unitSimplex_eq_nonneg_taxicabDist_le_one (d : ℕ) :
    unitSimplex d = {a : Fin d → ℝ | a ∈ nonnegOrthant d ∧ taxicabDist a 0 ≤ 1} := by
  ext a
  rw [mem_unitSimplex_iff, Set.mem_ofPred_eq, mem_nonnegOrthant_iff, taxicabDist_zero_right]
  constructor
  · rintro ⟨ha0, hasum⟩
    refine ⟨ha0, ?_⟩
    have habs : ∑ i : Fin d, |a i| = ∑ i : Fin d, a i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (ha0 i)
    linarith
  · rintro ⟨ha0, hasum⟩
    refine ⟨ha0, ?_⟩
    have habs : ∑ i : Fin d, |a i| = ∑ i : Fin d, a i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (ha0 i)
    linarith

lemma isClosed_unitSimplex (d : ℕ) : IsClosed (unitSimplex d) := by
  have heq : unitSimplex d =
      (⋂ i : Fin d, {a : Fin d → ℝ | 0 ≤ a i}) ∩
        {a : Fin d → ℝ | ∑ i : Fin d, a i ≤ 1} := by
    ext a
    simp [mem_unitSimplex_iff]
  rw [heq]
  refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
  have hsum_cont : Continuous (fun a : Fin d → ℝ ↦ ∑ i : Fin d, a i) := by fun_prop
  exact isClosed_le hsum_cont continuous_const

lemma isCompact_unitSimplex (d : ℕ) : IsCompact (unitSimplex d) := by
  have hsub : unitSimplex d ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    intro a ha i _
    rw [mem_unitSimplex_iff] at ha
    refine ⟨ha.1 i, ?_⟩
    have hle : a i ≤ ∑ j : Fin d, a j :=
      Finset.single_le_sum (fun j _ ↦ ha.1 j) (Finset.mem_univ i)
    exact hle.trans ha.2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_unitSimplex d) hsub

lemma isBounded_unitSimplex (d : ℕ) : Bornology.IsBounded (unitSimplex d) :=
  (isCompact_unitSimplex d).isBounded

/-- The unit simplex `S_d` is the convex hull of `{0, e_1, ..., e_d}` in `ℝ^d`. -/
theorem unitSimplex_eq_convexHull (d : ℕ) :
    unitSimplex d =
      convexHull ℝ (insert (0 : Fin d → ℝ) (Set.range fun j : Fin d ↦ Pi.single j (1 : ℝ))) := by
  let V : Set (Fin d → ℝ) :=
    insert (0 : Fin d → ℝ) (Set.range fun j : Fin d ↦ Pi.single j (1 : ℝ))
  apply le_antisymm
  · intro a ha
    rw [mem_unitSimplex_iff] at ha
    let w : Option (Fin d) → ℝ
      | none => 1 - ∑ i : Fin d, a i
      | some i => a i
    let v : Option (Fin d) → (Fin d → ℝ)
      | none => 0
      | some j => Pi.single j (1 : ℝ)
    have hw_nonneg : ∀ x ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ w x := by
      rintro (_ | i) _
      · dsimp [w]; linarith [ha.2]
      · exact ha.1 i
    have hw_sum : ∑ x ∈ (Finset.univ : Finset (Option (Fin d))), w x = 1 := by
      rw [Fintype.sum_option]
      dsimp [w]
      ring
    have hv_mem : ∀ x ∈ (Finset.univ : Finset (Option (Fin d))), v x ∈ convexHull ℝ V := by
      rintro (_ | i) _
      · exact subset_convexHull ℝ V (Set.mem_insert _ _)
      · exact subset_convexHull ℝ V (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    have hcomb : ∑ x ∈ (Finset.univ : Finset (Option (Fin d))), w x • v x = a := by
      rw [Fintype.sum_option]
      ext k
      simp [w, v, Pi.single_apply]
    rw [← hcomb]
    exact (convex_convexHull ℝ V).sum_mem hw_nonneg hw_sum hv_mem
  · refine convexHull_min ?_ (convex_unitSimplex d)
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact zero_mem_unitSimplex d
    · rw [mem_unitSimplex_iff]
      refine ⟨fun i ↦ ?_, by simp⟩
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]

/-- Scaling the unit simplex `S_d` by `c : ℝ` yields the convex hull of
`{0, c • e_1, ..., c • e_d}`. -/
theorem smul_unitSimplex_eq_convexHull (d : ℕ) (c : ℝ) :
    c • unitSimplex d =
      convexHull ℝ
        (insert (0 : Fin d → ℝ) (Set.range fun j : Fin d ↦ c • Pi.single j (1 : ℝ))) := by
  have himg : (LinearMap.lsmul ℝ (Fin d → ℝ) c) '' unitSimplex d = c • unitSimplex d := rfl
  rw [← himg, unitSimplex_eq_convexHull d,
    (LinearMap.lsmul ℝ (Fin d → ℝ) c).image_convexHull]
  congr 1
  ext x
  simp only [LinearMap.lsmul_apply, Set.mem_image, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨y, rfl | ⟨j, rfl⟩, rfl⟩
    · exact Or.inl (smul_zero c)
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, Or.inl rfl, smul_zero c⟩
    · exact ⟨Pi.single j (1 : ℝ), Or.inr ⟨j, rfl⟩, rfl⟩

/-- The scaled unit simplex `(d - 1 / q) • S_d` appearing in Step 2 of Algorithm 1 (`main.tex:466`)
is the convex hull of `{0, (d - 1 / q) • e_1, ..., (d - 1 / q) • e_d}`. -/
theorem minkowski_simplex_eq_convexHull (d _p q : ℕ) :
    (((d : ℝ) - 1 / (q : ℝ)) • unitSimplex d) =
      convexHull ℝ
        (insert (0 : Fin d → ℝ)
          (Set.range fun j : Fin d ↦ ((d : ℝ) - 1 / (q : ℝ)) • Pi.single j (1 : ℝ))) :=
  smul_unitSimplex_eq_convexHull d ((d : ℝ) - 1 / (q : ℝ))

end TaxicabAndSimplex

/-! ### 2. Bounded-distance lemmas for integral closures and rational powers -/

section BoundedDistanceLemmas

variable {d : ℕ} {K : Type*}

/-- Reformulation of bounded lattice distance for minimal generators of the integral closure of a
monomial ideal. -/
theorem mem_newtonPolytope_add_smul_unitSimplex_of_mem_minimalMonomialExponents [CommRing K]
    [IsDomain K] (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {α : Fin d →₀ ℕ} (hα : α ∈ minimalMonomialExponents I.integralClosureIdeal) :
    expToReal α ∈ newtonPolytope I + ((d : ℝ) - 1) • unitSimplex d := by
  obtain ⟨b, hb, hba, hsum⟩ := exists_mem_newtonPolytope_le_and_sum_sub_le hd hI hα
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rcases hd1.eq_or_lt with hr0 | hr_pos
  · have hzero : expToReal α - b = 0 := by
      ext i
      have hterm_nonneg : ∀ j : Fin d, 0 ≤ expToReal α j - b j :=
        fun j ↦ sub_nonneg.mpr (hba j)
      have hsum_nonpos : ∑ j : Fin d, (expToReal α j - b j) ≤ 0 := by linarith
      have hsum_zero : ∑ j : Fin d, (expToReal α j - b j) = 0 :=
        le_antisymm hsum_nonpos (Finset.sum_nonneg fun j _ ↦ hterm_nonneg j)
      have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp hsum_zero i
        (Finset.mem_univ i)
      simpa using hi_zero
    have heq : expToReal α = b := sub_eq_zero.mp hzero
    rw [heq, Set.mem_add]
    exact ⟨b, hb, 0, Set.mem_smul_set.mpr ⟨0, zero_mem_unitSimplex d, smul_zero _⟩, add_zero b⟩
  · let r : ℝ := (d : ℝ) - 1
    let u : Fin d → ℝ := r⁻¹ • (expToReal α - b)
    have hu : u ∈ unitSimplex d := by
      rw [mem_unitSimplex_iff]
      refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (sub_nonneg.mpr (hba i)), ?_⟩
      simp only [u, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum]
      calc r⁻¹ * ∑ i : Fin d, (expToReal α i - b i) ≤ r⁻¹ * r :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    rw [Set.mem_add]
    refine ⟨b, hb, expToReal α - b, Set.mem_smul_set.mpr ⟨u, hu, ?_⟩, by abel⟩
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]

/-- Minimal monomial exponents of `realPower I (p / q)` lie within taxicab distance `d * (q - 1)`
of a minimal monomial exponent of `realPower I p` after scaling by `q`. -/
theorem exists_minimalMonomialExponents_pow_sub_mem [CommRing K] [IsDomain K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {α : Fin d →₀ ℕ} (hα : α ∈ minimalMonomialExponents (realPower I ((p : ℝ) / (q : ℝ)))) :
    ∃ β ∈ minimalMonomialExponents (realPower I (p : ℝ)),
      expToReal (q • α) - expToReal β ∈ ((d * (q - 1) : ℕ) : ℝ) • unitSimplex d := by
  have hα_rp : α ∈ monomialUpperSet (realPower I ((p : ℝ) / (q : ℝ))) :=
    minimalMonomialExponents_subset_monomialUpperSet _ hα
  have hα_rat : monomial α (1 : K) ∈ rationalPower I p hq.ne' := by
    rw [← realPower_div_eq_rationalPower hI hq.ne' (Or.inr hp.ne')]
    exact mem_monomialUpperSet_iff.mp hα_rp
  have hqα_ic : monomial (q • α) (1 : K) ∈ (I ^ p).integralClosureIdeal := by
    rw [mem_rationalPower_iff, MvPolynomial.monomial_pow, one_pow] at hα_rat
    exact hα_rat
  have hqα_upper : q • α ∈ monomialUpperSet (realPower I (p : ℝ)) := by
    rw [realPower_natCast_eq_integralClosureIdeal_pow hI (Or.inr hp.ne')]
    exact mem_monomialUpperSet_iff.mpr hqα_ic
  obtain ⟨β, hβ_min, hβ_le⟩ := exists_minimalMonomialExponents_le hqα_upper
  have hsum_le : ∑ i : Fin d, (q * α i - β i) ≤ d * (q - 1) := by
    by_contra hnot
    have hsum_gt : ∑ _i : Fin d, (q - 1) < ∑ i : Fin d, (q * α i - β i) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨i0, _, hi0⟩ := Finset.exists_lt_of_sum_lt hsum_gt
    have hq_le_diff : q ≤ q * α i0 - β i0 := by omega
    have hβi0_le : β i0 ≤ q * α i0 := by
      have := hβ_le i0
      simpa [Finsupp.smul_apply, smul_eq_mul] using this
    have hαi0_pos : 1 ≤ α i0 := by
      rcases Nat.eq_zero_or_pos (α i0) with h0 | hpos
      · simp [h0] at hq_le_diff
        omega
      · exact hpos
    have hβi0_le_sub : β i0 ≤ q * (α i0 - 1) := by
      have hmul : q * (α i0 - 1) = q * α i0 - q := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    let α' : Fin d →₀ ℕ := α - Finsupp.single i0 1
    have hβ_le_α' : β ≤ q • α' := by
      intro i
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases hi : i = i0
      · subst hi
        simpa [α'] using hβi0_le_sub
      · have hα'i : α' i = α i := by simp [α', hi]
        rw [hα'i]
        simpa [Finsupp.smul_apply, smul_eq_mul] using hβ_le i
    have hqα'_upper : q • α' ∈ monomialUpperSet (realPower I (p : ℝ)) :=
      (monomialUpperSet _).upper hβ_le_α'
        (minimalMonomialExponents_subset_monomialUpperSet _ hβ_min)
    have hα'_mem : α' ∈ monomialUpperSet (realPower I ((p : ℝ) / (q : ℝ))) := by
      rw [mem_monomialUpperSet_iff, realPower_div_eq_rationalPower hI hq.ne' (Or.inr hp.ne'),
        mem_rationalPower_iff, MvPolynomial.monomial_pow, one_pow,
        ← realPower_natCast_eq_integralClosureIdeal_pow hI (Or.inr hp.ne')]
      exact mem_monomialUpperSet_iff.mp hqα'_upper
    have hα'_le : α' ≤ α := tsub_le_self
    have hα_le_α' : α ≤ α' := (mem_minimalMonomialExponents_iff.mp hα).2 hα'_mem hα'_le
    have hi0_le := hα_le_α' i0
    simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same] at hi0_le
    omega
  refine ⟨β, hβ_min, ?_⟩
  have hβ_coord : ∀ i : Fin d, β i ≤ q * α i := fun i ↦ by
    simpa [Finsupp.smul_apply, smul_eq_mul] using hβ_le i
  have hdiff_cast : ∀ i : Fin d,
      (expToReal (q • α) - expToReal β) i = ((q * α i - β i : ℕ) : ℝ) := by
    intro i
    simp only [Pi.sub_apply, expToReal_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Nat.cast_sub (hβ_coord i), Nat.cast_mul]
  let m : ℕ := d * (q - 1)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hsum0 : ∑ i : Fin d, (q * α i - β i) = 0 := by omega
    have hzero : expToReal (q • α) - expToReal β = 0 := by
      ext i
      rw [hdiff_cast i, Pi.zero_apply, Nat.cast_eq_zero]
      exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
    rw [hzero]
    exact ⟨0, zero_mem_unitSimplex d, smul_zero _⟩
  · have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let u : Fin d → ℝ := (m : ℝ)⁻¹ • (expToReal (q • α) - expToReal β)
    refine ⟨u, ?_, ?_⟩
    · rw [mem_unitSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [u, Pi.smul_apply, smul_eq_mul, hdiff_cast i]
        exact mul_nonneg (inv_nonneg.mpr hm_posR.le) (Nat.cast_nonneg _)
      · simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hdiff_cast]
        have hsumR : ∑ i : Fin d, ((q * α i - β i : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hsum_le
        calc (m : ℝ)⁻¹ * ∑ i : Fin d, ((q * α i - β i : ℕ) : ℝ)
            ≤ (m : ℝ)⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left hsumR (inv_nonneg.mpr hm_posR.le)
          _ = 1 := inv_mul_cancel₀ hm_posR.ne'
    · dsimp only [u, m]
      rw [smul_smul, mul_inv_cancel₀ hm_posR.ne', one_smul]

/-- Every Newton polytope of a positive ordinary power satisfies `np(I ^ p) ⊆ p • np(I)`. -/
theorem newtonPolytope_pow_subset [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) {p : ℕ} (hp : 0 < p) :
    newtonPolytope (I ^ p) ⊆ (p : ℝ) • newtonPolytope I := by
  have haux : ∀ m : ℕ, 0 < m → ∀ γ ∈ minimalMonomialExponents (I ^ m),
      expToReal γ ∈ (m : ℝ) • newtonPolytope I := by
    intro m
    induction m with
    | zero => intro h0; exact (lt_irrefl 0 h0).elim
    | succ m ih =>
      intro _ γ hγ
      cases m with
      | zero =>
        simpa using expToReal_mem_newtonPolytope hγ
      | succ m =>
        have hγ_upper : γ ∈ monomialUpperSet (I ^ (m + 1) * I) := by
          rw [← pow_succ]
          exact minimalMonomialExponents_subset_monomialUpperSet _ hγ
        obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := ((hI.pow (m + 1)).mem_monomialUpperSet_mul_iff hI).mp
          hγ_upper
        obtain ⟨δ₁, hδ₁, hδ₁γ₁⟩ := exists_minimalMonomialExponents_le hγ₁
        obtain ⟨δ₂, hδ₂, hδ₂γ₂⟩ := exists_minimalMonomialExponents_le hγ₂
        have hδ_upper : δ₁ + δ₂ ∈ monomialUpperSet (I ^ (m + 2)) := by
          rw [pow_succ, (hI.pow (m + 1)).mem_monomialUpperSet_mul_iff hI]
          exact ⟨δ₁, minimalMonomialExponents_subset_monomialUpperSet _ hδ₁,
            δ₂, minimalMonomialExponents_subset_monomialUpperSet _ hδ₂, le_rfl⟩
        have hγ_eq : δ₁ + δ₂ = γ :=
          (((mem_minimalMonomialExponents_iff.mp hγ).2 hδ_upper
            (le_trans (add_le_add hδ₁γ₁ hδ₂γ₂) hle)).antisymm
            (le_trans (add_le_add hδ₁γ₁ hδ₂γ₂) hle)).symm
        have h1 : expToReal δ₁ ∈ ((m + 1 : ℕ) : ℝ) • newtonPolytope I :=
          ih (Nat.succ_pos m) δ₁ hδ₁
        have h2 : expToReal δ₂ ∈ (1 : ℝ) • newtonPolytope I := by
          simpa using expToReal_mem_newtonPolytope hδ₂
        have hadd : expToReal (δ₁ + δ₂) ∈ (((m + 1 : ℕ) : ℝ) + 1) • newtonPolytope I := by
          rw [map_add, (convex_newtonPolytope I).add_smul (by positivity) (by positivity)]
          exact Set.add_mem_add h1 h2
        have hcast : (((m + 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hγ_eq, hcast] at hadd
        exact hadd
  rw [newtonPolytope_def]
  refine convexHull_min ?_ ((convex_newtonPolytope I).smul (p : ℝ))
  rintro _ ⟨γ, hγ, rfl⟩
  exact haux p hp γ hγ

end BoundedDistanceLemmas

/-! ### 3. The Minkowski bounded region `C(I, p / q)` (Theorem 3.5 & Remark 3.6) -/

section MinkowskiRegion

variable {d : ℕ} {K : Type*}

/-- The bounded convex region `(p / q) • np(I) + (d - 1 / q) • S_d` confining the minimal
generators of the rational power `realPower I (p / q)`. -/
noncomputable def minkowskiRegion [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    Set (Fin d → ℝ) :=
  ((p : ℝ) / (q : ℝ)) • newtonPolytope I + ((d : ℝ) - 1 / (q : ℝ)) • unitSimplex d

lemma minkowskiRegion_def [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    minkowskiRegion I p q =
      ((p : ℝ) / (q : ℝ)) • newtonPolytope I + ((d : ℝ) - 1 / (q : ℝ)) • unitSimplex d := by
  rfl

@[simp]
lemma mem_minkowskiRegion_iff [CommSemiring K] {I : Ideal (MvPolynomial (Fin d) K)}
    {p q : ℕ} {x : Fin d → ℝ} :
    x ∈ minkowskiRegion I p q ↔
      x ∈ ((p : ℝ) / (q : ℝ)) • newtonPolytope I + ((d : ℝ) - 1 / (q : ℝ)) • unitSimplex d := by
  rfl

lemma convex_minkowskiRegion [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    Convex ℝ (minkowskiRegion I p q) :=
  ((convex_newtonPolytope I).smul _).add ((convex_unitSimplex d).smul _)

lemma isCompact_minkowskiRegion [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    IsCompact (minkowskiRegion I p q) :=
  ((isCompact_newtonPolytope I).smul _).add ((isCompact_unitSimplex d).smul _)

lemma isBounded_minkowskiRegion [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    Bornology.IsBounded (minkowskiRegion I p q) :=
  (isCompact_minkowskiRegion I p q).isBounded

/-- Every minimal monomial generator exponent of `realPower I (p / q)` lies in
`minkowskiRegion I p q`. -/
theorem mem_minkowskiRegion_of_mem_minimalMonomialExponents_realPower [CommRing K] [IsDomain K]
    (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {α : Fin d →₀ ℕ} (hα : α ∈ minimalMonomialExponents (realPower I ((p : ℝ) / (q : ℝ)))) :
    expToReal α ∈ minkowskiRegion I p q := by
  obtain ⟨β, hβ_min, hdiff⟩ := exists_minimalMonomialExponents_pow_sub_mem hI hp hq hα
  rw [realPower_natCast_eq_integralClosureIdeal_pow hI (Or.inr hp.ne')] at hβ_min
  have hβ_rem := mem_newtonPolytope_add_smul_unitSimplex_of_mem_minimalMonomialExponents
    hd (hI.pow p) hβ_min
  rw [Set.mem_add] at hβ_rem
  obtain ⟨y, hy_np, s₁, hs₁, hy_eq⟩ := hβ_rem
  have hy_smul := newtonPolytope_pow_subset hI hp hy_np
  rw [Set.mem_smul_set] at hy_smul
  obtain ⟨z, hz_np, hz_eq⟩ := hy_smul
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdq1 : (0 : ℝ) ≤ ((d * (q - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs_add : s₁ + (expToReal (q • α) - expToReal β) ∈
      ((d : ℝ) - 1 + ((d * (q - 1) : ℕ) : ℝ)) • unitSimplex d := by
    rw [smul_unitSimplex_add d hd1 hdq1]
    exact Set.add_mem_add hs₁ hdiff
  have hcoeff : (d : ℝ) - 1 + ((d * (q - 1) : ℕ) : ℝ) = (d : ℝ) * (q : ℝ) - 1 := by
    rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
    ring
  rw [hcoeff, Set.mem_smul_set] at hs_add
  obtain ⟨u, hu, hu_eq⟩ := hs_add
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqα_eq : expToReal (q • α) = (p : ℝ) • z + ((d : ℝ) * (q : ℝ) - 1) • u := by
    rw [hz_eq, hu_eq, ← add_assoc, hy_eq]
    abel
  have hα_eq : expToReal α =
      ((p : ℝ) / (q : ℝ)) • z + ((d : ℝ) - 1 / (q : ℝ)) • u := by
    have hscaled : expToReal α = (q : ℝ)⁻¹ • expToReal (q • α) := by
      rw [expToReal_nsmul, smul_smul, inv_mul_cancel₀ hq_pos.ne', one_smul]
    rw [hscaled, hqα_eq, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      field_simp [hq_pos.ne']
    · congr 1
      field_simp [hq_pos.ne']
  rw [mem_minkowskiRegion_iff, Set.mem_add, hα_eq]
  exact ⟨_, Set.mem_smul_set.mpr ⟨z, hz_np, rfl⟩, _, Set.mem_smul_set.mpr ⟨u, hu, rfl⟩, rfl⟩

/-- `minkowskiRegion I p q ⊆ (p / q) • NP(I)` for positive `d`, `p`, and `q`. -/
theorem minkowskiRegion_subset_smul_newtonPolyhedron [CommSemiring K]
    (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)} {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    minkowskiRegion I p q ⊆ ((p : ℝ) / (q : ℝ)) • newtonPolyhedron I := by
  rintro x hx
  rw [minkowskiRegion_def, Set.mem_add] at hx
  obtain ⟨_, ha, _, hb, rfl⟩ := hx
  rw [Set.mem_smul_set] at ha hb
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨u, hu, rfl⟩ := hb
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hp) hq_pos
  have hcoeff : 0 ≤ (d : ℝ) - 1 / (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h2 : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr h1
    have h3 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hmem_orth : (((p : ℝ) / (q : ℝ))⁻¹ * ((d : ℝ) - 1 / (q : ℝ))) • u ∈ nonnegOrthant d :=
    smul_mem_nonnegOrthant (mul_nonneg (inv_nonneg.mpr hr_pos.le) hcoeff)
      (unitSimplex_subset_nonnegOrthant d hu)
  have hNP : y + (((p : ℝ) / (q : ℝ))⁻¹ * ((d : ℝ) - 1 / (q : ℝ))) • u ∈ newtonPolyhedron I := by
    rw [newtonPolyhedron_eq_newtonPolytope_add_orthant]
    exact Set.add_mem_add hy hmem_orth
  refine Set.mem_smul_set.mpr ⟨y + (((p : ℝ) / (q : ℝ))⁻¹ * ((d : ℝ) - 1 / (q : ℝ))) • u, hNP, ?_⟩
  rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]

/-- Every lattice point in `minkowskiRegion I p q` defines a monomial in `realPower I (p / q)`. -/
theorem monomial_one_mem_realPower_of_mem_minkowskiRegion [CommRing K]
    (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {α : Fin d →₀ ℕ} (hα : expToReal α ∈ minkowskiRegion I p q) :
    monomial α (1 : K) ∈ realPower I ((p : ℝ) / (q : ℝ)) := by
  rw [realPower_def]
  exact Ideal.subset_span ⟨α, minkowskiRegion_subset_smul_newtonPolyhedron hd hp hq hα, rfl⟩

/-- The rational power `realPower I (p / q)` is generated by the monomials whose exponent vectors
lie in `minkowskiRegion I p q`. -/
theorem realPower_eq_span_minkowskiRegion [CommRing K] [IsDomain K] (hd : 0 < d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    realPower I ((p : ℝ) / (q : ℝ)) =
      Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        {α : Fin d →₀ ℕ | expToReal α ∈ minkowskiRegion I p q}) := by
  apply le_antisymm
  · conv_lhs =>
      rw [(isMonomialIdeal_realPower I ((p : ℝ) / (q : ℝ))).eq_span_minimalMonomialExponents]
    refine Ideal.span_mono (Set.image_mono fun α hα ↦ ?_)
    exact mem_minkowskiRegion_of_mem_minimalMonomialExponents_realPower hd hI hp hq hα
  · rw [Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    exact monomial_one_mem_realPower_of_mem_minkowskiRegion hd hp hq hα

/-- Enlarging the denominator `q ≤ q'` of a fixed rational exponent `p / q = p' / q'` enlarges
the bounding region `minkowskiRegion`. -/
theorem minkowskiRegion_mono_den [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {p q p' q' : ℕ}
    (hq : 0 < q) (hqq' : q ≤ q') (hr : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ)) :
    minkowskiRegion I p q ⊆ minkowskiRegion I p' q' := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rintro _ hx
    rw [minkowskiRegion_def, Set.mem_add] at hx ⊢
    obtain ⟨a, ha, _, _, rfl⟩ := hx
    rw [hr] at ha
    exact ⟨a, ha, 0, Set.mem_smul_set.mpr ⟨0, zero_mem_unitSimplex 0, smul_zero _⟩,
      Subsingleton.elim _ _⟩
  · rintro _ hx
    rw [minkowskiRegion_def, Set.mem_add] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [hr] at ha
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq_le : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqq'
    have h0 : 0 ≤ (d : ℝ) - 1 / (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h2 : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr h1
      have h3 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hle : (d : ℝ) - 1 / (q : ℝ) ≤ (d : ℝ) - 1 / (q' : ℝ) := by
      have hinv : 1 / (q' : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos hq_le
      linarith
    exact ⟨a, ha, b, smul_unitSimplex_mono d h0 hle hb, rfl⟩

end MinkowskiRegion

/-! ### 4. Minkowski algorithm and finite monomial generating set (Algorithm 1 & Prop 4.2) -/

section Algorithm

variable {d : ℕ} {K : Type*}

/-- The set of lattice points `α : Fin d →₀ ℕ` whose real image lies in `minkowskiRegion I p q`
is finite. -/
theorem finite_expToReal_mem_minkowskiRegion [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    {α : Fin d →₀ ℕ | expToReal α ∈ minkowskiRegion I p q}.Finite := by
  obtain ⟨C, hC⟩ := (isBounded_minkowskiRegion I p q).subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let toExp : (Fin d → Fin (N + 1)) → (Fin d →₀ ℕ) :=
    fun f ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (f i : ℕ))
  refine (Set.finite_range toExp).subset fun α hα ↦ ?_
  have hball : expToReal α ∈ Metric.closedBall (0 : Fin d → ℝ) C := hC hα
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  have hle : ∀ i : Fin d, α i ≤ N := by
    intro i
    have hi : ‖expToReal α i‖ ≤ ‖expToReal α‖ := norm_le_pi_norm (expToReal α) i
    have hαR : (α i : ℝ) ≤ C := by
      have habs : |(α i : ℝ)| ≤ C := by simpa [expToReal_apply] using hi.trans hball
      exact (le_abs_self _).trans habs
    have hlt : (α i : ℝ) < (N : ℝ) := hαR.trans_lt hN
    exact (Nat.cast_lt.mp hlt).le
  refine ⟨fun i ↦ ⟨α i, Nat.lt_succ_of_le (hle i)⟩, ?_⟩
  ext i
  simp [toExp]

/-- The finite set of lattice exponent vectors in `minkowskiRegion I p q`. -/
noncomputable def minkowskiGeneratorExponents [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) : Finset (Fin d →₀ ℕ) :=
  (finite_expToReal_mem_minkowskiRegion I p q).toFinset

lemma minkowskiGeneratorExponents_def [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    minkowskiGeneratorExponents I p q = (finite_expToReal_mem_minkowskiRegion I p q).toFinset := by
  rfl

@[simp]
lemma mem_minkowskiGeneratorExponents_iff [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {p q : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ minkowskiGeneratorExponents I p q ↔ expToReal α ∈ minkowskiRegion I p q :=
  Set.Finite.mem_toFinset _

lemma coe_minkowskiGeneratorExponents [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    (minkowskiGeneratorExponents I p q : Set (Fin d →₀ ℕ)) =
      {α : Fin d →₀ ℕ | expToReal α ∈ minkowskiRegion I p q} :=
  Set.Finite.coe_toFinset _

/-- The finite set of monomial generators `{monomial α 1 | α ∈ minkowskiGeneratorExponents I p q}`
produced by the Minkowski algorithm. -/
noncomputable def minkowskiGenerators [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) : Finset (MvPolynomial (Fin d) K) :=
  @Finset.image (Fin d →₀ ℕ) (MvPolynomial (Fin d) K) (Classical.decEq _)
    (fun α ↦ monomial α (1 : K)) (minkowskiGeneratorExponents I p q)

lemma minkowskiGenerators_def [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    minkowskiGenerators I p q =
      @Finset.image (Fin d →₀ ℕ) (MvPolynomial (Fin d) K) (Classical.decEq _)
        (fun α ↦ monomial α (1 : K)) (minkowskiGeneratorExponents I p q) := by
  rfl

@[simp]
lemma mem_minkowskiGenerators_iff [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {p q : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ minkowskiGenerators I p q ↔
      ∃ α ∈ minkowskiGeneratorExponents I p q, monomial α (1 : K) = f :=
  @Finset.mem_image _ _ (Classical.decEq _) _ _ _

lemma coe_minkowskiGenerators [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (p q : ℕ) :
    (minkowskiGenerators I p q : Set (MvPolynomial (Fin d) K)) =
      (fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        (minkowskiGeneratorExponents I p q : Set (Fin d →₀ ℕ)) :=
  @Finset.coe_image _ _ (Classical.decEq _) _ _

/-- Correctness of the Minkowski algorithm: for `0 < d`, `0 < q`, and any `p : ℕ`, the ideal
generated by `minkowskiGenerators I p q` equals `realPower I (p / q)`. -/
theorem ideal_span_minkowskiGenerators_eq_realPower [CommRing K] [IsDomain K] (hd : 0 < d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Ideal.span (minkowskiGenerators I p q : Set (MvPolynomial (Fin d) K)) =
      realPower I ((p : ℝ) / (q : ℝ)) := by
  rw [coe_minkowskiGenerators, coe_minkowskiGeneratorExponents]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · by_cases hbot : I = ⊥
    · rw [hbot, Nat.cast_zero, zero_div, realPower_bot, minkowskiRegion_def, newtonPolytope_bot]
      simp [Set.smul_set_empty, Set.empty_add]
    · obtain ⟨b, hb⟩ := (newtonPolytope_nonempty_iff hI).mpr hbot
      have h0_mem : expToReal (0 : Fin d →₀ ℕ) ∈ minkowskiRegion I 0 q := by
        rw [minkowskiRegion_def, map_zero, Nat.cast_zero, zero_div, Set.mem_add]
        exact ⟨0, Set.mem_smul_set.mpr ⟨b, hb, zero_smul ℝ b⟩,
          0, Set.mem_smul_set.mpr ⟨0, zero_mem_unitSimplex d, smul_zero _⟩, add_zero 0⟩
      have h1_mem : (1 : MvPolynomial (Fin d) K) ∈
          Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
            {α : Fin d →₀ ℕ | expToReal α ∈ minkowskiRegion I 0 q}) := by
        have h1 : (1 : MvPolynomial (Fin d) K) = monomial 0 (1 : K) := by simp
        rw [h1]
        exact Ideal.subset_span ⟨0, h0_mem, rfl⟩
      rw [(Ideal.eq_top_iff_one _).mpr h1_mem, Nat.cast_zero, zero_div,
        realPower_zero_of_ne_bot hI hbot]
  · exact (realPower_eq_span_minkowskiRegion hd hI hp hq).symm

/-- The minimal monomial generator exponents of `realPower I (p / q)` form a subset of
`minkowskiGeneratorExponents I p q`. -/
theorem minimalMonomialFinset_realPower_subset_minkowskiGeneratorExponents [CommRing K]
    [IsDomain K] (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    minimalMonomialFinset (realPower I ((p : ℝ) / (q : ℝ))) ⊆
      minkowskiGeneratorExponents I p q := by
  intro α hα
  rw [mem_minimalMonomialFinset_iff] at hα
  rw [mem_minkowskiGeneratorExponents_iff]
  exact mem_minkowskiRegion_of_mem_minimalMonomialExponents_realPower hd hI hp hq hα

end Algorithm

end Papers.arxiv_2101_10462
