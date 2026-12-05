module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
public import Papers.arxiv_2109_02115.Sampling
public import Papers.arxiv_2109_02115.DualAdversary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Belovs's Quantum OR-Query Learning Algorithm (Theorem 13)

This module constructs Belovs's explicit trigonometric dual adversary solution of norm bound
$W = \pi \sqrt{n}$ for learning an unknown string $x \in \{0, 1\}^n$ from OR queries, and
compiles it via `dualAdversary_to_quantumAlg` into an $O(\sqrt{n})$ quantum phase-query algorithm
on `Cslib.Quantum.runValue Cslib.Quantum.phaseStep` succeeding with probability at least $2 / 3$
(Theorem 13 / `thm:belovs`, `main.tex:611-614`).

## Main definitions

* `Papers.arxiv_2109_02115.belovsQueries`

## Main results

* `Papers.arxiv_2109_02115.belovsQueries_le`
* `Papers.arxiv_2109_02115.thm_belovs` — Theorem 13 (`thm:belovs`)
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Quantum MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Belovs's trigonometric dual adversary solution (Theorem 13) -/

private noncomputable abbrev bisMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))

private lemma isFiniteMeasure_bisMeasure : IsFiniteMeasure bisMeasure :=
  isFiniteMeasure_restrict.mpr (ne_of_lt measure_Ioc_lt_top)

private noncomputable def trigMono (a b : ℕ) : ℝ → ℝ :=
  fun θ => (Real.sin θ) ^ a * (Real.cos θ) ^ b

private lemma memLp_trigMono (a b : ℕ) : MemLp (trigMono a b) 2 bisMeasure := by
  have : IsFiniteMeasure bisMeasure := isFiniteMeasure_bisMeasure
  have hcont : Continuous (trigMono a b) := by
    unfold trigMono
    fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
  rw [trigMono, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hs : |Real.sin θ| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
  have hc : |Real.cos θ| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  nlinarith [pow_nonneg (abs_nonneg (Real.sin θ)) a, pow_nonneg (abs_nonneg (Real.cos θ)) b]

private lemma inner_toLp_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf : MemLp f 2 bisMeasure) (hg : MemLp g 2 bisMeasure) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * g θ := by
  rw [L2.inner_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with θ hθf hθg
  rw [hθf, hθg]
  exact mul_comm (g θ) (f θ)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (Real.pi / 2)) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ i ∈ s, f i θ =
      ∑ i ∈ s, ∫ θ in (0 : ℝ)..(Real.pi / 2), f i θ := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  simp_rw [intervalIntegral.integral_of_le hle]
  exact MeasureTheory.integral_finsetSum s fun i hi => (hf i hi).1

private lemma sum_powerset_pow_card {α : Type*} [DecidableEq α] (A : Finset α) (a b : ℝ) :
    ∑ T ∈ A.powerset, a ^ T.card * b ^ (A \ T).card = (a + b) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ T ∈ s.powerset, a ^ T.card * b ^ (insert x s \ T).card =
          b * ∑ T ∈ s.powerset, a ^ T.card * b ^ (s \ T).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTs : T ⊆ s := Finset.mem_powerset.mp hT
        have hxT : x ∉ T := fun h => hx (hTs h)
        have hdiff : insert x s \ T = insert x (s \ T) := by
          ext y
          simp only [mem_sdiff, mem_insert]
          constructor
          · rintro ⟨rfl | hy, hnot⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hnot⟩
          · rintro (rfl | ⟨hy, hnot⟩)
            · exact ⟨Or.inl rfl, hxT⟩
            · exact ⟨Or.inr hy, hnot⟩
        have hxst : x ∉ s \ T := fun h => hx (Finset.mem_sdiff.mp h).1
        rw [hdiff, Finset.card_insert_of_notMem hxst, pow_succ]
        ring
      have h2 : ∑ T ∈ s.powerset.image (insert x), a ^ T.card * b ^ (insert x s \ T).card =
          a * ∑ T ∈ s.powerset, a ^ T.card * b ^ (s \ T).card := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have hTs : T ⊆ s := Finset.mem_powerset.mp hT
          have hxT : x ∉ T := fun h => hx (hTs h)
          have hdiff : insert x s \ insert x T = s \ T := by
            ext y
            simp only [mem_sdiff, mem_insert]
            constructor
            · rintro ⟨rfl | hy, hnot⟩
              · exact False.elim (hnot (Or.inl rfl))
              · exact ⟨hy, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hy, hnot⟩
              refine ⟨Or.inr hy, ?_⟩
              rintro (rfl | h)
              · exact hx hy
              · exact hnot h
          rw [Finset.card_insert_of_notMem hxT, hdiff, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx₁ : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
          have hx₂ : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun u => Finset.erase u x) heq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro T hT hImg
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hImg
      exact hx (Finset.mem_powerset.mp hT (Finset.mem_insert_self x U))

private lemma integral_sin_mul_cos_pow (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * (Real.cos θ) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  let F : ℝ → ℝ := fun θ => -(((k + 1 : ℕ) : ℝ)⁻¹) * (Real.cos ^ (k + 1)) θ
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.sin θ * (Real.cos θ) ^ k) θ := by
    intro θ _
    have hpow := (Real.hasDerivAt_cos θ).pow (k + 1)
    have hmul := hpow.const_mul (-(((k + 1 : ℕ) : ℝ)⁻¹))
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert hmul using 1
    push_cast
    field_simp [hne]
  have hint : IntervalIntegrable (fun θ => Real.sin θ * (Real.cos θ) ^ k) volume 0
      (Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Pi.pow_apply, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero k), mul_zero,
    Real.cos_zero, one_pow, mul_one, zero_sub, neg_neg]

/-- Finite-dimensional real subspace of $L^2((0, \pi/2])$ spanned by
$\{\sin^a \theta \cos^b \theta : a, b \le n\}$. -/
private noncomputable def trigSubspace (n : ℕ) : Submodule ℝ (Lp ℝ 2 bisMeasure) :=
  Submodule.span ℝ (Set.range fun p : Fin (n + 1) × Fin (n + 1) =>
    (memLp_trigMono p.1.1 p.2.1).toLp (trigMono p.1.1 p.2.1))

private lemma finiteDimensional_trigSubspace (n : ℕ) : FiniteDimensional ℝ (trigSubspace n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Coordinate embedding `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)` preserving
real inner products and norms. -/
private noncomputable def realToComplexVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun k => (v.ofLp k : ℂ)

private lemma inner_realToComplexVec {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪realToComplexVec v, realToComplexVec w⟫_ℂ = (⟪v, w⟫_ℝ : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp only [Pi.star_apply, realToComplexVec, star_trivial, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma norm_sq_realToComplexVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖realToComplexVec v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [realToComplexVec]

/-- Isometric embedding of `trigSubspace n` into `EuclideanSpace ℂ (Fin d)` via
`stdOrthonormalBasis`. -/
private noncomputable def embedTrig (n : ℕ) (h : trigSubspace n) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ (trigSubspace n))) :=
  have : FiniteDimensional ℝ (trigSubspace n) := finiteDimensional_trigSubspace n
  realToComplexVec ((stdOrthonormalBasis ℝ (trigSubspace n)).repr h)

private lemma inner_embedTrig (n : ℕ) (h₁ h₂ : trigSubspace n) :
    ⟪embedTrig n h₁, embedTrig n h₂⟫_ℂ = (⟪h₁.1, h₂.1⟫_ℝ : ℂ) := by
  have : FiniteDimensional ℝ (trigSubspace n) := finiteDimensional_trigSubspace n
  unfold embedTrig
  rw [inner_realToComplexVec, (stdOrthonormalBasis ℝ (trigSubspace n)).repr.inner_map_map]
  rfl

private lemma norm_sq_embedTrig (n : ℕ) (h : trigSubspace n) :
    ‖embedTrig n h‖ ^ 2 = ⟪h.1, h.1⟫_ℝ := by
  have : FiniteDimensional ℝ (trigSubspace n) := finiteDimensional_trigSubspace n
  unfold embedTrig
  rw [norm_sq_realToComplexVec, (stdOrthonormalBasis ℝ (trigSubspace n)).repr.norm_map,
    ← real_inner_self_eq_norm_sq]
  rfl

private noncomputable def trigBasisElem (n : ℕ) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    trigSubspace n :=
  ⟨(memLp_trigMono a b).toLp (trigMono a b),
    Submodule.subset_span ⟨(⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩), rfl⟩⟩

private def zerosOf {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = false

private def onesOf {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

private def suppS {n : ℕ} (S : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => S i = true

private lemma orQuery_eq_false_iff_subset {n : ℕ} (x S : Fin n → Bool) :
    orQuery x S = false ↔ suppS S ⊆ zerosOf x := by
  rw [orQuery_apply, decide_eq_false_iff_not, not_exists]
  constructor
  · intro h i hi
    have hSi : S i = true := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    cases hxi : x i
    · rfl
    · exact False.elim (h i ⟨hSi, hxi⟩)
  · intro hsub i ⟨hSi, hxi⟩
    have hz := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSi⟩)
    have hxf : x i = false := (Finset.mem_filter.mp hz).2
    rw [hxi] at hxf
    exact Bool.noConfusion hxf

private lemma orQuery_eq_true_of_card_inter_eq_one {n : ℕ} {y S : Fin n → Bool}
    (h : (suppS S ∩ onesOf y).card = 1) : orQuery y S = true := by
  have hne : (suppS S ∩ onesOf y).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_inter, suppS, onesOf, Finset.mem_filter, Finset.mem_filter] at hi
  rw [orQuery_apply, decide_eq_true_eq]
  exact ⟨i, hi.1.2, hi.2.2⟩

private noncomputable def belovsU (n : ℕ) (x S : Fin n → Bool) : trigSubspace n :=
  if orQuery x S = false then
    (Real.sqrt (Real.sqrt (n : ℝ))) •
      trigBasisElem n (suppS S).card (zerosOf x \ suppS S).card
        (le_trans (Finset.card_le_univ _) (by simp))
        (le_trans (Finset.card_le_univ _) (by simp))
  else 0

private noncomputable def belovsV (n : ℕ) (y S : Fin n → Bool) : trigSubspace n :=
  if (suppS S ∩ onesOf y).card = 1 then
    ((Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) •
      trigBasisElem n ((suppS S).card - 1) (zerosOf y \ suppS S).card
        (le_trans (Nat.sub_le _ 1) (le_trans (Finset.card_le_univ _) (by simp)))
        (le_trans (Finset.card_le_univ _) (by simp))
  else 0

private lemma belovsU_norm_sq_sum {n : ℕ} (x : Fin n → Bool) :
    ∑ S : Fin n → Bool, ⟪(belovsU n x S).1, (belovsU n x S).1⟫_ℝ =
      (Real.pi / 2) * Real.sqrt (n : ℝ) := by
  have hterm : ∀ S : Fin n → Bool,
      ⟪(belovsU n x S).1, (belovsU n x S).1⟫_ℝ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          if orQuery x S = false then
            Real.sqrt (n : ℝ) *
              ((Real.sin θ) ^ 2) ^ (suppS S).card *
              ((Real.cos θ) ^ 2) ^ (zerosOf x \ suppS S).card
          else 0 := by
    intro S
    by_cases hor : orQuery x S = false
    · simp only [belovsU, hor, ↓reduceIte, Submodule.coe_smul_of_tower, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, trigBasisElem]
      rw [inner_toLp_eq_intervalIntegral, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hsq : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
          Real.sqrt (n : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      simp only [trigMono]
      calc Real.sqrt (Real.sqrt (n : ℝ)) * (Real.sqrt (Real.sqrt (n : ℝ)) *
              ((Real.sin θ ^ (suppS S).card * Real.cos θ ^ (zerosOf x \ suppS S).card) *
                (Real.sin θ ^ (suppS S).card * Real.cos θ ^ (zerosOf x \ suppS S).card)))
          = (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ))) *
              ((Real.sin θ ^ (suppS S).card * Real.sin θ ^ (suppS S).card) *
                (Real.cos θ ^ (zerosOf x \ suppS S).card *
                  Real.cos θ ^ (zerosOf x \ suppS S).card)) := by ring
        _ = Real.sqrt (n : ℝ) *
              ((Real.sin θ ^ 2) ^ (suppS S).card *
                (Real.cos θ ^ 2) ^ (zerosOf x \ suppS S).card) := by
            rw [hsq, ← pow_add, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul]
        _ = _ := by ring
    · simp [belovsU, hor]
  simp_rw [hterm]
  rw [← intervalIntegral_finset_sum]
  · have hpoint : ∀ θ : ℝ,
        (∑ S : Fin n → Bool,
          if orQuery x S = false then
            Real.sqrt (n : ℝ) *
              ((Real.sin θ) ^ 2) ^ (suppS S).card *
              ((Real.cos θ) ^ 2) ^ (zerosOf x \ suppS S).card
          else 0) = Real.sqrt (n : ℝ) := by
      intro θ
      rw [← Finset.sum_filter]
      let f : Finset (Fin n) → (Fin n → Bool) := fun T i => decide (i ∈ T)
      have hbij : ∑ S ∈ Finset.univ.filter (fun S => orQuery x S = false),
            Real.sqrt (n : ℝ) * ((Real.sin θ) ^ 2) ^ (suppS S).card *
              ((Real.cos θ) ^ 2) ^ (zerosOf x \ suppS S).card =
          ∑ T ∈ (zerosOf x).powerset,
            Real.sqrt (n : ℝ) * ((Real.sin θ) ^ 2) ^ T.card *
              ((Real.cos θ) ^ 2) ^ (zerosOf x \ T).card := by
        refine (Finset.sum_bij (fun T _ => f T) ?_ ?_ ?_ ?_).symm
        · intro T hT
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orQuery_eq_false_iff_subset x _).mpr ?_⟩
          have hsupp : suppS (f T) = T := by ext i; simp [suppS, f]
          rw [hsupp]
          exact Finset.mem_powerset.mp hT
        · intro T₁ _ T₂ _ heq
          ext i
          have := congrFun heq i
          simpa [f] using this
        · intro S hS
          refine ⟨suppS S, Finset.mem_powerset.mpr
            ((orQuery_eq_false_iff_subset x S).mp (Finset.mem_filter.mp hS).2), ?_⟩
          funext i
          simp [f, suppS]
        · intro T _
          have hsupp : suppS (f T) = T := by ext i; simp [suppS, f]
          rw [hsupp]
      rw [hbij]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_powerset_pow_card, Real.sin_sq_add_cos_sq, one_pow, mul_one]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · intro S _
    split_ifs
    · exact Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    · exact intervalIntegrable_const

private lemma belovsV_norm_sq_sum_le {n : ℕ} (hn : 0 < n) (y : Fin n → Bool) :
    ∑ S : Fin n → Bool, ⟪(belovsV n y S).1, (belovsV n y S).1⟫_ℝ ≤
      (Real.pi / 2) * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ S : Fin n → Bool,
      ⟪(belovsV n y S).1, (belovsV n y S).1⟫_ℝ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          if (suppS S ∩ onesOf y).card = 1 then
            (Real.sqrt (n : ℝ))⁻¹ *
              ((Real.sin θ) ^ 2) ^ ((suppS S).card - 1) *
              ((Real.cos θ) ^ 2) ^ (zerosOf y \ suppS S).card
          else 0 := by
    intro S
    by_cases hc : (suppS S ∩ onesOf y).card = 1
    · simp only [belovsV, hc, ↓reduceIte, Submodule.coe_smul_of_tower, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, trigBasisElem]
      rw [inner_toLp_eq_intervalIntegral, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hsq : (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ =
          (Real.sqrt (n : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      simp only [trigMono]
      calc (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ * ((Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ *
              ((Real.sin θ ^ ((suppS S).card - 1) * Real.cos θ ^ (zerosOf y \ suppS S).card) *
                (Real.sin θ ^ ((suppS S).card - 1) * Real.cos θ ^ (zerosOf y \ suppS S).card)))
          = ((Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) *
              ((Real.sin θ ^ ((suppS S).card - 1) * Real.sin θ ^ ((suppS S).card - 1)) *
                (Real.cos θ ^ (zerosOf y \ suppS S).card *
                  Real.cos θ ^ (zerosOf y \ suppS S).card)) := by ring
        _ = (Real.sqrt (n : ℝ))⁻¹ *
              ((Real.sin θ ^ 2) ^ ((suppS S).card - 1) *
                (Real.cos θ ^ 2) ^ (zerosOf y \ suppS S).card) := by
            rw [hsq, ← pow_add, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul]
        _ = _ := by ring
    · simp [belovsV, hc]
  simp_rw [hterm]
  rw [← intervalIntegral_finset_sum]
  · have hpoint : ∀ θ : ℝ,
        (∑ S : Fin n → Bool,
          if (suppS S ∩ onesOf y).card = 1 then
            (Real.sqrt (n : ℝ))⁻¹ *
              ((Real.sin θ) ^ 2) ^ ((suppS S).card - 1) *
              ((Real.cos θ) ^ 2) ^ (zerosOf y \ suppS S).card
          else 0) = ((onesOf y).card : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by
      intro θ
      rw [← Finset.sum_filter]
      let g : Fin n × Finset (Fin n) → (Fin n → Bool) :=
        fun p i => decide (i = p.1 ∨ i ∈ p.2)
      have hbij : ∑ S ∈ Finset.univ.filter (fun S => (suppS S ∩ onesOf y).card = 1),
            (Real.sqrt (n : ℝ))⁻¹ * ((Real.sin θ) ^ 2) ^ ((suppS S).card - 1) *
              ((Real.cos θ) ^ 2) ^ (zerosOf y \ suppS S).card =
          ∑ p ∈ onesOf y ×ˢ (zerosOf y).powerset,
            (Real.sqrt (n : ℝ))⁻¹ * ((Real.sin θ) ^ 2) ^ p.2.card *
              ((Real.cos θ) ^ 2) ^ (zerosOf y \ p.2).card := by
        refine (Finset.sum_bij (fun p _ => g p) ?_ ?_ ?_ ?_).symm
        · intro ⟨j, T⟩ hp
          rw [Finset.mem_product] at hp
          have hj1 : y j = true := (Finset.mem_filter.mp hp.1).2
          have hTz : T ⊆ zerosOf y := Finset.mem_powerset.mp hp.2
          have hsupp : suppS (g (j, T)) = insert j T := by ext i; simp [suppS, g]
          have hinter : suppS (g (j, T)) ∩ onesOf y = {j} := by
            ext i
            rw [hsupp, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, onesOf,
              Finset.mem_filter]
            constructor
            · rintro ⟨rfl | hiT, _, hyi⟩
              · rfl
              · have hyf : y i = false := (Finset.mem_filter.mp (hTz hiT)).2
                rw [hyi] at hyf; exact Bool.noConfusion hyf
            · rintro rfl; exact ⟨Or.inl rfl, Finset.mem_univ _, hj1⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinter, Finset.card_singleton]⟩
        · intro ⟨j₁, T₁⟩ hp₁ ⟨j₂, T₂⟩ hp₂ heq
          rw [Finset.mem_product] at hp₁ hp₂
          have hj₁ : y j₁ = true := (Finset.mem_filter.mp hp₁.1).2
          have hj₂ : y j₂ = true := (Finset.mem_filter.mp hp₂.1).2
          have hT₁ : T₁ ⊆ zerosOf y := Finset.mem_powerset.mp hp₁.2
          have hT₂ : T₂ ⊆ zerosOf y := Finset.mem_powerset.mp hp₂.2
          have hset : insert j₁ T₁ = insert j₂ T₂ := by
            ext i
            have := congrArg (· = true) (congrFun heq i)
            simpa [g] using this
          have hj_eq : j₁ = j₂ := by
            have hmem : j₁ ∈ insert j₂ T₂ := hset ▸ Finset.mem_insert_self j₁ T₁
            rcases Finset.mem_insert.mp hmem with rfl | hmemT₂
            · rfl
            · have hyf : y j₁ = false := (Finset.mem_filter.mp (hT₂ hmemT₂)).2
              rw [hj₁] at hyf; exact Bool.noConfusion hyf
          subst hj_eq
          have hnj₁ : j₁ ∉ T₁ := fun h => by
            have := (Finset.mem_filter.mp (hT₁ h)).2; rw [hj₁] at this; exact Bool.noConfusion this
          have hnj₂ : j₁ ∉ T₂ := fun h => by
            have := (Finset.mem_filter.mp (hT₂ h)).2; rw [hj₁] at this; exact Bool.noConfusion this
          have hTeq : T₁ = T₂ := by
            have := congrArg (fun u => Finset.erase u j₁) hset
            simpa [Finset.erase_insert hnj₁, Finset.erase_insert hnj₂] using this
          exact Prod.ext rfl hTeq
        · intro S hS
          have hcard : (suppS S ∩ onesOf y).card = 1 := (Finset.mem_filter.mp hS).2
          obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard
          have hj_mem : j ∈ suppS S ∩ onesOf y := hj_eq ▸ Finset.mem_singleton_self j
          have hjS : j ∈ suppS S := (Finset.mem_inter.mp hj_mem).1
          have hj1 : j ∈ onesOf y := (Finset.mem_inter.mp hj_mem).2
          refine ⟨(j, suppS S ∩ zerosOf y), Finset.mem_product.mpr
            ⟨hj1, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
          funext i
          simp only [g, Finset.mem_inter, suppS, zerosOf, Finset.mem_filter, Finset.mem_univ,
            true_and]
          by_cases hSi : S i = true
          · cases hyi : y i
            · simp [hSi]
            · have hi_in : i ∈ suppS S ∩ onesOf y := Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSi⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩⟩
              rw [hj_eq, Finset.mem_singleton] at hi_in
              subst hi_in
              simp [hSi]
          · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
            have hij : i ≠ j := fun h => by
              subst h
              have := (Finset.mem_filter.mp hjS).2
              rw [hSf] at this; exact Bool.noConfusion this
            simp [hSf, hij]
        · intro ⟨j, T⟩ hp
          rw [Finset.mem_product] at hp
          have hj1 : y j = true := (Finset.mem_filter.mp hp.1).2
          have hTz : T ⊆ zerosOf y := Finset.mem_powerset.mp hp.2
          have hjT : j ∉ T := fun h => by
            have := (Finset.mem_filter.mp (hTz h)).2; rw [hj1] at this; exact Bool.noConfusion this
          have hsupp : suppS (g (j, T)) = insert j T := by ext i; simp [suppS, g]
          have hdiff : zerosOf y \ insert j T = zerosOf y \ T := by
            ext i
            simp only [mem_sdiff, mem_insert, zerosOf, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hyi, hnot⟩; exact ⟨hyi, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hyi, hnot⟩
              refine ⟨hyi, ?_⟩
              rintro (rfl | h)
              · rw [hj1] at hyi; exact Bool.noConfusion hyi
              · exact hnot h
          rw [hsupp, Finset.card_insert_of_notMem hjT, Nat.add_sub_cancel, hdiff]
      rw [hbij, Finset.sum_product]
      have hinner : ∀ _j ∈ onesOf y,
          (∑ T ∈ (zerosOf y).powerset,
            (Real.sqrt (n : ℝ))⁻¹ * ((Real.sin θ) ^ 2) ^ T.card *
              ((Real.cos θ) ^ 2) ^ (zerosOf y \ T).card) = (Real.sqrt (n : ℝ))⁻¹ := by
        intro _ _
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [sum_powerset_pow_card, Real.sin_sq_add_cos_sq, one_pow, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hcard_le : ((onesOf y).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
    have hsq : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
      have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      rw [mul_inv_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt hn_pos.le]
    have hle1 : ((onesOf y).card : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ≤ Real.sqrt (n : ℝ) := by
      calc ((onesOf y).card : ℝ) * (Real.sqrt (n : ℝ))⁻¹
          ≤ (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = Real.sqrt (n : ℝ) := hsq
    exact mul_le_mul_of_nonneg_left hle1 (by positivity)
  · intro S _
    split_ifs
    · exact Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    · exact intervalIntegrable_const

private lemma belovsUV_inner_sum {n : ℕ} (hn : 0 < n) {x y : Fin n → Bool} (hxy : x ≠ y) :
    ∑ S : Fin n → Bool, ⟪(belovsU n x S).1, (belovsV n y S).1⟫_ℝ =
      ((onesOf y \ onesOf x).card : ℝ) /
        (((onesOf x \ onesOf y).card + (onesOf y \ onesOf x).card : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcancel : Real.sqrt (Real.sqrt (n : ℝ)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne'
  set A := onesOf y \ onesOf x
  set B := onesOf x \ onesOf y
  set Z := zerosOf x ∩ zerosOf y
  have hAB_pos : 0 < B.card + A.card := by
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    cases hxi : x i <;> cases hyi : y i
    · exact False.elim (hi (by rw [hxi, hyi]))
    · have : i ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩,
        by simp [onesOf, hxi]⟩
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    · have : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩,
        by simp [onesOf, hyi]⟩
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    · exact False.elim (hi (by rw [hxi, hyi]))
  have hterm : ∀ S : Fin n → Bool,
      ⟪(belovsU n x S).1, (belovsV n y S).1⟫_ℝ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          if orQuery x S = false ∧ (suppS S ∩ onesOf y).card = 1 then
            Real.sin θ ^ (suppS S).card * Real.cos θ ^ (zerosOf x \ suppS S).card *
              (Real.sin θ ^ ((suppS S).card - 1) * Real.cos θ ^ (zerosOf y \ suppS S).card)
          else 0 := by
    intro S
    by_cases hcond : orQuery x S = false ∧ (suppS S ∩ onesOf y).card = 1
    · rcases hcond with ⟨hor, hc⟩
      simp only [belovsU, belovsV, hor, hc, and_self, ↓reduceIte, Submodule.coe_smul_of_tower,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, trigBasisElem]
      rw [← mul_assoc, mul_comm (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹, hcancel, one_mul,
        inner_toLp_eq_intervalIntegral]
      rfl
    · have h0 : ⟪(belovsU n x S).1, (belovsV n y S).1⟫_ℝ = 0 := by
        by_cases hor : orQuery x S = false
        · have hnc : (suppS S ∩ onesOf y).card ≠ 1 := fun h => hcond ⟨hor, h⟩
          simp [belovsU, belovsV, hor, hnc]
        · simp [belovsU, hor]
      rw [h0]
      simp [hcond]
  simp_rw [hterm]
  rw [← intervalIntegral_finset_sum]
  · have hpoint : ∀ θ : ℝ,
        (∑ S : Fin n → Bool,
          if orQuery x S = false ∧ (suppS S ∩ onesOf y).card = 1 then
            Real.sin θ ^ (suppS S).card * Real.cos θ ^ (zerosOf x \ suppS S).card *
              (Real.sin θ ^ ((suppS S).card - 1) * Real.cos θ ^ (zerosOf y \ suppS S).card)
          else 0) =
        (A.card : ℝ) * (Real.sin θ * (Real.cos θ) ^ (B.card + A.card - 1)) := by
      intro θ
      rw [← Finset.sum_filter]
      let g : Fin n × Finset (Fin n) → (Fin n → Bool) :=
        fun p i => decide (i = p.1 ∨ i ∈ p.2)
      have hdisj_AZ : Disjoint A Z := by
        rw [Finset.disjoint_left]
        intro i hiA hiZ
        have hy1 : y i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiA).1).2
        have hy0 : y i = false := (Finset.mem_filter.mp (Finset.mem_inter.mp hiZ).2).2
        rw [hy1] at hy0; exact Bool.noConfusion hy0
      have hdisj_BZ : Disjoint B Z := by
        rw [Finset.disjoint_left]
        intro i hiB hiZ
        have hx1 : x i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiB).1).2
        have hx0 : x i = false := (Finset.mem_filter.mp (Finset.mem_inter.mp hiZ).1).2
        rw [hx1] at hx0; exact Bool.noConfusion hx0
      have hzx_eq : zerosOf x = A ∪ Z := by
        ext i
        simp only [A, Z, zerosOf, onesOf, mem_union, mem_sdiff, mem_inter, mem_filter, mem_univ,
          true_and]
        cases x i <;> cases y i <;> simp
      have hzy_eq : zerosOf y = B ∪ Z := by
        ext i
        simp only [B, Z, zerosOf, onesOf, mem_union, mem_sdiff, mem_inter, mem_filter, mem_univ,
          true_and]
        cases x i <;> cases y i <;> simp
      have hbij : ∑ S ∈ Finset.univ.filter
              (fun S => orQuery x S = false ∧ (suppS S ∩ onesOf y).card = 1),
            Real.sin θ ^ (suppS S).card * Real.cos θ ^ (zerosOf x \ suppS S).card *
              (Real.sin θ ^ ((suppS S).card - 1) * Real.cos θ ^ (zerosOf y \ suppS S).card) =
          ∑ p ∈ A ×ˢ Z.powerset,
            Real.sin θ * Real.cos θ ^ (B.card + A.card - 1) *
              (((Real.sin θ) ^ 2) ^ p.2.card * ((Real.cos θ) ^ 2) ^ (Z \ p.2).card) := by
        refine (Finset.sum_bij (fun p _ => g p) ?_ ?_ ?_ ?_).symm
        · intro ⟨j, T⟩ hp
          rw [Finset.mem_product] at hp
          have hjA : j ∈ A := hp.1
          have hTZ : T ⊆ Z := Finset.mem_powerset.mp hp.2
          have hsupp : suppS (g (j, T)) = insert j T := by ext i; simp [suppS, g]
          have hsub_zx : suppS (g (j, T)) ⊆ zerosOf x := by
            rw [hsupp, hzx_eq]
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hiT
            · exact Finset.mem_union_left Z hjA
            · exact Finset.mem_union_right A (hTZ hiT)
          have hinter : suppS (g (j, T)) ∩ onesOf y = {j} := by
            ext i
            rw [hsupp, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hiT, hi1⟩
              · rfl
              · have hy0 : y i = false := (Finset.mem_filter.mp (Finset.mem_inter.mp (hTZ hiT)).2).2
                have hy1 : y i = true := (Finset.mem_filter.mp hi1).2
                rw [hy1] at hy0; exact Bool.noConfusion hy0
            · rintro rfl
              exact ⟨Or.inl rfl, (Finset.mem_sdiff.mp hjA).1⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (orQuery_eq_false_iff_subset x _).mpr hsub_zx, by rw [hinter, Finset.card_singleton]⟩
        · intro ⟨j₁, T₁⟩ hp₁ ⟨j₂, T₂⟩ hp₂ heq
          rw [Finset.mem_product] at hp₁ hp₂
          have hT₁ : T₁ ⊆ Z := Finset.mem_powerset.mp hp₁.2
          have hT₂ : T₂ ⊆ Z := Finset.mem_powerset.mp hp₂.2
          have hset : insert j₁ T₁ = insert j₂ T₂ := by
            ext i
            have := congrArg (· = true) (congrFun heq i)
            simpa [g] using this
          have hj_eq : j₁ = j₂ := by
            rcases Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self j₁ T₁) with rfl | hmem
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj_AZ hp₁.1 (hT₂ hmem))
          subst hj_eq
          have hnj₁ : j₁ ∉ T₁ := fun h => Finset.disjoint_left.mp hdisj_AZ hp₁.1 (hT₁ h)
          have hnj₂ : j₁ ∉ T₂ := fun h => Finset.disjoint_left.mp hdisj_AZ hp₁.1 (hT₂ h)
          have hTeq : T₁ = T₂ := by
            have := congrArg (fun u => Finset.erase u j₁) hset
            simpa [Finset.erase_insert hnj₁, Finset.erase_insert hnj₂] using this
          exact Prod.ext rfl hTeq
        · intro S hS
          rcases (Finset.mem_filter.mp hS).2 with ⟨hor, hcard⟩
          have hsub_zx : suppS S ⊆ zerosOf x := (orQuery_eq_false_iff_subset x S).mp hor
          obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard
          have hj_mem : j ∈ suppS S ∩ onesOf y := hj_eq ▸ Finset.mem_singleton_self j
          have hjS : j ∈ suppS S := (Finset.mem_inter.mp hj_mem).1
          have hj1 : j ∈ onesOf y := (Finset.mem_inter.mp hj_mem).2
          have hjx0 : x j = false := (Finset.mem_filter.mp (hsub_zx hjS)).2
          have hjA : j ∈ A := Finset.mem_sdiff.mpr ⟨hj1, by simp [onesOf, hjx0]⟩
          refine ⟨(j, suppS S ∩ Z), Finset.mem_product.mpr
            ⟨hjA, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
          funext i
          simp only [g]
          by_cases hSi : S i = true
          · have hiS : i ∈ suppS S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSi⟩
            have hix0 : x i = false := (Finset.mem_filter.mp (hsub_zx hiS)).2
            cases hyi : y i
            · have hiZ : i ∈ Z := Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix0⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩⟩
              simp [hSi, hiS, hiZ]
            · have hi_in : i ∈ suppS S ∩ onesOf y := Finset.mem_inter.mpr
                ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩⟩
              rw [hj_eq, Finset.mem_singleton] at hi_in
              subst hi_in
              simp [hSi]
          · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
            have hiS : i ∉ suppS S := by simp [suppS, hSf]
            have hij : i ≠ j := fun h => hiS (h ▸ hjS)
            simp [hSf, hij, hiS]
        · intro ⟨j, T⟩ hp
          rw [Finset.mem_product] at hp
          have hjA : j ∈ A := hp.1
          have hTZ : T ⊆ Z := Finset.mem_powerset.mp hp.2
          have hjT : j ∉ T := fun h => Finset.disjoint_left.mp hdisj_AZ hjA (hTZ h)
          have hsupp : suppS (g (j, T)) = insert j T := by ext i; simp [suppS, g]
          have hcard_S : (suppS (g (j, T))).card = T.card + 1 := by
            rw [hsupp, Finset.card_insert_of_notMem hjT]
          have hdiff_x : (zerosOf x \ suppS (g (j, T))).card = (A.card - 1) + (Z \ T).card := by
            have hset : zerosOf x \ suppS (g (j, T)) = (A.erase j) ∪ (Z \ T) := by
              rw [hsupp, hzx_eq]
              ext i
              simp only [mem_sdiff, mem_union, mem_insert, mem_erase]
              constructor
              · rintro ⟨hiA | hiZ, hnot⟩
                · exact Or.inl ⟨fun h => hnot (Or.inl h), hiA⟩
                · exact Or.inr ⟨hiZ, fun h => hnot (Or.inr h)⟩
              · rintro (⟨hij, hiA⟩ | ⟨hiZ, hiT⟩)
                · refine ⟨Or.inl hiA, ?_⟩
                  rintro (rfl | h)
                  · exact hij rfl
                  · exact Finset.disjoint_left.mp hdisj_AZ hiA (hTZ h)
                · refine ⟨Or.inr hiZ, ?_⟩
                  rintro (rfl | h)
                  · exact Finset.disjoint_left.mp hdisj_AZ hjA hiZ
                  · exact hiT h
            rw [hset, Finset.card_union_of_disjoint, Finset.card_erase_of_mem hjA]
            exact hdisj_AZ.mono (Finset.erase_subset j A) Finset.sdiff_subset
          have hdiff_y : (zerosOf y \ suppS (g (j, T))).card = B.card + (Z \ T).card := by
            have hset : zerosOf y \ suppS (g (j, T)) = B ∪ (Z \ T) := by
              rw [hsupp, hzy_eq]
              ext i
              simp only [mem_sdiff, mem_union, mem_insert]
              constructor
              · rintro ⟨hiB | hiZ, hnot⟩
                · exact Or.inl hiB
                · exact Or.inr ⟨hiZ, fun h => hnot (Or.inr h)⟩
              · rintro (hiB | ⟨hiZ, hiT⟩)
                · refine ⟨Or.inl hiB, ?_⟩
                  rintro (rfl | h)
                  · have hx1 : x i = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiB).1).2
                    have hx0 : x i = false := by
                      have := (Finset.mem_sdiff.mp hjA).2
                      simp only [onesOf, mem_filter, mem_univ, true_and] at this
                      exact Bool.eq_false_iff.mpr this
                    rw [hx1] at hx0; exact Bool.noConfusion hx0
                  · exact Finset.disjoint_left.mp hdisj_BZ hiB (hTZ h)
                · refine ⟨Or.inr hiZ, ?_⟩
                  rintro (rfl | h)
                  · exact Finset.disjoint_left.mp hdisj_AZ hjA hiZ
                  · exact hiT h
            rw [hset, Finset.card_union_of_disjoint]
            exact Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_BZ
          have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hjA⟩
          have hcos_exp : (A.card - 1) + (Z \ T).card + (B.card + (Z \ T).card) =
              (B.card + A.card - 1) + 2 * (Z \ T).card := by omega
          rw [hcard_S, Nat.add_sub_cancel, hdiff_x, hdiff_y]
          calc Real.sin θ * Real.cos θ ^ (B.card + A.card - 1) *
                ((Real.sin θ ^ 2) ^ T.card * (Real.cos θ ^ 2) ^ (Z \ T).card)
              = (Real.sin θ * Real.sin θ ^ (2 * T.card)) *
                  (Real.cos θ ^ (B.card + A.card - 1) * Real.cos θ ^ (2 * (Z \ T).card)) := by
                rw [← pow_mul, ← pow_mul]; ring
            _ = Real.sin θ ^ (T.card + 1 + T.card) *
                  Real.cos θ ^ ((A.card - 1) + (Z \ T).card + (B.card + (Z \ T).card)) := by
                rw [← pow_succ', ← pow_add, hcos_exp]
                have hexp : 2 * T.card + 1 = T.card + 1 + T.card := by omega
                rw [hexp]
            _ = Real.sin θ ^ (T.card + 1) * Real.cos θ ^ ((A.card - 1) + (Z \ T).card) *
                  (Real.sin θ ^ T.card * Real.cos θ ^ (B.card + (Z \ T).card)) := by
                rw [pow_add, pow_add]; ring
      rw [hbij, Finset.sum_product]
      have hinner : ∀ _j ∈ A,
          (∑ T ∈ Z.powerset, Real.sin θ * Real.cos θ ^ (B.card + A.card - 1) *
            (((Real.sin θ) ^ 2) ^ T.card * ((Real.cos θ) ^ 2) ^ (Z \ T).card)) =
          Real.sin θ * Real.cos θ ^ (B.card + A.card - 1) := by
        intro _ _
        rw [← Finset.mul_sum, sum_powerset_pow_card, Real.sin_sq_add_cos_sq, one_pow, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_pow]
    have hsub1 : B.card + A.card - 1 + 1 = B.card + A.card := by omega
    rw [hsub1, div_eq_mul_inv]
  · intro S _
    split_ifs
    · exact Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
    · exact intervalIntegrable_const

/-- Belovs's trigonometric `DualAdversarySolution` for OR-query learning of $x \in \{0, 1\}^n$
($n \ge 1$) with adversary norm bound $W = \pi \sqrt{n}$. -/
private noncomputable def belovsDualSol (n : ℕ) (hn : 0 < n) :
    DualAdversarySolution (Fin n → Bool) (Fin n → Bool)
      (Fin (Module.finrank ℝ (trigSubspace n)) ⊕ Fin (Module.finrank ℝ (trigSubspace n)))
      orQuery where
  u x S := WithLp.toLp 2 fun
    | Sum.inl k => if orQuery x S = false then (embedTrig n (belovsU n x S)).ofLp k else 0
    | Sum.inr k => if orQuery x S = true then (embedTrig n (belovsV n x S)).ofLp k else 0
  v y S := WithLp.toLp 2 fun
    | Sum.inl k => if orQuery y S = true then (embedTrig n (belovsV n y S)).ofLp k else 0
    | Sum.inr k => if orQuery y S = false then (embedTrig n (belovsU n y S)).ofLp k else 0
  W := Real.pi * Real.sqrt (n : ℝ)
  hW_pos := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  hinner x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      trans ∑ S : Fin n → Bool,
          (((⟪(belovsU n x S).1, (belovsV n y S).1⟫_ℝ : ℝ) : ℂ) +
            ((⟪(belovsU n y S).1, (belovsV n x S).1⟫_ℝ : ℝ) : ℂ))
      · refine Finset.sum_congr rfl fun S _ => ?_
        cases hox : orQuery x S <;> cases hoy : orQuery y S
        · have hvx : belovsV n x S = 0 := by
            unfold belovsV
            have hnc : (suppS S ∩ onesOf x).card ≠ 1 := fun hc => by
              have := orQuery_eq_true_of_card_inter_eq_one hc; rw [hox] at this; cases this
            simp [hnc]
          have hvy : belovsV n y S = 0 := by
            unfold belovsV
            have hnc : (suppS S ∩ onesOf y).card ≠ 1 := fun hc => by
              have := orQuery_eq_true_of_card_inter_eq_one hc; rw [hoy] at this; cases this
            simp [hnc]
          simp [hvx, hvy]
        · have huy : belovsU n y S = 0 := by simp [belovsU, hoy]
          simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, huy,
            Submodule.coe_zero, inner_zero_left, Complex.ofReal_zero, add_zero]
          rw [← inner_embedTrig n (belovsU n x S) (belovsV n y S),
            EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct, Fintype.sum_sum_type]
          simp
        · have hux : belovsU n x S = 0 := by simp [belovsU, hox]
          simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, hux,
            Submodule.coe_zero, inner_zero_left, Complex.ofReal_zero, zero_add]
          rw [real_inner_comm, ← inner_embedTrig n (belovsV n x S) (belovsU n y S),
            EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct, Fintype.sum_sum_type]
          simp
        · have hux : belovsU n x S = 0 := by simp [belovsU, hox]
          have huy : belovsU n y S = 0 := by simp [belovsU, hoy]
          simp [hux, huy]
      rw [Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        ← Complex.ofReal_add]
      rw [belovsUV_inner_sum hn hxy, belovsUV_inner_sum hn (Ne.symm hxy)]
      have hpos :
          (0 : ℝ) < (((onesOf x \ onesOf y).card + (onesOf y \ onesOf x).card : ℕ) : ℝ) := by
        have hex : ∃ i : Fin n, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨i, hi⟩ := hex
        cases hxi : x i <;> cases hyi : y i
        · exact False.elim (hi (by rw [hxi, hyi]))
        · have : 0 < (onesOf y \ onesOf x).card := Finset.card_pos.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩,
              by simp [onesOf, hxi]⟩⟩
          exact_mod_cast Nat.add_pos_right _ this
        · have : 0 < (onesOf x \ onesOf y).card := Finset.card_pos.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩,
              by simp [onesOf, hyi]⟩⟩
          exact_mod_cast Nat.add_pos_left this _
        · exact False.elim (hi (by rw [hxi, hyi]))
      have hsum1 : ((onesOf y \ onesOf x).card : ℝ) /
            (((onesOf x \ onesOf y).card + (onesOf y \ onesOf x).card : ℕ) : ℝ) +
          ((onesOf x \ onesOf y).card : ℝ) /
            (((onesOf y \ onesOf x).card + (onesOf x \ onesOf y).card : ℕ) : ℝ) = 1 := by
        rw [Nat.add_comm (onesOf y \ onesOf x).card (onesOf x \ onesOf y).card, ← add_div]
        push_cast
        rw [add_comm]
        exact div_self (by exact_mod_cast hpos.ne')
      rw [hsum1, Complex.ofReal_one]
  hnormU x := by
    have hterm : ∀ S : Fin n → Bool,
        ‖(WithLp.toLp 2 fun
            | Sum.inl k => if orQuery x S = false then (embedTrig n (belovsU n x S)).ofLp k else 0
            | Sum.inr k => if orQuery x S = true then (embedTrig n (belovsV n x S)).ofLp k else 0 :
            EuclideanSpace ℂ _)‖ ^ 2 ≤
          ⟪(belovsU n x S).1, (belovsU n x S).1⟫_ℝ + ⟪(belovsV n x S).1, (belovsV n x S).1⟫_ℝ := by
      intro S
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      cases hox : orQuery x S
      · simp only [↓reduceIte, Bool.false_eq_true, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
          ← EuclideanSpace.norm_sq_eq, norm_sq_embedTrig]
        exact le_add_of_nonneg_right real_inner_self_nonneg
      · simp only [Bool.true_eq_false, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
          ← EuclideanSpace.norm_sq_eq, norm_sq_embedTrig]
        exact le_add_of_nonneg_left real_inner_self_nonneg
    calc ∑ S : Fin n → Bool, _
        ≤ ∑ S : Fin n → Bool,
            (⟪(belovsU n x S).1, (belovsU n x S).1⟫_ℝ +
              ⟪(belovsV n x S).1, (belovsV n x S).1⟫_ℝ) := Finset.sum_le_sum fun S _ => hterm S
      _ = (∑ S, ⟪(belovsU n x S).1, (belovsU n x S).1⟫_ℝ) +
            (∑ S, ⟪(belovsV n x S).1, (belovsV n x S).1⟫_ℝ) := Finset.sum_add_distrib
      _ ≤ (Real.pi / 2) * Real.sqrt (n : ℝ) + (Real.pi / 2) * Real.sqrt (n : ℝ) :=
            add_le_add (le_of_eq (belovsU_norm_sq_sum x)) (belovsV_norm_sq_sum_le hn x)
      _ = Real.pi * Real.sqrt (n : ℝ) := by ring
  hnormV y := by
    have hterm : ∀ S : Fin n → Bool,
        ‖(WithLp.toLp 2 fun
            | Sum.inl k => if orQuery y S = true then (embedTrig n (belovsV n y S)).ofLp k else 0
            | Sum.inr k => if orQuery y S = false then (embedTrig n (belovsU n y S)).ofLp k else 0 :
            EuclideanSpace ℂ _)‖ ^ 2 ≤
          ⟪(belovsV n y S).1, (belovsV n y S).1⟫_ℝ + ⟪(belovsU n y S).1, (belovsU n y S).1⟫_ℝ := by
      intro S
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      cases hoy : orQuery y S
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
          ← EuclideanSpace.norm_sq_eq, norm_sq_embedTrig]
        exact le_add_of_nonneg_left real_inner_self_nonneg
      · simp only [↓reduceIte, Bool.true_eq_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
          ← EuclideanSpace.norm_sq_eq, norm_sq_embedTrig]
        exact le_add_of_nonneg_right real_inner_self_nonneg
    calc ∑ S : Fin n → Bool, _
        ≤ ∑ S : Fin n → Bool,
            (⟪(belovsV n y S).1, (belovsV n y S).1⟫_ℝ +
              ⟪(belovsU n y S).1, (belovsU n y S).1⟫_ℝ) := Finset.sum_le_sum fun S _ => hterm S
      _ = (∑ S, ⟪(belovsV n y S).1, (belovsV n y S).1⟫_ℝ) +
            (∑ S, ⟪(belovsU n y S).1, (belovsU n y S).1⟫_ℝ) := Finset.sum_add_distrib
      _ ≤ (Real.pi / 2) * Real.sqrt (n : ℝ) + (Real.pi / 2) * Real.sqrt (n : ℝ) :=
            add_le_add (belovsV_norm_sq_sum_le hn y) (le_of_eq (belovsU_norm_sq_sum y))
      _ = Real.pi * Real.sqrt (n : ℝ) := by ring

/-- Exact quantum OR-query count of Belovs's learning algorithm (`thm:belovs`). -/
noncomputable def belovsQueries (n : ℕ) : ℕ :=
  if n = 0 then 0 else dualAdversaryQueries (Real.pi * Real.sqrt (n : ℝ))

theorem belovsQueries_le (n : ℕ) :
    (belovsQueries n : ℝ) ≤ 40 + 400 * Real.pi * Real.sqrt (n : ℝ) := by
  unfold belovsQueries
  split_ifs with h0
  · subst h0; simp
  · have hpos : 0 < Real.pi * Real.sqrt (n : ℝ) :=
      mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0))
    have hle := dualAdversaryQueries_le hpos
    linarith

/-- **Theorem 13 (`thm:belovs`, `main.tex:611-614`, [Belovs15])**:
For every $n \in \mathbb{N}$, there exists a quantum phase-query algorithm on
`Cslib.Quantum.runValue Cslib.Quantum.phaseStep` making `belovsQueries n`
$\le 40 + 400 \pi \sqrt{n} = O(\sqrt{n})$ OR queries to $x \in \{0, 1\}^n$ that outputs $x$
with probability at least $2 / 3$. -/
theorem thm_belovs (n : ℕ) :
    (belovsQueries n : ℝ) ≤ 40 + 400 * Real.pi * Real.sqrt (n : ℝ) ∧
    ∃ (W : Type) (_ : Fintype W)
      (U : ℕ → ValueState (Fin n → Bool) Bool W →ₗᵢ[ℂ] ValueState (Fin n → Bool) Bool W)
      (ψ₀ : ValueState (Fin n → Bool) Bool W) (_ : ‖ψ₀‖ = 1)
      (dec : ((Fin n → Bool) × Bool × W) → (Fin n → Bool)),
      ∀ x : Fin n → Bool,
        (2 / 3 : ℝ) ≤
          measureProb (runValue Cslib.Quantum.phaseStep U ψ₀ (orQuery x) (belovsQueries n))
            (Finset.univ.filter fun p => dec p = x) := by
  refine ⟨belovsQueries_le n, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    let ψ₀ : ValueState (Fin 0 → Bool) Bool Unit :=
      WithLp.toLp 2 fun p => if p.2.1 = false then (1 : ℂ) else 0
    have hnorm : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext f
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim f Fin.elim0
        rw [huniq, Finset.sum_singleton, Fintype.sum_prod_type]
        simp [ψ₀]
      nlinarith [norm_nonneg ψ₀]
    refine ⟨Unit, inferInstance, fun _ => LinearIsometry.id, ψ₀, hnorm, fun _ => Fin.elim0,
      fun x => ?_⟩
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    have hq : belovsQueries 0 = 0 := by simp [belovsQueries]
    rw [hq, runValue]
    have hfilt : (Finset.univ.filter fun _ : (Fin 0 → Bool) × Bool × Unit =>
        (Fin.elim0 : Fin 0 → Bool) = Fin.elim0) = Finset.univ := by simp
    rw [hfilt, measureProb_univ, LinearIsometry.id_apply, hnorm, one_pow]
    norm_num
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let sol := belovsDualSol n hn
    obtain ⟨U, ψ₀, hψ₀, hsucc⟩ := dualAdversary_to_quantumAlg sol
    let dec : ((Fin n → Bool) × Bool ×
        dualAdversaryWorkspace (Fin n → Bool)
          (Fin (Module.finrank ℝ (trigSubspace n)) ⊕ Fin (Module.finrank ℝ (trigSubspace n)))
          sol.W) → (Fin n → Bool) :=
      fun p => match p.2.2.2 with | Sum.inl (Sum.inr y) => y | _ => fun _ => false
    refine ⟨_, inferInstance, U, ψ₀, hψ₀, dec, fun x => ?_⟩
    have hq : belovsQueries n = dualAdversaryQueries sol.W := by
      simp [belovsQueries, hn0, sol, belovsDualSol]
    rw [hq]
    refine le_trans (hsucc x) (measureProb_mono _ fun p hp => ?_)
    simp only [mem_filter, mem_univ, true_and, dec] at hp ⊢
    cases h2 : p.2.2.2 with
    | inl s =>
      cases s with
      | inl u => simp [h2] at hp
      | inr y => simpa [h2] using hp
    | inr bm => simp [h2] at hp


end Papers.arxiv_2109_02115
