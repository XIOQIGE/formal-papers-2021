module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Border Complexity, Oracle Circuits, and Newton Polytope Degeneration

This module formalizes Section 2.1 (Border Complexity) and Section 2.7 (Monomial Orders and
Newton Polytope Degeneration) of Andrews and Forbes (arXiv:2112.00792).

## Main definitions

* `Papers.arxiv_2112_00792.PolyApproximates`: polynomial-ring border approximation
  `Q = T^q · P + O(T^{q+1})` in `MvPolynomial σ R[T;T⁻¹]`.
* `Papers.arxiv_2112_00792.PowerSeriesApproximates`: `h(x, δ) = g(x) + O(δ)` in
  `MvPolynomial σ (PowerSeries R)`.
* `Papers.arxiv_2112_00792.substDeltaPow`: the specialization homomorphism
  `R⟦δ⟧((ε)) →+* R((ε))` sending `δ ↦ ε^N` for `N ≥ 1`.
* `Papers.arxiv_2112_00792.evalDeltaZero`: the reduction homomorphism `R⟦δ⟧((ε)) →+* R((ε))`
  setting `δ ↦ 0`.
* `Papers.arxiv_2112_00792.OracleSigmaPiOp`, `Papers.arxiv_2112_00792.SPOracleCircuit`,
  `Papers.arxiv_2112_00792.DepthThreeOracleCircuit`: unbounded-fan-in arithmetic oracle circuits
  and depth-three single-oracle circuits.
* `Papers.arxiv_2112_00792.SpecifiedByWeights`: a monomial order specified by a list of
  weight vectors.

## Main results

* `Papers.arxiv_2112_00792.semicontinuity` (`lem:semicontinuity`): composing two-parameter
  border approximations via `δ ↦ ε^N`.
* `Papers.arxiv_2112_00792.exact_to_approx_oracle` (`lem:exact to approx oracle`): replacing
  exact `g`-oracle gates with approximate `h(x, δ) = g(x) + O(δ)` oracle gates.
* `Papers.arxiv_2112_00792.leadingMonomial_mul` (`lem:LM commutes`): leading monomials commute
  with multiplication.
* `Papers.arxiv_2112_00792.robbiano_weight_order` (`thm:weight order`): Robbiano's
  representation of monomial orders by real weight vectors.
* `Papers.arxiv_2112_00792.lex_specifiedByNatWeights` (Section 2.7 Fact): lexicographic
  monomial orders are specified by integral weight vectors.
* `Papers.arxiv_2112_00792.single_newton_degeneration` (`lem:single newton degeneration`),
  `Papers.arxiv_2112_00792.multiple_newton_degeneration` (`lem:multiple newton degeneration`),
  `Papers.arxiv_2112_00792.approximate_leadingCoeff` (`lem:approximate lc`).
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries LaurentPolynomial MonomialOrder

/-! ### Border approximation and Laurent-series specialization -/

section BorderApprox

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Polynomial-ring border approximation: `Q = T^q · P + O(T^{q+1})` in `MvPolynomial σ R[T;T⁻¹]`.
Every coefficient `Q.coeff d` vanishes below `T^q` and has `T^q`-coefficient equal to
`P.coeff d`. -/
@[expose] def PolyApproximates (q : ℤ) (Q : MvPolynomial σ R[T;T⁻¹])
    (P : MvPolynomial σ R) : Prop :=
  ∀ (d : σ →₀ ℕ) (i : ℤ), i ≤ q → (Q.coeff d).coeff i = if i = q then P.coeff d else 0

/-- Shifting a Laurent polynomial by `T^{-q}` and embedding into `R⸨X⸩` turns
`PolyApproximates q Q P` into `Cslib.Circuits.Arithmetic.Approximates`. -/
theorem approximates_of_polyApproximates {q : ℤ} {Q : MvPolynomial σ R[T;T⁻¹]}
    {P : MvPolynomial σ R} (h : PolyApproximates q Q P) :
    Approximates (C (HahnSeries.single (-q) (1 : R)) *
      MvPolynomial.map LaurentPolynomial.toLaurentSeries Q) P := by
  intro d i hi
  rw [coeff_C_mul, HahnSeries.coeff_single_mul, one_mul, coeff_map,
    LaurentPolynomial.coeff_toLaurentSeries]
  have h1 : i + q ≤ q := by omega
  have h2 := h d (i + q) h1
  have hiff : i + q = q ↔ i = 0 := by omega
  simpa [hiff] using h2

/-- A polynomial `h ∈ MvPolynomial σ (PowerSeries R)` approximates `g ∈ MvPolynomial σ R` if its
constant term in `δ` is `g`. -/
@[expose] def PowerSeriesApproximates (h : MvPolynomial σ (PowerSeries R))
    (g : MvPolynomial σ R) : Prop :=
  MvPolynomial.map PowerSeries.constantCoeff h = g

/-- Coefficientwise ring homomorphism `A⸨X⸩ →+* B⸨X⸩` induced by `f : A →+* B`. -/
private noncomputable def hahnMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    A⸨X⸩ →+* B⸨X⸩ where
  toFun s :=
    { coeff := fun k => f (s.coeff k)
      isPWO_support' := s.isPWO_support.mono fun k hk => by
        rw [HahnSeries.mem_support]
        intro h0
        exact hk (by simp [h0]) }
  map_zero' := by ext k; simp
  map_one' := by
    ext k
    change f ((1 : A⸨X⸩).coeff k) = (1 : B⸨X⸩).coeff k
    simp only [HahnSeries.coeff_one]
    split_ifs <;> simp
  map_add' a b := by ext k; simp
  map_mul' a b := by
    have h := HahnSeries.map_mul (f := f.toNonUnitalRingHom) (x := a) (y := b)
    ext t
    exact congrArg (fun s : B⸨X⸩ => s.coeff t) h

end BorderApprox

/-- Lifting `R⸨X⸩ →+* (PowerSeries R)⸨X⸩` by viewing each coefficient as a constant power
series. -/
noncomputable def liftLaurentToPowerSeries (R : Type*) [CommRing R] :
    R⸨X⸩ →+* (PowerSeries R)⸨X⸩ :=
  hahnMap (PowerSeries.C : R →+* PowerSeries R)

/-- Evaluating `δ ↦ 0` coefficientwise on `(PowerSeries R)⸨X⸩ →+* R⸨X⸩`. -/
noncomputable def evalDeltaZero (R : Type*) [CommRing R] :
    (PowerSeries R)⸨X⸩ →+* R⸨X⸩ :=
  hahnMap (PowerSeries.constantCoeff : PowerSeries R →+* R)

section BorderApprox2

variable {R : Type*} [CommRing R] {σ : Type*}

@[simp]
theorem coeff_liftLaurentToPowerSeries (s : R⸨X⸩) (k : ℤ) :
    (liftLaurentToPowerSeries R s).coeff k = PowerSeries.C (s.coeff k) := by
  rfl

@[simp]
theorem coeff_evalDeltaZero (s : (PowerSeries R)⸨X⸩) (k : ℤ) :
    (evalDeltaZero R s).coeff k = PowerSeries.constantCoeff (s.coeff k) := by
  rfl

@[simp]
theorem evalDeltaZero_liftLaurentToPowerSeries (s : R⸨X⸩) :
    evalDeltaZero R (liftLaurentToPowerSeries R s) = s := by
  ext k
  simp

/-- Lower order bound for any `s : A⸨X⸩`. -/
private noncomputable def hahnOrder {A : Type*} [CommRing A] (s : A⸨X⸩) : ℤ := by
  classical
  exact if s = 0 then 0 else s.order

private theorem coeff_eq_zero_of_lt_hahnOrder {A : Type*} [CommRing A] (s : A⸨X⸩) {k : ℤ}
    (hk : k < hahnOrder s) : s.coeff k = 0 := by
  classical
  unfold hahnOrder at hk
  split_ifs at hk with h0
  · subst h0; simp
  · exact HahnSeries.coeff_eq_zero_of_lt_order hk

private theorem isPWO_Ici_int (k : ℤ) : (Set.Ici k).IsPWO := by
  rw [Set.isPWO_iff_isWF]
  have hwf : WellFounded (fun a b : Set.Ici k => (a.1 - k).toNat < (b.1 - k).toNat) :=
    InvImage.wf (fun a : Set.Ici k => (a.1 - k).toNat) wellFounded_lt
  refine Subrelation.wf (r := fun a b : Set.Ici k => (a.1 - k).toNat < (b.1 - k).toNat) ?_ hwf
  intro a b hab
  have ha : k ≤ a.1 := a.2
  have hb : k ≤ b.1 := b.2
  change a.1 < b.1 at hab
  omega

private theorem hahn_coeff_mul_eq_sum_Icc {A : Type*} [CommRing A] (a b : A⸨X⸩) (t : ℤ)
    {ka kb : ℤ} (hka : ∀ k < ka, a.coeff k = 0) (hkb : ∀ k < kb, b.coeff k = 0) :
    (a * b).coeff t = ∑ u ∈ Finset.Icc ka (t - kb), a.coeff u * b.coeff (t - u) := by
  classical
  rw [HahnSeries.coeff_mul]
  let S := Finset.antidiagonal a.isPWO_support b.isPWO_support t
  have hsub : S.image Prod.fst ⊆ Finset.Icc ka (t - kb) := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨⟨u', v'⟩, hmem, rfl⟩
    rw [Finset.mem_antidiagonal] at hmem
    have h1 : ka ≤ u' := not_lt.1 fun h => hmem.1 (hka _ h)
    have h2 : kb ≤ v' := not_lt.1 fun h => hmem.2.1 (hkb _ h)
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  have hinj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hx hy
    exact Prod.ext hxy (by omega)
  have h1 : ∑ x ∈ S, a.coeff x.1 * b.coeff x.2 =
      ∑ u ∈ S.image Prod.fst, a.coeff u * b.coeff (t - u) := by
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    congr 2; omega
  rw [h1]
  refine Finset.sum_subset hsub fun u _ hu => ?_
  by_contra hne
  have ha : a.coeff u ≠ 0 := left_ne_zero_of_mul hne
  have hb : b.coeff (t - u) ≠ 0 := right_ne_zero_of_mul hne
  exact hu (Finset.mem_image.2 ⟨(u, t - u),
    Finset.mem_antidiagonal.2 ⟨ha, hb, by omega⟩, rfl⟩)

/-- The `t`-th coefficient of `s(ε, ε^N)` for `s ∈ R⟦δ⟧((ε))` and `N ≥ 1`. -/
private noncomputable def substDeltaPowCoeff (N : ℕ) (s : (PowerSeries R)⸨X⸩) (t : ℤ) : R :=
  ∑ m ∈ Finset.range ((t - hahnOrder s).toNat + 1),
    PowerSeries.coeff m (s.coeff (t - (N : ℤ) * m))

private theorem substDeltaPowCoeff_eq_sum_range {N : ℕ} (hN : 1 ≤ N)
    (s : (PowerSeries R)⸨X⸩) (t : ℤ) {B : ℕ}
    (hB : ∀ m : ℕ, B ≤ m → t - (N : ℤ) * m < hahnOrder s) :
    substDeltaPowCoeff N s t =
      ∑ m ∈ Finset.range B, PowerSeries.coeff m (s.coeff (t - (N : ℤ) * m)) := by
  unfold substDeltaPowCoeff
  set B₀ := (t - hahnOrder s).toNat + 1
  have hB₀ : ∀ m : ℕ, B₀ ≤ m → t - (N : ℤ) * m < hahnOrder s := by
    intro m hm
    have h1 : (t - hahnOrder s) < (m : ℤ) := by omega
    have h2 : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
    omega
  have step (M : ℕ) (hM : ∀ m, M ≤ m → t - (N : ℤ) * m < hahnOrder s) {K : ℕ} (hMK : M ≤ K) :
      (∑ m ∈ Finset.range M, PowerSeries.coeff m (s.coeff (t - (N : ℤ) * m))) =
        ∑ m ∈ Finset.range K, PowerSeries.coeff m (s.coeff (t - (N : ℤ) * m)) := by
    refine Finset.sum_subset (Finset.range_mono hMK) fun m _ hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [coeff_eq_zero_of_lt_hahnOrder s (hM m hm), map_zero]
  exact (step B₀ hB₀ (le_max_left B₀ B)).trans (step B hB (le_max_right B₀ B)).symm

private theorem substDeltaPowCoeff_eq_zero_of_lt {N : ℕ} (hN : 1 ≤ N)
    (s : (PowerSeries R)⸨X⸩) {t : ℤ} (ht : t < hahnOrder s) :
    substDeltaPowCoeff N s t = 0 := by
  rw [substDeltaPowCoeff_eq_sum_range hN s t (B := 0)]
  · simp
  · intro m _
    have hNm : (0 : ℤ) ≤ (N : ℤ) * m := by positivity
    omega

end BorderApprox2

/-- Specialization homomorphism `δ ↦ ε^N` from `R⟦δ⟧((ε))` to `R((ε))`, for any `N ≥ 1`. -/
noncomputable def substDeltaPow (R : Type*) [CommRing R] (N : ℕ) (hN : 1 ≤ N) :
    (PowerSeries R)⸨X⸩ →+* R⸨X⸩ where
  toFun s :=
    { coeff := substDeltaPowCoeff N s
      isPWO_support' := by
        refine (isPWO_Ici_int (hahnOrder s)).mono fun t ht => ?_
        rw [Function.mem_support] at ht
        by_contra hlt
        exact ht (substDeltaPowCoeff_eq_zero_of_lt hN s (not_le.1 hlt)) }
  map_zero' := by
    ext t
    simp [substDeltaPowCoeff]
  map_one' := by
    classical
    ext t
    change substDeltaPowCoeff N 1 t = (1 : R⸨X⸩).coeff t
    have hord : hahnOrder (1 : (PowerSeries R)⸨X⸩) = 0 := by
      unfold hahnOrder
      split_ifs with h0
      · rfl
      · exact HahnSeries.order_one
    rw [substDeltaPowCoeff_eq_sum_range hN 1 t (B := (max t 0).toNat + 2) (fun m hm => ?_)]
    · by_cases ht : t = 0
      · subst ht
        rw [Finset.sum_eq_single 0]
        · simp [HahnSeries.coeff_one]
        · intro m _ hm0
          have hN0 : N ≠ 0 := by omega
          simp [HahnSeries.coeff_one, hm0, hN0]
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [HahnSeries.coeff_one, ht]
        · intro m _
          by_cases htm : t - (N : ℤ) * m = 0
          · have hm0 : m ≠ 0 := by intro h0; subst h0; exact ht (by simpa using htm)
            simp [htm, HahnSeries.coeff_one, PowerSeries.coeff_one, hm0]
          · simp [HahnSeries.coeff_one, htm]
    · have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
      omega
  map_add' a b := by
    ext t
    change substDeltaPowCoeff N (a + b) t =
      substDeltaPowCoeff N a t + substDeltaPowCoeff N b t
    set k0 := min (hahnOrder a) (min (hahnOrder b) (hahnOrder (a + b)))
    set B := (t - k0).toNat + 1
    have hlt : ∀ s : (PowerSeries R)⸨X⸩, k0 ≤ hahnOrder s → ∀ m, B ≤ m →
        t - (N : ℤ) * m < hahnOrder s := by
      intro s hs m hm
      have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
      omega
    rw [substDeltaPowCoeff_eq_sum_range hN (a + b) t (hlt _ (by omega)),
      substDeltaPowCoeff_eq_sum_range hN a t (hlt _ (by omega)),
      substDeltaPowCoeff_eq_sum_range hN b t (hlt _ (by omega)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [HahnSeries.coeff_add, map_add]
  map_mul' a b := by
    ext t
    set ka := hahnOrder a
    set kb := hahnOrder b
    set kab := min (ka + kb) (hahnOrder (a * b))
    set B := (t - kab).toNat + 1
    have hka : ∀ k < ka, a.coeff k = 0 := fun _ hk => coeff_eq_zero_of_lt_hahnOrder a hk
    have hkb : ∀ k < kb, b.coeff k = 0 := fun _ hk => coeff_eq_zero_of_lt_hahnOrder b hk
    have hfa : ∀ k < ka, substDeltaPowCoeff N a k = 0 :=
      fun _ hk => substDeltaPowCoeff_eq_zero_of_lt hN a hk
    have hfb : ∀ k < kb, substDeltaPowCoeff N b k = 0 :=
      fun _ hk => substDeltaPowCoeff_eq_zero_of_lt hN b hk
    -- Reduce both sides to the same triple sum over `u ∈ Icc ka (t - kb)` and `p₁, p₂ ∈ range B`.
    change substDeltaPowCoeff N (a * b) t = _
    rw [hahn_coeff_mul_eq_sum_Icc (ka := ka) (kb := kb) _ _ t hfa hfb]
    have hBab : ∀ m, B ≤ m → t - (N : ℤ) * m < hahnOrder (a * b) := by
      intro m hm
      have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
      omega
    rw [substDeltaPowCoeff_eq_sum_range hN (a * b) t hBab]
    -- Expand LHS
    have hL :
        (∑ m ∈ Finset.range B, PowerSeries.coeff m ((a * b).coeff (t - (N : ℤ) * m))) =
        ∑ u ∈ Finset.Icc ka (t - kb), ∑ p₁ ∈ Finset.range B, ∑ p₂ ∈ Finset.range B,
          PowerSeries.coeff p₁ (a.coeff u) *
            PowerSeries.coeff p₂ (b.coeff (t - (N : ℤ) * (p₁ + p₂) - u)) := by
      have hL1 : ∀ m ∈ Finset.range B,
          PowerSeries.coeff m ((a * b).coeff (t - (N : ℤ) * m)) =
            ∑ u ∈ Finset.Icc ka (t - kb), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              PowerSeries.coeff p.1 (a.coeff u) *
                PowerSeries.coeff p.2 (b.coeff (t - (N : ℤ) * m - u)) := by
        intro m _
        rw [hahn_coeff_mul_eq_sum_Icc a b (t - (N : ℤ) * m) hka hkb, map_sum]
        have hsub : Finset.Icc ka (t - (N : ℤ) * m - kb) ⊆ Finset.Icc ka (t - kb) := by
          intro u hu
          rw [Finset.mem_Icc] at hu ⊢
          have hNm : (0 : ℤ) ≤ (N : ℤ) * m := by positivity
          omega
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u _ => PowerSeries.coeff_mul m _ _
        · intro u _ hu
          rw [Finset.mem_Icc] at hu
          by_cases h1 : ka ≤ u
          · have h2 : t - (N : ℤ) * m - u < kb := by omega
            rw [hkb _ h2, mul_zero, map_zero]
          · rw [hka _ (not_le.1 h1), zero_mul, map_zero]
      rw [Finset.sum_congr rfl hL1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      rw [← Finset.sum_product']
      let f : ℕ × ℕ → R := fun p =>
        PowerSeries.coeff p.1 (a.coeff u) *
          PowerSeries.coeff p.2 (b.coeff (t - (N : ℤ) * (p.1 + p.2) - u))
      have hbi : ∑ m ∈ Finset.range B, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff p.1 (a.coeff u) *
              PowerSeries.coeff p.2 (b.coeff (t - (N : ℤ) * m - u)) =
          ∑ p ∈ (Finset.range B ×ˢ Finset.range B).filter (fun p => p.1 + p.2 < B), f p := by
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨hp.2, trivial⟩
        · intro x hx
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          exact Sigma.ext hx.2 (by simp)
        · intro p _; rfl
        · intro x hx
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          simp only [f, ← hx.2, Nat.cast_add]
      rw [hbi]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      simp only [Finset.mem_filter, not_and, not_lt] at hp
      have hge : B ≤ p.1 + p.2 := hp (by assumption)
      have hNm : ((p.1 + p.2 : ℕ) : ℤ) ≤ (N : ℤ) * (p.1 + p.2 : ℕ) := by nlinarith
      have hlt : t - (N : ℤ) * ((p.1 : ℤ) + (p.2 : ℤ)) - u < kb := by
        push_cast at hNm; omega
      simp [f, hkb _ hlt]
    -- Expand RHS
    have hR :
        (∑ s ∈ Finset.Icc ka (t - kb),
          substDeltaPowCoeff N a s * substDeltaPowCoeff N b (t - s)) =
        ∑ u ∈ Finset.Icc ka (t - kb), ∑ p₁ ∈ Finset.range B, ∑ p₂ ∈ Finset.range B,
          PowerSeries.coeff p₁ (a.coeff u) *
            PowerSeries.coeff p₂ (b.coeff (t - (N : ℤ) * (p₁ + p₂) - u)) := by
      have hR1 : ∀ s ∈ Finset.Icc ka (t - kb),
          substDeltaPowCoeff N a s * substDeltaPowCoeff N b (t - s) =
            ∑ p₁ ∈ Finset.range B, ∑ p₂ ∈ Finset.range B,
              PowerSeries.coeff p₁ (a.coeff (s - (N : ℤ) * p₁)) *
                PowerSeries.coeff p₂ (b.coeff (t - s - (N : ℤ) * p₂)) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [substDeltaPowCoeff_eq_sum_range hN a s (B := B) (fun m hm => ?_),
          substDeltaPowCoeff_eq_sum_range hN b (t - s) (B := B) (fun m hm => ?_),
          Finset.sum_mul_sum]
        · have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
          change t - s - (N : ℤ) * m < kb; omega
        · have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
          change s - (N : ℤ) * m < ka; omega
      rw [Finset.sum_congr rfl hR1]
      -- Swap `s` inside `p₁, p₂`, then shift `u = s - N * p₁`.
      rw [Finset.sum_comm]
      trans (∑ p₁ ∈ Finset.range B, ∑ p₂ ∈ Finset.range B, ∑ s ∈ Finset.Icc ka (t - kb),
        PowerSeries.coeff p₁ (a.coeff (s - (N : ℤ) * p₁)) *
          PowerSeries.coeff p₂ (b.coeff (t - s - (N : ℤ) * p₂)))
      · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
      trans (∑ p₁ ∈ Finset.range B, ∑ p₂ ∈ Finset.range B, ∑ u ∈ Finset.Icc ka (t - kb),
        PowerSeries.coeff p₁ (a.coeff u) *
          PowerSeries.coeff p₂ (b.coeff (t - (N : ℤ) * (p₁ + p₂) - u)))
      · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        -- Both sums over `Icc ka (t - kb)` agree via `u = s - N * p₁` on the overlapping range.
        let I1 := (Finset.Icc ka (t - kb)).filter (fun s => ka + (N : ℤ) * p₁ ≤ s)
        let I2 := (Finset.Icc ka (t - kb)).filter (fun u => u ≤ t - kb - (N : ℤ) * p₁)
        have h1 : ∑ s ∈ Finset.Icc ka (t - kb),
              PowerSeries.coeff p₁ (a.coeff (s - (N : ℤ) * p₁)) *
                PowerSeries.coeff p₂ (b.coeff (t - s - (N : ℤ) * p₂)) =
            ∑ s ∈ I1,
              PowerSeries.coeff p₁ (a.coeff (s - (N : ℤ) * p₁)) *
                PowerSeries.coeff p₂ (b.coeff (t - s - (N : ℤ) * p₂)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hns => ?_
          simp only [I1, Finset.mem_filter, not_and, not_le] at hns
          have hlt : s - (N : ℤ) * p₁ < ka := by have := hns hs; omega
          rw [hka _ hlt, map_zero, zero_mul]
        have h2 : ∑ u ∈ Finset.Icc ka (t - kb),
              PowerSeries.coeff p₁ (a.coeff u) *
                PowerSeries.coeff p₂ (b.coeff (t - (N : ℤ) * (p₁ + p₂) - u)) =
            ∑ u ∈ I2,
              PowerSeries.coeff p₁ (a.coeff u) *
                PowerSeries.coeff p₂ (b.coeff (t - (N : ℤ) * (p₁ + p₂) - u)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
          simp only [I2, Finset.mem_filter, not_and, not_le] at hnu
          have hlt : t - (N : ℤ) * (p₁ + p₂) - u < kb := by
            have := hnu hu
            have hNp2 : (0 : ℤ) ≤ (N : ℤ) * p₂ := by positivity
            linarith
          rw [hkb _ hlt, map_zero, mul_zero]
        rw [h1, h2]
        refine Finset.sum_nbij' (fun s => s - (N : ℤ) * p₁) (fun u => u + (N : ℤ) * p₁)
          ?_ ?_ ?_ ?_ ?_
        · intro s hs
          simp only [I1, I2, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
          have hNp1 : (0 : ℤ) ≤ (N : ℤ) * p₁ := by positivity
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro u hu
          simp only [I1, I2, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
          have hNp1 : (0 : ℤ) ≤ (N : ℤ) * p₁ := by positivity
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro s _; ring
        · intro u _; ring
        · intro s _
          congr 3; ring
      · trans (∑ p₁ ∈ Finset.range B, ∑ u ∈ Finset.Icc ka (t - kb), ∑ p₂ ∈ Finset.range B,
          PowerSeries.coeff p₁ (a.coeff u) *
            PowerSeries.coeff p₂ (b.coeff (t - (N : ℤ) * (p₁ + p₂) - u)))
        · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
    exact hL.trans hR.symm

section BorderApprox3

variable {R : Type*} [CommRing R] {σ : Type*}

@[simp]
theorem substDeltaPow_liftLaurentToPowerSeries {N : ℕ} (hN : 1 ≤ N) (s : R⸨X⸩) :
    substDeltaPow R N hN (liftLaurentToPowerSeries R s) = s := by
  ext t
  change substDeltaPowCoeff N (liftLaurentToPowerSeries R s) t = s.coeff t
  set B := (t - hahnOrder (liftLaurentToPowerSeries R s)).toNat + 2
  rw [substDeltaPowCoeff_eq_sum_range hN (liftLaurentToPowerSeries R s) t (B := B)]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      simp [PowerSeries.coeff_C, hm0]
    · simp [B]
  · intro m hm
    have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
    omega

theorem coeff_substDeltaPow_C {N : ℕ} (hN : 1 ≤ N) (p : PowerSeries R) (t : ℤ) :
    (substDeltaPow R N hN (HahnSeries.C p)).coeff t =
      if 0 ≤ t ∧ (N : ℤ) ∣ t then PowerSeries.coeff (t.toNat / N) p else 0 := by
  classical
  change substDeltaPowCoeff N (HahnSeries.C p) t = _
  set B := (max t 0).toNat + 2
  have hord : 0 ≤ hahnOrder (HahnSeries.C p) := by
    unfold hahnOrder
    split_ifs with h0
    · exact le_rfl
    · rw [HahnSeries.C_apply, HahnSeries.order_single]
      exact fun hp => h0 (by simp [HahnSeries.C_apply, hp])
  rw [substDeltaPowCoeff_eq_sum_range hN (HahnSeries.C p) t (B := B) (fun m hm => ?_)]
  · split_ifs with hdiv
    · rcases hdiv with ⟨ht0, ⟨q, hq⟩⟩
      have hq0 : 0 ≤ q := by nlinarith
      set m0 := q.toNat
      have hm0_eq : (m0 : ℤ) = q := Int.toNat_of_nonneg hq0
      have ht_eq : t = (N : ℤ) * m0 := by rw [hq, hm0_eq]
      have hm0_div : t.toNat / N = m0 := by
        have ht_nat : t.toNat = N * m0 := by
          zify [ht0]
          rw [Int.toNat_of_nonneg ht0]
          exact ht_eq
        rw [ht_nat, Nat.mul_div_cancel_left _ (by omega)]
      have hm0_mem : m0 ∈ Finset.range B := by
        rw [Finset.mem_range]
        have h1 : (m0 : ℤ) ≤ t := by nlinarith
        omega
      rw [hm0_div, Finset.sum_eq_single m0]
      · simp [HahnSeries.C_apply, ht_eq]
      · intro m _ hne
        have hne' : t - (N : ℤ) * m ≠ 0 := by
          intro heq
          apply hne
          have : (N : ℤ) * m = (N : ℤ) * m0 := by linarith
          have : (m : ℤ) = (m0 : ℤ) := mul_left_cancel₀ (by positivity) this
          omega
        simp [HahnSeries.C_apply, hne']
      · exact fun h => absurd hm0_mem h
    · refine Finset.sum_eq_zero fun m _ => ?_
      have hne : t - (N : ℤ) * m ≠ 0 := by
        intro heq
        apply hdiv
        have ht0 : 0 ≤ t := by nlinarith
        exact ⟨ht0, ⟨m, by linarith⟩⟩
      simp [HahnSeries.C_apply, hne]
  · have hNm : (m : ℤ) ≤ (N : ℤ) * m := by nlinarith
    omega

/-- **Lemma 2.1 (`lem:semicontinuity`, Bürgisser 2004 Lemma 2.3(1))**:
If `Φ(x, ε) = f(x) + O(ε)` in `R⸨ε⸩[x]` and `Ψ(x, ε, δ) ∈ R⟦δ⟧((ε))[x]` reduces at `δ = 0` to
`Φ(x, ε)`, then for all sufficiently large `N ≥ 1`, specializing `δ ↦ ε^N` yields
`Ψ(x, ε, ε^N) = f(x) + O(ε)` in `R⸨ε⸩[x]`. -/
theorem semicontinuity {f : MvPolynomial σ R} {Φ : MvPolynomial σ R⸨X⸩}
    {Ψ : MvPolynomial σ (PowerSeries R)⸨X⸩}
    (hΦ : Approximates Φ f)
    (hΨ : MvPolynomial.map (evalDeltaZero R) Ψ = Φ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) (hN : 1 ≤ N), N₀ ≤ N →
      Approximates (MvPolynomial.map (substDeltaPow R N hN) Ψ) f := by
  classical
  let K : ℤ := Ψ.support.fold min 0 (fun d => hahnOrder (Ψ.coeff d))
  have hK : ∀ d : σ →₀ ℕ, K ≤ hahnOrder (Ψ.coeff d) := by
    intro d
    by_cases hd : d ∈ Ψ.support
    · exact (Finset.fold_min_le _).2 (Or.inr ⟨d, hd, le_rfl⟩)
    · have h0 : Ψ.coeff d = 0 := notMem_support_iff.1 hd
      have hK0 : K ≤ 0 := (Finset.fold_min_le _).2 (Or.inl le_rfl)
      simpa [h0, hahnOrder] using hK0
  refine ⟨max 1 (1 - K).toNat, le_max_left _ _, fun N hN hNge d t ht => ?_⟩
  rw [coeff_map]
  change substDeltaPowCoeff N (Ψ.coeff d) t = if t = 0 then f.coeff d else 0
  have hKN : 1 - K ≤ (N : ℤ) := by omega
  have hB1 : ∀ m : ℕ, 1 ≤ m → t - (N : ℤ) * m < hahnOrder (Ψ.coeff d) := by
    intro m hm
    have hKd : K ≤ hahnOrder (Ψ.coeff d) := hK d
    have hNm : (N : ℤ) ≤ (N : ℤ) * m := by nlinarith
    omega
  rw [substDeltaPowCoeff_eq_sum_range hN (Ψ.coeff d) t hB1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff]
  have hev : (Φ.coeff d).coeff t = PowerSeries.constantCoeff ((Ψ.coeff d).coeff t) := by
    rw [← hΨ, coeff_map, coeff_evalDeltaZero]
  rw [← hev]
  exact hΦ d t ht

/-! ### Unbounded-fan-in oracle circuits and Lemma 2.2 -/

/-- Operations for unbounded-fan-in arithmetic circuits equipped with an oracle gate of arity
`M`. -/
inductive OracleSigmaPiOp (K : Type*) (M : ℕ) : Type _
  /-- Linear combination `∑ j, c j * x j` of `m` arguments. -/
  | add (m : ℕ) (c : Fin m → K)
  /-- Product of `m` arguments. -/
  | mul (m : ℕ)
  /-- Constant `a`. -/
  | const (a : K)
  /-- Oracle gate taking `M` inputs. -/
  | oracle

/-- Arity of an oracle sigma-pi operation. -/
@[expose] def OracleSigmaPiOp.arity {K : Type*} {M : ℕ} : OracleSigmaPiOp K M → ℕ
  | .add m _ => m
  | .mul m => m
  | .const _ => 0
  | .oracle => M

/-- Signature for unbounded-fan-in arithmetic circuits with `M`-ary oracle gates. -/
@[expose] def oracleSigmaPiSignature (K : Type*) (M : ℕ) : Signature where
  Op := OracleSigmaPiOp K M
  Arity := OracleSigmaPiOp.arity

/-- Unbounded-fan-in arithmetic circuit over `K` on `N` inputs with `M`-ary oracle gates. -/
abbrev SPOracleCircuit (K : Type*) (N M : ℕ) : Type _ :=
  Circuit (oracleSigmaPiSignature K M) N 1

/-- Map the constants of an oracle sigma-pi operation along `φ`. -/
@[expose] def OracleSigmaPiOp.map {K L : Type*} {M : ℕ} (φ : K → L) :
    (oracleSigmaPiSignature K M).Hom (oracleSigmaPiSignature L M) where
  toFun
    | .add m c => .add m (φ ∘ c)
    | .mul m => .mul m
    | .const a => .const (φ a)
    | .oracle => .oracle
  arity_eq op := by cases op <;> rfl

/-- Interpretation of `oracleSigmaPiSignature K M` in `MvPolynomial (Fin N) K` where the oracle
gate evaluates a polynomial `g : MvPolynomial (Fin M) K`. -/
@[expose] noncomputable def oracleSigmaPiInterpretation {K : Type*} [CommSemiring K] {N M : ℕ}
    (g : MvPolynomial (Fin M) K) :
    Interpretation (oracleSigmaPiSignature K M) (MvPolynomial (Fin N) K) :=
  fun op args =>
    match op with
    | .add _ c => ∑ j, C (c j) * args j
    | .mul _ => ∏ j, args j
    | .const a => C a
    | .oracle => aeval args g

theorem oracleSigmaPiInterpretation_add {K : Type*} [CommSemiring K] {N M m : ℕ}
    (g : MvPolynomial (Fin M) K) (c : Fin m → K) (args : Fin m → MvPolynomial (Fin N) K) :
    oracleSigmaPiInterpretation g (.add m c) args = ∑ j, C (c j) * args j := rfl

theorem oracleSigmaPiInterpretation_mul {K : Type*} [CommSemiring K] {N M m : ℕ}
    (g : MvPolynomial (Fin M) K) (args : Fin m → MvPolynomial (Fin N) K) :
    oracleSigmaPiInterpretation g (.mul m) args = ∏ j, args j := rfl

theorem oracleSigmaPiInterpretation_const {K : Type*} [CommSemiring K] {N M : ℕ}
    (g : MvPolynomial (Fin M) K) (a : K) (args : Fin 0 → MvPolynomial (Fin N) K) :
    oracleSigmaPiInterpretation g (.const a) args = C a := rfl

theorem oracleSigmaPiInterpretation_oracle {K : Type*} [CommSemiring K] {N M : ℕ}
    (g : MvPolynomial (Fin M) K) (args : Fin M → MvPolynomial (Fin N) K) :
    oracleSigmaPiInterpretation g .oracle args = aeval args g := rfl

/-- Formal polynomial computed by an `SPOracleCircuit` with oracle `g`. -/
@[expose] noncomputable def SPOracleCircuit.polynomial {K : Type*} [CommSemiring K] {N M : ℕ}
    (Φ : SPOracleCircuit K N M) (g : MvPolynomial (Fin M) K) : MvPolynomial (Fin N) K :=
  Φ.eval (oracleSigmaPiInterpretation g) X 0

theorem SPOracleCircuit.polynomial_def {K : Type*} [CommSemiring K] {N M : ℕ}
    (Φ : SPOracleCircuit K N M) (g : MvPolynomial (Fin M) K) :
    Φ.polynomial g = Φ.eval (oracleSigmaPiInterpretation g) X 0 := rfl

/-- Product-depth cost for oracle sigma-pi operations (product gates cost 1; sum, constant, and
oracle gates cost 0). -/
@[expose] def OracleSigmaPiOp.mulCost {K : Type*} {M : ℕ} : OracleSigmaPiOp K M → ℕ
  | .mul _ => 1
  | _ => 0

/-- Product-depth of an oracle circuit. -/
@[expose] def SPOracleCircuit.productDepth {K : Type*} {N M : ℕ}
    (Φ : SPOracleCircuit K N M) : ℕ :=
  Φ.depthWith OracleSigmaPiOp.mulCost

private theorem aeval_map_eq_map_aeval {K L : Type*} [CommSemiring K] [CommSemiring L]
    {σ τ : Type*} (φ : K →+* L) (f : σ → MvPolynomial τ K) (g : MvPolynomial σ K) :
    aeval (fun i => MvPolynomial.map φ (f i)) (MvPolynomial.map φ g) =
      MvPolynomial.map φ (aeval f g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_mul, hp, map_X, aeval_X, aeval_X]

/-- Mapping constants of an oracle circuit along a ring homomorphism `φ : K →+* L` commutes with
formal polynomial evaluation. -/
theorem SPOracleCircuit.map_polynomial {K L : Type*} [CommSemiring K] [CommSemiring L]
    {N M : ℕ} (φ : K →+* L) (Φ : SPOracleCircuit K N M) (g : MvPolynomial (Fin M) K) :
    MvPolynomial.map φ (SPOracleCircuit.polynomial Φ g) =
      SPOracleCircuit.polynomial (Φ.mapOp (OracleSigmaPiOp.map φ)) (MvPolynomial.map φ g) := by
  unfold SPOracleCircuit.polynomial
  let J : Interpretation (oracleSigmaPiSignature K M) (MvPolynomial (Fin N) L) :=
    fun op args =>
      oracleSigmaPiInterpretation (MvPolynomial.map φ g)
        ((OracleSigmaPiOp.map φ).toFun op)
        (fun a => args (Fin.cast ((OracleSigmaPiOp.map φ).arity_eq op) a))
  have hhom : (MvPolynomial.map φ : MvPolynomial (Fin N) K → MvPolynomial (Fin N) L)
      (Φ.eval (oracleSigmaPiInterpretation g) X 0) =
      Φ.eval J (MvPolynomial.map φ ∘ X) 0 := by
    have hpres : ∀ (op : OracleSigmaPiOp K M) (args : Fin op.arity → MvPolynomial (Fin N) K),
        MvPolynomial.map φ (oracleSigmaPiInterpretation g op args) =
          J op (fun j => MvPolynomial.map φ (args j)) := by
      intro op args
      cases op with
      | add m c =>
        change MvPolynomial.map φ (∑ j, C (c j) * args j) =
          ∑ j, C (φ (c j)) * MvPolynomial.map φ (args j)
        simp [map_sum, map_mul, map_C]
      | mul m =>
        change MvPolynomial.map φ (∏ j, args j) = ∏ j, MvPolynomial.map φ (args j)
        exact map_prod _ _ _
      | const a =>
        change MvPolynomial.map φ (C a) = C (φ a)
        simp [map_C]
      | oracle =>
        change MvPolynomial.map φ (aeval args g) =
          aeval (fun j => MvPolynomial.map φ (args j)) (MvPolynomial.map φ g)
        exact (aeval_map_eq_map_aeval φ args g).symm
    exact congrFun (Φ.map_eval ⟨MvPolynomial.map φ, hpres⟩ X) 0
  rw [hhom]
  have hX : (MvPolynomial.map φ ∘ (X : Fin N → MvPolynomial (Fin N) K)) = X := by
    funext i; simp
  rw [hX]
  have : (OracleSigmaPiOp.map (M := M) (⇑φ)).Preserves J
      (oracleSigmaPiInterpretation (MvPolynomial.map φ g)) :=
    ⟨fun op args => rfl⟩
  exact congrFun (Circuit.eval_mapOp (I := J)
    (J := oracleSigmaPiInterpretation (MvPolynomial.map φ g)) Φ X).symm 0

/-- **Lemma 2.2 (`lem:exact to approx oracle`)**:
If `f(x) + O(ε)` is computed by a size-`s` `g`-oracle circuit `Φ` over `R⸨ε⸩`, and
`h(x, δ) ∈ R⟦δ⟧[x]` satisfies `h(x, 0) = g(x)`, then there exists `N ≥ 1` such that `f(x) + O(ε)`
is computed by a size-`s` oracle circuit with `h(x, ε^N)`-oracle gates (and the same
product-depth). -/
theorem exact_to_approx_oracle {N_in M : ℕ}
    {f : MvPolynomial (Fin N_in) R} {g : MvPolynomial (Fin M) R}
    {h : MvPolynomial (Fin M) (PowerSeries R)}
    (hh : PowerSeriesApproximates h g)
    (Φ : SPOracleCircuit R⸨X⸩ N_in M)
    (hΦ : Approximates (SPOracleCircuit.polynomial Φ (MvPolynomial.map HahnSeries.C g)) f) :
    ∃ N : ℕ, ∃ hN : 1 ≤ N,
      let Φ' : SPOracleCircuit R⸨X⸩ N_in M :=
        Φ.mapOp (OracleSigmaPiOp.map ((substDeltaPow R N hN).comp (liftLaurentToPowerSeries R)))
      Φ'.size = Φ.size ∧ Φ'.productDepth = Φ.productDepth ∧
      Approximates (SPOracleCircuit.polynomial Φ'
        (MvPolynomial.map ((substDeltaPow R N hN).comp HahnSeries.C) h)) f := by
  let Φlift : SPOracleCircuit (PowerSeries R)⸨X⸩ N_in M :=
    Φ.mapOp (OracleSigmaPiOp.map (liftLaurentToPowerSeries R))
  let hlift : MvPolynomial (Fin M) (PowerSeries R)⸨X⸩ := MvPolynomial.map HahnSeries.C h
  let Ψ : MvPolynomial (Fin N_in) (PowerSeries R)⸨X⸩ := SPOracleCircuit.polynomial Φlift hlift
  have hΨ : MvPolynomial.map (evalDeltaZero R) Ψ =
      SPOracleCircuit.polynomial Φ (MvPolynomial.map HahnSeries.C g) := by
    change MvPolynomial.map (evalDeltaZero R) (SPOracleCircuit.polynomial Φlift hlift) = _
    rw [SPOracleCircuit.map_polynomial (evalDeltaZero R) Φlift hlift]
    have hcomp : Φlift.mapOp (OracleSigmaPiOp.map (M := M) (evalDeltaZero R)) = Φ := by
      have hhom : (OracleSigmaPiOp.map (M := M) (evalDeltaZero R)).comp
          (OracleSigmaPiOp.map (M := M) (liftLaurentToPowerSeries R)) =
          Signature.Hom.id (oracleSigmaPiSignature R⸨X⸩ M) := by
        ext op
        cases op with
        | add m c =>
          exact congrArg (OracleSigmaPiOp.add m)
            (funext fun j => evalDeltaZero_liftLaurentToPowerSeries (c j))
        | mul m => rfl
        | const a =>
          exact congrArg OracleSigmaPiOp.const (evalDeltaZero_liftLaurentToPowerSeries a)
        | oracle => rfl
      rw [show Φlift.mapOp (OracleSigmaPiOp.map (M := M) (evalDeltaZero R)) =
        Φ.mapOp ((OracleSigmaPiOp.map (M := M) (evalDeltaZero R)).comp
          (OracleSigmaPiOp.map (M := M) (liftLaurentToPowerSeries R))) from
        (Circuit.mapOp_comp _ Φ).symm, hhom, Circuit.mapOp_id]
    have hmap_h : MvPolynomial.map (evalDeltaZero R) hlift =
        MvPolynomial.map HahnSeries.C g := by
      dsimp only [hlift]
      rw [MvPolynomial.map_map]
      have hring : (evalDeltaZero R).comp HahnSeries.C =
          HahnSeries.C.comp PowerSeries.constantCoeff := by
        ext p k
        by_cases hk : k = 0 <;> simp [HahnSeries.C_apply, hk]
      rw [hring, ← MvPolynomial.map_map, hh]
    rw [hcomp, hmap_h]
  obtain ⟨N₀, hN₀, happrox⟩ := semicontinuity hΦ hΨ
  refine ⟨N₀, hN₀, ?_, ?_, ?_⟩
  · simp [Circuit.size_mapOp]
  · let cost : (oracleSigmaPiSignature R⸨X⸩ M).Op → ℕ := OracleSigmaPiOp.mulCost
    let φhom := OracleSigmaPiOp.map (M := M)
      ⇑((substDeltaPow R N₀ hN₀).comp (liftLaurentToPowerSeries R))
    change (Φ.mapOp φhom).depthWith cost = Φ.depthWith cost
    rw [Circuit.depthWith_mapOp]
    have hcost : cost ∘ ⇑φhom = cost := by
      funext op; cases op <;> rfl
    rw [hcost]
  · have hstep := happrox N₀ hN₀ le_rfl
    have heq : MvPolynomial.map (substDeltaPow R N₀ hN₀) Ψ =
        SPOracleCircuit.polynomial (Φ.mapOp (OracleSigmaPiOp.map (M := M)
          ((substDeltaPow R N₀ hN₀).comp (liftLaurentToPowerSeries R))))
          (MvPolynomial.map ((substDeltaPow R N₀ hN₀).comp HahnSeries.C) h) := by
      dsimp only [Ψ]
      rw [SPOracleCircuit.map_polynomial (substDeltaPow R N₀ hN₀) Φlift hlift]
      have hhom : (OracleSigmaPiOp.map (M := M) (substDeltaPow R N₀ hN₀)).comp
          (OracleSigmaPiOp.map (M := M) (liftLaurentToPowerSeries R)) =
          OracleSigmaPiOp.map (M := M)
            ((substDeltaPow R N₀ hN₀).comp (liftLaurentToPowerSeries R)) := by
        ext op; cases op <;> rfl
      rw [show Φlift.mapOp (OracleSigmaPiOp.map (M := M) (substDeltaPow R N₀ hN₀)) =
        Φ.mapOp ((OracleSigmaPiOp.map (M := M) (substDeltaPow R N₀ hN₀)).comp
          (OracleSigmaPiOp.map (M := M) (liftLaurentToPowerSeries R))) from
        (Circuit.mapOp_comp _ Φ).symm, hhom, MvPolynomial.map_map]
    rw [← heq]
    exact hstep

/-- A depth-three single-oracle circuit over `K` with `M` bottom affine-linear addition gates,
a single `M`-ary oracle gate in the middle layer, and a single top addition gate
`topConst + topCoeff * h(bottomForms)`. -/
structure DepthThreeOracleCircuit (K : Type*) [CommSemiring K] (σ τ : Type*) where
  /-- The `|σ|` affine-linear forms computed by the bottom layer of addition gates. -/
  bottomForms : σ → MvPolynomial τ K
  /-- Each bottom form is affine-linear (total degree at most `1`). -/
  bottomForms_deg : ∀ i, (bottomForms i).totalDegree ≤ 1
  /-- Scalar multiplier on the oracle gate output at the top addition gate. -/
  topCoeff : K
  /-- Additive constant at the top addition gate. -/
  topConst : K

/-- Formal polynomial computed by a `DepthThreeOracleCircuit` given oracle polynomial `h`. -/
@[expose] noncomputable def DepthThreeOracleCircuit.eval {K : Type*} [CommSemiring K] {σ τ : Type*}
    (Φ : DepthThreeOracleCircuit K σ τ) (h : MvPolynomial σ K) : MvPolynomial τ K :=
  C Φ.topConst + C Φ.topCoeff * aeval Φ.bottomForms h

theorem DepthThreeOracleCircuit.eval_def {K : Type*} [CommSemiring K] {σ τ : Type*}
    (Φ : DepthThreeOracleCircuit K σ τ) (h : MvPolynomial σ K) :
    Φ.eval h = C Φ.topConst + C Φ.topCoeff * aeval Φ.bottomForms h := rfl

/-- Base-change of a `DepthThreeOracleCircuit` along a ring homomorphism `φ : K →+* L`. -/
noncomputable def DepthThreeOracleCircuit.map {K L : Type*} [CommSemiring K] [CommSemiring L]
    {σ τ : Type*} (φ : K →+* L) (Φ : DepthThreeOracleCircuit K σ τ) :
    DepthThreeOracleCircuit L σ τ where
  bottomForms i := MvPolynomial.map φ (Φ.bottomForms i)
  bottomForms_deg i :=
    (Finset.sup_mono (MvPolynomial.support_map_subset φ (Φ.bottomForms i))).trans
      (Φ.bottomForms_deg i)
  topCoeff := φ Φ.topCoeff
  topConst := φ Φ.topConst

theorem DepthThreeOracleCircuit.eval_map {K L : Type*} [CommSemiring K] [CommSemiring L]
    {σ τ : Type*} (φ : K →+* L) (Φ : DepthThreeOracleCircuit K σ τ) (h : MvPolynomial σ K) :
    (Φ.map φ).eval (MvPolynomial.map φ h) = MvPolynomial.map φ (Φ.eval h) := by
  simp only [DepthThreeOracleCircuit.eval, DepthThreeOracleCircuit.map, map_add, map_mul, map_C]
  congr 2
  exact aeval_map_eq_map_aeval φ Φ.bottomForms h

/-- Replacing an exact oracle `g` in a `DepthThreeOracleCircuit` over `R⸨ε⸩` by an approximate
oracle `h(x, δ) = g(x) + O(δ)` via `δ ↦ ε^N`. -/
theorem DepthThreeOracleCircuit.exact_to_approx {σ τ : Type*}
    {f : MvPolynomial τ R} {g : MvPolynomial σ R}
    {h : MvPolynomial σ (PowerSeries R)}
    (hh : PowerSeriesApproximates h g)
    (Φ : DepthThreeOracleCircuit R⸨X⸩ σ τ)
    (hΦ : Approximates (Φ.eval (MvPolynomial.map HahnSeries.C g)) f) :
    ∃ N : ℕ, ∃ hN : 1 ≤ N,
      Approximates (Φ.eval
        (MvPolynomial.map ((substDeltaPow R N hN).comp HahnSeries.C) h)) f := by
  let Φlift := Φ.map (liftLaurentToPowerSeries R)
  let hlift : MvPolynomial σ (PowerSeries R)⸨X⸩ := MvPolynomial.map HahnSeries.C h
  have hΨ : MvPolynomial.map (evalDeltaZero R) (Φlift.eval hlift) =
      Φ.eval (MvPolynomial.map HahnSeries.C g) := by
    rw [← DepthThreeOracleCircuit.eval_map]
    have h1 : Φlift.map (evalDeltaZero R) = Φ := by
      cases Φ with | mk b hb tc t0 =>
      simp only [Φlift, DepthThreeOracleCircuit.map]
      congr 1
      funext i
      rw [MvPolynomial.map_map]
      have hid : (evalDeltaZero R).comp (liftLaurentToPowerSeries R) = RingHom.id _ := by
        ext s k; exact congrArg (fun x => x.coeff k) (evalDeltaZero_liftLaurentToPowerSeries s)
      rw [hid, MvPolynomial.map_id]
    have h2 : MvPolynomial.map (evalDeltaZero R) hlift = MvPolynomial.map HahnSeries.C g := by
      dsimp only [hlift]
      rw [MvPolynomial.map_map]
      have hring : (evalDeltaZero R).comp HahnSeries.C =
          HahnSeries.C.comp PowerSeries.constantCoeff := by
        ext p k
        by_cases hk : k = 0 <;> simp [HahnSeries.C_apply, hk]
      rw [hring, ← MvPolynomial.map_map, hh]
    rw [h1, h2]
  obtain ⟨N₀, hN₀, happrox⟩ := semicontinuity hΦ hΨ
  refine ⟨N₀, hN₀, ?_⟩
  have hstep := happrox N₀ hN₀ le_rfl
  rw [← DepthThreeOracleCircuit.eval_map] at hstep
  have h1 : Φlift.map (substDeltaPow R N₀ hN₀) = Φ := by
    cases Φ with | mk b hb tc t0 =>
    simp only [Φlift, DepthThreeOracleCircuit.map]
    congr 1
    · funext i
      rw [MvPolynomial.map_map]
      have hid : (substDeltaPow R N₀ hN₀).comp (liftLaurentToPowerSeries R) = RingHom.id _ := by
        ext s k; exact congrArg (fun x => x.coeff k) (substDeltaPow_liftLaurentToPowerSeries hN₀ s)
      rw [hid, MvPolynomial.map_id]
    · exact substDeltaPow_liftLaurentToPowerSeries hN₀ tc
    · exact substDeltaPow_liftLaurentToPowerSeries hN₀ t0
  rw [h1, show MvPolynomial.map (substDeltaPow R N₀ hN₀) hlift =
      MvPolynomial.map ((substDeltaPow R N₀ hN₀).comp HahnSeries.C) h from
    MvPolynomial.map_map _ _ _] at hstep
  exact hstep

end BorderApprox3


end Papers.arxiv_2112_00792
