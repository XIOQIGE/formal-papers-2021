module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.SwarmalatorWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Section 2.2: Erratum Counterexamples for `(ℱ2)` and Nonzero Mean Natural Velocity

Formalizes two sharpness/errata counterexamples for Section 2.2 of Ha, Park, and Yang
(`arXiv:2110.15539v1`):

- `counterexample_prop_2_3_F2`: refutes literal `(ℱ2)` (`SIR.tex` lines 304–319, `\eqref{B-7-2}`)
  using a 6-particle 1D swarmalator system satisfying every literal hypothesis of `(ℱ2)` whose
  diameter diverges.
- `counterexample_theorem_2_1_nonzero_mean_vel`: shows Theorem 2.1 fails without
  the zero mean natural velocity condition `∑ i, w i = 0`.
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

private noncomputable def fPot6 (r : ℝ) : ℝ := r ^ (-7 : ℝ) - 100 * r ^ (-8 : ℝ)

private noncomputable def gPot6 (r : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * r ^ (-6 : ℝ) + (100 / 7 : ℝ) * r ^ (-7 : ℝ)

private lemma hasDerivAt_gPot6 {r : ℝ} (hr : 0 < r) : HasDerivAt gPot6 (fPot6 r) r := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := -6) (Or.inl hr.ne')).const_mul
    (-(1 / 6 : ℝ))).add ((Real.hasDerivAt_rpow_const (p := -7) (Or.inl hr.ne')).const_mul
    (100 / 7 : ℝ))
  refine h1.congr_deriv ?_; dsimp [fPot6]; ring_nf

private lemma fPot6_le {r : ℝ} (hr : 0 < r) :
    fPot6 r ≤ (1 / 8 : ℝ) * (7 / 800 : ℝ) ^ (7 : ℕ) := by
  let a : ℝ := r⁻¹; let b : ℝ := 7 / 800
  have ha : 0 ≤ a := (inv_pos.mpr hr).le
  have hb : 0 ≤ b := by norm_num
  have hfac : 7 * a ^ 8 + b ^ 8 - 8 * a ^ 7 * b =
      (a - b) ^ 2 * (7 * a ^ 6 + 6 * a ^ 5 * b + 5 * a ^ 4 * b ^ 2 + 4 * a ^ 3 * b ^ 3 +
        3 * a ^ 2 * b ^ 4 + 2 * a * b ^ 5 + b ^ 6) := by ring
  have hnn : 0 ≤ (a - b) ^ 2 * (7 * a ^ 6 + 6 * a ^ 5 * b + 5 * a ^ 4 * b ^ 2 +
      4 * a ^ 3 * b ^ 3 + 3 * a ^ 2 * b ^ 4 + 2 * a * b ^ 5 + b ^ 6) := by positivity
  have hr7 : r ^ (-7 : ℝ) = a ^ 7 := by
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast,
      inv_pow]
  have hr8 : r ^ (-8 : ℝ) = a ^ 8 := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast,
      inv_pow]
  dsimp [fPot6]; rw [hr7, hr8]; dsimp [b] at hfac hnn; linarith

private lemma fPot6_le_of_le_85 {r : ℝ} (hr : 0 < r) (hr85 : r ≤ 85) :
    fPot6 r ≤ -(15 : ℝ) * (85 : ℝ) ^ (-8 : ℝ) := by
  have hr8 : (85 : ℝ) ^ (-8 : ℝ) ≤ r ^ (-8 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr hr85 (by norm_num)
  have heq : fPot6 r = (r - 100) * r ^ (-8 : ℝ) := by
    dsimp [fPot6]
    rw [sub_mul, mul_comm r _, ← Real.rpow_add_one hr.ne', show (-8 : ℝ) + 1 = -7 by norm_num]
  rw [heq]; have : r - 100 ≤ -15 := by linarith
  nlinarith [Real.rpow_pos_of_pos hr (-8 : ℝ)]

private lemma sum_filter_lt_card {k : ℕ} (hk : k ≤ 6) :
    ((Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k)).card) = k := by
  interval_cases k <;> decide

private lemma card_prod_erase_le {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    let A := Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k)
    let B := Finset.univ.filter (fun j : Fin 6 ↦ k ≤ (j : ℕ))
    ((A ×ˢ B).erase (⟨k - 1, by omega⟩, ⟨k, by omega⟩)).card ≤ 8 := by
  let A := Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k)
  let B := Finset.univ.filter (fun j : Fin 6 ↦ k ≤ (j : ℕ))
  have hp_mem : (⟨k - 1, by omega⟩, ⟨k, by omega⟩) ∈ A ×ˢ B :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hA : A.card = k := sum_filter_lt_card (by omega)
  have hB : B.card = 6 - k := by
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      omega
    have hcard_sum : A.card + B.card = 6 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  change ((A ×ˢ B).erase (⟨k - 1, by omega⟩, ⟨k, by omega⟩)).card ≤ 8
  rw [Finset.card_erase_of_mem hp_mem, Finset.card_product, hA, hB]
  interval_cases k <;> omega

private lemma continuousOn_sum_gPot6 {y : ℝ → Fin 6 → ℝ} (hy_cont : ContinuousOn y (Ici 0))
    (hy_ord : ∀ t ≥ (0 : ℝ), StrictMono (y t)) :
    ContinuousOn (fun t ↦ ∑ p ∈ upperPairs 6, gPot6 (y t p.2 - y t p.1)) (Ici 0) := by
  have hsum : ∀ u : Finset (Fin 6 × Fin 6), (∀ p ∈ u, p ∈ upperPairs 6) →
      ContinuousOn (fun s ↦ ∑ p ∈ u, gPot6 (y s p.2 - y s p.1)) (Ici 0) := by
    classical
    intro u hu; induction u using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_mem := hu a (Finset.mem_insert_self a s)
      have hpos : ∀ s' ∈ Ici (0 : ℝ), 0 < y s' a.2 - y s' a.1 := fun s' hs' ↦
        sub_pos.mpr (hy_ord s' hs' (mem_upperPairs.mp ha_mem))
      have hdiff : ContinuousOn (fun s' ↦ y s' a.2 - y s' a.1) (Ici 0) :=
        ((continuous_apply a.2).comp_continuousOn hy_cont).sub
          ((continuous_apply a.1).comp_continuousOn hy_cont)
      have hg_c : ContinuousOn (fun s' ↦ gPot6 (y s' a.2 - y s' a.1)) (Ici 0) :=
        ((hdiff.rpow_const fun s' hs' ↦ Or.inl (hpos s' hs').ne').const_mul _).add
          ((hdiff.rpow_const fun s' hs' ↦ Or.inl (hpos s' hs').ne').const_mul _)
      exact hg_c.add (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
  exact hsum _ fun _ h ↦ h

private lemma deriv_U_formula {y y' : ℝ → Fin 6 → ℝ} {w1d : Fin 6 → ℝ} {wbar : ℝ}
    {t : ℝ} (ht : 0 < t) (hy_ord : ∀ s ≥ (0 : ℝ), StrictMono (y s))
    (hy_d : ∀ i : Fin 6, HasDerivAt (fun s ↦ y s i) (y' t i) t)
    (hy'_eq_raw : ∀ i : Fin 6, y' t i = (w1d i - wbar) + (1 / 6 : ℝ) *
      ((∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) -
        ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j))) :
    HasDerivAt (fun s ↦ (1 / 6 : ℝ) * (∑ p ∈ upperPairs 6, gPot6 (y s p.2 - y s p.1)) -
      ∑ i : Fin 6, (w1d i - wbar) * y s i) (-(∑ i : Fin 6, (y' t i) ^ 2)) t := by
  have h1 : HasDerivAt (fun s ↦ (1 / 6 : ℝ) * ∑ p ∈ upperPairs 6, gPot6 (y s p.2 - y s p.1))
      ((1 / 6 : ℝ) * ∑ p ∈ upperPairs 6, fPot6 (y t p.2 - y t p.1) * (y' t p.2 - y' t p.1)) t :=
    (HasDerivAt.fun_sum fun p hp ↦ (hasDerivAt_gPot6 (sub_pos.mpr (hy_ord t ht.le
      (mem_upperPairs.mp hp)))).comp t ((hy_d p.2).sub (hy_d p.1))).const_mul _
  have h2 : HasDerivAt (fun s ↦ ∑ i : Fin 6, (w1d i - wbar) * y s i)
      (∑ i : Fin 6, (w1d i - wbar) * y' t i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hy_d i).const_mul _
  refine (h1.sub h2).congr_deriv ?_
  let K : Fin 6 → Fin 6 → ℝ := fun i j ↦
    if i < j then fPot6 (y t j - y t i) else if j < i then -fPot6 (y t i - y t j) else 0
  have hK_skew : ∀ i j, K j i = -K i j := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [K, hij, hij.not_gt]
    · simp [K]
    · simp [K, hji, hji.not_gt]
  have hy'_eq : ∀ i, y' t i = (w1d i - wbar) + (1 / 6 : ℝ) * ∑ j : Fin 6, K i j := fun i ↦ by
    rw [hy'_eq_raw i]; congr 2
    have hunion : (Finset.univ : Finset (Fin 6)) = insert i (Finset.univ.filter (fun j ↦ i < j) ∪
        Finset.univ.filter (fun j ↦ j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; exact eq_or_ne j i |>.imp id fun h ↦ ne_iff_lt_or_gt.mp h.symm
    have hnot : i ∉ Finset.univ.filter (fun j ↦ i < j) ∪
        Finset.univ.filter (fun j ↦ j < i) := by simp
    have hdisj : Disjoint (Finset.univ.filter (fun j ↦ i < j))
        (Finset.univ.filter (fun j ↦ j < i)) := Finset.disjoint_left.mpr fun j h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_rhs => rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj]
    have h0 : K i i = 0 := by simp [K]
    have ha : ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), K i j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [K, (Finset.mem_filter.mp hj).2]
    have hb : ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), K i j =
        -∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hji := (Finset.mem_filter.mp hj).2; simp [K, hji, hji.not_gt]
    rw [h0, zero_add, ha, hb, sub_eq_add_neg]
  have hpair_sum : (∑ p ∈ upperPairs 6, fPot6 (y t p.2 - y t p.1) * (y' t p.2 - y' t p.1)) =
      -(∑ i : Fin 6, (∑ j : Fin 6, K i j) * y' t i) := by
    have hsym : ∑ i : Fin 6, ∑ j : Fin 6, K i j * (y' t j - y' t i) =
        2 * ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          fPot6 (y t j - y t i) * (y' t j - y' t i) := by
      have hsub : ∀ i : Fin 6, ∑ j : Fin 6, K i j * (y' t j - y' t i) =
          (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i) * (y' t j - y' t i)) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j) * (y' t i - y' t j) :=
        fun i ↦ by
          have hunion : (Finset.univ : Finset (Fin 6)) = insert i
              (Finset.univ.filter (fun j ↦ i < j) ∪ Finset.univ.filter (fun j ↦ j < i)) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
              Finset.mem_filter, true_and, true_iff]
            exact eq_or_ne j i |>.imp id fun h ↦ ne_iff_lt_or_gt.mp h.symm
          have hnot : i ∉ Finset.univ.filter (fun j ↦ i < j) ∪
              Finset.univ.filter (fun j ↦ j < i) := by simp
          have hdisj : Disjoint (Finset.univ.filter (fun j ↦ i < j))
              (Finset.univ.filter (fun j ↦ j < i)) := Finset.disjoint_left.mpr fun j h1 h2 ↦
            lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          conv_lhs => rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj]
          simp only [K, lt_irrefl, ↓reduceIte, zero_mul, zero_add]
          congr 1
          · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
          · exact Finset.sum_congr rfl fun j hj ↦ by
              have hji := (Finset.mem_filter.mp hj).2; simp [hji, hji.not_gt]; ring
      simp_rw [hsub, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
          fPot6 (y t i - y t j) * (y' t i - y' t j)) =
          ∑ j : Fin 6, ∑ i ∈ Finset.univ.filter (fun i ↦ j < i),
            fPot6 (y t i - y t j) * (y' t i - y' t j) := by
        let g := fun i j : Fin 6 ↦ if j < i then fPot6 (y t i - y t j) * (y' t i - y' t j) else 0
        have hL : ∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i),
            fPot6 (y t i - y t j) * (y' t i - y' t j) = ∑ j : Fin 6, g i j := fun i ↦ by
          rw [← Finset.sum_filter]
        have hR : ∀ j, ∑ i ∈ Finset.univ.filter (fun i ↦ j < i),
            fPot6 (y t i - y t j) * (y' t i - y' t j) = ∑ i : Fin 6, g i j := fun j ↦ by
          rw [← Finset.sum_filter]
        simp_rw [hL, hR]; exact Finset.sum_comm
      rw [hswap, ← two_mul]
    have hup : (∑ p ∈ upperPairs 6, fPot6 (y t p.2 - y t p.1) * (y' t p.2 - y' t p.1)) =
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          fPot6 (y t j - y t i) * (y' t j - y' t i) := by
      rw [upperPairs_def, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [← Finset.sum_filter]
    have h2' : ∑ i : Fin 6, ∑ j : Fin 6, K i j * (y' t j - y' t i) =
        -2 * ∑ i : Fin 6, (∑ j : Fin 6, K i j) * y' t i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsw : ∑ i : Fin 6, ∑ j : Fin 6, K i j * y' t j =
          -(∑ i : Fin 6, ∑ j : Fin 6, K i j * y' t i) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hK_skew j i]; ring
      simp_rw [← Finset.sum_mul] at hsw ⊢; rw [hsw]; ring
    rw [hup, show ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      fPot6 (y t j - y t i) * (y' t j - y' t i) = (1 / 2 : ℝ) *
      ∑ i : Fin 6, ∑ j : Fin 6, K i j * (y' t j - y' t i) by linarith [hsym], h2']; ring
  rw [hpair_sum]
  have hcalc : (1 / 6 : ℝ) * -(∑ i : Fin 6, (∑ j : Fin 6, K i j) * y' t i) -
      ∑ i : Fin 6, (w1d i - wbar) * y' t i =
      -∑ i : Fin 6, ((w1d i - wbar) + (1 / 6 : ℝ) * ∑ j : Fin 6, K i j) * y' t i := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcalc]; exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [← hy'_eq i, sq])

/-- **Erratum counterexample to literal `(ℱ2)` (`SIR.tex` lines 304–319, `\eqref{B-7-2}`)**:
with `N = 6`, `d = 1`, `α = 8`, `β = 9`, `Ψ_a ≡ 1`, `Ψ_r ≡ 100`, `γ = 0`, `κ = 1`, `ν ≡ 0`,
`w = (0, g₃, g₃, g₃, g₃, g₃)` (`g₃ = (99 / 300) f(800 / 7)`), and `X₀ i = 20 i`, every literal
condition of `(ℱ2)` holds — `1 < α`, `maxDist X₀ = 100 < y*`, `(Mr / ma)^(β - α) = 100 < Λ`,
and the literal line-308 inequality `≤ 0` — yet every solution `(X, Θ)` has unbounded
`maxDist (X t)`. -/
theorem counterexample_prop_2_3_F2 :
    ∃ (S : SwarmalatorCoupling 6 1) (X₀ : Fin 6 → EuclideanSpace ℝ (Fin 1)) (Θ₀ : Fin 6 → ℝ)
      (y_star : ℝ),
      1 < S.α ∧ 0 < S.κ ∧ 0 < minDist X₀ ∧ 0 < y_star ∧ S.diamRate y_star = 0 ∧
      (∀ z > 0, S.diamRate z = 0 → z ≤ y_star) ∧ maxDist X₀ < y_star ∧
      (S.Mr / S.ma) ^ (S.β - S.α) < S.swarmLambda X₀ ∧
      (-S.gamma1 * ((S.gamma1 * (S.α - 1)) / (S.gamma2 * (S.β - 1))) ^ ((S.β - S.α) * (S.α - 1)) +
        S.gamma2 * ((S.gamma1 * (S.α - 1)) / (S.gamma2 * (S.β - 1))) ^ ((S.β - S.α) * (S.β - 1)) +
        S.velDiam ≤ 0) ∧
      (∃ X Θ, IsSwarmalatorSolution S X₀ Θ₀ X Θ) ∧
      ∀ X Θ, IsSwarmalatorSolution S X₀ Θ₀ X Θ →
        ¬ ∃ δ_inf > 0, ∀ t ≥ 0, maxDist (X t) ≤ δ_inf := by
  let f_max : ℝ := (1 / 8 : ℝ) * (7 / 800 : ℝ) ^ (7 : ℕ)
  let g3 : ℝ := (99 / 100 : ℝ) * (1 / 3 : ℝ) * f_max
  have hf_max_pos : 0 < f_max := by positivity
  have hg3_pos : 0 < g3 := by positivity
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let w : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then 0 else g3 • e₀
  let S : SwarmalatorCoupling 6 1 :=
    { hN := by decide, α := 8, β := 9, γ := 0, κ := 1, hα := by norm_num, hαβ := by norm_num,
      w := w, ν := fun _ ↦ 0, Ψa := fun _ ↦ 1, Ψr := fun _ ↦ 100, ma := 1, Ma := 1, mr := 100,
      Mr := 100, hma := one_pos, hmr := by norm_num, hΨa_even := fun _ ↦ rfl,
      hΨr_even := fun _ ↦ rfl, hΨa_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩,
      hΨr_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, hΨa_lip := ⟨0, LipschitzWith.const 1⟩,
      hΨr_lip := ⟨0, LipschitzWith.const 100⟩ }
  let X₀ : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦ ((20 * (i : ℝ)) • e₀)
  let Θ₀ : Fin 6 → ℝ := fun _ ↦ 0
  have hvel_eq : S.velDiam = g3 := by
    refine le_antisymm ?_ ?_
    · rw [SwarmalatorCoupling.velDiam_def, maxDist_eq_sup' S.hN, Finset.sup'_le_iff]
      intro ⟨a, b⟩ _
      change ‖w a - w b‖ ≤ g3
      dsimp [w]; by_cases ha : a = 0 <;> by_cases hb : b = 0
      · simp [ha, hb, hg3_pos.le]
      · simp only [ha, ↓reduceIte, hb, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
          he₀_norm, mul_one, abs_of_pos hg3_pos, le_refl]
      · simp only [ha, ↓reduceIte, hb, sub_zero, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
          abs_of_pos hg3_pos, le_refl]
      · simp [ha, hb, hg3_pos.le]
    · have h01 : ‖w 1 - w 0‖ = g3 := by
        simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos hg3_pos, he₀_norm]
      rw [SwarmalatorCoupling.velDiam_def, ← h01]; exact norm_le_maxDist S.w 1 0
  have hgamma1_eq : S.gamma1 = 1 / 3 := by rw [SwarmalatorCoupling.gamma1_def]; norm_num [S]
  have hgamma2_eq : S.gamma2 = 100 / 3 := by rw [SwarmalatorCoupling.gamma2_def]; norm_num [S]
  have hX₀_min : minDist X₀ = 20 := by
    refine le_antisymm ?_ ?_
    · have h01 : ‖X₀ 1 - X₀ 0‖ = 20 := by dsimp [X₀]; simp [norm_smul, he₀_norm]
      rw [← h01]; exact minDist_le_norm X₀ (by decide)
    · rw [minDist_eq_inf' S.hN, Finset.le_inf'_iff]
      intro ⟨a, b⟩ hab
      have hlt := mem_upperPairs.mp hab
      have hge1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have hab_r : (a : ℝ) + 1 ≤ b := by exact_mod_cast (hlt : (a : ℕ) + 1 ≤ b)
        linarith
      dsimp [X₀]; rw [norm_sub_rev, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith)]; nlinarith
  have hX₀_max : maxDist X₀ = 100 := by
    refine le_antisymm ?_ ?_
    · rw [maxDist_eq_sup' S.hN, Finset.sup'_le_iff]
      intro ⟨a, b⟩ hab
      have hab_le : (a : ℕ) ≤ b := (mem_upperPairs.mp hab).le
      have ha5 : (a : ℕ) ≤ 5 := Nat.lt_succ_iff.mp a.isLt
      have hb5 : (b : ℕ) ≤ 5 := Nat.lt_succ_iff.mp b.isLt
      have hle5 : (b : ℝ) - (a : ℝ) ≤ 5 := by
        have hnat : (b : ℕ) ≤ 5 + a := by omega
        exact_mod_cast (by linarith [show (b : ℝ) ≤ 5 + a by exact_mod_cast hnat] :
          (b : ℝ) - a ≤ 5)
      have hnn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab_le)
      dsimp [X₀]; rw [norm_sub_rev, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith)]; nlinarith
    · have h05 : ‖X₀ 5 - X₀ 0‖ = 100 := by
        dsimp [X₀]; rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
      rw [← h05]; exact norm_le_maxDist X₀ 5 0
  have hcrit_rate : S.diamRate (800 / 7) < 0 := by
    rw [SwarmalatorCoupling.diamRate_def, hgamma1_eq, hgamma2_eq, hvel_eq]
    have h1 : (800 / 7 : ℝ) ^ (1 - S.α) = (7 / 800 : ℝ) ^ (7 : ℕ) := by
      rw [show (1 - S.α : ℝ) = -((7 : ℕ) : ℝ) by norm_num [S], Real.rpow_neg (by norm_num),
        Real.rpow_natCast, ← inv_pow, inv_div]
    have h2 : (800 / 7 : ℝ) ^ (1 - S.β) = (7 / 800 : ℝ) ^ (8 : ℕ) := by
      rw [show (1 - S.β : ℝ) = -((8 : ℕ) : ℝ) by norm_num [S], Real.rpow_neg (by norm_num),
        Real.rpow_natCast, ← inv_pow, inv_div]
    rw [h1, h2]
    have heq : -(1 / 3 : ℝ) * (7 / 800 : ℝ) ^ 7 + (100 / 3 : ℝ) * (7 / 800 : ℝ) ^ 8 + g3 =
        -(1 / 300 : ℝ) * f_max := by dsimp [g3, f_max]; ring
    rw [heq]; linarith
  have hfn : S.diamRate = fun x ↦ -S.gamma1 * x ^ (1 - S.α) + S.gamma2 * x ^ (1 - S.β) +
      S.velDiam := funext fun x ↦ SwarmalatorCoupling.diamRate_def S x
  have h_lim : Tendsto S.diamRate atTop (𝓝 g3) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ (1 - S.α)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num [S] : (0 : ℝ) < -(1 - S.α)) |>.congr fun y ↦ by simp
    have h2 : Tendsto (fun y : ℝ ↦ y ^ (1 - S.β)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num [S] : (0 : ℝ) < -(1 - S.β)) |>.congr fun y ↦ by simp
    have h3 : Tendsto (fun y : ℝ ↦ -S.gamma1 * y ^ (1 - S.α) + S.gamma2 * y ^ (1 - S.β) +
        S.velDiam) atTop (𝓝 (-S.gamma1 * 0 + S.gamma2 * 0 + S.velDiam)) :=
      ((h1.const_mul _).add (h2.const_mul _)).add tendsto_const_nhds
    rw [hfn]; simpa [hvel_eq] using h3
  obtain ⟨M_hi, hM_hi⟩ :=
    eventually_atTop.mp ((tendsto_order.1 h_lim).1 (g3 / 2) (half_lt_self hg3_pos))
  let M_r : ℝ := max (800 / 7 + 1) M_hi
  have hM_rate : 0 < S.diamRate M_r := (half_pos hg3_pos).trans (hM_hi M_r (le_max_right _ _))
  have hcont_rate : ContinuousOn S.diamRate (Icc (800 / 7) M_r) := by
    have hp : ∀ r ∈ Icc (800 / 7 : ℝ) M_r, r ≠ 0 := fun r hr ↦ by linarith [hr.1]
    have ha_c : ContinuousOn (fun r : ℝ ↦ r ^ (1 - S.α)) (Icc (800 / 7) M_r) := fun r hr ↦
      (Real.continuousAt_rpow_const r _ (Or.inl (hp r hr))).continuousWithinAt
    have hb_c : ContinuousOn (fun r : ℝ ↦ r ^ (1 - S.β)) (Icc (800 / 7) M_r) := fun r hr ↦
      (Real.continuousAt_rpow_const r _ (Or.inl (hp r hr))).continuousWithinAt
    rw [hfn]
    exact ((ha_c.const_mul _).add (hb_c.const_mul _)).add continuousOn_const
  obtain ⟨y_star, hy_mem, hy_root⟩ := intermediate_value_Icc
    (by dsimp [M_r]; linarith [le_max_left (800 / 7 + 1 : ℝ) M_hi]) hcont_rate
    ⟨hcrit_rate.le, hM_rate.le⟩
  have hy_gt : 800 / 7 < y_star := lt_of_le_of_ne hy_mem.1 fun heq ↦ by
    rw [← heq] at hy_root; linarith
  have hy_pos : 0 < y_star := by linarith
  have hy_mono : StrictMonoOn S.diamRate (Ici (800 / 7)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun r hr ↦ ?_) fun r hr ↦ ?_
    · have hr0 : r ≠ 0 := by linarith [mem_Ici.mp hr]
      rw [hfn]
      exact ((((Real.continuousAt_rpow_const r _ (Or.inl hr0)).const_mul _).add
        ((Real.continuousAt_rpow_const r _ (Or.inl hr0)).const_mul _)).add
        continuousAt_const).continuousWithinAt
    · rw [interior_Ici] at hr
      have hr0 : r ≠ 0 := by linarith [mem_Ioi.mp hr]
      have hd := (((Real.hasDerivAt_rpow_const (p := 1 - S.α) (Or.inl hr0)).const_mul
        (-S.gamma1)).add ((Real.hasDerivAt_rpow_const (p := 1 - S.β) (Or.inl hr0)).const_mul
        S.gamma2)).add_const S.velDiam
      have hd_eq : HasDerivAt S.diamRate _ r := hd.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ SwarmalatorCoupling.diamRate_def S x)
      rw [hd_eq.deriv, hgamma1_eq, hgamma2_eq]
      have hpos_r : 0 < r := by linarith [mem_Ioi.mp hr]
      have hpow : r ^ (-S.β : ℝ) * (7 * (1 / 3 : ℝ) * r - 8 * (100 / 3 : ℝ)) =
          -(1 / 3 : ℝ) * ((1 - (8 : ℝ)) * r ^ (1 - (8 : ℝ) - 1)) +
            (100 / 3 : ℝ) * ((1 - (9 : ℝ)) * r ^ (1 - (9 : ℝ) - 1)) := by
        rw [show (1 - (8 : ℝ) - 1 : ℝ) = -8 by norm_num,
          show (1 - (9 : ℝ) - 1 : ℝ) = -9 by norm_num,
          show (-S.β : ℝ) = -9 by norm_num [S], mul_sub,
          show r ^ (-9 : ℝ) * (7 * (1 / 3 : ℝ) * r) = 7 * (1 / 3 : ℝ) * (r ^ (-9 : ℝ) * r) by ring,
          ← Real.rpow_add_one hpos_r.ne', show (-9 : ℝ) + 1 = -8 by norm_num]; ring
      change 0 < -(1 / 3 : ℝ) * ((1 - S.α) * r ^ (1 - S.α - 1)) +
        (100 / 3 : ℝ) * ((1 - S.β) * r ^ (1 - S.β - 1))
      rw [show S.α = 8 from rfl, show S.β = 9 from rfl, ← hpow]
      exact mul_pos (Real.rpow_pos_of_pos hpos_r _) (by linarith [mem_Ioi.mp hr])
  have hy_max : ∀ z > 0, S.diamRate z = 0 → z ≤ y_star := fun z _ hz_rt ↦ by
    by_contra hgt; have hlt := hy_mono hy_mem.1 (by linarith : (800 / 7 : ℝ) ≤ z) (not_le.mp hgt)
    linarith
  have hlam_gt : (S.Mr / S.ma) ^ (S.β - S.α) < S.swarmLambda X₀ := by
    have h1 : (S.Mr / S.ma) ^ (S.β - S.α) = 100 := by norm_num [S]
    have hg3_lt1 : g3 < 1 := by
      dsimp [g3, f_max]
      have hpow : (7 / 800 : ℝ) ^ (7 : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hB_lb : (1 / 13 : ℝ) ≤ S.Btilde / 6 := by
      rw [SwarmalatorCoupling.Btilde_def, hvel_eq, le_div_iff₀ (by norm_num),
        le_div_iff₀ (by dsimp [S]; linarith)]
      dsimp [S]; linarith
    have hQ : (numPairs 6 : ℝ) = 15 := by rw [numPairs_def]; norm_num
    rw [SwarmalatorCoupling.swarmLambda_def, hX₀_min, hQ]
    have hmrMa : max ((S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α))) 1 = 50 := by norm_num [S]
    have hmx20 : max (20 : ℝ) 1 = 20 := max_eq_left (by norm_num)
    rw [hmrMa, hmx20]
    have hpow_B : (1 / 13 : ℝ) ^ (2 : ℕ) ≤ (S.Btilde / 6) ^ (15 / (S.β - 1)) := by
      have h21 : (1 / 13 : ℝ) ^ (2 : ℝ) ≤ (1 / 13 : ℝ) ^ (15 / (S.β - 1)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [S])
      have h22 : (1 / 13 : ℝ) ^ (15 / (S.β - 1)) ≤ (S.Btilde / 6) ^ (15 / (S.β - 1)) :=
        Real.rpow_le_rpow (by norm_num) hB_lb (by norm_num [S])
      simpa using h21.trans h22
    have hprod : (1 / 2 : ℝ) ^ (15 : ℝ) * (20 : ℝ) ^ (15 : ℝ) * (50 : ℝ) ^ (15 : ℝ) =
        (500 : ℝ) ^ (15 : ℕ) := by norm_num
    rw [hprod]
    have h500 : (100 : ℝ) < (500 : ℝ) ^ (15 : ℕ) * (1 / 13 : ℝ) ^ (2 : ℕ) := by norm_num
    exact h1 ▸ h500.trans_le (mul_le_mul_of_nonneg_left hpow_B (by positivity))
  have hdisc_308 : -S.gamma1 * ((S.gamma1 * (S.α - 1)) / (S.gamma2 * (S.β - 1))) ^
      ((S.β - S.α) * (S.α - 1)) + S.gamma2 * ((S.gamma1 * (S.α - 1)) / (S.gamma2 * (S.β - 1))) ^
      ((S.β - S.α) * (S.β - 1)) + S.velDiam ≤ 0 := by
    have hrat : (S.gamma1 * (S.α - 1)) / (S.gamma2 * (S.β - 1)) = 7 / 800 := by
      rw [hgamma1_eq, hgamma2_eq]; norm_num [S]
    rw [hrat, hgamma1_eq, hgamma2_eq, hvel_eq]; dsimp [g3, f_max]; norm_num [S]
  have hX₀_min_pos : 0 < minDist X₀ := by linarith
  have hex_sol := proposition_2_2 S hX₀_min_pos Θ₀
  refine ⟨S, X₀, Θ₀, y_star, by norm_num [S], one_pos, hX₀_min_pos, hy_pos, hy_root,
    hy_max, by linarith, hlam_gt, hdisc_308, hex_sol.imp fun X h ↦ h.imp fun Θ h' ↦ h'.1,
    fun X Θ hSol ⟨δ_inf, hδ_inf, hmax_bd⟩ ↦ ?_⟩
  have hmin_bd := minDist_ge_of_isSwarmalatorSolution S hX₀_min_pos hSol
  let δ₁ := swarmMinDistLowerBound S X₀
  have hδ₁ : 0 < δ₁ := swarmMinDistLowerBound_pos S hX₀_min_pos
  let x1d : ℝ → Fin 6 → ℝ := fun t i ↦ (X t i).ofLp 0
  have hx1d_cont : ContinuousOn x1d (Ici 0) := continuousOn_pi.mpr fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hSol.continuousOn_X)
  have hx1d_ord : ∀ t ≥ 0, StrictMono (x1d t) := fun t ht i j hij ↦ by
    by_contra hge
    have h0 : x1d 0 i < x1d 0 j := by
      have hi0 : x1d 0 i = 20 * (i : ℝ) := by dsimp [x1d]; rw [hSol.X_zero]; simp [X₀, e₀]
      have hj0 : x1d 0 j = 20 * (j : ℝ) := by dsimp [x1d]; rw [hSol.X_zero]; simp [X₀, e₀]
      rw [hi0, hj0]; exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by norm_num)
    have hsub_cont : ContinuousOn (fun s ↦ x1d s i - x1d s j) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn (hx1d_cont.mono Icc_subset_Ici_self)).sub
        ((continuous_apply j).comp_continuousOn (hx1d_cont.mono Icc_subset_Ici_self))
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht hsub_cont
      ⟨(sub_neg.mpr h0).le, sub_nonneg.mpr (not_lt.mp hge)⟩
    have hneq : X u i ≠ X u j := isNoncollisional_iff.mp (hSol.noncollisional hu.1) i j hij.ne
    apply hneq; ext k; fin_cases k; exact sub_eq_zero.mp hu_eq
  have hx_eq_1d : ∀ (t : ℝ) (i j : Fin 6), ‖X t j - X t i‖ = |x1d t j - x1d t i| := fun t i j ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x1d, Real.sqrt_sq_eq_abs]
  let y : ℝ → Fin 6 → ℝ := fun t i ↦ x1d t i - (1 / 6 : ℝ) * ∑ k : Fin 6, x1d t k
  have hy_ord : ∀ t ≥ 0, StrictMono (y t) := fun t ht i j hij ↦
    sub_lt_sub_right (hx1d_ord t ht hij) _
  have hy_diff_eq : ∀ (t : ℝ) (i j : Fin 6), y t j - y t i = x1d t j - x1d t i := fun t i j ↦ by
    dsimp [y]; ring
  let w1d : Fin 6 → ℝ := fun i ↦ if i = 0 then 0 else g3
  let wbar : ℝ := (5 / 6 : ℝ) * g3
  have hw_mean : (1 / 6 : ℝ) * ∑ k : Fin 6, w1d k = wbar := by
    simp [Fin.sum_univ_six, w1d, wbar]; ring
  let y' : ℝ → Fin 6 → ℝ := fun t i ↦ (w1d i - wbar) + (1 / 6 : ℝ) *
    ((∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) -
      ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j))
  have hy_hasDeriv : ∀ t > (0 : ℝ), ∀ i : Fin 6, HasDerivAt (fun s ↦ y s i) (y' t i) t :=
    fun t ht i ↦ by
      have hx_d : ∀ k : Fin 6, HasDerivAt (fun s ↦ x1d s k) ((swarmPosDeriv S (X t) (Θ t) k).ofLp 0)
          t := fun k ↦ (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt t (hSol.hasDerivAt_X ht k)
      have hsum_d : HasDerivAt (fun s ↦ (1 / 6 : ℝ) * ∑ k : Fin 6, x1d s k)
          ((1 / 6 : ℝ) * ∑ k : Fin 6, (swarmPosDeriv S (X t) (Θ t) k).ofLp 0) t :=
        (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) fun k _ ↦
          hx_d k).const_mul (1 / 6 : ℝ)
      have hy_d := (hx_d i).sub hsum_d
      refine hy_d.congr_deriv ?_
      have hsum_pos : ∑ k : Fin 6, (swarmPosDeriv S (X t) (Θ t) k).ofLp 0 = ∑ k : Fin 6, w1d k := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
          (sum_swarmPosDeriv S (X t) (Θ t))
        simp only [Fin.sum_univ_six, PiLp.add_apply] at h
        simpa [S, w, w1d, e₀, Fin.sum_univ_six] using h
      have hpos_i : (swarmPosDeriv S (X t) (Θ t) i).ofLp 0 = w1d i + (1 / 6 : ℝ) *
          ((∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) -
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j)) := by
        rw [swarmPosDeriv_def]
        have hwi : (S.w i).ofLp 0 = w1d i := by
          dsimp [S, w, w1d, e₀]; by_cases hi : i = 0 <;> simp [hi]
        have hsum_ofLp : ∀ (u : Finset (Fin 6)) (f : Fin 6 → EuclideanSpace ℝ (Fin 1)),
            (∑ j ∈ u, f j).ofLp 0 = ∑ j ∈ u, (f j).ofLp 0 := fun u f ↦ by
          classical
          exact u.induction_on (by simp) fun a s ha ih ↦ by
            simp only [Finset.sum_insert ha, PiLp.add_apply, ih]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwi, hsum_ofLp]
        have hsplit : Finset.univ.erase i = Finset.univ.filter (fun j : Fin 6 ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin 6 ↦ j < i) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, h.ne', h.not_gt]
          · simp
          · simp [h, h.ne, h.not_gt]
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 6 ↦ i < j))
            (Finset.univ.filter (fun j : Fin 6 ↦ j < i)) := Finset.disjoint_left.mpr fun j h1 h2 ↦
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hsum_eq : ∑ j ∈ Finset.univ.erase i,
            (S.Ψa (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.α) -
              S.Ψr (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.β)) *
              ((X t j - X t i).ofLp 0) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i < j), fPot6 (y t j - y t i)) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j < i), fPot6 (y t i - y t j) := by
          rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hpos : 0 < y t j - y t i :=
              sub_pos.mpr (hy_ord t ht.le (Finset.mem_filter.mp hj).2)
            rw [PiLp.sub_apply]
            change (S.Ψa (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.α) -
              S.Ψr (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.β)) *
              (x1d t j - x1d t i) = fPot6 (y t j - y t i)
            rw [← hy_diff_eq, hx_eq_1d, ← hy_diff_eq, abs_of_pos hpos]
            dsimp [S, fPot6]
            rw [sub_mul, mul_assoc, mul_assoc, ← Real.rpow_add_one hpos.ne',
              ← Real.rpow_add_one hpos.ne']
            norm_num
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hpos : 0 < y t i - y t j :=
              sub_pos.mpr (hy_ord t ht.le (Finset.mem_filter.mp hj).2)
            rw [PiLp.sub_apply]
            change (S.Ψa (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.α) -
              S.Ψr (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.β)) *
              (x1d t j - x1d t i) = -fPot6 (y t i - y t j)
            rw [← hy_diff_eq, hx_eq_1d, ← hy_diff_eq, abs_sub_comm, abs_of_pos hpos]
            dsimp [S, fPot6]
            rw [show y t j - y t i = -(y t i - y t j) by ring, mul_neg, neg_inj,
              sub_mul, mul_assoc, mul_assoc, ← Real.rpow_add_one hpos.ne',
              ← Real.rpow_add_one hpos.ne']
            norm_num
        rw [hsum_eq]; norm_num [S]
      have hs0 : (∑ k : Fin 6, (swarmPosDeriv S (X t) (Θ t) k).ofLp 0) = 6 * wbar := by
        rw [hsum_pos]
        calc (∑ k : Fin 6, w1d k) = 6 * ((1 / 6 : ℝ) * ∑ k : Fin 6, w1d k) := by ring
          _ = 6 * wbar := by rw [hw_mean]
      dsimp [y']; rw [hpos_i, hs0]; ring
  have hsum_x1d_cont : ContinuousOn (fun s ↦ ∑ k : Fin 6, x1d s k) (Ici 0) := by
    classical
    exact Finset.univ.induction_on (by simp [continuousOn_const]) fun a u ha ih ↦ by
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).comp_continuousOn hx1d_cont).add ih
  have hy_cont : ContinuousOn y (Ici 0) := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i).comp_continuousOn hx1d_cont).sub (continuousOn_const.mul hsum_x1d_cont)
  let U : ℝ → ℝ := fun t ↦ (1 / 6 : ℝ) * (∑ p ∈ upperPairs 6, gPot6 (y t p.2 - y t p.1)) -
    ∑ i : Fin 6, (w1d i - wbar) * y t i
  have hU_cont : ContinuousOn U (Ici 0) := by
    have hsum2 : ContinuousOn (fun s ↦ ∑ i ∈ (Finset.univ : Finset (Fin 6)),
        (w1d i - wbar) * y s i) (Ici 0) := by
      classical
      exact Finset.univ.induction_on (by simp [continuousOn_const]) fun a u ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact (continuousOn_const.mul ((continuous_apply a).comp_continuousOn hy_cont)).add ih
    exact (continuousOn_const.mul (continuousOn_sum_gPot6 hy_cont hy_ord)).sub hsum2
  have hU_deriv : ∀ t > (0 : ℝ), HasDerivAt U (-(∑ i : Fin 6, (y' t i) ^ 2)) t := fun t ht ↦
    deriv_U_formula ht hy_ord (hy_hasDeriv t ht) fun i ↦ rfl
  let ε : ℝ := (1 / 200 : ℝ) * f_max
  have hε_pos : 0 < ε := by positivity
  have hy'_lb : ∀ t > (0 : ℝ), ε ^ 2 ≤ ∑ i : Fin 6, (y' t i) ^ 2 := fun t ht ↦ by
    by_contra hlt
    have hlt' : ∑ i : Fin 6, (y' t i) ^ 2 < ε ^ 2 := not_le.mp hlt
    have hy'_abs : ∀ i : Fin 6, |y' t i| < ε := fun i ↦ by
      have hsq : (y' t i) ^ 2 ≤ ∑ j : Fin 6, (y' t j) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have habs := sq_lt_sq.mp (hsq.trans_lt hlt')
      rwa [abs_of_pos hε_pos] at habs
    have hcut : ∀ k : ℕ, 1 ≤ k → k ≤ 5 →
        (6 - (k : ℝ)) * g3 + 6 * ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k), y' t i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ k ≤ (j : ℕ)), fPot6 (y t j - y t i) :=
      fun k hk1 hk5 ↦ by
        let A := Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k)
        let B := Finset.univ.filter (fun j : Fin 6 ↦ k ≤ (j : ℕ))
        have hw_cut : ∑ i ∈ A, (w1d i - wbar) = -((6 - (k : ℝ)) / 6) * g3 := by
          have h0A : (0 : Fin 6) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hcard : (A.card : ℝ) = k := by
            have := sum_filter_lt_card (k := k) (by omega); exact_mod_cast this
          rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase A w1d h0A,
            show w1d 0 = 0 by simp [w1d],
            zero_add, Finset.sum_congr rfl fun i hi ↦ show w1d i = g3 by
              simp [w1d, Finset.ne_of_mem_erase hi],
            Finset.sum_const, Finset.card_erase_of_mem h0A, Finset.sum_const, nsmul_eq_mul,
            nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0A⟩), Nat.cast_one, hcard]
          dsimp [wbar]; ring
        have hcancel : ∑ i ∈ A, ((∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) -
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j)) =
            ∑ i ∈ A, ∑ j ∈ B, fPot6 (y t j - y t i) := by
          have h1 : ∀ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i) =
              (∑ j ∈ A.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) +
              ∑ j ∈ B, fPot6 (y t j - y t i) := fun i hi ↦ by
            have hun : Finset.univ.filter (fun j ↦ i < j) = A.filter (fun j ↦ i < j) ∪ B := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B]
              have := (Finset.mem_filter.mp hi).2
              constructor
              · intro hij; by_cases hjk : (j : ℕ) < k
                · exact Or.inl ⟨hjk, hij⟩
                · exact Or.inr (Nat.le_of_not_lt hjk)
              · rintro (⟨_, hij⟩ | hjk)
                · exact hij
                · exact Fin.lt_def.mpr (by omega)
            have hdj : Disjoint (A.filter (fun j ↦ i < j)) B := Finset.disjoint_left.mpr
              fun j h1 h2 ↦ by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                have := (Finset.mem_filter.mp h2).2; omega
            rw [hun, Finset.sum_union hdj]
          have h2 : ∀ i ∈ A, Finset.univ.filter (fun j ↦ j < i) = A.filter (fun j ↦ j < i) :=
            fun i hi ↦ by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
              have := (Finset.mem_filter.mp hi).2
              exact ⟨fun hji ↦ ⟨lt_trans hji this, hji⟩, And.right⟩
          have hsw : (∑ i ∈ A, ∑ j ∈ A.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) =
              ∑ i ∈ A, ∑ j ∈ A.filter (fun j ↦ j < i), fPot6 (y t i - y t j) := by
            let g := fun i j : Fin 6 ↦ if i < j then fPot6 (y t j - y t i) else 0
            have hL : ∀ i ∈ A, ∑ j ∈ A.filter (fun j ↦ i < j), fPot6 (y t j - y t i) =
                ∑ j ∈ A, g i j := fun i _ ↦ by rw [← Finset.sum_filter]
            have hR : ∀ j ∈ A, ∑ i ∈ A.filter (fun i ↦ i < j), fPot6 (y t j - y t i) =
                ∑ i ∈ A, g i j := fun j _ ↦ by rw [← Finset.sum_filter]
            rw [Finset.sum_congr rfl hL, Finset.sum_comm]
            exact Finset.sum_congr rfl fun j hj ↦ (hR j hj).symm
          have h1_sum : ∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), fPot6 (y t j - y t i) =
              ∑ i ∈ A, ((∑ j ∈ A.filter (fun j ↦ i < j), fPot6 (y t j - y t i)) +
                ∑ j ∈ B, fPot6 (y t j - y t i)) := Finset.sum_congr rfl h1
          have h2_sum : ∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), fPot6 (y t i - y t j) =
              ∑ i ∈ A, ∑ j ∈ A.filter (fun j ↦ j < i), fPot6 (y t i - y t j) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [h2 i hi]
          rw [Finset.sum_sub_distrib, h1_sum, Finset.sum_add_distrib, h2_sum, hsw]
          ring
        have hsum_y' : ∑ i ∈ A, y' t i = -((6 - (k : ℝ)) / 6) * g3 +
            (1 / 6 : ℝ) * ∑ i ∈ A, ∑ j ∈ B, fPot6 (y t j - y t i) := by
          simp only [y', Finset.sum_add_distrib, ← Finset.mul_sum, hw_cut, hcancel]
        change (6 - (k : ℝ)) * g3 + 6 * ∑ i ∈ A, y' t i =
          ∑ i ∈ A, ∑ j ∈ B, fPot6 (y t j - y t i)
        rw [hsum_y']; ring
    have hgap_gt : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5),
        (85 : ℝ) < y t ⟨k, by omega⟩ - y t ⟨k - 1, by omega⟩ := fun k hk1 hk5 ↦ by
      by_contra hle_85
      have hg85 : y t ⟨k, by omega⟩ - y t ⟨k - 1, by omega⟩ ≤ 85 := not_lt.mp hle_85
      have hr_pos : 0 < y t ⟨k, by omega⟩ - y t ⟨k - 1, by omega⟩ :=
        sub_pos.mpr (hy_ord t ht.le (Fin.lt_def.mpr (by simp; omega)))
      have hf_85 := fPot6_le_of_le_85 hr_pos hg85
      let A := Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k)
      let B := Finset.univ.filter (fun j : Fin 6 ↦ k ≤ (j : ℕ))
      have hA_card : A.card ≤ k := (sum_filter_lt_card (by omega)).le
      have hp0_mem : ((⟨k - 1, by omega⟩ : Fin 6), (⟨k, by omega⟩ : Fin 6)) ∈ A ×ˢ B :=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      have hAB_card := card_prod_erase_le hk1 hk5
      have hrhs_ub : ∑ i ∈ A, ∑ j ∈ B, fPot6 (y t j - y t i) ≤
          -(15 : ℝ) * (85 : ℝ) ^ (-8 : ℝ) + 8 * f_max := by
        rw [← Finset.sum_product', ← Finset.add_sum_erase (A ×ˢ B) _ hp0_mem]
        have hrest : ∑ p ∈ (A ×ˢ B).erase (⟨k - 1, by omega⟩, ⟨k, by omega⟩),
            fPot6 (y t p.2 - y t p.1) ≤ 8 * f_max := by
          calc ∑ p ∈ (A ×ˢ B).erase _, fPot6 (y t p.2 - y t p.1)
              ≤ ∑ _p ∈ (A ×ˢ B).erase _, f_max := Finset.sum_le_sum fun p hp ↦ fPot6_le
                (sub_pos.mpr (hy_ord t ht.le (Fin.lt_def.mpr (by
                  have hm := Finset.mem_product.mp (Finset.mem_of_mem_erase hp)
                  have := (Finset.mem_filter.mp hm.1).2
                  have := (Finset.mem_filter.mp hm.2).2; omega))))
            _ = (((A ×ˢ B).erase _).card : ℝ) * f_max := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 8 * f_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hAB_card) hf_max_pos.le
        linarith
      have hlhs_lb : (0 : ℝ) < (6 - (k : ℝ)) * g3 + 6 * ∑ i ∈ A, y' t i := by
        have hsum_lb : -(k : ℝ) * ε ≤ ∑ i ∈ A, y' t i := by
          have h1 : ∑ i ∈ A, (-ε) ≤ ∑ i ∈ A, y' t i :=
            Finset.sum_le_sum fun i _ ↦ (abs_lt.mp (hy'_abs i)).1.le
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hk_le : (A.card : ℝ) ≤ k := by exact_mod_cast hA_card
          nlinarith
        have hk5' : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
        have hpos_coef : 0 < (6 - (k : ℝ)) * (99 / 300 : ℝ) - 6 * (k : ℝ) * (1 / 200 : ℝ) := by
          linarith
        have hmul_pos := mul_pos hpos_coef hf_max_pos
        dsimp [ε, g3] at hsum_lb ⊢; linarith
      have hnum : -(15 : ℝ) * (85 : ℝ) ^ (-8 : ℝ) + 8 * f_max < 0 := by
        rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; dsimp [f_max]; norm_num
      have hcut_k := hcut k hk1 hk5
      change (6 - (k : ℝ)) * g3 + 6 * ∑ i ∈ A, y' t i =
        ∑ i ∈ A, ∑ j ∈ B, fPot6 (y t j - y t i) at hcut_k
      linarith
    have hy_step : ∀ (j : ℕ) (hj : j ≤ 5), (j : ℝ) * 85 ≤ y t ⟨j, by omega⟩ - y t 0 := by
      intro j hj; induction j with
      | zero => simp
      | succ j ih =>
        have hg := hgap_gt (j + 1) (by omega) hj; have ih' := ih (by omega)
        have heq_idx : (⟨j + 1 - 1, by omega⟩ : Fin 6) = ⟨j, by omega⟩ := Fin.ext (by simp)
        rw [heq_idx] at hg
        have heq : y t ⟨j + 1, by omega⟩ - y t 0 =
            (y t ⟨j + 1, by omega⟩ - y t ⟨j, by omega⟩) + (y t ⟨j, by omega⟩ - y t 0) := by
          ring
        push_cast; linarith
    have hy_step' : ∀ j : Fin 6, ((j : ℕ) : ℝ) * 85 ≤ y t j - y t 0 := fun j ↦ by
      simpa using hy_step j.1 (Nat.lt_succ_iff.mp j.isLt)
    have h1 := hcut 1 le_rfl (by norm_num)
    let A1 := Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < 1)
    let B1 := Finset.univ.filter (fun j : Fin 6 ↦ 1 ≤ (j : ℕ))
    have hA1 : A1 = {0} := by ext i; fin_cases i <;> simp [A1]
    have hB1 : B1 = {1, 2, 3, 4, 5} := by ext j; fin_cases j <;> simp [B1]
    have hrhs_B : ∑ i ∈ A1, ∑ j ∈ B1, fPot6 (y t j - y t i) ≤
        f_max + (170 : ℝ) ^ (-7 : ℝ) + (255 : ℝ) ^ (-7 : ℝ) + (340 : ℝ) ^ (-7 : ℝ) +
        (425 : ℝ) ^ (-7 : ℝ) := by
      rw [hA1, Finset.sum_singleton, hB1]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton]
      have hf1 : fPot6 (y t 1 - y t 0) ≤ f_max :=
        fPot6_le (sub_pos.mpr (hy_ord t ht.le (by decide)))
      have hfb : ∀ j : Fin 6, ∀ c : ℝ, 0 < c → c ≤ y t j - y t 0 →
          fPot6 (y t j - y t 0) ≤ c ^ (-7 : ℝ) := fun j c hc hge ↦ by
        have hr_pos := hc.trans_le hge
        have h1' : (y t j - y t 0) ^ (-7 : ℝ) ≤ c ^ (-7 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hc hge (by norm_num)
        have h2' : 0 ≤ 100 * (y t j - y t 0) ^ (-8 : ℝ) := by positivity
        dsimp [fPot6]; linarith
      have hb2 := hfb 2 170 (by norm_num) (by have h := hy_step' 2; norm_num at h; exact h)
      have hb3 := hfb 3 255 (by norm_num) (by have h := hy_step' 3; norm_num at h; exact h)
      have hb4 := hfb 4 340 (by norm_num) (by have h := hy_step' 4; norm_num at h; exact h)
      have hb5 := hfb 5 425 (by norm_num) (by have h := hy_step' 5; norm_num at h; exact h)
      linarith
    have hlhs_B : (162 / 100 : ℝ) * f_max < (6 - (1 : ℝ)) * g3 + 6 * ∑ i ∈ A1, y' t i := by
      rw [hA1, Finset.sum_singleton]
      have hy0 := (abs_lt.mp (hy'_abs 0)).1
      dsimp [ε, g3] at hy0 ⊢; linarith
    have hnum_B : f_max + (170 : ℝ) ^ (-7 : ℝ) + (255 : ℝ) ^ (-7 : ℝ) + (340 : ℝ) ^ (-7 : ℝ) +
        (425 : ℝ) ^ (-7 : ℝ) < (162 / 100 : ℝ) * f_max := by
      rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      dsimp [f_max]; norm_num
    have h1' : (6 - (1 : ℝ)) * g3 + 6 * ∑ i ∈ A1, y' t i =
        ∑ i ∈ A1, ∑ j ∈ B1, fPot6 (y t j - y t i) := by
      simpa only [Nat.cast_one, A1, B1] using h1
    have hcontra : (162 / 100 : ℝ) * f_max < (162 / 100 : ℝ) * f_max :=
      calc (162 / 100 : ℝ) * f_max < (6 - (1 : ℝ)) * g3 + 6 * ∑ i ∈ A1, y' t i := hlhs_B
        _ = ∑ i ∈ A1, ∑ j ∈ B1, fPot6 (y t j - y t i) := h1'
        _ ≤ f_max + (170 : ℝ) ^ (-7 : ℝ) + (255 : ℝ) ^ (-7 : ℝ) + (340 : ℝ) ^ (-7 : ℝ) +
            (425 : ℝ) ^ (-7 : ℝ) := hrhs_B
        _ < (162 / 100 : ℝ) * f_max := hnum_B
    exact lt_irrefl _ hcontra
  have hy_bd : ∀ t ≥ 0, ∀ i : Fin 6, |y t i| ≤ δ_inf := fun t ht i ↦ by
    have heq : y t i = (1 / 6 : ℝ) * ∑ k : Fin 6, (x1d t i - x1d t k) := by
      dsimp [y]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num)]
    have hsum_le : ∑ k : Fin 6, |x1d t i - x1d t k| ≤ 6 * δ_inf := by
      calc ∑ k : Fin 6, |x1d t i - x1d t k| ≤ ∑ _k : Fin 6, δ_inf := Finset.sum_le_sum fun k _ ↦ by
            rw [← abs_sub_comm, ← hx_eq_1d]; exact (norm_le_maxDist (X t) k i).trans (hmax_bd t ht)
        _ = 6 * δ_inf := by simp
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le)
      (by norm_num)).trans_eq (by ring)
  let U_min : ℝ := -(15 / 36 : ℝ) * δ₁ ^ (-6 : ℝ) - 6 * g3 * δ_inf
  have hU_lb : ∀ t ≥ 0, U_min ≤ U t := fun t ht ↦ by
    have h1 : -(15 / 6 : ℝ) * δ₁ ^ (-6 : ℝ) ≤ ∑ p ∈ upperPairs 6, gPot6 (y t p.2 - y t p.1) := by
      have hterm : ∀ p ∈ upperPairs 6, -(1 / 6 : ℝ) * δ₁ ^ (-6 : ℝ) ≤ gPot6 (y t p.2 - y t p.1) :=
        fun p hp ↦ by
          have hpne := (mem_upperPairs.mp hp).ne
          have hge : δ₁ ≤ y t p.2 - y t p.1 := by
            have hmin_t := hmin_bd t ht
            rw [hy_diff_eq, ← abs_of_pos (sub_pos.mpr (hx1d_ord t ht (mem_upperPairs.mp hp))),
              ← hx_eq_1d]
            exact hmin_t.trans (minDist_le_norm (X t) hpne.symm)
          have hpow : (y t p.2 - y t p.1) ^ (-6 : ℝ) ≤ δ₁ ^ (-6 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hδ₁ hge (by norm_num)
          have hnn : 0 ≤ (100 / 7 : ℝ) * (y t p.2 - y t p.1) ^ (-7 : ℝ) :=
            mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ₁.trans_le hge).le _)
          dsimp [gPot6]; linarith
      calc -(15 / 6 : ℝ) * δ₁ ^ (-6 : ℝ) = ∑ _p ∈ upperPairs 6, (-(1 / 6 : ℝ) * δ₁ ^ (-6 : ℝ)) := by
            rw [Finset.sum_const, card_upperPairs 6, numPairs_def]; norm_num; ring
        _ ≤ ∑ p ∈ upperPairs 6, gPot6 (y t p.2 - y t p.1) := Finset.sum_le_sum hterm
    have h2 : ∑ i : Fin 6, (w1d i - wbar) * y t i ≤ 6 * g3 * δ_inf := by
      have hterm : ∀ i : Fin 6, (w1d i - wbar) * y t i ≤ g3 * δ_inf := fun i ↦ by
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        have hw_abs : |w1d i - wbar| ≤ g3 := by
          fin_cases i <;> simp [w1d, wbar, abs_of_pos hg3_pos] <;> linarith
        exact mul_le_mul hw_abs (hy_bd t ht i) (abs_nonneg _) hg3_pos.le
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp; ring)
    have h1' : -(15 / 36 : ℝ) * δ₁ ^ (-6 : ℝ) ≤
        (1 / 6 : ℝ) * ∑ p ∈ upperPairs 6, gPot6 (y t p.2 - y t p.1) := by linarith
    exact sub_le_sub h1' h2
  let T : ℝ := max 1 ((U 0 - U_min + 1) / ε ^ 2)
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  let Φ : ℝ → ℝ := fun t ↦ U t + ε ^ 2 * t
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    (hU_cont.mono Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id)
  have hΦ_d : ∀ s ∈ Ioo 0 T, HasDerivAt Φ (-(∑ i : Fin 6, (y' s i) ^ 2) + ε ^ 2) s := fun s hs ↦
    (hU_deriv s hs.1).fun_add
      (((hasDerivAt_id' s).const_mul (ε ^ 2)).congr_deriv (by ring : ε ^ 2 * 1 = ε ^ 2))
  have hΦ_anti : AntitoneOn Φ (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hΦ_cont
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hΦ_d s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hΦ_d s hs).deriv]; linarith [hy'_lb s hs.1])
  have hΦ_le := hΦ_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  have hU_le : U T + ε ^ 2 * T ≤ U 0 := by simpa [Φ] using hΦ_le
  have hT_mul : U 0 - U_min + 1 ≤ ε ^ 2 * T := by
    rw [← div_le_iff₀' (sq_pos_of_pos hε_pos)]; exact le_max_right _ _
  linarith [hU_lb T hT_pos.le]

/-- **Erratum counterexample to Theorem 2.1 without zero mean natural velocity
(`SIR.tex` lines 340–348)**: for `N = 2`, `d = 1`, `J = 0`, `α = 1`, `β = 2`,
`γ = 0`, `κ = 1`, `w_i = e₀` (`∑ w_i = 2 e₀ ≠ 0`), `ν ≡ 0`, `X₀ = (0, 100 e₀)`, `Θ₀ = (0, 1)`, all
stated hypotheses of Theorem 2.1 (`(ℱ1)` since `velDiam = 0 < gamma1`, `0 < phaseDiam Θ₀ < π`,
`freqDiam = 0`) hold, yet `∑ i, X t i = 100 e₀ + (2 t) • e₀` diverges. -/
theorem counterexample_theorem_2_1_nonzero_mean_vel :
    ∃ (X₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (Θ₀ : Fin 2 → ℝ)
      (X : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (Θ : ℝ → Fin 2 → ℝ),
      let w : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
      let ν : Fin 2 → ℝ := fun _ ↦ 0
      let S := kuramotoSwarmalatorCoupling (le_rfl : 2 ≤ 2) 1 2 0 1 0 le_rfl one_lt_two
        (by norm_num) w ν
      S.α = 1 ∧ S.velDiam < S.gamma1 ∧ 0 < S.κ ∧ S.freqDiam = 0 ∧
      0 < phaseDiam Θ₀ ∧ phaseDiam Θ₀ < Real.pi ∧
      IsSwarmalatorSolution S X₀ Θ₀ X Θ ∧
      ¬ ∃ X_inf : Fin 2 → EuclideanSpace ℝ (Fin 1), Tendsto X atTop (𝓝 X_inf) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let w : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let ν : Fin 2 → ℝ := fun _ ↦ 0
  let S := kuramotoSwarmalatorCoupling (le_rfl : 2 ≤ 2) 1 2 0 1 0 le_rfl one_lt_two
    (by norm_num) w ν
  let X₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then 0 else (100 : ℝ) • e₀
  let Θ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hX₀_min : 0 < minDist X₀ := by
    rw [minDist_pos_iff (le_rfl : 2 ≤ 2), isNoncollisional_iff]
    intro i j hij heq; fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
      simp [X₀, e₀] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
      simp [X₀, e₀] at h0
    · exact hij rfl
  obtain ⟨X, Θ, hSol, _⟩ := proposition_2_2 S hX₀_min Θ₀
  have hvel : S.velDiam = 0 := by
    rw [SwarmalatorCoupling.velDiam_def]
    refine le_antisymm ?_ (maxDist_nonneg S.w)
    rw [maxDist_eq_sup' S.hN]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [kuramotoSwarmalatorCoupling_w]; simp [w]
  have hfreq : S.freqDiam = 0 := by
    rw [SwarmalatorCoupling.freqDiam_def, phaseDiam_eq_zero_iff]
    intro i j; dsimp [S]; rw [kuramotoSwarmalatorCoupling_ν]
  have hΘ₀_eq : phaseDiam Θ₀ = 1 := by
    refine le_antisymm ?_ ?_
    · have hne : (Finset.univ : Finset (Fin 2 × Fin 2)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
      simp only [phaseDiam_def, hne, ↓reduceDIte, Finset.sup'_le_iff]
      intro ⟨a, b⟩ _; fin_cases a <;> fin_cases b <;> norm_num [Θ₀]
    · simpa [Θ₀] using abs_sub_le_phaseDiam Θ₀ 1 0
  refine ⟨X₀, Θ₀, X, Θ, kuramotoSwarmalatorCoupling_α _ _ _ _ _ _ _ _ _ _ _,
    hvel.symm ▸ S.gamma1_pos, by dsimp [S]; rw [kuramotoSwarmalatorCoupling_κ]; exact one_pos,
    hfreq, by rw [hΘ₀_eq]; exact one_pos, by rw [hΘ₀_eq]; linarith [Real.two_le_pi], hSol, ?_⟩
  rintro ⟨X_inf, hlim⟩
  have hsum_t : ∀ t ≥ 0, (∑ i : Fin 2, X t i) = (∑ i : Fin 2, X₀ i) + (2 * t) • e₀ := fun t ht ↦ by
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ (∑ i : Fin 2, X s i) - (2 * s) • e₀
    have hg_d : ∀ s ∈ Icc 0 t, HasDerivWithinAt g 0 (Icc 0 t) s := fun s hs ↦ by
      have hX_s : HasDerivWithinAt (fun τ ↦ ∑ i : Fin 2, X τ i)
          (∑ i : Fin 2, swarmPosDeriv S (X s) (Θ s) i) (Icc 0 t) s :=
        HasDerivWithinAt.fun_sum fun i _ ↦ (hSol.hasDerivWithinAt_X hs.1 i).mono Icc_subset_Ici_self
      have hlin : HasDerivWithinAt (fun τ ↦ (2 * τ) • e₀) ((2 : ℝ) • e₀) (Icc 0 t) s := by
        have hd : HasDerivAt (fun τ : ℝ ↦ (2 * τ) • e₀) ((2 : ℝ) • e₀) s := by
          simpa using ((hasDerivAt_id s).const_mul 2).smul_const e₀
        exact hd.hasDerivWithinAt
      refine (hX_s.sub hlin).congr_deriv ?_
      rw [sum_swarmPosDeriv S (X s) (Θ s)]
      dsimp [S]; simp_rw [kuramotoSwarmalatorCoupling_w]
      simp [w, two_smul]
    have hconst := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hg_d ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    have hg0 : g 0 = ∑ i : Fin 2, X₀ i := by simp [g, hSol.X_zero]
    rw [← hg0, hconst]; dsimp [g]; abel
  have hsum_lim : Tendsto (fun t ↦ (∑ i : Fin 2, X t i).ofLp 0) atTop
      (𝓝 ((∑ i : Fin 2, X_inf i).ofLp 0)) := by
    have hsum_c : Continuous (fun z : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ ∑ i : Fin 2, z i) := by
      have h01 : Continuous (fun z : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ z 0 + z 1) :=
        (continuous_apply (0 : Fin 2)).add (continuous_apply 1)
      simpa only [Fin.sum_univ_two] using h01
    have hc : Continuous (fun z : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (∑ i : Fin 2, z i).ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp hsum_c
    exact (hc.tendsto X_inf).comp hlim
  have hdiv : Tendsto (fun t : ℝ ↦ 100 + 2 * t) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop zero_lt_two)
  have heq_coord : ∀ᶠ t in atTop, (∑ i : Fin 2, X t i).ofLp 0 = 100 + 2 * t :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [hsum_t t ht]; simp [X₀, e₀, Fin.sum_univ_two]
  exact not_tendsto_atTop_of_tendsto_nhds (hsum_lim.congr' heq_coord) hdiv

end Papers.arxiv_2110_15539
