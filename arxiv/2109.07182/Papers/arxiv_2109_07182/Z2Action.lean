module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Transformations and $\mathbb{Z}_2 \times \mathbb{Z}_2$-Action Invariance

This module establishes the properties of the three polynomial transformations used throughout the
paper (`scalePoly`, `negateCoeffs`, `recipPoly`), proves compatibility and realizability
invariance under the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action (`\label{defiZaction}`), and
provides shared root-factorization and local barrier lemmas.

## Main declarations

- `scalePoly`: positive scaling $x \mapsto h^{-d} P(hx)$ preserving sign patterns and root counts.
- `negateCoeffs`: involution $Q_d(x) \mapsto (-1)^d Q_d(-x)$ and `realizes_negateCoeffs`.
- `recipPoly`: reciprocal involution $Q_d(x) \mapsto x^d Q_d(1/x) / Q_d(0)$ and
  `realizes_recipPoly`.
- `isCompatible_z2ActionCouple_iff`, `isRealizable_z2ActionCouple_iff`: equivariance of
  Descartes compatibility and realizability on every orbit of the
  $\mathbb{Z}_2 \times \mathbb{Z}_2$-action (`\label{defiZaction}`).
- `nonreal_card_eq_sub_roots_card`, `two_le_rootMultiplicity_of_nonneg`,
  `simple_root_sign_change`, `prod_X_add_C_*`, `prod_X_sub_C_dvd_of_isRoot`: shared helpers.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Section 2 (`\label{defiZaction}`, lines 396–414) and Section 3 (`\label{secprtmbasic}`,
  lines 554–583, 633–634).

## Formalization notes

None.
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Shared polynomial product and root-multiplicity helpers -/

theorem prod_X_add_C_monic {n : ℕ} (β : Fin n → ℝ) :
    (∏ j : Fin n, (X + C (β j))).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem prod_X_add_C_natDegree {n : ℕ} (β : Fin n → ℝ) :
    (∏ j : Fin n, (X + C (β j))).natDegree = n := by
  rw [natDegree_prod _ _ fun _ _ ↦ X_add_C_ne_zero _]
  rw [Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_add_C _]
  simp

private lemma coeff_X_mul_eq (P : ℝ[X]) (k : ℕ) :
    (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  rcases k with _ | k <;> simp

theorem prod_X_add_C_coeff_pos {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ j : Fin n, 0 < β j) :
    ∀ k ≤ n, 0 < (∏ j : Fin n, (X + C (β j))).coeff k := by
  have haux : ∀ (s : Finset (Fin n)) (k : ℕ), k ≤ s.card →
      0 < (∏ j ∈ s, (X + C (β j))).coeff k := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro k hk
      simp only [Finset.card_empty, Nat.le_zero] at hk
      subst hk
      simp
    | @insert j s hj ih =>
      intro k hk
      rw [Finset.prod_insert hj]
      set P := ∏ i ∈ s, (X + C (β i))
      have hr : 0 < β j := hβ j
      have hcoeff : ((X + C (β j)) * P).coeff k =
          (if k = 0 then 0 else P.coeff (k - 1)) + β j * P.coeff k := by
        rw [add_mul, coeff_add, coeff_X_mul_eq, coeff_C_mul]
      rw [hcoeff]
      rw [Finset.card_insert_of_notMem hj] at hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [↓reduceIte, zero_add]
        exact mul_pos hr (ih 0 (Nat.zero_le _))
      · simp only [hk0, ↓reduceIte]
        have h1 : 0 < P.coeff (k - 1) := ih (k - 1) (by omega)
        have h2 : 0 ≤ β j * P.coeff k := by
          by_cases hks : k ≤ s.card
          · exact (mul_pos hr (ih k hks)).le
          · have hdegP : P.natDegree ≤ s.card := by
              calc P.natDegree ≤ ∑ i ∈ s, (X + C (β i)).natDegree := natDegree_prod_le _ _
                _ = s.card := by
                    rw [Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_add_C _]
                    simp
            rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        linarith
  intro k hk
  simpa using haux Finset.univ k (by simpa using hk)

theorem prod_X_sub_C_dvd_of_isRoot {P : ℝ[X]} (S : Finset ℝ)
    (hS : ∀ r ∈ S, P.IsRoot r) :
    (∏ r ∈ S, (X - C r)) ∣ P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert r S hr ih =>
    rw [Finset.prod_insert hr]
    have hdvd1 : X - C r ∣ P := Polynomial.dvd_iff_isRoot.mpr (hS r (Finset.mem_insert_self r S))
    have hdvd2 : (∏ s ∈ S, (X - C s)) ∣ P :=
      ih fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
    have hcop : IsCoprime (X - C r) (∏ s ∈ S, (X - C s)) := by
      refine IsCoprime.prod_right fun s hs ↦ ?_
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      exact IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ hr (h ▸ hs))
    exact hcop.mul_dvd hdvd1 hdvd2

theorem monic_add_of_natDegree_lt {d : ℕ} {P Q : ℝ[X]} (hP : P.Monic)
    (hdegP : P.natDegree = d) (hdegQ : Q.natDegree < d) :
    (P + Q).Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  · rw [coeff_add, coeff_eq_zero_of_natDegree_lt hdegQ, add_zero, ← hdegP, ← leadingCoeff,
      hP.leadingCoeff]

theorem two_le_rootMultiplicity_of_nonneg {P : ℝ[X]} (hP : P ≠ 0) {x₀ r : ℝ} (hr : 0 < r)
    (hx₀ : P.eval x₀ = 0) (hnonneg : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), 0 ≤ P.eval x) :
    2 ≤ P.rootMultiplicity x₀ := by
  by_contra hlt
  have hm_pos : 1 ≤ P.rootMultiplicity x₀ := (Polynomial.rootMultiplicity_pos hP).mpr hx₀
  rcases Polynomial.dvd_iff_isRoot.mpr hx₀ with ⟨S, hS⟩
  have hSx₀ : S.eval x₀ ≠ 0 := by
    intro hS0
    rcases Polynomial.dvd_iff_isRoot.mpr hS0 with ⟨T, hT⟩
    have hge2 : 2 ≤ P.rootMultiplicity x₀ :=
      (Polynomial.le_rootMultiplicity_iff hP).mpr ⟨T, by rw [hS, hT]; ring⟩
    omega
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp S.continuous.continuousAt
    (|S.eval x₀| / 2) (half_pos (abs_pos.mpr hSx₀))
  let ε := min (r / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (half_pos hδ_pos)
  rcases lt_trichotomy (S.eval x₀) 0 with hSn | h0 | hSp
  · have hmem : x₀ + ε ∈ Ioo (x₀ - r) (x₀ + r) :=
      ⟨by linarith [min_le_left (r / 2) (δ / 2)], by linarith [min_le_left (r / 2) (δ / 2)]⟩
    have hdist : dist (x₀ + ε) x₀ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
      linarith [min_le_right (r / 2) (δ / 2)]
    have h1 := hδ_lt hdist
    rw [Real.dist_eq, abs_of_neg hSn, abs_lt] at h1
    have hP_neg : P.eval (x₀ + ε) < 0 := by
      rw [hS, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left]
      exact mul_neg_of_pos_of_neg hε_pos (by linarith)
    linarith [hnonneg (x₀ + ε) hmem]
  · exact hSx₀ h0
  · have hmem : x₀ - ε ∈ Ioo (x₀ - r) (x₀ + r) :=
      ⟨by linarith [min_le_left (r / 2) (δ / 2)], by linarith [min_le_left (r / 2) (δ / 2)]⟩
    have hdist : dist (x₀ - ε) x₀ < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
      linarith [min_le_right (r / 2) (δ / 2)]
    have h1 := hδ_lt hdist
    rw [Real.dist_eq, abs_of_pos hSp, abs_lt] at h1
    have hP_neg : P.eval (x₀ - ε) < 0 := by
      rw [hS, eval_mul, eval_sub, eval_X, eval_C, sub_sub_cancel_left]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) (by linarith)
    linarith [hnonneg (x₀ - ε) hmem]

theorem simple_root_sign_change {P : ℝ[X]} (hP : P ≠ 0) {x₀ : ℝ}
    (hx₀ : P.eval x₀ = 0) (hsimple : P.rootMultiplicity x₀ ≤ 1) {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ r > 0, r < r_max ∧ P.eval (x₀ - r) * P.eval (x₀ + r) < 0 := by
  rcases Polynomial.dvd_iff_isRoot.mpr hx₀ with ⟨S, hS⟩
  have hS_ne : S.eval x₀ ≠ 0 := by
    intro hS0
    rcases Polynomial.dvd_iff_isRoot.mpr hS0 with ⟨T, hT⟩
    have hge2 : 2 ≤ P.rootMultiplicity x₀ :=
      (Polynomial.le_rootMultiplicity_iff hP).mpr ⟨T, by rw [hS, hT]; ring⟩
    omega
  obtain ⟨δ_S, hδ_S_pos, hδ_S_lt⟩ := Metric.continuousAt_iff.mp S.continuous.continuousAt
    (|S.eval x₀| / 2) (half_pos (abs_pos.mpr hS_ne))
  let r := min (r_max / 2) (δ_S / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr_max) (half_pos hδ_S_pos)
  refine ⟨r, hr_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_max), ?_⟩
  have hS_same : 0 < S.eval (x₀ - r) * S.eval (x₀ + r) := by
    have hd1 : dist (x₀ - r) x₀ < δ_S := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
      linarith [min_le_right (r_max / 2) (δ_S / 2)]
    have hd2 : dist (x₀ + r) x₀ < δ_S := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
      linarith [min_le_right (r_max / 2) (δ_S / 2)]
    have h1 := hδ_S_lt hd1
    have h2 := hδ_S_lt hd2
    rw [Real.dist_eq, abs_lt] at h1 h2
    rcases lt_trichotomy (S.eval x₀) 0 with hSn | h0 | hSp
    · rw [abs_of_neg hSn] at h1 h2
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact False.elim (hS_ne h0)
    · rw [abs_of_pos hSp] at h1 h2
      exact mul_pos (by linarith) (by linarith)
  have hsub : P.eval (x₀ - r) = (-r) * S.eval (x₀ - r) := by
    rw [hS, eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hadd : P.eval (x₀ + r) = r * S.eval (x₀ + r) := by
    rw [hS, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [hsub, hadd]
  have hprod : (-r) * S.eval (x₀ - r) * (r * S.eval (x₀ + r)) =
      -(r ^ 2 * (S.eval (x₀ - r) * S.eval (x₀ + r))) := by ring
  rw [hprod]
  exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hr_pos) hS_same)

private lemma multiset_card_filter_add_not {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : p a
    · simp only [Multiset.filter_cons_of_pos, Multiset.filter_cons_of_neg, ha, not_true_eq_false,
        not_false_eq_true, Multiset.card_cons]
      omega
    · simp only [Multiset.filter_cons_of_pos, Multiset.filter_cons_of_neg, ha, not_false_eq_true,
        Multiset.card_cons]
      omega

theorem nonreal_card_eq_sub_roots_card {P : ℝ[X]} (hP : P ≠ 0) {d : ℕ}
    (hdeg : P.natDegree = d) :
    P.roots.card + ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card = d := by
  have hPc_ne : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP
  have hsplit : Splits (P.map (algebraMap ℝ ℂ)) := IsAlgClosed.splits _
  have htot : (P.map (algebraMap ℝ ℂ)).roots.card = d := by
    rw [hsplit.natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) P, hdeg]
  have hreal_part : ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ ¬ z.im ≠ 0).card =
      P.roots.card := by
    have hbij : (P.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ ¬ z.im ≠ 0) =
        P.roots.map (algebraMap ℝ ℂ) := by
      rw [Multiset.ext]
      intro z
      by_cases him : z.im = 0
      · obtain ⟨r, rfl⟩ : ∃ r : ℝ, algebraMap ℝ ℂ r = z := ⟨z.re, Complex.ext rfl him.symm⟩
        rw [Multiset.count_filter_of_pos (p := fun w : ℂ ↦ ¬ w.im ≠ 0) (by simp),
          Multiset.count_map_eq_count' (algebraMap ℝ ℂ) P.roots (RingHom.injective _) r,
          count_roots, count_roots]
        refine le_antisymm ?_ ?_
        · rw [Polynomial.rootMultiplicity_le_iff hPc_ne]
          intro hdvd
          have hmon : ((X - C r) ^ (P.rootMultiplicity r + 1)).Monic := (monic_X_sub_C r).pow _
          have h1 : ((X - C r) ^ (P.rootMultiplicity r + 1)).map (algebraMap ℝ ℂ) ∣
              P.map (algebraMap ℝ ℂ) := by simpa using hdvd
          have h2 := (Polynomial.map_dvd_map (algebraMap ℝ ℂ) (RingHom.injective _) hmon).mp h1
          exact (Polynomial.rootMultiplicity_le_iff hP _ _).mp le_rfl h2
        · have hdvd := Polynomial.map_dvd (algebraMap ℝ ℂ) (pow_rootMultiplicity_dvd P r)
          simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C] at hdvd
          exact (Polynomial.le_rootMultiplicity_iff hPc_ne).mpr hdvd
      · rw [Multiset.count_filter_of_neg (p := fun w : ℂ ↦ ¬ w.im ≠ 0) (by simp [him])]
        symm
        rw [Multiset.count_eq_zero]
        intro hz
        rcases Multiset.mem_map.mp hz with ⟨r, _, rfl⟩
        exact him (Complex.ofReal_im r)
    rw [hbij, Multiset.card_map]
  have hsum := multiset_card_filter_add_not (P.map (algebraMap ℝ ℂ)).roots (fun z : ℂ ↦ z.im ≠ 0)
  omega

/-! ### Positive scaling transformation $x \mapsto h^{-d} P(hx)$ -/

/-- The monic rescaled polynomial $h^{-d} P(h X)$. -/
@[expose]
noncomputable def scalePoly (d : ℕ) (h : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (h⁻¹ ^ d) * P.comp (C h * X)

private lemma coeff_comp_C_mul_X (P : ℝ[X]) (h : ℝ) (k : ℕ) :
    (P.comp (C h * X)).coeff k = h ^ k * P.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ b : ℕ, (C (P.coeff b) * (C h * X) ^ b).coeff k =
      if b = k then h ^ b * P.coeff b else 0 := by
    intro b
    have hmul : C (P.coeff b) * (C h * X) ^ b = C (P.coeff b * h ^ b) * X ^ b := by
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    rw [hmul, coeff_C_mul, coeff_X_pow]
    split_ifs with hkb hbk
    · subst hbk; ring
    · omega
    · omega
    · simp
  simp_rw [hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hmem; exact False.elim (hmem hk)
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hk; simp [hk]
    · intro b hb; have hbk : b ≠ k := fun h ↦ hk (h ▸ hb); simp [hbk]

theorem coeff_scalePoly (d : ℕ) (h : ℝ) (P : ℝ[X]) (k : ℕ) :
    (scalePoly d h P).coeff k = h⁻¹ ^ d * (h ^ k * P.coeff k) := by
  rw [scalePoly, coeff_C_mul, coeff_comp_C_mul_X]

theorem natDegree_scalePoly {d : ℕ} {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = d) :
    (scalePoly d h P).natDegree = d := by
  have hcoeff_d : (scalePoly d h P).coeff d = 1 := by
    rw [coeff_scalePoly, ← hdeg, ← leadingCoeff, hmon.leadingCoeff, mul_one, ← mul_pow,
      inv_mul_cancel₀ hh, one_pow]
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_scalePoly, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [hcoeff_d]
    exact one_ne_zero

theorem monic_scalePoly {d : ℕ} {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = d) :
    (scalePoly d h P).Monic := by
  rw [Monic, leadingCoeff, natDegree_scalePoly hh hmon hdeg, coeff_scalePoly, ← hdeg,
    ← leadingCoeff, hmon.leadingCoeff, mul_one, ← mul_pow, inv_mul_cancel₀ hh, one_pow]

theorem eval_scalePoly (d : ℕ) (h : ℝ) (P : ℝ[X]) (x : ℝ) :
    (scalePoly d h P).eval x = h⁻¹ ^ d * P.eval (h * x) := by
  simp [scalePoly, eval_comp]

theorem hasSignPattern_scalePoly {d : ℕ} {h : ℝ} (hh : 0 < h) {a : Fin d → ℝ}
    {σ : SignPattern d} (ha : HasSignPattern a σ) :
    HasSignPattern (coeffsOf d (scalePoly d h (polyOf a))) σ := by
  rw [hasSignPattern_iff] at ha ⊢
  intro j
  rw [coeffsOf_apply, coeff_scalePoly, coeff_polyOf_of_lt a j.2]
  have hpos : 0 < h⁻¹ ^ d * h ^ (j : ℕ) :=
    mul_pos (pow_pos (inv_pos.mpr hh) d) (pow_pos hh (j : ℕ))
  have hmul_eq : h⁻¹ ^ d * (h ^ (j : ℕ) * a j) = (h⁻¹ ^ d * h ^ (j : ℕ)) * a j := by ring
  rw [hmul_eq]
  refine ⟨mul_ne_zero hpos.ne' (ha j).1, ?_⟩
  have hdec_eq : decide (0 < (h⁻¹ ^ d * h ^ (j : ℕ)) * a j) = decide (0 < a j) := by
    rw [decide_eq_decide]; exact mul_pos_iff_of_pos_left hpos
  rw [hdec_eq]
  exact (ha j).2

/-! ### Negation involution $Q_d(x) \mapsto (-1)^d Q_d(-x)$ -/

/-- Coefficient-level negation involution $a_j \mapsto (-1)^{d - j} a_j$ corresponding to
$Q_d(x) \mapsto (-1)^d Q_d(-x)$. -/
@[expose]
noncomputable def negateCoeffs {d : ℕ} (a : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (-1 : ℝ) ^ (d - j.val) * a j

theorem polyOf_negateCoeffs {d : ℕ} (a : Fin d → ℝ) :
    polyOf (negateCoeffs a) = C ((-1 : ℝ) ^ d) * (polyOf a).comp (-X) := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_polyOf, eval_mul, eval_C, eval_comp, eval_neg, eval_X]
  dsimp [negateCoeffs]
  have hd_pow : (-1 : ℝ) ^ d * (-x) ^ d = x ^ d := by
    rw [neg_pow x d, ← mul_assoc, ← pow_add, ← two_mul]
    simp
  rw [mul_add, hd_pow, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow x j.val]
  have hpow : (-1 : ℝ) ^ d * ((-1 : ℝ) ^ j.val * x ^ j.val) =
      (-1 : ℝ) ^ (d - j.val) * x ^ j.val := by
    have h1 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ (d + j.val) := (pow_add _ _ _).symm
    have h2 : d + j.val = (d - j.val) + 2 * j.val := by omega
    have h3 : (-1 : ℝ) ^ (d + j.val) = (-1 : ℝ) ^ (d - j.val) := by
      rw [h2, pow_add, pow_mul]
      norm_num
    rw [← mul_assoc, h1, h3]
  calc (-1 : ℝ) ^ (d - j.val) * a j * x ^ j.val
      = a j * ((-1 : ℝ) ^ (d - j.val) * x ^ j.val) := by ring
    _ = a j * ((-1 : ℝ) ^ d * ((-1 : ℝ) ^ j.val * x ^ j.val)) := by rw [hpow]
    _ = (-1 : ℝ) ^ d * (a j * ((-1 : ℝ) ^ j.val * x ^ j.val)) := by ring

theorem hasSignPattern_negateCoeffs {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d}
    (ha : HasSignPattern a σ) :
    HasSignPattern (negateCoeffs a) (negateSignPattern σ) := by
  rw [hasSignPattern_iff] at ha ⊢
  intro j
  have hj_ne : a j ≠ 0 := (ha j).1
  have hj_dec : decide (0 < a j) = σ.signs j.castSucc := (ha j).2
  refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hj_ne, ?_⟩
  simp only [negateCoeffs, negateSignPattern_signs, Fin.val_castSucc]
  rcases Nat.even_or_odd (d - j.val) with hev | hodd
  · simp only [hev, ↓reduceIte, hev.neg_one_pow, one_mul, hj_dec]
  · have hnot : ¬ Even (d - j.val) := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte, hodd.neg_one_pow, neg_one_mul]
    rcases lt_trichotomy (a j) 0 with hjn | h0 | hjp
    · have hsf : σ.signs j.castSucc = false := by
        rw [← hj_dec]
        simp [not_lt.mpr hjn.le]
      simp [hsf, neg_pos.mpr hjn]
    · exact False.elim (hj_ne h0)
    · have hst : σ.signs j.castSucc = true := by
        rw [← hj_dec]
        simp [hjp]
      simp [hst, not_lt.mpr (neg_lt_zero.mpr hjp).le]

theorem isRoot_polyOf_negateCoeffs_iff {d : ℕ} (a : Fin d → ℝ) (x : ℝ) :
    (polyOf (negateCoeffs a)).IsRoot x ↔ (polyOf a).IsRoot (-x) := by
  rw [IsRoot, IsRoot, polyOf_negateCoeffs, eval_mul, eval_C, eval_comp, eval_neg, eval_X]
  simp [pow_ne_zero d (by norm_num : (-1 : ℝ) ≠ 0)]

private lemma multiset_count_neg_eq (s : Multiset ℝ) (r : ℝ) :
    Multiset.count r (s.map (fun x : ℝ ↦ -x)) = Multiset.count (-r) s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    congr 1
    by_cases h : r = -a
    · simp [h]
    · have h' : -r ≠ a := fun heq ↦ h (by linarith)
      simp [h, h']

theorem realizes_negateCoeffs {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} {pos neg : ℕ}
    (h : Realizes a σ pos neg) :
    Realizes (negateCoeffs a) (negateSignPattern σ) neg pos := by
  rw [realizes_iff] at h
  rcases h with ⟨hR3, hsign, hpos, hneg⟩
  rw [mem_R3_iff] at hR3
  have hsign' := hasSignPattern_negateCoeffs hsign
  have hne_all' : ∀ j : Fin d, negateCoeffs a j ≠ 0 :=
    fun j ↦ (hasSignPattern_iff.mp hsign' j).1
  have hcomp : polyOf (negateCoeffs a) = C ((-1 : ℝ) ^ d) * (polyOf a).comp (-X) :=
    polyOf_negateCoeffs a
  have hc_ne : ((-1 : ℝ) ^ d : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hroots_eq : (polyOf (negateCoeffs a)).roots = (polyOf a).roots.map (fun x ↦ -x) := by
    rw [hcomp, Polynomial.roots_C_mul _ hc_ne, Polynomial.roots_comp_neg_X]
  have hmult' : ∀ r : ℝ, (polyOf (negateCoeffs a)).rootMultiplicity r ≤ 1 := by
    intro r
    rw [← count_roots, hroots_eq, multiset_count_neg_eq, count_roots]
    exact hR3.1 (-r)
  have hpos' : posRoots (polyOf (negateCoeffs a)) = neg := by
    rw [posRoots_def, hroots_eq, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← hneg, negRoots_def]
    refine Multiset.countP_congr rfl fun x _ ↦ ?_
    simp
  have hneg' : negRoots (polyOf (negateCoeffs a)) = pos := by
    rw [negRoots_def, hroots_eq, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← hpos, posRoots_def]
    refine Multiset.countP_congr rfl fun x _ ↦ ?_
    simp
  exact realizes_iff.mpr ⟨mem_R3_iff.mpr ⟨hmult', hne_all'⟩, hsign', hpos', hneg'⟩

@[simp]
theorem signChanges_negateSignPattern {d : ℕ} (σ : SignPattern d) :
    (negateSignPattern σ).signChanges = σ.signPreservations := by
  rw [SignPattern.signChanges_def, SignPattern.signPreservations_def]
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  simp only [negateSignPattern_signs, Fin.val_castSucc, Fin.val_succ]
  have hiff : Even (d - j.val) ↔ ¬ Even (d - (j.val + 1)) := by
    have hsub : d - j.val = (d - (j.val + 1)) + 1 := by omega
    rw [hsub, Nat.even_add_one]
  by_cases hev : Even (d - (j.val + 1))
  · have hnot : ¬ Even (d - j.val) := by rwa [hiff, not_not]
    simp only [hev, hnot, ↓reduceIte]
    by_cases h1 : σ.signs j.castSucc <;> by_cases h2 : σ.signs j.succ <;> simp [h1, h2]
  · have hev' : Even (d - j.val) := hiff.mpr hev
    simp only [hev, hev', ↓reduceIte]
    by_cases h1 : σ.signs j.castSucc <;> by_cases h2 : σ.signs j.succ <;> simp [h1, h2]

@[simp]
theorem signPreservations_negateSignPattern {d : ℕ} (σ : SignPattern d) :
    (negateSignPattern σ).signPreservations = σ.signChanges := by
  have h1 := (negateSignPattern σ).signChanges_add_signPreservations
  have h2 := σ.signChanges_add_signPreservations
  rw [signChanges_negateSignPattern] at h1
  omega

theorem isCompatible_negateSignPattern_iff {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) :
    IsCompatible (negateSignPattern σ) neg pos ↔ IsCompatible σ pos neg := by
  simp only [isCompatible_iff, signChanges_negateSignPattern, signPreservations_negateSignPattern]
  tauto

/-! ### Reciprocal involution $Q_d(x) \mapsto x^d Q_d(1/x) / Q_d(0)$ -/

/-- The monic reciprocal polynomial $x^d P(1/x) / P(0)$ of degree $d$. -/
@[expose]
noncomputable def recipPoly (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C ((P.coeff 0)⁻¹ * P.coeff (d - k)) * X ^ k

theorem coeff_recipPoly (d : ℕ) (P : ℝ[X]) (k : ℕ) :
    (recipPoly d P).coeff k = if k ≤ d then (P.coeff 0)⁻¹ * P.coeff (d - k) else 0 := by
  rw [recipPoly, Polynomial.finsetSum_coeff]
  by_cases hkd : k ≤ d
  · rw [Finset.sum_eq_single k]
    · simp only [hkd, ↓reduceIte, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro b _ hbk
      simp only [coeff_C_mul, coeff_X_pow]
      split_ifs with hbk'
      · exact False.elim (hbk hbk'.symm)
      · rw [mul_zero]
    · intro hk_notMem
      exact False.elim (hk_notMem (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [hkd]
    · intro b hb
      have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp only [coeff_C_mul, coeff_X_pow]
      split_ifs with hbk'
      · omega
      · rw [mul_zero]

theorem natDegree_recipPoly {d : ℕ} {P : ℝ[X]} (h0 : P.coeff 0 ≠ 0) :
    (recipPoly d P).natDegree = d := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_recipPoly]; simp [show ¬ k ≤ d by omega]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_recipPoly]
    simp [inv_mul_cancel₀ h0]

theorem monic_recipPoly {d : ℕ} {P : ℝ[X]} (h0 : P.coeff 0 ≠ 0) :
    (recipPoly d P).Monic := by
  rw [Monic, leadingCoeff, natDegree_recipPoly h0, coeff_recipPoly]
  simp [inv_mul_cancel₀ h0]

theorem eval_recipPoly (d : ℕ) (P : ℝ[X]) (hdeg : P.natDegree = d) {x : ℝ} (hx : x ≠ 0) :
    (recipPoly d P).eval x = (P.coeff 0)⁻¹ * (x ^ d * P.eval x⁻¹) := by
  rw [recipPoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, hdeg, Finset.mul_sum,
    Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦ (P.coeff 0)⁻¹ * (x ^ d * (P.coeff k * x⁻¹ ^ k))) (d + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow]
  have hsub : d + 1 - 1 - k = d - k := by omega
  rw [hsub]
  have hpow : x ^ d * (x ^ (d - k))⁻¹ = x ^ k := by
    rw [← pow_sub₀ x hx (by omega)]
    congr 1
    omega
  calc (P.coeff 0)⁻¹ * P.coeff (d - k) * x ^ k
      = (P.coeff 0)⁻¹ * (P.coeff (d - k) * (x ^ d * (x ^ (d - k))⁻¹)) := by rw [hpow]; ring
    _ = (P.coeff 0)⁻¹ * (x ^ d * (P.coeff (d - k) * (x ^ (d - k))⁻¹)) := by ring

theorem eval_recipPoly_complex (d : ℕ) (P : ℝ[X]) (hdeg : P.natDegree = d) {z : ℂ}
    (hz : z ≠ 0) :
    ((recipPoly d P).map (algebraMap ℝ ℂ)).eval z =
      (algebraMap ℝ ℂ (P.coeff 0))⁻¹ * (z ^ d * (P.map (algebraMap ℝ ℂ)).eval z⁻¹) := by
  have hmap_sum : (recipPoly d P).map (algebraMap ℝ ℂ) =
      ∑ k ∈ Finset.range (d + 1),
        C ((algebraMap ℝ ℂ (P.coeff 0))⁻¹ * algebraMap ℝ ℂ (P.coeff (d - k))) * X ^ k := by
    simp [recipPoly, Polynomial.map_sum]
  rw [hmap_sum, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) P, hdeg, Finset.mul_sum,
    Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦
    (algebraMap ℝ ℂ (P.coeff 0))⁻¹ *
      (z ^ d * ((P.map (algebraMap ℝ ℂ)).coeff k * z⁻¹ ^ k))) (d + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, Polynomial.coeff_map, inv_pow]
  have hsub : d + 1 - 1 - k = d - k := by omega
  rw [hsub]
  have hpow : z ^ d * (z ^ (d - k))⁻¹ = z ^ k := by
    rw [← pow_sub₀ z hz (by omega)]
    congr 1
    omega
  calc (algebraMap ℝ ℂ (P.coeff 0))⁻¹ * algebraMap ℝ ℂ (P.coeff (d - k)) * z ^ k
      = (algebraMap ℝ ℂ (P.coeff 0))⁻¹ *
          (algebraMap ℝ ℂ (P.coeff (d - k)) * (z ^ d * (z ^ (d - k))⁻¹)) := by rw [hpow]; ring
    _ = (algebraMap ℝ ℂ (P.coeff 0))⁻¹ *
          (z ^ d * (algebraMap ℝ ℂ (P.coeff (d - k)) * (z ^ (d - k))⁻¹)) := by ring

private lemma eval_map_conj_complex (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | monomial n c => simp

theorem two_nonreal_recipPoly {d : ℕ} {P : ℝ[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree = d) (h0 : P.coeff 0 ≠ 0)
    (hnonreal : 2 ≤ ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card) :
    2 ≤ (((recipPoly d P).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
  have hrec_ne : recipPoly d P ≠ 0 := (monic_recipPoly h0).ne_zero
  obtain ⟨z, hz_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega :
    0 < ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card)
  rw [Multiset.mem_filter] at hz_mem
  obtain ⟨hz_root, hz_im⟩ := hz_mem
  have hPz : (P.map (algebraMap ℝ ℂ)).eval z = 0 :=
    (mem_roots (Polynomial.map_ne_zero hP)).mp hz_root
  have hz_ne : z ≠ 0 := fun hzz ↦ by subst hzz; simp at hz_im
  have hconj_root : (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
    rw [eval_map_conj_complex, hPz, map_zero]
  let Q_c : ℂ[X] := (recipPoly d P).map (algebraMap ℝ ℂ)
  have hQc_ne : Q_c ≠ 0 := Polynomial.map_ne_zero hrec_ne
  have hinv1_root : z⁻¹ ∈ Q_c.roots := by
    rw [mem_roots hQc_ne, IsRoot.def]
    dsimp [Q_c]
    rw [eval_recipPoly_complex d P hdeg (inv_ne_zero hz_ne), inv_inv, hPz, mul_zero, mul_zero]
  have hinv2_root : (starRingEnd ℂ z)⁻¹ ∈ Q_c.roots := by
    rw [mem_roots hQc_ne, IsRoot.def]
    dsimp [Q_c]
    have hst_ne : (starRingEnd ℂ z)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr hz_ne)
    rw [eval_recipPoly_complex d P hdeg hst_ne, inv_inv, hconj_root, mul_zero, mul_zero]
  have hnsq : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz_ne).ne'
  have hinv1_im : (z⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hz_im) hnsq
  have hinv2_im : ((starRingEnd ℂ z)⁻¹).im ≠ 0 := by
    rw [Complex.inv_im, Complex.conj_im, neg_neg]
    exact div_ne_zero hz_im ((Complex.normSq_pos.mpr (star_ne_zero.mpr hz_ne)).ne')
  have hinv_ne : z⁻¹ ≠ (starRingEnd ℂ z)⁻¹ := by
    intro heq
    have hre_im := congrArg Complex.im heq
    rw [Complex.inv_im, Complex.inv_im, Complex.conj_im, Complex.normSq_conj, neg_neg] at hre_im
    have hneg_eq : -z.im = z.im := (div_left_inj₀ hnsq).mp hre_im
    exact hz_im (by linarith)
  have hsub : ({z⁻¹, (starRingEnd ℂ z)⁻¹} : Finset ℂ).val ≤
      Q_c.roots.filter fun w : ℂ ↦ w.im ≠ 0 := by
    rw [Multiset.le_iff_count]
    intro w
    by_cases hw : w ∈ ({z⁻¹, (starRingEnd ℂ z)⁻¹} : Finset ℂ)
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hw]
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · rw [Multiset.count_filter_of_pos (p := fun w : ℂ ↦ w.im ≠ 0) hinv1_im]
        exact Multiset.one_le_count_iff_mem.mpr hinv1_root
      · rw [Finset.mem_singleton] at hw2
        subst hw2
        rw [Multiset.count_filter_of_pos (p := fun w : ℂ ↦ w.im ≠ 0) hinv2_im]
        exact Multiset.one_le_count_iff_mem.mpr hinv2_root
    · rw [Multiset.count_eq_zero_of_notMem hw]
      exact Nat.zero_le _
  have hcard := Multiset.card_le_card hsub
  rw [Finset.card_val, Finset.card_pair hinv_ne] at hcard
  exact hcard

theorem hasSignPattern_recipPoly {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d}
    (ha : HasSignPattern a σ) :
    HasSignPattern (coeffsOf d (recipPoly d (polyOf a))) (recipSignPattern σ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [hasSignPattern_iff]
    intro j
    exact Fin.elim0 j
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have ha0_ne : a ⟨0, hd_pos⟩ ≠ 0 := (hasSignPattern_iff.mp ha ⟨0, hd_pos⟩).1
  have ha0_dec : decide (0 < a ⟨0, hd_pos⟩) = σ.signs 0 :=
    (hasSignPattern_iff.mp ha ⟨0, hd_pos⟩).2
  rw [hasSignPattern_iff]
  intro j
  rw [coeffsOf_apply, coeff_recipPoly]
  simp only [j.2.le, ↓reduceIte]
  rw [coeff_polyOf_of_lt a (by omega)]
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · have hsub : d - j.val = d := by omega
    rw [hsub, coeff_polyOf_self, mul_one]
    have hj_rev : j.castSucc.rev = Fin.last d := Fin.ext (by simp [hj0])
    refine ⟨inv_ne_zero ha0_ne, ?_⟩
    rw [recipSignPattern_signs, hj_rev, σ.leading_pos]
    rcases lt_trichotomy (a ⟨0, hd_pos⟩) 0 with hn | h0 | hp
    · have hsf : σ.signs 0 = false := by rw [← ha0_dec]; simp [not_lt.mpr hn.le]
      simp [hsf, not_lt.mpr (inv_lt_zero.mpr hn).le]
    · exact False.elim (ha0_ne h0)
    · have hst : σ.signs 0 = true := by rw [← ha0_dec]; simp [hp]
      simp [hst, inv_pos.mpr hp]
  · have hsub_lt : d - j.val < d := by omega
    rw [coeff_polyOf_of_lt a hsub_lt]
    have hrev_ne : a ⟨d - j.val, hsub_lt⟩ ≠ 0 := (hasSignPattern_iff.mp ha ⟨d - j.val, hsub_lt⟩).1
    have hrev_dec := (hasSignPattern_iff.mp ha ⟨d - j.val, hsub_lt⟩).2
    have hrev_idx : (j.castSucc.rev : Fin (d + 1)) = (⟨d - j.val, hsub_lt⟩ : Fin d).castSucc :=
      Fin.ext (by simp [Fin.val_rev])
    refine ⟨mul_ne_zero (inv_ne_zero ha0_ne) hrev_ne, ?_⟩
    rw [recipSignPattern_signs, hrev_idx]
    rcases lt_trichotomy (a ⟨0, hd_pos⟩) 0 with hn | h0 | hp
    · have hsf : σ.signs 0 = false := by rw [← ha0_dec]; simp [not_lt.mpr hn.le]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, ← hrev_dec]
      rcases lt_trichotomy (a ⟨d - j.val, hsub_lt⟩) 0 with hn2 | h02 | hp2
      · have hm : 0 < (a ⟨0, hd_pos⟩)⁻¹ * a ⟨d - j.val, hsub_lt⟩ :=
          mul_pos_of_neg_of_neg (inv_lt_zero.mpr hn) hn2
        simp [hm, not_lt.mpr hn2.le]
      · exact False.elim (hrev_ne h02)
      · have hm : (a ⟨0, hd_pos⟩)⁻¹ * a ⟨d - j.val, hsub_lt⟩ < 0 :=
          mul_neg_of_neg_of_pos (inv_lt_zero.mpr hn) hp2
        simp [not_lt.mpr hm.le, hp2]
    · exact False.elim (ha0_ne h0)
    · have hst : σ.signs 0 = true := by rw [← ha0_dec]; simp [hp]
      simp only [hst, ↓reduceIte, ← hrev_dec]
      have hdec_eq : decide (0 < (a ⟨0, hd_pos⟩)⁻¹ * a ⟨d - j.val, hsub_lt⟩) =
          decide (0 < a ⟨d - j.val, hsub_lt⟩) := by
        rw [decide_eq_decide]
        exact mul_pos_iff_of_pos_left (inv_pos.mpr hp)
      exact hdec_eq

theorem recipSignPattern_sigmaBullet {d : ℕ} (hd : 4 ≤ d) :
    recipSignPattern (sigmaBullet d hd) = sigmaBullet d hd := by
  ext j
  have hj := j.isLt
  rw [recipSignPattern_signs, sigmaBullet_signs_zero d hd]
  simp only [↓reduceIte, sigmaBullet_signs, Fin.val_rev]
  split_ifs <;> first | rfl | omega

theorem hasSignPattern_recipPoly_sigmaBullet {d : ℕ} (hd : 4 ≤ d) {a : Fin d → ℝ}
    (ha : HasSignPattern a (sigmaBullet d hd)) :
    HasSignPattern (coeffsOf d (recipPoly d (polyOf a))) (sigmaBullet d hd) := by
  simpa [recipSignPattern_sigmaBullet hd] using hasSignPattern_recipPoly ha

theorem realizes_recipPoly {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} {pos neg : ℕ}
    (h : Realizes a σ pos neg) :
    Realizes (coeffsOf d (recipPoly d (polyOf a))) (recipSignPattern σ) pos neg := by
  rw [realizes_iff] at h
  rcases h with ⟨hR3, hsign, hpos, hneg⟩
  rw [mem_R3_iff] at hR3
  have hsign' := hasSignPattern_recipPoly hsign
  have hne_all' : ∀ j : Fin d, coeffsOf d (recipPoly d (polyOf a)) j ≠ 0 :=
    fun j ↦ (hasSignPattern_iff.mp hsign' j).1
  rcases eq_or_ne d 0 with rfl | hd
  · have hP1 : polyOf a = 1 := by rw [polyOf_def]; simp
    have hR1 : polyOf (coeffsOf 0 (recipPoly 0 (polyOf a))) = 1 := by rw [polyOf_def]; simp
    rw [hP1] at hpos hneg
    simp only [posRoots_def, negRoots_def, Polynomial.roots_one] at hpos hneg
    subst hpos hneg
    refine realizes_iff.mpr ⟨mem_R3_iff.mpr ⟨fun r ↦ ?_, hne_all'⟩, hsign', ?_, ?_⟩
    · rw [hR1, Polynomial.rootMultiplicity_eq_zero (by simp)]
      exact zero_le_one
    · rw [posRoots_def, hR1, Polynomial.roots_one]
    · rw [negRoots_def, hR1, Polynomial.roots_one]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have ha0_ne : (polyOf a).coeff 0 ≠ 0 := by
    rw [coeff_polyOf_of_lt a hd_pos]
    exact (hasSignPattern_iff.mp hsign ⟨0, hd_pos⟩).1
  let P := polyOf a
  let R := recipPoly d P
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP_deg : P.natDegree = d := natDegree_polyOf a
  have hR_mon : R.Monic := monic_recipPoly ha0_ne
  have hR_deg : R.natDegree = d := natDegree_recipPoly ha0_ne
  have hR_ne : R ≠ 0 := hR_mon.ne_zero
  have hR_poly : polyOf (coeffsOf d R) = R := polyOf_coeffsOf hR_mon hR_deg
  have hR_coeff0 : R.coeff 0 ≠ 0 := by
    rw [coeff_recipPoly]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    dsimp [P]
    rw [coeff_polyOf_self, mul_one]
    exact inv_ne_zero ha0_ne
  have hR_eval0 : R.eval 0 ≠ 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
  have hmultR : ∀ r : ℝ, R.rootMultiplicity r ≤ 1 := by
    intro r
    by_contra hlt
    have hge2 : 2 ≤ R.rootMultiplicity r := by omega
    have hd2_le : 2 ≤ d := by
      have hle_deg := Polynomial.natDegree_le_of_dvd (pow_rootMultiplicity_dvd R r) hR_ne
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hR_deg] at hle_deg
      omega
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      subst hr0
      exact hR_eval0 ((Polynomial.rootMultiplicity_pos hR_ne).mp (by omega))
    obtain ⟨Q, hQ⟩ := dvd_trans (pow_dvd_pow (X - C r) hge2) (pow_rootMultiplicity_dvd R r)
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hR_ne)
    have hQ_deg : Q.natDegree = d - 2 := by
      have hsq : ((X - C r) ^ 2).natDegree = 2 := by simp
      have hsq_ne : (X - C r) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero r)
      have hm := congrArg Polynomial.natDegree hQ
      rw [hR_deg, Polynomial.natDegree_mul hsq_ne hQ_ne, hsq] at hm
      omega
    let Qrec : ℝ[X] := ∑ k ∈ Finset.range (d - 1), C (Q.coeff (d - 2 - k)) * X ^ k
    have hQrec_eval : ∀ x : ℝ, x ≠ 0 → Qrec.eval x = x ^ (d - 2) * Q.eval x⁻¹ := by
      intro x hx
      have hsub_eq : d - 2 + 1 = d - 1 := by omega
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, hQ_deg, hsub_eq, Finset.mul_sum]
      rw [← Finset.sum_range_reflect (fun k ↦ x ^ (d - 2) * (Q.coeff k * x⁻¹ ^ k)) (d - 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d - 2 := by
        have := Finset.mem_range.mp hk
        omega
      simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow]
      have hsub : d - 1 - 1 - k = d - 2 - k := by omega
      rw [hsub]
      have hpow : x ^ (d - 2) * (x ^ (d - 2 - k))⁻¹ = x ^ k := by
        rw [← pow_sub₀ x hx (by omega)]
        congr 1
        omega
      calc Q.coeff (d - 2 - k) * x ^ k
          = Q.coeff (d - 2 - k) * (x ^ (d - 2) * (x ^ (d - 2 - k))⁻¹) := by rw [hpow]
        _ = x ^ (d - 2) * (Q.coeff (d - 2 - k) * (x ^ (d - 2 - k))⁻¹) := by ring
    let Pcand : ℝ[X] := C (P.coeff 0 * r ^ 2) * (X - C r⁻¹) ^ 2 * Qrec
    have hev_eq : ∀ x : ℝ, x ≠ 0 → P.eval x = Pcand.eval x := by
      intro x hx
      have h1 := eval_recipPoly d P hP_deg (inv_ne_zero hx)
      rw [inv_inv] at h1
      have h2 : P.eval x = P.coeff 0 * x ^ d * R.eval x⁻¹ := by
        calc P.eval x
            = (P.coeff 0 * (P.coeff 0)⁻¹) * (x ^ d * x⁻¹ ^ d) * P.eval x := by
                rw [mul_inv_cancel₀ ha0_ne, ← mul_pow, mul_inv_cancel₀ hx, one_pow,
                  one_mul, one_mul]
          _ = P.coeff 0 * x ^ d * ((P.coeff 0)⁻¹ * (x⁻¹ ^ d * P.eval x)) := by ring
          _ = P.coeff 0 * x ^ d * R.eval x⁻¹ := by rw [h1]
      rw [h2, hQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      dsimp [Pcand]
      rw [eval_mul, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, hQrec_eval x hx]
      have hd2 : d = 2 + (d - 2) := by omega
      conv_lhs => rw [hd2, pow_add]
      have hfac : x ^ 2 * (x⁻¹ - r) ^ 2 = r ^ 2 * (x - r⁻¹) ^ 2 := by
        field_simp [hx, hr_ne0]
        ring
      calc P.coeff 0 * (x ^ 2 * x ^ (d - 2)) * ((x⁻¹ - r) ^ 2 * Q.eval x⁻¹)
          = P.coeff 0 * (x ^ 2 * (x⁻¹ - r) ^ 2) * (x ^ (d - 2) * Q.eval x⁻¹) := by ring
        _ = P.coeff 0 * (r ^ 2 * (x - r⁻¹) ^ 2) * (x ^ (d - 2) * Q.eval x⁻¹) := by rw [hfac]
        _ = P.coeff 0 * r ^ 2 * (x - r⁻¹) ^ 2 * (x ^ (d - 2) * Q.eval x⁻¹) := by ring
    have hP_eq_Pcand : P = Pcand := by
      by_contra hne
      have hdiff : P - Pcand ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨M, hM⟩ := Infinite.exists_notMem_finset ((P - Pcand).roots.toFinset ∪ {0})
      simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_singleton, not_or] at hM
      have hev0 : (P - Pcand).eval M = 0 := by
        rw [eval_sub, hev_eq M hM.2, sub_self]
      exact hM.1 ((mem_roots hdiff).mpr hev0)
    have hdvd_P : (X - C r⁻¹) ^ 2 ∣ P := by
      rw [hP_eq_Pcand]
      exact ⟨C (P.coeff 0 * r ^ 2) * Qrec, by ring⟩
    have hge2_P : 2 ≤ P.rootMultiplicity r⁻¹ :=
      (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd_P
    have hle1_P : P.rootMultiplicity r⁻¹ ≤ 1 := hR3.1 r⁻¹
    omega
  have hnodupP : P.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦ by
    rw [count_roots]; exact hR3.1 r
  have hnodupR : R.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦ by
    rw [count_roots]; exact hmultR r
  have hmem_inv : ∀ r : ℝ, r ∈ R.roots ↔ r ≠ 0 ∧ r⁻¹ ∈ P.roots := by
    intro r
    rw [mem_roots hR_ne, IsRoot.def]
    constructor
    · intro hr
      have hr0 : r ≠ 0 := fun hr0 ↦ hR_eval0 (hr0 ▸ hr)
      refine ⟨hr0, (mem_roots hP_ne).mpr ?_⟩
      rw [IsRoot.def]
      have h1 := eval_recipPoly d P hP_deg hr0
      rw [hr] at h1
      have hne1 : (P.coeff 0)⁻¹ ≠ 0 := inv_ne_zero ha0_ne
      have hne2 : r ^ d ≠ 0 := pow_ne_zero d hr0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hne1)).resolve_left hne2
    · rintro ⟨hr0, hrP⟩
      rw [eval_recipPoly d P hP_deg hr0, (mem_roots hP_ne).mp hrP, mul_zero, mul_zero]
  have hpos' : posRoots R = pos := by
    rw [posRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hnodupR.filter _),
      Multiset.toFinset_filter, ← hpos, posRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hnodupP.filter _), Multiset.toFinset_filter]
    refine Finset.card_bij (fun x _ ↦ x⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
      exact ⟨((hmem_inv x).mp hx.1).2, inv_pos.mpr hx.2⟩
    · intro x _ y _ hxy
      exact inv_injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Multiset.mem_toFinset] at hy ⊢
      refine ⟨y⁻¹, ⟨(hmem_inv y⁻¹).mpr ⟨(inv_pos.mpr hy.2).ne', by simpa using hy.1⟩,
        inv_pos.mpr hy.2⟩, inv_inv y⟩
  have hneg' : negRoots R = neg := by
    rw [negRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hnodupR.filter _),
      Multiset.toFinset_filter, ← hneg, negRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hnodupP.filter _), Multiset.toFinset_filter]
    refine Finset.card_bij (fun x _ ↦ x⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
      exact ⟨((hmem_inv x).mp hx.1).2, inv_lt_zero.mpr hx.2⟩
    · intro x _ y _ hxy
      exact inv_injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Multiset.mem_toFinset] at hy ⊢
      refine ⟨y⁻¹, ⟨(hmem_inv y⁻¹).mpr ⟨(inv_lt_zero.mpr hy.2).ne, by simpa using hy.1⟩,
        inv_lt_zero.mpr hy.2⟩, inv_inv y⟩
  rw [realizes_iff, mem_R3_iff, hR_poly]
  exact ⟨⟨hmultR, hne_all'⟩, hsign', hpos', hneg'⟩

@[simp]
theorem signChanges_recipSignPattern {d : ℕ} (σ : SignPattern d) :
    (recipSignPattern σ).signChanges = σ.signChanges := by
  rw [SignPattern.signChanges_def, SignPattern.signChanges_def]
  have h1 (k : Fin d) : k.castSucc.rev = k.rev.succ := Fin.ext (by simp; omega)
  have h2 (k : Fin d) : k.succ.rev = k.rev.castSucc := Fin.ext (by simp)
  refine Finset.card_bij (fun j _ ↦ j.rev) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, recipSignPattern_signs, h1, h2]
      at hj ⊢
    by_cases h0 : σ.signs 0 <;> simp only [h0, ↓reduceIte] at hj
    · exact Ne.symm hj
    · intro heq
      exact hj (congrArg Bool.not heq.symm)
  · intro j₁ _ j₂ _ h
    exact Fin.rev_injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.rev, ?_, Fin.rev_rev i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, recipSignPattern_signs, h1, h2,
      Fin.rev_rev]
    by_cases h0 : σ.signs 0 <;> simp only [h0, ↓reduceIte]
    · exact Ne.symm hi
    · intro heq
      exact hi (by simpa using congrArg Bool.not heq.symm)

@[simp]
theorem signPreservations_recipSignPattern {d : ℕ} (σ : SignPattern d) :
    (recipSignPattern σ).signPreservations = σ.signPreservations := by
  have h1 := (recipSignPattern σ).signChanges_add_signPreservations
  have h2 := σ.signChanges_add_signPreservations
  rw [signChanges_recipSignPattern] at h1
  omega

theorem isCompatible_recipSignPattern_iff {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) :
    IsCompatible (recipSignPattern σ) pos neg ↔ IsCompatible σ pos neg := by
  simp only [isCompatible_iff, signChanges_recipSignPattern, signPreservations_recipSignPattern]

/-! ### Orbit-wide equivariance under the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action -/

/-- Compatibility of a couple with Descartes' rule of signs is invariant under the
$\mathbb{Z}_2 \times \mathbb{Z}_2$-action (`\label{defiZaction}`). -/
theorem isCompatible_z2ActionCouple_iff {d : ℕ} (g : Bool × Bool) (c : SignPattern d × (ℕ × ℕ)) :
    IsCompatible (z2ActionCouple g c).1 (z2ActionCouple g c).2.1 (z2ActionCouple g c).2.2 ↔
      IsCompatible c.1 c.2.1 c.2.2 := by
  rcases c with ⟨σ, pos, neg⟩
  rcases g with ⟨_ | _, _ | _⟩
  · rfl
  · change IsCompatible (recipSignPattern σ) pos neg ↔ IsCompatible σ pos neg
    exact isCompatible_recipSignPattern_iff σ pos neg
  · change IsCompatible (negateSignPattern σ) neg pos ↔ IsCompatible σ pos neg
    exact isCompatible_negateSignPattern_iff σ pos neg
  · change IsCompatible (recipSignPattern (negateSignPattern σ)) neg pos ↔
      IsCompatible σ pos neg
    rw [isCompatible_recipSignPattern_iff, isCompatible_negateSignPattern_iff]

/-- Realizability of a couple is invariant under the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action:
every orbit consists of $2$ or $4$ couples that are simultaneously realizable or not
(`\label{defiZaction}`). -/
theorem isRealizable_z2ActionCouple_iff {d : ℕ} (g : Bool × Bool) (c : SignPattern d × (ℕ × ℕ)) :
    IsRealizable (z2ActionCouple g c).1 (z2ActionCouple g c).2.1 (z2ActionCouple g c).2.2 ↔
      IsRealizable c.1 c.2.1 c.2.2 := by
  have hdir : ∀ (g' : Bool × Bool) (c' : SignPattern d × (ℕ × ℕ)),
      IsRealizable c'.1 c'.2.1 c'.2.2 →
      IsRealizable (z2ActionCouple g' c').1 (z2ActionCouple g' c').2.1
        (z2ActionCouple g' c').2.2 := by
    intro g' c' hc'
    rcases c' with ⟨σ, pos, neg⟩
    rw [isRealizable_iff] at hc'
    rcases hc' with ⟨a, ha⟩
    rw [isRealizable_iff]
    rcases g' with ⟨_ | _, _ | _⟩
    · exact ⟨a, ha⟩
    · exact ⟨_, realizes_recipPoly ha⟩
    · exact ⟨_, realizes_negateCoeffs ha⟩
    · exact ⟨_, realizes_recipPoly (realizes_negateCoeffs ha)⟩
  constructor
  · intro h
    have hback := hdir g (z2ActionCouple g c) h
    rwa [← z2ActionCouple_mul, bne_self_eq_false, bne_self_eq_false,
      z2ActionCouple_false_false] at hback
  · exact hdir g c

end

end Papers.arxiv_2109_07182
