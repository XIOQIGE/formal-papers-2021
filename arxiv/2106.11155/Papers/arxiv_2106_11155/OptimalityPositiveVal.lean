module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daebeom Choi and Seewoo Lee,
   "Non-archimedean Sendov's Conjecture", arXiv:2106.11155 (v2),
   https://arxiv.org/abs/2106.11155 (DOI: 10.1134/S2070046622010058). Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11155.NewtonPolygon
public import Papers.arxiv_2106_11155.NonArchimedeanSendov

import TauCeti.NumberTheory.NewtonPolygon.Roots
import TauCeti.RingTheory.Valuation.NormNormalization

/-!
# Optimality Criteria When the Valuation of the Degree is Positive

This module formalizes the necessary and sufficient optimality criteria for the non-archimedean
Sendov bound when `‖(f.natDegree : K)‖ < 1` (via Newton polygon purity of `f.derivative` and via
`f.rescaledDerivative`), plus optimal and non-optimal `p`-adic examples in Lean with standard
axioms:

1. **Critical-point sphere characterization**: for monic `f : K[X]` of degree `n ≥ 2` with unit-disk
   roots and `‖(n : K)‖ < 1`, `f` achieves `nonarchSendovBound K n` iff all roots of `f.derivative`
   have norm `nonarchSendovBound K n`, yielding `‖f.coeff 1‖ = 1` and constant distance `r_n`.
2. **Rescaled derivative and multiplicative norm criterion**: rescaling `f.derivative` by
   `C c⁻¹ * X` (`c ^ (n - 1) = (n : K)`) gives a monic degree-`(n - 1)` polynomial characterizing
   optimality via multiplicative coefficient norms.
3. **Newton polygon purity and additive valuation criterion**: purity of
   `f.derivative.newtonSlopes v` at slope `v(n) / (n - 1)` characterizes optimality for any
   norm-compatible `v`, specialized to
   `Papers.arxiv_2106_11155.NormedField.logAddValuation K` and
   `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation p`.
4. **Optimal families and multi-term witnesses**: valuation verification on `X ^ n - X` and on the
   four-term optimal polynomial `X ^ p + C p * X ^ 2 - X + C p` over `PadicAlgCl p` (`p ≠ 2`).
5. **Explicit `p`-adic root geometry and non-optimal witnesses**: exact roots, critical points,
   distance `p ^ (1 / (2p))`, and Sendov radius `p ^ (1 / (2p)) < p ^ (1 / (2p - 1))` for
   `example2Poly p s = X ^ (2p) - C s⁻¹ * X ^ p` (`s ^ 2 = p`, `p ≠ 2`), sign-comparison analysis,
   and the unit-disk non-optimal companion `X ^ p + X ^ 2 + X`.

## Main declarations

* In `Papers.arxiv_2106_11155.Polynomial`:
  - `achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq`,
    `Papers.arxiv_2106_11155.Polynomial.norm_coeff_one_eq_one_of_achievesNonarchSendovBound`,
    `norm_sub_eq_nonarchSendovBound_of_achievesNonarchSendovBound`.
  - `Papers.arxiv_2106_11155.Polynomial.rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.rescaledDerivative_def`,
    `Papers.arxiv_2106_11155.Polynomial.coeff_rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_rescaledDerivative_iff`,
    `Papers.arxiv_2106_11155.Polynomial.natDegree_rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.monic_rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_norm_coeff`.
  - `Papers.arxiv_2106_11155.Polynomial.forall_mem_newtonSlopes_derivative_eq_iff`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_addValuation_coeff`,
    `hasUnitDiskRoots_and_achievesNonarchSendovBound_iff_addValuation_coeff`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_logAddValuation_coeff`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_padicAddValuation_coeff`.
  - `Papers.arxiv_2106_11155.Polynomial.addValuation_coeff_X_pow_sub_X_optimal`,
    `achievesNonarchSendovBound_X_pow_p_add_C_p_mul_X_sq_sub_X_add_C_p`.
  - `Papers.arxiv_2106_11155.Polynomial.exists_sq_eq_natCast_padicAlgCl`,
    `Papers.arxiv_2106_11155.Polynomial.example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.example2Poly_def`,
    `Papers.arxiv_2106_11155.Polynomial.derivative_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_example2Poly_iff`,
    `Papers.arxiv_2106_11155.Polynomial.norm_eq_of_isRoot_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.one_lt_norm_of_isRoot_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_derivative_example2Poly_iff`,
    `Papers.arxiv_2106_11155.Polynomial.norm_eq_of_isRoot_derivative_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.norm_sub_eq_of_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound_two_mul_prime`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly_lt_nonarchSendovBound`,
    `Papers.arxiv_2106_11155.Polynomial.padicAddValuation_coeff_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.neg_div_two_mul_sub_one_lt_neg_half`,
    `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof`,
    `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof_three`,
    `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_X_pow_p_add_X_sq_add_X`.

## Paper correspondence

* `main.tex` (`arXiv:2106.11155v2`, namespace
  `Papers.arxiv_2106_11155.Polynomial`):
  - Section 3, Theorem 2 (Eq. (1), lines 150–160):
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_addValuation_coeff`,
    `hasUnitDiskRoots_and_achievesNonarchSendovBound_iff_addValuation_coeff`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_logAddValuation_coeff`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_padicAddValuation_coeff`.
  - Section 3, First proof (lines 173–206):
    `Papers.arxiv_2106_11155.Polynomial.forall_mem_newtonSlopes_derivative_eq_iff`,
    `achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq`,
    `Papers.arxiv_2106_11155.Polynomial.norm_coeff_one_eq_one_of_achievesNonarchSendovBound`,
    `norm_sub_eq_nonarchSendovBound_of_achievesNonarchSendovBound`.
  - Section 3, Second proof (Eq. (2), lines 207–223):
    `Papers.arxiv_2106_11155.Polynomial.rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.coeff_rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_rescaledDerivative_iff`,
    `Papers.arxiv_2106_11155.Polynomial.monic_rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.natDegree_rescaledDerivative`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_norm_coeff`.
  - Section 3, Example 1 (lines 225–228):
    `Papers.arxiv_2106_11155.Polynomial.addValuation_coeff_X_pow_sub_X_optimal`,
    `achievesNonarchSendovBound_X_pow_p_add_C_p_mul_X_sq_sub_X_add_C_p`.
  - Section 3, Example 2 (lines 229–236):
    `Papers.arxiv_2106_11155.Polynomial.exists_sq_eq_natCast_padicAlgCl`,
    `Papers.arxiv_2106_11155.Polynomial.example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.derivative_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_example2Poly_iff`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_derivative_example2Poly_iff`,
    `Papers.arxiv_2106_11155.Polynomial.norm_sub_eq_of_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly_lt_nonarchSendovBound`,
    `Papers.arxiv_2106_11155.Polynomial.padicAddValuation_coeff_example2Poly`,
    `Papers.arxiv_2106_11155.Polynomial.neg_div_two_mul_sub_one_lt_neg_half`,
    `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof`,
    `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof_three`,
    `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_X_pow_p_add_X_sq_add_X`.

## Boundary notes

* Both Theorem 2 proofs assume `2 ≤ f.natDegree` so `(f.natDegree : ℝ) - 1 ≠ 0` and `f.derivative`
  has roots; under `‖(f.natDegree : K)‖ < 1` in characteristic zero and `f ≠ 0`, `f.natDegree`
  cannot be `0` or `1` (`‖(1 : K)‖ = 1`).
* In `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_addValuation_coeff` and
  `hasUnitDiskRoots_and_achievesNonarchSendovBound_iff_addValuation_coeff` (in
  `Papers.arxiv_2106_11155.Polynomial`), `∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)` with `1 < b` covers
  all base-`b` normalizations (`b = Real.exp 1` and `b = p` omit `b`).

## Formalization notes

* **Statement discrepancy in Section 3, Example 2 (line 230)**: For odd prime `p` and
  `f(z) = z ^ (2p) - p ^ (-1/2) * z ^ p` (`n = 2p`, `j = p`), line 230 states that `f` fails
  Eq. (1) "since `v(a_p) = -1/2 < -p / (2p - 1)`". Since `p / (2p - 1) > 1 / 2`, the
  negated values satisfy `-p / (2p - 1) < -1/2`
  (`Papers.arxiv_2106_11155.Polynomial.neg_div_two_mul_sub_one_lt_neg_half`,
  `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof`,
  `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof_three`). Instead,
  Eq. (1) requires `v(a_p) ≥ max(0, -p / (2p - 1)) = 0`, which `v(a_p) = -1/2` violates
  via the `0` branch (its nonzero roots have norm `p ^ (1 / (2p)) > 1` outside the unit disk,
  `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example2Poly`, and `v(a_1) = ∞ ≠ 0`).
  Lines 230–235 hold for all root, derivative, and Sendov-radius formulas
  (`Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly`,
  `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly_lt_nonarchSendovBound`), and
  `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_X_pow_p_add_X_sq_add_X`
  gives a unit-disk companion with `v(a_1) = 0` failing Eq. (1) via
  `v(a_2) = 0 < 1 / (p - 1)`.
* **Wording note in Section 3, Second proof of Theorem 2 (line 219)**: writes "every zero of
  `h` has valuation `1`" where the rescaled polynomial `h(z) = f'(n^(-1/(n-1)) z)` has zeros of
  norm `1` (additive valuation `0`), formalized in
  `Papers.arxiv_2106_11155.Polynomial.Monic.forall_isRoot_norm_eq_one_iff`.
-/

public section

namespace Papers.arxiv_2106_11155

open _root_.Polynomial

namespace Polynomial

/-! ### 1. Critical-Point Sphere Characterization -/

section CriticalPointSphere

private lemma norm_multiset_prod {K : Type*} [NormedField K] (s : Multiset K) :
    ‖s.prod‖ = (s.map fun x ↦ ‖x‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma pow_card_le_multiset_prod {s : Multiset ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, r ≤ x) : r ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    exact mul_le_mul (h a (Multiset.mem_cons_self a t))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)) (pow_nonneg hr _)
      (hr.trans (h a (Multiset.mem_cons_self a t)))

private lemma eq_of_forall_ge_of_multiset_prod_le_pow {s : Multiset ℝ} {r : ℝ} (hr : 0 < r)
    (hge : ∀ x ∈ s, r ≤ x) (hle : s.prod ≤ r ^ s.card) : ∀ x ∈ s, x = r := by
  induction s using Multiset.induction_on with
  | empty => intro _ hx; simp at hx
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ'] at hle
    have ha_ge : r ≤ a := hge a (Multiset.mem_cons_self a t)
    have ht_ge : ∀ x ∈ t, r ≤ x := fun x hx ↦ hge x (Multiset.mem_cons_of_mem hx)
    have ht_prod : r ^ t.card ≤ t.prod := pow_card_le_multiset_prod hr.le ht_ge
    have ha_eq : a = r := le_antisymm (le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left ht_prod (hr.le.trans ha_ge)).trans hle) (pow_pos hr t.card)) ha_ge
    rw [ha_eq] at hle
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxt
    · exact ha_eq
    · exact ih ht_ge (le_of_mul_le_mul_left hle hr) x hxt

private lemma coeff_derivative_zero {K : Type*} [Semiring K] (f : K[X]) :
    f.derivative.coeff 0 = f.coeff 1 := by
  rw [coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]

private lemma leadingCoeff_derivative_of_monic {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hmonic : f.Monic) (hdeg : 2 ≤ f.natDegree) :
    f.derivative.leadingCoeff = (f.natDegree : K) := by
  rw [leadingCoeff, natDegree_derivative, coeff_derivative,
    show f.natDegree - 1 + 1 = f.natDegree by omega, hmonic.coeff_natDegree, one_mul,
    Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one, sub_add_cancel]

private lemma norm_coeff_one_eq_mul_prod_roots_derivative {K : Type*} [NormedField K]
    [IsAlgClosed K] [CharZero K] {f : K[X]} (hmonic : f.Monic) (hdeg : 2 ≤ f.natDegree) :
    ‖f.coeff 1‖ = ‖(f.natDegree : K)‖ * (f.derivative.roots.map fun w ↦ ‖w‖).prod := by
  rw [← coeff_derivative_zero, coeff_zero_eq_eval_zero]
  conv_lhs => rw [(IsAlgClosed.splits f.derivative).eq_prod_roots]
  rw [eval_mul, eval_C, leadingCoeff_derivative_of_monic hmonic hdeg, eval_multiset_prod,
    norm_mul, norm_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 2; ext w; simp

private lemma card_map_norm_roots_derivative {K : Type*} [NormedField K] [IsAlgClosed K]
    [CharZero K] (f : K[X]) : (f.derivative.roots.map fun w ↦ ‖w‖).card = f.natDegree - 1 := by
  rw [Multiset.card_map, ← (IsAlgClosed.splits f.derivative).natDegree_eq_card_roots,
    natDegree_derivative]

private lemma norm_sub_eq_of_norm_le_one_of_norm_eq {K : Type*} [NormedField K]
    [IsUltrametricDist K] {z w : K} {r : ℝ} (hr : 1 < r) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = r) :
    ‖w - z‖ = r := by
  have hlt : ‖-z‖ < ‖w‖ := by rw [norm_neg, hw]; exact hz.trans_lt hr
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hw]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]

private lemma forall_mem_roots_derivative_norm_ge_of_opt {f : K[X]} (hroots : HasUnitDiskRoots f)
    (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ < 1)
    (hopt : AchievesNonarchSendovBound f) :
    ∀ x ∈ f.derivative.roots.map (fun w ↦ ‖w‖), nonarchSendovBound K f.natDegree ≤ x := by
  have hr_gt : 1 < nonarchSendovBound K f.natDegree := (one_lt_nonarchSendovBound_iff hdeg).mpr hn
  have hd_ne : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  rw [achievesNonarchSendovBound_def, sendovRadius_eq_iff hdeg] at hopt
  obtain ⟨-, z, hz, hw_dist⟩ := hopt
  have hz_le : ‖z‖ ≤ 1 := (hasUnitDiskRoots_def f).mp hroots z hz
  intro x hx; obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
  have hdist := hw_dist w ((mem_roots hd_ne).mp hw)
  have hmax : ‖w - z‖ ≤ max ‖w‖ ‖z‖ := by
    rw [sub_eq_add_neg, ← norm_neg z]; exact IsUltrametricDist.norm_add_le_max w (-z)
  by_contra! hlt; exact (hmax.trans_lt (max_lt hlt (hz_le.trans_lt hr_gt))).not_ge hdist

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, if monic
`f : K[X]` of degree `≥ 2` has unit-disk roots, satisfies `‖(f.natDegree : K)‖ < 1`, and achieves
`nonarchSendovBound K f.natDegree`, then `‖f.coeff 1‖ = 1`. -/
theorem norm_coeff_one_eq_one_of_achievesNonarchSendovBound {f : K[X]} (hmonic : f.Monic)
    (hroots : HasUnitDiskRoots f) (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ < 1)
    (hopt : AchievesNonarchSendovBound f) : ‖f.coeff 1‖ = 1 := by
  have hprod_ge : (nonarchSendovBound K f.natDegree) ^ (f.natDegree - 1) ≤
      (f.derivative.roots.map fun w ↦ ‖w‖).prod :=
    card_map_norm_roots_derivative f ▸ pow_card_le_multiset_prod (nonarchSendovBound_pos hdeg).le
      (forall_mem_roots_derivative_norm_ge_of_opt hroots hdeg hn hopt)
  have ha1_le :=
    ((Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hmonic).mp hroots) 1 (by omega)
  refine le_antisymm ha1_le ?_
  rw [norm_coeff_one_eq_mul_prod_roots_derivative hmonic hdeg,
    ← mul_nonarchSendovBound_pow_sub_one (K := K) hdeg]
  exact mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg (f.natDegree : K))

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, a monic
polynomial `f : K[X]` of degree at least `2` with unit-disk roots and `‖(f.natDegree : K)‖ < 1`
achieves `nonarchSendovBound K f.natDegree` iff every root `w` of `f.derivative` satisfies
`‖w‖ = nonarchSendovBound K f.natDegree`. -/
theorem achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq {f : K[X]}
    (hmonic : f.Monic) (hroots : HasUnitDiskRoots f) (hdeg : 2 ≤ f.natDegree)
    (hn : ‖(f.natDegree : K)‖ < 1) :
    AchievesNonarchSendovBound f ↔
      ∀ w : K, f.derivative.IsRoot w → ‖w‖ = nonarchSendovBound K f.natDegree := by
  have hr_gt : 1 < nonarchSendovBound K f.natDegree := (one_lt_nonarchSendovBound_iff hdeg).mpr hn
  have hd_ne : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  constructor
  · intro hopt w hw
    have ha1_eq := norm_coeff_one_eq_one_of_achievesNonarchSendovBound hmonic hroots hdeg hn hopt
    have hn_pos : 0 < ‖(f.natDegree : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hprod_le : (f.derivative.roots.map fun u ↦ ‖u‖).prod ≤
        (nonarchSendovBound K f.natDegree) ^ (f.derivative.roots.map fun u ↦ ‖u‖).card := by
      rw [card_map_norm_roots_derivative]
      refine (mul_left_cancel₀ hn_pos.ne' ?_).le
      rw [← norm_coeff_one_eq_mul_prod_roots_derivative hmonic hdeg, ha1_eq,
        mul_nonarchSendovBound_pow_sub_one (K := K) hdeg]
    exact eq_of_forall_ge_of_multiset_prod_le_pow (zero_lt_one.trans hr_gt)
      (forall_mem_roots_derivative_norm_ge_of_opt hroots hdeg hn hopt) hprod_le ‖w‖
      (Multiset.mem_map_of_mem _ ((mem_roots hd_ne).mpr hw))
  · intro hall
    rw [achievesNonarchSendovBound_def, sendovRadius_eq_iff hdeg]
    obtain ⟨z₀, hz₀_mem⟩ := rootSet_nonempty (K := K) (f := f) (by omega)
    have hz₀ : f.IsRoot z₀ := by
      rwa [mem_rootSet_of_ne hmonic.ne_zero, coe_aeval_eq_eval, ← IsRoot.def] at hz₀_mem
    exact ⟨satisfiesSendovBound_nonarchSendovBound hdeg hroots, z₀, hz₀, fun w hw ↦
      (norm_sub_eq_of_norm_le_one_of_norm_eq hr_gt ((hasUnitDiskRoots_def f).mp hroots z₀ hz₀)
        (hall w hw)).ge⟩

/-- When monic `f : K[X]` of degree `≥ 2` with unit-disk roots and `‖(f.natDegree : K)‖ < 1`
achieves `nonarchSendovBound K f.natDegree`, every root `z` of `f` and critical point `w` of `f`
satisfy `‖w - z‖ = nonarchSendovBound K f.natDegree`. -/
theorem norm_sub_eq_nonarchSendovBound_of_achievesNonarchSendovBound {f : K[X]} (hmonic : f.Monic)
    (hroots : HasUnitDiskRoots f) (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ < 1)
    (hopt : AchievesNonarchSendovBound f) {z w : K} (hz : f.IsRoot z)
    (hw : f.derivative.IsRoot w) : ‖w - z‖ = nonarchSendovBound K f.natDegree :=
  norm_sub_eq_of_norm_le_one_of_norm_eq ((one_lt_nonarchSendovBound_iff hdeg).mpr hn)
    ((hasUnitDiskRoots_def f).mp hroots z hz)
    ((achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq hmonic hroots hdeg hn).mp
      hopt w hw)

end CriticalPointSphere

/-! ### 2. Rescaled Derivative and Multiplicative Norm Optimality Criterion -/

section RescaledDerivative

/-- The rescaled derivative `f.derivative.comp (C c⁻¹ * X)` of `f : K[X]` by `c : K`. -/
@[expose]
noncomputable def rescaledDerivative {K : Type*} [Field K] (f : K[X]) (c : K) : K[X] :=
  f.derivative.comp (C c⁻¹ * X)

/-- Definitional unfolding lemma for `Papers.arxiv_2106_11155.Polynomial.rescaledDerivative`. -/
theorem rescaledDerivative_def {K : Type*} [Field K] (f : K[X]) (c : K) :
    rescaledDerivative f c = f.derivative.comp (C c⁻¹ * X) := rfl

/-- Explicit `i`-th coefficient formula for
`Papers.«arxiv-2106.11155».Polynomial.rescaledDerivative`. -/
@[simp, grind =]
theorem coeff_rescaledDerivative {K : Type*} [Field K] (f : K[X]) (c : K) (i : ℕ) :
    (rescaledDerivative f c).coeff i = ((i + 1 : ℕ) : K) * f.coeff (i + 1) / c ^ i := by
  rw [rescaledDerivative_def, comp_C_mul_X_coeff, coeff_derivative, inv_pow, div_eq_mul_inv]
  push_cast; ring

/-- For `c ≠ 0`, `z` is a root of `rescaledDerivative f c` iff `z = c * w` for a root `w` of
`f.derivative`. -/
theorem isRoot_rescaledDerivative_iff {K : Type*} [Field K] {c : K} (hc0 : c ≠ 0) (f : K[X])
    (z : K) : (rescaledDerivative f c).IsRoot z ↔ ∃ w : K, f.derivative.IsRoot w ∧ z = c * w := by
  rw [IsRoot.def, rescaledDerivative_def, eval_comp, eval_mul, eval_C, eval_X, ← IsRoot.def]
  exact ⟨fun hz ↦ ⟨c⁻¹ * z, hz, (mul_inv_cancel_left₀ hc0 z).symm⟩,
    fun ⟨w, hw, hzw⟩ ↦ hzw ▸ by rwa [inv_mul_cancel_left₀ hc0 w]⟩

private lemma coeff_rescaledDerivative_natDegree_sub_one {K : Type*} [Field K] {f : K[X]} {c : K}
    (hmonic : f.Monic) (hdeg : 2 ≤ f.natDegree) (hc0 : c ≠ 0)
    (hcpow : c ^ (f.natDegree - 1) = (f.natDegree : K)) :
    (rescaledDerivative f c).coeff (f.natDegree - 1) = 1 := by
  have hcpow_ne : (f.natDegree : K) ≠ 0 := hcpow ▸ pow_ne_zero (f.natDegree - 1) hc0
  rw [coeff_rescaledDerivative, show f.natDegree - 1 + 1 = f.natDegree by omega,
    hmonic.coeff_natDegree, mul_one, hcpow, div_self hcpow_ne]

/-- If `f : K[X]` is monic of degree `n ≥ 2` and `c ≠ 0` satisfies `c ^ (n - 1) = (n : K)`, then
`rescaledDerivative f c` has degree `n - 1`. -/
theorem natDegree_rescaledDerivative {K : Type*} [Field K] {f : K[X]} {c : K} (hmonic : f.Monic)
    (hdeg : 2 ≤ f.natDegree) (hc0 : c ≠ 0) (hcpow : c ^ (f.natDegree - 1) = (f.natDegree : K)) :
    (rescaledDerivative f c).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_rescaledDerivative, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i + 1),
      mul_zero, zero_div]
  · rw [coeff_rescaledDerivative_natDegree_sub_one hmonic hdeg hc0 hcpow]; exact one_ne_zero

/-- If `f : K[X]` is monic of degree `n ≥ 2` and `c ≠ 0` satisfies `c ^ (n - 1) = (n : K)`, then
`rescaledDerivative f c` is monic. -/
theorem monic_rescaledDerivative {K : Type*} [Field K] {f : K[X]} {c : K} (hmonic : f.Monic)
    (hdeg : 2 ≤ f.natDegree) (hc0 : c ≠ 0) (hcpow : c ^ (f.natDegree - 1) = (f.natDegree : K)) :
    (rescaledDerivative f c).Monic := by
  rw [Monic, leadingCoeff, natDegree_rescaledDerivative hmonic hdeg hc0 hcpow,
    coeff_rescaledDerivative_natDegree_sub_one hmonic hdeg hc0 hcpow]

/-- Multiplicative norm optimality criterion: over an algebraically closed ultrametric normed field
`K` of characteristic zero, monic `f : K[X]` of degree `n ≥ 2` with unit-disk roots and
`‖(n : K)‖ < 1` achieves `nonarchSendovBound K n` iff `‖f.coeff 0‖ ≤ 1`, `‖f.coeff 1‖ = 1`, and
`‖f.coeff j‖ ≤ min 1 (‖(n : K)‖ ^ (((j : ℝ) - 1) / ((n : ℝ) - 1)) / ‖(j : K)‖)` for `2 ≤ j ≤ n`. -/
theorem achievesNonarchSendovBound_iff_norm_coeff
    {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
    {f : K[X]} (hmonic : f.Monic) (hroots : HasUnitDiskRoots f)
    (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ < 1) :
    AchievesNonarchSendovBound f ↔
      (∀ j : ℕ, 2 ≤ j → j ≤ f.natDegree →
        ‖f.coeff j‖ ≤ min 1
          (‖(f.natDegree : K)‖ ^ (((j : ℝ) - 1) / ((f.natDegree : ℝ) - 1)) / ‖(j : K)‖)) ∧
      ‖f.coeff 1‖ = 1 ∧ ‖f.coeff 0‖ ≤ 1 := by
  set n := f.natDegree
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : 0 < ‖(n : K)‖ := norm_pos_iff.mpr hn0
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hdeg; linarith
  have hg_deg : (X ^ (n - 1) - C (n : K) : K[X]).degree ≠ 0 := by
    have hnd := natDegree_X_pow_sub_C (n := n - 1) (n : K)
    exact (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨c, hc_root⟩ := IsAlgClosed.exists_root (X ^ (n - 1) - C (n : K) : K[X]) hg_deg
  have hcpow : c ^ (n - 1) = (n : K) :=
    sub_eq_zero.mp (by simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] using hc_root)
  have hc0 : c ≠ 0 := fun h0 ↦ hn0 (by rw [← hcpow, h0, zero_pow (by omega : n - 1 ≠ 0)])
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hc_norm : ‖c‖ = ‖(n : K)‖ ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    apply (pow_left_inj₀ (norm_nonneg c) (Real.rpow_nonneg hn_pos.le _) (by omega : n - 1 ≠ 0)).mp
    rw [← norm_pow, hcpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
  have hc_inv : ‖c‖⁻¹ = nonarchSendovBound K n := by
    rw [hc_norm, ← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le, nonarchSendovBound_def]
    congr 1; ring
  have hc_pow_norm : ∀ i : ℕ, ‖c ^ i‖ = ‖(n : K)‖ ^ ((i : ℝ) / ((n : ℝ) - 1)) := fun i ↦ by
    rw [norm_pow, hc_norm, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
  have hroots_equiv : (∀ w : K, f.derivative.IsRoot w → ‖w‖ = nonarchSendovBound K n) ↔
      (∀ z : K, (rescaledDerivative f c).IsRoot z → ‖z‖ = 1) := by
    refine ⟨fun hall z hz ↦ ?_, fun hall w hw ↦ ?_⟩
    · obtain ⟨w, hw, rfl⟩ := (isRoot_rescaledDerivative_iff hc0 f z).mp hz
      rw [norm_mul, hall w hw, ← hc_inv, mul_inv_cancel₀ hc_pos.ne']
    · have hz := (isRoot_rescaledDerivative_iff hc0 f (c * w)).mpr ⟨w, hw, rfl⟩
      exact hc_inv ▸ eq_inv_of_mul_eq_one_right (by simpa only [norm_mul] using hall (c * w) hz)
  rw [achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq hmonic hroots hdeg hn,
    hroots_equiv,
      Monic.forall_isRoot_norm_eq_one_iff (monic_rescaledDerivative hmonic hdeg hc0 hcpow),
    natDegree_rescaledDerivative hmonic hdeg hc0 hcpow]
  have hunit_coeff := (Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hmonic).mp hroots
  have h0_res : ‖(rescaledDerivative f c).coeff 0‖ = ‖f.coeff 1‖ := by
    rw [coeff_rescaledDerivative, zero_add, Nat.cast_one, one_mul, pow_zero, div_one]
  rw [h0_res]
  constructor
  · rintro ⟨hres, ha1⟩
    refine ⟨fun j hj2 hjn ↦ ?_, ha1, hunit_coeff 0 (by omega)⟩
    rcases hjn.lt_or_eq with hj_lt | hjeq
    · refine le_min (hunit_coeff j hj_lt) ?_
      have hbound := hres (j - 1) (by omega)
      rw [coeff_rescaledDerivative, show j - 1 + 1 = j by omega, norm_div, norm_mul,
        hc_pow_norm (j - 1), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one,
        div_le_one (Real.rpow_pos_of_pos hn_pos _)] at hbound
      rwa [le_div_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))), mul_comm]
    · subst j
      rw [hmonic.coeff_natDegree, norm_one, div_self hsub_pos.ne', Real.rpow_one,
        div_self hn_pos.ne', min_self]
  · rintro ⟨hcoeff, ha1, -⟩
    refine ⟨fun i hi ↦ ?_, ha1⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [h0_res, ha1]
    · have hbound := (le_min_iff.mp (hcoeff (i + 1) (by omega) (by omega))).2
      rw [le_div_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega)))] at hbound
      rw [coeff_rescaledDerivative, norm_div, norm_mul, hc_pow_norm i,
        show (i : ℝ) / ((n : ℝ) - 1) = (((i + 1 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1) by push_cast; ring,
        div_le_one (Real.rpow_pos_of_pos hn_pos _), mul_comm]
      exact hbound

end RescaledDerivative

/-! ### 3. Newton Polygon Purity of `f.derivative` and Additive Valuation Criterion -/

section NewtonPolygonCriterion

/-- Newton-polygon purity criterion for `f.derivative`: over any field `K` of characteristic zero
with `v : AddValuation K (WithTop ℝ)`, if `f : K[X]` is monic of degree `n ≥ 2` and
`v (f.coeff 1) = 0`, then every finite Newton slope of `f.derivative` equals
`(v (n : K)).untop₀ / (n - 1)` iff
`((j - 1) / (n - 1) * (v (n : K)).untop₀ - (v (j : K)).untop₀) ≤ v (f.coeff j)` for `2 ≤ j ≤ n`. -/
theorem forall_mem_newtonSlopes_derivative_eq_iff {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℝ)) {f : K[X]} (hmonic : f.Monic) (hdeg : 2 ≤ f.natDegree)
    (ha1 : v (f.coeff 1) = 0) :
    (∀ s ∈ f.derivative.newtonSlopes v,
        s = (v (f.natDegree : K)).untop₀ / ((f.natDegree : ℝ) - 1)) ↔
      ∀ j : ℕ, 2 ≤ j → j ≤ f.natDegree →
        ((((j : ℝ) - 1) / ((f.natDegree : ℝ) - 1) *
            (v (f.natDegree : K)).untop₀ - (v (j : K)).untop₀ : ℝ) : WithTop ℝ) ≤
          v (f.coeff j) := by
  set n := f.natDegree
  have hd0_eq : f.derivative.coeff 0 = f.coeff 1 := coeff_derivative_zero f
  have ha1_ne : f.coeff 1 ≠ 0 := fun h0 ↦ by simp [h0] at ha1
  have htr_deg : f.derivative.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by rwa [constantCoeff_apply, hd0_eq])
  have htr_val : v f.derivative.trailingCoeff = 0 := by rw [trailingCoeff, htr_deg, hd0_eq, ha1]
  have htr_ne_top : v f.derivative.trailingCoeff ≠ ⊤ := htr_val ▸ WithTop.zero_ne_top
  have hld_eq : f.derivative.leadingCoeff = (n : K) := leadingCoeff_derivative_of_monic hmonic hdeg
  have hld_ne_top : v f.derivative.leadingCoeff ≠ ⊤ :=
    hld_eq ▸ v.ne_top_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hsub_ne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hdeg; linarith
  rw [forall_mem_newtonSlopes_eq_iff htr_ne_top hld_ne_top]
  have hend : (v f.derivative.leadingCoeff).untop₀ = (v f.derivative.trailingCoeff).untop₀ +
      (v (n : K)).untop₀ / ((n : ℝ) - 1) *
        ((f.derivative.natDegree : ℝ) - f.derivative.natTrailingDegree) := by
    rw [hld_eq, htr_val, WithTop.untop₀_zero, zero_add, htr_deg, Nat.cast_zero, sub_zero,
      natDegree_derivative, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      div_mul_cancel₀ _ hsub_ne]
  have hshift : ∀ (a b : ℝ) (x : WithTop ℝ),
      ((a : ℝ) : WithTop ℝ) ≤ x + ((b : ℝ) : WithTop ℝ) ↔ ((a - b : ℝ) : WithTop ℝ) ≤ x := by
    intro a b x; cases x with
    | top => simp
    | coe r =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun ⟨_, hle⟩ j hj2 hjn ↦ ?_, fun hcoeff ↦ ⟨hend, fun k ↦ ?_⟩⟩
  · have hk := hle (j - 1)
    have hj_castK : ((j - 1 : ℕ) : K) + 1 = (j : K) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_add_cancel]
    have hj_castR : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hj_ne_top : v (j : K) ≠ ⊤ := v.ne_top_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [htr_val, WithTop.untop₀_zero, zero_add, htr_deg, Nat.cast_zero, sub_zero,
      coeff_derivative, show j - 1 + 1 = j by omega, v.map_mul, hj_castK, hj_castR,
      ← WithTop.coe_untop₀_of_ne_top hj_ne_top, hshift] at hk
    convert hk using 2; ring
  · rw [htr_val, WithTop.untop₀_zero, zero_add, htr_deg, Nat.cast_zero, sub_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.cast_zero, mul_zero, hd0_eq, ha1, WithTop.coe_zero]
    · rcases le_or_gt (k + 1) n with hkn | hgt
      · have hj_ne_top : v ((k + 1 : ℕ) : K) ≠ ⊤ :=
          v.ne_top_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
        rw [coeff_derivative, v.map_mul, ← Nat.cast_add_one]
        have hck' : (((v (n : K)).untop₀ / ((n : ℝ) - 1) * (k : ℝ) -
            (v ((k + 1 : ℕ) : K)).untop₀ : ℝ) : WithTop ℝ) ≤ v (f.coeff (k + 1)) := by
          convert hcoeff (k + 1) (by omega) hkn using 2; push_cast; ring
        rwa [← hshift, WithTop.coe_untop₀_of_ne_top hj_ne_top] at hck'
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_derivative]; omega), v.map_zero]
        exact le_top

private lemma addValuation_nonneg_iff_norm_le_one {K : Type*} [NormedField K]
    (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) (x : K) : 0 ≤ v x ↔ ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hv x hx, ← Real.rpow_zero b, Real.rpow_le_rpow_left_iff hb,
      ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx), ← WithTop.coe_zero,
      WithTop.coe_le_coe, WithTop.untop₀_coe, neg_nonpos]

/-- Additive valuation optimality criterion: over an algebraically closed ultrametric normed field
`K` of characteristic zero with `v : AddValuation K (WithTop ℝ)` (`‖x‖ = b ^ (-(v x).untop₀)` for
`x ≠ 0`, `1 < b`), monic `f : K[X]` of degree `n ≥ 2` with unit-disk roots and `‖(n : K)‖ < 1`
achieves `nonarchSendovBound K n` iff `0 ≤ v (f.coeff 0)`, `v (f.coeff 1) = 0`, and
`max 0 ((j - 1) / (n - 1) * (v (n : K)).untop₀ - (v (j : K)).untop₀) ≤ v (f.coeff j)` for
`2 ≤ j ≤ n`. -/
theorem achievesNonarchSendovBound_iff_addValuation_coeff
    {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
    (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K[X]} (hmonic : f.Monic)
    (hroots : HasUnitDiskRoots f) (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ < 1) :
    AchievesNonarchSendovBound f ↔
      (∀ j : ℕ, 2 ≤ j → j ≤ f.natDegree →
        ((max (0 : ℝ) (((j : ℝ) - 1) / ((f.natDegree : ℝ) - 1) *
            (v (f.natDegree : K)).untop₀ - (v (j : K)).untop₀) : ℝ) : WithTop ℝ) ≤
          v (f.coeff j)) ∧ v (f.coeff 1) = 0 ∧ 0 ≤ v (f.coeff 0) := by
  set n := f.natDegree
  set m : ℝ := (v (n : K)).untop₀ / ((n : ℝ) - 1)
  have hbm : b ^ m = nonarchSendovBound K n := by
    rw [nonarchSendovBound_def, hv (n : K) (Nat.cast_ne_zero.mpr (by omega)),
      ← Real.rpow_mul (zero_lt_one.trans hb).le]; congr 1; ring
  have hd_ne : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  refine ⟨fun hopt ↦ ?_, fun ⟨hcoeff, ha1, _⟩ ↦ ?_⟩
  · have ha1_norm := norm_coeff_one_eq_one_of_achievesNonarchSendovBound hmonic hroots hdeg hn hopt
    have ha1 : v (f.coeff 1) = 0 := by
      simpa using (v.norm_eq_rpow_iff hb hv).mp
        (by rw [ha1_norm, Real.rpow_zero] : ‖f.coeff 1‖ = b ^ (0 : ℝ))
    have hunit_coeff := (Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hmonic).mp hroots
    have hall_norm :=
      (achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq hmonic hroots hdeg hn).mp
        hopt
    have hslopes : ∀ s ∈ f.derivative.newtonSlopes v, s = m := by
      classical
      intro s hs
      rw [newtonSlopes_eq_map_roots (fun _ ↦ v.top_iff.mp) (IsAlgClosed.splits f.derivative)] at hs
      obtain ⟨w, hw_mem, rfl⟩ := Multiset.mem_map.mp hs
      rw [Multiset.mem_filter] at hw_mem
      have hw_eq := (hall_norm w ((mem_roots hd_ne).mp hw_mem.1)).trans hbm.symm
      rw [(v.norm_eq_rpow_iff hb hv).mp hw_eq, WithTop.untop₀_coe, neg_neg]
    have hcoeff_slope := (forall_mem_newtonSlopes_derivative_eq_iff v hmonic hdeg ha1).mp hslopes
    refine ⟨fun j hj2 hjn ↦ ?_, ha1,
      (addValuation_nonneg_iff_norm_le_one v hb hv (f.coeff 0)).mpr (hunit_coeff 0 (by omega))⟩
    rw [WithTop.coe_max]; refine max_le ?_ (hcoeff_slope j hj2 hjn)
    rw [WithTop.coe_zero, addValuation_nonneg_iff_norm_le_one v hb hv]
    rcases hjn.lt_or_eq with hj_lt | hjeq
    · exact hunit_coeff j hj_lt
    · subst j; rw [hmonic.coeff_natDegree, norm_one]
  · have hslopes := (forall_mem_newtonSlopes_derivative_eq_iff v hmonic hdeg ha1).mpr
      fun j hj2 hjn ↦ (WithTop.coe_le_coe.mpr (le_max_right 0 _)).trans (hcoeff j hj2 hjn)
    rw [achievesNonarchSendovBound_iff_forall_isRoot_derivative_norm_eq hmonic hroots hdeg hn]
    intro w hw
    have hw0 : w ≠ 0 := fun h0 ↦ WithTop.top_ne_zero (by
      rw [← ha1, ← coeff_derivative_zero f, coeff_zero_eq_eval_zero, show f.derivative.eval 0 = 0 by
        rwa [h0] at hw, v.map_zero])
    rw [← hbm]
    exact norm_eq_rpow_of_forall_mem_newtonSlopes_eq v hb hv hd_ne hslopes hw0
      (by rwa [coe_aeval_eq_eval, ← IsRoot.def])

/-- Combined unit-disk and additive-valuation optimality criterion: over an algebraically closed
ultrametric normed field `K` of characteristic zero with `v : AddValuation K (WithTop ℝ)`
(`‖x‖ = b ^ (-(v x).untop₀)` for `x ≠ 0`, `1 < b`), monic `f : K[X]` of degree `n ≥ 2` with
`‖(n : K)‖ < 1` has unit-disk roots and achieves `nonarchSendovBound K n` iff `0 ≤ v (f.coeff 0)`,
`v (f.coeff 1) = 0`, and
`max 0 ((j - 1) / (n - 1) * (v (n : K)).untop₀ - (v (j : K)).untop₀) ≤ v (f.coeff j)` for
`2 ≤ j ≤ n`. -/
theorem hasUnitDiskRoots_and_achievesNonarchSendovBound_iff_addValuation_coeff
    {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
    (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K[X]} (hmonic : f.Monic)
    (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ < 1) :
    HasUnitDiskRoots f ∧ AchievesNonarchSendovBound f ↔
      (∀ j : ℕ, 2 ≤ j → j ≤ f.natDegree →
        ((max (0 : ℝ) (((j : ℝ) - 1) / ((f.natDegree : ℝ) - 1) *
            (v (f.natDegree : K)).untop₀ - (v (j : K)).untop₀) : ℝ) : WithTop ℝ) ≤
          v (f.coeff j)) ∧ v (f.coeff 1) = 0 ∧ 0 ≤ v (f.coeff 0) := by
  refine ⟨fun ⟨hroots, hopt⟩ ↦
    (achievesNonarchSendovBound_iff_addValuation_coeff v hb hv hmonic hroots hdeg hn).mp hopt,
    fun ⟨hcoeff, ha1, ha0⟩ ↦ ?_⟩
  have hroots : HasUnitDiskRoots f := by
    rw [Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hmonic]
    intro i hi
    rw [← addValuation_nonneg_iff_norm_le_one v hb hv]
    rcases i with _ | _ | i
    · exact ha0
    · rw [ha1]
    · have hnonneg : (0 : WithTop ℝ) ≤
          ((max (0 : ℝ) (((i + 2 : ℕ) - 1 : ℝ) / ((f.natDegree : ℝ) - 1) *
            (v (f.natDegree : K)).untop₀ - (v ((i + 2 : ℕ) : K)).untop₀) : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_zero, WithTop.coe_le_coe]
        exact le_max_left 0 _
      exact hnonneg.trans (hcoeff (i + 2) (by omega) hi.le)
  exact ⟨hroots,
    (achievesNonarchSendovBound_iff_addValuation_coeff v hb hv hmonic hroots hdeg hn).mpr
      ⟨hcoeff, ha1, ha0⟩⟩

/-- Parameter-free specialization of
`Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_addValuation_coeff` to
`Papers.arxiv_2106_11155.NormedField.logAddValuation K`. -/
theorem achievesNonarchSendovBound_iff_logAddValuation_coeff
    {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {f : K[X]}
    (hmonic : f.Monic) (hroots : HasUnitDiskRoots f) (hdeg : 2 ≤ f.natDegree)
    (hn : ‖(f.natDegree : K)‖ < 1) :
    AchievesNonarchSendovBound f ↔
      (∀ j : ℕ, 2 ≤ j → j ≤ f.natDegree →
        ((max (0 : ℝ) (((j : ℝ) - 1) / ((f.natDegree : ℝ) - 1) *
            (NormedField.logAddValuation K (f.natDegree : K)).untop₀ -
            (NormedField.logAddValuation K (j : K)).untop₀) : ℝ) : WithTop ℝ) ≤
          NormedField.logAddValuation K (f.coeff j)) ∧
      NormedField.logAddValuation K (f.coeff 1) = 0 ∧
      0 ≤ NormedField.logAddValuation K (f.coeff 0) :=
  achievesNonarchSendovBound_iff_addValuation_coeff (NormedField.logAddValuation K)
    (Real.one_lt_exp_iff.mpr zero_lt_one)
    (fun x hx ↦ by rw [NormedField.norm_eq_rpow_logAddValuation x hx, Real.exp_one_rpow])
    hmonic hroots hdeg hn

/-- Parameter-free specialization of
`Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_addValuation_coeff` to
`Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation p` on `PadicAlgCl p`. -/
theorem achievesNonarchSendovBound_iff_padicAddValuation_coeff {p : ℕ} [Fact p.Prime]
    {f : (PadicAlgCl p)[X]} (hmonic : f.Monic) (hroots : HasUnitDiskRoots f)
    (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : PadicAlgCl p)‖ < 1) :
    AchievesNonarchSendovBound f ↔
      (∀ j : ℕ, 2 ≤ j → j ≤ f.natDegree →
        ((max (0 : ℝ) (((j : ℝ) - 1) / ((f.natDegree : ℝ) - 1) *
            (PadicAlgCl.padicAddValuation p (f.natDegree : PadicAlgCl p)).untop₀ -
            (PadicAlgCl.padicAddValuation p (j : PadicAlgCl p)).untop₀) : ℝ) : WithTop ℝ) ≤
          PadicAlgCl.padicAddValuation p (f.coeff j)) ∧
      PadicAlgCl.padicAddValuation p (f.coeff 1) = 0 ∧
      0 ≤ PadicAlgCl.padicAddValuation p (f.coeff 0) :=
  achievesNonarchSendovBound_iff_addValuation_coeff (PadicAlgCl.padicAddValuation p)
    (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt) PadicAlgCl.norm_eq_rpow_padicAddValuation
    hmonic hroots hdeg hn

end NewtonPolygonCriterion

/-! ### 4. Optimal Polynomial Families and Multi-Term `p`-Adic Witnesses -/

section OptimalExamples

/-- For `n ≥ 2` and any `v : AddValuation K (WithTop ℝ)` over a field `K`, `X ^ n - X : K[X]` has
infinite valuation `⊤` on intermediate coefficients `2 ≤ j < n` and satisfies the coefficient
valuation conditions for optimality. -/
theorem addValuation_coeff_X_pow_sub_X_optimal {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    (∀ j : ℕ, 2 ≤ j → j < n → v ((X ^ n - X : K[X]).coeff j) = ⊤) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ (X ^ n - X : K[X]).natDegree →
        ((max (0 : ℝ) (((j : ℝ) - 1) / (((X ^ n - X : K[X]).natDegree : ℝ) - 1) *
            (v ((X ^ n - X : K[X]).natDegree : K)).untop₀ - (v (j : K)).untop₀) : ℝ) :
          WithTop ℝ) ≤ v ((X ^ n - X : K[X]).coeff j)) ∧
      v ((X ^ n - X : K[X]).coeff 1) = 0 ∧
      0 ≤ v ((X ^ n - X : K[X]).coeff 0) := by
  have hdeg_eq : (X ^ n - X : K[X]).natDegree = n := natDegree_X_pow_sub_X (by omega)
  have hmid : ∀ j : ℕ, 2 ≤ j → j < n → v ((X ^ n - X : K[X]).coeff j) = ⊤ := fun j hj2 hjn ↦ by
    rw [coeff_sub, coeff_X_pow, coeff_X, ite_eq_right hjn.ne, ite_eq_right (by omega : 1 ≠ j),
      sub_zero, v.map_zero]
  refine ⟨hmid, fun j hj2 hjn ↦ ?_, ?_, ?_⟩
  · rw [hdeg_eq] at hjn ⊢
    rcases hjn.lt_or_eq with hlt | hjeq
    · rw [hmid j hj2 hlt]; exact le_top
    · subst j
      have hsub_ne : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
      rw [div_self hsub_ne, one_mul, sub_self, max_self, WithTop.coe_zero, coeff_sub,
        coeff_X_pow, coeff_X, ite_eq_left rfl, ite_eq_right (by omega : 1 ≠ n), sub_zero, v.map_one]
  · rw [coeff_sub, coeff_X_pow, coeff_X, ite_eq_right (by omega : 1 ≠ n), ite_eq_left rfl,
      zero_sub, v.map_neg, v.map_one]
  · rw [coeff_sub, coeff_X_pow, coeff_X, ite_eq_right (by omega : 0 ≠ n),
      ite_eq_right one_ne_zero, sub_zero, v.map_zero]; exact le_top

private lemma norm_p_padicAlgCl (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap', Padic.norm_p]

private lemma norm_p_lt_one_padicAlgCl (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 :=
  norm_p_padicAlgCl p ▸ inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

private lemma norm_two_padicAlgCl {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(2 : PadicAlgCl p)‖ = 1 := by
  rw [show (2 : PadicAlgCl p) = ((2 : ℕ) : PadicAlgCl p) by norm_num,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) 2, norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  refine (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ hp2 ?_
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd; have := (Fact.out : p.Prime).two_le; omega

private lemma padicAddValuation_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    PadicAlgCl.padicAddValuation p (2 : PadicAlgCl p) = 0 :=
  (PadicAlgCl.padicAddValuation_def p ▸ NormedField.logbAddValuation_eq_zero_iff).mpr
    (norm_two_padicAlgCl hp2)

private lemma monic_and_natDegree_X_pow_add {K : Type*} [Field K] {n : ℕ} {q : K[X]}
    (hq : q.degree < (n : WithBot ℕ)) : (X ^ n + q).Monic ∧ (X ^ n + q).natDegree = n :=
  ⟨monic_X_pow_add hq, natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hq)).trans (degree_X_pow n))⟩

/-- For every odd prime `p`, `X ^ p + C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)` is
monic of degree `p`, has unit-disk roots, and achieves the optimal non-archimedean Sendov bound. -/
theorem achievesNonarchSendovBound_X_pow_p_add_C_p_mul_X_sq_sub_X_add_C_p {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    (X ^ p + C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)).Monic ∧
      (X ^ p + C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)).natDegree = p ∧
      HasUnitDiskRoots (X ^ p + C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)) ∧
      AchievesNonarchSendovBound
        (X ^ p + C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)) := by
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  set q : (PadicAlgCl p)[X] := C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)
  set f : (PadicAlgCl p)[X] := X ^ p + C (p : PadicAlgCl p) * X ^ 2 - X + C (p : PadicAlgCl p)
  have hf_eq : f = X ^ p + q := by dsimp only [f, q]; ring
  have hq_deg : q.degree < (p : WithBot ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt (degree_sub_le _ _ |>.trans_lt (max_lt
      ((degree_C_mul_X_pow_le 2 (p : PadicAlgCl p)).trans_lt (by exact_mod_cast (by omega)))
      (by rw [degree_X]; exact_mod_cast (by omega : 1 < p))))
      (degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < p))))
  obtain ⟨hmonic, hdeg_eq⟩ := hf_eq ▸ monic_and_natDegree_X_pow_add hq_deg
  have hcoeff_eq : ∀ i : ℕ, f.coeff i =
      (if i = p then 1 else 0) + (if i = 2 then (p : PadicAlgCl p) else 0) -
        (if i = 1 then 1 else 0) + (if i = 0 then (p : PadicAlgCl p) else 0) := fun i ↦ by
    dsimp only [f]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    congr 3 <;> simp [eq_comm]
  have hp_norm_le : ‖(p : PadicAlgCl p)‖ ≤ 1 := (norm_p_lt_one_padicAlgCl p).le
  have hroots : HasUnitDiskRoots f := by
    rw [Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hmonic, hdeg_eq]
    intro i hi; rw [hcoeff_eq i, ite_eq_right hi.ne]
    rcases i with _ | _ | _ | i <;> simp [hp_norm_le]
  have hn_lt : ‖(f.natDegree : PadicAlgCl p)‖ < 1 := by
    rw [hdeg_eq]; exact norm_p_lt_one_padicAlgCl p
  refine ⟨hmonic, hdeg_eq, hroots, ?_⟩
  rw [achievesNonarchSendovBound_iff_padicAddValuation_coeff hmonic hroots (by omega) hn_lt,
    hdeg_eq]
  refine ⟨fun j hj2 hjp ↦ ?_, ?_, ?_⟩
  · rcases eq_or_ne j 2 with rfl | hj_ne2
    · have hv2 : PadicAlgCl.padicAddValuation p ((2 : ℕ) : PadicAlgCl p) = 0 := by
        simpa using padicAddValuation_two hp2
      rw [PadicAlgCl.padicAddValuation_p, WithTop.untop₀_one, hv2, WithTop.untop₀_zero,
        show f.coeff 2 = (p : PadicAlgCl p) by rw [hcoeff_eq 2, ite_eq_right (by omega)]; simp,
        PadicAlgCl.padicAddValuation_p, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_ge
      refine max_le (by norm_num) ?_
      rw [sub_zero, mul_one, Nat.cast_ofNat]; exact div_le_one_of_le₀ (by linarith) (by linarith)
    · rcases hjp.lt_or_eq with hlt | hjeq
      · rw [show f.coeff j = 0 by
          rw [hcoeff_eq j, ite_eq_right hlt.ne, ite_eq_right hj_ne2,
            ite_eq_right (by omega), ite_eq_right (by omega)]; ring,
          (PadicAlgCl.padicAddValuation p).map_zero]; exact le_top
      · subst j
        have hfp : f.coeff p = 1 := (congrArg f.coeff hdeg_eq).symm.trans hmonic.coeff_natDegree
        have hsub_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_ge; linarith
        rw [div_self hsub_ne, one_mul, sub_self, max_self, WithTop.coe_zero, hfp,
          (PadicAlgCl.padicAddValuation p).map_one]
  · rw [show f.coeff 1 = -1 by rw [hcoeff_eq 1, ite_eq_right (by omega)]; simp,
      (PadicAlgCl.padicAddValuation p).map_neg, (PadicAlgCl.padicAddValuation p).map_one]
  · rw [show f.coeff 0 = (p : PadicAlgCl p) by rw [hcoeff_eq 0, ite_eq_right (by omega)]; simp,
      PadicAlgCl.padicAddValuation_p]; exact zero_le_one

end OptimalExamples

/-! ### 5. Explicit `p`-Adic Root Geometry, Sign-Comparison Disproof, and Unit-Disk Companion -/

section Example2

/-- Every `PadicAlgCl p` contains a nonzero square root `s` of `(p : PadicAlgCl p)`. -/
theorem exists_sq_eq_natCast_padicAlgCl (p : ℕ) [Fact p.Prime] :
    ∃ s : PadicAlgCl p, s ≠ 0 ∧ s ^ 2 = (p : PadicAlgCl p) := by
  have hg_deg : (X ^ 2 - C (p : PadicAlgCl p) : (PadicAlgCl p)[X]).degree ≠ 0 := by
    have hnd := natDegree_X_pow_sub_C (n := 2) (p : PadicAlgCl p)
    exact (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨s, hs_root⟩ :=
    IsAlgClosed.exists_root (X ^ 2 - C (p : PadicAlgCl p) : (PadicAlgCl p)[X]) hg_deg
  have hs : s ^ 2 = (p : PadicAlgCl p) :=
    sub_eq_zero.mp (by simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] using hs_root)
  exact ⟨s, fun h0 ↦ Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    (by rw [← hs, h0, sq, zero_mul]), hs⟩

/-- The polynomial `X ^ (2 * p) - C s⁻¹ * X ^ p` over `PadicAlgCl p`. -/
@[expose]
noncomputable def example2Poly (p : ℕ) [Fact p.Prime] (s : PadicAlgCl p) : (PadicAlgCl p)[X] :=
  X ^ (2 * p) - C s⁻¹ * X ^ p

/-- Definitional unfolding lemma for `Papers.arxiv_2106_11155.Polynomial.example2Poly`. -/
theorem example2Poly_def (p : ℕ) [Fact p.Prime] (s : PadicAlgCl p) :
    example2Poly p s = X ^ (2 * p) - C s⁻¹ * X ^ p := rfl

private lemma ne_zero_of_sq_eq_p {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) : s ≠ 0 :=
  fun h0 ↦ Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero (by rw [← hs, h0, sq, zero_mul])

private lemma norm_of_sq_eq_p {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) : ‖s‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply (pow_left_inj₀ (norm_nonneg s) (Real.rpow_nonneg hp_pos.le _) (by decide : 2 ≠ 0)).mp
  rw [← norm_pow, hs, norm_p_padicAlgCl p, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  norm_num; exact (Real.rpow_neg_one (p : ℝ)).symm

private lemma norm_inv_of_sq_eq_p {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) : ‖s⁻¹‖ = (p : ℝ) ^ (1 / 2 : ℝ) := by
  rw [norm_inv, norm_of_sq_eq_p hs,
    ← Real.rpow_neg (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).le, neg_neg]

private lemma natDegree_example2Poly {p : ℕ} [Fact p.Prime] (s : PadicAlgCl p) :
    (example2Poly p s).natDegree = 2 * p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt := (degree_C_mul_X_pow_le p s⁻¹).trans_lt
    (by exact_mod_cast (by omega) : (p : WithBot ℕ) < ((2 * p : ℕ) : WithBot ℕ))
  rw [example2Poly_def]
  exact natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt
    (by rw [degree_X_pow]; exact hlt)).trans (degree_X_pow (2 * p)))

/-- Derivative formula for `example2Poly p s` when `s ^ 2 = (p : PadicAlgCl p)`. -/
theorem derivative_example2Poly {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) :
    (example2Poly p s).derivative =
      C (2 * (p : PadicAlgCl p)) * X ^ (2 * p - 1) - C s * X ^ (p - 1) := by
  rw [example2Poly_def, derivative_sub, derivative_X_pow, derivative_C_mul, derivative_X_pow,
    ← mul_assoc, ← C_mul, show s⁻¹ * (p : PadicAlgCl p) = s by
      rw [← hs, sq, inv_mul_cancel_left₀ (ne_zero_of_sq_eq_p hs)], Nat.cast_mul, Nat.cast_ofNat]

/-- Root characterization for `example2Poly p s`: `z` is a root iff `z = 0` or `z ^ p = s⁻¹`. -/
theorem isRoot_example2Poly_iff {p : ℕ} [Fact p.Prime] (s : PadicAlgCl p) (z : PadicAlgCl p) :
    (example2Poly p s).IsRoot z ↔ z = 0 ∨ z ^ p = s⁻¹ := by
  rw [IsRoot.def, example2Poly_def, eval_sub, eval_pow, eval_mul, eval_C, eval_pow, eval_X,
    show 2 * p = p + p by ring, pow_add, ← sub_mul, mul_eq_zero,
    pow_eq_zero_iff (Fact.out : p.Prime).ne_zero, sub_eq_zero, or_comm]

private lemma exists_nonzero_isRoot_example2Poly {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) :
    ∃ z : PadicAlgCl p, z ≠ 0 ∧ (example2Poly p s).IsRoot z := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg_deg : (X ^ p - C s⁻¹ : (PadicAlgCl p)[X]).degree ≠ 0 := by
    have hnd := natDegree_X_pow_sub_C (n := p) s⁻¹
    exact (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root (X ^ p - C s⁻¹ : (PadicAlgCl p)[X]) hg_deg
  have hzp : z ^ p = s⁻¹ :=
    sub_eq_zero.mp (by simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] using hz_root)
  exact ⟨z, fun h0 ↦ inv_ne_zero (ne_zero_of_sq_eq_p hs)
    (by rw [← hzp, h0, zero_pow (by omega : p ≠ 0)]),
    (isRoot_example2Poly_iff s z).mpr (Or.inr hzp)⟩

/-- Every nonzero root `z` of `example2Poly p s` (`s ^ 2 = p`) has norm `p ^ (1 / (2p))`. -/
theorem norm_eq_of_isRoot_example2Poly {p : ℕ} [Fact p.Prime] {s z : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) (hz : (example2Poly p s).IsRoot z) (hz0 : z ≠ 0) :
    ‖z‖ = (p : ℝ) ^ (1 / (2 * (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hzp : z ^ p = s⁻¹ := ((isRoot_example2Poly_iff s z).mp hz).resolve_left hz0
  apply (pow_left_inj₀ (norm_nonneg z) (Real.rpow_nonneg hp_pos.le _)
    (Fact.out : p.Prime).ne_zero).mp
  rw [← norm_pow, hzp, norm_inv_of_sq_eq_p hs, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  congr 1; field_simp [hp_pos.ne']

/-- Every nonzero root `z` of `example2Poly p s` (`s ^ 2 = p`) satisfies `1 < ‖z‖`. -/
theorem one_lt_norm_of_isRoot_example2Poly {p : ℕ} [Fact p.Prime] {s z : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) (hz : (example2Poly p s).IsRoot z) (hz0 : z ≠ 0) :
    1 < ‖z‖ := by
  rw [norm_eq_of_isRoot_example2Poly hs hz hz0]
  exact Real.one_lt_rpow (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
    (by have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos; positivity)

/-- For `s ^ 2 = (p : PadicAlgCl p)`, `example2Poly p s` fails
`Papers.arxiv_2106_11155.Polynomial.HasUnitDiskRoots`. -/
theorem not_hasUnitDiskRoots_example2Poly {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) : ¬ HasUnitDiskRoots (example2Poly p s) := by
  obtain ⟨z, hz0, hz⟩ := exists_nonzero_isRoot_example2Poly hs
  exact fun hunit ↦ (one_lt_norm_of_isRoot_example2Poly hs hz hz0).not_ge
    ((hasUnitDiskRoots_def (example2Poly p s)).mp hunit z hz)

/-- Critical-point characterization for `example2Poly p s` (`s ^ 2 = p`): `w` is a root of
`(example2Poly p s).derivative` iff `w = 0` or `2 * (p : PadicAlgCl p) * w ^ p = s`. -/
theorem isRoot_derivative_example2Poly_iff {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) (w : PadicAlgCl p) :
    (example2Poly p s).derivative.IsRoot w ↔ w = 0 ∨ 2 * (p : PadicAlgCl p) * w ^ p = s := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [IsRoot.def, derivative_example2Poly hs, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
    eval_mul, eval_C, eval_pow, eval_X, show 2 * p - 1 = p + (p - 1) by omega, pow_add,
    ← mul_assoc (2 * (p : PadicAlgCl p)), ← sub_mul, mul_eq_zero,
    pow_eq_zero_iff (by omega : p - 1 ≠ 0), sub_eq_zero, or_comm]

/-- For odd prime `p` and `s ^ 2 = p`, every nonzero critical point `w` of `example2Poly p s`
satisfies `‖w‖ = (p : ℝ) ^ (1 / (2 * (p : ℝ)))`. -/
theorem norm_eq_of_isRoot_derivative_example2Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {s w : PadicAlgCl p} (hs : s ^ 2 = (p : PadicAlgCl p))
    (hw : (example2Poly p s).derivative.IsRoot w) (hw0 : w ≠ 0) :
    ‖w‖ = (p : ℝ) ^ (1 / (2 * (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnorm_eq : (p : ℝ)⁻¹ * ‖w‖ ^ p = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hn := congrArg norm (((isRoot_derivative_example2Poly_iff hs w).mp hw).resolve_left hw0)
    rwa [norm_mul, norm_mul, norm_two_padicAlgCl hp2, one_mul, norm_p_padicAlgCl p, norm_pow,
      norm_of_sq_eq_p hs] at hn
  have hpow : ‖w‖ ^ p = (p : ℝ) ^ (1 / 2 : ℝ) := by
    calc ‖w‖ ^ p = (p : ℝ) ^ (1 : ℝ) * ((p : ℝ)⁻¹ * ‖w‖ ^ p) := by
          rw [Real.rpow_one]; field_simp [hp_pos.ne']
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := by rw [hnorm_eq, ← Real.rpow_add hp_pos]; norm_num
  apply (pow_left_inj₀ (norm_nonneg w) (Real.rpow_nonneg hp_pos.le _)
    (Fact.out : p.Prime).ne_zero).mp
  rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; field_simp [hp_pos.ne']

/-- For odd prime `p` and `s ^ 2 = p`, every nonzero root `z` and critical point `w` of
`example2Poly p s` satisfy `‖w - z‖ = (p : ℝ) ^ (1 / (2 * (p : ℝ)))`. -/
theorem norm_sub_eq_of_example2Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s z w : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) (hz : (example2Poly p s).IsRoot z) (hz0 : z ≠ 0)
    (hw : (example2Poly p s).derivative.IsRoot w) :
    ‖w - z‖ = (p : ℝ) ^ (1 / (2 * (p : ℝ))) := by
  have hz_norm := norm_eq_of_isRoot_example2Poly hs hz hz0
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [zero_sub, norm_neg, hz_norm]
  · have hw_norm := norm_eq_of_isRoot_derivative_example2Poly hp2 hs hw hw0
    refine le_antisymm (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max w (-z)
      |>.trans (by rw [norm_neg, hw_norm, hz_norm, max_self]))) ?_
    by_contra! hlt
    set u : PadicAlgCl p := w / z
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hu_norm : ‖u‖ = 1 := by rw [norm_div, hw_norm, hz_norm, div_self (hz_norm ▸ hz_pos.ne')]
    have hu_sub_lt : ‖u - 1‖ < 1 := by
      rw [div_sub_one hz0, norm_div, div_lt_one hz_pos, hz_norm]; exact hlt
    have hzp := ((isRoot_example2Poly_iff s z).mp hz).resolve_left hz0
    have hwp := ((isRoot_derivative_example2Poly_iff hs w).mp hw).resolve_left hw0
    have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h2up : 2 * u ^ p = 1 := mul_left_cancel₀ hp0 (calc
      (p : PadicAlgCl p) * (2 * u ^ p) = (2 * (p : PadicAlgCl p) * w ^ p) * s := by
        dsimp only [u]; rw [div_pow, hzp, div_inv_eq_mul]; ring
      _ = (p : PadicAlgCl p) * 1 := by rw [hwp, ← sq, hs, mul_one])
    have hup_sub_norm : ‖u ^ p - 1‖ = 1 := by
      have hn := congrArg norm (by linear_combination h2up : (2 : PadicAlgCl p) * (u ^ p - 1) = -1)
      rwa [norm_mul, norm_two_padicAlgCl hp2, one_mul, norm_neg, norm_one] at hn
    have hsum_le : ‖∑ k ∈ Finset.range p, u ^ k‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ by
        rw [norm_pow, hu_norm, one_pow]
    have hgeom : ‖u ^ p - 1‖ ≤ ‖u - 1‖ := by
      rw [← geom_sum_mul u p, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg (u - 1)) hsum_le
    rw [hup_sub_norm] at hgeom; exact (hgeom.trans_lt hu_sub_lt).false

/-- For odd prime `p` and `s ^ 2 = p`, `sendovRadius (example2Poly p s) = p ^ (1 / (2p))`. -/
theorem sendovRadius_example2Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) :
    sendovRadius (example2Poly p s) = (p : ℝ) ^ (1 / (2 * (p : ℝ))) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨z₁, hz₁0, hz₁⟩ := exists_nonzero_isRoot_example2Poly hs
  rw [sendovRadius_eq_iff (by rw [natDegree_example2Poly s]; omega)]
  refine ⟨fun z hz ↦ ⟨0, (isRoot_derivative_example2Poly_iff hs 0).mpr (Or.inl rfl), ?_⟩, z₁, hz₁,
    fun w hw ↦ (norm_sub_eq_of_example2Poly hp2 hs hz₁ hz₁0 hw).ge⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [sub_self, norm_zero]; positivity
  · rw [zero_sub, norm_neg, norm_eq_of_isRoot_example2Poly hs hz hz0]

/-- For odd prime `p`, `nonarchSendovBound (PadicAlgCl p) (2 * p) = p ^ (1 / (2p - 1))`. -/
theorem nonarchSendovBound_two_mul_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    nonarchSendovBound (PadicAlgCl p) (2 * p) = (p : ℝ) ^ (1 / (2 * (p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [nonarchSendovBound_def, Nat.cast_mul, Nat.cast_ofNat, norm_mul, norm_two_padicAlgCl hp2,
    one_mul, norm_p_padicAlgCl p, ← Real.rpow_neg_one, ← Real.rpow_mul hp_pos.le,
    Nat.cast_mul, Nat.cast_ofNat]; congr 1; ring

/-- For odd prime `p` and `s ^ 2 = p`, `sendovRadius (example2Poly p s)` is strictly smaller than
`nonarchSendovBound (PadicAlgCl p) (2 * p)`. -/
theorem sendovRadius_example2Poly_lt_nonarchSendovBound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {s : PadicAlgCl p} (hs : s ^ 2 = (p : PadicAlgCl p)) :
    sendovRadius (example2Poly p s) < nonarchSendovBound (PadicAlgCl p) (2 * p) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [sendovRadius_example2Poly hp2 hs, nonarchSendovBound_two_mul_prime hp2]
  exact (Real.rpow_lt_rpow_left_iff hp1).mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- For `s ^ 2 = p`, `PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff p) = -(1 / 2)`. -/
theorem padicAddValuation_coeff_example2Poly {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p}
    (hs : s ^ 2 = (p : PadicAlgCl p)) :
    PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff p) = (-(1 / 2 : ℝ) : WithTop ℝ) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hnorm : ‖(example2Poly p s).coeff p‖ = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [example2Poly_def, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by omega : p ≠ 2 * p), ite_eq_left rfl, mul_one, zero_sub, norm_neg,
      norm_inv_of_sq_eq_p hs]
  have hval : PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff p) =
      ((-(1 / 2 : ℝ) : ℝ) : WithTop ℝ) := by
    simpa only [neg_neg] using ((PadicAlgCl.padicAddValuation p).norm_eq_rpow_iff hp1
      PadicAlgCl.norm_eq_rpow_padicAddValuation).mp hnorm
  rwa [WithTop.LinearOrderedAddCommGroup.coe_neg] at hval

/-- For every prime `p`, `-(p : ℝ) / (2 * (p : ℝ) - 1) < -(1 / 2 : ℝ)`. -/
theorem neg_div_two_mul_sub_one_lt_neg_half (p : ℕ) [Fact p.Prime] :
    -(p : ℝ) / (2 * (p : ℝ) - 1) < -(1 / 2 : ℝ) := by
  have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  rw [div_lt_iff₀ (by linarith : 0 < 2 * (p : ℝ) - 1)]; linarith

/-- General disproof at every odd prime `p` on `PadicAlgCl p`: refutes
`-1 / 2 < -p / (2 * p - 1)` and verifies `example2Poly p s` (`s ^ 2 = p`) lies outside the unit
disk and fails optimality and the coefficient valuation condition. -/
theorem example2_line230_disproof {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ (-(1 / 2 : ℝ) < -(p : ℝ) / (2 * (p : ℝ) - 1)) ∧
      ∃ s : PadicAlgCl p, s ^ 2 = (p : PadicAlgCl p) ∧
        ¬ HasUnitDiskRoots (example2Poly p s) ∧ ¬ AchievesNonarchSendovBound (example2Poly p s) ∧
        PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff p) =
          (-(1 / 2 : ℝ) : WithTop ℝ) ∧
        ¬ ((∀ j : ℕ, 2 ≤ j → j ≤ (example2Poly p s).natDegree →
              ((max (0 : ℝ) (((j : ℝ) - 1) / (((example2Poly p s).natDegree : ℝ) - 1) *
                  (PadicAlgCl.padicAddValuation p
                    ((example2Poly p s).natDegree : PadicAlgCl p)).untop₀ -
                  (PadicAlgCl.padicAddValuation p (j : PadicAlgCl p)).untop₀) : ℝ) : WithTop ℝ) ≤
                PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff j)) ∧
            PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff 1) = 0 ∧
            0 ≤ PadicAlgCl.padicAddValuation p ((example2Poly p s).coeff 0)) := by
  refine ⟨(neg_div_two_mul_sub_one_lt_neg_half p).not_gt, ?_⟩
  obtain ⟨s, -, hs⟩ := exists_sq_eq_natCast_padicAlgCl p
  have hvp := padicAddValuation_coeff_example2Poly hs
  refine ⟨s, hs, not_hasUnitDiskRoots_example2Poly hs, ?_, hvp, ?_⟩
  · rw [achievesNonarchSendovBound_def, natDegree_example2Poly s]
    exact (sendovRadius_example2Poly_lt_nonarchSendovBound hp2 hs).ne
  · rintro ⟨hcoeff, -, -⟩
    have hp_val := hcoeff p (Fact.out : p.Prime).two_le (by rw [natDegree_example2Poly]; omega)
    rw [hvp, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe] at hp_val
    linarith [(max_le_iff.mp hp_val).1]

/-- Ground specialization at `p = 3` on `PadicAlgCl 3`: refutes `-1 / 2 < -3 / (2 * 3 - 1)` and
verifies `example2Poly 3 s` (`s ^ 2 = 3`) lies outside the unit disk and fails optimality. -/
theorem example2_line230_disproof_three :
    ¬ (-(1 / 2 : ℝ) < -(3 : ℝ) / (2 * (3 : ℝ) - 1)) ∧
      ∃ s : PadicAlgCl 3, s ^ 2 = (3 : PadicAlgCl 3) ∧
        ¬ HasUnitDiskRoots (example2Poly 3 s) ∧ ¬ AchievesNonarchSendovBound (example2Poly 3 s) ∧
        PadicAlgCl.padicAddValuation 3 ((example2Poly 3 s).coeff 3) = (-(1 / 2 : ℝ) : WithTop ℝ) ∧
        ¬ ((∀ j : ℕ, 2 ≤ j → j ≤ (example2Poly 3 s).natDegree →
              ((max (0 : ℝ) (((j : ℝ) - 1) / (((example2Poly 3 s).natDegree : ℝ) - 1) *
                  (PadicAlgCl.padicAddValuation 3
                    ((example2Poly 3 s).natDegree : PadicAlgCl 3)).untop₀ -
                  (PadicAlgCl.padicAddValuation 3 (j : PadicAlgCl 3)).untop₀) : ℝ) : WithTop ℝ) ≤
                PadicAlgCl.padicAddValuation 3 ((example2Poly 3 s).coeff j)) ∧
            PadicAlgCl.padicAddValuation 3 ((example2Poly 3 s).coeff 1) = 0 ∧
            0 ≤ PadicAlgCl.padicAddValuation 3 ((example2Poly 3 s).coeff 0)) := by
  simpa using example2_line230_disproof (by decide : (3 : ℕ) ≠ 2)

/-- Unit-disk non-optimal companion over `PadicAlgCl p` for any odd prime `p`: `X ^ p + X ^ 2 + X`
is monic of degree `p ≥ 3`, has unit-disk roots, satisfies `‖(p : PadicAlgCl p)‖ < 1` and
`padicAddValuation p (coeff 1) = 0`, yet fails `AchievesNonarchSendovBound` because
`padicAddValuation p (coeff 2) = 0 < 1 / (p - 1)`. -/
theorem not_achievesNonarchSendovBound_X_pow_p_add_X_sq_add_X {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    (X ^ p + X ^ 2 + X : (PadicAlgCl p)[X]).Monic ∧
      (X ^ p + X ^ 2 + X : (PadicAlgCl p)[X]).natDegree = p ∧ 3 ≤ p ∧
      HasUnitDiskRoots (X ^ p + X ^ 2 + X : (PadicAlgCl p)[X]) ∧ ‖(p : PadicAlgCl p)‖ < 1 ∧
      PadicAlgCl.padicAddValuation p ((X ^ p + X ^ 2 + X : (PadicAlgCl p)[X]).coeff 1) = 0 ∧
      PadicAlgCl.padicAddValuation p ((X ^ p + X ^ 2 + X : (PadicAlgCl p)[X]).coeff 2) <
        (((1 / ((p : ℝ) - 1) : ℝ)) : WithTop ℝ) ∧
      ¬ AchievesNonarchSendovBound (X ^ p + X ^ 2 + X : (PadicAlgCl p)[X]) := by
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  set f : (PadicAlgCl p)[X] := X ^ p + X ^ 2 + X
  have hf_eq : f = X ^ p + (X ^ 2 + X) := by dsimp only [f]; ring
  have hq_deg : (X ^ 2 + X : (PadicAlgCl p)[X]).degree < (p : WithBot ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt
      (by rw [degree_X_pow]; exact_mod_cast (by omega : 2 < p))
      (by rw [degree_X]; exact_mod_cast (by omega : 1 < p)))
  obtain ⟨hmonic, hdeg_eq⟩ := hf_eq ▸ monic_and_natDegree_X_pow_add hq_deg
  have hcoeff_eq : ∀ i : ℕ, f.coeff i =
      (if i = p then 1 else 0) + (if i = 2 then 1 else 0) + (if i = 1 then 1 else 0) := fun i ↦ by
    dsimp only [f]; simp only [coeff_add, coeff_X_pow, coeff_X]; congr 1; simp [eq_comm]
  have hroots : HasUnitDiskRoots f := by
    rw [Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hmonic, hdeg_eq]
    intro i hi; rw [hcoeff_eq i, ite_eq_right hi.ne]; rcases i with _ | _ | _ | i <;> simp
  have hv1 : PadicAlgCl.padicAddValuation p (f.coeff 1) = 0 := by
    rw [hcoeff_eq 1, ite_eq_right (by omega : 1 ≠ p)]; simp
  have hv2_coeff : PadicAlgCl.padicAddValuation p (f.coeff 2) = 0 := by
    rw [hcoeff_eq 2, ite_eq_right (by omega : 2 ≠ p)]; simp
  have hpos_bound : (0 : ℝ) < 1 / ((p : ℝ) - 1) :=
    one_div_pos.mpr (by have : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_ge; linarith)
  have hv2_lt : PadicAlgCl.padicAddValuation p (f.coeff 2) <
      (((1 / ((p : ℝ) - 1) : ℝ)) : WithTop ℝ) := by
    rw [hv2_coeff, ← WithTop.coe_zero, WithTop.coe_lt_coe]; exact hpos_bound
  have hn_lt : ‖(p : PadicAlgCl p)‖ < 1 := norm_p_lt_one_padicAlgCl p
  have hn_lt' : ‖(f.natDegree : PadicAlgCl p)‖ < 1 := by rw [hdeg_eq]; exact hn_lt
  refine ⟨hmonic, hdeg_eq, hp_ge, hroots, hn_lt, hv1, hv2_lt, ?_⟩
  rw [achievesNonarchSendovBound_iff_padicAddValuation_coeff hmonic hroots (by omega) hn_lt',
    hdeg_eq]
  rintro ⟨hcoeff, -, -⟩
  have hj2 := hcoeff 2 le_rfl (by omega)
  have hv_two : PadicAlgCl.padicAddValuation p ((2 : ℕ) : PadicAlgCl p) = 0 := by
    simpa using padicAddValuation_two hp2
  rw [PadicAlgCl.padicAddValuation_p, WithTop.untop₀_one, hv_two, WithTop.untop₀_zero, hv2_coeff,
    ← WithTop.coe_zero, WithTop.coe_le_coe, Nat.cast_ofNat,
    show ((2 : ℝ) - 1) / ((p : ℝ) - 1) * 1 - 0 = 1 / ((p : ℝ) - 1) by ring] at hj2
  exact hpos_bound.not_ge ((le_max_right 0 _).trans hj2)

end Example2

end Polynomial

end Papers.arxiv_2106_11155
