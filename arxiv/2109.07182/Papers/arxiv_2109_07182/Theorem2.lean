module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
public import Papers.arxiv_2109_07182.Z2Action
public import Papers.arxiv_2109_07182.RealizabilityHelpers
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Realizability and Root-Modulus Ratios for Even Degree and $pos + neg = 2$ (Theorem 2)

This module formalizes the definitions of Case 1 and Case 2 and Theorem 2 (`\label{tm2realroots}`,
parts (1)–(4)) of Vladimir Petrov Kostov, *The disconnectedness of certain sets defined after
uni-variate polynomials* (`arXiv:2109.07182`, CC0 1.0):

- `isCase1`, `isCase2`: the two exceptional sign-pattern configurations for even degree $d$ and
  $pos + neg = 2$.
- `theorem2_part1`: for even $d$ and $pos + neg = 2$, a compatible couple is realizable if and
  only if it is neither Case 1 nor Case 2.
- `theorem2_part2`: when the constant term is positive and outside Cases 1 and 2, any ratio
  $\rho \neq 1$ ($\rho > 0$) between the moduli of the two real roots is realizable.
- `theorem2_part3`: when $(pos, neg) = (1, 1)$ and two odd-degree monomials have opposite signs,
  any ratio $\alpha / \beta > 0$ is realizable.
- `theorem2_part4_pos`, `theorem2_part4_neg`: when $(pos, neg) = (1, 1)$ and all odd-degree
  monomials are positive (resp. negative), precisely ratios $\alpha / \beta < 1$ (resp. $> 1$) are
  realizable.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Section 2 (`\label{tm2realroots}`, lines 360–391).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Case 1 and Case 2 sign-pattern configurations (`disconnect.tex:360-367`) -/

/-- Exceptional configuration **Case 1)** for even degree $d$ and $pos + neg = 2$: positive
constant term, $(pos, neg) = (2, 0)$, all odd-degree coefficients positive, and at least one
even-degree coefficient negative (`disconnect.tex:360-367`). -/
def isCase1 {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) : Prop :=
  σ.signs 0 = true ∧ pos = 2 ∧ neg = 0 ∧
    (∀ j : Fin d, Odd j.val → σ.signs j.castSucc = true) ∧
    ∃ j : Fin d, Even j.val ∧ σ.signs j.castSucc = false

/-- Exceptional configuration **Case 2)** for even degree $d$ and $pos + neg = 2$: positive
constant term, $(pos, neg) = (0, 2)$, all odd-degree coefficients negative, and at least one
even-degree coefficient negative (`disconnect.tex:360-367`). -/
def isCase2 {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) : Prop :=
  σ.signs 0 = true ∧ pos = 0 ∧ neg = 2 ∧
    (∀ j : Fin d, Odd j.val → σ.signs j.castSucc = false) ∧
    ∃ j : Fin d, Even j.val ∧ σ.signs j.castSucc = false

theorem isCase1_def {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) :
    isCase1 σ pos neg ↔
      σ.signs 0 = true ∧ pos = 2 ∧ neg = 0 ∧
        (∀ j : Fin d, Odd j.val → σ.signs j.castSucc = true) ∧
        ∃ j : Fin d, Even j.val ∧ σ.signs j.castSucc = false :=
  Iff.rfl

theorem isCase2_def {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) :
    isCase2 σ pos neg ↔
      σ.signs 0 = true ∧ pos = 0 ∧ neg = 2 ∧
        (∀ j : Fin d, Odd j.val → σ.signs j.castSucc = false) ∧
        ∃ j : Fin d, Even j.val ∧ σ.signs j.castSucc = false :=
  Iff.rfl

private lemma negateSignPattern_even_of_even {d : ℕ} (hd : Even d) (σ : SignPattern d)
    {j : Fin d} (hj : Even j.val) :
    (negateSignPattern σ).signs j.castSucc = σ.signs j.castSucc := by
  have hsub : Even (d - j.val) := (Nat.even_sub j.isLt.le).mpr ⟨fun _ ↦ hj, fun _ ↦ hd⟩
  simp [negateSignPattern_signs, hsub]

private lemma negateSignPattern_odd_of_even {d : ℕ} (hd : Even d) (σ : SignPattern d)
    {j : Fin d} (hj : Odd j.val) :
    (negateSignPattern σ).signs j.castSucc = !(σ.signs j.castSucc) := by
  have hnot : ¬ Even (d - j.val) := by
    rw [Nat.even_sub j.isLt.le]
    exact fun h ↦ (Nat.not_even_iff_odd.mpr hj) (h.mp hd)
  simp [negateSignPattern_signs, hnot]

/-- When $d$ is even, `negateSignPattern` swaps `isCase1` and `isCase2` (with $(pos, neg)$
swapped). -/
theorem isCase1_negateSignPattern_iff {d : ℕ} (hd : Even d) (σ : SignPattern d) (pos neg : ℕ) :
    isCase1 (negateSignPattern σ) neg pos ↔ isCase2 σ pos neg := by
  simp only [isCase1, isCase2]
  have h0 : (negateSignPattern σ).signs 0 = σ.signs 0 := by
    simp [negateSignPattern_signs, hd]
  rw [h0]
  constructor
  · rintro ⟨hs0, rfl, rfl, hodd, j, hj_ev, hj_f⟩
    refine ⟨hs0, rfl, rfl, fun i hi ↦ ?_, j, hj_ev, ?_⟩
    · have hi' := hodd i hi
      rw [negateSignPattern_odd_of_even hd σ hi] at hi'
      simpa using hi'
    · rwa [negateSignPattern_even_of_even hd σ hj_ev] at hj_f
  · rintro ⟨hs0, rfl, rfl, hodd, j, hj_ev, hj_f⟩
    refine ⟨hs0, rfl, rfl, fun i hi ↦ ?_, j, hj_ev, ?_⟩
    · rw [negateSignPattern_odd_of_even hd σ hi, hodd i hi]
      rfl
    · rwa [negateSignPattern_even_of_even hd σ hj_ev]

/-- When $d$ is even, `negateSignPattern` swaps `isCase2` and `isCase1` (with $(pos, neg)$
swapped). -/
theorem isCase2_negateSignPattern_iff {d : ℕ} (hd : Even d) (σ : SignPattern d) (pos neg : ℕ) :
    isCase2 (negateSignPattern σ) neg pos ↔ isCase1 σ pos neg := by
  have h := isCase1_negateSignPattern_iff hd (negateSignPattern σ) neg pos
  rw [negateSignPattern_negateSignPattern] at h
  exact h.symm

/-! ### Private parity and realization helpers -/

private lemma theorem2_case1_not_realizable {d : ℕ} (hd : Even d) {σ : SignPattern d}
    {pos neg : ℕ} (hcompat : IsCompatible σ pos neg) (hsum : pos + neg = 2)
    (hc1 : isCase1 σ pos neg) :
    ¬ IsRealizable σ pos neg := by
  obtain ⟨hd2, _⟩ := compat_even_deg_sum_two hsum hcompat
  rcases hc1 with ⟨h0, rfl, rfl, hodd, _⟩
  intro hreal
  rw [isRealizable_iff] at hreal
  rcases hreal with ⟨a, ha⟩
  rw [realizes_iff, mem_R3_iff] at ha
  rcases ha with ⟨_, hsign, hpos_cnt, hneg_cnt⟩
  set P := polyOf a
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP0 : 0 < P.eval 0 := by
    rw [eval_polyOf_zero_of_pos (by omega)]
    have h1 := (hasSignPattern_iff.mp hsign ⟨0, by omega⟩)
    have hdec : decide (0 < a ⟨0, by omega⟩) = true := by simpa [h0] using h1.2
    exact of_decide_eq_true hdec
  have hpos_ex : ∃ r ∈ P.roots, 0 < r := by
    refine Multiset.countP_pos.mp ?_
    rw [← posRoots_def, hpos_cnt]
    omega
  obtain ⟨r, hr_mem, hr_pos⟩ := hpos_ex
  have hr_ev : P.eval r = 0 := (mem_roots hP_ne).mp hr_mem
  have hneg_r_pos : 0 < P.eval (-r) := by
    by_contra hle
    push Not at hle
    have hne : P.eval (-r) ≠ 0 := by
      intro hev
      have hmem : -r ∈ P.roots := (mem_roots hP_ne).mpr hev
      have hcnt : 0 < negRoots P := by
        rw [negRoots_def, Multiset.countP_pos]
        exact ⟨-r, hmem, neg_lt_zero.mpr hr_pos⟩
      omega
    have hlt : P.eval (-r) < 0 := lt_of_le_of_ne hle hne
    obtain ⟨y, hy_mem, hy_ev⟩ :=
      exists_root_Ioo_of_mul_neg P (neg_lt_zero.mpr hr_pos) (mul_neg_of_neg_of_pos hlt hP0)
    have hmem : y ∈ P.roots := (mem_roots hP_ne).mpr hy_ev
    have hcnt : 0 < negRoots P := by
      rw [negRoots_def, Multiset.countP_pos]
      exact ⟨y, hmem, hy_mem.2⟩
    omega
  have hdiff : 0 < P.eval r - P.eval (-r) := by
    rw [eval_sub_eval_neg_of_even hd a r]
    refine mul_pos two_pos (Finset.sum_pos' (fun j hj ↦ ?_) ?_)
    · have hj_odd : Odd j.val := (Finset.mem_filter.mp hj).2
      have haj : 0 < a j := by
        have hdec : decide (0 < a j) = true := by
          rw [(hasSignPattern_iff.mp hsign j).2, hodd j hj_odd]
        exact of_decide_eq_true hdec
      exact (mul_pos haj (pow_pos hr_pos j.val)).le
    · refine ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.odd_iff.mpr rfl⟩, ?_⟩
      have haj : 0 < a ⟨1, by omega⟩ := by
        have hdec : decide (0 < a ⟨1, by omega⟩) = true := by
          rw [(hasSignPattern_iff.mp hsign ⟨1, by omega⟩).2,
            hodd ⟨1, by omega⟩ (Nat.odd_iff.mpr rfl)]
        exact of_decide_eq_true hdec
      exact mul_pos haj (pow_pos hr_pos 1)
  linarith

private lemma exists_odd_false_of_pos2_not_case1 {d : ℕ} {σ : SignPattern d}
    (hc : 2 ≤ σ.signChanges) (h0 : σ.signs 0 = true) (hnc1 : ¬ isCase1 σ 2 0) :
    ∃ j : Fin d, Odd j.val ∧ σ.signs j.castSucc = false := by
  by_contra hall
  push Not at hall
  obtain ⟨j, hj⟩ := exists_false_of_two_signChanges hc
  have hnot_odd : ¬ Odd j.val := fun hodd ↦ by
    have := hall j hodd
    simp [this] at hj
  have hev : Even j.val := Nat.not_odd_iff_even.mp hnot_odd
  apply hnc1
  refine ⟨h0, rfl, rfl, fun i hi ↦ ?_, j, hev, hj⟩
  cases hs : σ.signs i.castSucc
  · exact False.elim (hall i hi hs)
  · rfl

private lemma odd_sub_one_of_even {d : ℕ} (hd : Even d) (hd1 : 1 ≤ d) : Odd (d - 1) := by
  rcases Nat.even_or_odd (d - 1) with hev | hodd
  · exact False.elim ((Nat.not_even_iff_odd.mpr
      ((Nat.sub_add_cancel hd1) ▸ hev.add_odd (by decide : Odd 1))) hd)
  · exact hodd

private lemma odd_pow_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) {k : ℕ} (hk : Odd k) :
    x ^ k ≤ 0 := by
  have hneg : x = -(-x) := (neg_neg x).symm
  rw [hneg, hk.neg_pow]
  exact neg_nonpos.mpr (pow_nonneg (neg_nonneg.mpr hx) k)

private lemma even_pow_sub_one_pos {x : ℝ} (hx : x < -1) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    1 < x ^ k := by
  have hneg : x = -(-x) := (neg_neg x).symm
  rw [hneg, hk.neg_pow]
  exact one_lt_pow₀ (by linarith) hk0

private lemma realizes_from_perturbed {d pos neg : ℕ} {R : ℝ[X]} {σ : SignPattern d}
    (hdeg : R.natDegree = d) (hlc : 0 < R.leadingCoeff)
    (hsign : HasSignPattern (coeffsOf d R) σ) (hcard : R.roots.card ≤ pos + neg)
    (Spos : Finset ℝ) (hSpos_card : Spos.card = pos)
    (hSpos : ∀ r ∈ Spos, 0 < r ∧ R.IsRoot r)
    (Sneg : Finset ℝ) (hSneg_card : Sneg.card = neg)
    (hSneg : ∀ r ∈ Sneg, r < 0 ∧ R.IsRoot r) :
    ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧ ∀ x : ℝ, (polyOf a).IsRoot x ↔ R.IsRoot x := by
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  let M := normalizeMonic R
  let a := coeffsOf d M
  have hM_mon : M.Monic := normalizeMonic_monic hR_ne
  have hM_deg : M.natDegree = d := by rw [normalizeMonic_natDegree hR_ne, hdeg]
  have ha_poly : polyOf a = M := polyOf_coeffsOf hM_mon hM_deg
  have ha_sign : HasSignPattern a σ := hasSignPattern_coeffsOf_normalizeMonic hlc hsign
  have ha_card : (polyOf a).roots.card ≤ pos + neg := by
    rwa [ha_poly, normalizeMonic_roots hR_ne]
  have hiff : ∀ x : ℝ, (polyOf a).IsRoot x ↔ R.IsRoot x := by
    intro x
    rw [IsRoot.def, IsRoot.def, ha_poly, normalizeMonic_eval,
      mul_eq_zero, inv_eq_zero, or_iff_right hlc.ne']
  refine ⟨a, realizes_of_bounds ha_sign ha_card Spos hSpos_card ?_ Sneg hSneg_card ?_, hiff⟩
  · exact fun r hr ↦ ⟨(hSpos r hr).1, (hiff r).mpr (hSpos r hr).2⟩
  · exact fun r hr ↦ ⟨(hSneg r hr).1, (hiff r).mpr (hSneg r hr).2⟩

private lemma exists_pow_eq_linear {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    ∃ x_c > 0, (x_c ^ m : ℝ) = c := by
  let M : ℝ := max 1 (c + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hf_cont : ContinuousOn (fun x : ℝ ↦ x ^ m) (Icc 0 M) :=
    (continuous_pow m).continuousOn
  have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
  have hM_ge : c < M ^ m := by
    have hle : M ≤ M ^ m := le_self_pow₀ hM1 (by omega)
    have hlt : c < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    linarith
  obtain ⟨x_c, hx_mem, hx_eq⟩ := intermediate_value_Ioo hMpos.le hf_cont ⟨by linarith, hM_ge⟩
  exact ⟨x_c, hx_mem.1, hx_eq⟩

/-! ### Shared perturbation helper and core construction for $(2, 0)$ with ratio $r > 1$ -/

private lemma realizes_from_perturbation_two_roots {d pos neg : ℕ} (hd2 : 2 ≤ d)
    {σ : SignPattern d} (V₀ Q : ℝ[X])
    (hV₀_deg : V₀.natDegree = d) (hV₀_lc : 0 < V₀.leadingCoeff)
    (hV₀_roots_le : V₀.roots.card ≤ 2)
    (hV₀_signs : ∀ j : Fin d, V₀.coeff j.val ≠ 0 →
      decide (0 < V₀.coeff j.val) = σ.signs j.castSucc)
    (hQ_deg : Q.natDegree ≤ d) (hQ_lc : 0 ≤ Q.coeff d)
    (hQ_zero : ∀ j : Fin d, V₀.coeff j.val = 0 → Q.coeff j.val = stdWitness σ j)
    (hsum : pos + neg = 2)
    (Spos : Finset ℝ) (hSpos_card : Spos.card = pos)
    (hSpos : ∀ r ∈ Spos, 0 < r ∧ V₀.IsRoot r ∧ Q.IsRoot r)
    (Sneg : Finset ℝ) (hSneg_card : Sneg.card = neg)
    (hSneg : ∀ r ∈ Sneg, r < 0 ∧ V₀.IsRoot r ∧ Q.IsRoot r) :
    ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧
      (∀ r ∈ Spos, (polyOf a).IsRoot r) ∧ (∀ r ∈ Sneg, (polyOf a).IsRoot r) := by
  have hV₀_ne : V₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hV₀_lc.ne'
  have hV₀_nr :
      d - 2 ≤ ((V₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have h := nonreal_card_eq_sub_roots_card hV₀_ne hV₀_deg
    omega
  obtain ⟨δ_nr, hδ_nr_pos, hnr_pert⟩ :=
    exists_small_perturbation_roots_le V₀ Q hV₀_ne hV₀_deg hd2 hV₀_nr
  have hd_pos : 0 < d := by omega
  let huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let f : Fin d → ℝ := fun j ↦
    if V₀.coeff j.val = 0 then 1 else |V₀.coeff j.val| / (|Q.coeff j.val| + 1)
  let δ_s : ℝ := Finset.univ.inf' huniv_ne f
  have hδ_s_pos : 0 < δ_s := by
    refine (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ ?_
    dsimp [f]
    split_ifs with hz
    · exact zero_lt_one
    · exact div_pos (abs_pos.mpr hz) (by linarith [abs_nonneg (Q.coeff j.val)])
  let η : ℝ := min δ_nr δ_s / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_nr : |η| < δ_nr := by
    rw [abs_of_pos hη_pos]
    exact lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_left _ _)
  have hη_lt_s : η < δ_s := lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_right _ _)
  let R : ℝ[X] := V₀ + C η * Q
  have hR_coeff_d : R.coeff d = V₀.leadingCoeff + η * Q.coeff d := by
    rw [coeff_add, coeff_C_mul, ← hV₀_deg, leadingCoeff]
  have hR_coeff_d_pos : 0 < R.coeff d := by
    rw [hR_coeff_d]
    linarith [mul_nonneg hη_pos.le hQ_lc]
  have hR_deg : R.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero hR_coeff_d_pos.ne')
    rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hm), mul_zero, add_zero]
  have hR_lc : 0 < R.leadingCoeff := by rwa [leadingCoeff, hR_deg]
  have hR_card : R.roots.card ≤ pos + neg := by
    rw [hsum]
    exact hnr_pert η hη_lt_nr hR_deg
  have hR_sign : HasSignPattern (coeffsOf d R) σ := by
    rw [hasSignPattern_iff]
    intro j
    rw [coeffsOf_apply, coeff_add, coeff_C_mul]
    by_cases hz : V₀.coeff j.val = 0
    · rw [hz, zero_add, hQ_zero j hz]
      have hstd := hasSignPattern_iff.mp (hasSignPattern_stdWitness σ) j
      refine ⟨mul_ne_zero hη_pos.ne' hstd.1, ?_⟩
      have hdec : decide (0 < η * stdWitness σ j) = decide (0 < stdWitness σ j) := by
        rw [decide_eq_decide]
        exact mul_pos_iff_of_pos_left hη_pos
      rw [hdec]
      exact hstd.2
    · have htj : η < |V₀.coeff j.val| / (|Q.coeff j.val| + 1) := by
        have h1 : δ_s ≤ f j := Finset.inf'_le f (Finset.mem_univ j)
        simpa [f, hz] using lt_of_lt_of_le hη_lt_s h1
      have hbound : |η * Q.coeff j.val| < |V₀.coeff j.val| := by
        rw [abs_mul, abs_of_pos hη_pos]
        have h1 : η * (|Q.coeff j.val| + 1) < |V₀.coeff j.val| :=
          (lt_div_iff₀ (by linarith [abs_nonneg (Q.coeff j.val)])).mp htj
        nlinarith [abs_nonneg (Q.coeff j.val)]
      have hV₀_dec := hV₀_signs j hz
      rcases lt_trichotomy (V₀.coeff j.val) 0 with hvn | h0 | hvp
      · have hneg : V₀.coeff j.val + η * Q.coeff j.val < 0 := by
          rw [abs_of_neg hvn] at hbound
          linarith [le_abs_self (η * Q.coeff j.val)]
        refine ⟨hneg.ne, ?_⟩
        rw [← hV₀_dec]
        simp [not_lt.mpr hvn.le, not_lt.mpr hneg.le]
      · exact False.elim (hz h0)
      · have hpos : 0 < V₀.coeff j.val + η * Q.coeff j.val := by
          rw [abs_of_pos hvp] at hbound
          linarith [neg_abs_le (η * Q.coeff j.val)]
        refine ⟨hpos.ne', ?_⟩
        rw [← hV₀_dec]
        simp [hvp, hpos]
  have hR_root : ∀ r : ℝ, V₀.IsRoot r → Q.IsRoot r → R.IsRoot r := fun r hrV hrQ ↦ by
    rw [IsRoot.def, eval_add, eval_mul, eval_C, hrV.eq_zero, hrQ.eq_zero, mul_zero, add_zero]
  obtain ⟨a, ha_real, ha_iff⟩ := realizes_from_perturbed hR_deg hR_lc hR_sign hR_card
    Spos hSpos_card (fun r hr ↦ ⟨(hSpos r hr).1, hR_root r (hSpos r hr).2.1 (hSpos r hr).2.2⟩)
    Sneg hSneg_card (fun r hr ↦ ⟨(hSneg r hr).1, hR_root r (hSneg r hr).2.1 (hSneg r hr).2.2⟩)
  exact ⟨a, ha_real,
    fun r hr ↦ (ha_iff r).mpr (hR_root r (hSpos r hr).2.1 (hSpos r hr).2.2),
    fun r hr ↦ (ha_iff r).mpr (hR_root r (hSneg r hr).2.1 (hSneg r hr).2.2)⟩

private lemma theorem2_pos2_realizes_gt {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {σ : SignPattern d} (h0 : σ.signs 0 = true)
    (j₀ : Fin d) (hj₀_odd : Odd j₀.val) (hj₀_f : σ.signs j₀.castSucc = false)
    {r : ℝ} (hr : 1 < r) :
    ∃ a : Fin d → ℝ, Realizes a σ 2 0 ∧ (polyOf a).IsRoot 1 ∧ (polyOf a).IsRoot r := by
  let k : ℕ := j₀.val
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [k, h] at hj₀_odd)
  have hk_lt : k < d := j₀.isLt
  have hrk_gt : 1 < r ^ k := one_lt_pow₀ hr (by omega)
  have hrd_gt : r ^ k < r ^ d := pow_lt_pow_right₀ hr hk_lt
  let A₀ : ℝ := (r ^ d - 1) / (r ^ k - 1)
  let C₀ : ℝ := A₀ - 1
  have hA₀_pos : 0 < A₀ := div_pos (by linarith) (by linarith)
  have hC₀_eq : C₀ = (r ^ d - r ^ k) / (r ^ k - 1) := by
    dsimp [C₀, A₀]
    field_simp [sub_ne_zero.mpr hrk_gt.ne']
    ring
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀_eq]
    exact div_pos (by linarith) (by linarith)
  let V₀ : ℝ[X] := X ^ d - C A₀ * X ^ k + C C₀
  have hV₀_coeff : ∀ m : ℕ, V₀.coeff m =
      (if m = d then 1 else 0) - (if m = k then A₀ else 0) + (if m = 0 then C₀ else 0) := by
    intro m
    simp only [V₀, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]
    by_cases hmd : m = d <;> by_cases hmk : m = k <;> by_cases hm0 : m = 0 <;>
      simp [hmd, hmk, hm0]
  have hV₀_deg : V₀.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hV₀_coeff]
      simp [show m ≠ d by omega, show m ≠ k by omega, show m ≠ 0 by omega]
    · rw [hV₀_coeff]
      simp [show d ≠ k by omega, show d ≠ 0 by omega]
  have hV₀_lc : V₀.leadingCoeff = 1 := by
    rw [leadingCoeff, hV₀_deg, hV₀_coeff]
    simp [show d ≠ k by omega, show d ≠ 0 by omega]
  have hV₀_ne : V₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hV₀_lc]; exact one_ne_zero)
  have hV₀_1 : V₀.eval 1 = 0 := by
    simp only [V₀, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_pow, mul_one]
    dsimp [C₀]
    ring
  have hV₀_r : V₀.eval r = 0 := by
    simp only [V₀, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    dsimp [C₀, A₀]
    field_simp [sub_ne_zero.mpr hrk_gt.ne']
    ring
  have hV₀_nonpos : ∀ x ≤ 0, 0 < V₀.eval x := by
    intro x hx
    simp only [V₀, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    have h1 : 0 ≤ x ^ d := hd.pow_nonneg x
    have h2 : x ^ k ≤ 0 := odd_pow_nonpos_of_nonpos hx hj₀_odd
    nlinarith
  have hV₀_deriv : ∀ x : ℝ, (derivative V₀).eval x =
      (d : ℝ) * x ^ (d - 1) - (k : ℝ) * A₀ * x ^ (k - 1) := by
    intro x
    dsimp [V₀]
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X_pow,
      derivative_C, add_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    ring
  obtain ⟨x_c, hx_c_pos, hx_c_eq⟩ := exists_pow_eq_linear (m := d - k) (by omega)
    (div_pos (mul_pos (Nat.cast_pos.mpr hk_ge1) hA₀_pos)
      (Nat.cast_pos.mpr (by omega : 0 < d)))
  have hx_c_mul : (d : ℝ) * x_c ^ (d - k) = (k : ℝ) * A₀ := by
    rw [hx_c_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0))]
  have hderiv_fac : ∀ x : ℝ, (derivative V₀).eval x =
      x ^ (k - 1) * ((d : ℝ) * x ^ (d - k) - (k : ℝ) * A₀) := by
    intro x
    rw [hV₀_deriv]
    have hpow : x ^ (d - 1) = x ^ (k - 1) * x ^ (d - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  have hanti : StrictAntiOn (fun x ↦ V₀.eval x) (Icc 0 x_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x_c) V₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [Polynomial.deriv, hderiv_fac]
    refine mul_neg_of_pos_of_neg (pow_pos hx.1 _) ?_
    have hpow : x ^ (d - k) < x_c ^ (d - k) :=
      pow_lt_pow_left₀ hx.2 hx.1.le (by omega)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith [mul_lt_mul_of_pos_left hpow hd_pos]
  have hmono : StrictMonoOn (fun x ↦ V₀.eval x) (Ici x_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x_c) V₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [Polynomial.deriv, hderiv_fac]
    refine mul_pos (pow_pos (hx_c_pos.trans hx) _) ?_
    have hpow : x_c ^ (d - k) < x ^ (d - k) :=
      pow_lt_pow_left₀ hx hx_c_pos.le (by omega)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith [mul_lt_mul_of_pos_left hpow hd_pos]
  have hx_c_gt1 : 1 < x_c := by
    by_contra hle
    push Not at hle
    have hlt := hmono (show (1 : ℝ) ∈ Ici x_c from hle) (show r ∈ Ici x_c from hle.trans hr.le) hr
    linarith [hV₀_1, hV₀_r]
  have hx_c_lt_r : x_c < r := by
    by_contra hle
    push Not at hle
    have hlt := hanti (show (1 : ℝ) ∈ Icc 0 x_c from ⟨zero_le_one, hx_c_gt1.le⟩)
      (show r ∈ Icc 0 x_c from ⟨by linarith, hle⟩) hr
    linarith [hV₀_1, hV₀_r]
  have hV₀_roots_le : V₀.roots.card ≤ 2 := by
    have hsub : V₀.roots.toFinset ⊆ {1, r} := by
      intro y hy
      have hy_ev : V₀.eval y = 0 := (mem_roots hV₀_ne).mp (Multiset.mem_toFinset.mp hy)
      have hy_pos : 0 < y := by
        by_contra hle
        linarith [hV₀_nonpos y (not_lt.mp hle)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_total y x_c with hyx | hxy
      · left
        exact hanti.injOn ⟨hy_pos.le, hyx⟩ ⟨zero_le_one, hx_c_gt1.le⟩ (hy_ev.trans hV₀_1.symm)
      · right
        exact hmono.injOn hxy hx_c_lt_r.le (hy_ev.trans hV₀_r.symm)
    have hnodup : V₀.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_cases hy : V₀.eval y = 0
      · refine rootMultiplicity_le_one_of_deriv_ne_zero ?_
        have hy_mem : y ∈ V₀.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((mem_roots hV₀_ne).mpr hy)
        have hy_pair := hsub hy_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pair
        rcases hy_pair with hy1 | hyr
        · rw [hy1, hderiv_fac]
          have h1 : (1 : ℝ) ^ (k - 1) * ((d : ℝ) * (1 : ℝ) ^ (d - k) - (k : ℝ) * A₀) < 0 := by
            refine mul_neg_of_pos_of_neg (pow_pos zero_lt_one _) ?_
            have hpow : (1 : ℝ) ^ (d - k) < x_c ^ (d - k) :=
              pow_lt_pow_left₀ hx_c_gt1 zero_le_one (by omega)
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
            linarith [mul_lt_mul_of_pos_left hpow hd_pos]
          exact h1.ne
        · rw [hyr, hderiv_fac]
          have h1 : 0 < r ^ (k - 1) * ((d : ℝ) * r ^ (d - k) - (k : ℝ) * A₀) := by
            refine mul_pos (pow_pos (by linarith) _) ?_
            have hpow : x_c ^ (d - k) < r ^ (d - k) :=
              pow_lt_pow_left₀ hx_c_lt_r hx_c_pos.le (by omega)
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
            linarith [mul_lt_mul_of_pos_left hpow hd_pos]
          exact h1.ne'
      · rw [Polynomial.rootMultiplicity_eq_zero hy]
        exact zero_le_one
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  let P₁ : ℝ[X] := polyOf (stdWitness σ)
  let ΔA : ℝ := (P₁.eval r - P₁.eval 1) / (r ^ k - 1)
  let ΔC : ℝ := ΔA - P₁.eval 1
  let Q : ℝ[X] := P₁ - C ΔA * X ^ k + C ΔC
  have hQ_1 : Q.eval 1 = 0 := by
    simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    dsimp [ΔC]
    ring
  have hQ_r : Q.eval r = 0 := by
    simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    dsimp [ΔC, ΔA]
    field_simp [sub_ne_zero.mpr hrk_gt.ne']
    ring
  have hV₀_signs : ∀ j : Fin d, V₀.coeff j.val ≠ 0 →
      decide (0 < V₀.coeff j.val) = σ.signs j.castSucc := by
    intro j hj
    have hj_ne_d : j.val ≠ d := by omega
    by_cases hjk : j.val = k
    · have hj_eq : j = j₀ := Fin.ext hjk
      have hval : V₀.coeff j.val = -A₀ := by
        rw [hV₀_coeff, hjk]; simp [show k ≠ d by omega, show k ≠ 0 by omega]
      rw [hval, hj_eq, hj₀_f]
      exact decide_eq_false (by linarith)
    · by_cases hj0 : j.val = 0
      · have hj_eq : j.castSucc = 0 := Fin.ext hj0
        have hval : V₀.coeff j.val = C₀ := by
          rw [hV₀_coeff, hj0]; simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega]
        rw [hval, hj_eq, h0]
        exact decide_eq_true hC₀_pos
      · exfalso; apply hj; rw [hV₀_coeff]; simp [hj_ne_d, hjk, hj0]
  have hQ_deg : Q.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    rw [coeff_polyOf_of_gt _ hm]
    simp [show m ≠ k by omega, show m ≠ 0 by omega]
  have hQ_lc : 0 ≤ Q.coeff d := by
    simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, P₁,
      coeff_polyOf_self, show d ≠ k by omega, show d ≠ 0 by omega, ↓reduceIte,
      mul_zero, sub_zero, add_zero, zero_le_one]
  have hQ_zero : ∀ j : Fin d, V₀.coeff j.val = 0 → Q.coeff j.val = stdWitness σ j := by
    intro j hj
    have hjk : j.val ≠ k := by
      intro h
      rw [hV₀_coeff, h] at hj
      simp [show k ≠ d by omega, show k ≠ 0 by omega] at hj
      exact hA₀_pos.ne' (by linarith)
    have hj0 : j.val ≠ 0 := by
      intro h
      rw [hV₀_coeff, h] at hj
      have hC₀_eq0 : C₀ = 0 := by
        simpa [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega] using hj
      exact hC₀_pos.ne' hC₀_eq0
    simp [Q, coeff_C, hjk, hj0, P₁, coeff_polyOf_of_lt _ j.2]
  obtain ⟨a, ha_real, ha_pos, _⟩ :=
    realizes_from_perturbation_two_roots hd2 V₀ Q hV₀_deg (by rw [hV₀_lc]; exact zero_lt_one)
      hV₀_roots_le hV₀_signs hQ_deg hQ_lc hQ_zero rfl
      {1, r} (Finset.card_pair hr.ne) (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨zero_lt_one, hV₀_1, hQ_1⟩
        · exact ⟨by linarith, hV₀_r, hQ_r⟩)
      ∅ Finset.card_empty (by simp)
  exact ⟨a, ha_real, ha_pos 1 (Finset.mem_insert_self 1 _),
    ha_pos r (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))⟩

/-! ### Core constructions for $(1, 1)$ -/

private lemma theorem2_pos1_neg1_lt {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {σ : SignPattern d} (h0 : σ.signs 0 = false)
    (j₁ : Fin d) (hj₁_odd : Odd j₁.val) (hj₁_t : σ.signs j₁.castSucc = true)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ a : Fin d → ℝ, Realizes a σ 1 1 ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (polyOf a).IsRoot α ∧ (polyOf a).IsRoot (-β) ∧
        α / β = r := by
  let k : ℕ := j₁.val
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [k, h] at hj₁_odd)
  have hk_lt : k < d := j₁.isLt
  have hrd_lt : r ^ d < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hrk_pos : 0 < r ^ k := pow_pos hr0 k
  let A₀ : ℝ := (1 - r ^ d) / (1 + r ^ k)
  let C₀ : ℝ := 1 - A₀
  have hA₀_pos : 0 < A₀ := div_pos (by linarith) (by linarith)
  have hC₀_eq : C₀ = (r ^ d + r ^ k) / (1 + r ^ k) := by
    dsimp [C₀, A₀]
    field_simp [show 1 + r ^ k ≠ 0 by linarith]
    ring
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀_eq]
    exact div_pos (by linarith [pow_pos hr0 d]) (by linarith)
  let V₀ : ℝ[X] := X ^ d + C A₀ * X ^ k - C C₀
  have hV₀_coeff : ∀ m : ℕ, V₀.coeff m =
      (if m = d then 1 else 0) + (if m = k then A₀ else 0) - (if m = 0 then C₀ else 0) := by
    intro m
    simp only [V₀, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]
    by_cases hmd : m = d <;> by_cases hmk : m = k <;> by_cases hm0 : m = 0 <;>
      simp [hmd, hmk, hm0]
  have hV₀_deg : V₀.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hV₀_coeff]
      simp [show m ≠ d by omega, show m ≠ k by omega, show m ≠ 0 by omega]
    · rw [hV₀_coeff]
      simp [show d ≠ k by omega, show d ≠ 0 by omega]
  have hV₀_lc : V₀.leadingCoeff = 1 := by
    rw [leadingCoeff, hV₀_deg, hV₀_coeff]
    simp [show d ≠ k by omega, show d ≠ 0 by omega]
  have hV₀_ne : V₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hV₀_lc]; exact one_ne_zero)
  have hV₀_r : V₀.eval r = 0 := by
    simp only [V₀, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    dsimp [C₀, A₀]
    field_simp [show 1 + r ^ k ≠ 0 by linarith]
    ring
  have hV₀_neg1 : V₀.eval (-1) = 0 := by
    simp only [V₀, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    rw [hd.neg_one_pow, hj₁_odd.neg_one_pow]
    dsimp [C₀]
    ring
  have hV₀_deriv : ∀ x : ℝ, (derivative V₀).eval x =
      (d : ℝ) * x ^ (d - 1) + (k : ℝ) * A₀ * x ^ (k - 1) := by
    intro x
    dsimp [V₀]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul_X_pow,
      derivative_C, sub_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hmono_pos : StrictMonoOn (fun x ↦ V₀.eval x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) V₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [Polynomial.deriv, hV₀_deriv]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h1 : 0 < (d : ℝ) * x ^ (d - 1) := mul_pos hd_pos (pow_pos hx _)
    have h2 : 0 ≤ (k : ℝ) * A₀ * x ^ (k - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hA₀_pos.le) (pow_nonneg hx.le _)
    linarith
  let W : ℝ[X] := V₀.comp (-X)
  have hW_eq : W = X ^ d - C A₀ * X ^ k - C C₀ := by
    simp only [W, V₀, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    rw [hd.neg_pow, hj₁_odd.neg_pow]
    ring
  have hW_eval : ∀ y : ℝ, W.eval y = V₀.eval (-y) := fun y ↦ by simp [W]
  have hW_deriv : ∀ y : ℝ, (derivative W).eval y =
      y ^ (k - 1) * ((d : ℝ) * y ^ (d - k) - (k : ℝ) * A₀) := by
    intro y
    have h1 : (derivative W).eval y = (d : ℝ) * y ^ (d - 1) - (k : ℝ) * A₀ * y ^ (k - 1) := by
      rw [hW_eq]
      simp only [derivative_sub, derivative_X_pow, derivative_C_mul_X_pow, derivative_C,
        sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [h1]
    have hpow : y ^ (d - 1) = y ^ (k - 1) * y ^ (d - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  obtain ⟨y_c, hy_c_pos, hy_c_eq⟩ := exists_pow_eq_linear (m := d - k) (by omega)
    (div_pos (mul_pos (Nat.cast_pos.mpr hk_ge1) hA₀_pos)
      (Nat.cast_pos.mpr (by omega : 0 < d)))
  have hy_c_mul : (d : ℝ) * y_c ^ (d - k) = (k : ℝ) * A₀ := by
    rw [hy_c_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0))]
  have hW_anti : StrictAntiOn (fun y ↦ W.eval y) (Icc 0 y_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 y_c) W.continuous.continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [Polynomial.deriv, hW_deriv]
    refine mul_neg_of_pos_of_neg (pow_pos hy.1 _) ?_
    have hpow : y ^ (d - k) < y_c ^ (d - k) := pow_lt_pow_left₀ hy.2 hy.1.le (by omega)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith [mul_lt_mul_of_pos_left hpow hd_pos]
  have hW_mono : StrictMonoOn (fun y ↦ W.eval y) (Ici y_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici y_c) W.continuous.continuousOn fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [Polynomial.deriv, hW_deriv]
    refine mul_pos (pow_pos (hy_c_pos.trans hy) _) ?_
    have hpow : y_c ^ (d - k) < y ^ (d - k) := pow_lt_pow_left₀ hy hy_c_pos.le (by omega)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith [mul_lt_mul_of_pos_left hpow hd_pos]
  have hW_0 : W.eval 0 = -C₀ := by
    rw [hW_eval]
    simp [V₀, zero_pow (by omega : d ≠ 0), zero_pow (by omega : k ≠ 0)]
  have hW_1 : W.eval 1 = 0 := by rw [hW_eval]; simpa using hV₀_neg1
  have hy_c_lt1 : y_c < 1 := by
    by_contra hle
    push Not at hle
    have h1 : W.eval 1 ≤ W.eval 0 :=
      hW_anti.antitoneOn ⟨le_rfl, hy_c_pos.le⟩ ⟨zero_le_one, hle⟩ zero_le_one
    linarith [hW_0, hW_1, hC₀_pos]
  have hV₀_roots_le : V₀.roots.card ≤ 2 := by
    have hsub : V₀.roots.toFinset ⊆ {r, -1} := by
      intro x hx
      have hx_ev : V₀.eval x = 0 := (mem_roots hV₀_ne).mp (Multiset.mem_toFinset.mp hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_total 0 x with hx_nn | hx_np
      · left
        exact hmono_pos.injOn hx_nn hr0.le (hx_ev.trans hV₀_r.symm)
      · right
        have hy_ev : W.eval (-x) = 0 := by rw [hW_eval, neg_neg, hx_ev]
        have hy_ge : y_c ≤ -x := by
          by_contra hlt
          push Not at hlt
          have h1 : W.eval (-x) ≤ W.eval 0 :=
            hW_anti.antitoneOn ⟨le_rfl, hy_c_pos.le⟩
              ⟨neg_nonneg.mpr hx_np, hlt.le⟩ (neg_nonneg.mpr hx_np)
          linarith [hW_0, hC₀_pos]
        have hneg_eq : -x = 1 :=
          hW_mono.injOn hy_ge hy_c_lt1.le (hy_ev.trans hW_1.symm)
        linarith
    have hnodup : V₀.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro x
      rw [count_roots]
      by_cases hx : V₀.eval x = 0
      · refine rootMultiplicity_le_one_of_deriv_ne_zero ?_
        have hx_mem : x ∈ V₀.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((mem_roots hV₀_ne).mpr hx)
        have hx_pair := hsub hx_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
        rcases hx_pair with hxr | hx1
        · rw [hxr, hV₀_deriv]
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have h1 : 0 < (d : ℝ) * r ^ (d - 1) := mul_pos hd_pos (pow_pos hr0 _)
          have h2 : 0 ≤ (k : ℝ) * A₀ * r ^ (k - 1) := by positivity
          linarith
        · rw [hx1]
          have hW_d1 : 0 < (derivative W).eval 1 := by
            rw [hW_deriv]
            refine mul_pos (pow_pos zero_lt_one _) ?_
            have hpow : y_c ^ (d - k) < (1 : ℝ) ^ (d - k) :=
              pow_lt_pow_left₀ hy_c_lt1 hy_c_pos.le (by omega)
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
            linarith [mul_lt_mul_of_pos_left hpow hd_pos]
          have hcomp : derivative W = -(derivative V₀).comp (-X) := by
            dsimp [W]
            rw [derivative_comp, derivative_neg, derivative_X]
            ring
          have hev_d1 : (derivative W).eval 1 = -(derivative V₀).eval (-1) := by
            rw [hcomp]
            simp
          linarith
      · rw [Polynomial.rootMultiplicity_eq_zero hx]
        exact zero_le_one
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  let P₁ : ℝ[X] := polyOf (stdWitness σ)
  let ΔA : ℝ := (P₁.eval (-1) - P₁.eval r) / (1 + r ^ k)
  let ΔC : ℝ := P₁.eval (-1) - ΔA
  let Q : ℝ[X] := P₁ + C ΔA * X ^ k - C ΔC
  have hQ_r : Q.eval r = 0 := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    dsimp [ΔC, ΔA]
    field_simp [show 1 + r ^ k ≠ 0 by linarith]
    ring
  have hQ_neg1 : Q.eval (-1) = 0 := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [hj₁_odd.neg_one_pow]
    dsimp [ΔC]
    ring
  have hV₀_signs : ∀ j : Fin d, V₀.coeff j.val ≠ 0 →
      decide (0 < V₀.coeff j.val) = σ.signs j.castSucc := by
    intro j hj
    have hj_ne_d : j.val ≠ d := by omega
    by_cases hjk : j.val = k
    · have hj_eq : j = j₁ := Fin.ext hjk
      have hval : V₀.coeff j.val = A₀ := by
        rw [hV₀_coeff, hjk]; simp [show k ≠ d by omega, show k ≠ 0 by omega]
      rw [hval, hj_eq, hj₁_t]
      exact decide_eq_true hA₀_pos
    · by_cases hj0 : j.val = 0
      · have hj_eq : j.castSucc = 0 := Fin.ext hj0
        have hval : V₀.coeff j.val = -C₀ := by
          rw [hV₀_coeff, hj0]; simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega]
        rw [hval, hj_eq, h0]
        exact decide_eq_false (by linarith)
      · exfalso; apply hj; rw [hV₀_coeff]; simp [hj_ne_d, hjk, hj0]
  have hQ_deg : Q.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    simp only [Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    rw [coeff_polyOf_of_gt _ hm]
    simp [show m ≠ k by omega, show m ≠ 0 by omega]
  have hQ_lc : 0 ≤ Q.coeff d := by
    simp only [Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, P₁,
      coeff_polyOf_self, show d ≠ k by omega, show d ≠ 0 by omega, ↓reduceIte,
      mul_zero, add_zero, sub_zero, zero_le_one]
  have hQ_zero : ∀ j : Fin d, V₀.coeff j.val = 0 → Q.coeff j.val = stdWitness σ j := by
    intro j hj
    have hjk : j.val ≠ k := by
      intro h
      rw [hV₀_coeff, h] at hj
      have hA₀_eq0 : A₀ = 0 := by
        simpa [show k ≠ d by omega, show k ≠ 0 by omega] using hj
      exact hA₀_pos.ne' hA₀_eq0
    have hj0 : j.val ≠ 0 := by
      intro h
      rw [hV₀_coeff, h] at hj
      simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega] at hj
      exact hC₀_pos.ne' (by linarith)
    simp [Q, coeff_C, hjk, hj0, P₁, coeff_polyOf_of_lt _ j.2]
  obtain ⟨a, ha_real, ha_pos, ha_neg⟩ :=
    realizes_from_perturbation_two_roots hd2 V₀ Q hV₀_deg (by rw [hV₀_lc]; exact zero_lt_one)
      hV₀_roots_le hV₀_signs hQ_deg hQ_lc hQ_zero rfl
      {r} (Finset.card_singleton r) (fun x hx ↦ by
        rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hr0, hV₀_r, hQ_r⟩)
      {-1} (Finset.card_singleton _) (fun x hx ↦ by
        rw [Finset.mem_singleton] at hx; subst hx; exact ⟨by norm_num, hV₀_neg1, hQ_neg1⟩)
  exact ⟨a, ha_real, r, 1, hr0, zero_lt_one,
    ha_pos r (Finset.mem_singleton_self r), ha_neg (-1) (Finset.mem_singleton_self _), by simp⟩

private lemma theorem2_pos1_neg1_one {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {σ : SignPattern d} (h0 : σ.signs 0 = false)
    (j₁ : Fin d) (hj₁_odd : Odd j₁.val) (hj₁_t : σ.signs j₁.castSucc = true)
    (j₂ : Fin d) (hj₂_odd : Odd j₂.val) (hj₂_f : σ.signs j₂.castSucc = false) :
    ∃ a : Fin d → ℝ, Realizes a σ 1 1 ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (polyOf a).IsRoot α ∧ (polyOf a).IsRoot (-β) ∧
        α / β = 1 := by
  let k : ℕ := j₁.val
  let l : ℕ := j₂.val
  have hkl : k ≠ l := by
    intro heq
    have hfin : j₁ = j₂ := Fin.ext heq
    rw [hfin, hj₂_f] at hj₁_t
    exact Bool.false_ne_true hj₁_t
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [k, h] at hj₁_odd)
  have hl_ge1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [l, h] at hj₂_odd)
  have hk_lt : k < d := j₁.isLt
  have hl_lt : l < d := j₂.isLt
  let A₀ : ℝ := 1 / (4 * (2 : ℝ) ^ d)
  have h2d_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd2
    linarith
  have hA₀_pos : 0 < A₀ := by positivity
  have hA₀_lt : A₀ < 1 / 4 := by
    dsimp [A₀]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hA₀_pow2 : A₀ < (1 / 2 : ℝ) ^ (d - 1) := by
    have h1 : (1 / 2 : ℝ) ^ (d - 1) = 1 / (2 : ℝ) ^ (d - 1) := by rw [one_div, inv_pow, one_div]
    rw [h1]
    dsimp [A₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [pow_succ']
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (d - 1)]
  let V₀ : ℝ[X] := X ^ d + C A₀ * X ^ k - C A₀ * X ^ l - 1
  have hV₀_coeff : ∀ m : ℕ, V₀.coeff m =
      (if m = d then 1 else 0) + (if m = k then A₀ else 0) -
        (if m = l then A₀ else 0) - (if m = 0 then 1 else 0) := by
    intro m
    simp only [V₀, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_one]
    by_cases hmd : m = d <;> by_cases hmk : m = k <;> by_cases hml : m = l <;>
      by_cases hm0 : m = 0 <;> simp [hmd, hmk, hml, hm0]
  have hV₀_deg : V₀.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hV₀_coeff]
      simp [show m ≠ d by omega, show m ≠ k by omega, show m ≠ l by omega, show m ≠ 0 by omega]
    · rw [hV₀_coeff]
      simp [show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega]
  have hV₀_lc : V₀.leadingCoeff = 1 := by
    rw [leadingCoeff, hV₀_deg, hV₀_coeff]
    simp [show d ≠ k by omega, show d ≠ l by omega, show d ≠ 0 by omega]
  have hV₀_ne : V₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hV₀_lc]; exact one_ne_zero)
  have hV₀_1 : V₀.eval 1 = 0 := by
    simp only [V₀, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one, one_pow,
      mul_one]
    ring
  have hV₀_neg1 : V₀.eval (-1) = 0 := by
    simp only [V₀, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    rw [hd.neg_one_pow, hj₁_odd.neg_one_pow, hj₂_odd.neg_one_pow]
    ring
  have hV₀_mid : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), V₀.eval x < 0 := by
    intro x hx
    simp only [V₀, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    have habs_x : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxd : |x ^ d| ≤ 1 / 4 := by
      rw [abs_pow]
      calc |x| ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (abs_nonneg _) habs_x d
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
        _ = 1 / 4 := by norm_num
    have hxk : |x ^ k| ≤ 1 / 2 := by
      rw [abs_pow]
      calc |x| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) habs_x k
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge1
        _ = 1 / 2 := by norm_num
    have hxl : |x ^ l| ≤ 1 / 2 := by
      rw [abs_pow]
      calc |x| ^ l ≤ (1 / 2 : ℝ) ^ l := pow_le_pow_left₀ (abs_nonneg _) habs_x l
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl_ge1
        _ = 1 / 2 := by norm_num
    have h1 := le_abs_self (x ^ d)
    have h2 := le_abs_self (x ^ k)
    have h3 := neg_abs_le (x ^ l)
    nlinarith
  have hV₀_deriv : ∀ x : ℝ, (derivative V₀).eval x =
      (d : ℝ) * x ^ (d - 1) + A₀ * (k : ℝ) * x ^ (k - 1) - A₀ * (l : ℝ) * x ^ (l - 1) := by
    intro x
    dsimp [V₀]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_C_mul_X_pow,
      derivative_one, sub_zero, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hdom_y : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmd : m < d) (y : ℝ) (hy : 1 / 2 ≤ y),
      A₀ * (m : ℝ) * y ^ (m - 1) < (d : ℝ) * y ^ (d - 1) := by
    intro m hm1 hmd y hy
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hm_le : (m : ℝ) ≤ d := by exact_mod_cast hmd.le
    rcases le_total y 1 with hy1 | hy1
    · have h1 : y ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith) hy1
      have h2 : (1 / 2 : ℝ) ^ (d - 1) ≤ y ^ (d - 1) :=
        pow_le_pow_left₀ (by norm_num) hy (d - 1)
      have h3 : A₀ * (m : ℝ) * y ^ (m - 1) ≤ A₀ * (d : ℝ) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hm_le hA₀_pos.le) h1
          (pow_nonneg (by linarith) _) (mul_nonneg hA₀_pos.le hd_pos.le)
      have h4 : A₀ * (d : ℝ) < (1 / 2 : ℝ) ^ (d - 1) * (d : ℝ) :=
        mul_lt_mul_of_pos_right hA₀_pow2 hd_pos
      nlinarith
    · have h1 : y ^ (m - 1) ≤ y ^ (d - 1) := pow_le_pow_right₀ hy1 (by omega)
      have h2 : A₀ * (m : ℝ) < (d : ℝ) := by nlinarith
      have hy_pow_pos : 0 < y ^ (d - 1) := pow_pos (by linarith) _
      calc A₀ * (m : ℝ) * y ^ (m - 1)
          ≤ A₀ * (m : ℝ) * y ^ (d - 1) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hA₀_pos.le (Nat.cast_nonneg m))
        _ < (d : ℝ) * y ^ (d - 1) := mul_lt_mul_of_pos_right h2 hy_pow_pos
  have hmono_pos : StrictMonoOn (fun x ↦ V₀.eval x) (Ici (1 / 2 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) V₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [Polynomial.deriv, hV₀_deriv]
    have h1 := hdom_y l hl_ge1 hl_lt x hx.le
    have h2 : 0 ≤ A₀ * (k : ℝ) * x ^ (k - 1) :=
      mul_nonneg (mul_nonneg hA₀_pos.le (by positivity)) (pow_nonneg (by linarith) _)
    linarith
  have hanti_neg : StrictAntiOn (fun x ↦ V₀.eval x) (Iic (-1 / 2 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) V₀.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [Polynomial.deriv, hV₀_deriv]
    let y : ℝ := -x
    have hy : 1 / 2 < y := by dsimp [y]; linarith
    have hx_eq : x = -y := by dsimp [y]; ring
    rw [hx_eq]
    have hd1_odd : Odd (d - 1) := odd_sub_one_of_even hd (by omega)
    have hk1_even : Even (k - 1) := Nat.Odd.sub_odd hj₁_odd (by decide : Odd 1)
    have hl1_even : Even (l - 1) := Nat.Odd.sub_odd hj₂_odd (by decide : Odd 1)
    rw [hd1_odd.neg_pow, hk1_even.neg_pow, hl1_even.neg_pow]
    have h1 := hdom_y k hk_ge1 hk_lt y hy.le
    have h2 : 0 ≤ A₀ * (l : ℝ) * y ^ (l - 1) :=
      mul_nonneg (mul_nonneg hA₀_pos.le (by positivity)) (pow_nonneg (by linarith) _)
    linarith
  have hV₀_roots_le : V₀.roots.card ≤ 2 := by
    have hsub : V₀.roots.toFinset ⊆ {1, -1} := by
      intro x hx
      have hx_ev : V₀.eval x = 0 := (mem_roots hV₀_ne).mp (Multiset.mem_toFinset.mp hx)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_or_gt (1 / 2 : ℝ) x with hx_ge | hx_lt
      · left
        exact hmono_pos.injOn hx_ge (by norm_num) (hx_ev.trans hV₀_1.symm)
      · rcases le_or_gt x (-1 / 2 : ℝ) with hx_le | hx_gt
        · right
          exact hanti_neg.injOn hx_le (by norm_num) (hx_ev.trans hV₀_neg1.symm)
        · exact False.elim ((hV₀_mid x ⟨hx_gt.le, hx_lt.le⟩).ne hx_ev)
    have hnodup : V₀.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro x
      rw [count_roots]
      by_cases hx : V₀.eval x = 0
      · refine rootMultiplicity_le_one_of_deriv_ne_zero ?_
        have hx_mem : x ∈ V₀.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((mem_roots hV₀_ne).mpr hx)
        have hx_pair := hsub hx_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
        rcases hx_pair with rfl | rfl
        · rw [hV₀_deriv]
          have h1 := hdom_y l hl_ge1 hl_lt 1 (by norm_num)
          have h2 : 0 ≤ A₀ * (k : ℝ) * (1 : ℝ) ^ (k - 1) := by positivity
          linarith
        · rw [hV₀_deriv]
          have hd1_odd : Odd (d - 1) := odd_sub_one_of_even hd (by omega)
          have hk1_even : Even (k - 1) := Nat.Odd.sub_odd hj₁_odd (by decide : Odd 1)
          have hl1_even : Even (l - 1) := Nat.Odd.sub_odd hj₂_odd (by decide : Odd 1)
          rw [hd1_odd.neg_one_pow, hk1_even.neg_one_pow, hl1_even.neg_one_pow]
          have h1 := hdom_y k hk_ge1 hk_lt 1 (by norm_num)
          simp only [one_pow, mul_one] at h1
          have h2 : 0 ≤ A₀ * (l : ℝ) := by positivity
          simp only [mul_one, mul_neg]
          linarith
      · rw [Polynomial.rootMultiplicity_eq_zero hx]
        exact zero_le_one
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  let P₁ : ℝ[X] := polyOf (stdWitness σ)
  let ΔA : ℝ := (P₁.eval (-1) - P₁.eval 1) / 2
  let ΔC : ℝ := (P₁.eval (-1) + P₁.eval 1) / 2
  let Q : ℝ[X] := P₁ + C ΔA * X ^ k - C ΔC
  have hQ_1 : Q.eval 1 = 0 := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    dsimp [ΔA, ΔC]
    ring
  have hQ_neg1 : Q.eval (-1) = 0 := by
    simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [hj₁_odd.neg_one_pow]
    dsimp [ΔA, ΔC]
    ring
  have hV₀_signs : ∀ j : Fin d, V₀.coeff j.val ≠ 0 →
      decide (0 < V₀.coeff j.val) = σ.signs j.castSucc := by
    intro j hj
    have hj_ne_d : j.val ≠ d := by omega
    by_cases hjk : j.val = k
    · have hj_eq : j = j₁ := Fin.ext hjk
      have hval : V₀.coeff j.val = A₀ := by
        rw [hV₀_coeff, hjk]
        simp [show k ≠ d by omega, show k ≠ l by omega, show k ≠ 0 by omega]
      rw [hval, hj_eq, hj₁_t]
      exact decide_eq_true hA₀_pos
    · by_cases hjl : j.val = l
      · have hj_eq : j = j₂ := Fin.ext hjl
        have hval : V₀.coeff j.val = -A₀ := by
          rw [hV₀_coeff, hjl]
          simp [show l ≠ d by omega, show l ≠ k by omega, show l ≠ 0 by omega]
        rw [hval, hj_eq, hj₂_f]
        exact decide_eq_false (by linarith)
      · by_cases hj0 : j.val = 0
        · have hj_eq : j.castSucc = 0 := Fin.ext hj0
          have hval : V₀.coeff j.val = -1 := by
            rw [hV₀_coeff, hj0]
            simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega,
              show (0 : ℕ) ≠ l by omega]
          rw [hval, hj_eq, h0]
          exact decide_eq_false (by norm_num)
        · exfalso; apply hj; rw [hV₀_coeff]; simp [hj_ne_d, hjk, hjl, hj0]
  have hQ_deg : Q.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    simp only [Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    rw [coeff_polyOf_of_gt _ hm]
    simp [show m ≠ k by omega, show m ≠ 0 by omega]
  have hQ_lc : 0 ≤ Q.coeff d := by
    simp only [Q, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, P₁,
      coeff_polyOf_self, show d ≠ k by omega, show d ≠ 0 by omega, ↓reduceIte,
      mul_zero, add_zero, sub_zero, zero_le_one]
  have hQ_zero : ∀ j : Fin d, V₀.coeff j.val = 0 → Q.coeff j.val = stdWitness σ j := by
    intro j hj
    have hjk : j.val ≠ k := by
      intro h
      rw [hV₀_coeff, h] at hj
      have hA₀_eq0 : A₀ = 0 := by
        simpa [show k ≠ d by omega, show k ≠ l by omega, show k ≠ 0 by omega] using hj
      exact hA₀_pos.ne' hA₀_eq0
    have hjl : j.val ≠ l := by
      intro h
      rw [hV₀_coeff, h] at hj
      simp [show l ≠ d by omega, show l ≠ k by omega, show l ≠ 0 by omega] at hj
      exact hA₀_pos.ne' (by linarith)
    have hj0 : j.val ≠ 0 := by
      intro h
      rw [hV₀_coeff, h] at hj
      simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k by omega,
        show (0 : ℕ) ≠ l by omega] at hj
    simp [Q, coeff_C, hjk, hj0, P₁, coeff_polyOf_of_lt _ j.2]
  obtain ⟨a, ha_real, ha_pos, ha_neg⟩ :=
    realizes_from_perturbation_two_roots hd2 V₀ Q hV₀_deg (by rw [hV₀_lc]; exact zero_lt_one)
      hV₀_roots_le hV₀_signs hQ_deg hQ_lc hQ_zero rfl
      {1} (Finset.card_singleton 1) (fun x hx ↦ by
        rw [Finset.mem_singleton] at hx; subst hx; exact ⟨zero_lt_one, hV₀_1, hQ_1⟩)
      {-1} (Finset.card_singleton _) (fun x hx ↦ by
        rw [Finset.mem_singleton] at hx; subst hx; exact ⟨by norm_num, hV₀_neg1, hQ_neg1⟩)
  exact ⟨a, ha_real, 1, 1, zero_lt_one, zero_lt_one,
    ha_pos 1 (Finset.mem_singleton_self 1), ha_neg (-1) (Finset.mem_singleton_self _), by simp⟩

private lemma theorem2_pos1_neg1_gt {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {σ : SignPattern d} (h0 : σ.signs 0 = false)
    (j₂ : Fin d) (hj₂_odd : Odd j₂.val) (hj₂_f : σ.signs j₂.castSucc = false)
    {r : ℝ} (hr : 1 < r) :
    ∃ a : Fin d → ℝ, Realizes a σ 1 1 ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (polyOf a).IsRoot α ∧ (polyOf a).IsRoot (-β) ∧
        α / β = r := by
  let σR := recipSignPattern σ
  have h0R : σR.signs 0 = false := by
    simp [σR, recipSignPattern_signs, h0, σ.leading_pos]
  have hj₂_pos : 0 < j₂.val := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hj₂_odd)
  let j₁ : Fin d := ⟨d - j₂.val, by omega⟩
  have hj₁_odd : Odd j₁.val := by
    have : d - j₂.val + j₂.val = d := Nat.sub_add_cancel j₂.isLt.le
    rcases Nat.even_or_odd j₁.val with hev | hodd
    · exact False.elim ((Nat.not_even_iff_odd.mpr (this ▸ hev.add_odd hj₂_odd)) hd)
    · exact hodd
  have hj₁_t : σR.signs j₁.castSucc = true := by
    have hrev : j₁.castSucc.rev = j₂.castSucc := Fin.ext (by
      simp only [Fin.val_rev, Fin.val_castSucc, j₁]
      omega)
    simp [σR, recipSignPattern_signs, h0, hrev, hj₂_f]
  obtain ⟨a', ha'_real, α', β', hα', hβ', hr_α', hr_β', hratio'⟩ :=
    theorem2_pos1_neg1_lt hd hd2 h0R j₁ hj₁_odd hj₁_t (inv_pos.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ hr)
  have hreal_rec : Realizes (coeffsOf d (recipPoly d (polyOf a'))) σ 1 1 := by
    simpa [σR, recipSignPattern_recipSignPattern] using realizes_recipPoly ha'_real
  have ha'0_ne : (polyOf a').coeff 0 ≠ 0 := by
    rw [coeff_polyOf_of_lt a' (by omega : 0 < d)]
    have hsign := (realizes_iff.mp ha'_real).2.1
    exact (hasSignPattern_iff.mp hsign ⟨0, by omega⟩).1
  have hpoly_rec : polyOf (coeffsOf d (recipPoly d (polyOf a'))) = recipPoly d (polyOf a') :=
    polyOf_coeffsOf (monic_recipPoly ha'0_ne) (natDegree_recipPoly ha'0_ne)
  refine ⟨coeffsOf d (recipPoly d (polyOf a')), hreal_rec, α'⁻¹, β'⁻¹,
    inv_pos.mpr hα', inv_pos.mpr hβ', ?_, ?_, ?_⟩
  · rw [IsRoot.def, hpoly_rec, eval_recipPoly d (polyOf a') (natDegree_polyOf a')
      (inv_ne_zero hα'.ne'), inv_inv, hr_α'.eq_zero, mul_zero, mul_zero]
  · rw [IsRoot.def, hpoly_rec, eval_recipPoly d (polyOf a') (natDegree_polyOf a')
      (neg_ne_zero.mpr (inv_ne_zero hβ'.ne')), inv_neg, inv_inv, hr_β'.eq_zero, mul_zero,
      mul_zero]
  · rw [inv_div_inv]
    have h1 : α' = r⁻¹ * β' := (div_eq_iff hβ'.ne').mp hratio'
    rw [h1]
    field_simp [hβ'.ne', (by linarith : r ≠ 0)]

/-! ### Main Theorem 2 (`\label{tm2realroots}`, parts (1)–(4)) -/

/-- **Theorem 2(1)** (`\label{tm2realroots}`): For even degree $d$ and $pos + neg = 2$, a
Descartes-compatible couple $(\sigma, (pos, neg))$ is realizable if and only if it is neither
Case 1 nor Case 2. -/
theorem theorem2_part1 {d : ℕ} (hd : Even d) {σ : SignPattern d} {pos neg : ℕ}
    (hcompat : IsCompatible σ pos neg) (hsum : pos + neg = 2) :
    IsRealizable σ pos neg ↔ ¬ isCase1 σ pos neg ∧ ¬ isCase2 σ pos neg := by
  constructor
  · intro hreal
    refine ⟨fun hc1 ↦ theorem2_case1_not_realizable hd hcompat hsum hc1 hreal, fun hc2 ↦ ?_⟩
    have hcompat' : IsCompatible (negateSignPattern σ) neg pos :=
      (isCompatible_negateSignPattern_iff σ pos neg).mpr hcompat
    have hc1' : isCase1 (negateSignPattern σ) neg pos :=
      (isCase1_negateSignPattern_iff hd σ pos neg).mpr hc2
    have hreal' : IsRealizable (negateSignPattern σ) neg pos :=
      (isRealizable_z2ActionCouple_iff (true, false) (σ, (pos, neg))).mpr hreal
    exact theorem2_case1_not_realizable hd hcompat' (by omega) hc1' hreal'
  · rintro ⟨hnc1, hnc2⟩
    obtain ⟨hd2, hcases⟩ := compat_even_deg_sum_two hsum hcompat
    rcases hcases with ⟨h0, ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hp⟩⟩ | ⟨h0, rfl, rfl, _, _⟩
    · obtain ⟨j₀, hj₀_odd, hj₀_f⟩ := exists_odd_false_of_pos2_not_case1 hc h0 hnc1
      obtain ⟨a, ha_real, _⟩ :=
        theorem2_pos2_realizes_gt hd hd2 h0 j₀ hj₀_odd hj₀_f (by norm_num : (1 : ℝ) < 2)
      exact isRealizable_iff.mpr ⟨a, ha_real⟩
    · have hcompat' : IsCompatible (negateSignPattern σ) 2 0 :=
        (isCompatible_negateSignPattern_iff σ 0 2).mpr hcompat
      have h0' : (negateSignPattern σ).signs 0 = true := by
        simp [negateSignPattern_signs, hd, h0]
      have hnc1' : ¬ isCase1 (negateSignPattern σ) 2 0 := by
        rwa [isCase1_negateSignPattern_iff hd σ 0 2]
      have hc' : 2 ≤ (negateSignPattern σ).signChanges := by
        simpa using hp
      obtain ⟨j₀, hj₀_odd, hj₀_f⟩ := exists_odd_false_of_pos2_not_case1 hc' h0' hnc1'
      obtain ⟨a', ha'_real, _⟩ :=
        theorem2_pos2_realizes_gt hd hd2 h0' j₀ hj₀_odd hj₀_f (by norm_num : (1 : ℝ) < 2)
      exact isRealizable_iff.mpr ⟨negateCoeffs a', by simpa using realizes_negateCoeffs ha'_real⟩
    · by_cases hall_t : ∀ j : Fin d, Odd j.val → σ.signs j.castSucc = true
      · obtain ⟨a, ha_real, _⟩ := theorem2_pos1_neg1_lt hd hd2 h0 ⟨1, by omega⟩
          (Nat.odd_iff.mpr rfl) (hall_t ⟨1, by omega⟩ (Nat.odd_iff.mpr rfl))
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        exact isRealizable_iff.mpr ⟨a, ha_real⟩
      · push Not at hall_t
        obtain ⟨j₂, hj₂_odd, hj₂_not_t⟩ := hall_t
        have hj₂_f : σ.signs j₂.castSucc = false := Bool.eq_false_iff.mpr hj₂_not_t
        by_cases hall_f : ∀ j : Fin d, Odd j.val → σ.signs j.castSucc = false
        · obtain ⟨a, ha_real, _⟩ := theorem2_pos1_neg1_gt hd hd2 h0 j₂ hj₂_odd hj₂_f
            (by norm_num : (1 : ℝ) < 2)
          exact isRealizable_iff.mpr ⟨a, ha_real⟩
        · push Not at hall_f
          obtain ⟨j₁, hj₁_odd, hj₁_not_f⟩ := hall_f
          have hj₁_t : σ.signs j₁.castSucc = true := by
            cases hs : σ.signs j₁.castSucc <;> [exact False.elim (hj₁_not_f hs); rfl]
          obtain ⟨a, ha_real, _⟩ :=
            theorem2_pos1_neg1_one hd hd2 h0 j₁ hj₁_odd hj₁_t j₂ hj₂_odd hj₂_f
          exact isRealizable_iff.mpr ⟨a, ha_real⟩

/-- **Theorem 2(2)** (`\label{tm2realroots}`): When $d$ is even, $pos + neg = 2$, the constant
term is positive, and one is outside Cases 1 and 2, the compatible couple is realizable with any
ratio $\rho \neq 1$ ($\rho > 0$) between the moduli of the two real roots. -/
theorem theorem2_part2 {d : ℕ} (hd : Even d) {σ : SignPattern d} {pos neg : ℕ}
    (hcompat : IsCompatible σ pos neg) (hsum : pos + neg = 2)
    (h0 : σ.signs 0 = true) (hnc1 : ¬ isCase1 σ pos neg) (hnc2 : ¬ isCase2 σ pos neg)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1) :
    ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧
      ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ (polyOf a).IsRoot r₁ ∧ (polyOf a).IsRoot r₂ ∧
        |r₁| / |r₂| = ρ := by
  obtain ⟨hd2, hcases⟩ := compat_even_deg_sum_two hsum hcompat
  rcases hcases with ⟨_, ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hp⟩⟩ | ⟨h0f, _⟩
  · obtain ⟨j₀, hj₀_odd, hj₀_f⟩ := exists_odd_false_of_pos2_not_case1 hc h0 hnc1
    rcases lt_or_gt_of_ne hρ_ne with hρ_lt | hρ_gt
    · obtain ⟨a, ha_real, hr1, hrr⟩ :=
        theorem2_pos2_realizes_gt hd hd2 h0 j₀ hj₀_odd hj₀_f (one_lt_inv₀ hρ_pos |>.mpr hρ_lt)
      refine ⟨a, ha_real, 1, ρ⁻¹, (one_lt_inv₀ hρ_pos |>.mpr hρ_lt).ne, hr1, hrr, ?_⟩
      rw [abs_of_pos zero_lt_one, abs_of_pos (inv_pos.mpr hρ_pos), one_div, inv_inv]
    · obtain ⟨a, ha_real, hr1, hrr⟩ :=
        theorem2_pos2_realizes_gt hd hd2 h0 j₀ hj₀_odd hj₀_f hρ_gt
      refine ⟨a, ha_real, ρ, 1, hρ_gt.ne', hrr, hr1, ?_⟩
      rw [abs_of_pos hρ_pos, abs_of_pos zero_lt_one, div_one]
  · have h0' : (negateSignPattern σ).signs 0 = true := by
      simp [negateSignPattern_signs, hd, h0]
    have hnc1' : ¬ isCase1 (negateSignPattern σ) 2 0 := by
      rwa [isCase1_negateSignPattern_iff hd σ 0 2]
    have hc' : 2 ≤ (negateSignPattern σ).signChanges := by simpa using hp
    obtain ⟨j₀, hj₀_odd, hj₀_f⟩ := exists_odd_false_of_pos2_not_case1 hc' h0' hnc1'
    rcases lt_or_gt_of_ne hρ_ne with hρ_lt | hρ_gt
    · obtain ⟨a', ha'_real, hr1, hrr⟩ :=
        theorem2_pos2_realizes_gt hd hd2 h0' j₀ hj₀_odd hj₀_f (one_lt_inv₀ hρ_pos |>.mpr hρ_lt)
      refine ⟨negateCoeffs a', by simpa using realizes_negateCoeffs ha'_real, -1, -ρ⁻¹,
        ?_, ?_, ?_, ?_⟩
      · intro h
        have : (1 : ℝ) = ρ⁻¹ := by linarith
        exact ((one_lt_inv₀ hρ_pos |>.mpr hρ_lt).ne) this
      · rwa [isRoot_polyOf_negateCoeffs_iff, neg_neg]
      · rwa [isRoot_polyOf_negateCoeffs_iff, neg_neg]
      · rw [abs_neg, abs_neg, abs_of_pos zero_lt_one, abs_of_pos (inv_pos.mpr hρ_pos), one_div,
          inv_inv]
    · obtain ⟨a', ha'_real, hr1, hrr⟩ :=
        theorem2_pos2_realizes_gt hd hd2 h0' j₀ hj₀_odd hj₀_f hρ_gt
      refine ⟨negateCoeffs a', by simpa using realizes_negateCoeffs ha'_real, -ρ, -1, ?_, ?_, ?_,
        ?_⟩
      · intro h; linarith
      · rwa [isRoot_polyOf_negateCoeffs_iff, neg_neg]
      · rwa [isRoot_polyOf_negateCoeffs_iff, neg_neg]
      · rw [abs_neg, abs_neg, abs_of_pos hρ_pos, abs_of_pos zero_lt_one, div_one]
  · simp [h0] at h0f

/-- **Theorem 2(3)** (`\label{tm2realroots}`): When $d$ is even, $pos + neg = 2$, the constant
term is negative, and there are two odd-degree monomials with coefficients of opposite signs, any
ratio $\alpha / \beta = r > 0$ is realizable. -/
theorem theorem2_part3 {d : ℕ} (hd : Even d) {σ : SignPattern d} {pos neg : ℕ}
    (hcompat : IsCompatible σ pos neg) (hsum : pos + neg = 2) (h0 : σ.signs 0 = false)
    (hodd_pos : ∃ j₁ : Fin d, Odd j₁.val ∧ σ.signs j₁.castSucc = true)
    (hodd_neg : ∃ j₂ : Fin d, Odd j₂.val ∧ σ.signs j₂.castSucc = false)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (polyOf a).IsRoot α ∧ (polyOf a).IsRoot (-β) ∧
        α / β = r := by
  obtain ⟨hd2, hcases⟩ := compat_even_deg_sum_two hsum hcompat
  rcases hcases with ⟨h0t, _⟩ | ⟨_, rfl, rfl, _, _⟩
  · simp [h0] at h0t
  · obtain ⟨j₁, hj₁_odd, hj₁_t⟩ := hodd_pos
    obtain ⟨j₂, hj₂_odd, hj₂_f⟩ := hodd_neg
    rcases lt_trichotomy r 1 with hlt | rfl | hgt
    · exact theorem2_pos1_neg1_lt hd hd2 h0 j₁ hj₁_odd hj₁_t hr hlt
    · exact theorem2_pos1_neg1_one hd hd2 h0 j₁ hj₁_odd hj₁_t j₂ hj₂_odd hj₂_f
    · exact theorem2_pos1_neg1_gt hd hd2 h0 j₂ hj₂_odd hj₂_f hgt

/-- **Theorem 2(4) (all odd coefficients positive)** (`\label{tm2realroots}`): When $d$ is even,
$pos + neg = 2$, the constant term is negative, and all odd-degree coefficients are positive, any
ratio $\alpha / \beta < 1$ is realizable and no ratio $\alpha / \beta \ge 1$ is realizable. -/
theorem theorem2_part4_pos {d : ℕ} (hd : Even d) {σ : SignPattern d} {pos neg : ℕ}
    (hcompat : IsCompatible σ pos neg) (hsum : pos + neg = 2) (h0 : σ.signs 0 = false)
    (hodd : ∀ j : Fin d, Odd j.val → σ.signs j.castSucc = true) :
    (∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧
        ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (polyOf a).IsRoot α ∧ (polyOf a).IsRoot (-β) ∧
          α / β = r) ∧
    (∀ {a : Fin d → ℝ}, Realizes a σ pos neg → ∀ {α β : ℝ}, 0 < α → 0 < β →
      (polyOf a).IsRoot α → (polyOf a).IsRoot (-β) → α / β < 1) := by
  obtain ⟨hd2, hcases⟩ := compat_even_deg_sum_two hsum hcompat
  rcases hcases with ⟨h0t, _⟩ | ⟨_, rfl, rfl, _, _⟩
  · simp [h0] at h0t
  · constructor
    · intro r hr0 hr1
      exact theorem2_pos1_neg1_lt hd hd2 h0 ⟨1, by omega⟩ (Nat.odd_iff.mpr rfl)
        (hodd ⟨1, by omega⟩ (Nat.odd_iff.mpr rfl)) hr0 hr1
    · intro a ha α β hα hβ hr_α hr_β
      rw [realizes_iff, mem_R3_iff] at ha
      rcases ha with ⟨_, hsign, hpos_cnt, _⟩
      set P := polyOf a
      have hP_ne : P ≠ 0 := polyOf_ne_zero a
      have hP0 : P.eval 0 < 0 := by
        rw [eval_polyOf_zero_of_pos (by omega)]
        have h1 := hasSignPattern_iff.mp hsign ⟨0, by omega⟩
        have hdec : decide (0 < a ⟨0, by omega⟩) = false := by simpa [h0] using h1.2
        exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hdec)) h1.1
      have hdiff : 0 < P.eval β - P.eval (-β) := by
        rw [eval_sub_eval_neg_of_even hd a β]
        refine mul_pos two_pos (Finset.sum_pos' (fun j hj ↦ ?_) ?_)
        · have hj_odd : Odd j.val := (Finset.mem_filter.mp hj).2
          have haj : 0 < a j := by
            have hdec : decide (0 < a j) = true := by
              rw [(hasSignPattern_iff.mp hsign j).2, hodd j hj_odd]
            exact of_decide_eq_true hdec
          exact (mul_pos haj (pow_pos hβ j.val)).le
        · refine ⟨⟨1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.odd_iff.mpr rfl⟩, ?_⟩
          have haj : 0 < a ⟨1, by omega⟩ := by
            have hdec : decide (0 < a ⟨1, by omega⟩) = true := by
              rw [(hasSignPattern_iff.mp hsign ⟨1, by omega⟩).2,
                hodd ⟨1, by omega⟩ (Nat.odd_iff.mpr rfl)]
            exact of_decide_eq_true hdec
          exact mul_pos haj (pow_pos hβ 1)
      have hP_β : 0 < P.eval β := by linarith [hr_β.eq_zero]
      obtain ⟨γ, hγ_mem, hγ_ev⟩ :=
        exists_root_Ioo_of_mul_neg P hβ (mul_neg_of_neg_of_pos hP0 hP_β)
      by_contra hge
      push Not at hge
      have hβα : β ≤ α := (one_le_div hβ).mp hge
      have hγ_lt : γ < α := lt_of_lt_of_le hγ_mem.2 hβα
      have hmem1 : γ ∈ P.roots := (mem_roots hP_ne).mpr hγ_ev
      have hmem2 : α ∈ P.roots := (mem_roots hP_ne).mpr hr_α
      have hpair : ({γ, α} : Finset ℝ).val ≤ P.roots.filter (0 < ·) := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ ({γ, α} : Finset ℝ)
        · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [Multiset.count_filter_of_pos hγ_mem.1]
            exact Multiset.one_le_count_iff_mem.mpr hmem1
          · rw [Multiset.count_filter_of_pos hα]
            exact Multiset.one_le_count_iff_mem.mpr hmem2
        · rw [Multiset.count_eq_zero_of_notMem hx]
          exact Nat.zero_le _
      have hcard := Multiset.card_le_card hpair
      rw [Finset.card_val, Finset.card_pair hγ_lt.ne, ← Multiset.countP_eq_card_filter,
        ← posRoots_def, hpos_cnt] at hcard
      omega

/-- **Theorem 2(4) (all odd coefficients negative)** (`\label{tm2realroots}`): When $d$ is even,
$pos + neg = 2$, the constant term is negative, and all odd-degree coefficients are negative, any
ratio $\alpha / \beta > 1$ is realizable and no ratio $\alpha / \beta \le 1$ is realizable. -/
theorem theorem2_part4_neg {d : ℕ} (hd : Even d) {σ : SignPattern d} {pos neg : ℕ}
    (hcompat : IsCompatible σ pos neg) (hsum : pos + neg = 2) (h0 : σ.signs 0 = false)
    (hodd : ∀ j : Fin d, Odd j.val → σ.signs j.castSucc = false) :
    (∀ {r : ℝ}, 1 < r →
      ∃ a : Fin d → ℝ, Realizes a σ pos neg ∧
        ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (polyOf a).IsRoot α ∧ (polyOf a).IsRoot (-β) ∧
          α / β = r) ∧
    (∀ {a : Fin d → ℝ}, Realizes a σ pos neg → ∀ {α β : ℝ}, 0 < α → 0 < β →
      (polyOf a).IsRoot α → (polyOf a).IsRoot (-β) → 1 < α / β) := by
  let σ' := negateSignPattern σ
  have hcompat' : IsCompatible σ' neg pos :=
    (isCompatible_negateSignPattern_iff σ pos neg).mpr hcompat
  have h0' : σ'.signs 0 = false := by simp [σ', negateSignPattern_signs, hd, h0]
  have hodd' : ∀ j : Fin d, Odd j.val → σ'.signs j.castSucc = true := by
    intro j hj
    rw [show σ'.signs j.castSucc = !(σ.signs j.castSucc) from
      negateSignPattern_odd_of_even hd σ hj, hodd j hj]
    rfl
  obtain ⟨hpos_ex, hpos_imp⟩ := theorem2_part4_pos hd hcompat' (by omega) h0' hodd'
  constructor
  · intro r hr
    obtain ⟨a', ha'_real, α', β', hα', hβ', hr_α', hr_β', hratio'⟩ :=
      hpos_ex (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hr)
    refine ⟨negateCoeffs a', by simpa [σ'] using realizes_negateCoeffs ha'_real, β', α',
      hβ', hα', ?_, ?_, ?_⟩
    · rwa [isRoot_polyOf_negateCoeffs_iff]
    · rwa [isRoot_polyOf_negateCoeffs_iff, neg_neg]
    · have h1 : α' = r⁻¹ * β' := (div_eq_iff hβ'.ne').mp hratio'
      rw [h1]
      field_simp [hβ'.ne', (by linarith : r ≠ 0)]
  · intro a ha α β hα hβ hr_α hr_β
    have ha' : Realizes (negateCoeffs a) σ' neg pos := realizes_negateCoeffs ha
    have hr_β' : (polyOf (negateCoeffs a)).IsRoot β := by
      rwa [isRoot_polyOf_negateCoeffs_iff]
    have hr_α' : (polyOf (negateCoeffs a)).IsRoot (-α) := by
      rwa [isRoot_polyOf_negateCoeffs_iff, neg_neg]
    have hlt := hpos_imp ha' hβ hα hr_β' hr_α'
    exact (one_lt_div hβ).mpr ((div_lt_one hα).mp hlt)

end

end Papers.arxiv_2109_07182
