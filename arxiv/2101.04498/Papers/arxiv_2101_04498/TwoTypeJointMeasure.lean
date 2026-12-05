module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.TwoTypeJointDist

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Nonnegativity, Normalization, Probability Measure, and Marginals for $P_{m,n}(t)$

Formalizes the nonnegativity, upper bound, total probability normalization, canonical probability
measure instance, and marginal distributions (`P_m(t)` and `\Pi_n(t)`) of the exact symmetric
two-type joint distribution $P_{m,n}(t)$ (`arXiv:2101.04498`, $r = 1/4$, $\gamma = 1$,
$\beta > 0$) of Krapivsky and Redner, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Double-Sum and 2D Cauchy Convolution Helpers -/

private def doubleRangeEquiv : (j : ℕ) × Finset.range (j + 1) ≃ ℕ × ℕ where
  toFun := fun ⟨j, m⟩ ↦ (m.1, j - m.1)
  invFun := fun ⟨m, k⟩ ↦
    ⟨m + k, ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m k))⟩⟩
  left_inv := by
    rintro ⟨j, ⟨m, hm⟩⟩
    have hmj : m + (j - m) = j :=
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    exact Sigma.subtype_ext hmj rfl
  right_inv := by
    rintro ⟨m, k⟩
    exact Prod.ext rfl (Nat.add_sub_cancel_left m k)

private lemma summable_of_double_range_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ m k : ℕ, 0 ≤ f m k)
    {s : ℝ} (hsum : HasSum (fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m)) s) :
    Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
  rw [← doubleRangeEquiv.summable_iff]
  refine (summable_sigma_of_nonneg (fun q : (j : ℕ) × Finset.range (j + 1) ↦
    hf q.2.1 (q.1 - q.2.1))).mpr ⟨fun j ↦ ?_, ?_⟩
  · exact (hasSum_fintype (fun c : Finset.range (j + 1) ↦ f c.1 (j - c.1))).summable
  · have hcongr : (fun j : ℕ ↦ ∑' c : Finset.range (j + 1), f c.1 (j - c.1)) =
        fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m) := by
      ext j
      rw [tsum_fintype, Finset.sum_coe_sort (Finset.range (j + 1)) (fun m ↦ f m (j - m))]
    rw [hcongr]
    exact hsum.summable

private lemma hasSum_of_double_range {f : ℕ → ℕ → ℝ} {s : ℝ}
    (hsum : HasSum (fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m)) s)
    (habs : Summable (fun p : ℕ × ℕ ↦ |f p.1 p.2|)) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) s := by
  have hprod_summ : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) :=
    Summable.of_norm_bounded habs fun p ↦ le_rfl
  have hsig_summ : Summable (fun q : (j : ℕ) × Finset.range (j + 1) ↦ f q.2.1 (q.1 - q.2.1)) :=
    (doubleRangeEquiv.summable_iff.mpr hprod_summ).congr fun _ ↦ rfl
  have hsig : HasSum (fun j : ℕ ↦ ∑ m ∈ Finset.range (j + 1), f m (j - m))
      (∑' q : (j : ℕ) × Finset.range (j + 1), f q.2.1 (q.1 - q.2.1)) := by
    refine hsig_summ.hasSum.sigma fun j ↦ ?_
    have hfin := hasSum_fintype (fun c : Finset.range (j + 1) ↦ f c.1 (j - c.1))
    rwa [Finset.sum_coe_sort (Finset.range (j + 1)) (fun m ↦ f m (j - m))] at hfin
  have heq := hsig.unique hsum
  rw [← heq]
  exact (doubleRangeEquiv.hasSum_iff).mp hsig_summ.hasSum

private noncomputable def conv2d (f g : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), f i j * g (m - i) (n - j)

private lemma hasSum_conv2d_mul_pow {f g : ℕ → ℕ → ℝ} {x y A B : ℝ}
    (ha : HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * f p.1 p.2) A)
    (hb : HasSum (fun q : ℕ × ℕ ↦ x ^ q.1 * y ^ q.2 * g q.1 q.2) B)
    (hsa : Summable (fun p : ℕ × ℕ ↦ |x ^ p.1 * y ^ p.2 * f p.1 p.2|))
    (hsb : Summable (fun q : ℕ × ℕ ↦ |x ^ q.1 * y ^ q.2 * g q.1 q.2|)) :
    HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * conv2d f g p.1 p.2) (A * B) ∧
      Summable (fun p : ℕ × ℕ ↦ |x ^ p.1 * y ^ p.2 * conv2d f g p.1 p.2|) := by
  let F : ℕ × ℕ → ℝ := fun p ↦ x ^ p.1 * y ^ p.2 * f p.1 p.2
  let G : ℕ × ℕ → ℝ := fun q ↦ x ^ q.1 * y ^ q.2 * g q.1 q.2
  have hnorm_prod : Summable (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ |F z.1| * |G z.2|) :=
    Summable.mul_of_nonneg hsa hsb (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hprod_summ : Summable (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ F z.1 * G z.2) :=
    Summable.of_norm_bounded hnorm_prod fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
  have hprod_sum : HasSum (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ F z.1 * G z.2) (A * B) :=
    ha.mul hb hprod_summ
  let ψ : (p : ℕ × ℕ) × ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)) ≃
      (ℕ × ℕ) × (ℕ × ℕ) :=
    { toFun := fun ⟨⟨m, n⟩, ⟨⟨i, j⟩, _⟩⟩ ↦ ((i, j), (m - i, n - j))
      invFun := fun ⟨⟨i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, j + l), ⟨(i, j), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right i k)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right j l))⟩⟩⟩
      left_inv := by
        rintro ⟨⟨m, n⟩, ⟨⟨i, j⟩, hij⟩⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        have hm : i + (m - i) = m := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hij.1)
        have hn : j + (n - j) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hij.2)
        exact Sigma.subtype_ext (Prod.ext hm hn) rfl
      right_inv := by
        rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩
        exact Prod.ext rfl (Prod.ext (Nat.add_sub_cancel_left i k) (Nat.add_sub_cancel_left j l)) }
  have hsig_sum : HasSum
      (fun q : (p : ℕ × ℕ) × ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)) ↦
        F q.2.1 * G (q.1.1 - q.2.1.1, q.1.2 - q.2.1.2)) (A * B) :=
    (ψ.hasSum_iff).mpr hprod_sum
  have hsig_abs : Summable
      (fun q : (p : ℕ × ℕ) × ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)) ↦
        |F q.2.1 * G (q.1.1 - q.2.1.1, q.1.2 - q.2.1.2)|) :=
    (ψ.summable_iff).mpr (hnorm_prod.congr fun z ↦ (abs_mul _ _).symm)
  have hfiber_eq : ∀ p : ℕ × ℕ,
      (∑ c ∈ (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)),
        F c * G (p.1 - c.1, p.2 - c.2)) =
        x ^ p.1 * y ^ p.2 * conv2d f g p.1 p.2 := by
    intro p
    rw [Finset.sum_product, conv2d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have him : i ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjn : j ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpx : x ^ p.1 = x ^ i * x ^ (p.1 - i) := by rw [← pow_add, Nat.add_sub_of_le him]
    have hpy : y ^ p.2 = y ^ j * y ^ (p.2 - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
    dsimp [F, G]
    rw [hpx, hpy]
    ring
  refine ⟨?_, ?_⟩
  · have hfin_sum : ∀ p : ℕ × ℕ,
        HasSum (fun c : ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)) ↦
            F c.1 * G (p.1 - c.1.1, p.2 - c.1.2))
          (x ^ p.1 * y ^ p.2 * conv2d f g p.1 p.2) := by
      intro p
      have hfin := hasSum_fintype
        (fun c : ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)) ↦
          F c.1 * G (p.1 - c.1.1, p.2 - c.1.2))
      rw [Finset.sum_coe_sort (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1))
        (fun c ↦ F c * G (p.1 - c.1, p.2 - c.2)), hfiber_eq p] at hfin
      exact hfin
    exact hsig_sum.sigma hfin_sum
  · have hfinal_abs : Summable (fun p : ℕ × ℕ ↦
        ∑ c : ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)),
          |F c.1 * G (p.1 - c.1.1, p.2 - c.1.2)|) := by
      have hfin_abs : ∀ p : ℕ × ℕ,
          HasSum (fun c : ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)) ↦
              |F c.1 * G (p.1 - c.1.1, p.2 - c.1.2)|)
            (∑ c : ↥(Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)),
              |F c.1 * G (p.1 - c.1.1, p.2 - c.1.2)|) :=
        fun p ↦ hasSum_fintype _
      exact (hsig_abs.hasSum.sigma hfin_abs).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) hfinal_abs
    rw [← hfiber_eq p, ← Finset.sum_coe_sort]
    exact Finset.abs_sum_le_sum_abs _ _

private noncomputable def powCoeff (a : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, m, n => if m = 0 ∧ n = 0 then 1 else 0
  | k + 1, m, n => conv2d a (powCoeff a k) m n

/-! ### 2. Nonnegativity, Normalization, and Probability Measure -/

private lemma one_sub_exp_neg_le_div {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ t / (1 + t / 2) := by
  let f : ℝ → ℝ := fun τ ↦ τ / (1 + τ / 2) - (1 - Real.exp (-τ))
  have hderiv : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt f (1 / (1 + τ / 2) ^ 2 - Real.exp (-τ)) τ := by
    intro τ hτ
    have h1τ : 0 < 1 + τ / 2 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / (1 + s / 2)) (1 / (1 + τ / 2) ^ 2) τ := by
      have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) τ := by
        simpa using ((hasDerivAt_id' τ).div_const 2).const_add 1
      refine ((hasDerivAt_id' τ).fun_div hd_den h1τ.ne').congr_deriv ?_
      field_simp [h1τ.ne']
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-τ)) τ := by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
        simpa using (hasDerivAt_id' τ).neg.exp
      simpa using (he.const_sub 1).congr_deriv (by ring)
    exact hd1.sub hd2
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun τ hτ ↦ (hderiv τ hτ.le).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ τ ∈ interior (Set.Ici 0), 0 ≤ deriv f τ := by
    intro τ hτ
    rw [interior_Ici] at hτ
    have hτ0 : 0 ≤ τ := hτ.le
    rw [(hderiv τ hτ0).deriv]
    have htaylor : 1 + τ + τ ^ 2 / 2 ≤ Real.exp τ := by
      have hsum := Real.sum_le_exp_of_nonneg hτ0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith
    have hsq : (1 + τ / 2) ^ 2 ≤ Real.exp τ := by
      have hq : (1 + τ / 2) ^ 2 ≤ 1 + τ + τ ^ 2 / 2 := by
        have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
        linarith [show (1 + τ / 2) ^ 2 = 1 + τ + τ ^ 2 / 4 by ring]
      exact hq.trans htaylor
    have h1τ_pos : 0 < (1 + τ / 2) ^ 2 := by positivity
    rw [Real.exp_neg, ← one_div]
    have hinv := one_div_le_one_div_of_le h1τ_pos hsq
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [f] at h0
  simp only [zero_div, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private noncomputable def twoTypeLogBase (β q : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then 0
  else 4 * β * (q ^ (i + j) / ((i + j : ℕ) : ℝ)) * (((i + j).choose i : ℕ) : ℝ)

private noncomputable def twoTypeLogCoeff (β t : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then 0
  else if i = 0 ∧ j = 1 then β * (t / (1 + t / 2) - (1 - Real.exp (-t)))
  else twoTypeLogBase β ((t / 4) / (1 + t / 2)) i j

private lemma twoTypeLogCoeff_nonneg {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    0 ≤ twoTypeLogCoeff β t i j := by
  dsimp [twoTypeLogCoeff, twoTypeLogBase]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hβ.le (sub_nonneg.mpr (one_sub_exp_neg_le_div ht))
  · positivity

private lemma hasSum_twoTypeLogBase_1d (β q x y : ℝ) (hqxy : |q * (x + y)| < 1) :
    HasSum (fun d : ℕ ↦
        ∑ i ∈ Finset.range (d + 1), x ^ i * y ^ (d - i) * twoTypeLogBase β q i (d - i))
      (-4 * β * Real.log (1 - q * (x + y))) := by
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hqxy).mul_left (4 * β)
  have hlog_eq : HasSum (fun k : ℕ ↦ 4 * β * ((q * (x + y)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
      (-4 * β * Real.log (1 - q * (x + y))) := by
    have hmul : 4 * β * -Real.log (1 - q * (x + y)) = -4 * β * Real.log (1 - q * (x + y)) := by
      ring
    rw [hmul] at hlog
    exact hlog.congr_fun fun k ↦ by simp only [Nat.cast_add, Nat.cast_one]
  have hlog_shift : HasSum (fun d : ℕ ↦
      if d = 0 then (0 : ℝ) else 4 * β * ((q * (x + y)) ^ d / (d : ℝ)))
      (-4 * β * Real.log (1 - q * (x + y))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    exact hlog_eq
  refine hlog_shift.congr_fun fun d ↦ ?_
  rcases d with _ | d'
  · simp [twoTypeLogBase]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [mul_pow, add_pow x y (d' + 1), div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : i + (d' + 1 - i) = d' + 1 := Nat.add_sub_cancel' hid
    have hne : ¬(i = 0 ∧ d' + 1 - i = 0) := by omega
    simp only [twoTypeLogBase, hne, ↓reduceIte, hadd]
    ring

private lemma hasSum_twoTypeLogCoeff {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t)
    {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeLogCoeff β t p.1 p.2)
      (-β * (1 - Real.exp (-t)) * y -
        4 * β * Real.log (1 - ((t / 4) / (1 + t / 2)) * (x + y))) ∧
      Summable (fun p : ℕ × ℕ ↦ |x ^ p.1 * y ^ p.2 * twoTypeLogCoeff β t p.1 p.2|) := by
  have h1t : 0 < 1 + t / 2 := by linarith
  let q : ℝ := (t / 4) / (1 + t / 2)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 / 2 := by
    dsimp [q]
    rw [div_lt_div_iff₀ h1t (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hquv : |q * (|x| + |y|)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc q * (|x| + |y|) ≤ q * (1 / 2 + 1 / 2) := by gcongr
      _ = q := by ring
      _ < 1 / 2 := hq_lt
      _ < 1 := by norm_num
  have hqxy : |q * (x + y)| < 1 := by
    calc |q * (x + y)| = q * |x + y| := by rw [abs_mul, abs_of_nonneg hq_nonneg]
      _ ≤ q * (|x| + |y|) := mul_le_mul_of_nonneg_left (abs_add_le x y) hq_nonneg
      _ < 1 := by simpa [abs_of_nonneg (by positivity : 0 ≤ q * (|x| + |y|))] using hquv
  have h1d_xy := hasSum_twoTypeLogBase_1d β q x y hqxy
  have h1d_abs := hasSum_twoTypeLogBase_1d β q |x| |y| hquv
  have h_abs_summ : Summable (fun p : ℕ × ℕ ↦
      |x ^ p.1 * y ^ p.2 * twoTypeLogBase β q p.1 p.2|) := by
    have hnonneg_summ := summable_of_double_range_nonneg
      (f := fun i j ↦ |x| ^ i * |y| ^ j * twoTypeLogBase β q i j)
      (fun i j ↦ by
        refine mul_nonneg (by positivity) ?_
        dsimp [twoTypeLogBase]
        split_ifs <;> positivity)
      h1d_abs
    refine hnonneg_summ.congr fun p ↦ ?_
    have htb : 0 ≤ twoTypeLogBase β q p.1 p.2 := by
      dsimp [twoTypeLogBase]; split_ifs <;> positivity
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg htb]
  have h2d_base : HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeLogBase β q p.1 p.2)
      (-4 * β * Real.log (1 - q * (x + y))) :=
    hasSum_of_double_range (f := fun i j ↦ x ^ i * y ^ j * twoTypeLogBase β q i j)
      h1d_xy h_abs_summ
  have hsing : HasSum (fun p : ℕ × ℕ ↦
      if p = (0, 1) then -β * (1 - Real.exp (-t)) * y else 0)
      (-β * (1 - Real.exp (-t)) * y) :=
    hasSum_single (0, 1) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
  have hadd_sum := h2d_base.add hsing
  have h4q : 4 * q = t / (1 + t / 2) := by dsimp [q]; ring
  have hterm_eq : (fun p : ℕ × ℕ ↦
      x ^ p.1 * y ^ p.2 * twoTypeLogBase β q p.1 p.2 +
        (if p = (0, 1) then -β * (1 - Real.exp (-t)) * y else 0)) =
      fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeLogCoeff β t p.1 p.2 := by
    ext ⟨i, j⟩
    by_cases h00 : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simp [twoTypeLogBase, twoTypeLogCoeff]
    · by_cases h01 : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := h01
        simp only [twoTypeLogBase, twoTypeLogCoeff, one_ne_zero, and_false, ↓reduceIte, zero_add,
          pow_zero, Nat.cast_one, div_one, Nat.choose_zero_right, mul_one, one_mul, pow_one,
          and_self]
        rw [show y * (4 * β * q) + -β * (1 - Real.exp (-t)) * y =
            y * (β * (4 * q - (1 - Real.exp (-t)))) by ring, h4q]
      · have hp : (i, j) ≠ (0, 1) := fun h ↦ h01 (Prod.ext_iff.mp h)
        simp only [twoTypeLogCoeff, h00, h01, hp, ↓reduceIte, add_zero]
        rfl
  rw [hterm_eq] at hadd_sum
  refine ⟨?_, ?_⟩
  · have hsum_eq : -4 * β * Real.log (1 - q * (x + y)) + -β * (1 - Real.exp (-t)) * y =
        -β * (1 - Real.exp (-t)) * y - 4 * β * Real.log (1 - q * (x + y)) := by
      ring
    rwa [hsum_eq] at hadd_sum
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
      (h_abs_summ.add hsing.summable.abs)
    rw [← congr_fun hterm_eq p]
    exact abs_add_le _ _

private lemma powCoeff_twoTypeLogCoeff_nonneg {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t)
    (k i j : ℕ) : 0 ≤ powCoeff (twoTypeLogCoeff β t) k i j := by
  induction k generalizing i j with
  | zero => dsimp [powCoeff]; split_ifs <;> norm_num
  | succ k ih =>
    dsimp only [powCoeff, conv2d]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (twoTypeLogCoeff_nonneg hβ ht u v) (ih (i - u) (j - v))

private lemma hasSum_powCoeff_twoTypeLogCoeff {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * powCoeff (twoTypeLogCoeff β t) k p.1 p.2)
      ((-β * (1 - Real.exp (-t)) * y -
        4 * β * Real.log (1 - ((t / 4) / (1 + t / 2)) * (x + y))) ^ k) ∧
      Summable (fun p : ℕ × ℕ ↦
        |x ^ p.1 * y ^ p.2 * powCoeff (twoTypeLogCoeff β t) k p.1 p.2|) := by
  induction k with
  | zero =>
    have hs0 : HasSum (fun p : ℕ × ℕ ↦ if p = (0, 0) then (1 : ℝ) else 0) 1 :=
      hasSum_single (0, 0) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
    have heq : (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * powCoeff (twoTypeLogCoeff β t) 0 p.1 p.2) =
        fun p : ℕ × ℕ ↦ if p = (0, 0) then (1 : ℝ) else 0 := by
      ext ⟨i, j⟩
      by_cases hp : (i, j) = (0, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
        simp [powCoeff]
      · have hp' : ¬(i = 0 ∧ j = 0) := fun h ↦ hp (Prod.ext h.1 h.2)
        simp [powCoeff, hp, hp']
    rw [heq, pow_zero]
    refine ⟨hs0, hs0.summable.congr fun p ↦ ?_⟩
    rw [congr_fun heq p]
    split_ifs <;> simp
  | succ k ih =>
    obtain ⟨ha1, ha2⟩ := hasSum_twoTypeLogCoeff hβ ht hx hy
    obtain ⟨hb1, hb2⟩ := ih
    have hconv := hasSum_conv2d_mul_pow ha1 hb1 ha2 hb2
    rw [pow_succ']
    exact hconv

private noncomputable def twoTypeExpCoeff (β t : ℝ) (i j : ℕ) : ℝ :=
  ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * powCoeff (twoTypeLogCoeff β t) k i j

private lemma twoTypeExpCoeff_nonneg {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    0 ≤ twoTypeExpCoeff β t i j :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity) (powCoeff_twoTypeLogCoeff_nonneg hβ ht k i j)

private lemma summable_expCoeff_half {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun z : ℕ × (ℕ × ℕ) ↦
      (z.1.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ z.2.1 * (1 / 2 : ℝ) ^ z.2.2 *
        powCoeff (twoTypeLogCoeff β t) z.1 z.2.1 z.2.2) := by
  let S₀ : ℝ := -β * (1 - Real.exp (-t)) * (1 / 2) -
    4 * β * Real.log (1 - ((t / 4) / (1 + t / 2)) * (1 / 2 + 1 / 2))
  let G : ℕ × (ℕ × ℕ) → ℝ := fun z ↦
    (z.1.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ z.2.1 * (1 / 2 : ℝ) ^ z.2.2 *
      powCoeff (twoTypeLogCoeff β t) z.1 z.2.1 z.2.2
  have hG_nonneg : ∀ z : ℕ × (ℕ × ℕ), 0 ≤ G z := fun z ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
      (powCoeff_twoTypeLogCoeff_nonneg hβ ht z.1 z.2.1 z.2.2)
  have hG_sig : ∀ k : ℕ, HasSum (fun p : ℕ × ℕ ↦ G (k, p)) ((k.factorial : ℝ)⁻¹ * S₀ ^ k) := by
    intro k
    have hk := (hasSum_powCoeff_twoTypeLogCoeff hβ ht k
      (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2) (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)).1.mul_left
      (k.factorial : ℝ)⁻¹
    exact hk.congr_fun fun p ↦ by dsimp [G]; ring
  rw [← (Equiv.sigmaEquivProd ℕ (ℕ × ℕ)).summable_iff]
  refine (summable_sigma_of_nonneg
    (fun z ↦ hG_nonneg (Equiv.sigmaEquivProd ℕ (ℕ × ℕ) z))).mpr ⟨fun k ↦ (hG_sig k).summable, ?_⟩
  have hcongr : (fun k : ℕ ↦ ∑' p : ℕ × ℕ, G (k, p)) =
      fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * S₀ ^ k := by
    ext k; exact (hG_sig k).tsum_eq
  change Summable (fun k : ℕ ↦ ∑' p : ℕ × ℕ, G (k, p))
  rw [hcongr]
  have hexp := NormedSpace.expSeries_div_hasSum_exp S₀
  rw [← Real.exp_eq_exp_ℝ] at hexp
  exact (hexp.congr_fun fun k ↦ by ring).summable

private lemma hasSum_twoTypeExpCoeff {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t)
    {x y : ℝ} (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) :
    HasSum (fun p : ℕ × ℕ ↦
        x ^ p.1 * y ^ p.2 * (twoTypeEmptyProb β t * twoTypeExpCoeff β t p.1 p.2))
      (twoTypeSpecialGenFun β x y t) := by
  have h1t : 0 < 1 + t / 2 := by linarith
  let q : ℝ := (t / 4) / (1 + t / 2)
  have hq_nonneg : 0 ≤ q := by positivity
  let S : ℝ := -β * (1 - Real.exp (-t)) * y - 4 * β * Real.log (1 - q * (x + y))
  have hG_summ := summable_expCoeff_half hβ ht
  have hb_summ : ∀ p : ℕ × ℕ,
      Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * powCoeff (twoTypeLogCoeff β t) k p.1 p.2) := by
    intro p
    have hs := hG_summ.comp_injective (Prod.mk_left_injective p)
    have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by positivity
    refine (hs.mul_left ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2)⁻¹).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    field_simp [hp_pos.ne']
  let F : ℕ × (ℕ × ℕ) → ℝ := fun z ↦
    (z.1.factorial : ℝ)⁻¹ * x ^ z.2.1 * y ^ z.2.2 *
      powCoeff (twoTypeLogCoeff β t) z.1 z.2.1 z.2.2
  have hF_summ : Summable F := by
    refine Summable.of_norm_bounded hG_summ fun ⟨k, p⟩ ↦ ?_
    dsimp [F]
    have hpc : 0 ≤ powCoeff (twoTypeLogCoeff β t) k p.1 p.2 :=
      powCoeff_twoTypeLogCoeff_nonneg hβ ht k p.1 p.2
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹), abs_pow, abs_pow,
      abs_of_nonneg hpc]
    have hx' : |x| ≤ 1 / 2 := hx.le
    have hy' : |y| ≤ 1 / 2 := hy.le
    gcongr
  have hF_sum1 : HasSum F (Real.exp S) := by
    have hsig : HasSum (fun k : ℕ ↦ ∑' p : ℕ × ℕ, F (k, p)) (Real.exp S) := by
      have hcongr : (fun k : ℕ ↦ ∑' p : ℕ × ℕ, F (k, p)) =
          fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * S ^ k := by
        ext k
        have hk := (hasSum_powCoeff_twoTypeLogCoeff hβ ht k hx.le hy.le).1.mul_left
          (k.factorial : ℝ)⁻¹
        exact (hk.congr_fun fun p ↦ by dsimp [F]; ring).tsum_eq
      rw [hcongr]
      have hexp := NormedSpace.expSeries_div_hasSum_exp S
      rw [← Real.exp_eq_exp_ℝ] at hexp
      exact hexp.congr_fun fun k ↦ by ring
    have hF_sig : HasSum (fun q' : (k : ℕ) × (ℕ × ℕ) ↦ F (q'.1, q'.2))
        (∑' z : ℕ × (ℕ × ℕ), F z) :=
      (Equiv.sigmaEquivProd ℕ (ℕ × ℕ)).hasSum_iff.mpr hF_summ.hasSum
    have heq := (hF_sig.sigma fun k ↦
      (hF_summ.comp_injective (Prod.mk_right_injective k)).hasSum).unique hsig
    rw [← heq]
    exact hF_summ.hasSum
  have hF_sum2 : HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeExpCoeff β t p.1 p.2)
      (Real.exp S) := by
    have hcomm : HasSum (fun p : (ℕ × ℕ) × ℕ ↦ F (p.2, p.1)) (Real.exp S) :=
      (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.mpr hF_sum1
    have hcomm_s := ((Equiv.sigmaEquivProd (ℕ × ℕ) ℕ).hasSum_iff.mpr hcomm).sigma fun p ↦
      (hF_summ.comp_injective (Prod.mk_left_injective p)).hasSum
    refine hcomm_s.congr_fun fun p ↦ ?_
    have hb' := (hb_summ p).hasSum.mul_left (x ^ p.1 * y ^ p.2)
    refine (hb'.congr_fun fun k ↦ ?_).tsum_eq.symm
    dsimp [F]; ring
  have hscaled := hF_sum2.mul_left (twoTypeEmptyProb β t)
  have hqxy_pos : 0 < 1 - q * (x + y) := by
    have h1 : |q * (x + y)| < 1 := by
      calc |q * (x + y)| = q * |x + y| := by rw [abs_mul, abs_of_nonneg hq_nonneg]
        _ ≤ q * (|x| + |y|) := mul_le_mul_of_nonneg_left (abs_add_le x y) hq_nonneg
        _ ≤ q * (1 / 2 + 1 / 2) := by gcongr
        _ = q := by ring
        _ < 1 := by dsimp [q]; rw [div_lt_one h1t]; linarith
    linarith [abs_lt.mp h1]
  have hrhs : twoTypeEmptyProb β t * Real.exp S = twoTypeSpecialGenFun β x y t := by
    rw [twoTypeEmptyProb_def, twoTypeSpecialGenFun_def]
    dsimp [S]
    have hlog : Real.log ((1 - q * (x + y)) ^ (4 * β)) = 4 * β * Real.log (1 - q * (x + y)) :=
      Real.log_rpow hqxy_pos (4 * β)
    have hlog_pow : Real.exp (-(4 * β * Real.log (1 - q * (x + y)))) =
        1 / (1 - q * (x + y)) ^ (4 * β) := by
      rw [Real.exp_neg, ← hlog, Real.exp_log (Real.rpow_pos_of_pos hqxy_pos _), one_div]
    have hexp_sub : Real.exp (-β * (1 - Real.exp (-t)) * y - 4 * β * Real.log (1 - q * (x + y))) =
        Real.exp (-β * (1 - Real.exp (-t)) * y) *
          Real.exp (-(4 * β * Real.log (1 - q * (x + y)))) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hexp_num : Real.exp (β * (1 - Real.exp (-t))) *
        Real.exp (-β * (1 - Real.exp (-t)) * y) =
        Real.exp (β * (1 - Real.exp (-t)) * (1 - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden_eq : (1 + t / 2) ^ (4 * β) * (1 - q * (x + y)) ^ (4 * β) =
        (1 + (t / 4) * (2 - x - y)) ^ (4 * β) := by
      rw [← Real.mul_rpow h1t.le hqxy_pos.le]
      congr 1; dsimp [q]; field_simp [h1t.ne']; ring
    rw [hexp_sub, hlog_pow, mul_one_div, div_mul_div_comm, hexp_num, hden_eq]
  rw [hrhs] at hscaled
  exact hscaled.congr_fun fun p ↦ by ring

/-- Nonnegativity $P_{m,n}(t) \ge 0$ (`main.tex:682-699`) for all $\beta > 0$,
$m, n \in \mathbb{N}$, and $t \ge 0$, proved via the compound-Poisson representation of
`twoTypeSpecialGenFun β x y t`. -/
theorem twoTypeSpecialProb_nonneg {β : ℝ} (hβ : 0 < β) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ twoTypeSpecialProb β m n t := by
  have hprob_gen : ∀ x y : ℝ, |x| < 1 / 2 → |y| < 1 / 2 →
      HasSum (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2 * twoTypeSpecialProb β p.1 p.2 t)
        (twoTypeSpecialGenFun β x y t) := by
    intro x y hx hy
    refine hasSum_twoTypeSpecialProb_mul_pow hβ ht ?_
    have hxy : |x| + |y| < 1 := by linarith
    have h1 : (t / 4) * (|x| + |y|) ≤ (t / 4) * 1 :=
      mul_le_mul_of_nonneg_left hxy.le (by positivity)
    linarith
  have hgen_eq : ∀ x y : ℝ, |x| < 1 / 2 → |y| < 1 / 2 →
      HasSum (fun p : ℕ × ℕ ↦
          x ^ p.1 * y ^ p.2 * (twoTypeEmptyProb β t * twoTypeExpCoeff β t p.1 p.2))
        (twoTypeSpecialGenFun β x y t) :=
    fun x y hx hy ↦ hasSum_twoTypeExpCoeff hβ ht hx hy
  have heq := eq_of_hasSum_pow2d_eq
    (a := fun i j ↦ twoTypeSpecialProb β i j t)
    (b := fun i j ↦ twoTypeEmptyProb β t * twoTypeExpCoeff β t i j)
    (f := fun x y ↦ twoTypeSpecialGenFun β x y t)
    (by norm_num : (0 : ℝ) < 1 / 2) hprob_gen hgen_eq m n
  rw [heq]
  have hE_nonneg : 0 ≤ twoTypeEmptyProb β t := by rw [twoTypeEmptyProb_def]; positivity
  exact mul_nonneg hE_nonneg (twoTypeExpCoeff_nonneg hβ ht m n)

/-- Total probability normalization (`main.tex:682-683`) $\sum_{m, n \ge 0} P_{m,n}(t) = 1$ for
$\beta > 0$ and $t \ge 0$. -/
theorem hasSum_twoTypeSpecialProb {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun p : ℕ × ℕ ↦ twoTypeSpecialProb β p.1 p.2 t) 1 := by
  have hxy : (t / 4) * (|(1 : ℝ)| + |(1 : ℝ)|) < 1 + t / 2 := by
    rw [abs_one]
    linarith
  have hsum := hasSum_twoTypeSpecialProb_mul_pow hβ ht hxy
  convert hsum using 1
  · ext p; simp
  · have hden : (1 + (t / 4) * (2 - 1 - 1)) ^ (4 * β) = 1 := by norm_num
    rw [twoTypeSpecialGenFun_def, hden]
    simp

/-- Uniform bound $|P_{m,n}(t)| \le 1$ for all $\beta > 0$, $t \ge 0$, and $m, n \in \mathbb{N}$. -/
theorem abs_twoTypeSpecialProb_le_one {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t)
    (m n : ℕ) : |twoTypeSpecialProb β m n t| ≤ 1 := by
  rw [abs_of_nonneg (twoTypeSpecialProb_nonneg hβ m n ht)]
  have hs := (hasSum_twoTypeSpecialProb hβ ht).summable.le_tsum (m, n)
    fun p _ ↦ twoTypeSpecialProb_nonneg hβ p.1 p.2 ht
  rwa [(hasSum_twoTypeSpecialProb hβ ht).tsum_eq] at hs

/-- Canonical probability measure instance for `twoTypeBranchingMeasure (twoTypeSpecialProb β) t`
whenever $\beta > 0$ and $t \ge 0$. -/
theorem instIsProbabilityMeasureTwoTypeSpecial {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.IsProbabilityMeasure (twoTypeBranchingMeasure (twoTypeSpecialProb β) t) :=
  instIsProbabilityMeasureTwoTypeBranchingMeasure
    (fun m n ↦ twoTypeSpecialProb_nonneg hβ m n ht) (hasSum_twoTypeSpecialProb hβ ht)

/-! ### 3. Marginal Distributions and Post-Mitotic Normalization -/

/-- Marginal progenitor identity (`\eqref{Pm-special}`, `main.tex:576, 686-688`):
$\sum_{n = 0}^\infty P_{m,n}(t) = P_m(t)$ for $\beta > 0$, $m \in \mathbb{N}$, and $t \ge 0$. -/
theorem hasSum_twoTypeSpecialProb_snd {β : ℝ} (hβ : 0 < β) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ twoTypeSpecialProb β m n t) (twoTypeProgenitorProb β m t) := by
  have hs_col : ∀ k : ℕ, Summable (fun n : ℕ ↦ twoTypeSpecialProb β k n t) := fun k ↦
    (hasSum_twoTypeSpecialProb hβ ht).summable.comp_injective (Prod.mk_right_injective k)
  have hrow : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ ↦ x ^ k * ∑' n : ℕ, twoTypeSpecialProb β k n t)
        (twoTypeSpecialGenFun β x 1 t) := by
    intro x hx
    have hxy : (t / 4) * (|x| + |(1 : ℝ)|) < 1 + t / 2 := by
      rw [abs_one]
      have h1 : |x| + 1 ≤ 2 := by linarith
      have h2 : (t / 4) * (|x| + 1) ≤ (t / 4) * 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hsum := hasSum_twoTypeSpecialProb_mul_pow hβ ht hxy
    have hfin : ∀ k : ℕ, HasSum (fun n : ℕ ↦ x ^ k * (1 : ℝ) ^ n * twoTypeSpecialProb β k n t)
        (x ^ k * ∑' n : ℕ, twoTypeSpecialProb β k n t) := fun k ↦ by
      simpa [one_pow, mul_one] using (hs_col k).hasSum.mul_left (x ^ k)
    exact ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hsum).sigma hfin
  have hprog : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ ↦ x ^ k * twoTypeProgenitorProb β k t)
        (twoTypeSpecialGenFun β x 1 t) := by
    intro x hx
    refine hasSum_twoTypeProgenitorProb_mul_pow hβ ht ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 4)]
    have h1 : (t / 4) * |x| ≤ (t / 4) * 1 :=
      mul_le_mul_of_nonneg_left hx.le (by positivity)
    linarith
  have heq := eq_of_hasSum_pow_eq one_pos hrow hprog m
  rw [← heq]
  exact (hs_col m).hasSum

/-- Marginal progenitor `tsum` identity (`\eqref{Pm-special}`, `main.tex:576, 686-688`). -/
theorem tsum_twoTypeSpecialProb_snd {β : ℝ} (hβ : 0 < β) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℕ, twoTypeSpecialProb β m n t) = twoTypeProgenitorProb β m t :=
  (hasSum_twoTypeSpecialProb_snd hβ m ht).tsum_eq

/-- Marginal post-mitotic identity (`\eqref{Pn-special}`, `main.tex:692-701`):
$\sum_{m = 0}^\infty P_{m,n}(t) = \Pi_n(t)$ for $\beta > 0$, $n \in \mathbb{N}$, and $t \ge 0$. -/
theorem hasSum_twoTypeSpecialProb_fst {β : ℝ} (hβ : 0 < β) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m : ℕ ↦ twoTypeSpecialProb β m n t) (twoTypePostMitoticProb β n t) := by
  have hs_row : ∀ k : ℕ, Summable (fun m : ℕ ↦ twoTypeSpecialProb β m k t) := fun k ↦
    (hasSum_twoTypeSpecialProb hβ ht).summable.comp_injective (Prod.mk_left_injective k)
  have hcol : ∀ y : ℝ, |y| < 1 →
      HasSum (fun k : ℕ ↦ y ^ k * ∑' m : ℕ, twoTypeSpecialProb β m k t)
        (twoTypeSpecialGenFun β 1 y t) := by
    intro y hy
    have hxy : (t / 4) * (|(1 : ℝ)| + |y|) < 1 + t / 2 := by
      rw [abs_one]
      have h1 : 1 + |y| ≤ 2 := by linarith
      have h2 : (t / 4) * (1 + |y|) ≤ (t / 4) * 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hsum := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_twoTypeSpecialProb_mul_pow hβ ht hxy)
    have hfin : ∀ k : ℕ, HasSum (fun m : ℕ ↦ (1 : ℝ) ^ m * y ^ k * twoTypeSpecialProb β m k t)
        (y ^ k * ∑' m : ℕ, twoTypeSpecialProb β m k t) := fun k ↦ by
      simpa [one_pow, one_mul] using (hs_row k).hasSum.mul_left (y ^ k)
    exact ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hsum).sigma hfin
  have hpost : ∀ y : ℝ, |y| < 1 →
      HasSum (fun k : ℕ ↦ y ^ k * twoTypePostMitoticProb β k t)
        (twoTypeSpecialGenFun β 1 y t) := by
    intro y hy
    refine hasSum_twoTypePostMitoticProb_mul_pow hβ ht ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 4)]
    have h1 : (t / 4) * |y| ≤ (t / 4) * 1 :=
      mul_le_mul_of_nonneg_left hy.le (by positivity)
    linarith
  have heq := eq_of_hasSum_pow_eq one_pos hcol hpost n
  rw [← heq]
  exact (hs_row n).hasSum

/-- Marginal post-mitotic `tsum` identity (`\eqref{Pn-special}`, `main.tex:692-701`). -/
theorem tsum_twoTypeSpecialProb_fst {β : ℝ} (hβ : 0 < β) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' m : ℕ, twoTypeSpecialProb β m n t) = twoTypePostMitoticProb β n t :=
  (hasSum_twoTypeSpecialProb_fst hβ n ht).tsum_eq

/-- Nonnegativity $\Pi_n(t) \ge 0$ (`\eqref{Pn-special}`, `main.tex:699`) for $\beta > 0$,
$n \in \mathbb{N}$, and $t \ge 0$. -/
theorem twoTypePostMitoticProb_nonneg {β : ℝ} (hβ : 0 < β) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ twoTypePostMitoticProb β n t := by
  rw [← tsum_twoTypeSpecialProb_fst hβ n ht]
  exact tsum_nonneg fun m ↦ twoTypeSpecialProb_nonneg hβ m n ht

/-- Total probability normalization $\sum_{n = 0}^\infty \Pi_n(t) = 1$ for $\beta > 0$ and
$t \ge 0$. -/
theorem hasSum_twoTypePostMitoticProb {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ twoTypePostMitoticProb β n t) 1 := by
  have hy : |(t / 4) * (1 : ℝ)| < 1 + t / 4 := by
    rw [mul_one, abs_of_nonneg (by positivity)]
    linarith
  have hsum := hasSum_twoTypePostMitoticProb_mul_pow hβ ht hy
  convert hsum using 1
  · ext n; simp
  · have hden : (1 + (t / 4) * (2 - 1 - 1)) ^ (4 * β) = 1 := by norm_num
    rw [twoTypeSpecialGenFun_def, hden]
    simp

end Papers.arxiv_2101_04498

end
