module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.MultipleSimplePoles

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Counterexample to Verbatim `liminf` Condition in `\label{eqn:Pscrna}`

Formal counterexample proving `erratum_cyclicDomPoleSetVerbatim_counterexample` for Section 7.2
(`\label{eqn:Pscrna}`, `sec_007_Extentions.tex`, lines 171, 176--177) of M. Khosravi and
R. S. Smith, *Regularized Identification with Internal Positivity Side-Information*,
`arXiv:2111.00407v1`, proved under standard Lean axioms.

Replacing $\lim_{t \to \infty} \rho^{-t} h_t = 0$ by $\liminf_{t \to \infty} \rho^{-t} |h_t| = 0$
renders `cyclicDomPoleSetVerbatim (1 / 4) 1` strictly larger than `simpleDomPoleSet (1 / 4)` and
admits finite-Hankel-rank sequences outside `intPosSet`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal Matrix

private lemma even_parity_rec_coeff_step (a : ℕ) : (2 * a + 1) % 2 = 1 ∧ (2 * a + 1) / 2 = a := by
  omega

private lemma irrational_two_mul_sqrt_two : Irrational (2 * Real.sqrt 2) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  refine irrational_sqrt_two.ne_rational a (2 * b) ?_
  push_cast
  have hab' : (a : ℝ) / (b : ℝ) = 2 * Real.sqrt 2 := hab.symm
  rw [← div_div, div_right_comm, hab']
  ring

private lemma exp_two_pi_mul_ne_one_err {ω : ℝ} (hω : Irrational ω) {k : ℕ} (hk : 1 ≤ k) :
    Complex.exp (((2 * Real.pi * ω * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨q, hq⟩ := hexp
  have hpiI_ne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcancel : ((ω * (k : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
    apply mul_right_cancel₀ hpiI_ne
    calc ((ω * (k : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)
        = ((2 * Real.pi * ω * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (q : ℂ) * (2 * ↑Real.pi * Complex.I) := hq
      _ = (q : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by ring
  have hreal : ω * (k : ℝ) = (q : ℝ) := by exact_mod_cast hcancel
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hω.ne_rational q (k : ℤ) (by push_cast; exact eq_div_of_mul_eq hk_ne hreal)

private lemma cesaro_geom_tendsto_zero_err {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), z ^ (t + 1))
      Filter.atTop (nhds 0) := by
  have hpos_sub : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm)
  have hgeom_bound : ∀ k : ℕ, ‖∑ t ∈ Finset.range (k + 1), z ^ (t + 1)‖ ≤ 2 / ‖1 - z‖ := by
    intro k
    have hid : (1 - z) * ∑ t ∈ Finset.range (k + 1), z ^ (t + 1) = z * (1 - z ^ (k + 1)) := by
      induction k with
      | zero => simp; ring
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hnorm := congr_arg norm hid
    rw [norm_mul, norm_mul, hz_norm, one_mul] at hnorm
    have hle2 : ‖1 - z ^ (k + 1)‖ ≤ 2 := by
      calc ‖1 - z ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (k + 1)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hz_norm, one_pow]; norm_num
    exact (le_div_iff₀' hpos_sub).mpr (hnorm.le.trans hle2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hconst : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (2 / ‖1 - z‖))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (Filter.tendsto_add_atTop_nat 1)
    simpa using h1.mul_const (2 / ‖1 - z‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hconst
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hgeom_bound k) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma not_intPos_cyclic_counterexample_seq :
    let g : ℕ → ℝ := geomMode (1 / 4) +
      fun t ↦ if Even t then PositiveSystem.irrationalCosineImpulse (3 / 4) (Real.sqrt 2) t else 0
    g ∉ intPosSet := by
  classical
  intro g hg
  obtain ⟨_, n, S, hS, himp⟩ :=
    (PositiveSystem.isInternallyPositive_iff_exists_entrywiseNonneg g).mp
      (mem_intPosSet_iff.mp hg)
  obtain ⟨hA, hb, hc, _⟩ := (PositiveSystem.isEntrywiseNonneg_iff S).mp hS
  let ρ₀ : ℝ := 9 / 16
  let ω' : ℝ := 2 * Real.sqrt 2
  have hω' : Irrational ω' := irrational_two_mul_sqrt_two
  have hρ₀ : 0 < ρ₀ := by norm_num [ρ₀]
  let B : Matrix (Fin n) (Fin n) ℝ := ρ₀⁻¹ • (S.A ^ 2)
  let b₁ : Fin n → ℝ := S.A *ᵥ S.b
  let c₁ : Fin n → ℝ := ρ₀⁻¹ • S.c
  have hB_nonneg : ∀ i j : Fin n, 0 ≤ B i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hρ₀.le) (by
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hA k j))
  have hb₁_nonneg : ∀ i : Fin n, 0 ≤ b₁ i := fun i ↦ by
    dsimp only [b₁]; rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hb j)
  have hc₁_nonneg : ∀ i : Fin n, 0 ≤ c₁ i := fun i ↦
    mul_nonneg (inv_nonneg.mpr hρ₀.le) (hc i)
  have hpow_nn : ∀ {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}, (∀ i j, 0 ≤ M i j) →
      ∀ (t : ℕ) (i j : Fin r), 0 ≤ (M ^ t) i j := by
    intro r M hM t
    induction t with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ t ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hM k j)
  have hBt_b_nn : ∀ (t : ℕ) (i : Fin n), 0 ≤ ((B ^ t) *ᵥ b₁) i := fun t i ↦ by
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpow_nn hB_nonneg t i j) (hb₁_nonneg j)
  have hBTt_c_nn : ∀ (s : ℕ) (i : Fin n), 0 ≤ ((Bᵀ ^ s) *ᵥ c₁) i := fun s i ↦ by
    rw [Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hpow_nn (fun a b ↦ hB_nonneg b a) s i j) (hc₁_nonneg j)
  have hcBtb : ∀ k : ℕ, c₁ ⬝ᵥ ((B ^ k) *ᵥ b₁) =
      (1 / 9 : ℝ) ^ (k + 1) + (1 + Real.cos (2 * Real.pi * ω' * ((k + 1 : ℕ) : ℝ))) := by
    intro k
    have hpow : B ^ k = (ρ₀⁻¹) ^ k • (S.A ^ (2 * k)) := by
      dsimp [B]; rw [smul_pow, ← pow_mul]
    have himp_k : S.c ⬝ᵥ ((S.A ^ (2 * k + 1)) *ᵥ S.b) = g (2 * (k + 1)) := by
      have hk := congr_fun himp (2 * k + 2)
      rw [PositiveSystem.LinearStateSpace.impulseResponse_succ] at hk
      rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at hk
    have hmul_b : (S.A ^ (2 * k)) *ᵥ b₁ = (S.A ^ (2 * k + 1)) *ᵥ S.b := by
      dsimp [b₁]; rw [Matrix.mulVec_mulVec, ← pow_succ]
    have hg_even : g (2 * (k + 1)) = (1 / 16 : ℝ) ^ (k + 1) +
        ρ₀ ^ (k + 1) * (1 + Real.cos (2 * Real.pi * ω' * ((k + 1 : ℕ) : ℝ))) := by
      have hev : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
      simp only [g, Pi.add_apply, geomMode_apply, hev, ↓reduceIte,
        PositiveSystem.irrationalCosineImpulse_apply]
      have hp1 : (1 / 4 : ℝ) ^ (2 * (k + 1)) = (1 / 16 : ℝ) ^ (k + 1) := by
        rw [pow_mul]; norm_num
      have hp2 : (3 / 4 : ℝ) ^ (2 * (k + 1)) = ρ₀ ^ (k + 1) := by
        rw [pow_mul]; norm_num [ρ₀]
      have harg : 2 * Real.pi * Real.sqrt 2 * ((2 * (k + 1) : ℕ) : ℝ) =
          2 * Real.pi * ω' * ((k + 1 : ℕ) : ℝ) := by
        dsimp [ω']; push_cast; ring
      rw [hp1, hp2, harg]
    rw [hpow, Matrix.smul_mulVec, hmul_b, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, himp_k, hg_even, ← mul_assoc, ← pow_succ]
    have h19 : ρ₀⁻¹ ^ (k + 1) * (1 / 16 : ℝ) ^ (k + 1) = (1 / 9 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; dsimp [ρ₀]; norm_num
    rw [mul_add, h19, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ₀.ne', one_pow, one_mul]
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦
    (∃ r : ℕ, 0 < ((B ^ r) *ᵥ b₁) i) ∧ (∃ s : ℕ, 0 < ((Bᵀ ^ s) *ᵥ c₁) i)
  have hI_fwd : ∀ u ∈ I, ∀ v ∉ I, ∀ t : ℕ, B u v * ((B ^ t) *ᵥ b₁) v = 0 := by
    intro u hu v hv t; by_contra hne
    have hBuv : 0 < B u v := lt_of_le_of_ne (hB_nonneg u v) fun h0 ↦ hne (by rw [← h0, zero_mul])
    have hBv : 0 < ((B ^ t) *ᵥ b₁) v :=
      lt_of_le_of_ne (hBt_b_nn t v) fun h0 ↦ hne (by rw [← h0, mul_zero])
    obtain ⟨_, s, hs⟩ := (Finset.mem_filter.mp hu).2
    have hBTv : 0 < ((Bᵀ ^ (s + 1)) *ᵥ c₁) v := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
      refine lt_of_lt_of_le (mul_pos hBuv hs)
        (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hB_nonneg w v) (hBTt_c_nn s w))
          (Finset.mem_univ u))
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨t, hBv⟩, ⟨s + 1, hBTv⟩⟩)
  have hI_bwd : ∀ v ∈ I, ∀ u ∉ I, ∀ s : ℕ, Bᵀ v u * ((Bᵀ ^ s) *ᵥ c₁) u = 0 := by
    intro v hv u hu s; by_contra hne
    have hBuv : 0 < B u v := lt_of_le_of_ne (hB_nonneg u v)
      fun h0 ↦ hne (by simp [Matrix.transpose_apply, ← h0])
    have hBu : 0 < ((Bᵀ ^ s) *ᵥ c₁) u :=
      lt_of_le_of_ne (hBTt_c_nn s u) fun h0 ↦ hne (by rw [← h0, mul_zero])
    obtain ⟨⟨r, hr⟩, _⟩ := (Finset.mem_filter.mp hv).2
    have hBru : 0 < ((B ^ (r + 1)) *ᵥ b₁) u := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
      refine lt_of_lt_of_le (mul_pos hBuv hr)
        (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hB_nonneg u w) (hBt_b_nn r w))
          (Finset.mem_univ v))
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨r + 1, hBru⟩, ⟨s, hBu⟩⟩)
  let m : ℕ := I.card
  let e : Fin m ≃ {i : Fin n // i ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let B₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ B (e i).1 (e j).1
  let b₀ : Fin m → ℝ := fun i ↦ b₁ (e i).1
  let c₀ : Fin m → ℝ := fun i ↦ c₁ (e i).1
  have hB₀_nn : ∀ i j : Fin m, 0 ≤ B₀ i j := fun i j ↦ hB_nonneg (e i).1 (e j).1
  have hB₀b_eq : ∀ (t : ℕ) (i : Fin m), ((B₀ ^ t) *ᵥ b₀) i = ((B ^ t) *ᵥ b₁) (e i).1 := fun t ↦ by
    induction t with
    | zero => intro i; simp [b₀]
    | succ t ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct]
      simp only [Matrix.row_apply, B₀, Matrix.of_apply, ih]
      rw [e.sum_comp (fun x : {k : Fin n // k ∈ I} ↦ B (e i).1 x.1 * ((B ^ t) *ᵥ b₁) x.1),
        Finset.sum_coe_sort I (fun k ↦ B (e i).1 k * ((B ^ t) *ᵥ b₁) k)]
      exact Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦ hI_fwd (e i).1 (e i).2 v hv t
  have hB₀Tc_eq : ∀ (s : ℕ) (i : Fin m),
      ((B₀ᵀ ^ s) *ᵥ c₀) i = ((Bᵀ ^ s) *ᵥ c₁) (e i).1 := fun s ↦ by
    induction s with
    | zero => intro i; simp [c₀]
    | succ s ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec,
        Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct]
      simp only [Matrix.row_apply, Matrix.transpose_apply, B₀, Matrix.of_apply, ih]
      rw [e.sum_comp (fun x : {k : Fin n // k ∈ I} ↦ B x.1 (e i).1 * ((Bᵀ ^ s) *ᵥ c₁) x.1),
        Finset.sum_coe_sort I (fun k ↦ B k (e i).1 * ((Bᵀ ^ s) *ᵥ c₁) k)]
      exact Finset.sum_subset (Finset.subset_univ I) fun u _ hu ↦ hI_bwd (e i).1 (e i).2 u hu s
  have hc₀B₀b : ∀ t : ℕ, c₀ ⬝ᵥ ((B₀ ^ t) *ᵥ b₀) =
      (1 / 9 : ℝ) ^ (t + 1) + (1 + Real.cos (2 * Real.pi * ω' * ((t + 1 : ℕ) : ℝ))) := fun t ↦ by
    rw [← hcBtb t, dotProduct, dotProduct]
    simp only [c₀, hB₀b_eq]
    rw [e.sum_comp (fun x : {k : Fin n // k ∈ I} ↦ c₁ x.1 * ((B ^ t) *ᵥ b₁) x.1),
      Finset.sum_coe_sort I (fun k ↦ c₁ k * ((B ^ t) *ᵥ b₁) k)]
    refine Finset.sum_subset (Finset.subset_univ I) fun v _ hv ↦ ?_
    by_contra hne
    have hcv : 0 < c₁ v := lt_of_le_of_ne (hc₁_nonneg v) fun h0 ↦ hne (by rw [← h0, zero_mul])
    have hBv : 0 < ((B ^ t) *ᵥ b₁) v :=
      lt_of_le_of_ne (hBt_b_nn t v) fun h0 ↦ hne (by rw [← h0, mul_zero])
    exact hv (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, ⟨t, hBv⟩, ⟨0, by simpa using hcv⟩⟩)
  have hB₀_bdd_ij : ∀ i j : Fin m, ∃ M_ij : ℝ, 0 ≤ M_ij ∧ ∀ t : ℕ, (B₀ ^ t) i j ≤ M_ij := by
    intro i j
    obtain ⟨⟨r, hr⟩, _⟩ := (Finset.mem_filter.mp (e j).2).2
    obtain ⟨_, s, hs⟩ := (Finset.mem_filter.mp (e i).2).2
    rw [← hB₀b_eq r j] at hr
    rw [← hB₀Tc_eq s i] at hs
    refine ⟨3 / (((B₀ᵀ ^ s) *ᵥ c₀) i * ((B₀ ^ r) *ᵥ b₀) j),
      div_nonneg (by norm_num) (mul_nonneg hs.le hr.le), fun t ↦ ?_⟩
    rw [le_div_iff₀ (mul_pos hs hr)]
    have htot : c₀ ⬝ᵥ ((B₀ ^ (s + t + r)) *ᵥ b₀) ≤ 3 := by
      rw [hc₀B₀b]
      have hp : (1 / 9 : ℝ) ^ (s + t + r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [Real.cos_le_one (2 * Real.pi * ω' * ((s + t + r + 1 : ℕ) : ℝ))]
    refine le_trans ?_ htot
    have hsplit : c₀ ⬝ᵥ ((B₀ ^ (s + t + r)) *ᵥ b₀) =
        ((B₀ᵀ ^ s) *ᵥ c₀) ⬝ᵥ ((B₀ ^ t) *ᵥ ((B₀ ^ r) *ᵥ b₀)) := by
      rw [pow_add, pow_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.transpose_pow, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hsplit, dotProduct]
    have hB₀b_nn : ∀ u : Fin m, 0 ≤ ((B₀ ^ r) *ᵥ b₀) u := fun u ↦ by
      rw [hB₀b_eq]; exact hBt_b_nn r (e u).1
    have hB₀Tc_nn : ∀ u : Fin m, 0 ≤ ((B₀ᵀ ^ s) *ᵥ c₀) u := fun u ↦ by
      rw [hB₀Tc_eq]; exact hBTt_c_nn s (e u).1
    have hi_le := Finset.single_le_sum (f := fun u : Fin m ↦
        ((B₀ᵀ ^ s) *ᵥ c₀) u * ((B₀ ^ t) *ᵥ ((B₀ ^ r) *ᵥ b₀)) u)
      (fun u _ ↦ mul_nonneg (hB₀Tc_nn u) (by
        rw [Matrix.mulVec_apply, dotProduct]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hpow_nn hB₀_nn t u w) (hB₀b_nn w)))
      (Finset.mem_univ i)
    refine le_trans ?_ hi_le
    rw [Matrix.mulVec_apply, dotProduct]
    have hj_le := Finset.single_le_sum
      (f := fun w : Fin m ↦ (B₀ ^ t) i w * ((B₀ ^ r) *ᵥ b₀) w)
      (fun w _ ↦ mul_nonneg (hpow_nn hB₀_nn t i w) (hB₀b_nn w)) (Finset.mem_univ j)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hj_le hs.le)
  choose M_ij hM_ij_nn hM_ij using fun i j : Fin m ↦ hB₀_bdd_ij i j
  let M_unif : ℝ := ∑ p : Fin m, ∑ q : Fin m, M_ij p q
  have hM_unif : ∀ (t : ℕ) (i j : Fin m), (B₀ ^ t) i j ≤ M_unif := fun t i j ↦
    (hM_ij i j t).trans ((Finset.single_le_sum (fun q _ ↦ hM_ij_nn i q)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hM_ij_nn p q) (Finset.mem_univ i)))
  let M' : ℝ := max M_unif 0
  let K_b : ℝ := ∑ j : Fin m, M' * b₀ j
  have hKb_nn : 0 ≤ K_b := Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_max_right _ _) (hb₁_nonneg _)
  have hB₀b_le : ∀ (t : ℕ) (i : Fin m), ‖(((B₀ ^ t) *ᵥ b₀) i : ℂ)‖ ≤ K_b := fun t i ↦ by
    have hnn : 0 ≤ ((B₀ ^ t) *ᵥ b₀) i := by rw [hB₀b_eq]; exact hBt_b_nn t (e i).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, Matrix.mulVec_apply, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right ((hM_unif t i j).trans (le_max_left _ _)) (hb₁_nonneg _)
  let μ : ℂ := Complex.exp (((2 * Real.pi * ω' : ℝ) : ℂ) * Complex.I)
  let ζ : ℂ := μ⁻¹
  have hμ_norm : ‖μ‖ = 1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ω')
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, hμ_norm]
  have hμ_ne0 : μ ≠ 0 := Complex.exp_ne_zero _
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦
    exp_two_pi_mul_ne_one_err hω' le_rfl (by simpa [μ] using inv_eq_one.mp h1)
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := fun h1 ↦ by
    have hμ2 : μ ^ 2 = 1 := inv_eq_one.mp (by simpa [ζ, inv_pow] using h1)
    have hexp2 : Complex.exp (((2 * Real.pi * ω' * ((2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← hμ2, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    exact exp_two_pi_mul_ne_one_err hω' (by decide) hexp2
  let vSeq : ℕ → Fin m → ℂ := fun k i ↦
    ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)
  have hvSeq_mem : ∀ k : ℕ, vSeq k ∈ Metric.closedBall (0 : Fin m → ℂ) K_b := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hKb_nn]
    intro i; dsimp only [vSeq]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)‖ ≤
        ((k + 1 : ℕ) : ℝ) * K_b := by
      calc ‖∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)‖
          ≤ ∑ t ∈ Finset.range (k + 1), ‖ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.range (k + 1), K_b := Finset.sum_le_sum fun t _ ↦ by
            rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hB₀b_le t i
        _ = ((k + 1 : ℕ) : ℝ) * K_b := by simp
    exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))).mpr hsum_le
  obtain ⟨v, _, φ, hφ_mono, hv_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hvSeq_mem
  have hdiff_zero : Filter.Tendsto
      (fun k : ℕ ↦ (B₀.map Complex.ofReal) *ᵥ vSeq k - μ • vSeq k)
      Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]; intro i
    have htele : ∀ k : ℕ, ((B₀.map Complex.ofReal) *ᵥ vSeq k - μ • vSeq k) i =
        ((k + 1 : ℕ) : ℂ)⁻¹ *
          (ζ ^ (k + 1) * (((B₀ ^ (k + 1)) *ᵥ b₀) i : ℂ) - (b₀ i : ℂ)) := fun k ↦ by
      have hmap_mv : ((B₀.map Complex.ofReal) *ᵥ vSeq k) i =
          ∑ j : Fin m, (B₀ i j : ℂ) * vSeq k j := by
        simp [Matrix.mulVec_apply, dotProduct]
      rw [Pi.sub_apply, hmap_mv, Pi.smul_apply, smul_eq_mul]; dsimp only [vSeq]
      have hlhs : (∑ j : Fin m, (B₀ i j : ℂ) * (((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) j : ℂ))) =
          ((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ (t + 1)) *ᵥ b₀) i : ℂ) := by
        have hcomm : ∀ j : Fin m, (B₀ i j : ℂ) * (((k + 1 : ℕ) : ℂ)⁻¹ *
              ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) j : ℂ)) =
            ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1),
              (B₀ i j : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) j : ℂ)) := fun j ↦ by
          rw [← mul_assoc, mul_comm (B₀ i j : ℂ) _, mul_assoc, Finset.mul_sum]
        simp_rw [hcomm]; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ' B₀, ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
        push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.row_apply]; ring
      have hrhs : μ * (((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) =
          ((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ t * (((B₀ ^ t) *ᵥ b₀) i : ℂ) := by
        rw [← mul_assoc, mul_comm μ _, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hμζ : μ * ζ ^ (t + 1) = ζ ^ t := by
          dsimp [ζ]; rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ_ne0, one_mul]
        rw [← mul_assoc, hμζ]
      rw [hlhs, hrhs, ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun t : ℕ ↦ ζ ^ t * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) (k + 1)]
      simp
    simp_rw [htele]; rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hconst : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (K_b + ‖(b₀ i : ℂ)‖))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using h1.mul_const (K_b + ‖(b₀ i : ℂ)‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hconst
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc ‖ζ ^ (k + 1) * (((B₀ ^ (k + 1)) *ᵥ b₀) i : ℂ) - (b₀ i : ℂ)‖
        ≤ ‖ζ ^ (k + 1) * (((B₀ ^ (k + 1)) *ᵥ b₀) i : ℂ)‖ + ‖(b₀ i : ℂ)‖ := norm_sub_le _ _
      _ ≤ K_b + ‖(b₀ i : ℂ)‖ := by
          rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; linarith [hB₀b_le (k + 1) i]
  have heig : (B₀.map Complex.ofReal) *ᵥ v = μ • v := by
    have h1 : Filter.Tendsto (fun j : ℕ ↦ (B₀.map Complex.ofReal) *ᵥ vSeq (φ j) - μ • vSeq (φ j))
        Filter.atTop (nhds ((B₀.map Complex.ofReal) *ᵥ v - μ • v)) := by
      rw [tendsto_pi_nhds]; intro i
      simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        Matrix.map_apply]
      exact (tendsto_finsetSum Finset.univ fun l _ ↦
        (tendsto_pi_nhds.mp hv_lim l).const_mul _).sub ((tendsto_pi_nhds.mp hv_lim i).const_smul μ)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 (hdiff_zero.comp hφ_mono.tendsto_atTop))
  have hgeom9_le : ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ (t + 1) ≤ 1 / 8 := fun k ↦ by
    have hid : ∀ n : ℕ, (8 / 9 : ℝ) * ∑ t ∈ Finset.range n, (1 / 9 : ℝ) ^ t = 1 - (1 / 9 : ℝ) ^ n :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have h9 : ∑ t ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ t ≤ 9 / 8 := by
      linarith [hid (k + 1), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) (k + 1)]
    have hshift : ∑ t ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ (t + 1) =
        (1 / 9 : ℝ) * ∑ t ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  have hgeom9_lim : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ *
      ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((1 / 9 : ℝ) ^ (t + 1) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hconst : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (1 / 8 : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using h1.mul_const (1 / 8 : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hconst
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc ‖∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((1 / 9 : ℝ) ^ (t + 1) : ℝ) : ℂ)‖
        ≤ ∑ t ∈ Finset.range (k + 1), ‖ζ ^ (t + 1) * (((1 / 9 : ℝ) ^ (t + 1) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ t ∈ Finset.range (k + 1), (1 / 9 : ℝ) ^ (t + 1) := Finset.sum_congr rfl fun t _ ↦ by
          rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (by norm_num) _)]
      _ ≤ 1 / 8 := hgeom9_le k
  have hread_lim : Filter.Tendsto (fun k : ℕ ↦ ∑ i : Fin m, (c₀ i : ℂ) * vSeq k i)
      Filter.atTop (nhds ((1 / 2 : ℝ) : ℂ)) := by
    have hexpand : ∀ k : ℕ, (∑ i : Fin m, (c₀ i : ℂ) * vSeq k i) =
        ((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((1 / 9 : ℝ) ^ (t + 1) : ℝ) : ℂ) +
          ((1 / 2 : ℝ) : ℂ) +
          ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) +
          ((1 / 2 : ℝ) : ℂ) *
            (((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1), (ζ ^ 2) ^ (t + 1)) := fun k ↦ by
      dsimp only [vSeq]
      have hcomm : ∀ i : Fin m, (c₀ i : ℂ) * (((k + 1 : ℕ) : ℂ)⁻¹ *
            ∑ t ∈ Finset.range (k + 1), ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) =
          ((k + 1 : ℕ) : ℂ)⁻¹ * ∑ t ∈ Finset.range (k + 1),
            (c₀ i : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ)) := fun i ↦ by
        rw [← mul_assoc, mul_comm (c₀ i : ℂ) _, mul_assoc, Finset.mul_sum]
      simp_rw [hcomm]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ t : ℕ,
          (∑ i : Fin m, (c₀ i : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ))) =
            ζ ^ (t + 1) * (((1 / 9 : ℝ) ^ (t + 1) : ℝ) : ℂ) +
              ((1 / 2 : ℝ) : ℂ) + ζ ^ (t + 1) + ((1 / 2 : ℝ) : ℂ) * (ζ ^ 2) ^ (t + 1) := by
        intro t
        have hdot : (∑ i : Fin m, (c₀ i : ℂ) * (ζ ^ (t + 1) * (((B₀ ^ t) *ᵥ b₀) i : ℂ))) =
            ζ ^ (t + 1) * ((c₀ ⬝ᵥ ((B₀ ^ t) *ᵥ b₀) : ℝ) : ℂ) := by
          rw [dotProduct]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hdot, hc₀B₀b t]
        have hμt : μ ^ (t + 1) =
            Complex.exp (((2 * Real.pi * ω' * ((t + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp [μ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hζt : ζ ^ (t + 1) =
            Complex.exp (-(((2 * Real.pi * ω' * ((t + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) := by
          dsimp [ζ]; rw [inv_pow, hμt, ← Complex.exp_neg]
        have heuler : 2 * (Real.cos (2 * Real.pi * ω' * ((t + 1 : ℕ) : ℝ)) : ℂ) =
            μ ^ (t + 1) + ζ ^ (t + 1) := by
          rw [hμt, hζt, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
            Complex.sin_neg, ← Complex.ofReal_cos]; ring
        have hcosC : (Real.cos (2 * Real.pi * ω' * ((t + 1 : ℕ) : ℝ)) : ℂ) =
            2⁻¹ * (μ ^ (t + 1) + ζ ^ (t + 1)) := by linear_combination (1 / 2 : ℂ) * heuler
        simp only [Complex.ofReal_add, Complex.ofReal_one, hcosC]
        have hζμ : ζ ^ (t + 1) * μ ^ (t + 1) = 1 := by
          dsimp [ζ]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (t + 1) hμ_ne0)]
        have hζζ : ζ ^ (t + 1) * ζ ^ (t + 1) = (ζ ^ 2) ^ (t + 1) := by ring
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        linear_combination (1 / 2 : ℂ) * hζμ + (1 / 2 : ℂ) * hζζ
      simp_rw [hinner]
      have hkC_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcancel : ((k + 1 : ℕ) : ℂ)⁻¹ * (((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
          ((1 / 2 : ℝ) : ℂ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hkC_ne, one_mul]
      rw [mul_add, mul_add, mul_add, hcancel, ← Finset.mul_sum,
        mul_left_comm ((k + 1 : ℕ) : ℂ)⁻¹ ((1 / 2 : ℝ) : ℂ)]
    simp_rw [hexpand]
    have h1 := cesaro_geom_tendsto_zero_err hζ_norm hζ_ne1
    have hζ2_norm : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
    have h2 := (cesaro_geom_tendsto_zero_err hζ2_norm hζ2_ne1).const_mul ((1 / 2 : ℝ) : ℂ)
    simpa using ((hgeom9_lim.add tendsto_const_nhds).add h1).add h2
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hsub1 := hread_lim.comp hφ_mono.tendsto_atTop
    have hsub2 : Filter.Tendsto (fun j : ℕ ↦ ∑ i : Fin m, (c₀ i : ℂ) * vSeq (φ j) i)
        Filter.atTop (nhds (∑ i : Fin m, (c₀ i : ℂ) * v i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_pi_nhds.mp hv_lim i).const_mul _
    have heq := tendsto_nhds_unique hsub2 hsub1
    rw [hv0] at heq; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at heq
    have h0 : (1 / 2 : ℝ) = 0 := by exact_mod_cast heq.symm
    norm_num at h0
  obtain ⟨k, hk1, _, hμk⟩ := PositiveSystem.exists_pow_eq_one_of_nonneg_powerBounded_eigenvector B₀
    hB₀_nn ⟨M_unif, hM_unif⟩ hμ_norm hv_ne heig
  have hexpk : Complex.exp (((2 * Real.pi * ω' * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← hμk]; dsimp [μ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  exact exp_two_pi_mul_ne_one_err hω' hk1 hexpk

/-- Counterexample refuting `\label{eqn:Pscrna}` (`sec_007_Extentions.tex`, line 171) and the two
attendant claims at lines 176--177: using $\liminf_{t \to \infty} \rho^{-t} |h_t| = 0$ defines
`cyclicDomPoleSetVerbatim (1 / 4) 1` strictly larger than `simpleDomPoleSet (1 / 4)` and allows
finite-Hankel-rank sequences outside `intPosSet`. -/
theorem erratum_cyclicDomPoleSetVerbatim_counterexample :
    let g : ℕ → ℝ := geomMode (1 / 4) +
      fun t ↦ if Even t then PositiveSystem.irrationalCosineImpulse (3 / 4) (Real.sqrt 2) t else 0
    g ∈ cyclicDomPoleSetVerbatim (1 / 4) 1 ∧
      g ∉ simpleDomPoleSet (1 / 4) ∧
      g ∉ intPosSet ∧
      cyclicDomPoleSetVerbatim (1 / 4) 1 ≠ simpleDomPoleSet (1 / 4) ∧
      ¬ (cyclicDomPoleSetVerbatim (1 / 4) 1 ⊆ intPosSet) := by
  let f : ℕ → ℝ := geomMode (1 / 4)
  let h : ℕ → ℝ :=
    fun t ↦ if Even t then PositiveSystem.irrationalCosineImpulse (3 / 4) (Real.sqrt 2) t else 0
  let g : ℕ → ℝ := f + h
  have hf_mem : f ∈ cyclicDomModeSet (1 / 4) 1 :=
    (mem_cyclicDomModeSet_iff_periodic (by norm_num) (by norm_num) one_pos).mpr
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun t ↦ by simp [f, geomMode_apply]⟩
  have hh_nn : ∀ t : ℕ, 0 ≤ h t := fun t ↦ by
    dsimp [h]; split_ifs
    · exact PositiveSystem.irrationalCosineImpulse_nonneg (by norm_num) (Real.sqrt 2) t
    · exact le_rfl
  have hh_l1 : Memℓp h 1 := by
    refine (PositiveSystem.memℓp_irrationalCosineImpulse (ρ := 3 / 4)
      (by norm_num) (by norm_num) (Real.sqrt 2)).mono' fun t ↦ ?_
    dsimp [h]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hh_fhr : PositiveSystem.HasFiniteHankelRank h := by
    let v : ℕ → ℝ := PositiveSystem.irrationalCosineImpulse (9 / 16) (2 * Real.sqrt 2)
    have hv_eq : ∀ q : ℕ, h (2 * q) = v q := fun q ↦ by
      have hev : Even (2 * q) := ⟨q, by ring⟩
      dsimp [h, v]; simp only [hev, ↓reduceIte, PositiveSystem.irrationalCosineImpulse_apply]
      have hp : (3 / 4 : ℝ) ^ (2 * q) = (9 / 16 : ℝ) ^ q := by rw [pow_mul]; norm_num
      have harg : 2 * Real.pi * Real.sqrt 2 * ((2 * q : ℕ) : ℝ) =
          2 * Real.pi * (2 * Real.sqrt 2) * (q : ℝ) := by push_cast; ring
      rw [hp, harg]
    have hv_fhr := PositiveSystem.hasFiniteHankelRank_irrationalCosineImpulse
      (9 / 16 : ℝ) (2 * Real.sqrt 2)
    obtain ⟨m, hm, a, ha⟩ := (PositiveSystem.hasFiniteHankelRank_iff_exists_recurrence v).mp hv_fhr
    rw [PositiveSystem.hasFiniteHankelRank_iff_exists_recurrence]
    let a' : Fin (2 * m + 1) → ℝ := fun j ↦
      if hj : j.1 % 2 = 1 then a ⟨j.1 / 2, by omega⟩ else 0
    refine ⟨2 * m + 1, by omega, a', fun t ↦ ?_⟩
    rcases Nat.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hsum_odd : (∑ j : Fin (2 * m + 1), a' j * h (q + q + j.1 + 1)) =
          ∑ k : Fin m, a k * v (q + k.1 + 1) := by
        let fsum : Fin (2 * m + 1) → ℝ := fun j ↦ a' j * h (q + q + j.1 + 1)
        change (∑ j : Fin (2 * m + 1), fsum j) = ∑ k : Fin m, a k * v (q + k.1 + 1)
        have hf_even : ∀ j : Fin (2 * m + 1), j.1 % 2 = 0 → fsum j = 0 := fun j hj ↦ by
          dsimp [fsum, a']; simp [hj]
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ j.1 % 2 = 1), fsum j =
            ∑ k : Fin m, a k * v (q + k.1 + 1) :=
          Finset.sum_bij (fun j hj ↦ ⟨j.1 / 2, by
            have := (Finset.mem_filter.mp hj).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hv := congrArg Fin.val heq; dsimp only at hv; omega))
            (fun k _ ↦ ⟨⟨2 * k.1 + 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (even_parity_rec_coeff_step k.1).1⟩,
              Fin.ext (even_parity_rec_coeff_step k.1).2⟩)
            fun j hj ↦ by
              have hj1 := (Finset.mem_filter.mp hj).2
              have hj_eq : q + q + j.1 + 1 = 2 * (q + j.1 / 2 + 1) := by omega
              dsimp only [fsum, a']; simp only [hj1, ↓reduceDIte, hj_eq, hv_eq]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (2 * m + 1) ↦ j.1 % 2 = 1) fsum]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ ¬ j.1 % 2 = 1), fsum j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hf_even j (by
            have := (Finset.mem_filter.mp hj).2; omega)
        rw [h0, add_zero, hbij]
      have hLHS : q + q + (2 * m + 1) + 1 = 2 * (q + m + 1) := by ring
      rw [hLHS, hv_eq, hsum_odd]
      exact ha q
    · have hodd : ¬ Even (2 * q + 1 + (2 * m + 1) + 1) := by
        intro ⟨k, hk⟩; omega
      have hh0 : h (2 * q + 1 + (2 * m + 1) + 1) = 0 := by dsimp [h]; simp [hodd]
      rw [hh0, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.1 % 2 = 1
      · have hodd_j : ¬ Even (2 * q + 1 + j.1 + 1) := by intro ⟨k, hk⟩; omega
        have hh_j : h (2 * q + 1 + j.1 + 1) = 0 := by dsimp [h]; simp [hodd_j]
        rw [hh_j, mul_zero]
      · dsimp [a']; simp [hj]
  have hf_fhr : PositiveSystem.HasFiniteHankelRank f := by
    rw [show f = fun t : ℕ ↦ (1 / 4 : ℝ) ^ t by ext t; simp [f, geomMode_apply]]
    exact PositiveSystem.hasFiniteHankelRank_pow (1 / 4 : ℝ)
  have hf_l1 : Memℓp f 1 := memℓp_geomMode (by norm_num : |(1 / 4 : ℝ)| < 1)
  have hg_ext_fhr : g ∈ extPosFiniteRankSet := mem_extPosFiniteRankSet_iff.mpr
    ⟨mem_extPosSet_iff_nonneg.mpr ⟨hf_l1.add hh_l1,
      fun t ↦ by
        change 0 ≤ geomMode (1 / 4) t + h t
        rw [geomMode_apply]
        exact add_nonneg (pow_nonneg (by norm_num) t) (hh_nn t)⟩, hf_fhr.add hh_fhr⟩
  have hliminf0 :
      Filter.liminf (fun t : ℕ ↦ ((|h t| / (1 / 4 : ℝ) ^ t : ℝ) : EReal)) Filter.atTop = 0 := by
    refine le_antisymm ?_ ?_
    · refine Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ?_)
      have hodd : ¬ Even (2 * N + 1) := by intro ⟨k, hk⟩; omega
      refine ⟨2 * N + 1, by omega, ?_⟩
      simp [h, hodd]
    · exact Filter.le_liminf_of_le (h := Filter.Eventually.of_forall fun t ↦
        EReal.coe_nonneg.mpr (div_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) t)))
  have hg_verb : g ∈ cyclicDomPoleSetVerbatim (1 / 4) 1 :=
    mem_cyclicDomPoleSetVerbatim_iff.mpr ⟨hg_ext_fhr, f, hf_mem, h, hh_l1, hliminf0, rfl⟩
  have hg_not_simple : g ∉ simpleDomPoleSet (1 / 4) := by
    intro hg_s
    obtain ⟨_, _, _, a, _, ha_lim⟩ := mem_simpleDomPoleSet_iff.mp hg_s
    have ha_odd : Filter.Tendsto (fun k : ℕ ↦ g (2 * k + 1) / (1 / 4 : ℝ) ^ (2 * k + 1))
        Filter.atTop (nhds 1) := by
      have hconst : (fun k : ℕ ↦ g (2 * k + 1) / (1 / 4 : ℝ) ^ (2 * k + 1)) = fun _ ↦ 1 := by
        ext k
        have hodd : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
        have hk0 : h (2 * k + 1) = 0 := by dsimp [h]; simp [hodd]
        change (f (2 * k + 1) + h (2 * k + 1)) / (1 / 4 : ℝ) ^ (2 * k + 1) = 1
        dsimp [f]
        rw [geomMode_apply, hk0, add_zero, div_self (pow_ne_zero _ (by norm_num))]
      rw [hconst]; exact tendsto_const_nhds
    have hsub_odd := ha_lim.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega :
      Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop)
    have ha1 : a = 1 := tendsto_nhds_unique hsub_odd ha_odd
    subst ha1
    have hsub_even := ha_lim.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega :
      Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop)
    have hcos_lim : Filter.Tendsto
        (fun k : ℕ ↦ Real.cos (4 * Real.pi * Real.sqrt 2 * (k : ℝ)))
        Filter.atTop (nhds (-1)) := by
      have hdiff_zero : Filter.Tendsto (fun k : ℕ ↦ g (2 * k) / (1 / 4 : ℝ) ^ (2 * k) - 1)
          Filter.atTop (nhds 0) := by
        simpa using hsub_even.sub (tendsto_const_nhds (x := (1 : ℝ)))
      have hcos_plus_zero : Filter.Tendsto
          (fun k : ℕ ↦ 1 + Real.cos (4 * Real.pi * Real.sqrt 2 * (k : ℝ)))
          Filter.atTop (nhds 0) :=
        squeeze_zero (fun k ↦ by linarith [Real.neg_one_le_cos (4 * Real.pi * Real.sqrt 2 * k)])
          (fun k ↦ by
            have hev : Even (2 * k) := ⟨k, by ring⟩
            have hdiv : g (2 * k) / (1 / 4 : ℝ) ^ (2 * k) - 1 =
                (9 : ℝ) ^ k * (1 + Real.cos (4 * Real.pi * Real.sqrt 2 * (k : ℝ))) := by
              change (f (2 * k) + h (2 * k)) / (1 / 4 : ℝ) ^ (2 * k) - 1 = _
              dsimp [f, h]
              rw [geomMode_apply]
              simp only [hev, ↓reduceIte, PositiveSystem.irrationalCosineImpulse_apply]
              have hp1 : (1 / 4 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
              have hp9 : (3 / 4 : ℝ) ^ (2 * k) / (1 / 4 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k := by
                rw [← div_pow]; norm_num [pow_mul]
              have harg : 2 * Real.pi * Real.sqrt 2 * ((2 * k : ℕ) : ℝ) =
                  4 * Real.pi * Real.sqrt 2 * (k : ℝ) := by push_cast; ring
              rw [harg, add_div, div_self hp1, add_sub_cancel_left, mul_div_right_comm, hp9]
            rw [hdiv]
            exact le_mul_of_one_le_left
              (by linarith [Real.neg_one_le_cos (4 * Real.pi * Real.sqrt 2 * k)])
              (one_le_pow₀ (by norm_num))) hdiff_zero
      simpa using hcos_plus_zero.sub (tendsto_const_nhds (x := (1 : ℝ)))
    let θ : ℝ := 4 * Real.pi * Real.sqrt 2
    have hcos_id : ∀ k : ℕ, 1 ≤ k →
        Real.cos (θ * ((k + 1 : ℕ) : ℝ)) + Real.cos (θ * ((k - 1 : ℕ) : ℝ)) =
          2 * Real.cos θ * Real.cos (θ * (k : ℝ)) := fun k hk ↦ by
      have h1 : θ * ((k + 1 : ℕ) : ℝ) = θ * (k : ℝ) + θ := by push_cast; ring
      have h2 : θ * ((k - 1 : ℕ) : ℝ) = θ * (k : ℝ) - θ := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    have hlimL : Filter.Tendsto (fun k : ℕ ↦
        Real.cos (θ * ((k + 1 : ℕ) : ℝ)) + Real.cos (θ * ((k - 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (-2)) := by
      have h1 := hcos_lim.comp (Filter.tendsto_add_atTop_nat 1)
      have h2 := hcos_lim.comp (Filter.tendsto_sub_atTop_nat 1)
      have hadd := h1.add h2
      norm_num at hadd
      simpa [θ] using hadd
    have hlimR : Filter.Tendsto (fun k : ℕ ↦ 2 * Real.cos θ * Real.cos (θ * (k : ℝ)))
        Filter.atTop (nhds (2 * Real.cos θ * (-1))) := hcos_lim.const_mul (2 * Real.cos θ)
    have hlimL' : Filter.Tendsto (fun k : ℕ ↦ 2 * Real.cos θ * Real.cos (θ * (k : ℝ)))
        Filter.atTop (nhds (-2)) := hlimL.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact hcos_id k hk)
    have hcos1 : Real.cos θ = 1 := by
      linarith [tendsto_nhds_unique hlimL' hlimR]
    obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff θ).mp hcos1
    have hq' : θ = q * (2 * Real.pi) := hq.symm
    have hrat : Real.sqrt 2 = ((q : ℤ) : ℝ) / ((2 : ℤ) : ℝ) := by
      have h2 : 2 * Real.sqrt 2 = (q : ℝ) := by
        dsimp [θ] at hq'
        apply mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        linear_combination hq'
      rw [← h2]; push_cast; ring
    exact irrational_sqrt_two.ne_rational q 2 hrat
  have hg_not_int : g ∉ intPosSet := not_intPos_cyclic_counterexample_seq
  refine ⟨hg_verb, hg_not_simple, hg_not_int, ?_, ?_⟩
  · intro heq; exact hg_not_simple (heq ▸ hg_verb)
  · intro hsub; exact hg_not_int (hsub hg_verb)

end Papers.arxiv_2111_00407
