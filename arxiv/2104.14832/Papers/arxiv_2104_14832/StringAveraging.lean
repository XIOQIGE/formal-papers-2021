module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_14832.Preliminaries

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# String-Averaging Operators, Sequential Block Schemes, and Adaptive Step Sizes

Formalizes Section 3 (``) operator-composition, averaging, sequential block-iterative
(``), Algorithm 1 (``), and adaptive step-size $\sigma_{\max}$
(Remark 3.2 `` and Lemma 3.3 ``) theory from Touraj Nikazad and Mahdi
Mirzapour, *A string averaging method based on strictly quasi-nonexpansive operators with
generalized relaxation* (`arXiv:2104.14832v1`).
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Bornology Filter Topology
open MonotoneOperator
open scoped InnerProductSpace NNReal

/-- If $c > 0$, $c \|v_k\|^2 \le b_k$ for all $k$, and $b_k \to 0$, then $\|v_k\| \to 0$. -/
theorem tendsto_norm_zero_of_mul_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {v : ℕ → E} {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ k, c * ‖v k‖ ^ 2 ≤ b k) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
  have hcsq : Tendsto (fun k ↦ c * ‖v k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) hle hb
  have hsq : Tendsto (fun k ↦ ‖v k‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hcsq.const_mul c⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun k ↦ inv_mul_cancel_left₀ hc.ne' _
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-! ### String Composition and Weighted-Average Identities -/

/-- Applying `stringCompOp` along a singleton string `[i]` reduces to $T_i(x)$. -/
@[grind =]
theorem stringCompOp_singleton {H ι : Type*} (T : ι → H → H) (i : ι) (x : H) :
    stringCompOp T [i] x = T i x := rfl

/-- String composition along `s₁ ++ s₂` applies `s₁` followed by `s₂`. -/
theorem stringCompOp_append {H ι : Type*} (T : ι → H → H) (s₁ s₂ : List ι) (x : H) :
    stringCompOp T (s₁ ++ s₂) x = stringCompOp T s₂ (stringCompOp T s₁ x) := by
  rw [stringCompOp_def, List.foldl_append, ← stringCompOp_def, ← stringCompOp_def]

/-- String composition along `s ++ [i]` applies `s` followed by $T_i$. -/
theorem stringCompOp_concat {H ι : Type*} (T : ι → H → H) (s : List ι) (i : ι) (x : H) :
    stringCompOp T (s ++ [i]) x = T i (stringCompOp T s x) := by
  rw [stringCompOp_append, stringCompOp_cons, stringCompOp_nil]

/-- When $\sum_t \omega_t = 1$, $\sum_t \omega_t U_t(x) - z = \sum_t \omega_t (U_t(x) - z)$. -/
theorem weightedAvgOp_sub_eq_sum {H τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    {ω : τ → ℝ} (hω : ∑ t, ω t = 1) (U : τ → H → H) (x z : H) :
    weightedAvgOp ω U x - z = ∑ t, ω t • (U t x - z) := by
  simp only [weightedAvgOp_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hω, one_smul]

/-- When $\sum_t \omega_t = 1$, $\sum_t \omega_t U_t(x) - x = \sum_t \omega_t (U_t(x) - x)$. -/
theorem weightedAvgOp_sub_self {H τ : Type*} [Fintype τ] [AddCommGroup H] [Module ℝ H]
    {ω : τ → ℝ} (hω : ∑ t, ω t = 1) (U : τ → H → H) (x : H) :
    weightedAvgOp ω U x - x = ∑ t, ω t • (U t x - x) :=
  weightedAvgOp_sub_eq_sum hω U x x

/-! ### Closure of Strict Quasi-Nonexpansiveness, Nonexpansiveness, and Demiclosedness -/

section StringCompositionClosure

variable {H ι : Type*}

private lemma fixedPoints_and_isStrictlyQuasiNonexpansive_stringCompOp [NormedAddCommGroup H]
    {T : ι → H → H} :
    ∀ {s : List ι}, (∀ i ∈ s, IsStrictlyQuasiNonexpansive (T i)) →
      (⋂ i ∈ s, Function.fixedPoints (T i)).Nonempty →
      Function.fixedPoints (stringCompOp T s) = (⋂ i ∈ s, Function.fixedPoints (T i)) ∧
        IsStrictlyQuasiNonexpansive (stringCompOp T s)
  | [], _, _ =>
    ⟨Set.ext fun _ ↦ ⟨fun _ ↦ Set.mem_iInter₂.mpr (fun _ h ↦ nomatch h), fun _ ↦ rfl⟩,
      isStrictlyQuasiNonexpansive_id⟩
  | j :: s, hT, hfix => by
    have hTj := hT j List.mem_cons_self
    obtain ⟨z, hz⟩ := hfix
    rw [Set.mem_iInter₂] at hz
    have hzs : z ∈ ⋂ i ∈ s, Function.fixedPoints (T i) :=
      Set.mem_iInter₂.mpr fun i hi ↦ hz i (List.mem_cons_of_mem j hi)
    obtain ⟨ih_fix, ih_sqne⟩ := fixedPoints_and_isStrictlyQuasiNonexpansive_stringCompOp
      (fun i hi ↦ hT i (List.mem_cons_of_mem j hi)) ⟨z, hzs⟩
    have hcomp_eq : stringCompOp T (j :: s) = stringCompOp T s ∘ T j := rfl
    have hne_pair : (Function.fixedPoints (T j) ∩
        Function.fixedPoints (stringCompOp T s)).Nonempty :=
      ⟨z, hz j List.mem_cons_self, ih_fix.symm ▸ hzs⟩
    refine ⟨?_, hcomp_eq ▸ ih_sqne.comp hTj hne_pair⟩
    rw [hcomp_eq, fixedPoints_comp_of_isStrictlyQuasiNonexpansive
      ih_sqne.isQuasiNonexpansive hTj hne_pair, ih_fix]
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, List.mem_cons, forall_eq_or_imp]

/-- Fixed-point set of a string composition of strictly quasi-nonexpansive operators with a
common fixed point. -/
theorem fixedPoints_stringCompOp [NormedAddCommGroup H] {T : ι → H → H} {s : List ι}
    (hT : ∀ i ∈ s, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i ∈ s, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (stringCompOp T s) = ⋂ i ∈ s, Function.fixedPoints (T i) :=
  (fixedPoints_and_isStrictlyQuasiNonexpansive_stringCompOp hT hfix).1

/-- String composition of strictly quasi-nonexpansive operators with a common fixed point is
strictly quasi-nonexpansive. -/
theorem isStrictlyQuasiNonexpansive_stringCompOp [NormedAddCommGroup H] {T : ι → H → H}
    {s : List ι} (hT : ∀ i ∈ s, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i ∈ s, Function.fixedPoints (T i)).Nonempty) :
    IsStrictlyQuasiNonexpansive (stringCompOp T s) :=
  (fixedPoints_and_isStrictlyQuasiNonexpansive_stringCompOp hT hfix).2

/-- String composition of $1$-Lipschitz operators is $1$-Lipschitz. -/
theorem lipschitzWith_one_stringCompOp [PseudoMetricSpace H] {T : ι → H → H} {s : List ι}
    (hT : ∀ i ∈ s, LipschitzWith 1 (T i)) :
    LipschitzWith 1 (stringCompOp T s) := by
  induction s with
  | nil => exact LipschitzWith.id
  | cons i s ih =>
    have hcomp : stringCompOp T (i :: s) = stringCompOp T s ∘ T i := rfl
    rw [hcomp]
    simpa only [one_mul] using (ih fun j hj ↦ hT j (List.mem_cons_of_mem i hj)).comp
      (hT i List.mem_cons_self)

end StringCompositionClosure

section WeightedAverageClosure

variable {H τ : Type*} [Fintype τ]

private lemma norm_weightedAvgOp_sub_lt [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ω : τ → ℝ} {U : τ → H → H} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    {x z : H} (hx : x ∉ ⋂ t, Function.fixedPoints (U t))
    (hz : z ∈ ⋂ t, Function.fixedPoints (U t)) :
    ‖weightedAvgOp ω U x - z‖ < ‖x - z‖ := by
  classical
  have hnot_all : ¬ ∀ t, x ∈ Function.fixedPoints (U t) := fun hall ↦ hx (Set.mem_iInter.mpr hall)
  push Not at hnot_all
  obtain ⟨t₀, ht₀⟩ := hnot_all
  have hz_all : ∀ t, z ∈ Function.fixedPoints (U t) := Set.mem_iInter.mp hz
  have hle : ∀ t ∈ Finset.univ, ω t * ‖U t x - z‖ ≤ ω t * ‖x - z‖ := fun t _ ↦
    mul_le_mul_of_nonneg_left ((hU t).isQuasiNonexpansive x z (hz_all t)) (hω_pos t).le
  have hlt₀ : ω t₀ * ‖U t₀ x - z‖ < ω t₀ * ‖x - z‖ :=
    mul_lt_mul_of_pos_left (isStrictlyQuasiNonexpansive_iff.mp (hU t₀) x ht₀ z (hz_all t₀))
      (hω_pos t₀)
  calc ‖weightedAvgOp ω U x - z‖
      = ‖∑ t, ω t • (U t x - z)‖ := by rw [weightedAvgOp_sub_eq_sum hω_sum]
    _ ≤ ∑ t, ‖ω t • (U t x - z)‖ := norm_sum_le _ _
    _ = ∑ t, ω t * ‖U t x - z‖ :=
        Finset.sum_congr rfl fun t _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hω_pos t).le]
    _ < ∑ t, ω t * ‖x - z‖ := Finset.sum_lt_sum hle ⟨t₀, Finset.mem_univ t₀, hlt₀⟩
    _ = ‖x - z‖ := by rw [← Finset.sum_mul, hω_sum, one_mul]

/-- Fixed-point set of a strictly positive convex combination of strictly quasi-nonexpansive
operators with a common fixed point. -/
theorem fixedPoints_weightedAvgOp [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ω : τ → ℝ} {U : τ → H → H} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) :
    Function.fixedPoints (weightedAvgOp ω U) = ⋂ t, Function.fixedPoints (U t) := by
  ext x; constructor
  · intro hx; by_contra hnot
    obtain ⟨z, hz⟩ := hfix
    have hlt := norm_weightedAvgOp_sub_lt hω_pos hω_sum hU hnot hz
    rw [Function.mem_fixedPoints_iff.mp hx] at hlt; exact lt_irrefl _ hlt
  · intro hx
    have hall := Set.mem_iInter.mp hx
    rw [Function.mem_fixedPoints_iff, ← sub_eq_zero, weightedAvgOp_sub_self hω_sum]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [Function.mem_fixedPoints_iff.mp (hall t), sub_self, smul_zero]

/-- Strictly positive convex combinations of strictly quasi-nonexpansive operators with a common
fixed point are strictly quasi-nonexpansive. -/
theorem isStrictlyQuasiNonexpansive_weightedAvgOp [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ω : τ → ℝ} {U : τ → H → H} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) :
    IsStrictlyQuasiNonexpansive (weightedAvgOp ω U) := by
  rw [isStrictlyQuasiNonexpansive_iff]; intro x hx z hz
  rw [fixedPoints_weightedAvgOp hω_pos hω_sum hU hfix] at hx hz
  exact norm_weightedAvgOp_sub_lt hω_pos hω_sum hU hx hz

/-- Convex combinations of $1$-Lipschitz operators with nonnegative weights summing to $1$ are
$1$-Lipschitz. -/
theorem lipschitzWith_one_weightedAvgOp [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {ω : τ → ℝ} {U : τ → H → H} (hω_nonneg : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, LipschitzWith 1 (U t)) : LipschitzWith 1 (weightedAvgOp ω U) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : weightedAvgOp ω U x - weightedAvgOp ω U y = ∑ t, ω t • (U t x - U t y) := by
    simp only [weightedAvgOp_apply, smul_sub, Finset.sum_sub_distrib]
  have hle : ∀ t ∈ Finset.univ, ω t * ‖U t x - U t y‖ ≤ ω t * ‖x - y‖ := fun t _ ↦ by
    have ht := (hU t).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at ht
    exact mul_le_mul_of_nonneg_left ht (hω_nonneg t)
  calc ‖weightedAvgOp ω U x - weightedAvgOp ω U y‖
      = ‖∑ t, ω t • (U t x - U t y)‖ := by rw [hsub]
    _ ≤ ∑ t, ‖ω t • (U t x - U t y)‖ := norm_sum_le _ _
    _ = ∑ t, ω t * ‖U t x - U t y‖ :=
        Finset.sum_congr rfl fun t _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hω_nonneg t)]
    _ ≤ ∑ t, ω t * ‖x - y‖ := Finset.sum_le_sum hle
    _ = ‖x - y‖ := by rw [← Finset.sum_mul, hω_sum, one_mul]

/-- Demiclosedness at $0$ of $\sum_t \omega_t U_t - \mathrm{Id}$ when each $U_t$ is
$\rho_t$-strongly quasi-nonexpansive ($\rho_t > 0$) with $U_t - \mathrm{Id}$ demiclosed at $0$. -/
theorem isDemiclosedAtZero_weightedAvgOp_sub_id_of_isStronglyQuasiNonexpansive
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hsqne : ∀ t, ∃ ρ > 0, IsStronglyQuasiNonexpansive ρ (U t))
    (hdemi : ∀ t, IsDemiclosedAtZero (fun x ↦ U t x - x)) :
    IsDemiclosedAtZero (fun x ↦ weightedAvgOp ω U x - x) := by
  classical
  choose ρ hρ_pos hρ_sqne using hsqne
  obtain ⟨z, hz⟩ := hfix
  have hz_all : ∀ t, z ∈ Function.fixedPoints (U t) := Set.mem_iInter.mp hz
  have hinner_term : ∀ (x : H) (t : τ),
      ((1 + ρ t) / 2) * ‖U t x - x‖ ^ 2 ≤ ⟪z - x, U t x - x⟫_ℝ := fun x t ↦ by
    have h1 := isStronglyQuasiNonexpansive_iff.mp (hρ_sqne t) x z (hz_all t)
    have h2 := norm_sub_sq_sub_norm_apply_sub_sq (U t) x z
    have h3 := inner_sub_midpoint_eq (U t) x z
    rw [norm_sub_rev x (U t x)] at h1
    linarith
  have hsum_le : ∀ x : H,
      ∑ t, ω t * ((1 + ρ t) / 2) * ‖U t x - x‖ ^ 2 ≤
        ‖z - x‖ * ‖weightedAvgOp ω U x - x‖ := fun x ↦ by
    have hle : ∀ t ∈ Finset.univ,
        ω t * ((1 + ρ t) / 2) * ‖U t x - x‖ ^ 2 ≤ ω t * ⟪z - x, U t x - x⟫_ℝ := fun t _ ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hinner_term x t) (hω_pos t).le
    calc ∑ t, ω t * ((1 + ρ t) / 2) * ‖U t x - x‖ ^ 2
        ≤ ∑ t, ω t * ⟪z - x, U t x - x⟫_ℝ := Finset.sum_le_sum hle
      _ = ⟪z - x, ∑ t, ω t • (U t x - x)⟫_ℝ := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_smul_right]
      _ = ⟪z - x, weightedAvgOp ω U x - x⟫_ℝ := by rw [← weightedAvgOp_sub_self hω_sum]
      _ ≤ ‖z - x‖ * ‖weightedAvgOp ω U x - x‖ := real_inner_le_norm _ _
  rw [isDemiclosedAtZero_iff]
  intro x y hx_weak hres_zero
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
  set M : ℝ := ‖z‖ + |C|
  have hzx_le : ∀ k, ‖z - x k‖ ≤ M := fun k ↦ by
    have hxk : ‖x k‖ ≤ C := hC (x k) (Set.mem_range_self k)
    linarith [norm_sub_le z (x k), le_abs_self C]
  have hnorm_res := tendsto_zero_iff_norm_tendsto_zero.mp hres_zero
  have hrhs_zero : Tendsto (fun k ↦ ‖z - x k‖ * ‖weightedAvgOp ω U (x k) - x k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right (hzx_le k) (norm_nonneg _))
      (by simpa only [mul_zero] using hnorm_res.const_mul M)
  have hy_all : ∀ t, U t y - y = 0 := fun t ↦ by
    have hc_pos : 0 < ω t * ((1 + ρ t) / 2) := by
      have := hω_pos t; have := hρ_pos t; positivity
    have hnorm_t := tendsto_norm_zero_of_mul_sq_le (v := fun k ↦ U t (x k) - x k) hc_pos
      (fun k ↦ (Finset.single_le_sum
        (f := fun s ↦ ω s * ((1 + ρ s) / 2) * ‖U s (x k) - x k‖ ^ 2)
        (fun s _ ↦ by have := hω_pos s; have := hρ_pos s; positivity)
        (Finset.mem_univ t)).trans (hsum_le (x k))) hrhs_zero
    exact isDemiclosedAtZero_iff.mp (hdemi t) x y hx_weak
      (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_t)
  rw [weightedAvgOp_sub_self hω_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [hy_all t, smul_zero]

end WeightedAverageClosure

section StringAveragingClosure

variable {H ι τ : Type*} [NormedAddCommGroup H]

/-- Each string composition `stringCompOp T (strings t)` is strictly quasi-nonexpansive when
every $T_i$ is strictly quasi-nonexpansive and $\bigcap_i \mathrm{Fix}(T_i)$ is nonempty. -/
theorem isStrictlyQuasiNonexpansive_stringCompOp_of_common {T : ι → H → H} (strings : τ → List ι)
    (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    ∀ t, IsStrictlyQuasiNonexpansive (stringCompOp T (strings t)) := by
  obtain ⟨z, hz⟩ := hfix
  have hz_all : ∀ i, z ∈ Function.fixedPoints (T i) := Set.mem_iInter.mp hz
  exact fun _ ↦ isStrictlyQuasiNonexpansive_stringCompOp (fun i _ ↦ hT i)
    ⟨z, Set.mem_iInter₂.mpr fun i _ ↦ hz_all i⟩

/-- Under a string cover of $\iota$, $\bigcap_t \mathrm{Fix}(U_t) = \bigcap_i \mathrm{Fix}(T_i)$.
-/
theorem biInter_fixedPoints_stringCompOp_eq {T : ι → H → H} {strings : τ → List ι}
    (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    (⋂ t, Function.fixedPoints (stringCompOp T (strings t))) = ⋂ i, Function.fixedPoints (T i) := by
  obtain ⟨z, hz⟩ := hfix
  have hz_all : ∀ i, z ∈ Function.fixedPoints (T i) := Set.mem_iInter.mp hz
  ext x; simp only [Set.mem_iInter]; constructor
  · intro hx i
    obtain ⟨t, hit⟩ := hcover i
    have hxt := hx t
    rw [fixedPoints_stringCompOp (fun j _ ↦ hT j)
      ⟨z, Set.mem_iInter₂.mpr fun j _ ↦ hz_all j⟩] at hxt
    exact Set.mem_iInter₂.mp hxt i hit
  · intro hx t
    rw [fixedPoints_stringCompOp (fun j _ ↦ hT j)
      ⟨z, Set.mem_iInter₂.mpr fun j _ ↦ hz_all j⟩]
    exact Set.mem_iInter₂.mpr fun j _ ↦ hx j

/-- Fixed-point set of `stringAvgOp` under a covering string family and positive weights summing
to $1$. -/
theorem fixedPoints_stringAvgOp [Fintype τ] [NormedSpace ℝ H]
    {T : ι → H → H} {strings : τ → List ι} {ω : τ → ℝ}
    (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t) (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (stringAvgOp T strings ω) = ⋂ i, Function.fixedPoints (T i) := by
  have hcommon := biInter_fixedPoints_stringCompOp_eq hcover hT hfix
  rw [stringAvgOp_def, fixedPoints_weightedAvgOp hω_pos hω_sum
    (isStrictlyQuasiNonexpansive_stringCompOp_of_common strings hT hfix)
    (hcommon.symm ▸ hfix), hcommon]

/-- `stringAvgOp T strings ω` is strictly quasi-nonexpansive whenever $\omega_t > 0$,
$\sum_t \omega_t = 1$, every $T_i$ is strictly quasi-nonexpansive, and
$\bigcap_i \mathrm{Fix}(T_i)$ is nonempty. -/
theorem isStrictlyQuasiNonexpansive_stringAvgOp [Fintype τ] [NormedSpace ℝ H]
    {T : ι → H → H} (strings : τ → List ι) {ω : τ → ℝ}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hT : ∀ i, IsStrictlyQuasiNonexpansive (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    IsStrictlyQuasiNonexpansive (stringAvgOp T strings ω) := by
  let ⟨z, hz⟩ := hfix
  have hz_all : ∀ i, z ∈ Function.fixedPoints (T i) := Set.mem_iInter.mp hz
  have hne_strings : (⋂ t, Function.fixedPoints (stringCompOp T (strings t))).Nonempty := by
    refine ⟨z, Set.mem_iInter.mpr fun t ↦ ?_⟩
    rw [fixedPoints_stringCompOp (fun j _ ↦ hT j) ⟨z, Set.mem_iInter₂.mpr fun j _ ↦ hz_all j⟩]
    exact Set.mem_iInter₂.mpr fun j _ ↦ hz_all j
  rw [stringAvgOp_def]
  exact isStrictlyQuasiNonexpansive_weightedAvgOp hω_pos hω_sum
    (isStrictlyQuasiNonexpansive_stringCompOp_of_common strings hT ⟨z, hz⟩) hne_strings

end StringAveragingClosure

/-! ### Sequential Block-Iterative Special Case and Algorithm 1 -/

section SequentialBlock

variable {H J : Type*}

/-- Identification of `seqBlockOp` as a Krasnoselskii average of the block sum. -/
theorem seqBlockOp_eq_krasnoselskiiAvg [AddCommGroup H] [Module ℝ H]
    (B : Finset J) (lam : ℝ) (ω : J → ℝ) (L : J → H → H) :
    seqBlockOp B lam ω L = krasnoselskiiAvg lam (fun x ↦ ∑ i ∈ B, ω i • L i x) := rfl

private lemma blockSum_eq_weightedAvgOp [AddCommGroup H] [Module ℝ H]
    (B : Finset J) (ω : J → ℝ) (L : J → H → H) :
    (fun x ↦ ∑ i ∈ B, ω i • L i x) = weightedAvgOp (fun i : B ↦ ω i.1) (fun i : B ↦ L i.1) := by
  ext x; rw [weightedAvgOp_apply, ← Finset.sum_attach B]; rfl

/-- Fixed-point set of `seqBlockOp B lam ω L` when $\lambda \ne 0$ and block weights are positive
and sum to $1$. -/
theorem fixedPoints_seqBlockOp [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : Finset J} {lam : ℝ} {ω : J → ℝ} {L : J → H → H}
    (hlam : lam ≠ 0) (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hL : ∀ i ∈ B, IsStrictlyQuasiNonexpansive (L i))
    (hfix : (⋂ i ∈ B, Function.fixedPoints (L i)).Nonempty) :
    Function.fixedPoints (seqBlockOp B lam ω L) = ⋂ i ∈ B, Function.fixedPoints (L i) := by
  have hsum_sub : ∑ i : B, ω i.1 = 1 := by rw [← hω_sum, ← Finset.sum_attach B]; rfl
  obtain ⟨z, hz⟩ := hfix
  have hfix_sub : (⋂ i : B, Function.fixedPoints (L i.1)).Nonempty :=
    ⟨z, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hz i.1 i.2⟩
  rw [seqBlockOp_eq_krasnoselskiiAvg, fixedPoints_krasnoselskiiAvg hlam, blockSum_eq_weightedAvgOp,
    fixedPoints_weightedAvgOp (fun i : B ↦ hω_pos i.1 i.2) hsum_sub
      (fun i : B ↦ hL i.1 i.2) hfix_sub]
  ext x; simp only [Set.mem_iInter, Subtype.forall]

/-- `seqBlockOp B lam ω L` is strictly quasi-nonexpansive for $\lambda \in (0, 1]$ and positive
block weights summing to $1$. -/
theorem isStrictlyQuasiNonexpansive_seqBlockOp [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : Finset J} {lam : ℝ} {ω : J → ℝ} {L : J → H → H}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hL : ∀ i ∈ B, IsStrictlyQuasiNonexpansive (L i))
    (hfix : (⋂ i ∈ B, Function.fixedPoints (L i)).Nonempty) :
    IsStrictlyQuasiNonexpansive (seqBlockOp B lam ω L) := by
  have hsum_sub : ∑ i : B, ω i.1 = 1 := by rw [← hω_sum, ← Finset.sum_attach B]; rfl
  obtain ⟨z, hz⟩ := hfix
  have hfix_sub : (⋂ i : B, Function.fixedPoints (L i.1)).Nonempty :=
    ⟨z, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hz i.1 i.2⟩
  rw [seqBlockOp_eq_krasnoselskiiAvg, blockSum_eq_weightedAvgOp]
  exact (isStrictlyQuasiNonexpansive_weightedAvgOp (fun i : B ↦ hω_pos i.1 i.2) hsum_sub
    (fun i : B ↦ hL i.1 i.2) hfix_sub).krasnoselskiiAvg hlam0 hlam1

/-- Sequential composition of relaxed block operators along a list $s$ of blocks is strictly
quasi-nonexpansive whenever $\lambda_t \in (0, 1]$ and block weights are positive and sum to $1$. -/
theorem isStrictlyQuasiNonexpansive_stringCompOp_seqBlockOp [NormedAddCommGroup H]
    [NormedSpace ℝ H] {τ : Type*}
    {B : τ → Finset J} {lam : τ → ℝ} {ω : τ → J → ℝ} {L : J → H → H} {s : List τ}
    (hlam0 : ∀ t ∈ s, 0 < lam t) (hlam1 : ∀ t ∈ s, lam t ≤ 1)
    (hω_pos : ∀ t ∈ s, ∀ i ∈ B t, 0 < ω t i) (hω_sum : ∀ t ∈ s, ∑ i ∈ B t, ω t i = 1)
    (hL : ∀ i, IsStrictlyQuasiNonexpansive (L i))
    (hfix : (⋂ i, Function.fixedPoints (L i)).Nonempty) :
    IsStrictlyQuasiNonexpansive (stringCompOp (fun t ↦ seqBlockOp (B t) (lam t) (ω t) L) s) := by
  obtain ⟨z, hz⟩ := hfix
  have hz_all : ∀ i, z ∈ Function.fixedPoints (L i) := Set.mem_iInter.mp hz
  have hne_B : ∀ t, (⋂ i ∈ B t, Function.fixedPoints (L i)).Nonempty :=
    fun _ ↦ ⟨z, Set.mem_iInter₂.mpr fun i _ ↦ hz_all i⟩
  refine isStrictlyQuasiNonexpansive_stringCompOp
    (fun t ht ↦ isStrictlyQuasiNonexpansive_seqBlockOp (hlam0 t ht) (hlam1 t ht)
      (hω_pos t ht) (hω_sum t ht) (fun i _ ↦ hL i) (hne_B t))
    ⟨z, Set.mem_iInter₂.mpr fun t ht ↦ ?_⟩
  rw [fixedPoints_seqBlockOp (hlam0 t ht).ne' (hω_pos t ht) (hω_sum t ht)
    (fun i _ ↦ hL i) (hne_B t)]
  exact Set.mem_iInter₂.mpr fun i _ ↦ hz_all i

/-- Fixed-point set of a sequential composition of relaxed block operators along a covering list
$s$ of blocks ($\bigcup_{t \in s} B_t = J$). -/
theorem fixedPoints_stringCompOp_seqBlockOp [NormedAddCommGroup H] [NormedSpace ℝ H] {τ : Type*}
    {B : τ → Finset J} {lam : τ → ℝ} {ω : τ → J → ℝ} {L : J → H → H} {s : List τ}
    (hcover : ∀ i : J, ∃ t ∈ s, i ∈ B t)
    (hlam0 : ∀ t ∈ s, 0 < lam t) (hlam1 : ∀ t ∈ s, lam t ≤ 1)
    (hω_pos : ∀ t ∈ s, ∀ i ∈ B t, 0 < ω t i) (hω_sum : ∀ t ∈ s, ∑ i ∈ B t, ω t i = 1)
    (hL : ∀ i, IsStrictlyQuasiNonexpansive (L i))
    (hfix : (⋂ i, Function.fixedPoints (L i)).Nonempty) :
    Function.fixedPoints (stringCompOp (fun t ↦ seqBlockOp (B t) (lam t) (ω t) L) s) =
      ⋂ i, Function.fixedPoints (L i) := by
  obtain ⟨z, hz⟩ := hfix
  have hz_all : ∀ i, z ∈ Function.fixedPoints (L i) := Set.mem_iInter.mp hz
  have hne_B : ∀ t, (⋂ i ∈ B t, Function.fixedPoints (L i)).Nonempty :=
    fun _ ↦ ⟨z, Set.mem_iInter₂.mpr fun i _ ↦ hz_all i⟩
  have hne_s : (⋂ t ∈ s, Function.fixedPoints (seqBlockOp (B t) (lam t) (ω t) L)).Nonempty := by
    refine ⟨z, Set.mem_iInter₂.mpr fun t ht ↦ ?_⟩
    rw [fixedPoints_seqBlockOp (hlam0 t ht).ne' (hω_pos t ht) (hω_sum t ht)
      (fun i _ ↦ hL i) (hne_B t)]
    exact Set.mem_iInter₂.mpr fun i _ ↦ hz_all i
  rw [fixedPoints_stringCompOp (fun t ht ↦ isStrictlyQuasiNonexpansive_seqBlockOp
    (hlam0 t ht) (hlam1 t ht) (hω_pos t ht) (hω_sum t ht) (fun i _ ↦ hL i) (hne_B t)) hne_s]
  ext x; simp only [Set.mem_iInter]; constructor
  · intro hx i
    obtain ⟨t, hts, hiB⟩ := hcover i
    have hxt := hx t hts
    rw [fixedPoints_seqBlockOp (hlam0 t hts).ne' (hω_pos t hts) (hω_sum t hts)
      (fun j _ ↦ hL j) (hne_B t)] at hxt
    exact Set.mem_iInter₂.mp hxt i hiB
  · intro hx t hts
    rw [fixedPoints_seqBlockOp (hlam0 t hts).ne' (hω_pos t hts) (hω_sum t hts)
      (fun j _ ↦ hL j) (hne_B t)]
    exact Set.mem_iInter₂.mpr fun j _ ↦ hx j

end SequentialBlock

/-- With unit step-size $\sigma \equiv 1$, `genRelaxIter` reduces to `krasnoselskiiMann`. -/
theorem genRelaxIter_const_one_eq_krasnoselskiiMann {H : Type*} [AddCommGroup H] [Module ℝ H]
    (lam : ℕ → ℝ) (T : H → H) (x₀ : H) :
    genRelaxIter (fun _ ↦ 1) lam T x₀ = krasnoselskiiMann T lam x₀ := by
  ext k; induction k with
  | zero => rfl
  | succ m ih =>
    rw [genRelaxIter_succ, ih, genRelax_const_one_eq_krasnoselskiiAvg, krasnoselskiiAvg_apply,
      krasnoselskiiMann_succ]

/-! ### Adaptive Step-Size Function $\sigma_{\max}$ and Strict Quasi-Nonexpansiveness -/

/-- On $\mathrm{Fix}(\sum_t \omega_t U_t)$, `maxStepSize ω U x = 1`. -/
theorem maxStepSize_of_mem_fixedPoints {H τ : Type*} [Fintype τ] [NormedAddCommGroup H]
    [Module ℝ H] {ω : τ → ℝ} {U : τ → H → H} {x : H}
    (hx : x ∈ Function.fixedPoints (weightedAvgOp ω U)) : maxStepSize ω U x = 1 := by
  rw [maxStepSize_def]; split_ifs; rfl

/-- Outside $\mathrm{Fix}(\sum_t \omega_t U_t)$, `maxStepSize ω U x` equals
$\frac{\sum_t \omega_t \|U_t(x) - x\|^2}{\|\sum_t \omega_t U_t(x) - x\|^2}$. -/
theorem maxStepSize_of_notMem_fixedPoints {H τ : Type*} [Fintype τ] [NormedAddCommGroup H]
    [Module ℝ H] {ω : τ → ℝ} {U : τ → H → H} {x : H}
    (hx : x ∉ Function.fixedPoints (weightedAvgOp ω U)) :
    maxStepSize ω U x = (∑ t, ω t * ‖U t x - x‖ ^ 2) / ‖weightedAvgOp ω U x - x‖ ^ 2 := by
  rw [maxStepSize_def]; split_ifs; rfl

/-- Midpoint inner-product expansion for $T_\sigma = T_{\sigma, 1}$. -/
theorem inner_genRelax_one_sub_midpoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (σ : H → ℝ) (T : H → H) (x z : H) :
    ⟪z - (1 / 2 : ℝ) • (genRelax σ 1 T x + x), genRelax σ 1 T x - x⟫_ℝ =
      σ x * ⟪z - x, T x - x⟫_ℝ - (1 / 2 : ℝ) * (σ x) ^ 2 * ‖T x - x‖ ^ 2 := by
  rw [inner_sub_midpoint_eq (genRelax σ 1 T) x z, genRelax_sub_self, one_mul,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Exact squared-norm expansion for $T_{\sigma, \lambda}(x)$ with respect to an anchor $z \in H$.
-/
theorem norm_genRelax_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : H → ℝ) (lam : ℝ) (T : H → H) (x z : H) :
    ‖genRelax σ lam T x - z‖ ^ 2 =
      ‖x - z‖ ^ 2 + 2 * lam * ⟪x - z, genRelax σ 1 T x - x⟫_ℝ +
        lam ^ 2 * ‖genRelax σ 1 T x - x‖ ^ 2 := by
  have hsub : genRelax σ lam T x - z = (x - z) + lam • (genRelax σ 1 T x - x) := by
    rw [genRelax_eq_add_smul_genRelax_one]; abel
  rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

section MaxStepSizeTheory

variable {H τ : Type*} [Fintype τ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convexity inequality $\|\sum_t \omega_t U_t(x) - x\|^2 \le \sum_t \omega_t \|U_t(x) - x\|^2$
when $\omega_t \ge 0$ and $\sum_t \omega_t = 1$. -/
theorem norm_weightedAvgOp_sub_sq_le_sum {ω : τ → ℝ}
    (hω_nonneg : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1) (U : τ → H → H) (x : H) :
    ‖weightedAvgOp ω U x - x‖ ^ 2 ≤ ∑ t, ω t * ‖U t x - x‖ ^ 2 := by
  set s : H := weightedAvgOp ω U x - x
  have hs_eq : ∑ t, ω t • (U t x - x) = s := (weightedAvgOp_sub_self hω_sum U x).symm
  have hvar_nonneg : 0 ≤ ∑ t, ω t * ‖(U t x - x) - s‖ ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hω_nonneg t) (sq_nonneg _)
  have hvar_eq : ∑ t, ω t * ‖(U t x - x) - s‖ ^ 2 =
      (∑ t, ω t * ‖U t x - x‖ ^ 2) - ‖s‖ ^ 2 := by
    have hterm : ∀ t ∈ Finset.univ, ω t * ‖(U t x - x) - s‖ ^ 2 =
        ω t * ‖U t x - x‖ ^ 2 - 2 * ⟪ω t • (U t x - x), s⟫_ℝ + ω t * ‖s‖ ^ 2 := fun t _ ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, hs_eq, real_inner_self_eq_norm_sq, ← Finset.sum_mul, hω_sum,
      one_mul]
    ring
  linarith

/-- For nonnegative weights $\omega_t \ge 0$ summing to $1$, $1 \le \sigma_{\max}(x)$ everywhere. -/
theorem one_le_maxStepSize {ω : τ → ℝ}
    (hω_nonneg : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1) (U : τ → H → H) (x : H) :
    1 ≤ maxStepSize ω U x := by
  classical
  by_cases hx : x ∈ Function.fixedPoints (weightedAvgOp ω U)
  · rw [maxStepSize_of_mem_fixedPoints hx]
  · rw [maxStepSize_of_notMem_fixedPoints hx]
    have hne : weightedAvgOp ω U x - x ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hx (Function.mem_fixedPoints_iff.mpr heq)
    exact (one_le_div (sq_pos_of_pos (norm_pos_iff.mpr hne))).mpr
      (norm_weightedAvgOp_sub_sq_le_sum hω_nonneg hω_sum U x)

/-- For nonnegative weights $\omega_t \ge 0$ summing to $1$, $0 < \sigma_{\max}(x)$ for all $x$. -/
theorem maxStepSize_pos {ω : τ → ℝ}
    (hω_nonneg : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1) (U : τ → H → H) (x : H) :
    0 < maxStepSize ω U x :=
  zero_lt_one.trans_le (one_le_maxStepSize hω_nonneg hω_sum U x)

/-- At unit relaxation parameter $\lambda = 1$, `maxStepSize ω U` defines an extrapolation. -/
theorem isExtrapolation_maxStepSize_one {ω : τ → ℝ}
    (hω_nonneg : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1) (U : τ → H → H) :
    IsExtrapolation (maxStepSize ω U) 1 :=
  isExtrapolation_iff.mpr fun x ↦ by
    simpa only [one_mul] using one_le_maxStepSize hω_nonneg hω_sum U x

/-- Strict inner-product lower bound $\frac{1}{2} \sum_t \omega_t \|U_t(x) - x\|^2 <
\langle z - x, \sum_t \omega_t U_t(x) - x \rangle$ for $z \in \bigcap_t \mathrm{Fix}(U_t)$ and
$x \notin \mathrm{Fix}(\sum_t \omega_t U_t)$. -/
theorem half_sum_norm_sub_sq_lt_inner_weightedAvgOp {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    {x z : H} (hz : z ∈ ⋂ t, Function.fixedPoints (U t))
    (hx : x ∉ Function.fixedPoints (weightedAvgOp ω U)) :
    (1 / 2 : ℝ) * ∑ t, ω t * ‖U t x - x‖ ^ 2 < ⟪z - x, weightedAvgOp ω U x - x⟫_ℝ := by
  classical
  have hx_not_inter : x ∉ ⋂ t, Function.fixedPoints (U t) := by
    rwa [← fixedPoints_weightedAvgOp hω_pos hω_sum hU ⟨z, hz⟩]
  have hnot_all : ¬ ∀ t, x ∈ Function.fixedPoints (U t) :=
    fun hall ↦ hx_not_inter (Set.mem_iInter.mpr hall)
  push Not at hnot_all
  obtain ⟨t₀, ht₀⟩ := hnot_all
  have hz_all : ∀ t, z ∈ Function.fixedPoints (U t) := Set.mem_iInter.mp hz
  have hle : ∀ t ∈ Finset.univ,
      ω t * ((1 / 2 : ℝ) * ‖U t x - x‖ ^ 2) ≤ ω t * ⟪z - x, U t x - x⟫_ℝ := fun t _ ↦ by
    have hqne := isQuasiNonexpansive_iff_inner_nonneg.mp (hU t).isQuasiNonexpansive x z (hz_all t)
    rw [inner_sub_midpoint_eq] at hqne
    exact mul_le_mul_of_nonneg_left (by linarith) (hω_pos t).le
  have hlt₀ : ω t₀ * ((1 / 2 : ℝ) * ‖U t₀ x - x‖ ^ 2) < ω t₀ * ⟪z - x, U t₀ x - x⟫_ℝ := by
    have hsqne := isStrictlyQuasiNonexpansive_iff_inner_pos.mp (hU t₀) x ht₀ z (hz_all t₀)
    rw [inner_sub_midpoint_eq] at hsqne
    exact mul_lt_mul_of_pos_left (by linarith) (hω_pos t₀)
  calc (1 / 2 : ℝ) * ∑ t, ω t * ‖U t x - x‖ ^ 2
      = ∑ t, ω t * ((1 / 2 : ℝ) * ‖U t x - x‖ ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ < ∑ t, ω t * ⟪z - x, U t x - x⟫_ℝ := Finset.sum_lt_sum hle ⟨t₀, Finset.mem_univ t₀, hlt₀⟩
    _ = ⟪z - x, ∑ t, ω t • (U t x - x)⟫_ℝ := by
          rw [inner_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_smul_right]
    _ = ⟪z - x, weightedAvgOp ω U x - x⟫_ℝ := by rw [← weightedAvgOp_sub_self hω_sum]

private lemma fixedPoints_genRelax_one_eq_of_pos_outside {σ : H → ℝ} {T : H → H}
    (hσ_pos : ∀ x ∉ Function.fixedPoints T, 0 < σ x) :
    Function.fixedPoints (genRelax σ 1 T) = Function.fixedPoints T := by
  classical
  ext x; rw [Function.mem_fixedPoints_iff, Function.mem_fixedPoints_iff]
  by_cases hx : T x = x
  · simp [genRelax_apply, hx]
  · rw [← sub_eq_zero, genRelax_sub_self, one_mul, smul_eq_zero]
    simp [(hσ_pos x hx).ne', sub_eq_zero, hx]

/-- Sharp generalized-relaxation strict quasi-nonexpansiveness for
$0 < \sigma(x) \le \sigma_{\max}(x)$ outside $\mathrm{Fix}(\sum_t \omega_t U_t)$. -/
theorem isStrictlyQuasiNonexpansive_genRelax_of_le_maxStepSize {ω : τ → ℝ} {U : τ → H → H}
    {σ : H → ℝ} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hσ_pos : ∀ x ∉ Function.fixedPoints (weightedAvgOp ω U), 0 < σ x)
    (hσ_le : ∀ x ∉ Function.fixedPoints (weightedAvgOp ω U), σ x ≤ maxStepSize ω U x) :
    IsStrictlyQuasiNonexpansive (genRelax σ 1 (weightedAvgOp ω U)) := by
  rw [isStrictlyQuasiNonexpansive_iff_inner_pos]
  intro x hx z hz
  rw [fixedPoints_genRelax_one_eq_of_pos_outside hσ_pos] at hx hz
  have hz_inter : z ∈ ⋂ t, Function.fixedPoints (U t) := by
    rwa [← fixedPoints_weightedAvgOp hω_pos hω_sum hU hfix]
  have hσx_pos : 0 < σ x := hσ_pos x hx
  have hne : weightedAvgOp ω U x - x ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hx (Function.mem_fixedPoints_iff.mpr heq)
  have hden_pos : 0 < ‖weightedAvgOp ω U x - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hmax_mul : maxStepSize ω U x * ‖weightedAvgOp ω U x - x‖ ^ 2 =
      ∑ t, ω t * ‖U t x - x‖ ^ 2 := by
    rw [maxStepSize_of_notMem_fixedPoints hx, div_mul_cancel₀ _ hden_pos.ne']
  have hlt_inner := half_sum_norm_sub_sq_lt_inner_weightedAvgOp hω_pos hω_sum hU hz_inter hx
  have hmul_lt : σ x * ((1 / 2 : ℝ) * (maxStepSize ω U x * ‖weightedAvgOp ω U x - x‖ ^ 2)) <
      σ x * ⟪z - x, weightedAvgOp ω U x - x⟫_ℝ := by
    rw [hmax_mul]; exact mul_lt_mul_of_pos_left hlt_inner hσx_pos
  have hsq_le : (σ x) ^ 2 * ‖weightedAvgOp ω U x - x‖ ^ 2 ≤
      σ x * (maxStepSize ω U x * ‖weightedAvgOp ω U x - x‖ ^ 2) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hσ_le x hx) hden_pos.le) hσx_pos.le
  rw [inner_genRelax_one_sub_midpoint_eq]
  linarith

/-- Generalized-relaxation strict quasi-nonexpansiveness for
$0 < \sigma(x) < \sigma_{\max}(x)$ outside $\mathrm{Fix}(\sum_t \omega_t U_t)$. -/
theorem isStrictlyQuasiNonexpansive_genRelax_of_lt_maxStepSize {ω : τ → ℝ} {U : τ → H → H}
    {σ : H → ℝ} (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty)
    (hσ_pos : ∀ x ∉ Function.fixedPoints (weightedAvgOp ω U), 0 < σ x)
    (hσ_lt : ∀ x ∉ Function.fixedPoints (weightedAvgOp ω U), σ x < maxStepSize ω U x) :
    IsStrictlyQuasiNonexpansive (genRelax σ 1 (weightedAvgOp ω U)) :=
  isStrictlyQuasiNonexpansive_genRelax_of_le_maxStepSize hω_pos hω_sum hU hfix hσ_pos
    fun x hx ↦ (hσ_lt x hx).le

/-- At $\sigma = \sigma_{\max}$ itself, `genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U)` is
strictly quasi-nonexpansive. -/
theorem isStrictlyQuasiNonexpansive_genRelax_maxStepSize {ω : τ → ℝ} {U : τ → H → H}
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hU : ∀ t, IsStrictlyQuasiNonexpansive (U t))
    (hfix : (⋂ t, Function.fixedPoints (U t)).Nonempty) :
    IsStrictlyQuasiNonexpansive (genRelax (maxStepSize ω U) 1 (weightedAvgOp ω U)) :=
  isStrictlyQuasiNonexpansive_genRelax_of_le_maxStepSize hω_pos hω_sum hU hfix
    (fun x _ ↦ maxStepSize_pos (fun t ↦ (hω_pos t).le) hω_sum U x) fun _ _ ↦ le_rfl

end MaxStepSizeTheory

end Papers.arxiv_2104_14832
