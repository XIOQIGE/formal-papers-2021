module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.FormalDulac
public import Papers.arxiv_2109_00284.StandardQuadraticDomains

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential Asymptotics and Finite `z`-Support Algebra on `LogTransseries`

Asymptotic estimates on standard quadratic domains $\mathcal{R}_C$, the subalgebra of
exponential-logarithmic transseries in $\mathcal{L}_1(\mathbb{C})$ with finitely many active
$z$-blocks, its evaluation algebra homomorphism at $\zeta \in \mathbb{C}$, and $z$-support tracking
lemmas used for logarithmic $z$-chart Dulac expansions and Lemma 4.3 (`arXiv:2109.00284`).
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset HahnSeries PowerSeries Real
open scoped Pointwise Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Exponential Asymptotic Helpers on `stdQuadDomain C` -/

private lemma neg_ofReal_mul_re (r : ℝ) (ζ : ℂ) : (-(r : ℂ) * ζ).re = -r * ζ.re := by
  simp [Complex.mul_re]

private lemma norm_exp_neg_ofReal_mul (r : ℝ) (ζ : ℂ) :
    ‖Complex.exp (-(r : ℂ) * ζ)‖ = Real.exp (-r * ζ.re) := by
  rw [Complex.norm_exp, neg_ofReal_mul_re]

/-- Polynomial norm bound `‖ζ‖ ≤ K * (Re ζ)^2` on `stdQuadDomain C` for `1 ≤ Re ζ`. -/
theorem stdQuadDomain_norm_le {C : ℝ} (hC : 0 < C) :
    ∃ K ≥ (2 : ℝ), ∀ ζ ∈ stdQuadDomain C, 1 ≤ ζ.re → ‖ζ‖ ≤ K * ζ.re ^ 2 := by
  refine ⟨2 / C ^ 2 + 2, by linarith only [show (0 : ℝ) ≤ 2 / C ^ 2 by positivity],
    fun ζ hζ hre1 ↦ ?_⟩
  have hre_pos : 0 < ζ.re := by linarith only [hre1]
  have him_bd : |ζ.im| ≤ (2 / C ^ 2 + 1) * ζ.re ^ 2 := by
    have h1 := ((mem_stdQuadDomain_iff hC).mp hζ).2
    rw [stdQuadHalfWidth_def] at h1
    have hsq : Real.sqrt (ζ.re ^ 2 - C ^ 2) ≤ Real.sqrt (ζ.re ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [sq_nonneg C])
    rw [Real.sqrt_sq hre_pos.le] at hsq
    have hcoeff : 2 * ζ.re / C ^ 2 + 1 ≤ (2 / C ^ 2 + 1) * ζ.re := by
      have hnn : 0 ≤ 2 / C ^ 2 := by positivity
      linarith only [show 2 * ζ.re / C ^ 2 = (2 / C ^ 2) * ζ.re by ring,
        show (2 / C ^ 2 + 1) * ζ.re = (2 / C ^ 2) * ζ.re + ζ.re by ring, hre1]
    exact h1.le.trans ((mul_le_mul hcoeff hsq (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  exact (Complex.norm_le_abs_re_add_abs_im ζ).trans (by
    rw [abs_of_pos hre_pos]
    nlinarith only [show ζ.re ≤ ζ.re ^ 2 by nlinarith only [hre1], him_bd])

/-- Any monomial `P(ζ) * exp(-α * ζ)` with `ν < α` is `o(exp(-ν * ζ))` on `stdQuadDomain C`. -/
theorem stdQuad_poly_mul_exp_isLittleO_exp {C ν α : ℝ} (hC : 0 < C) (hνα : ν < α)
    (P : Polynomial ℂ) :
    (fun ζ ↦ P.eval ζ * Complex.exp (-(α : ℂ) * ζ)) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
  rcases stdQuadDomain_norm_le hC with ⟨K, hK2, hK⟩
  let M : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  have htend :
      Tendsto (fun x : ℝ ↦ M * (K * x ^ 2) ^ P.natDegree * Real.exp (-(α - ν) * x))
        atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * P.natDegree : ℝ)
      (α - ν) (sub_pos.mpr hνα)).const_mul (M * K ^ P.natDegree)
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only
    rw [show (2 : ℝ) * (P.natDegree : ℝ) = ((2 * P.natDegree : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, mul_pow]
    ring
  rw [Asymptotics.isLittleO_iff]; intro c hc
  rw [eventually_domainFilter_iff]
  rcases Metric.tendsto_atTop.mp htend c hc with ⟨R₀, hR₀⟩
  refine ⟨max (max C 1) R₀, fun ζ hζ hζR ↦ ?_⟩
  have hre1 : 1 ≤ ζ.re := (le_trans (le_max_right C 1) (le_max_left _ _)).trans hζR
  have hP_bd : ‖P.eval ζ‖ ≤ M * (K * ζ.re ^ 2) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (Finset.sum_mul ..).symm)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hK ζ hζ hre1) i).trans
      (pow_le_pow_right₀ (by nlinarith only [hre1, hK2])
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (norm_nonneg _)
  have hdist := hR₀ ζ.re ((le_max_right _ _).trans hζR)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  rw [norm_mul, norm_exp_neg_ofReal_mul, norm_exp_neg_ofReal_mul,
    show Real.exp (-α * ζ.re) = Real.exp (-(α - ν) * ζ.re) * Real.exp (-ν * ζ.re) by
      rw [← Real.exp_add]; ring_nf, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hP_bd
    (Real.exp_pos _).le).trans hdist.le) (Real.exp_pos _).le

/-- A finite sum of functions `=o[l] h` is `=o[l] h`. -/
theorem finset_sum_isLittleO {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    {l : Filter ℂ} {h : ℂ → ℂ} (hg : ∀ i ∈ s, g i =o[l] h) :
    (fun ζ ↦ ∑ i ∈ s, g i ζ) =o[l] h := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hg i (mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (mem_insert_of_mem hj))

/-- Monotonicity of `exp(-ν * ζ)` under `ν₁ ≤ ν₂` on `domainFilter (stdQuadDomain C)`. -/
theorem stdQuad_exp_neg_mul_isBigO_of_le {C ν₁ ν₂ : ℝ} (hle : ν₁ ≤ ν₂) :
    (fun ζ ↦ Complex.exp (-(ν₂ : ℂ) * ζ)) =O[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-(ν₁ : ℂ) * ζ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, eventually_domainFilter_iff.mpr ⟨0, fun ζ _ hζ0 ↦ ?_⟩⟩
  rw [one_mul, norm_exp_neg_ofReal_mul, norm_exp_neg_ofReal_mul]
  exact Real.exp_le_exp.mpr (by nlinarith only [hle, hζ0])

/-- `exp(-ν * ζ) → 0` along `domainFilter (stdQuadDomain C)` when `ν > 0`. -/
theorem stdQuad_exp_neg_mul_tendsto_zero {C ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ)) (domainFilter (stdQuadDomain C)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  rcases Metric.tendsto_atTop.mp (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hν))) ε hε with ⟨R, hR⟩
  refine eventually_domainFilter_iff.mpr ⟨R, fun ζ _ hζR ↦ ?_⟩
  have h1 := hR ζ.re hζR
  dsimp only [Function.comp_apply, id_eq] at h1
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h1
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_exp_neg_ofReal_mul]

/-- Multiplying a `=o(exp(-ν * ζ))` term by `c * exp(-α * ζ)` gives `=o(exp(-(α+ν) * ζ))`. -/
theorem stdQuad_isLittleO_mul_exp_neg_left {C α ν : ℝ} {g : ℂ → ℂ} (c : ℂ)
    (hg : g =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ)) :
    (fun ζ ↦ c * Complex.exp (-(α : ℂ) * ζ) * g ζ) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((α + ν : ℝ) : ℂ) * ζ) := by
  have hO := (Asymptotics.isBigO_refl (fun ζ ↦ Complex.exp (-(α : ℂ) * ζ))
    (domainFilter (stdQuadDomain C))).const_mul_left c
  refine (hO.mul_isLittleO hg).congr' EventuallyEq.rfl (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Multiplying `=o(exp(-(T + 2δ) * ζ))` by `(‖ζ‖ + B)^d` yields `=o(exp(-(T + δ) * ζ))`. -/
theorem stdQuad_norm_add_const_pow_mul_isLittleO_exp {C T δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (B : ℝ) (d : ℕ) {h : ℂ → ℂ}
    (hh : h =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((T + 2 * δ : ℝ) : ℂ) * ζ)) :
    (fun ζ ↦ (‖ζ‖ + B) ^ d * ‖h ζ‖) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((T + δ : ℝ) : ℂ) * ζ) := by
  rcases stdQuadDomain_norm_le hC with ⟨K, _, hK⟩
  have ht : Tendsto (fun x : ℝ ↦ x ^ (2 * d) * Real.exp (-δ * x)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * d : ℝ) δ hδ).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
        dsimp only; rw [← Real.rpow_natCast x (2 * d)]; push_cast; rfl)
  rcases Metric.tendsto_atTop.mp ht 1 zero_lt_one with ⟨R₀, hR₀⟩
  have hpow_O : (fun ζ ↦ (‖ζ‖ + B) ^ d) =O[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Real.exp (δ * ζ.re) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(K + max B 0) ^ d, eventually_domainFilter_iff.mpr
      ⟨max 1 (max R₀ (-B)), fun ζ hζ hζR ↦ ?_⟩⟩
    have hre1 : 1 ≤ ζ.re := (le_max_left 1 _).trans hζR
    have hreR₀ : R₀ ≤ ζ.re := ((le_max_left R₀ (-B)).trans (le_max_right _ _)).trans hζR
    have h0B : 0 ≤ ‖ζ‖ + B := by
      have hB : -B ≤ ζ.re := ((le_max_right R₀ (-B)).trans (le_max_right _ _)).trans hζR
      linarith only [Complex.re_le_norm ζ, hB]
    have hbd1 : ‖ζ‖ + B ≤ (K + max B 0) * ζ.re ^ 2 := by
      have h1 := hK ζ hζ hre1; have h2 := le_max_left B 0; have h3 := le_max_right B 0
      nlinarith only [h1, h2, h3, show 1 ≤ ζ.re ^ 2 by nlinarith only [hre1]]
    have hdist := hR₀ ζ.re hreR₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hxp : ζ.re ^ (2 * d) ≤ Real.exp (δ * ζ.re) := by
      have h1 := mul_le_mul_of_nonneg_right hdist.le (Real.exp_pos (δ * ζ.re)).le
      rwa [mul_assoc, ← Real.exp_add, show -δ * ζ.re + δ * ζ.re = 0 by ring, Real.exp_zero,
        mul_one, one_mul] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0B d),
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc (‖ζ‖ + B) ^ d ≤ ((K + max B 0) * ζ.re ^ 2) ^ d := pow_le_pow_left₀ h0B hbd1 d
      _ = (K + max B 0) ^ d * ζ.re ^ (2 * d) := by rw [mul_pow, ← pow_mul]
      _ ≤ (K + max B 0) ^ d * Real.exp (δ * ζ.re) :=
          mul_le_mul_of_nonneg_left hxp (by positivity)
  refine (hpow_O.mul_isLittleO hh.norm_norm).trans_isBigO (Asymptotics.isBigO_of_le _ fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
    norm_exp_neg_ofReal_mul, norm_exp_neg_ofReal_mul, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private lemma real_exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  calc Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12
    _ = 2 := by norm_num

/-- Taylor remainder of `Complex.exp (u ζ)` at order `K` is `o(exp(-η * ζ))` when `η < K * a`. -/
theorem stdQuad_isLittleO_exp_sub_sum {C a η : ℝ} (ha : 0 < a) (K : ℕ)
    (hKa : η < (K : ℝ) * a) {u : ℂ → ℂ}
    (hu : u =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(a : ℂ) * ζ)) :
    (fun ζ ↦ Complex.exp (u ζ) - ∑ k ∈ Finset.range K, (u ζ) ^ k / (k.factorial : ℂ))
      =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(η : ℂ) * ζ) := by
  have hu_tend := hu.tendsto_zero_of_tendsto (stdQuad_exp_neg_mul_tendsto_zero ha)
  have hev_u : ∀ᶠ ζ in domainFilter (stdQuadDomain C), Real.exp ‖u ζ‖ ≤ 2 := by
    filter_upwards [hu_tend (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with ζ hζ
    rw [Set.mem_preimage, mem_ball_zero_iff] at hζ
    exact (Real.exp_le_exp.mpr hζ.le).trans real_exp_half_le_two
  have hev_pow : ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖u ζ‖ ^ K ≤ Real.exp (-((K : ℝ) * a) * ζ.re) := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hu) one_pos] with ζ hζ
    rw [one_mul, norm_exp_neg_ofReal_mul] at hζ
    calc ‖u ζ‖ ^ K ≤ (Real.exp (-a * ζ.re)) ^ K := pow_le_pow_left₀ (norm_nonneg _) hζ K
      _ = Real.exp (-((K : ℝ) * a) * ζ.re) := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hrem_tend := stdQuad_exp_neg_mul_tendsto_zero (C := C) (sub_pos.mpr hKa)
  filter_upwards [hev_u, hev_pow, hrem_tend (Metric.ball_mem_nhds (0 : ℂ)
    (div_pos hc (by norm_num : (0 : ℝ) < 2)))] with ζ hu2 hpow hrem
  rw [Set.mem_preimage, mem_ball_zero_iff, norm_exp_neg_ofReal_mul] at hrem
  rw [norm_exp_neg_ofReal_mul]
  calc ‖Complex.exp (u ζ) - ∑ k ∈ Finset.range K, (u ζ) ^ k / (k.factorial : ℂ)‖
      ≤ ‖u ζ‖ ^ K * Real.exp ‖u ζ‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp (u ζ) K
    _ ≤ Real.exp (-((K : ℝ) * a) * ζ.re) * 2 :=
        mul_le_mul hpow hu2 (Real.exp_pos _).le (by positivity)
    _ = 2 * Real.exp (-((K : ℝ) * a - η) * ζ.re) * Real.exp (-η * ζ.re) := by
        rw [mul_assoc 2, ← Real.exp_add, mul_comm _ 2]
        exact congrArg (2 * Real.exp ·) (by ring)
    _ ≤ 2 * (c / 2) * Real.exp (-η * ζ.re) := by gcongr
    _ = c * Real.exp (-η * ζ.re) := by ring

/-! ### 2. Finite `z`-Support Transseries Subalgebra and Evaluation -/

/-- A `LogTransseries` has finite `z`-support if it has polynomial blocks and only finitely many
nonvanishing blocks `blockPoly x α`. -/
def HasFiniteZSupport (x : LogTransseries) : Prop :=
  HasPolyBlocks x ∧ {α : NNReal | blockPoly x α ≠ 0}.Finite

/-- Definitional characterization of `HasFiniteZSupport`. -/
theorem hasFiniteZSupport_iff {x : LogTransseries} :
    HasFiniteZSupport x ↔ HasPolyBlocks x ∧ {α : NNReal | blockPoly x α ≠ 0}.Finite :=
  Iff.rfl

/-- Finite set of active `z`-exponents of `x : LogTransseries` when `HasFiniteZSupport x`. -/
def zSupport (x : LogTransseries) : Finset NNReal := by
  classical exact if h : {α : NNReal | blockPoly x α ≠ 0}.Finite then h.toFinset else ∅

/-- Definitional formula for `zSupport`. -/
theorem zSupport_def (x : LogTransseries) :
    zSupport x =
      @dite _ _ (Classical.propDecidable {α : NNReal | blockPoly x α ≠ 0}.Finite)
        (fun h ↦ h.toFinset) (fun _ ↦ ∅) := by
  unfold zSupport; rfl

/-- Evaluation of a finite-`z`-support transseries `x` at `ζ ∈ ℂ`. -/
def evalFinite (x : LogTransseries) (ζ : ℂ) : ℂ :=
  ∑ α ∈ zSupport x, (blockPoly x α).eval ζ * Complex.exp (-((α : ℝ) : ℂ) * ζ)

/-- Definitional formula for `evalFinite`. -/
theorem evalFinite_def (x : LogTransseries) (ζ : ℂ) :
    evalFinite x ζ =
      ∑ α ∈ zSupport x, (blockPoly x α).eval ζ * Complex.exp (-((α : ℝ) : ℂ) * ζ) := by
  unfold evalFinite; rfl

/-- Membership characterization for `zSupport`. -/
theorem mem_zSupport_iff {x : LogTransseries} (hx : HasFiniteZSupport x) {α : NNReal} :
    α ∈ zSupport x ↔ blockPoly x α ≠ 0 := by
  classical
  dsimp only [zSupport]
  split_ifs with h
  · exact Set.Finite.mem_toFinset h
  · exact absurd hx.2 h

/-- Sums of terms `zMonomial (α i) * aeval zetaMonomial (P i)` have polynomial blocks. -/
theorem hasPolyBlocks_sum_zMonomial_mul_aeval {ι : Type*} (I : Finset ι)
    (α : ι → NNReal) (P : ι → Polynomial ℂ) :
    HasPolyBlocks (∑ i ∈ I, zMonomial (α i) * Polynomial.aeval zetaMonomial (P i)) := by
  classical induction I using Finset.induction_on with
  | empty => simpa using hasPolyBlocks_zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact hasPolyBlocks_add
      (hasPolyBlocks_mul (hasPolyBlocks_zMonomial _) (hasPolyBlocks_aeval_zetaMonomial _)) ih

/-- Criterion for `HasFiniteZSupport x` and `zSupport x ⊆ S`. -/
theorem hasFiniteZSupport_of_subset {x : LogTransseries} (hpb : HasPolyBlocks x)
    {S : Finset NNReal} (hS : ∀ α : NNReal, blockPoly x α ≠ 0 → α ∈ S) :
    HasFiniteZSupport x ∧ zSupport x ⊆ S := by
  have hx : HasFiniteZSupport x := ⟨hpb, S.finite_toSet.subset hS⟩
  exact ⟨hx, fun α hα ↦ hS α ((mem_zSupport_iff hx).mp hα)⟩

/-- Expanding `evalFinite x ζ` over any superset `S ⊇ zSupport x`. -/
theorem evalFinite_eq_sum_of_subset {x : LogTransseries} (hx : HasFiniteZSupport x)
    {S : Finset NNReal} (hsub : zSupport x ⊆ S) (ζ : ℂ) :
    evalFinite x ζ =
      ∑ α ∈ S, (blockPoly x α).eval ζ * Complex.exp (-((α : ℝ) : ℂ) * ζ) := by
  rw [evalFinite_def]
  refine Finset.sum_subset hsub fun α _ hα ↦ ?_
  have hz : blockPoly x α = 0 := by_contra fun hne ↦ hα ((mem_zSupport_iff hx).mpr hne)
  simp [hz]

/-- Reconstruction of a finite-`z`-support transseries from its `blockPoly` components. -/
theorem eq_sum_blockPoly_of_hasFiniteZSupport {x : LogTransseries}
    (hx : HasFiniteZSupport x) :
    x = ∑ α ∈ zSupport x, zMonomial α * Polynomial.aeval zetaMonomial (blockPoly x α) := by
  refine eq_of_hasPolyBlocks_of_blockPoly_eq hx.1
    (hasPolyBlocks_sum_zMonomial_mul_aeval _ _ _) fun γ ↦ ?_
  rw [blockPoly_sum]; simp only [blockPoly_zMonomial_mul_aeval]
  by_cases hγ : γ ∈ zSupport x
  · rw [Finset.sum_eq_single γ
        (fun α _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun h ↦ absurd hγ h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero fun α hα ↦
      ite_eq_right_iff.mpr fun (he : γ = α) ↦ False.elim (hγ (he ▸ hα))]
    exact by_contra fun hne ↦ hγ ((mem_zSupport_iff hx).mpr hne)

/-- Every elementary term `zMonomial α * aeval zetaMonomial P` has finite `z`-support. -/
theorem hasFiniteZSupport_zMonomial_mul_aeval (α : NNReal) (P : Polynomial ℂ) :
    HasFiniteZSupport (zMonomial α * Polynomial.aeval zetaMonomial P) :=
  (hasFiniteZSupport_of_subset
    (hasPolyBlocks_mul (hasPolyBlocks_zMonomial α) (hasPolyBlocks_aeval_zetaMonomial P))
    (S := {α}) fun γ hγ ↦ by
      rw [blockPoly_zMonomial_mul_aeval] at hγ
      exact Finset.mem_singleton.mpr (by_contra fun hne ↦
        hγ (ite_eq_right_iff.mpr fun he ↦ absurd he hne))).1

/-- `evalFinite` on an elementary term `zMonomial α * aeval zetaMonomial P`. -/
@[simp]
theorem evalFinite_zMonomial_mul_aeval (α : NNReal) (P : Polynomial ℂ) (ζ : ℂ) :
    evalFinite (zMonomial α * Polynomial.aeval zetaMonomial P) ζ =
      P.eval ζ * Complex.exp (-((α : ℝ) : ℂ) * ζ) := by
  have h := hasFiniteZSupport_of_subset
    (hasPolyBlocks_mul (hasPolyBlocks_zMonomial α) (hasPolyBlocks_aeval_zetaMonomial P))
    (S := {α}) fun γ hγ ↦ by
      rw [blockPoly_zMonomial_mul_aeval] at hγ
      exact Finset.mem_singleton.mpr (by_contra fun hne ↦
        hγ (ite_eq_right_iff.mpr fun he ↦ absurd he hne))
  rw [evalFinite_eq_sum_of_subset h.1 h.2, Finset.sum_singleton, blockPoly_zMonomial_mul_aeval]
  simp

private lemma hasFiniteZSupport_add {x y : LogTransseries} (hx : HasFiniteZSupport x)
    (hy : HasFiniteZSupport y) :
    HasFiniteZSupport (x + y) ∧ zSupport (x + y) ⊆ zSupport x ∪ zSupport y := by
  classical
  refine hasFiniteZSupport_of_subset (hasPolyBlocks_add hx.1 hy.1)
    (S := zSupport x ∪ zSupport y) fun α hα ↦ ?_
  rw [blockPoly_add] at hα; by_contra hnot
  rw [Finset.mem_union, not_or, mem_zSupport_iff hx, mem_zSupport_iff hy, not_not, not_not]
    at hnot
  exact hα (by simp [hnot.1, hnot.2])

private lemma evalFinite_add {x y : LogTransseries} (hx : HasFiniteZSupport x)
    (hy : HasFiniteZSupport y) (ζ : ℂ) :
    evalFinite (x + y) ζ = evalFinite x ζ + evalFinite y ζ := by
  classical
  have hsub := hasFiniteZSupport_add hx hy
  rw [evalFinite_eq_sum_of_subset hsub.1 hsub.2,
    evalFinite_eq_sum_of_subset hx Finset.subset_union_left,
    evalFinite_eq_sum_of_subset hy Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [blockPoly_add, Polynomial.eval_add, add_mul]

private lemma hasFiniteZSupport_sum {ι : Type*} (I : Finset ι) (F : ι → LogTransseries)
    (hF : ∀ i ∈ I, HasFiniteZSupport (F i)) : HasFiniteZSupport (∑ i ∈ I, F i) := by
  classical induction I using Finset.induction_on with
  | empty =>
    simpa [zMonomial_zero, HahnSeries.algebraMap_apply] using
      hasFiniteZSupport_zMonomial_mul_aeval 0 (Polynomial.C 0)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hasFiniteZSupport_add (hF i (mem_insert_self i I))
      (ih fun j hj ↦ hF j (mem_insert_of_mem hj))).1

private lemma evalFinite_sum {ι : Type*} (I : Finset ι) (F : ι → LogTransseries)
    (hF : ∀ i ∈ I, HasFiniteZSupport (F i)) (ζ : ℂ) :
    evalFinite (∑ i ∈ I, F i) ζ = ∑ i ∈ I, evalFinite (F i) ζ := by
  classical induction I using Finset.induction_on with
  | empty =>
    simpa [zMonomial_zero, HahnSeries.algebraMap_apply] using
      evalFinite_zMonomial_mul_aeval 0 (Polynomial.C 0) ζ
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      evalFinite_add (hF i (mem_insert_self i I))
        (hasFiniteZSupport_sum I F fun j hj ↦ hF j (mem_insert_of_mem hj)),
      ih fun j hj ↦ hF j (mem_insert_of_mem hj)]

private lemma zMonomial_mul_zMonomial (α β : NNReal) :
    zMonomial α * zMonomial β = zMonomial (α + β) := by
  rw [zMonomial_def, zMonomial_def, zMonomial_def, HahnSeries.single_mul_single, one_mul]
  exact congrArg (HahnSeries.single · (1 : ℂ)) (ofLex.injective (Prod.ext rfl rfl))

private lemma mul_eq_sum_zMonomial {x y : LogTransseries} (hx : HasFiniteZSupport x)
    (hy : HasFiniteZSupport y) :
    x * y = ∑ α ∈ zSupport x, ∑ β ∈ zSupport y,
      zMonomial (α + β) * Polynomial.aeval zetaMonomial (blockPoly x α * blockPoly y β) := by
  conv_lhs =>
    rw [eq_sum_blockPoly_of_hasFiniteZSupport hx, eq_sum_blockPoly_of_hasFiniteZSupport hy]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_mul, ← zMonomial_mul_zMonomial]; ring

/-- The `ℂ`-subalgebra of `LogTransseries` consisting of elements with finite `z`-support. -/
def finZSubalg : Subalgebra ℂ LogTransseries where
  carrier := {x : LogTransseries | HasFiniteZSupport x}
  mul_mem' hx hy := by
    rw [Set.mem_ofPred_eq, mul_eq_sum_zMonomial hx hy]
    exact hasFiniteZSupport_sum _ _ fun _ _ ↦
      hasFiniteZSupport_sum _ _ fun _ _ ↦ hasFiniteZSupport_zMonomial_mul_aeval _ _
  one_mem' := by
    simpa [zMonomial_zero] using hasFiniteZSupport_zMonomial_mul_aeval 0 (1 : Polynomial ℂ)
  add_mem' hx hy := (hasFiniteZSupport_add hx hy).1
  zero_mem' := by
    simpa [zMonomial_zero] using hasFiniteZSupport_zMonomial_mul_aeval 0 (0 : Polynomial ℂ)
  algebraMap_mem' c := by
    rw [HahnSeries.algebraMap_apply, show HahnSeries.C (algebraMap ℂ ℂ c) =
      zMonomial 0 * Polynomial.aeval zetaMonomial (Polynomial.C c) by
      simp [zMonomial_zero, HahnSeries.algebraMap_apply]]
    exact hasFiniteZSupport_zMonomial_mul_aeval 0 (Polynomial.C c)

/-- Membership in `finZSubalg` is `HasFiniteZSupport`. -/
@[simp]
theorem mem_finZSubalg_iff {x : LogTransseries} : x ∈ finZSubalg ↔ HasFiniteZSupport x :=
  Iff.rfl

/-- Evaluation algebra homomorphism `finZSubalg →ₐ[ℂ] ℂ` at `ζ : ℂ`. -/
def evalAlgHom (ζ : ℂ) : finZSubalg →ₐ[ℂ] ℂ where
  toFun x := evalFinite x.1 ζ
  map_one' := by
    have h := evalFinite_zMonomial_mul_aeval 0 (1 : Polynomial ℂ) ζ
    simpa [zMonomial_zero] using h
  map_mul' x y := by
    change evalFinite (x.1 * y.1) ζ = evalFinite x.1 ζ * evalFinite y.1 ζ
    rw [mul_eq_sum_zMonomial x.2 y.2, evalFinite_sum _ _ fun _ _ ↦
      hasFiniteZSupport_sum _ _ fun _ _ ↦ hasFiniteZSupport_zMonomial_mul_aeval _ _]
    trans ∑ α ∈ zSupport x.1, ∑ β ∈ zSupport y.1,
        ((blockPoly x.1 α).eval ζ * Complex.exp (-((α : ℝ) : ℂ) * ζ)) *
          ((blockPoly y.1 β).eval ζ * Complex.exp (-((β : ℝ) : ℂ) * ζ))
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [evalFinite_sum _ _ fun _ _ ↦ hasFiniteZSupport_zMonomial_mul_aeval _ _]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [evalFinite_zMonomial_mul_aeval, Polynomial.eval_mul,
        show -(((α + β : NNReal) : ℝ) : ℂ) * ζ =
          -((α : ℝ) : ℂ) * ζ + -((β : ℝ) : ℂ) * ζ by push_cast; ring, Complex.exp_add]
      ring
    · rw [← Finset.sum_mul_sum]; rfl
  map_zero' := by
    have h := evalFinite_zMonomial_mul_aeval 0 (0 : Polynomial ℂ) ζ
    simpa [zMonomial_zero] using h
  map_add' x y := evalFinite_add x.2 y.2 ζ
  commutes' c := by
    change evalFinite (algebraMap ℂ LogTransseries c) ζ = c
    rw [HahnSeries.algebraMap_apply, show HahnSeries.C (algebraMap ℂ ℂ c) =
      zMonomial 0 * Polynomial.aeval zetaMonomial (Polynomial.C c) by
      simp [zMonomial_zero, HahnSeries.algebraMap_apply], evalFinite_zMonomial_mul_aeval]
    simp

/-- Application formula for `evalAlgHom`. -/
@[simp]
theorem evalAlgHom_apply (ζ : ℂ) (x : finZSubalg) : evalAlgHom ζ x = evalFinite x.1 ζ := by
  unfold evalAlgHom; rfl

/-- Every monomial `zMonomial α` lies in `finZSubalg`. -/
theorem zMonomial_mem_finZ (α : NNReal) : zMonomial α ∈ finZSubalg := by
  change HasFiniteZSupport (zMonomial α)
  simpa only [map_one, mul_one] using hasFiniteZSupport_zMonomial_mul_aeval α 1

/-- `zetaMonomial` lies in `finZSubalg`. -/
theorem zetaMonomial_mem_finZ : zetaMonomial ∈ finZSubalg := by
  have h : zetaMonomial =
      zMonomial 0 * Polynomial.aeval zetaMonomial (Polynomial.X : Polynomial ℂ) := by
    simp [zMonomial_zero]
  rw [h, mem_finZSubalg_iff]; exact hasFiniteZSupport_zMonomial_mul_aeval 0 _

/-- `Polynomial.aeval` preserves `finZSubalg`. -/
theorem finZ_aeval_mem {x : LogTransseries} (hx : x ∈ finZSubalg) (P : Polynomial ℂ) :
    Polynomial.aeval x P ∈ finZSubalg := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : finZSubalg) P).2
  rwa [← Subalgebra.val_apply finZSubalg, ← Polynomial.aeval_algHom_apply finZSubalg.val] at h

/-- `evalAlgHom` on `zMonomial α`. -/
theorem evalAlgHom_zMonomial (ζ : ℂ) (α : NNReal) :
    evalAlgHom ζ ⟨zMonomial α, zMonomial_mem_finZ α⟩ = Complex.exp (-((α : ℝ) : ℂ) * ζ) := by
  change evalFinite (zMonomial α) ζ = _
  simpa using evalFinite_zMonomial_mul_aeval α 1 ζ

/-- `evalAlgHom` on `zetaMonomial`. -/
theorem evalAlgHom_zetaMonomial (ζ : ℂ) :
    evalAlgHom ζ ⟨zetaMonomial, zetaMonomial_mem_finZ⟩ = ζ := by
  change evalFinite zetaMonomial ζ = ζ
  have h : zetaMonomial =
      zMonomial 0 * Polynomial.aeval zetaMonomial (Polynomial.X : Polynomial ℂ) := by
    simp [zMonomial_zero]
  rw [h, evalFinite_zMonomial_mul_aeval]; simp

/-- If `x ∈ finZSubalg` has all support exponents strictly greater than `ν`, then
`evalFinite x =o(exp(-ν * ζ))` on `stdQuadDomain C`. -/
theorem evalFinite_isLittleO_exp {C ν : ℝ} (hC : 0 < C) {x : LogTransseries}
    (hx : x ∈ finZSubalg) (hgt : ∀ idx ∈ x.support, ν < ((ofLex idx).1 : ℝ)) :
    evalFinite x =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
  rw [show evalFinite x = fun ζ ↦ ∑ α ∈ zSupport x,
      (blockPoly x α).eval ζ * Complex.exp (-((α : ℝ) : ℂ) * ζ) from funext (evalFinite_def x)]
  refine finset_sum_isLittleO (zSupport x) _ fun α hα ↦ ?_
  have hd : ∃ d : ℕ, (blockPoly x α).coeff d ≠ 0 := by
    by_contra hall; push Not at hall
    exact (mem_zSupport_iff hx).mp hα (by ext d; exact hall d)
  rcases hd with ⟨d, hd⟩; rw [coeff_blockPoly] at hd
  exact stdQuad_poly_mul_exp_isLittleO_exp hC (hgt _ (Function.mem_support.mpr hd)) _

/-! ### 3. Support Algebra on `LogTransseries` -/

/-- Predicate asserting that every monomial `idx` in `x.support` has `z`-exponent in `A : Set ℝ`.
-/
def HasZSupportIn (A : Set ℝ) (x : LogTransseries) : Prop :=
  ∀ idx ∈ x.support, ((ofLex idx).1 : ℝ) ∈ A

/-- Definitional characterization of `HasZSupportIn`. -/
theorem hasZSupportIn_iff {A : Set ℝ} {x : LogTransseries} :
    HasZSupportIn A x ↔ ∀ idx ∈ x.support, ((ofLex idx).1 : ℝ) ∈ A :=
  Iff.rfl

/-- `HasZSupportIn` is closed under addition. -/
theorem hasZSupportIn_add {A : Set ℝ} {x y : LogTransseries}
    (hx : HasZSupportIn A x) (hy : HasZSupportIn A y) : HasZSupportIn A (x + y) :=
  fun idx h ↦ (HahnSeries.support_add_subset _ _ h).elim (hx idx) (hy idx)

/-- `HasZSupportIn` is closed under negation. -/
theorem hasZSupportIn_neg {A : Set ℝ} {x : LogTransseries} (hx : HasZSupportIn A x) :
    HasZSupportIn A (-x) := fun idx h ↦ hx idx (by simpa using h)

/-- `HasZSupportIn` is closed under subtraction. -/
theorem hasZSupportIn_sub {A : Set ℝ} {x y : LogTransseries}
    (hx : HasZSupportIn A x) (hy : HasZSupportIn A y) : HasZSupportIn A (x - y) := by
  rw [sub_eq_add_neg]; exact hasZSupportIn_add hx (hasZSupportIn_neg hy)

/-- `HasZSupportIn` is closed under scalar multiplication. -/
theorem hasZSupportIn_smul {A : Set ℝ} (c : ℂ) {x : LogTransseries}
    (hx : HasZSupportIn A x) : HasZSupportIn A (c • x) :=
  fun idx h ↦ hx idx (HahnSeries.support_smul_subset _ _ h)

/-- `HasZSupportIn` is closed under finite sums. -/
theorem hasZSupportIn_sum {ι : Type*} {A : Set ℝ} (I : Finset ι) (F : ι → LogTransseries)
    (hF : ∀ i ∈ I, HasZSupportIn A (F i)) : HasZSupportIn A (∑ i ∈ I, F i) := by
  classical induction I using Finset.induction_on with
  | empty => intro idx h; simp at h
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact hasZSupportIn_add (hF i (mem_insert_self i I)) (ih fun j hj ↦ hF j (mem_insert_of_mem hj))

/-- `HasZSupportIn` under multiplication when `A + B ⊆ C`. -/
theorem hasZSupportIn_mul_of {A B C : Set ℝ} (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C)
    {x y : LogTransseries} (hx : HasZSupportIn A x) (hy : HasZSupportIn B y) :
    HasZSupportIn C (x * y) := by
  intro idx h; obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset h
  exact hAB _ (hx a ha) _ (hy b hb)

/-- `HasZSupportIn` for powers when `0 ∈ B` and `B + B ⊆ B`. -/
theorem hasZSupportIn_pow_of_zero {B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) {x : LogTransseries} (hx : HasZSupportIn B x) (n : ℕ) :
    HasZSupportIn B (x ^ n) := by
  induction n with
  | zero =>
    intro idx h; rw [pow_zero] at h; rw [HahnSeries.eq_of_mem_support_single h]; simpa using h0
  | succ n ih => rw [pow_succ]; exact hasZSupportIn_mul_of hBB ih hx

/-- `HasZSupportIn` for positive powers when `A + A ⊆ A`. -/
theorem hasZSupportIn_pow_succ {A : Set ℝ} (hAA : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A)
    {x : LogTransseries} (hx : HasZSupportIn A x) (n : ℕ) :
    HasZSupportIn A (x ^ (n + 1)) := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; exact hasZSupportIn_mul_of hAA ih hx

/-- Every `x : LogTransseries` has `z`-support in `{a : ℝ | 0 ≤ a}`. -/
theorem hasZSupportIn_nonneg (x : LogTransseries) :
    HasZSupportIn {a : ℝ | 0 ≤ a} x := fun idx _ ↦ (ofLex idx).1.2

/-- Decomposition of `AddSubmonoid.closure S` into `{0} ∪ AddSubsemigroup.closure S`. -/
theorem mem_G_or_zero_of_G0 {S : Set ℝ} {a : ℝ} (ha : a ∈ AddSubmonoid.closure S) :
    a = 0 ∨ a ∈ AddSubsemigroup.closure S := by
  induction ha using AddSubmonoid.closure_induction with
  | mem y hy => exact Or.inr (AddSubsemigroup.subset_closure hy)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl (zero_add 0)
    · exact Or.inr (by simpa using hy)
    · exact Or.inr (by simpa using hx)
    · exact Or.inr (AddSubsemigroup.add_mem _ hx hy)

/-- Embedding `AddSubsemigroup.closure S → AddSubmonoid.closure S`. -/
theorem mem_G0_of_G {S : Set ℝ} {a : ℝ} (ha : a ∈ AddSubsemigroup.closure S) :
    a ∈ AddSubmonoid.closure S := by
  induction ha using AddSubsemigroup.closure_induction with
  | mem y hy => exact AddSubmonoid.subset_closure hy
  | add _ _ _ _ hx hy => exact AddSubmonoid.add_mem _ hx hy

/-- Adding an element of `AddSubmonoid.closure S` to `AddSubsemigroup.closure S` stays in the
semigroup. -/
theorem add_mem_G_of_G0 {S : Set ℝ} {a b : ℝ} (ha : a ∈ AddSubsemigroup.closure S)
    (hb : b ∈ AddSubmonoid.closure S) : a + b ∈ AddSubsemigroup.closure S :=
  (mem_G_or_zero_of_G0 hb).elim (fun h ↦ by simpa [h] using ha) (AddSubsemigroup.add_mem _ ha)

/-- Support of `x^n - y^n` when `x - y` has support in an ideal `A` over `B`. -/
theorem hasZSupportIn_pow_sub_pow_of {A B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A)
    {x y : LogTransseries} (hx : HasZSupportIn B x) (hy : HasZSupportIn B y)
    (hxy : HasZSupportIn A (x - y)) (n : ℕ) : HasZSupportIn A (x ^ n - y ^ n) := by
  induction n with
  | zero => intro idx h; simp at h
  | succ n ih =>
    rw [pow_succ', pow_succ', show x * x ^ n - y * y ^ n =
      (x - y) * x ^ n + y * (x ^ n - y ^ n) by ring]
    exact hasZSupportIn_add (hasZSupportIn_mul_of hAB hxy (hasZSupportIn_pow_of_zero h0 hBB hx n))
      (by rw [mul_comm]; exact hasZSupportIn_mul_of hAB ih hy)

/-- Support of `heval x (exp ℂ) - heval y (exp ℂ)` when `x - y` has support in an ideal `A`. -/
theorem hasZSupportIn_heval_exp_sub_of {A B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A)
    {x y : LogTransseries} (hxpos : 0 < x.orderTop) (hypos : 0 < y.orderTop)
    (hx : HasZSupportIn B x) (hy : HasZSupportIn B y) (hxy : HasZSupportIn A (x - y)) :
    HasZSupportIn A
      (PowerSeries.heval x (PowerSeries.exp ℂ) - PowerSeries.heval y (PowerSeries.exp ℂ)) := by
  intro idx hidx; by_contra hnotin; apply hidx
  rw [HahnSeries.coeff_sub, sub_eq_zero, PowerSeries.coeff_heval, PowerSeries.coeff_heval]
  refine finsum_congr fun n ↦ ?_
  simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
    smul_eq_mul, SummableFamily.powers_of_orderTop_pos hxpos,
    SummableFamily.powers_of_orderTop_pos hypos]
  have heq : (x ^ n).coeff idx = (y ^ n).coeff idx := by
    by_contra hne
    exact hnotin (hasZSupportIn_pow_sub_pow_of h0 hBB hAB hx hy hxy n idx
      (Function.mem_support.mpr (sub_ne_zero.mpr hne)))
  rw [heq]

/-- Support of `aeval x P - aeval y P` when `x - y` has support in an ideal `A`. -/
theorem hasZSupportIn_aeval_sub_of {A B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A)
    {x y : LogTransseries} (hx : HasZSupportIn B x) (hy : HasZSupportIn B y)
    (hxy : HasZSupportIn A (x - y)) (P : Polynomial ℂ) :
    HasZSupportIn A (Polynomial.aeval x P - Polynomial.aeval y P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, map_add, show Polynomial.aeval x P + Polynomial.aeval x Q -
      (Polynomial.aeval y P + Polynomial.aeval y Q) =
      (Polynomial.aeval x P - Polynomial.aeval y P) +
        (Polynomial.aeval x Q - Polynomial.aeval y Q) by abel]
    exact hasZSupportIn_add ihP ihQ
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_C, map_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_X, ← mul_sub,
      HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    exact hasZSupportIn_smul _ (hasZSupportIn_pow_sub_pow_of h0 hBB hAB hx hy hxy d)

/-- Support preservation under `Polynomial.aeval`. -/
theorem hasZSupportIn_aeval_of {B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) {x : LogTransseries} (hx : HasZSupportIn B x)
    (P : Polynomial ℂ) : HasZSupportIn B (Polynomial.aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add]; exact hasZSupportIn_add ihP ihQ
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    exact hasZSupportIn_smul _ (hasZSupportIn_pow_of_zero h0 hBB hx d)

/-- Support preservation under `PowerSeries.heval`. -/
theorem hasZSupportIn_heval_of {B : Set ℝ} (h0 : (0 : ℝ) ∈ B)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, a + b ∈ B) {x : LogTransseries} (hxpos : 0 < x.orderTop)
    (hx : HasZSupportIn B x) (p : PowerSeries ℂ) :
    HasZSupportIn B (PowerSeries.heval x p) := by
  intro idx hidx; rw [HahnSeries.mem_support, PowerSeries.coeff_heval] at hidx
  have hex : ∃ n : ℕ, (PowerSeries.coeff n p) * (x ^ n).coeff idx ≠ 0 := by
    by_contra hall; push Not at hall; apply hidx; rw [finsum_eq_zero_of_forall_eq_zero]
    intro n; simpa [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun,
      HahnSeries.coeff_smul, smul_eq_mul, SummableFamily.powers_of_orderTop_pos hxpos]
      using hall n
  rcases hex with ⟨n, hn⟩
  exact hasZSupportIn_pow_of_zero h0 hBB hx n idx
    (Function.mem_support.mpr (right_ne_zero_of_mul hn))

/-- Lower bound `n * m ≤ α` on support of `x^n` when `x` has support in `[m, ∞)`. -/
theorem hasZSupportIn_ge_pow_succ {m : ℝ} {x : LogTransseries} (hm : 0 ≤ m)
    (hx : HasZSupportIn {a : ℝ | m ≤ a} x) :
    ∀ n : ℕ, 1 ≤ n → HasZSupportIn {a : ℝ | (n : ℝ) * m ≤ a} (x ^ n)
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using hx
  | n + 2, _ => by
    have ih := hasZSupportIn_ge_pow_succ hm hx (n + 1) (by omega)
    rw [pow_succ]; intro idx hidx
    obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hidx
    change ((n + 2 : ℕ) : ℝ) * m ≤ ((ofLex a).1 : ℝ) + ((ofLex b).1 : ℝ)
    have ha' : ((n + 1 : ℕ) : ℝ) * m ≤ ((ofLex a).1 : ℝ) := ih a ha
    have hb' : m ≤ ((ofLex b).1 : ℝ) := hx b hb
    rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    linarith only [ha', hb']

/-- Truncating `heval x (exp ℂ)` to `∑_{n<K} y^n / n!` leaves only `z`-exponents `> η` when
`x` has support in `[m, ∞)`, `x - y` has support `> η`, and `η < K * m`. -/
theorem hasZSupportIn_heval_exp_sub_range {η m : ℝ} (hm : 0 < m)
    {x y : LogTransseries} (hxpos : 0 < x.orderTop) (hx : HasZSupportIn {a : ℝ | m ≤ a} x)
    (hxy : HasZSupportIn {a : ℝ | η < a} (x - y)) {K : ℕ} (hK1 : 1 ≤ K) (hKm : η < (K : ℝ) * m) :
    HasZSupportIn {a : ℝ | η < a} (PowerSeries.heval x (PowerSeries.exp ℂ) -
      ∑ n ∈ Finset.range K, ((n.factorial : ℂ)⁻¹) • y ^ n) := by
  intro idx hidx; change η < ((ofLex idx).1 : ℝ); by_contra hle; rw [not_lt] at hle; apply hidx
  rw [HahnSeries.coeff_sub, sub_eq_zero, PowerSeries.coeff_heval]
  have hsupp : Function.support (fun n : ℕ ↦
      (PowerSeries.coeff n (PowerSeries.exp ℂ)) * (x ^ n).coeff idx) ⊆ Finset.range K := by
    intro n hn; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; rw [not_lt] at hge
    have hxn : (x ^ n).coeff idx = 0 := by
      by_contra hne
      have h1 : (n : ℝ) * m ≤ ((ofLex idx).1 : ℝ) :=
        hasZSupportIn_ge_pow_succ hm.le hx n (hK1.trans hge) idx (Function.mem_support.mpr hne)
      have h2 : (K : ℝ) * m ≤ (n : ℝ) * m :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) hm.le
      linarith only [hle, hKm, h1, h2]
    exact hn (by simp [hxn])
  simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
    smul_eq_mul, SummableFamily.powers_of_orderTop_pos hxpos]
  rw [finsum_eq_sum_of_support_subset _ hsupp, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast]
  have heq : (x ^ n).coeff idx = (y ^ n).coeff idx := by
    by_contra hne
    exact hle.not_gt (hasZSupportIn_pow_sub_pow_of (by norm_num : (0 : ℝ) ∈ {a : ℝ | 0 ≤ a})
      (fun _ (ha : 0 ≤ _) _ (hb : 0 ≤ _) ↦ add_nonneg ha hb)
      (fun _ (ha : η < _) _ (hb : 0 ≤ _) ↦ by change η < _; linarith only [ha, hb])
      (hasZSupportIn_nonneg _) (hasZSupportIn_nonneg _) hxy n idx
      (Function.mem_support.mpr (sub_ne_zero.mpr hne)))
  rw [heq]

/-- Minimum positive generator of `S : Finset ℝ` (or `1` if `S` is empty). -/
def gensMinPos (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h id else 1

/-- Definitional formula for `gensMinPos`. -/
theorem gensMinPos_def (S : Finset ℝ) :
    gensMinPos S = if h : S.Nonempty then S.inf' h id else 1 := by
  unfold gensMinPos; rfl

/-- `gensMinPos S` is positive when all elements of `S` are positive. -/
theorem gensMinPos_pos {S : Finset ℝ} (hS : ∀ g ∈ S, 0 < g) : 0 < gensMinPos S := by
  rw [gensMinPos_def]; split_ifs with h
  · rcases Finset.exists_mem_eq_inf' h id with ⟨g, hg, heq⟩; exact heq ▸ hS g hg
  · exact one_pos

/-- Every element of `AddSubsemigroup.closure S` is at least `gensMinPos S`. -/
theorem gensMinPos_le {S : Finset ℝ} (hS : ∀ g ∈ S, 0 < g) {α : ℝ}
    (hα : α ∈ AddSubsemigroup.closure (S : Set ℝ)) : gensMinPos S ≤ α := by
  induction hα using AddSubsemigroup.closure_induction with
  | mem g hg =>
    rw [gensMinPos_def]; split_ifs with h
    · exact Finset.inf'_le id hg
    · exact absurd ⟨g, hg⟩ h
  | add _ _ _ _ ha hb => exact le_add_of_le_of_nonneg ha ((gensMinPos_pos hS).le.trans hb)

/-- Gap lemma: a transseries whose `z`-exponents lie in `{a | T < a}` and inside a finitely
generated semigroup `⟨S⟩_+` has all `z`-exponents strictly above `T + 2μ` for some `μ > 0`. -/
theorem exists_gap_of_hasZSupport_closure {S : Finset ℝ} (hS : ∀ g ∈ S, 0 < g)
    {x : LogTransseries} {T : ℝ} (hgt : HasZSupportIn {a : ℝ | T < a} x)
    (hG : HasZSupportIn (AddSubsemigroup.closure (S : Set ℝ)) x) :
    ∃ μ > 0, HasZSupportIn {a : ℝ | T + 2 * μ < a} x := by
  classical
  let A : Finset ℝ := (ComplexDulacSeries.finite_closure_le hS (T + 1)).toFinset.filter
    (fun α ↦ T < α)
  by_cases hAne : A.Nonempty
  · let α₀ := A.min' hAne; have hα₀ := Finset.mem_filter.mp (A.min'_mem hAne)
    refine ⟨(α₀ - T) / 4, by linarith only [hα₀.2], fun idx hidx ↦ ?_⟩
    change T + 2 * ((α₀ - T) / 4) < ((ofLex idx).1 : ℝ)
    by_cases hle : ((ofLex idx).1 : ℝ) ≤ T + 1
    · have hmin := A.min'_le _ (Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨hG idx hidx, hle⟩, hgt idx hidx⟩)
      change α₀ ≤ ((ofLex idx).1 : ℝ) at hmin
      linarith only [hα₀.2, hmin]
    · have hα₀le : α₀ ≤ T + 1 := ((Set.Finite.mem_toFinset _).mp hα₀.1).2
      linarith only [hα₀.2, hα₀le, not_le.mp hle]
  · refine ⟨1 / 4, by norm_num, fun idx hidx ↦ ?_⟩
    change T + 2 * (1 / 4) < ((ofLex idx).1 : ℝ)
    have hnot : ((ofLex idx).1 : ℝ) ∉ A := fun hm ↦ hAne ⟨_, hm⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hnot
    have hgt1 : T + 1 < ((ofLex idx).1 : ℝ) :=
      not_le.mp fun hle ↦ hnot ⟨⟨hG idx hidx, hle⟩, hgt idx hidx⟩
    linarith only [hgt1]

/-- Polynomial block of the finite truncation sum over `t.supportLE T`. -/
theorem blockPoly_sum_trunc (t : ComplexDulacSeries) (T : ℝ) (γ : NNReal) :
    blockPoly (∑ α ∈ t.supportLE T,
      zMonomial α.toNNReal * Polynomial.aeval zetaMonomial (t.polyCoeff α)) γ =
      if γ = 0 then 0 else if (γ : ℝ) ≤ T then t.polyCoeff (γ : ℝ) else 0 := by
  rw [blockPoly_sum]
  by_cases h0 : γ = 0
  · subst h0; simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hαpos := t.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hα).1
    rw [blockPoly_zMonomial_mul_aeval]; split_ifs with he
    · have := congrArg NNReal.toReal he
      rw [NNReal.coe_zero, Real.coe_toNNReal α hαpos.le] at this
      linarith only [hαpos, this]
    · rfl
  · simp only [h0, ↓reduceIte]
    by_cases hmem : (γ : ℝ) ∈ t.supportLE T
    · have hγT := (ComplexDulacSeries.mem_supportLE_iff.mp hmem).2
      simp only [hγT, ↓reduceIte]
      have hsingle : (∑ α ∈ t.supportLE T,
          blockPoly (zMonomial α.toNNReal * Polynomial.aeval zetaMonomial (t.polyCoeff α)) γ) =
          blockPoly (zMonomial (γ : ℝ).toNNReal *
            Polynomial.aeval zetaMonomial (t.polyCoeff (γ : ℝ))) γ :=
        Finset.sum_eq_single (γ : ℝ) (fun α hα hne ↦ by
          have hα0 := (t.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hα).1).le
          rw [blockPoly_zMonomial_mul_aeval]; split_ifs with he
          · exact absurd (by simpa [Real.coe_toNNReal α hα0] using congrArg NNReal.toReal he)
              hne.symm
          · rfl) (fun h ↦ absurd hmem h)
      rw [hsingle, blockPoly_zMonomial_mul_aeval]; simp [Real.toNNReal_coe]
    · rw [Finset.sum_eq_zero fun α hα ↦ ?_]
      · split_ifs with hγT
        · symm; by_contra hne; exact hmem (ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hne, hγT⟩)
        · rfl
      · have hα0 := (t.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hα).1).le
        rw [blockPoly_zMonomial_mul_aeval]; split_ifs with he
        · have heq : (γ : ℝ) = α := by
            simpa [Real.coe_toNNReal α hα0] using congrArg NNReal.toReal he
          exact absurd (heq ▸ hmem) (fun hn ↦ hn hα)
        · rfl

end Papers.arxiv_2109_00284
