module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "Dimension Free
   Generalization Bounds for Non Linear Metric Learning", arXiv:2102.03802 (v1),
   https://arxiv.org/abs/2102.03802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03802.SparseCovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Basic.Real.Sign

/-!
# Dudley Chaining, Sparse Regime Bounds, and Linear Baseline

Dyadic Dudley chaining over internal Euclidean covers, ambient-dimension reduction via projection
onto the $2n$-dimensional sample subspace, Theorem 1 (``),
Corollary 3 (``), and the Section 3 linear metric-learning bound
(``).

## Source correspondence

- Theorem 1 (``): `rademacherComplexity_spectralColL2L1Ball_le`,
  `rademacherComplexity_spectralColL2L1Ball_le_min_dim`.
- Corollary 3 (``):
  `rademacherComplexity_boundedAmplificationBall_le_sqrt`.
- Section 3 (``):
  `rademacherComplexity_linear_le_frobenius_mul_transpose`.

## Formalization Notes

In Section 3, Eq. `` (`main.tex`, lines 220--223), the linear baseline is
displayed without the numerical factor $4$ arising from $\|x_i - x'_i\|_2^2 \le 4 b^2$ under
$\|x_i\|_2, \|x'_i\|_2 \le b$; `rademacherComplexity_linear_le_frobenius_mul_transpose` proves the
sharp bound with factor $4$, and `counterexample_linear_bound_const_one` in
`Papers/arxiv_2102_03802/Errata.lean` (`README.md#formalization-notes`) exhibits an explicit
witness exceeding constant $1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2102_03802

private lemma le_of_sq_le_sq_nonneg' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a]

/-! ### Dyadic Chaining from Euclidean Covering Bounds -/

section DyadicEuclideanChaining

private lemma inner_rademacher_eucl_le {n : ℕ} (ε : Fin n → ℤˣ)
    (v : EuclideanSpace ℝ (Fin n)) :
    |∑ i : Fin n, ((ε i : ℤ) : ℝ) * v.ofLp i| ≤ Real.sqrt n * ‖v‖ := by
  let svec : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ ((ε i : ℤ) : ℝ)
  have hsvec_norm : ‖svec‖ = Real.sqrt n := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg n)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hpt : ∀ i : Fin n, ‖svec.ofLp i‖ ^ 2 = 1 := fun i ↦ by
      rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [svec, hε]
    simp only [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hinner : ⟪svec, v⟫ = ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v.ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    change v.ofLp i * ((ε i : ℤ) : ℝ) = ((ε i : ℤ) : ℝ) * v.ofLp i
    ring
  rw [← hinner, ← hsvec_norm]
  exact abs_real_inner_le_norm svec v

private lemma univ_pi_units_expect_eq {n : ℕ} (d₁ d₂ : DecidableEq (Fin n))
    (f : (Fin n → ℤˣ) → ℝ) :
    (@Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) d₁ _ _)).expect f =
    (@Finset.univ (Fin n → ℤˣ) (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) d₂ _ _)).expect f := by
  congr!

/-- Finite dyadic chaining bound from Euclidean internal covering bounds on a set
$T \subseteq \mathbb{R}^n$: if every $v \in T$ satisfies $\|v\|_2 \le B_0 \sqrt{n}$ and for
every $\eta > 0$ there is a nonempty internal Euclidean $\eta$-cover of $T$ with
$\log |\mathcal{N}| \le C_{\mathrm{cov}} n / \eta^2$, then for every nonempty finite subset
$S \subseteq T$ and any $\delta > 0$,
$\frac{1}{n}\mathbb{E}\sup_{v \in S} \sum_i \varepsilon_i v_i \le
\delta + \frac{12 \sqrt{C_{\mathrm{cov}}}}{\sqrt{n}} \log(4 B_0 / \delta + 2)$. -/
theorem expect_sup'_finset_le_dudley_of_euclCover {n : ℕ} (hn : 0 < n)
    {T : Set (Fin n → ℝ)} {B₀ Ccov δ : ℝ} (hB₀ : 0 ≤ B₀) (hCcov : 0 ≤ Ccov) (hδ : 0 < δ)
    (hbound : ∀ v ∈ T,
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤ B₀ * Real.sqrt n)
    (hcov : ∀ η > 0, ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin n)),
      𝒩.Nonempty ∧
      (∀ c ∈ 𝒩, c.ofLp ∈ T) ∧
      Metric.IsCover (Real.toNNReal η)
        ((fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm v) '' T) (𝒩 : Set _) ∧
      Real.log (𝒩.card : ℝ) ≤ Ccov * n / η ^ 2)
    {S : Finset (Fin n → ℝ)} (hS : S.Nonempty) (hST : (S : Set (Fin n → ℝ)) ⊆ T) :
    (let _ := Classical.decEq (Fin n)
    𝔼 ε : Fin n → ℤˣ, S.sup' hS fun v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) ≤
      δ + (12 * Real.sqrt Ccov / Real.sqrt n) * Real.log (4 * B₀ / δ + 2) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_ge2 : (2 : ℝ) ≤ 4 * B₀ / δ + 2 := by
    have hnn : 0 ≤ 4 * B₀ / δ := div_nonneg (mul_nonneg (by norm_num) hB₀) hδ.le
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * B₀ / δ + 2) := Real.log_nonneg (by linarith)
  by_cases hB₀0 : B₀ = 0
  · have hzero : ∀ v ∈ S, ∀ i : Fin n, v i = 0 := fun v hv i ↦ by
      have hn0 : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤ 0 :=
        (hbound v (hST hv)).trans_eq (by simp [hB₀0])
      have hv0 : (EuclideanSpace.equiv (Fin n) ℝ).symm v = 0 := norm_le_zero_iff.mp hn0
      exact congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp i) hv0
    have hsup0 : ∀ ε : Fin n → ℤˣ,
        (S.sup' hS fun v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) = 0 := fun ε ↦ by
      refine le_antisymm (Finset.sup'_le hS _ fun v hv ↦ by simp [hzero v hv]) ?_
      rcases hS with ⟨v₀, hv₀⟩
      exact (Finset.le_sup' _ hv₀).trans_eq' (by simp [hzero v₀ hv₀])
    dsimp only
    rw [univ_pi_units_expect_eq _ (inferInstance : DecidableEq (Fin n))]
    simp only [hsup0, Finset.expect_const_zero]
    positivity
  have hB₀_pos : 0 < B₀ := lt_of_le_of_ne hB₀ (Ne.symm hB₀0)
  by_cases hsmall : B₀ ≤ δ
  · have hstep : ∀ ε : Fin n → ℤˣ,
        (S.sup' hS fun v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) ≤ δ := fun ε ↦ by
      refine Finset.sup'_le hS _ fun v hv ↦ ?_
      have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i ≤
          (n : ℝ)⁻¹ * (Real.sqrt n * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (inner_rademacher_eucl_le ε _)) (inv_nonneg.mpr hn_pos.le)
      have h2 : (n : ℝ)⁻¹ * (Real.sqrt n * (B₀ * Real.sqrt n)) = B₀ := by
        calc (n : ℝ)⁻¹ * (Real.sqrt n * (B₀ * Real.sqrt n))
            = (n : ℝ)⁻¹ * (Real.sqrt n * Real.sqrt n) * B₀ := by ring
          _ = (n : ℝ)⁻¹ * n * B₀ := by rw [Real.mul_self_sqrt hn_pos.le]
          _ = 1 * B₀ := by rw [inv_mul_cancel₀ hn_pos.ne']
          _ = B₀ := one_mul B₀
      exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound v (hST hv))
        hsqrt_pos.le) (inv_nonneg.mpr hn_pos.le)).trans (h2.trans_le hsmall))
    dsimp only
    rw [univ_pi_units_expect_eq _ (inferInstance : DecidableEq (Fin n))]
    exact (Finset.expect_le Finset.univ_nonempty fun ε _ ↦ hstep ε).trans
      (le_add_of_nonneg_right (by positivity))
  have hδ_lt_B₀ : δ < B₀ := lt_of_not_ge hsmall
  let M : ℝ := 4 * B₀
  have hM_pos : 0 < M := by positivity
  obtain ⟨K, hK_lt, hK_ge⟩ : ∃ K : ℕ, δ < M / 2 ^ K ∧ M / 2 ^ (K + 1) ≤ δ := by
    have hpow : Tendsto (fun m : ℕ ↦ M * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul M
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hpow δ hδ
    have hex : ∃ m : ℕ, M / 2 ^ m ≤ δ := by
      refine ⟨m₀, ?_⟩
      have hm_dist : |M * (1 / 2 : ℝ) ^ m₀| < δ := by
        simpa [Real.dist_eq, sub_zero] using hm₀ m₀ le_rfl
      have hrew : M / (2 : ℝ) ^ m₀ = M * (1 / 2 : ℝ) ^ m₀ := by rw [one_div, inv_pow]; ring
      linarith [(abs_lt.mp hm_dist).2]
    have hK_pos : 0 < Nat.find hex := by
      by_contra h0
      have hz : Nat.find hex = 0 := Nat.le_zero.mp (not_lt.mp h0)
      have hfind := Nat.find_spec hex
      rw [hz, pow_zero, div_one] at hfind
      linarith
    have hprev := not_le.mp (Nat.find_min hex (Nat.sub_lt hK_pos zero_lt_one))
    exact ⟨Nat.find hex - 1, hprev, by
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
      exact Nat.find_spec hex⟩
  let r : ℕ → ℝ := fun j ↦ (M / 2 ^ (j + 1)) * Real.sqrt n
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by dsimp [r]; positivity
  rcases hS with ⟨v₀, hv₀⟩
  have hS_ne : S.Nonempty := ⟨v₀, hv₀⟩
  have hex_cov : ∀ j : ℕ, ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin n)),
      ∃ proj : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n),
        𝒩.Nonempty ∧
        (∀ c ∈ 𝒩, c.ofLp ∈ T) ∧
        (j = 0 → 𝒩 = {(EuclideanSpace.equiv (Fin n) ℝ).symm v₀} ∧
          ∀ v, proj v = (EuclideanSpace.equiv (Fin n) ℝ).symm v₀) ∧
        (0 < j → Real.log (𝒩.card : ℝ) ≤ Ccov * n / (r j) ^ 2 ∧
          ∀ v ∈ S, proj v ∈ 𝒩 ∧ dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj v) ≤ r j) ∧
        (∀ v ∈ S, proj v ∈ 𝒩 ∧ dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj v) ≤ r j) := by
    intro j
    cases j with
    | zero =>
      let c₀ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v₀
      refine ⟨{c₀}, fun _ ↦ c₀, Finset.singleton_nonempty c₀, ?_, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩,
        fun h ↦ False.elim (lt_irrefl 0 h), fun v hv ↦ ⟨Finset.mem_singleton_self c₀, ?_⟩⟩
      · intro c hc
        rw [Finset.mem_singleton.mp hc]
        exact hST hv₀
      · rw [dist_eq_norm]
        have hr0 : r 0 = B₀ * Real.sqrt n + B₀ * Real.sqrt n := by
          dsimp [r, M]
          rw [pow_one]
          ring
        rw [hr0]
        calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v - c₀‖
            ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ + ‖c₀‖ := norm_sub_le _ _
          _ ≤ B₀ * Real.sqrt n + B₀ * Real.sqrt n :=
              add_le_add (hbound v (hST hv)) (hbound v₀ (hST hv₀))
    | succ m =>
      obtain ⟨𝒩, h𝒩_ne, h𝒩_T, h𝒩_cov, h𝒩_log⟩ := hcov (r (m + 1)) (hr_pos (m + 1))
      have hex_proj : ∀ v, ∃ c : EuclideanSpace ℝ (Fin n),
          v ∈ S → c ∈ 𝒩 ∧ dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) c ≤ r (m + 1) := by
        intro v
        by_cases hv : v ∈ S
        · have hy : (EuclideanSpace.equiv (Fin n) ℝ).symm v ∈
              ((fun u ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm u) '' T) := ⟨v, hST hv, rfl⟩
          obtain ⟨c, hc, hball⟩ := Set.mem_iUnion₂.mp (h𝒩_cov.subset_iUnion_closedBall hy)
          have hdist : dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) c ≤ r (m + 1) := by
            rw [Metric.mem_closedBall, ← coe_nndist] at hball
            exact hball.trans_eq (Real.coe_toNNReal (r (m + 1)) (hr_pos (m + 1)).le)
          exact ⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc, hdist⟩⟩
        · obtain ⟨c₁, hc₁⟩ := h𝒩_ne
          exact ⟨c₁, fun h ↦ False.elim (hv h)⟩
      choose proj hproj using hex_proj
      exact ⟨𝒩, proj, h𝒩_ne, h𝒩_T, fun h ↦ False.elim (Nat.succ_ne_zero m h),
        fun _ ↦ ⟨h𝒩_log, fun v hv ↦ hproj v hv⟩, fun v hv ↦ hproj v hv⟩
  choose 𝒩 proj h𝒩_ne _ h𝒩_zero h𝒩_succ hproj_all using hex_cov
  let rad : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ :=
    fun ε u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i
  have htel : ∀ v ∈ S, ∀ ε : Fin n → ℤˣ,
      rad ε v =
        rad ε (fun i ↦ v i - (proj K v).ofLp i) +
        (∑ j ∈ Finset.Icc 1 K,
          rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) +
        rad ε (fun i ↦ (proj 0 v).ofLp i) := by
    intro v _ ε
    have hrad_sub : ∀ u w : Fin n → ℝ, rad ε (fun i ↦ u i - w i) = rad ε u - rad ε w :=
      fun u w ↦ by
        simp only [rad, mul_sub, Finset.sum_sub_distrib]
    have hsum : (∑ j ∈ Finset.Icc 1 K,
          rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) =
        rad ε (fun i ↦ (proj K v).ofLp i) - rad ε (fun i ↦ (proj 0 v).ofLp i) := by
      have hbij : (∑ j ∈ Finset.Icc 1 K,
            rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) =
          ∑ j ∈ Finset.range K, (rad ε (fun i ↦ (proj (j + 1) v).ofLp i) -
            rad ε (fun i ↦ (proj j v).ofLp i)) :=
        Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun m hm ↦ ⟨m + 1,
            Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
          (fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            rw [show j - 1 + 1 = j by omega, hrad_sub])
      rw [hbij, Finset.sum_range_sub (fun j ↦ rad ε fun i ↦ (proj j v).ofLp i) K]
    rw [hrad_sub, hsum]
    ring
  have hstep_K : ∀ v ∈ S, ∀ ε : Fin n → ℤˣ,
      rad ε (fun i ↦ v i - (proj K v).ofLp i) ≤ δ := by
    intro v hv ε
    have hv_dist : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v - proj K v‖ ≤ r K := by
      rw [← dist_eq_norm]
      exact (hproj_all K v hv).2
    have hrK_le : r K ≤ δ * Real.sqrt n := by
      dsimp [r]
      exact mul_le_mul_of_nonneg_right hK_ge hsqrt_pos.le
    have hrad_eucl : rad ε (fun i ↦ v i - (proj K v).ofLp i) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
          ((EuclideanSpace.equiv (Fin n) ℝ).symm v - proj K v).ofLp i := rfl
    have h1 : rad ε (fun i ↦ v i - (proj K v).ofLp i) ≤
        (n : ℝ)⁻¹ * (Real.sqrt n * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v - proj K v‖) := by
      rw [hrad_eucl]
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (inner_rademacher_eucl_le ε _)) (inv_nonneg.mpr hn_pos.le)
    calc rad ε (fun i ↦ v i - (proj K v).ofLp i)
        ≤ (n : ℝ)⁻¹ * (Real.sqrt n * r K) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_dist hsqrt_pos.le)
            (inv_nonneg.mpr hn_pos.le))
      _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n * (δ * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrK_le hsqrt_pos.le)
            (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (Real.sqrt n * Real.sqrt n) * δ := by ring
      _ = (n : ℝ)⁻¹ * n * δ := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = δ := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hzero_exp : 𝔼 ε : Fin n → ℤˣ, rad ε (fun i ↦ (proj 0 v₀).ofLp i) = 0 := by
    let u₀ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v₀
    have hconst : ∀ v : Fin n → ℝ, (fun i ↦ (proj 0 v).ofLp i) = u₀.ofLp := fun v ↦ by
      rw [(h𝒩_zero 0 rfl).2 v]
    have hneg : ∀ ε : Fin n → ℤˣ, rad ε u₀.ofLp = -rad (-ε) u₀.ofLp := fun ε ↦ by
      dsimp only [rad]
      have hsum_neg : (∑ i : Fin n, ((((-ε) i : ℤˣ) : ℤ) : ℝ) * u₀.ofLp i) =
          -(∑ i : Fin n, ((ε i : ℤ) : ℝ) * u₀.ofLp i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [hε]
      rw [hsum_neg, mul_neg, neg_neg]
    have hlin : (𝔼 ε : Fin n → ℤˣ, rad ε u₀.ofLp) = -𝔼 ε : Fin n → ℤˣ, rad ε u₀.ofLp := by
      rw [← Finset.expect_neg_distrib]
      exact Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ hneg
    have heq : (fun ε : Fin n → ℤˣ ↦ rad ε fun i ↦ (proj 0 v₀).ofLp i) =
        fun ε : Fin n → ℤˣ ↦ rad ε u₀.ofLp := by
      ext ε; simp only [hconst v₀]
    rw [heq]
    linarith
  have hpt_sup : ∀ ε : Fin n → ℤˣ,
      S.sup' hS_ne (fun v ↦ rad ε v) ≤
        δ + (∑ j ∈ Finset.Icc 1 K,
          S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) +
        rad ε (fun i ↦ (proj 0 v₀).ofLp i) := by
    intro ε
    refine Finset.sup'_le hS_ne _ fun v hv ↦ ?_
    rw [htel v hv ε]
    have hproj0v : (fun i ↦ (proj 0 v).ofLp i) = fun i ↦ (proj 0 v₀).ofLp i := by
      rw [(h𝒩_zero 0 rfl).2 v, (h𝒩_zero 0 rfl).2 v₀]
    rw [hproj0v]
    refine add_le_add (add_le_add (hstep_K v hv ε) (Finset.sum_le_sum fun j _ ↦ ?_)) le_rfl
    exact Finset.le_sup' (fun w ↦ rad ε fun i ↦ (proj j w).ofLp i - (proj (j - 1) w).ofLp i) hv
  have hexp_sup : (𝔼 ε : Fin n → ℤˣ, S.sup' hS_ne fun v ↦ rad ε v) ≤
      δ + ∑ j ∈ Finset.Icc 1 K,
        𝔼 ε : Fin n → ℤˣ,
          S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i) := by
    have h1 := Finset.expect_le_expect fun ε (_ : ε ∈ Finset.univ) ↦ hpt_sup ε
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty δ, Finset.expect_sum_comm, hzero_exp, add_zero]
      at h1
    exact h1
  have hstep_j : ∀ j ∈ Finset.Icc 1 K,
      (𝔼 ε : Fin n → ℤˣ,
          S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) ≤
        (6 * Real.sqrt Ccov) / Real.sqrt n := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    let P : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      S.image fun v ↦ (proj j v, proj (j - 1) v)
    have hP_ne : P.Nonempty := hS_ne.image _
    let A : Finset (Fin n → ℝ) := P.image fun p i ↦ p.1.ofLp i - p.2.ofLp i
    have hA_ne : A.Nonempty := hP_ne.image _
    have hsup_le : ∀ ε : Fin n → ℤˣ,
        (S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) ≤
          (n : ℝ)⁻¹ * (A.sup' hA_ne fun a ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i) := by
      intro ε
      have hmul : (n : ℝ)⁻¹ * (A.sup' hA_ne fun a ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i) =
          A.sup' hA_ne fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i := by
        simpa using Finset.mul₀_sup' (inv_nonneg.mpr hn_pos.le)
          (fun a ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i) A hA_ne
      rw [hmul]
      refine Finset.sup'_le hS_ne _ fun v hv ↦ ?_
      refine Finset.le_sup' (s := A) (fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i) ?_
      exact Finset.mem_image.mpr ⟨(proj j v, proj (j - 1) v),
        Finset.mem_image_of_mem _ hv, rfl⟩
    have hR : ∀ a ∈ A, √(∑ i : Fin n, a i ^ 2) ≤ 3 * r j := fun a ha ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      have hsq : √(∑ i : Fin n, ((proj j v).ofLp i - (proj (j - 1) v).ofLp i) ^ 2) =
          dist (proj j v) (proj (j - 1) v) := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      rw [hsq]
      have hd1 : dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj j v) ≤ r j :=
        (hproj_all j v hv).2
      have hd2 : dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj (j - 1) v) ≤ r (j - 1) :=
        (hproj_all (j - 1) v hv).2
      have hscale : r (j - 1) = 2 * r j := by
        dsimp [r]
        have heq : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
        rw [heq, pow_succ]
        ring
      calc dist (proj j v) (proj (j - 1) v)
          ≤ dist (proj j v) ((EuclideanSpace.equiv (Fin n) ℝ).symm v) +
              dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj (j - 1) v) := dist_triangle ..
        _ = dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj j v) +
              dist ((EuclideanSpace.equiv (Fin n) ℝ).symm v) (proj (j - 1) v) := by rw [dist_comm]
        _ ≤ r j + r (j - 1) := add_le_add hd1 hd2
        _ = 3 * r j := by rw [hscale]; ring
    have hmass := ProbabilityTheory.expect_sup'_sum_rademacher_le hA_ne (R := 3 * r j)
      (by positivity) hR
    have hP_sub : P ⊆ 𝒩 j ×ˢ 𝒩 (j - 1) := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(hproj_all j v hv).1, (hproj_all (j - 1) v hv).1⟩
    have hcard_le : (A.card : ℝ) ≤ ((𝒩 j).card : ℝ) * ((𝒩 (j - 1)).card : ℝ) := by
      have hc : A.card ≤ (𝒩 j).card * (𝒩 (j - 1)).card :=
        Finset.card_image_le.trans
          ((Finset.card_le_card hP_sub).trans_eq (Finset.card_product (𝒩 j) (𝒩 (j - 1))))
      exact_mod_cast hc
    have hlog_j : Real.log ((𝒩 j).card : ℝ) ≤ Ccov * n / (r j) ^ 2 := (h𝒩_succ j hj_pos).1
    have hlog_prev : Real.log ((𝒩 (j - 1)).card : ℝ) ≤ Ccov * n / (r j) ^ 2 := by
      cases hj1 : j - 1 with
      | zero =>
        rw [(h𝒩_zero 0 rfl).1]
        simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]
        exact div_nonneg (mul_nonneg hCcov hn_pos.le) (sq_nonneg _)
      | succ m =>
        have hm_pos : 0 < m + 1 := Nat.succ_pos m
        have hprev_bd := (h𝒩_succ (m + 1) hm_pos).1
        have hle_r : r (m + 1) = 2 * r j := by
          dsimp [r]
          rw [← hj1, show j - 1 + 1 = j by omega, pow_succ]
          ring
        refine hprev_bd.trans ?_
        rw [hle_r]
        have hrj_nn : 0 ≤ r j := (hr_pos j).le
        have hr_sq_le : (r j) ^ 2 ≤ (2 * r j) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (mul_nonneg hCcov hn_pos.le) (sq_pos_of_pos (hr_pos j))
          hr_sq_le
    have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
    have hNj_pos : (0 : ℝ) < (𝒩 j).card := Nat.cast_pos.mpr (h𝒩_ne j).card_pos
    have hNprev_pos : (0 : ℝ) < (𝒩 (j - 1)).card := Nat.cast_pos.mpr (h𝒩_ne (j - 1)).card_pos
    have hlog_A : Real.log (A.card : ℝ) ≤ 2 * (Ccov * n / (r j) ^ 2) := by
      calc Real.log (A.card : ℝ)
          ≤ Real.log (((𝒩 j).card : ℝ) * ((𝒩 (j - 1)).card : ℝ)) :=
            Real.log_le_log hA_pos hcard_le
        _ = Real.log ((𝒩 j).card : ℝ) + Real.log ((𝒩 (j - 1)).card : ℝ) :=
            Real.log_mul hNj_pos.ne' hNprev_pos.ne'
        _ ≤ Ccov * n / (r j) ^ 2 + Ccov * n / (r j) ^ 2 := add_le_add hlog_j hlog_prev
        _ = 2 * (Ccov * n / (r j) ^ 2) := by ring
    have hrj_pos : 0 < r j := hr_pos j
    have hrad_j : (n : ℝ)⁻¹ * (3 * r j * √(2 * Real.log (A.card : ℝ))) ≤
        (6 * Real.sqrt Ccov) / Real.sqrt n := by
      have hsq : √(2 * Real.log (A.card : ℝ)) ≤ 2 * Real.sqrt Ccov * Real.sqrt n / r j := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hCcov, Real.sq_sqrt hn_pos.le]
        calc 2 * Real.log (A.card : ℝ)
            ≤ 2 * (2 * (Ccov * n / (r j) ^ 2)) := mul_le_mul_of_nonneg_left hlog_A zero_le_two
          _ = 2 ^ 2 * Ccov * n / (r j) ^ 2 := by ring
      calc (n : ℝ)⁻¹ * (3 * r j * √(2 * Real.log (A.card : ℝ)))
          ≤ (n : ℝ)⁻¹ * (3 * r j * (2 * Real.sqrt Ccov * Real.sqrt n / r j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
              (inv_nonneg.mpr hn_pos.le)
        _ = 6 * Real.sqrt Ccov * ((n : ℝ)⁻¹ * Real.sqrt n) * (r j / r j) := by ring
        _ = 6 * Real.sqrt Ccov * ((n : ℝ)⁻¹ * Real.sqrt n) * 1 := by rw [div_self hrj_pos.ne']
        _ = (6 * Real.sqrt Ccov) / Real.sqrt n := by
            rw [mul_one, show (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ from by
              field_simp; exact Real.sq_sqrt hn_pos.le]
            ring
    calc (𝔼 ε : Fin n → ℤˣ,
            S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i))
        ≤ (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
            A.sup' hA_ne fun a ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i := by
          rw [Finset.mul_expect]
          exact Finset.expect_le_expect fun ε _ ↦ hsup_le ε
      _ ≤ (n : ℝ)⁻¹ * (3 * r j * √(2 * Real.log (A.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hn_pos.le)
      _ ≤ (6 * Real.sqrt Ccov) / Real.sqrt n := hrad_j
  have hK_pow_lt : (2 : ℝ) ^ K < 4 * B₀ / δ := by
    rw [lt_div_iff₀ hδ]
    have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ K)).mp hK_lt
    dsimp [M] at hlt'
    linarith
  have hK_log : (K : ℝ) ≤ 2 * Real.log (4 * B₀ / δ + 2) := by
    have h1 : (K : ℝ) * Real.log 2 < Real.log (4 * B₀ / δ) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hK_pow_lt
    have h2 : Real.log (4 * B₀ / δ) ≤ Real.log (4 * B₀ / δ + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hK_half : (K : ℝ) * (1 / 2 : ℝ) ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg K)
    linarith
  have hsum_steps :
      (∑ j ∈ Finset.Icc 1 K,
        𝔼 ε : Fin n → ℤˣ,
          S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i)) ≤
        (12 * Real.sqrt Ccov / Real.sqrt n) * Real.log (4 * B₀ / δ + 2) := by
    calc (∑ j ∈ Finset.Icc 1 K,
            𝔼 ε : Fin n → ℤˣ,
              S.sup' hS_ne fun v ↦ rad ε (fun i ↦ (proj j v).ofLp i - (proj (j - 1) v).ofLp i))
        ≤ ∑ _j ∈ Finset.Icc 1 K, (6 * Real.sqrt Ccov) / Real.sqrt n := Finset.sum_le_sum hstep_j
      _ = (K : ℝ) * ((6 * Real.sqrt Ccov) / Real.sqrt n) := by
          simp [Nat.card_Icc, Finset.sum_const]
      _ ≤ (2 * Real.log (4 * B₀ / δ + 2)) * ((6 * Real.sqrt Ccov) / Real.sqrt n) :=
          mul_le_mul_of_nonneg_right hK_log (by positivity)
      _ = (12 * Real.sqrt Ccov / Real.sqrt n) * Real.log (4 * B₀ / δ + 2) := by ring
  dsimp only
  rw [univ_pi_units_expect_eq _ (inferInstance : DecidableEq (Fin n))]
  exact hexp_sup.trans (add_le_add le_rfl hsum_steps)

/-- Infinite-set dyadic Dudley chaining bound from Euclidean internal covering bounds on a nonempty
set $T \subseteq \mathbb{R}^n$:
$\mathfrak{R}(T) \le \delta +
\frac{12 \sqrt{C_{\mathrm{cov}}}}{\sqrt{n}} \log(4 B_0 / \delta + 2)$. -/
theorem rademacherComplexity_le_dudley_of_euclCover {n : ℕ} (hn : 0 < n)
    {T : Set (Fin n → ℝ)} (hT : T.Nonempty) {B₀ Ccov δ : ℝ} (hB₀ : 0 ≤ B₀) (hCcov : 0 ≤ Ccov)
    (hδ : 0 < δ)
    (hbound : ∀ v ∈ T, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤ B₀ * Real.sqrt n)
    (hcov : ∀ η > 0, ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin n)),
      𝒩.Nonempty ∧
      (∀ c ∈ 𝒩, c.ofLp ∈ T) ∧
      Metric.IsCover (Real.toNNReal η)
        ((fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm v) '' T) (𝒩 : Set _) ∧
      Real.log (𝒩.card : ℝ) ≤ Ccov * n / η ^ 2) :
    ProbabilityTheory.rademacherComplexity T ≤
      δ + (12 * Real.sqrt Ccov / Real.sqrt n) * Real.log (4 * B₀ / δ + 2) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let rad : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ :=
    fun ε v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i
  have hpt_rad_le : ∀ ε : Fin n → ℤˣ, ∀ v ∈ T, rad ε v ≤ B₀ := fun ε v hv ↦ by
    have h1 : rad ε v ≤ (n : ℝ)⁻¹ * (Real.sqrt n * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖) :=
      mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (inner_rademacher_eucl_le ε _)) (inv_nonneg.mpr hn_pos.le)
    have h2 : (n : ℝ)⁻¹ * (Real.sqrt n * (B₀ * Real.sqrt n)) = B₀ := by
      calc (n : ℝ)⁻¹ * (Real.sqrt n * (B₀ * Real.sqrt n))
          = (n : ℝ)⁻¹ * (Real.sqrt n * Real.sqrt n) * B₀ := by ring
        _ = (n : ℝ)⁻¹ * n * B₀ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = B₀ := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
    exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound v hv)
      hsqrt_pos.le) (inv_nonneg.mpr hn_pos.le)).trans_eq h2)
  have hbdd : ∀ ε : Fin n → ℤˣ, BddAbove ((fun v ↦ rad ε v) '' T) := fun ε ↦
    ⟨B₀, fun _ ⟨v, hv, h⟩ ↦ h ▸ hpt_rad_le ε v hv⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin n → ℤˣ, ∃ v ∈ T, sSup ((fun w ↦ rad ε w) '' T) - η < rad ε v :=
    fun ε ↦ by
      obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hT.image _) (sub_lt_self _ hη)
      exact ⟨v, hv, hlt⟩
  choose v hv_mem hv_lt using hex
  let S : Finset (Fin n → ℝ) := Finset.univ.image v
  have hS : S.Nonempty := Finset.univ_nonempty.image v
  have hST : (S : Set (Fin n → ℝ)) ⊆ T := by
    intro w hw
    obtain ⟨δ', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact hv_mem δ'
  have hlhs : ProbabilityTheory.rademacherComplexity T - η ≤
      𝔼 ε : Fin n → ℤˣ, S.sup' hS fun w ↦ rad ε w := by
    rw [ProbabilityTheory.rademacherComplexity_def, Fintype.card_fin]
    rw [univ_pi_units_expect_eq (Classical.decEq (Fin n)) (inferInstance : DecidableEq (Fin n))]
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    exact (hv_lt ε).le.trans (Finset.le_sup' (fun w ↦ rad ε w)
      (Finset.mem_image_of_mem v (Finset.mem_univ ε)))
  have hdud := expect_sup'_finset_le_dudley_of_euclCover hn hB₀ hCcov hδ hbound hcov hS hST
  dsimp only at hdud
  rw [univ_pi_units_expect_eq _ (inferInstance : DecidableEq (Fin n))] at hdud
  exact sub_le_iff_le_add.mp (hlhs.trans hdud)

end DyadicEuclideanChaining

/-! ### Sparse Regime Rademacher Bounds (Theorem 1 & Corollary 3) -/

section SparseBounds

private lemma sampleDistanceVectors_spectralColL2L1Ball_nonempty {n d k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')).Nonempty := by
  refine (sampleDistanceVectors_nonempty_iff X X' ϕ _).mpr ⟨0, ?_⟩
  rw [mem_spectralColL2L1Ball_iff]
  simp [ha, ha']

private lemma eucl_sampleDistanceVectors_norm_le {n d k : ℕ} (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ)
    {b : ℝ} (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a a' : ℝ} (v : Fin n → ℝ)
    (hv : v ∈ sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤ (4 * b ^ 2 * a' ^ 2 * L ^ 2 / k) * Real.sqrt n := by
  obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hA_op : Matrix.spectralNorm A ≤ a' := (mem_spectralColL2L1Ball_iff.mp hA).2
  have ha' : 0 ≤ a' := (Matrix.spectralNorm_nonneg A).trans hA_op
  let B₀ : ℝ := 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k
  have hB₀ : 0 ≤ B₀ := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB₀ (Real.sqrt_nonneg n))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcoord : ∀ i : Fin n,
      ‖((EuclideanSpace.equiv (Fin n) ℝ).symm
        fun r ↦ inducedDistance ϕ A (rowVec X r) (rowVec X' r)).ofLp i‖ ^ 2 ≤ B₀ ^ 2 := fun i ↦ by
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX i)
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX' i)
    have hdiff : ‖singleLayerEmbedding ϕ A (rowVec X i) - singleLayerEmbedding ϕ A (rowVec X' i)‖ ≤
        2 * (b * a' * L) := (norm_sub_le _ _).trans (by linarith)
    have hind : inducedDistance ϕ A (rowVec X i) (rowVec X' i) ≤ B₀ := by
      rw [inducedDistance_def, normalizedSqDist_def]
      calc (k : ℝ)⁻¹ * ‖singleLayerEmbedding ϕ A (rowVec X i) -
            singleLayerEmbedding ϕ A (rowVec X' i)‖ ^ 2
          ≤ (k : ℝ)⁻¹ * (2 * (b * a' * L)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
              (inv_nonneg.mpr hk_pos.le)
        _ = B₀ := by dsimp [B₀]; ring
    have hind_nn : 0 ≤ inducedDistance ϕ A (rowVec X i) (rowVec X' i) :=
      inducedDistance_nonneg ϕ A (rowVec X i) (rowVec X' i)
    change |inducedDistance ϕ A (rowVec X i) (rowVec X' i)| ^ 2 ≤ B₀ ^ 2
    rw [abs_of_nonneg hind_nn]
    exact pow_le_pow_left₀ hind_nn hind 2
  calc ∑ i : Fin n, ‖((EuclideanSpace.equiv (Fin n) ℝ).symm
          fun r ↦ inducedDistance ϕ A (rowVec X r) (rowVec X' r)).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin n, B₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = B₀ ^ 2 * n := by simp [mul_comm]

/-- Sparse-regime Rademacher complexity bound:
$\mathfrak{R}(\mathcal{F}_{X,X',k}(\mathcal{J}_{a,a'}^k)) \le \frac{1}{n} +
768 \sqrt{\log(2dk)} \frac{a a' b^2 L^2}{k \sqrt{n}}
\log(16 n b^2 a'^2 L^2 / k + 2)$. -/
theorem rademacherComplexity_spectralColL2L1Ball_le {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (2 * d * k)) * (a * a' * b ^ 2 * L ^ 2) /
          (k * Real.sqrt n)) *
        Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2dk_ge2 : 2 ≤ 2 * d * k := by nlinarith
  have hlog2dk_nn : 0 ≤ Real.log (2 * d * k) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d * k))
  let B₀ : ℝ := 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k
  let Ccov : ℝ := 4096 * (a ^ 2 * a' ^ 2 * b ^ 4 * L ^ 4 / k ^ 2) * Real.log (2 * d * k)
  have hB₀ : 0 ≤ B₀ := by positivity
  have hCcov : 0 ≤ Ccov := by positivity
  have hdud := rademacherComplexity_le_dudley_of_euclCover hn
    (sampleDistanceVectors_spectralColL2L1Ball_nonempty X X' ϕ ha ha')
    hB₀ hCcov (inv_pos.mpr hn_pos)
    (fun v hv ↦ eucl_sampleDistanceVectors_norm_le hk X X' hX hX' hϕ0 hL hϕlip v hv)
    (fun η hη ↦ by
      obtain ⟨𝒩, h𝒩_ne, h𝒩_sub, h𝒩_cov, h𝒩_log⟩ :=
        exists_finset_cover_sampleDistanceVectors hd hk X X' hb hX hX' hϕ0 hL hϕlip ha ha' hη
      refine ⟨𝒩, h𝒩_ne, ?_, h𝒩_cov, ?_⟩
      · intro c hc
        have hmem : c ∈ euclSampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a') :=
          h𝒩_sub (Finset.mem_coe.mpr hc)
        rcases hmem with ⟨v, hv, hEq⟩
        rwa [← hEq]
      · refine h𝒩_log.trans_eq ?_
        dsimp [Ccov]
        ring)
  have hsqrtCcov : Real.sqrt Ccov =
      64 * (a * a' * b ^ 2 * L ^ 2 / k) * Real.sqrt (Real.log (2 * d * k)) := by
    dsimp [Ccov]
    rw [show 4096 * (a ^ 2 * a' ^ 2 * b ^ 4 * L ^ 4 / k ^ 2) * Real.log (2 * d * k) =
        (64 * (a * a' * b ^ 2 * L ^ 2 / k)) ^ 2 * Real.log (2 * d * k) by ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have harg : 4 * B₀ / (n : ℝ)⁻¹ + 2 = 16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2 := by
    dsimp [B₀]
    rw [div_inv_eq_mul]
    ring
  refine hdud.trans_eq ?_
  rw [hsqrtCcov, harg]
  ring

/-- Sample-subspace reduction (ambient dimension $d \to \min(d, 2n)$): orthogonal projection
onto $\mathrm{span}\{x_1, \dots, x_n, x'_1, \dots, x'_n\}$ realizes every sample distance vector
from $\mathcal{J}_{a,a'}^k$ inside $\mathbb{R}^{m \times k}$ with $m = \min(d, 2n)$ while
preserving the $(2,1)$ and spectral norms and the feature norm bound $b$. -/
theorem exists_subspace_representation_sampleDistanceVectors {n d k : ℕ} (hn : 0 < n)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ}
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b) :
    ∃ m : ℕ, (m ≤ d ∧ m ≤ 2 * n ∧ (0 < m ∨ d = 0)) ∧
      ∃ (Y Y' : Matrix (Fin n) (Fin m) ℝ),
        (∀ i : Fin n, ‖rowVec Y i‖ ≤ b) ∧
        (∀ i : Fin n, ‖rowVec Y' i‖ ≤ b) ∧
        ∀ (ϕ : ℝ → ℝ) {a a' : ℝ}, 0 ≤ a → 0 ≤ a' →
          sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a') ⊆
            sampleDistanceVectors Y Y' ϕ (spectralColL2L1Ball m k a a') := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, ⟨le_rfl, Nat.zero_le _, Or.inr rfl⟩, X, X', hX, hX', fun ϕ {a a'} _ _ ↦ subset_rfl⟩
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  let S_pts : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.image (rowVec X)) ∪ (Finset.univ.image (rowVec X'))
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (S_pts : Set _)
  let m0 : ℕ := Module.finrank ℝ U
  have hm0_le_d : m0 ≤ d := by
    calc m0 = Module.finrank ℝ U := rfl
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le U
      _ = d := finrank_euclideanSpace_fin
  have hm0_le_2n : m0 ≤ 2 * n := by
    have hcard : S_pts.card ≤ 2 * n := by
      calc S_pts.card ≤ (Finset.univ.image (rowVec X)).card +
            (Finset.univ.image (rowVec X')).card := Finset.card_union_le _ _
        _ ≤ n + n := add_le_add
            (Finset.card_image_le.trans_eq (Finset.card_fin n))
            (Finset.card_image_le.trans_eq (Finset.card_fin n))
        _ = 2 * n := by ring
    exact (finrank_span_finset_le_card S_pts).trans hcard
  let m : ℕ := max m0 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right m0 1)
  have hm_le_d : m ≤ d := max_le hm0_le_d hd
  have hm_le_2n : m ≤ 2 * n := max_le hm0_le_2n (by omega)
  let eU : U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m0) := (stdOrthonormalBasis ℝ U).repr
  let inclLM : EuclideanSpace ℝ (Fin m0) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm fun r ↦
        if hr : (r : ℕ) < m0 then v.ofLp ⟨r, hr⟩ else 0
      map_add' := fun u v ↦ by
        ext r
        change (if hr : (r : ℕ) < m0 then u.ofLp ⟨r, hr⟩ + v.ofLp ⟨r, hr⟩ else 0) =
          (if hr : (r : ℕ) < m0 then u.ofLp ⟨r, hr⟩ else 0) +
          (if hr : (r : ℕ) < m0 then v.ofLp ⟨r, hr⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext r
        change (if hr : (r : ℕ) < m0 then c * v.ofLp ⟨r, hr⟩ else 0) =
          c * (if hr : (r : ℕ) < m0 then v.ofLp ⟨r, hr⟩ else 0)
        split_ifs <;> simp }
  let incl : EuclideanSpace ℝ (Fin m0) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearMap := inclLM
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        have hcast : m0 ≤ m := le_max_left m0 1
        let f : Fin m → ℝ := fun r ↦ if hr : (r : ℕ) < m0 then ‖v.ofLp ⟨r, hr⟩‖ ^ 2 else 0
        have hsum_f : (∑ r : Fin m, ‖(inclLM v).ofLp r‖ ^ 2) = ∑ r : Fin m, f r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          change ‖if hr : (r : ℕ) < m0 then v.ofLp ⟨r, hr⟩ else 0‖ ^ 2 = f r
          dsimp [f]
          split_ifs <;> simp
        rw [hsum_f]
        have hm_eq : m0 + (m - m0) = m := Nat.add_sub_of_le hcast
        rw [← (Fin.castOrderIso hm_eq).toEquiv.sum_comp (g := f), Fin.sum_univ_add]
        have hright : ∑ j : Fin (m - m0),
            f ((Fin.castOrderIso hm_eq).toEquiv (Fin.natAdd m0 j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          dsimp [f]
          have hge : ¬ (((Fin.castOrderIso hm_eq).toEquiv (Fin.natAdd m0 j) : ℕ) < m0) := by
            change ¬ (m0 + (j : ℕ) < m0)
            omega
          split_ifs with h1
          · exact False.elim (hge h1)
          · rfl
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [f]
        have hj :
            (((Fin.castOrderIso hm_eq).toEquiv (Fin.castAdd (m - m0) j) : Fin m) : ℕ) < m0 := by
          change (j : ℕ) < m0
          exact j.isLt
        split_ifs with h1
        · rfl
        · exact False.elim (h1 hj) }
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] U := U.orthogonalProjectionOnto
  let mapVec : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    incl.toContinuousLinearMap.comp (eU.toContinuousLinearMap.comp P)
  have hmap_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖mapVec x‖ ≤ ‖x‖ := fun x ↦ by
    dsimp [mapVec]
    rw [incl.norm_map, eU.norm_map]
    exact U.norm_orthogonalProjectionOnto_apply_le x
  have hmap_inner : ∀ x ∈ U, ∀ y : EuclideanSpace ℝ (Fin d),
      ⟪mapVec x, mapVec y⟫ = ⟪x, y⟫ := fun x hx y ↦ by
    dsimp [mapVec]
    rw [incl.inner_map_map, eU.inner_map_map]
    change ⟪(P x : EuclideanSpace ℝ (Fin d)), (P y : EuclideanSpace ℝ (Fin d))⟫ = ⟪x, y⟫
    have hPx : (P x : EuclideanSpace ℝ (Fin d)) = x := by
      rw [← Submodule.starProjection_apply U x]
      exact (Submodule.starProjection_eq_self_iff).mpr hx
    rw [hPx, ← Submodule.starProjection_apply U y]
    have horth : ⟪y - U.starProjection y, x⟫ = 0 := Submodule.starProjection_inner_eq_zero y x hx
    rw [inner_sub_left] at horth
    linarith [real_inner_comm (U.starProjection y) x, real_inner_comm y x]
  let Y : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i r ↦ (mapVec (rowVec X i)).ofLp r
  let Y' : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i r ↦ (mapVec (rowVec X' i)).ofLp r
  have hY_row : ∀ i : Fin n, rowVec Y i = mapVec (rowVec X i) := fun i ↦ by
    ext r; simp [rowVec_apply, Y]
  have hY'_row : ∀ i : Fin n, rowVec Y' i = mapVec (rowVec X' i) := fun i ↦ by
    ext r; simp [rowVec_apply, Y']
  refine ⟨m, ⟨hm_le_d, hm_le_2n, Or.inl hm_pos⟩, Y, Y',
    fun i ↦ by rw [hY_row i]; exact (hmap_norm _).trans (hX i),
    fun i ↦ by rw [hY'_row i]; exact (hmap_norm _).trans (hX' i),
    fun ϕ {a a'} ha ha' v hv ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
  rw [mem_spectralColL2L1Ball_iff] at hA
  let B : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun r j ↦ (mapVec (colVec A j)).ofLp r
  have hB_col : ∀ j : Fin k, colVec B j = mapVec (colVec A j) := fun j ↦ by
    ext r; simp [colVec_apply, B]
  have hB_l1 : B.colL2L1Norm ≤ a := by
    calc B.colL2L1Norm
        = ∑ j : Fin k, B.colL2Norm j := B.colL2L1Norm_eq_sum_colL2Norm
      _ ≤ ∑ j : Fin k, A.colL2Norm j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← norm_colVec_eq_colL2Norm B j, ← norm_colVec_eq_colL2Norm A j, hB_col j]
          exact hmap_norm (colVec A j)
      _ = A.colL2L1Norm := A.colL2L1Norm_eq_sum_colL2Norm.symm
      _ ≤ a := hA.1
  have hB_op : Matrix.spectralNorm B ≤ a' := by
    have hle : Matrix.spectralNorm B ≤ Matrix.spectralNorm A := by
      rw [← Matrix.spectralNorm_transpose B,
        Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)]
      intro u
      have hu_sq : ‖Bᵀ.toEuclideanLin u‖ ^ 2 = ∑ j : Fin k, ⟪colVec B j, u⟫ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        congr 1
        change (Bᵀ *ᵥ u.ofLp) j = _
        rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.transpose_apply, mul_comm]
      have hadj : ∀ (w : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin d)),
          ⟪mapVec z, w⟫ = ⟪z, mapVec.adjoint w⟫ := fun w z ↦ by
        exact (ContinuousLinearMap.adjoint_inner_right mapVec z w).symm
      let u' : EuclideanSpace ℝ (Fin d) := mapVec.adjoint u
      have hu'_norm : ‖u'‖ ≤ ‖u‖ := by
        have hTnorm : ‖mapVec‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound mapVec zero_le_one fun z ↦ ?_
          simpa using hmap_norm z
        calc ‖u'‖ = ‖mapVec.adjoint u‖ := rfl
          _ ≤ ‖mapVec.adjoint‖ * ‖u‖ := mapVec.adjoint.le_opNorm u
          _ = ‖mapVec‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
          _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg u)
          _ = ‖u‖ := one_mul _
      have hAu'_sq : ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (Aᵀ *ᵥ u'.ofLp)‖ ^ 2 =
          ∑ j : Fin k, ⟪colVec A j, u'⟫ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        congr 1
        rw [PiLp.inner_apply]
        change (Aᵀ *ᵥ u'.ofLp) j = _
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.transpose_apply, mul_comm]
      refine le_of_sq_le_sq_nonneg' (mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg u)) ?_
      rw [hu_sq, mul_pow]
      have hinner_eq : ∑ j : Fin k, ⟪colVec B j, u⟫ ^ 2 = ∑ j : Fin k, ⟪colVec A j, u'⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hB_col j, hadj u (colVec A j)]
      rw [hinner_eq, ← hAu'_sq]
      calc ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (Aᵀ *ᵥ u'.ofLp)‖ ^ 2
          ≤ (Matrix.spectralNorm A * ‖u'‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_transpose_mulVec_toLp_le_spectralNorm A u') 2
        _ ≤ (Matrix.spectralNorm A * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg u'))
              (mul_le_mul_of_nonneg_left hu'_norm (Matrix.spectralNorm_nonneg A)) 2
        _ = Matrix.spectralNorm A ^ 2 * ‖u‖ ^ 2 := by ring
    exact hle.trans hA.2
  refine (mem_sampleDistanceVectors_iff _ _ _ _ _).mpr ⟨B, ?_, funext fun i ↦ ?_⟩
  · exact (mem_spectralColL2L1Ball_iff).mpr ⟨hB_l1, hB_op⟩
  · rw [inducedDistance_eq_sum, inducedDistance_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxU : rowVec X i ∈ U := Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hx'U : rowVec X' i ∈ U := Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have h1 : ⟪colVec B j, rowVec Y i⟫ = ⟪colVec A j, rowVec X i⟫ := by
      rw [hB_col j, hY_row i]
      calc ⟪mapVec (colVec A j), mapVec (rowVec X i)⟫
          = ⟪mapVec (rowVec X i), mapVec (colVec A j)⟫ := real_inner_comm _ _
        _ = ⟪rowVec X i, colVec A j⟫ := hmap_inner (rowVec X i) hxU (colVec A j)
        _ = ⟪colVec A j, rowVec X i⟫ := real_inner_comm _ _
    have h2 : ⟪colVec B j, rowVec Y' i⟫ = ⟪colVec A j, rowVec X' i⟫ := by
      rw [hB_col j, hY'_row i]
      calc ⟪mapVec (colVec A j), mapVec (rowVec X' i)⟫
          = ⟪mapVec (rowVec X' i), mapVec (colVec A j)⟫ := real_inner_comm _ _
        _ = ⟪rowVec X' i, colVec A j⟫ := hmap_inner (rowVec X' i) hx'U (colVec A j)
        _ = ⟪colVec A j, rowVec X' i⟫ := real_inner_comm _ _
    rw [h1, h2]

/-- Ambient-dimension-reduced sparse-regime Rademacher complexity bound, replacing $d$ by
$\min(d, 2n)$ via orthogonal projection onto the sample span. -/
theorem rademacherComplexity_spectralColL2L1Ball_le_min_dim {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ) * k)) *
          (a * a' * b ^ 2 * L ^ 2) / (k * Real.sqrt n)) *
        Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2) := by
  obtain ⟨m, ⟨hm_le_d, hm_le_2n, hm_or⟩, Y, Y', hY, hY', hsub⟩ :=
    exists_subspace_representation_sampleDistanceVectors (k := k) hn X X' hX hX'
  have hm_pos : 0 < m := by
    rcases hm_or with h | h
    · exact h
    · exact False.elim (hd.ne' h)
  have hm_le_min : m ≤ min d (2 * n) := le_min hm_le_d hm_le_2n
  have hbdd : ∀ g ∈ sampleDistanceVectors Y Y' ϕ (spectralColL2L1Ball m k a a'),
      ∀ i : Fin n, |g i| ≤ 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k := by
    intro g hg i
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hg
    have hA_op : Matrix.spectralNorm A ≤ a' := (mem_spectralColL2L1Ball_iff.mp hA).2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hY i)
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hY' i)
    have hdiff : ‖singleLayerEmbedding ϕ A (rowVec Y i) -
          singleLayerEmbedding ϕ A (rowVec Y' i)‖ ≤ 2 * (b * a' * L) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [abs_of_nonneg (inducedDistance_nonneg _ _ _ _), inducedDistance_def, normalizedSqDist_def]
    calc (k : ℝ)⁻¹ * ‖singleLayerEmbedding ϕ A (rowVec Y i) -
          singleLayerEmbedding ϕ A (rowVec Y' i)‖ ^ 2
        ≤ (k : ℝ)⁻¹ * (2 * (b * a' * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
            (inv_nonneg.mpr hk_pos.le)
      _ = 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k := by ring
  have hmono : ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) ≤
      ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors Y Y' ϕ (spectralColL2L1Ball m k a a')) := by
    have heqX : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) =
        ProbabilityTheory.empiricalRademacherComplexity
          (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) id := by
      have h := ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) id
      simpa using h.symm
    have heqY : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors Y Y' ϕ (spectralColL2L1Ball m k a a')) =
        ProbabilityTheory.empiricalRademacherComplexity
          (sampleDistanceVectors Y Y' ϕ (spectralColL2L1Ball m k a a')) id := by
      have h := ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
        (sampleDistanceVectors Y Y' ϕ (spectralColL2L1Ball m k a a')) id
      simpa using h.symm
    rw [heqX, heqY]
    exact ProbabilityTheory.empiricalRademacherComplexity_mono (hsub ϕ ha ha')
      ⟨4 * b ^ 2 * a' ^ 2 * L ^ 2 / k, hbdd⟩
  have hY_bd := rademacherComplexity_spectralColL2L1Ball_le hn hm_pos hk Y Y' hb hY hY'
    hϕ0 hL hϕlip ha ha'
  refine hmono.trans (hY_bd.trans ?_)
  have h2mk_pos : (0 : ℝ) < 2 * (m : ℝ) * k := by positivity
  have h2mk_le : (2 * (m : ℝ) * k : ℝ) ≤ 2 * ((min d (2 * n) : ℕ) : ℝ) * k := by
    gcongr
  have hlog_le : Real.log (2 * m * k) ≤ Real.log (2 * (min d (2 * n) : ℕ) * k) :=
    Real.log_le_log h2mk_pos h2mk_le
  have hsqrt_le : Real.sqrt (Real.log (2 * m * k)) ≤
      Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ) * k)) := Real.sqrt_le_sqrt hlog_le
  have hlog_arg_nn : 0 ≤ Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2) := by
    refine Real.log_nonneg ?_
    have hnonneg : 0 ≤ 16 * (n : ℝ) * b ^ 2 * a' ^ 2 * L ^ 2 / k := by positivity
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog2mk_nn : 0 ≤ Real.log (2 * (m : ℝ) * k) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ 2 * (m : ℝ) * k := by
      exact_mod_cast (by nlinarith : 1 ≤ 2 * m * k)
    exact h1
  have hnum_le : 768 * Real.sqrt (Real.log (2 * (m : ℝ) * k)) * (a * a' * b ^ 2 * L ^ 2) /
        ((k : ℝ) * Real.sqrt n) *
        Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2) ≤
      768 * Real.sqrt (Real.log (2 * ((min d (2 * n) : ℕ) : ℝ) * k)) *
        (a * a' * b ^ 2 * L ^ 2) / ((k : ℝ) * Real.sqrt n) *
        Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2) := by
    gcongr
  exact add_le_add le_rfl hnum_le

/-- Bounded-amplification Rademacher complexity bound with $\sqrt{k}$ factor via
$\mathcal{G}_a^k \subseteq \mathcal{J}_{ka, \sqrt{k}a}^k$:
$\mathfrak{R}(\mathcal{F}_{X,X',k}(\mathcal{G}_a^k)) \le \frac{1}{n} +
768 \sqrt{\log(2dk)} \frac{a^2 b^2 \sqrt{k} L^2}{\sqrt{n}}
\log(16 n b^2 a^2 L^2 + 2)$. -/
theorem rademacherComplexity_boundedAmplificationBall_le_sqrt {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (2 * d * k)) * (a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2) /
          Real.sqrt n) *
        Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let a1 : ℝ := (k : ℝ) * a
  let a2 : ℝ := Real.sqrt k * a
  have ha1 : 0 ≤ a1 := mul_nonneg (Nat.cast_nonneg k) ha
  have ha2 : 0 ≤ a2 := mul_nonneg (Real.sqrt_nonneg k) ha
  have hsub : sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a) ⊆
      sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2) := by
    intro v hv
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
    exact (mem_sampleDistanceVectors_iff _ _ _ _ _).mpr
      ⟨A, boundedAmplificationBall_subset_spectralColL2L1Ball hA, rfl⟩
  have hbdd : ∀ g ∈ sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2),
      ∀ i : Fin n, |g i| ≤ 4 * b ^ 2 * a2 ^ 2 * L ^ 2 / k := by
    intro g hg i
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hg
    have hA_op : Matrix.spectralNorm A ≤ a2 := (mem_spectralColL2L1Ball_iff.mp hA).2
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX i)
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX' i)
    have hdiff : ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ≤ 2 * (b * a2 * L) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [abs_of_nonneg (inducedDistance_nonneg _ _ _ _), inducedDistance_def, normalizedSqDist_def]
    calc (k : ℝ)⁻¹ * ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ^ 2
        ≤ (k : ℝ)⁻¹ * (2 * (b * a2 * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
            (inv_nonneg.mpr hk_pos.le)
      _ = 4 * b ^ 2 * a2 ^ 2 * L ^ 2 / k := by ring
  have hmono : ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) := by
    have heq1 : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) =
        ProbabilityTheory.empiricalRademacherComplexity
          (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) id := by
      have h := ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) id
      simpa using h.symm
    have heq2 : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) =
        ProbabilityTheory.empiricalRademacherComplexity
          (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) id := by
      have h := ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
        (sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a1 a2)) id
      simpa using h.symm
    rw [heq1, heq2]
    exact ProbabilityTheory.empiricalRademacherComplexity_mono hsub
      ⟨4 * b ^ 2 * a2 ^ 2 * L ^ 2 / k, hbdd⟩
  have hthm := rademacherComplexity_spectralColL2L1Ball_le hn hd hk X X' hb hX hX'
    hϕ0 hL hϕlip ha1 ha2
  refine hmono.trans (hthm.trans_eq ?_)
  have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have h1 : a1 * a2 * b ^ 2 * L ^ 2 / (k * Real.sqrt n) =
      a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2 / Real.sqrt n := by
    dsimp [a1, a2]
    field_simp
  have h2 : 16 * n * b ^ 2 * a2 ^ 2 * L ^ 2 / k + 2 = 16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2 := by
    dsimp [a2]
    rw [mul_pow, hsqk]
    field_simp
  rw [show 768 * Real.sqrt (Real.log (2 * d * k)) * (a1 * a2 * b ^ 2 * L ^ 2) / (k * Real.sqrt n) =
      768 * Real.sqrt (Real.log (2 * d * k)) * (a1 * a2 * b ^ 2 * L ^ 2 / (k * Real.sqrt n)) by
        ring]
  rw [show 768 * Real.sqrt (Real.log (2 * d * k)) * (a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2) /
      Real.sqrt n =
      768 * Real.sqrt (Real.log (2 * d * k)) * (a ^ 2 * b ^ 2 * Real.sqrt k * L ^ 2 /
        Real.sqrt n) by ring]
  rw [h1, h2]

end SparseBounds

/-! ### Section 3 Linear Metric-Learning Baseline (`eq:linear_bound`) -/

section LinearBaseline

/-- Linear metric-learning Rademacher bound (Verma--Branson 2015): when $\phi = \mathrm{id}$,
$\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G})) \le
\frac{4 b^2 \sup_{A \in \mathcal{G}} \|A A^{\mathsf{T}}\|_F}{k \sqrt{n}}$. -/
theorem rademacherComplexity_linear_le_frobenius_mul_transpose {n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ}
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) (h𝒢 : 𝒢.Nonempty)
    {M : ℝ} (hM : 0 ≤ M) (h𝒢M : ∀ A ∈ 𝒢, ‖A * Aᵀ‖ ≤ M) :
    ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' id 𝒢) ≤
      4 * b ^ 2 * M / (k * Real.sqrt n) := by
  classical
  have hb : 0 ≤ b := (norm_nonneg (rowVec X ⟨0, hn⟩)).trans (hX ⟨0, hn⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hpt : ∀ ε : Fin n → ℤˣ, ∀ A ∈ 𝒢,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
        inducedDistance id A (rowVec X i) (rowVec X' i) ≤
      (n * k : ℝ)⁻¹ * M *
        ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) •
          Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp (rowVec X i - rowVec X' i).ofLp‖ := by
    intro ε A hA
    let AAT : Matrix (Fin d) (Fin d) ℝ := A * Aᵀ
    have hid : ∀ i : Fin n,
        inducedDistance id A (rowVec X i) (rowVec X' i) =
          (k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d,
            AAT r s * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
              ((rowVec X i).ofLp s - (rowVec X' i).ofLp s) := fun i ↦ by
      rw [inducedDistance_eq_sum]
      congr 1
      have hsub : ∀ j : Fin k,
          (⟪colVec A j, rowVec X i⟫ - ⟪colVec A j, rowVec X' i⟫) ^ 2 =
            (∑ r : Fin d, A r j * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r)) ^ 2 := fun j ↦ by
        congr 1
        rw [← inner_sub_right, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, colVec_apply, PiLp.sub_apply, rowVec_apply,
          rowVec_apply, mul_comm]
      have hsq_exp : ∀ j : Fin k,
          (∑ r : Fin d, A r j * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r)) ^ 2 =
            ∑ r : Fin d, ∑ s : Fin d,
              (A r j * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r)) *
                (A s j * ((rowVec X i).ofLp s - (rowVec X' i).ofLp s)) := fun j ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum ..
      have hsum_j :
          (∑ j : Fin k, (⟪colVec A j, rowVec X i⟫ - ⟪colVec A j, rowVec X' i⟫) ^ 2) =
            ∑ j : Fin k, ∑ r : Fin d, ∑ s : Fin d,
              (A r j * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r)) *
                (A s j * ((rowVec X i).ofLp s - (rowVec X' i).ofLp s)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (hsub j).trans (hsq_exp j)
      change (∑ j : Fin k, (⟪colVec A j, rowVec X i⟫ - ⟪colVec A j, rowVec X' i⟫) ^ 2) = _
      rw [hsum_j]
      calc ∑ j : Fin k, ∑ r : Fin d, ∑ s : Fin d,
            (A r j * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r)) *
              (A s j * ((rowVec X i).ofLp s - (rowVec X' i).ofLp s))
          = ∑ r : Fin d, ∑ s : Fin d, ∑ j : Fin k,
              (A r j * A s j) * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                ((rowVec X i).ofLp s - (rowVec X' i).ofLp s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ r : Fin d, ∑ s : Fin d,
              AAT r s * ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                ((rowVec X i).ofLp s - (rowVec X' i).ofLp s) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            have hAAT : AAT r s = ∑ j : Fin k, A r j * A s j := by
              dsimp [AAT]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.transpose_apply]
            have hfac : (∑ j : Fin k, (A r j * A s j) *
                  ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                  ((rowVec X i).ofLp s - (rowVec X' i).ofLp s)) =
                (∑ j : Fin k, A r j * A s j) *
                  ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                  ((rowVec X i).ofLp s - (rowVec X' i).ofLp s) := by
              rw [Finset.sum_mul, Finset.sum_mul]
            rw [hfac, hAAT]
    let D_mat : Matrix (Fin d) (Fin d) ℝ :=
      ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
        Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp (rowVec X i - rowVec X' i).ofLp
    have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
          inducedDistance id A (rowVec X i) (rowVec X' i) =
        (n * k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s := by
      have hcomm : (∑ i : Fin n, ((ε i : ℤ) : ℝ) *
            ((k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s *
              ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
              ((rowVec X i).ofLp s - (rowVec X' i).ofLp s))) =
          (k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s := by
        calc (∑ i : Fin n, ((ε i : ℤ) : ℝ) *
                ((k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s *
                  ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                  ((rowVec X i).ofLp s - (rowVec X' i).ofLp s)))
            = (k : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
                ∑ r : Fin d, ∑ s : Fin d, AAT r s *
                  ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                  ((rowVec X i).ofLp s - (rowVec X' i).ofLp s) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s := by
                congr 1
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                have hD : D_mat r s = ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
                    (((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                      ((rowVec X i).ofLp s - (rowVec X' i).ofLp s)) := by
                  dsimp [D_mat]
                  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
                rw [hD, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
              inducedDistance id A (rowVec X i) (rowVec X' i)
          = (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
              ((k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s *
                ((rowVec X i).ofLp r - (rowVec X' i).ofLp r) *
                ((rowVec X i).ofLp s - (rowVec X' i).ofLp s)) := by
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ by rw [hid i]
        _ = (n : ℝ)⁻¹ * ((k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s) := by
              rw [hcomm]
        _ = (n * k : ℝ)⁻¹ * ∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s := by
              rw [← mul_assoc, ← mul_inv]
    rw [hsum_eq]
    have hcs : ∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s ≤
        ‖AAT‖ * ‖D_mat‖ := by
      refine (le_abs_self _).trans ?_
      refine le_of_sq_le_sq_nonneg'
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      rw [mul_pow, frobenius_norm_sq, frobenius_norm_sq, sq_abs]
      have hprod1 : (∑ r : Fin d, ∑ s : Fin d, AAT r s * D_mat r s) =
          ∑ p : Fin d × Fin d, AAT p.1 p.2 * D_mat p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ AAT p.1 p.2 * D_mat p.1 p.2)).symm
      have hprod2 : (∑ i : Fin d, ∑ j : Fin d, AAT i j ^ 2) =
          ∑ p : Fin d × Fin d, AAT p.1 p.2 ^ 2 :=
        (Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ AAT p.1 p.2 ^ 2)).symm
      have hprod3 : (∑ i : Fin d, ∑ j : Fin d, D_mat i j ^ 2) =
          ∑ p : Fin d × Fin d, D_mat p.1 p.2 ^ 2 :=
        (Fintype.sum_prod_type (fun p : Fin d × Fin d ↦ D_mat p.1 p.2 ^ 2)).symm
      rw [hprod1, hprod2, hprod3]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin d × Fin d ↦ AAT p.1 p.2) (fun p : Fin d × Fin d ↦ D_mat p.1 p.2)
    have hmul := mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_right (h𝒢M A hA) (norm_nonneg D_mat)))
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n * k : ℝ)))
    exact hmul.trans_eq (by ring)
  let D_mat : (Fin n → ℤˣ) → Matrix (Fin d) (Fin d) ℝ := fun ε ↦
    ∑ i : Fin n, ((ε i : ℤ) : ℝ) •
      Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp (rowVec X i - rowVec X' i).ofLp
  have hsup_le : ∀ ε : Fin n → ℤˣ,
      sSup ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) ''
        sampleDistanceVectors X X' id 𝒢) ≤
      (n * k : ℝ)⁻¹ * M * ‖D_mat ε‖ := fun ε ↦ by
    refine csSup_le (((sampleDistanceVectors_nonempty_iff X X' id 𝒢).mpr h𝒢).image _) ?_
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact hpt ε A hA
  have hexp_frob : (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖) ≤ 4 * b ^ 2 * Real.sqrt n := by
    have hsq_exp : (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖) ^ 2 ≤
        𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2 := by
      have hcov : (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2) -
          (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖) ^ 2 =
          𝔼 ε : Fin n → ℤˣ, (‖D_mat ε‖ - 𝔼 δ, ‖D_mat δ‖) ^ 2 := by
        let m₀ : ℝ := 𝔼 δ : Fin n → ℤˣ, ‖D_mat δ‖
        calc (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2) - m₀ ^ 2
            = 𝔼 ε : Fin n → ℤˣ, (‖D_mat ε‖ ^ 2 - 2 * m₀ * ‖D_mat ε‖ + m₀ ^ 2) := by
              rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
                Finset.expect_const Finset.univ_nonempty (m₀ ^ 2), ← Finset.mul_expect]
              dsimp [m₀]
              ring
          _ = 𝔼 ε : Fin n → ℤˣ, (‖D_mat ε‖ - m₀) ^ 2 := by
              refine Finset.expect_congr rfl fun ε _ ↦ by ring
      have hnn : 0 ≤ 𝔼 ε : Fin n → ℤˣ, (‖D_mat ε‖ - 𝔼 δ, ‖D_mat δ‖) ^ 2 :=
        Finset.expect_nonneg fun ε _ ↦ sq_nonneg _
      linarith
    have hdiag : (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2) =
        ∑ i : Fin n, ‖Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp
          (rowVec X i - rowVec X' i).ofLp‖ ^ 2 := by
      let V : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i ↦
        Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp (rowVec X i - rowVec X' i).ofLp
      have hsq_exp' : ∀ ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) *
            ∑ r : Fin d, ∑ s : Fin d, V i r s * V j r s := fun ε ↦ by
        rw [frobenius_norm_sq]
        have hent : ∀ r s : Fin d, D_mat ε r s ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * (V i r s * V j r s) := by
          intro r s
          have hD : D_mat ε r s = ∑ i : Fin n, ((ε i : ℤ) : ℝ) * V i r s := by
            dsimp [D_mat, V]
            simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hD, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hent]
        calc ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin n, ∑ j : Fin n,
              ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * (V i r s * V j r s)
            = ∑ r : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin d,
                ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * (V i r s * V j r s) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin d, ∑ s : Fin d,
                ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * (V i r s * V j r s) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) *
                ∑ r : Fin d, ∑ s : Fin d, V i r s * V j r s := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [Finset.mul_sum]
      have hexp_pair : ∀ i j : Fin n,
          (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hpt1 : ∀ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
            rcases Int.units_eq_one_or (ε i) with hε | hε <;> simp [hε]
          simp [hpt1]
        · simp only [hij, ↓reduceIte]
          let flip : (Fin n → ℤˣ) → (Fin n → ℤˣ) := fun ε k ↦ if k = i then -(ε k) else ε k
          let eflip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
            { toFun := flip
              invFun := flip
              left_inv := fun ε ↦ by
                ext k; dsimp [flip]; split_ifs with hk <;> simp
              right_inv := fun ε ↦ by
                ext k; dsimp [flip]; split_ifs with hk <;> simp }
          have hneg : ∀ ε : Fin n → ℤˣ,
              ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) =
                -(((eflip ε i : ℤ) : ℝ) * ((eflip ε j : ℤ) : ℝ)) :=
            fun ε ↦ by
              dsimp [eflip, flip]
              have hji : j ≠ i := Ne.symm hij
              simp [hji]
          have heq_neg : (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
              -(𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
            rw [← Finset.expect_neg_distrib]
            exact Fintype.expect_equiv eflip _ _ hneg
          linarith
      calc (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2)
          = 𝔼 ε : Fin n → ℤˣ, ∑ i : Fin n, ∑ j : Fin n, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) *
              ∑ r : Fin d, ∑ s : Fin d, V i r s * V j r s :=
            Finset.expect_congr rfl fun ε _ ↦ hsq_exp' ε
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) *
                ∑ r : Fin d, ∑ s : Fin d, V i r s * V j r s := by
            rw [Finset.expect_sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.expect_sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.expect_mul]
        _ = ∑ i : Fin n, ∑ r : Fin d, ∑ s : Fin d, V i r s * V i r s := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hs : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) *
                  ∑ r : Fin d, ∑ s : Fin d, V i r s * V j r s) =
                ∑ r : Fin d, ∑ s : Fin d, V i r s * V i r s := by
              simp [Finset.sum_ite_eq]
            simpa only [hexp_pair i] using hs
        _ = ∑ i : Fin n, ‖V i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [frobenius_norm_sq]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ (sq _).symm
    have hterm_le : ∀ i : Fin n,
        ‖Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp (rowVec X i - rowVec X' i).ofLp‖ ^ 2 ≤
        (4 * b ^ 2) ^ 2 := fun i ↦ by
      let u := rowVec X i - rowVec X' i
      have hu_norm : ‖u‖ ≤ 2 * b := (norm_sub_le _ _).trans (by linarith [hX i, hX' i])
      have hfrob_sq : ‖Matrix.vecMulVec u.ofLp u.ofLp‖ ^ 2 = ‖u‖ ^ 4 := by
        rw [frobenius_norm_sq]
        have hu_sq : ‖u‖ ^ 2 = ∑ r : Fin d, u.ofLp r ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs]
        calc ∑ r : Fin d, ∑ s : Fin d, (u.ofLp r * u.ofLp s) ^ 2
            = ∑ r : Fin d, u.ofLp r ^ 2 * ∑ s : Fin d, u.ofLp s ^ 2 := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
          _ = (∑ r : Fin d, u.ofLp r ^ 2) * (∑ s : Fin d, u.ofLp s ^ 2) := by
              rw [← Finset.sum_mul]
          _ = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by rw [← hu_sq]
          _ = ‖u‖ ^ 4 := by ring
      rw [hfrob_sq]
      exact (pow_le_pow_left₀ (norm_nonneg u) hu_norm 4).trans_eq (by ring)
    have hexp_sq_le : (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖) ^ 2 ≤
        (4 * b ^ 2 * Real.sqrt n) ^ 2 := by
      calc (𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖) ^ 2
          ≤ 𝔼 ε : Fin n → ℤˣ, ‖D_mat ε‖ ^ 2 := hsq_exp
        _ = ∑ i : Fin n, ‖Matrix.vecMulVec (rowVec X i - rowVec X' i).ofLp
              (rowVec X i - rowVec X' i).ofLp‖ ^ 2 := hdiag
        _ ≤ ∑ _i : Fin n, (4 * b ^ 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (4 * b ^ 2 * Real.sqrt n) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt (Nat.cast_nonneg n)]
            ring
    exact le_of_sq_le_sq_nonneg' (by positivity) hexp_sq_le
  have hcomb : ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' id 𝒢) ≤
      (n * k : ℝ)⁻¹ * M * (4 * b ^ 2 * Real.sqrt n) := by
    rw [ProbabilityTheory.rademacherComplexity_def, Fintype.card_fin]
    rw [univ_pi_units_expect_eq (Classical.decEq (Fin n)) (inferInstance : DecidableEq (Fin n))]
    refine (Finset.expect_le_expect fun ε _ ↦ hsup_le ε).trans ?_
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left hexp_frob (by positivity)
  refine hcomb.trans_eq ?_
  calc (n * k : ℝ)⁻¹ * M * (4 * b ^ 2 * Real.sqrt n)
      = 4 * b ^ 2 * M * ((n : ℝ)⁻¹ * Real.sqrt n) / k := by ring
    _ = 4 * b ^ 2 * M * (Real.sqrt n)⁻¹ / k := by
        congr 2
        field_simp
        exact Real.sq_sqrt hn_pos.le
    _ = 4 * b ^ 2 * M / (k * Real.sqrt n) := by ring

end LinearBaseline

end Papers.arxiv_2102_03802
