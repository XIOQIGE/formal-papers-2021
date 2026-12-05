module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Welch bounds
   with Applications", arXiv:2109.09296, https://arxiv.org/abs/2109.09296, DOI:
   https://doi.org/10.4134/CKMS.c220200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09296.PackingBounds

/-!
# Bukh–Cox Coherence Bound (`arXiv:2109.09296v1`)

Formalization of Theorem 2.19(i) (`\label{LEVENSTEINBOUND}`, `CONTINUOUS.tex:536-539`), the
Bukh–Cox coherence lower bound via Naimark complementation and the second-order traceless
Hermitian Welch bound (`real_welch_gram_bound`): for `1 ≤ d < n` and unit vectors
`τ₁, ..., τₙ` in `𝕜^d` with `m = dim_ℝ(𝕜) / 2`,
`𝒵(n - d, 𝕜)/(n*(1 + m*(n - d - 1)*√(m⁻¹ + n - d)) - 𝒵(n - d, 𝕜)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`.
-/

@[expose] public section
noncomputable section

open Finset InnerProductSpace
open scoped InnerProductSpace Real

namespace Papers.arxiv_2109_09296

section BukhCoxBound

/-- Quartic polynomial upper bound on `[0, 1]` used in the Bukh–Cox bound:
for any `r > 0` and `t ∈ [0, 1]`,
`t ≤ r*(2*r + 1)/(2*(r + 1)^2) + (3*r^2 + 2*r + 1)/(2*r*(r + 1)^2)*t^2 - 1/(2*r*(r + 1)^2)*t^4`. -/
private lemma bukh_cox_poly_bound {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ (r * (2 * r + 1)) / (2 * (r + 1) ^ 2) +
      ((3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2)) * t ^ 2 -
      (1 / (2 * r * (r + 1) ^ 2)) * t ^ 4 := by
  have hden_pos : 0 < 2 * r * (r + 1) ^ 2 := by positivity
  have hfactor : 0 ≤ (1 - t) * (t - r) ^ 2 * (t + 2 * r + 1) := by
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h2 : 0 ≤ (t - r) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ t + 2 * r + 1 := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hid :
      (1 - t) * (t - r) ^ 2 * (t + 2 * r + 1) =
        -t ^ 4 + (3 * r ^ 2 + 2 * r + 1) * t ^ 2 - 2 * r * (r + 1) ^ 2 * t +
          r ^ 2 * (2 * r + 1) := by
    ring
  rw [le_sub_iff_add_le]
  rw [← mul_le_mul_iff_of_pos_left hden_pos]
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : r + 1 ≠ 0 := by positivity
  calc 2 * r * (r + 1) ^ 2 * (t + 1 / (2 * r * (r + 1) ^ 2) * t ^ 4)
      = 2 * r * (r + 1) ^ 2 * t + t ^ 4 := by
        field_simp [hr_ne, hr1_ne]
    _ ≤ r ^ 2 * (2 * r + 1) + (3 * r ^ 2 + 2 * r + 1) * t ^ 2 := by
        linarith
    _ = 2 * r * (r + 1) ^ 2 *
          ((r * (2 * r + 1)) / (2 * (r + 1) ^ 2) +
            ((3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2)) * t ^ 2) := by
        field_simp [hr_ne, hr1_ne]

/-- **Bukh–Cox bound** (Theorem 2.19(i), `CONTINUOUS.tex:536-539`):
for `1 ≤ d < n`, unit vectors `τ₁, ..., τₙ` in `𝕜^d`, and `m = dim_ℝ(𝕜) / 2`,
`𝒵(n - d, 𝕜)/(n*(1 + m*(n - d - 1)*√(m⁻¹ + n - d)) - 𝒵(n - d, 𝕜)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`. -/
theorem bukh_cox_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    (gerzonBound 𝕜 (n - d) : ℝ) /
        ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
          Real.sqrt (m⁻¹ + ((n : ℝ) - (d : ℝ)))) - (gerzonBound 𝕜 (n - d) : ℝ)) ≤
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty (by omega))
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) := by
  intro m
  set k : ℕ := n - d
  have hk1 : 1 ≤ k := by omega
  have hk_cast : ((n : ℝ) - (d : ℝ)) = (k : ℝ) := (Nat.cast_sub hdn.le).symm
  rw [hk_cast]
  set M : ℝ := (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty (by omega))
    (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
  set Z : ℝ := (gerzonBound 𝕜 k : ℝ)
  have hM_nn : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := offDiagFinPairs_nonempty (by omega : 2 ≤ n)
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) hp₀)
  have hm_cases : m = 1 / 2 ∨ m = 1 := by
    rcases finrank_real_rclike_cases 𝕜 with h1 | h2
    · left; dsimp only [m]; rw [h1]; norm_num
    · right; dsimp only [m]; rw [h2]; norm_num
  have hm_pos : 0 < m := by rcases hm_cases with h | h <;> linarith
  have hZ_eq : Z = (k : ℝ) * (1 + m * ((k : ℝ) - 1)) := by
    dsimp only [Z]
    rcases finrank_real_rclike_cases 𝕜 with h1 | h2
    · have hger : gerzonBound 𝕜 k = k * (k + 1) / 2 := by simp [gerzonBound_def, h1]
      have heven : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q * (k + 1), by rw [hq]; ring⟩
        · exact ⟨k * (q + 1), by rw [hq]; ring⟩
      rw [hger, Nat.cast_div heven (by norm_num)]
      push_cast
      have hm12 : m = 1 / 2 := by dsimp only [m]; rw [h1]; norm_num
      rw [hm12]; ring
    · have hger : gerzonBound 𝕜 k = k ^ 2 := by simp [gerzonBound_def, h2]
      rw [hger]
      push_cast
      have hm1 : m = 1 := by dsimp only [m]; rw [h2]; norm_num
      rw [hm1]; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkn_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
  -- Construct Naimark complement `w : Fin n → EuclideanSpace 𝕜 (Fin k)`
  let T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    { toFun := fun x ↦ ∑ j : Fin n, x j • τ j
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := LinearMap.ker T
  have hk_le_ker : k ≤ Module.finrank 𝕜 K := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [finrank_euclideanSpace_fin] at hrk
    have hrange_le : Module.finrank 𝕜 (LinearMap.range T) ≤ d := by
      have hsub := Submodule.finrank_le (LinearMap.range T)
      rw [finrank_euclideanSpace_fin] at hsub
      exact hsub
    change k ≤ Module.finrank 𝕜 (LinearMap.ker T)
    omega
  let b := stdOrthonormalBasis 𝕜 K
  let ι : Fin k ↪ Fin (Module.finrank 𝕜 K) := Fin.castLEEmb hk_le_ker
  let u : Fin k → EuclideanSpace 𝕜 (Fin n) := fun r ↦ (b (ι r) : EuclideanSpace 𝕜 (Fin n))
  have hu_ker : ∀ r : Fin k, ∑ j : Fin n, (u r) j • τ j = 0 := by
    intro r
    have hmem : (b (ι r) : EuclideanSpace 𝕜 (Fin n)) ∈ K := (b (ι r)).2
    rw [LinearMap.mem_ker] at hmem
    exact hmem
  have hu_orth : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro r s
    change ⟪b (ι r), b (ι s)⟫_𝕜 = if r = s then 1 else 0
    rw [orthonormal_iff_ite.mp b.orthonormal (ι r) (ι s)]
    simp [ι.injective.eq_iff]
  let w : Fin n → EuclideanSpace 𝕜 (Fin k) :=
    fun j ↦ WithLp.toLp 2 fun r : Fin k ↦ (u r) j
  have hw_parseval : ∀ x y : EuclideanSpace 𝕜 (Fin k),
      ∑ j : Fin n, ⟪x, w j⟫_𝕜 * ⟪w j, y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    intro x y
    have h1 : ∀ j : Fin n,
        ⟪x, w j⟫_𝕜 * ⟪w j, y⟫_𝕜 =
          ∑ r : Fin k, ∑ s : Fin k, star (x r) * y s * (star ((u s) j) * (u r) j) := by
      intro j
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.star_def]
      dsimp only [w]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (f := fun (j : Fin n) (s : Fin k) ↦
      star (x _) * y s * (star ((u s) j) * (u _) j)), ← Finset.mul_sum]
    have hinner_u : ∀ r s : Fin k, ∑ j
      : Fin n, star ((u s) j) * (u r) j = if s = r then 1 else 0 := by
      intro r s
      have := orthonormal_iff_ite.mp hu_orth s r
      rw [PiLp.inner_apply] at this
      simp only [RCLike.inner_apply] at this
      simp_rw [mul_comm (star _)]
      exact this
    simp_rw [hinner_u]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [eq_comm, RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hw_norm_sum : ∑ j : Fin n, ‖w j‖ ^ 2 = (k : ℝ) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    dsimp only [w]
    rw [Finset.sum_comm]
    have hu_sq : ∀ r : Fin k, ∑ j : Fin n, ‖(u r) j‖ ^ 2 = 1 := fun r ↦ by
      rw [← EuclideanSpace.norm_sq_eq, hu_orth.1 r, one_pow]
    simp_rw [hu_sq]
    simp
  have hw_ann : ∀ i : Fin n, ∑ j : Fin n, ⟪w i, w j⟫_𝕜 • τ j = 0 := by
    intro i
    have h1 : ∀ j : Fin n, ⟪w i, w j⟫_𝕜 • τ j =
        ∑ r : Fin k, (star ((u r) i) * (u r) j) • τ j := by
      intro j
      rw [PiLp.inner_apply, Finset.sum_smul]
      simp only [RCLike.inner_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [w]
      rw [mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ r : Fin k, ∑ j : Fin n, (star ((u r) i) * (u r) j) • τ j = 0 := by
      intro r
      simp_rw [mul_smul, ← Finset.smul_sum, hu_ker r, smul_zero]
    simp only [h2, Finset.sum_const_zero]
  have hw_diag_le : ∀ i : Fin n,
      ‖w i‖ ^ 2 ≤ M * ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖ := by
    intro i
    have hsum0 := hw_ann i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum0
    have heq : ⟪w i, w i⟫_𝕜 • τ i = - ∑ j ∈ Finset.univ.erase i, ⟪w i, w j⟫_𝕜 • τ j :=
      eq_neg_of_add_eq_zero_left hsum0
    have hinner_eq := congrArg (fun v ↦ ⟪v, τ i⟫_𝕜) heq
    simp only [inner_smul_left, inner_neg_left, sum_inner, inner_self_eq_norm_sq_to_K, hnorm i]
      at hinner_eq
    have hlhs : ‖(starRingEnd 𝕜) ((‖w i‖ : 𝕜) ^ 2) * ((1 : ℝ) : 𝕜) ^ 2‖ = ‖w i‖ ^ 2 := by
      simp
    rw [← hlhs, hinner_eq, norm_neg]
    calc ‖∑ j ∈ Finset.univ.erase i, star ⟪w i, w j⟫_𝕜 * ⟪τ j, τ i⟫_𝕜‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖star ⟪w i, w j⟫_𝕜 * ⟪τ j, τ i⟫_𝕜‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖ * ‖⟪τ j, τ i⟫_𝕜‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_star]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖ * M := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hji⟩))
            (norm_nonneg _)
      _ = M * ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖ := by
          rw [← Finset.sum_mul, mul_comm]
  have hS1_lower :
      (1 + M) * (k : ℝ) ≤ M * ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ := by
    have hsum_diag := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hw_diag_le i
    rw [hw_norm_sum, ← Finset.mul_sum] at hsum_diag
    have hdiag_i : ∀ i : Fin n,
        ‖⟪w i, w i⟫_𝕜‖ + ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖ =
          ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ := fun i ↦
      Finset.add_sum_erase Finset.univ (fun j ↦ ‖⟪w i, w j⟫_𝕜‖) (Finset.mem_univ i)
    have hdiag_norm : ∀ i : Fin n, ‖⟪w i, w i⟫_𝕜‖ = ‖w i‖ ^ 2 := fun i ↦ by
      simp [inner_self_eq_norm_sq_to_K]
    calc (1 + M) * (k : ℝ) = (k : ℝ) + M * (k : ℝ) := by ring
      _ ≤ (M * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖) +
            M * ∑ i : Fin n, ‖⟪w i, w i⟫_𝕜‖ := by
          simp_rw [hdiag_norm, hw_norm_sum]
          linarith
      _ = M * ∑ i : Fin n, (‖⟪w i, w i⟫_𝕜‖ + ∑ j ∈ Finset.univ.erase i, ‖⟪w i, w j⟫_𝕜‖) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ add_comm _ _
      _ = M * ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ := by
          simp_rw [hdiag_i]
  by_cases hk_eq1 : k = 1
  · -- Case k = 1
    have hZ1 : Z = 1 := by rw [hZ_eq, hk_eq1]; norm_num
    have hden_eq : (n : ℝ) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))) - 1 =
        (n : ℝ) - 1 := by
      rw [hk_eq1]; norm_num
    rw [hZ1, hden_eq]
    have hS1_k1 : ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ ≤ (n : ℝ) := by
      have hk1_fin : ∀ x : EuclideanSpace 𝕜 (Fin k), ‖x‖ = ‖x ⟨0, hk1⟩‖ := fun x ↦ by
        rw [EuclideanSpace.norm_eq]
        have huniv : (Finset.univ : Finset (Fin k)) = {⟨0, hk1⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
        rw [huniv, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
      have hprod : ∀ i j : Fin n, ‖⟪w i, w j⟫_𝕜‖ = ‖w i‖ * ‖w j‖ := by
        intro i j
        rw [PiLp.inner_apply]
        have huniv : (Finset.univ : Finset (Fin k)) = {⟨0, hk1⟩} := by
          ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
        rw [huniv, Finset.sum_singleton, RCLike.inner_apply, norm_mul, RCLike.norm_conj,
          hk1_fin (w i), hk1_fin (w j), mul_comm]
      simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ ‖w i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hw_norm_sum] at hcs
      calc (∑ i : Fin n, ‖w i‖) * (∑ j : Fin n, ‖w j‖)
          = (∑ i : Fin n, ‖w i‖) ^ 2 := (sq _).symm
        _ ≤ (n : ℝ) * (k : ℝ) := hcs
        _ = (n : ℝ) := by rw [hk_eq1]; norm_num
    have hS1_lower1 : 1 + M ≤ M * ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ := by
      have hk_r : (k : ℝ) = 1 := by exact_mod_cast hk_eq1
      rw [hk_r, mul_one] at hS1_lower
      exact hS1_lower
    have h1M_le_Mn : 1 + M ≤ M * (n : ℝ) :=
      le_trans hS1_lower1 (mul_le_mul_of_nonneg_left hS1_k1 hM_nn)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    rw [div_le_iff₀ hn1_pos]
    linarith
  · -- Case 2 ≤ k
    have hk2 : 2 ≤ k := by omega
    have hZ_gt1 : 1 < Z := by
      rw [hZ_eq]
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hm_ge : 1 / 2 ≤ m := by rcases hm_cases with h | h <;> linarith
      have h1 : 1 / 2 ≤ m * ((k : ℝ) - 1) := by nlinarith
      nlinarith
    have hZ1_pos : 0 < Z - 1 := by linarith
    let Ipos : Finset (Fin n) := Finset.univ.filter (fun i ↦ w i ≠ 0)
    have hIpos_card : (Ipos.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_filter_le _ _) (by simp))
    have hw_pos : ∀ i ∈ Ipos, 0 < ‖w i‖ := fun i hi ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp hi).2
    let wHat : Fin n → EuclideanSpace 𝕜 (Fin k) := fun i ↦ ((‖w i‖⁻¹ : ℝ) : 𝕜) • w i
    have hwHat_norm : ∀ i ∈ Ipos, ‖wHat i‖ = 1 := fun i hi ↦ by
      have hpos := hw_pos i hi
      simp [wHat, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hw_eq_smul : ∀ i ∈ Ipos, w i = ((‖w i‖ : ℝ) : 𝕜) • wHat i := fun i hi ↦ by
      have hpos := hw_pos i hi
      dsimp only [wHat]
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne', RCLike.ofReal_one, one_smul]
    let t : Fin n → Fin n → ℝ := fun i j ↦ ‖⟪wHat i, wHat j⟫_𝕜‖
    have ht_nonneg : ∀ i j, 0 ≤ t i j := fun _ _ ↦ norm_nonneg _
    have ht_le_one : ∀ i ∈ Ipos, ∀ j ∈ Ipos, t i j ≤ 1 := fun i hi j hj ↦ by
      simpa [t, hwHat_norm i hi, hwHat_norm j hj] using norm_inner_le_norm (wHat i) (wHat j)
    have ht_symm : ∀ i j, t i j = t j i := fun i j ↦ by
      dsimp only [t]
      rw [← inner_conj_symm, ← RCLike.star_def, norm_star]
    have hinner_w_eq : ∀ i ∈ Ipos, ∀ j ∈ Ipos, ‖⟪w i, w j⟫_𝕜‖ = ‖w i‖ * ‖w j‖ * t i j := by
      intro i hi j hj
      conv_lhs => rw [hw_eq_smul i hi, hw_eq_smul j hj]
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul,
        ← RCLike.star_def, norm_star, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (hw_pos i hi).le, abs_of_nonneg (hw_pos j hj).le]
      dsimp only [t]; ring
    let s : ℝ := ∑ i ∈ Ipos, ‖w i‖
    let Q₁ : ℝ := ∑ i ∈ Ipos, ∑ j ∈ Ipos, ‖w i‖ * ‖w j‖ * t i j
    let Q₂ : ℝ := ∑ i ∈ Ipos, ∑ j ∈ Ipos, ‖w i‖ * ‖w j‖ * t i j ^ 2
    let Q₄ : ℝ := ∑ i ∈ Ipos, ∑ j ∈ Ipos, ‖w i‖ * ‖w j‖ * t i j ^ 4
    have hS1_eq_Q1 : ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ = Q₁ := by
      have houter : ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ =
          ∑ i ∈ Ipos, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hwi0 : w i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hwi0]
      rw [houter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hinner : ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ = ∑ j ∈ Ipos, ‖⟪w i, w j⟫_𝕜‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        have hwj0 : w j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hwj0]
      rw [hinner]
      exact Finset.sum_congr rfl fun j hj ↦ hinner_w_eq i hi j hj
    have hs_sq_le : s ^ 2 ≤ (n : ℝ) * (k : ℝ) := by
      have hsum_sq : ∑ i ∈ Ipos, ‖w i‖ ^ 2 = (k : ℝ) := by
        rw [← hw_norm_sum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hwi0 : w i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hwi0]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ipos
        (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ ‖w i‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_sq] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_right hIpos_card hk_pos.le)
    have hparseval_col : ∀ j ∈ Ipos, ∑ i ∈ Ipos, ‖w i‖ ^ 2 * t i j ^ 2 = 1 := by
      intro j hj
      have hterm : ∀ i ∈ Ipos, ‖w i‖ ^ 2 * t i j ^ 2 = ‖⟪w i, wHat j⟫_𝕜‖ ^ 2 := by
        intro i hi
        conv_rhs => rw [hw_eq_smul i hi]
        rw [inner_smul_left, norm_mul, ← RCLike.star_def, norm_star, RCLike.norm_ofReal,
          abs_of_nonneg (hw_pos i hi).le]
        dsimp only [t]; ring
      rw [Finset.sum_congr rfl hterm]
      have hfull : ∑ i ∈ Ipos, ‖⟪w i, wHat j⟫_𝕜‖ ^ 2 = ∑ i : Fin n, ‖⟪w i, wHat j⟫_𝕜‖ ^ 2 := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hwi0 : w i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hwi0]
      rw [hfull]
      have hp := congrArg RCLike.re (hw_parseval (wHat j) (wHat j))
      have hre_sum :
          RCLike.re (∑ i : Fin n, ⟪wHat j, w i⟫_𝕜 * ⟪w i, wHat j⟫_𝕜) =
            ∑ i : Fin n, ‖⟪w i, wHat j⟫_𝕜‖ ^ 2 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_conj_symm (w i) (wHat j), RCLike.mul_conj, ← RCLike.ofReal_pow,
          RCLike.ofReal_re,
          RCLike.norm_conj]
      rw [hre_sum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
        hwHat_norm j hj, one_pow] at hp
      exact hp
    have hQ2_le : Q₂ ≤ (n : ℝ) := by
      have hQ2_nonneg : 0 ≤ Q₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ipos ×ˢ Ipos)
        (fun p : Fin n × Fin n ↦ ‖w p.1‖ * t p.1 p.2)
        (fun p : Fin n × Fin n ↦ ‖w p.2‖ * t p.1 p.2)
      have hprod_sum :
          (∑ p ∈ Ipos ×ˢ Ipos, (‖w p.1‖ * t p.1 p.2) * (‖w p.2‖ * t p.1 p.2)) = Q₂ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hsq1 : (∑ p ∈ Ipos ×ˢ Ipos, (‖w p.1‖ * t p.1 p.2) ^ 2) = (Ipos.card : ℝ) := by
        rw [Finset.sum_product, Finset.sum_comm]
        have hinner : ∀ j ∈ Ipos, ∑ i ∈ Ipos, (‖w i‖ * t i j) ^ 2 = 1 := fun j hj ↦ by
          simpa [mul_pow] using hparseval_col j hj
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsq2 : (∑ p ∈ Ipos ×ˢ Ipos, (‖w p.2‖ * t p.1 p.2) ^ 2) = (Ipos.card : ℝ) := by
        rw [Finset.sum_product]
        have hinner : ∀ i ∈ Ipos, ∑ j ∈ Ipos, (‖w j‖ * t i j) ^ 2 = 1 := fun i hi ↦ by
          calc ∑ j ∈ Ipos, (‖w j‖ * t i j) ^ 2
              = ∑ j ∈ Ipos, ‖w j‖ ^ 2 * t j i ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, ht_symm i j]
            _ = 1 := hparseval_col i hi
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hprod_sum, hsq1, hsq2] at hcs
      have hsq_le : Q₂ ^ 2 ≤ (n : ℝ) ^ 2 :=
        le_trans hcs (by rw [sq]; exact mul_self_le_mul_self (Nat.cast_nonneg _) hIpos_card)
      nlinarith only [hQ2_nonneg, hn_pos, hsq_le]
    have hQ4_ge :
        (2 / (k : ℝ)) * Q₂ -
          (1 / (k : ℝ) ^ 2 - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * (Z - 1))) * s ^ 2 ≤ Q₄ := by
      let eI := Ipos.equivFin
      let x : Fin Ipos.card → tracelessHermitianSubmodule 𝕜 k := fun idx ↦
        Real.sqrt ‖w (eI.symm idx).1‖ •
          tracelessRankOne hk1 (wHat (eI.symm idx).1) (hwHat_norm _ (eI.symm idx).2)
      have hwelch := real_welch_gram_bound x
      have hdim_le : (Module.finrank ℝ (tracelessHermitianSubmodule 𝕜 k) : ℝ) ≤ Z - 1 := by
        have h1 := finrank_tracelessHermitianSubmodule_le 𝕜 hk1
        have h2 : 1 ≤ gerzonBound 𝕜 k := le_trans hk1 (gerzonBound_ge_self 𝕜 hk1)
        have hcast : (((gerzonBound 𝕜 k - 1 : ℕ) : ℝ)) = Z - 1 := by
          dsimp only [Z]
          rw [Nat.cast_sub h2]
          norm_num
        rw [← hcast]
        exact_mod_cast h1
      have hnorm_x : ∀ idx : Fin Ipos.card, ‖x idx‖ ^ 2 = ‖w (eI.symm idx).1‖ * (1 - 1 / (k
        : ℝ)) := by
        intro idx
        dsimp only [x]
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          inner_tracelessRankOne hk1 (hwHat_norm _ (eI.symm idx).2) (hwHat_norm _ (eI.symm idx).2),
          inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _), hwHat_norm _ (eI.symm idx).2]
        ring
      have hsum_norm_x : ∑ idx : Fin Ipos.card, ‖x idx‖ ^ 2 = (1 - 1 / (k : ℝ)) * s := by
        simp_rw [hnorm_x, ← Finset.sum_mul]
        have hreidx : ∑ idx : Fin Ipos.card, ‖w (eI.symm idx).1‖ = s := by
          dsimp only [s]
          rw [← Finset.sum_coe_sort Ipos (fun i ↦ ‖w i‖)]
          exact Equiv.sum_comp eI.symm (fun a : Ipos ↦ ‖w a.1‖)
        rw [hreidx, mul_comm]
      have hinner_x_sq : ∀ idx₁ idx₂ : Fin Ipos.card,
          ⟪x idx₁, x idx₂⟫_ℝ ^ 2 =
            ‖w (eI.symm idx₁).1‖ * ‖w (eI.symm idx₂).1‖ *
              (t (eI.symm idx₁).1 (eI.symm idx₂).1 ^ 4 -
                (2 / (k : ℝ)) * t (eI.symm idx₁).1 (eI.symm idx₂).1 ^ 2 + 1 / (k : ℝ) ^ 2) := by
        intro idx₁ idx₂
        dsimp only [x]
        rw [Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul,
          real_inner_smul_left, real_inner_smul_right, ← Submodule.coe_inner,
          inner_tracelessRankOne hk1 (hwHat_norm _ (eI.symm idx₁).2)
            (hwHat_norm _ (eI.symm idx₂).2)]
        have hsq1 := Real.sq_sqrt (norm_nonneg (w (eI.symm idx₁).1))
        have hsq2 := Real.sq_sqrt (norm_nonneg (w (eI.symm idx₂).1))
        dsimp only [t]
        calc (Real.sqrt ‖w (eI.symm idx₁).1‖ * (Real.sqrt ‖w (eI.symm idx₂).1‖ *
              (‖⟪wHat (eI.symm idx₁).1, wHat (eI.symm idx₂).1⟫_𝕜‖ ^ 2 - 1 / (k : ℝ)))) ^ 2
            = (Real.sqrt ‖w (eI.symm idx₁).1‖) ^ 2 * (Real.sqrt ‖w (eI.symm idx₂).1‖) ^ 2 *
                (‖⟪wHat (eI.symm idx₁).1, wHat (eI.symm idx₂).1⟫_𝕜‖ ^ 2 - 1 / (k : ℝ)) ^ 2 := by
              ring
          _ = _ := by rw [hsq1, hsq2]; ring
      have hsum_inner_x :
          ∑ idx₁ : Fin Ipos.card, ∑ idx₂ : Fin Ipos.card, ⟪x idx₁, x idx₂⟫_ℝ ^ 2 =
            Q₄ - (2 / (k : ℝ)) * Q₂ + (1 / (k : ℝ) ^ 2) * s ^ 2 := by
        simp_rw [hinner_x_sq]
        have hreidx2 :
            ∑ idx₁ : Fin Ipos.card, ∑ idx₂ : Fin Ipos.card,
              ‖w (eI.symm idx₁).1‖ * ‖w (eI.symm idx₂).1‖ *
                (t (eI.symm idx₁).1 (eI.symm idx₂).1 ^ 4 -
                  (2 / (k : ℝ)) * t (eI.symm idx₁).1 (eI.symm idx₂).1 ^ 2 + 1 / (k : ℝ) ^ 2) =
            ∑ i ∈ Ipos, ∑ j ∈ Ipos,
              ‖w i‖ * ‖w j‖ * (t i j ^ 4 - (2 / (k : ℝ)) * t i j ^ 2 + 1 / (k : ℝ) ^ 2) := by
          rw [← Finset.sum_coe_sort Ipos]
          refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort Ipos _)
          refine Equiv.sum_comp eI.symm (fun a : Ipos ↦ ∑ idx₂ : Fin Ipos.card,
            ‖w a.1‖ * ‖w (eI.symm idx₂).1‖ *
              (t a.1 (eI.symm idx₂).1 ^ 4 - (2 / (k : ℝ)) * t a.1 (eI.symm idx₂).1 ^ 2 +
                1 / (k : ℝ) ^ 2)) |>.trans ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact Equiv.sum_comp eI.symm (fun b : Ipos ↦
            ‖w a.1‖ * ‖w b.1‖ * (t a.1 b.1 ^ 4 - (2 / (k : ℝ)) * t a.1 b.1 ^ 2 + 1 / (k : ℝ) ^ 2))
        rw [hreidx2]
        have hsplit : ∀ i j : Fin n,
            ‖w i‖ * ‖w j‖ * (t i j ^ 4 - (2 / (k : ℝ)) * t i j ^ 2 + 1 / (k : ℝ) ^ 2) =
              ‖w i‖ * ‖w j‖ * t i j ^ 4 - (2 / (k : ℝ)) * (‖w i‖ * ‖w j‖ * t i j ^ 2) +
                (1 / (k : ℝ) ^ 2) * (‖w i‖ * ‖w j‖) := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        rw [show (∑ i ∈ Ipos, ‖w i‖) * (∑ j ∈ Ipos, ‖w j‖) = s ^ 2 from (sq s).symm]
      rw [hsum_norm_x, hsum_inner_x] at hwelch
      have hgram_nonneg : 0 ≤ Q₄ - (2 / (k : ℝ)) * Q₂ + (1 / (k : ℝ) ^ 2) * s ^ 2 := by
        rw [← hsum_inner_x]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul_le := le_trans hwelch
        (mul_le_mul_of_nonneg_right hdim_le hgram_nonneg)
      have hdiv_le := (div_le_iff₀' hZ1_pos).mpr hmul_le
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hZ1_ne : Z - 1 ≠ 0 := hZ1_pos.ne'
      have h_lhs_eq :
          ((1 - 1 / (k : ℝ)) * s) ^ 2 / (Z - 1) =
            ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * (Z - 1)) * s ^ 2 := by
        field_simp [hk_ne, hZ1_ne]
      rw [h_lhs_eq] at hdiv_le
      linarith only [hdiv_le]
    -- Apply quartic polynomial bound at r = 1 / √(m⁻¹ + k)
    have hrad_pos : 0 < m⁻¹ + (k : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (m⁻¹ + (k : ℝ)) := Real.sqrt_pos.mpr hrad_pos
    let r : ℝ := 1 / Real.sqrt (m⁻¹ + (k : ℝ))
    have hr_pos : 0 < r := div_pos zero_lt_one hsqrt_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr1_ne : r + 1 ≠ 0 := by positivity
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hZ1_ne : Z - 1 ≠ 0 := hZ1_pos.ne'
    have hZ_pos : 0 < Z := by linarith only [hZ_gt1]
    have hZ_ne : Z ≠ 0 := hZ_pos.ne'
    have hr_sq : r ^ 2 * (m⁻¹ + (k : ℝ)) = 1 := by
      dsimp only [r]
      rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le, one_div_mul_cancel hrad_pos.ne']
    have hm_rel : r ^ 2 * (1 + m * (k : ℝ)) - m = 0 := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have h1 := congrArg (fun x ↦ x * m) hr_sq
      field_simp [hm_ne] at h1
      linarith only [h1]
    have hQ1_poly :
        Q₁ ≤ ((r * (2 * r + 1)) / (2 * (r + 1) ^ 2)) * s ^ 2 +
          ((3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2)) * Q₂ -
          (1 / (2 * r * (r + 1) ^ 2)) * Q₄ := by
      have hterm : ∀ i ∈ Ipos, ∀ j ∈ Ipos,
          ‖w i‖ * ‖w j‖ * t i j ≤
            ‖w i‖ * ‖w j‖ * ((r * (2 * r + 1)) / (2 * (r + 1) ^ 2) +
              ((3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2)) * t i j ^ 2 -
              (1 / (2 * r * (r + 1) ^ 2)) * t i j ^ 4) := fun i hi j hj ↦
        mul_le_mul_of_nonneg_left
          (bukh_cox_poly_bound hr_pos (ht_nonneg i j) (ht_le_one i hi j hj))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsum_le := Finset.sum_le_sum fun i hi ↦
        Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
      have hsplit : ∀ i j : Fin n,
          ‖w i‖ * ‖w j‖ * ((r * (2 * r + 1)) / (2 * (r + 1) ^ 2) +
            ((3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2)) * t i j ^ 2 -
            (1 / (2 * r * (r + 1) ^ 2)) * t i j ^ 4) =
          ((r * (2 * r + 1)) / (2 * (r + 1) ^ 2)) * (‖w i‖ * ‖w j‖) +
            ((3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2)) * (‖w i‖ * ‖w j‖ * t i j ^ 2) -
            (1 / (2 * r * (r + 1) ^ 2)) * (‖w i‖ * ‖w j‖ * t i j ^ 4) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j] at hsum_le
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul] at hsum_le
      rw [show (∑ i ∈ Ipos, ‖w i‖) * (∑ j ∈ Ipos, ‖w j‖) = s ^ 2 from (sq s).symm] at hsum_le
      exact hsum_le
    let C_s : ℝ := (r * (2 * r + 1)) / (2 * (r + 1) ^ 2) +
      (1 / (2 * r * (r + 1) ^ 2)) * (1 / (k : ℝ) ^ 2 - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * (Z - 1)))
    let C_Q : ℝ := (3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2) -
      (1 / (2 * r * (r + 1) ^ 2)) * (2 / (k : ℝ))
    have hCQ_nonneg : 0 ≤ C_Q := by
      dsimp only [C_Q]
      have hden_pos : 0 < 2 * r * (r + 1) ^ 2 * (k : ℝ) := by positivity
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hnum_nonneg : 0 ≤ (3 * r ^ 2 + 2 * r + 1) * (k : ℝ) - 2 := by
        have h1 : 0 ≤ (3 * r ^ 2 + 2 * r) * (k : ℝ) := by positivity
        linarith only [hk2_r, h1]
      have heq :
          (3 * r ^ 2 + 2 * r + 1) / (2 * r * (r + 1) ^ 2) -
            (1 / (2 * r * (r + 1) ^ 2)) * (2 / (k : ℝ)) =
          ((3 * r ^ 2 + 2 * r + 1) * (k : ℝ) - 2) / (2 * r * (r + 1) ^ 2 * (k : ℝ)) := by
        field_simp [hr_ne, hr1_ne, hk_ne]
      rw [heq]
      exact div_nonneg hnum_nonneg hden_pos.le
    have hQ1_lin : Q₁ ≤ C_s * s ^ 2 + C_Q * Q₂ := by
      have hcoeff_pos : 0 < 1 / (2 * r * (r + 1) ^ 2) := by positivity
      have hmul_Q4 := mul_le_mul_of_nonneg_left hQ4_ge hcoeff_pos.le
      dsimp only [C_s, C_Q]
      linarith only [hQ1_poly, hmul_Q4]
    have hCs_nonneg : 0 ≤ C_s := by
      dsimp only [C_s]
      have hden_pos : 0 < 2 * r * (r + 1) ^ 2 * (k : ℝ) ^ 2 * (Z - 1) := by positivity
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hm_ge : (1 : ℝ) / 2 ≤ m := by
        rcases hm_cases with h | h
        · rw [h]
        · rw [h]; norm_num
      have hZ1_fac : Z - 1 = ((k : ℝ) - 1) * (1 + m * (k : ℝ)) := by
        rw [hZ_eq]; ring
      have heq :
          (r * (2 * r + 1)) / (2 * (r + 1) ^ 2) +
            (1 / (2 * r * (r + 1) ^ 2)) *
              (1 / (k : ℝ) ^ 2 - ((k : ℝ) - 1) ^ 2 / ((k : ℝ) ^ 2 * (Z - 1))) =
          (r ^ 2 * (2 * r + 1) * (k : ℝ) ^ 2 * (Z - 1) + (Z - 1) - ((k : ℝ) - 1) ^ 2) /
            (2 * r * (r + 1) ^ 2 * (k : ℝ) ^ 2 * (Z - 1)) := by
        field_simp [hr_ne, hr1_ne, hk_ne, hZ1_ne]
        ring
      have hnum_eq :
          r ^ 2 * (2 * r + 1) * (k : ℝ) ^ 2 * (Z - 1) + (Z - 1) - ((k : ℝ) - 1) ^ 2 =
            ((k : ℝ) - 1) *
              (2 * m * r * (k : ℝ) ^ 2 + (k : ℝ) * (m * ((k : ℝ) + 1) - 1) + 2) := by
        rw [hZ1_fac]
        linear_combination ((k : ℝ) - 1) * (2 * r + 1) * (k : ℝ) ^ 2 * hm_rel
      have hnum_nonneg :
          0 ≤ ((k : ℝ) - 1) *
            (2 * m * r * (k : ℝ) ^ 2 + (k : ℝ) * (m * ((k : ℝ) + 1) - 1) + 2) := by
        have hk1_pos : 0 < (k : ℝ) - 1 := by linarith only [hk2_r]
        have hterm1 : 0 ≤ 2 * m * r * (k : ℝ) ^ 2 := by positivity
        have hterm2 : 0 ≤ (k : ℝ) * (m * ((k : ℝ) + 1) - 1) := by
          have hmk1 : 1 ≤ m * ((k : ℝ) + 1) := by
            calc (1 : ℝ) ≤ (1 / 2) * (2 + 1) := by norm_num
              _ ≤ m * ((k : ℝ) + 1) :=
                  mul_le_mul hm_ge (by linarith only [hk2_r]) (by norm_num) hm_pos.le
          exact mul_nonneg hk_pos.le (by linarith only [hmk1])
        exact mul_nonneg hk1_pos.le (by linarith only [hterm1, hterm2])
      rw [heq, hnum_eq]
      exact div_nonneg hnum_nonneg hden_pos.le
    have hQ1_nk : Q₁ ≤ (n : ℝ) * (C_s * (k : ℝ) + C_Q) := by
      calc Q₁ ≤ C_s * s ^ 2 + C_Q * Q₂ := hQ1_lin
        _ ≤ C_s * ((n : ℝ) * (k : ℝ)) + C_Q * (n : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hs_sq_le hCs_nonneg)
              (mul_le_mul_of_nonneg_left hQ2_le hCQ_nonneg)
        _ = (n : ℝ) * (C_s * (k : ℝ) + C_Q) := by ring
    -- Key algebraic bound: C_s * k + C_Q ≤ (k / Z) * (1 + m * (k - 1) / r)
    have hcoeff_bound :
        C_s * (k : ℝ) + C_Q ≤
          ((k : ℝ) / Z) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))) := by
      have hsqrt_inv : Real.sqrt (m⁻¹ + (k : ℝ)) = 1 / r := by
        dsimp only [r]; rw [one_div_one_div]
      rw [hsqrt_inv]
      have hZ1_fac : Z - 1 = ((k : ℝ) - 1) * (1 + m * (k : ℝ)) := by
        rw [hZ_eq]; ring
      have hZ1_ne' : ((k : ℝ) - 1) * (1 + m * (k : ℝ)) ≠ 0 := by
        rw [← hZ1_fac]; exact hZ1_ne
      have h1mk_ne : 1 + m * (k : ℝ) ≠ 0 := by positivity
      have h1mk1_pos : 0 < 1 + m * ((k : ℝ) - 1) := by
        have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have : 0 < m * ((k : ℝ) - 1) := mul_pos hm_pos (by linarith only [hk2_r])
        linarith only [this]
      have h1mk1_ne : 1 + m * ((k : ℝ) - 1) ≠ 0 := h1mk1_pos.ne'
      have h_lhs_simp :
          C_s * (k : ℝ) + C_Q =
            ((r ^ 2 * (2 * r + 1) * (k : ℝ) ^ 2 + (3 * r ^ 2 + 2 * r + 1) * (k : ℝ) - 1) *
              (1 + m * (k : ℝ)) - ((k : ℝ) - 1)) /
              (2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ))) := by
        dsimp only [C_s, C_Q]
        rw [hZ1_fac]
        field_simp [hr_ne, hr1_ne, hk_ne, hZ1_ne', h1mk_ne]
        ring
      have h_rhs_simp :
          ((k : ℝ) / Z) * (1 + m * ((k : ℝ) - 1) * (1 / r)) =
            (2 * (k : ℝ) * (r + 1) ^ 2 * (r + m * ((k : ℝ) - 1)) * (1 + m * (k : ℝ))) /
              (2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ)) * (1 + m * ((k : ℝ) - 1))) := by
        rw [hZ_eq]
        field_simp [hr_ne, hr1_ne, hk_ne, h1mk_ne, h1mk1_ne]
      rw [h_lhs_simp, h_rhs_simp]
      have hden1_pos : 0 < 2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ)) := by positivity
      have hden2_pos :
          0 < 2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ)) * (1 + m * ((k : ℝ) - 1)) := by
        positivity
      rw [div_le_div_iff₀ hden1_pos hden2_pos]
      suffices hnum_le :
          ((r ^ 2 * (2 * r + 1) * (k : ℝ) ^ 2 + (3 * r ^ 2 + 2 * r + 1) * (k : ℝ) - 1) *
            (1 + m * (k : ℝ)) - ((k : ℝ) - 1)) * (1 + m * ((k : ℝ) - 1)) ≤
          2 * (k : ℝ) * (r + 1) ^ 2 * (r + m * ((k : ℝ) - 1)) * (1 + m * (k : ℝ)) by
        have hcommon_pos :
            0 < 2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ)) := hden1_pos
        calc (((r ^ 2 * (2 * r + 1) * (k : ℝ) ^ 2 + (3 * r ^ 2 + 2 * r + 1) * (k : ℝ) - 1) *
                (1 + m * (k : ℝ)) - ((k : ℝ) - 1)) *
              (2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ)) * (1 + m * ((k : ℝ) - 1))))
            = (((r ^ 2 * (2 * r + 1) * (k : ℝ) ^ 2 + (3 * r ^ 2 + 2 * r + 1) * (k : ℝ) - 1) *
                (1 + m * (k : ℝ)) - ((k : ℝ) - 1)) * (1 + m * ((k : ℝ) - 1))) *
                (2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ))) := by ring
          _ ≤ (2 * (k : ℝ) * (r + 1) ^ 2 * (r + m * ((k : ℝ) - 1)) * (1 + m * (k : ℝ))) *
                (2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ))) :=
              mul_le_mul_of_nonneg_right hnum_le hcommon_pos.le
          _ = 2 * (k : ℝ) * (r + 1) ^ 2 * (r + m * ((k : ℝ) - 1)) * (1 + m * (k : ℝ)) *
                (2 * r * (r + 1) ^ 2 * (k : ℝ) * (1 + m * (k : ℝ))) := by ring
      have hrem_poly :
          ∀ r' x : ℝ, r' ^ 2 * (1 + x * (k : ℝ)) - x = 0 →
            2 * (k : ℝ) * (r' + 1) ^ 2 * (r' + x * ((k : ℝ) - 1)) * (1 + x * (k : ℝ)) -
              (((r' ^ 2 * (2 * r' + 1) * (k : ℝ) ^ 2 + (3 * r' ^ 2 + 2 * r' + 1) * (k : ℝ) - 1) *
                (1 + x * (k : ℝ)) - ((k : ℝ) - 1)) * (1 + x * ((k : ℝ) - 1))) = 0 := by
        intro r' x hx
        linear_combination
          (((k : ℝ) - 1) * (1 - (1 + x * (k : ℝ)) * ((2 * r' + 1) * (k : ℝ) + 1))) * hx
      have hrem := hrem_poly r m hm_rel
      linarith only [hrem]
    have hS1_upper :
        ∑ i : Fin n, ∑ j : Fin n, ‖⟪w i, w j⟫_𝕜‖ ≤
          (n : ℝ) * (((k : ℝ) / Z) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ)))) := by
      rw [hS1_eq_Q1]
      exact le_trans hQ1_nk (mul_le_mul_of_nonneg_left hcoeff_bound hn_pos.le)
    have hcombined :
        (1 + M) * (k : ℝ) ≤
          M * ((n : ℝ) * (((k : ℝ) / Z) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))))) :=
      le_trans hS1_lower (mul_le_mul_of_nonneg_left hS1_upper hM_nn)
    have h_step2 :
        (1 + M) * Z ≤ M * ((n : ℝ) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ)))) := by
      have hmulZ := mul_le_mul_of_nonneg_left hcombined hZ_pos.le
      have hlhs_eq :
          Z * ((1 + M) * (k : ℝ)) = ((1 + M) * Z) * (k : ℝ) := by ring
      have hrhs_eq :
          Z * (M * ((n : ℝ) * (((k : ℝ) / Z) *
            (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ)))))) =
          (M * ((n : ℝ) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))))) * (k : ℝ) := by
        field_simp [hZ_ne]
      rw [hlhs_eq, hrhs_eq] at hmulZ
      exact (mul_le_mul_iff_of_pos_right hk_pos).mp hmulZ
    have hden_pos :
        0 < (n : ℝ) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))) - Z := by
      have hrad_gt1 : 1 < m⁻¹ + (k : ℝ) := by
        have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
        linarith only [hk2_r, hinv_pos]
      have hsqrt_gt1 : 1 < Real.sqrt (m⁻¹ + (k : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one hrad_gt1
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hmk_pos : 0 < m * ((k : ℝ) - 1) := mul_pos hm_pos (by linarith only [hk2_r])
      have hfac_gt : 1 + m * ((k : ℝ) - 1) <
          1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ)) := by
        have hmul := mul_lt_mul_of_pos_left hsqrt_gt1 hmk_pos
        linarith only [hmul]
      have hZ_lt_n : Z < (n : ℝ) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))) := by
        rw [hZ_eq]
        calc (k : ℝ) * (1 + m * ((k : ℝ) - 1))
            < (n : ℝ) * (1 + m * ((k : ℝ) - 1)) :=
              mul_lt_mul_of_pos_right hkn_lt (by linarith only [hmk_pos])
          _ < (n : ℝ) * (1 + m * ((k : ℝ) - 1) * Real.sqrt (m⁻¹ + (k : ℝ))) :=
              mul_lt_mul_of_pos_left hfac_gt hn_pos
      linarith only [hZ_lt_n]
    rw [div_le_iff₀ hden_pos]
    linarith only [h_step2]

end BukhCoxBound

end Papers.arxiv_2109_09296
