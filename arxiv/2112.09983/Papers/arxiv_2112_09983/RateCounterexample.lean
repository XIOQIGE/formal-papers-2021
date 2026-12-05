module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_09983.RateOfConvergence

/-!
# Counterexample to Unconditional Ratio Convergence (`arXiv:2112.09983`, Theorem 13)

Constructs an explicit non-equilibrium positive solution of
$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ at $m = 2$, $p = 4/9 \in (0, 1/2)$
(`exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio`) for which:
1. $y_n \to \bar{y} = 4/3$ as $n \to \infty$ (by Theorem 11);
2. the characteristic polynomial of Eq. (22) is $\lambda^3 + \frac{1}{2}\lambda^2 - \frac{1}{4} =
   (\lambda - \frac{1}{2})(\lambda^2 + \lambda + \frac{1}{2})$, whose complex conjugate roots
   $\mu = \frac{-1 + i}{2}$ and $\bar{\mu} = \frac{-1 - i}{2}$ share equal modulus $1 / \sqrt{2}$;
3. Pituk's root-test rate equals $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = 1 / \sqrt{2}$; and
4. the consecutive error ratio $\left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right|$ does not
   converge as $n \to \infty$.

## Main declarations

- `exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio`: counterexample at $m = 2, p = 4/9$.

## Source correspondence

Addresses `main.tex` (`arXiv:2112.09983v1`), Section 6,
Theorem 13 (lines 605–618); see also `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Dynamics
open scoped Topology Matrix Polynomial

namespace Papers.arxiv_2112_09983

section Counterexample

private noncomputable def lyapEnergy (x y z : ℝ) : ℝ :=
  1000 * (2 * x + 2 * y + z) ^ 2 +
    96 * ((x + (1 / 2) * y + (1 / 2) * (y + (1 / 2) * z)) ^ 2 + (1 / 4) * (y + (1 / 2) * z) ^ 2)

private lemma lyapEnergy_nonneg (x y z : ℝ) : 0 ≤ lyapEnergy x y z := by
  dsimp only [lyapEnergy]; positivity

private lemma sq_le_lyapEnergy (x y z : ℝ) :
    x ^ 2 ≤ lyapEnergy x y z ∧ y ^ 2 ≤ lyapEnergy x y z ∧ z ^ 2 ≤ lyapEnergy x y z := by
  dsimp only [lyapEnergy]
  set u : ℝ := 2 * x + 2 * y + z
  set v : ℝ := x + (1 / 2) * y
  set w : ℝ := y + (1 / 2) * z
  have hx_eq : x = (1 / 2) * u - w := by dsimp only [u, w]; ring
  have hy_eq : y = -u + 2 * v + 2 * w := by dsimp only [u, v, w]; ring
  have hz_eq : z = 2 * u - 4 * v - 2 * w := by dsimp only [u, v, w]; ring
  have hv_sq : v ^ 2 ≤ 2 * ((v + (1 / 2) * w) ^ 2 + (1 / 4) * w ^ 2) := by
    nlinarith [sq_nonneg (v + w)]
  have hw_sq : w ^ 2 ≤ 4 * ((v + (1 / 2) * w) ^ 2 + (1 / 4) * w ^ 2) := by
    nlinarith [sq_nonneg (v + (1 / 2) * w)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hx_eq]
    nlinarith [sq_nonneg u, sq_nonneg w, sq_nonneg ((1 / 2) * u + w), hv_sq, hw_sq]
  · rw [hy_eq]
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, sq_nonneg (u + 2 * v),
      sq_nonneg (u + 2 * w), sq_nonneg (v - w), hv_sq, hw_sq]
  · rw [hz_eq]
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, sq_nonneg (u + 2 * v),
      sq_nonneg (u + w), sq_nonneg (2 * v - w), hv_sq, hw_sq]

private lemma lyap_quad_ineq (u v w g : ℝ) :
    1000 * ((1 / 2) * u + 2 * g) ^ 2 +
      96 * (((1 / 2) * u - v - (1 / 2) * w + g + (1 / 2) * v) ^ 2 + (1 / 4) * v ^ 2) ≤
      (231 / 400) * (1000 * u ^ 2 + 96 * ((v + (1 / 2) * w) ^ 2 + (1 / 4) * w ^ 2)) +
        60000 * g ^ 2 := by
  have h1 : 1000 * ((1 / 2) * u + 2 * g) ^ 2 ≤ 275 * u ^ 2 + 44000 * g ^ 2 := by
    nlinarith [sq_nonneg (u - 40 * g)]
  have h2 :
      96 * (((1 / 2) * u - v - (1 / 2) * w + g + (1 / 2) * v) ^ 2 + (1 / 4) * v ^ 2) ≤
      300 * u ^ 2 + (11 / 20) * (96 * ((v + (1 / 2) * w) ^ 2 + (1 / 4) * w ^ 2)) +
        8800 * g ^ 2 := by
    have hlhs : 96 * (((1 / 2) * u - v - (1 / 2) * w + g + (1 / 2) * v) ^ 2 + (1 / 4) * v ^ 2) =
        24 * ((u + 2 * g) - (v + w)) ^ 2 + 24 * v ^ 2 := by ring
    have hrhs : 96 * ((v + (1 / 2) * w) ^ 2 + (1 / 4) * w ^ 2) = 48 * ((v + w) ^ 2 + v ^ 2) := by
      ring
    have ham : ((u + 2 * g) - (v + w)) ^ 2 ≤ (11 / 10) * (v + w) ^ 2 + 11 * (u + 2 * g) ^ 2 := by
      nlinarith [sq_nonneg (10 * (u + 2 * g) + (v + w))]
    have hu2g : 264 * (u + 2 * g) ^ 2 ≤ 300 * u ^ 2 + 8800 * g ^ 2 := by
      nlinarith [sq_nonneg (6 * u - 88 * g)]
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg v, sq_nonneg (v + w)]
  have hq_nn : 0 ≤ (v + (1 / 2) * w) ^ 2 + (1 / 4) * w ^ 2 := by positivity
  nlinarith [sq_nonneg u, sq_nonneg g]

private lemma lyapEnergy_step_le (x y z g : ℝ) :
    lyapEnergy (-(1 / 2) * x + (1 / 4) * z + g) x y ≤
      (231 / 400) * lyapEnergy x y z + 60000 * g ^ 2 := by
  dsimp only [lyapEnergy]
  set u : ℝ := 2 * x + 2 * y + z
  set v : ℝ := x + (1 / 2) * y
  set w : ℝ := y + (1 / 2) * z
  have hu' : 2 * (-(1 / 2) * x + (1 / 4) * z + g) + 2 * x + y = (1 / 2) * u + 2 * g := by
    dsimp only [u]; ring
  have hv' : (-(1 / 2) * x + (1 / 4) * z + g) + (1 / 2) * x =
      (1 / 2) * u - v - (1 / 2) * w + g := by
    dsimp only [u, v, w]; ring
  rw [hu', hv']
  exact lyap_quad_ineq u v w g

private lemma remainder_abs_le_three_lyap {y e0 em2 : ℝ} (he0_eq : y = 4 / 3 + e0)
    {E : ℝ} (hE_small : E ≤ 1 / 10 ^ 12) (he0_sq : e0 ^ 2 ≤ E) (hem2_sq : em2 ^ 2 ≤ E) :
    |(e0 * (3 * y + 2) / (6 * y ^ 2)) * e0 +
      (-e0 * (3 * y + 4) / (12 * y ^ 2)) * em2| ≤ 3 * E := by
  have he_abs : |e0| ≤ 1 / 10 ^ 6 := by
    have hsq : |e0| ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg e0]
  have hy_lo : 1 < y := by
    have h1 : -(1 / 10 ^ 6 : ℝ) ≤ e0 := (abs_le.mp he_abs).1
    linarith
  have hy_hi : y ≤ 2 := by
    have h2 : e0 ≤ 1 / 10 ^ 6 := (abs_le.mp he_abs).2
    linarith
  have hc1_abs : |e0 * (3 * y + 2) / (6 * y ^ 2)| ≤ 2 * |e0| := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 3 * y + 2),
      abs_of_pos (by positivity : 0 < 6 * y ^ 2)]
    have hden : (6 : ℝ) ≤ 6 * y ^ 2 := by nlinarith
    have hnum : |e0| * (3 * y + 2) ≤ 8 * |e0| := by nlinarith [abs_nonneg e0]
    calc |e0| * (3 * y + 2) / (6 * y ^ 2) ≤ (8 * |e0|) / 6 :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ ≤ 2 * |e0| := by linarith [abs_nonneg e0]
  have hc2_abs : |-e0 * (3 * y + 4) / (12 * y ^ 2)| ≤ |e0| := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3 * y + 4),
      abs_of_pos (by positivity : 0 < 12 * y ^ 2)]
    have hden : (12 : ℝ) ≤ 12 * y ^ 2 := by nlinarith
    have hnum : |e0| * (3 * y + 4) ≤ 10 * |e0| := by nlinarith [abs_nonneg e0]
    calc |e0| * (3 * y + 4) / (12 * y ^ 2) ≤ (10 * |e0|) / 12 :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ ≤ |e0| := by linarith [abs_nonneg e0]
  have htri := abs_add_le
    ((e0 * (3 * y + 2) / (6 * y ^ 2)) * e0)
    ((-e0 * (3 * y + 4) / (12 * y ^ 2)) * em2)
  rw [abs_mul, abs_mul] at htri
  have ht1 : |e0 * (3 * y + 2) / (6 * y ^ 2)| * |e0| ≤ 2 * E := by
    have hmul := mul_le_mul_of_nonneg_right hc1_abs (abs_nonneg e0)
    rw [mul_assoc, ← sq, sq_abs] at hmul
    linarith
  have ht2 : |-e0 * (3 * y + 4) / (12 * y ^ 2)| * |em2| ≤ E := by
    have hmul := mul_le_mul_of_nonneg_right hc2_abs (abs_nonneg em2)
    have habs_prod : |e0| * |em2| ≤ E := by
      nlinarith [sq_nonneg (|e0| - |em2|), sq_abs e0, sq_abs em2]
    linarith
  linarith

private lemma limsup_eq_of_tendsto_abs_ratio {f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (htend : Tendsto (fun n : ℕ ↦ |f (n + 1) / f n|) atTop (𝓝 L)) :
    Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop = L := by
  have hfn_ne : ∀ᶠ n : ℕ in atTop, f n ≠ 0 := by
    refine (htend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))).mono fun n hn h0 ↦ ?_
    simp [h0] at hn
    linarith
  have habs_pos : ∀ᶠ n : ℕ in atTop, 0 < |f n| := hfn_ne.mono fun _ h ↦ abs_pos.mpr h
  have hratio : Tendsto (fun n : ℕ ↦ |f (n + 1)| / |f n|) atTop (𝓝 L) := by
    simpa only [abs_div] using htend
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) := by
    rcases eventually_atTop.mp
      ((hratio.eventually (Iio_mem_nhds (by linarith : L < L + 1))).and habs_pos) with ⟨N, hN⟩
    let M : ℝ := max (|f N|) 1
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    have hL1_ge1 : 1 ≤ max (L + 1) 1 := le_max_right _ _
    have hL1_pos : 0 < max (L + 1) 1 := lt_of_lt_of_le zero_lt_one hL1_ge1
    have hgrow : ∀ k : ℕ, |f (N + k)| ≤ M * (max (L + 1) 1) ^ k := by
      intro k
      induction k with
      | zero => simp [M]
      | succ k ih =>
        obtain ⟨hk_lt, hk_pos⟩ := hN (N + k) (by omega)
        have hstep : |f (N + k + 1)| ≤ max (L + 1) 1 * |f (N + k)| :=
          (div_le_iff₀ hk_pos).mp (hk_lt.le.trans (le_max_left _ _))
        rw [Nat.add_succ]
        calc |f (N + k + 1)| ≤ max (L + 1) 1 * |f (N + k)| := hstep
          _ ≤ max (L + 1) 1 * (M * (max (L + 1) 1) ^ k) :=
              mul_le_mul_of_nonneg_left ih hL1_pos.le
          _ = M * (max (L + 1) 1) ^ (k + 1) := by rw [pow_succ']; ring
    refine ⟨M * max (L + 1) 1, (eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfn_le : |f n| ≤ (M * max (L + 1) 1) ^ n := by
      have hk := hgrow (n - N)
      rw [Nat.add_sub_cancel' hnN] at hk
      calc |f n| ≤ M * (max (L + 1) 1) ^ (n - N) := hk
        _ ≤ M ^ n * (max (L + 1) 1) ^ n := by
            refine mul_le_mul ?_ (pow_le_pow_right₀ hL1_ge1 (Nat.sub_le n N)) (by positivity)
              (by positivity)
            simpa only [pow_one] using pow_le_pow_right₀ hM_ge1 hn1
        _ = (M * max (L + 1) 1) ^ n := (mul_pow _ _ _).symm
    calc |f n| ^ ((1 : ℝ) / (n : ℝ)) ≤ ((M * max (L + 1) 1) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) hfn_le (by positivity)
      _ = M * max (L + 1) 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hle : Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop ≤ L := by
    refine (Filter.limsup_le_iff' hcob).mpr fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_trans hL hc
    set c' : ℝ := (L + c) / 2 with hc'
    have hc'_pos : 0 < c' := by linarith
    have hc'_lt : c' < c := by linarith
    rcases eventually_atTop.mp
      ((hratio.eventually (Iio_mem_nhds (by linarith : L < c'))).and habs_pos) with ⟨N, hN⟩
    have hpow : ∀ k : ℕ, |f (N + k)| ≤ |f N| * c' ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨hk_lt, hk_pos⟩ := hN (N + k) (by omega)
        have hstep : |f (N + k + 1)| ≤ c' * |f (N + k)| := (div_le_iff₀ hk_pos).mp hk_lt.le
        rw [Nat.add_succ]
        calc |f (N + k + 1)| ≤ c' * |f (N + k)| := hstep
          _ ≤ c' * (|f N| * c' ^ k) := mul_le_mul_of_nonneg_left ih hc'_pos.le
          _ = |f N| * c' ^ (k + 1) := by rw [pow_succ']; ring
    let C : ℝ := max (|f N| / c' ^ N) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hC_tend : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / (n : ℝ)) * c') atTop (𝓝 (1 * c')) := by
      have h0 := ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const c'
      rwa [Real.rpow_zero] at h0
    rw [one_mul] at hC_tend
    refine ((hC_tend.eventually (Iio_mem_nhds hc'_lt)).and (eventually_ge_atTop (max N 1))).mono
      fun n ⟨hCn, hn⟩ ↦ ?_
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfn_le : |f n| ≤ (C ^ ((1 : ℝ) / (n : ℝ)) * c') ^ n := by
      have hk := hpow (n - N)
      rw [Nat.add_sub_cancel' hnN] at hk
      have hc'N : c' ^ N ≠ 0 := pow_ne_zero N hc'_pos.ne'
      calc |f n| ≤ |f N| * c' ^ (n - N) := hk
        _ = (|f N| / c' ^ N) * c' ^ n := by
            rw [div_mul_eq_mul_div]
            exact (eq_div_iff hc'N).mpr (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hnN])
        _ ≤ C * c' ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = (C ^ ((1 : ℝ) / (n : ℝ)) * c') ^ n := by
            rw [mul_pow, ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC_pos.le,
              one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hbase_nn : 0 ≤ C ^ ((1 : ℝ) / (n : ℝ)) * c' := by positivity
    calc |f n| ^ ((1 : ℝ) / (n : ℝ)) ≤ ((C ^ ((1 : ℝ) / (n : ℝ)) * c') ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) hfn_le (by positivity)
      _ = C ^ ((1 : ℝ) / (n : ℝ)) * c' := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ c := hCn.le
  have hge : L ≤ Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ : ℝ := max (L - ε / 2) (L / 2) with hδ
    have hδ_pos : 0 < δ := lt_of_lt_of_le (half_pos hL) (le_max_right _ _)
    have hδ_lt_L : δ < L := max_lt (by linarith) (half_lt_self hL)
    rcases eventually_atTop.mp ((hratio.eventually (Ioi_mem_nhds hδ_lt_L)).and habs_pos) with
      ⟨N, hN⟩
    set N₀ : ℕ := max N 1 with hN0
    have hfN0_pos : 0 < |f N₀| := (hN N₀ (le_max_left N 1)).2
    have hpow : ∀ k : ℕ, |f N₀| * δ ^ k ≤ |f (N₀ + k)| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨hk_gt, hk_pos⟩ := hN (N₀ + k) (by omega)
        have hstep : δ * |f (N₀ + k)| ≤ |f (N₀ + k + 1)| := (le_div_iff₀ hk_pos).mp hk_gt.le
        rw [Nat.add_succ]
        calc |f N₀| * δ ^ (k + 1) = δ * (|f N₀| * δ ^ k) := by rw [pow_succ']; ring
          _ ≤ δ * |f (N₀ + k)| := mul_le_mul_of_nonneg_left ih hδ_pos.le
          _ ≤ |f (N₀ + k + 1)| := hstep
    let C : ℝ := min (|f N₀| / δ ^ N₀) 1
    have hC_pos : 0 < C := lt_min (div_pos hfN0_pos (pow_pos hδ_pos N₀)) zero_lt_one
    have hC_tend : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / (n : ℝ)) * δ) atTop (𝓝 (1 * δ)) := by
      have h0 := ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const δ
      rwa [Real.rpow_zero] at h0
    rw [one_mul] at hC_tend
    have hsub : L - ε / 2 ≤ Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
      have hδ_le_lim : δ ≤ Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        have hev : ∀ᶠ n : ℕ in atTop, δ - η / 2 < |f n| ^ ((1 : ℝ) / (n : ℝ)) := by
          refine ((hC_tend.eventually (Ioi_mem_nhds (by linarith : δ - η / 2 < δ))).and
            (eventually_ge_atTop N₀)).mono fun n ⟨hCn, hn⟩ ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 1 ≤ n := (le_max_right N 1).trans hn
            positivity
          have hfn_ge : (C ^ ((1 : ℝ) / (n : ℝ)) * δ) ^ n ≤ |f n| := by
            have hk := hpow (n - N₀)
            rw [Nat.add_sub_cancel' hn] at hk
            have hδN0 : δ ^ N₀ ≠ 0 := pow_ne_zero N₀ hδ_pos.ne'
            calc (C ^ ((1 : ℝ) / (n : ℝ)) * δ) ^ n = C * δ ^ n := by
                  rw [mul_pow, ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC_pos.le,
                    one_div_mul_cancel hn_pos.ne', Real.rpow_one]
              _ ≤ (|f N₀| / δ ^ N₀) * δ ^ n :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
              _ = |f N₀| * δ ^ (n - N₀) := by
                  rw [div_mul_eq_mul_div]
                  exact (div_eq_iff hδN0).mpr (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn])
              _ ≤ |f n| := hk
          have hbase_nn : 0 ≤ C ^ ((1 : ℝ) / (n : ℝ)) * δ := by positivity
          calc δ - η / 2 < C ^ ((1 : ℝ) / (n : ℝ)) * δ := hCn
            _ = ((C ^ ((1 : ℝ) / (n : ℝ)) * δ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
                  mul_one_div_cancel hn_pos.ne', Real.rpow_one]
            _ ≤ |f n| ^ ((1 : ℝ) / (n : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hfn_ge (by positivity)
        have hlim_ge :
            δ - η / 2 ≤ Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
          convert Filter.le_limsup_of_frequently_le (hev.frequently.mono fun _ h ↦ h.le) hbdd
        linarith
      exact (le_max_left (L - ε / 2) (L / 2)).trans hδ_le_lim
    linarith
  exact le_antisymm hle hge

private noncomputable def ceInit : Fin 3 → ℝ := ![4 / 3, 4 / 3, 4 / 3 + 1 / 10 ^ 8]

private noncomputable def ceSol : ℤ → ℝ := reducedRatOrbit (4 / 9) 2 ceInit

private noncomputable def ceErr (k : ℤ) : ℝ := ceSol k - 4 / 3

private noncomputable def ceRem (n : ℕ) : ℝ :=
  ceErr ((n : ℤ) + 1) - (-(1 / 2) * ceErr (n : ℤ) + (1 / 4) * ceErr ((n : ℤ) - 2))

private noncomputable def ceEnergy (n : ℕ) : ℝ :=
  lyapEnergy (ceErr (n : ℤ)) (ceErr ((n : ℤ) - 1)) (ceErr ((n : ℤ) - 2))

private noncomputable def ceMu : ℂ := (-1 + Complex.I) / 2

private noncomputable def ceProj (n : ℕ) : ℂ :=
  (ceErr (n : ℤ) : ℂ) + (Complex.I / 2) * (ceErr ((n : ℤ) - 1) : ℂ) -
    ((1 + Complex.I) / 4) * (ceErr ((n : ℤ) - 2) : ℂ)

private lemma ceSol_isSol : IsReducedRatDelaySol (4 / 9) 2 ceSol := by
  refine isReducedRatDelaySol_reducedRatOrbit fun i ↦ ?_
  fin_cases i <;> dsimp [ceInit] <;> norm_num

private lemma ceEq_val : reducedRatEq (4 / 9) = 4 / 3 := by
  rw [reducedRatEq_def]
  have hsq : √(1 + 4 * (4 / 9 : ℝ)) = 5 / 3 := by
    rw [show (1 + 4 * (4 / 9 : ℝ)) = (5 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]; norm_num

private lemma ceErr_init :
    ceErr (-2) = 0 ∧ ceErr (-1) = 0 ∧ ceErr 0 = 1 / 10 ^ 8 := by
  have h0 : ceSol (-2) = 4 / 3 := by
    simpa [ceSol, ceInit] using reducedRatOrbit_init (4 / 9) 2 ceInit 0
  have h1 : ceSol (-1) = 4 / 3 := by
    simpa [ceSol, ceInit] using reducedRatOrbit_init (4 / 9) 2 ceInit 1
  have h2 : ceSol 0 = 4 / 3 + 1 / 10 ^ 8 := by
    simpa [ceSol, ceInit] using reducedRatOrbit_init (4 / 9) 2 ceInit 2
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [ceErr] <;> linarith

private lemma ceRem_formula (n : ℕ) :
    ceRem n =
      (ceErr (n : ℤ) * (3 * ceSol (n : ℤ) + 2) / (6 * (ceSol (n : ℤ)) ^ 2)) * ceErr (n : ℤ) +
        (-ceErr (n : ℤ) * (3 * ceSol (n : ℤ) + 4) / (12 * (ceSol (n : ℤ)) ^ 2)) *
          ceErr ((n : ℤ) - 2) := by
  have herr := ceSol_isSol.err_step_identity (by norm_num : (0 : ℝ) < 4 / 9) n
  simp only [reducedRatErrSeq_apply, ceEq_val] at herr
  have hyn_ne : ceSol (n : ℤ) ≠ 0 :=
    ceSol_isSol.ne_zero_of_ge (by norm_num : (0 : ℝ) < 4 / 9) (by omega)
  have hyn_eq : ceSol (n : ℤ) = 4 / 3 + ceErr (n : ℤ) := by dsimp [ceErr]; ring
  have hlin : ceErr ((n : ℤ) + 1) =
      -((4 / 9) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) * ceErr (n : ℤ) -
      (-(4 / 9) / (ceSol (n : ℤ)) ^ 2) * ceErr ((n : ℤ) - 2) := by
    dsimp [ceErr]; linarith
  have hc1 : -((4 / 9) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) + 1 / 2 =
      ceErr (n : ℤ) * (3 * ceSol (n : ℤ) + 2) / (6 * (ceSol (n : ℤ)) ^ 2) := by
    dsimp only [ceErr]
    field_simp
    ring
  have hc2 : (4 / 9) / (ceSol (n : ℤ)) ^ 2 - 1 / 4 =
      -ceErr (n : ℤ) * (3 * ceSol (n : ℤ) + 4) / (12 * (ceSol (n : ℤ)) ^ 2) := by
    dsimp only [ceErr]
    field_simp
    ring
  dsimp only [ceRem]
  rw [hlin]
  calc -((4 / 9) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) * ceErr (n : ℤ) -
          (-(4 / 9) / (ceSol (n : ℤ)) ^ 2) * ceErr ((n : ℤ) - 2) -
          (-(1 / 2) * ceErr (n : ℤ) + (1 / 4) * ceErr ((n : ℤ) - 2))
      = (-((4 / 9) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) + 1 / 2) *
          ceErr (n : ℤ) +
          ((4 / 9) / (ceSol (n : ℤ)) ^ 2 - 1 / 4) * ceErr ((n : ℤ) - 2) := by ring
    _ = _ := by rw [hc1, hc2]

private lemma ceEnergy_bound (n : ℕ) : ceEnergy n ≤ (1 / 10 ^ 12) * (3 / 5 : ℝ) ^ n := by
  induction n with
  | zero =>
    obtain ⟨hm2, hm1, h0⟩ := ceErr_init
    dsimp only [ceEnergy, lyapEnergy]
    simp only [Nat.cast_zero, zero_sub]
    rw [h0, hm1, hm2]; norm_num
  | succ n ih =>
    have hEn_nn : 0 ≤ ceEnergy n := lyapEnergy_nonneg _ _ _
    have hEn_small : ceEnergy n ≤ 1 / 10 ^ 12 :=
      ih.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    have ⟨hx2, _, hz2⟩ :=
      sq_le_lyapEnergy (ceErr (n : ℤ)) (ceErr ((n : ℤ) - 1)) (ceErr ((n : ℤ) - 2))
    have hg_abs : |ceRem n| ≤ 3 * ceEnergy n := by
      rw [ceRem_formula n]
      exact remainder_abs_le_three_lyap (by dsimp [ceErr]; ring) hEn_small hx2 hz2
    have hg_sq : ceRem n ^ 2 ≤ 9 * (ceEnergy n) ^ 2 := by
      calc ceRem n ^ 2 = |ceRem n| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * ceEnergy n) ^ 2 := by nlinarith [abs_nonneg (ceRem n)]
        _ = 9 * (ceEnergy n) ^ 2 := by ring
    have hstep : ceEnergy (n + 1) ≤ (231 / 400) * ceEnergy n + 60000 * ceRem n ^ 2 := by
      dsimp only [ceEnergy]
      have h1 : ceErr (((n + 1 : ℕ) : ℤ)) =
          -(1 / 2) * ceErr (n : ℤ) + (1 / 4) * ceErr ((n : ℤ) - 2) + ceRem n := by
        dsimp only [ceRem]; push_cast; ring
      have h2 : ceErr (((n + 1 : ℕ) : ℤ) - 1) = ceErr (n : ℤ) := by congr 1; push_cast; ring
      have h3 : ceErr (((n + 1 : ℕ) : ℤ) - 2) = ceErr ((n : ℤ) - 1) := by
        congr 1; push_cast; ring
      rw [h1, h2, h3]
      exact lyapEnergy_step_le (ceErr (n : ℤ)) (ceErr ((n : ℤ) - 1)) (ceErr ((n : ℤ) - 2)) (ceRem n)
    have hquad : 60000 * ceRem n ^ 2 ≤ (9 / 400) * ceEnergy n := by
      have : 60000 * (9 * (ceEnergy n) ^ 2) ≤ (9 / 400) * ceEnergy n := by nlinarith
      linarith
    calc ceEnergy (n + 1) ≤ (3 / 5) * ceEnergy n := by linarith
      _ ≤ (3 / 5) * ((1 / 10 ^ 12) * (3 / 5 : ℝ) ^ n) := by linarith
      _ = (1 / 10 ^ 12) * (3 / 5 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring

private lemma ceMu_norm_sq : ‖ceMu‖ ^ 2 = 1 / 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  dsimp only [ceMu]
  norm_num [Complex.normSq_add, Complex.normSq_div]

private lemma ceMu_norm : ‖ceMu‖ = 1 / √2 := by
  have h1 : ‖ceMu‖ = √(1 / 2) := by rw [← ceMu_norm_sq, Real.sqrt_sq (norm_nonneg ceMu)]
  rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma ceProj_lower (N : ℕ) : (9 / 10 ^ 9 : ℝ) * ‖ceMu‖ ^ N ≤ ‖ceProj N‖ := by
  have hμ_pos : 0 < ‖ceMu‖ := by rw [ceMu_norm]; positivity
  have hμ_ne : ceMu ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  have hstep : ∀ n : ℕ, ceProj (n + 1) - ceMu * ceProj n = (ceRem n : ℂ) := by
    intro n
    dsimp only [ceProj, ceMu, ceRem]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by omega]
    push_cast
    linear_combination
      (-(ceErr ((n : ℤ) - 1) : ℂ) / 4 + (ceErr ((n : ℤ) - 2) : ℂ) / 8) * Complex.I_sq
  have htel : ceProj N / ceMu ^ N - ceProj 0 =
      ∑ n ∈ Finset.range N, (ceRem n : ℂ) / ceMu ^ (n + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hterm : ceProj (N + 1) / ceMu ^ (N + 1) - ceProj N / ceMu ^ N =
          (ceRem N : ℂ) / ceMu ^ (N + 1) := by
        have hN0 : ceMu ^ N ≠ 0 := pow_ne_zero N hμ_ne
        field_simp [hμ_ne, hN0]
        rw [pow_succ, ← hstep N]
        ring
      linear_combination hterm
  have hterm_le : ∀ n : ℕ,
      ‖(ceRem n : ℂ) / ceMu ^ (n + 1)‖ ≤ (6 / 10 ^ 12 : ℝ) * (9 / 10 : ℝ) ^ n := by
    intro n
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hg_abs : |ceRem n| ≤ (3 / 10 ^ 12) * (3 / 5 : ℝ) ^ n := by
      have hEn := ceEnergy_bound n
      have hEn_small : ceEnergy n ≤ 1 / 10 ^ 12 :=
        hEn.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
      have ⟨hx2, _, hz2⟩ :=
        sq_le_lyapEnergy (ceErr (n : ℤ)) (ceErr ((n : ℤ) - 1)) (ceErr ((n : ℤ) - 2))
      have hg3 : |ceRem n| ≤ 3 * ceEnergy n := by
        rw [ceRem_formula n]
        exact remainder_abs_le_three_lyap (by dsimp [ceErr]; ring) hEn_small hx2 hz2
      linarith
    have hratio_pow : (3 / 5 : ℝ) ^ n ≤ ((9 / 10 : ℝ) * ‖ceMu‖) ^ n := by
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have hsq : (3 / 5 : ℝ) ^ 2 ≤ ((9 / 10 : ℝ) * ‖ceMu‖) ^ 2 := by
        rw [mul_pow, ceMu_norm_sq]; norm_num
      nlinarith
    have hμ_ge_half : (1 / 2 : ℝ) ≤ ‖ceMu‖ := by
      have : (1 / 2 : ℝ) ^ 2 ≤ ‖ceMu‖ ^ 2 := by rw [ceMu_norm_sq]; norm_num
      nlinarith
    calc |ceRem n| / ‖ceMu‖ ^ (n + 1)
        ≤ ((3 / 10 ^ 12) * ((9 / 10 : ℝ) * ‖ceMu‖) ^ n) / (‖ceMu‖ ^ n * ‖ceMu‖) := by
          rw [pow_succ]
          exact div_le_div_of_nonneg_right (hg_abs.trans (by linarith)) (by positivity)
      _ = ((3 / 10 ^ 12) / ‖ceMu‖) * (9 / 10 : ℝ) ^ n := by
          rw [mul_pow]; field_simp [hμ_pos.ne']
      _ ≤ (6 / 10 ^ 12) * (9 / 10 : ℝ) ^ n := by
          have hdiv : (3 / 10 ^ 12 : ℝ) / ‖ceMu‖ ≤ 6 / 10 ^ 12 := by
            rw [div_le_iff₀ hμ_pos]; linarith
          exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hgeom : ∑ n ∈ Finset.range N, (9 / 10 : ℝ) ^ n ≤ 10 := by
    rw [geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (9 / 10 : ℝ) ^ N := by positivity
    have hden : (9 / 10 : ℝ) - 1 = -(1 / 10) := by norm_num
    rw [hden]
    linarith
  have hsum_bound : ‖∑ n ∈ Finset.range N, (ceRem n : ℂ) / ceMu ^ (n + 1)‖ ≤ 1 / 10 ^ 9 := by
    calc ‖∑ n ∈ Finset.range N, (ceRem n : ℂ) / ceMu ^ (n + 1)‖
        ≤ ∑ n ∈ Finset.range N, ‖(ceRem n : ℂ) / ceMu ^ (n + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (6 / 10 ^ 12 : ℝ) * (9 / 10 : ℝ) ^ n :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = (6 / 10 ^ 12 : ℝ) * ∑ n ∈ Finset.range N, (9 / 10 : ℝ) ^ n := by rw [← Finset.mul_sum]
      _ ≤ (6 / 10 ^ 12 : ℝ) * 10 := by linarith
      _ ≤ 1 / 10 ^ 9 := by norm_num
  have hL0_norm : ‖ceProj 0‖ = 1 / 10 ^ 8 := by
    obtain ⟨hm2, hm1, h0⟩ := ceErr_init
    have hL0 : ceProj 0 = ((1 / 10 ^ 8 : ℝ) : ℂ) := by
      dsimp only [ceProj]; simp only [Nat.cast_zero, zero_sub]; rw [h0, hm1, hm2]; simp
    rw [hL0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hdiff : ‖ceProj 0‖ - ‖ceProj N / ceMu ^ N‖ ≤ ‖ceProj N / ceMu ^ N - ceProj 0‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le (ceProj 0) (ceProj N / ceMu ^ N)
  rw [htel, hL0_norm, norm_div, norm_pow] at hdiff
  have hdiv_ge : (9 / 10 ^ 9 : ℝ) ≤ ‖ceProj N‖ / ‖ceMu‖ ^ N := by linarith
  rwa [le_div_iff₀ (pow_pos hμ_pos N)] at hdiv_ge

private lemma ceProj_tri (k : ℕ) :
    ‖ceProj (k + 2)‖ ≤
      |ceErr ((k + 2 : ℕ) : ℤ)| + (1 / 2) * |ceErr ((k + 1 : ℕ) : ℤ)| +
        (1 / 2) * |ceErr (k : ℤ)| := by
  dsimp only [ceProj]
  have h1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have h2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
  rw [h1, h2]
  have ht1 := norm_sub_le
    ((ceErr ((k + 2 : ℕ) : ℤ) : ℂ) + (Complex.I / 2) * (ceErr ((k + 1 : ℕ) : ℤ) : ℂ))
    (((1 + Complex.I) / 4) * (ceErr (k : ℤ) : ℂ))
  have ht2 := norm_add_le (ceErr ((k + 2 : ℕ) : ℤ) : ℂ)
    ((Complex.I / 2) * (ceErr ((k + 1 : ℕ) : ℤ) : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht1
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at ht2
  have hn1 : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have hn2 : ‖(1 + Complex.I) / 4‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]; norm_num [Complex.normSq_add]
    nlinarith [norm_nonneg (1 + Complex.I : ℂ)]
  rw [hn1] at ht2
  nlinarith [abs_nonneg (ceErr (k : ℤ))]

private lemma ceLimsup_ge :
    1 / √2 ≤ Filter.limsup (fun n : ℕ ↦ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ))) :=
    ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have ⟨hx2, _, _⟩ :=
        sq_le_lyapEnergy (ceErr (n : ℤ)) (ceErr ((n : ℤ) - 1)) (ceErr ((n : ℤ) - 2))
      have hEn := ceEnergy_bound n
      dsimp only [ceEnergy] at hEn
      have habs1 : |ceErr (n : ℤ)| ≤ 1 := by
        have hsq : |ceErr (n : ℤ)| ^ 2 ≤ 1 := by
          rw [sq_abs]
          linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 12)
            (pow_le_one₀ (by norm_num) (by norm_num) : (3 / 5 : ℝ) ^ n ≤ 1)]
        nlinarith [abs_nonneg (ceErr (n : ℤ))]
      exact Real.rpow_le_one (abs_nonneg _) habs1 (by positivity)⟩
  have hc_tend :
      Tendsto (fun s : ℕ ↦ (9 / (4 * 10 ^ 9) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * ‖ceMu‖)
        atTop (𝓝 (1 * ‖ceMu‖)) := by
    have h0 :=
      ((Real.continuousAt_const_rpow (by norm_num : (9 / (4 * 10 ^ 9) : ℝ) ≠ 0)).tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop)).mul_const ‖ceMu‖
    rwa [Real.rpow_zero] at h0
  rw [one_mul, ceMu_norm] at hc_tend
  have hμ_pos : 0 < ‖ceMu‖ := by rw [ceMu_norm]; positivity
  have hμ_le1 : ‖ceMu‖ ≤ 1 := by
    have : ‖ceMu‖ ^ 2 ≤ 1 := by rw [ceMu_norm_sq]; norm_num
    nlinarith [norm_nonneg ceMu]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ n : ℕ in atTop, 1 / √2 - ε / 2 ≤ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [frequently_atTop]
    intro N
    rcases eventually_atTop.mp
      (hc_tend.eventually (Ioi_mem_nhds (by linarith : 1 / √2 - ε / 2 < 1 / √2))) with ⟨R, hR⟩
    let r : ℕ := max N (max R 1)
    have hrN : N ≤ r := le_max_left N _
    have hrR : R ≤ r := (le_max_left R 1).trans (le_max_right N _)
    have hr1 : 1 ≤ r := (le_max_right R 1).trans (le_max_right N _)
    have hL_tri := ceProj_tri r
    have hmax_ge : (9 / (2 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ (r + 2) ≤
        max |ceErr ((r + 2 : ℕ) : ℤ)| (max |ceErr ((r + 1 : ℕ) : ℤ)| |ceErr (r : ℤ)|) := by
      have hL := ceProj_lower (r + 2)
      have hle1 := le_max_left |ceErr ((r + 2 : ℕ) : ℤ)|
        (max |ceErr ((r + 1 : ℕ) : ℤ)| |ceErr (r : ℤ)|)
      have hle2 := (le_max_left |ceErr ((r + 1 : ℕ) : ℤ)| |ceErr (r : ℤ)|).trans
        (le_max_right |ceErr ((r + 2 : ℕ) : ℤ)| _)
      have hle3 := (le_max_right |ceErr ((r + 1 : ℕ) : ℤ)| |ceErr (r : ℤ)|).trans
        (le_max_right |ceErr ((r + 2 : ℕ) : ℤ)| _)
      linarith
    have hpick : ∃ s : ℕ, r ≤ s ∧ s ≤ r + 2 ∧
        (9 / (2 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ (r + 2) ≤ |ceErr (s : ℤ)| := by
      rcases le_total |ceErr ((r + 2 : ℕ) : ℤ)|
        (max |ceErr ((r + 1 : ℕ) : ℤ)| |ceErr (r : ℤ)|) with h1 | h1
      · rw [max_eq_right h1] at hmax_ge
        rcases le_total |ceErr ((r + 1 : ℕ) : ℤ)| |ceErr (r : ℤ)| with h2 | h2
        · rw [max_eq_right h2] at hmax_ge
          exact ⟨r, le_rfl, by omega, hmax_ge⟩
        · rw [max_eq_left h2] at hmax_ge
          exact ⟨r + 1, by omega, by omega, hmax_ge⟩
      · rw [max_eq_left h1] at hmax_ge
        exact ⟨r + 2, by omega, le_rfl, hmax_ge⟩
    rcases hpick with ⟨s, hrs, _, hes⟩
    have hs1 : 1 ≤ s := hr1.trans hrs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hpow_rs : ‖ceMu‖ ^ s ≤ ‖ceMu‖ ^ r := pow_le_pow_of_le_one (norm_nonneg _) hμ_le1 hrs
    have hes' : (9 / (4 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ s ≤ |ceErr (s : ℤ)| := by
      calc (9 / (4 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ s
          ≤ (9 / (4 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ r :=
            mul_le_mul_of_nonneg_left hpow_rs (by norm_num)
        _ = (9 / (2 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ (r + 2) := by
            rw [pow_add, ceMu_norm_sq]; ring
        _ ≤ |ceErr (s : ℤ)| := hes
    refine ⟨s, hrN.trans hrs, ?_⟩
    have hR' : 1 / √2 - ε / 2 ≤
        (9 / (4 * 10 ^ 9) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * ‖ceMu‖ := by
      rw [ceMu_norm]
      exact (hR s (hrR.trans hrs)).le
    calc 1 / √2 - ε / 2
        ≤ (9 / (4 * 10 ^ 9) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * ‖ceMu‖ := hR'
      _ = ((9 / (4 * 10 ^ 9) : ℝ) * ‖ceMu‖ ^ s) ^ ((1 : ℝ) / (s : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ‖ceMu‖,
            ← Real.rpow_mul (norm_nonneg ceMu), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
      _ ≤ |ceErr (s : ℤ)| ^ ((1 : ℝ) / (s : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hes' (by positivity)
  have hlim_ge :
      1 / √2 - ε / 2 ≤ Filter.limsup (fun n : ℕ ↦ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
    convert Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

private lemma ceNotTendstoZero :
    ¬ Tendsto (fun n : ℕ ↦ |ceErr ((n : ℤ) + 1) / ceErr (n : ℤ)|) atTop (𝓝 0) := by
  intro h0
  rcases eventually_atTop.mp (h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)))
    with ⟨N, hN⟩
  let M : ℕ → ℝ := fun k ↦
    max |ceErr ((N + k : ℕ) : ℤ)|
      (max |ceErr (((N + k : ℕ) : ℤ) - 1)| |ceErr (((N + k : ℕ) : ℤ) - 2)|)
  have hM_nn : ∀ k : ℕ, 0 ≤ M k := fun k ↦
    le_trans (abs_nonneg _) (le_max_left _ _)
  have hq_le : ∀ n : ℕ, (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2 ≤ 3 / 10 := by
    intro n
    have ⟨hx2, _, _⟩ :=
      sq_le_lyapEnergy (ceErr (n : ℤ)) (ceErr ((n : ℤ) - 1)) (ceErr ((n : ℤ) - 2))
    have hEn := ceEnergy_bound n
    dsimp only [ceEnergy] at hEn
    have habs : |ceErr (n : ℤ)| ≤ 1 / 10 ^ 6 := by
      have hsq : |ceErr (n : ℤ)| ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
        rw [sq_abs]
        have hpow_le : (1 / 10 ^ 12 : ℝ) * (3 / 5 : ℝ) ^ n ≤ 1 / 10 ^ 12 :=
          mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        linarith
      nlinarith [abs_nonneg (ceErr (n : ℤ))]
    have hy_ge : (5 / 4 : ℝ) ≤ ceSol (n : ℤ) := by
      have hlo : -(1 / 10 ^ 6 : ℝ) ≤ ceErr (n : ℤ) := (abs_le.mp habs).1
      dsimp only [ceErr] at hlo
      linarith
    have hsq : (25 / 16 : ℝ) ≤ (ceSol (n : ℤ)) ^ 2 := by nlinarith
    calc (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2 ≤ (4 / 9) / (25 / 16) :=
          div_le_div₀ (by norm_num) le_rfl (by norm_num) hsq
      _ ≤ 3 / 10 := by norm_num
  have hstep_abs : ∀ k : ℕ, |ceErr (((N + k : ℕ) : ℤ) + 1)| ≤ (3 / 10) * M k := by
    intro k
    by_cases he0 : ceErr ((N + k : ℕ) : ℤ) = 0
    · have herr := ceSol_isSol.err_step_identity (by norm_num : (0 : ℝ) < 4 / 9) (N + k)
      simp only [reducedRatErrSeq_apply, ceEq_val] at herr
      have heq : ceErr (((N + k : ℕ) : ℤ) + 1) =
          ((4 / 9) / (ceSol ((N + k : ℕ) : ℤ)) ^ 2) * ceErr (((N + k : ℕ) : ℤ) - 2) := by
        dsimp [ceErr] at he0 herr ⊢
        rw [he0, mul_zero, add_zero, neg_div] at herr
        linarith
      rw [heq, abs_mul, abs_of_pos (by
        have := ceSol_isSol.pos_nat (by norm_num : (0 : ℝ) < 4 / 9) (N + k); positivity)]
      have hm2_le : |ceErr (((N + k : ℕ) : ℤ) - 2)| ≤ M k :=
        (le_max_right _ _).trans (le_max_right _ _)
      nlinarith [hq_le (N + k), abs_nonneg (ceErr (((N + k : ℕ) : ℤ) - 2))]
    · have hk := hN (N + k) (by omega)
      rw [abs_div] at hk
      have h1 : |ceErr (((N + k : ℕ) : ℤ) + 1)| ≤ (1 / 20) * |ceErr ((N + k : ℕ) : ℤ)| :=
        (div_le_iff₀ (abs_pos.mpr he0)).mp hk.le
      have h0_le : |ceErr ((N + k : ℕ) : ℤ)| ≤ M k := le_max_left _ _
      linarith [abs_nonneg (ceErr ((N + k : ℕ) : ℤ))]
  have hM_step : ∀ k : ℕ, M (k + 1) ≤ M k := by
    intro k
    dsimp only [M]
    have h1 : ((N + (k + 1) : ℕ) : ℤ) = ((N + k : ℕ) : ℤ) + 1 := by push_cast; ring
    have h2 : ((N + (k + 1) : ℕ) : ℤ) - 1 = ((N + k : ℕ) : ℤ) := by push_cast; ring
    have h3 : ((N + (k + 1) : ℕ) : ℤ) - 2 = ((N + k : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [h3, h2, h1]
    refine max_le ?_ (max_le ?_ ?_)
    · linarith [hstep_abs k, hM_nn k]
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
  have hM_three : ∀ k : ℕ, M (k + 3) ≤ (3 / 10) * M k := by
    intro k
    have hs1 : |ceErr (((N + k : ℕ) : ℤ) + 1)| ≤ (3 / 10) * M k := hstep_abs k
    have hs2 : |ceErr (((N + k : ℕ) : ℤ) + 2)| ≤ (3 / 10) * M k := by
      have h := hstep_abs (k + 1)
      have hc : ((N + (k + 1) : ℕ) : ℤ) + 1 = ((N + k : ℕ) : ℤ) + 2 := by push_cast; ring
      rw [hc] at h
      linarith [hM_step k]
    have hs3 : |ceErr (((N + k : ℕ) : ℤ) + 3)| ≤ (3 / 10) * M k := by
      have h := hstep_abs (k + 2)
      have hc : ((N + (k + 2) : ℕ) : ℤ) + 1 = ((N + k : ℕ) : ℤ) + 3 := by push_cast; ring
      rw [hc] at h
      linarith [hM_step (k + 1), hM_step k]
    dsimp only [M]
    have h1 : ((N + (k + 3) : ℕ) : ℤ) = ((N + k : ℕ) : ℤ) + 3 := by push_cast; ring
    have h2 : ((N + (k + 3) : ℕ) : ℤ) - 1 = ((N + k : ℕ) : ℤ) + 2 := by push_cast; ring
    have h3 : ((N + (k + 3) : ℕ) : ℤ) - 2 = ((N + k : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [h3, h2, h1]
    exact max_le hs3 (max_le hs2 hs1)
  have hM_pow : ∀ j : ℕ, M (3 * j) ≤ M 0 * (3 / 10 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 3 * (j + 1) = 3 * j + 3 by omega]
      calc M (3 * j + 3) ≤ (3 / 10) * M (3 * j) := hM_three (3 * j)
        _ ≤ (3 / 10) * (M 0 * (3 / 10 : ℝ) ^ j) := by linarith
        _ = M 0 * (3 / 10 : ℝ) ^ (j + 1) := by rw [pow_succ']; ring
  have hcontr : ∀ j : ℕ,
      (9 / 10 ^ 9 : ℝ) * ‖ceMu‖ ^ N * (‖ceMu‖ ^ 3) ^ j ≤ 2 * M 0 * (3 / 10 : ℝ) ^ j := by
    intro j
    have hproj := ceProj_lower (N + 3 * j)
    rw [pow_add, pow_mul, ← mul_assoc] at hproj
    have hproj_le : ‖ceProj (N + 3 * j)‖ ≤ 2 * M (3 * j) := by
      dsimp only [ceProj]
      have ht1 := norm_sub_le
        ((ceErr ((N + 3 * j : ℕ) : ℤ) : ℂ) +
          (Complex.I / 2) * (ceErr (((N + 3 * j : ℕ) : ℤ) - 1) : ℂ))
        (((1 + Complex.I) / 4) * (ceErr (((N + 3 * j : ℕ) : ℤ) - 2) : ℂ))
      have ht2 := norm_add_le (ceErr ((N + 3 * j : ℕ) : ℤ) : ℂ)
        ((Complex.I / 2) * (ceErr (((N + 3 * j : ℕ) : ℤ) - 1) : ℂ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht1
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at ht2
      have hn1 : ‖Complex.I / 2‖ = 1 / 2 := by simp
      have hn2 : ‖(1 + Complex.I) / 4‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
          rw [← Complex.normSq_eq_norm_sq]; norm_num [Complex.normSq_add]
        nlinarith [norm_nonneg (1 + Complex.I : ℂ)]
      rw [hn1] at ht2
      have ha0 : |ceErr ((N + 3 * j : ℕ) : ℤ)| ≤ M (3 * j) := le_max_left _ _
      have ha1 : |ceErr (((N + 3 * j : ℕ) : ℤ) - 1)| ≤ M (3 * j) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have ha2 : |ceErr (((N + 3 * j : ℕ) : ℤ) - 2)| ≤ M (3 * j) :=
        (le_max_right _ _).trans (le_max_right _ _)
      nlinarith [hn2, abs_nonneg (ceErr (((N + 3 * j : ℕ) : ℤ) - 2))]
    linarith [hM_pow j]
  have hμ_pos : 0 < ‖ceMu‖ := by rw [ceMu_norm]; positivity
  have hμ3_gt : (3 / 10 : ℝ) < ‖ceMu‖ ^ 3 := by
    have hsq : (3 / 10 : ℝ) ^ 2 < (‖ceMu‖ ^ 3) ^ 2 := by
      calc (3 / 10 : ℝ) ^ 2 = 9 / 100 := by norm_num
        _ < 1 / 8 := by norm_num
        _ = (‖ceMu‖ ^ 2) ^ 3 := by rw [ceMu_norm_sq]; norm_num
        _ = (‖ceMu‖ ^ 3) ^ 2 := by ring
    nlinarith [pow_pos hμ_pos 3]
  have hratio_tend : Tendsto (fun j : ℕ ↦ ((3 / 10 : ℝ) / ‖ceMu‖ ^ 3) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (pow_pos hμ_pos 3)).mpr hμ3_gt)
  have hc_pos : (0 : ℝ) < 9 / 10 ^ 9 := by norm_num
  have hpos_c : 0 < (9 / 10 ^ 9 : ℝ) * ‖ceMu‖ ^ N := mul_pos hc_pos (pow_pos hμ_pos N)
  have hden_pos : 0 < 2 * M 0 + 1 := by linarith [hM_nn 0]
  rcases eventually_atTop.mp (hratio_tend.eventually (Iio_mem_nhds (div_pos hpos_c hden_pos)))
    with ⟨J, hJ⟩
  have hJ0 := hJ J le_rfl
  have h1 := hcontr J
  have hdiv_pow : ((3 / 10 : ℝ) / ‖ceMu‖ ^ 3) ^ J = (3 / 10 : ℝ) ^ J / (‖ceMu‖ ^ 3) ^ J :=
    div_pow _ _ _
  rw [hdiv_pow, div_lt_div_iff₀ (pow_pos (pow_pos hμ_pos 3) J) hden_pos] at hJ0
  nlinarith [hM_nn 0, pow_pos (pow_pos hμ_pos 3) J]

private lemma ceRoot_norm_of_charpoly {lam : ℂ}
    (hroot :
      Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff (4 / 9) 2)).charpoly = 0) :
    ‖lam‖ = 1 / 2 ∨ ‖lam‖ = 1 / √2 := by
  have hpoly_val : lam ^ 3 + (1 / 2 : ℂ) * lam ^ 2 - 1 / 4 = 0 := by
    rw [Matrix.charpoly_clarkCompanion, Fin.sum_univ_three] at hroot
    have hlast : reducedRatLinCoeff (4 / 9) 2 2 = (4 / 9 : ℝ) / (reducedRatEq (4 / 9)) ^ 2 := by
      simpa using reducedRatLinCoeff_last (p := 4 / 9) (by decide : 1 ≤ 2)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, reducedRatLinCoeff_zero,
      reducedRatLinCoeff_of_ne (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (1 : Fin 3) ≠ Fin.last 2), hlast,
      ceEq_val, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    norm_num at hroot
    linear_combination hroot
  have hfac : (lam - 1 / 2) * (lam ^ 2 + lam + 1 / 2) = 0 := by linear_combination hpoly_val
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    rw [sub_eq_zero.mp h1]
    norm_num
  · right
    have hbar : (starRingEnd ℂ lam) ^ 2 + starRingEnd ℂ lam + 1 / 2 = 0 := by
      have := congrArg (starRingEnd ℂ) h2
      simp only [map_add, map_pow, map_div₀, map_one, map_ofNat, map_zero] at this
      exact this
    have hdiff_bar : (lam - starRingEnd ℂ lam) * (lam + starRingEnd ℂ lam + 1) = 0 := by
      linear_combination h2 - hbar
    rcases mul_eq_zero.mp hdiff_bar with hreal | hsum
    · exfalso
      have h_eq : starRingEnd ℂ lam = lam := (sub_eq_zero.mp hreal).symm
      have him : lam.im = 0 := by
        have := congrArg Complex.im h_eq
        simp at this
        linarith
      have hre2 := congrArg Complex.re h2
      simp [sq, him] at hre2
      nlinarith [sq_nonneg (lam.re + 1 / 2)]
    · have hre_sum : 2 * lam.re + 1 = 0 := by
        have := congrArg Complex.re hsum
        simp at this
        linarith
      have hre_val : lam.re = -1 / 2 := by linarith
      have him_eq : lam.im ^ 2 = 1 / 4 := by
        have hre2 := congrArg Complex.re h2
        simp [sq, hre_val] at hre2
        linarith
      have hnsq : ‖lam‖ ^ 2 = 1 / 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg lam), hnsq, Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma cubic_ratio_contradiction {r0 r1 r2 pn qn : ℝ}
    (hcubic : r1 * r2 * (r0 + pn) = qn)
    (hr0_lo : 7 / 10 < |r0|) (hr0_hi : |r0| < 72 / 100)
    (hr1_lo : 7 / 10 < |r1|) (hr1_hi : |r1| < 72 / 100)
    (hr2_lo : 7 / 10 < |r2|) (hr2_hi : |r2| < 72 / 100)
    (hp_lo : 49 / 100 < pn) (hp_hi : pn < 51 / 100)
    (hq_lo : 24 / 100 < qn) (hq_hi : qn < 26 / 100) : False := by
  have habs_cubic : |r1| * |r2| * |r0 + pn| = qn := by
    have hq_pos : 0 < qn := by linarith
    have h1 := congrArg abs hcubic
    rw [abs_mul, abs_mul, abs_of_pos hq_pos] at h1
    exact h1
  rcases le_or_gt 0 r0 with hr0_nn | hr0_neg
  · have hr0_pos : (7 / 10 : ℝ) < r0 := by rwa [abs_of_nonneg hr0_nn] at hr0_lo
    have hsum_gt : (119 / 100 : ℝ) < |r0 + pn| :=
      lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h12 : (49 / 100 : ℝ) < |r1| * |r2| := by nlinarith [abs_nonneg r1, abs_nonneg r2]
    have hprod_gt : (5831 / 10000 : ℝ) < |r1| * |r2| * |r0 + pn| := by
      nlinarith [abs_nonneg (r0 + pn)]
    linarith
  · have hr0_lo' : -(72 / 100 : ℝ) < r0 := by have := (abs_lt.mp hr0_hi).1; linarith
    have hr0_hi' : r0 < -(7 / 10 : ℝ) := by
      have : -r0 > 7 / 10 := by rwa [abs_of_neg hr0_neg] at hr0_lo
      linarith
    have hsum_lt : |r0 + pn| < 23 / 100 := by
      rw [abs_lt]; constructor <;> linarith
    have h12 : |r1| * |r2| < 5184 / 10000 := by nlinarith [abs_nonneg r1, abs_nonneg r2]
    have hprod_lt : |r1| * |r2| * |r0 + pn| < 119232 / 1000000 := by
      nlinarith [abs_nonneg (r0 + pn)]
    linarith

private lemma ceNotTendstoRatio :
    ¬ ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ |(ceSol ((n : ℤ) + 1) - reducedRatEq (4 / 9)) /
        (ceSol (n : ℤ) - reducedRatEq (4 / 9))|) atTop (𝓝 L) := by
  rintro ⟨L₀, hL₀⟩
  have hL₀' : Tendsto (fun n : ℕ ↦ |ceErr ((n : ℤ) + 1) / ceErr (n : ℤ)|) atTop (𝓝 L₀) := by
    simpa only [ceErr, ceEq_val] using hL₀
  have hL₀_nn : 0 ≤ L₀ := ge_of_tendsto' hL₀' fun _ ↦ abs_nonneg _
  have hL₀_pos : 0 < L₀ := lt_of_le_of_ne hL₀_nn fun h0 ↦ ceNotTendstoZero (h0 ▸ hL₀')
  have hlim_eq_L0 :
      Filter.limsup (fun n : ℕ ↦ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ))) atTop = L₀ :=
    limsup_eq_of_tendsto_abs_ratio hL₀_pos hL₀'
  have hL0_ge : 1 / √2 ≤ L₀ := hlim_eq_L0 ▸ ceLimsup_ge
  have hL0_lo : (705 / 1000 : ℝ) < L₀ := by
    refine lt_of_lt_of_le ?_ hL0_ge
    rw [lt_div_iff₀ (by positivity)]
    have hsq : (705 / 1000 * √2 : ℝ) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlin : 0 ≤ (1 - 705 / 1000 * √2) ^ 2 := sq_nonneg _
    ring_nf at hlin
    linarith
  have hL0_hi : L₀ < 72 / 100 := by
    have hL0_le : L₀ ≤ 1 / √2 := by
      have hp : (0 : ℝ) < 4 / 9 := by norm_num
      have hp12 : (4 / 9 : ℝ) ≤ 1 / 2 := by norm_num
      have hnot : ∃ k : ℤ, -(2 : ℤ) ≤ k ∧ ceSol k ≠ reducedRatEq (4 / 9) := by
        refine ⟨0, by norm_num, ?_⟩
        have h2 : ceSol 0 = 4 / 3 + 1 / 10 ^ 8 := by
          simpa [ceSol, ceInit] using reducedRatOrbit_init (4 / 9) 2 ceInit 2
        rw [h2, ceEq_val]; norm_num
      obtain ⟨lam, hroot, hlimsup⟩ :=
        ceSol_isSol.pituk_limsup_abs_err_rpow_of_le_half hp hp12 (by decide) hnot
      have hlim_eq : Filter.limsup (fun n : ℕ ↦ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ))) atTop =
          ‖lam‖ := by simpa only [ceErr, ceEq_val] using hlimsup
      rcases ceRoot_norm_of_charpoly hroot with h12 | hsq2
      · rw [hlim_eq_L0, h12] at hlim_eq
        rw [hlim_eq, le_div_iff₀ (by positivity)]
        have : (1 / 2 * √2 : ℝ) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      · rw [hlim_eq_L0, hsq2] at hlim_eq
        exact hlim_eq.le
    refine lt_of_le_of_lt hL0_le ?_
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (1 : ℝ) ^ 2 < (72 / 100 * √2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hp_tend : Tendsto (fun n : ℕ ↦
      (4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2))
      atTop (𝓝 (1 / 2)) := by
    have h := tendsto_reducedRatErrCoeff (by norm_num : (0 : ℝ) < 4 / 9) (by norm_num : 1 ≤ 2)
      (ceSol_isSol.tendsto_reducedRatEq_of_le_half (by norm_num) (by norm_num) (by norm_num)) 0
    change Tendsto (fun n : ℕ ↦ reducedRatErrCoeff (4 / 9) ceSol 2 0 n) atTop
      (𝓝 (reducedRatErrLimitCoeff (4 / 9) 2 0)) at h
    simp only [reducedRatErrCoeff_zero, reducedRatErrLimitCoeff_zero, ceEq_val] at h
    have hval : 2 * (4 / 9 : ℝ) / (4 / 3 : ℝ) ^ 2 = 1 / 2 := by norm_num
    rwa [hval] at h
  have hq_tend : Tendsto (fun n : ℕ ↦ (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2) atTop (𝓝 (1 / 4)) := by
    have h := tendsto_reducedRatErrCoeff (by norm_num : (0 : ℝ) < 4 / 9) (by norm_num : 1 ≤ 2)
      (ceSol_isSol.tendsto_reducedRatEq_of_le_half (by norm_num) (by norm_num) (by norm_num))
      (Fin.last 2)
    change Tendsto (fun n : ℕ ↦ reducedRatErrCoeff (4 / 9) ceSol 2 (Fin.last 2) n) atTop
      (𝓝 (reducedRatErrLimitCoeff (4 / 9) 2 (Fin.last 2))) at h
    simp only [reducedRatErrCoeff_last (by norm_num : 1 ≤ 2),
      reducedRatErrLimitCoeff_last (by norm_num : 1 ≤ 2), ceEq_val] at h
    have hneg := h.neg
    simp only [neg_div, neg_neg] at hneg
    have hval' : (4 / 9 : ℝ) / (4 / 3 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rwa [hval'] at hneg
  have hev_all : ∀ᶠ n : ℕ in atTop,
      (7 / 10 : ℝ) < |ceErr ((n : ℤ) + 1) / ceErr (n : ℤ)| ∧
      |ceErr ((n : ℤ) + 1) / ceErr (n : ℤ)| < 72 / 100 ∧
      ceErr (n : ℤ) ≠ 0 ∧
      (49 / 100 : ℝ) < (4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2) ∧
      (4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2) < 51 / 100 ∧
      (24 / 100 : ℝ) < (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2 ∧
      (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2 < 26 / 100 := by
    have h1 := hL₀'.eventually (Ioo_mem_nhds (by linarith : (7 / 10 : ℝ) < L₀) hL0_hi)
    have h2 : ∀ᶠ n : ℕ in atTop, ceErr (n : ℤ) ≠ 0 :=
      h1.mono fun n ⟨hn, _⟩ h0 ↦ by simp [h0] at hn; linarith
    have h3 := hp_tend.eventually (Ioo_mem_nhds (by norm_num : (49 / 100 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 51 / 100))
    have h4 := hq_tend.eventually (Ioo_mem_nhds (by norm_num : (24 / 100 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 26 / 100))
    refine (h1.and (h2.and (h3.and h4))).mono fun n ⟨⟨h1a, h1b⟩, h2a, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩ ↦
      ⟨h1a, h1b, h2a, h3a, h3b, h4a, h4b⟩
  rcases eventually_atTop.mp hev_all with ⟨N, hN⟩
  set n : ℕ := N + 2
  have hn0 := hN n (by omega)
  have hn1 := hN (n - 1) (by omega)
  have hn2 := hN (n - 2) (by omega)
  have hr1_eq : ceErr (((n - 1 : ℕ) : ℤ) + 1) / ceErr ((n - 1 : ℕ) : ℤ) =
      ceErr (n : ℤ) / ceErr ((n : ℤ) - 1) := by
    have h1 : (((n - 1 : ℕ) : ℤ) + 1) = (n : ℤ) := by omega
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [h1, h2]
  have hr2_eq : ceErr (((n - 2 : ℕ) : ℤ) + 1) / ceErr ((n - 2 : ℕ) : ℤ) =
      ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2) := by
    have h1 : (((n - 2 : ℕ) : ℤ) + 1) = (n : ℤ) - 1 := by omega
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [h1, h2]
  have he0_ne : ceErr (n : ℤ) ≠ 0 := hn0.2.2.1
  have he1_ne : ceErr ((n : ℤ) - 1) ≠ 0 := by
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← h2]; exact hn1.2.2.1
  have he2_ne : ceErr ((n : ℤ) - 2) ≠ 0 := by
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [← h2]; exact hn2.2.2.1
  have herr_id := ceSol_isSol.err_step_identity (by norm_num : (0 : ℝ) < 4 / 9) n
  simp only [reducedRatErrSeq_apply, ceEq_val] at herr_id
  have hcubic :
      (ceErr (n : ℤ) / ceErr ((n : ℤ) - 1)) * (ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2)) *
        (ceErr ((n : ℤ) + 1) / ceErr (n : ℤ) +
          (4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) =
        (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2 := by
    have he1_prod : ceErr (n : ℤ) = (ceErr (n : ℤ) / ceErr ((n : ℤ) - 1)) * ceErr ((n : ℤ) - 1) :=
      (div_mul_cancel₀ _ he1_ne).symm
    have he2_prod : ceErr ((n : ℤ) - 1) =
        (ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2)) * ceErr ((n : ℤ) - 2) :=
      (div_mul_cancel₀ _ he2_ne).symm
    have he0_prod : ceErr ((n : ℤ) + 1) = (ceErr ((n : ℤ) + 1) / ceErr (n : ℤ)) * ceErr (n : ℤ) :=
      (div_mul_cancel₀ _ he0_ne).symm
    have hmul :
        ((ceErr (n : ℤ) / ceErr ((n : ℤ) - 1)) * (ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2)) *
          (ceErr ((n : ℤ) + 1) / ceErr (n : ℤ) +
            (4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) -
          (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2) * ceErr ((n : ℤ) - 2) = 0 := by
      have hring :
          ((ceErr (n : ℤ) / ceErr ((n : ℤ) - 1)) * (ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2)) *
            (ceErr ((n : ℤ) + 1) / ceErr (n : ℤ) +
              (4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) -
            (4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2) * ceErr ((n : ℤ) - 2) =
          (ceErr ((n : ℤ) + 1) / ceErr (n : ℤ)) *
            ((ceErr (n : ℤ) / ceErr ((n : ℤ) - 1)) *
              ((ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2)) * ceErr ((n : ℤ) - 2))) +
            ((4 / 9 : ℝ) * (ceSol (n : ℤ) + 4 / 3) / ((4 / 3) * (ceSol (n : ℤ)) ^ 2)) *
              ((ceErr (n : ℤ) / ceErr ((n : ℤ) - 1)) *
                ((ceErr ((n : ℤ) - 1) / ceErr ((n : ℤ) - 2)) * ceErr ((n : ℤ) - 2))) -
            ((4 / 9 : ℝ) / (ceSol (n : ℤ)) ^ 2) * ceErr ((n : ℤ) - 2) := by ring
      rw [hring, ← he2_prod, ← he1_prod, ← he0_prod]
      dsimp only [ceErr] at herr_id ⊢
      rw [Nat.cast_ofNat, neg_div] at herr_id
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right he2_ne)
  exact cubic_ratio_contradiction hcubic hn0.1 hn0.2.1
    (hr1_eq ▸ hn1.1) (hr1_eq ▸ hn1.2.1)
    (hr2_eq ▸ hn2.1) (hr2_eq ▸ hn2.2.1)
    hn0.2.2.2.1 hn0.2.2.2.2.1 hn0.2.2.2.2.2.1 hn0.2.2.2.2.2.2

/-- **Counterexample to unconditional ratio convergence in Theorem 13 (`m = 2, p = 4/9`)**:
the cubic characteristic polynomial $\lambda^3 + \frac{1}{2}\lambda^2 - \frac{1}{4}$ has roots
$\frac{1}{2}$ and $\frac{-1 \pm i}{2}$ (equal modulus $1/\sqrt{2}$), and there exists a
non-equilibrium positive solution `y` of `IsReducedRatDelaySol (4 / 9) 2 y` converging to
$\bar{y} = 4/3$ with Pituk root-test rate $1/\sqrt{2}$ whose consecutive error ratio
$\left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right|$ fails to converge. -/
theorem exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio :
    ∃ y : ℤ → ℝ, IsReducedRatDelaySol (4 / 9) 2 y ∧
      (∃ k : ℤ, -(2 : ℤ) ≤ k ∧ y k ≠ reducedRatEq (4 / 9)) ∧
      Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (reducedRatEq (4 / 9))) ∧
      Filter.limsup (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq (4 / 9)| ^ ((1 : ℝ) / (n : ℝ)))
        atTop = 1 / √2 ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun n : ℕ ↦ |(y ((n : ℤ) + 1) - reducedRatEq (4 / 9)) /
          (y (n : ℤ) - reducedRatEq (4 / 9))|) atTop (𝓝 L) := by
  have hp : (0 : ℝ) < 4 / 9 := by norm_num
  have hp12 : (4 / 9 : ℝ) ≤ 1 / 2 := by norm_num
  have hnot : ∃ k : ℤ, -(2 : ℤ) ≤ k ∧ ceSol k ≠ reducedRatEq (4 / 9) := by
    refine ⟨0, by norm_num, ?_⟩
    have h2 : ceSol 0 = 4 / 3 + 1 / 10 ^ 8 := by
      simpa [ceSol, ceInit] using reducedRatOrbit_init (4 / 9) 2 ceInit 2
    rw [h2, ceEq_val]; norm_num
  have htend : Tendsto (fun n : ℕ ↦ ceSol (n : ℤ)) atTop (𝓝 (reducedRatEq (4 / 9))) :=
    ceSol_isSol.tendsto_reducedRatEq_of_le_half hp hp12 (by decide)
  obtain ⟨lam, hroot, hlimsup⟩ :=
    ceSol_isSol.pituk_limsup_abs_err_rpow_of_le_half hp hp12 (by decide) hnot
  have hlam_norm : ‖lam‖ = 1 / √2 := by
    rcases ceRoot_norm_of_charpoly hroot with h12 | hsq2
    · exfalso
      have hlim_half :
          Filter.limsup (fun n : ℕ ↦ |ceErr (n : ℤ)| ^ ((1 : ℝ) / (n : ℝ))) atTop = 1 / 2 := by
        simpa only [ceErr, ceEq_val, h12] using hlimsup
      have hge := ceLimsup_ge
      have hsqrt_lt : (1 / 2 : ℝ) < 1 / √2 := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, one_mul]
        have : √2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    · exact hsq2
  exact ⟨ceSol, ceSol_isSol, hnot, htend, hlam_norm ▸ hlimsup, ceNotTendstoRatio⟩

end Counterexample

end Papers.arxiv_2112_09983
