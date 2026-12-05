module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import PaperLib.Geometry.Sphere.Covering
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2101_03658.SphericalPoly

/-!
# Repaired Dai Sampling Inequality on $\mathbb{S}^d$

Formalizes the repaired spherical Marcinkiewicz–Zygmund sampling theorem of Dai
(`main.tex:803-816`, ``) for all $d \ge 2$,
$0 < p_0, q < \infty$, and $1 \le N \le M$, with constant $C = C(d, p_0, q) > 0$.

## Main declarations

* `Papers.arxiv_2101_03658.dai_sampling_ineq`, `Papers.arxiv_2101_03658.dai_sampling_ineq_fin`

## Source correspondence & errata

* `main.tex:803-816` (``): repaired with
  explicit $p_0$ dependence (`DaiCounterexample.lean` refutes the literal $p_0$-independent
  statement); in Theorem 1.2 (`p₀ = q = 2`), all downstream results hold unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Polynomial Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 0. Shared measure, continuity, and finite-sum utilities -/

private lemma integrable_sphere {d : ℕ} {f : Sphere d → ℝ} (hf : Continuous f) :
    Integrable f (sphereMeasure d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_sphere_mul {d : ℕ} {f g : Sphere d → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun y ↦ f y * g y) (sphereMeasure d) := integrable_sphere (hf.mul hg)

private lemma continuous_one_add_mul_dist {d : ℕ} (M : ℝ) (x : Sphere d) :
    Continuous (fun y : Sphere d ↦ 1 + M * Metric.sphericalDist x y) :=
  continuous_const.add (continuous_const.mul
    (Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id)))

private lemma one_add_mul_dist_pos {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (x y : Sphere d) :
    0 < 1 + M * Metric.sphericalDist x y := by
  linarith [mul_nonneg hM (Metric.sphericalDist_nonneg x y)]

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x hx ↦
      hf i (Finset.mem_insert_self i s) x (Finset.mem_inter.mp hx).1
    have hsub := ih fun j hj x hx ↦ hf j (Finset.mem_insert_of_mem hj) x hx; linarith

private lemma sum_range_half_pow_le (J : ℕ) : ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hid : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hid J]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J]

private lemma nonneg_of_sampling_hyp {d N : ℕ} {p₀ C₁ : ℝ} {Γ : Finset (Sphere d)}
    {μ : Sphere d → ℝ} (hμ : ∀ ω ∈ Γ, 0 < μ ω)
    (hsamp : ∀ p ∈ spherePolySubmodule d N,
      ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ x : Sphere d, |p x| ^ p₀ ∂sphereMeasure d) :
    0 ≤ C₁ := by
  have h1 := hsamp 1 (one_mem_spherePolySubmodule d N)
  simp only [ContinuousMap.one_apply, abs_one, Real.one_rpow, mul_one, integral_const,
    probReal_univ, smul_eq_mul] at h1
  exact (Finset.sum_nonneg fun ω hω ↦ (hμ ω hω).le).trans h1

private lemma pow_mem_spherePolySubmodule {d n : ℕ} {f : C(Sphere d, ℝ)}
    (hf : f ∈ spherePolySubmodule d n) : ∀ k : ℕ, f ^ k ∈ spherePolySubmodule d (k * n)
  | 0 => by simpa using one_mem_spherePolySubmodule d 0
  | k + 1 => by
    rw [pow_succ, show (k + 1) * n = k * n + n by ring]
    exact mul_mem_spherePolySubmodule (pow_mem_spherePolySubmodule hf k) hf

/-! ### 1. Smooth localized kernel `L_N(x, y)` -/

/-- Smooth localized polynomial kernel `L_N(x, y)` of degree `≤ 2N`. -/
def localKernel (d N : ℕ) (x y : Sphere d) : ℝ :=
  ∑ ℓ ∈ Finset.range (2 * N + 1), Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
    (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y

theorem localKernel_def (d N : ℕ) (x y : Sphere d) :
    localKernel d N x y = ∑ ℓ ∈ Finset.range (2 * N + 1),
      Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y := (rfl)

/-- Continuous section `L_N(x, ·) : C(𝕊^d, ℝ)` of the smooth localized kernel. -/
def localKernelCont (d N : ℕ) (x : Sphere d) : C(Sphere d, ℝ) :=
  ∑ ℓ ∈ Finset.range (2 * N + 1), Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) •
    (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ))

theorem localKernelCont_def (d N : ℕ) (x : Sphere d) :
    localKernelCont d N x = ∑ ℓ ∈ Finset.range (2 * N + 1),
      Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) •
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) := (rfl)

@[simp]
theorem localKernelCont_apply (d N : ℕ) (x y : Sphere d) :
    localKernelCont d N x y = localKernel d N x y := by
  simp only [localKernelCont, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, localKernel]

theorem localKernelCont_mem (d N : ℕ) (x : Sphere d) :
    localKernelCont d N x ∈ spherePolySubmodule d (2 * N) :=
  Submodule.sum_mem _ fun ℓ hℓ ↦ Submodule.smul_mem _ _ <|
    mem_spherePolySubmodule_of_mem_harmonic (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
      (MvPolynomial.zonalHarmonic ℓ x).2

theorem continuous_localKernel (d N : ℕ) (x : Sphere d) : Continuous (localKernel d N x) :=
  (localKernelCont d N x).continuous.congr (localKernelCont_apply d N x)

private lemma eta_eq_one_of_le {t : ℝ} (ht : t ≤ 1) : Real.smoothTransition (2 - t) = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma eta_eq_zero_of_ge {t : ℝ} (ht : 2 ≤ t) : Real.smoothTransition (2 - t) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma contDiff_eta (n : ℕ∞) : ContDiff ℝ n (fun t : ℝ ↦ Real.smoothTransition (2 - t)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- Reproducing property of `localKernel d N` on `Π_N^d` (`1 ≤ N`). -/
theorem localKernel_reproducing {d N : ℕ} (hN : 1 ≤ N) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d N) (x : Sphere d) :
    ∫ y : Sphere d, p y * localKernel d N x y ∂sphereMeasure d = p x := by
  have hk := continuous_localKernel d N x
  let W : Submodule ℝ C(Sphere d, ℝ) :=
    { carrier := {q | ∫ y : Sphere d, q y * localKernel d N x y ∂sphereMeasure d = q x}
      zero_mem' := by simp
      add_mem' := fun {q₁ q₂} hq₁ hq₂ ↦ by
        have hi (q : C(Sphere d, ℝ)) := integrable_sphere_mul q.continuous hk
        change ∫ y, (q₁ y + q₂ y) * localKernel d N x y ∂sphereMeasure d = q₁ x + q₂ x
        simp_rw [add_mul]; rw [integral_add (hi q₁) (hi q₂)]; exact congrArg₂ (· + ·) hq₁ hq₂
      smul_mem' := fun c {q} hq ↦ by
        change ∫ y, (c * q y) * localKernel d N x y ∂sphereMeasure d = c * q x
        simp_rw [mul_assoc]; rw [integral_const_mul]; exact congrArg (c * ·) hq }
  refine (show spherePolySubmodule d N ≤ W from ?_) hp
  rw [spherePolySubmodule_def]; refine iSup₂_le fun m hm q hq ↦ ?_
  change ∫ y, q y * localKernel d N x y ∂sphereMeasure d = q x
  simp only [localKernel, Finset.mul_sum]
  have hint (ℓ : ℕ) : Integrable (fun y : Sphere d ↦ q y *
      (Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
        (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y)) (sphereMeasure d) :=
    integrable_sphere (q.continuous.mul (continuous_const.mul
      (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)).continuous))
  rw [integral_finsetSum (Finset.range (2 * N + 1)) fun ℓ _ ↦ hint ℓ]
  have hterm (ℓ : ℕ) :
      ∫ y : Sphere d, q y * (Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
          (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y) ∂sphereMeasure d =
        if ℓ = m then q x else 0 := by
    have hfac : (fun y : Sphere d ↦ q y * (Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
          (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y)) = fun y ↦
        Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
          ((MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y * q y) := funext fun _ ↦ by ring
    rw [hfac, integral_const_mul]; split_ifs with hℓm
    · subst hℓm
      rw [eta_eq_one_of_le ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hm)),
        one_mul, MvPolynomial.integral_zonalHarmonic_mul ℓ x ⟨q, hq⟩]
    · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
          (MvPolynomial.zonalHarmonic ℓ x).2 with ⟨P, hP, hPq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hq with ⟨Q, hQ, hQq⟩
      have hzero : ∫ y : Sphere d,
          (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) y * q y ∂sphereMeasure d = 0 := by
        rw [← hPq, ← hQq]
        exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hP hQ hℓm
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (by omega : m < 2 * N + 1)]

/-- Uniform `L¹(σ)` bound for `localKernel d N`. -/
theorem integral_abs_localKernel_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ x : Sphere d,
      ∫ y : Sphere d, |localKernel d N x y| ∂sphereMeasure d ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := MeasureTheory.integral_abs_zonalKernel_le (d := d + 1) (by omega)
    (δ := 1) (B := 2) (c₀ := 1) (by norm_num) (by norm_num) (contDiff_eta _)
    (fun _ ht ↦ eta_eq_one_of_le ht.2) (fun _ ht ↦ eta_eq_zero_of_ge ht)
  refine ⟨C, hCpos, fun N hN x ↦ ?_⟩
  have heq (y : Sphere d) : localKernel d N x y =
      MeasureTheory.zonalKernel (d + 1) (fun t ↦ Real.smoothTransition (2 - t)) N
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    rw [MeasureTheory.zonalKernel_eq_sum (B := 2) (fun _ ht ↦ eta_eq_zero_of_ge ht) hN,
      show Nat.ceil (max (2 : ℝ) 0 * (N : ℝ)) = 2 * N by
        rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ)
          by push_cast; ring, Nat.ceil_natCast], localKernel]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [MvPolynomial.zonalHarmonic_fin_succ_apply hd ℓ x y, ← mul_assoc,
      show (((d + 1 : ℕ) : ℝ) - 2) / 2 = ((d : ℝ) - 1) / 2 by push_cast; ring,
      show (2 * (ℓ : ℝ) + ((d + 1 : ℕ) : ℝ) - 2) / (((d + 1 : ℕ) : ℝ) - 2) =
        (2 * (ℓ : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) by push_cast; ring_nf]; ring
  simpa only [heq] using hC N hN x

/-- Arbitrary-order pointwise localization decay for `localKernel d N`. -/
theorem abs_localKernel_le {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ x y : Sphere d,
      |localKernel d N x y| ≤ C * (N : ℝ) ^ d / (1 + (N : ℝ) * Metric.sphericalDist x y) ^ s := by
  let lam : ℝ := ((d : ℝ) - 1) / 2; have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  obtain ⟨C₀, hC₀pos, hC₀⟩ := Polynomial.abs_tsum_gegenbauerPoly_scaling_le (lam := lam)
    (δ := 1) (B := 2) (c₀ := 1) hlam (by norm_num) (by norm_num) s (contDiff_eta _)
    (fun _ ht ↦ eta_eq_one_of_le ht.2) (fun _ ht ↦ eta_eq_zero_of_ge ht)
  refine ⟨C₀ / ((d : ℝ) - 1), div_pos hC₀pos hd1_pos, fun N hN x y ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htsum : localKernel d N x y = (1 / ((d : ℝ) - 1)) * ∑' ℓ : ℕ,
      (2 * (ℓ : ℝ) + 2 * lam) * Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
        (Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (Metric.sphericalDist x y)) := by
    rw [tsum_eq_sum (s := Finset.range (2 * N + 1)) fun ℓ hℓ ↦ by
      rw [Finset.mem_range, not_lt] at hℓ
      rw [eta_eq_zero_of_ge ((le_div_iff₀ hNpos).mpr (by exact_mod_cast (by omega : 2 * N ≤ ℓ))),
        mul_zero, zero_mul], localKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [MvPolynomial.zonalHarmonic_fin_succ_apply hd ℓ x y, Metric.cos_sphericalDist]
    have hcoeff : (1 / ((d : ℝ) - 1)) * (2 * (ℓ : ℝ) + 2 * lam) =
        (2 * (ℓ : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) := by dsimp only [lam]; ring
    linear_combination Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
      (Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (Metric.sphericalDist x y)) * hcoeff
  rw [htsum, abs_mul, abs_of_pos (one_div_pos.mpr hd1_pos)]
  have hbd := hC₀ N hN (Metric.sphericalDist x y)
    ⟨Metric.sphericalDist_nonneg x y, Metric.sphericalDist_le_pi x y⟩
  rw [show 2 * lam + 1 = (d : ℝ) by dsimp [lam]; ring, Real.rpow_natCast] at hbd
  calc (1 / ((d : ℝ) - 1)) * |∑' ℓ : ℕ, _|
      ≤ (1 / ((d : ℝ) - 1)) *
          (C₀ * (N : ℝ) ^ d / (1 + (N : ℝ) * Metric.sphericalDist x y) ^ s) := by gcongr
    _ = C₀ / ((d : ℝ) - 1) * (N : ℝ) ^ d / (1 + (N : ℝ) * Metric.sphericalDist x y) ^ s := by ring

/-! ### 2. Near-diagonal positivity of `localKernel` -/

private lemma localKernel_diag_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ x : Sphere d,
      c₁ * (N : ℝ) ^ d ≤ localKernel d N x x ∧ localKernel d N x x ≤ c₂ * (N : ℝ) ^ d := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hdiag⟩ := reproducingKernel_diag_bounds_pos hd
  refine ⟨c₁, hc₁, c₂ * 2 ^ d, by positivity, fun {N} hN x ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlo : reproducingKernel d N x x ≤ localKernel d N x x := by
    rw [reproducingKernel_apply, localKernel]
    calc ∑ ℓ ∈ Finset.range (N + 1), (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) x
        = ∑ ℓ ∈ Finset.range (N + 1), Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
            (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) x := Finset.sum_congr rfl fun ℓ hℓ ↦
          by rw [eta_eq_one_of_le ((div_le_one hNpos).mpr
            (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))), one_mul]
      _ ≤ ∑ ℓ ∈ Finset.range (2 * N + 1), Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) *
            (MvPolynomial.zonalHarmonic ℓ x : C(Sphere d, ℝ)) x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun ℓ _ _ ↦
            mul_nonneg (Real.smoothTransition.nonneg _)
              (by rw [MvPolynomial.zonalHarmonic_apply_self]; exact Nat.cast_nonneg _)
  have hhi : localKernel d N x x ≤ reproducingKernel d (2 * N) x x := by
    rw [localKernel, reproducingKernel_apply]
    exact Finset.sum_le_sum fun ℓ _ ↦ mul_le_of_le_one_left
      (by rw [MvPolynomial.zonalHarmonic_apply_self]; exact Nat.cast_nonneg _)
      (Real.smoothTransition.le_one _)
  obtain ⟨h1, _⟩ := hdiag hN x; obtain ⟨_, h2⟩ := hdiag (show 1 ≤ 2 * N by omega) x
  rw [show ((2 * N : ℕ) : ℝ) ^ d = 2 ^ d * (N : ℝ) ^ d by push_cast; rw [mul_pow]] at h2
  exact ⟨h1.trans hlo, hhi.trans (h2.trans_eq (by ring))⟩

private lemma abs_gegenbauer_one_sub_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {ℓ : ℕ} (hℓ : ℓ ≤ 2 * N) :
    |(Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) ℓ).eval 1 -
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) ℓ).eval t| ≤
      (1 - t) * (((d : ℝ) - 1) * Real.exp (d : ℝ) * 2 ^ d * (N : ℝ) ^ d) := by
  let lam : ℝ := ((d : ℝ) - 1) / 2; have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases eq_or_lt_of_le ht.2 with ht1 | hlt
  · rw [ht1, sub_self, abs_zero]; positivity
  · let P := Polynomial.gegenbauerPoly ℝ lam ℓ
    obtain ⟨u, hu, hslope⟩ := exists_deriv_eq_slope P.eval hlt
      P.continuous.continuousOn P.differentiable.differentiableOn
    have hderiv_eq : P.eval 1 - P.eval t = (1 - t) * P.derivative.eval u := by
      rw [← Polynomial.deriv, hslope, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hderiv_bd : |P.derivative.eval u| ≤
        ((d : ℝ) - 1) * Real.exp (d : ℝ) * 2 ^ d * (N : ℝ) ^ d := by
      rcases ℓ with _ | k
      · simp only [P, Polynomial.derivative_gegenbauerPoly_zero, Polynomial.eval_zero, abs_zero]
        positivity
      · rw [show P = Polynomial.gegenbauerPoly ℝ lam (k + 1) by rfl,
          Polynomial.derivative_gegenbauerPoly, Polynomial.eval_mul, Polynomial.eval_C,
          abs_mul, abs_of_pos (mul_pos two_pos hlam)]
        have h1 := Polynomial.abs_gegenbauerPoly_eval_le_eval_one (lam := lam + 1)
          (by linarith) k ⟨ht.1.trans hu.1.le, hu.2.le⟩
        have h2 := Polynomial.eval_one_gegenbauerPoly_le_rpow (lam := lam + 1) (by linarith) k
        rw [show 2 * (lam + 1) - 1 = (d : ℝ) by dsimp [lam]; ring,
          max_eq_left (Nat.cast_nonneg d), Real.rpow_natCast] at h2
        have hk_le : ((k : ℝ) + 1) ^ d ≤ (2 * (N : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hℓ) d
        calc 2 * lam * |(Polynomial.gegenbauerPoly ℝ (lam + 1) k).eval u|
            ≤ 2 * lam * (Real.exp (d : ℝ) * ((k : ℝ) + 1) ^ d) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ ≤ 2 * lam * (Real.exp (d : ℝ) * (2 * (N : ℝ)) ^ d) := by gcongr
          _ = ((d : ℝ) - 1) * Real.exp (d : ℝ) * 2 ^ d * (N : ℝ) ^ d := by
              dsimp only [lam]; rw [mul_pow]; ring
    rw [hderiv_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_left hderiv_bd h1t_nn

private lemma localKernel_near_diag_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ c₁ > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ x y : Sphere d,
      c₁ * (N : ℝ) ^ d ≤ localKernel d N x x ∧
      (Metric.sphericalDist x y ≤ δ₀ / (N : ℝ) →
        (1 / 2 : ℝ) * localKernel d N x x ≤ localKernel d N x y) := by
  obtain ⟨c₁, hc₁, _, _, hdiag⟩ := localKernel_diag_bounds hd
  let lam : ℝ := ((d : ℝ) - 1) / 2; have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  let C_lip : ℝ := (3 * (4 + (d : ℝ)) * Real.exp (d : ℝ) * 2 ^ d) / 2 + 1
  have hClip_pos : 0 < C_lip := by positivity
  let δ₀ : ℝ := min 1 (Real.sqrt (c₁ / (2 * C_lip)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, c₁, hc₁, fun {N} hN x y ↦ ⟨(hdiag hN x).1, fun hdist ↦ ?_⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set t : ℝ := ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le]; simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm
      (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1)))
  have h1t : 1 - t ≤ Metric.sphericalDist x y ^ 2 / 2 := by
    rw [show t = Real.cos (Metric.sphericalDist x y) from (Metric.cos_sphericalDist x y).symm]
    have hcos : Real.cos (Metric.sphericalDist x y) =
        Real.cos (Metric.sphericalDist x y / 2) ^ 2 -
          Real.sin (Metric.sphericalDist x y / 2) ^ 2 := by
      simpa [two_mul] using Real.cos_two_mul' (Metric.sphericalDist x y / 2)
    have hsin : Real.sin (Metric.sphericalDist x y / 2) ^ 2 ≤ (Metric.sphericalDist x y / 2) ^ 2 :=
      by rw [← sq_abs (Real.sin _), ← sq_abs (Metric.sphericalDist x y / 2)]; exact
        pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith [Real.sin_sq_add_cos_sq (Metric.sphericalDist x y / 2)]
  have hdiff_eq : localKernel d N x x - localKernel d N x y = ∑ ℓ ∈ Finset.range (2 * N + 1),
      ((2 * (ℓ : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) *
        Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ))) *
      ((Polynomial.gegenbauerPoly ℝ lam ℓ).eval 1 -
        (Polynomial.gegenbauerPoly ℝ lam ℓ).eval t) := by
    simp only [localKernel, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [MvPolynomial.zonalHarmonic_fin_succ_apply hd ℓ x x,
      MvPolynomial.zonalHarmonic_fin_succ_apply hd ℓ x y,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]; ring
  have hsum_le : |localKernel d N x x - localKernel d N x y| ≤
      ∑ _ℓ ∈ Finset.range (2 * N + 1), (((4 + (d : ℝ)) / ((d : ℝ) - 1)) * (N : ℝ)) *
        ((Metric.sphericalDist x y ^ 2 / 2) *
          (((d : ℝ) - 1) * Real.exp (d : ℝ) * 2 ^ d * (N : ℝ) ^ d)) := by
    rw [hdiff_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    have hℓ_le : ℓ ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hcoeff_nn : 0 ≤ (2 * (ℓ : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) *
        Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) :=
      mul_nonneg (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) hd1_pos.le)
        (Real.smoothTransition.nonneg _)
    have hcoeff_le : (2 * (ℓ : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) *
        Real.smoothTransition (2 - (ℓ : ℝ) / (N : ℝ)) ≤
        ((4 + (d : ℝ)) / ((d : ℝ) - 1)) * (N : ℝ) := by
      refine (mul_le_of_le_one_right (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
        hd1_pos.le) (Real.smoothTransition.le_one _)).trans ?_
      rw [mul_comm, div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ hd1_pos.le
      have hℓN : (ℓ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hℓ_le
      nlinarith
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    exact mul_le_mul hcoeff_le ((abs_gegenbauer_one_sub_le hd hN ht_Icc hℓ_le).trans
      (mul_le_mul_of_nonneg_right h1t (by positivity))) (abs_nonneg _) (by positivity)
  have hdiff : |localKernel d N x x - localKernel d N x y| ≤
      C_lip * (N : ℝ) ^ d * ((N : ℝ) * Metric.sphericalDist x y) ^ 2 := by
    refine hsum_le.trans ?_; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcard : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith
    calc ((2 * N + 1 : ℕ) : ℝ) * ((((4 + (d : ℝ)) / ((d : ℝ) - 1)) * (N : ℝ)) *
            ((Metric.sphericalDist x y ^ 2 / 2) *
              (((d : ℝ) - 1) * Real.exp (d : ℝ) * 2 ^ d * (N : ℝ) ^ d)))
        ≤ (3 * (N : ℝ)) * ((((4 + (d : ℝ)) / ((d : ℝ) - 1)) * (N : ℝ)) *
            ((Metric.sphericalDist x y ^ 2 / 2) *
              (((d : ℝ) - 1) * Real.exp (d : ℝ) * 2 ^ d * (N : ℝ) ^ d))) := by gcongr
      _ = ((3 * (4 + (d : ℝ)) * Real.exp (d : ℝ) * 2 ^ d) / 2) *
            (N : ℝ) ^ d * ((N : ℝ) * Metric.sphericalDist x y) ^ 2 := by field_simp [hd1_pos.ne']
      _ ≤ C_lip * (N : ℝ) ^ d * ((N : ℝ) * Metric.sphericalDist x y) ^ 2 := by
          gcongr; dsimp only [C_lip]; linarith
  have hNdist : ((N : ℝ) * Metric.sphericalDist x y) ^ 2 ≤ c₁ / (2 * C_lip) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hNpos.le (Metric.sphericalDist_nonneg x y))
      ((le_div_iff₀' hNpos).mp hdist) 2
    have hsq2 := pow_le_pow_left₀ hδ₀_pos.le (min_le_right 1 (Real.sqrt (c₁ / (2 * C_lip)))) 2
    rw [Real.sq_sqrt (by positivity)] at hsq2; exact hsq.trans hsq2
  have hdiff_small : |localKernel d N x x - localKernel d N x y| ≤ (c₁ / 2) * (N : ℝ) ^ d :=
    (hdiff.trans (mul_le_mul_of_nonneg_left hNdist (by positivity))).trans_eq
      (by field_simp [hClip_pos.ne'])
  linarith [(hdiag hN x).1, (abs_le.mp hdiff_small).2]

/-! ### 3. Radial decay integral and local discrete measure bound -/

/-- Radial kernel decay integral bound on `𝕊^d` for `α > d`. -/
theorem integral_div_one_add_mul_sphericalDist_le {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα : (d : ℝ) < α) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ x : Sphere d,
      ∫ y : Sphere d, (1 + (N : ℝ) * Metric.sphericalDist x y) ^ (-α) ∂sphereMeasure d ≤
        C * (N : ℝ) ^ (-(d : ℝ)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := MeasureTheory.integral_rpow_div_one_add_mul_le (d := d + 1)
    (by omega) (α := α) (by push_cast; linarith)
  have hnorm_pos := MeasureTheory.sphereZonalNormConst_pos (d := d + 1) (by omega)
  refine ⟨MeasureTheory.sphereZonalNormConst (d + 1) * C₀, mul_pos hnorm_pos hC₀pos, ?_⟩
  intro N hN x; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun t ↦ (1 + (N : ℝ) * Real.arccos t) ^ (-α)
  have hg_cont : Continuous g := Continuous.rpow_const (by fun_prop) fun t ↦
    Or.inl (by linarith [mul_nonneg hNpos.le (Real.arccos_nonneg t)])
  have hfun : (fun y : Sphere d ↦ (1 + (N : ℝ) * Metric.sphericalDist x y) ^ (-α)) =
      fun y : Sphere d ↦ g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by ext y; simp only [g, Metric.sphericalDist_def]
  rw [hfun, MeasureTheory.integral_zonal_uniformSphereMeasure (d := d + 1) (by omega) x
    hg_cont.aestronglyMeasurable, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hnorm_pos.le
  have hint_lhs : IntervalIntegrable
      (fun θ ↦ g (Real.cos θ) * Real.sin θ ^ (d + 1 - 2)) volume 0 Real.pi :=
    ((hg_cont.comp Real.continuous_cos).mul
      (Real.continuous_sin.pow _)).intervalIntegrable 0 Real.pi
  have hint_le : ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ (d + 1 - 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ (d + 1 - 2) / (1 + (N : ℝ) * θ) ^ α := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le hint_lhs ?_ fun θ hθ ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le Real.pi_pos.le]
      exact (continuous_pow (d + 1 - 2)).continuousOn.div
        (ContinuousOn.rpow_const (by fun_prop) fun θ hθ ↦
          Or.inl (by linarith [mul_nonneg hNpos.le hθ.1]))
        fun θ hθ ↦ (Real.rpow_pos_of_pos (by linarith [mul_nonneg hNpos.le hθ.1]) _).ne'
    · dsimp only [g]
      have hbase_nn : 0 ≤ 1 + (N : ℝ) * θ := by linarith [mul_nonneg hNpos.le hθ.1]
      rw [Real.arccos_cos hθ.1 hθ.2, Real.rpow_neg hbase_nn, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) (Real.sin_le hθ.1) _)
        (Real.rpow_nonneg hbase_nn _)
  refine hint_le.trans ?_
  simpa only [show ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) by push_cast; ring] using hC₀ N hN

private lemma integral_localKernel_pow_le {d m k₀ : ℕ} (hm : 1 ≤ m)
    {p₀ c₁ C_dec C_rad : ℝ} (hp₀ : 0 < p₀) (hc₁ : 0 < c₁) (hCdec : 0 ≤ C_dec)
    (x₀ : Sphere d) (hK₀_lo : c₁ * (m : ℝ) ^ d ≤ localKernel d m x₀ x₀)
    (hdec : ∀ y : Sphere d, |localKernel d m x₀ y| ≤
      C_dec * (m : ℝ) ^ d / (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ 2)
    (hrad : ∫ y : Sphere d, (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ (-(2 * (k₀ : ℝ) * p₀))
      ∂sphereMeasure d ≤ C_rad * (m : ℝ) ^ (-(d : ℝ))) :
    ∫ y : Sphere d, |(((localKernel d m x₀ x₀)⁻¹ • localKernelCont d m x₀) ^ k₀) y| ^ p₀
        ∂sphereMeasure d ≤ (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * C_rad * (m : ℝ) ^ (-(d : ℝ)) := by
  have hmposR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let K₀ : ℝ := localKernel d m x₀ x₀
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) hK₀_lo
  let g : C(Sphere d, ℝ) := (K₀⁻¹ • localKernelCont d m x₀) ^ k₀
  have hpt (y : Sphere d) : |g y| ^ p₀ ≤ (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) *
      (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ (-(2 * (k₀ : ℝ) * p₀)) := by
    have hbase_nn : 0 ≤ 1 + (m : ℝ) * Metric.sphericalDist x₀ y :=
      (one_add_mul_dist_pos hmposR.le x₀ y).le
    have hratio : |localKernel d m x₀ y| / K₀ ≤
        (C_dec / c₁) / (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ 2 :=
      (div_le_div₀ (by positivity) (hdec y) (by positivity) hK₀_lo).trans_eq
        (by field_simp [(pow_pos hmposR d).ne', hc₁.ne'])
    have hg_le : |g y| ≤ ((C_dec / c₁) / (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ 2) ^ k₀ := by
      have hg_eval : g y = (localKernel d m x₀ y / K₀) ^ k₀ := by
        simp only [g, ContinuousMap.pow_apply, ContinuousMap.smul_apply, smul_eq_mul,
          localKernelCont_apply, div_eq_inv_mul]
      rw [hg_eval, abs_pow, abs_div, abs_of_pos hK₀_pos]
      exact pow_le_pow_left₀ (by positivity) hratio k₀
    refine (Real.rpow_le_rpow (abs_nonneg _) hg_le hp₀.le).trans_eq ?_
    rw [← Real.rpow_natCast _ k₀, ← Real.rpow_mul (by positivity),
      Real.div_rpow (div_nonneg hCdec hc₁.le) (pow_nonneg hbase_nn 2),
      ← Real.rpow_natCast (1 + (m : ℝ) * Metric.sphericalDist x₀ y) 2,
      ← Real.rpow_mul hbase_nn, div_eq_mul_inv, ← Real.rpow_neg hbase_nn]; congr 2; ring
  have hint_g : Integrable (fun y : Sphere d ↦ |g y| ^ p₀) (sphereMeasure d) :=
    integrable_sphere (g.continuous.abs.rpow_const fun _ ↦ Or.inr hp₀.le)
  have hint_rhs : Integrable (fun y : Sphere d ↦ (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) *
      (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ (-(2 * (k₀ : ℝ) * p₀))) (sphereMeasure d) :=
    integrable_sphere (continuous_const.mul (Continuous.rpow_const
      (continuous_one_add_mul_dist m x₀)
      fun y ↦ Or.inl (one_add_mul_dist_pos hmposR.le x₀ y).ne'))
  change ∫ y : Sphere d, |g y| ^ p₀ ∂sphereMeasure d ≤ _
  calc ∫ y : Sphere d, |g y| ^ p₀ ∂sphereMeasure d
      ≤ ∫ y : Sphere d, (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) *
          (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ (-(2 * (k₀ : ℝ) * p₀))
          ∂sphereMeasure d := integral_mono hint_g hint_rhs hpt
    _ = (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * ∫ y : Sphere d,
          (1 + (m : ℝ) * Metric.sphericalDist x₀ y) ^ (-(2 * (k₀ : ℝ) * p₀)) ∂sphereMeasure d :=
        integral_const_mul _ _
    _ ≤ (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * (C_rad * (m : ℝ) ^ (-(d : ℝ))) := by gcongr
    _ = (C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * C_rad * (m : ℝ) ^ (-(d : ℝ)) := by ring

/-- Local discrete measure bound: sampling upper bound at degree `N` bounds total node weight in
balls of radius `δ₀ / N` by `O(C₁ * N^{-d})`. -/
theorem local_discrete_measure_bound {d : ℕ} (hd : 2 ≤ d) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ C_loc > 0,
      ∀ (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ), (∀ ω ∈ Γ, 0 < μ ω) →
        ∀ (N : ℕ), 1 ≤ N → ∀ (C₁ : ℝ),
          (∀ p ∈ spherePolySubmodule d N,
            ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ x : Sphere d, |p x| ^ p₀ ∂sphereMeasure d) →
          ∀ (x₀ : Sphere d) (S : Finset (Sphere d)), S ⊆ Γ →
            (∀ ω ∈ S, Metric.sphericalDist ω x₀ ≤ δ₀ / (N : ℝ)) →
            ∑ ω ∈ S, μ ω ≤ C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, c₁, hc₁, hnear⟩ := localKernel_near_diag_pos hd
  obtain ⟨C_dec, hCdec_pos, hdec⟩ := abs_localKernel_le hd 2
  let k₀ : ℕ := Nat.ceil (((d : ℝ) + 1) / (2 * p₀)) + 1; have hk₀_pos : 0 < k₀ := Nat.succ_pos _
  have hk₀_gt : (d : ℝ) < 2 * (k₀ : ℝ) * p₀ := by
    have hlt : ((d : ℝ) + 1) / (2 * p₀) < (k₀ : ℝ) := by
      dsimp only [k₀]; push_cast; linarith [Nat.le_ceil (((d : ℝ) + 1) / (2 * p₀))]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * p₀)).mp hlt]
  obtain ⟨C_rad, hCrad_pos, hrad⟩ := integral_div_one_add_mul_sphericalDist_le hd hk₀_gt
  let C_sm : ℝ := (2 * (k₀ : ℝ)) ^ d
  let C_lg : ℝ := (2 : ℝ) ^ ((k₀ : ℝ) * p₀) *
    ((C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * C_rad) * (4 * (k₀ : ℝ)) ^ d
  let C_loc : ℝ := max C_sm C_lg
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, C_loc, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Γ μ hμ N hN C₁ hsamp x₀ S hS_sub hS_dist
  have hC₁ : 0 ≤ C₁ := nonneg_of_sampling_hyp hμ hsamp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hN_sm : N < 2 * k₀
  · have h1 := hsamp 1 (one_mem_spherePolySubmodule d N)
    simp only [ContinuousMap.one_apply, abs_one, Real.one_rpow, mul_one, integral_const,
      probReal_univ, smul_eq_mul] at h1
    have hS_le : ∑ ω ∈ S, μ ω ≤ ∑ ω ∈ Γ, μ ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ω hω _ ↦ (hμ ω hω).le
    have hN_pow : (1 : ℝ) ≤ (2 * (k₀ : ℝ)) ^ d * (N : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hNpos d), one_mul]
      exact pow_le_pow_left₀ hNpos.le (by exact_mod_cast hN_sm.le) d
    calc ∑ ω ∈ S, μ ω ≤ C₁ := hS_le.trans h1
      _ ≤ C₁ * ((2 * (k₀ : ℝ)) ^ d * (N : ℝ) ^ (-(d : ℝ))) := by
          simpa using mul_le_mul_of_nonneg_left hN_pow hC₁
      _ = C_sm * C₁ * (N : ℝ) ^ (-(d : ℝ)) := by dsimp only [C_sm]; ring
      _ ≤ C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)) := by gcongr; exact le_max_left _ _
  · push Not at hN_sm; let m : ℕ := N / (2 * k₀)
    have hm_pos : 1 ≤ m := Nat.div_pos hN_sm (mul_pos two_pos hk₀_pos)
    have hm_le_N : m ≤ N := Nat.div_le_self N (2 * k₀)
    have hmposR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hN_le_m : (N : ℝ) ≤ 4 * (k₀ : ℝ) * (m : ℝ) := by
      have hdiv : N < (2 * k₀) * (m + 1) := Nat.lt_mul_div_succ N (mul_pos two_pos hk₀_pos)
      have h2m : (2 * k₀) * (m + 1) ≤ (2 * k₀) * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast (by nlinarith [hdiv, h2m] : N ≤ 4 * k₀ * m)
    have hm_deg : k₀ * (2 * m) ≤ N := by
      rw [show k₀ * (2 * m) = (2 * k₀) * m by ring]; exact Nat.mul_div_le N (2 * k₀)
    let K₀ : ℝ := localKernel d m x₀ x₀
    have hK₀_lo : c₁ * (m : ℝ) ^ d ≤ K₀ := (hnear hm_pos x₀ x₀).1
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) hK₀_lo
    let g : C(Sphere d, ℝ) := (K₀⁻¹ • localKernelCont d m x₀) ^ k₀
    have hg_mem : g ∈ spherePolySubmodule d N := spherePolySubmodule_mono hm_deg
      (pow_mem_spherePolySubmodule (Submodule.smul_mem _ _ (localKernelCont_mem d m x₀)) k₀)
    have hg_lo : ∀ ω ∈ S, (1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀) ≤ |g ω| ^ p₀ := fun ω hω ↦ by
      have hdist_m : Metric.sphericalDist x₀ ω ≤ δ₀ / (m : ℝ) := by
        rw [Metric.sphericalDist_comm]
        exact (hS_dist ω hω).trans (div_le_div_of_nonneg_left hδ₀_pos.le hmposR
          (by exact_mod_cast hm_le_N))
      have hratio : (1 / 2 : ℝ) ≤ localKernel d m x₀ ω / K₀ :=
        (le_div_iff₀ hK₀_pos).mpr ((hnear hm_pos x₀ ω).2 hdist_m)
      have hg_ge : (1 / 2 : ℝ) ^ k₀ ≤ |g ω| := by
        have hg_eval : g ω = (localKernel d m x₀ ω / K₀) ^ k₀ := by
          simp only [g, ContinuousMap.pow_apply, ContinuousMap.smul_apply, smul_eq_mul,
            localKernelCont_apply, div_eq_inv_mul]
        rw [hg_eval, abs_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_pow_left₀ (by norm_num) hratio k₀
      calc (1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀) = ((1 / 2 : ℝ) ^ k₀) ^ p₀ := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) k₀, ← Real.rpow_mul (by norm_num)]
        _ ≤ |g ω| ^ p₀ := Real.rpow_le_rpow (by positivity) hg_ge hp₀.le
    have hS_lower : (1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀) * ∑ ω ∈ S, μ ω ≤ ∑ ω ∈ Γ, μ ω * |g ω| ^ p₀ :=
      calc (1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀) * ∑ ω ∈ S, μ ω
          = ∑ ω ∈ S, μ ω * (1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ ω ∈ S, μ ω * |g ω| ^ p₀ := Finset.sum_le_sum fun ω hω ↦
            mul_le_mul_of_nonneg_left (hg_lo ω hω) (hμ ω (hS_sub hω)).le
        _ ≤ ∑ ω ∈ Γ, μ ω * |g ω| ^ p₀ := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ω hω _ ↦
            mul_nonneg (hμ ω hω).le (Real.rpow_nonneg (abs_nonneg _) _)
    have hint_upper := integral_localKernel_pow_le hm_pos hp₀ hc₁ hCdec_pos.le x₀ hK₀_lo
      (hdec m hm_pos x₀) (hrad m hm_pos x₀)
    have hS_mid := (hS_lower.trans (hsamp g hg_mem)).trans
      (mul_le_mul_of_nonneg_left hint_upper hC₁)
    have hm_neg_d : (m : ℝ) ^ (-(d : ℝ)) ≤ (4 * (k₀ : ℝ)) ^ d * (N : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hmposR.le, Real.rpow_neg hNpos.le, Real.rpow_natCast, Real.rpow_natCast,
        inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hmposR d) (pow_pos hNpos d),
        one_mul, ← mul_pow]; exact pow_le_pow_left₀ hNpos.le hN_le_m d
    have hinv_half : ((1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀))⁻¹ = (2 : ℝ) ^ ((k₀ : ℝ) * p₀) := by
      rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
    calc ∑ ω ∈ S, μ ω
        ≤ ((1 / 2 : ℝ) ^ ((k₀ : ℝ) * p₀))⁻¹ *
            (C₁ * ((C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * C_rad * (m : ℝ) ^ (-(d : ℝ)))) :=
          (le_inv_mul_iff₀ (by positivity)).mpr hS_mid
      _ ≤ (2 : ℝ) ^ ((k₀ : ℝ) * p₀) * (C₁ * ((C_dec / c₁) ^ ((k₀ : ℝ) * p₀) * C_rad *
            ((4 * (k₀ : ℝ)) ^ d * (N : ℝ) ^ (-(d : ℝ))))) := by rw [hinv_half]; gcongr
      _ = C_lg * C₁ * (N : ℝ) ^ (-(d : ℝ)) := by dsimp only [C_lg]; ring
      _ ≤ C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)) := by gcongr; exact le_max_right _ _

/-! ### 4. Dyadic shell covering bound -/

private lemma mem_closedSphericalCap_cos_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a x : sphere (0 : E) 1} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    x ∈ Metric.closedSphericalCap (a : E) (Real.cos r) ↔ Metric.sphericalDist x a ≤ r := by
  rw [Metric.mem_closedSphericalCap, ← Metric.cos_sphericalDist x a]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
    ⟨Metric.sphericalDist_nonneg x a, Metric.sphericalDist_le_pi x a⟩

/-- Maximal `ρ₁`-separated subset covering `U` at radius `2 * ρ₁`. -/
theorem maximal_separated_cover {d : ℕ} (U : Set (Sphere d)) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ Z : Finset (Sphere d), (Z : Set (Sphere d)) ⊆ U ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ρ₁ ≤ dist z₁ z₂) ∧
      (∀ x ∈ U, ∃ z ∈ Z, dist x z ≤ 2 * ρ₁) := by
  obtain ⟨C, hCU, hcov, _⟩ := Metric.exists_finset_closedBall_sphere_cover U hρ₁
  classical
  let sepFin : Finset (Finset (Sphere d)) :=
    C.powerset.filter fun Z ↦ ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → ρ₁ ≤ dist z₁ z₂
  have hsep_ne : sepFin.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset C), fun _ h ↦ by simp at h⟩⟩
  obtain ⟨Z, hZ_mem, hZ_max⟩ := Finset.exists_max_image sepFin Finset.card hsep_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hZ_mem; rcases hZ_mem with ⟨hZC, hZ_sep⟩
  refine ⟨Z, fun z hz ↦ hCU (hZC hz), hZ_sep, fun x hx ↦ ?_⟩
  obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have hc_near : ∃ z ∈ Z, dist c z < ρ₁ := by
    by_cases hcZ : c ∈ Z
    · exact ⟨c, hcZ, by simpa using hρ₁⟩
    · by_contra hno; push Not at hno; let Z' : Finset (Sphere d) := insert c Z
      have hZ'_mem : Z' ∈ sepFin := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨hcC, hZC⟩, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁Z <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂Z
        · exact (hne rfl).elim
        · exact hno z₂ hz₂Z
        · rw [dist_comm]; exact hno z₁ hz₁Z
        · exact hZ_sep z₁ hz₁Z z₂ hz₂Z hne
      exact (show Z.card < Z'.card by rw [Finset.card_insert_of_notMem hcZ]; omega).not_ge
        (hZ_max Z' hZ'_mem)
  obtain ⟨z, hzZ, hcz⟩ := hc_near
  exact ⟨z, hzZ, (dist_triangle x c z).trans (by linarith [mem_closedBall.mp hxc, hcz.le])⟩

/-- Geodesic `r₀`-covering cardinality bound on spherical caps of radius `2^j * r₀`. -/
theorem exists_shell_card_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_cov > 0, ∀ {r₀ : ℝ}, 0 < r₀ → r₀ ≤ 1 → ∀ (y : Sphere d) (j : ℕ),
      ∃ Z : Finset (Sphere d),
        (∀ x : Sphere d, Metric.sphericalDist x y ≤ (2 : ℝ) ^ j * r₀ →
          ∃ z ∈ Z, Metric.sphericalDist x z ≤ r₀) ∧
        (Z.card : ℝ) ≤ C_cov * ((2 : ℝ) ^ j) ^ d := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hcap⟩ :=
    MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds (d := d + 1) (by omega)
  refine ⟨(c₂ / c₁) * (12 * Real.pi) ^ d, by positivity, fun {r₀} hr₀ hr₀1 y j ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let U : Set (Sphere d) := {x : Sphere d | Metric.sphericalDist x y ≤ (2 : ℝ) ^ j * r₀}
  let ρ₁ : ℝ := r₀ / (2 * Real.pi); have hρ₁_pos : 0 < ρ₁ := div_pos hr₀ (by positivity)
  have hρ₁_le : ρ₁ / 3 ≤ Real.pi := by
    have h6pi : (1 : ℝ) ≤ 6 * Real.pi := by nlinarith [Real.two_le_pi]
    calc r₀ / (2 * Real.pi) / 3 = r₀ / (6 * Real.pi) := by ring
      _ ≤ 1 / 1 := div_le_div₀ zero_le_one hr₀1 zero_lt_one h6pi
      _ ≤ Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨Z, hZU, hZ_sep, hZ_cov⟩ := maximal_separated_cover U hρ₁_pos
  refine ⟨Z, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨z, hzZ, hxz⟩ := hZ_cov x hx
    have hgeo : Metric.sphericalDist x z ≤ (Real.pi / 2) * dist x z := by
      simpa [Subtype.dist_eq, dist_eq_norm] using
        Metric.sphericalDist_le_pi_div_two_mul_norm_sub x z
    exact ⟨z, hzZ, (hgeo.trans (mul_le_mul_of_nonneg_left hxz (by positivity))).trans
      (by dsimp only [ρ₁]; field_simp [Real.pi_pos.ne']; linarith)⟩
  · have hdisj : (Z : Set (Sphere d)).PairwiseDisjoint fun z ↦ Metric.closedBall z (ρ₁ / 3) := by
      intro z₁ hz₁ z₂ hz₂ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
      have h13 : dist z₁ z₂ ≤ (2 / 3) * ρ₁ := calc
        dist z₁ z₂ ≤ dist z₁ w + dist w z₂ := dist_triangle z₁ w z₂
        _ ≤ ρ₁ / 3 + ρ₁ / 3 := by
            rw [dist_comm z₁ w]; exact add_le_add (mem_closedBall.mp hw₁) (mem_closedBall.mp hw₂)
        _ = (2 / 3) * ρ₁ := by ring
      linarith [hZ_sep z₁ hz₁ z₂ hz₂ hne]
    let R : ℝ := min Real.pi (2 * ((2 : ℝ) ^ j * r₀))
    have hR0 : 0 ≤ R := le_min Real.pi_pos.le (by positivity)
    have hRpi : R ≤ Real.pi := min_le_left _ _
    have hball_sub : (⋃ z ∈ Z, Metric.closedBall z (ρ₁ / 3)) ⊆
        Metric.closedSphericalCap (y : E) (Real.cos R) := by
      intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨z, hzZ, hxz⟩
      rw [mem_closedSphericalCap_cos_iff hR0 hRpi]
      have hzy : Metric.sphericalDist z y ≤ (2 : ℝ) ^ j * r₀ := hZU hzZ
      have hxz_geo : Metric.sphericalDist x z ≤ (Real.pi / 2) * (ρ₁ / 3) := by
        have h1 : Metric.sphericalDist x z ≤ (Real.pi / 2) * dist x z := by
          simpa [Subtype.dist_eq, dist_eq_norm] using
            Metric.sphericalDist_le_pi_div_two_mul_norm_sub x z
        exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hxz) (by positivity))
      have hxz_le : Metric.sphericalDist x z ≤ (2 : ℝ) ^ j * r₀ := by
        have h1 : (Real.pi / 2) * (ρ₁ / 3) = r₀ / 12 := by
          dsimp only [ρ₁]; field_simp [Real.pi_pos.ne']; norm_num
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith [hr₀]
      exact le_min (Metric.sphericalDist_le_pi x y)
        ((Metric.sphericalDist_triangle x z y).trans (by linarith))
    have hlow_ball (z : Sphere d) :
        c₁ * (ρ₁ / 3) ^ d ≤ (sphereMeasure d).real (Metric.closedBall z (ρ₁ / 3)) := by
      have hcap_sub : Metric.closedSphericalCap (z : E) (Real.cos (ρ₁ / 3)) ⊆
          Metric.closedBall z (ρ₁ / 3) := fun w hw ↦ by
        rw [mem_closedSphericalCap_cos_iff (by positivity) hρ₁_le] at hw
        rw [mem_closedBall, Subtype.dist_eq, dist_eq_norm]
        exact (Metric.norm_sub_le_sphericalDist w z).trans hw
      have hb := (hcap z ⟨by positivity, hρ₁_le⟩).1
      rw [show (d + 1) - 1 = d by omega] at hb; exact hb.trans (measureReal_mono hcap_sub)
    have hsum_low : (Z.card : ℝ) * (c₁ * (ρ₁ / 3) ^ d) ≤
        (sphereMeasure d).real (⋃ z ∈ Z, Metric.closedBall z (ρ₁ / 3)) := by
      rw [measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall]
      calc (Z.card : ℝ) * (c₁ * (ρ₁ / 3) ^ d)
          = ∑ _z ∈ Z, c₁ * (ρ₁ / 3) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Z, (sphereMeasure d).real (Metric.closedBall z (ρ₁ / 3)) :=
            Finset.sum_le_sum fun z _ ↦ hlow_ball z
    have hsum_hi : (sphereMeasure d).real (⋃ z ∈ Z, Metric.closedBall z (ρ₁ / 3)) ≤
        c₂ * (2 * ((2 : ℝ) ^ j * r₀)) ^ d := by
      have hb := (hcap y ⟨hR0, hRpi⟩).2; rw [show (d + 1) - 1 = d by omega] at hb
      exact (measureReal_mono hball_sub).trans
        (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 (min_le_right _ _) d) hc₂.le))
    have hdiv : (Z.card : ℝ) ≤ (c₂ * (2 * ((2 : ℝ) ^ j * r₀)) ^ d) / (c₁ * (ρ₁ / 3) ^ d) :=
      (le_div_iff₀ (by positivity)).mpr (hsum_low.trans hsum_hi)
    refine hdiv.trans_eq ?_
    have hr_eq : 2 * ((2 : ℝ) ^ j * r₀) = (12 * Real.pi * (2 : ℝ) ^ j) * (ρ₁ / 3) := by
      dsimp only [ρ₁]; field_simp [Real.pi_pos.ne']; ring
    rw [hr_eq, mul_pow]
    field_simp [hc₁.ne', (pow_pos (by positivity : 0 < ρ₁ / 3) d).ne']; rw [mul_pow]

private lemma exists_dyadic_shell_index {r₀ a : ℝ} (ha : r₀ < a) :
    ∀ m : ℕ, a ≤ (2 : ℝ) ^ m * r₀ →
      ∃ k ∈ Finset.range m, (2 : ℝ) ^ k * r₀ < a ∧ a ≤ (2 : ℝ) ^ (k + 1) * r₀
  | 0, h0 => by simp only [pow_zero, one_mul] at h0; linarith
  | m + 1, hm1 => by
    by_cases hm : a ≤ (2 : ℝ) ^ m * r₀
    · obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell_index ha m hm
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), h1, h2⟩
    · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), not_le.mp hm, hm1⟩

private lemma dyadic_shell_kernel_bound {d : ℕ} (hd : 2 ≤ d) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C_shell > 0, ∀ (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ), (∀ ω ∈ Γ, 0 < μ ω) →
      ∀ (N M : ℕ), 1 ≤ N → N ≤ M → ∀ (C₁ : ℝ),
        (∀ p ∈ spherePolySubmodule d N,
          ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ x : Sphere d, |p x| ^ p₀ ∂sphereMeasure d) →
        ∀ y : Sphere d, ∑ ω ∈ Γ, μ ω * (M : ℝ) ^ d /
            (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1) ≤
          C_shell * C₁ * ((M : ℝ) / (N : ℝ)) ^ d := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, C_loc, hCloc_pos, hloc⟩ := local_discrete_measure_bound hd hp₀
  obtain ⟨C_cov, hCcov_pos, hcov⟩ := exists_shell_card_bound hd
  let C_shell : ℝ := C_loc + 2 * (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1))
  refine ⟨C_shell, by positivity, fun Γ μ hμ N M hN hNM C₁ hsamp y ↦ ?_⟩; classical
  have hC₁ : 0 ≤ C₁ := nonneg_of_sampling_hyp hμ hsamp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMN_ge : (1 : ℝ) ≤ (M : ℝ) / (N : ℝ) := (one_le_div hNpos).mpr (by exact_mod_cast hNM)
  let r₀ : ℝ := δ₀ / (N : ℝ); have hr₀_pos : 0 < r₀ := div_pos hδ₀_pos hNpos
  have hr₀_le : r₀ ≤ 1 := div_le_one_of_le₀ (hδ₀_le.trans (by exact_mod_cast hN)) hNpos.le
  let J : ℕ := Nat.ceil (Real.pi / r₀) + 1
  have hpi_lt : Real.pi < (2 : ℝ) ^ J * r₀ := by
    have hlt_J : Real.pi / r₀ < (J : ℝ) := by
      dsimp [J]; push_cast; linarith [Nat.le_ceil (Real.pi / r₀)]
    exact (div_lt_iff₀ hr₀_pos).mp (hlt_J.trans (by exact_mod_cast Nat.lt_pow_self one_lt_two))
  let Γ₀ : Finset (Sphere d) := Γ.filter fun ω ↦ Metric.sphericalDist ω y ≤ r₀
  let A : ℕ → Finset (Sphere d) := fun k ↦ Γ.filter fun ω ↦
    (2 : ℝ) ^ k * r₀ < Metric.sphericalDist ω y ∧ Metric.sphericalDist ω y ≤ (2 : ℝ) ^ (k + 1) * r₀
  have hcov_Γ : Γ ⊆ Γ₀ ∪ (Finset.range J).biUnion A := fun ω hω ↦ by
    by_cases hle : Metric.sphericalDist ω y ≤ r₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hle⟩)
    · obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell_index (not_le.mp hle) J
        ((Metric.sphericalDist_le_pi ω y).trans hpi_lt.le)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hω, h1, h2⟩⟩)
  let term : Sphere d → ℝ := fun ω ↦
    μ ω * (M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)
  have hterm_nn : ∀ ω ∈ Γ, 0 ≤ term ω := fun ω hω ↦ div_nonneg
    (mul_nonneg (hμ ω hω).le (pow_nonneg hMpos.le d))
    (pow_nonneg (one_add_mul_dist_pos hMpos.le ω y).le _)
  have hmem_nn (ω : Sphere d) (hω : ω ∈ Γ₀ ∪ (Finset.range J).biUnion A) : 0 ≤ term ω := by
    rcases Finset.mem_union.mp hω with h0 | hU
    · exact hterm_nn ω (Finset.mem_filter.mp h0).1
    · rcases Finset.mem_biUnion.mp hU with ⟨_, _, hk⟩; exact hterm_nn ω (Finset.mem_filter.mp hk).1
  have hsplit : ∑ ω ∈ Γ, term ω ≤
      (∑ ω ∈ Γ₀, term ω) + ∑ k ∈ Finset.range J, ∑ ω ∈ A k, term ω := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_Γ fun ω hω _ ↦ hmem_nn ω hω).trans ?_
    have huni := Finset.sum_union_inter (s₁ := Γ₀) (s₂ := (Finset.range J).biUnion A) (f := term)
    have hinter : 0 ≤ ∑ ω ∈ Γ₀ ∩ (Finset.range J).biUnion A, term ω :=
      Finset.sum_nonneg fun ω hω ↦ hmem_nn ω (Finset.mem_union_left _ (Finset.mem_inter.mp hω).1)
    have hbi := sum_biUnion_le_nonneg (Finset.range J) A term fun _ _ ω hω ↦
      hterm_nn ω (Finset.mem_filter.mp hω).1
    linarith
  have hcore : ∑ ω ∈ Γ₀, term ω ≤ C_loc * C₁ * ((M : ℝ) / (N : ℝ)) ^ d := by
    have hpt : ∀ ω ∈ Γ₀, term ω ≤ μ ω * (M : ℝ) ^ d := fun ω hω ↦ by
      dsimp only [term]; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg hMpos.le d) (one_le_pow₀ (by
        linarith [mul_nonneg hMpos.le (Metric.sphericalDist_nonneg ω y)])))
        (hμ ω (Finset.mem_filter.mp hω).1).le
    have hloc_0 := hloc Γ μ hμ N hN C₁ hsamp y Γ₀ (Finset.filter_subset _ _)
      (fun ω hω ↦ (Finset.mem_filter.mp hω).2)
    calc ∑ ω ∈ Γ₀, term ω ≤ ∑ ω ∈ Γ₀, μ ω * (M : ℝ) ^ d := Finset.sum_le_sum hpt
      _ = (∑ ω ∈ Γ₀, μ ω) * (M : ℝ) ^ d := (Finset.sum_mul _ _ _).symm
      _ ≤ (C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ))) * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hloc_0 (pow_nonneg hMpos.le d)
      _ = C_loc * C₁ * ((M : ℝ) / (N : ℝ)) ^ d := by
          rw [Real.rpow_neg hNpos.le, Real.rpow_natCast, div_pow, div_eq_mul_inv]; ring
  have hshell (k : ℕ) : ∑ ω ∈ A k, term ω ≤
      (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1)) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d * (1 / 2 : ℝ) ^ k := by
    obtain ⟨Z, hZ_cov, hZ_card⟩ := hcov hr₀_pos hr₀_le y (k + 1)
    have hA_sub : A k ⊆ Z.biUnion fun z ↦ (A k).filter fun ω ↦ Metric.sphericalDist ω z ≤ r₀ :=
      fun ω hω ↦ Finset.mem_biUnion.mpr <| by
        obtain ⟨z, hzZ, hωz⟩ := hZ_cov ω (Finset.mem_filter.mp hω).2.2
        exact ⟨z, hzZ, Finset.mem_filter.mpr ⟨hω, hωz⟩⟩
    have hA_sum : ∑ ω ∈ A k, μ ω ≤ (Z.card : ℝ) * (C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ))) := by
      calc ∑ ω ∈ A k, μ ω
          ≤ ∑ ω ∈ Z.biUnion (fun z ↦ (A k).filter fun ω ↦ Metric.sphericalDist ω z ≤ r₀),
              μ ω := Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun ω hω _ ↦ by
            rcases Finset.mem_biUnion.mp hω with ⟨_, _, hω'⟩
            exact (hμ ω (Finset.mem_filter.mp (Finset.mem_filter.mp hω').1).1).le
        _ ≤ ∑ z ∈ Z, ∑ ω ∈ (A k).filter (fun ω ↦ Metric.sphericalDist ω z ≤ r₀), μ ω :=
            sum_biUnion_le_nonneg Z _ μ fun _ _ ω hω ↦
              (hμ ω (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).1).le
        _ ≤ ∑ _z ∈ Z, C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)) := Finset.sum_le_sum fun z _ ↦
            hloc Γ μ hμ N hN C₁ hsamp z _
              ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
              (fun ω hω ↦ (Finset.mem_filter.mp hω).2)
        _ = (Z.card : ℝ) * (C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hterm_le : ∀ ω ∈ A k, term ω ≤
        μ ω * ((N : ℝ) ^ (d + 1) / (M : ℝ)) *
          (((2 : ℝ) ^ k) ^ (d + 1))⁻¹ * (δ₀ ^ (d + 1))⁻¹ := fun ω hω ↦ by
      have hω_mem := Finset.mem_filter.mp hω
      have hden_lo : ((M : ℝ) / (N : ℝ)) * (2 : ℝ) ^ k * δ₀ ≤
          1 + (M : ℝ) * Metric.sphericalDist ω y := by
        have h1 := mul_lt_mul_of_pos_left hω_mem.2.1 hMpos
        have h2 : (M : ℝ) * ((2 : ℝ) ^ k * r₀) = ((M : ℝ) / (N : ℝ)) * (2 : ℝ) ^ k * δ₀ := by
          dsimp only [r₀]; ring
        linarith
      dsimp only [term]
      refine (div_le_div_of_nonneg_left (mul_nonneg (hμ ω hω_mem.1).le (pow_nonneg hMpos.le d))
        (by positivity) (pow_le_pow_left₀ (by positivity) hden_lo (d + 1))).trans_eq ?_
      rw [mul_pow, mul_pow, div_pow]
      have h2k_ne : ((2 : ℝ) ^ k) ^ (d + 1) ≠ 0 := by positivity
      have hδ_ne : δ₀ ^ (d + 1) ≠ 0 := (pow_pos hδ₀_pos (d + 1)).ne'
      field_simp [hNpos.ne', hMpos.ne', h2k_ne, hδ_ne]; ring
    have hNM_le : (N : ℝ) / (M : ℝ) ≤ ((M : ℝ) / (N : ℝ)) ^ d :=
      ((div_le_one hMpos).mpr (by exact_mod_cast hNM)).trans (one_le_pow₀ hMN_ge)
    calc ∑ ω ∈ A k, term ω
        ≤ (∑ ω ∈ A k, μ ω) * (((N : ℝ) ^ (d + 1) / (M : ℝ)) *
            (((2 : ℝ) ^ k) ^ (d + 1))⁻¹ * (δ₀ ^ (d + 1))⁻¹) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ω hω ↦ (hterm_le ω hω).trans_eq (by ring)
      _ ≤ ((Z.card : ℝ) * (C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)))) * (((N : ℝ) ^ (d + 1) / (M : ℝ)) *
            (((2 : ℝ) ^ k) ^ (d + 1))⁻¹ * (δ₀ ^ (d + 1))⁻¹) := by gcongr
      _ ≤ (C_cov * ((2 : ℝ) ^ (k + 1)) ^ d * (C_loc * C₁ * (N : ℝ) ^ (-(d : ℝ)))) *
            (((N : ℝ) ^ (d + 1) / (M : ℝ)) *
              (((2 : ℝ) ^ k) ^ (d + 1))⁻¹ * (δ₀ ^ (d + 1))⁻¹) := by gcongr
      _ = (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1)) * C₁ * ((N : ℝ) / (M : ℝ)) *
            (1 / 2 : ℝ) ^ k := by
          rw [pow_succ (2 : ℝ) k, mul_pow, Real.rpow_neg hNpos.le, Real.rpow_natCast,
            pow_succ ((2 : ℝ) ^ k) d, ← pow_mul (2 : ℝ) k d,
            show ((1 / 2 : ℝ) ^ k) = ((2 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          have h2kd_ne : (2 : ℝ) ^ (k * d) ≠ 0 := by positivity
          have hδ_ne : δ₀ ^ (d + 1) ≠ 0 := (pow_pos hδ₀_pos (d + 1)).ne'
          field_simp [hNpos.ne', hMpos.ne', h2k_ne, h2kd_ne, hδ_ne]; ring
      _ ≤ (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1)) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d *
            (1 / 2 : ℝ) ^ k := by gcongr
  have hsum_shells : ∑ k ∈ Finset.range J, ∑ ω ∈ A k, term ω ≤
      (2 * (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1))) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d := by
    calc ∑ k ∈ Finset.range J, ∑ ω ∈ A k, term ω
        ≤ ∑ k ∈ Finset.range J, ((C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1)) * C₁ *
            ((M : ℝ) / (N : ℝ)) ^ d) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum fun k _ ↦ hshell k
      _ = ((C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1)) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d) *
            ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1)) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d) * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_half_pow_le J) (by positivity)
      _ = (2 * (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1))) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d := by ring
  calc ∑ ω ∈ Γ, term ω ≤ (∑ ω ∈ Γ₀, term ω) + ∑ k ∈ Finset.range J, ∑ ω ∈ A k, term ω := hsplit
    _ ≤ C_loc * C₁ * ((M : ℝ) / (N : ℝ)) ^ d +
          (2 * (C_cov * C_loc * 2 ^ d / δ₀ ^ (d + 1))) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d :=
        add_le_add hcore hsum_shells
    _ = C_shell * C₁ * ((M : ℝ) / (N : ℝ)) ^ d := by dsimp only [C_shell]; ring

/-! ### 5. Hölder / Cauchy–Schwarz inequalities and repaired sampling theorem -/

private lemma rpow_integral_mul_le_holder {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {f w : Sphere d → ℝ} (hf : Continuous f) (hw : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) :
    (∫ y : Sphere d, |f y| * w y ∂sphereMeasure d) ^ q ≤
      (∫ y : Sphere d, w y ∂sphereMeasure d) ^ (q - 1) *
        ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · have hint_w := integrable_sphere hw; have hint_fw := integrable_sphere_mul hf.abs hw
    have hint_fqw := integrable_sphere_mul (hf.abs.rpow_const fun _ ↦ Or.inr hq_pos.le) hw
    set I₁ : ℝ := ∫ y : Sphere d, w y ∂sphereMeasure d
    set Iq : ℝ := ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d
    have hI₁_nn : 0 ≤ I₁ := integral_nonneg hw_nn
    have hIq_nn : 0 ≤ Iq := integral_nonneg fun y ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn y)
    have hlhs_nn : 0 ≤ ∫ y : Sphere d, |f y| * w y ∂sphereMeasure d :=
      integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw_nn y)
    by_cases hI₁0 : I₁ = 0
    · have hae_w := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hw_nn) hint_w).mp hI₁0
      have h0 : ∫ y : Sphere d, |f y| * w y ∂sphereMeasure d = 0 :=
        integral_eq_zero_of_ae (by filter_upwards [hae_w] with y hy; simp [hy])
      rw [h0, hI₁0, Real.zero_rpow hq_pos.ne', Real.zero_rpow (sub_pos.mpr hq1).ne', zero_mul]
    · by_cases hIq0 : Iq = 0
      · have hae_fqw := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn y)) hint_fqw).mp hIq0
        have h0 : ∫ y : Sphere d, |f y| * w y ∂sphereMeasure d = 0 := by
          refine integral_eq_zero_of_ae ?_; filter_upwards [hae_fqw] with y hy
          rcases mul_eq_zero.mp hy with hf0 | hw0
          · have hfy : |f y| = 0 := by
              by_contra hne
              exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) q).ne' hf0
            simp [hfy]
          · simp [hw0]
        rw [h0, hIq0, Real.zero_rpow hq_pos.ne', mul_zero]
      · have hI₁_pos : 0 < I₁ := lt_of_le_of_ne hI₁_nn (Ne.symm hI₁0)
        have hIq_pos : 0 < Iq := lt_of_le_of_ne hIq_nn (Ne.symm hIq0)
        let A : ℝ := (Iq / I₁) ^ (1 / q)
        have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos hIq_pos hI₁_pos) _
        have hAq : A ^ q = Iq / I₁ := by
          dsimp only [A]; rw [← Real.rpow_mul (div_pos hIq_pos hI₁_pos).le,
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        have hyoung (y : Sphere d) :
            (|f y| / A) * w y ≤ ((1 / q) * (|f y| ^ q / A ^ q) + (1 - 1 / q)) * w y := by
          have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / q) (w₂ := 1 - 1 / q)
            (p₁ := (|f y| / A) ^ q) (p₂ := 1) (by positivity)
            (sub_nonneg.mpr ((div_le_one hq_pos).mpr hq)) (Real.rpow_nonneg (by positivity) _)
            zero_le_one (by ring)
          simp only [Real.one_rpow, mul_one] at hgm
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
            Real.div_rpow (abs_nonneg _) hA_pos.le] at hgm
          exact mul_le_mul_of_nonneg_right hgm (hw_nn y)
        have hrew : (fun y : Sphere d ↦ ((1 / q) * (|f y| ^ q / A ^ q) + (1 - 1 / q)) * w y) =
            fun y ↦ ((1 / q) / A ^ q) * (|f y| ^ q * w y) + (1 - 1 / q) * w y :=
          funext fun _ ↦ by ring
        have hdiv_int : (∫ y : Sphere d, |f y| * w y ∂sphereMeasure d) / A ≤ I₁ := by
          have hrew1 : (fun y : Sphere d ↦ |f y| * w y / A) = fun y ↦ (|f y| / A) * w y :=
            funext fun _ ↦ by ring
          have hint_rhs : Integrable (fun y : Sphere d ↦
              ((1 / q) / A ^ q) * (|f y| ^ q * w y) + (1 - 1 / q) * w y) (sphereMeasure d) :=
            (hint_fqw.const_mul _).add (hint_w.const_mul _)
          rw [← integral_div, hrew1]
          refine (integral_mono ((hint_fw.div_const A).congr
            (Filter.Eventually.of_forall fun _ ↦ by ring)) (hrew ▸ hint_rhs) hyoung).trans_eq ?_
          rw [hrew, integral_add (hint_fqw.const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul]
          change ((1 / q) / A ^ q) * Iq + (1 - 1 / q) * I₁ = I₁
          rw [hAq]; field_simp [hI₁_pos.ne', hIq_pos.ne', hq_pos.ne']; ring
        refine (Real.rpow_le_rpow hlhs_nn ((div_le_iff₀ hA_pos).mp hdiv_int) hq_pos.le).trans_eq ?_
        rw [mul_comm I₁ A, Real.mul_rpow hA_pos.le hI₁_nn, hAq, div_mul_eq_mul_div, mul_div_assoc,
          show I₁ ^ q / I₁ = I₁ ^ (q - 1) by
            have h1 : I₁ ^ q / I₁ = I₁ ^ q / I₁ ^ (1 : ℝ) := by rw [Real.rpow_one]
            rw [h1, ← Real.rpow_sub hI₁_pos]]
        ring

private lemma sq_integral_mul_le_cauchy_schwarz {d : ℕ} {g w : Sphere d → ℝ}
    (hg : Continuous g) (hw : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) :
    (∫ y : Sphere d, |g y| * w y ∂sphereMeasure d) ^ 2 ≤ (∫ y : Sphere d, w y ∂sphereMeasure d) *
      ∫ y : Sphere d, (g y) ^ 2 * w y ∂sphereMeasure d := by
  have hint_w := integrable_sphere hw; have hint_gw := integrable_sphere_mul hg.abs hw
  have hint_g2w : Integrable (fun y : Sphere d ↦ (g y) ^ 2 * w y) (sphereMeasure d) :=
    integrable_sphere ((hg.pow 2).mul hw)
  set a : ℝ := ∫ y : Sphere d, w y ∂sphereMeasure d
  set b : ℝ := ∫ y : Sphere d, |g y| * w y ∂sphereMeasure d
  set c : ℝ := ∫ y : Sphere d, (g y) ^ 2 * w y ∂sphereMeasure d
  by_cases ha0 : a = 0
  · have hae :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hw_nn) hint_w).mp ha0
    have hb0 : b = 0 := integral_eq_zero_of_ae (by filter_upwards [hae] with y hy; simp [hy])
    rw [ha0, hb0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne (integral_nonneg hw_nn) (Ne.symm ha0)
    let t : ℝ := b / a
    have hrew : (fun y : Sphere d ↦ (t - |g y|) ^ 2 * w y) =
        fun y ↦ t ^ 2 * w y - 2 * t * (|g y| * w y) + (g y) ^ 2 * w y :=
      funext fun _ ↦ by rw [sub_sq, sq_abs]; ring
    have hint1 : Integrable (fun y : Sphere d ↦ t ^ 2 * w y - 2 * t * (|g y| * w y))
        (sphereMeasure d) := (hint_w.const_mul _).sub (hint_gw.const_mul _)
    have hint_poly : 0 ≤ t ^ 2 * a - 2 * t * b + c := by
      have h0 : 0 ≤ ∫ y : Sphere d, (t - |g y|) ^ 2 * w y ∂sphereMeasure d :=
        integral_nonneg fun y ↦ mul_nonneg (sq_nonneg (t - |g y|)) (hw_nn y)
      rwa [hrew, integral_add hint1 hint_g2w,
        integral_sub (hint_w.const_mul _) (hint_gw.const_mul _),
        integral_const_mul, integral_const_mul] at h0
    dsimp only [t] at hint_poly
    have hmul := mul_le_mul_of_nonneg_left hint_poly ha_pos.le
    have hsimp : a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith

private lemma sampling_from_pointwise_shell_bound {d : ℕ} (hd : 2 ≤ d)
    {p₀ q : ℝ} (hp₀ : 0 < p₀) (hq : 0 < q) (K : ℝ) (hK : 0 ≤ K)
    (hpt : ∀ {M : ℕ}, 1 ≤ M → ∀ f ∈ spherePolySubmodule d M, ∀ ω : Sphere d,
      |f ω| ^ q ≤ K * ∫ y : Sphere d, |f y| ^ q *
        ((M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d) :
    ∃ C > 0, ∀ (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ), (∀ ω ∈ Γ, 0 < μ ω) →
      ∀ (N M : ℕ), 1 ≤ N → N ≤ M → ∀ (C₁ : ℝ),
        (∀ p ∈ spherePolySubmodule d N,
          ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ x : Sphere d, |p x| ^ p₀ ∂sphereMeasure d) →
        ∀ f ∈ spherePolySubmodule d M,
          ∑ ω ∈ Γ, μ ω * |f ω| ^ q ≤
            C * C₁ * ((M : ℝ) / (N : ℝ)) ^ d * ∫ y : Sphere d, |f y| ^ q ∂sphereMeasure d := by
  obtain ⟨C_shell, hCshell_pos, hshell⟩ := dyadic_shell_kernel_bound hd hp₀
  refine ⟨(K + 1) * C_shell, mul_pos (by positivity) hCshell_pos, ?_⟩
  intro Γ μ hμ N M hN hNM C₁ hsamp f hf
  have hM : 1 ≤ M := hN.trans hNM; have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hC₁ : 0 ≤ C₁ := nonneg_of_sampling_hyp hμ hsamp
  let ker : Sphere d → Sphere d → ℝ := fun ω y ↦
    (M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)
  have hker_cont (ω : Sphere d) : Continuous (ker ω) := continuous_const.div
    ((continuous_one_add_mul_dist M ω).pow _)
    fun y ↦ (pow_pos (one_add_mul_dist_pos hMpos.le ω y) _).ne'
  have hfq_cont : Continuous (fun y : Sphere d ↦ |f y| ^ q) :=
    f.continuous.abs.rpow_const fun _ ↦ Or.inr hq.le
  have hint_term (ω : Sphere d) : Integrable (fun y : Sphere d ↦
      μ ω * (K * (|f y| ^ q * ker ω y))) (sphereMeasure d) :=
    integrable_sphere ((hfq_cont.mul (hker_cont ω)).const_mul _ |>.const_mul _)
  calc ∑ ω ∈ Γ, μ ω * |f ω| ^ q
      ≤ ∑ ω ∈ Γ, μ ω * (K * ∫ y : Sphere d, |f y| ^ q * ker ω y ∂sphereMeasure d) :=
        Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left (hpt hM f hf ω) (hμ ω hω).le
    _ = ∑ ω ∈ Γ, ∫ y : Sphere d, μ ω * (K * (|f y| ^ q * ker ω y)) ∂sphereMeasure d :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [integral_const_mul, integral_const_mul]
    _ = ∫ y : Sphere d, ∑ ω ∈ Γ, μ ω * (K * (|f y| ^ q * ker ω y)) ∂sphereMeasure d :=
        (integral_finsetSum Γ fun ω _ ↦ hint_term ω).symm
    _ = ∫ y : Sphere d, K * (|f y| ^ q * ∑ ω ∈ Γ, μ ω * ker ω y) ∂sphereMeasure d := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
    _ ≤ ∫ y : Sphere d,
          (K + 1) * (|f y| ^ q * (C_shell * C₁ * ((M : ℝ) / (N : ℝ)) ^ d)) ∂sphereMeasure d := by
        refine integral_mono ?_ (((integrable_sphere hfq_cont).mul_const _).const_mul _) fun y ↦ ?_
        · refine (integrable_finsetSum Γ fun ω _ ↦ hint_term ω).congr
            (Filter.Eventually.of_forall fun y ↦ ?_)
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
        · have hsh : ∑ ω ∈ Γ, μ ω * ker ω y ≤ C_shell * C₁ * ((M : ℝ) / (N : ℝ)) ^ d :=
            (Finset.sum_congr rfl fun ω _ ↦ (mul_div_assoc _ _ _).symm).trans_le
              (hshell Γ μ hμ N M hN hNM C₁ hsamp y)
          have hfq_nn : 0 ≤ |f y| ^ q := Real.rpow_nonneg (abs_nonneg _) _
          have hsum_nn : 0 ≤ ∑ ω ∈ Γ, μ ω * ker ω y := Finset.sum_nonneg fun ω hω ↦
            mul_nonneg (hμ ω hω).le (div_nonneg (pow_nonneg hMpos.le d)
              (pow_nonneg (one_add_mul_dist_pos hMpos.le ω y).le _))
          calc K * (|f y| ^ q * ∑ ω ∈ Γ, μ ω * ker ω y)
              ≤ (K + 1) * (|f y| ^ q * ∑ ω ∈ Γ, μ ω * ker ω y) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hfq_nn hsum_nn)
            _ ≤ (K + 1) * (|f y| ^ q * (C_shell * C₁ * ((M : ℝ) / (N : ℝ)) ^ d)) := by gcongr
    _ = ((K + 1) * C_shell) * C₁ * ((M : ℝ) / (N : ℝ)) ^ d *
          ∫ y : Sphere d, |f y| ^ q ∂sphereMeasure d := by
        rw [integral_const_mul, integral_mul_const]; ring

private lemma dai_sampling_ineq_ge_one {d : ℕ} (hd : 2 ≤ d) {p₀ q : ℝ} (hp₀ : 0 < p₀)
    (hq : 1 ≤ q) :
    ∃ C > 0, ∀ (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ), (∀ ω ∈ Γ, 0 < μ ω) →
      ∀ (N M : ℕ), 1 ≤ N → N ≤ M → ∀ (C₁ : ℝ),
        (∀ p ∈ spherePolySubmodule d N,
          ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ x : Sphere d, |p x| ^ p₀ ∂sphereMeasure d) →
        ∀ f ∈ spherePolySubmodule d M,
          ∑ ω ∈ Γ, μ ω * |f ω| ^ q ≤
            C * C₁ * ((M : ℝ) / (N : ℝ)) ^ d * ∫ y : Sphere d, |f y| ^ q ∂sphereMeasure d := by
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := integral_abs_localKernel_le hd
  obtain ⟨C_dec, hCdec_pos, hdec⟩ := abs_localKernel_le hd (d + 1)
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  refine sampling_from_pointwise_shell_bound hd hp₀ hq_pos
    (C_L1 ^ (q - 1) * C_dec) (by positivity) fun {M} hM f hf ω ↦ ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hk_cont : Continuous (localKernel d M ω) := continuous_localKernel d M ω
  have hrep : |f ω| ≤ ∫ y : Sphere d, |f y| * |localKernel d M ω y| ∂sphereMeasure d := by
    rw [← localKernel_reproducing hM hf ω, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards with y; rw [Real.norm_eq_abs, abs_mul]
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hrep hq_pos.le
  have hholder := rpow_integral_mul_le_holder hq f.continuous hk_cont.abs fun _ ↦ abs_nonneg _
  have hI1_pow : (∫ y : Sphere d, |localKernel d M ω y| ∂sphereMeasure d) ^ (q - 1) ≤
      C_L1 ^ (q - 1) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) (hL1 M hM ω) (sub_nonneg.mpr hq)
  have hint_fqk : ∫ y : Sphere d, |f y| ^ q * |localKernel d M ω y| ∂sphereMeasure d ≤
      C_dec * ∫ y : Sphere d, |f y| ^ q *
        ((M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d := by
    rw [← integral_const_mul]
    have hfq_cont : Continuous (fun y : Sphere d ↦ |f y| ^ q) :=
      f.continuous.abs.rpow_const fun _ ↦ Or.inr hq_pos.le
    have hker_cont : Continuous (fun y : Sphere d ↦
        (M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) :=
      continuous_const.div ((continuous_one_add_mul_dist M ω).pow _)
        fun y ↦ (pow_pos (one_add_mul_dist_pos hMpos.le ω y) _).ne'
    refine integral_mono (integrable_sphere_mul hfq_cont hk_cont.abs)
      ((integrable_sphere_mul hfq_cont hker_cont).const_mul _) fun y ↦ ?_
    rw [← mul_assoc, mul_comm C_dec, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hdec M hM ω y).trans_eq (mul_div_assoc _ _ _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  calc |f ω| ^ q ≤ (∫ y : Sphere d, |f y| * |localKernel d M ω y| ∂sphereMeasure d) ^ q := hpow
    _ ≤ (∫ y : Sphere d, |localKernel d M ω y| ∂sphereMeasure d) ^ (q - 1) *
          ∫ y : Sphere d, |f y| ^ q * |localKernel d M ω y| ∂sphereMeasure d := hholder
    _ ≤ C_L1 ^ (q - 1) * (C_dec * ∫ y : Sphere d, |f y| ^ q *
          ((M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d) :=
        mul_le_mul hI1_pow hint_fqk
          (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
          (Real.rpow_nonneg hCL1_pos.le _)
    _ = C_L1 ^ (q - 1) * C_dec * ∫ y : Sphere d, |f y| ^ q *
          ((M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d :=
        by ring

private lemma peetre_pointwise_bound {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ K ≥ 0, ∀ {M : ℕ}, 1 ≤ M → ∀ f ∈ spherePolySubmodule d M, ∀ ω : Sphere d,
      |f ω| ^ q ≤ K * ∫ y : Sphere d, |f y| ^ q *
        ((M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d := by
  let α : ℕ := Nat.ceil (2 * ((d : ℝ) + 1) / q) + 1; let r : ℝ := q / 2
  have hr_pos : 0 < r := half_pos hq0
  have h1r_pos : 0 < 1 - r := by dsimp [r]; linarith
  have hαr_gt : (d : ℝ) + 1 < (α : ℝ) * r := by
    have hlt : 2 * ((d : ℝ) + 1) / q < (α : ℝ) := by
      dsimp [α]; push_cast; linarith [Nat.le_ceil (2 * ((d : ℝ) + 1) / q)]
    have hmul := (div_lt_iff₀ hq0).mp hlt; dsimp [r]; linarith
  obtain ⟨C_dec, hCdec_pos, hdec⟩ := abs_localKernel_le hd α
  obtain ⟨C_rad, hCrad_pos, hrad⟩ := integral_div_one_add_mul_sphericalDist_le hd
    (by linarith : (d : ℝ) < (α : ℝ) * r)
  refine ⟨C_dec ^ 2 * C_rad, by positivity, fun {M} hM f hf ω ↦ ?_⟩
  have : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let peetre : Sphere d → ℝ := fun x ↦
    ⨆ z : Sphere d, |f z| / (1 + (M : ℝ) * Metric.sphericalDist x z) ^ α
  have hpeetre_bdd (x : Sphere d) :
      BddAbove (Set.range fun z : Sphere d ↦
        |f z| / (1 + (M : ℝ) * Metric.sphericalDist x z) ^ α) := ⟨‖f‖, by
      rintro _ ⟨z, rfl⟩
      have h1 : 1 ≤ (1 + (M : ℝ) * Metric.sphericalDist x z) ^ α :=
        one_le_pow₀ (by linarith [mul_nonneg hMpos.le (Metric.sphericalDist_nonneg x z)])
      exact (div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z)
        (zero_le_one.trans h1)).trans (div_le_self (norm_nonneg _) h1)⟩
  have hpeetre_self (x : Sphere d) : |f x| ≤ peetre x := by simpa using le_ciSup (hpeetre_bdd x) x
  have htri_mul (x z y : Sphere d) :
      1 + (M : ℝ) * Metric.sphericalDist x y ≤
        (1 + (M : ℝ) * Metric.sphericalDist x z) * (1 + (M : ℝ) * Metric.sphericalDist z y) := by
    have htri := Metric.sphericalDist_triangle x z y
    have hprod_nn : 0 ≤ (M : ℝ) * Metric.sphericalDist x z * ((M : ℝ) * Metric.sphericalDist z y) :=
      mul_nonneg (mul_nonneg hMpos.le (Metric.sphericalDist_nonneg x z))
        (mul_nonneg hMpos.le (Metric.sphericalDist_nonneg z y))
    nlinarith [mul_le_mul_of_nonneg_left htri hMpos.le]
  let P : ℝ := peetre ω; have hP_self : |f ω| ≤ P := hpeetre_self ω
  have hP_nn : 0 ≤ P := (abs_nonneg _).trans hP_self
  let w : Sphere d → ℝ := fun y ↦ (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (-((α : ℝ) * r))
  have hw_cont : Continuous w := Continuous.rpow_const (continuous_one_add_mul_dist M ω)
    fun y ↦ Or.inl (one_add_mul_dist_pos hMpos.le ω y).ne'
  have hw_nn (y : Sphere d) : 0 ≤ w y := Real.rpow_nonneg (one_add_mul_dist_pos hMpos.le ω y).le _
  have hP_ineq : P ≤ C_dec * P ^ (1 - r) * (M : ℝ) ^ d *
      ∫ y : Sphere d, |f y| ^ r * w y ∂sphereMeasure d := by
    refine ciSup_le fun z ↦ ?_
    have hz_den_pos : 0 < (1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α :=
      pow_pos (one_add_mul_dist_pos hMpos.le ω z) α
    have hfz_rep : |f z| ≤ ∫ y : Sphere d, |f y| * (C_dec * (M : ℝ) ^ d /
        (1 + (M : ℝ) * Metric.sphericalDist z y) ^ α) ∂sphereMeasure d := by
      rw [← localKernel_reproducing hM hf z, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (integrable_sphere (f.continuous.mul (continuous_localKernel d M z)).norm)
        (integrable_sphere_mul f.continuous.abs (continuous_const.div
          ((continuous_one_add_mul_dist M z).pow _) fun y ↦
            (pow_pos (one_add_mul_dist_pos hMpos.le z y) _).ne')) fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hdec M hM z y) (abs_nonneg _)
    have hpt_z (y : Sphere d) :
        |f y| * (C_dec * (M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist z y) ^ α) ≤
          (1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α *
            (C_dec * P ^ (1 - r) * (M : ℝ) ^ d * (|f y| ^ r * w y)) := by
      have hωy_pos := one_add_mul_dist_pos hMpos.le ω y
      have hinv : (1 : ℝ) / (1 + (M : ℝ) * Metric.sphericalDist z y) ^ α ≤
          (1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α /
            (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ α := by
        rw [div_le_div_iff₀ (pow_pos (one_add_mul_dist_pos hMpos.le z y) α)
          (pow_pos hωy_pos α), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hωy_pos.le (htri_mul ω z y) α
      let u : ℝ := |f y| / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ α
      have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg _) (pow_pos hωy_pos α).le
      have hu_bd : u ≤ P ^ (1 - r) * (|f y| ^ r * w y) := by
        have hu_split : u = u ^ (1 - r) * u ^ r := by
          rw [← Real.rpow_add' hu_nn (by linarith : (1 - r) + r ≠ 0), sub_add_cancel, Real.rpow_one]
        rw [hu_split]
        refine mul_le_mul (Real.rpow_le_rpow hu_nn (le_ciSup (hpeetre_bdd ω) y) h1r_pos.le) ?_
          (Real.rpow_nonneg hu_nn _) (Real.rpow_nonneg hP_nn _)
        dsimp only [u, w]; rw [Real.div_rpow (abs_nonneg _) (pow_pos hωy_pos α).le,
          ← Real.rpow_natCast (1 + (M : ℝ) * Metric.sphericalDist ω y) α,
          ← Real.rpow_mul hωy_pos.le, div_eq_mul_inv, ← Real.rpow_neg hωy_pos.le]
      calc |f y| * (C_dec * (M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist z y) ^ α)
          = C_dec * (M : ℝ) ^ d * (|f y| * (1 / (1 + (M : ℝ) * Metric.sphericalDist z y) ^ α)) :=
            by ring
        _ ≤ C_dec * (M : ℝ) ^ d * (|f y| * ((1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α /
              (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ α)) := by gcongr
        _ = (1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α * (C_dec * (M : ℝ) ^ d * u) := by
            dsimp only [u]; ring
        _ ≤ (1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α *
              (C_dec * (M : ℝ) ^ d * (P ^ (1 - r) * (|f y| ^ r * w y))) := by gcongr
        _ = (1 + (M : ℝ) * Metric.sphericalDist ω z) ^ α *
              (C_dec * P ^ (1 - r) * (M : ℝ) ^ d * (|f y| ^ r * w y)) := by ring
    have hint_right := integrable_sphere_mul
      (f.continuous.abs.rpow_const fun _ ↦ Or.inr hr_pos.le) hw_cont
    refine (div_le_iff₀' hz_den_pos).mpr (hfz_rep.trans ?_)
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono (integrable_sphere_mul f.continuous.abs (continuous_const.div
      ((continuous_one_add_mul_dist M z).pow _) fun y ↦
        (pow_pos (one_add_mul_dist_pos hMpos.le z y) _).ne'))
      ((hint_right.const_mul _).const_mul _) hpt_z
  by_cases hP0 : P = 0
  · rw [le_antisymm (hP_self.trans hP0.le) (abs_nonneg _), Real.zero_rpow hq0.ne']
    exact mul_nonneg (by positivity) (integral_nonneg fun y ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (pow_nonneg hMpos.le d) (pow_nonneg (one_add_mul_dist_pos hMpos.le ω y).le _)))
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
    have hPr_le : P ^ r ≤ C_dec * (M : ℝ) ^ d *
        ∫ y : Sphere d, |f y| ^ r * w y ∂sphereMeasure d := by
      have hdiv : P / P ^ (1 - r) ≤ C_dec * (M : ℝ) ^ d *
          ∫ y : Sphere d, |f y| ^ r * w y ∂sphereMeasure d :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hP_pos (1 - r))).mpr (hP_ineq.trans_eq (by ring))
      conv_lhs at hdiv => lhs; rw [← Real.rpow_one P]
      rwa [← Real.rpow_sub hP_pos, show 1 - (1 - r) = r by ring] at hdiv
    have hPr_sq : P ^ q ≤ C_dec ^ 2 * ((M : ℝ) ^ d) ^ 2 *
        (∫ y : Sphere d, |f y| ^ r * w y ∂sphereMeasure d) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hP_nn r) hPr_le 2
      rw [← Real.rpow_natCast (P ^ r) 2, ← Real.rpow_mul hP_nn,
        show r * (2 : ℕ) = q by dsimp [r]; ring] at hsq
      exact hsq.trans_eq (by ring)
    have hcs : (∫ y : Sphere d, |f y| ^ r * w y ∂sphereMeasure d) ^ 2 ≤
        (∫ y : Sphere d, w y ∂sphereMeasure d) *
          ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d := by
      have hcs0 := sq_integral_mul_le_cauchy_schwarz
        (f.continuous.abs.rpow_const fun _ ↦ Or.inr hr_pos.le) hw_cont hw_nn
      have hl : (∫ y : Sphere d, |(|f y| ^ r)| * w y ∂sphereMeasure d) =
          ∫ y : Sphere d, |f y| ^ r * w y ∂sphereMeasure d := by
        simp_rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hr : (∫ y : Sphere d, (|f y| ^ r) ^ 2 * w y ∂sphereMeasure d) =
          ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
        rw [← Real.rpow_natCast (|f y| ^ r) 2, ← Real.rpow_mul (abs_nonneg _),
          show r * (2 : ℕ) = q by dsimp [r]; ring]
      rwa [hl, hr] at hcs0
    have hw_int : (M : ℝ) ^ d * ∫ y : Sphere d, w y ∂sphereMeasure d ≤ C_rad := by
      refine (mul_le_mul_of_nonneg_left (hrad M hM ω) (pow_nonneg hMpos.le d)).trans_eq ?_
      rw [← Real.rpow_natCast (M : ℝ) d, mul_left_comm, ← Real.rpow_add hMpos, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have hker_le : ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d ≤
        ∫ y : Sphere d, |f y| ^ q *
          ((1 : ℝ) / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d := by
      refine integral_mono (integrable_sphere_mul (f.continuous.abs.rpow_const fun _ ↦
        Or.inr hq0.le) hw_cont) (integrable_sphere_mul (f.continuous.abs.rpow_const fun _ ↦
        Or.inr hq0.le) (continuous_const.div ((continuous_one_add_mul_dist M ω).pow _)
          fun y ↦ (pow_pos (one_add_mul_dist_pos hMpos.le ω y) _).ne')) fun y ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      have hbase : 1 ≤ 1 + (M : ℝ) * Metric.sphericalDist ω y :=
        by linarith [mul_nonneg hMpos.le (Metric.sphericalDist_nonneg ω y)]
      dsimp only [w]; rw [Real.rpow_neg (by positivity), inv_eq_one_div]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      rw [← Real.rpow_natCast (1 + (M : ℝ) * Metric.sphericalDist ω y) (d + 1)]
      exact Real.rpow_le_rpow_of_exponent_le hbase (by push_cast; linarith)
    calc |f ω| ^ q ≤ P ^ q := Real.rpow_le_rpow (abs_nonneg _) hP_self hq0.le
      _ ≤ C_dec ^ 2 * ((M : ℝ) ^ d) ^ 2 * ((∫ y : Sphere d, w y ∂sphereMeasure d) *
            ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d) :=
          hPr_sq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = C_dec ^ 2 * ((M : ℝ) ^ d * ∫ y : Sphere d, w y ∂sphereMeasure d) *
            ((M : ℝ) ^ d * ∫ y : Sphere d, |f y| ^ q * w y ∂sphereMeasure d) := by ring
      _ ≤ C_dec ^ 2 * C_rad * ((M : ℝ) ^ d * ∫ y : Sphere d, |f y| ^ q *
            ((1 : ℝ) / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1)) ∂sphereMeasure d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_int (by positivity))
            (mul_le_mul_of_nonneg_left hker_le (pow_nonneg hMpos.le d))
            (mul_nonneg (pow_nonneg hMpos.le d) (integral_nonneg fun y ↦
              mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn y))) (by positivity)
      _ = C_dec ^ 2 * C_rad * ∫ y : Sphere d, |f y| ^ q *
            ((M : ℝ) ^ d / (1 + (M : ℝ) * Metric.sphericalDist ω y) ^ (d + 1))
            ∂sphereMeasure d := by
          rw [← integral_const_mul]
          exact congrArg (C_dec ^ 2 * C_rad * ·) (integral_congr_ae (ae_of_all _ fun y ↦ by ring))

/-- Repaired Dai spherical Marcinkiewicz–Zygmund sampling inequality: for `d ≥ 2` and
`0 < p₀, q < ∞`, there exists a constant `C = C(d, p₀, q) > 0` such that any discrete sampling
upper bound at degree `N ≥ 1` with exponent `p₀` implies the degree-`M` (`M ≥ N`) sampling upper
bound with exponent `q` and growth factor `(M / N)^d`. -/
theorem dai_sampling_ineq {d : ℕ} (hd : 2 ≤ d) {p₀ q : ℝ} (hp₀ : 0 < p₀) (hq : 0 < q) :
    ∃ C > 0, ∀ (Γ : Finset (Sphere d)) (μ : Sphere d → ℝ),
      (∀ ω ∈ Γ, 0 < μ ω) →
      ∀ (N M : ℕ), 1 ≤ N → N ≤ M → ∀ (C₁ : ℝ),
        (∀ p ∈ spherePolySubmodule d N,
          ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ x : Sphere d, |p x| ^ p₀ ∂sphereMeasure d) →
        ∀ f ∈ spherePolySubmodule d M,
          ∑ ω ∈ Γ, μ ω * |f ω| ^ q ≤
            C * C₁ * ((M : ℝ) / (N : ℝ)) ^ d * ∫ y : Sphere d, |f y| ^ q ∂sphereMeasure d := by
  rcases le_or_gt 1 q with hq1 | hq1
  · exact dai_sampling_ineq_ge_one hd hp₀ hq1
  · obtain ⟨K, hK, hpt⟩ := peetre_pointwise_bound hd hq hq1
    exact sampling_from_pointwise_shell_bound hd hp₀ hq K hK hpt

/-- Indexed form of the repaired Dai spherical sampling inequality for finite families
`x : Fin l → 𝕊^d` with possibly repeating nodes and positive weights `τ : Fin l → ℝ`. -/
theorem dai_sampling_ineq_fin {d : ℕ} (hd : 2 ≤ d) {p₀ q : ℝ} (hp₀ : 0 < p₀) (hq : 0 < q) :
    ∃ C > 0, ∀ {l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ),
      (∀ k : Fin l, 0 < τ k) →
      ∀ (N M : ℕ), 1 ≤ N → N ≤ M → ∀ (C₁ : ℝ),
        (∀ p ∈ spherePolySubmodule d N,
          ∑ k : Fin l, τ k * |p (x k)| ^ p₀ ≤ C₁ * ∫ y : Sphere d, |p y| ^ p₀ ∂sphereMeasure d) →
        ∀ f ∈ spherePolySubmodule d M,
          ∑ k : Fin l, τ k * |f (x k)| ^ q ≤
            C * C₁ * ((M : ℝ) / (N : ℝ)) ^ d * ∫ y : Sphere d, |f y| ^ q ∂sphereMeasure d := by
  obtain ⟨C, hCpos, hC⟩ := dai_sampling_ineq hd hp₀ hq
  refine ⟨C, hCpos, fun {l} x τ hτ N M hN hNM C₁ hsamp f hf ↦ ?_⟩; classical
  let Γ : Finset (Sphere d) := Finset.univ.image x
  let μ : Sphere d → ℝ := fun ω ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ x k = ω), τ k
  have hμ : ∀ ω ∈ Γ, 0 < μ ω := fun ω hω ↦ by
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hω
    exact Finset.sum_pos (fun k _ ↦ hτ k) ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩⟩
  have hsum_eq (g : Sphere d → ℝ) : ∑ k : Fin l, τ k * g (x k) = ∑ ω ∈ Γ, μ ω * g ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Γ)
      (fun k _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ k)) (fun k ↦ τ k * g (x k))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  have hsamp' : ∀ p ∈ spherePolySubmodule d N,
      ∑ ω ∈ Γ, μ ω * |p ω| ^ p₀ ≤ C₁ * ∫ y : Sphere d, |p y| ^ p₀ ∂sphereMeasure d := fun p hp ↦ by
    rw [← hsum_eq (fun ω ↦ |p ω| ^ p₀)]; exact hsamp p hp
  change ∑ k : Fin l, τ k * (fun ω ↦ |f ω| ^ q) (x k) ≤ _
  rw [hsum_eq (fun ω ↦ |f ω| ^ q)]; exact hC Γ μ hμ N M hN hNM C₁ hsamp' f hf

end Papers.arxiv_2101_03658

end
