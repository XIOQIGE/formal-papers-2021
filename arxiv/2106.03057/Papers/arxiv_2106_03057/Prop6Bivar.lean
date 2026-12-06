module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03057.Defs
public import Papers.arxiv_2106_03057.Prop6Steinhaus

import PaperLib.NumberTheory.ZetaDerivativeMoments.ZeroMeanValue
import Papers.arxiv_2106_03057.Prop6TruncExp

/-!
# Bivariate Dirichlet–Steinhaus Representation and Length Bounds for Proposition 3.6

This module introduces the bivariate Dirichlet/Steinhaus pairing `RepBivar` and proves its
closure under constants, scalar multiplication, sums, products, powers, truncated exponentials,
smoothed log-derivative sums `kirilaDirichletSum`/`randKirilaSum`, and short polynomials
`shortPoly`. It bridges `RepBivar` directly to `sum_Ioc_norm_bivariateDirichletPoly_sq_le` and
provides the polynomial-length and zero-counting upper bounds used in `Prop6.lean`.

## Main declarations

* `RepBivar`: bivariate Dirichlet/Steinhaus pairing with lengths `(A, B)`.
* `re_eq_half_of_mem_zetaZerosIoc_of_rh`, `exists_zmv_const_of_repBivar_of_rh`: explicit-`RH`
  companions for critical-line zeros and the bivariate zero mean-value inequality.
* `prod_randBlockDegG_length_le`, `prod_blockDeg_length_le`: polynomial length bounds on `[U, 2U]`.
* `zeroCount_le_three_mul_log`: unconditional upper bound `zeroCount T ≤ 3 * T * Real.log T` for
  `10 ≤ T`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation SteinhausMultiplicative

/-- Under `RiemannHypothesis`, every zero in `zetaZerosIoc T` has real part `1 / 2`. -/
theorem re_eq_half_of_mem_zetaZerosIoc_of_rh (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ zetaZerosIoc T) : ρ.re = 1 / 2 := by
  obtain ⟨hζ, him_pos, _⟩ := mem_zetaZerosIoc.mp hρ
  refine hRH ρ hζ (fun ⟨n, hn⟩ ↦ ?_) (fun h ↦ by simp [h] at him_pos)
  have him0 : ρ.im = 0 := by simp [hn]
  linarith

private lemma cpow_neg_of_re_eq_half {u : ℕ} (hu : 1 ≤ u) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (u : ℂ) ^ (-ρ) =
      ((1 / Real.sqrt (u : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hu0 : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  nth_rw 1 [show -ρ = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + -(ρ.im : ℂ) * Complex.I from
    Complex.ext (by simp [hre]) (by simp)]
  rw [Complex.cpow_add _ _ hu0, ← Complex.ofReal_natCast u, ← Complex.ofReal_cpow hu_pos.le,
    Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, one_div]

private lemma star_natCast_cpow_neg_it {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) = (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hexp : ∀ z : ℂ, (n : ℂ) ^ z = Complex.exp ((Real.log n : ℂ) * z) := fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le]
  rw [hexp, hexp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  congr 1; ring

private lemma rpow_sum_eq_prod {ι : Type*} {x : ℝ} (hx : 0 < x) (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, x ^ f i) = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Real.rpow_add hx]

/-- Pairing between a bivariate Dirichlet polynomial on `1/2 + i t` and its Steinhaus random
model on `ℕ → Circle` with lengths `(A, B)`. -/
structure RepBivar (fZero : ℝ → ℂ) (fSteinhaus : (ℕ → Circle) → ℂ) (A B : ℕ) : Prop where
  one_le_left : 1 ≤ A
  one_le_right : 1 ≤ B
  exists_coeffs : ∃ d : ℕ → ℕ → ℂ,
    (∀ t : ℝ, fZero t = ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 B,
      d u v * (u : ℂ) ^ (-(t : ℂ) * Complex.I) * (v : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
    (∀ x : ℕ → Circle, fSteinhaus x = ∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 B,
      d u v * (steinhausChar u x : ℂ) * star (steinhausChar v x : ℂ))

/-- Monotonicity of `RepBivar` in the length bounds `(A, B)`. -/
theorem RepBivar.mono {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ} {A₁ B₁ A₂ B₂ : ℕ}
    (h : RepBivar fZ fS A₁ B₁) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : RepBivar fZ fS A₂ B₂ := by
  obtain ⟨d, hdZ, hdS⟩ := h.exists_coeffs
  let d' : ℕ → ℕ → ℂ := fun u v ↦ if u ≤ A₁ ∧ v ≤ B₁ then d u v else 0
  refine ⟨h.one_le_left.trans hA, h.one_le_right.trans hB, ⟨d', fun t ↦ ?_, fun x ↦ ?_⟩⟩
  · have hzeroA : ∀ u ∈ Finset.Icc 1 A₂, u ∉ Finset.Icc 1 A₁ →
        (∑ v ∈ Finset.Icc 1 B₂,
          d' u v * (u : ℂ) ^ (-(t : ℂ) * Complex.I) * (v : ℂ) ^ ((t : ℂ) * Complex.I)) = 0 :=
      fun u hu hn ↦ Finset.sum_eq_zero fun v _ ↦ by
        have hnot : ¬ (u ≤ A₁ ∧ v ≤ B₁) := fun ⟨hu1, _⟩ ↦
          hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, hu1⟩)
        simp [d', hnot]
    rw [hdZ t, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hA) hzeroA]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu1 := (Finset.mem_Icc.mp hu).2
    have hzeroB : ∀ v ∈ Finset.Icc 1 B₂, v ∉ Finset.Icc 1 B₁ →
        d' u v * (u : ℂ) ^ (-(t : ℂ) * Complex.I) * (v : ℂ) ^ ((t : ℂ) * Complex.I) = 0 :=
      fun v hv hn ↦ by
        have hnot : ¬ (u ≤ A₁ ∧ v ≤ B₁) := fun ⟨_, hv1⟩ ↦
          hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, hv1⟩)
        simp [d', hnot]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hB) hzeroB]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [d', hu1, (Finset.mem_Icc.mp hv).2]
  · have hzeroA : ∀ u ∈ Finset.Icc 1 A₂, u ∉ Finset.Icc 1 A₁ →
        (∑ v ∈ Finset.Icc 1 B₂,
          d' u v * (steinhausChar u x : ℂ) * star (steinhausChar v x : ℂ)) = 0 :=
      fun u hu hn ↦ Finset.sum_eq_zero fun v _ ↦ by
        have hnot : ¬ (u ≤ A₁ ∧ v ≤ B₁) := fun ⟨hu1, _⟩ ↦
          hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, hu1⟩)
        simp [d', hnot]
    rw [hdS x, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hA) hzeroA]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu1 := (Finset.mem_Icc.mp hu).2
    have hzeroB : ∀ v ∈ Finset.Icc 1 B₂, v ∉ Finset.Icc 1 B₁ →
        d' u v * (steinhausChar u x : ℂ) * star (steinhausChar v x : ℂ) = 0 :=
      fun v hv hn ↦ by
        have hnot : ¬ (u ≤ A₁ ∧ v ≤ B₁) := fun ⟨_, hv1⟩ ↦
          hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, hv1⟩)
        simp [d', hnot]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hB) hzeroB]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [d', hu1, (Finset.mem_Icc.mp hv).2]

/-- Constant `RepBivar` pairing with lengths `(1, 1)`. -/
theorem RepBivar.const (c : ℂ) : RepBivar (fun _ ↦ c) (fun _ ↦ c) 1 1 :=
  ⟨le_rfl, le_rfl, ⟨fun _ _ ↦ c, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- Scalar multiplication closure of `RepBivar`. -/
theorem RepBivar.smul (c : ℂ) {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ} {A B : ℕ}
    (h : RepBivar fZ fS A B) :
    RepBivar (fun t ↦ c * fZ t) (fun x ↦ c * fS x) A B := by
  obtain ⟨d, hdZ, hdS⟩ := h.exists_coeffs
  refine ⟨h.one_le_left, h.one_le_right, ⟨fun u v ↦ c * d u v, fun t ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [hdZ t, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  · rw [hdS x, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Addition closure of `RepBivar`. -/
theorem RepBivar.add {fZ₁ fZ₂ : ℝ → ℂ} {fS₁ fS₂ : (ℕ → Circle) → ℂ}
    {A₁ B₁ A₂ B₂ : ℕ} (h₁ : RepBivar fZ₁ fS₁ A₁ B₁) (h₂ : RepBivar fZ₂ fS₂ A₂ B₂) :
    RepBivar (fun t ↦ fZ₁ t + fZ₂ t) (fun x ↦ fS₁ x + fS₂ x) (max A₁ A₂) (max B₁ B₂) := by
  obtain ⟨d₁, hdZ₁, hdS₁⟩ := (h₁.mono (le_max_left A₁ A₂) (le_max_left B₁ B₂)).exists_coeffs
  obtain ⟨d₂, hdZ₂, hdS₂⟩ := (h₂.mono (le_max_right A₁ A₂) (le_max_right B₁ B₂)).exists_coeffs
  refine ⟨le_trans h₁.one_le_left (le_max_left _ _), le_trans h₁.one_le_right (le_max_left _ _),
    ⟨fun u v ↦ d₁ u v + d₂ u v, fun t ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [hdZ₁ t, hdZ₂ t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  · rw [hdS₁ x, hdS₂ x, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Product closure of `RepBivar`. -/
theorem RepBivar.mul {fZ₁ fZ₂ : ℝ → ℂ} {fS₁ fS₂ : (ℕ → Circle) → ℂ}
    {A₁ B₁ A₂ B₂ : ℕ} (h₁ : RepBivar fZ₁ fS₁ A₁ B₁) (h₂ : RepBivar fZ₂ fS₂ A₂ B₂) :
    RepBivar (fun t ↦ fZ₁ t * fZ₂ t) (fun x ↦ fS₁ x * fS₂ x) (A₁ * A₂) (B₁ * B₂) := by
  obtain ⟨d₁, hdZ₁, hdS₁⟩ := h₁.exists_coeffs
  obtain ⟨d₂, hdZ₂, hdS₂⟩ := h₂.exists_coeffs
  let d : ℕ → ℕ → ℂ := fun u v ↦
    ∑ p₁ ∈ Finset.Icc 1 A₁ ×ˢ Finset.Icc 1 A₂, ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂,
      if p₁.1 * p₁.2 = u then
        (if p₂.1 * p₂.2 = v then d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2 else 0)
      else 0
  refine ⟨Nat.mul_pos h₁.one_le_left h₂.one_le_left,
    Nat.mul_pos h₁.one_le_right h₂.one_le_right, ⟨d, fun t ↦ ?_, fun x ↦ ?_⟩⟩
  · have hsum_eq :
        (∑ u ∈ Finset.Icc 1 (A₁ * A₂), ∑ v ∈ Finset.Icc 1 (B₁ * B₂),
          d u v * (u : ℂ) ^ (-(t : ℂ) * Complex.I) * (v : ℂ) ^ ((t : ℂ) * Complex.I)) =
        ∑ p₁ ∈ Finset.Icc 1 A₁ ×ˢ Finset.Icc 1 A₂, ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂,
          (d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2) *
            ((p₁.1 * p₁.2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
            ((p₂.1 * p₂.2 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      dsimp only [d]; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
      have hp₁_mem : p₁.1 * p₁.2 ∈ Finset.Icc 1 (A₁ * A₂) := by
        obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp₁
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp ha₁).1 (Finset.mem_Icc.mp ha₂).1,
          Nat.mul_le_mul (Finset.mem_Icc.mp ha₁).2 (Finset.mem_Icc.mp ha₂).2⟩
      have hinner : ∀ u ∈ Finset.Icc 1 (A₁ * A₂),
          (∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂, ∑ v ∈ Finset.Icc 1 (B₁ * B₂),
            if p₁.1 * p₁.2 = u then
              if p₂.1 * p₂.2 = v then
                d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2 * (u : ℂ) ^ (-(t : ℂ) * Complex.I) *
                  (v : ℂ) ^ ((t : ℂ) * Complex.I)
              else 0
            else 0) =
          if p₁.1 * p₁.2 = u then
            ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂, (d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2) *
              (u : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((p₂.1 * p₂.2 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)
          else 0 := fun u _ ↦ by
        split_ifs with hu
        · refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
          obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hp₂
          have hp₂_mem : p₂.1 * p₂.2 ∈ Finset.Icc 1 (B₁ * B₂) := Finset.mem_Icc.mpr
            ⟨Nat.mul_pos (Finset.mem_Icc.mp hb₁).1 (Finset.mem_Icc.mp hb₂).1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hb₁).2 (Finset.mem_Icc.mp hb₂).2⟩
          rw [Finset.sum_ite_eq, ite_eq_left hp₂_mem]
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      calc _ = ∑ u ∈ Finset.Icc 1 (A₁ * A₂), ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂,
              ∑ v ∈ Finset.Icc 1 (B₁ * B₂),
                if p₁.1 * p₁.2 = u then
                  if p₂.1 * p₂.2 = v then
                    d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2 * (u : ℂ) ^ (-(t : ℂ) * Complex.I) *
                      (v : ℂ) ^ ((t : ℂ) * Complex.I)
                  else 0
                else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u ∈ Finset.Icc 1 (A₁ * A₂), if p₁.1 * p₁.2 = u then
              ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂, (d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2) *
                (u : ℂ) ^ (-(t : ℂ) * Complex.I) *
                ((p₂.1 * p₂.2 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) else 0 :=
            Finset.sum_congr rfl hinner
        _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left hp₁_mem]
    rw [hsum_eq, hdZ₁ t, hdZ₂ t, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hcpow : ∀ a b : ℕ, ∀ z : ℂ, ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z :=
      fun a b z ↦ by
        simpa only [Complex.ofReal_natCast, Nat.cast_mul] using
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) z
    rw [hcpow, hcpow]; ring
  · have hsum_eq :
        (∑ u ∈ Finset.Icc 1 (A₁ * A₂), ∑ v ∈ Finset.Icc 1 (B₁ * B₂),
          d u v * (steinhausChar u x : ℂ) * star (steinhausChar v x : ℂ)) =
        ∑ p₁ ∈ Finset.Icc 1 A₁ ×ˢ Finset.Icc 1 A₂, ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂,
          (d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2) *
            (steinhausChar (p₁.1 * p₁.2) x : ℂ) *
            star (steinhausChar (p₂.1 * p₂.2) x : ℂ) := by
      dsimp only [d]; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
      have hp₁_mem : p₁.1 * p₁.2 ∈ Finset.Icc 1 (A₁ * A₂) := by
        obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp₁
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp ha₁).1 (Finset.mem_Icc.mp ha₂).1,
          Nat.mul_le_mul (Finset.mem_Icc.mp ha₁).2 (Finset.mem_Icc.mp ha₂).2⟩
      have hinner : ∀ u ∈ Finset.Icc 1 (A₁ * A₂),
          (∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂, ∑ v ∈ Finset.Icc 1 (B₁ * B₂),
            if p₁.1 * p₁.2 = u then
              if p₂.1 * p₂.2 = v then
                d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2 * (steinhausChar u x : ℂ) *
                  star (steinhausChar v x : ℂ)
              else 0
            else 0) =
          if p₁.1 * p₁.2 = u then
            ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂, (d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2) *
              (steinhausChar u x : ℂ) * star (steinhausChar (p₂.1 * p₂.2) x : ℂ)
          else 0 := fun u _ ↦ by
        split_ifs with hu
        · refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
          obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hp₂
          have hp₂_mem : p₂.1 * p₂.2 ∈ Finset.Icc 1 (B₁ * B₂) := Finset.mem_Icc.mpr
            ⟨Nat.mul_pos (Finset.mem_Icc.mp hb₁).1 (Finset.mem_Icc.mp hb₂).1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hb₁).2 (Finset.mem_Icc.mp hb₂).2⟩
          rw [Finset.sum_ite_eq, ite_eq_left hp₂_mem]
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      calc _ = ∑ u ∈ Finset.Icc 1 (A₁ * A₂), ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂,
              ∑ v ∈ Finset.Icc 1 (B₁ * B₂),
                if p₁.1 * p₁.2 = u then
                  if p₂.1 * p₂.2 = v then
                    d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2 * (steinhausChar u x : ℂ) *
                      star (steinhausChar v x : ℂ)
                  else 0
                else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u ∈ Finset.Icc 1 (A₁ * A₂), if p₁.1 * p₁.2 = u then
              ∑ p₂ ∈ Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₂, (d₁ p₁.1 p₂.1 * d₂ p₁.2 p₂.2) *
                (steinhausChar u x : ℂ) * star (steinhausChar (p₂.1 * p₂.2) x : ℂ) else 0 :=
            Finset.sum_congr rfl hinner
        _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left hp₁_mem]
    rw [hsum_eq, hdS₁ x, hdS₂ x, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hp₁
    have h1a : p₁.1 ≠ 0 := by have := (Finset.mem_Icc.mp ha₁).1; omega
    have h2a : p₁.2 ≠ 0 := by have := (Finset.mem_Icc.mp ha₂).1; omega
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hp₂
    have h1b : p₂.1 ≠ 0 := by have := (Finset.mem_Icc.mp hb₁).1; omega
    have h2b : p₂.2 ≠ 0 := by have := (Finset.mem_Icc.mp hb₂).1; omega
    rw [steinhausChar_mul h1a h2a, steinhausChar_mul h1b h2b, PontryaginDual.mul_apply,
      PontryaginDual.mul_apply, Circle.coe_mul, Circle.coe_mul, star_mul']
    ring

/-- Power closure of `RepBivar`. -/
theorem RepBivar.pow {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ} {A B : ℕ}
    (h : RepBivar fZ fS A B) (r : ℕ) :
    RepBivar (fun t ↦ fZ t ^ r) (fun x ↦ fS x ^ r) (A ^ r) (B ^ r) := by
  induction r with
  | zero => simpa using RepBivar.const 1
  | succ r ih => simpa only [pow_succ'] using h.mul ih

/-- Finite-sum closure of `RepBivar` with fixed lengths `(A, B)`. -/
theorem RepBivar.finsetSum_const {ι : Type*} (s : Finset ι) (fZ : ι → ℝ → ℂ)
    (fS : ι → (ℕ → Circle) → ℂ) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : ∀ i ∈ s, RepBivar (fZ i) (fS i) A B) :
    RepBivar (fun t ↦ ∑ i ∈ s, fZ i t) (fun x ↦ ∑ i ∈ s, fS i x) A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RepBivar.const 0).mono hA hB
  | @insert i s hi ih =>
    have hsum := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, max_self] using hsum

/-- Finite-product closure of `RepBivar`. -/
theorem RepBivar.finsetProd {ι : Type*} (s : Finset ι) (fZ : ι → ℝ → ℂ)
    (fS : ι → (ℕ → Circle) → ℂ) (A B : ι → ℕ)
    (h : ∀ i ∈ s, RepBivar (fZ i) (fS i) (A i) (B i)) :
    RepBivar (fun t ↦ ∏ i ∈ s, fZ i t) (fun x ↦ ∏ i ∈ s, fS i x)
      (∏ i ∈ s, A i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RepBivar.const 1
  | @insert i s hi ih =>
    have hprod := (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi] using hprod

/-- Truncated-exponential closure of `RepBivar`. -/
theorem RepBivar.truncExp (ℓ : ℝ) {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ} {A B : ℕ}
    (h : RepBivar fZ fS A B) :
    RepBivar (fun t ↦ truncExp ℓ (fZ t)) (fun x ↦ truncExp ℓ (fS x))
      (A ^ ⌈ℓ⌉₊) (B ^ ⌈ℓ⌉₊) := by
  simp_rw [truncExp_def]
  refine RepBivar.finsetSum_const (Finset.range (⌈ℓ⌉₊ + 1)) _ _
    (one_le_pow₀ h.one_le_left) (one_le_pow₀ h.one_le_right) fun r hr ↦ ?_
  have hr_le : r ≤ ⌈ℓ⌉₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simpa only [div_eq_mul_inv, mul_comm _ ((r.factorial : ℂ)⁻¹)] using
    ((h.pow r).smul ((r.factorial : ℂ)⁻¹)).mono
      (Nat.pow_le_pow_right h.one_le_left hr_le) (Nat.pow_le_pow_right h.one_le_right hr_le)

/-- `RepBivar` representation for `(kirilaDirichletSum Y l j U t, randKirilaSum Y l j U x)`. -/
theorem RepBivar.kirilaSum (Y : ℝ) (l j : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    RepBivar (fun t ↦ (kirilaDirichletSum Y l j U t : ℂ))
      (fun x ↦ (randKirilaSum Y l j U x : ℂ))
      ⌊U ^ kirilaAlpha l U⌋₊ ⌊U ^ kirilaAlpha l U⌋₊ := by
  let S : Finset ℕ := Finset.Ioc ⌊U ^ kirilaAlpha (l - 1) U⌋₊ ⌊U ^ kirilaAlpha l U⌋₊
  let B : ℕ := ⌊U ^ kirilaAlpha l U⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hU (kirilaAlpha_nonneg l U))
  have hS_sub : S ⊆ Finset.Icc 1 B := fun n hn ↦ by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have ha1 : 1 ≤ ⌊U ^ kirilaAlpha (l - 1) U⌋₊ :=
      Nat.le_floor (by exact_mod_cast Real.one_le_rpow hU (kirilaAlpha_nonneg (l - 1) U))
    exact Finset.mem_Icc.mpr ⟨ha1.trans hlo.le, hhi⟩
  let c : ℕ → ℝ := fun n ↦ kirilaWeight Y j U n / Real.sqrt n
  let d : ℕ → ℕ → ℂ := fun u v ↦
    (if v = 1 then (if u ∈ S then ((c u / 2 : ℝ) : ℂ) else 0) else 0) +
    (if u = 1 then (if v ∈ S then ((c v / 2 : ℝ) : ℂ) else 0) else 0)
  have hre_ofReal : ∀ z : ℂ, (z.re : ℂ) = (z + star z) / 2 := fun z ↦ by
    rw [Complex.ext_iff]; simp
  have hcollapse : ∀ (f g : ℕ → ℂ), f 1 = 1 → g 1 = 1 →
      (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B, d u v * f u * g v) =
        (∑ u ∈ S, ((c u / 2 : ℝ) : ℂ) * f u) + (∑ v ∈ S, ((c v / 2 : ℝ) : ℂ) * g v) :=
    fun f g hf1 hg1 ↦ by
      dsimp only [d]; simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
          (if v = 1 then (if u ∈ S then ((c u / 2 : ℝ) : ℂ) else 0) else 0) * f u * g v) =
          ∑ u ∈ S, ((c u / 2 : ℝ) : ℂ) * f u := by
        have hstep : ∀ u ∈ Finset.Icc 1 B,
            (∑ v ∈ Finset.Icc 1 B,
              (if v = 1 then (if u ∈ S then ((c u / 2 : ℝ) : ℂ) else 0) else 0) * f u * g v) =
            if u ∈ S then ((c u / 2 : ℝ) : ℂ) * f u else 0 := fun u _ ↦ by
          trans ∑ v ∈ Finset.Icc 1 B,
              if v = 1 then (if u ∈ S then ((c u / 2 : ℝ) : ℂ) * f u else 0) else 0
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : v = 1
            · subst hv; by_cases hu : u ∈ S <;> simp [hu, hg1]
            · simp [hv]
          · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩)]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
      have h2 : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
          (if u = 1 then (if v ∈ S then ((c v / 2 : ℝ) : ℂ) else 0) else 0) * f u * g v) =
          ∑ v ∈ S, ((c v / 2 : ℝ) : ℂ) * g v := by
        have hstep : ∀ u ∈ Finset.Icc 1 B,
            (∑ v ∈ Finset.Icc 1 B,
              (if u = 1 then (if v ∈ S then ((c v / 2 : ℝ) : ℂ) else 0) else 0) * f u * g v) =
            if u = 1 then ∑ v ∈ S, ((c v / 2 : ℝ) : ℂ) * g v else 0 := fun u _ ↦ by
          split_ifs with hu
          · subst hu
            trans ∑ v ∈ Finset.Icc 1 B,
                if v ∈ S then ((c v / 2 : ℝ) : ℂ) * g v else 0
            · refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases hv : v ∈ S <;> simp [hv, hf1]
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hS_sub]
          · exact Finset.sum_eq_zero fun _ _ ↦ by simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩)]
      rw [h1, h2]
  refine ⟨hB1, hB1, ⟨d, fun t ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [hcollapse _ _ (by simp) (by simp), kirilaDirichletSum_def, hre_ofReal, add_div,
      star_sum, Finset.sum_div, Finset.sum_div]
    simp_rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hstar : ∀ n ∈ S, starRingEnd ℂ ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (n : ℂ) ^ ((t : ℂ) * Complex.I) := fun n hn ↦ by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (hS_sub hn)).1; omega
      simpa only [Complex.star_def] using star_natCast_cpow_neg_it hn0 t
    have hcoef : ∀ n : ℕ, ((c n / 2 : ℝ) : ℂ) =
        ((kirilaWeight Y j U n / Real.sqrt n : ℝ) : ℂ) * (1 / 2) := fun n ↦ by
      dsimp only [c]; push_cast; ring
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hcoef n]; ring
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hstar n hn, hcoef n]; ring
  · rw [hcollapse _ _ (by simp [steinhausChar_one]) (by simp [steinhausChar_one]),
      randKirilaSum_def, hre_ofReal, add_div, star_sum, Finset.sum_div, Finset.sum_div]
    simp_rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hcoef : ∀ n : ℕ, ((c n / 2 : ℝ) : ℂ) =
        ((kirilaWeight Y j U n / Real.sqrt n : ℝ) : ℂ) * (1 / 2) := fun n ↦ by
      dsimp only [c]; push_cast; ring
    congr 1 <;>
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hcoef n]; ring

/-- `RepBivar` representation for `(blockPrimePoly l T (1/2 + t I), randPrimePoly l T x)`. -/
theorem RepBivar.blockPrimePoly (l : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    RepBivar (fun t ↦ blockPrimePoly l T ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      (fun x ↦ randPrimePoly l T x)
      ⌊T ^ kirilaAlpha l T⌋₊ 1 := by
  let B : ℕ := ⌊T ^ kirilaAlpha l T⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT (kirilaAlpha_nonneg l T))
  have hP_sub : primeBlock l T ⊆ Finset.Icc 1 B := fun p hp ↦ by
    obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp (primeBlock_def l T ▸ hp)
    exact Finset.mem_Icc.mpr ⟨hpp.one_le, (Finset.mem_Ioc.mp hIoc).2⟩
  let d : ℕ → ℕ → ℂ := fun u _ ↦ if u ∈ primeBlock l T then ((1 / Real.sqrt u : ℝ) : ℂ) else 0
  refine ⟨hB1, le_rfl, ⟨d, fun t ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [blockPrimePoly_def]
    simp_rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow, mul_one]
    rw [← Finset.sum_subset hP_sub (fun u _ hu ↦ by simp [d, hu])]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (prime_of_mem_primeBlock hp).one_le
    have hcp := cpow_neg_of_re_eq_half hp1 (ρ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
    simpa [d, hp] using hcp
  · rw [randPrimePoly_def]
    simp_rw [Finset.Icc_self, Finset.sum_singleton, steinhausChar_one, PontryaginDual.one_apply,
      Circle.coe_one, star_one, mul_one]
    rw [← Finset.sum_subset hP_sub (fun u _ hu ↦ by simp [d, hu])]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [d, hp]

/-- `RepBivar` representation for `(shortPoly M k T (1/2 + t I) α, ∏ randBlockPoly ...)`. -/
theorem RepBivar.shortPoly (M : ℕ) (k : ℝ) {T : ℝ} (hT : 1 ≤ T) (α : ℝ) :
    RepBivar (fun t ↦ shortPoly M k T ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) α)
      (fun x ↦ ∏ l' ∈ Finset.Icc 1 (kirilaJ M T), randBlockPoly k l' T x α)
      (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T) 1 := by
  have hprod : RepBivar
      (fun t ↦ ∏ l' ∈ Finset.Icc 1 (kirilaJ M T),
        blockPoly k l' T ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) α)
      (fun x ↦ ∏ l' ∈ Finset.Icc 1 (kirilaJ M T), randBlockPoly k l' T x α)
      (∏ l' ∈ Finset.Icc 1 (kirilaJ M T), ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T)
      (∏ _l' ∈ Finset.Icc 1 (kirilaJ M T), (1 : ℕ)) := by
    refine RepBivar.finsetProd (Finset.Icc 1 (kirilaJ M T)) _ _ _ _ fun l' _ ↦ ?_
    have htr := ((RepBivar.blockPrimePoly l' hT).smul (α : ℂ)).truncExp
      (Real.exp 2 * k * kirilaAlpha l' T ^ (-(3 / 4 : ℝ)))
    simpa only [blockDeg_def, one_pow, blockPoly_def, randBlockPoly_def] using htr
  simpa only [Finset.prod_const_one, shortPoly_def] using hprod

/-- Conditional bivariate mean-value inequality on `zetaZerosIoc (2 * U) \ zetaZerosIoc U` for any
`RepBivar` pair with `(A : ℝ) * B ≤ U ^ (1 / 4)` under `RiemannHypothesis`. -/
theorem exists_zmv_const_of_repBivar_of_rh (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {U : ℝ} {A B : ℕ} {fZ : ℝ → ℂ} {fS : (ℕ → Circle) → ℂ},
      Real.exp (Real.exp 25) ≤ U → (A : ℝ) * (B : ℝ) ≤ U ^ (1 / 4 : ℝ) →
      RepBivar fZ fS A B →
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
          (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2 ≤
        C * U * Real.log U * ∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle) := by
  obtain ⟨C_N, hC_N, hN⟩ := zeroCount_dyadic_le
  obtain ⟨C_mv, hC_mv, hMV⟩ := sum_Ioc_norm_bivariateDirichletPoly_sq_le hRH
  refine ⟨C_N + C_mv * 18, by positivity, fun {U A B fZ fS} hU25 hAB hrep ↦ ?_⟩
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  have hU_pos : 0 < U := by linarith
  have hU2 : 2 ≤ U :=
    (by linarith only [Real.add_one_le_exp (Real.exp 25), Real.add_one_le_exp (25 : ℝ)] :
      (2 : ℝ) ≤ Real.exp (Real.exp 25)).trans hU25
  have hlogU_ge1 : 1 ≤ Real.log U := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hUe.le
  obtain ⟨d, hdZ, hdS⟩ := hrep.exists_coeffs
  have hbd := hMV d hU2 hrep.one_le_left hrep.one_le_right
  have heval_Z :
      (∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
        (zeroMultiplicity ρ : ℝ) * ‖fZ ρ.im‖ ^ 2) =
      ∑ ρ ∈ zetaZerosIoc (2 * U) \ zetaZerosIoc U,
        (zeroMultiplicity ρ : ℝ) *
          ‖∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 B,
            d u v * (u : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
              (v : ℂ) ^ ((ρ.im : ℂ) * Complex.I)‖ ^ 2 :=
    Finset.sum_congr rfl fun ρ _ ↦ by rw [hdZ ρ.im]
  have heval_S :
      (∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle)) =
      ∫ x : ℕ → Circle,
        ‖∑ u ∈ Finset.Icc 1 A, ∑ v ∈ Finset.Icc 1 B,
          d u v * (steinhausChar u x : ℂ) * star (steinhausChar v x : ℂ)‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle) := by
    congr 1; ext x; rw [hdS x]
  rw [← heval_Z, ← heval_S] at hbd
  have hAB_le_U : (A : ℝ) * (B : ℝ) ≤ U := hAB.trans
    ((Real.rpow_le_rpow_of_exponent_le hU1.le (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one U))
  have hlog_AB : Real.log ((A : ℝ) * (B : ℝ) + 2) ≤ 2 * Real.log U :=
    (Real.log_le_log (by positivity) (by nlinarith : (A : ℝ) * B + 2 ≤ U ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hlogU_sq : (Real.log U) ^ 2 ≤ 16 * U ^ (1 / 2 : ℝ) := by
    have hlog4 : Real.log U ≤ 4 * U ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hU_pos (1 / 4))
      rw [Real.log_rpow hU_pos] at h; linarith
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hU1.le) hlog4 2
    rw [mul_pow, ← Real.rpow_natCast (U ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hU_pos.le] at hsq
    norm_num at hsq; exact hsq
  have hAB_logU : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Real.log U) ^ 2 ≤ 16 * U * Real.log U := by
    have hA2B2 : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 ≤ U ^ (1 / 2 : ℝ) := by
      calc (A : ℝ) ^ 2 * (B : ℝ) ^ 2 = ((A : ℝ) * (B : ℝ)) ^ 2 := by ring
        _ ≤ (U ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hAB 2
        _ = U ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hU_pos.le]; norm_num
    calc (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Real.log U) ^ 2
        ≤ U ^ (1 / 2 : ℝ) * (16 * U ^ (1 / 2 : ℝ)) := by gcongr
      _ = 16 * (U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) := by ring
      _ = 16 * U := by
          rw [← Real.rpow_add hU_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      _ ≤ 16 * U * Real.log U := le_mul_of_one_le_right (by positivity) hlogU_ge1
  have hpre : zeroCount (2 * U) - zeroCount U +
      C_mv * (U * Real.log ((A : ℝ) * (B : ℝ) + 2) +
        (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Real.log U) ^ 2) ≤
      (C_N + C_mv * 18) * U * Real.log U := by
    have h1 := hN hU2
    have h2 : U * Real.log ((A : ℝ) * (B : ℝ) + 2) ≤ 2 * U * Real.log U := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_AB hU_pos.le]
    linarith [mul_le_mul_of_nonneg_left (add_le_add h2 hAB_logU) hC_mv.le]
  have hint_nn : 0 ≤ ∫ x : ℕ → Circle, ‖fS x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact hbd.trans (mul_le_mul_of_nonneg_right hpre hint_nn)

/-- Squared Dirichlet length bound for the `randBlockDegG` truncated exponentials up to `j ≤ J_U`.
-/
theorem prod_randBlockDegG_length_le {M j : ℕ} {U : ℝ} (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hM_one : 8 ≤ Real.exp 2 * 1 * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_lenU : 80 * Real.exp 2 * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20)
    (hjJ : j ≤ kirilaJ M U) :
    ((∏ l ∈ Finset.Icc 1 j, ⌊U ^ kirilaAlpha l U⌋₊ ^ randBlockDegG l U : ℕ) : ℝ) ^ 2 ≤
      U ^ (1 / 20 : ℝ) := by
  obtain ⟨_, hU1, hUe, _⟩ := T_bounds_25 hU25
  have hU_nn : 0 ≤ U := by linarith
  have hM1 : 1 ≤ Real.exp 2 * 1 * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) := by
    linarith only [hM_one]
  have hdeg_eq : ∀ l ∈ Finset.Icc 1 j, randBlockDegG l U = blockDeg 1 l U := fun l hl ↦ by
    have hl1 := (Finset.mem_Icc.mp hl).1
    have hlJ : l ≤ kirilaJ M U := (Finset.mem_Icc.mp hl).2.trans hjJ
    have hle : 8 ≤ Real.exp 2 * 1 * kirilaAlpha l U ^ (-(3 / 4 : ℝ)) := hM_one.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (kirilaAlpha_pos hl1 hUe)
        (kirilaAlpha_le_twenty_mul hUM hlJ) (by norm_num)) (by positivity))
    have hc : 8 ≤ ⌈Real.exp 2 * kirilaAlpha l U ^ (-(3 / 4 : ℝ))⌉₊ := by
      simpa only [mul_one] using
        (by exact_mod_cast hle.trans (Nat.le_ceil _) :
          8 ≤ ⌈Real.exp 2 * 1 * kirilaAlpha l U ^ (-(3 / 4 : ℝ))⌉₊)
    rw [randBlockDegG_def, blockDeg_def, mul_one]
    exact max_eq_right hc
  have hprod_le :
      ((∏ l ∈ Finset.Icc 1 j, ⌊U ^ kirilaAlpha l U⌋₊ ^ randBlockDegG l U : ℕ) : ℝ) ≤
      U ^ (40 * Real.exp 2 * 1 * (10 : ℝ) ^ (-(M : ℝ) / 4)) := by
    push_cast
    calc ∏ l ∈ Finset.Icc 1 j, (⌊U ^ kirilaAlpha l U⌋₊ : ℝ) ^ randBlockDegG l U
        ≤ ∏ l ∈ Finset.Icc 1 j, U ^ (kirilaAlpha l U * (blockDeg 1 l U : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l hl ↦ ?_
          rw [hdeg_eq l hl]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.floor_le (Real.rpow_nonneg hU_nn _)) _).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_mul hU_nn])
      _ = U ^ ∑ l ∈ Finset.Icc 1 j, kirilaAlpha l U * (blockDeg 1 l U : ℝ) :=
          rpow_sum_eq_prod (by linarith) _ _
      _ ≤ U ^ ∑ l ∈ Finset.Icc 1 (kirilaJ M U), kirilaAlpha l U * (blockDeg 1 l U : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU1.le
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjJ)
              fun _ _ _ ↦ mul_nonneg (kirilaAlpha_nonneg _ _) (Nat.cast_nonneg _))
      _ ≤ U ^ (40 * Real.exp 2 * 1 * (10 : ℝ) ^ (-(M : ℝ) / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hU1.le
            (sum_kirilaAlpha_mul_blockDeg_le one_pos hM1 hUM)
  calc ((∏ l ∈ Finset.Icc 1 j, ⌊U ^ kirilaAlpha l U⌋₊ ^ randBlockDegG l U : ℕ) : ℝ) ^ 2
      ≤ (U ^ (40 * Real.exp 2 * 1 * (10 : ℝ) ^ (-(M : ℝ) / 4))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 2
    _ = U ^ (80 * Real.exp 2 * (10 : ℝ) ^ (-(M : ℝ) / 4)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hU_nn]; congr 1; ring
    _ ≤ U ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1.le hM_lenU

/-- Short-polynomial Dirichlet length bound on `T ^ (3 / 4) ≤ U ≤ T`. -/
theorem prod_blockDeg_length_le {M : ℕ} {k T U : ℝ} (hk0 : 0 < k)
    (hU25 : Real.exp (Real.exp 25) ≤ U)
    (hUM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ U)
    (hTU : T ^ (3 / 4 : ℝ) ≤ U) (hUT : U ≤ T)
    (hM_deg : 1 ≤ Real.exp 2 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)))
    (hM_lenT : (160 / 3 : ℝ) * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4) ≤ 1 / 20) :
    ((∏ l' ∈ Finset.Icc 1 (kirilaJ M T),
        ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T : ℕ) : ℝ) ≤ U ^ (1 / 20 : ℝ) := by
  obtain ⟨_, hU1, _, _⟩ := T_bounds_25 hU25
  have hT1 : 1 < T := hU1.trans_le hUT
  have hU_nn : 0 ≤ U := by linarith
  have hT_nn : 0 ≤ T := by linarith
  have hTM : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T := hUM.trans hUT
  have hTU43 : T ≤ U ^ (4 / 3 : ℝ) := by
    calc T = (T ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_mul hT_nn]; norm_num
      _ ≤ U ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hTU (by norm_num)
  have hprod_le :
      ((∏ l' ∈ Finset.Icc 1 (kirilaJ M T),
        ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T : ℕ) : ℝ) ≤
      T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) := by
    push_cast
    calc ∏ l' ∈ Finset.Icc 1 (kirilaJ M T), (⌊T ^ kirilaAlpha l' T⌋₊ : ℝ) ^ blockDeg k l' T
        ≤ ∏ l' ∈ Finset.Icc 1 (kirilaJ M T), T ^ (kirilaAlpha l' T * (blockDeg k l' T : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l' _ ↦
            (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.floor_le (Real.rpow_nonneg hT_nn _)) _).trans_eq
              (by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nn])
      _ = T ^ ∑ l' ∈ Finset.Icc 1 (kirilaJ M T), kirilaAlpha l' T * (blockDeg k l' T : ℝ) :=
          rpow_sum_eq_prod (by linarith) _ _
      _ ≤ T ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (sum_kirilaAlpha_mul_blockDeg_le hk0 hM_deg hTM)
  calc ((∏ l' ∈ Finset.Icc 1 (kirilaJ M T),
          ⌊T ^ kirilaAlpha l' T⌋₊ ^ blockDeg k l' T : ℕ) : ℝ)
      ≤ (U ^ (4 / 3 : ℝ)) ^ (40 * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) :=
        hprod_le.trans (Real.rpow_le_rpow (by positivity) hTU43 (by positivity))
    _ = U ^ ((160 / 3 : ℝ) * Real.exp 2 * k * (10 : ℝ) ^ (-(M : ℝ) / 4)) := by
        rw [← Real.rpow_mul hU_nn]; congr 1; ring
    _ ≤ U ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1.le hM_lenT

/-- Unconditional upper bound `zeroCount T ≤ 3 * T * Real.log T` for `10 ≤ T`. -/
theorem zeroCount_le_three_mul_log {T : ℝ} (hT : 10 ≤ T) :
    zeroCount T ≤ 3 * T * Real.log T := by
  have hexp2 : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog_gt2 : 2 < Real.log T := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le hT)
  have habs := (abs_le.mp (abs_zeroCount_sub_main_le hT)).2
  have h2pie : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    nlinarith [Real.pi_gt_d2, Real.exp_one_gt_two]
  have hlog_div : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log T :=
    Real.log_le_log (by positivity) (div_le_self (by linarith) h2pie)
  have hmain : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      T * Real.log T := by
    have h1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
        (T / (2 * Real.pi)) * Real.log T :=
      mul_le_mul_of_nonneg_left hlog_div (by positivity)
    have h2 : (T / (2 * Real.pi)) * Real.log T ≤ T * Real.log T :=
      mul_le_mul_of_nonneg_right (div_le_self (by linarith) (by linarith [Real.pi_gt_d2]))
        (by linarith)
    exact h1.trans h2
  have hrem : 4 * Real.log T + 22 ≤ 2 * T * Real.log T := by
    have h15 : 4 * Real.log T + 22 ≤ 15 * Real.log T := by linarith
    have h2T : 15 * Real.log T ≤ (2 * T) * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  linarith

end Papers.arxiv_2106_03057
