module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Zouhair, Akram Ben Aissa,
   "Qualitative properties for the 1-D Impulsive Wave Equation: Controllability and
   Observability", arXiv:2106.02868, https://arxiv.org/abs/2106.02868. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02868.ImpulseControllability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Impulse Observability Inequality (Section 4)

Formalizes Section 4 of `arXiv:2106.02868` (*Qualitative properties for the 1-D Impulsive Wave
Equation: Controllability and Observability*):

- Dual Sobolev Hilbert space `H^{-1}(Ω; ℂ)` (`ComplexHMinus1Omega`), continuous embedding
  `complexL2ToHMinus1 : L²(Ω; ℂ) →L[ℂ] H^{-1}(Ω; ℂ)`, and the product state space
  `ObservabilityState = L²(Ω; ℂ) × H^{-1}(Ω; ℂ)` with squared norm
  `‖(Φ⁰, Φ¹)‖² = ∑_{n=1}^∞ (|a_n|² + |b_n|² / (n² π²))`.
- Homogeneous Dirichlet wave equation (4.20) Fourier solution `homWaveDispAt`, velocity
  trace `homWaveVelFromEnergy` (for `(Φ⁰, Φ¹) ∈ ℋ`) and `homWaveVelAtInt` (at integer times
  `τ = m ∈ ℤ` for `(Φ⁰, Φ¹) ∈ L²(Ω) × L²(Ω)`), Parseval identity, and phase-amplitude identity.
- Backward problem (4.21), Hilbert Uniqueness Method (HUM) operator `Λ` (`humOperator`),
  duality identity `⟪Λ(Φ⁰, Φ¹), (Φ⁰, Φ¹)⟫ = ∫_ω |Φ_t(x, τ)|² dx`, and HUM semi-norm `‖·‖_F`
  (`humSemiNorm`).
- **Case 1 (`ω = Ω`, `τ = 2`)**:
  - `not_unrestricted_impulse_observability`: explicit counterexample `(Φ⁰, Φ¹) = (s_1, 0)` showing
    that (4.22) fails on all of `L²(Ω) × H^{-1}(Ω)` at `τ = 2`.
  - `theorem_4_1_diagonal_impulse_observability`: for diagonal initial data `b_n = a_n`
    (`Φ¹ = Φ⁰ ∈ L²(Ω)`) at `τ = 2` (and any integer `τ = m`),
    `‖Φ_t(·, τ)‖_{L²(Ω)}² ≥ (1 / 2) ‖(Φ⁰, Φ¹)‖_{L²(Ω) × H^{-1}(Ω)}²`.
- **Case 2 (`ω = (0, 1/2)`)**: `N`-mode Rayleigh quotient `modalObservabilityQuotient`
  (Eq. (4.25)) and exact positive evaluation for `N = 1`, `a_1 = b_1 = k ≠ 0`, `t_1 = 2`.

All declarations live strictly inside `namespace Papers.arxiv_2106_02868`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2106_02868

/-! ### Dual Sobolev space `H^{-1}(Ω; ℂ)` and `L²(Ω) × H^{-1}(Ω)` -/

/-- Dual Sobolev Hilbert space `H^{-1}(Ω; ℂ)` on `Ω = (0, 1)` realized via spectral coefficients
`b_n = (n π) c_n` with `c = (c_n)_{n : ℕ+} ∈ ℓ²(ℕ+; ℂ)`, so
`‖Φ¹‖_{H^{-1}}² = ∑_{n=1}^∞ |b_n|² / (n² π²)`. -/
@[ext]
structure ComplexHMinus1Omega where
  /-- Weighted Fourier sequence `(b_n / (n π))_{n : ℕ+} ∈ ℓ²(ℕ+; ℂ)`. -/
  repr : lp (fun _ : ℕ+ => ℂ) 2

namespace ComplexHMinus1Omega

/-- Componentwise `AddCommGroup` structure on `ComplexHMinus1Omega`. -/
@[instance_reducible]
def preAddCommGroup : AddCommGroup ComplexHMinus1Omega where
  add u v := ⟨u.repr + v.repr⟩
  add_assoc u v w := ComplexHMinus1Omega.ext (add_assoc u.repr v.repr w.repr)
  zero := ⟨0⟩
  zero_add u := ComplexHMinus1Omega.ext (zero_add u.repr)
  add_zero u := ComplexHMinus1Omega.ext (add_zero u.repr)
  nsmul n u := ⟨n • u.repr⟩
  nsmul_zero u := ComplexHMinus1Omega.ext (zero_nsmul u.repr)
  nsmul_succ n u := ComplexHMinus1Omega.ext (succ_nsmul u.repr n)
  neg u := ⟨-u.repr⟩
  zsmul n u := ⟨n • u.repr⟩
  zsmul_zero' u := ComplexHMinus1Omega.ext (zero_zsmul u.repr)
  zsmul_succ' n u := ComplexHMinus1Omega.ext (SubNegMonoid.zsmul_succ' n u.repr)
  zsmul_neg' n u := ComplexHMinus1Omega.ext (SubNegMonoid.zsmul_neg' n u.repr)
  neg_add_cancel u := ComplexHMinus1Omega.ext (neg_add_cancel u.repr)
  add_comm u v := ComplexHMinus1Omega.ext (add_comm u.repr v.repr)

attribute [local instance] preAddCommGroup

/-- Componentwise `ℂ`-`Module` structure on `ComplexHMinus1Omega`. -/
@[instance_reducible]
def preModule : Module ℂ ComplexHMinus1Omega where
  smul c u := ⟨c • u.repr⟩
  one_smul u := ComplexHMinus1Omega.ext (one_smul ℂ u.repr)
  mul_smul c d u := ComplexHMinus1Omega.ext (mul_smul c d u.repr)
  smul_zero c := ComplexHMinus1Omega.ext (smul_zero c)
  smul_add c u v := ComplexHMinus1Omega.ext (smul_add c u.repr v.repr)
  add_smul c d u := ComplexHMinus1Omega.ext (add_smul c d u.repr)
  zero_smul u := ComplexHMinus1Omega.ext (zero_smul ℂ u.repr)

attribute [local instance] preModule

/-- `InnerProductSpace.Core ℂ ComplexHMinus1Omega` transported from `ℓ²(ℕ+; ℂ)`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ ComplexHMinus1Omega where
  inner u v := ⟪u.repr, v.repr⟫_ℂ
  conj_inner_symm u v := inner_conj_symm u.repr v.repr
  re_inner_nonneg u := inner_self_nonneg (x := u.repr)
  add_left u v w := inner_add_left u.repr v.repr w.repr
  smul_left u v r := inner_smul_left u.repr v.repr r
  definite u h := ComplexHMinus1Omega.ext ((inner_self_eq_zero (x := u.repr)).mp h)

instance instNormedAddCommGroup : NormedAddCommGroup ComplexHMinus1Omega :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance instInnerProductSpace : InnerProductSpace ℂ ComplexHMinus1Omega :=
  InnerProductSpace.ofCore core.toCore

@[simp]
theorem norm_eq_norm_repr (u : ComplexHMinus1Omega) : ‖u‖ = ‖u.repr‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

@[simp]
theorem inner_eq_inner_repr (u v : ComplexHMinus1Omega) :
    ⟪u, v⟫_ℂ = ⟪u.repr, v.repr⟫_ℂ := rfl

/-- `n`-th sine Fourier coefficient `b_n = (n π) u.repr n` of `u ∈ H^{-1}(Ω; ℂ)`. -/
def coeff (u : ComplexHMinus1Omega) (n : ℕ+) : ℂ :=
  (((n : ℝ) * Real.pi : ℝ) : ℂ) * u.repr n

theorem norm_sq_eq_tsum (u : ComplexHMinus1Omega) :
    ‖u‖ ^ 2 = ∑' n : ℕ+, ‖u.coeff n‖ ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) := by
  rw [norm_eq_norm_repr]
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u.repr
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun n => ?_
  have hnpi_pos : 0 < (n : ℝ) * Real.pi :=
    mul_pos (Nat.cast_pos.mpr n.pos) Real.pi_pos
  have hnpi_sq_ne : (n : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
  rw [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnpi_pos.le, mul_pow]
  have hsq : ((n : ℝ) * Real.pi) ^ 2 = (n : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  rw [hsq, mul_div_cancel_left₀ _ hnpi_sq_ne]

end ComplexHMinus1Omega

/-- Construct an element of `ℓ²(ℕ+; ℂ)` from a square-summable coefficient sequence. -/
def mkLp2 (f : ℕ+ → ℂ) (hf : Memℓp f 2) : lp (fun _ : ℕ+ => ℂ) 2 := ⟨f, hf⟩

@[simp]
theorem mkLp2_apply (f : ℕ+ → ℂ) (hf : Memℓp f 2) (n : ℕ+) : mkLp2 f hf n = f n := rfl

/-- Canonical continuous embedding `L²(Ω; ℂ) →L[ℂ] H^{-1}(Ω; ℂ)` dividing the `n`-th sine
Fourier coefficient by `n π`. -/
def complexL2ToHMinus1 : ComplexL2Omega →L[ℂ] ComplexHMinus1Omega := by
  have hmem : ∀ v : ComplexL2Omega,
      Memℓp (fun n : ℕ+ => (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n) 2 := by
    intro v
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hv := (lp.memℓp (sineBasisC.repr v)).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hv
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hv
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hge : 1 ≤ |(n : ℝ) * Real.pi| := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      rw [abs_of_pos (mul_pos (Nat.cast_pos.mpr n.pos) Real.pi_pos)]
      nlinarith
    have hinv_le : |(n : ℝ) * Real.pi|⁻¹ ^ 2 ≤ 1 := by
      have h1 : |(n : ℝ) * Real.pi|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      nlinarith [inv_nonneg.mpr (abs_nonneg ((n : ℝ) * Real.pi))]
    exact mul_le_of_le_one_left (sq_nonneg _) hinv_le
  refine LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨mkLp2 (fun n : ℕ+ => (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n) (hmem v)⟩
      map_add' := fun u v => by
        ext n
        change (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr (u + v) n =
          (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr u n +
            (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n
        rw [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c v => by
        ext n
        change (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr (c • v) n =
          c * ((((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n)
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    1 (fun v => by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ComplexHMinus1Omega.norm_eq_norm_repr]
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (mkLp2 (fun n : ℕ+ => (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n) (hmem v))
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (sineBasisC.repr v)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mkLp2_apply] at h1 h2
      rw [← sineBasisC.repr.norm_map, h1, h2]
      have hs1 : Summable (fun n : ℕ+ =>
          ‖(((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n‖ ^ 2) := by
        have h := (hmem v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hs2 : Summable (fun n : ℕ+ => ‖sineBasisC.repr v n‖ ^ 2) := by
        have h := (lp.memℓp (sineBasisC.repr v)).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
      refine hs1.tsum_le_tsum (fun n => ?_) hs2
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hge : 1 ≤ |(n : ℝ) * Real.pi| := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        rw [abs_of_pos (mul_pos (Nat.cast_pos.mpr n.pos) Real.pi_pos)]
        nlinarith
      have hinv_le : |(n : ℝ) * Real.pi|⁻¹ ^ 2 ≤ 1 := by
        have h1' : |(n : ℝ) * Real.pi|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
        nlinarith [inv_nonneg.mpr (abs_nonneg ((n : ℝ) * Real.pi))]
      exact mul_le_of_le_one_left (sq_nonneg _) hinv_le)

@[simp]
theorem complexL2ToHMinus1_coeff (v : ComplexL2Omega) (n : ℕ+) :
    (complexL2ToHMinus1 v).coeff n = sineBasisC.repr v n := by
  have hnpi : (((n : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr n.ne_zero) Real.pi_ne_zero)
  change (((n : ℝ) * Real.pi : ℝ) : ℂ) *
      ((((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * sineBasisC.repr v n) = sineBasisC.repr v n
  rw [← mul_assoc, mul_inv_cancel₀ hnpi, one_mul]

/-- Product observability state space `L²(Ω; ℂ) × H^{-1}(Ω; ℂ)` (Eq. (4.22)). -/
@[ext]
structure ObservabilityState where
  /-- Initial displacement `Φ⁰ ∈ L²(Ω; ℂ)`. -/
  disp : ComplexL2Omega
  /-- Initial velocity `Φ¹ ∈ H^{-1}(Ω; ℂ)`. -/
  vel : ComplexHMinus1Omega

namespace ObservabilityState

/-- Componentwise `AddCommGroup` structure on `ObservabilityState`. -/
@[instance_reducible]
def preAddCommGroup : AddCommGroup ObservabilityState where
  add x y := ⟨x.disp + y.disp, x.vel + y.vel⟩
  add_assoc x y z :=
    ObservabilityState.ext (add_assoc x.disp y.disp z.disp) (add_assoc x.vel y.vel z.vel)
  zero := ⟨0, 0⟩
  zero_add x := ObservabilityState.ext (zero_add x.disp) (zero_add x.vel)
  add_zero x := ObservabilityState.ext (add_zero x.disp) (add_zero x.vel)
  nsmul n x := ⟨n • x.disp, n • x.vel⟩
  nsmul_zero x := ObservabilityState.ext (zero_nsmul x.disp) (zero_nsmul x.vel)
  nsmul_succ n x := ObservabilityState.ext (succ_nsmul x.disp n) (succ_nsmul x.vel n)
  neg x := ⟨-x.disp, -x.vel⟩
  zsmul n x := ⟨n • x.disp, n • x.vel⟩
  zsmul_zero' x := ObservabilityState.ext (zero_zsmul x.disp) (zero_zsmul x.vel)
  zsmul_succ' n x :=
    ObservabilityState.ext (SubNegMonoid.zsmul_succ' n x.disp) (SubNegMonoid.zsmul_succ' n x.vel)
  zsmul_neg' n x :=
    ObservabilityState.ext (SubNegMonoid.zsmul_neg' n x.disp) (SubNegMonoid.zsmul_neg' n x.vel)
  neg_add_cancel x := ObservabilityState.ext (neg_add_cancel x.disp) (neg_add_cancel x.vel)
  add_comm x y := ObservabilityState.ext (add_comm x.disp y.disp) (add_comm x.vel y.vel)

attribute [local instance] preAddCommGroup

/-- Componentwise `ℂ`-`Module` structure on `ObservabilityState`. -/
@[instance_reducible]
def preModule : Module ℂ ObservabilityState where
  smul c x := ⟨c • x.disp, c • x.vel⟩
  one_smul x := ObservabilityState.ext (one_smul ℂ x.disp) (one_smul ℂ x.vel)
  mul_smul c d x := ObservabilityState.ext (mul_smul c d x.disp) (mul_smul c d x.vel)
  smul_zero c := ObservabilityState.ext (smul_zero c) (smul_zero c)
  smul_add c x y :=
    ObservabilityState.ext (smul_add c x.disp y.disp) (smul_add c x.vel y.vel)
  add_smul c d x :=
    ObservabilityState.ext (add_smul c d x.disp) (add_smul c d x.vel)
  zero_smul x := ObservabilityState.ext (zero_smul ℂ x.disp) (zero_smul ℂ x.vel)

attribute [local instance] preModule

/-- `InnerProductSpace.Core ℂ ObservabilityState` on `L²(Ω; ℂ) × H^{-1}(Ω; ℂ)`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ ObservabilityState where
  inner x y := ⟪x.disp, y.disp⟫_ℂ + ⟪x.vel, y.vel⟫_ℂ
  conj_inner_symm x y := by simp
  re_inner_nonneg x := by
    change 0 ≤ (⟪x.disp, x.disp⟫_ℂ + ⟪x.vel, x.vel⟫_ℂ).re
    rw [Complex.add_re]
    change 0 ≤ RCLike.re ⟪x.disp, x.disp⟫_ℂ + RCLike.re ⟪x.vel, x.vel⟫_ℂ
    exact add_nonneg (inner_self_nonneg (𝕜 := ℂ)) (inner_self_nonneg (𝕜 := ℂ))
  add_left x y z := by
    change ⟪x.disp + y.disp, z.disp⟫_ℂ + ⟪x.vel + y.vel, z.vel⟫_ℂ = _
    simp only [inner_add_left]; ring
  smul_left x y c := by
    change ⟪c • x.disp, y.disp⟫_ℂ + ⟪c • x.vel, y.vel⟫_ℂ = _
    simp only [inner_smul_left]; ring
  definite x h := by
    have hre : RCLike.re ⟪x.disp, x.disp⟫_ℂ + RCLike.re ⟪x.vel, x.vel⟫_ℂ = 0 := by
      simpa [Complex.add_re] using congrArg Complex.re h
    have h1 := inner_self_nonneg (𝕜 := ℂ) (x := x.disp)
    have h2 := inner_self_nonneg (𝕜 := ℂ) (x := x.vel)
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at h1 h2
    exact ObservabilityState.ext
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

instance instNormedAddCommGroup : NormedAddCommGroup ObservabilityState :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance instInnerProductSpace : InnerProductSpace ℂ ObservabilityState :=
  InnerProductSpace.ofCore core.toCore

@[simp]
theorem inner_apply (x y : ObservabilityState) :
    ⟪x, y⟫_ℂ = ⟪x.disp, y.disp⟫_ℂ + ⟪x.vel, y.vel⟫_ℂ := rfl

theorem norm_sq_eq (x : ObservabilityState) : ‖x‖ ^ 2 = ‖x.disp‖ ^ 2 + ‖x.vel‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_apply, map_add,
    inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Parseval series expansion of `‖(Φ⁰, Φ¹)‖_{L²(Ω) × H^{-1}(Ω)}²`. -/
theorem norm_sq_eq_tsum (x : ObservabilityState) :
    ‖x‖ ^ 2 = ∑' n : ℕ+,
      (‖sineBasisC.repr x.disp n‖ ^ 2 +
        ‖x.vel.coeff n‖ ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2)) := by
  rw [norm_sq_eq, ← sineBasisC.repr.norm_map, x.vel.norm_sq_eq_tsum]
  have hd := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (sineBasisC.repr x.disp)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hd
  rw [hd]
  have hs1 : Summable (fun n : ℕ+ => ‖sineBasisC.repr x.disp n‖ ^ 2) := by
    have h := (lp.memℓp (sineBasisC.repr x.disp)).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hs2 : Summable (fun n : ℕ+ => ‖x.vel.coeff n‖ ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2)) := by
    have h := (lp.memℓp x.vel.repr).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    refine h.congr fun n => ?_
    have hnpi_pos : 0 < (n : ℝ) * Real.pi :=
      mul_pos (Nat.cast_pos.mpr n.pos) Real.pi_pos
    have hnpi_sq_ne : (n : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
    rw [ComplexHMinus1Omega.coeff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hnpi_pos.le, mul_pow]
    have hsq : ((n : ℝ) * Real.pi) ^ 2 = (n : ℝ) ^ 2 * Real.pi ^ 2 := by ring
    rw [hsq, mul_div_cancel_left₀ _ hnpi_sq_ne]
  exact (hs1.tsum_add hs2).symm

end ObservabilityState

/-! ### Homogeneous wave solution (4.20) and velocity trace `Φ_t(·, τ)` -/

/-- Fourier solution `Φ(t) = ∑_{n=1}^∞ (a_n cos(n π t) + (b_n / (n π)) sin(n π t)) s_n ∈ L²(Ω)`
of the homogeneous Dirichlet wave problem (4.20) for `(Φ⁰, Φ¹) ∈ L²(Ω) × H^{-1}(Ω)`. -/
def homWaveDispAt (t : ℝ) (Φ : ObservabilityState) : ComplexL2Omega :=
  sineBasisC.repr.symm
    (mkLp2 (fun n : ℕ+ =>
        (Real.cos ((n : ℝ) * Real.pi * t) : ℂ) * sineBasisC.repr Φ.disp n +
          (Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * Φ.vel.repr n)
      (memℓp_gen (by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hs1 : Summable (fun n : ℕ+ => 2 * ‖sineBasisC.repr Φ.disp n‖ ^ 2) := by
          have h := (lp.memℓp (sineBasisC.repr Φ.disp)).summable
            (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h.mul_left 2
        have hs2 : Summable (fun n : ℕ+ => 2 * ‖Φ.vel.repr n‖ ^ 2) := by
          have h := (lp.memℓp Φ.vel.repr).summable
            (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h.mul_left 2
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hs1.add hs2)
        have htri := norm_add_le
          ((Real.cos ((n : ℝ) * Real.pi * t) : ℂ) * sineBasisC.repr Φ.disp n)
          ((Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * Φ.vel.repr n)
        have hc : ‖(Real.cos ((n : ℝ) * Real.pi * t) : ℂ) * sineBasisC.repr Φ.disp n‖ ≤
            ‖sineBasisC.repr Φ.disp n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
        have hs : ‖(Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * Φ.vel.repr n‖ ≤
            ‖Φ.vel.repr n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
        have hsq : ‖(Real.cos ((n : ℝ) * Real.pi * t) : ℂ) * sineBasisC.repr Φ.disp n +
            (Real.sin ((n : ℝ) * Real.pi * t) : ℂ) * Φ.vel.repr n‖ ^ 2 ≤
            (‖sineBasisC.repr Φ.disp n‖ + ‖Φ.vel.repr n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hc hs)) 2
        nlinarith [sq_nonneg (‖sineBasisC.repr Φ.disp n‖ - ‖Φ.vel.repr n‖)])))

/-- Complexified value embedding `H^1_0(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)` sending `e_n ↦ (n π)⁻¹ s_n`. -/
def complexH10ToL2 : ComplexH10 →L[ℂ] ComplexL2Omega := by
  have hmem : ∀ u : ComplexH10,
      Memℓp (fun n : ℕ+ => (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * dirichletBasisC.repr u n) 2 := by
    intro u
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hu := (lp.memℓp (dirichletBasisC.repr u)).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hu
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hge : 1 ≤ |(n : ℝ) * Real.pi| := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      rw [abs_of_pos (mul_pos (Nat.cast_pos.mpr n.pos) Real.pi_pos)]
      nlinarith
    have hinv_le : |(n : ℝ) * Real.pi|⁻¹ ^ 2 ≤ 1 := by
      have h1 : |(n : ℝ) * Real.pi|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      nlinarith [inv_nonneg.mpr (abs_nonneg ((n : ℝ) * Real.pi))]
    exact mul_le_of_le_one_left (sq_nonneg _) hinv_le
  refine LinearMap.mkContinuous
    { toFun := fun u =>
        sineBasisC.repr.symm
          (mkLp2 (fun n : ℕ+ => (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * dirichletBasisC.repr u n)
            (hmem u))
      map_add' := fun u v => by
        apply sineBasisC.repr.injective
        ext n
        simp only [LinearIsometryEquiv.apply_symm_apply, mkLp2_apply, map_add, lp.coeFn_add,
          Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply sineBasisC.repr.injective
        ext n
        simp only [LinearIsometryEquiv.apply_symm_apply, mkLp2_apply, map_smul, lp.coeFn_smul,
          Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
    1 (fun u => by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← sineBasisC.repr.norm_map, ← dirichletBasisC.repr.norm_map,
        LinearIsometryEquiv.apply_symm_apply]
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (mkLp2 (fun n : ℕ+ => (((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * dirichletBasisC.repr u n)
          (hmem u))
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (dirichletBasisC.repr u)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mkLp2_apply] at h1 h2
      rw [h1, h2]
      have hs1 : Summable (fun n : ℕ+ =>
          ‖(((n : ℝ) * Real.pi : ℝ) : ℂ)⁻¹ * dirichletBasisC.repr u n‖ ^ 2) := by
        have h := (hmem u).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hs2 : Summable (fun n : ℕ+ => ‖dirichletBasisC.repr u n‖ ^ 2) := by
        have h := (lp.memℓp (dirichletBasisC.repr u)).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
      refine hs1.tsum_le_tsum (fun n => ?_) hs2
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hge : 1 ≤ |(n : ℝ) * Real.pi| := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        rw [abs_of_pos (mul_pos (Nat.cast_pos.mpr n.pos) Real.pi_pos)]
        nlinarith
      have hinv_le : |(n : ℝ) * Real.pi|⁻¹ ^ 2 ≤ 1 := by
        have h1' : |(n : ℝ) * Real.pi|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
        nlinarith [inv_nonneg.mpr (abs_nonneg ((n : ℝ) * Real.pi))]
      exact mul_le_of_le_one_left (sq_nonneg _) hinv_le)

/-- Bounded velocity-trace operator `Φ_t(·, τ) : ℋ →L[ℂ] L²(Ω; ℂ)` at time `τ`:
`Φ_t(·, τ) = ∑_{n=1}^∞ (-(n π) a_n sin(n π τ) + b_n cos(n π τ)) s_n`
where `a_n = (n π)⁻¹ ⟪Φ⁰, e_n⟫_{H^1_0}` and `b_n = ⟪Φ¹, s_n⟫_{L²}`. -/
def homWaveVelOp (τ : ℝ) : WaveEnergySpace →L[ℂ] ComplexL2Omega := by
  have hmem : ∀ ψ : WaveEnergySpace,
      Memℓp (fun n : ℕ+ =>
          (-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n +
            ((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n) 2 := by
    intro ψ
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hs1 : Summable (fun n : ℕ+ => 2 * ‖dirichletBasisC.repr ψ.disp n‖ ^ 2) := by
      have h := (lp.memℓp (dirichletBasisC.repr ψ.disp)).summable
        (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h.mul_left 2
    have hs2 : Summable (fun n : ℕ+ => 2 * ‖sineBasisC.repr ψ.vel n‖ ^ 2) := by
      have h := (lp.memℓp (sineBasisC.repr ψ.vel)).summable
        (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h.mul_left 2
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hs1.add hs2)
    have htri := norm_add_le
      ((-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n)
      (((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n)
    have hc1 : ‖(-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) *
        dirichletBasisC.repr ψ.disp n‖ ≤ ‖dirichletBasisC.repr ψ.disp n‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have hc2 : ‖((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) *
        sineBasisC.repr ψ.vel n‖ ≤ ‖sineBasisC.repr ψ.vel n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hsq : ‖(-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n +
        ((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n‖ ^ 2 ≤
        (‖dirichletBasisC.repr ψ.disp n‖ + ‖sineBasisC.repr ψ.vel n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hc1 hc2)) 2
    nlinarith [sq_nonneg (‖dirichletBasisC.repr ψ.disp n‖ - ‖sineBasisC.repr ψ.vel n‖)]
  refine LinearMap.mkContinuous
    { toFun := fun ψ =>
        sineBasisC.repr.symm
          (mkLp2 (fun n : ℕ+ =>
              (-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n +
                ((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n)
            (hmem ψ))
      map_add' := fun ψ₁ ψ₂ => by
        apply sineBasisC.repr.injective
        ext n
        rw [map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply, mkLp2_apply, mkLp2_apply, mkLp2_apply]
        have hd : dirichletBasisC.repr (ψ₁ + ψ₂).disp n =
            dirichletBasisC.repr ψ₁.disp n + dirichletBasisC.repr ψ₂.disp n := by
          change dirichletBasisC.repr (ψ₁.disp + ψ₂.disp) n = _
          rw [map_add, lp.coeFn_add, Pi.add_apply]
        have hv : sineBasisC.repr (ψ₁ + ψ₂).vel n =
            sineBasisC.repr ψ₁.vel n + sineBasisC.repr ψ₂.vel n := by
          change sineBasisC.repr (ψ₁.vel + ψ₂.vel) n = _
          rw [map_add, lp.coeFn_add, Pi.add_apply]
        rw [hd, hv]
        ring
      map_smul' := fun c ψ => by
        apply sineBasisC.repr.injective
        ext n
        rw [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          mkLp2_apply, mkLp2_apply]
        have hd : dirichletBasisC.repr (c • ψ).disp n = c * dirichletBasisC.repr ψ.disp n := by
          change dirichletBasisC.repr (c • ψ.disp) n = _
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have hv : sineBasisC.repr (c • ψ).vel n = c * sineBasisC.repr ψ.vel n := by
          change sineBasisC.repr (c • ψ.vel) n = _
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [hd, hv]
        ring }
    2 (fun ψ => by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        ← sineBasisC.repr.norm_map, WaveEnergySpace.norm_sq_eq,
        ← dirichletBasisC.repr.norm_map, ← sineBasisC.repr.norm_map,
        LinearIsometryEquiv.apply_symm_apply]
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (mkLp2 (fun n : ℕ+ =>
            (-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n +
              ((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n)
          (hmem ψ))
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (dirichletBasisC.repr ψ.disp)
      have h3 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (sineBasisC.repr ψ.vel)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mkLp2_apply] at h1 h2 h3
      rw [h1, h2, h3]
      have hs1 : Summable (fun n : ℕ+ =>
          ‖(-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n +
            ((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n‖ ^ 2) := by
        have h := (hmem ψ).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
      have hs2 : Summable (fun n : ℕ+ => 2 * ‖dirichletBasisC.repr ψ.disp n‖ ^ 2) := by
        have h := (lp.memℓp (dirichletBasisC.repr ψ.disp)).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h.mul_left 2
      have hs3 : Summable (fun n : ℕ+ => 2 * ‖sineBasisC.repr ψ.vel n‖ ^ 2) := by
        have h := (lp.memℓp (sineBasisC.repr ψ.vel)).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h.mul_left 2
      have hmul_sum : (2 : ℝ) ^ 2 *
          ((∑' n : ℕ+, ‖dirichletBasisC.repr ψ.disp n‖ ^ 2) +
            ∑' n : ℕ+, ‖sineBasisC.repr ψ.vel n‖ ^ 2) =
          ∑' n : ℕ+, (2 * ‖dirichletBasisC.repr ψ.disp n‖ ^ 2 +
            2 * ‖sineBasisC.repr ψ.vel n‖ ^ 2) * 2 := by
        rw [(hs2.add hs3).tsum_mul_right, hs2.tsum_add hs3, tsum_mul_left, tsum_mul_left]
        ring
      rw [hmul_sum]
      refine hs1.tsum_le_tsum (fun n => ?_) ((hs2.add hs3).mul_right 2)
      have htri := norm_add_le
        ((-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n)
        (((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n)
      have hc1 : ‖(-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) *
          dirichletBasisC.repr ψ.disp n‖ ≤ ‖dirichletBasisC.repr ψ.disp n‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      have hc2 : ‖((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) *
          sineBasisC.repr ψ.vel n‖ ≤ ‖sineBasisC.repr ψ.vel n‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      have hsq : ‖(-((Real.sin ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ)) * dirichletBasisC.repr ψ.disp n +
          ((Real.cos ((n : ℝ) * Real.pi * τ) : ℝ) : ℂ) * sineBasisC.repr ψ.vel n‖ ^ 2 ≤
          (‖dirichletBasisC.repr ψ.disp n‖ + ‖sineBasisC.repr ψ.vel n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hc1 hc2)) 2
      nlinarith [sq_nonneg (‖dirichletBasisC.repr ψ.disp n‖ - ‖sineBasisC.repr ψ.vel n‖)])

/-- Trigonometric phase-amplitude representation (Section 4, Case 1, lines 663–666):
for any real `α, β`, there exists a phase shift `y : ℝ` such that for all `θ : ℝ`,
`(-α sin θ + β cos θ)² = (α² + β²) sin²(θ + y)`. -/
theorem phase_amplitude_sq_identity (α β : ℝ) :
    ∃ y : ℝ, ∀ θ : ℝ,
      (-α * Real.sin θ + β * Real.cos θ) ^ 2 =
        (α ^ 2 + β ^ 2) * Real.sin (θ + y) ^ 2 := by
  by_cases h0 : α = 0 ∧ β = 0
  · refine ⟨0, fun θ => ?_⟩
    obtain ⟨rfl, rfl⟩ := h0
    simp
  · have hpos : 0 < α ^ 2 + β ^ 2 := by
      rcases not_and_or.mp h0 with ha | hb
      · linarith [sq_pos_of_ne_zero ha, sq_nonneg β]
      · linarith [sq_nonneg α, sq_pos_of_ne_zero hb]
    let r : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hpos.le
    have habs_le : |-α / r| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos hr_pos, div_le_one hr_pos]
      have hsq_le : |α| ^ 2 ≤ r ^ 2 := by
        rw [sq_abs, hr_sq]
        linarith [sq_nonneg β]
      nlinarith [abs_nonneg α]
    have hcos_bounds := abs_le.mp habs_le
    let φ : ℝ := Real.arccos (-α / r)
    have hcos_φ : Real.cos φ = -α / r := Real.cos_arccos hcos_bounds.1 hcos_bounds.2
    have hsin_φ : Real.sin φ = |β| / r := by
      rw [Real.sin_arccos]
      have h1sub : 1 - (-α / r) ^ 2 = β ^ 2 / r ^ 2 := by
        have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
        field_simp [hr2_ne]
        linarith [hr_sq]
      rw [h1sub, Real.sqrt_div (sq_nonneg β), Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le]
    let y : ℝ := if 0 ≤ β then φ else -φ
    have hcos_y : Real.cos y = -α / r := by
      dsimp only [y]
      split_ifs
      · exact hcos_φ
      · rw [Real.cos_neg]; exact hcos_φ
    have hsin_y : Real.sin y = β / r := by
      dsimp only [y]
      split_ifs with hβ
      · rw [hsin_φ, abs_of_nonneg hβ]
      · have hβ_neg : β < 0 := by linarith
        rw [Real.sin_neg, hsin_φ, abs_of_neg hβ_neg]
        ring
    refine ⟨y, fun θ => ?_⟩
    rw [Real.sin_add, hsin_y, hcos_y]
    have hlin : Real.sin θ * (-α / r) + Real.cos θ * (β / r) =
        (-α * Real.sin θ + β * Real.cos θ) / r := by
      field_simp [hr_ne]
    rw [hlin, div_pow, hr_sq, mul_div_cancel₀ _ hpos.ne']

/-! ### Backward problem (4.21), HUM operator `Λ`, and semi-norm `‖·‖_F` -/

/-- Subdomain velocity observation operator `ψ ↦ 1_ω Φ_t(·, τ) : ℋ →L[ℂ] L²(ω; ℂ)`. -/
def homWaveVelSubdomainOp (τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    WaveEnergySpace →L[ℂ] SubdomainL2 ω :=
  (subdomainRestrictOp hω_sub hω_meas).comp (homWaveVelOp τ)

/-- Hilbert Uniqueness Method (HUM) operator `Λ : ℋ →L[ℂ] ℋ` (Eq. (4.21), line 648),
`Λ = (1_ω Φ_t(·, τ))* ∘ (1_ω Φ_t(·, τ))`. -/
def humOperator (τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    WaveEnergySpace →L[ℂ] WaveEnergySpace :=
  (homWaveVelSubdomainOp τ hω_sub hω_meas).adjoint.comp (homWaveVelSubdomainOp τ hω_sub hω_meas)

/-- HUM duality identity (Eq. (4.21), line 649):
`⟪Λ(Φ⁰, Φ¹), (Φ⁰, Φ¹)⟫_ℋ = ‖1_ω Φ_t(·, τ)‖_{L²(ω)}²`. -/
theorem inner_humOperator_self (τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (ψ : WaveEnergySpace) :
    ⟪humOperator τ hω_sub hω_meas ψ, ψ⟫_ℂ =
      ((‖homWaveVelSubdomainOp τ hω_sub hω_meas ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [humOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- HUM semi-norm `‖{Φ⁰, Φ¹}‖_F := T^{1/2} ‖1_ω Φ_t(·, τ)‖_{L²(ω)}` (line 651). -/
def humSemiNorm (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (ψ : WaveEnergySpace) : ℝ :=
  Real.sqrt T * ‖homWaveVelSubdomainOp τ hω_sub hω_meas ψ‖

theorem humSemiNorm_sq {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (ψ : WaveEnergySpace) :
    humSemiNorm T τ hω_sub hω_meas ψ ^ 2 =
      T * ‖homWaveVelSubdomainOp τ hω_sub hω_meas ψ‖ ^ 2 := by
  rw [humSemiNorm, mul_pow, Real.sq_sqrt hT]

/-! ### Case 1 (`ω = Ω`, `τ = 2`): Unrestricted failure & diagonal observability (Eq. (4.22)) -/

/-- Velocity trace `Φ_t(·, m) ∈ L²(Ω; ℂ)` at an integer time `τ = m : ℤ` for any
`(Φ⁰, Φ¹) ∈ L²(Ω; ℂ) × L²(Ω; ℂ)`:
`Φ_t(·, m) = ∑_{n=1}^∞ cos(n π m) b_n s_n`. -/
def homWaveVelAtInt (m : ℤ) (Φ₁ : ComplexL2Omega) : ComplexL2Omega :=
  sineBasisC.repr.symm
    (mkLp2 (fun n : ℕ+ => ((Real.cos ((n : ℝ) * Real.pi * (m : ℝ)) : ℝ) : ℂ) * sineBasisC.repr Φ₁ n)
      (memℓp_gen (by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have h := (lp.memℓp (sineBasisC.repr Φ₁)).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) h
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have hc : |Real.cos ((n : ℝ) * Real.pi * (m : ℝ))| ^ 2 ≤ 1 := by
          have h1 := Real.abs_cos_le_one ((n : ℝ) * Real.pi * (m : ℝ))
          nlinarith [abs_nonneg (Real.cos ((n : ℝ) * Real.pi * (m : ℝ)))]
        exact mul_le_of_le_one_left (sq_nonneg _) hc)))

/-- At any integer time `m : ℤ`, `‖Φ_t(·, m)‖_{L²(Ω)}² = ‖Φ¹‖_{L²(Ω)}²`. -/
theorem norm_sq_homWaveVelAtInt (m : ℤ) (Φ₁ : ComplexL2Omega) :
    ‖homWaveVelAtInt m Φ₁‖ ^ 2 = ‖Φ₁‖ ^ 2 := by
  rw [← sineBasisC.repr.norm_map, ← sineBasisC.repr.norm_map]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (sineBasisC.repr (homWaveVelAtInt m Φ₁))
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (sineBasisC.repr Φ₁)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  refine tsum_congr fun n => ?_
  have hcoeff : sineBasisC.repr (homWaveVelAtInt m Φ₁) n =
      ((Real.cos ((n : ℝ) * Real.pi * (m : ℝ)) : ℝ) : ℂ) * sineBasisC.repr Φ₁ n := by
    unfold homWaveVelAtInt
    simp only [LinearIsometryEquiv.apply_symm_apply, mkLp2_apply]
  rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have harg : (n : ℝ) * Real.pi * (m : ℝ) = (((n : ℤ) * m : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- **Section 4, Case 1 (Counterexample to unrestricted observability at `τ = 2`, lines 692–697)**:
Taking `Φ⁰ = s_1` (`sin(π x)`) and `Φ¹ = 0` at `τ = 2`, we have `Φ_t(·, 2) = 0` whereas
`‖(Φ⁰, Φ¹)‖_{L²(Ω) × H^{-1}(Ω)}² = 1 > 0`.
Thus (4.22) fails without restricting `(Φ⁰, Φ¹)`. -/
theorem not_unrestricted_impulse_observability :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ Φ₀ Φ₁ : ComplexL2Omega,
      c * ‖(⟨Φ₀, complexL2ToHMinus1 Φ₁⟩ : ObservabilityState)‖ ^ 2 ≤
        ‖homWaveVelAtInt 2 Φ₁‖ ^ 2 := by
  rintro ⟨c, hc_pos, hobs⟩
  have h := hobs (sineL2C 1) 0
  have hvel0 : homWaveVelAtInt 2 0 = 0 := by
    apply sineBasisC.repr.injective
    ext n
    simp [homWaveVelAtInt]
  rw [hvel0, norm_zero, zero_pow two_ne_zero, ObservabilityState.norm_sq_eq, map_zero, norm_zero,
    zero_pow two_ne_zero, add_zero, orthonormal_sineL2C.norm_eq_one 1, one_pow, mul_one] at h
  linarith

/-- **Section 4, Case 1 (Eq. (4.22) — Diagonal initial data `b_n = a_n`)**:
For `ω = Ω`, `τ = 2` (and more generally any integer `τ = m : ℤ`), and any diagonal initial data
`Φ¹ = Φ⁰ ∈ L²(Ω; ℂ)` (`b_n = a_n` for all `n ≥ 1`), the impulse observability inequality holds
with explicit constant `c = 1 / 2`:
`‖Φ_t(·, m)‖_{L²(Ω)}² ≥ (1 / 2) ‖(Φ⁰, Φ⁰)‖_{L²(Ω) × H^{-1}(Ω)}²`. -/
theorem theorem_4_1_diagonal_impulse_observability (m : ℤ) (Φ₀ : ComplexL2Omega) :
    (1 / 2 : ℝ) * ‖(⟨Φ₀, complexL2ToHMinus1 Φ₀⟩ : ObservabilityState)‖ ^ 2 ≤
      ‖homWaveVelAtInt m Φ₀‖ ^ 2 := by
  rw [norm_sq_homWaveVelAtInt, ObservabilityState.norm_sq_eq,
    ComplexHMinus1Omega.norm_sq_eq_tsum, ← sineBasisC.repr.norm_map]
  have hd := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (sineBasisC.repr Φ₀)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, complexL2ToHMinus1_coeff] at hd ⊢
  rw [hd]
  have hs : Summable (fun n : ℕ+ => ‖sineBasisC.repr Φ₀ n‖ ^ 2) := by
    have h := (lp.memℓp (sineBasisC.repr Φ₀)).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hs_div : Summable (fun n : ℕ+ =>
      ‖sineBasisC.repr Φ₀ n‖ ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
      nlinarith
    have hpi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by
      have h2 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    exact div_le_self (sq_nonneg _) (by nlinarith)
  rw [← hs.tsum_add hs_div, ← (hs.add hs_div).tsum_mul_left]
  refine ((hs.add hs_div).mul_left (1 / 2)).tsum_le_tsum (fun n => ?_) hs
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
    nlinarith
  have hpi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by
    have h2 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hdiv_le : ‖sineBasisC.repr Φ₀ n‖ ^ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) ≤
      ‖sineBasisC.repr Φ₀ n‖ ^ 2 :=
    div_le_self (sq_nonneg _) (by nlinarith)
  linarith

/-! ### Case 2 (`ω = (0, 1/2)`): Finite-mode observability quotient (4.25) -/

/-- Finite-mode velocity trace `Φ^N_t(x, t₁)` (Eq. (4.25), lines 720–726) for `N`-mode
sine coefficients `a, b : Fin N → ℝ`. -/
def modalHomWaveVelFun (N : ℕ) (a b : Fin N → ℝ) (t₁ x : ℝ) : ℝ :=
  ∑ k : Fin N,
    (-(((k.1 + 1 : ℕ) : ℝ) * Real.pi) * a k *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t₁) +
      b k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t₁)) *
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x)

/-- Squared `L²(Ω) × H^{-1}(Ω)` norm `(1/2) ∑_{n=1}^N (a_n² + b_n² / (n² π²))` of the `N`-mode
initial state `(Φ^0_N, Φ^1_N)` (Eq. (4.25)). -/
def modalObsNormSq (N : ℕ) (a b : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin N,
    (a k ^ 2 + b k ^ 2 / (((k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2))

/-- Finite-mode observability Rayleigh quotient (Eq. (4.25), line 726):
`(∫_ω |Φ^N_t(x, t₁)|² dx) / ‖{Φ^0_N, Φ^1_N}‖_{L²(Ω) × H^{-1}(Ω)}²`. -/
def modalObservabilityQuotient (N : ℕ) (a b : Fin N → ℝ) (ω : Set ℝ) (t₁ : ℝ) : ℝ :=
  (∫ x in ω, modalHomWaveVelFun N a b t₁ x ^ 2) / modalObsNormSq N a b

/-- Exact evaluation of the `N = 1` observability quotient (4.25) on `ω = (0, 1/2)` at
`t₁ = 2` for diagonal mode `a_1 = b_1 = c ≠ 0`, yielding `(1 / 2) / (1 + π⁻²)`. -/
theorem modalObservabilityQuotient_one_half_interval {c : ℝ} (hc : c ≠ 0) :
    modalObservabilityQuotient 1 (fun _ => c) (fun _ => c) (Set.Ioo 0 (1 / 2)) 2 =
      (1 / 2 : ℝ) / (1 + (Real.pi ^ 2)⁻¹) := by
  unfold modalObservabilityQuotient modalHomWaveVelFun modalObsNormSq
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.cast_one, one_mul, one_pow]
  have hsin2 : Real.sin (Real.pi * 2) = 0 := by
    simpa [mul_comm] using Real.sin_nat_mul_pi 2
  have hcos2 : Real.cos (Real.pi * 2) = 1 := by
    simpa [mul_comm] using Real.cos_nat_mul_pi 2
  simp only [hsin2, hcos2, mul_zero, zero_add, mul_one]
  have hint : ∫ x in Set.Ioo (0 : ℝ) (1 / 2), (c * Real.sin (Real.pi * x)) ^ 2 =
      c ^ 2 / 4 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hid : ∀ x : ℝ, (c * Real.sin (Real.pi * x)) ^ 2 =
        (c ^ 2 / 2) * (1 - Real.cos (2 * Real.pi * x)) := by
      intro x
      have hcos2x := Real.cos_two_mul (Real.pi * x)
      have hsq := Real.sin_sq_add_cos_sq (Real.pi * x)
      have harg : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
      rw [harg] at hcos2x
      nlinarith
    simp_rw [hid]
    have hcos_intble :
        IntervalIntegrable (fun x : ℝ => Real.cos (2 * Real.pi * x)) volume 0 (1 / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (1 / 2)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hcos_intble]
    have hcos_int : ∫ x in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * x) = 0 := by
      have h := integral_cos_int_mul_pi_interval (m := 2) (by decide) 0 (1 / 2)
      simp only [Int.cast_ofNat, mul_zero, Real.sin_zero, sub_zero] at h
      have harg : (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [harg, Real.sin_pi, zero_div] at h
      exact h
    rw [hcos_int, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  rw [hint]
  have hc_sq_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hden_eq : (1 / 2 : ℝ) * (c ^ 2 + c ^ 2 / Real.pi ^ 2) =
      (c ^ 2 / 2) * (1 + (Real.pi ^ 2)⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  rw [hden_eq]
  field_simp [hc_sq_ne]
  norm_num

end Papers.arxiv_2106_02868

end
