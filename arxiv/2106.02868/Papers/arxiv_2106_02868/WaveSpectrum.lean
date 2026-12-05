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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2106_02868.WaveGroup
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.Closed

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Decomposition, Unitary Wave Group, and Skew-Adjoint Generator

Formalizes the orthonormal eigenbasis $(\phi_n)_{n \in \mathbb{Z}^*}$ of the energy space
$\mathcal{H} = H^1_0(\Omega) \times L^2(\Omega)$ corresponding to the raw eigenfunctions
$\Phi^n = (\sin(n\pi x), i n \pi \sin(n\pi x))^\top$ (`\eqref{fi}` and Lemma 3.1),
the unitary wave group $(S(t))_{t \in \mathbb{R}}$ in
`TauCeti.Semigroups.StronglyContinuousSemigroup`, and its skew-adjoint generator $\mathcal{A}$.

All declarations live strictly inside `namespace Papers.arxiv_2106_02868`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace
open MeasureTheory Set

namespace Papers.arxiv_2106_02868

/-- Normalized Dirichlet sine basis element `e_n ∈ ComplexH10` (`n : ℕ+`). -/
def dirichletSineC (n : ℕ+) : ComplexH10 :=
  ⟨dirichletSineR n, 0⟩

theorem inner_dirichletSineC (m n : ℕ+) :
    ⟪dirichletSineC m, dirichletSineC n⟫_ℂ = if m = n then 1 else 0 := by
  apply Complex.ext
  · simp only [dirichletSineC, ComplexH10.re_inner, inner_zero_left, add_zero, inner_dirichletSineR]
    split_ifs <;> simp
  · simp only [dirichletSineC, ComplexH10.im_inner, inner_zero_left, inner_zero_right, sub_zero]
    split_ifs <;> simp

theorem orthonormal_dirichletSineC : Orthonormal ℂ dirichletSineC :=
  orthonormal_iff_ite.mpr inner_dirichletSineC

/-- Orthonormal `HilbertBasis` of `ComplexH10` (`H^1_0(Ω; ℂ)`). -/
def dirichletBasisC : HilbertBasis ℕ+ ℂ ComplexH10 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineC <| by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have hre : z.re = 0 := orthogonal_dirichletSineR_eq_zero fun n => by
      have hc := hz (dirichletSineC n) (Submodule.subset_span ⟨n, rfl⟩)
      have hre_inner := congrArg Complex.re hc
      simpa [dirichletSineC] using hre_inner
    have him : z.im = 0 := orthogonal_dirichletSineR_eq_zero fun n => by
      have hc := hz (dirichletSineC n) (Submodule.subset_span ⟨n, rfl⟩)
      have him_inner := congrArg Complex.im hc
      simpa [dirichletSineC] using him_inner
    exact ComplexH10.ext hre him

/-- Evaluation of the complex Dirichlet `HilbertBasis` at mode `k : ℕ+`. -/
@[simp]
theorem dirichletBasisC_apply (k : ℕ+) : dirichletBasisC k = dirichletSineC k := by
  unfold dirichletBasisC
  simp

/-! ### Nonzero integer frequencies `ℤ*`, eigenbasis `(φ_n)`, and unitary wave group `(S(t))` -/

/-- Nonzero integer frequency index `ℤ* = {n ∈ ℤ : n ≠ 0}`. -/
abbrev NZInt := {n : ℤ // n ≠ 0}

/-- Positive frequency `|n| : ℕ+` associated to `n : NZInt`. -/
def nzIntAbs (n : NZInt) : ℕ+ :=
  ⟨n.1.natAbs, Int.natAbs_pos.mpr n.2⟩

@[simp]
theorem nzIntAbs_natCast (k : ℕ+) :
    nzIntAbs ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩ = k :=
  Subtype.ext (Int.natAbs_natCast k)

/-- Purely imaginary wave eigenvalue `λ_n = i n π` (`n ∈ ℤ*`). -/
def waveEigenvalue (n : NZInt) : ℂ :=
  Complex.I * (n : ℝ) * Real.pi

/-- Function-level unfolding of `waveEigenvalue`. -/
theorem waveEigenvalue_def :
    waveEigenvalue = fun n : NZInt => Complex.I * (n : ℝ) * Real.pi := by
  ext n; rw [waveEigenvalue]

/-- Pointwise evaluation of `waveEigenvalue`. -/
@[simp]
theorem waveEigenvalue_apply (n : NZInt) :
    waveEigenvalue n = Complex.I * (n : ℝ) * Real.pi := by
  rw [waveEigenvalue]

/-- Normalized eigenfunction `φ_n ∈ ℋ` (`n ∈ ℤ*`):
`φ_n = (1 / √2) (e_n, i s_n)` for `n > 0` and `φ_{-m} = -(1 / √2) (e_m, -i s_m)` for `m > 0`,
so that `Φ^n = (|n| π) φ_n` for every `n ∈ ℤ*`. -/
def waveEigenbasisVec (n : NZInt) : WaveEnergySpace :=
  let sgn : ℂ := if 0 < n.1 then 1 else -1
  let k : ℕ+ := nzIntAbs n
  ((Real.sqrt 2)⁻¹ : ℂ) •
    ⟨sgn • dirichletSineC k, Complex.I • sineL2C k⟩

@[simp]
theorem waveEigenbasisVec_vel (n : NZInt) :
    (waveEigenbasisVec n).vel = ((Real.sqrt 2)⁻¹ : ℂ) • (Complex.I • sineL2C (nzIntAbs n)) := by
  unfold waveEigenbasisVec
  rfl

theorem inner_waveEigenbasisVec (m n : NZInt) :
    ⟪waveEigenbasisVec m, waveEigenbasisVec n⟫_ℂ = if m = n then 1 else 0 := by
  dsimp only [waveEigenbasisVec]
  rw [inner_smul_left, inner_smul_right, WaveEnergySpace.inner_apply, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, inner_dirichletSineC, inner_sineL2C]
  have hsq : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [← mul_assoc, hsq]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, mul_one]
    have hsgn : starRingEnd ℂ (if 0 < m.1 then (1 : ℂ) else -1) *
        (if 0 < m.1 then (1 : ℂ) else -1) = 1 := by
      split_ifs <;> simp
    rw [hsgn, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  · simp only [hmn, ↓reduceIte]
    by_cases habs : nzIntAbs m = nzIntAbs n
    · simp only [habs, ↓reduceIte, mul_one]
      have hopp : ¬ (0 < m.1 ↔ 0 < n.1) := by
        intro hiff
        apply hmn
        ext
        have habs_eq : m.1.natAbs = n.1.natAbs := congrArg PNat.val habs
        rcases lt_or_gt_of_ne m.2 with hm | hm
        · have hn : n.1 < 0 := by
            by_contra hge
            have hnpos : 0 < n.1 := lt_of_le_of_ne (not_lt.mp hge) n.2.symm
            exact (not_lt.mpr hm.le) (hiff.mpr hnpos)
          omega
        · have hn : 0 < n.1 := hiff.mp hm
          omega
      by_cases hmpos : 0 < m.1
      · have hnpos : ¬ 0 < n.1 := fun h => hopp ⟨fun _ => h, fun _ => hmpos⟩
        simp only [hmpos, hnpos, ↓reduceIte, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        norm_num
      · have hnpos : 0 < n.1 := by
          by_contra h
          exact hopp ⟨fun h1 => absurd h1 hmpos, fun h2 => absurd h2 h⟩
        simp only [hmpos, hnpos, ↓reduceIte, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        norm_num
    · simp [habs]

theorem orthonormal_waveEigenbasisVec : Orthonormal ℂ waveEigenbasisVec :=
  orthonormal_iff_ite.mpr inner_waveEigenbasisVec

/-- Orthonormal `HilbertBasis` `(φ_n)_{n ∈ ℤ*}` of `WaveEnergySpace = H^1_0(Ω) × L²(Ω)`. -/
def waveEigenbasis : HilbertBasis NZInt ℂ WaveEnergySpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_waveEigenbasisVec <| by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hsq_ne : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
      simp
    have hpos : ∀ k : ℕ+,
        ⟪dirichletSineC k, x.disp⟫_ℂ - Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := by
      intro k
      let n : NZInt := ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩
      have hc := hx (waveEigenbasisVec n) (Submodule.subset_span ⟨n, rfl⟩)
      have hn_pos : 0 < n.1 := Int.natCast_pos.mpr k.pos
      have hn_abs : nzIntAbs n = k := Subtype.ext (Int.natAbs_natCast k)
      dsimp only [waveEigenbasisVec] at hc
      rw [inner_smul_left, WaveEnergySpace.inner_apply, inner_smul_left, inner_smul_left] at hc
      simp only [hn_pos, hn_abs, ↓reduceIte, Complex.conj_I, map_one, one_mul] at hc
      have hsum := (mul_eq_zero.mp hc).resolve_left hsq_ne
      linear_combination hsum
    have hneg : ∀ k : ℕ+,
        -⟪dirichletSineC k, x.disp⟫_ℂ - Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := by
      intro k
      let n : NZInt := ⟨-(k : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)⟩
      have hc := hx (waveEigenbasisVec n) (Submodule.subset_span ⟨n, rfl⟩)
      have hn_neg : ¬ 0 < n.1 := by
        have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
        change ¬ (0 : ℤ) < -(k : ℤ)
        omega
      have hn_abs : nzIntAbs n = k := by
        apply Subtype.ext
        change (-(k : ℤ)).natAbs = (k : ℕ)
        simp
      dsimp only [waveEigenbasisVec] at hc
      rw [inner_smul_left, WaveEnergySpace.inner_apply, inner_smul_left, inner_smul_left] at hc
      simp only [hn_neg, hn_abs, ↓reduceIte, Complex.conj_I, map_neg, map_one] at hc
      have hsum := (mul_eq_zero.mp hc).resolve_left hsq_ne
      linear_combination hsum
    have hx1 : x.disp = 0 := dirichletBasisC.repr.injective (by
      rw [lp.ext_iff]
      funext k
      have h1 : ⟪dirichletSineC k, x.disp⟫_ℂ - Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := hpos k
      have h2 : -⟪dirichletSineC k, x.disp⟫_ℂ - Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := hneg k
      have hsub : (2 : ℂ) * ⟪dirichletSineC k, x.disp⟫_ℂ = 0 := by linear_combination h1 - h2
      have h0 : ⟪dirichletSineC k, x.disp⟫_ℂ = 0 := (mul_eq_zero.mp hsub).resolve_left two_ne_zero
      rw [dirichletBasisC.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      simpa using h0)
    have hx2 : x.vel = 0 := sineBasisC.repr.injective (by
      rw [lp.ext_iff]
      funext k
      have h1 : ⟪dirichletSineC k, x.disp⟫_ℂ - Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := hpos k
      have h2 : -⟪dirichletSineC k, x.disp⟫_ℂ - Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := hneg k
      have hI : (2 : ℂ) * Complex.I * ⟪sineL2C k, x.vel⟫_ℂ = 0 := by linear_combination -(h1 + h2)
      have h0 : ⟪sineL2C k, x.vel⟫_ℂ = 0 :=
        (mul_eq_zero.mp hI).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      rw [sineBasisC.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      simpa using h0)
    exact WaveEnergySpace.ext hx1 hx2

@[simp]
theorem waveEigenbasis_apply (n : NZInt) : waveEigenbasis n = waveEigenbasisVec n := by
  simp [waveEigenbasis]

/-- Unnormalized eigenfunction `Φ^n = (sin(n π x), i n π sin(n π x))^\top` (`n ∈ ℤ*`) from
Section 3 Lemma 3.1. Satisfies `Φ^n = (|n| π) φ_n` and `‖Φ^n‖_{\mathcal{H}} = |n| π`. -/
def waveEigenfunRaw (n : NZInt) : WaveEnergySpace :=
  ((|(n : ℝ)| * Real.pi : ℝ) : ℂ) • waveEigenbasis n

/-- Exact relation `Φ^n = (|n| π) φ_n` between raw and normalized eigenfunctions. -/
theorem waveEigenfunRaw_eq_smul_waveEigenbasis (n : NZInt) :
    waveEigenfunRaw n = ((|(n : ℝ)| * Real.pi : ℝ) : ℂ) • waveEigenbasis n := by
  rw [waveEigenfunRaw]

/-- Energy norm `‖Φ^n‖_{\mathcal{H}} = |n| π > 0` of the raw eigenfunction `Φ^n`. -/
theorem norm_waveEigenfunRaw (n : NZInt) :
    ‖waveEigenfunRaw n‖ = |(n : ℝ)| * Real.pi := by
  rw [waveEigenfunRaw, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr n.2)) Real.pi_pos),
    waveEigenbasis.orthonormal.norm_eq_one, mul_one]

/-! ### Unitary wave group `(S(t))_{t ∈ ℝ}` and `StronglyContinuousSemigroup` -/

/-- Spectral multiplier `n ↦ e^{i n π t}` on `ℓ²(ℤ*; ℂ)` defining `S(t)`
in the eigenbasis `(φ_n)`. -/
def waveMultiplier (t : ℝ) (n : NZInt) : ℂ :=
  Complex.exp (waveEigenvalue n * (t : ℂ))

theorem norm_waveMultiplier (t : ℝ) (n : NZInt) : ‖waveMultiplier t n‖ = 1 := by
  unfold waveMultiplier waveEigenvalue
  have harg : Complex.I * (n : ℝ) * Real.pi * (t : ℂ) =
      (((n : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem waveMultiplier_ne_zero (t : ℝ) (n : NZInt) : waveMultiplier t n ≠ 0 :=
  Complex.exp_ne_zero _

private def waveDiagLinearMap (t : ℝ) :
    lp (fun _ : NZInt => ℂ) 2 →ₗ[ℂ] lp (fun _ : NZInt => ℂ) 2 where
  toFun a :=
    ⟨fun n => waveMultiplier t n * a n,
      memℓp_gen (by
        have ha := (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_waveMultiplier,
          one_mul] at ha ⊢
        exact ha)⟩
  map_add' a b := by
    rw [lp.ext_iff]
    funext n
    change waveMultiplier t n * (a + b) n =
      waveMultiplier t n * a n + waveMultiplier t n * b n
    rw [lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c a := by
    rw [lp.ext_iff]
    funext n
    rw [RingHom.id_apply]
    change waveMultiplier t n * (c • a) n = c * (waveMultiplier t n * a n)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem norm_waveDiagLinearMap (t : ℝ) (a : lp (fun _ : NZInt => ℂ) 2) :
    ‖waveDiagLinearMap t a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (waveDiagLinearMap t a)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) a
  have h3 : ∀ n : NZInt, ‖waveDiagLinearMap t a n‖ ^ 2 = ‖a n‖ ^ 2 := by
    intro n
    change ‖waveMultiplier t n * a n‖ ^ 2 = ‖a n‖ ^ 2
    rw [norm_mul, norm_waveMultiplier, one_mul]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  simp_rw [h3] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]

private def waveDiagCLM (t : ℝ) :
    lp (fun _ : NZInt => ℂ) 2 →L[ℂ] lp (fun _ : NZInt => ℂ) 2 :=
  (waveDiagLinearMap t).mkContinuous 1 fun a => by
    rw [one_mul, norm_waveDiagLinearMap]

private theorem waveDiagCLM_apply (t : ℝ) (a : lp (fun _ : NZInt => ℂ) 2) (n : NZInt) :
    waveDiagCLM t a n = waveMultiplier t n * a n := rfl

/-- Unitary wave group operator `S(t) : ℋ →L[ℂ] ℋ` (`t ∈ ℝ`) acting diagonally in `(φ_n)`:
`S(t) x = ∑_{n ∈ ℤ*} e^{i n π t} ⟪x, φ_n⟫ φ_n`. -/
def waveGroupOp (t : ℝ) : WaveEnergySpace →L[ℂ] WaveEnergySpace :=
  (waveEigenbasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (waveDiagCLM t)).comp
    waveEigenbasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem waveGroupOp_apply (t : ℝ) (x : WaveEnergySpace) :
    waveGroupOp t x = waveEigenbasis.repr.symm (waveDiagCLM t (waveEigenbasis.repr x)) := rfl

/-- Spectral coefficient of `S(t) x` in the eigenbasis `(φ_n)`. -/
theorem waveGroupOp_repr_apply (t : ℝ) (x : WaveEnergySpace) (n : NZInt) :
    waveEigenbasis.repr (waveGroupOp t x) n = waveMultiplier t n * waveEigenbasis.repr x n := by
  rw [waveGroupOp_apply, waveEigenbasis.repr.apply_symm_apply, waveDiagCLM_apply]

theorem waveGroupOp_apply_waveEigenbasis (t : ℝ) (n : NZInt) :
    waveGroupOp t (waveEigenbasis n) = waveMultiplier t n • waveEigenbasis n := by
  apply waveEigenbasis.repr.injective
  rw [lp.ext_iff]
  funext m
  rw [waveGroupOp_apply, waveEigenbasis.repr.apply_symm_apply, waveDiagCLM_apply,
    LinearIsometryEquiv.map_smul, waveEigenbasis.repr_self, lp.coeFn_smul,
    Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

theorem waveGroupOp_apply_waveEigenfunRaw (t : ℝ) (n : NZInt) :
    waveGroupOp t (waveEigenfunRaw n) = waveMultiplier t n • waveEigenfunRaw n := by
  rw [waveEigenfunRaw, map_smul, waveGroupOp_apply_waveEigenbasis, smul_comm]

@[simp]
theorem waveGroupOp_zero : waveGroupOp 0 = ContinuousLinearMap.id ℂ WaveEnergySpace := by
  refine ContinuousLinearMap.ext fun x => waveEigenbasis.repr.injective ?_
  rw [lp.ext_iff]
  funext n
  rw [waveGroupOp_apply, waveEigenbasis.repr.apply_symm_apply, waveDiagCLM_apply,
    ContinuousLinearMap.id_apply]
  simp [waveMultiplier]

theorem waveGroupOp_add (s t : ℝ) :
    waveGroupOp (s + t) = (waveGroupOp s).comp (waveGroupOp t) := by
  refine ContinuousLinearMap.ext fun x => waveEigenbasis.repr.injective ?_
  rw [lp.ext_iff]
  funext n
  rw [waveGroupOp_apply, waveEigenbasis.repr.apply_symm_apply, waveDiagCLM_apply,
    ContinuousLinearMap.comp_apply, waveGroupOp_apply, waveGroupOp_apply,
    waveEigenbasis.repr.apply_symm_apply, waveEigenbasis.repr.apply_symm_apply,
    waveDiagCLM_apply, waveDiagCLM_apply]
  simp only [waveMultiplier, waveEigenvalue]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem waveGroupOp_isometry (t : ℝ) : Isometry (waveGroupOp t) := by
  refine AddMonoidHomClass.isometry_of_norm (waveGroupOp t) fun x => ?_
  rw [waveGroupOp_apply, waveEigenbasis.repr.symm.norm_map, ← waveEigenbasis.repr.norm_map]
  exact norm_waveDiagLinearMap t (waveEigenbasis.repr x)

/-- Hilbert-space adjoint `(S(t))* = S(-t)` of the unitary wave group. -/
@[simp]
theorem waveGroupOp_adjoint (t : ℝ) : (waveGroupOp t).adjoint = waveGroupOp (-t) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← waveEigenbasis.repr.inner_map_map, ← waveEigenbasis.repr.inner_map_map]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  have h1 : waveEigenbasis.repr (waveGroupOp t y) n =
      waveMultiplier t n * waveEigenbasis.repr y n := by
    rw [waveGroupOp_apply, waveEigenbasis.repr.apply_symm_apply, waveDiagCLM_apply]
  have h2 : waveEigenbasis.repr (waveGroupOp (-t) x) n =
      waveMultiplier (-t) n * waveEigenbasis.repr x n := by
    rw [waveGroupOp_apply, waveEigenbasis.repr.apply_symm_apply, waveDiagCLM_apply]
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  have hconj : starRingEnd ℂ (waveMultiplier (-t) n) = waveMultiplier t n := by
    unfold waveMultiplier waveEigenvalue
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
    ring
  rw [hconj]
  ring

/-- Strong continuity `t ↦ S(t) x` for every `x ∈ ℋ`. -/
theorem continuous_waveGroupOp_apply (x : WaveEnergySpace) :
    Continuous (fun t : ℝ => waveGroupOp t x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have hsumm_x : Summable (fun n : NZInt => ‖waveEigenbasis.repr x n‖ ^ 2) := by
    have h := (lp.memℓp (waveEigenbasis.repr x)).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hsumm4 : Summable (fun n : NZInt => 4 * ‖waveEigenbasis.repr x n‖ ^ 2) :=
    hsumm_x.mul_left 4
  have hη : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨s, hs_tail⟩ : ∃ s : Finset NZInt,
      (∑' n : {n : NZInt // n ∉ s}, 4 * ‖waveEigenbasis.repr x n.1‖ ^ 2) < ε ^ 2 / 2 := by
    have hlim := Metric.tendsto_nhds.mp hsumm4.hasSum (ε ^ 2 / 2) hη
    dsimp only [SummationFilter.unconditional] at hlim
    rw [Filter.eventually_atTop] at hlim
    obtain ⟨s, hs⟩ := hlim
    refine ⟨s, ?_⟩
    have hsp := hsumm4.sum_add_tsum_compl (s := s)
    change ∑ n ∈ s, 4 * ‖waveEigenbasis.repr x n‖ ^ 2 +
      ∑' n : {n : NZInt // n ∉ s}, 4 * ‖waveEigenbasis.repr x n.1‖ ^ 2 =
      ∑' n : NZInt, 4 * ‖waveEigenbasis.repr x n‖ ^ 2 at hsp
    have hd := hs s le_rfl
    change |∑ n ∈ s, 4 * ‖waveEigenbasis.repr x n‖ ^ 2 -
      ∑' n : NZInt, 4 * ‖waveEigenbasis.repr x n‖ ^ 2| < ε ^ 2 / 2 at hd
    have hnn : 0 ≤ ∑' n : {n : NZInt // n ∉ s}, 4 * ‖waveEigenbasis.repr x n.1‖ ^ 2 :=
      tsum_nonneg fun _ => by positivity
    have hsub : (∑ n ∈ s, 4 * ‖waveEigenbasis.repr x n‖ ^ 2) -
        (∑' n : NZInt, 4 * ‖waveEigenbasis.repr x n‖ ^ 2) =
        -(∑' n : {n : NZInt // n ∉ s}, 4 * ‖waveEigenbasis.repr x n.1‖ ^ 2) := by
      linarith
    rw [hsub, abs_neg, abs_of_nonneg hnn] at hd
    exact hd
  have hfin_cont : Continuous (fun r : ℝ =>
      ∑ n ∈ s, ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2) := by
    clear hs_tail
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ ih
      unfold waveMultiplier
      fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuous_iff.mp hfin_cont) t (ε ^ 2 / 2) hη
  refine ⟨δ, hδ_pos, fun r hr => ?_⟩
  rw [dist_eq_norm]
  have hsq_eq : ‖waveGroupOp r x - waveGroupOp t x‖ ^ 2 =
      ∑' n : NZInt, ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2 := by
    rw [waveGroupOp_apply, waveGroupOp_apply, ← map_sub, waveEigenbasis.repr.symm.norm_map]
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (waveDiagCLM r (waveEigenbasis.repr x) - waveDiagCLM t (waveEigenbasis.repr x))
    have h3 : ∀ n : NZInt,
        ‖(waveDiagCLM r (waveEigenbasis.repr x) - waveDiagCLM t (waveEigenbasis.repr x)) n‖ ^ 2 =
          ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2 := by
      intro n
      rw [lp.coeFn_sub, Pi.sub_apply, waveDiagCLM_apply, waveDiagCLM_apply, ← sub_mul]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    simp_rw [h3] at h
    exact h
  have hterm_le : ∀ n : NZInt,
      ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2 ≤
        4 * ‖waveEigenbasis.repr x n‖ ^ 2 := by
    intro n
    rw [norm_mul, mul_pow]
    have h1 : ‖waveMultiplier r n - waveMultiplier t n‖ ≤ 2 := by
      calc
        ‖waveMultiplier r n - waveMultiplier t n‖ ≤
            ‖waveMultiplier r n‖ + ‖waveMultiplier t n‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_waveMultiplier, norm_waveMultiplier]; norm_num
    have h2 : ‖waveMultiplier r n - waveMultiplier t n‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (waveMultiplier r n - waveMultiplier t n)]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hsumm_rt : Summable (fun n : NZInt =>
      ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm_le hsumm4
  have hsplit := hsumm_rt.sum_add_tsum_compl (s := s)
  change ∑ n ∈ s, ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2 +
    ∑' n : {n : NZInt // n ∉ s},
      ‖(waveMultiplier r n.1 - waveMultiplier t n.1) * waveEigenbasis.repr x n.1‖ ^ 2 =
    ∑' n : NZInt,
      ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2 at hsplit
  have hcompl_le : (∑' n : {n : NZInt // n ∉ s},
      ‖(waveMultiplier r n.1 - waveMultiplier t n.1) * waveEigenbasis.repr x n.1‖ ^ 2) ≤
      ∑' n : {n : NZInt // n ∉ s}, 4 * ‖waveEigenbasis.repr x n.1‖ ^ 2 :=
    (hsumm_rt.subtype _).tsum_le_tsum (fun n => hterm_le n.1) (hsumm4.subtype _)
  have hfin_lt : (∑ n ∈ s,
      ‖(waveMultiplier r n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2) < ε ^ 2 / 2 := by
    have h0 : (∑ n ∈ s,
        ‖(waveMultiplier t n - waveMultiplier t n) * waveEigenbasis.repr x n‖ ^ 2) = 0 := by
      simp
    have hd := hδ r hr
    rw [h0, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hd
    exact hd
  have hsq_lt : ‖waveGroupOp r x - waveGroupOp t x‖ ^ 2 < ε ^ 2 := by
    rw [hsq_eq, ← hsplit]
    exact (add_lt_add_of_lt_of_le hfin_lt hcompl_le).trans (by linarith)
  nlinarith [norm_nonneg (waveGroupOp r x - waveGroupOp t x)]

/-- The unitary wave group `(S(t))_{t ≥ 0}` packaged as a
`TauCeti.Semigroups.StronglyContinuousSemigroup` on `WaveEnergySpace` over `ℝ`. -/
def waveSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup WaveEnergySpace where
  toFun t := (waveGroupOp t).restrictScalars ℝ
  map_zero' := ContinuousLinearMap.ext fun x => by
    simp [waveGroupOp_zero]
  map_add' s t := ContinuousLinearMap.ext fun x => by
    simp [waveGroupOp_add]
  continuousAt_zero' x :=
    ((continuous_waveGroupOp_apply x).comp continuous_subtype_val).continuousAt

@[simp]
theorem waveSemigroup_apply (t : ℝ≥0) (x : WaveEnergySpace) :
    waveSemigroup t x = waveGroupOp (t : ℝ) x := by
  unfold waveSemigroup
  rfl

/-- For every nonnegative real time `0 ≤ t`, `waveSemigroup.realOperator t`
equals `waveGroupOp t`. -/
theorem waveSemigroup_realOperator_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    waveSemigroup.realOperator t = (waveGroupOp t).restrictScalars ℝ := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, waveSemigroup_apply,
    Real.coe_toNNReal t ht]
  rfl

/-! ### Skew-adjoint generator `𝒜` of the wave group -/

/-- Domain `𝒟(𝒜) = {x ∈ ℋ : ∑_{n ∈ ℤ*} |n π|² |⟪x, φ_n⟫|² < ∞}` of the wave generator. -/
def waveGeneratorDomain : Submodule ℂ WaveEnergySpace where
  carrier := {x | Summable fun n : NZInt => ‖waveEigenvalue n * waveEigenbasis.repr x n‖ ^ 2}
  add_mem' {x y} hx hy := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hx.add hy).mul_left 2)
    have hcoeff : waveEigenbasis.repr (x + y) n =
        waveEigenbasis.repr x n + waveEigenbasis.repr y n := by
      rw [LinearIsometryEquiv.map_add]; rfl
    rw [hcoeff, mul_add]
    have htri := norm_add_le (waveEigenvalue n * waveEigenbasis.repr x n)
      (waveEigenvalue n * waveEigenbasis.repr y n)
    have hsq : ‖waveEigenvalue n * waveEigenbasis.repr x n +
        waveEigenvalue n * waveEigenbasis.repr y n‖ ^ 2 ≤
        (‖waveEigenvalue n * waveEigenbasis.repr x n‖ +
          ‖waveEigenvalue n * waveEigenbasis.repr y n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖waveEigenvalue n * waveEigenbasis.repr x n‖ -
      ‖waveEigenvalue n * waveEigenbasis.repr y n‖)]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (hx.mul_left (‖c‖ ^ 2))
    have hcoeff : waveEigenbasis.repr (c • x) n = c * waveEigenbasis.repr x n := by
      rw [LinearIsometryEquiv.map_smul]; rfl
    rw [hcoeff,
      show waveEigenvalue n * (c * waveEigenbasis.repr x n) =
        c * (waveEigenvalue n * waveEigenbasis.repr x n) by ring, norm_mul, mul_pow]

/-- Skew-adjoint wave generator `𝒜 : 𝒟(𝒜) →ₗ[ℂ] ℋ` (`𝒜 x = ∑_{n ∈ ℤ*} (i n π) ⟪x, φ_n⟫ φ_n`). -/
def waveGenerator : WaveEnergySpace →ₗ.[ℂ] WaveEnergySpace where
  domain := waveGeneratorDomain
  toFun :=
    { toFun := fun x =>
        waveEigenbasis.repr.symm
          ⟨fun n => waveEigenvalue n * waveEigenbasis.repr x.1 n,
            memℓp_gen (by
              have hx := x.2
              simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
              exact hx)⟩
      map_add' := fun x y => by
        apply waveEigenbasis.repr.injective
        rw [lp.ext_iff]
        funext n
        rw [LinearIsometryEquiv.map_add, lp.coeFn_add, Pi.add_apply,
          waveEigenbasis.repr.apply_symm_apply, waveEigenbasis.repr.apply_symm_apply,
          waveEigenbasis.repr.apply_symm_apply]
        have hadd : waveEigenbasis.repr (x + y).1 n =
            waveEigenbasis.repr x.1 n + waveEigenbasis.repr y.1 n := by
          change waveEigenbasis.repr (x.1 + y.1) n = _
          rw [LinearIsometryEquiv.map_add, lp.coeFn_add, Pi.add_apply]
        change waveEigenvalue n * waveEigenbasis.repr (x + y).1 n =
          waveEigenvalue n * waveEigenbasis.repr x.1 n +
            waveEigenvalue n * waveEigenbasis.repr y.1 n
        rw [hadd]
        ring
      map_smul' := fun c x => by
        apply waveEigenbasis.repr.injective
        rw [lp.ext_iff]
        funext n
        rw [RingHom.id_apply, LinearIsometryEquiv.map_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, waveEigenbasis.repr.apply_symm_apply, waveEigenbasis.repr.apply_symm_apply]
        have hsmul : waveEigenbasis.repr (c • x).1 n = c * waveEigenbasis.repr x.1 n := by
          change waveEigenbasis.repr (c • x.1) n = _
          rw [LinearIsometryEquiv.map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change waveEigenvalue n * waveEigenbasis.repr (c • x).1 n =
          c * (waveEigenvalue n * waveEigenbasis.repr x.1 n)
        rw [hsmul]
        ring }

/-- Spectral coefficient of `𝒜 x` in the eigenbasis `(φ_n)` for `x ∈ 𝒟(𝒜)`. -/
theorem waveGenerator_repr_apply (x : waveGenerator.domain) (n : NZInt) :
    waveEigenbasis.repr (waveGenerator x) n = waveEigenvalue n * waveEigenbasis.repr x.1 n := by
  change waveEigenbasis.repr (waveEigenbasis.repr.symm _) n = _
  rw [waveEigenbasis.repr.apply_symm_apply]

theorem waveEigenbasis_mem_waveGeneratorDomain (n : NZInt) :
    waveEigenbasis n ∈ waveGenerator.domain := by
  change Summable fun m : NZInt => ‖waveEigenvalue m * waveEigenbasis.repr (waveEigenbasis n) m‖ ^ 2
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  have hmn : m ≠ n := Finset.notMem_singleton.mp hm
  rw [waveEigenbasis.repr_self, lp.coeFn_single, Pi.single_apply,
    ite_eq_right_iff.mpr fun h => absurd h hmn]
  simp

theorem waveGenerator_waveEigenbasis (n : NZInt) :
    waveGenerator ⟨waveEigenbasis n, waveEigenbasis_mem_waveGeneratorDomain n⟩ =
      waveEigenvalue n • waveEigenbasis n := by
  apply waveEigenbasis.repr.injective
  rw [lp.ext_iff]
  funext m
  rw [waveGenerator_repr_apply, LinearIsometryEquiv.map_smul, waveEigenbasis.repr_self,
    lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

theorem waveEigenfunRaw_mem_waveGeneratorDomain (n : NZInt) :
    waveEigenfunRaw n ∈ waveGenerator.domain :=
  waveGeneratorDomain.smul_mem _ (waveEigenbasis_mem_waveGeneratorDomain n)

@[simp]
theorem waveGenerator_waveEigenfunRaw (n : NZInt) :
    waveGenerator ⟨waveEigenfunRaw n, waveEigenfunRaw_mem_waveGeneratorDomain n⟩ =
      waveEigenvalue n • waveEigenfunRaw n := by
  have hsub : (⟨waveEigenfunRaw n, waveEigenfunRaw_mem_waveGeneratorDomain n⟩ :
      waveGenerator.domain) =
      ((|(n : ℝ)| * Real.pi : ℝ) : ℂ) •
        ⟨waveEigenbasis n, waveEigenbasis_mem_waveGeneratorDomain n⟩ :=
    Subtype.ext rfl
  rw [hsub, waveGenerator.map_smul, waveGenerator_waveEigenbasis, waveEigenfunRaw, smul_comm]

/-- Skew-symmetry `⟪𝒜 x, y⟫_ℋ = -⟪x, 𝒜 y⟫_ℋ` for all `x, y ∈ 𝒟(𝒜)` (Section 2). -/
theorem waveGenerator_skew_symmetric (x y : waveGenerator.domain) :
    ⟪waveGenerator x, y.1⟫_ℂ = -⟪x.1, waveGenerator y⟫_ℂ := by
  rw [← waveEigenbasis.repr.inner_map_map, ← waveEigenbasis.repr.inner_map_map]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [waveGenerator_repr_apply x n, waveGenerator_repr_apply y n]
  simp only [RCLike.inner_apply, map_mul]
  have hconj : starRingEnd ℂ (waveEigenvalue n) = -waveEigenvalue n := by
    unfold waveEigenvalue
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj]
  ring

/-- `waveSemigroup.generator` is closed
(`TauCeti.Semigroups.StronglyContinuousSemigroup.isClosed_generator`). -/
theorem isClosed_waveSemigroup_generator : waveSemigroup.generator.IsClosed :=
  waveSemigroup.isClosed_generator

end Papers.arxiv_2106_02868

end
