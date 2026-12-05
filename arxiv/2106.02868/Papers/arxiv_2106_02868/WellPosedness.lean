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

public import PaperLib.Analysis.Semigroups.Impulsive
public import Papers.arxiv_2106_02868.WaveSpectrum

/-!
# Problem Formulation, Well-Posedness (Section 2), and Spectral Representation (Lemma 3.1)

Formalizes Section 2 of `arXiv:2106.02868` (*Qualitative properties for the 1-D Impulsive Wave
Equation: Controllability and Observability*):

- The first-order impulsive Cauchy formulation (`\eqref{s2}` / `\eqref{s3}`) on
  $\mathcal{H} = H^1_0(\Omega) \times L^2(\Omega)$ with velocity-jump input operator
  $B : L^2(\Omega) \to \mathcal{H}$, $B v = (0, v)^\top$ (`\eqref{fi}`).
- Piecewise-continuous regulated trajectories $\mathcal{PC}([0, T]; \mathcal{H})$ and classical /
  mild solutions (`Definition 2.1`, `TauCeti.Semigroups.IsPiecewiseContinuousOn`,
  `TauCeti.Semigroups.IsImpulsiveClassicalSolution`,
  `TauCeti.Semigroups.IsImpulsiveMildSolution`).
- **Proposition 2.1 (Well-posedness)**: unique classical solution in $\mathcal{D}(\mathcal{A})$
  and unique mild solution in $\mathcal{H}$ given by the variation-of-constants formula
  $$\Psi(s) = S(s)\Psi_0 + \sum_{0 < t_k < s} S(s - t_k) B \Upsilon_k.$$
- **Section 3, Lemma 3.1**: corrected spectral expansion of $S(t)$ and $\mathcal{A}$ in the
  normalized eigenbasis $(\phi_n)_{n \in \mathbb{Z}^*}$ with $\Phi^n = (|n|\pi)\phi_n$, together
  with compiling Lean counterexamples documenting the three typographical discrepancies in the
  compiled statement of Lemma 3.1 (recorded in `README.md#formalization-notes`).

All declarations live strictly inside `namespace Papers.arxiv_2106_02868`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2106_02868

/-! ### Impulse control operator `B : L²(Ω; ℂ) →L[ℂ] ℋ` (`\eqref{fi}`) -/

/-- The velocity-jump impulse input operator `B : L²(Ω; ℂ) →L[ℂ] ℋ`, `B v = (0, v)^\top`
from Equation `\eqref{fi}` of Section 2. -/
def waveImpulseOp : ComplexL2Omega →L[ℂ] WaveEnergySpace :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨0, v⟩
      map_add' := fun u v => WaveEnergySpace.ext (add_zero 0).symm rfl
      map_smul' := fun c v => WaveEnergySpace.ext (smul_zero c).symm rfl }
    1 fun v => by
      rw [one_mul]
      change ‖(⟨0, v⟩ : WaveEnergySpace)‖ ≤ ‖v‖
      have hsq : ‖(⟨0, v⟩ : WaveEnergySpace)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [WaveEnergySpace.norm_sq_eq, norm_zero, sq, mul_zero, zero_add]
      nlinarith [norm_nonneg (⟨0, v⟩ : WaveEnergySpace), norm_nonneg v]

@[simp]
theorem waveImpulseOp_disp (v : ComplexL2Omega) : (waveImpulseOp v).disp = 0 := rfl

@[simp]
theorem waveImpulseOp_vel (v : ComplexL2Omega) : (waveImpulseOp v).vel = v := rfl

theorem waveImpulseOp_isometry : Isometry waveImpulseOp := by
  refine AddMonoidHomClass.isometry_of_norm waveImpulseOp fun v => ?_
  have hsq : ‖waveImpulseOp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [WaveEnergySpace.norm_sq_eq, waveImpulseOp_disp, waveImpulseOp_vel, norm_zero,
      sq, mul_zero, zero_add]
  nlinarith [norm_nonneg (waveImpulseOp v), norm_nonneg v]

/-! ### Impulsive wave trajectory and Proposition 2.1 (Well-posedness) -/

/-- Variation-of-constants impulsive trajectory
`Ψ(s) = S(s) Ψ₀ + ∑_{0 < t_k < s} S(s - t_k) B Υ_k` for `\eqref{s3}`. -/
def impulsiveWaveTrajectory {n : ℕ} (t : Fin n → ℝ) (Υ : Fin n → ComplexL2Omega)
    (Ψ₀ : WaveEnergySpace) (s : ℝ) : WaveEnergySpace :=
  waveSemigroup.impulsiveOrbit t (fun k => waveImpulseOp (Υ k)) Ψ₀ s

/-- Explicit formula for `impulsiveWaveTrajectory` at any `s ≥ 0`. -/
theorem impulsiveWaveTrajectory_eq_of_nonneg {n : ℕ} {t : Fin n → ℝ}
    (Υ : Fin n → ComplexL2Omega) (Ψ₀ : WaveEnergySpace) {s : ℝ} (hs : 0 ≤ s) :
    impulsiveWaveTrajectory t Υ Ψ₀ s =
      waveGroupOp s Ψ₀ +
        ∑ k : Fin n, if t k < s then waveGroupOp (s - t k) (waveImpulseOp (Υ k)) else 0 := by
  rw [impulsiveWaveTrajectory, TauCeti.Semigroups.StronglyContinuousSemigroup.impulsiveOrbit_apply,
    waveSemigroup_realOperator_eq_of_nonneg hs]
  change (waveGroupOp s Ψ₀ +
      ∑ k : Fin n,
        if t k < s then waveSemigroup.realOperator (s - t k) (waveImpulseOp (Υ k)) else 0) =
    (waveGroupOp s Ψ₀ +
      ∑ k : Fin n, if t k < s then waveGroupOp (s - t k) (waveImpulseOp (Υ k)) else 0)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hlt
  · rw [waveSemigroup_realOperator_eq_of_nonneg (sub_nonneg.mpr hlt.le)]
    rfl
  · rfl

/-- Piecewise-continuity `Ψ ∈ 𝒫𝒞([0, T]; ℋ)` of the impulsive wave trajectory on `[0, T]`. -/
theorem isPiecewiseContinuousOn_impulsiveWaveTrajectory {n : ℕ} (T : ℝ) (t : Fin n → ℝ)
    (Υ : Fin n → ComplexL2Omega) (Ψ₀ : WaveEnergySpace) :
    TauCeti.Semigroups.IsPiecewiseContinuousOn 0 T (Finset.univ.image t)
      (impulsiveWaveTrajectory t Υ Ψ₀) :=
  waveSemigroup.isPiecewiseContinuousOn_impulsiveOrbit 0 T t (fun k => waveImpulseOp (Υ k)) Ψ₀

/-- Left-continuity `Ψ(t_k⁻) = Ψ(t_k)` at every pulse instant `t_k` (Section 2). -/
theorem tendsto_impulsiveWaveTrajectory_nhdsLT {n : ℕ} (t : Fin n → ℝ)
    (Υ : Fin n → ComplexL2Omega) (Ψ₀ : WaveEnergySpace) (k : Fin n) :
    Filter.Tendsto (impulsiveWaveTrajectory t Υ Ψ₀) (𝓝[<] (t k))
      (𝓝 (impulsiveWaveTrajectory t Υ Ψ₀ (t k))) :=
  waveSemigroup.tendsto_impulsiveOrbit_nhdsLT t (fun j => waveImpulseOp (Υ j)) Ψ₀ k

/-- Prescribed jump condition `Ψ(t_k⁺) = Ψ(t_k) + B Υ_k` at every pulse instant `t_k`
when `0 < t₁ < ⋯ < t_n < T` (`\eqref{s3}`). -/
theorem tendsto_impulsiveWaveTrajectory_nhdsGT {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    (Υ : Fin n → ComplexL2Omega) (Ψ₀ : WaveEnergySpace) (k : Fin n) :
    Filter.Tendsto (impulsiveWaveTrajectory t Υ Ψ₀) (𝓝[>] (t k))
      (𝓝 (impulsiveWaveTrajectory t Υ Ψ₀ (t k) + waveImpulseOp (Υ k))) :=
  waveSemigroup.tendsto_impulsiveOrbit_nhdsGT ht.injective (fun j => waveImpulseOp (Υ j)) Ψ₀ k

/-- **Proposition 2.1 (Well-posedness, classical solutions)** of Section 2 of `arXiv:2106.02868`:
for `0 < T`, strictly increasing pulse times `0 < t₁ < ⋯ < t_n < T`, initial state `Ψ₀ ∈ 𝒟(𝒜)`,
and pulse controls `Υ_k` with `B Υ_k ∈ 𝒟(𝒜)` (`Υ_k ∈ H^1_0(Ω)`), the impulsive wave Cauchy
problem `\eqref{s3}` admits a unique classical solution `Ψ` on `[0, T]` up to agreement on `[0, T]`,
coinciding with `Ψ(s) = S(s) Ψ₀ + ∑_{0 < t_k < s} S(s - t_k) B Υ_k`. -/
theorem classical_impulsiveWave_wellPosed {n : ℕ} {T : ℝ} (hT : 0 < T) {t : Fin n → ℝ}
    (ht : StrictMono t) (ht_pos : ∀ k, 0 < t k) (ht_lt : ∀ k, t k < T)
    {Υ : Fin n → ComplexL2Omega} (hΥ : ∀ k, waveImpulseOp (Υ k) ∈ waveSemigroup.generator.domain)
    {Ψ₀ : WaveEnergySpace} (hΨ₀ : Ψ₀ ∈ waveSemigroup.generator.domain) :
    TauCeti.Semigroups.IsImpulsiveClassicalSolution waveSemigroup.generator T t
      (fun k => waveImpulseOp (Υ k)) Ψ₀ (impulsiveWaveTrajectory t Υ Ψ₀) ∧
    ∀ Ψ : ℝ → WaveEnergySpace,
      TauCeti.Semigroups.IsImpulsiveClassicalSolution waveSemigroup.generator T t
        (fun k => waveImpulseOp (Υ k)) Ψ₀ Ψ →
      Set.EqOn Ψ (impulsiveWaveTrajectory t Υ Ψ₀) (Set.Icc 0 T) := by
  refine ⟨?_, ?_⟩
  · exact waveSemigroup.isClassicalSolution_impulsiveOrbit hT ht
      (fun k => ⟨ht_pos k, ht_lt k⟩)
      (waveSemigroup.generator_domain ▸ hΨ₀)
      (fun k => waveSemigroup.generator_domain ▸ hΥ k)
  · intro Ψ hΨ
    exact hΨ.eq_impulsiveOrbit ht (fun k => ⟨ht_pos k, ht_lt k⟩)

/-- **Proposition 2.1 Remark (Well-posedness, mild solutions in `ℋ`)** of Section 2 (line 448):
for every initial state `Ψ₀ ∈ ℋ = H^1_0(Ω) × L²(Ω)` and every sequence of pulse controls
`Υ_k ∈ L²(Ω)`, `impulsiveWaveTrajectory t Υ Ψ₀` is the unique mild solution of `\eqref{s3}`
on `[0, T]`. -/
theorem mild_impulsiveWave_wellPosed {n : ℕ} {T : ℝ} (hT : 0 < T) {t : Fin n → ℝ}
    (ht : StrictMono t) (ht_pos : ∀ k, 0 < t k) (ht_lt : ∀ k, t k < T)
    (Υ : Fin n → ComplexL2Omega) (Ψ₀ : WaveEnergySpace) :
    TauCeti.Semigroups.IsImpulsiveMildSolution waveSemigroup.generator T t
      (fun k => waveImpulseOp (Υ k)) Ψ₀ (impulsiveWaveTrajectory t Υ Ψ₀) ∧
    ∀ Ψ : ℝ → WaveEnergySpace,
      TauCeti.Semigroups.IsImpulsiveMildSolution waveSemigroup.generator T t
        (fun k => waveImpulseOp (Υ k)) Ψ₀ Ψ →
      Set.EqOn Ψ (impulsiveWaveTrajectory t Υ Ψ₀) (Set.Icc 0 T) := by
  refine ⟨?_, ?_⟩
  · exact waveSemigroup.isMildSolution_impulsiveOrbit hT ht
      (fun k => ⟨ht_pos k, ht_lt k⟩) (fun k => waveImpulseOp (Υ k)) Ψ₀
  · intro Ψ hΨ
    exact hΨ.eq_impulsiveOrbit ht (fun k => ⟨ht_pos k, ht_lt k⟩)

/-! ### Section 3 Lemma 3.1: Corrected Spectral Expansion & Source Discrepancy Witnesses -/

/-- **Section 3, Lemma 3.1 (Repaired Spectral Representation)**:
In the normalized eigenbasis `(φ_n)_{n ∈ ℤ*}` (`Φ^n = (|n| π) φ_n`, `‖Φ^n‖_{\mathcal{H}} = |n| π`),
for every `x ∈ ℋ` and `t ∈ ℝ`,
`S(t) x = ∑_{n ∈ ℤ*} e^{i n π t} ⟪x, φ_n⟫_ℋ φ_n`,
and for every `x ∈ 𝒟(𝒜)`,
`𝒜 x = ∑_{n ∈ ℤ*} (i n π) ⟪x, φ_n⟫_ℋ φ_n`. -/
theorem lemma_3_1_spectral_representation (t : ℝ) (x : WaveEnergySpace) :
    waveGroupOp t x =
      ∑' n : NZInt, waveMultiplier t n • (waveEigenbasis.repr x n • waveEigenbasis n) := by
  have hrepr : waveGroupOp t x =
      ∑' n : NZInt, waveEigenbasis.repr (waveGroupOp t x) n • waveEigenbasis n :=
    (waveEigenbasis.hasSum_repr (waveGroupOp t x)).tsum_eq.symm
  rw [hrepr]
  refine tsum_congr fun n => ?_
  rw [waveGroupOp_repr_apply, mul_smul]

/-- Spectral series expansion `𝒜 x = ∑_{n ∈ ℤ*} λ_n ⟪x, φ_n⟫_ℋ φ_n` for `x ∈ 𝒟(𝒜)`. -/
theorem lemma_3_1_generator_expansion (x : waveGenerator.domain) :
    waveGenerator x =
      ∑' n : NZInt, waveEigenvalue n • (waveEigenbasis.repr x.1 n • waveEigenbasis n) := by
  have hrepr : waveGenerator x =
      ∑' n : NZInt, waveEigenbasis.repr (waveGenerator x) n • waveEigenbasis n :=
    (waveEigenbasis.hasSum_repr (waveGenerator x)).tsum_eq.symm
  rw [hrepr]
  refine tsum_congr fun n => ?_
  rw [waveGenerator_repr_apply, mul_smul]

/-- **Source Erratum 1a (Lemma 3.1 normalization, `arXiv:2106.02868v1` Section 3)**:
The unnormalized eigenfunction `Φ^1 = (sin(π x), i π sin(π x))^\top` has energy norm `π ≠ 1`,
so `(Φ^n)_{n ∈ ℤ*}` is orthogonal rather than orthonormal; the normalized orthonormal basis is
`φ_n = (|n| π)⁻¹ Φ^n`. -/
theorem lemma_3_1_erratum_norm_ne_one :
    ‖waveEigenfunRaw ⟨1, by decide⟩‖ ≠ 1 := by
  rw [norm_waveEigenfunRaw]
  simp only [Int.cast_one, abs_one, one_mul]
  linarith [Real.two_le_pi]

/-- **Source Erratum 1b (Lemma 3.1 frequency index set, `arXiv:2106.02868v1` Section 3)**:
The negative-frequency eigenfunction `φ_{-1}` is nonzero (`‖φ_{-1}‖ = 1`) and orthogonal to every
positive-frequency eigenfunction `φ_k` (`k ≥ 1`), so summing over `n = 1 .. ∞` omits half of
`ℤ*` and fails to span `ℋ`. -/
theorem lemma_3_1_erratum_missing_negative_modes :
    let nNeg : NZInt := ⟨-1, by decide⟩
    ‖waveEigenbasis nNeg‖ = 1 ∧
      ∀ k : ℕ+, ⟪waveEigenbasis ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩,
        waveEigenbasis nNeg⟫_ℂ = 0 := by
  intro nNeg
  refine ⟨waveEigenbasis.orthonormal.norm_eq_one nNeg, fun k => ?_⟩
  rw [waveEigenbasis.orthonormal.inner_eq_zero]
  intro h
  have hval : (k : ℤ) = -1 := congrArg Subtype.val h
  have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
  omega

/-- **Source Erratum 1c (Lemma 3.1 semigroup multiplier, `arXiv:2106.02868v1` Section 3)**:
The unitary wave group `S(t)` acts on `φ_1` with oscillatory multiplier `e^{i π t}` of modulus `1`,
not the heat-semigroup decay factor `e^{-n² t}` (`‖S(1) φ_1‖ = 1 ≠ e^{-1}`). -/
theorem lemma_3_1_erratum_group_not_heat_semigroup :
    let nPos : NZInt := ⟨1, by decide⟩
    ‖waveGroupOp 1 (waveEigenbasis nPos)‖ ≠ Real.exp (-(1 : ℝ) ^ 2 * 1) := by
  intro nPos
  rw [waveGroupOp_apply_waveEigenbasis, norm_smul, norm_waveMultiplier, one_mul,
    waveEigenbasis.orthonormal.norm_eq_one]
  intro h
  have hlt : Real.exp (-(1 : ℝ) ^ 2 * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Papers.arxiv_2106_02868

end
