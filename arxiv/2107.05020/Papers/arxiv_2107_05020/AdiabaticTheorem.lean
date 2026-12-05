module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.AdiabaticIBP.IntegrationByParts
public import PaperLib.Analysis.Spectral.AdiabaticIBP.RieszSmoothness
public import Papers.arxiv_2107_05020.AdiabaticSpectrum

/-!
# Finite-Dimensional Quantum Adiabatic Theorem

This module formalizes the Quantum Adiabatic Theorem from Sections III-B and IV-A of
`arXiv:2107.05020v1` under standard Lean axioms using the Avron–Seiler–Yaffe–Joye
integration-by-parts estimate (`norm_adiabatic_ibp_le`):
1. Ground-state Riesz projector $P_0(s)$ for `rescaledGen H_f s`, local contour isolation under
   positive minimum spectral gap $g > 0$, self-adjointness, and $C^\infty$ smoothness on $[0, 1]$.
2. Quantitative $O(1/T)$ adiabatic tracking bound
   $\|(1 - P_0(1))|\psi_T(T)\rangle\| \le C / T$ (`norm_excited_tdseState_le`), ground-state
   overlap convergence $\lim_{T \to \infty} |\langle \psi_{\mathrm{fin}} | \psi_T(T) \rangle| = 1$
   (Eq. (20), `tendsto_norm_inner_ground_tdseState`), and final ground-energy convergence
   $\lim_{T \to \infty} \langle \psi_T(T) | H_f | \psi_T(T) \rangle = \lambda_0(1)$
   (`tendsto_expectationValue_tdseState`).

## Main declarations

- `Papers.arxiv_2107_05020.adiabaticGroundProjector`:
  instantaneous ground-state Riesz spectral projector $P_0(s)$.
- `Papers.arxiv_2107_05020.norm_excited_tdseState_le`:
  quantitative $O(1/T)$ adiabatic tracking bound $\|(1 - P_0(1))|\psi_T(T)\rangle\| \le C / T$.
- `Papers.arxiv_2107_05020.tendsto_norm_inner_ground_tdseState`:
  Quantum Adiabatic Theorem ground-state overlap limit (Eq. (20)).
- `Papers.arxiv_2107_05020.tendsto_expectationValue_tdseState`:
  convergence of expected final energy to $\lambda_0(1)$.

## Source correspondence

- `qaoa_ml.tex`:
  - Section III-B (`\label{eq:TDSE}`, lines 274–290) and Section IV-A (`\label{sec:sub_ae}`,
    Eqs. (20)–(21), lines 354–370).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric Set TauCeti TauCeti.Contour Topology
open scoped BigOperators ContDiff InnerProductSpace Real

namespace Papers.arxiv_2107_05020

private lemma isOffDiagonal_binary_doubleComm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Q K : Z →L[ℂ] Z} (hQ : Q * Q = Q) (hK0 : Q * K * Q = 0)
    (hK1 : (1 - Q) * K * (1 - Q) = 0) :
    (K * (1 - Q) - (1 - Q) * K) * (1 - Q) - (1 - Q) * (K * (1 - Q) - (1 - Q) * K) =
      (K * Q - Q * K) * Q - Q * (K * Q - Q * K) := by
  have h1 : Q * K + K * Q = K := by
    have hexp : (1 - Q) * K * (1 - Q) = K - (Q * K + K * Q) + Q * K * Q := by noncomm_ring
    rw [hK1, hK0, add_zero] at hexp
    have h2 := congrArg (fun x ↦ x + (Q * K + K * Q)) hexp
    simpa [sub_add_cancel] using h2
  have hidem : (1 - Q) * (1 - Q) = 1 - Q := by
    calc (1 - Q) * (1 - Q) = 1 - 2 • Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hQ, two_smul]; abel
  have hLHS :
      (K * (1 - Q) - (1 - Q) * K) * (1 - Q) - (1 - Q) * (K * (1 - Q) - (1 - Q) * K) = K := by
    calc (K * (1 - Q) - (1 - Q) * K) * (1 - Q) - (1 - Q) * (K * (1 - Q) - (1 - Q) * K)
        = K * ((1 - Q) * (1 - Q)) + ((1 - Q) * (1 - Q)) * K - 2 • ((1 - Q) * K * (1 - Q)) := by
          noncomm_ring
      _ = K * (1 - Q) + (1 - Q) * K := by rw [hidem, hK1, smul_zero, sub_zero]
      _ = 2 • K - (Q * K + K * Q) := by noncomm_ring
      _ = K := by rw [h1, two_smul]; abel
  have hRHS : (K * Q - Q * K) * Q - Q * (K * Q - Q * K) = K := by
    calc (K * Q - Q * K) * Q - Q * (K * Q - Q * K)
        = K * (Q * Q) + (Q * Q) * K - 2 • (Q * K * Q) := by noncomm_ring
      _ = K := by rw [hQ, hK0, smul_zero, sub_zero, add_comm, h1]
  exact hLHS.trans hRHS.symm

private lemma rescaledGen_eigenvector {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (s : ℝ) (k : Fin (2 ^ N)) :
    rescaledGen H_f s (adiabaticEigenstate hHf s k) =
      (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ)) • adiabaticEigenstate hHf s k := by
  rw [rescaledGen_def, smul_apply, adiabaticOp_apply,
    adiabaticHamiltonian_adiabaticEigenstate hHf s k, smul_smul]

private lemma mem_resolventSet_rescaledGen {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (s : ℝ) {z : ℂ}
    (hz : ∀ k : Fin (2 ^ N), z ≠ -Complex.I * (adiabaticEigenvalue hHf s k : ℂ)) :
    z ∈ resolventSet ℂ (rescaledGen H_f s) := by
  let b := fun k ↦ adiabaticEigenstate hHf s k
  let μ := fun k ↦ -Complex.I * (adiabaticEigenvalue hHf s k : ℂ)
  let Rlin : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
    { toFun := fun v ↦ ∑ k, (z - μ k)⁻¹ • ⟪b k, v⟫_ℂ • b k
      map_add' := fun u v ↦ by
        simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1; ring }
  let R := Rlin.toContinuousLinearMap
  set hbasis := (isSymmetric_adiabaticHamiltonian hHf s).eigenvectorBasis (finrank_qubitSpace N)
  have hsum_repr : ∀ v : QuantumInformation.QubitSpace N, ∑ k, ⟪b k, v⟫_ℂ • b k = v := fun v ↦ by
    have hb : ∀ k, ⟪b k, v⟫_ℂ • b k =
        ⟪hbasis (Fin.revPerm k), v⟫_ℂ • hbasis (Fin.revPerm k) := fun k ↦ by
      dsimp only [b]; rw [adiabaticEigenstate_def]; rfl
    simp_rw [hb]
    rw [Equiv.sum_comp Fin.revPerm (fun k ↦ ⟪hbasis k, v⟫_ℂ • hbasis k)]
    simpa [RCLike.inner_apply] using hbasis.sum_repr' v
  let hZ := algebraMap ℂ (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) z -
    rescaledGen H_f s
  have hR1 : R * hZ = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hRv : R (hZ v) = ∑ k, (z - μ k)⁻¹ • ⟪b k, (z • v - rescaledGen H_f s v)⟫_ℂ • b k :=
      rfl
    have hinner : ∀ k, ⟪b k, z • v - rescaledGen H_f s v⟫_ℂ = (z - μ k) * ⟪b k, v⟫_ℂ := fun k ↦ by
      rw [inner_sub_right, inner_smul_right]
      have hadj : ⟪b k, rescaledGen H_f s v⟫_ℂ = μ k * ⟪b k, v⟫_ℂ := by
        calc ⟪b k, rescaledGen H_f s v⟫_ℂ
            = ⟪ContinuousLinearMap.adjoint (rescaledGen H_f s) (b k), v⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = ⟪(star (rescaledGen H_f s)) (b k), v⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint]
          _ = ⟪(-rescaledGen H_f s) (b k), v⟫_ℂ := by
              rw [star_rescaledGen hHf s]
          _ = ⟪-(μ k • b k), v⟫_ℂ := by
              rw [neg_apply, rescaledGen_eigenvector hHf s k]
          _ = μ k * ⟪b k, v⟫_ℂ := by
              rw [inner_neg_left, inner_smul_left]
              simp [μ]
      rw [hadj]; ring
    simp only [mul_apply_eq_comp, one_apply_eq_self]
    rw [hRv]
    simp_rw [hinner, smul_smul]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hsum_repr v)
    rw [inv_mul_cancel_left₀ (sub_ne_zero.mpr (hz k))]
  have hR2 : hZ * R = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [mul_apply_eq_comp, one_apply_eq_self]
    change z • R v - rescaledGen H_f s (R v) = v
    have hRv : R v = ∑ k, (z - μ k)⁻¹ • ⟪b k, v⟫_ℂ • b k := rfl
    rw [hRv, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ k, z • ((z - μ k)⁻¹ • ⟪b k, v⟫_ℂ • b k) -
        rescaledGen H_f s ((z - μ k)⁻¹ • ⟪b k, v⟫_ℂ • b k) = ⟪b k, v⟫_ℂ • b k := fun k ↦ by
      rw [map_smul, map_smul, rescaledGen_eigenvector hHf s k]
      change z • ((z - μ k)⁻¹ • ⟪b k, v⟫_ℂ • b k) -
          ((z - μ k)⁻¹ • ⟪b k, v⟫_ℂ • (μ k • b k)) = ⟪b k, v⟫_ℂ • b k
      simp only [smul_smul, ← sub_smul]
      congr 1
      have hnz : z - μ k ≠ 0 := sub_ne_zero.mpr (hz k)
      field_simp
    simp_rw [hterm]
    exact hsum_repr v
  exact ⟨⟨hZ, R, hR2, hR1⟩, rfl⟩

private lemma resolvent_apply_rescaledGen_eigenvector {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (s : ℝ) {k : Fin (2 ^ N)} {z : ℂ}
    (hz : z ∈ resolventSet ℂ (rescaledGen H_f s)) :
    resolvent (rescaledGen H_f s) z (adiabaticEigenstate hHf s k) =
      (z - (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ)))⁻¹ •
        adiabaticEigenstate hHf s k := by
  let b := adiabaticEigenstate hHf s k
  let μ := -Complex.I * (adiabaticEigenvalue hHf s k : ℂ)
  have hlin : (algebraMap ℂ
      (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) z -
      rescaledGen H_f s) b = (z - μ) • b := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      rescaledGen_eigenvector hHf s k, sub_smul]
  have hm := congrArg (fun T ↦ T b) (spectrum.resolvent_eq hz ▸ hz.val_inv_mul :
    resolvent (rescaledGen H_f s) z *
      (algebraMap ℂ _ z - rescaledGen H_f s) = 1)
  rw [mul_apply_eq_comp, one_apply_eq_self, hlin, map_smul] at hm
  have hne : z - μ ≠ 0 := by
    intro h0
    have hz_eq : z = μ := sub_eq_zero.mp h0
    subst hz_eq
    have hker : (algebraMap ℂ
        (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) μ -
        rescaledGen H_f s) b = 0 := by
      rw [hlin, sub_self, zero_smul]
    have h1 := congrArg (fun T ↦ T b) hz.val_inv_mul
    rw [mul_apply_eq_comp, hker, map_zero, one_apply_eq_self] at h1
    have hn : ‖b‖ = 1 := (isNormalizedState_adiabaticEigenstate hHf s k).norm_eq_one
    rw [← h1, norm_zero] at hn
    exact zero_ne_one hn
  calc resolvent (rescaledGen H_f s) z b
      = (z - μ)⁻¹ • ((z - μ) • resolvent (rescaledGen H_f s) z b) := (inv_smul_smul₀ hne _).symm
    _ = (z - μ)⁻¹ • b := by rw [hm]

private lemma rieszProjection_apply_eigenstate {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (s : ℝ) {C : Cycle} (hC : C.IsIn (resolventSet ℂ (rescaledGen H_f s)))
    (k : Fin (2 ^ N)) :
    ((rescaledGen H_f s).toLinearMap.toPMap ⊤).rieszProjection C (adiabaticEigenstate hHf s k) =
      (Cycle.windingNumber (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ)) C) •
        adiabaticEigenstate hHf s k := by
  let G := rescaledGen H_f s
  let b := adiabaticEigenstate hHf s k
  let μ := -Complex.I * (adiabaticEigenvalue hHf s k : ℂ)
  have hnot_tr : μ ∉ Cycle.trace C := fun htr ↦ by
    have hres := Cycle.isIn_iff.mp hC htr
    have hm := congrArg (fun T ↦ T b) hres.val_inv_mul
    have hlin : (algebraMap ℂ
        (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) μ - G) b = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        rescaledGen_eigenvector hHf s k, sub_self]
    rw [mul_apply_eq_comp, hlin, map_zero, one_apply_eq_self] at hm
    have hn : ‖b‖ = 1 := (isNormalizedState_adiabaticEigenstate hHf s k).norm_eq_one
    rw [← hm, norm_zero] at hn
    exact zero_ne_one hn
  have hR_cont : ContinuousOn (resolvent G) (Cycle.trace C) :=
    ((G.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff G z).mpr
        (Cycle.isIn_iff.mp hC hz)).congr
      fun _ hz ↦ (ContinuousLinearMap.resolvent_toPMap_top G (Cycle.isIn_iff.mp hC hz)).symm
  have hproj_eq :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (resolvent G) C =
        (G.toLinearMap.toPMap ⊤).rieszProjection C := by
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
    exact Cycle.integral_congr fun z hz ↦ by
      rw [one_smul, ContinuousLinearMap.resolvent_toPMap_top G (Cycle.isIn_iff.mp hC hz)]
  let ev := ContinuousLinearMap.apply ℂ (QuantumInformation.QubitSpace N) b
  rw [← hproj_eq, smul_apply]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ev (Cycle.integral (resolvent G) C) = _
  rw [← Cycle.integral_comp_comm
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hR_cont hγ) ev,
    Cycle.integral_congr (f := fun z ↦ ev (resolvent G z))
      (g := fun z ↦ (z - μ)⁻¹ • b)
      fun z hz ↦ resolvent_apply_rescaledGen_eigenvector hHf s (Cycle.isIn_iff.mp hC hz),
    Cycle.integral_smul_const, smul_smul,
    ← Cycle.windingNumber_eq_integral_of_not_mem_trace C hnot_tr]

/-- Instantaneous ground-state Riesz projector $P_0(s)$ onto the non-degenerate ground state of
$\tilde{H}(s)$ when $0 < g$. -/
noncomputable def adiabaticGroundProjector {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (s : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  let g := adiabaticMinGap hHf hN
  let k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  ((rescaledGen H_f s).toLinearMap.toPMap ⊤).rieszProjection
    (circleCycle (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) (g / 2))

private lemma isSpectralCycle_ground_near {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {s₀ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hclose : |adiabaticEigenvalue hHf s
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ -
      adiabaticEigenvalue hHf s₀
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩| <
        adiabaticMinGap hHf hN / 6) :
    let g := adiabaticMinGap hHf hN
    let k₀ : Fin (2 ^ N) :=
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
    let C₀ := circleCycle (-Complex.I * (adiabaticEigenvalue hHf s₀ k₀ : ℂ)) (g / 2)
    ((rescaledGen H_f s).toLinearMap.toPMap ⊤).IsSpectralCycle
      {-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)} C₀ := by
  intro g k₀ C₀
  set k₁ : Fin (2 ^ N) :=
    ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  have hdist0 : dist (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ))
      (-Complex.I * (adiabaticEigenvalue hHf s₀ k₀ : ℂ)) < g / 6 := by
    rw [Complex.dist_eq, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hclose
  have hdist_ge : ∀ k : Fin (2 ^ N), k ≠ k₀ →
      5 * g / 6 < dist (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ))
        (-Complex.I * (adiabaticEigenvalue hHf s₀ k₀ : ℂ)) := fun k hk ↦ by
    have hk1 : k₁ ≤ k := Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0))
    have hgap_k : g ≤ adiabaticEigenvalue hHf s k - adiabaticEigenvalue hHf s k₀ := by
      have h1 := adiabaticMinGap_le hHf hN hs
      have h2 := monotone_adiabaticEigenvalue hHf s hk1
      rw [adiabaticSpectralGap_def] at h1
      change g ≤ adiabaticEigenvalue hHf s k₁ - adiabaticEigenvalue hHf s k₀ at h1
      linarith
    have hdk : g ≤ dist (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ))
        (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) := by
      rw [Complex.dist_eq, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg.le.trans hgap_k)]
      exact hgap_k
    rw [dist_comm] at hdist0
    linarith [dist_triangle (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ))
      (-Complex.I * (adiabaticEigenvalue hHf s₀ k₀ : ℂ))
      (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ))]
  have hCin : C₀.IsIn (resolventSet ℂ (rescaledGen H_f s)) := by
    rw [Cycle.isIn_iff]
    intro z hz
    rw [Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos (by positivity)] at hz
    refine mem_resolventSet_rescaledGen hHf s fun k hzk ↦ ?_
    subst hzk
    rcases eq_or_ne k k₀ with rfl | hne
    · linarith
    · linarith [hdist_ge k hne]
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mpr (Cycle.isIn_iff.mp hCin hz)
      subset_spectrum := by
        rw [ContinuousLinearMap.spectrum_toPMap_top, singleton_subset_iff]
        intro hmem
        set hb := adiabaticEigenstate hHf s k₀
        have hm := congrArg (fun T ↦ T hb) hmem.val_inv_mul
        have hlin : (algebraMap ℂ
            (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N)
            (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) - rescaledGen H_f s) hb = 0 := by
          rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
            rescaledGen_eigenvector hHf s k₀, sub_self]
        rw [mul_apply_eq_comp, hlin, map_zero, one_apply_eq_self] at hm
        have hn : ‖hb‖ = 1 := (isNormalizedState_adiabaticEigenstate hHf s k₀).norm_eq_one
        rw [← hm, norm_zero] at hn
        exact zero_ne_one hn
      isCompact := isCompact_singleton
      isClosed_sdiff := by
        have hsub : ((rescaledGen H_f s).toLinearMap.toPMap ⊤).spectrum ⊆
            Set.range (fun k ↦ -Complex.I * (adiabaticEigenvalue hHf s k : ℂ)) := by
          intro z hz
          rw [ContinuousLinearMap.spectrum_toPMap_top] at hz
          by_contra hnr
          exact hz (mem_resolventSet_rescaledGen hHf s fun k hzk ↦ hnr ⟨k, hzk.symm⟩)
        exact ((Set.finite_range _).subset hsub).sdiff.isClosed
      windingNumber_eq_one := fun z hz ↦ by
        rw [mem_singleton_iff.mp hz]
        exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by linarith)
      windingNumber_eq_zero := fun z ⟨hzspec, hzne⟩ ↦ by
        rw [ContinuousLinearMap.spectrum_toPMap_top] at hzspec
        have hex : ∃ k : Fin (2 ^ N), z = -Complex.I * (adiabaticEigenvalue hHf s k : ℂ) := by
          by_contra hnr
          exact hzspec (mem_resolventSet_rescaledGen hHf s fun k hzk ↦ hnr ⟨k, hzk⟩)
        obtain ⟨k, rfl⟩ := hex
        have hne : k ≠ k₀ := fun hk ↦ hzne (by rw [hk, mem_singleton_iff])
        exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by positivity)
          (by linarith [hdist_ge k hne]) }

private lemma sum_inner_adiabaticEigenstate {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (s : ℝ) (v : QuantumInformation.QubitSpace N) :
    ∑ k : Fin (2 ^ N), ⟪adiabaticEigenstate hHf s k, v⟫_ℂ • adiabaticEigenstate hHf s k = v := by
  set hbasis := (isSymmetric_adiabaticHamiltonian hHf s).eigenvectorBasis (finrank_qubitSpace N)
  have hb : ∀ k, ⟪adiabaticEigenstate hHf s k, v⟫_ℂ • adiabaticEigenstate hHf s k =
      ⟪hbasis (Fin.revPerm k), v⟫_ℂ • hbasis (Fin.revPerm k) := fun k ↦ by
    rw [adiabaticEigenstate_def]; rfl
  simp_rw [hb]
  rw [Equiv.sum_comp Fin.revPerm (fun k ↦ ⟪hbasis k, v⟫_ℂ • hbasis k)]
  simpa [RCLike.inner_apply] using hbasis.sum_repr' v

private lemma adiabaticGroundProjector_apply {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : QuantumInformation.QubitSpace N) :
    adiabaticGroundProjector hHf hN s v =
      ⟪adiabaticEigenstate hHf s
          ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩,
        v⟫_ℂ •
        adiabaticEigenstate hHf s
          ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ := by
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set k₁ : Fin (2 ^ N) :=
    ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set g := adiabaticMinGap hHf hN
  set C := circleCycle (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) (g / 2)
  have hsc := isSpectralCycle_ground_near hHf hN hg hs
    (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
  have hC : C.IsIn (resolventSet ℂ (rescaledGen H_f s)) := Cycle.isIn_iff.mpr fun z hz ↦
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mp
      (Cycle.isIn_iff.mp hsc.isIn_resolventSet hz)
  have hP_eig : ∀ k : Fin (2 ^ N),
      adiabaticGroundProjector hHf hN s (adiabaticEigenstate hHf s k) =
        if k = k₀ then adiabaticEigenstate hHf s k₀ else 0 := fun k ↦ by
    dsimp only [adiabaticGroundProjector]
    rw [rieszProjection_apply_eigenstate hHf s hC k]
    rcases eq_or_ne k k₀ with rfl | hne
    · simp only [↓reduceIte]
      rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_self]; exact div_pos hg (by norm_num)), one_smul]
    · simp only [hne, ↓reduceIte]
      have hk1 : k₁ ≤ k := Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
      have hgap_k : g ≤ adiabaticEigenvalue hHf s k - adiabaticEigenvalue hHf s k₀ := by
        have h1 := adiabaticMinGap_le hHf hN hs
        have h2 := monotone_adiabaticEigenvalue hHf s hk1
        rw [adiabaticSpectralGap_def] at h1
        change g ≤ adiabaticEigenvalue hHf s k₁ - adiabaticEigenvalue hHf s k₀ at h1
        linarith
      have hdist : g / 2 < dist (-Complex.I * (adiabaticEigenvalue hHf s k : ℂ))
          (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) := by
        rw [Complex.dist_eq, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg.le.trans hgap_k)]
        linarith
      rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (div_pos hg (by norm_num)).le hdist,
        zero_smul]
  conv_lhs => rw [← sum_inner_adiabaticEigenstate hHf s v]
  rw [map_sum]
  simp only [map_smul, hP_eig, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isProjectionPartition_and_sa_ground {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let P : Fin 2 → ℝ → QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
      fun j t ↦ ContinuousLinearMap.binaryPartition (adiabaticGroundProjector hHf hN t) j
    ContinuousLinearMap.IsProjectionPartition (fun j ↦ P j s) ∧
      (∀ j, IsSelfAdjoint (P j s)) ∧
      (∀ j, rescaledGen H_f s * P j s = P j s * rescaledGen H_f s) := by
  intro P
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set b₀ := adiabaticEigenstate hHf s k₀
  have hsc := isSpectralCycle_ground_near hHf hN hg hs
    (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
  have hidem : adiabaticGroundProjector hHf hN s * adiabaticGroundProjector hHf hN s =
      adiabaticGroundProjector hHf hN s := LinearPMap.rieszProjection_mul_self hsc
  have hP0_sa : IsSelfAdjoint (adiabaticGroundProjector hHf hN s) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪adiabaticGroundProjector hHf hN s u, v⟫_ℂ =
      ⟪u, adiabaticGroundProjector hHf hN s v⟫_ℂ
    rw [adiabaticGroundProjector_apply hHf hN hg hs u,
      adiabaticGroundProjector_apply hHf hN hg hs v,
      inner_smul_left, inner_smul_right, inner_conj_symm u b₀, mul_comm]
  have hP0_comm : rescaledGen H_f s * adiabaticGroundProjector hHf hN s =
      adiabaticGroundProjector hHf hN s * rescaledGen H_f s :=
    ContinuousLinearMap.rieszProjection_comm (Cycle.isIn_iff.mpr fun z hz ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mp
        (Cycle.isIn_iff.mp hsc.isIn_resolventSet hz))
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by
    match j with | ⟨0, _⟩ => exact .inl rfl | ⟨1, _⟩ => exact .inr rfl
  refine ⟨ContinuousLinearMap.isProjectionPartition_binaryPartition hidem, fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases hfin2 j with rfl | rfl
    · dsimp only [P]; rw [ContinuousLinearMap.binaryPartition_zero]; exact hP0_sa
    · dsimp only [P]
      rw [ContinuousLinearMap.binaryPartition_one, isSelfAdjoint_iff, star_sub, star_one,
        hP0_sa.star_eq]
  · rcases hfin2 j with rfl | rfl
    · dsimp only [P]; rw [ContinuousLinearMap.binaryPartition_zero]; exact hP0_comm
    · dsimp only [P]
      rw [ContinuousLinearMap.binaryPartition_one, mul_sub, sub_mul, mul_one, one_mul, hP0_comm]

private lemma contDiffOn_adiabaticGroundProjector {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN) :
    ContDiffOn ℝ ∞ (adiabaticGroundProjector hHf hN) (Icc (0 : ℝ) 1) := by
  intro s₀ hs₀
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set g := adiabaticMinGap hHf hN
  set C₀ := circleCycle (-Complex.I * (adiabaticEigenvalue hHf s₀ k₀ : ℂ)) (g / 2)
  have hsc₀ := isSpectralCycle_ground_near hHf hN hg hs₀
    (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
  have hC₀_in : C₀.IsIn (resolventSet ℂ (rescaledGen H_f s₀)) := Cycle.isIn_iff.mpr fun z hz ↦
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mp
      (Cycle.isIn_iff.mp hsc₀.isIn_resolventSet hz)
  have hclose_nhds : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀,
      |adiabaticEigenvalue hHf s k₀ - adiabaticEigenvalue hHf s₀ k₀| < g / 6 :=
    (continuous_adiabaticEigenvalue hHf k₀).continuousWithinAt.eventually
      (Metric.ball_mem_nhds _ (div_pos hg (by norm_num)))
  have hev : adiabaticGroundProjector hHf hN =ᶠ[𝓝[Icc (0 : ℝ) 1] s₀]
      fun s ↦ ((rescaledGen H_f s).toLinearMap.toPMap ⊤).rieszProjection C₀ := by
    filter_upwards [self_mem_nhdsWithin, hclose_nhds] with s hs hclose
    have hsc_s := isSpectralCycle_ground_near hHf hN hg hs
      (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
    have hsc_C₀ := isSpectralCycle_ground_near hHf hN hg hs hclose
    exact LinearPMap.rieszProjection_eq_of_isSpectralCycle hsc_s hsc_C₀
  have hop : ContDiffAt ℝ ∞
      (fun T : QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N ↦
        (T.toLinearMap.toPMap ⊤).rieszProjection C₀) (rescaledGen H_f s₀) :=
    (ContinuousLinearMap.contDiffOn_rieszProjection_op C₀).contDiffAt
      ((ContinuousLinearMap.isOpen_setOf_isIn_resolventSet C₀).mem_nhds hC₀_in)
  exact (hop.comp_contDiffWithinAt s₀
    ((contDiff_rescaledGen H_f).contDiffWithinAt)).congr_of_eventuallyEq hev rfl

private lemma groundState_eq_adiabaticGroundProjector_apply {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {ψ : QuantumInformation.QubitSpace N}
    (hψ : adiabaticHamiltonian H_f s ψ =
      ((adiabaticEigenvalue hHf s
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ : ℝ) :
          ℂ) • ψ) :
    adiabaticGroundProjector hHf hN s ψ = ψ := by
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set k₁ : Fin (2 ^ N) :=
    ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  have hzero : ∀ k : Fin (2 ^ N), k ≠ k₀ → ⟪adiabaticEigenstate hHf s k, ψ⟫_ℂ = 0 := fun k hne ↦ by
    have hk1 : k₁ ≤ k := Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
    have hgap_k : adiabaticMinGap hHf hN ≤
        adiabaticEigenvalue hHf s k - adiabaticEigenvalue hHf s k₀ := by
      have h1 := adiabaticMinGap_le hHf hN hs
      have h2 := monotone_adiabaticEigenvalue hHf s hk1
      rw [adiabaticSpectralGap_def] at h1
      change adiabaticMinGap hHf hN ≤ adiabaticEigenvalue hHf s k₁ - adiabaticEigenvalue hHf s k₀
        at h1
      linarith
    have hne_eig : ((adiabaticEigenvalue hHf s k - adiabaticEigenvalue hHf s k₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    have hrel :
        ((adiabaticEigenvalue hHf s k : ℝ) : ℂ) * ⟪adiabaticEigenstate hHf s k, ψ⟫_ℂ =
          ((adiabaticEigenvalue hHf s k₀ : ℝ) : ℂ) * ⟪adiabaticEigenstate hHf s k, ψ⟫_ℂ := by
      calc ((adiabaticEigenvalue hHf s k : ℝ) : ℂ) * ⟪adiabaticEigenstate hHf s k, ψ⟫_ℂ
          = ⟪((adiabaticEigenvalue hHf s k : ℝ) : ℂ) • adiabaticEigenstate hHf s k, ψ⟫_ℂ := by
            rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪adiabaticHamiltonian H_f s (adiabaticEigenstate hHf s k), ψ⟫_ℂ := by
            rw [adiabaticHamiltonian_adiabaticEigenstate hHf s k]
        _ = ⟪adiabaticEigenstate hHf s k, adiabaticHamiltonian H_f s ψ⟫_ℂ :=
            (isSymmetric_adiabaticHamiltonian hHf s) _ _
        _ = ((adiabaticEigenvalue hHf s k₀ : ℝ) : ℂ) * ⟪adiabaticEigenstate hHf s k, ψ⟫_ℂ := by
            rw [hψ, inner_smul_right]
    have hmul :
        ((adiabaticEigenvalue hHf s k - adiabaticEigenvalue hHf s k₀ : ℝ) : ℂ) *
          ⟪adiabaticEigenstate hHf s k, ψ⟫_ℂ = 0 := by
      rw [Complex.ofReal_sub, sub_mul, hrel, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne_eig
  rw [adiabaticGroundProjector_apply hHf hN hg hs ψ]
  conv_rhs => rw [← sum_inner_adiabaticEigenstate hHf s ψ]
  symm
  refine Finset.sum_eq_single k₀ (fun k _ hne ↦ by rw [hzero k hne, zero_smul])
    fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀

private lemma norm_sub_groundProjector_le {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : QuantumInformation.QubitSpace N) :
    ‖(1 - adiabaticGroundProjector hHf hN s) v‖ ≤ ‖v‖ := by
  set P₀ := adiabaticGroundProjector hHf hN s
  have hpart := (isProjectionPartition_and_sa_ground hHf hN hg hs).1
  have h10 : (1 - P₀) * P₀ = 0 := by
    have h := hpart.mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)
    dsimp only at h
    rwa [ContinuousLinearMap.binaryPartition_one, ContinuousLinearMap.binaryPartition_zero] at h
  have horth : ⟪(1 - P₀) v, P₀ v⟫_ℂ = 0 := by
    have hsa := (isProjectionPartition_and_sa_ground hHf hN hg hs).2.1 1
    dsimp only at hsa
    rw [ContinuousLinearMap.binaryPartition_one] at hsa
    have hs1 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) v (P₀ v)
    have h10v : (1 - P₀) (P₀ v) = 0 := by rw [← mul_apply_eq_comp, h10]; rfl
    change ⟪(1 - P₀) v, P₀ v⟫_ℂ = ⟪v, (1 - P₀) (P₀ v)⟫_ℂ at hs1
    rw [h10v, inner_zero_right] at hs1
    exact hs1
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((1 - P₀) v) (P₀ v) horth
  have hsum : (1 - P₀) v + P₀ v = v := by simp
  rw [hsum] at hpyth
  simp only [← sq] at hpyth
  nlinarith [norm_nonneg ((1 - P₀) v), norm_nonneg v, sq_nonneg ‖P₀ v‖]

/-- **Quantitative $O(1/T)$ Adiabatic Theorem (Avron–Seiler–Yaffe–Joye)**: if the minimum spectral
gap $g = \min_{0 \le \tau \le 1}(\lambda_1(\tau) - \lambda_0(\tau))$ is positive, then there
exists a constant $C \ge 0$ (depending only on $H_f$) such that for every $T > 0$ and every
normalized initial ground state $|\psi_{\mathrm{init}}\rangle$ of $\tilde{H}(0) = H_B$, the excited
component at time $t = T$ satisfies $\|(1 - P_0(1))|\psi_T(T)\rangle\| \le C / T$. -/
theorem norm_excited_tdseState_le {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T) {ψ_init : QuantumInformation.QubitSpace N},
      QuantumInformation.IsNormalizedState ψ_init →
      adiabaticHamiltonian H_f 0 ψ_init =
        ((adiabaticEigenvalue hHf 0
          ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ : ℝ) :
            ℂ) • ψ_init →
      ‖(1 - adiabaticGroundProjector hHf hN 1) (tdseState H_f hT ψ_init T)‖ ≤ C / T := by
  let P₀ := adiabaticGroundProjector hHf hN
  let P : Fin 2 → ℝ → QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
    fun j t ↦ ContinuousLinearMap.binaryPartition (P₀ t) j
  let G := rescaledGen H_f
  let K := ContinuousLinearMap.katoGenerator P 0 1
  have hP₀_cont : ContDiffOn ℝ ∞ P₀ (Icc 0 1) := contDiffOn_adiabaticGroundProjector hHf hN hg
  have hP0_eq : P 0 = P₀ := funext fun t ↦ ContinuousLinearMap.binaryPartition_zero (P₀ t)
  have hP1_eq : P 1 = fun t ↦ 1 - P₀ t :=
    funext fun t ↦ ContinuousLinearMap.binaryPartition_one (P₀ t)
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by
    match j with | ⟨0, _⟩ => exact .inl rfl | ⟨1, _⟩ => exact .inr rfl
  have hP_reg : ∀ j : Fin 2, ContDiffOn ℝ ∞ (P j) (Icc 0 1) := fun j ↦ by
    rcases hfin2 j with rfl | rfl
    · rw [hP0_eq]; exact hP₀_cont
    · rw [hP1_eq]; exact contDiffOn_const.sub hP₀_cont
  have hP_reg1 : ∀ j : Fin 2, ContDiffOn ℝ 1 (P j) (Icc 0 1) :=
    fun j ↦ (hP_reg j).of_le (by exact_mod_cast le_top)
  have hK_reg : ContDiffOn ℝ ∞ K (Icc 0 1) :=
    ContinuousLinearMap.contDiffOn_katoGenerator zero_lt_one (m := ∞)
      (fun j ↦ by simpa using hP_reg j)
  have hG_reg : ContDiffOn ℝ ∞ G (Icc 0 1) := (contDiff_rescaledGen H_f).contDiffOn
  have hP_part : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousLinearMap.IsProjectionPartition (fun j ↦ P j s) :=
    fun s hs ↦ (isProjectionPartition_and_sa_ground hHf hN hg hs).1
  have hP_sa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, IsSelfAdjoint (P j s) :=
    fun s hs j ↦ (isProjectionPartition_and_sa_ground hHf hN hg hs).2.1 j
  have hG_comm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, G s * P j s = P j s * G s :=
    fun s hs j ↦ (isProjectionPartition_and_sa_ground hHf hN hg hs).2.2 j
  have hK_off : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousLinearMap.IsOffDiagonal (fun j ↦ P j s) (K s) :=
    fun s hs ↦ ContinuousLinearMap.isOffDiagonal_katoGenerator zero_lt_one hP_part hs
      fun j ↦ (hP_reg1 j).differentiableOn one_ne_zero s hs
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set g := adiabaticMinGap hHf hN
  let R₀ : ℝ → QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
    fun s ↦ ContinuousLinearMap.rieszCommutatorInv (G s)
      (circleCycle (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) (g / 2))
      (K s * P₀ s - P₀ s * K s)
  let R : Fin 2 → ℝ → QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
    fun _ ↦ R₀
  have hR₀_reg : ContDiffOn ℝ ∞ R₀ (Icc 0 1) := fun s₀ hs₀ ↦ by
    set C₀ := circleCycle (-Complex.I * (adiabaticEigenvalue hHf s₀ k₀ : ℂ)) (g / 2)
    have hsc₀ := isSpectralCycle_ground_near hHf hN hg hs₀
      (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
    have hC₀_in : C₀.IsIn (resolventSet ℂ (rescaledGen H_f s₀)) := Cycle.isIn_iff.mpr fun z hz ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mp
        (Cycle.isIn_iff.mp hsc₀.isIn_resolventSet hz)
    have hclose_nhds : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀,
        |adiabaticEigenvalue hHf s k₀ - adiabaticEigenvalue hHf s₀ k₀| < g / 6 :=
      (continuous_adiabaticEigenvalue hHf k₀).continuousWithinAt.eventually
        (Metric.ball_mem_nhds _ (div_pos hg (by norm_num)))
    let Φ : (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) ×
        (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) →
        (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) :=
      fun p ↦ ContinuousLinearMap.rieszCommutatorInv p.1 C₀ p.2
    have hev : R₀ =ᶠ[𝓝[Icc (0 : ℝ) 1] s₀]
        Φ ∘ (fun s ↦ (G s, K s * P₀ s - P₀ s * K s)) := by
      filter_upwards [self_mem_nhdsWithin, hclose_nhds] with s hs hclose
      have hsc_s := isSpectralCycle_ground_near hHf hN hg hs
        (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
      have hsc_C₀ := isSpectralCycle_ground_near hHf hN hg hs hclose
      exact ContinuousLinearMap.rieszCommutatorInv_eq_of_isSpectralCycle hsc_s hsc_C₀ _
    have hB_reg : ContDiffWithinAt ℝ ∞ (fun s ↦ K s * P₀ s - P₀ s * K s) (Icc 0 1) s₀ :=
      (((hK_reg s₀ hs₀).mul (hP₀_cont s₀ hs₀)).sub ((hP₀_cont s₀ hs₀).mul (hK_reg s₀ hs₀)))
    have hop : ContDiffAt ℝ ∞ Φ (G s₀, K s₀ * P₀ s₀ - P₀ s₀ * K s₀) :=
      (ContinuousLinearMap.contDiffOn_rieszCommutatorInv_op C₀).contDiffAt
        (((ContinuousLinearMap.isOpen_setOf_isIn_resolventSet C₀).prod isOpen_univ).mem_nhds
          ⟨hC₀_in, mem_univ _⟩)
    exact (hop.comp_contDiffWithinAt s₀ ((hG_reg s₀ hs₀).prodMk hB_reg)).congr_of_eventuallyEq
      hev rfl
  have hR_reg : ∀ j : Fin 2, ContDiffOn ℝ 1 (R j) (Icc 0 1) :=
    fun _ ↦ hR₀_reg.of_le (by exact_mod_cast le_top)
  have hR_comm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s) := by
    intro s hs j
    have hsc := isSpectralCycle_ground_near hHf hN hg hs
      (by rw [sub_self, abs_zero]; exact div_pos hg (by norm_num))
    have hC_in : (circleCycle (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) (g / 2)).IsIn
        (resolventSet ℂ (G s)) := Cycle.isIn_iff.mpr fun z hz ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mp
        (Cycle.isIn_iff.mp hsc.isIn_resolventSet hz)
    have hP0_eq' : ((G s).toLinearMap.toPMap ⊤).rieszProjection
        (circleCycle (-Complex.I * (adiabaticEigenvalue hHf s k₀ : ℂ)) (g / 2)) = P₀ s := rfl
    have hcomm0 : G s * R₀ s - R₀ s * G s =
        (K s * P₀ s - P₀ s * K s) * P₀ s - P₀ s * (K s * P₀ s - P₀ s * K s) := by
      simpa only [R₀, hP0_eq'] using
        ContinuousLinearMap.mul_rieszCommutatorInv_doubleComm_sub hC_in (K s)
    rcases hfin2 j with rfl | rfl
    · dsimp only [R, P]; rw [ContinuousLinearMap.binaryPartition_zero]; exact hcomm0
    · have hQ_idem : P₀ s * P₀ s = P₀ s := by
        simpa only [P, ContinuousLinearMap.binaryPartition_zero] using (hP_part s hs).mul_self 0
      have hK0 : P₀ s * K s * P₀ s = 0 := by
        simpa only [P, ContinuousLinearMap.binaryPartition_zero] using
          (ContinuousLinearMap.isOffDiagonal_iff.mp (hK_off s hs)) 0
      have hK1 : (1 - P₀ s) * K s * (1 - P₀ s) = 0 := by
        simpa only [P, ContinuousLinearMap.binaryPartition_one] using
          (ContinuousLinearMap.isOffDiagonal_iff.mp (hK_off s hs)) 1
      dsimp only [R, P]
      rw [ContinuousLinearMap.binaryPartition_one, hcomm0]
      exact (isOffDiagonal_binary_doubleComm hQ_idem hK0 hK1).symm
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨s₁, -, hs₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hR₀_reg.continuousOn.norm)
  obtain ⟨s₂, -, hs₂⟩ := isCompact_Icc.exists_isMaxOn hne
    ((hK_reg.continuousOn.mul hR₀_reg.continuousOn).norm)
  obtain ⟨s₃, -, hs₃⟩ := isCompact_Icc.exists_isMaxOn hne
    ((hR₀_reg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)).norm)
  set C₀ : ℝ := max (‖R₀ s₁‖) (max ‖K s₂ * R₀ s₂‖ ‖derivWithin R₀ (Icc 0 1) s₃‖)
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (le_max_left _ _)
  have hR_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j : Fin 2, ‖R j s‖ ≤ 2 * C₀ := fun s hs ↦ by
    rw [Fin.sum_univ_two]
    have hle : ‖R₀ s‖ ≤ C₀ := (hs₁ hs).trans (le_max_left _ _)
    linarith
  have hKR_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j : Fin 2, ‖K s * R j s‖ ≤ 2 * C₀ := fun s hs ↦ by
    rw [Fin.sum_univ_two]
    have hle : ‖K s * R₀ s‖ ≤ C₀ := (hs₂ hs).trans ((le_max_left _ _).trans (le_max_right _ _))
    linarith
  have hR'_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j : Fin 2, ‖derivWithin (R j) (Icc 0 1) s‖ ≤ 2 * C₀ :=
    fun s hs ↦ by
      rw [Fin.sum_univ_two]
      have hle : ‖derivWithin R₀ (Icc 0 1) s‖ ≤ C₀ :=
        (hs₃ hs).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith
  refine ⟨4 * C₀, mul_nonneg (by norm_num) hC₀_nn, fun {T} hT {ψ_init} hnorm hinit ↦ ?_⟩
  set ε : ℝ := T⁻¹
  have hε : 0 < ε := inv_pos.mpr hT
  have hX_unit : ∀ u v, 0 ≤ v → v ≤ u → u ≤ 1 →
      ‖linearPropagator (extendIcc 0 1 zero_le_one (fun w ↦ ε⁻¹ • G w)) u v‖ ≤ 1 :=
    fun u v _ _ _ ↦ by
      have hu := linearPropagator_mem_unitary_of_skew
        (continuous_extendIcc_of_continuousOn zero_le_one
          ((hG_reg.continuousOn.const_smul ε⁻¹)))
        (fun w ↦ by
          rw [extendIcc_apply, Pi.smul_apply, star_smul, star_trivial, star_rescaledGen hHf,
            smul_neg]) u v
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]
        exact (ContinuousLinearMap.norm_map_of_mem_unitary hu x).le
  have hY_unit : ∀ u v, 0 ≤ v → v ≤ u → u ≤ 1 →
      ‖linearPropagator (extendIcc 0 1 zero_le_one (fun w ↦ ε⁻¹ • G w + K w)) u v‖ ≤ 1 :=
    fun u v _ _ _ ↦ by
      have hK_cont := ContinuousLinearMap.continuousOn_katoGenerator zero_lt_one hP_reg1
      have hu := linearPropagator_mem_unitary_of_skew
        (continuous_extendIcc_of_continuousOn zero_le_one ((hG_reg.continuousOn.const_smul ε⁻¹).add
          hK_cont))
        (fun w ↦ by
          rw [extendIcc_apply, Pi.add_apply, Pi.smul_apply, star_add, star_smul, star_trivial,
            star_rescaledGen hHf, smul_neg,
            ContinuousLinearMap.star_katoGenerator_eq_neg zero_lt_one hP_part hP_sa
              (Set.projIcc 0 1 zero_le_one w).2
              (fun j ↦ (hP_reg1 j).differentiableOn one_ne_zero _
                (Set.projIcc 0 1 zero_le_one w).2),
            neg_add]) u v
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]
        exact (ContinuousLinearMap.norm_map_of_mem_unitary hu x).le
  have hibp := ContinuousLinearMap.norm_adiabatic_ibp_le (a := 0) (b := 1) (r := 0) (t := 1)
    (C₀ := C₀) (C₁ := 1) (C₂ := 1) zero_lt_one le_rfl zero_le_one le_rfl hε
    hG_reg.continuousOn hK_reg.continuousOn hP_part hK_off hR_reg hR_comm hR_bd hKR_bd hR'_bd
    hX_unit hY_unit
  dsimp only at hibp
  have hibp' :
      ‖linearPropagator (extendIcc 0 1 zero_le_one (fun u ↦ ε⁻¹ • G u)) 1 0 -
          linearPropagator (extendIcc 0 1 zero_le_one (fun u ↦ ε⁻¹ • G u + K u)) 1 0‖ ≤
        4 * C₀ / T := by
    refine hibp.trans_eq ?_
    dsimp only [ε]
    ring
  let X := linearPropagator (extendIcc 0 1 zero_le_one (fun u ↦ ε⁻¹ • G u))
  let Y := linearPropagator (extendIcc 0 1 zero_le_one (fun u ↦ ε⁻¹ • G u + K u))
  have hY_gen : (fun u ↦ ε⁻¹ • G u + K u) =
      (fun u ↦ (ε⁻¹ : ℂ) • G u + ContinuousLinearMap.katoGenerator P 0 1 u) := by
    funext u
    dsimp only [K]
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
    simp only [smul_apply, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  have hinter : Y 1 0 * P 1 0 = P 1 1 * Y 1 0 := by
    have had := ContinuousLinearMap.adiabaticPropagator_eq_katoPropagator_mul zero_lt_one hP_part
      hP_reg1 hG_reg.continuousOn hG_comm (ε⁻¹ : ℂ)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) 1
    dsimp only [Y]
    rw [hY_gen]
    exact had.2.2
  have hP10 : P 1 0 ψ_init = 0 := by
    dsimp only [P]
    rw [ContinuousLinearMap.binaryPartition_one, sub_apply, one_apply_eq_self,
      groundState_eq_adiabaticGroundProjector_apply hHf hN hg (left_mem_Icc.mpr zero_le_one) hinit,
      sub_self]
  have hYP : P 1 1 (Y 1 0 ψ_init) = 0 := by
    rw [← mul_apply_eq_comp, ← hinter, mul_apply_eq_comp, hP10, map_zero]
  have hstate : tdseState H_f hT ψ_init T = X 1 0 ψ_init := by
    rw [tdseState_def, tdsePropagator_eq_rescaledPropagator H_f hT, rescaledPropagator_def]
  have hex_eq : (1 - P₀ 1) (tdseState H_f hT ψ_init T) = (1 - P₀ 1) ((X 1 0 - Y 1 0) ψ_init) := by
    have hP11 : (1 - P₀ 1) = P 1 1 := by
      dsimp only [P]; rw [ContinuousLinearMap.binaryPartition_one]
    rw [hstate, hP11, sub_apply, map_sub, hYP, sub_zero]
  rw [hex_eq]
  calc ‖(1 - P₀ 1) ((X 1 0 - Y 1 0) ψ_init)‖
      ≤ ‖(X 1 0 - Y 1 0) ψ_init‖ :=
        norm_sub_groundProjector_le hHf hN hg (right_mem_Icc.mpr zero_le_one) _
    _ ≤ ‖X 1 0 - Y 1 0‖ * ‖ψ_init‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 4 * C₀ / T := by rw [hnorm.norm_eq_one, mul_one]; exact hibp'

/-- **Quantum Adiabatic Theorem (Ground-State Overlap Limit, Eq. (20))**: when the minimum spectral
gap $g > 0$, starting in a normalized ground state $|\psi_{\mathrm{init}}\rangle$ of
$\tilde{H}(0) = H_B$, the overlap magnitude $|\langle \psi_{\mathrm{fin}} | \psi_T(T) \rangle|$
with any normalized ground state $|\psi_{\mathrm{fin}}\rangle$ of $\tilde{H}(1) = H_f$ converges to
$1$ as $T \to \infty$. -/
theorem tendsto_norm_inner_ground_tdseState {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {ψ_init ψ_fin : QuantumInformation.QubitSpace N}
    (hinit_norm : QuantumInformation.IsNormalizedState ψ_init)
    (hinit : adiabaticHamiltonian H_f 0 ψ_init =
      ((adiabaticEigenvalue hHf 0
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ : ℝ) :
          ℂ) • ψ_init)
    (hfin_norm : QuantumInformation.IsNormalizedState ψ_fin)
    (hfin : adiabaticHamiltonian H_f 1 ψ_fin =
      ((adiabaticEigenvalue hHf 1
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ : ℝ) :
          ℂ) • ψ_fin) :
    Filter.Tendsto
      (fun T : ℝ ↦ if hT : 0 < T then ‖⟪ψ_fin, tdseState H_f hT ψ_init T⟫_ℂ‖ else 0)
      Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_nn, hC⟩ := norm_excited_tdseState_le hHf hN hg
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set b₀₁ := adiabaticEigenstate hHf 1 k₀
  have hb₀₁_norm : ‖b₀₁‖ = 1 := (isNormalizedState_adiabaticEigenstate hHf 1 k₀).norm_eq_one
  have hfin_eq : ψ_fin = ⟪b₀₁, ψ_fin⟫_ℂ • b₀₁ := by
    have hp := groundState_eq_adiabaticGroundProjector_apply hHf hN hg
      (right_mem_Icc.mpr zero_le_one) hfin
    rw [adiabaticGroundProjector_apply hHf hN hg (right_mem_Icc.mpr zero_le_one) ψ_fin] at hp
    exact hp.symm
  have hfin_coeff : ‖⟪b₀₁, ψ_fin⟫_ℂ‖ = 1 := by
    have hn := hfin_norm.norm_eq_one
    conv_lhs at hn => rw [hfin_eq, norm_smul, hb₀₁_norm, mul_one]
    exact hn
  have hoverlap_sq : ∀ {T : ℝ} (hT : 0 < T),
      1 - ‖⟪ψ_fin, tdseState H_f hT ψ_init T⟫_ℂ‖ ^ 2 ≤ (C / T) ^ 2 := fun {T} hT ↦ by
    set φ := tdseState H_f hT ψ_init T
    set P₀ := adiabaticGroundProjector hHf hN 1
    have hP₀φ : P₀ φ = ⟪b₀₁, φ⟫_ℂ • b₀₁ :=
      adiabaticGroundProjector_apply hHf hN hg (right_mem_Icc.mpr zero_le_one) φ
    have hP₀_norm : ‖P₀ φ‖ = ‖⟪ψ_fin, φ⟫_ℂ‖ := by
      calc ‖P₀ φ‖ = ‖⟪b₀₁, φ⟫_ℂ‖ * ‖b₀₁‖ := by rw [hP₀φ, norm_smul]
        _ = ‖⟪b₀₁, φ⟫_ℂ‖ := by rw [hb₀₁_norm, mul_one]
        _ = ‖⟪b₀₁, ψ_fin⟫_ℂ‖ * ‖⟪b₀₁, φ⟫_ℂ‖ := by rw [hfin_coeff, one_mul]
        _ = ‖starRingEnd ℂ ⟪b₀₁, ψ_fin⟫_ℂ * ⟪b₀₁, φ⟫_ℂ‖ := by
          rw [norm_mul, RCLike.norm_conj]
        _ = ‖⟪ψ_fin, φ⟫_ℂ‖ := by conv_rhs => rw [hfin_eq, inner_smul_left]
    have horth : ⟪(1 - P₀) φ, P₀ φ⟫_ℂ = 0 := by
      have hsa := (isProjectionPartition_and_sa_ground hHf hN hg
        (right_mem_Icc.mpr zero_le_one)).2.1 1
      dsimp only at hsa
      rw [ContinuousLinearMap.binaryPartition_one] at hsa
      have hs1 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) φ (P₀ φ)
      have h10 : (1 - P₀) * P₀ = 0 := by
        have h := (isProjectionPartition_and_sa_ground hHf hN hg
          (right_mem_Icc.mpr zero_le_one)).1.mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)
        dsimp only at h
        rwa [ContinuousLinearMap.binaryPartition_one,
          ContinuousLinearMap.binaryPartition_zero] at h
      have h10v : (1 - P₀) (P₀ φ) = 0 := by rw [← mul_apply_eq_comp, h10]; rfl
      change ⟪(1 - P₀) φ, P₀ φ⟫_ℂ = ⟪φ, (1 - P₀) (P₀ φ)⟫_ℂ at hs1
      rw [h10v, inner_zero_right] at hs1
      exact hs1
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((1 - P₀) φ) (P₀ φ) horth
    have hsum : (1 - P₀) φ + P₀ φ = φ := by simp
    have hφ : ‖φ‖ = 1 := (isNormalizedState_tdseState hHf hT hinit_norm T).norm_eq_one
    rw [hsum, hφ, mul_one] at hpyth
    simp only [← sq] at hpyth
    have hbd := hC hT hinit_norm hinit
    have hsq_le : ‖(1 - P₀) φ‖ ^ 2 ≤ (C / T) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [hP₀_norm] at hpyth
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (C / Real.sqrt (min (ε / 2) 1)), fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  simp only [hTpos, ↓reduceDIte, Real.dist_eq]
  set x := ‖⟪ψ_fin, tdseState H_f hTpos ψ_init T⟫_ℂ‖
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hx_le : x ≤ 1 := by
    calc x ≤ ‖ψ_fin‖ * ‖tdseState H_f hTpos ψ_init T‖ := norm_inner_le_norm _ _
      _ = 1 := by
        rw [hfin_norm.norm_eq_one,
          (isNormalizedState_tdseState hHf hTpos hinit_norm T).norm_eq_one, mul_one]
  have hmin_pos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
  have hsqrt_pos : 0 < Real.sqrt (min (ε / 2) 1) := Real.sqrt_pos.mpr hmin_pos
  have hCT_sq : (C / T) ^ 2 ≤ min (ε / 2) 1 := by
    have hCT_abs : |C / T| ≤ Real.sqrt (min (ε / 2) 1) := by
      have hCT_nn : 0 ≤ C / T := div_nonneg hC_nn hTpos.le
      rw [abs_of_nonneg hCT_nn, div_le_iff₀ hTpos]
      have hle_T : C / Real.sqrt (min (ε / 2) 1) ≤ T := le_trans (le_max_right _ _) hT
      have := mul_le_mul_of_nonneg_left hle_T hsqrt_pos.le
      rw [mul_div_cancel₀ C hsqrt_pos.ne'] at this
      linarith
    calc (C / T) ^ 2 = |C / T| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (min (ε / 2) 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hCT_abs 2
      _ = min (ε / 2) 1 := Real.sq_sqrt hmin_pos.le
  have hsq_gap : 1 - x ^ 2 ≤ min (ε / 2) 1 := (hoverlap_sq hTpos).trans hCT_sq
  have hgap : 1 - x ≤ 1 - x ^ 2 := by
    have : x ^ 2 ≤ x := by nlinarith
    linarith
  have h_abs : |x - 1| = 1 - x := by rw [abs_of_nonpos (sub_nonpos.mpr hx_le)]; ring
  rw [h_abs]
  linarith [min_le_left (ε / 2) 1]

/-- **Adiabatic Energy Convergence**: under the hypotheses of `norm_excited_tdseState_le`, the
expected energy $\langle \psi_T(T) | H_f | \psi_T(T) \rangle$ of the evolved state converges to the
ground-state energy $\lambda_0(1)$ of $H_f$ as $T \to \infty$. -/
theorem tendsto_expectationValue_tdseState {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (hN : 1 ≤ N) (hg : 0 < adiabaticMinGap hHf hN)
    {ψ_init : QuantumInformation.QubitSpace N}
    (hinit_norm : QuantumInformation.IsNormalizedState ψ_init)
    (hinit : adiabaticHamiltonian H_f 0 ψ_init =
      ((adiabaticEigenvalue hHf 0
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩ : ℝ) :
          ℂ) • ψ_init) :
    Filter.Tendsto
      (fun T : ℝ ↦
        if hT : 0 < T then QuantumInformation.expectationValue H_f (tdseState H_f hT ψ_init T)
        else 0)
      Filter.atTop
      (𝓝 (adiabaticEigenvalue hHf 1
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩)) := by
  obtain ⟨C, hC_nn, hC⟩ := norm_excited_tdseState_le hHf hN hg
  set k₀ : Fin (2 ^ N) :=
    ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hN)⟩
  set lam0 := adiabaticEigenvalue hHf 1 k₀
  set P₀ := adiabaticGroundProjector hHf hN 1
  set M : ℝ := ‖H_f.toContinuousLinearMap‖ + |lam0|
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hdiff_bd : ∀ {T : ℝ} (hT : 0 < T),
      |QuantumInformation.expectationValue H_f (tdseState H_f hT ψ_init T) - lam0| ≤
        M * (C / T) := fun {T} hT ↦ by
    set φ := tdseState H_f hT ψ_init T
    have hφ_norm : ‖φ‖ = 1 := (isNormalizedState_tdseState hHf hT hinit_norm T).norm_eq_one
    have heig : H_f (adiabaticEigenstate hHf 1 k₀) =
        (lam0 : ℂ) • adiabaticEigenstate hHf 1 k₀ := by
      simpa only [adiabaticHamiltonian_one] using
        adiabaticHamiltonian_adiabaticEigenstate hHf 1 k₀
    have hP₀φ : H_f (P₀ φ) = (lam0 : ℂ) • P₀ φ := by
      rw [adiabaticGroundProjector_apply hHf hN hg (right_mem_Icc.mpr zero_le_one) φ, map_smul,
        heig, smul_comm]
    have hdecomp : H_f φ - (lam0 : ℂ) • φ =
        (H_f.toContinuousLinearMap - (lam0 : ℂ) • 1) ((1 - P₀) φ) := by
      have hsum : P₀ φ + (1 - P₀) φ = φ := by simp
      calc H_f φ - (lam0 : ℂ) • φ
          = H_f (P₀ φ + (1 - P₀) φ) - (lam0 : ℂ) • (P₀ φ + (1 - P₀) φ) := by rw [hsum]
        _ = (H_f (P₀ φ) - (lam0 : ℂ) • P₀ φ) + (H_f ((1 - P₀) φ) - (lam0 : ℂ) • (1 - P₀) φ) := by
          rw [map_add, smul_add]; abel
        _ = (H_f.toContinuousLinearMap - (lam0 : ℂ) • 1) ((1 - P₀) φ) := by
          rw [hP₀φ, sub_self, zero_add]; rfl
    have hre_eq : QuantumInformation.expectationValue H_f φ - lam0 =
        (⟪φ, (H_f.toContinuousLinearMap - (lam0 : ℂ) • 1) ((1 - P₀) φ)⟫_ℂ).re := by
      rw [← hdecomp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ_norm]
      simp [QuantumInformation.expectationValue_apply]
    have hop_bd : ‖H_f.toContinuousLinearMap - (lam0 : ℂ) • (1 : _ →L[ℂ] _)‖ ≤ M := by
      have hone : ‖(1 : QuantumInformation.QubitSpace N →L[ℂ]
          QuantumInformation.QubitSpace N)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
      calc ‖H_f.toContinuousLinearMap - (lam0 : ℂ) • (1 : _ →L[ℂ] _)‖
          ≤ ‖H_f.toContinuousLinearMap‖ + ‖(lam0 : ℂ) • (1 : _ →L[ℂ] _)‖ := norm_sub_le _ _
        _ = ‖H_f.toContinuousLinearMap‖ + |lam0| * ‖(1 : _ →L[ℂ] _)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖H_f.toContinuousLinearMap‖ + |lam0| * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hone (abs_nonneg _))
        _ = M := by simp [M]
    calc |QuantumInformation.expectationValue H_f φ - lam0|
        ≤ ‖⟪φ, (H_f.toContinuousLinearMap - (lam0 : ℂ) • 1) ((1 - P₀) φ)⟫_ℂ‖ := by
          rw [hre_eq]; exact Complex.abs_re_le_norm _
      _ ≤ ‖φ‖ * ‖(H_f.toContinuousLinearMap - (lam0 : ℂ) • 1) ((1 - P₀) φ)‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (M * ‖(1 - P₀) φ‖) := by
          rw [hφ_norm]
          refine mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hop_bd (norm_nonneg _))) zero_le_one
      _ ≤ M * (C / T) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (hC hT hinit_norm hinit) hM_nn
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (M * C / ε + 1), fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  simp only [hTpos, ↓reduceDIte, Real.dist_eq]
  have hT_big : M * C / ε < T := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hT)
  have hbd : M * (C / T) < ε := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hTpos).mpr (by rw [mul_comm ε T]; exact (div_lt_iff₀ hε).mp hT_big)
  exact (hdiff_bd hTpos).trans_lt hbd

end Papers.arxiv_2107_05020
