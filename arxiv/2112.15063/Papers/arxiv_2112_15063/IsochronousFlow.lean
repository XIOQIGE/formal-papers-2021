module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Dynamics.Flow.Variational

/-!
# Planar Hamiltonian Local Isochronicity and Lipschitz Flow Bridge

Formalization of local period-`T` isochronicity around `(0, 0)` for planar Hamiltonian systems
`x' = ∂H/∂y`, `y' = -∂H/∂x` on `ℝ × ℝ` equipped with `TauCeti.stdSymplecticForm (V := ℝ)`,
following §1.1 and §1.3 Example 2 of D. Treschev,
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.IsIsochronousWithPeriod`,
  `Papers.arxiv_2112_15063.isIsochronousWithPeriod_def`,
  `Papers.arxiv_2112_15063.isIsochronousWithPeriod_iff`,
  `Papers.arxiv_2112_15063.IsIsochronousWithPeriod.const_mul`
- `Papers.arxiv_2112_15063.exists_compactSupport_cutoff_of_contDiffAt_two`,
  `Papers.arxiv_2112_15063.exists_flowOfLipschitz_eq_self_of_isIsochronousWithPeriod`
- `Papers.arxiv_2112_15063.not_isIsochronousWithPeriod_one_of_elfimov_hyp`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- `\label{ham_sys}` (§1.1, lines 158–176): `IsIsochronousWithPeriod`,
  `exists_flowOfLipschitz_eq_self_of_isIsochronousWithPeriod`.
- §1.3 Example 2 (lines 269–278): `not_isIsochronousWithPeriod_one_of_elfimov_hyp`.

## Formalization Notes

See `README.md#formalization-notes`: in §1.3 Example 2, `H(x, y) = φ(y ^ 2) * f(x ^ 2)` with
`φ(0) = f(0) = 1` and `φ'(0) = f'(0) = 1` omits the factor `π` from `H_2 = π (x ^ 2 + y ^ 2)`,
so its linearized system at `(0, 0)` has period `π` rather than `1`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15063

open Filter Finset Set
open scoped NNReal Topology

/-! ### 1. Planar Hamiltonian Period and Connection to `flowOfLipschitz` -/

/-- A planar Hamiltonian `H : ℝ × ℝ → ℝ` is locally isochronous with period `T` around `(0, 0)` if
there exists `r > 0` such that every `p ∈ Metric.ball 0 r` admits a global integral curve `γ` of
the standard planar Hamiltonian vector field starting at `p` and periodic with period `T`. -/
def IsIsochronousWithPeriod (H : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ r > (0 : ℝ), ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r, ∃ γ : ℝ → ℝ × ℝ,
    γ 0 = p ∧
    (∀ t, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t)

/-- Definitional equation for `IsIsochronousWithPeriod`. -/
theorem isIsochronousWithPeriod_def (H : ℝ × ℝ → ℝ) (T : ℝ) :
    IsIsochronousWithPeriod H T =
      (∃ r > (0 : ℝ), ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r, ∃ γ : ℝ → ℝ × ℝ,
        γ 0 = p ∧
        (∀ t, HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (γ t)) t) ∧
        (∀ t, γ (t + T) = γ t)) := rfl

@[simp, grind =]
theorem isIsochronousWithPeriod_iff {H : ℝ × ℝ → ℝ} {T : ℝ} :
    IsIsochronousWithPeriod H T ↔
      ∃ r > (0 : ℝ), ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r, ∃ γ : ℝ → ℝ × ℝ,
        γ 0 = p ∧
        (∀ t, HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (γ t)) t) ∧
        (∀ t, γ (t + T) = γ t) := Iff.rfl

/-- Multiplying a planar Hamiltonian `H` by `c ≠ 0` rescales its local period from `T` to
`T / c`. -/
theorem IsIsochronousWithPeriod.const_mul {H : ℝ × ℝ → ℝ} {T : ℝ}
    (h : IsIsochronousWithPeriod H T) {c : ℝ} (hc : c ≠ 0) :
    IsIsochronousWithPeriod (fun p ↦ c * H p) (T / c) := by
  obtain ⟨r, hr, horb⟩ := h
  refine ⟨r, hr, fun p hp ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ', hγT⟩ := horb p hp
  refine ⟨fun t ↦ γ (c * t), by simp [hγ0], fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [TauCeti.SymplecticForm.hamiltonianVectorField_const_mul]
    simpa [Function.comp_def, mul_comm c] using
      (hγ' (c * t)).scomp t ((hasDerivAt_id t).const_mul c)
  · dsimp only; rw [mul_add, mul_div_cancel₀ _ hc, hγT]

/-- A planar Hamiltonian that is `C^2` at `(0, 0)` agrees on some `Metric.ball 0 r₀` with a
globally `C^2`, compactly supported Hamiltonian whose Hamiltonian vector field is Lipschitz. -/
theorem exists_compactSupport_cutoff_of_contDiffAt_two {H : ℝ × ℝ → ℝ}
    (hH : ContDiffAt ℝ 2 H 0) :
    ∃ (H_cut : ℝ × ℝ → ℝ) (r₀ : ℝ) (K : ℝ≥0),
      0 < r₀ ∧ ContDiff ℝ 2 H_cut ∧ HasCompactSupport H_cut ∧
      EqOn H_cut H (Metric.ball 0 r₀) ∧
      LipschitzWith K ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H_cut) := by
  obtain ⟨U, hU, hHon⟩ := hH.contDiffOn (le_refl 2) (by simp)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp hU
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨r₁ / 3, 2 * r₁ / 3, by positivity, by linarith⟩
  let H_cut : ℝ × ℝ → ℝ := fun p ↦ χ p * H p
  have hcs : HasCompactSupport H_cut := χ.hasCompactSupport.mul_right
  have hcd : ContDiff ℝ 2 H_cut := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ Metric.ball (0 : ℝ × ℝ) r₁
    · exact χ.contDiff.contDiffAt.mul
        ((hHon.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have hout : x ∈ (Metric.closedBall (0 : ℝ × ℝ) χ.rOut)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, not_le, χ]
        simp only [Metric.mem_ball, not_lt] at hx; linarith
      have hzero : H_cut =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with y hy
        simp only [H_cut, Pi.zero_apply, χ.zero_of_le_dist (le_of_not_ge fun hle ↦ hy hle),
          zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
  obtain ⟨K, hLip⟩ :=
    (TauCeti.stdSymplecticForm (V := ℝ)).exists_lipschitzWith_hamiltonianVectorField hcd hcs
  exact ⟨H_cut, r₁ / 3, K, by positivity, hcd, hcs,
    fun p hp ↦ by simp [H_cut, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)], hLip⟩

private lemma eq_flowOfLipschitz_on_Icc_of_ball {v v_cut : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K v_cut) {r₀ T : ℝ} (hr₀ : 0 < r₀) (hT : 0 ≤ T)
    (heq : EqOn v_cut v (Metric.ball 0 r₀)) {p : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ0 : γ 0 = p) (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    (hΦ : ∀ t ∈ Icc 0 T, TauCeti.flowOfLipschitz v_cut hLip t p ∈ Metric.ball 0 (r₀ / 2)) :
    ∀ t ∈ Icc 0 T, γ t = TauCeti.flowOfLipschitz v_cut hLip t p := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have h_in_ball : ∀ t ∈ Icc 0 T, γ t ∈ Metric.ball (0 : ℝ × ℝ) r₀ := by
    by_contra! hbad
    let S : Set ℝ := Icc 0 T ∩ {t | r₀ ≤ ‖γ t‖}
    obtain ⟨t₁, ht₁T, ht₁r⟩ := hbad
    have hS_ne : S.Nonempty := ⟨t₁, ht₁T, by simpa [Metric.mem_ball, dist_zero_right] using ht₁r⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hγ_cont.norm)
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hp_lt : ‖γ 0‖ < r₀ := by
      have hp2 : ‖p‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hΦ 0 ⟨le_rfl, hT⟩
      rw [hγ0]; linarith
    have ht₀_pos : 0 < t₀ := (eq_or_lt_of_le ht₀_mem.1.1).resolve_left fun h0 ↦
      not_le_of_gt hp_lt (h0 ▸ ht₀_mem.2)
    have hsub : ∀ s ∈ Ico 0 t₀, γ s ∈ Metric.ball (0 : ℝ × ℝ) r₀ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]; by_contra! hge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hge⟩) hs.2
    have huniq := ODE_solution_unique (v := fun _ z ↦ v_cut z) (K := K) (a := 0) (b := t₀)
      (f := γ) (g := fun s ↦ TauCeti.flowOfLipschitz v_cut hLip s p) (fun _ ↦ hLip)
      hγ_cont.continuousOn (fun s hs ↦ by rw [heq (hsub s hs)]; exact (hγ s).hasDerivWithinAt)
      (TauCeti.isIntegralCurve_flowOfLipschitz hLip p).continuous.continuousOn
      (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip p s).hasDerivWithinAt) (by simp [hγ0])
    have hlt_t₀ : ‖γ t₀‖ < r₀ / 2 := by
      rw [huniq ⟨ht₀_pos.le, le_rfl⟩]
      simpa [Metric.mem_ball, dist_zero_right] using hΦ t₀ ht₀_mem.1
    have hge_t₀ : r₀ ≤ ‖γ t₀‖ := ht₀_mem.2
    linarith
  exact ODE_solution_unique (v := fun _ z ↦ v_cut z) (K := K) (a := 0) (b := T) (f := γ)
    (g := fun s ↦ TauCeti.flowOfLipschitz v_cut hLip s p) (fun _ ↦ hLip) hγ_cont.continuousOn
    (fun s hs ↦ by rw [heq (h_in_ball s ⟨hs.1, hs.2.le⟩)]; exact (hγ s).hasDerivWithinAt)
    (TauCeti.isIntegralCurve_flowOfLipschitz hLip p).continuous.continuousOn
    (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip p s).hasDerivWithinAt) (by simp [hγ0])

/-- If `H` is `C^2` at `(0, 0)` with `fderiv ℝ H 0 = 0` and locally isochronous with period
`T ≥ 0`, then `H` agrees near `(0, 0)` with a globally `C^2` Hamiltonian `H_cut` whose Lipschitz
flow `TauCeti.flowOfLipschitz` fixes every point of `Metric.ball 0 δ` at time `T`. -/
theorem exists_flowOfLipschitz_eq_self_of_isIsochronousWithPeriod {H : ℝ × ℝ → ℝ} {T : ℝ}
    (hH : ContDiffAt ℝ 2 H 0) (hcrit : fderiv ℝ H 0 = 0) (hT : 0 ≤ T)
    (hiso : IsIsochronousWithPeriod H T) :
    ∃ (H_cut : ℝ × ℝ → ℝ) (K : ℝ≥0)
      (hLip : LipschitzWith K ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H_cut))
      (δ : ℝ),
      0 < δ ∧ ContDiff ℝ 2 H_cut ∧ H_cut =ᶠ[𝓝 0] H ∧
      ∀ p ∈ Metric.ball (0 : ℝ × ℝ) δ,
        TauCeti.flowOfLipschitz
          ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H_cut) hLip T p = p := by
  let ω := TauCeti.stdSymplecticForm (V := ℝ)
  obtain ⟨H_cut, r₀, K, hr₀, hcd, -, heq_ball, hLip⟩ :=
    exists_compactSupport_cutoff_of_contDiffAt_two hH
  obtain ⟨r_iso, hr_iso, horb⟩ := hiso
  have hv_eq : EqOn (ω.hamiltonianVectorField H_cut) (ω.hamiltonianVectorField H)
      (Metric.ball 0 r₀) := fun p hp ↦
    ω.hamiltonianVectorField_congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ heq_ball hq)
  have hv0 : ω.hamiltonianVectorField H_cut 0 = 0 := by
    rw [hv_eq (Metric.mem_ball_self hr₀), ω.hamiltonianVectorField_eq_zero_iff]; exact hcrit
  have hΦ0 : ∀ t, TauCeti.flowOfLipschitz (ω.hamiltonianVectorField H_cut) hLip t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hLip 0).2 hv0
  let δ : ℝ := min r_iso ((r₀ / 2) * Real.exp (-(K : ℝ) * T))
  refine ⟨H_cut, K, hLip, δ, lt_min hr_iso (mul_pos (half_pos hr₀) (Real.exp_pos _)), hcd,
    eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) fun p hp ↦ heq_ball hp, fun p hp ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ', hγT⟩ := horb p
    (Metric.mem_ball.2 ((Metric.mem_ball.1 hp).trans_le (min_le_left _ _)))
  have hΦ_ball : ∀ t ∈ Icc 0 T,
      TauCeti.flowOfLipschitz (ω.hamiltonianVectorField H_cut) hLip t p ∈
        Metric.ball 0 (r₀ / 2) := fun t ht ↦ by
    have hdist := (TauCeti.lipschitzWith_flowOfLipschitz hLip t).dist_le_mul p 0
    rw [hΦ0 t, dist_zero_right, dist_zero_right,
      Real.coe_toNNReal _ (Real.exp_pos _).le, abs_of_nonneg ht.1] at hdist
    have hp_lt : ‖p‖ < (r₀ / 2) * Real.exp (-(K : ℝ) * T) := by
      simpa [Metric.mem_ball, dist_zero_right] using
        (Metric.mem_ball.1 hp).trans_le (min_le_right _ _)
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖TauCeti.flowOfLipschitz (ω.hamiltonianVectorField H_cut) hLip t p‖
        ≤ Real.exp ((K : ℝ) * t) * ‖p‖ := hdist
      _ ≤ Real.exp ((K : ℝ) * T) * ‖p‖ := by gcongr; exact ht.2
      _ < Real.exp ((K : ℝ) * T) * ((r₀ / 2) * Real.exp (-(K : ℝ) * T)) := by gcongr
      _ = r₀ / 2 := by rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
  exact (eq_flowOfLipschitz_on_Icc_of_ball hLip hr₀ hT hv_eq hγ0 hγ' hΦ_ball T
    ⟨hT, le_rfl⟩).symm.trans (by simpa [zero_add, hγ0] using hγT 0)

/-! ### 2. Planar Separable Vector Field & Period-1 Obstruction -/

private lemma hasFDerivAt_elfimovHamiltonian {f φ : ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (p.1 ^ 2)) (hφ : DifferentiableAt ℝ φ (p.2 ^ 2)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ φ (q.2 ^ 2) * f (q.1 ^ 2))
      ((innerSL ℝ (2 * p.1 * φ (p.2 ^ 2) * deriv f (p.1 ^ 2))).coprod
        (innerSL ℝ (2 * p.2 * deriv φ (p.2 ^ 2) * f (p.1 ^ 2)))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * p.1) • .fst ℝ ℝ ℝ) p := by
    simpa [Nat.cast_ofNat, pow_one] using
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) ((2 * p.2) • .snd ℝ ℝ ℝ) p := by
    simpa [Nat.cast_ofNat, pow_one] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  have hf_c : HasFDerivAt (fun q : ℝ × ℝ ↦ f (q.1 ^ 2))
      (deriv f (p.1 ^ 2) • (2 * p.1) • .fst ℝ ℝ ℝ) p := hf.hasDerivAt.comp_hasFDerivAt p h1
  have hφ_c : HasFDerivAt (fun q : ℝ × ℝ ↦ φ (q.2 ^ 2))
      (deriv φ (p.2 ^ 2) • (2 * p.2) • .snd ℝ ℝ ℝ) p := hφ.hasDerivAt.comp_hasFDerivAt p h2
  refine (hφ_c.mul hf_c).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma hamiltonianVectorField_elfimov_apply {f φ : ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (p.1 ^ 2)) (hφ : DifferentiableAt ℝ φ (p.2 ^ 2)) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun q : ℝ × ℝ ↦ φ (q.2 ^ 2) * f (q.1 ^ 2)) p =
      (2 * p.2 * deriv φ (p.2 ^ 2) * f (p.1 ^ 2),
        -(2 * p.1 * φ (p.2 ^ 2) * deriv f (p.1 ^ 2))) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_elfimovHamiltonian hf hφ)

/-- **Period-1 obstruction for unscaled Elfimov Hamiltonians.** For any `f, φ : ℝ → ℝ` that are
`C^2` at `0` with `f 0 = 1`, `deriv f 0 = 1`, `φ 0 = 1`, and `deriv φ 0 = 1`, the planar
Hamiltonian `H(x, y) = φ(y ^ 2) * f(x ^ 2)` is never locally isochronous with period `1`. -/
theorem not_isIsochronousWithPeriod_one_of_elfimov_hyp {f φ : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hφ : ContDiffAt ℝ 2 φ 0)
    (hf0 : f 0 = 1) (hdf0 : deriv f 0 = 1)
    (hφ0 : φ 0 = 1) (hdφ0 : deriv φ 0 = 1) :
    ¬ IsIsochronousWithPeriod (fun p : ℝ × ℝ ↦ φ (p.2 ^ 2) * f (p.1 ^ 2)) 1 := by
  intro hiso
  let H : ℝ × ℝ → ℝ := fun p ↦ φ (p.2 ^ 2) * f (p.1 ^ 2)
  let ω := TauCeti.stdSymplecticForm (V := ℝ)
  have hsq1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2) := contDiff_fst.pow 2
  have hsq2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ 2) := contDiff_snd.pow 2
  have hdf0_d : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hdφ0_d : DifferentiableAt ℝ φ 0 := hφ.differentiableAt (by norm_num)
  have hH_cd : ContDiffAt ℝ 2 H 0 := by
    have h01 : ((0 : ℝ × ℝ).1 ^ 2) = 0 := by simp
    have h02 : ((0 : ℝ × ℝ).2 ^ 2) = 0 := by simp
    exact (ContDiffAt.comp (0 : ℝ × ℝ) (h02.symm ▸ hφ) hsq2.contDiffAt).mul
      (ContDiffAt.comp (0 : ℝ × ℝ) (h01.symm ▸ hf) hsq1.contDiffAt)
  have hH_fderiv0 : fderiv ℝ H 0 = 0 := by
    have hd := hasFDerivAt_elfimovHamiltonian (p := (0 : ℝ × ℝ)) (by simpa using hdf0_d)
      (by simpa using hdφ0_d)
    rw [show fderiv ℝ H 0 = _ from hd.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by simp
  obtain ⟨H_cut, K, hLip, δ, hδ, hcd_cut, heq_nhds, hfix⟩ :=
    exists_flowOfLipschitz_eq_self_of_isIsochronousWithPeriod hH_cd hH_fderiv0 zero_le_one hiso
  let v_cut := ω.hamiltonianVectorField H_cut
  let Φ := TauCeti.flowOfLipschitz v_cut hLip
  have hv_cut_cd : ContDiff ℝ 1 v_cut := ω.contDiff_hamiltonianVectorField (n := 1) hcd_cut
  let W : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((2 * p.2) * (deriv φ (p.2 ^ 2) * f (p.1 ^ 2)), (-2 * p.1) * (φ (p.2 ^ 2) * deriv f (p.1 ^ 2)))
  have hv_eq_W : v_cut =ᶠ[𝓝 0] W := by
    obtain ⟨U_f, hU_f, hf_on⟩ := hf.contDiffOn (le_refl 2) (by simp)
    obtain ⟨r_f, hr_f, hbf⟩ := Metric.mem_nhds_iff.mp hU_f
    obtain ⟨U_φ, hU_φ, hφ_on⟩ := hφ.contDiffOn (le_refl 2) (by simp)
    obtain ⟨r_φ, hr_φ, hbφ⟩ := Metric.mem_nhds_iff.mp hU_φ
    obtain ⟨V, hV_sub, hV_open, h0V⟩ := mem_nhds_iff.mp heq_nhds
    have hm1 := (hsq1.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : ℝ) hr_f)
    have hm2 := (hsq2.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : ℝ) hr_φ)
    filter_upwards [hV_open.mem_nhds h0V, hm1, hm2] with p hpV hp1 hp2
    have hloc : H_cut =ᶠ[𝓝 p] H := eventually_of_mem (hV_open.mem_nhds hpV) fun q hq ↦ hV_sub hq
    have hdfp := ((hf_on.mono hbf).contDiffAt
      (Metric.isOpen_ball.mem_nhds hp1)).differentiableAt (by norm_num)
    have hdφp := ((hφ_on.mono hbφ).contDiffAt
      (Metric.isOpen_ball.mem_nhds hp2)).differentiableAt (by norm_num)
    change ω.hamiltonianVectorField H_cut p = W p
    rw [ω.hamiltonianVectorField_congr_of_eventuallyEq hloc,
      hamiltonianVectorField_elfimov_apply hdfp hdφp]
    simp only [W]; congr 1 <;> ring
  have hd_df : DifferentiableAt ℝ (deriv f) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hd_dφ : DifferentiableAt ℝ (deriv φ) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hsq1_d : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2) 0 :=
    hsq1.differentiable (by norm_num) 0
  have hsq2_d : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 ^ 2) 0 :=
    hsq2.differentiable (by norm_num) 0
  have hG1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv φ (p.2 ^ 2) * f (p.1 ^ 2)) 0 := by
    have h01 : ((0 : ℝ × ℝ).1 ^ 2) = 0 := by simp
    have h02 : ((0 : ℝ × ℝ).2 ^ 2) = 0 := by simp
    have hd_dφ' : DifferentiableAt ℝ (deriv φ) ((0 : ℝ × ℝ).2 ^ 2) := by rwa [h02]
    have hdf' : DifferentiableAt ℝ f ((0 : ℝ × ℝ).1 ^ 2) := by rwa [h01]
    exact ((HasFDerivAt.comp (g := deriv φ) (f := fun p : ℝ × ℝ ↦ p.2 ^ 2) 0
      hd_dφ'.hasFDerivAt hsq2_d.hasFDerivAt).mul
      (HasFDerivAt.comp (g := f) (f := fun p : ℝ × ℝ ↦ p.1 ^ 2) 0
        hdf'.hasFDerivAt hsq1_d.hasFDerivAt)).differentiableAt
  have hG2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ φ (p.2 ^ 2) * deriv f (p.1 ^ 2)) 0 := by
    have h01 : ((0 : ℝ × ℝ).1 ^ 2) = 0 := by simp
    have h02 : ((0 : ℝ × ℝ).2 ^ 2) = 0 := by simp
    have hdφ' : DifferentiableAt ℝ φ ((0 : ℝ × ℝ).2 ^ 2) := by rwa [h02]
    have hd_df' : DifferentiableAt ℝ (deriv f) ((0 : ℝ × ℝ).1 ^ 2) := by rwa [h01]
    exact ((HasFDerivAt.comp (g := φ) (f := fun p : ℝ × ℝ ↦ p.2 ^ 2) 0
      hdφ'.hasFDerivAt hsq2_d.hasFDerivAt).mul
      (HasFDerivAt.comp (g := deriv f) (f := fun p : ℝ × ℝ ↦ p.1 ^ 2) 0
        hd_df'.hasFDerivAt hsq1_d.hasFDerivAt)).differentiableAt
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := (2 : ℝ) • .snd ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := (-2 : ℝ) • .fst ℝ ℝ ℝ
  have hW_fderiv : HasFDerivAt W (L₁.prod L₂) 0 :=
    ((L₁.hasFDerivAt.mul hG1.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [L₁, hdφ0, hf0])).prodMk
      ((L₂.hasFDerivAt.mul hG2.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [L₂, hφ0, hdf0]))
  have hv_fderiv0 : ∀ u : ℝ × ℝ, fderiv ℝ v_cut 0 u = (2 * u.2, -2 * u.1) := fun u ↦ by
    rw [hv_eq_W.fderiv_eq, hW_fderiv.fderiv]; simp [L₁, L₂]
  have hv0 : v_cut 0 = 0 :=
    hv_eq_W.eq_of_nhds.trans (Prod.ext (by simp [W]) (by simp [W]))
  have hΦ0 : ∀ t, Φ t 0 = 0 := (TauCeti.forall_flowOfLipschitz_eq_self_iff hLip 0).2 hv0
  let ξ : ℝ → ℝ × ℝ := fun t ↦ fderiv ℝ (Φ t) 0 (1, 0)
  let η : ℝ → ℝ × ℝ := fun t ↦ (Real.cos (2 * t), -Real.sin (2 * t))
  have hξ_d : ∀ t, HasDerivAt ξ (2 * (ξ t).2, -2 * (ξ t).1) t := fun t ↦ by
    have hd := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hLip hv_cut_cd 0 (1, 0) t
    change HasDerivAt ξ (fderiv ℝ v_cut (Φ t 0) (ξ t)) t at hd
    rwa [hΦ0 t, hv_fderiv0] at hd
  have hη_d : ∀ t, HasDerivAt η (2 * (η t).2, -2 * (η t).1) t := fun t ↦ by
    have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (((Real.hasDerivAt_cos (2 * t)).comp t h2t).congr_deriv (by simp [η]; ring)).prodMk
      ((((Real.hasDerivAt_sin (2 * t)).comp t h2t).neg).congr_deriv (by simp [η]; ring))
  let E : ℝ → ℝ := fun t ↦ ((ξ t).1 - (η t).1) ^ 2 + ((ξ t).2 - (η t).2) ^ 2
  have hE_d : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ (ξ s).1 - (η s).1) (2 * ((ξ t).2 - (η t).2)) t :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hξ_d t)).sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hη_d t))).congr_deriv
        (by simp; ring)
    have hd2 : HasDerivAt (fun s ↦ (ξ s).2 - (η s).2) (-2 * ((ξ t).1 - (η t).1)) t :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hξ_d t)).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hη_d t))).congr_deriv
        (by simp; ring)
    exact ((hd1.pow 2).add (hd2.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hE1 : E 1 = 0 := by
    rw [is_const_of_deriv_eq_zero (fun t ↦ (hE_d t).differentiableAt) (fun t ↦ (hE_d t).deriv) 1 0]
    have hmap0 : Φ 0 = id := funext (Flow.map_zero_apply Φ)
    simp [E, ξ, η, hmap0]
  have hcos_eq : (ξ 1).1 = Real.cos 2 := by
    have hsq0 : ((ξ 1).1 - (η 1).1) ^ 2 = 0 := by
      dsimp only [E] at hE1
      nlinarith [sq_nonneg ((ξ 1).1 - (η 1).1), sq_nonneg ((ξ 1).2 - (η 1).2)]
    linarith [sq_eq_zero_iff.mp hsq0, show (η 1).1 = Real.cos 2 by simp [η]]
  have hΦ1_id : Φ 1 =ᶠ[𝓝 0] id := eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun p hp ↦ hfix p hp
  have hξ1 : (ξ 1).1 = 1 := by simp [ξ, hΦ1_id.fderiv_eq]
  have hcos2_neg : Real.cos 2 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  linarith

end Papers.arxiv_2112_15063
