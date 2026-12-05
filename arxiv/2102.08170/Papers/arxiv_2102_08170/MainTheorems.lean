module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08170.AnsatzScaling
public import Papers.arxiv_2102_08170.ShellClosure
public import Papers.arxiv_2102_08170.SpacetimeGluing
public import Papers.arxiv_2102_08170.UngluedAsymptotics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Existence, Thin-Shell Saturation, and Multi-Shell Photon-Sphere Theorems

Synthesizes the full global static massless Einstein–Vlasov formalization for
`arXiv:2102.08170v1` under standard Lean axioms:

- **Single-shell full-spacetime solutions**: `singleShell_full_solution` glues the
  `(k = 0, l = 1 / 2)` exterior shell to the interior Schwarzschild black hole and exterior
  Schwarzschild metric with `C²` metric potentials, `C¹` matter components, finite ADM mass
  `M > M₀`, Hawking mass identity, compactness `< 8 / 9`, asymptotic flatness, and Lorentzian
  metric regularity.
- **Theorem 3.10**: `theorem_two` establishes compact shell support
  `[R₀, R₁]` with `R₁ ≤ R₀ + 50 δ`, global ODE uniqueness and gluing for arbitrary initial data
  solutions `IsShellOdeSolOn`, the thin-shell limit `R₁ / R₀ → 1`, and Buchdahl saturation
  `Γ → 8 / 9` as `R₀ → ∞`.
- **Theorem 3.5 & Remark 3.8**: `theorem_one` establishes existence of global,
  `C²`/`C¹`, asymptotically flat, finite-ADM-mass static solutions for every `M₀ ≥ 0`, and
  `theorem_one_zero_black_hole` records the `M₀ = 0` family with `R₀ = √L₀` and `Γ → 8 / 9`.
- **Remark 3.9 & Section 5.3**: `exists_multi_shell_photon_spheres` proves by induction on
  `N : ℕ` the existence of global `C²`/`C¹` asymptotically flat solutions with `N` nested shells
  separated by Schwarzschild vacuum gaps each containing a distinct photon sphere `r_* = 3 M_k`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 3):
Theorem 3.5, Theorem 3.10, and Remarks 3.6–3.9.

## Formalization notes

None.
-/

public section

open Filter Lorentzian MeasureTheory Set
open scoped Topology intervalIntegral Matrix

namespace Papers.arxiv_2102_08170

section AuxiliaryMatterAndMass

private theorem pos_of_gt_crit {M₀ L₀ : ℝ} (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    0 < L₀ := by
  rw [criticalAngularMomentum_def] at hL₀
  nlinarith [sq_nonneg M₀]

private theorem matter_eq_zero_of_dist_zero {f : ℝ → ℝ → ℝ → ℝ} {r : ℝ}
    (hf : ∀ w L, f r w L = 0) :
    energyDensity f r = 0 ∧ radialPressure f r = 0 ∧ tangentialPressure f r = 0 :=
  ⟨by simp [energyDensity_def, hf],
   by simp [radialPressure_def, hf],
   by simp [tangentialPressure_def, hf]⟩

private theorem intervalIntegrable_r2_of_c1 {a b M₀ : ℝ} {ρ : ℝ → ℝ} (ha : 2 * M₀ < a)
    (hab : a ≤ b) (hρ : ContDiffOn ℝ 1 ρ (Ioi (2 * M₀))) :
    IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume a b := by
  have hsub : Icc a b ⊆ Ioi (2 * M₀) := fun s hs ↦ lt_of_lt_of_le ha hs.1
  exact ((continuousOn_pow 2).mul (hρ.continuousOn.mono hsub)).intervalIntegrable_of_Icc hab

private theorem intervalIntegrable_zero_on {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, g s = 0) :
    IntervalIntegrable g volume a b ∧ ∫ s in a..b, g s = 0 := by
  have hzero : ∀ s ∈ uIcc a b, g s = 0 := fun s hs ↦ hg s (uIcc_of_le hab ▸ hs)
  refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ ?_, ?_⟩
  · rw [uIoc_of_le hab] at hs
    exact (hg s (Ioc_subset_Icc_self hs)).symm
  · rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private theorem hawkingMass_eq_split {M₀ a b r : ℝ} {ρ : ℝ → ℝ}
    (hint1 : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume a b)
    (hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume b r)
    (h1 : ∫ s in a..b, s ^ 2 * ρ s = 0) :
    hawkingMass M₀ a ρ r = hawkingMass M₀ b ρ r := by
  rw [hawkingMass_def, hawkingMass_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, zero_add]

private theorem schwarzschildMetric_regular_props {μ lam : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {x : Fin 4 → ℝ} (hx1 : 2 * M₀ < x 1) (hx2 : Real.sin (x 2) ≠ 0) :
    (schwarzschildMetric μ lam x).det ≠ 0 ∧
      schwarzschildMetric μ lam x * schwarzschildInvMetric μ lam x = 1 ∧
      ∀ i j : Fin 4,
        schwarzschildBilin μ lam x (schwarzschildLorentzFrame μ lam x i)
          (schwarzschildLorentzFrame μ lam x j) = Matrix.diagonal ![-1, 1, 1, 1] i j := by
  have hx : x ∈ efRegularChart := mem_efRegularChart_iff.mpr ⟨(by linarith : 0 < x 1).ne', hx2⟩
  exact ⟨det_schwarzschildMetric_ne_zero μ lam hx, schwarzschildMetric_mul_inv μ lam hx,
    schwarzschildBilin_lorentzFrame μ lam hx⟩

private theorem polytropicRhoZeroHalf_congr_pt {E₀ L₀ : ℝ} {μ₁ μ₂ : ℝ → ℝ} {r : ℝ}
    (h : μ₁ r = μ₂ r) :
    polytropicRhoZeroHalf E₀ L₀ μ₁ r = polytropicRhoZeroHalf E₀ L₀ μ₂ r := by
  rw [polytropicRhoZeroHalf_def, polytropicRhoZeroHalf_def, h]

private theorem polytropicPressZeroHalf_congr_pt {E₀ L₀ : ℝ} {μ₁ μ₂ : ℝ → ℝ} {r : ℝ}
    (h : μ₁ r = μ₂ r) :
    polytropicPressZeroHalf E₀ L₀ μ₁ r = polytropicPressZeroHalf E₀ L₀ μ₂ r := by
  rw [polytropicPressZeroHalf_def, polytropicPressZeroHalf_def, h]

private theorem polytropicTangPressZeroHalf_congr_pt {E₀ L₀ : ℝ} {μ₁ μ₂ : ℝ → ℝ} {r : ℝ}
    (h : μ₁ r = μ₂ r) :
    polytropicTangPressZeroHalf E₀ L₀ μ₁ r = polytropicTangPressZeroHalf E₀ L₀ μ₂ r := by
  rw [polytropicTangPressZeroHalf_def, polytropicTangPressZeroHalf_def, h]

end AuxiliaryMatterAndMass

section MultiShellConstruction

private structure MultiShellProfile where
  μ : ℝ → ℝ
  lam : ℝ → ℝ
  f : ℝ → ℝ → ℝ → ℝ
  R₀ : ℕ → ℝ
  R₁ : ℕ → ℝ
  L₀ : ℕ → ℝ
  M : ℕ → ℝ

private def IsValidMultiShellProfile (M₀ : ℝ) (N : ℕ) (d : MultiShellProfile) : Prop :=
  ContDiffOn ℝ 2 d.μ (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 2 d.lam (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 1 (energyDensity d.f) (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 1 (radialPressure d.f) (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 1 (tangentialPressure d.f) (Ioi (2 * M₀)) ∧
    (∀ r ∈ Ioi (2 * M₀), einsteinEq12 d.lam (energyDensity d.f) r) ∧
    (∀ r ∈ Ioi (2 * M₀), einsteinEq22 d.μ d.lam (radialPressure d.f) r) ∧
    (∀ r ∈ Ioi (2 * M₀), einsteinEq4 d.μ d.lam (tangentialPressure d.f) r) ∧
    IsStaticVlasovSolutionOn d.f d.μ (Ioi (2 * M₀)) ∧
    (∀ r w L, 0 ≤ d.f r w L) ∧
    IsAsymptoticallyFlat d.μ d.lam ∧
    (∀ r ∈ Ioi (2 * M₀),
      Real.exp (-2 * d.lam r) = 1 - 2 * hawkingMass M₀ (2 * M₀) (energyDensity d.f) r / r) ∧
    (∀ r ≥ 2 * M₀,
      IntervalIntegrable (fun s ↦ s ^ 2 * energyDensity d.f s) volume (2 * M₀) r) ∧
    (N = 0 → ∀ r w L, d.f r w L = 0) ∧
    (N = 0 → d.μ = schwarzschildMu M₀) ∧
    (N = 0 → d.lam = schwarzschildLam M₀) ∧
    (0 < N →
      let m := hawkingMass M₀ (2 * M₀) (energyDensity d.f)
      (∀ k < N, 2 * M₀ < d.R₀ k ∧ d.R₀ k + shellScale < d.R₁ k ∧
        d.R₁ k ≤ d.R₀ k + 50 * shellScale ∧
        d.R₁ k < photonSphereRadius (d.M k) ∧ M₀ < d.M k ∧ 0 < d.M k) ∧
      (photonSphereRadius M₀ < d.R₀ 0) ∧
      (∀ k, k + 1 < N → d.R₁ k < d.R₀ (k + 1) ∧ d.M k < d.M (k + 1)) ∧
      (∀ r ≤ d.R₀ 0, ∀ w L, d.f r w L = 0) ∧
      (∀ r ∈ Ioc (2 * M₀) (d.R₀ 0), m r = M₀ ∧ d.lam r = schwarzschildLam M₀ r) ∧
      (∀ k < N, ∀ r ∈ Ioo (d.R₀ k) (d.R₁ k),
        0 < energyDensity d.f r ∧ 0 < radialPressure d.f r ∧ 0 < tangentialPressure d.f r) ∧
      (∀ k < N, (∀ w L, d.f (d.R₀ k) w L = 0) ∧ (∀ w L, d.f (d.R₁ k) w L = 0)) ∧
      (∀ k, k + 1 < N →
        d.R₁ k < photonSphereRadius (d.M k) ∧ photonSphereRadius (d.M k) < d.R₀ (k + 1) ∧
        (∀ r ∈ Ioo (d.R₁ k) (d.R₀ (k + 1)),
          (∀ w L, d.f r w L = 0) ∧ m r = d.M k ∧ d.lam r = schwarzschildLam (d.M k) r) ∧
        ∃ c : ℝ, ∀ r ∈ Ioo (d.R₁ k) (d.R₀ (k + 1)), d.μ r = schwarzschildMu (d.M k) r - c) ∧
      (∀ r ≥ d.R₁ (N - 1),
        (∀ w L, d.f r w L = 0) ∧ m r = d.M (N - 1) ∧
        d.μ r = schwarzschildMu (d.M (N - 1)) r ∧ d.lam r = schwarzschildLam (d.M (N - 1)) r) ∧
      (∀ r ≥ d.R₀ 0, 2 * m r / r < 8 / 9) ∧
      (∀ k < N, 3 / 4 ≤ 2 * m (d.R₁ k) / d.R₁ k ∧ 2 * m (d.R₁ k) / d.R₁ k < 8 / 9))

private abbrev MultiShellData (M₀ : ℝ) (N : ℕ) : Type :=
  { d : MultiShellProfile // IsValidMultiShellProfile M₀ N d }

private noncomputable def buildMultiShellBase (M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    MultiShellData M₀ 0 :=
  ⟨{ μ := schwarzschildMu M₀
     lam := schwarzschildLam M₀
     f := fun _ _ _ ↦ 0
     R₀ := fun _ ↦ 0
     R₁ := fun _ ↦ 0
     L₀ := fun _ ↦ 0
     M := fun _ ↦ M₀ },
   ⟨contDiffOn_schwarzschildMu hM₀,
    contDiffOn_schwarzschildLam hM₀,
    by
      rw [show energyDensity (fun _ _ _ ↦ 0) = fun _ ↦ 0 from funext energyDensity_zero]
      exact contDiffOn_const,
    by
      rw [show radialPressure (fun _ _ _ ↦ 0) = fun _ ↦ 0 from funext radialPressure_zero]
      exact contDiffOn_const,
    by
      rw [show tangentialPressure (fun _ _ _ ↦ 0) = fun _ ↦ 0 from
        funext tangentialPressure_zero]
      exact contDiffOn_const,
    fun r hr ↦ by
      rw [show energyDensity (fun _ _ _ ↦ 0) = fun _ ↦ 0 from funext energyDensity_zero]
      exact einsteinEq12_schwarzschild hM₀ hr,
    fun r hr ↦ by
      rw [show radialPressure (fun _ _ _ ↦ 0) = fun _ ↦ 0 from funext radialPressure_zero]
      simpa only [sub_zero] using einsteinEq22_schwarzschild (c := 0) hM₀ hr,
    fun r hr ↦ by
      rw [show tangentialPressure (fun _ _ _ ↦ 0) = fun _ ↦ 0 from
        funext tangentialPressure_zero]
      simpa only [sub_zero] using einsteinEq4_schwarzschild (c := 0) hM₀ hr,
    isStaticVlasovSolutionOn_zero _ _,
    fun _ _ _ ↦ le_rfl,
    isAsymptoticallyFlat_schwarzschild M₀,
    fun r hr ↦ by
      have hm0 : hawkingMass M₀ (2 * M₀) (energyDensity (fun _ _ _ ↦ 0)) r = M₀ := by
        simp [hawkingMass_def, energyDensity_zero]
      rw [hm0, exp_neg_two_mul_schwarzschildLam hM₀ hr],
    fun r _ ↦ by simp [energyDensity_zero],
    fun _ _ _ _ ↦ rfl,
    fun _ ↦ rfl,
    fun _ ↦ rfl,
    fun h ↦ absurd h (Nat.not_lt_zero 0)⟩⟩

private noncomputable def buildMultiShellStep (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (N : ℕ)
    (prev : MultiShellData M₀ N) : MultiShellData M₀ (N + 1) :=
  let d := prev.1
  let M_in : ℝ := if N = 0 then M₀ else d.M (N - 1)
  let R_prev : ℝ := if N = 0 then 3 * M₀ else d.R₁ (N - 1)
  let L₀_new : ℝ := L_thresh M_in
  let R₀_new : ℝ := innerShellRadius M_in L₀_new
  let R₁_new : ℝ := outerShellRadius M_in L₀_new
  let M_new : ℝ := shellMassSol M_in L₀_new R₁_new
  let μ_new := addShellMu M_in L₀_new R₁_new d.μ
  let lam_new := addShellLam M_in L₀_new R₁_new d.lam
  let f_new := addShellDist M_in L₀_new R₁_new d.μ d.f
  let R₀_fn : ℕ → ℝ := fun k ↦ if k < N then d.R₀ k else R₀_new
  let R₁_fn : ℕ → ℝ := fun k ↦ if k < N then d.R₁ k else R₁_new
  let L₀_fn : ℕ → ℝ := fun k ↦ if k < N then d.L₀ k else L₀_new
  let M_fn : ℕ → ℝ := fun k ↦ if k < N then d.M k else M_new
  ⟨{ μ := μ_new
     lam := lam_new
     f := f_new
     R₀ := R₀_fn
     R₁ := R₁_fn
     L₀ := L₀_fn
     M := M_fn }, by
    obtain ⟨hμ_c2_prev, hlam_c2_prev, hρ_c1_prev, hp_c1_prev, hpT_c1_prev, hee12_prev,
      hee22_prev, hee4_prev, hvlasov_prev, hf_nn_prev, _, hm_eq_lam_prev, h_int_prev,
      hm_zero_on_prev, hμ_zero_on_prev, hlam_zero_on_prev, hpos_N_prev⟩ := prev.2
    have hM_in : 0 ≤ M_in := by
      dsimp only [M_in]
      split_ifs with h0
      · exact hM₀
      · exact (hpos_N_prev (Nat.pos_of_ne_zero h0)).1 (N - 1)
          (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) |>.2.2.2.2.2.le
    have hL₀_ge : L_thresh M_in ≤ L₀_new := le_rfl
    have hcrit : criticalAngularMomentum M_in 1 < L₀_new := criticalAngularMomentum_lt_L_thresh M_in
    have hL₀_pos : 0 < L₀_new := pos_of_gt_crit hcrit
    have hR₀_pos : 0 < R₀_new := innerShellRadius_pos hM_in hcrit
    have hR₀_gt3 : 3 * M_in < R₀_new := by
      simpa only [photonSphereRadius_def] using innerShellRadius_gt_photonSphere hM_in hcrit
    have hgap : max R_prev (3 * M_in) < R₀_new := by
      by_cases h0 : N = 0
      · have hR_eq : R_prev = 3 * M₀ := ite_eq_left h0
        have hM_eq : M_in = M₀ := ite_eq_left h0
        rw [hR_eq, hM_eq, max_self, ← hM_eq]
        exact hR₀_gt3
      · have hpos := Nat.pos_of_ne_zero h0
        have hR_eq : R_prev = d.R₁ (N - 1) := ite_eq_right h0
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right h0
        have hlt := (hpos_N_prev hpos).1 (N - 1) (Nat.sub_lt hpos Nat.one_pos) |>.2.2.2.1
        rw [photonSphereRadius_def] at hlt
        rw [hR_eq, hM_eq]
        exact lt_of_le_of_lt (max_le hlt.le le_rfl) (hM_eq ▸ hR₀_gt3)
    have hprev_lt : R_prev < R₀_new := lt_of_le_of_lt (le_max_left _ _) hgap
    obtain ⟨hR₁_gt_d, hR₁_le, hγ_R₁, _, hmat_pos, _, _, h34, hphoton, hM_gt, _⟩ :=
      outerShellRadius_spec hM_in hL₀_ge
    have hδ := shellScale_pos
    have hR₁_gt : R₀_new < R₁_new := by linarith
    have hcomp_R₁ : 2 / 3 < 2 * M_new / R₁_new := by linarith
    have hM_out_gt0 : 0 < M_new := lt_of_le_of_lt hM_in hM_gt
    have hM_out_gt_M₀ : M₀ < M_new := by
      change M₀ < shellMassSol M_in L₀_new R₁_new
      by_cases h0 : N = 0
      · have hM_eq : M_in = M₀ := ite_eq_left h0
        exact hM_eq ▸ hM_gt
      · have hpos := Nat.pos_of_ne_zero h0
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right h0
        have hgt := (hpos_N_prev hpos).1 (N - 1) (Nat.sub_lt hpos Nat.one_pos) |>.2.2.2.2.1
        exact lt_trans hgt (hM_eq ▸ hM_gt)
    have hμ_in_ext : ∀ r > R_prev, d.μ r = schwarzschildMu M_in r := fun r hr ↦ by
      by_cases h0 : N = 0
      · have hM_eq : M_in = M₀ := ite_eq_left h0
        rw [hM_eq, hμ_zero_on_prev h0]
      · have hR_eq : R_prev = d.R₁ (N - 1) := ite_eq_right h0
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right h0
        rw [hM_eq]
        exact ((hpos_N_prev (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2.1 r (hR_eq ▸ hr).le).2.2.1
    have hlam_in_ext : ∀ r > R_prev, d.lam r = schwarzschildLam M_in r := fun r hr ↦ by
      by_cases h0 : N = 0
      · have hM_eq : M_in = M₀ := ite_eq_left h0
        rw [hM_eq, hlam_zero_on_prev h0]
      · have hR_eq : R_prev = d.R₁ (N - 1) := ite_eq_right h0
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right h0
        rw [hM_eq]
        exact ((hpos_N_prev (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2.1 r (hR_eq ▸ hr).le).2.2.2
    have hf_in_ext : ∀ r > R_prev, ∀ w L, d.f r w L = 0 := fun r hr w L ↦ by
      by_cases h0 : N = 0
      · exact hm_zero_on_prev h0 r w L
      · have hR_eq : R_prev = d.R₁ (N - 1) := ite_eq_right h0
        exact ((hpos_N_prev (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2.1 r (hR_eq ▸ hr).le).1 w L
    have hm_in_ext : ∀ r ≥ R_prev, hawkingMass M₀ (2 * M₀) (energyDensity d.f) r = M_in := by
      intro r hr
      by_cases h0 : N = 0
      · have hM_eq : M_in = M₀ := ite_eq_left h0
        have heq : ∀ s, energyDensity d.f s = 0 := fun s ↦
          (matter_eq_zero_of_dist_zero (hm_zero_on_prev h0 s)).1
        rw [hM_eq]
        simp [hawkingMass_def, heq]
      · have hR_eq : R_prev = d.R₁ (N - 1) := ite_eq_right h0
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right h0
        rw [hM_eq]
        exact ((hpos_N_prev (Nat.pos_of_ne_zero h0)).2.2.2.2.2.2.2.2.1 r (hR_eq ▸ hr)).2.1
    have hμ_c2_new : ContDiffOn ℝ 2 μ_new (Ioi (2 * M₀)) :=
      contDiffOn_addShellMu hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_c2_prev hμ_in_ext
    have hlam_c2_new : ContDiffOn ℝ 2 lam_new (Ioi (2 * M₀)) :=
      contDiffOn_addShellLam hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hlam_c2_prev hlam_in_ext
    have hρ_c1_new : ContDiffOn ℝ 1 (energyDensity f_new) (Ioi (2 * M₀)) :=
      contDiffOn_energyDensity_addShellDist hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hρ_c1_prev
        hμ_in_ext hf_in_ext
    have hp_c1_new : ContDiffOn ℝ 1 (radialPressure f_new) (Ioi (2 * M₀)) :=
      contDiffOn_radialPressure_addShellDist hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hp_c1_prev
        hμ_in_ext hf_in_ext
    have hpT_c1_new : ContDiffOn ℝ 1 (tangentialPressure f_new) (Ioi (2 * M₀)) :=
      contDiffOn_tangentialPressure_addShellDist hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁
        hpT_c1_prev hμ_in_ext hf_in_ext
    have hee12_new : ∀ r ∈ Ioi (2 * M₀), einsteinEq12 lam_new (energyDensity f_new) r :=
      fun _ hr ↦ einsteinEq12_addShell hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hee12_prev
        hμ_in_ext hlam_in_ext hf_in_ext hr
    have hee22_new : ∀ r ∈ Ioi (2 * M₀), einsteinEq22 μ_new lam_new (radialPressure f_new) r :=
      fun _ hr ↦ einsteinEq22_addShell hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hee22_prev
        hμ_in_ext hlam_in_ext hf_in_ext hr
    have hee4_new : ∀ r ∈ Ioi (2 * M₀),
        einsteinEq4 μ_new lam_new (tangentialPressure f_new) r :=
      fun _ hr ↦ einsteinEq4_addShell hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_c2_prev
        hlam_c2_prev hp_c1_prev hee12_prev hee22_prev hee4_prev hμ_in_ext hlam_in_ext hf_in_ext hr
    have hvlasov_new : IsStaticVlasovSolutionOn f_new μ_new (Ioi (2 * M₀)) :=
      isStaticVlasovSolutionOn_addShellDist hM₀ hM_in hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_c2_prev
        hvlasov_prev hμ_in_ext hf_in_ext
    have hf_nn_new : ∀ r w L, 0 ≤ f_new r w L := fun r w L ↦ addShellDist_nonneg (hf_nn_prev r w L)
    have hflat_new : IsAsymptoticallyFlat μ_new lam_new := isAsymptoticallyFlat_addShell hR₁_gt
    have hext_new := addShell_exterior_eq_schwarzschild (μ_in := d.μ) (lam_in := d.lam)
      hM_in hcrit hgap hR₁_gt hγ_R₁ hf_in_ext
    have hf_R₀_new : ∀ w L, f_new R₀_new w L = 0 := fun w L ↦ by
      dsimp only [f_new, R₀_new]
      rw [addShellDist_eq_shell hM_in hcrit hprev_lt hμ_in_ext hf_in_ext le_rfl hR₁_gt.le w L]
      exact polytropicAnsatz_eq_zero_of_gammaExponent_nonpos (by norm_num) hL₀_pos hR₀_pos
        (gammaExponent_shellMuSol_init M_in L₀_new).le w L
    have h2M_lt_R₀_new : 2 * M₀ < R₀_new := by
      dsimp only [M_in] at hR₀_gt3
      split_ifs at hR₀_gt3 with h0
      · linarith
      · have hgt := (hpos_N_prev (Nat.pos_of_ne_zero h0)).1 (N - 1)
          (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) |>.2.2.2.2.1
        linarith
    have hρ_eq_left : ∀ s ≤ R₀_new, energyDensity f_new s = energyDensity d.f s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · rw [(matter_eq_zero_of_dist_zero hf_R₀_new).1,
          (matter_eq_zero_of_dist_zero (hf_in_ext _ hprev_lt)).1]
      · have hf_eq : ∀ w L, f_new s w L = d.f s w L := fun w L ↦ by
          dsimp only [f_new]
          rw [addShellDist_eq_left hlt w L]
        simp only [energyDensity_def, hf_eq]
    have h_int_new : ∀ r ≥ 2 * M₀,
        IntervalIntegrable (fun s ↦ s ^ 2 * energyDensity f_new s) volume (2 * M₀) r := by
      intro r hr
      rcases le_or_gt r R₀_new with hle | hgt
      · exact (h_int_prev r hr).congr fun s hs ↦ by
          rw [uIoc_of_le hr] at hs
          rw [hρ_eq_left s (hs.2.trans hle)]
      · have h1 : IntervalIntegrable (fun s ↦ s ^ 2 * energyDensity f_new s) volume
            (2 * M₀) R₀_new :=
          (h_int_prev R₀_new h2M_lt_R₀_new.le).congr fun s hs ↦ by
            rw [uIoc_of_le h2M_lt_R₀_new.le] at hs
            rw [hρ_eq_left s hs.2]
        exact h1.trans (intervalIntegrable_r2_of_c1 h2M_lt_R₀_new hgt.le hρ_c1_new)
    have hm_left : ∀ r ∈ Icc (2 * M₀) R₀_new,
        hawkingMass M₀ (2 * M₀) (energyDensity f_new) r =
          hawkingMass M₀ (2 * M₀) (energyDensity d.f) r := by
      intro r hr
      rw [hawkingMass_def, hawkingMass_def]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      rw [hρ_eq_left s (hs.2.trans hr.2)]
    have hm_shell : ∀ r ∈ Icc R₀_new R₁_new,
        hawkingMass M₀ (2 * M₀) (energyDensity f_new) r = shellMassSol M_in L₀_new r := by
      intro r hr
      have hm_R₀ : hawkingMass M₀ (2 * M₀) (energyDensity f_new) R₀_new = M_in := by
        rw [hm_left R₀_new ⟨h2M_lt_R₀_new.le, le_rfl⟩, hm_in_ext R₀_new hprev_lt.le]
      have hint1 := h_int_new R₀_new h2M_lt_R₀_new.le
      have hint2 := intervalIntegrable_r2_of_c1 h2M_lt_R₀_new hr.1 hρ_c1_new
      have hcongr : ∫ s in R₀_new..r, s ^ 2 * energyDensity f_new s =
          ∫ s in R₀_new..r, s ^ 2 * polytropicRhoZeroHalf 1 L₀_new (shellMuSol M_in L₀_new) s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        rw [(addShell_matter_eq_shell hM_in hcrit hprev_lt hμ_in_ext hf_in_ext hs.1
          (hs.2.trans hr.2)).1]
      rw [hawkingMass_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        mul_add, ← add_assoc, ← hawkingMass_def M₀ (2 * M₀) (energyDensity f_new) R₀_new,
        hm_R₀, hcongr, ← hawkingMass_def, ← shellMassSol_eq_hawkingMass hM_in hcrit hr.1]
    have hm_right : ∀ r ≥ R₁_new,
        hawkingMass M₀ (2 * M₀) (energyDensity f_new) r = M_new := by
      intro r hr
      have h1 : IntervalIntegrable (fun s ↦ s ^ 2 * energyDensity f_new s) volume
          (2 * M₀) R₁_new := h_int_new R₁_new (le_trans h2M_lt_R₀_new.le hR₁_gt.le)
      have h_zero : ∀ s ∈ Icc R₁_new r, s ^ 2 * energyDensity f_new s = 0 := fun s hs ↦ by
        have hf0 : ∀ w L, f_new s w L = 0 := hext_new.2.2.1 s hs.1
        rw [(matter_eq_zero_of_dist_zero hf0).1, mul_zero]
      obtain ⟨h2, h2z⟩ := intervalIntegrable_zero_on hr h_zero
      rw [hawkingMass_def, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, h2z, add_zero,
        ← hawkingMass_def]
      exact hm_shell R₁_new ⟨hR₁_gt.le, le_rfl⟩
    have hm_eq_lam_new : ∀ r ∈ Ioi (2 * M₀),
        Real.exp (-2 * lam_new r) =
          1 - 2 * hawkingMass M₀ (2 * M₀) (energyDensity f_new) r / r := by
      intro r hr
      dsimp only [lam_new]
      rcases le_or_gt r R₀_new with hle | hgt
      · rw [addShellLam_eq_left hle, hm_left r ⟨hr.out.le, hle⟩]
        exact hm_eq_lam_prev r hr
      · rcases le_or_gt r R₁_new with hle1 | hgt1
        · rw [addShellLam_eq_shell hgt hle1, hm_shell r ⟨hgt.le, hle1⟩]
          exact exp_neg_two_mul_shellLamSol hM_in hcrit hgt.le
        · have h2M_lt_R₁ : 2 * M_new < R₁_new := by
            have hlt89 : 2 * M_new / R₁_new < 8 / 9 :=
              shellMassSol_compactness_lt hM_in hcrit R₁_new hR₁_gt.le
            have hR₁_pos : 0 < R₁_new := lt_trans hR₀_pos hR₁_gt
            rw [div_lt_iff₀ hR₁_pos] at hlt89
            linarith
          rw [addShellLam_eq_right hR₁_gt hgt1.le, hm_right r hgt1.le,
            exp_neg_two_mul_schwarzschildLam hM_out_gt0.le (lt_trans h2M_lt_R₁ hgt1)]
    refine ⟨hμ_c2_new, hlam_c2_new, hρ_c1_new, hp_c1_new, hpT_c1_new, hee12_new, hee22_new,
      hee4_new, hvlasov_new, hf_nn_new, hflat_new, hm_eq_lam_new, h_int_new,
      fun h ↦ absurd h (Nat.succ_ne_zero N),
      fun h ↦ absurd h (Nat.succ_ne_zero N),
      fun h ↦ absurd h (Nat.succ_ne_zero N),
      fun _ ↦ ?_⟩
    dsimp only
    have hk_lt : ∀ {k}, k < N → R₀_fn k = d.R₀ k ∧ R₁_fn k = d.R₁ k ∧
        L₀_fn k = d.L₀ k ∧ M_fn k = d.M k := fun {k} hk ↦ by
      simp [R₀_fn, R₁_fn, L₀_fn, M_fn, hk]
    have hN_eq : R₀_fn N = R₀_new ∧ R₁_fn N = R₁_new ∧
        L₀_fn N = L₀_new ∧ M_fn N = M_new := by
      simp [R₀_fn, R₁_fn, L₀_fn, M_fn]
    have hR₀_0_eq : R₀_fn 0 ≤ R₀_new := by
      by_cases h0 : N = 0
      · subst h0
        simp [R₀_fn]
      · have hpos := Nat.pos_of_ne_zero h0
        rw [(hk_lt hpos).1]
        have hlt1 : d.R₀ 0 < d.R₁ 0 := by
          have hp := (hpos_N_prev hpos).1 0 hpos
          linarith [hp.2.1]
        have hrec : ∀ m, m ≤ N - 1 → d.R₀ 0 < d.R₁ m := by
          intro m hm
          induction m with
          | zero => exact hlt1
          | succ m ih =>
            have hm1 : m ≤ N - 1 := Nat.le_of_succ_le hm
            have hlt_step : m + 1 < N := by omega
            have hgap_m := (hpos_N_prev hpos).2.2.1 m hlt_step
            have hr_m := (hpos_N_prev hpos).1 (m + 1) hlt_step
            exact lt_trans (lt_trans (ih hm1) hgap_m.1) (by linarith [hr_m.2.1])
        have hle_last : d.R₀ 0 < d.R₁ (N - 1) := hrec (N - 1) le_rfl
        have hprev_eq : R_prev = d.R₁ (N - 1) := ite_eq_right h0
        exact (lt_trans hle_last (hprev_eq ▸ hprev_lt)).le
    have hlt_all : ∀ k < N, R₁_fn k < R₀_new := fun k hk ↦ by
      have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
      rw [(hk_lt hk).2.1]
      have hrec : ∀ m, k + m ≤ N - 1 → d.R₁ k ≤ d.R₁ (k + m) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm1 : k + m ≤ N - 1 := by omega
          have hlt_step : k + m + 1 < N := by omega
          have hgap_m := (hpos_N_prev hpos).2.2.1 (k + m) hlt_step
          have hr_m := (hpos_N_prev hpos).1 (k + m + 1) hlt_step
          have hr_lt : d.R₀ (k + m + 1) < d.R₁ (k + m + 1) := by linarith [hr_m.2.1]
          rw [← add_assoc]
          exact le_trans (ih hm1) (le_trans hgap_m.1.le hr_lt.le)
      have hle_last : d.R₁ k ≤ d.R₁ (N - 1) := by
        have := hrec (N - 1 - k) (by omega)
        rwa [show k + (N - 1 - k) = N - 1 by omega] at this
      have hprev_eq : R_prev = d.R₁ (N - 1) := ite_eq_right hpos.ne'
      exact lt_of_le_of_lt hle_last (hprev_eq ▸ hprev_lt)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
      · rw [(hk_lt hkN).1, (hk_lt hkN).2.1, (hk_lt hkN).2.2.2]
        exact (hpos_N_prev (lt_of_le_of_lt (Nat.zero_le k) hkN)).1 k hkN
      · rw [hN_eq.1, hN_eq.2.1, hN_eq.2.2.2]
        exact ⟨h2M_lt_R₀_new, hR₁_gt_d, hR₁_le, hphoton, hM_out_gt_M₀, hM_out_gt0⟩
    · by_cases h0 : N = 0
      · subst h0
        simpa [R₀_fn, M_in, photonSphereRadius_def] using hR₀_gt3
      · rw [(hk_lt (Nat.pos_of_ne_zero h0)).1]
        exact (hpos_N_prev (Nat.pos_of_ne_zero h0)).2.1
    · intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk1 | hk1
      · have hkN : k < N := Nat.lt_of_succ_lt hk1
        rw [(hk_lt hkN).2.1, (hk_lt hk1).1, (hk_lt hkN).2.2.2, (hk_lt hk1).2.2.2]
        exact (hpos_N_prev (lt_of_le_of_lt (Nat.zero_le k) hkN)).2.2.1 k hk1
      · have hpos : 0 < N := by omega
        have hk_eq : k = N - 1 := by omega
        subst hk_eq
        have hkN : N - 1 < N := Nat.sub_lt hpos Nat.one_pos
        have hk_succ : N - 1 + 1 = N := by omega
        rw [(hk_lt hkN).2.1, (hk_lt hkN).2.2.2, hk_succ, hN_eq.1, hN_eq.2.2.2]
        have hprev_eq : R_prev = d.R₁ (N - 1) := ite_eq_right hpos.ne'
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right hpos.ne'
        exact ⟨hprev_eq ▸ hprev_lt, hM_eq ▸ hM_gt⟩
    · intro r hr w L
      by_cases h0 : N = 0
      · subst h0
        have hr_le : r ≤ R₀_new := by simpa [R₀_fn] using hr
        rcases eq_or_lt_of_le hr_le with rfl | hlt
        · exact hf_R₀_new w L
        · dsimp only [f_new]
          rw [addShellDist_eq_left hlt w L, hm_zero_on_prev rfl r w L]
      · have hpos := Nat.pos_of_ne_zero h0
        have hr_lt : r < R₀_new := lt_of_le_of_lt hr (by
          have hr_eq : R₀_fn 0 = d.R₀ 0 := (hk_lt hpos).1
          have h0_lt := hlt_all 0 hpos
          rw [(hk_lt hpos).2.1] at h0_lt
          have h_01 := (hpos_N_prev hpos).1 0 hpos
          linarith [h_01.2.1])
        dsimp only [f_new]
        rw [addShellDist_eq_left hr_lt w L]
        exact (hpos_N_prev hpos).2.2.2.1 r (by simpa [R₀_fn, hpos] using hr) w L
    · intro r hr
      by_cases h0 : N = 0
      · subst h0
        have hr_le : r ≤ R₀_new := by simpa [R₀_fn] using hr.2
        refine ⟨?_, ?_⟩
        · rw [hm_left r ⟨hr.1.le, hr_le⟩]
          have heq : ∀ s, energyDensity d.f s = 0 := fun s ↦
            (matter_eq_zero_of_dist_zero (hm_zero_on_prev rfl s)).1
          simp [hawkingMass_def, heq]
        · dsimp only [lam_new]
          rw [addShellLam_eq_left hr_le, hlam_zero_on_prev rfl]
      · have hpos := Nat.pos_of_ne_zero h0
        have hr_le0 : r ≤ d.R₀ 0 := by simpa [R₀_fn, hpos] using hr.2
        have hR₀_le : d.R₀ 0 ≤ R₀_new := by rwa [← (hk_lt hpos).1]
        have hr_le_new : r ≤ R₀_new := hr_le0.trans hR₀_le
        have hprev_r := (hpos_N_prev hpos).2.2.2.2.1 r ⟨hr.1, hr_le0⟩
        refine ⟨?_, ?_⟩
        · rw [hm_left r ⟨hr.1.le, hr_le_new⟩]
          exact hprev_r.1
        · dsimp only [lam_new]
          rw [addShellLam_eq_left hr_le_new]
          exact hprev_r.2
    · intro k hk r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
      · have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hkN
        rw [(hk_lt hkN).1, (hk_lt hkN).2.1] at hr
        have hr_lt_new : r < R₀_new := lt_trans hr.2 (by
          have h_all := hlt_all k hkN
          rwa [(hk_lt hkN).2.1] at h_all)
        have hf_eq : ∀ w L, f_new r w L = d.f r w L := fun w L ↦ by
          dsimp only [f_new]
          rw [addShellDist_eq_left hr_lt_new w L]
        have hm_eq : energyDensity f_new r = energyDensity d.f r ∧
            radialPressure f_new r = radialPressure d.f r ∧
            tangentialPressure f_new r = tangentialPressure d.f r :=
          ⟨by simp only [energyDensity_def, hf_eq],
           by simp only [radialPressure_def, hf_eq],
           by simp only [tangentialPressure_def, hf_eq]⟩
        rw [hm_eq.1, hm_eq.2.1, hm_eq.2.2]
        exact (hpos_N_prev hpos).2.2.2.2.2.1 k hkN r hr
      · rw [hN_eq.1, hN_eq.2.1] at hr
        have hm_eq := addShell_matter_eq_shell hM_in hcrit hprev_lt hμ_in_ext hf_in_ext
          hr.1.le hr.2.le
        rw [hm_eq.1, hm_eq.2.1, hm_eq.2.2]
        exact hmat_pos r hr
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
      · have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hkN
        rw [(hk_lt hkN).1, (hk_lt hkN).2.1]
        have h1_lt : d.R₁ k < R₀_new := by
          have h_all := hlt_all k hkN
          rwa [(hk_lt hkN).2.1] at h_all
        have h0_lt : d.R₀ k < R₀_new := lt_trans (by
          have hpk := (hpos_N_prev hpos).1 k hkN
          linarith [hpk.2.1]) h1_lt
        have hprev_z := (hpos_N_prev hpos).2.2.2.2.2.2.1 k hkN
        refine ⟨fun w L ↦ ?_, fun w L ↦ ?_⟩
        · dsimp only [f_new]
          rw [addShellDist_eq_left h0_lt w L]
          exact hprev_z.1 w L
        · dsimp only [f_new]
          rw [addShellDist_eq_left h1_lt w L]
          exact hprev_z.2 w L
      · rw [hN_eq.1, hN_eq.2.1]
        refine ⟨hf_R₀_new, fun w L ↦ ?_⟩
        dsimp only [f_new]
        exact hext_new.2.2.1 R₁_new le_rfl w L
    · intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk1 | hk1
      · have hpos : 0 < N := by omega
        have hkN : k < N := Nat.lt_of_succ_lt hk1
        rw [(hk_lt hkN).2.1, (hk_lt hk1).1, (hk_lt hkN).2.2.2]
        have hprev_gap := (hpos_N_prev hpos).2.2.2.2.2.2.2.1 k hk1
        have hr1_lt : d.R₀ (k + 1) < R₀_new := by
          have hp1 := (hpos_N_prev hpos).1 (k + 1) hk1
          have h1 : d.R₁ (k + 1) < R₀_new := by
            have h_all := hlt_all (k + 1) hk1
            rwa [(hk_lt hk1).2.1] at h_all
          linarith [hp1.2.1, shellScale_pos]
        refine ⟨hprev_gap.1, hprev_gap.2.1, fun r hr ↦ ?_, ?_⟩
        · have hr_lt_new : r < R₀_new := lt_trans hr.2 hr1_lt
          have hr_ge_2M : 2 * M₀ ≤ r := by
            have hp0 := (hpos_N_prev hpos).1 k hkN
            linarith [hp0.1, hp0.2.1, hr.1]
          have hpg := hprev_gap.2.2.1 r hr
          refine ⟨fun w L ↦ ?_, ?_, ?_⟩
          · dsimp only [f_new]
            rw [addShellDist_eq_left hr_lt_new w L]
            exact hpg.1 w L
          · rw [hm_left r ⟨hr_ge_2M, hr_lt_new.le⟩]
            exact hpg.2.1
          · dsimp only [lam_new]
            rw [addShellLam_eq_left hr_lt_new.le]
            exact hpg.2.2
        · obtain ⟨c, hc⟩ := hprev_gap.2.2.2
          refine ⟨c + shellAsymptoticShift M_in L₀_new R₁_new, fun r hr ↦ ?_⟩
          have hr_lt_new : r < R₀_new := lt_trans hr.2 hr1_lt
          dsimp only [μ_new]
          rw [addShellMu_eq_left hr_lt_new.le, hc r hr]
          ring
      · have hpos : 0 < N := by omega
        have hk_eq : k = N - 1 := by omega
        subst hk_eq
        have hkN : N - 1 < N := Nat.sub_lt hpos Nat.one_pos
        have hk_succ : N - 1 + 1 = N := by omega
        rw [(hk_lt hkN).2.1, (hk_lt hkN).2.2.2, hk_succ, hN_eq.1]
        have hprev_info := (hpos_N_prev hpos).1 (N - 1) hkN
        have hM_eq : M_in = d.M (N - 1) := ite_eq_right hpos.ne'
        refine ⟨hprev_info.2.2.2.1, ?_, fun r hr ↦ ?_,
          ⟨shellAsymptoticShift M_in L₀_new R₁_new, fun r hr ↦ ?_⟩⟩
        · rw [photonSphereRadius_def, ← hM_eq]
          exact hR₀_gt3
        · have hr_ge_2M : 2 * M₀ ≤ r := by linarith [hprev_info.1, hprev_info.2.1, hr.1]
          have hpe := (hpos_N_prev hpos).2.2.2.2.2.2.2.2.1 r hr.1.le
          refine ⟨fun w L ↦ ?_, ?_, ?_⟩
          · dsimp only [f_new]
            rw [addShellDist_eq_left hr.2 w L]
            exact hpe.1 w L
          · rw [hm_left r ⟨hr_ge_2M, hr.2.le⟩]
            exact hpe.2.1
          · dsimp only [lam_new]
            rw [addShellLam_eq_left hr.2.le]
            exact hpe.2.2.2
        · have hpe := (hpos_N_prev hpos).2.2.2.2.2.2.2.2.1 r hr.1.le
          dsimp only [μ_new]
          rw [addShellMu_eq_left hr.2.le, hpe.2.2.1]
    · intro r hr
      rw [Nat.add_sub_cancel] at hr ⊢
      rw [hN_eq.2.1] at hr
      rw [hN_eq.2.2.2]
      dsimp only [f_new, μ_new, lam_new]
      exact ⟨hext_new.2.2.1 r hr, hm_right r hr, hext_new.1 r hr, hext_new.2.1 r hr⟩
    · intro r hr
      rcases le_or_gt r R₀_new with hle | hgt
      · by_cases h0 : N = 0
        · subst h0
          have hr_eq : r = R₀_new := le_antisymm hle (by simpa [R₀_fn] using hr)
          subst hr_eq
          rw [hm_left R₀_new ⟨h2M_lt_R₀_new.le, le_rfl⟩, hm_in_ext R₀_new hprev_lt.le]
          have hlt1 : 2 * M_in / R₀_new < 2 / 3 := by
            rw [div_lt_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 3)]
            linarith
          linarith
        · have hpos := Nat.pos_of_ne_zero h0
          rw [hm_left r ⟨(by
            have hp0 := (hpos_N_prev hpos).1 0 hpos
            have hr0 : d.R₀ 0 ≤ r := by simpa [R₀_fn, hpos] using hr
            linarith [hp0.1] : 2 * M₀ ≤ r), hle⟩]
          exact (hpos_N_prev hpos).2.2.2.2.2.2.2.2.2.1 r (by simpa [R₀_fn, hpos] using hr)
      · rcases le_or_gt r R₁_new with hle1 | hgt1
        · rw [hm_shell r ⟨hgt.le, hle1⟩]
          exact shellMassSol_compactness_lt hM_in hcrit r hgt.le
        · rw [hm_right r hgt1.le]
          have hcomp_R₁' := shellMassSol_compactness_lt hM_in hcrit R₁_new hR₁_gt.le
          exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
            (lt_trans hR₀_pos hR₁_gt) hgt1.le) hcomp_R₁'
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
      · have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hkN
        rw [(hk_lt hkN).2.1]
        have h1_lt : d.R₁ k < R₀_new := by
          have h_all := hlt_all k hkN
          rwa [(hk_lt hkN).2.1] at h_all
        have hr_ge : 2 * M₀ ≤ d.R₁ k := by
          have hpk := (hpos_N_prev hpos).1 k hkN
          linarith [hpk.1, hpk.2.1]
        rw [hm_left (d.R₁ k) ⟨hr_ge, h1_lt.le⟩]
        exact (hpos_N_prev hpos).2.2.2.2.2.2.2.2.2.2 k hkN
      · rw [hN_eq.2.1, hm_shell R₁_new ⟨hR₁_gt.le, le_rfl⟩]
        exact ⟨h34, shellMassSol_compactness_lt hM_in hcrit R₁_new hR₁_gt.le⟩⟩

private noncomputable def buildMultiShell (M₀ : ℝ) (hM₀ : 0 ≤ M₀) :
    (N : ℕ) → MultiShellData M₀ N
  | 0 => buildMultiShellBase M₀ hM₀
  | N + 1 => buildMultiShellStep M₀ hM₀ N (buildMultiShell M₀ hM₀ N)

end MultiShellConstruction

section MainTheorems

/-- Predicate characterizing a global `C²`/`C¹`, nonnegative, asymptotically flat static
solution `(μ, λ, f)` to the massless spherically symmetric Einstein–Vlasov system on `(2 M₀, ∞)`
surrounding a Schwarzschild black hole of mass `M₀`. -/
def IsStaticMasslessEVSolution (M₀ : ℝ) (μ lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 μ (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 2 lam (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 1 (energyDensity f) (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 1 (radialPressure f) (Ioi (2 * M₀)) ∧
    ContDiffOn ℝ 1 (tangentialPressure f) (Ioi (2 * M₀)) ∧
    (∀ r ∈ Ioi (2 * M₀),
      einsteinEq12 lam (energyDensity f) r ∧
        einsteinEq22 μ lam (radialPressure f) r ∧
        einsteinEq4 μ lam (tangentialPressure f) r) ∧
    IsStaticVlasovSolutionOn f μ (Ioi (2 * M₀)) ∧
    (∀ r w L, 0 ≤ f r w L) ∧
    IsAsymptoticallyFlat μ lam

@[simp, grind =]
theorem isStaticMasslessEVSolution_iff (M₀ : ℝ) (μ lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsStaticMasslessEVSolution M₀ μ lam f ↔
      ContDiffOn ℝ 2 μ (Ioi (2 * M₀)) ∧
        ContDiffOn ℝ 2 lam (Ioi (2 * M₀)) ∧
        ContDiffOn ℝ 1 (energyDensity f) (Ioi (2 * M₀)) ∧
        ContDiffOn ℝ 1 (radialPressure f) (Ioi (2 * M₀)) ∧
        ContDiffOn ℝ 1 (tangentialPressure f) (Ioi (2 * M₀)) ∧
        (∀ r ∈ Ioi (2 * M₀),
          einsteinEq12 lam (energyDensity f) r ∧
            einsteinEq22 μ lam (radialPressure f) r ∧
            einsteinEq4 μ lam (tangentialPressure f) r) ∧
        IsStaticVlasovSolutionOn f μ (Ioi (2 * M₀)) ∧
        (∀ r w L, 0 ≤ f r w L) ∧
        IsAsymptoticallyFlat μ lam :=
  Iff.rfl

/-- Full-spacetime glued single-shell solution for any black hole mass `M₀ ≥ 0` and
supercritical angular momentum `L₀ ≥ L_thresh M₀`. -/
theorem singleShell_full_solution {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀) :
    let R₀ := innerShellRadius M₀ L₀
    let R₁ := outerShellRadius M₀ L₀
    let M := shellMassSol M₀ L₀ R₁
    let c := shellAsymptoticShift M₀ L₀ R₁
    let μ := addShellMu M₀ L₀ R₁ (schwarzschildMu M₀)
    let lam := addShellLam M₀ L₀ R₁ (schwarzschildLam M₀)
    let f := addShellDist M₀ L₀ R₁ (schwarzschildMu M₀) (fun _ _ _ ↦ 0)
    let m := hawkingMass M₀ (2 * M₀) (energyDensity f)
    photonSphereRadius M₀ < R₀ ∧
      R₀ + shellScale < R₁ ∧
      R₁ ≤ R₀ + 50 * shellScale ∧
      R₁ < photonSphereRadius M ∧
      M₀ < M ∧
      IsStaticMasslessEVSolution M₀ μ lam f ∧
      (∀ r ∉ Ioo R₀ R₁, ∀ w L, f r w L = 0) ∧
      (∀ r ∈ Ioo R₀ R₁,
        0 < energyDensity f r ∧ 0 < radialPressure f r ∧ 0 < tangentialPressure f r) ∧
      (∀ r ∈ Icc R₀ R₁, ∀ w L,
        f r w L = polytropicAnsatz (Real.exp (-c)) L₀ 0 (1 / 2 : ℝ)
          (conservedEnergy μ r w L) L) ∧
      (∀ r ≥ 2 * M₀, m r = if r ≤ R₀ then M₀ else gluedShellMass M₀ L₀ r) ∧
      (∀ r ∈ Ioi (2 * M₀),
        Real.exp (-2 * lam r) = 1 - 2 * m r / r ∧
          (r / 2) * (1 - Real.exp (-2 * lam r)) = m r) ∧
      (∀ r ≥ R₁, m r = M ∧ μ r = schwarzschildMu M r ∧ lam r = schwarzschildLam M r) ∧
      (3 / 4 ≤ compactnessRatio m R₀ ∧ compactnessRatio m R₀ < 8 / 9) ∧
      (∀ x : Fin 4 → ℝ, 2 * M₀ < x 1 → Real.sin (x 2) ≠ 0 →
        (schwarzschildMetric μ lam x).det ≠ 0 ∧
          schwarzschildMetric μ lam x * schwarzschildInvMetric μ lam x = 1 ∧
          ∀ i j : Fin 4,
            schwarzschildBilin μ lam x (schwarzschildLorentzFrame μ lam x i)
              (schwarzschildLorentzFrame μ lam x j) = Matrix.diagonal ![-1, 1, 1, 1] i j) := by
  intro R₀ R₁ M c μ lam f m
  have hcrit := lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hL₀_pos : 0 < L₀ := pos_of_gt_crit hcrit
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hcrit
  have hR₀_gt3 := innerShellRadius_gt_photonSphere hM₀ hcrit
  have h2M_lt_R₀ := two_mul_lt_innerShellRadius hM₀ hcrit
  have hgap : max (3 * M₀) (3 * M₀) < R₀ := by
    simpa only [max_self, photonSphereRadius_def] using hR₀_gt3
  have hprev_lt : 3 * M₀ < R₀ := lt_of_le_of_lt (le_max_left _ _) hgap
  obtain ⟨hR₁_gt_d, hR₁_le, hγ_R₁, _, hmat_pos, _, _, h34, hphoton, hM_gt, _⟩ :=
    outerShellRadius_spec hM₀ hL₀
  have hδ := shellScale_pos
  have hR₁_gt : R₀ < R₁ := by linarith
  have hcomp_R₁ : 2 / 3 < 2 * M / R₁ := by linarith
  have hμ_in_c2 : ContDiffOn ℝ 2 (schwarzschildMu M₀) (Ioi (2 * M₀)) :=
    contDiffOn_schwarzschildMu hM₀
  have hlam_in_c2 : ContDiffOn ℝ 2 (schwarzschildLam M₀) (Ioi (2 * M₀)) :=
    contDiffOn_schwarzschildLam hM₀
  have hρ0 : energyDensity (fun _ _ _ ↦ 0) = fun _ ↦ 0 := funext energyDensity_zero
  have hp0 : radialPressure (fun _ _ _ ↦ 0) = fun _ ↦ 0 := funext radialPressure_zero
  have hpT0 : tangentialPressure (fun _ _ _ ↦ 0) = fun _ ↦ 0 := funext tangentialPressure_zero
  have hρ0_c1 : ContDiffOn ℝ 1 (energyDensity (fun _ _ _ ↦ 0)) (Ioi (2 * M₀)) := by
    rw [hρ0]
    exact contDiffOn_const
  have hp0_c1 : ContDiffOn ℝ 1 (radialPressure (fun _ _ _ ↦ 0)) (Ioi (2 * M₀)) := by
    rw [hp0]
    exact contDiffOn_const
  have hpT0_c1 : ContDiffOn ℝ 1 (tangentialPressure (fun _ _ _ ↦ 0)) (Ioi (2 * M₀)) := by
    rw [hpT0]
    exact contDiffOn_const
  have hee12_in : ∀ r ∈ Ioi (2 * M₀),
      einsteinEq12 (schwarzschildLam M₀) (energyDensity (fun _ _ _ ↦ 0)) r := fun _ hr ↦ by
    rw [hρ0]
    exact einsteinEq12_schwarzschild hM₀ hr
  have hee22_in : ∀ r ∈ Ioi (2 * M₀),
      einsteinEq22 (schwarzschildMu M₀) (schwarzschildLam M₀)
        (radialPressure (fun _ _ _ ↦ 0)) r := fun _ hr ↦ by
    rw [hp0]
    simpa only [sub_zero] using einsteinEq22_schwarzschild (c := 0) hM₀ hr
  have hee4_in : ∀ r ∈ Ioi (2 * M₀),
      einsteinEq4 (schwarzschildMu M₀) (schwarzschildLam M₀)
        (tangentialPressure (fun _ _ _ ↦ 0)) r := fun _ hr ↦ by
    rw [hpT0]
    simpa only [sub_zero] using einsteinEq4_schwarzschild (c := 0) hM₀ hr
  have hμ_c2 := contDiffOn_addShellMu hM₀ hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_c2
    (fun _ _ ↦ rfl)
  have hlam_c2 := contDiffOn_addShellLam hM₀ hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hlam_in_c2
    (fun _ _ ↦ rfl)
  have hρ_c1 := contDiffOn_energyDensity_addShellDist (M₀ := M₀) hM₀ hcrit hgap hR₁_gt hγ_R₁
    hcomp_R₁ hρ0_c1 (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have hp_c1 := contDiffOn_radialPressure_addShellDist (M₀ := M₀) hM₀ hcrit hgap hR₁_gt hγ_R₁
    hcomp_R₁ hp0_c1 (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have hpT_c1 := contDiffOn_tangentialPressure_addShellDist (M₀ := M₀) hM₀ hcrit hgap hR₁_gt hγ_R₁
    hcomp_R₁ hpT0_c1 (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have hee : ∀ r ∈ Ioi (2 * M₀), einsteinEq12 lam (energyDensity f) r ∧
      einsteinEq22 μ lam (radialPressure f) r ∧ einsteinEq4 μ lam (tangentialPressure f) r :=
    fun r hr ↦
      ⟨einsteinEq12_addShell hM₀ hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hee12_in (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hr,
        einsteinEq22_addShell hM₀ hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hee22_in (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hr,
        einsteinEq4_addShell hM₀ hcrit hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_c2 hlam_in_c2
          hp0_c1 hee12_in hee22_in hee4_in
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hr⟩
  have hvlasov := isStaticVlasovSolutionOn_addShellDist hM₀ hM₀ hcrit hgap hR₁_gt hγ_R₁
    hcomp_R₁ hμ_in_c2 (isStaticVlasovSolutionOn_zero _ _) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have hev_sol : IsStaticMasslessEVSolution M₀ μ lam f :=
    ⟨hμ_c2, hlam_c2, hρ_c1, hp_c1, hpT_c1, hee, hvlasov, fun r w L ↦ addShellDist_nonneg le_rfl,
      isAsymptoticallyFlat_addShell hR₁_gt⟩
  have hext := addShell_exterior_eq_schwarzschild (μ_in := schwarzschildMu M₀)
    (lam_in := schwarzschildLam M₀) hM₀ hcrit hgap hR₁_gt hγ_R₁ (fun _ _ _ _ ↦ rfl)
  have hf_outside : ∀ r ∉ Ioo R₀ R₁, ∀ w L, f r w L = 0 := by
    intro r hr w L
    have hlt_or_ge : r ≤ R₀ ∨ R₁ ≤ r := by
      by_contra! h
      exact hr ⟨h.1, h.2⟩
    rcases hlt_or_ge with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · dsimp only [f, R₀]
        rw [addShellDist_eq_shell hM₀ hcrit hprev_lt (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) le_rfl
          hR₁_gt.le w L]
        exact polytropicAnsatz_eq_zero_of_gammaExponent_nonpos (by norm_num) hL₀_pos hR₀_pos
          (gammaExponent_shellMuSol_init M₀ L₀).le w L
      · dsimp only [f]
        rw [addShellDist_eq_left hlt w L]
    · exact hext.2.2.1 r hge w L
  have hf_ansatz : ∀ r ∈ Icc R₀ R₁, ∀ w L, f r w L = polytropicAnsatz (Real.exp (-c)) L₀ 0
      (1 / 2 : ℝ) (conservedEnergy μ r w L) L := by
    intro r hr w L
    dsimp only [f]
    rw [addShellDist_eq_shell hM₀ hcrit hprev_lt (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hr.1 hr.2
      w L]
    have hμ_eq : μ r = shellMuSol M₀ L₀ r - c := by
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · dsimp only [μ, c]
        rw [addShellMu_eq_left le_rfl, shellMuSol_init hM₀ hcrit, schwarzschildMu_def]
      · exact addShellMu_eq_shell hgt hr.2
    have hE : conservedEnergy μ r w L =
        conservedEnergy (fun s ↦ shellMuSol M₀ L₀ s - c) r w L := by
      simp only [conservedEnergy_def, hμ_eq]
    rw [hE]
    simpa only [mul_one] using
      (polytropicAnsatz_rescale_const 1 L₀ (1 / 2 : ℝ) c (shellMuSol M₀ L₀) r w L).symm
  have hρ_zero_left : ∀ s ≤ R₀, energyDensity f s = 0 := fun s hs ↦
    (matter_eq_zero_of_dist_zero fun w L ↦ hf_outside s (fun h ↦ not_lt.mpr hs h.1) w L).1
  have hm_eq : ∀ r ≥ 2 * M₀, m r = if r ≤ R₀ then M₀ else gluedShellMass M₀ L₀ r := by
    intro r hr
    by_cases hle : r ≤ R₀
    · rw [ite_eq_left hle]
      have h0 : ∀ s ∈ uIcc (2 * M₀) r, s ^ 2 * energyDensity f s = 0 := fun s hs ↦ by
        rw [uIcc_of_le hr] at hs
        rw [hρ_zero_left s (hs.2.trans hle), mul_zero]
      dsimp only [m]
      rw [hawkingMass_def, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero,
        mul_zero, add_zero]
    · have hgt : R₀ < r := not_le.mp hle
      rw [ite_eq_right hle]
      have h1_z : ∀ s ∈ Icc (2 * M₀) R₀, s ^ 2 * energyDensity f s = 0 := fun s hs ↦ by
        rw [hρ_zero_left s hs.2, mul_zero]
      obtain ⟨hint1, h1z⟩ := intervalIntegrable_zero_on h2M_lt_R₀.le h1_z
      have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * energyDensity f s) volume R₀ r :=
        intervalIntegrable_r2_of_c1 h2M_lt_R₀ hgt.le hρ_c1
      have hm_R₀ : m r = hawkingMass M₀ R₀ (energyDensity f) r :=
        hawkingMass_eq_split hint1 hint2 h1z
      rw [hm_R₀]
      rcases le_or_gt r R₁ with hle1 | hgt1
      · rw [gluedShellMass_def, ite_eq_left hle1, shellMassSol_eq_hawkingMass hM₀ hcrit hgt.le,
          hawkingMass_def, hawkingMass_def]
        congr 2
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hgt.le] at hs
        dsimp only [f]
        rw [(addShell_matter_eq_shell hM₀ hcrit hprev_lt (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          hs.1 (hs.2.trans hle1)).1]
      · rw [gluedShellMass_def, ite_eq_right (not_le.mpr hgt1),
          shellMassSol_eq_hawkingMass hM₀ hcrit hR₁_gt.le, hawkingMass_def, hawkingMass_def]
        have hint2a : IntervalIntegrable (fun s ↦ s ^ 2 * energyDensity f s) volume R₀ R₁ :=
          intervalIntegrable_r2_of_c1 h2M_lt_R₀ hR₁_gt.le hρ_c1
        have h2b_z : ∀ s ∈ Icc R₁ r, s ^ 2 * energyDensity f s = 0 := fun s hs ↦ by
          dsimp only [f]
          rw [(matter_eq_zero_of_dist_zero (hext.2.2.1 s hs.1)).1, mul_zero]
        obtain ⟨hint2b, h2bz⟩ := intervalIntegrable_zero_on hgt1.le h2b_z
        rw [← intervalIntegral.integral_add_adjacent_intervals hint2a hint2b, h2bz, add_zero]
        congr 2
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hR₁_gt.le] at hs
        dsimp only [f]
        rw [(addShell_matter_eq_shell hM₀ hcrit hprev_lt (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          hs.1 hs.2).1]
  have hlam_hawking : ∀ r ∈ Ioi (2 * M₀),
      Real.exp (-2 * lam r) = 1 - 2 * m r / r ∧
        (r / 2) * (1 - Real.exp (-2 * lam r)) = m r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr.out
    have hexp : Real.exp (-2 * lam r) = 1 - 2 * m r / r := by
      rw [hm_eq r hr.out.le]
      dsimp only [lam]
      rcases le_or_gt r R₀ with hle | hgt
      · rw [ite_eq_left hle, addShellLam_eq_left hle]
        exact exp_neg_two_mul_schwarzschildLam hM₀ hr
      · rw [ite_eq_right (not_le.mpr hgt)]
        rcases le_or_gt r R₁ with hle1 | hgt1
        · rw [addShellLam_eq_shell hgt hle1, gluedShellMass_def, ite_eq_left hle1]
          exact exp_neg_two_mul_shellLamSol hM₀ hcrit hgt.le
        · rw [addShellLam_eq_right hR₁_gt hgt1.le, gluedShellMass_def,
            ite_eq_right (not_le.mpr hgt1)]
          have h2M_lt : 2 * M < R₁ := by
            have hlt89 : 2 * M / R₁ < 8 / 9 := shellMassSol_compactness_lt hM₀ hcrit R₁ hR₁_gt.le
            have hR₁_pos : 0 < R₁ := lt_trans hR₀_pos hR₁_gt
            rw [div_lt_iff₀ hR₁_pos] at hlt89
            linarith
          exact exp_neg_two_mul_schwarzschildLam (lt_of_le_of_lt hM₀ hM_gt).le
            (lt_trans h2M_lt hgt1)
    exact ⟨hexp, (rotationalHawkingMass_eq_hawkingMass hr_pos.ne' hexp).1⟩
  have hm_congr : ∀ r ∈ Set.Ici R₀, 2 * m r / r = 2 * gluedShellMass M₀ L₀ r / r := by
    intro r hr
    have hr_2M : 2 * M₀ ≤ r := le_trans h2M_lt_R₀.le hr
    rw [hm_eq r hr_2M]
    rcases eq_or_lt_of_le hr with rfl | hgt
    · rw [ite_eq_left le_rfl, gluedShellMass_def, ite_eq_left hR₁_gt.le, shellMassSol_init]
    · rw [ite_eq_right (not_le.mpr hgt)]
  have hcomp_eq : compactnessRatio m R₀ = compactnessRatio (gluedShellMass M₀ L₀) R₀ := by
    rw [compactnessRatio_def, compactnessRatio_def]
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, (hm_congr r hr).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, hm_congr r hr⟩
  have hcomp_bnd : 3 / 4 ≤ compactnessRatio m R₀ ∧ compactnessRatio m R₀ < 8 / 9 := by
    have hm_glued_cont : ContinuousOn (gluedShellMass M₀ L₀) (Icc R₀ R₁) :=
      ((continuousOn_shellMassSol hM₀ hcrit).mono Icc_subset_Ici_self).congr fun r hr ↦ by
        rw [gluedShellMass_def, ite_eq_left hr.2]
    have hm_glued_lt : ∀ r ∈ Icc R₀ R₁, 2 * gluedShellMass M₀ L₀ r / r < 8 / 9 := fun r hr ↦ by
      rw [gluedShellMass_def, ite_eq_left hr.2]
      exact shellMassSol_compactness_lt hM₀ hcrit r hr.1
    have hm_glued_ext : ∀ r, R₁ ≤ r → gluedShellMass M₀ L₀ r = gluedShellMass M₀ L₀ R₁ := by
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hgt
      · rfl
      · rw [gluedShellMass_def, ite_eq_right (not_le.mpr hgt), gluedShellMass_def,
          ite_eq_left le_rfl]
    have hm_glued_nn : 0 ≤ gluedShellMass M₀ L₀ R₁ := by
      rw [gluedShellMass_def, ite_eq_left le_rfl]
      exact le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hcrit hR₁_gt.le)
    obtain ⟨hlt89, hbdd⟩ := compactnessRatio_lt_eight_ninths hR₀_pos hR₁_gt.le hm_glued_cont
      hm_glued_lt hm_glued_ext hm_glued_nn
    rw [hcomp_eq]
    refine ⟨le_trans h34 ?_, hlt89⟩
    rw [compactnessRatio_def]
    refine le_csSup hbdd ⟨R₁, hR₁_gt.le, ?_⟩
    dsimp only
    rw [gluedShellMass_def, ite_eq_left le_rfl]
  refine ⟨hR₀_gt3, hR₁_gt_d, hR₁_le, hphoton, hM_gt, hev_sol, hf_outside,
    fun r hr ↦ by
      have hm := addShell_matter_eq_shell hM₀ hcrit hprev_lt (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
        hr.1.le hr.2.le
      dsimp only [f]
      rw [hm.1, hm.2.1, hm.2.2]
      exact hmat_pos r hr,
    hf_ansatz, hm_eq, hlam_hawking,
    fun r hr ↦ ⟨by
        rw [hm_eq r (le_trans (le_trans h2M_lt_R₀.le hR₁_gt.le) hr),
          ite_eq_right (not_le.mpr (lt_of_lt_of_le hR₁_gt hr)), gluedShellMass_def]
        rcases eq_or_lt_of_le hr with rfl | hgt
        · rw [ite_eq_left le_rfl]
        · rw [ite_eq_right (not_le.mpr hgt)],
      hext.1 r hr, hext.2.1 r hr⟩,
    hcomp_bnd, fun x hx1 hx2 ↦ schwarzschildMetric_regular_props hM₀ hx1 hx2⟩

/-- **Theorem 3.10**: for any black hole mass `M₀ ≥ 0` and all sufficiently large
inner shell radii `R₀` (with `L₀ = angularMomentumOfRadius M₀ R₀`), any solution `(μ_sol, m_sol)`
to the `(k = 0, l = 1 / 2)` Einstein–Vlasov shell ODE system with vacuum data at `R₀` coincides
on `[R₀, R₀ + 50 δ]` with `(shellMuSol M₀ L₀, shellMassSol M₀ L₀)` and terminates at an outer
radius `R₁ ∈ (R₀ + δ, R₀ + 50 δ]` where matter vanishes, extends to a global `C²`/`C¹`
asymptotically flat solution of the full static massless Einstein–Vlasov system on `(2 M₀, ∞)`,
satisfies the thin-shell limit `R₁ / R₀ → 1`, and saturates the Buchdahl bound `Γ → 8 / 9` as
`R₀ → ∞`. -/
theorem theorem_two {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    (∀ᶠ R₀ in atTop,
      let L₀ := angularMomentumOfRadius M₀ R₀
      let R₁ := outerShellRadius M₀ L₀
      let M := shellMassSol M₀ L₀ R₁
      let c := shellAsymptoticShift M₀ L₀ R₁
      let μ := addShellMu M₀ L₀ R₁ (schwarzschildMu M₀)
      let lam := addShellLam M₀ L₀ R₁ (schwarzschildLam M₀)
      let f := addShellDist M₀ L₀ R₁ (schwarzschildMu M₀) (fun _ _ _ ↦ 0)
      let m := hawkingMass M₀ (2 * M₀) (energyDensity f)
      R₀ + shellScale < R₁ ∧ R₁ ≤ R₀ + 50 * shellScale ∧
        (∀ μ_sol m_sol : ℝ → ℝ,
          IsShellOdeSolOn M₀ L₀ R₀ (R₀ + 50 * shellScale) μ_sol m_sol →
          (∀ r ∈ Icc R₀ (R₀ + 50 * shellScale),
            μ_sol r = shellMuSol M₀ L₀ r ∧ m_sol r = shellMassSol M₀ L₀ r) ∧
          (∀ r ∈ Ioo R₀ R₁,
            0 < polytropicRhoZeroHalf 1 L₀ μ_sol r ∧
              0 < polytropicPressZeroHalf 1 L₀ μ_sol r ∧
              0 < polytropicTangPressZeroHalf 1 L₀ μ_sol r) ∧
          (polytropicRhoZeroHalf 1 L₀ μ_sol R₀ = 0 ∧
            polytropicPressZeroHalf 1 L₀ μ_sol R₀ = 0 ∧
            polytropicTangPressZeroHalf 1 L₀ μ_sol R₀ = 0) ∧
          (polytropicRhoZeroHalf 1 L₀ μ_sol R₁ = 0 ∧
            polytropicPressZeroHalf 1 L₀ μ_sol R₁ = 0 ∧
            polytropicTangPressZeroHalf 1 L₀ μ_sol R₁ = 0)) ∧
        IsStaticMasslessEVSolution M₀ μ lam f ∧
        (∀ r ∈ Icc R₀ R₁, ∀ w L,
          f r w L = polytropicAnsatz (Real.exp (-c)) L₀ 0 (1 / 2 : ℝ)
            (conservedEnergy μ r w L) L) ∧
        (∀ r ∉ Ioo R₀ R₁, ∀ w L, f r w L = 0) ∧
        (∀ r ∈ Ioo R₀ R₁,
          0 < energyDensity f r ∧ 0 < radialPressure f r ∧ 0 < tangentialPressure f r) ∧
        (∀ r ≥ R₁, m r = M ∧ μ r = schwarzschildMu M r ∧ lam r = schwarzschildLam M r) ∧
        (3 / 4 ≤ compactnessRatio m R₀ ∧ compactnessRatio m R₀ < 8 / 9)) ∧
      Tendsto (fun R₀ ↦ outerShellRadius M₀ (angularMomentumOfRadius M₀ R₀) / R₀)
        atTop (𝓝 1) ∧
      Tendsto (fun R₀ ↦
        compactnessRatio (gluedShellMass M₀ (angularMomentumOfRadius M₀ R₀)) R₀)
        atTop (𝓝 (8 / 9)) := by
  refine ⟨?_, tendsto_outerShellRadius_div_self_atTop hM₀,
    tendsto_gluedShell_compactnessRatio_atTop hM₀⟩
  have hL_ev : ∀ᶠ R₀ in atTop, L_thresh M₀ ≤ angularMomentumOfRadius M₀ R₀ := by
    have hlim : Tendsto (angularMomentumOfRadius M₀) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max (B + 1) (3 * M₀ + 1), fun R₀ hR₀ ↦ ?_⟩
      have h1 := le_trans (le_max_right (B + 1) (3 * M₀ + 1)) hR₀
      have hB := le_trans (le_max_left (B + 1) (3 * M₀ + 1)) hR₀
      have hR2 : R₀ ≤ R₀ ^ 2 := by nlinarith
      rw [angularMomentumOfRadius_def, le_div_iff₀ (by linarith : 0 < R₀ - 2 * M₀)]
      nlinarith
    exact hlim.eventually (eventually_ge_atTop (L_thresh M₀))
  obtain ⟨hthm2_core, _, _⟩ := theorem_two_shell_support_and_compactness hM₀
  filter_upwards [hthm2_core, hL_ev, eventually_gt_atTop (3 * M₀)] with
      R₀ hcore hL₀_ge hR₀_gt3
  have hR₀_eq := innerShellRadius_angularMomentumOfRadius hM₀ hR₀_gt3
  have hsol := singleShell_full_solution hM₀ hL₀_ge
  rw [hR₀_eq] at hsol
  obtain ⟨_, _, _, _, _, hev_sol, hf_out, hpos_m, hf_ans, _, _, hm_ext, hcomp, _⟩ := hsol
  have hcrit := angularMomentumOfRadius_gt_critical hM₀ hR₀_gt3
  refine ⟨hcore.1, hcore.2.1, fun μ_sol m_sol hode ↦ ?_, hev_sol, hf_ans, hf_out, hpos_m,
    hm_ext, hcomp⟩
  have huniq : ∀ r ∈ Icc R₀ (R₀ + 50 * shellScale),
      μ_sol r = shellMuSol M₀ (angularMomentumOfRadius M₀ R₀) r ∧
        m_sol r = shellMassSol M₀ (angularMomentumOfRadius M₀ R₀) r := by
    obtain ⟨hμc, hmc, hm0, hμ0, hcomp_u, hdm, hdμ⟩ := (isShellOdeSolOn_iff _ _ _ _ _ _).mp hode
    have hμ_init : μ_sol R₀ = (1 / 2) * Real.log (1 - 2 * M₀ / R₀) := by
      have hlog := congrArg Real.log hμ0
      rw [Real.log_exp] at hlog
      linarith
    have huniq_raw : ∀ r ∈ Icc (innerShellRadius M₀ (angularMomentumOfRadius M₀ R₀))
        (R₀ + 50 * shellScale),
        μ_sol r = shellMuSol M₀ (angularMomentumOfRadius M₀ R₀) r ∧
          m_sol r = shellMassSol M₀ (angularMomentumOfRadius M₀ R₀) r := by
      refine shellSol_unique (Rmax := R₀ + 50 * shellScale) (μ := μ_sol) (m := m_sol)
        hM₀ hcrit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hR₀_eq]
        linarith [shellScale_pos]
      · rw [hR₀_eq]
        exact hμc
      · rw [hR₀_eq]
        exact hmc
      · rw [hR₀_eq]
        exact hμ_init
      · rw [hR₀_eq]
        exact hm0
      · rw [hR₀_eq]
        exact hcomp_u
      · rw [hR₀_eq]
        exact hdμ
      · rw [hR₀_eq]
        exact hdm
    rwa [hR₀_eq] at huniq_raw
  have hR₁_mem : outerShellRadius M₀ (angularMomentumOfRadius M₀ R₀) ∈
      Icc R₀ (R₀ + 50 * shellScale) := ⟨by linarith [hcore.1, shellScale_pos], hcore.2.1⟩
  refine ⟨huniq, fun r hr ↦ ?_, ?_, ?_⟩
  · have hcc : r ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨hr.1.le, hr.2.le.trans hcore.2.1⟩
    rw [polytropicRhoZeroHalf_congr_pt (huniq r hcc).1,
      polytropicPressZeroHalf_congr_pt (huniq r hcc).1,
      polytropicTangPressZeroHalf_congr_pt (huniq r hcc).1]
    exact hcore.2.2.1 r hr
  · have hcc : R₀ ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨le_rfl, by linarith [shellScale_pos]⟩
    rw [polytropicRhoZeroHalf_congr_pt (huniq R₀ hcc).1,
      polytropicPressZeroHalf_congr_pt (huniq R₀ hcc).1,
      polytropicTangPressZeroHalf_congr_pt (huniq R₀ hcc).1]
    exact hcore.2.2.2.1
  · rw [polytropicRhoZeroHalf_congr_pt (huniq _ hR₁_mem).1,
      polytropicPressZeroHalf_congr_pt (huniq _ hR₁_mem).1,
      polytropicTangPressZeroHalf_congr_pt (huniq _ hR₁_mem).1]
    exact hcore.2.2.2.2.1

/-- **Theorem 3.5**: for every Schwarzschild black hole mass `M₀ ≥ 0`, there
exist `R₀ > 3 M₀`, `R₁ ∈ (R₀ + δ, R₀ + 50 δ]`, finite ADM mass `M > M₀`, metric potentials
`μ, λ ∈ C²((2 M₀, ∞))`, and a nonnegative static Vlasov distribution `f` with `C¹` matter terms
`ρ, p, p_T` supported on `[R₀, R₁]` solving the full static spherically symmetric massless
Einstein–Vlasov system on `(2 M₀, ∞)` with asymptotic flatness, exact Hawking mass law
`e^{-2λ(r)} = 1 - 2 m(r)/r`, compactness ratio `Γ < 8 / 9`, and non-degenerate Lorentzian
spacetime metric. -/
theorem theorem_one {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ (R₀ R₁ M : ℝ) (μ lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ),
      let m := hawkingMass M₀ (2 * M₀) (energyDensity f)
      photonSphereRadius M₀ < R₀ ∧
        R₀ + shellScale < R₁ ∧
        R₁ ≤ R₀ + 50 * shellScale ∧
        R₁ < photonSphereRadius M ∧
        M₀ < M ∧
        IsStaticMasslessEVSolution M₀ μ lam f ∧
        (∀ r ∉ Ioo R₀ R₁, ∀ w L, f r w L = 0) ∧
        (∀ r ∈ Ioo R₀ R₁,
          0 < energyDensity f r ∧ 0 < radialPressure f r ∧ 0 < tangentialPressure f r) ∧
        (∀ r ≥ R₁, m r = M ∧ μ r = schwarzschildMu M r ∧ lam r = schwarzschildLam M r) ∧
        (∀ r ∈ Ioi (2 * M₀),
          Real.exp (-2 * lam r) = 1 - 2 * m r / r ∧
            (r / 2) * (1 - Real.exp (-2 * lam r)) = m r) ∧
        (3 / 4 ≤ compactnessRatio m R₀ ∧ compactnessRatio m R₀ < 8 / 9) ∧
        (∀ x : Fin 4 → ℝ, 2 * M₀ < x 1 → Real.sin (x 2) ≠ 0 →
          (schwarzschildMetric μ lam x).det ≠ 0 ∧
            schwarzschildMetric μ lam x * schwarzschildInvMetric μ lam x = 1 ∧
            ∀ i j : Fin 4,
              schwarzschildBilin μ lam x (schwarzschildLorentzFrame μ lam x i)
                (schwarzschildLorentzFrame μ lam x j) = Matrix.diagonal ![-1, 1, 1, 1] i j) := by
  let L₀ := L_thresh M₀
  obtain ⟨h1, h2, h3, h4, h5, hev, h7, h8, _, _, h11, h12, h13, h14⟩ :=
    singleShell_full_solution hM₀ (le_refl L₀)
  exact ⟨innerShellRadius M₀ L₀, outerShellRadius M₀ L₀,
    shellMassSol M₀ L₀ (outerShellRadius M₀ L₀),
    addShellMu M₀ L₀ (outerShellRadius M₀ L₀) (schwarzschildMu M₀),
    addShellLam M₀ L₀ (outerShellRadius M₀ L₀) (schwarzschildLam M₀),
    addShellDist M₀ L₀ (outerShellRadius M₀ L₀) (schwarzschildMu M₀) (fun _ _ _ ↦ 0),
    h1, h2, h3, h4, h5, hev, h7, h8, h12, h11, h13, h14⟩

/-- **Remark 3.8 (`M₀ = 0` regular-exterior shell family)**: when `M₀ = 0`, for all sufficiently
large inner radii `R₀` (with `L₀ = R₀²` so `innerShellRadius 0 L₀ = R₀`) there exist global
`C²`/`C¹` asymptotically flat massless Einstein–Vlasov shells on `(0, ∞)` supported on `[R₀, R₁]`
with `R₁ ≤ R₀ + 50 δ`, finite positive ADM mass `M > 0`, `R₁ / R₀ → 1`, and `Γ → 8 / 9` as
`R₀ → ∞`. -/
theorem theorem_one_zero_black_hole :
    (∀ᶠ R₀ in atTop,
      ∃ (R₁ M : ℝ) (μ lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ),
        let m := hawkingMass 0 0 (energyDensity f)
        0 < R₀ ∧ R₀ + shellScale < R₁ ∧ R₁ ≤ R₀ + 50 * shellScale ∧
          R₁ < photonSphereRadius M ∧ 0 < M ∧
          IsStaticMasslessEVSolution 0 μ lam f ∧
          (∀ r ∉ Ioo R₀ R₁, ∀ w L, f r w L = 0) ∧
          (∀ r ∈ Ioo R₀ R₁,
            0 < energyDensity f r ∧ 0 < radialPressure f r ∧ 0 < tangentialPressure f r) ∧
          (∀ r ≥ R₁, m r = M ∧ μ r = schwarzschildMu M r ∧ lam r = schwarzschildLam M r) ∧
          (3 / 4 ≤ compactnessRatio m R₀ ∧ compactnessRatio m R₀ < 8 / 9)) ∧
      (∀ L₀ : ℝ, 0 < L₀ → innerShellRadius 0 L₀ = Real.sqrt L₀) ∧
      Tendsto (fun R₀ ↦ outerShellRadius 0 (angularMomentumOfRadius 0 R₀) / R₀) atTop (𝓝 1) ∧
      Tendsto (fun R₀ ↦
        compactnessRatio (gluedShellMass 0 (angularMomentumOfRadius 0 R₀)) R₀)
        atTop (𝓝 (8 / 9)) := by
  refine ⟨?_, fun L₀ hL₀ ↦ innerShellRadius_eq_sqrt_of_zero hL₀,
    tendsto_outerShellRadius_div_self_atTop le_rfl,
    tendsto_gluedShell_compactnessRatio_atTop le_rfl⟩
  have hL_ev : ∀ᶠ R₀ in atTop, L_thresh 0 ≤ angularMomentumOfRadius 0 R₀ := by
    have hlim : Tendsto (fun R₀ : ℝ ↦ R₀ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    filter_upwards [hlim.eventually (eventually_ge_atTop (L_thresh 0)),
      eventually_gt_atTop (0 : ℝ)] with R₀ hR2 hR₀_pos
    rw [angularMomentumOfRadius_def, mul_zero, sub_zero,
      show R₀ ^ 3 / R₀ = R₀ ^ 2 by field_simp [hR₀_pos.ne']]
    exact hR2
  filter_upwards [hL_ev, eventually_gt_atTop (0 : ℝ)] with R₀ hL₀_ge hR₀_pos
  have hR₀_eq := innerShellRadius_angularMomentumOfRadius (le_refl 0)
    (by linarith : 3 * (0 : ℝ) < R₀)
  obtain ⟨_, h2, h3, h4, h5, hev, h7, h8, _, _, _, h12, h13, _⟩ :=
    singleShell_full_solution (le_refl 0) hL₀_ge
  simp only [hR₀_eq, mul_zero] at h2 h3 h7 h8 h12 h13
  exact ⟨outerShellRadius 0 (angularMomentumOfRadius 0 R₀),
    shellMassSol 0 (angularMomentumOfRadius 0 R₀)
      (outerShellRadius 0 (angularMomentumOfRadius 0 R₀)),
    addShellMu 0 (angularMomentumOfRadius 0 R₀)
      (outerShellRadius 0 (angularMomentumOfRadius 0 R₀)) (schwarzschildMu 0),
    addShellLam 0 (angularMomentumOfRadius 0 R₀)
      (outerShellRadius 0 (angularMomentumOfRadius 0 R₀)) (schwarzschildLam 0),
    addShellDist 0 (angularMomentumOfRadius 0 R₀)
      (outerShellRadius 0 (angularMomentumOfRadius 0 R₀)) (schwarzschildMu 0) (fun _ _ _ ↦ 0),
    hR₀_pos, h2, h3, h4, h5, hev, h7, h8, h12, h13⟩

/-- **Remark 3.9 & Section 5.3 (arbitrary number of nested shells)**: for any Schwarzschild black
hole mass `M₀ ≥ 0` and any `N : ℕ`, there exists a global `C²`/`C¹` asymptotically flat static
solution `(μ, λ, f)` to the massless Einstein–Vlasov system on `(2 M₀, ∞)` consisting of `N`
compactly supported `(k = 0, l = 1 / 2)` shells `[R₀ k, R₁ k]` separated by vacuum gaps
`(R₁ k, R₀ (k + 1))` each containing a distinct Schwarzschild photon sphere `3 M_k`, with finite
total ADM mass `M_last` (`= M₀` if `N = 0`, `> M₀` if `N > 0`), Hawking mass law
`e^{-2λ(r)} = 1 - 2 m(r)/r`, and `2 m(r)/r < 8 / 9` outside `R₀ 0`. -/
theorem exists_multi_shell_photon_spheres {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (N : ℕ) :
    ∃ (μ lam : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (R₀ R₁ M : Fin N → ℝ),
      let m := hawkingMass M₀ (2 * M₀) (energyDensity f)
      IsStaticMasslessEVSolution M₀ μ lam f ∧
        (∀ r ∈ Ioi (2 * M₀),
          Real.exp (-2 * lam r) = 1 - 2 * m r / r ∧
            (r / 2) * (1 - Real.exp (-2 * lam r)) = m r) ∧
        (∀ k : Fin N,
          2 * M₀ < R₀ k ∧ R₀ k + shellScale < R₁ k ∧ R₁ k ≤ R₀ k + 50 * shellScale ∧
            R₁ k < photonSphereRadius (M k) ∧ M₀ < M k ∧ 0 < M k ∧
            3 / 4 ≤ 2 * m (R₁ k) / R₁ k ∧ 2 * m (R₁ k) / R₁ k < 8 / 9 ∧
            (∀ r ∈ Ioo (R₀ k) (R₁ k),
              0 < energyDensity f r ∧ 0 < radialPressure f r ∧ 0 < tangentialPressure f r) ∧
            (∀ w L, f (R₀ k) w L = 0) ∧ (∀ w L, f (R₁ k) w L = 0)) ∧
        (∀ k : Fin N, ∀ hnext : (k : ℕ) + 1 < N,
          let k' : Fin N := ⟨(k : ℕ) + 1, hnext⟩
          R₁ k < photonSphereRadius (M k) ∧ photonSphereRadius (M k) < R₀ k' ∧
            M k < M k' ∧
            2 * m (photonSphereRadius (M k)) / photonSphereRadius (M k) = 2 / 3 ∧
            (∀ r ∈ Ioo (R₁ k) (R₀ k'),
              (∀ w L, f r w L = 0) ∧ energyDensity f r = 0 ∧
                radialPressure f r = 0 ∧ tangentialPressure f r = 0 ∧
                m r = M k ∧ lam r = schwarzschildLam (M k) r) ∧
            ∃ c : ℝ, ∀ r ∈ Ioo (R₁ k) (R₀ k'), μ r = schwarzschildMu (M k) r - c) ∧
        (∀ hN : 0 < N,
          let k0 : Fin N := ⟨0, hN⟩
          let kLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
          photonSphereRadius M₀ < R₀ k0 ∧
            (0 < M₀ →
              photonSphereRadius M₀ ∈ Ioo (2 * M₀) (R₀ k0) ∧
                2 * m (photonSphereRadius M₀) / photonSphereRadius M₀ = 2 / 3) ∧
            (∀ r ≤ R₀ k0, ∀ w L, f r w L = 0) ∧
            (∀ r ∈ Ioc (2 * M₀) (R₀ k0), m r = M₀ ∧ lam r = schwarzschildLam M₀ r) ∧
            (∀ r ≥ R₁ kLast,
              (∀ w L, f r w L = 0) ∧ m r = M kLast ∧
                μ r = schwarzschildMu (M kLast) r ∧ lam r = schwarzschildLam (M kLast) r) ∧
            (∀ r ≥ R₀ k0, 2 * m r / r < 8 / 9)) := by
  obtain ⟨data, hμ_c2, hlam_c2, hρ_c1, hp_c1, hpT_c1, hee12, hee22, hee4, hvlasov, hf_nn, hflat,
    hm_eq_lam, _, _, _, _, hpos_N⟩ := buildMultiShell M₀ hM₀ N
  have hev : IsStaticMasslessEVSolution M₀ data.μ data.lam data.f :=
    ⟨hμ_c2, hlam_c2, hρ_c1, hp_c1, hpT_c1,
      fun r hr ↦ ⟨hee12 r hr, hee22 r hr, hee4 r hr⟩,
      hvlasov, hf_nn, hflat⟩
  refine ⟨data.μ, data.lam, data.f, fun k ↦ data.R₀ k.val, fun k ↦ data.R₁ k.val,
    fun k ↦ data.M k.val, hev, fun r hr ↦ ?_, fun k ↦ ?_, fun k hnext ↦ ?_, fun hN ↦ ?_⟩
  · have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr.out
    have hexp := hm_eq_lam r hr
    exact ⟨hexp, (rotationalHawkingMass_eq_hawkingMass hr_pos.ne' hexp).1⟩
  · have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
    have hD := hpos_N hN_pos
    have hk1 := hD.1 k.val k.isLt
    have hk_comp := hD.2.2.2.2.2.2.2.2.2.2 k.val k.isLt
    have hk_mat := hD.2.2.2.2.2.1 k.val k.isLt
    have hk_z := hD.2.2.2.2.2.2.1 k.val k.isLt
    exact ⟨hk1.1, hk1.2.1, hk1.2.2.1, hk1.2.2.2.1, hk1.2.2.2.2.1, hk1.2.2.2.2.2,
      hk_comp.1, hk_comp.2, hk_mat, hk_z.1, hk_z.2⟩
  · have hN_pos : 0 < N := lt_trans (Nat.zero_lt_succ k.val) hnext
    have hD := hpos_N hN_pos
    have hgap_k := hD.2.2.2.2.2.2.2.1 k.val hnext
    have hord_k := hD.2.2.1 k.val hnext
    have hr_star_mem : photonSphereRadius (data.M k.val) ∈
        Ioo (data.R₁ k.val) (data.R₀ (k.val + 1)) := ⟨hgap_k.1, hgap_k.2.1⟩
    have hm_star : hawkingMass M₀ (2 * M₀) (energyDensity data.f)
        (photonSphereRadius (data.M k.val)) = data.M k.val :=
      (hgap_k.2.2.1 _ hr_star_mem).2.1
    have hM_pos := (hD.1 k.val k.isLt).2.2.2.2.2
    have h23 : 2 * hawkingMass M₀ (2 * M₀) (energyDensity data.f)
        (photonSphereRadius (data.M k.val)) / photonSphereRadius (data.M k.val) = 2 / 3 := by
      rw [hm_star, photonSphereRadius_def]
      field_simp [hM_pos.ne']
    refine ⟨hgap_k.1, hgap_k.2.1, hord_k.2, h23, fun r hr ↦ ?_, hgap_k.2.2.2⟩
    have hg := hgap_k.2.2.1 r hr
    have hm0 := matter_eq_zero_of_dist_zero hg.1
    exact ⟨hg.1, hm0.1, hm0.2.1, hm0.2.2, hg.2.1, hg.2.2⟩
  · have hD := hpos_N hN
    refine ⟨hD.2.1, fun hM₀_pos ↦ ?_, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1,
      hD.2.2.2.2.2.2.2.2.2.1⟩
    have h2M_lt_ps : 2 * M₀ < photonSphereRadius M₀ := by
      rw [photonSphereRadius_def]
      linarith
    have hr_mem : photonSphereRadius M₀ ∈ Ioo (2 * M₀) (data.R₀ 0) := ⟨h2M_lt_ps, hD.2.1⟩
    have hm_star := (hD.2.2.2.2.1 (photonSphereRadius M₀) ⟨hr_mem.1, hr_mem.2.le⟩).1
    refine ⟨hr_mem, ?_⟩
    rw [hm_star, photonSphereRadius_def]
    field_simp [hM₀_pos.ne']

end MainTheorems

end Papers.arxiv_2102_08170
