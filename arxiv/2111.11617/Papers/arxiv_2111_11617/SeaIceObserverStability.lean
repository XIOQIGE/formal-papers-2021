module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.SeaIcePlantAndKernels
public import Papers.arxiv_2111_11617.SeaIceTargetSystem

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Section 4 (Part 3): Sea-Ice Observer Lyapunov Stability and Non-Vacuity

Formalizes the Lyapunov functional, exact moving-boundary time-derivative cancellation, `L²` norm
equivalence, exponential stability (Theorem 2 for literal printed `p₄`, exact `p₄Exact`, and
coupled plant-observer systems), and joint eigenmode non-vacuity witnesses for Section 4 of Koga
and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 4:
  Theorem `\label{Ch7:theorem}` (`\eqref{Ch7:Phi-def}`–`\eqref{Ch7:Phi-decay}`) and
  stability analysis `\eqref{Ch7:V1}`–`\eqref{Ch7:Vfin}`.

## Formalization Notes

* `root.tex:849` vs `961`: printed `p₄(t)` uses `1 - λ H(t)² / (8 Dᵢ)` instead of
  `1 - λ H(t)² / (4 Dᵢ)`, leaving residual `-(λ² H(t)²) / (16 Dᵢ)` absorbed into `c^*`.
* `root.tex:999` vs `1003`: printed `seaIceLyapunovLit` omits `Dᵢ` in the `H̃²` weight;
  `seaIceLyapunov` includes `Dᵢ` for exact boundary cancellation.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PDE.Backstepping

namespace Papers.arxiv_2111_11617

/-! ### 1. Lyapunov Functional and Spatial `L²` Error Norm -/

/-- Corrected Lyapunov functional
`V(t) = (1 / 2) ∫_0^{H(t)} w(x, t)² dx + (Dᵢ ε / (2 β)) H̃(t)²`. -/
def seaIceLyapunov (Di β ε : ℝ) (H : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..H t, w x t ^ 2) + (Di * ε / (2 * β)) * Htilde t ^ 2

/-- Definitional unfolding of `seaIceLyapunov`. -/
theorem seaIceLyapunov_def (Di β ε : ℝ) (H : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (t : ℝ) :
    seaIceLyapunov Di β ε H w Htilde t =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..H t, w x t ^ 2) +
        (Di * ε / (2 * β)) * Htilde t ^ 2 := by rfl

/-- Literal printed Lyapunov functional `\eqref{Ch7:V1}` omitting `Dᵢ` in the `H̃²` weight. -/
def seaIceLyapunovLit (β ε : ℝ) (H : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..H t, w x t ^ 2) + (ε / (2 * β)) * Htilde t ^ 2

/-- Definitional unfolding of `seaIceLyapunovLit`. -/
theorem seaIceLyapunovLit_def (β ε : ℝ) (H : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (t : ℝ) :
    seaIceLyapunovLit β ε H w Htilde t =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..H t, w x t ^ 2) +
        (ε / (2 * β)) * Htilde t ^ 2 := by rfl

/-- Spatial `L²` estimation-error norm `\eqref{Ch7:Phi-def}`:
`Φ(t) = ∫_0^{H(t)} T̃(x, t)² dx + H̃(t)²`. -/
def seaIceErrorNorm (H : ℝ → ℝ) (Ttilde : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..H t, Ttilde x t ^ 2) + Htilde t ^ 2

/-- Definitional unfolding of `seaIceErrorNorm`. -/
theorem seaIceErrorNorm_def (H : ℝ → ℝ) (Ttilde : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) (t : ℝ) :
    seaIceErrorNorm H Ttilde Htilde t =
      (∫ x in (0 : ℝ)..H t, Ttilde x t ^ 2) + Htilde t ^ 2 := by rfl

/-! ### 2. Time Continuity and Differentiation of the Lyapunov Functional -/

private lemma continuousOn_integral_zero_to_H {H : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hH_pos : ∀ t ≥ 0, 0 ≤ H t) (hH_cont : ContinuousOn H (Set.Ici 0))
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..H t, F x t) (Set.Ici 0) := by
  intro t₀ ht₀; let T : ℝ := t₀ + 1
  have hH_Icc := hH_cont.mono (fun _ h ↦ h.1 : Set.Icc 0 T ⊆ Set.Ici 0)
  have hG : ContinuousOn (fun q : ℝ × ℝ ↦ F (H q.2 * q.1) q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 T) :=
    hF.comp (((hH_Icc.comp continuousOn_snd
      fun _ (h : _ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 T) ↦ h.2).mul continuousOn_fst).prodMk
      continuousOn_snd) fun _ ⟨⟨hu0, hu1⟩, hq2, _⟩ ↦
      ⟨hq2, mul_nonneg (hH_pos _ hq2) hu0, mul_le_of_le_one_right (hH_pos _ hq2) hu1⟩
  have hunit := intervalIntegral.continuousOn_integral_upper_of_continuousOn
    (F := fun u t ↦ F (H t * u) t) (s := fun _ ↦ (1 : ℝ)) hG ⟨le_rfl, zero_le_one⟩
    continuousOn_const fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hcongr : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..H t, F x t) (Set.Icc 0 T) := by
    refine (hH_Icc.mul hunit).congr fun t _ ↦ ?_
    rcases eq_or_ne (H t) 0 with h0 | hne
    · simp [h0]
    · have ha := intervalIntegral.integral_comp_mul_left (f := fun x ↦ F x t) hne
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul, Pi.mul_apply] at ha ⊢
      rw [ha, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  exact (hcongr t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin <| by
    rw [← Set.Ici_inter_Iic]
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))

private lemma continuousOn_seaIceLyapunov {Di β ε Hbar lam : ℝ} {H : ℝ → ℝ}
    {Ttilde : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hH : IsBoundedIceThickness Hbar H) (hH_cont : ContinuousOn H (Set.Ici 0))
    (hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2})
    (hHt_cont : ContinuousOn Htilde (Set.Ici 0)) :
    ContinuousOn (seaIceLyapunov Di β ε H (seaIceTargetW Di β lam H Ttilde Htilde) Htilde)
      (Set.Ici 0) :=
  ((continuousOn_const.mul (continuousOn_integral_zero_to_H
    (fun t ht ↦ ((isBoundedIceThickness_iff.mp hH).2 t ht).1.le) hH_cont
    ((continuousOn_seaIceTargetW hH_cont hT_cont hHt_cont).pow 2))).add
    (continuousOn_const.mul (hHt_cont.pow 2))).congr fun _ _ ↦ rfl

/-- Exact time derivative of the corrected Lyapunov functional `seaIceLyapunov` for `t > 0`,
exhibiting exact cancellation of the interface boundary flux terms
`Dᵢ ε H̃(t) w_x(H(t), t) - Dᵢ ε H̃(t) w_x(H(t), t) = 0`. -/
theorem hasDerivAt_seaIceLyapunov
    {Di β lam c ε Hbar M : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hDi : 0 < Di) (hβ : 0 < β) (hp₄ : ContinuousOn p₄ (Set.Ioi 0))
    (hH : IsBoundedIceThickness Hbar H) (hdH : IsBoundedIceVelocity M H)
    (hsys : IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde)
    {t : ℝ} (ht : 0 < t) :
    let w := seaIceTargetW Di β lam H Ttilde Htilde
    let wx := seaIceTargetWx Di β lam H Ttilde Ttilde_x Htilde
    HasDerivAt (fun τ ↦ seaIceLyapunov Di β ε H w Htilde τ)
      (-Di * (∫ x in (0 : ℝ)..H t, wx x t ^ 2) - lam * (∫ x in (0 : ℝ)..H t, w x t ^ 2) -
        (Di * ε * c / β) * Htilde t ^ 2 + (1 / 2 : ℝ) * deriv H t * ε ^ 2 * Htilde t ^ 2 -
        deriv H t * Htilde t *
          (∫ x in (0 : ℝ)..H t, w x t * seaIcePerturbationF Di β lam ε x (H t)) +
        (p₄ t - seaIceGainP4Exact Di β lam c ε (H t)) * Htilde t *
          ((∫ x in (0 : ℝ)..H t, w x t * seaIceKernelPhi Di β lam x (H t)) -
            (Di * ε / β) * Htilde t)) t := by
  obtain ⟨_, hH_bd⟩ := isBoundedIceThickness_iff.mp hH
  obtain ⟨_, hH_cont, _, hH_diff⟩ := isBoundedIceVelocity_iff.mp hdH
  have htar := target_system_of_error_system hDi hβ hH hdH hsys
  intro w wx; let wt := seaIceTargetWt Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Htilde
  have htar_t := htar t ht
  have hw_cont := continuousOn_seaIceTargetW (Di := Di) (β := β) (lam := lam)
    hH_cont hsys.Ttilde_cont hsys.Htilde_cont
  let δ : ℝ := t / 2
  have hpos : ∀ τ ∈ Set.Icc (t - δ) (t + δ), 0 < τ := fun _ hτ ↦ by
    dsimp only [δ] at hτ; linarith [hτ.1]
  have hleib := hasDerivAt_integral_moving_upper (a := 0) (t₀ := t) (δ := δ) (s' := deriv H t)
    (s := H) (F := fun x τ ↦ w x τ ^ 2) (Ft := fun x τ ↦ 2 * (w x τ * wt x τ)) (half_pos ht)
    (fun τ hτ ↦ (hH_bd τ (hpos τ hτ).le).1.le) (hH_cont.mono fun τ hτ ↦ (hpos τ hτ).le)
    (hH_diff t ht).1.hasDerivAt
    ((hw_cont.mono (fun _ (hp : _ ∈ {p : ℝ × ℝ |
        p.2 ∈ Set.Icc (t - δ) (t + δ) ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}) ↦
      ⟨(hpos _ hp.1).le, hp.2⟩)).pow 2)
    (continuousOn_const.mul ((hw_cont.mono (fun _ (hp : _ ∈ {p : ℝ × ℝ |
        p.2 ∈ Set.Icc (t - δ) (t + δ) ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}) ↦
      ⟨(hpos _ hp.1).le, hp.2⟩)).mul
      ((continuousOn_seaIceTargetWt hp₄ hdH hsys).mono fun _ (hp : _ ∈ {p : ℝ × ℝ |
          p.2 ∈ Set.Icc (t - δ) (t + δ) ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}) ↦
        ⟨hpos _ hp.1, hp.2⟩)))
    fun x τ hτ hx0 hxH ↦ by
      have hτ_pos : 0 < τ := hpos τ (Set.Ioo_subset_Icc_self hτ)
      rcases hx0.eq_or_lt with rfl | hx_pos
      · refine ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds hτ_pos) fun u hu ↦ by
            dsimp only [w]; rw [(htar u hu).2.2.2.1, sq, mul_zero])).congr_deriv ?_
        dsimp only [w]; rw [(htar τ hτ_pos).2.2.2.1]; ring
      · exact (((htar τ hτ_pos).2.2.1 x ⟨hx_pos, hxH⟩).pow 2).congr_deriv (by ring)
  have hHt_pos : 0 < H t := (hH_bd t ht.le).1
  have hw_slice := continuousOn_seaIceTargetW_slice hsys ht.le
  have hwxx_slice := continuousOn_seaIceTargetWxx_slice hsys ht
  have hibp := intervalIntegral.integral_mul_deriv2_eq_of_nonneg hHt_pos.le hw_slice
    (continuousOn_seaIceTargetWx_slice hsys ht) htar_t.1 htar_t.2.1
    (hwxx_slice.intervalIntegrable_of_Icc hHt_pos.le)
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 (H t))) (k : ℝ) :
      IntervalIntegrable (fun x ↦ k * (w x t * f x)) volume 0 (H t) :=
    (continuousOn_const.mul (hw_slice.mul hf)).intervalIntegrable_of_Icc hHt_pos.le
  have hcK {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ K x (H t)) (Set.Icc 0 (H t)) :=
    (hK.comp (continuous_id.prodMk (continuous_const (y := H t)))).continuousOn
  have h1 := hi _ hwxx_slice Di; have h2 := hi (fun x ↦ w x t) hw_slice lam
  have h3 := hi _ (hcK (continuous_seaIcePerturbationF Di β lam ε)) (deriv H t * Htilde t)
  have h4 := hi _ (hcK (continuous_seaIceKernelPhi Di β lam))
    ((p₄ t - seaIceGainP4Exact Di β lam c ε (H t)) * Htilde t)
  have hsplit_wt : ∫ x in (0 : ℝ)..H t, 2 * (w x t * wt x t) =
      2 * (Di * (∫ x in (0 : ℝ)..H t, w x t * seaIceTargetWxx Di β lam H Ttilde Ttilde_x
        Ttilde_xx Htilde x t) - lam * (∫ x in (0 : ℝ)..H t, w x t ^ 2) - deriv H t * Htilde t *
        (∫ x in (0 : ℝ)..H t, w x t * seaIcePerturbationF Di β lam ε x (H t)) +
        (p₄ t - seaIceGainP4Exact Di β lam c ε (H t)) * Htilde t *
          (∫ x in (0 : ℝ)..H t, w x t * seaIceKernelPhi Di β lam x (H t))) := by
    rw [intervalIntegral.integral_const_mul,
      show (fun x ↦ w x t * wt x t) = fun x ↦ (Di * (w x t * seaIceTargetWxx Di β lam H Ttilde
        Ttilde_x Ttilde_xx Htilde x t) - lam * (w x t * w x t) - deriv H t * Htilde t *
        (w x t * seaIcePerturbationF Di β lam ε x (H t))) + (p₄ t - seaIceGainP4Exact Di β lam c ε
        (H t)) * Htilde t * (w x t * seaIceKernelPhi Di β lam x (H t)) from
        funext fun x ↦ by simp only [wt, seaIceTargetWt_def]; ring,
      intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
      intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2]
    simp only [intervalIntegral.integral_const_mul, sq]
  have hode_sq : HasDerivAt (fun τ ↦ (Di * ε / (2 * β)) * Htilde τ ^ 2)
      ((Di * ε / (2 * β)) * (2 * Htilde t *
        (-(c + (p₄ t - seaIceGainP4Exact Di β lam c ε (H t))) * Htilde t - β * wx (H t) t))) t :=
    ((htar_t.2.2.2.2.2.pow 2).const_mul (Di * ε / (2 * β))).congr_deriv (by ring)
  refine ((hleib.const_mul (1 / 2 : ℝ)).add hode_sq).congr_deriv ?_
  dsimp only [w, wx] at hsplit_wt hode_sq ⊢
  rw [hsplit_wt, hibp, htar_t.2.2.2.1, htar_t.2.2.2.2.1]
  field_simp [hβ.ne']; ring

/-! ### 3. Uniform Kernel Bounds, Norm Equivalence, and Theorem 2 -/

private lemma int_neg_mul (K f : ℝ → ℝ) (x b : ℝ) :
    (∫ y in x..b, -K y * f y) = -(∫ y in x..b, K y * f y) := by
  rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma exists_seaIce_kernel_bounds {Di β lam ε Hbar : ℝ} :
    ∃ (C_R C_Phi C_Q C_Psi C_F : ℝ),
      0 ≤ C_R ∧ 0 ≤ C_Phi ∧ 0 ≤ C_Q ∧ 0 ≤ C_Psi ∧ 0 ≤ C_F ∧
      (∀ x ∈ Set.Icc 0 Hbar, ∀ y ∈ Set.Icc 0 Hbar,
        |seaIceKernelR Di lam x y| ≤ C_R ∧ |seaIceKernelPhi Di β lam x y| ≤ C_Phi ∧
        |seaIceKernelQ Di lam x y| ≤ C_Q ∧ |seaIceKernelPsi Di β lam x y| ≤ C_Psi ∧
        |seaIcePerturbationF Di β lam ε x y| ≤ C_F) := by
  have hb : ∀ {K : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) →
      ∃ C ≥ 0, ∀ x ∈ Set.Icc 0 Hbar, ∀ y ∈ Set.Icc 0 Hbar, |K x y| ≤ C := fun {K} hK ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Set.Icc 0 Hbar ×ˢ Set.Icc 0 Hbar) hK.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx y hy ↦
      (Real.norm_eq_abs _ ▸ hB (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)⟩
  obtain ⟨C_R, hCR, hbR⟩ := hb (continuous_seaIceKernelR Di lam)
  obtain ⟨C_Phi, hCPhi, hbPhi⟩ := hb (continuous_seaIceKernelPhi Di β lam)
  obtain ⟨C_Q, hCQ, hbQ⟩ := hb (continuous_seaIceKernelQ Di lam)
  obtain ⟨C_Psi, hCPsi, hbPsi⟩ := hb (continuous_seaIceKernelPsi Di β lam)
  obtain ⟨C_F, hCF, hbF⟩ := hb (continuous_seaIcePerturbationF Di β lam ε)
  exact ⟨C_R, C_Phi, C_Q, C_Psi, C_F, hCR, hCPhi, hCQ, hCPsi, hCF, fun x hx y hy ↦
    ⟨hbR x hx y hy, hbPhi x hx y hy, hbQ x hx y hy, hbPsi x hx y hy, hbF x hx y hy⟩⟩

private lemma seaIceErrorNorm_equiv_lyapunov
    {Di β lam ε Hbar C_R C_Phi C_Q C_Psi : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (hε : 0 < ε)
    (hCR : 0 ≤ C_R) (hCPhi : 0 ≤ C_Phi) (hCQ : 0 ≤ C_Q) (hCPsi : 0 ≤ C_Psi)
    (hb : ∀ x ∈ Set.Icc 0 Hbar, ∀ y ∈ Set.Icc 0 Hbar,
      |seaIceKernelR Di lam x y| ≤ C_R ∧ |seaIceKernelPhi Di β lam x y| ≤ C_Phi ∧
      |seaIceKernelQ Di lam x y| ≤ C_Q ∧ |seaIceKernelPsi Di β lam x y| ≤ C_Psi) :
    ∃ (M_high K_inv : ℝ), 0 < M_high ∧ 0 < K_inv ∧
      ∀ {c : ℝ} {p₄ H : ℝ → ℝ} {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ}
        {Htilde : ℝ → ℝ},
        IsBoundedIceThickness Hbar H →
        IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde →
        ∀ t ≥ 0,
          seaIceLyapunov Di β ε H (seaIceTargetW Di β lam H Ttilde Htilde) Htilde t ≤
            M_high * seaIceErrorNorm H Ttilde Htilde t ∧
          seaIceErrorNorm H Ttilde Htilde t ≤ K_inv *
            seaIceLyapunov Di β ε H (seaIceTargetW Di β lam H Ttilde Htilde) Htilde t := by
  let M_high : ℝ := max ((3 / 2 : ℝ) * (1 + C_R ^ 2 * Hbar ^ 2))
    ((3 / 2 : ℝ) * C_Phi ^ 2 * Hbar + Di * ε / (2 * β))
  let K_inv : ℝ := max (6 * (1 + C_Q ^ 2 * Hbar ^ 2))
    ((2 * β / (Di * ε)) * (3 * C_Psi ^ 2 * Hbar + 1))
  refine ⟨M_high, K_inv, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {c p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde} hH hsys t ht ↦ ?_⟩
  obtain ⟨_, hH_bd⟩ := isBoundedIceThickness_iff.mp hH
  have hHt_pos : 0 < H t := (hH_bd t ht).1
  have hHt_lt : H t < Hbar := (hH_bd t ht).2
  have hH_sub : Set.Icc 0 (H t) ⊆ Set.Icc 0 Hbar := Set.Icc_subset_Icc_right hHt_lt.le
  have hT_slice : ContinuousOn (fun x ↦ Ttilde x t) (Set.Icc 0 (H t)) :=
    hsys.Ttilde_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  have hvol {w_lhs u : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {CK Cψ : ℝ} (hCK : 0 ≤ CK)
      (hCψ : 0 ≤ Cψ) (hu : ContinuousOn u (Set.Icc 0 (H t)))
      (hK_c : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) (hψ_c : Continuous ψ)
      (hbK : ∀ x ∈ Set.Icc 0 Hbar, ∀ y ∈ Set.Icc 0 Hbar, |K x y| ≤ CK)
      (hbψ : ∀ x ∈ Set.Icc 0 (H t), |ψ x| ≤ Cψ)
      (hw_eq : ∀ x ∈ Set.Icc 0 (H t),
        w_lhs x = u x + (∫ y in x..H t, -K x y * u y) + (-ψ x) * Htilde t) :
      ∫ x in (0 : ℝ)..H t, w_lhs x ^ 2 ≤
        3 * (1 + CK ^ 2 * Hbar ^ 2) * (∫ x in (0 : ℝ)..H t, u x ^ 2) +
          3 * Cψ ^ 2 * Hbar * Htilde t ^ 2 := by
    have hle := integral_sq_volterra_upper_add_scalar_le (H := H t) (h := Htilde t) hHt_pos.le
      hCK hCψ hu hψ_c.fun_neg.continuousOn hK_c.neg.continuousOn
      (fun x hx y hy ↦ by rw [abs_neg]; exact hbK x (hH_sub hx) y (hH_sub hy))
      (fun x hx ↦ by rw [abs_neg]; exact hbψ x hx)
    have hcongr : ∫ x in (0 : ℝ)..H t, w_lhs x ^ 2 =
        ∫ x in (0 : ℝ)..H t, ((u x + ∫ y in x..H t, -K x y * u y) + -ψ x * Htilde t) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hHt_pos.le] at hx; rw [hw_eq x hx]
    rw [hcongr]
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..H t, u x ^ 2 :=
      intervalIntegral.integral_nonneg hHt_pos.le fun _ _ ↦ sq_nonneg _
    have h2 := hHt_lt.le; have h3 := sq_nonneg (Htilde t)
    exact hle.trans (add_le_add (by gcongr) (by gcongr))
  have hw_bd := hvol (w_lhs := fun x ↦ seaIceTargetW Di β lam H Ttilde Htilde x t)
    hCR hCPhi hT_slice (continuous_seaIceKernelR Di lam)
    ((continuous_seaIceKernelPhi Di β lam).comp
      (continuous_id.prodMk (continuous_const (y := H t))))
    (fun x hx y hy ↦ (hb x hx y hy).1)
    (fun x hx ↦ (hb x (hH_sub hx) (H t) ⟨hHt_pos.le, hHt_lt.le⟩).2.1)
    fun x _ ↦ by
      rw [seaIceTargetW_def, int_neg_mul (seaIceKernelR Di lam x)]
      simp only [Function.comp_apply, id_eq]; ring
  have hT_bd := hvol (w_lhs := fun x ↦ Ttilde x t) hCQ hCPsi
    (continuousOn_seaIceTargetW_slice hsys ht)
    (continuous_seaIceKernelQ Di lam)
    ((continuous_seaIceKernelPsi Di β lam).comp
      (continuous_id.prodMk (continuous_const (y := H t))))
    (fun x hx y hy ↦ (hb x hx y hy).2.2.1)
    (fun x hx ↦ (hb x (hH_sub hx) (H t) ⟨hHt_pos.le, hHt_lt.le⟩).2.2.2)
    fun x hx ↦ by
      rw [← seaIceTarget_left_inv (Di := Di) (β := β) (lam := lam) (H := H) (Ttilde := Ttilde)
        (Htilde := Htilde) (t := t) (Set.uIcc_of_le hHt_pos.le ▸ hT_slice)
        (Set.uIcc_of_le hHt_pos.le ▸ hx), seaIceErrorFromTarget_def,
        int_neg_mul (seaIceKernelQ Di lam x)]
      simp only [Function.comp_apply, id_eq]; ring
  set Iw := ∫ x in (0 : ℝ)..H t, seaIceTargetW Di β lam H Ttilde Htilde x t ^ 2
  set IT := ∫ x in (0 : ℝ)..H t, Ttilde x t ^ 2
  have hT_nn : 0 ≤ IT := intervalIntegral.integral_nonneg hHt_pos.le fun _ _ ↦ sq_nonneg _
  have hw_nn : 0 ≤ Iw := intervalIntegral.integral_nonneg hHt_pos.le fun _ _ ↦ sq_nonneg _
  have hHs := sq_nonneg (Htilde t)
  rw [seaIceLyapunov_def, seaIceErrorNorm_def]
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right
      (le_max_left _ _ : (3 / 2 : ℝ) * (1 + C_R ^ 2 * Hbar ^ 2) ≤ M_high) hT_nn,
      mul_le_mul_of_nonneg_right
        (le_max_right _ _ : (3 / 2 : ℝ) * C_Phi ^ 2 * Hbar + Di * ε / (2 * β) ≤ M_high) hHs]
  · have hk2 : 3 * C_Psi ^ 2 * Hbar + 1 ≤ K_inv * (Di * ε / (2 * β)) := by
      have hmul := mul_le_mul_of_nonneg_right
        (le_max_right _ _ : (2 * β / (Di * ε)) * (3 * C_Psi ^ 2 * Hbar + 1) ≤ K_inv)
        (show 0 ≤ Di * ε / (2 * β) by positivity)
      have h1 : Di * ε ≠ 0 := by positivity
      dsimp only [K_inv] at hmul ⊢
      field_simp [h1, hβ.ne'] at hmul ⊢; linarith
    linarith [mul_le_mul_of_nonneg_right
      (le_max_left _ _ : 6 * (1 + C_Q ^ 2 * Hbar ^ 2) ≤ K_inv)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * Iw), mul_le_mul_of_nonneg_right hk2 hHs]

private lemma abs_mul_integral_le_young_cs
    {Hbar C_K alpha A ht_val r : ℝ} {w k : ℝ → ℝ}
    (hH_pos : 0 ≤ A) (hH_le : A ≤ Hbar) (hCK : 0 ≤ C_K) (halpha : 0 < alpha)
    (hw : ContinuousOn w (Set.Icc 0 A)) (hk : ContinuousOn k (Set.Icc 0 A))
    (hk_bd : ∀ x ∈ Set.Icc 0 A, |k x| ≤ C_K) :
    r * |ht_val| * |∫ x in (0 : ℝ)..A, w x * k x| ≤
      (alpha / 4) * (∫ x in (0 : ℝ)..A, w x ^ 2) +
        (r ^ 2 * C_K ^ 2 * Hbar / alpha) * ht_val ^ 2 := by
  have hk_int : ∫ x in (0 : ℝ)..A, k x ^ 2 ≤ C_K ^ 2 * Hbar := by
    have hle := intervalIntegral.integral_mono_on hH_pos
      ((hk.pow 2).intervalIntegrable_of_Icc hH_pos) (intervalIntegrable_const (μ := volume))
      fun x hx ↦ by change k x ^ 2 ≤ C_K ^ 2; rw [sq_le_sq, abs_of_nonneg hCK]; exact hk_bd x hx
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right hH_le (sq_nonneg C_K)).trans_eq (mul_comm _ _))
  set Iw : ℝ := ∫ x in (0 : ℝ)..A, w x ^ 2
  have hIw_nn : 0 ≤ Iw := intervalIntegral.integral_nonneg hH_pos fun _ _ ↦ sq_nonneg _
  set X : ℝ := (alpha / 4) * Iw; set Y : ℝ := (r ^ 2 * C_K ^ 2 * Hbar / alpha) * ht_val ^ 2
  have hHbar_nn : 0 ≤ Hbar := hH_pos.trans hH_le
  have hsq : (r * |ht_val| * |∫ x in (0 : ℝ)..A, w x * k x|) ^ 2 ≤ (X + Y) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    have h2 : r ^ 2 * ht_val ^ 2 * (∫ x in (0 : ℝ)..A, w x * k x) ^ 2 ≤
        r ^ 2 * ht_val ^ 2 * (Iw * (C_K ^ 2 * Hbar)) :=
      mul_le_mul_of_nonneg_left ((sq_integral_mul_le_mul_integral_sq hH_pos hw hk).trans
        (mul_le_mul_of_nonneg_left hk_int hIw_nn)) (by positivity)
    have h4 : 4 * X * Y = r ^ 2 * ht_val ^ 2 * (Iw * (C_K ^ 2 * Hbar)) := by
      dsimp only [X, Y]; field_simp [halpha.ne']
    linarith [sq_nonneg (X - Y)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma seaIceLyapunov_exp_decay_of_residual_bound
    {Di β lam ε Hbar M C_Phi C_F R : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam)
    (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) (hCPhi : 0 ≤ C_Phi) (hCF : 0 ≤ C_F) (hR : 0 ≤ R)
    (hb : ∀ x ∈ Set.Icc 0 Hbar, ∀ y ∈ Set.Icc 0 Hbar,
      |seaIceKernelPhi Di β lam x y| ≤ C_Phi ∧ |seaIcePerturbationF Di β lam ε x y| ≤ C_F) :
    ∃ cStar > 0, ∀ c > cStar,
      ∀ {p₄ H : ℝ → ℝ} {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ},
        ContinuousOn p₄ (Set.Ioi 0) → IsBoundedIceThickness Hbar H →
        IsBoundedIceVelocity M H →
        IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde →
        (∀ t > 0, |p₄ t - seaIceGainP4Exact Di β lam c ε (H t)| ≤ R) →
        ∀ t ≥ 0,
          seaIceLyapunov Di β ε H (seaIceTargetW Di β lam H Ttilde Htilde) Htilde t ≤
            seaIceLyapunov Di β ε H (seaIceTargetW Di β lam H Ttilde Htilde) Htilde 0 *
              Real.exp (-min lam c * t) := by
  let C_err : ℝ := (1 / 2 : ℝ) * M * ε ^ 2 + M ^ 2 * C_F ^ 2 * Hbar / lam +
    R ^ 2 * C_Phi ^ 2 * Hbar / lam + R * (Di * ε / β)
  let cStar : ℝ := (2 * β / (Di * ε)) * C_err + 1
  refine ⟨cStar, by positivity, fun c hc {p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde}
      hp₄ hH hdH hsys hres t ht ↦ ?_⟩
  obtain ⟨_, hH_bd⟩ := isBoundedIceThickness_iff.mp hH
  obtain ⟨_, hH_cont, _, hdH_bd⟩ := isBoundedIceVelocity_iff.mp hdH
  let w := seaIceTargetW Di β lam H Ttilde Htilde
  let wx := seaIceTargetWx Di β lam H Ttilde Ttilde_x Htilde
  refine exp_decay_of_hasDerivAt_le_neg_mul
    (continuousOn_seaIceLyapunov hH hH_cont hsys.Ttilde_cont hsys.Htilde_cont)
    (fun τ hτ ↦ hasDerivAt_seaIceLyapunov hDi hβ hp₄ hH hdH hsys hτ) (fun τ hτ ↦ ?_) ht
  have hHt_pos : 0 < H τ := (hH_bd τ hτ.le).1
  have hHt_lt : H τ < Hbar := (hH_bd τ hτ.le).2
  have hdH_lt : |deriv H τ| < M := (hdH_bd τ hτ).2
  have hH_sub : Set.Icc 0 (H τ) ⊆ Set.Icc 0 Hbar := Set.Icc_subset_Icc_right hHt_lt.le
  have hw_slice := continuousOn_seaIceTargetW_slice hsys hτ.le
  have hy1 := abs_mul_integral_le_young_cs hHt_pos.le hHt_lt.le hCF hlam hw_slice
    (k := fun x ↦ seaIcePerturbationF Di β lam ε x (H τ)) (r := M) (ht_val := Htilde τ)
    (((continuous_seaIcePerturbationF Di β lam ε).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    fun x hx ↦ (hb x (hH_sub hx) (H τ) ⟨hHt_pos.le, hHt_lt.le⟩).2
  have hy2 := abs_mul_integral_le_young_cs hHt_pos.le hHt_lt.le hCPhi hlam hw_slice
    (k := fun x ↦ seaIceKernelPhi Di β lam x (H τ)) (r := R) (ht_val := Htilde τ)
    (((continuous_seaIceKernelPhi Di β lam).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    fun x hx ↦ (hb x (hH_sub hx) (H τ) ⟨hHt_pos.le, hHt_lt.le⟩).1
  set Iw := ∫ x in (0 : ℝ)..H τ, w x τ ^ 2
  set Iwx := ∫ x in (0 : ℝ)..H τ, wx x τ ^ 2
  set IF := ∫ x in (0 : ℝ)..H τ, w x τ * seaIcePerturbationF Di β lam ε x (H τ)
  set IP := ∫ x in (0 : ℝ)..H τ, w x τ * seaIceKernelPhi Di β lam x (H τ)
  set δp := p₄ τ - seaIceGainP4Exact Di β lam c ε (H τ)
  have hres' : |δp| ≤ R := hres τ hτ
  have ht1 : -(deriv H τ * Htilde τ * IF) ≤ M * |Htilde τ| * |IF| :=
    (neg_le_abs _).trans <| by rw [abs_mul, abs_mul]; gcongr
  have ht2 : δp * Htilde τ * IP ≤ R * |Htilde τ| * |IP| :=
    (le_abs_self _).trans <| by rw [abs_mul, abs_mul]; gcongr
  have ht3 : (1 / 2 : ℝ) * deriv H τ * ε ^ 2 * Htilde τ ^ 2 ≤
      (1 / 2 : ℝ) * M * ε ^ 2 * Htilde τ ^ 2 := by
    have : deriv H τ ≤ M := (le_abs_self _).trans hdH_lt.le; gcongr
  have ht4 : -δp * (Di * ε / β) * Htilde τ ^ 2 ≤ R * (Di * ε / β) * Htilde τ ^ 2 := by
    have : -δp ≤ R := (neg_le_abs _).trans hres'; gcongr
  have hwx_nn : 0 ≤ Iwx := intervalIntegral.integral_nonneg hHt_pos.le fun _ _ ↦ sq_nonneg _
  have hw_nn : 0 ≤ Iw := intervalIntegral.integral_nonneg hHt_pos.le fun _ _ ↦ sq_nonneg _
  have hc_cond : C_err ≤ Di * ε * c / (2 * β) := by
    have hmul := mul_le_mul_of_nonneg_right (show (2 * β / (Di * ε)) * C_err ≤ c by
      dsimp only [cStar] at hc; linarith) (show 0 ≤ Di * ε / (2 * β) by positivity)
    have h1 : Di * ε ≠ 0 := by positivity
    field_simp [h1, hβ.ne'] at hmul ⊢; linarith
  have hH_coeff : (C_err - Di * ε * c / β) * Htilde τ ^ 2 ≤
      -(Di * ε * c / (2 * β)) * Htilde τ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hc_cond, show Di * ε * c / β =
      2 * (Di * ε * c / (2 * β)) by ring]) (sq_nonneg _)
  have hDi_wx : -Di * Iwx ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hDi.le) hwx_nn
  have hmin_w : -(lam / 2) * Iw ≤ -(min lam c / 2) * Iw := by
    have : min lam c ≤ lam := min_le_left _ _; nlinarith
  have hmin_H : -(Di * ε * c / (2 * β)) * Htilde τ ^ 2 ≤
      -(min lam c * (Di * ε / (2 * β))) * Htilde τ ^ 2 := by
    rw [show -(Di * ε * c / (2 * β)) * Htilde τ ^ 2 =
        -(c * ((Di * ε / (2 * β)) * Htilde τ ^ 2)) by ring,
      show -(min lam c * (Di * ε / (2 * β))) * Htilde τ ^ 2 =
        -(min lam c * ((Di * ε / (2 * β)) * Htilde τ ^ 2)) by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right lam c) (by positivity))
  have hsplit : δp * Htilde τ * (IP - Di * ε / β * Htilde τ) =
      δp * Htilde τ * IP - δp * (Di * ε / β) * Htilde τ ^ 2 := by ring
  have hV_eq : -min lam c * seaIceLyapunov Di β ε H w Htilde τ =
      -(min lam c / 2) * Iw - (min lam c * (Di * ε / (2 * β))) * Htilde τ ^ 2 := by
    dsimp only [Iw]; rw [seaIceLyapunov_def]; ring
  change _ ≤ -min lam c * seaIceLyapunov Di β ε H w Htilde τ
  linarith [show C_err * Htilde τ ^ 2 = (1 / 2 : ℝ) * M * ε ^ 2 * Htilde τ ^ 2 +
      (M ^ 2 * C_F ^ 2 * Hbar / lam) * Htilde τ ^ 2 +
      (R ^ 2 * C_Phi ^ 2 * Hbar / lam) * Htilde τ ^ 2 +
      R * (Di * ε / β) * Htilde τ ^ 2 by dsimp only [C_err]; ring,
    hsplit, ht1, ht2, ht3, ht4, hy1, hy2, hDi_wx, hH_coeff, hmin_w, hmin_H, hV_eq]

private lemma theorem2_general
    {Di β lam ε Hbar M R : ℝ}
    (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam) (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M)
    (hR : 0 ≤ R) :
    ∃ cStar > 0, ∃ Mtilde > 0, ∀ c > cStar,
      ∀ {p₄ H : ℝ → ℝ} {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ},
        ContinuousOn p₄ (Set.Ioi 0) → IsBoundedIceThickness Hbar H →
        IsBoundedIceVelocity M H →
        IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde →
        (∀ t > 0, |p₄ t - seaIceGainP4Exact Di β lam c ε (H t)| ≤ R) →
        ∀ t ≥ 0,
          seaIceErrorNorm H Ttilde Htilde t ≤
            Mtilde * seaIceErrorNorm H Ttilde Htilde 0 * Real.exp (-min lam c * t) := by
  obtain ⟨C_R, C_Phi, C_Q, C_Psi, C_F, hCR, hCPhi, hCQ, hCPsi, hCF, hb⟩ :=
    exists_seaIce_kernel_bounds (Di := Di) (β := β) (lam := lam) (ε := ε) (Hbar := Hbar)
  obtain ⟨M_high, K_inv, hM_high, hK_inv, hequiv⟩ :=
    seaIceErrorNorm_equiv_lyapunov (Di := Di) (β := β) (lam := lam) (ε := ε) (Hbar := Hbar)
      hDi hβ hε hCR hCPhi hCQ hCPsi fun x hx y hy ↦
      ⟨(hb x hx y hy).1, (hb x hx y hy).2.1, (hb x hx y hy).2.2.1, (hb x hx y hy).2.2.2.1⟩
  obtain ⟨cStar, hcStar, hdecay⟩ :=
    seaIceLyapunov_exp_decay_of_residual_bound (Di := Di) (β := β) (lam := lam) (ε := ε)
      (Hbar := Hbar) (M := M) hDi hβ hlam hε hHbar hM hCPhi hCF hR
      fun x hx y hy ↦ ⟨(hb x hx y hy).2.1, (hb x hx y hy).2.2.2.2⟩
  refine ⟨cStar, hcStar, K_inv * M_high, mul_pos hK_inv hM_high,
    fun c hc {p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde} hp₄ hH hdH hsys hres t ht ↦ ?_⟩
  linarith [(hequiv hH hsys t ht).2,
    mul_le_mul_of_nonneg_left (hdecay c hc hp₄ hH hdH hsys hres t ht) hK_inv.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hequiv hH hsys 0 le_rfl).1 (Real.exp_pos (-min lam c * t)).le) hK_inv.le]

/-- Theorem 2 for the literal printed observer gain `seaIceGainP4`:
for any positive physical and design parameters `(Dᵢ, β, λ, ε, Hbar, M)`, there exist uniform
constants `c^* > 0` and `M̃ > 0` such that for all `c > c^*` and every classical estimation-error
solution satisfying Assumptions 2 and 3, the spatial `L²` norm `\eqref{Ch7:Phi-def}` decays
exponentially at rate `min(λ, c)`. -/
theorem theorem2_seaIce_observer_exp_stable
    {Di β lam ε Hbar M : ℝ}
    (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam) (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) :
    ∃ cStar > 0, ∃ Mtilde > 0, ∀ c > cStar,
      ∀ (H : ℝ → ℝ) (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ),
        IsBoundedIceThickness Hbar H →
        IsBoundedIceVelocity M H →
        IsSeaIceErrorSystem Di β lam c ε (fun t ↦ seaIceGainP4 Di β lam c ε (H t))
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde →
        ∀ t ≥ 0,
          seaIceErrorNorm H Ttilde Htilde t ≤
            Mtilde * seaIceErrorNorm H Ttilde Htilde 0 * Real.exp (-min lam c * t) := by
  obtain ⟨cStar, hcStar, Mtilde, hMtilde, hthm⟩ :=
    theorem2_general (Di := Di) (β := β) (lam := lam) (ε := ε) (Hbar := Hbar) (M := M)
      (R := lam ^ 2 * Hbar ^ 2 / (16 * Di)) hDi hβ hlam hε hHbar hM (by positivity)
  refine ⟨cStar, hcStar, Mtilde, hMtilde, fun c hc H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde
      hH hdH hsys t ht ↦ ?_⟩
  obtain ⟨_, hH_cont, _, _⟩ := isBoundedIceVelocity_iff.mp hdH
  obtain ⟨_, hH_bd⟩ := isBoundedIceThickness_iff.mp hH
  have hp₄ : ContinuousOn (fun t ↦ seaIceGainP4 Di β lam c ε (H t)) (Set.Ioi 0) :=
    ((by rw [funext (seaIceGainP4_def Di β lam c ε)]; fun_prop :
      Continuous (seaIceGainP4 Di β lam c ε))).comp_continuousOn (hH_cont.mono fun _ hτ ↦ hτ.le)
  refine hthm c hc hp₄ hH hdH hsys (fun τ hτ ↦ ?_) t ht
  rw [seaIceGainP4_sub_exact, abs_div, abs_neg, abs_mul, abs_sq, abs_sq,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 16) hDi)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hH_bd τ hτ.le).1.le (hH_bd τ hτ.le).2.le 2) (sq_nonneg _)) (by positivity)

/-- Theorem 2 for the exact-cancellation observer gain
`seaIceGainP4Exact`, where the boundary residual vanishes identically. -/
theorem theorem2_seaIce_observer_exp_stable_exact
    {Di β lam ε Hbar M : ℝ}
    (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam) (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) :
    ∃ cStar > 0, ∃ Mtilde > 0, ∀ c > cStar,
      ∀ (H : ℝ → ℝ) (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ),
        IsBoundedIceThickness Hbar H →
        IsBoundedIceVelocity M H →
        IsSeaIceErrorSystem Di β lam c ε (fun t ↦ seaIceGainP4Exact Di β lam c ε (H t))
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde →
        ∀ t ≥ 0,
          seaIceErrorNorm H Ttilde Htilde t ≤
            Mtilde * seaIceErrorNorm H Ttilde Htilde 0 * Real.exp (-min lam c * t) := by
  obtain ⟨cStar, hcStar, Mtilde, hMtilde, hthm⟩ :=
    theorem2_general (Di := Di) (β := β) (lam := lam) (ε := ε) (Hbar := Hbar) (M := M) (R := 0)
      hDi hβ hlam hε hHbar hM le_rfl
  refine ⟨cStar, hcStar, Mtilde, hMtilde, fun c hc H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde
      hH hdH hsys t ht ↦ ?_⟩
  obtain ⟨_, hH_cont, _, _⟩ := isBoundedIceVelocity_iff.mp hdH
  have hp₄ : ContinuousOn (fun t ↦ seaIceGainP4Exact Di β lam c ε (H t)) (Set.Ioi 0) :=
    ((by rw [funext (seaIceGainP4Exact_def Di β lam c ε)]; fun_prop :
      Continuous (seaIceGainP4Exact Di β lam c ε))).comp_continuousOn
      (hH_cont.mono fun _ hτ ↦ hτ.le)
  exact hthm c hc hp₄ hH hdH hsys (fun _ _ ↦ by rw [sub_self, abs_zero]) t ht

/-- Direct plant-observer exponential stability for Theorem 2: any simplified sea-ice Stefan
plant `IsSeaIceSimplifiedPlant` coupled to a backstepping observer `IsSeaIceObserver` with
literal printed gain `seaIceGainP4` and surface temperature measurement `Ts_surf(t) = Tᵢ(0, t)`
achieves uniform exponential convergence of `(Tᵢ - T̂ᵢ, H - Ĥ)` in `seaIceErrorNorm`. -/
theorem theorem2_seaIce_observer_exp_stable_of_plant
    {Di β lam ε Hbar M Ibar₀ κi Tm2 q : ℝ}
    (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam) (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) :
    ∃ cStar > 0, ∃ Mtilde > 0, ∀ c > cStar,
      ∀ (Fw H Ts_surf Hhat : ℝ → ℝ)
        (Ti Ti_x Ti_xx Ti_t That That_x That_xx That_t : ℝ → ℝ → ℝ),
        IsBoundedIceThickness Hbar H →
        IsBoundedIceVelocity M H →
        IsSeaIceSimplifiedPlant Di β Ibar₀ κi Tm2 q Fw H Ti Ti_x Ti_xx Ti_t →
        IsSeaIceObserver Di β lam c ε Ibar₀ κi Tm2 q
          (fun t ↦ seaIceGainP4 Di β lam c ε (H t)) Fw H Ts_surf Hhat
          That That_x That_xx That_t →
        (∀ t > 0, Ts_surf t = Ti 0 t) →
        ∀ t ≥ 0,
          seaIceErrorNorm H (fun x t ↦ Ti x t - That x t) (fun t ↦ H t - Hhat t) t ≤
            Mtilde *
              seaIceErrorNorm H (fun x t ↦ Ti x t - That x t) (fun t ↦ H t - Hhat t) 0 *
              Real.exp (-min lam c * t) := by
  obtain ⟨cStar, hcStar, Mtilde, hMtilde, hthm⟩ := theorem2_seaIce_observer_exp_stable
    (Di := Di) (β := β) (lam := lam) (ε := ε) (Hbar := Hbar) (M := M) hDi hβ hlam hε hHbar hM
  refine ⟨cStar, hcStar, Mtilde, hMtilde, fun c hc Fw H Ts_surf Hhat Ti Ti_x Ti_xx Ti_t
      That That_x That_xx That_t hH hdH hplant hobs hmeas t ht ↦ ?_⟩
  have hnorm_eq : ∀ τ : ℝ,
      seaIceErrorNorm H (fun x s ↦ -(Ti x s - That x s)) (fun s ↦ H s - Hhat s) τ =
        seaIceErrorNorm H (fun x s ↦ Ti x s - That x s) (fun s ↦ H s - Hhat s) τ := fun _ ↦ by
    simp only [seaIceErrorNorm_def, neg_sq]
  simpa only [hnorm_eq] using
    hthm c hc H _ _ _ _ _ hH hdH (isSeaIceErrorSystem_sub hplant hobs hmeas) t ht

/-! ### 4. Joint Non-Vacuity Witnesses via Constant-Thickness Eigenmodes -/

private lemma ibp_twice {a b : ℝ} {k k' k'' u u' u'' : ℝ → ℝ}
    (hk : Continuous k) (hk' : Continuous k') (hk'' : Continuous k'')
    (hu : Continuous u) (hu' : Continuous u') (hu'' : Continuous u'')
    (hdk : ∀ y, HasDerivAt k (k' y) y) (hdk' : ∀ y, HasDerivAt k' (k'' y) y)
    (hdu : ∀ y, HasDerivAt u (u' y) y) (hdu' : ∀ y, HasDerivAt u' (u'' y) y) :
    ∫ y in a..b, k y * u'' y =
      (k b * u' b - k a * u' a) - (k' b * u b - k' a * u a) + ∫ y in a..b, k'' y * u y := by
  have hi (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      IntervalIntegrable (fun y ↦ f y * g y) volume a b := (hf.mul hg).intervalIntegrable a b
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hdk y).mul (hdu' y)) ((hi k' u' hk' hu').add (hi k u'' hk hu''))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hdk' y).mul (hdu y)) ((hi k'' u hk'' hu).add (hi k' u' hk' hu'))
  rw [intervalIntegral.integral_add (hi k' u' hk' hu') (hi k u'' hk hu'')] at h1
  rw [intervalIntegral.integral_add (hi k'' u hk'' hu) (hi k' u' hk' hu')] at h2
  simp only [Pi.mul_apply] at h1 h2; linarith

private lemma eigenmode_inverse_system
    {Di β lam c ε H₀ μ δp₄ : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (hH₀ : 0 < H₀)
    {v v' v'' h : ℝ → ℝ} (hv_c : Continuous v) (hv'_c : Continuous v') (hv''_c : Continuous v'')
    (hh_c : Continuous h) (hd_v : ∀ x, HasDerivAt v (v' x) x)
    (hd_v' : ∀ x, HasDerivAt v' (v'' x) x) (hv0 : v 0 = 0) (hvH : v H₀ = ε)
    (hv_ode : ∀ x, Di * v'' x - lam * v x = -μ * v x + Di * h x)
    (hv'_ode : c + δp₄ - μ + β * v' H₀ = 0)
    (hh_eq : ∀ x, h x = -(δp₄ / Di) * seaIceKernelPhi Di β lam x H₀) :
    ∃ (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ),
      IsSeaIceErrorSystem Di β lam c ε (fun _ ↦ seaIceGainP4Exact Di β lam c ε H₀ + δp₄)
        (fun _ ↦ H₀) Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde ∧ Htilde 0 = 1 := by
  let σ := lam / Di
  let q := fun x y ↦ -goursatKernel σ x y; let qx := fun x y ↦ -goursatKernelDu σ x y
  let qxx := fun x y ↦ -goursatKernelDuu σ x y
  let qy := fun x y ↦ -goursatKernelDv σ x y; let qyy := fun x y ↦ -goursatKernelDvv σ x y
  let u₀ := fun x ↦ v x - (∫ y in x..H₀, q x y * v y) - (Di / β) * q x H₀
  let u₁ := fun x ↦ v' x + q x x * v x - (∫ y in x..H₀, qx x y * v y) - (Di / β) * qx x H₀
  let u₂ := fun x ↦ v'' x + q x x * v' x + (-(lam / (2 * Di)) + qx x x) * v x -
    (∫ y in x..H₀, qxx x y * v y) - (Di / β) * qxx x H₀
  let Ttilde := fun x t ↦ Real.exp (-μ * t) * u₀ x
  let Ttilde_x := fun x t ↦ Real.exp (-μ * t) * u₁ x
  let Ttilde_xx := fun x t ↦ Real.exp (-μ * t) * u₂ x
  let Ttilde_t := fun x t ↦ -μ * Real.exp (-μ * t) * u₀ x
  let Htilde := fun t ↦ Real.exp (-μ * t)
  have hlow_c (K : ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ ∫ y in x..H₀, K x y * v y) (Set.Icc 0 H₀) :=
    intervalIntegral.continuousOn_integral_of_continuousOn
      (A := 0) (B := H₀) (t₁ := 0) (t₂ := H₀) (F := fun y x ↦ K x y * v y)
      (((hK.comp (continuous_snd.prodMk continuous_fst)).mul
        (hv_c.comp continuous_fst)).continuousOn)
      continuousOn_id continuousOn_const (fun _ hx ↦ hx) (fun _ _ ↦ ⟨hH₀.le, le_rfl⟩)
  have hlow_d {K Kx : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
      (hKx : Continuous (fun p : ℝ × ℝ ↦ Kx p.1 p.2))
      (hd : ∀ ξ y, HasDerivAt (fun u ↦ K u y) (Kx ξ y) ξ) {x : ℝ} (hx : x < H₀) :
      HasDerivAt (fun ξ ↦ ∫ y in ξ..H₀, K ξ y * v y)
        (-(K x x * v x) + ∫ y in x..H₀, Kx x y * v y) x :=
    hasDerivAt_integral_lower_self zero_lt_one hx
      ((hK.mul (hv_c.comp continuous_snd)).continuousOn.mono (Set.subset_univ _))
      ((hKx.mul (hv_c.comp continuous_snd)).continuousOn.mono (Set.subset_univ _))
      fun ξ y _ _ _ ↦ (hd ξ y).mul_const (v y)
  have hK_c (K : ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ K x H₀) (Set.Icc 0 H₀) :=
    (hK.comp (continuous_id.prodMk (continuous_const (y := H₀)))).continuousOn
  have hdg (K : ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ K x x) (Set.Icc 0 H₀) :=
    (hK.comp (continuous_id.prodMk continuous_id)).continuousOn
  have hu₀_c : ContinuousOn u₀ (Set.Icc 0 H₀) := (hv_c.continuousOn.sub
    (hlow_c q (continuous_goursatKernel σ).neg)).sub
    (continuousOn_const.mul (hK_c q (continuous_goursatKernel σ).neg))
  have hu₁_c : ContinuousOn u₁ (Set.Icc 0 H₀) :=
    ((hv'_c.continuousOn.add ((hdg q (continuous_goursatKernel σ).neg).mul hv_c.continuousOn)).sub
      (hlow_c qx (continuous_goursatKernelDu σ).neg)).sub
      (continuousOn_const.mul (hK_c qx (continuous_goursatKernelDu σ).neg))
  have hu₂_c : ContinuousOn u₂ (Set.Icc 0 H₀) :=
    (((hv''_c.continuousOn.add ((hdg q (continuous_goursatKernel σ).neg).mul
      hv'_c.continuousOn)).add ((continuousOn_const.add
      (hdg qx (continuous_goursatKernelDu σ).neg)).mul hv_c.continuousOn)).sub
      (hlow_c qxx (continuous_goursatKernelDuu σ).neg)).sub
      (continuousOn_const.mul (hK_c qxx (continuous_goursatKernelDuu σ).neg))
  have hslice {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 H₀)) {P : ℝ → Prop} :
      ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-μ * p.2) * u p.1)
        {p : ℝ × ℝ | P p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H₀} :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (hu.comp continuous_fst.continuousOn fun _ hp ↦ hp.2)
  have hd_u₀ : ∀ x ∈ Set.Ioo 0 H₀, HasDerivAt u₀ (u₁ x) x := fun x hx ↦
    (((hd_v x).sub (hlow_d (continuous_goursatKernel σ).neg (continuous_goursatKernelDu σ).neg
      (fun ξ y ↦ (hasDerivAt_goursatKernel_fst σ ξ y).fun_neg) hx.2)).sub
      ((hasDerivAt_goursatKernel_fst σ x H₀).fun_neg.const_mul (Di / β))).congr_deriv
      (by dsimp only [u₁, q, qx]; ring)
  have hd_u₁ : ∀ x ∈ Set.Ioo 0 H₀, HasDerivAt u₁ (u₂ x) x := fun x hx ↦ by
    have hq_diag : HasDerivAt (fun ξ ↦ q ξ ξ) (-(lam / (2 * Di))) x := by
      refine (((hasDerivAt_id' x).const_mul (-(lam / (2 * Di)))).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [q, σ]; rw [goursatKernel_diag]; ring
    exact ((((hd_v' x).add (hq_diag.mul (hd_v x))).sub (hlow_d
      (continuous_goursatKernelDu σ).neg (continuous_goursatKernelDuu σ).neg
      (fun ξ y ↦ (hasDerivAt_goursatKernelDu_fst σ ξ y).fun_neg) hx.2)).sub
      ((hasDerivAt_goursatKernelDu_fst σ x H₀).fun_neg.const_mul (Di / β))).congr_deriv
      (by dsimp only [u₂, q, qx, qxx]; ring)
  have hpde_x : ∀ x ∈ Set.Ioo 0 H₀,
      -μ * u₀ x = Di * u₂ x - seaIceGainP1 Di β lam c ε x H₀ := fun x _ ↦ by
    have hiK {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) {f : ℝ → ℝ}
        (hf : Continuous f) : IntervalIntegrable (fun y ↦ K x y * f y) volume x H₀ :=
      ((hK.comp (continuous_const.prodMk continuous_id)).mul hf).intervalIntegrable x H₀
    have hibp := ibp_twice (a := x) (b := H₀)
      ((continuous_goursatKernel σ).neg.comp (continuous_const.prodMk continuous_id))
      ((continuous_goursatKernelDv σ).neg.comp (continuous_const.prodMk continuous_id))
      ((continuous_goursatKernelDvv σ).neg.comp (continuous_const.prodMk continuous_id))
      hv_c hv'_c hv''_c (fun y ↦ (hasDerivAt_goursatKernel_snd σ x y).fun_neg)
      (fun y ↦ (hasDerivAt_goursatKernelDv_snd σ x y).fun_neg) hd_v hd_v'
    dsimp only [Function.comp_def, id_eq, Pi.neg_apply] at hibp
    have hv_int : Di * ∫ y in x..H₀, q x y * v'' y =
        (lam - μ) * (∫ y in x..H₀, q x y * v y) + Di * ∫ y in x..H₀, q x y * h y := by
      rw [← intervalIntegral.integral_const_mul,
        show (fun y ↦ Di * (q x y * v'' y)) = fun y ↦ (lam - μ) * (q x y * v y) + Di * (q x y *
          h y) from funext fun y ↦ by linear_combination q x y * hv_ode y,
        intervalIntegral.integral_add ((hiK (continuous_goursatKernel σ).neg hv_c).const_mul _)
          ((hiK (continuous_goursatKernel σ).neg hh_c).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hqh : ∫ y in x..H₀, q x y * h y = (δp₄ / β) * (-q x H₀ + goursatKernel (-σ) x H₀) := by
      rw [show (fun y ↦ q x y * h y) = fun y ↦ -(δp₄ / β) * (goursatKernel σ x y *
          goursatKernel (-σ) y H₀) from funext fun y ↦ by
            rw [hh_eq y, seaIceKernelPhi_def, seaIceKernelR_def]
            dsimp only [q, σ]; field_simp [hDi.ne', hβ.ne'], intervalIntegral.integral_const_mul]
      dsimp only [q]; linear_combination -(δp₄ / β) * goursatKernel_resolvent σ x H₀
    have hqyy_int : ∫ y in x..H₀, qyy x y * v y =
        (∫ y in x..H₀, qxx x y * v y) + σ * ∫ y in x..H₀, q x y * v y := by
      rw [show (fun y ↦ qyy x y * v y) = fun y ↦ qxx x y * v y + σ * (q x y * v y) from
          funext fun y ↦ by
            dsimp only [q, qxx, qyy]; linear_combination v y * goursatKernel_goursat_pde σ x y,
        intervalIntegral.integral_add (hiK (continuous_goursatKernelDuu σ).neg hv_c)
          ((hiK (continuous_goursatKernel σ).neg hv_c).const_mul _),
        intervalIntegral.integral_const_mul]
    have hp1 : seaIceGainP1 Di β lam c ε x H₀ = -Di * (ε * qy x H₀ + (Di / β) * qxx x H₀) -
        c * ((Di / β) * q x H₀) := by
      dsimp only [q, qy, qxx, σ]
      rw [seaIceGainP1_def, goursatKernel_def, goursatKernelDv_def, goursatKernelDuu_def]
      field_simp [hDi.ne', hβ.ne']; ring
    have hqy_x : qy x x = -(lam / (2 * Di)) - qx x x := by
      dsimp only [qx, qy, σ]; have := goursatKernelDu_add_Dv_diag (lam / Di) x
      field_simp [hDi.ne'] at this ⊢; linarith
    have hh_x : h x = (δp₄ / β) * goursatKernel (-σ) x H₀ := by
      rw [hh_eq x, seaIceKernelPhi_def, seaIceKernelR_def]; dsimp only [σ]
      field_simp [hDi.ne', hβ.ne']
    have hv'H : v' H₀ = (μ - c - δp₄) / β := by field_simp [hβ.ne']; linarith [hv'_ode]
    have hDi_int : Di * (∫ y in x..H₀, qxx x y * v y) =
        (lam - μ) * (∫ y in x..H₀, q x y * v y) +
          Di * ((δp₄ / β) * (-q x H₀ + goursatKernel (-σ) x H₀)) -
          Di * (q x H₀ * v' H₀ - q x x * v' x) + Di * (qy x H₀ * ε - qy x x * v x) -
          lam * (∫ y in x..H₀, q x y * v y) := by
      have hsub := congrArg (Di * ·) (show ∫ y in x..H₀, qxx x y * v y =
          (∫ y in x..H₀, q x y * v'' y) - (q x H₀ * v' H₀ - q x x * v' x) +
            (qy x H₀ * ε - qy x x * v x) - (lam / Di) * ∫ y in x..H₀, q x y * v y by
          dsimp only [σ] at hqyy_int; rw [← hvH]
          change ∫ y in x..H₀, q x y * v'' y = _ at hibp; linarith [hibp, hqyy_int])
      rw [mul_sub, mul_add, mul_sub, hv_int, hqh] at hsub
      field_simp [hDi.ne'] at hsub ⊢; linarith [hsub]
    have hode_x := hv_ode x; rw [hh_x] at hode_x; rw [hv'H, hqy_x] at hDi_int
    dsimp only [u₀, u₂]; rw [hp1]
    have hexp : Di * ((v'' x + q x x * v' x + (-(lam / (2 * Di)) + qx x x) * v x -
        ∫ y in x..H₀, qxx x y * v y) - Di / β * qxx x H₀) =
        Di * v'' x + Di * q x x * v' x + Di * (-(lam / (2 * Di)) + qx x x) * v x -
          (Di * ∫ y in x..H₀, qxx x y * v y) - Di * (Di / β * qxx x H₀) := by ring
    rw [hexp, hDi_int]; field_simp [hDi.ne', hβ.ne'] at hode_x ⊢; linarith
  refine ⟨Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde,
    ⟨hslice (P := fun t ↦ 0 ≤ t) hu₀_c, hslice (P := fun t ↦ 0 < t) hu₁_c,
      hslice (P := fun t ↦ 0 < t) hu₂_c,
      ((continuousOn_const (c := -μ)).mul (hslice (P := fun t ↦ 0 < t) hu₀_c)).congr
        fun _ _ ↦ by dsimp only [Ttilde_t, Pi.mul_apply]; ring,
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
      fun t _ x hx ↦ by
        simpa only [Ttilde, Ttilde_x] using (hd_u₀ x hx).const_mul (Real.exp (-μ * t)),
      fun t _ x hx ↦ by
        simpa only [Ttilde_x, Ttilde_xx] using (hd_u₁ x hx).const_mul (Real.exp (-μ * t)),
      fun t _ x _ ↦
        (((hasDerivAt_id' t).const_mul (-μ)).exp.congr_deriv (by ring)).mul_const (u₀ x),
      fun t _ x hx ↦ by
        dsimp only [Ttilde_t, Ttilde_xx, Htilde]
        linear_combination Real.exp (-μ * t) * hpde_x x hx,
      fun t _ ↦ by simp [Ttilde, u₀, hv0, q],
      fun t _ ↦ by
        have hu₀H : u₀ H₀ = -seaIceGainP3 β lam ε H₀ := by
          dsimp only [u₀, q]
          rw [hvH, intervalIntegral.integral_same, ← seaIceKernelQ_def, seaIceKernelQ_diag,
            seaIceGainP3_def]
          field_simp [hDi.ne', hβ.ne']; ring
        simp only [Ttilde, Htilde, hu₀H]; ring,
      fun t _ ↦ ?_⟩, by simp [Htilde]⟩
  have htexp : HasDerivAt Htilde (-μ * Htilde t) t :=
    (((hasDerivAt_id' t).const_mul (-μ)).exp).congr_deriv (by ring)
  have hp4_rw : seaIceGainP4Exact Di β lam c ε H₀ = c - β * ε * q H₀ H₀ + Di * qx H₀ H₀ := by
    rw [seaIceGainP4Exact_def]; dsimp only [q, qx, σ]
    rw [goursatKernel_diag, goursatKernelDu_diag]; field_simp [hDi.ne', hβ.ne']; ring
  have hu1_rw : β * u₁ H₀ = β * v' H₀ + β * ε * q H₀ H₀ - Di * qx H₀ H₀ := by
    dsimp only [u₁]; rw [hvH, intervalIntegral.integral_same]; field_simp [hβ.ne']; ring
  refine htexp.congr_deriv ?_
  change _ = -(seaIceGainP4Exact Di β lam c ε H₀ + δp₄) * Htilde t - β * (Htilde t * u₁ H₀)
  rw [show -μ * Htilde t = -(seaIceGainP4Exact Di β lam c ε H₀ + δp₄) * Htilde t -
      Htilde t * (β * u₁ H₀) by rw [hp4_rw, hu1_rw]; linear_combination Htilde t * hv'_ode]
  ring

private lemma exists_eigenmode_seaIceErrorSystem
    {Di β lam ε Hbar M : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (_hlam : 0 < lam)
    (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) (δp₄ : ℝ) :
    ∃ c₀ > 0, ∀ c > c₀,
      ∃ (H : ℝ → ℝ) (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ),
        IsBoundedIceThickness Hbar H ∧ IsBoundedIceVelocity M H ∧
        IsSeaIceErrorSystem Di β lam c ε
          (fun _ ↦ seaIceGainP4Exact Di β lam c ε (Hbar / 2) + δp₄)
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde ∧
        (∀ t, H t = Hbar / 2) ∧ 0 < seaIceErrorNorm H Ttilde Htilde 0 := by
  let H₀ := Hbar / 2; have hH₀_pos : 0 < H₀ := half_pos hHbar
  let h := fun x ↦ -(δp₄ / Di) * seaIceKernelPhi Di β lam x H₀
  have hh_cont : Continuous h := continuous_const.mul
    ((continuous_seaIceKernelPhi Di β lam).comp
      (continuous_id.prodMk (continuous_const (y := H₀))))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 H₀) hh_cont.continuousOn
  let M_h := max B 0
  have hMh_bd : ∀ y ∈ Set.Icc 0 H₀, |h y| ≤ M_h := fun y hy ↦
    (Real.norm_eq_abs _ ▸ hB y hy).trans (le_max_left _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * H₀ ^ 2 * M_h) / (Real.pi * ε))
  let k₁ := (2 * (m : ℝ) + 1 / 2) * Real.pi / H₀; let k₂ := (2 * (m : ℝ) + 1) * Real.pi / H₀
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₁₂ : k₁ < k₂ := by dsimp only [k₁, k₂]; gcongr; linarith
  let Ic := fun k x ↦ ∫ y in (0 : ℝ)..x, Real.cos (k * y) * h y
  let Is := fun k x ↦ ∫ y in (0 : ℝ)..x, Real.sin (k * y) * h y
  let vp := fun k x ↦ (Real.sin (k * x) / k) * Ic k x - (Real.cos (k * x) / k) * Is k x
  let vp' := fun k x ↦ Real.cos (k * x) * Ic k x + Real.sin (k * x) * Is k x
  let vp'' := fun k x ↦ -k * Real.sin (k * x) * Ic k x + k * Real.cos (k * x) * Is k x + h x
  let c₀ := max 1 (Di * k₁ ^ 2 + lam - δp₄ - β * vp' k₁ H₀ + 1)
  refine ⟨c₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun c hc ↦ ?_⟩
  let F := fun k ↦ (c + δp₄ - (Di * k ^ 2 + lam)) * Real.sin (k * H₀) +
    β * (ε - vp k H₀) * k * Real.cos (k * H₀) + β * Real.sin (k * H₀) * vp' k H₀
  have hk₁_ang : k₁ * H₀ = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by
    dsimp only [k₁]; field_simp [hH₀_pos.ne']; ring
  have hk₂_ang : k₂ * H₀ = Real.pi + (m : ℝ) * (2 * Real.pi) := by
    dsimp only [k₂]; field_simp [hH₀_pos.ne']; ring
  have hFk₁ : 0 < F k₁ := by
    have hs : Real.sin (k₁ * H₀) = 1 := by
      rw [hk₁_ang, (Real.sin_periodic.nat_mul m) (Real.pi / 2), Real.sin_pi_div_two]
    have hc' : Real.cos (k₁ * H₀) = 0 := by
      rw [hk₁_ang, (Real.cos_periodic.nat_mul m) (Real.pi / 2), Real.cos_pi_div_two]
    have := lt_of_le_of_lt (le_max_right _ _) hc; dsimp only [F]; rw [hs, hc']; linarith
  have hk₂_pos : 0 < k₂ := hk₁_pos.trans hk₁₂
  have hvp_k₂ : |vp k₂ H₀| < ε / 2 := by
    have htrig (g : ℝ → ℝ) (hg : ∀ y, |g y| ≤ 1) :
        |∫ y in (0 : ℝ)..H₀, g (k₂ * y) * h y| ≤ M_h * H₀ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := H₀)
        (f := fun y ↦ g (k₂ * y) * h y) (C := M_h) fun y hy ↦ by
          rw [Set.uIoc_of_le hH₀_pos.le] at hy; rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hg _) (hMh_bd y ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hH₀_pos] at hbd
    have hIc_bd := htrig Real.cos Real.abs_cos_le_one
    have hIs_bd := htrig Real.sin Real.abs_sin_le_one
    have hs : |Real.sin (k₂ * H₀) / k₂| ≤ 1 / k₂ := by
      rw [abs_div, abs_of_pos hk₂_pos]; gcongr; exact Real.abs_sin_le_one _
    have hc' : |Real.cos (k₂ * H₀) / k₂| ≤ 1 / k₂ := by
      rw [abs_div, abs_of_pos hk₂_pos]; gcongr; exact Real.abs_cos_le_one _
    have hvp_le : |vp k₂ H₀| ≤ 2 * H₀ * M_h / k₂ := calc
      |vp k₂ H₀| ≤ |Real.sin (k₂ * H₀) / k₂| * |Ic k₂ H₀| +
          |Real.cos (k₂ * H₀) / k₂| * |Is k₂ H₀| := by
            dsimp only [vp]; rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ (1 / k₂) * (M_h * H₀) + (1 / k₂) * (M_h * H₀) := by gcongr
      _ = 2 * H₀ * M_h / k₂ := by ring
    have hm_pos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    have hm_lt : 4 * H₀ ^ 2 * M_h < (m : ℝ) * (Real.pi * ε) := (div_lt_iff₀ (by positivity)).mp hm
    have hk₂_gt : (m : ℝ) * Real.pi / H₀ ≤ k₂ := by dsimp only [k₂]; gcongr; linarith
    calc |vp k₂ H₀| ≤ 2 * H₀ * M_h / k₂ := hvp_le
      _ ≤ 2 * H₀ * M_h / ((m : ℝ) * Real.pi / H₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk₂_gt
      _ = 2 * H₀ ^ 2 * M_h / ((m : ℝ) * Real.pi) := by field_simp [hH₀_pos.ne']
      _ < ε / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hFk₂ : F k₂ < 0 := by
    have hs : Real.sin (k₂ * H₀) = 0 := by
      rw [hk₂_ang, (Real.sin_periodic.nat_mul m) Real.pi, Real.sin_pi]
    have hc' : Real.cos (k₂ * H₀) = -1 := by
      rw [hk₂_ang, (Real.cos_periodic.nat_mul m) Real.pi, Real.cos_pi]
    have hdiff : 0 < ε - vp k₂ H₀ := by linarith [(abs_le.mp hvp_k₂.le).2]
    dsimp only [F]; rw [hs, hc']
    linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos hβ hdiff) hk₂_pos)
      (by norm_num : (-1 : ℝ) < 0)]
  have hF_cont : ContinuousOn F (Set.Icc k₁ k₂) := by
    have hint_c (g : ℝ → ℝ) (hg : Continuous g) :
        ContinuousOn (fun k ↦ ∫ y in (0 : ℝ)..H₀, g (k * y) * h y) (Set.Icc k₁ k₂) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn
        (A := 0) (B := H₀) (t₁ := k₁) (t₂ := k₂) (F := fun y k ↦ g (k * y) * h y)
        (((hg.comp (continuous_snd.mul continuous_fst)).mul
          (hh_cont.comp continuous_fst)).continuousOn)
        ⟨le_rfl, hH₀_pos.le⟩ continuousOn_const fun _ _ ↦ ⟨hH₀_pos.le, le_rfl⟩
    have hne : ∀ k ∈ Set.Icc k₁ k₂, k ≠ 0 := fun k hk ↦ (hk₁_pos.trans_le hk.1).ne'
    have hsin_c : ContinuousOn (fun k ↦ Real.sin (k * H₀)) (Set.Icc k₁ k₂) :=
      (Real.continuous_sin.comp (continuous_id.mul (continuous_const (y := H₀)))).continuousOn
    have hcos_c : ContinuousOn (fun k ↦ Real.cos (k * H₀)) (Set.Icc k₁ k₂) :=
      (Real.continuous_cos.comp (continuous_id.mul (continuous_const (y := H₀)))).continuousOn
    have hvp_c := ((hsin_c.div continuousOn_id hne).mul (hint_c Real.cos Real.continuous_cos)).sub
      ((hcos_c.div continuousOn_id hne).mul (hint_c Real.sin Real.continuous_sin))
    have hvp'_c := (hcos_c.mul (hint_c Real.cos Real.continuous_cos)).add
      (hsin_c.mul (hint_c Real.sin Real.continuous_sin))
    exact ((((continuousOn_const.sub ((continuousOn_const.mul (continuousOn_id.pow 2)).add
      continuousOn_const)).mul hsin_c).add (((continuousOn_const.mul (continuousOn_const.sub
      hvp_c)).mul continuousOn_id).mul hcos_c)).add
      ((continuousOn_const.mul hsin_c).mul hvp'_c)).congr fun _ _ ↦ rfl
  obtain ⟨k, hk_Icc, hFk⟩ := intermediate_value_Icc' hk₁₂.le hF_cont ⟨hFk₂.le, hFk₁.le⟩
  have hk_pos : 0 < k := hk₁_pos.trans_le hk_Icc.1
  have hsin_pos : 0 < Real.sin (k * H₀) := by
    have hk_Ioo : k ∈ Set.Ioo k₁ k₂ := ⟨lt_of_le_of_ne hk_Icc.1 fun e ↦ by linarith [e ▸ hFk],
      lt_of_le_of_ne hk_Icc.2 fun e ↦ by linarith [e ▸ hFk]⟩
    have h1 := mul_lt_mul_of_pos_right hk_Ioo.1 hH₀_pos
    have h2 := mul_lt_mul_of_pos_right hk_Ioo.2 hH₀_pos
    rw [← Real.sin_periodic.sub_nat_mul_eq m]
    exact Real.sin_pos_of_pos_of_lt_pi (by rw [hk₁_ang] at h1; linarith [Real.pi_pos])
      (by rw [hk₂_ang] at h2; linarith)
  let μ := Di * k ^ 2 + lam; let A := (ε - vp k H₀) / Real.sin (k * H₀)
  let v := fun x ↦ A * Real.sin (k * x) + vp k x
  let v' := fun x ↦ A * k * Real.cos (k * x) + vp' k x
  let v'' := fun x ↦ -A * k ^ 2 * Real.sin (k * x) + vp'' k x
  have hint_d (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
      HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, g (k * y) * h y) (g (k * x) * h x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (((hg.comp (continuous_const.mul continuous_id)).mul hh_cont).intervalIntegrable 0 x)
      (((hg.comp (continuous_const.mul continuous_id)).mul
        hh_cont).stronglyMeasurableAtFilter _ _)
      ((hg.comp (continuous_const.mul continuous_id)).mul hh_cont).continuousAt
  have hd_Ic := hint_d Real.cos Real.continuous_cos
  have hd_Is := hint_d Real.sin Real.continuous_sin
  have hd_vp : ∀ x, HasDerivAt (vp k) (vp' k x) x := fun x ↦ by
    have h1 := (((Real.hasDerivAt_sin (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).div_const k).mul (hd_Ic x)
    have h2 := (((Real.hasDerivAt_cos (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).div_const k).mul (hd_Is x)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [vp', Function.comp_def]; field_simp [hk_pos.ne']; ring
  have hd_vp' : ∀ x, HasDerivAt (vp' k) (vp'' k x) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_cos (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).mul (hd_Ic x)
    have h2 := ((Real.hasDerivAt_sin (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).mul (hd_Is x)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [vp'', Function.comp_def]; linear_combination h x * Real.cos_sq_add_sin_sq (k * x)
  have hd_v : ∀ x, HasDerivAt v (v' x) x := fun x ↦
    ((((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul A).add
      (hd_vp x)).congr_deriv (by dsimp only [v']; ring)
  have hd_v' : ∀ x, HasDerivAt v' (v'' x) x := fun x ↦
    ((((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul
      (A * k)).add (hd_vp' x)).congr_deriv (by dsimp only [v'']; ring)
  have hv''_c : Continuous v'' := by
    have hIc_c := Differentiable.continuous fun x ↦ (hd_Ic x).differentiableAt
    have hIs_c := Differentiable.continuous fun x ↦ (hd_Is x).differentiableAt
    dsimp only [v'', vp'']
    exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      continuous_id))).add ((((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).mul hIc_c).add ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hIs_c)).add hh_cont))
  have hv_ode : ∀ x, Di * v'' x - lam * v x = -μ * v x + Di * h x := fun x ↦ by
    have hode_x : v'' x + k ^ 2 * v x = h x := by
      dsimp only [v, v'', vp, vp'']; field_simp [hk_pos.ne']; ring
    dsimp only [μ]; linear_combination Di * hode_x
  have hv'_ode : c + δp₄ - μ + β * v' H₀ = 0 := by
    dsimp only [v', A, μ, F] at hFk ⊢; field_simp [hsin_pos.ne']; linear_combination hFk
  obtain ⟨Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde, hsys, hHt0⟩ :=
    eigenmode_inverse_system (ε := ε) hDi hβ hH₀_pos
      (Differentiable.continuous fun x ↦ (hd_v x).differentiableAt)
      (Differentiable.continuous fun x ↦ (hd_v' x).differentiableAt)
      hv''_c hh_cont hd_v hd_v' (by simp [v, vp, Ic, Is])
      (by dsimp only [v, A]; rw [div_mul_cancel₀ _ hsin_pos.ne']; ring)
      hv_ode hv'_ode fun _ ↦ rfl
  refine ⟨fun _ ↦ H₀, Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde,
    isBoundedIceThickness_iff.mpr ⟨hHbar, fun _ _ ↦ ⟨hH₀_pos, half_lt_self hHbar⟩⟩,
    isBoundedIceVelocity_iff.mpr ⟨hM, continuousOn_const,
      continuousOn_const.congr fun t _ ↦ by rw [deriv_const'],
      fun _ _ ↦ by rw [deriv_const', abs_zero]; exact ⟨differentiableAt_const H₀, hM⟩⟩,
    hsys, fun _ ↦ rfl, ?_⟩
  rw [seaIceErrorNorm_def]
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..H₀, Ttilde x 0 ^ 2 :=
    intervalIntegral.integral_nonneg hH₀_pos.le fun _ _ ↦ sq_nonneg _
  linarith [show Htilde 0 ^ 2 = 1 by rw [hHt0, one_pow]]

/-- Joint non-vacuity witness for `theorem2_seaIce_observer_exp_stable` (literal printed
`seaIceGainP4`): for any positive `(Dᵢ, β, λ, ε, Hbar, M)` and any sufficiently large `c`,
there exists a nontrivial classical solution of `IsSeaIceErrorSystem` satisfying Assumptions 2
and 3 with strictly positive initial spatial `L²` norm `0 < seaIceErrorNorm`. -/
theorem exists_nontrivial_seaIceErrorSystem
    {Di β lam ε Hbar M : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam)
    (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) :
    ∃ c₀ > 0, ∀ c > c₀,
      ∃ (H : ℝ → ℝ) (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ),
        IsBoundedIceThickness Hbar H ∧ IsBoundedIceVelocity M H ∧
        IsSeaIceErrorSystem Di β lam c ε (fun t ↦ seaIceGainP4 Di β lam c ε (H t))
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde ∧
        0 < seaIceErrorNorm H Ttilde Htilde 0 := by
  obtain ⟨c₀, hc₀, hex⟩ := exists_eigenmode_seaIceErrorSystem hDi hβ hlam hε hHbar hM
    (-(lam ^ 2 * (Hbar / 2) ^ 2) / (16 * Di))
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨H, Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde, hH, hdH, hsys, hHeq, hpos⟩ := hex c hc
  have hp4 : (fun _ : ℝ ↦ seaIceGainP4Exact Di β lam c ε (Hbar / 2) +
      -(lam ^ 2 * (Hbar / 2) ^ 2) / (16 * Di)) = fun t ↦ seaIceGainP4 Di β lam c ε (H t) := by
    ext t; rw [hHeq t, ← seaIceGainP4_sub_exact Di β lam c ε (Hbar / 2)]; ring
  exact ⟨H, Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde, hH, hdH, hp4 ▸ hsys, hpos⟩

/-- Joint non-vacuity witness for `theorem2_seaIce_observer_exp_stable_exact`
(`seaIceGainP4Exact`): for any positive `(Dᵢ, β, λ, ε, Hbar, M)` and any sufficiently large `c`,
there exists a nontrivial classical solution of `IsSeaIceErrorSystem` satisfying Assumptions 2
and 3 with `0 < seaIceErrorNorm`. -/
theorem exists_nontrivial_seaIceErrorSystem_exact
    {Di β lam ε Hbar M : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam)
    (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) :
    ∃ c₀ > 0, ∀ c > c₀,
      ∃ (H : ℝ → ℝ) (Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ),
        IsBoundedIceThickness Hbar H ∧ IsBoundedIceVelocity M H ∧
        IsSeaIceErrorSystem Di β lam c ε (fun t ↦ seaIceGainP4Exact Di β lam c ε (H t))
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde ∧
        0 < seaIceErrorNorm H Ttilde Htilde 0 := by
  obtain ⟨c₀, hc₀, hex⟩ := exists_eigenmode_seaIceErrorSystem hDi hβ hlam hε hHbar hM 0
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨H, Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde, hH, hdH, hsys, hHeq, hpos⟩ := hex c hc
  have hp4 : (fun _ : ℝ ↦ seaIceGainP4Exact Di β lam c ε (Hbar / 2) + 0) =
      fun t ↦ seaIceGainP4Exact Di β lam c ε (H t) := by ext t; rw [hHeq t, add_zero]
  exact ⟨H, Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde, hH, hdH, hp4 ▸ hsys, hpos⟩

/-- Joint plant-and-observer non-vacuity witness for
`theorem2_seaIce_observer_exp_stable_of_plant`: for any positive `(Dᵢ, β, λ, ε, Hbar, M)` and any
sufficiently large `c`, there exist positive plant parameters `(Ī₀, κᵢ, q)`, positive oceanic
flux `F_w`, a nontrivial steady simplified sea-ice plant `IsSeaIceSimplifiedPlant`, and a
backstepping observer `IsSeaIceObserver` with literal printed gain `seaIceGainP4` satisfying
`0 < seaIceErrorNorm`. -/
theorem exists_nontrivial_seaIce_plant_and_observer
    {Di β lam ε Hbar M : ℝ} (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam)
    (hε : 0 < ε) (hHbar : 0 < Hbar) (hM : 0 < M) :
    ∃ c₀ > 0, ∀ c > c₀,
      ∃ (Ibar₀ κi Tm2 q : ℝ) (Fw H Ts_surf Hhat : ℝ → ℝ)
        (Ti Ti_x Ti_xx Ti_t That That_x That_xx That_t : ℝ → ℝ → ℝ),
        0 < Ibar₀ ∧ 0 < κi ∧ 0 < q ∧ (∀ t ≥ 0, 0 < Fw t) ∧
        IsBoundedIceThickness Hbar H ∧ IsBoundedIceVelocity M H ∧
        IsSeaIceSimplifiedPlant Di β Ibar₀ κi Tm2 q Fw H Ti Ti_x Ti_xx Ti_t ∧
        IsSeaIceObserver Di β lam c ε Ibar₀ κi Tm2 q
          (fun t ↦ seaIceGainP4 Di β lam c ε (H t)) Fw H Ts_surf Hhat
          That That_x That_xx That_t ∧
        (∀ t > 0, Ts_surf t = Ti 0 t) ∧
        0 < seaIceErrorNorm H (fun x t ↦ Ti x t - That x t) (fun t ↦ H t - Hhat t) 0 := by
  obtain ⟨c₀, hc₀, hex⟩ := exists_eigenmode_seaIceErrorSystem hDi hβ hlam hε hHbar hM
    (-(lam ^ 2 * (Hbar / 2) ^ 2) / (16 * Di))
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨H, Ttilde, Ttilde_x, Ttilde_xx, Ttilde_t, Htilde, hH, hdH, hsys0, hHeq, hpos⟩ :=
    hex c hc
  have hsys : IsSeaIceErrorSystem Di β lam c ε (fun t ↦ seaIceGainP4 Di β lam c ε (H t))
      H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde :=
    (show (fun _ : ℝ ↦ seaIceGainP4Exact Di β lam c ε (Hbar / 2) +
        -(lam ^ 2 * (Hbar / 2) ^ 2) / (16 * Di)) = fun t ↦ seaIceGainP4 Di β lam c ε (H t) from
      funext fun t ↦ by rw [hHeq t, ← seaIceGainP4_sub_exact Di β lam c ε (Hbar / 2)]; ring) ▸
      hsys0
  obtain ⟨_, hH_bd⟩ := isBoundedIceThickness_iff.mp hH
  obtain ⟨_, hH_cont, _, hdH_bd⟩ := isBoundedIceVelocity_iff.mp hdH
  let H₀ : ℝ := Hbar / 2
  let Fw : ℝ → ℝ := fun _ ↦ β * ((1 / Di) * Real.exp (-H₀))
  let Ti : ℝ → ℝ → ℝ := fun x _ ↦ (1 / Di) * (Real.exp (-H₀) - Real.exp (-x))
  let Ti_x : ℝ → ℝ → ℝ := fun x _ ↦ (1 / Di) * Real.exp (-x)
  let Ti_xx : ℝ → ℝ → ℝ := fun x _ ↦ -(1 / Di) * Real.exp (-x)
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.1)) :=
    Real.continuous_exp.comp continuous_fst.neg
  have hplant : IsSeaIceSimplifiedPlant Di β 1 1 0 1 Fw H Ti Ti_x Ti_xx (fun _ _ ↦ 0) :=
    { H_pos := fun t ht ↦ (hH_bd t ht).1, H_cont := hH_cont,
      H_diff := fun t ht ↦ (hdH_bd t ht).1,
      Ti_cont := (continuous_const.mul (continuous_const.sub hexp_c)).continuousOn,
      Ti_x_cont := (continuous_const.mul hexp_c).continuousOn,
      Ti_xx_cont := (continuous_const.mul hexp_c).continuousOn,
      Ti_t_cont := continuousOn_const,
      has_Ti_x := fun _ _ x _ ↦ (((hasDerivAt_neg x).exp.const_sub
        (Real.exp (-H₀))).const_mul (1 / Di)).congr_deriv (by ring),
      has_Ti_xx := fun _ _ x _ ↦
        (((hasDerivAt_neg x).exp).const_mul (1 / Di)).congr_deriv (by ring),
      has_Ti_t := fun t _ x _ ↦ hasDerivAt_const t (Ti x 0),
      ice_pde := fun _ _ x _ ↦ by dsimp only [Ti_xx]; field_simp [hDi.ne']; ring,
      bottom_bc := fun t _ ↦ by simp [Ti, hHeq t, H₀],
      ice_ode := fun t _ ↦ by
        rw [show H = fun _ ↦ H₀ from funext hHeq]
        exact (hasDerivAt_const t H₀).congr_deriv (by simp [Ti_x, Fw, H₀]) }
  let That : ℝ → ℝ → ℝ := fun x t ↦ Ti x t + Ttilde x t
  let That_x : ℝ → ℝ → ℝ := fun x t ↦ Ti_x x t + Ttilde_x x t
  let That_xx : ℝ → ℝ → ℝ := fun x t ↦ Ti_xx x t + Ttilde_xx x t
  let That_t : ℝ → ℝ → ℝ := fun x t ↦ Ttilde_t x t
  let Hhat : ℝ → ℝ := fun t ↦ H t - Htilde t
  have hobs : IsSeaIceObserver Di β lam c ε 1 1 0 1
      (fun t ↦ seaIceGainP4 Di β lam c ε (H t)) Fw H (fun t ↦ Ti 0 t) Hhat
      That That_x That_xx That_t :=
    { That_cont := hplant.Ti_cont.add hsys.Ttilde_cont,
      That_x_cont := hplant.Ti_x_cont.add hsys.Ttilde_x_cont,
      That_xx_cont := hplant.Ti_xx_cont.add hsys.Ttilde_xx_cont,
      That_t_cont := hsys.Ttilde_t_cont, Hhat_cont := hplant.H_cont.sub hsys.Htilde_cont,
      has_That_x := fun t ht x hx ↦ (hplant.has_Ti_x t ht x hx).add (hsys.has_Ttilde_x t ht x hx),
      has_That_xx := fun t ht x hx ↦
        (hplant.has_Ti_xx t ht x hx).add (hsys.has_Ttilde_xx t ht x hx),
      has_That_t := fun t ht x hx ↦ by
        simpa only [That] using (hsys.has_Ttilde_t t ht x hx).const_add (Ti x t),
      obs_pde := fun t ht x hx ↦ by
        have hp := hplant.ice_pde t ht x hx; have he := hsys.error_pde t ht x hx
        dsimp only [That_t, That_xx, Hhat]; linarith,
      obs_bc_top := fun t ht ↦ by simp [That, seaIceGainP2_def, hsys.error_bc_top t ht],
      obs_bc_bottom := fun t ht ↦ by
        simp [That, Hhat, hplant.bottom_bc t ht, hsys.error_bc_bottom t ht],
      obs_ode := fun t ht ↦ ((hplant.ice_ode t ht).sub (hsys.error_ode t ht)).congr_deriv
        (by dsimp only [Hhat, That_x]; ring) }
  exact ⟨1, 1, 0, 1, Fw, H, fun t ↦ Ti 0 t, Hhat, Ti, Ti_x, Ti_xx, fun _ _ ↦ 0,
    That, That_x, That_xx, That_t, one_pos, one_pos, one_pos,
    fun _ _ ↦ mul_pos hβ (mul_pos (one_div_pos.mpr hDi) (Real.exp_pos _)),
    hH, hdH, hplant, hobs, fun _ _ ↦ rfl, by simpa [seaIceErrorNorm_def, That, Hhat] using hpos⟩

end Papers.arxiv_2111_11617

end

end
