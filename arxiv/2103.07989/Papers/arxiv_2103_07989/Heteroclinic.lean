module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2103_07989.EnvelopeODE
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue
/-!
# Unstable Heteroclinic Orbit, Focus Peak, and Preisach Lifting

Unstable heteroclinic orbit `Γ₀` of `envelopeSIRField` from `E_* = (0, 1)` to `E₀`, uniqueness
up to shift, perturbed `O_ε = (ε, 1 - ε)` trajectories `Γ_ε` and graphs `γ_ε`, focus peak
`M₀ = (I^0_M, S^0_M)` with `sSup (Set.range (Γ₀ ·).1) = I^0_M`, `M_ε → M₀`, and lifting to
`IsPreisachSIRSolutionOn` (§3.5 & Appendix 6.4 of `arXiv:2103.07989v1`).

## Formalization notes
- In §3.5 line 670, `Γ₀` is a Preisach trajectory on `(-∞, t^0_M]` (Appendix 6.4 lines 1187–1194)
  and on `ℝ` when `I^0_Γ` is nondecreasing, whereas post-peak decrease activates hysteretic
  memory `R₀(t) < R̂⁰(I(t))` (`heteroclinicOrbit_postPeak_hysteresis_gap`).
-/
public section
open Filter MeasureTheory Metric Set Topology
open scoped NNReal
namespace Papers.arxiv_2103_07989
local notation3 "envR̂" => upperEnvelopeR0
local notation3 "envF" => envelopeSIRField
local notation3 "clF" => clampedEnvelopeSIRField
local notation3 "lipCl" => lipschitzWith_clampedEnvelopeSIRField
local notation3 "endEq" => endemicContinuumEq
/-! ### 1. Two-Sided Envelope Solutions and Phase-Plane Contraction Near `E_* = (0, 1)` -/
/-- Two-sided global trajectory `Γ : ℝ → ℝ × ℝ` of `envelopeSIRField Rnat Rint ρ q` on `ℝ`. -/
def IsTwoSidedEnvelopeSol (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (Γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt Γ (envelopeSIRField Rnat Rint ρ q (Γ t)) t
theorem isTwoSidedEnvelopeSol_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (Γ : ℝ → ℝ × ℝ) :
    IsTwoSidedEnvelopeSol Rnat Rint ρ q Γ = ∀ t : ℝ, HasDerivAt Γ (envelopeSIRField Rnat Rint ρ
    q (Γ t)) t := by rfl
@[simp, grind =] theorem isTwoSidedEnvelopeSol_iff {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ} {Γ : ℝ → ℝ
    × ℝ} : IsTwoSidedEnvelopeSol Rnat Rint ρ q Γ ↔ ∀ t : ℝ, HasDerivAt Γ (envelopeSIRField Rnat
    Rint ρ q (Γ t)) t := Iff.rfl
/-- Canonical susceptible threshold `s₀ = (1 + 1 / Rint) / 2` (`\label{bb1}`). -/
noncomputable def heteroclinicS0 (Rint : ℝ) : ℝ := (1 + 1 / Rint) / 2
theorem heteroclinicS0_def (Rint : ℝ) : heteroclinicS0 Rint = (1 + 1 / Rint) / 2 := by rfl
local notation3 "hS0" => heteroclinicS0
/-- Canonical neighborhood width `ε₀ = (1 - s₀) / 2` near `E_* = (0, 1)`. -/
noncomputable def heteroclinicEps0 (Rint : ℝ) : ℝ := (1 - heteroclinicS0 Rint) / 2
theorem heteroclinicEps0_def (Rint : ℝ) : heteroclinicEps0 Rint = (1 - heteroclinicS0 Rint) / 2 :=
  by rfl
local notation3 "hE0" => heteroclinicEps0
/-- Canonical infection cross-section `i₀ > 0` satisfying `\label{bb2}` and `\label{bb3}`. -/
noncomputable def heteroclinicI0 (Rnat Rint ρ : ℝ) : ℝ := let s₀ := heteroclinicS0 Rint
  let ε₀ := heteroclinicEps0 Rint
  min ((1 - 1 / (Rint * s₀)) * (1 - s₀ - ε₀) / 2) ((Rint * s₀ - 1) * ρ / (2 * Rnat))
theorem heteroclinicI0_def (Rnat Rint ρ : ℝ) : heteroclinicI0 Rnat Rint ρ = let s₀ := hS0 Rint
    let ε₀ := hE0 Rint; min ((1 - 1 / (Rint * s₀)) * (1 - s₀ - ε₀) / 2)
      ((Rint * s₀ - 1) * ρ / (2 * Rnat)) := by rfl
local notation3 "hI0" => heteroclinicI0
/-- Parameter bounds `\label{bb1}`, `\label{bb2}`, and `\label{bb3}` for `s₀, ε₀, i₀`. -/
theorem heteroclinicParams_bounds {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 <
    ρ) : 1 / Rint < heteroclinicS0 Rint ∧ heteroclinicS0 Rint < 1 ∧ 1 < Rint * heteroclinicS0 Rint ∧
    0 < heteroclinicEps0 Rint ∧ heteroclinicS0 Rint + heteroclinicEps0 Rint < 1 ∧ 0 < heteroclinicI0
    Rnat Rint ρ ∧ heteroclinicI0 Rnat Rint ρ < (1 - 1 / (Rint * heteroclinicS0 Rint)) * (1 -
    heteroclinicS0 Rint - heteroclinicEps0 Rint) ∧ (1 + 1 / (Rint * heteroclinicS0 Rint - 1)) *
    heteroclinicI0 Rnat Rint ρ ≤ (1 - heteroclinicS0 Rint) / 4 ∧ heteroclinicI0 Rnat Rint ρ < (Rint
    * heteroclinicS0 Rint - 1) * ρ / Rnat := by
  set s₀ := hS0 Rint; set ε₀ := hE0 Rint; set u := Rint * s₀
  have hr : 1 / Rint < 1 := (div_lt_one (by linarith)).mpr hRint
  have hs0 : s₀ = (1 + 1 / Rint) / 2 := rfl; have hε0 : ε₀ = (1 - s₀) / 2 := rfl
  have hu : u = (Rint + 1) / 2 := by dsimp [u, s₀]; rw [heteroclinicS0_def]; field_simp
  set a := (1 - 1 / u) * (1 - s₀ - ε₀) / 2; set b := (u - 1) * ρ / (2 * Rnat)
  have ha : 0 < a := div_pos (mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
    (by linarith)) two_pos
  have hb : 0 < b := div_pos (mul_pos (by linarith) hρ) (by linarith)
  have hu1 : 0 < u - 1 := by linarith
  have hκ_nn : 0 ≤ 1 + 1 / (u - 1) := by positivity
  have ha2 : (1 - 1 / u) * (1 - s₀ - ε₀) = 2 * a := by dsimp [a]; ring
  have hb2 : (u - 1) * ρ / Rnat = 2 * b := by dsimp [b]; ring
  have hκ_eq : (1 + 1 / (u - 1)) * a = (1 - s₀) / 4 := by
    dsimp [a]; rw [show 1 - s₀ - ε₀ = (1 - s₀) / 2 by linarith]
    field_simp [(by linarith : u - 1 ≠ 0), (by linarith : u ≠ 0)]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, lt_min ha hb,
    (min_le_left a b).trans_lt (by rw [ha2]; linarith),
    (mul_le_mul_of_nonneg_left (min_le_left a b) hκ_nn).trans_eq hκ_eq,
    (min_le_right a b).trans_lt (by rw [hb2]; linarith)⟩
local notation3 "hPb" => heteroclinicParams_bounds
/-- Scalar phase-plane slope `g(I, S) = (-R̂⁰(I) S I + (1 - S) ρ) / (I (R̂⁰(I) S - 1))`. -/
noncomputable def envelopePhaseSlope (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (I S : ℝ) : ℝ :=
  (-upperEnvelopeR0 Rnat Rint q I * S * I + (1 - S) * ρ) / (I * (upperEnvelopeR0 Rnat Rint q I * S
    - 1))
theorem envelopePhaseSlope_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (I S : ℝ) : envelopePhaseSlope Rnat
    Rint ρ q I S = (-upperEnvelopeR0 Rnat Rint q I * S * I + (1 - S) * ρ) / (I * (upperEnvelopeR0
    Rnat Rint q I * S - 1)) := by rfl
local notation3 "epS" => envelopePhaseSlope
/-- Exact algebraic phase-plane difference identity on `dS / dI` (`Appendix 6.4`, line 1273). -/
theorem envelopePhaseSlope_sub_eq (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) {I S₁ S₂ : ℝ} (hI : I ≠ 0)
    (hS₁ : upperEnvelopeR0 Rnat Rint q I * S₁ - 1 ≠ 0) (hS₂ : upperEnvelopeR0 Rnat Rint q I * S₂ - 1
    ≠ 0) : envelopePhaseSlope Rnat Rint ρ q I S₁ - envelopePhaseSlope Rnat Rint ρ q I S₂ = -((ρ *
    (upperEnvelopeR0 Rnat Rint q I - 1) - upperEnvelopeR0 Rnat Rint q I * I) / (I * (upperEnvelopeR0
    Rnat Rint q I * S₁ - 1) * (upperEnvelopeR0 Rnat Rint q I * S₂ - 1))) * (S₁ - S₂) := by
  rw [envelopePhaseSlope_def, envelopePhaseSlope_def]; field_simp [hI, hS₁, hS₂]; ring
/-- On `(0, i₀]` with `S₁, S₂ ≥ s₀`, the contraction factor is positive by `\label{bb3}`. -/
theorem envelopePhaseSlope_contraction_pos {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {I S₁ S₂ : ℝ} (hI : I ∈ Ioc 0
    (heteroclinicI0 Rnat Rint ρ)) (hS₁ : heteroclinicS0 Rint ≤ S₁) (hS₂ : heteroclinicS0 Rint ≤
    S₂) : 0 < (ρ * (upperEnvelopeR0 Rnat Rint q I - 1) - upperEnvelopeR0 Rnat Rint q I * I) / (I *
    (upperEnvelopeR0 Rnat Rint q I * S₁ - 1) * (upperEnvelopeR0 Rnat Rint q I * S₂ - 1)) := by
  obtain ⟨hs0l, _, _, _, _, _, _, _, hi0⟩ := hPb hRint hR hρ
  have hRb := envelopeR0_bounds hR.le hq I; set R := envR̂ Rnat Rint q I
  have hs0p : 0 < hS0 Rint := (div_pos zero_lt_one (by linarith)).trans hs0l
  have hRI : R * I < (Rint * hS0 Rint - 1) * ρ := (mul_le_mul hRb.2.2 hI.2 hI.1.le
    (by linarith)).trans_lt (by linarith [(lt_div_iff₀ (by linarith : 0 < Rnat)).mp hi0])
  have h1 : (Rint * hS0 Rint - 1) * ρ ≤ (R - 1) * ρ :=
    mul_le_mul_of_nonneg_right (by nlinarith [hRb.1, hRb.2.1]) hρ.le
  exact div_pos (by linarith [mul_comm ρ (R - 1)])
    (mul_pos (mul_pos hI.1 (by nlinarith [hRb.1, hRb.2.1])) (by nlinarith [hRb.1, hRb.2.1]))
section PrivateAux
variable {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
private noncomputable def cFlow (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :=
  TauCeti.flowOfLipschitz (clF Rnat Rint ρ q) (lipCl Rnat Rint ρ hq)
private lemma clampEq {p : ℝ × ℝ} (hp : p ∈ sirSimplex) : clF Rnat Rint ρ q p = envF Rnat Rint ρ q
    p := clampedEnvelopeSIRField_eq_of_mem_sirSimplex Rnat Rint ρ q hp
private lemma envR0_pos (hRint : 0 < Rint) (hR : Rint ≤ Rnat) (hq : IsPreisachDensity q) (I : ℝ) :
    0 < envR̂ Rnat Rint q I := by linarith [envelopeR0_bounds hR hq I]
private lemma envRS_sub_pos (hRint : 0 < Rint) (hR : Rint ≤ Rnat) (hq : IsPreisachDensity q)
    {I S : ℝ} (h : 1 / envR̂ Rnat Rint q I < S) : 0 < envR̂ Rnat Rint q I * S - 1 := by
  have h0 := envR0_pos hRint hR hq I; have h1 := mul_lt_mul_of_pos_left h h0
  rwa [mul_one_div_cancel h0.ne', ← sub_pos] at h1
private lemma one_div_envR0_lt (hRint : 0 < Rint) (hR : Rint ≤ Rnat) (hq : IsPreisachDensity q)
    {I S : ℝ} (h : 1 / Rint < S) : 1 / envR̂ Rnat Rint q I < S :=
  (one_div_le_one_div_of_le hRint ((envelopeR0_bounds hR hq I).1.trans
    (envelopeR0_bounds hR hq I).2.1)).trans_lt h
private lemma cFlow_fwd (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : IsPreisachDensity q) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ sirSimplex) :
    ODE.IsGlobalForwardODESol (envF Rnat Rint ρ q) sirSimplex p₀ (cFlow Rnat Rint ρ hq · p₀) := by
  obtain ⟨x, hx, _⟩ := existsUnique_globalForwardODESol_envelopeSIRField_sirSimplex
    hRint hR hρ0 hρ1 hq hp₀
  refine hx.congr fun t ht ↦ ?_
  have h1 := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn (γ := x) (s := Icc 0 t)
    (lipCl Rnat Rint ρ hq) (fun s hs ↦ by
      change HasDerivWithinAt x (clF Rnat Rint ρ q (x s)) (Icc 0 t) s
      rw [clampEq (hx.mem_domain hs.1)]; exact (hx.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self)
    (by rw [uIcc_of_le ht])
  rw [hx.apply_zero] at h1; exact h1.symm
private lemma eq_cFlow (hq : IsPreisachDensity q) {Γ : ℝ → ℝ × ℝ} (hsol : IsTwoSidedEnvelopeSol
    Rnat Rint ρ q Γ) (hmem : ∀ t, Γ t ∈ sirSimplex) (t : ℝ) : Γ t = cFlow Rnat Rint ρ hq t
    (Γ 0) := TauCeti.eq_flowOfLipschitz (lipCl Rnat Rint ρ hq)
  (fun s ↦ by rw [clampEq (hmem s)]; exact hsol s) t
private lemma exists_first_ge_Icc {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a < c) (hb : c ≤ g b) :
    ∃ τ ∈ Ioc a b, g τ = c ∧ ∀ s ∈ Ico a τ, g s < c := by
  let τ := sInf {s ∈ Icc a b | c ≤ g s}
  have hm : τ ∈ {s ∈ Icc a b | c ≤ g s} := (hg.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici).csInf_mem ⟨b, ⟨hab, le_rfl⟩, hb⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hgt : a < τ := lt_of_le_of_ne hm.1.1 fun h ↦ by linarith [h ▸ hm.2]
  have hlt : ∀ s ∈ Ico a τ, g s < c := fun s hs ↦ by_contra fun hn ↦ not_le_of_gt hs.2
    (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hm.1.2⟩, not_lt.mp hn⟩)
  have : (𝓝[Ico a τ] τ).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hgt]; infer_instance
  exact ⟨τ, ⟨hgt, hm.1.2⟩, le_antisymm (le_of_tendsto ((hg τ hm.1).mono fun s (hs : s ∈ Ico a τ) ↦
    ⟨hs.1, hs.2.le.trans hm.1.2⟩) (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le))
    hm.2, hlt⟩
private lemma sInf_first_le_eq {P : ℝ → Prop} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hP1 : P t₁)
    (hlt : ∀ s ∈ Ico 0 t₁, ¬ P s) : sInf {t : ℝ | 0 ≤ t ∧ P t} = t₁ :=
  le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht₁, hP1⟩)
    (le_csInf ⟨t₁, ht₁, hP1⟩ fun s hs ↦ by_contra fun h ↦ hlt s ⟨hs.1, not_le.mp h⟩ hs.2)
private lemma hdw1 {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt g v S t) :
    HasDerivWithinAt (fun s ↦ (g s).1) v.1 S t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
private lemma hdw2 {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt g v S t) :
    HasDerivWithinAt (fun s ↦ (g s).2) v.2 S t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
private lemma hd1 {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun s ↦ (g s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
private lemma hd2 {g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun s ↦ (g s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
private lemma shift_sol {Γ : ℝ → ℝ × ℝ} (hsol : IsTwoSidedEnvelopeSol Rnat Rint ρ q Γ) (t₀ u : ℝ) :
    HasDerivAt (fun s ↦ Γ (t₀ + s)) (envF Rnat Rint ρ q (Γ (t₀ + u))) u := by
  simpa [Function.comp_def] using (hsol (t₀ + u)).scomp u ((hasDerivAt_id u).const_add t₀)
private lemma strictMono_I_above (hRint : 0 < Rint) (hR : Rint ≤ Rnat) (hq : IsPreisachDensity q)
    {x : ℝ → ℝ × ℝ} {S : Set ℝ} (hconv : Convex ℝ S) (hc : ContinuousOn (fun s ↦ (x s).1) S)
    (hd : ∀ s ∈ S, HasDerivWithinAt x (envF Rnat Rint ρ q (x s)) S s) (hI : ∀ s ∈ interior S, 0 <
    (x s).1) (hab : ∀ s ∈ interior S, 1 / envR̂ Rnat Rint q (x s).1 < (x s).2) :
    StrictMonoOn (fun s ↦ (x s).1) S := strictMonoOn_of_hasDerivWithinAt_pos hconv hc
  (fun s hs ↦ hdw1 ((hd s (interior_subset hs)).mono interior_subset)) fun s hs ↦ by
    have := envRS_sub_pos hRint hR hq (hab s hs); rw [envelopeSIRField_fst]; nlinarith [hI s hs]
private lemma env_early_i0 (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hq : IsPreisachDensity q) {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol (envF Rnat Rint ρ q)
    sirSimplex (x 0) x) (hI0p : 0 < (x 0).1) (hI0l : (x 0).1 ≤ hI0 Rnat Rint ρ) (hS0l : 1 - (x 0).2
    < hE0 Rint) : ∃ t' ≥ 0, (x t').1 = hI0 Rnat Rint ρ ∧ (∀ t ∈ Ico 0 t', (x t).1 < hI0 Rnat Rint
    ρ) ∧ StrictMonoOn (fun t ↦ (x t).1) (Icc 0 t') ∧ (∀ t ∈ Icc 0 t', hS0 Rint < (x t).2) ∧
    (∀ t ∈ Icc 0 t', (x 0).2 + (1 + 1 / (Rint * hS0 Rint - 1)) * (x 0).1 ≤ (x t).2 + (1 + 1 /
    (Rint * hS0 Rint - 1)) * (x t).1) ∧ (∀ t ∈ Icc 0 t', hI0 Rnat Rint ρ * Real.exp (max (Rnat - 1)
    1 * (t - t')) ≤ (x t).1 ∧ (x t).1 ≤ hI0 Rnat Rint ρ * Real.exp ((Rint * hS0 Rint - 1) * (t -
    t'))) := by
  obtain ⟨hs0l, _, _, _, _, hi0p, _, hkbd, _⟩ := hPb hRint hR hρ
  set s₀ := hS0 Rint; set i₀ := hI0 Rnat Rint ρ; set κ := 1 + 1 / (Rint * s₀ - 1)
  set M := max (Rnat - 1) 1; have hRs : 0 < Rint * s₀ - 1 := by linarith
  have hκ : 0 < κ := add_pos zero_lt_one (div_pos zero_lt_one hRs)
  have hS0' : 1 - (x 0).2 < (1 - s₀) / 2 := by rwa [heteroclinicEps0_def] at hS0l
  have hxo := isPositivelyInvariant_envelopeSIRField_openPosQuadrant (by linarith) hR.le hρ.le hq x
    (hx.mono_domain (subset_univ _))
    ⟨hI0p, by linarith [div_pos zero_lt_one (by linarith : 0 < Rint)]⟩
  have hbar (T : ℝ) (hT : 0 ≤ T) (hson : ∀ t ∈ Icc 0 T, s₀ ≤ (x t).2) :
      (∀ t ∈ Icc 0 T, (x 0).2 + κ * (x 0).1 ≤ (x t).2 + κ * (x t).1) ∧
      (∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → (x a).1 * Real.exp ((Rint * s₀ - 1) * (b - a))
        ≤ (x b).1 ∧ (x b).1 ≤ (x a).1 * Real.exp (M * (b - a))) := by
    have hl := hx.restrict_Icc hT; have hcx := continuous_fst.comp_continuousOn hl.continuousOn
    have hd (u) (hu : 0 ≤ u) := (hx.hasDerivWithinAt hu).mono (Ici_subset_Ici.mpr hu)
    have hId (t) (ht : t ∈ Icc 0 T) : (Rint * s₀ - 1) * (x t).1 ≤ (envF Rnat Rint ρ q (x t)).1 ∧
        (envF Rnat Rint ρ q (x t)).1 ≤ M * (x t).1 := by
      have hRb := envelopeR0_bounds hR.le hq (x t).1
      have hxs := mem_sirSimplex_iff.mp (hx.mem_domain ht.1)
      have hlo := mul_le_mul (hRb.1.trans hRb.2.1) (hson t ht)
        ((div_pos zero_lt_one (by linarith : 0 < Rint)).trans hs0l).le (by linarith)
      have hhi : envR̂ Rnat Rint q (x t).1 * (x t).2 ≤ Rnat := ((mul_le_mul_of_nonneg_left
        (by linarith [hxs.1, hxs.2.2]) (by linarith)).trans_eq (mul_one _)).trans hRb.2.2
      rw [envelopeSIRField_fst]
      exact ⟨by nlinarith [hxs.1], by nlinarith [hxs.1, le_max_left (Rnat - 1) 1]⟩
    refine ⟨fun t ht ↦ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      ((continuous_snd.comp_continuousOn hl.continuousOn).add (continuousOn_const.mul hcx))
      (fun u hu ↦ (hdw2 ((hl.hasDerivWithinAt (interior_subset hu)).mono interior_subset)).add
        ((hdw1 ((hl.hasDerivWithinAt (interior_subset hu)).mono interior_subset)).const_mul κ))
      (fun u hu ↦ by
        have hxu := mem_sirSimplex_iff.mp (hx.mem_domain (interior_subset hu).1)
        have h1S : 0 ≤ (1 - (x u).2) * ρ := mul_nonneg (by linarith [hxu.1, hxu.2.2]) hρ.le
        have hdv : (x u).1 ≤ (envF Rnat Rint ρ q (x u)).1 / (Rint * s₀ - 1) :=
          (le_div_iff₀ hRs).mpr (by linarith [(hId u (interior_subset hu)).1])
        have hid : (envF Rnat Rint ρ q (x u)).2 + κ * (envF Rnat Rint ρ q (x u)).1 =
            (1 - (x u).2) * ρ - (x u).1 + (envF Rnat Rint ρ q (x u)).1 / (Rint * s₀ - 1) := by
          dsimp [κ]; rw [envelopeSIRField_fst, envelopeSIRField_snd]; ring
        change 0 ≤ _; linarith) ⟨le_rfl, hT⟩ ht ht.1, fun a b ha hb hab ↦ ?_⟩
    have hsub : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    have hlo := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(Rint * s₀ - 1))
      (hcx.mono hsub).neg (fun s hs ↦ (hdw1 (hd s (ha.1.trans hs.1))).neg) (fun s hs ↦ by
        have hI := (hId s (hsub (Ico_subset_Icc_self hs))).1
        change -(envF Rnat Rint ρ q (x s)).1 ≤ -(-(Rint * s₀ - 1)) * -(x s).1; linarith)
      ⟨hab, le_rfl⟩
    have hhi := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -M) (hcx.mono hsub)
      (fun s hs ↦ hdw1 (hd s (ha.1.trans hs.1))) (fun s hs ↦ by
        have hI := (hId s (hsub (Ico_subset_Icc_self hs))).2
        change (envF Rnat Rint ρ q (x s)).1 ≤ -(-M) * (x s).1; linarith) ⟨hab, le_rfl⟩
    rw [neg_mul, neg_neg] at hlo hhi
    exact ⟨by change -(x b).1 ≤ -(x a).1 * _ at hlo; linarith, hhi⟩
  have hstay : ∀ T ≥ 0, (∀ t ∈ Icc 0 T, (x t).1 ≤ i₀) → ∀ t ∈ Icc 0 T, s₀ < (x t).2 := by
    intro T _ hIl t ht; by_contra hle; push Not at hle
    obtain ⟨τ, hτ, hτe, hτl⟩ := exists_first_ge_Icc (g := fun s ↦ -(x s).2) ht.1
      (continuous_snd.comp_continuousOn (hx.restrict_Icc ht.1).continuousOn).neg (by linarith)
      (neg_le_neg hle)
    have h1 := (hbar τ hτ.1.le fun s hs ↦ hs.2.eq_or_lt.elim (fun h ↦ by linarith [h ▸ hτe])
      fun h ↦ by linarith [hτl s ⟨hs.1, h⟩]).1 τ ⟨hτ.1.le, le_rfl⟩
    have h2 := (mul_le_mul_of_nonneg_left (hIl τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) hκ.le).trans hkbd
    linarith [mul_nonneg hκ.le hI0p.le]
  obtain ⟨T₁, hT₁, hT₁g⟩ : ∃ T₁ ≥ 0, i₀ ≤ (x T₁).1 := by
    let T₁ := max 0 (Real.log (i₀ / (x 0).1) / (Rint * s₀ - 1) + 1)
    by_cases hall : ∀ t ∈ Icc 0 T₁, (x t).1 ≤ i₀
    · refine ⟨T₁, le_max_left _ _, ?_⟩
      have h1 := ((hbar T₁ (le_max_left _ _) fun t ht ↦ (hstay T₁ (le_max_left _ _) hall t ht).le
        ).2 0 T₁ ⟨le_rfl, le_max_left _ _⟩ ⟨le_max_left _ _, le_rfl⟩ (le_max_left _ _)).1
      have hexp := Real.exp_lt_exp.mpr (show Real.log (i₀ / (x 0).1) < (Rint * s₀ - 1) * T₁ by
        have := mul_le_mul_of_nonneg_left
          (le_max_right 0 (Real.log (i₀ / (x 0).1) / (Rint * s₀ - 1) + 1)) hRs.le
        rw [mul_add, mul_div_cancel₀ _ hRs.ne', mul_one] at this; linarith)
      rw [Real.exp_log (div_pos hi0p hI0p)] at hexp; rw [sub_zero] at h1
      have h2 := (mul_lt_mul_of_pos_left hexp hI0p).trans_le h1
      rw [mul_div_cancel₀ _ hI0p.ne'] at h2; exact h2.le
    · push Not at hall; obtain ⟨t₂, ht₂, ht₂g⟩ := hall; exact ⟨t₂, ht₂.1, ht₂g.le⟩
  rcases hI0l.eq_or_lt with h0e | h0l
  · exact ⟨0, le_rfl, h0e, fun _ ht ↦ absurd ht.1 ht.2.not_ge,
      by rw [Icc_self]; exact strictMonoOn_singleton _,
      fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; linarith,
      fun t ht ↦ by rw [le_antisymm ht.2 ht.1], fun t ht ↦ by simp [le_antisymm ht.2 ht.1, h0e]⟩
  obtain ⟨t', ht', ht'e, ht'l⟩ := exists_first_ge_Icc hT₁
    (continuous_fst.comp_continuousOn (hx.restrict_Icc hT₁).continuousOn) h0l hT₁g
  have hson : ∀ t ∈ Icc 0 t', s₀ < (x t).2 := hstay t' ht'.1.le fun t ht ↦
    ht.2.eq_or_lt.elim (fun h ↦ h ▸ ht'e.le) fun h ↦ (ht'l t ⟨ht.1, h⟩).le
  have hst := hbar t' ht'.1.le fun t ht ↦ (hson t ht).le
  refine ⟨t', ht'.1.le, ht'e, ht'l, strictMono_I_above (by linarith) hR.le hq (convex_Icc 0 t')
    (continuous_fst.comp_continuousOn (hx.restrict_Icc ht'.1.le).continuousOn)
    (fun s hs ↦ (hx.restrict_Icc ht'.1.le).hasDerivWithinAt hs)
    (fun s hs ↦ (hxo s (interior_subset hs).1).1) (fun s hs ↦ one_div_envR0_lt (by linarith) hR.le
      hq (hs0l.trans (hson s (interior_subset hs)))), hson, hst.1, fun t ht ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hst.2 t t' ht ⟨ht'.1.le, le_rfl⟩ ht.2
  change (x t').1 = i₀ at ht'e; rw [ht'e] at hlo hhi
  exact ⟨by rwa [show M * (t' - t) = -(M * (t - t')) by ring, Real.exp_neg,
    le_mul_inv_iff₀ (Real.exp_pos _)] at hhi, by rwa [show (Rint * s₀ - 1) * (t' - t) =
      -((Rint * s₀ - 1) * (t - t')) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at hlo⟩
private lemma curveGraph_on_Icc (hRint : 0 < Rint) (hR : Rint ≤ Rnat) (hq : IsPreisachDensity q)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ × ℝ} (hxc : ContinuousOn x (Icc a b)) (hxd : ∀ t ∈ Icc a b,
    HasDerivWithinAt x (envF Rnat Rint ρ q (x t)) (Icc a b) t) (hm : StrictMonoOn (fun t ↦ (x t).1)
    (Icc a b)) :
    let τ := Function.invFunOn (fun t ↦ (x t).1) (Icc a b)
    let γ := fun u ↦ (x (τ u)).2
    (∀ t ∈ Icc a b, (x t).2 = γ (x t).1) ∧ ContinuousOn γ (Icc (x a).1 (x b).1) ∧ (∀ I ∈ Icc (x a).1
    (x b).1, τ I ∈ Icc a b ∧ (x (τ I)).1 = I) ∧ ∀ I ∈ Icc (x a).1 (x b).1, 0 < I → 1 / envR̂ Rnat
    Rint q I < γ I → HasDerivWithinAt γ (epS Rnat Rint ρ q I (γ I)) (Icc (x a).1 (x b).1) I := by
  intro τ γ; let f : ℝ → ℝ := fun t ↦ (x t).1; have hfc := continuous_fst.comp_continuousOn hxc
  have hs : SurjOn f (Icc a b) (Icc (f a) (f b)) := intermediate_value_Icc hab hfc
  have hτc : ContinuousOn τ (Icc (f a) (f b)) := continuousOn_iff_isClosed.mpr fun C hC ↦
    ⟨f '' (Icc a b ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hfc.mono inter_subset_left)).isClosed, by
      ext u; refine ⟨fun ⟨hCτ, hu⟩ ↦ ⟨⟨_, ⟨hs.mapsTo_invFunOn hu, hCτ⟩,
        hs.rightInvOn_invFunOn hu⟩, hu⟩, fun ⟨⟨t, ⟨ht, htC⟩, htu⟩, hu⟩ ↦ ⟨?_, hu⟩⟩
      rw [← htu]; dsimp only [τ, f]; rwa [mem_preimage, hm.injOn.leftInvOn_invFunOn ht]⟩
  refine ⟨fun t ht ↦ by dsimp [γ, τ]; rw [hm.injOn.leftInvOn_invFunOn ht],
    (continuous_snd.comp_continuousOn hxc).comp hτc hs.mapsTo_invFunOn,
    fun I hI ↦ ⟨hs.mapsTo_invFunOn hI, hs.rightInvOn_invFunOn hI⟩, fun I hI hIp habove ↦ ?_⟩
  have htI := hs.mapsTo_invFunOn hI; have hr : (x (τ I)).1 = I := hs.rightInvOn_invFunOn hI
  have hRS := envRS_sub_pos hRint hR hq (by simpa [γ] using habove)
  have hf' : 0 < (envF Rnat Rint ρ q (x (τ I))).1 := by rw [envelopeSIRField_fst, hr]; nlinarith
  have hτd : HasDerivWithinAt τ (envF Rnat Rint ρ q (x (τ I))).1⁻¹ (Icc (x a).1 (x b).1) I := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    exact (((hasDerivWithinAt_iff_tendsto_slope.mp (hdw1 (hxd (τ I) htI))).comp
      (tendsto_nhdsWithin_iff.mpr ⟨((hτc I hI).mono sdiff_subset).tendsto,
        eventually_nhdsWithin_of_forall fun v hv ↦ ⟨hs.mapsTo_invFunOn hv.1,
          fun (heq : τ v = τ I) ↦ hv.2 (mem_singleton_iff.mpr (by
            rw [← hs.rightInvOn_invFunOn hv.1, ← hr]; exact congrArg f heq))⟩⟩)).inv₀
      hf'.ne').congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
        simp only [Function.comp_apply, slope_def_field, inv_div]; change _ = (τ v - τ I) / (v - I)
        rw [show (x (τ v)).1 = v from hs.rightInvOn_invFunOn hv.1, hr])
  refine ((hdw2 (hxd (τ I) htI)).scomp I hτd hs.mapsTo_invFunOn).congr_deriv ?_
  simp only [smul_eq_mul, envelopeSIRField_fst, envelopeSIRField_snd, envelopePhaseSlope_def, hr]
  dsimp only [γ, f, τ]; field_simp [hIp.ne', hRS.ne']; ring
private lemma phaseGraph_diff_antitoneOn (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hq : IsPreisachDensity q) {a b : ℝ} (ha : 0 < a) (hb : b ≤ hI0 Rnat Rint ρ) {γ₁ γ₂ : ℝ → ℝ}
    (hs₁ : ∀ I ∈ Icc a b, hS0 Rint ≤ γ₁ I) (hs₂ : ∀ I ∈ Icc a b, hS0 Rint ≤ γ₂ I)
    (hd₁ : ∀ I ∈ Icc a b, HasDerivWithinAt γ₁ (epS Rnat Rint ρ q I (γ₁ I)) (Icc a b) I)
    (hd₂ : ∀ I ∈ Icc a b, HasDerivWithinAt γ₂ (epS Rnat Rint ρ q I (γ₂ I)) (Icc a b) I) :
    AntitoneOn (fun I ↦ |γ₁ I - γ₂ I|) (Icc a b) := by
  have hsq : AntitoneOn (fun I ↦ (γ₁ I - γ₂ I) ^ 2) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun x hx ↦ ((hd₁ x hx).continuousWithinAt.sub (hd₂ x hx).continuousWithinAt).pow 2)
      (fun I hI ↦ (((((hd₁ I (interior_subset hI)).sub (hd₂ I (interior_subset hI))).pow 2).mono
        interior_subset).congr_deriv (by change (2 : ℝ) * (γ₁ I - γ₂ I) ^ (2 - 1) * _ = 2 *
          (γ₁ I - γ₂ I) * (epS Rnat Rint ρ q I (γ₁ I) - epS Rnat Rint ρ q I (γ₂ I)); ring)))
      fun I hI ↦ by
      have hIab := interior_subset hI; have hIoc : I ∈ Ioc 0 (hI0 Rnat Rint ρ) :=
        ⟨ha.trans_le hIab.1, hIab.2.trans hb⟩
      have hp := hPb hRint hR hρ; have hRlo := (envelopeR0_bounds hR.le hq I).1.trans
        (envelopeR0_bounds hR.le hq I).2.1
      have hs0p : 0 < hS0 Rint := (div_pos zero_lt_one (by linarith)).trans hp.1
      have hd1 : 0 < envR̂ Rnat Rint q I * γ₁ I - 1 := by nlinarith [hp.2.2.1, hs₁ I hIab]
      have hd2 : 0 < envR̂ Rnat Rint q I * γ₂ I - 1 := by nlinarith [hp.2.2.1, hs₂ I hIab]
      rw [envelopePhaseSlope_sub_eq Rnat Rint ρ q hIoc.1.ne' hd1.ne' hd2.ne']
      nlinarith [envelopePhaseSlope_contraction_pos hRint hR hρ hq hIoc (hs₁ I hIab) (hs₂ I hIab),
        sq_nonneg (γ₁ I - γ₂ I)]
  exact fun u hu v hv huv ↦ by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hsq hu hv huv)
end PrivateAux
/-- Perturbed forward trajectory `x_ε` of `clampedEnvelopeSIRField` from `O_ε = (ε, 1 - ε)`. -/
noncomputable def perturbedTrajectory (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε t : ℝ) : ℝ × ℝ := cFlow Rnat Rint ρ hq t (ε, 1 - ε)
theorem perturbedTrajectory_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (ε t
    : ℝ) : perturbedTrajectory Rnat Rint ρ hq ε t = TauCeti.flowOfLipschitz (clampedEnvelopeSIRField
    Rnat Rint ρ q) (lipschitzWith_clampedEnvelopeSIRField Rnat Rint ρ hq) t (ε, 1 - ε) := by rfl
@[simp, grind =] theorem perturbedTrajectory_zero (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq :
    IsPreisachDensity q) (ε : ℝ) : perturbedTrajectory Rnat Rint ρ hq ε 0 = (ε, 1 - ε) :=
  Flow.map_zero_apply _ _
local notation3 "pertX" => perturbedTrajectory
private lemma pertX_fwd {Rnat Rint ρ : ℝ} (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ODE.IsGlobalForwardODESol (envF Rnat Rint ρ q) sirSimplex (pertX Rnat Rint ρ hq ε 0)
      (pertX Rnat Rint ρ hq ε) := by
  rw [perturbedTrajectory_zero]; exact cFlow_fwd hRint hR hρ0 hρ1 hq ⟨hε0, by linarith, by linarith⟩
/-- First hitting time `t'_ε` at which `perturbedTrajectory ... ε` reaches `I = heteroclinicI0`. -/
noncomputable def perturbedCrossTime (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ heteroclinicI0 Rnat Rint ρ ≤ (perturbedTrajectory Rnat
    Rint ρ hq ε t).1}
theorem perturbedCrossTime_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε : ℝ) :
    perturbedCrossTime Rnat Rint ρ hq ε = sInf {t : ℝ | 0 ≤ t ∧ heteroclinicI0 Rnat Rint ρ ≤
    (perturbedTrajectory Rnat Rint ρ hq ε t).1} := by rfl
local notation3 "pertT" => perturbedCrossTime
/-- Initial rising phase-plane graph `γ_ε : [ε, i₀] → ℝ` of `O_ε = (ε, 1 - ε)`. -/
noncomputable def perturbedInitGraph (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε I : ℝ) : ℝ := let x := perturbedTrajectory Rnat Rint ρ hq ε
  let t' := perturbedCrossTime Rnat Rint ρ hq ε
  (x (Function.invFunOn (fun t ↦ (x t).1) (Icc 0 t') I)).2
theorem perturbedInitGraph_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε I : ℝ) :
    perturbedInitGraph Rnat Rint ρ hq ε I =
      let x := pertX Rnat Rint ρ hq ε
      let t' := pertT Rnat Rint ρ hq ε
      (x (Function.invFunOn (fun t ↦ (x t).1) (Icc 0 t') I)).2 := by rfl
local notation3 "pertG" => perturbedInitGraph
/-- Regularity and phase-plane ODE for `perturbedInitGraph` on `[ε, i₀]`. -/
theorem perturbedInitGraph_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (min (heteroclinicEps0 Rint) (heteroclinicI0 Rnat Rint ρ))) :
    let i₀ := heteroclinicI0 Rnat Rint ρ
    let s₀ := heteroclinicS0 Rint
    let κ := 1 + 1 / (Rint * s₀ - 1)
    let M := max (Rnat - 1) 1
    let x := perturbedTrajectory Rnat Rint ρ hq ε
    let t' := perturbedCrossTime Rnat Rint ρ hq ε
    let γ := perturbedInitGraph Rnat Rint ρ hq ε
    0 < t' ∧ (x t').1 = i₀ ∧ (x t').2 = γ i₀ ∧ γ ε = 1 - ε ∧
      StrictMonoOn (fun t ↦ (x t).1) (Icc 0 t') ∧
      (∀ t ∈ Icc 0 t', s₀ < (x t).2 ∧ 1 - κ * (x t).1 ≤ (x t).2 ∧ (x t).2 ≤ 1 - (x t).1 ∧
        i₀ * Real.exp (M * (t - t')) ≤ (x t).1 ∧ (x t).1 ≤ i₀ * Real.exp ((Rint * s₀ - 1) * (t -
        t'))) ∧
      ContinuousOn γ (Icc ε i₀) ∧
      (∀ I ∈ Icc ε i₀, s₀ < γ I ∧ 1 - κ * I ≤ γ I ∧ γ I ≤ 1 - I) ∧
      (∀ I ∈ Icc ε i₀, HasDerivWithinAt γ (envelopePhaseSlope Rnat Rint ρ q I (γ I)) (Icc ε i₀)
        I) := by
  intro i₀ s₀ κ M x t' γ; obtain ⟨hs0l, _⟩ := hPb hRint hR hρ
  have hε1 : ε < 1 := by
    have : hE0 Rint < 1 := by
      rw [heteroclinicEps0_def]; linarith [div_pos zero_lt_one (by linarith : 0 < Rint)]
    linarith [hε.2.trans_le (min_le_left _ _)]
  have hxs := pertX_fwd (by linarith) hR.le hρ.le hρ₁ hq hε.1.le hε1.le
  obtain ⟨t₁, ht₁0, ht₁e, ht₁l, hm, hsgt, hbar, hexp⟩ := env_early_i0 hRint hR hρ hq hxs
    (by simp [hε.1]) (by simpa using (hε.2.trans_le (min_le_right _ _)).le)
    (by simpa using hε.2.trans_le (min_le_left _ _))
  have ht'e : t' = t₁ := sInf_first_le_eq ht₁0 ht₁e.ge fun s hs ↦ not_le_of_gt (ht₁l s hs)
  rw [← ht'e] at ht₁0 ht₁e ht₁l hm hsgt hbar hexp
  have ht'p : 0 < t' := lt_of_le_of_ne ht₁0 fun h0 ↦ by
    have h0' := h0 ▸ ht₁e; simp at h0'; linarith [hε.2.trans_le (min_le_right _ _)]
  have hx0b : 1 ≤ (x 0).2 + κ * (x 0).1 := by
    simp only [x, perturbedTrajectory_zero]
    have hκ : 0 ≤ κ - 1 := by
      rw [show κ - 1 = 1 / (Rint * s₀ - 1) by dsimp [κ]; ring]
      exact div_nonneg zero_le_one (by linarith)
    nlinarith [mul_nonneg hκ hε.1.le]
  have htb : ∀ t ∈ Icc 0 t', s₀ < (x t).2 ∧ 1 - κ * (x t).1 ≤ (x t).2 ∧ (x t).2 ≤ 1 - (x t).1 ∧
      i₀ * Real.exp (M * (t - t')) ≤ (x t).1 ∧ (x t).1 ≤ i₀ * Real.exp ((Rint * s₀ - 1) * (t - t'))
      := fun t ht ↦ ⟨hsgt t ht, by linarith [hbar t ht, hx0b],
      by linarith [(mem_sirSimplex_iff.mp (hxs.mem_domain ht.1)).2.2], (hexp t ht).1, (hexp t ht).2⟩
  have hxl := hxs.restrict_Icc ht₁0
  obtain ⟨hγo, hγc, hτm, hγd⟩ := curveGraph_on_Icc (by linarith) hR.le hq ht₁0 hxl.continuousOn
    (fun s hs ↦ hxl.hasDerivWithinAt hs) hm
  have h0e : (x 0).1 = ε := by simp [x]
  rw [h0e, ht₁e] at hγc hτm hγd
  have hγb : ∀ I ∈ Icc ε i₀, s₀ < γ I ∧ 1 - κ * I ≤ γ I ∧ γ I ≤ 1 - I := fun I hI ↦ by
    obtain ⟨hmI, hr⟩ := hτm I hI; have hbd := htb _ hmI; have hτ := hγo _ hmI
    change (x _).2 = γ _ at hτ; rw [hr] at hτ hbd; rw [← hτ]; exact ⟨hbd.1, hbd.2.1, hbd.2.2.1⟩
  refine ⟨ht'p, ht₁e, by have := hγo t' ⟨ht₁0, le_rfl⟩; rwa [ht₁e] at this,
    by have h0 := (hγo 0 ⟨le_rfl, ht₁0⟩).symm; simp only [perturbedTrajectory_zero] at h0; exact h0,
    hm, htb, hγc, hγb, fun I hI ↦ hγd I hI (hε.1.trans_le hI.1)
      (one_div_envR0_lt (by linarith) hR.le hq (hs0l.trans (hγb I hI).1))⟩
/-- Phase-plane contraction for perturbed rising graphs `γ_{ε₁}` and `γ_{ε₂}` on `[ε₂, i₀]`. -/
theorem perturbedInitGraph_contraction {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ :
    0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hle : ε₁ ≤ ε₂) (hε₂ : ε₂ < min (heteroclinicEps0 Rint) (heteroclinicI0 Rnat Rint ρ)) :
    let i₀ := heteroclinicI0 Rnat Rint ρ
    let s₀ := heteroclinicS0 Rint
    let γ₁ := perturbedInitGraph Rnat Rint ρ hq ε₁
    let γ₂ := perturbedInitGraph Rnat Rint ρ hq ε₂
    AntitoneOn (fun I ↦ |γ₁ I - γ₂ I|) (Icc ε₂ i₀) ∧
      ∀ I ∈ Icc ε₂ i₀, |γ₁ I - γ₂ I| ≤ |γ₁ ε₂ - (1 - ε₂)| ∧
        |γ₁ ε₂ - (1 - ε₂)| ≤ ε₂ / (Rint * s₀ - 1) := by
  intro i₀ s₀ γ₁ γ₂; have hb := hPb hRint hR hρ
  obtain ⟨_, _, _, _, _, _, _, h1b, h1d⟩ :=
    perturbedInitGraph_spec hRint hR hρ hρ₁ hq ⟨hε₁, hle.trans_lt hε₂⟩
  obtain ⟨_, _, _, h2ε, _, _, _, h2b, h2d⟩ :=
    perturbedInitGraph_spec hRint hR hρ hρ₁ hq ⟨hε₁.trans_le hle, hε₂⟩
  have hi0 : ε₂ ≤ i₀ := (hε₂.trans_le (min_le_right _ _)).le
  have hsub : Icc ε₂ i₀ ⊆ Icc ε₁ i₀ := Icc_subset_Icc_left hle
  have hanti := phaseGraph_diff_antitoneOn hRint hR hρ hq (hε₁.trans_le hle) le_rfl
    (fun I hI ↦ (h1b I (hsub hI)).1.le) (fun I hI ↦ (h2b I hI).1.le)
    (fun I hI ↦ (h1d I (hsub hI)).mono hsub) h2d
  have hb2 := h1b ε₂ ⟨hle, hi0⟩
  have hdiv : (1 + 1 / (Rint * s₀ - 1)) * ε₂ = ε₂ + ε₂ / (Rint * s₀ - 1) := by ring
  exact ⟨hanti, fun I hI ↦ ⟨h2ε ▸ hanti ⟨le_rfl, hi0⟩ hI hI.1, abs_le.mpr ⟨by linarith [hb2.2.1],
    by linarith [hb2.2.2, div_nonneg (hε₁.trans_le hle).le (by linarith [hb.2.2.1])]⟩⟩⟩

/-! ### 2. Existence and Uniqueness of the Heteroclinic Orbit `Γ₀` -/
section PrivateSec2
variable {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
private lemma pert_shift_flow (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hq : IsPreisachDensity q) {ε : ℝ} (hε : ε ∈ Ioo 0 (min (hE0 Rint) (hI0 Rnat Rint ρ))) (s : ℝ) :
    pertX Rnat Rint ρ hq ε (s + pertT Rnat Rint ρ hq ε) =
      cFlow Rnat Rint ρ hq s (hI0 Rnat Rint ρ, pertG Rnat Rint ρ hq ε (hI0 Rnat Rint ρ)) := by
  have hsp := perturbedInitGraph_spec hRint hR hρ hρ₁ hq hε
  change cFlow Rnat Rint ρ hq (s + _) _ = _; rw [Flow.map_add]
  exact congrArg (cFlow Rnat Rint ρ hq s) (Prod.ext hsp.2.1 hsp.2.2.1)
private lemma exists_pertG_i0_lim (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hq : IsPreisachDensity q) : let i₀ := hI0 Rnat Rint ρ; let s₀ := hS0 Rint; let κ := 1 + 1 /
    (Rint * s₀ - 1); ∃ s_star : ℝ, s₀ < s_star ∧ 1 - κ * i₀ ≤ s_star ∧ s_star ≤ 1 - i₀ ∧ (∀ ε ∈ Ioo
    0 (min (hE0 Rint) i₀), |pertG Rnat Rint ρ hq ε i₀ - s_star| ≤ ε / (Rint * s₀ - 1)) ∧ Tendsto
    (fun ε ↦ pertG Rnat Rint ρ hq ε i₀) (𝓝[>] 0) (𝓝 s_star) := by
  intro i₀ s₀ κ; have hb := hPb hRint hR hρ; have hRs : 0 < Rint * s₀ - 1 := by linarith [hb.2.2.1]
  let δ := min (hE0 Rint) i₀; have hδ : 0 < δ := lt_min hb.2.2.2.1 hb.2.2.2.2.2.1
  let f : ℝ → ℝ := fun ε ↦ pertG Rnat Rint ρ hq ε i₀
  have hpair : ∀ ε₁ ∈ Ioo 0 δ, ∀ ε₂ ∈ Ioo 0 δ, |f ε₁ - f ε₂| ≤ max ε₁ ε₂ / (Rint * s₀ - 1) := by
    intro ε₁ h1 ε₂ h2; wlog hle : ε₁ ≤ ε₂ generalizing ε₁ ε₂
    · rw [abs_sub_comm, max_comm]; exact this ε₂ h2 ε₁ h1 (le_of_not_ge hle)
    have hc := (perturbedInitGraph_contraction hRint hR hρ hρ₁ hq h1.1 hle h2.2).2 i₀
      ⟨h2.2.le.trans (min_le_right _ _), le_rfl⟩
    rw [max_eq_right hle]; exact hc.1.trans hc.2
  have hRs_lt : 0 < Rint * s₀ - 1 := hRs
  have hcau : Cauchy (map f (𝓝[>] 0)) := Metric.cauchy_iff.mpr
    ⟨Filter.NeBot.map inferInstance _, fun η hη ↦
      ⟨f '' Ioo 0 (min δ (η * (Rint * s₀ - 1) / 2)),
        Filter.image_mem_map (Ioo_mem_nhdsGT (lt_min hδ (by positivity))),
        fun _ ⟨ε₁, h1, e1⟩ _ ⟨ε₂, h2, e2⟩ ↦ by
          rw [← e1, ← e2, Real.dist_eq]
          exact (hpair ε₁ ⟨h1.1, h1.2.trans_le (min_le_left _ _)⟩ ε₂
            ⟨h2.1, h2.2.trans_le (min_le_left _ _)⟩).trans_lt (((div_lt_div_of_pos_right (max_lt
            (h1.2.trans_le (min_le_right _ _)) (h2.2.trans_le (min_le_right _ _))) hRs).trans_eq
            (by field_simp [hRs.ne'])).trans (half_lt_self hη))⟩⟩
  obtain ⟨ss, hsl⟩ := CompleteSpace.complete hcau
  have hbd : ∀ ε ∈ Ioo 0 δ, |f ε - ss| ≤ ε / (Rint * s₀ - 1) := fun ε hε ↦
    le_of_tendsto ((tendsto_const_nhds.sub hsl).abs)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hε.1) fun ε' hε' ↦ by
        have h' := hpair ε hε ε' ⟨hε'.1, hε'.2.trans hε.2⟩; rwa [max_eq_left hε'.2.le] at h')
  have hgf : ∀ ε ∈ Ioo 0 δ, 1 - κ * i₀ ≤ f ε ∧ f ε ≤ 1 - i₀ := fun ε hε ↦
    ((perturbedInitGraph_spec hRint hR hρ hρ₁ hq hε).2.2.2.2.2.2.2.1 i₀
      ⟨hε.2.le.trans (min_le_right _ _), le_rfl⟩).2
  have hlo : 1 - κ * i₀ ≤ ss := ge_of_tendsto hsl
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun ε hε ↦ (hgf ε hε).1)
  exact ⟨ss, by linarith [hb.2.2.2.2.2.2.2.1, hlo], hlo,
    le_of_tendsto hsl (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun ε hε ↦ (hgf ε hε).2),
    hbd, hsl⟩
end PrivateSec2
/-- Limiting susceptible coordinate `s_* = lim_{ε → 0⁺} γ_ε(i₀)` at `I = heteroclinicI0`. -/
noncomputable def heteroclinicAnchorS {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ :
    0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : ℝ :=
  Classical.choose (exists_pertG_i0_lim hRint hR hρ hρ₁ hq)
theorem heteroclinicAnchorS_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 <
    ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let i₀ := heteroclinicI0 Rnat Rint ρ
    let s₀ := heteroclinicS0 Rint
    let κ := 1 + 1 / (Rint * s₀ - 1)
    let s_star := heteroclinicAnchorS hRint hR hρ hρ₁ hq
    s₀ < s_star ∧ 1 - κ * i₀ ≤ s_star ∧ s_star ≤ 1 - i₀ ∧
      (∀ ε ∈ Ioo 0 (min (heteroclinicEps0 Rint) i₀),
        |perturbedInitGraph Rnat Rint ρ hq ε i₀ - s_star| ≤ ε / (Rint * s₀ - 1)) ∧
      Tendsto (fun ε ↦ perturbedInitGraph Rnat Rint ρ hq ε i₀) (𝓝[>] 0) (𝓝 s_star) :=
  Classical.choose_spec (exists_pertG_i0_lim hRint hR hρ hρ₁ hq)
/-- Unstable-branch heteroclinic orbit `Γ₀ : ℝ → ℝ × ℝ` of `envelopeSIRField`. -/
noncomputable def heteroclinicOrbit {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0
    < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (t : ℝ) : ℝ × ℝ := cFlow Rnat Rint
  ρ hq t (heteroclinicI0 Rnat Rint ρ, heteroclinicAnchorS hRint hR hρ hρ₁ hq)
theorem heteroclinicOrbit_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (t : ℝ) : heteroclinicOrbit hRint hR
    hρ hρ₁ hq t = TauCeti.flowOfLipschitz (clampedEnvelopeSIRField Rnat Rint ρ q)
    (lipschitzWith_clampedEnvelopeSIRField Rnat Rint ρ hq) t (heteroclinicI0 Rnat Rint ρ,
    heteroclinicAnchorS hRint hR hρ hρ₁ hq) := by rfl
@[simp, grind =] theorem heteroclinicOrbit_zero {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint <
    Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : heteroclinicOrbit
    hRint hR hρ hρ₁ hq 0 = (heteroclinicI0 Rnat Rint ρ, heteroclinicAnchorS hRint hR hρ hρ₁ hq) :=
  Flow.map_zero_apply _ _
local notation3 "hetΓ" => heteroclinicOrbit
/-- Backward-time simplex, positivity, exponential decay, and cone bounds for `Γ₀`. -/
theorem heteroclinicOrbit_nonpos_bounds {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ
    : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {t : ℝ} (ht : t ≤ 0) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁ hq
    let s₀ := heteroclinicS0 Rint
    let i₀ := heteroclinicI0 Rnat Rint ρ
    let κ := 1 + 1 / (Rint * s₀ - 1)
    Γ₀ t ∈ sirSimplex ∧ Γ₀ t ∈ openPosQuadrant ∧ s₀ ≤ (Γ₀ t).2 ∧
      (Γ₀ t).1 ≤ i₀ * Real.exp ((Rint * s₀ - 1) * t) ∧
      1 - κ * (Γ₀ t).1 ≤ (Γ₀ t).2 ∧ (Γ₀ t).2 ≤ 1 - (Γ₀ t).1 := by
  intro Γ₀ s₀ i₀ κ; have hb := hPb hRint hR hρ
  have hanc := heteroclinicAnchorS_spec hRint hR hρ hρ₁ hq
  let δ := min (hE0 Rint) i₀; have hδ : 0 < δ := lt_min hb.2.2.2.1 hb.2.2.2.2.2.1
  let M : ℝ := max (Rnat - 1) 1; let εc : ℝ := min δ (i₀ * Real.exp (M * t))
  have hc : 0 < εc := lt_min hδ (mul_pos hb.2.2.2.2.2.1 (Real.exp_pos _))
  let p : ℝ → ℝ × ℝ := fun ε ↦ pertX Rnat Rint ρ hq ε (t + pertT Rnat Rint ρ hq ε)
  have hpl : Tendsto p (𝓝[>] 0) (𝓝 (Γ₀ t)) :=
    ((TauCeti.lipschitzWith_flowOfLipschitz (lipCl Rnat Rint ρ hq) t).continuous.tendsto _ |>.comp
      (tendsto_const_nhds.prodMk_nhds hanc.2.2.2.2)).congr'
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun ε hε ↦
        (pert_shift_flow hRint hR hρ hρ₁ hq hε t).symm)
  have hst : ∀ᶠ ε in 𝓝[>] 0, p ε ∈ sirSimplex ∧ s₀ < (p ε).2 ∧ i₀ * Real.exp (M * t) ≤ (p ε).1 ∧
      (p ε).1 ≤ i₀ * Real.exp ((Rint * s₀ - 1) * t) ∧ 1 - κ * (p ε).1 ≤ (p ε).2 ∧
      (p ε).2 ≤ 1 - (p ε).1 := Filter.mem_of_superset (Ioo_mem_nhdsGT hc) fun ε hεc ↦ by
    have hε : ε ∈ Ioo 0 δ := ⟨hεc.1, hεc.2.trans_le (min_le_left _ _)⟩
    obtain ⟨ht'p, _, _, _, _, htb, _⟩ := perturbedInitGraph_spec hRint hR hρ hρ₁ hq hε
    have ht'g : 0 ≤ t + pertT Rnat Rint ρ hq ε := by
      have h0l := (htb 0 ⟨le_rfl, ht'p.le⟩).2.2.2.1; rw [zero_sub, perturbedTrajectory_zero] at h0l
      have hlt := Real.exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hb.2.2.2.2.2.1).mp
        (h0l.trans_lt (hεc.2.trans_le (min_le_right _ _))))
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _); nlinarith
    have hbn := htb _ ⟨ht'g, by linarith⟩; rw [add_sub_cancel_right] at hbn
    have hε1 : ε < 1 := by
      have : hE0 Rint < 1 := by
        rw [heteroclinicEps0_def]; linarith [div_pos zero_lt_one (by linarith : 0 < Rint)]
      linarith [hε.2.trans_le (min_le_left _ _)]
    exact ⟨(pertX_fwd (by linarith) hR.le hρ.le hρ₁ hq hε.1.le hε1.le).mem_domain ht'g,
      hbn.1, hbn.2.2.2.1, hbn.2.2.2.2, hbn.2.1, hbn.2.2.1⟩
  have hfst := continuous_fst.continuousAt.tendsto.comp hpl
  have hsnd := continuous_snd.continuousAt.tendsto.comp hpl
  have hSg := ge_of_tendsto hsnd (hst.mono fun _ h ↦ h.2.1.le)
  exact ⟨isClosed_sirSimplex.mem_of_tendsto hpl (hst.mono fun _ h ↦ h.1),
    ⟨lt_of_lt_of_le (mul_pos hb.2.2.2.2.2.1 (Real.exp_pos _))
      (ge_of_tendsto hfst (hst.mono fun _ h ↦ h.2.2.1)),
      lt_of_lt_of_le ((div_pos zero_lt_one (by linarith : 0 < Rint)).trans hb.1) hSg⟩,
    hSg, le_of_tendsto hfst (hst.mono fun _ h ↦ h.2.2.2.1),
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hfst.const_mul κ)) hsnd
      (hst.mono fun _ h ↦ h.2.2.2.2.1),
    le_of_tendsto_of_tendsto hsnd (tendsto_const_nhds.sub hfst) (hst.mono fun _ h ↦ h.2.2.2.2.2)⟩
/-- **Existence and limits of `heteroclinicOrbit`**: `Γ₀` connects `E_* = (0, 1)` to `E₀`. -/
theorem heteroclinicOrbit_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    IsTwoSidedEnvelopeSol Rnat Rint ρ q Γ₀ ∧
      (∀ t : ℝ, Γ₀ t ∈ sirSimplex ∧ Γ₀ t ∈ openPosQuadrant) ∧
      Tendsto Γ₀ atBot (𝓝 infectionFreeEq) ∧
      Tendsto Γ₀ atTop (𝓝 (endemicContinuumEq hRint hR hρ hρ₁.le hq 0)) := by
  intro Γ₀; have hb := hPb hRint hR hρ
  have hb0 := heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq le_rfl
  have hcl := cFlow_fwd (by linarith) hR.le hρ.le hρ₁.le hq (hb0.1 |> fun h ↦ by
    rwa [heteroclinicOrbit_zero] at h)
  have hfwd : ODE.IsGlobalForwardODESol (envF Rnat Rint ρ q) sirSimplex (Γ₀ 0) Γ₀ := by
    dsimp only [Γ₀]; rw [heteroclinicOrbit_zero]; exact hcl
  have hfo := isPositivelyInvariant_envelopeSIRField_openPosQuadrant (by linarith) hR.le hρ.le hq
    Γ₀ (hfwd.mono_domain (subset_univ _)) hb0.2.1
  have hmem : ∀ t : ℝ, Γ₀ t ∈ sirSimplex ∧ Γ₀ t ∈ openPosQuadrant := fun t ↦ (le_total t 0).elim
    (fun ht ↦ ⟨(heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq ht).1,
      (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq ht).2.1⟩)
    fun ht ↦ ⟨hfwd.mem_domain ht, hfo t ht⟩
  have hIt : Tendsto (fun t ↦ hI0 Rnat Rint ρ * Real.exp ((Rint * hS0 Rint - 1) * t)) atBot
      (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by linarith [hb.2.2.1]) tendsto_id))
  have hIb : Tendsto (fun t ↦ (Γ₀ t).1) atBot (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hIt (Eventually.of_forall fun t ↦ (mem_sirSimplex_iff.mp (hmem t).1).1)
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht ↦
      (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq ht).2.2.2.1)
  have hSl : Tendsto (fun t ↦ 1 - (1 + 1 / (Rint * hS0 Rint - 1)) * (Γ₀ t).1) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hIb.const_mul (1 + 1 / (Rint * hS0 Rint - 1)))
  have hSb : Tendsto (fun t ↦ (Γ₀ t).2) atBot (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hSl (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hIb)
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht ↦
      (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq ht).2.2.2.2.1)
    ((eventually_le_atBot (0 : ℝ)).mono fun t ht ↦
      (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq ht).2.2.2.2.2)
  refine ⟨fun t ↦ ?_, hmem, by rw [infectionFreeEq_def]; exact hIb.prodMk_nhds hSb,
    (endemicContinuumEq_zero_isGloballyAsymptoticallyStableIn_openPosQuadrant
      hRint hR hρ hρ₁ hq).2.2 Γ₀ (hfwd.mono_domain (subset_univ _)) hb0.2.1⟩
  rw [← clampEq (hmem t).1]; exact TauCeti.hasDerivAt_flowOfLipschitz (lipCl Rnat Rint ρ hq) _ t
/-- **Uniqueness up to time shift of `heteroclinicOrbit`**: any two-sided `sirSimplex` solution
with `0 < I` tending to `infectionFreeEq` as `t → -∞` is a time shift of `heteroclinicOrbit`. -/
theorem heteroclinicOrbit_unique_up_to_shift {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {Γ : ℝ → ℝ × ℝ} (hsol :
    IsTwoSidedEnvelopeSol Rnat Rint ρ q Γ) (hsimp : ∀ t : ℝ, Γ t ∈ sirSimplex) (hpos : ∀ t : ℝ, 0 <
    (Γ t).1) (hbot : Tendsto Γ atBot (𝓝 infectionFreeEq)) : ∃ t₀ : ℝ, ∀ t : ℝ, Γ (t + t₀) =
    heteroclinicOrbit hRint hR hρ hρ₁ hq t := by
  have hb := hPb hRint hR hρ; have hanc := heteroclinicAnchorS_spec hRint hR hρ hρ₁ hq
  let i₀ := hI0 Rnat Rint ρ; let s₀ := hS0 Rint; let δ := min (hE0 Rint) i₀
  let s_star := heteroclinicAnchorS hRint hR hρ hρ₁ hq
  have hδ : 0 < δ := lt_min hb.2.2.2.1 hb.2.2.2.2.2.1
  have hIb : Tendsto (fun t ↦ (Γ t).1) atBot (𝓝 0) := by
    simpa [Function.comp_def, infectionFreeEq_fst] using
      continuous_fst.continuousAt.tendsto.comp hbot
  have hSb : Tendsto (fun t ↦ (Γ t).2) atBot (𝓝 1) := by
    simpa [Function.comp_def, infectionFreeEq_snd] using
      continuous_snd.continuousAt.tendsto.comp hbot
  obtain ⟨Tn, hTn⟩ := Filter.eventually_atBot.mp ((hIb.eventually (Iio_mem_nhds hδ)).and
    (hSb.eventually (Ioi_mem_nhds (by linarith [hb.2.2.2.1] : 1 - hE0 Rint < 1))))
  obtain ⟨s₁, _, hs₁e, _, _, hs₁g, _, _⟩ := env_early_i0 hRint hR hρ hq (x := fun s ↦ Γ (Tn + s))
    ⟨rfl, fun _ _ ↦ hsimp _, fun s _ ↦ (shift_sol hsol Tn s).hasDerivWithinAt⟩
    (by rw [add_zero]; exact hpos Tn)
    (by rw [add_zero]; exact (hTn Tn le_rfl).1.le.trans (min_le_right _ _))
    (by rw [add_zero]; linarith [(hTn Tn le_rfl).2])
  let t₀ := Tn + s₁; have ht₀I : (Γ t₀).1 = i₀ := hs₁e
  have hsa : ∀ t ≤ t₀, s₀ < (Γ t).2 := fun t ht ↦ (le_or_gt t Tn).elim
    (fun hle ↦ by linarith [(hTn t hle).2, hb.2.2.2.2.1])
    fun _ ↦ by simpa [add_sub_cancel] using hs₁g (t - Tn) ⟨by linarith, by linarith⟩
  have hΓc : Continuous Γ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  have hmI := strictMono_I_above (by linarith) hR.le hq (convex_Iic t₀)
    (continuous_fst.comp hΓc).continuousOn (fun t _ ↦ (hsol t).hasDerivWithinAt)
    (fun t _ ↦ hpos t) fun t ht ↦ by
      rw [interior_Iic] at ht
      exact one_div_envR0_lt (by linarith) hR.le hq (hb.1.trans (hsa t ht.le))
  have hSe : (Γ t₀).2 = s_star := by
    by_contra hne; let η := |(Γ t₀).2 - s_star|
    have hη : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atBot.mp
      (Metric.tendsto_nhds.mp hSb (η / 3) (by positivity))
    let T₁' := min T₁ (t₀ - 1)
    let ε := min ((Γ T₁').1 / 2) (min (δ / 2) (min (η / 3) (η / 3 * (Rint * s₀ - 1))))
    have hεp : 0 < ε := lt_min (half_pos (hpos T₁'))
      (lt_min (half_pos hδ) (lt_min (by positivity) (by positivity [hb.2.2.1])))
    have hεδ : ε < δ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atBot.mp (hIb.eventually (Iio_mem_nhds hεp))
    obtain ⟨tε, htε, htεe⟩ := intermediate_value_Icc (f := fun t ↦ (Γ t).1)
      ((min_le_right T₂ T₁').trans ((min_le_right _ _).trans (by linarith)))
      (continuous_fst.comp hΓc).continuousOn
      ⟨(hT₂ (min T₂ T₁') (min_le_left _ _)).le, ht₀I ▸ (hεδ.trans_le (min_le_right _ _)).le⟩
    have htεl : tε < T₁' := by_contra fun hge ↦ by
      have := hmI.monotoneOn (mem_Iic.mpr ((min_le_right _ _).trans (by linarith)))
        (mem_Iic.mpr htε.2) (not_lt.mp hge)
      linarith [htεe, min_le_left ((Γ T₁').1 / 2)
        (min (δ / 2) (min (η / 3) (η / 3 * (Rint * s₀ - 1)))), hpos T₁']
    have hSc : |(Γ tε).2 - 1| < η / 3 := by
      simpa [Real.dist_eq] using hT₁ tε (htεl.le.trans (min_le_left _ _))
    obtain ⟨hγo, _, hτm, hγd⟩ := curveGraph_on_Icc (by linarith) hR.le hq htε.2 hΓc.continuousOn
      (fun s _ ↦ (hsol s).hasDerivWithinAt) (hmI.mono Icc_subset_Iic_self)
    let γΓ : ℝ → ℝ := fun u ↦ (Γ (Function.invFunOn (fun t ↦ (Γ t).1) (Icc tε t₀) u)).2
    have hfa : (Γ tε).1 = ε := htεe; have hfb : (Γ t₀).1 = i₀ := ht₀I; rw [hfa, hfb] at hτm hγd
    have hγs : ∀ I ∈ Icc ε i₀, s₀ < γΓ I := fun I hI ↦ hsa _ (hτm I hI).1.2
    obtain ⟨_, _, _, h2ε, _, _, _, h2b, h2d⟩ :=
      perturbedInitGraph_spec hRint hR hρ hρ₁ hq ⟨hεp, hεδ⟩
    have hi0g : ε ≤ i₀ := (hεδ.trans_le (min_le_right _ _)).le
    have hanti := phaseGraph_diff_antitoneOn hRint hR hρ hq hεp le_rfl
      (fun I hI ↦ (hγs I hI).le) (fun I hI ↦ (h2b I hI).1.le)
      (fun I hI ↦ hγd I hI (hεp.trans_le hI.1)
        (one_div_envR0_lt (by linarith) hR.le hq (hb.1.trans (hγs I hI)))) h2d
      ⟨le_rfl, hi0g⟩ ⟨hi0g, le_rfl⟩ hi0g
    have hγi : γΓ i₀ = (Γ t₀).2 := hfb ▸ (hγo t₀ ⟨htε.2, le_rfl⟩).symm
    have hγε : γΓ ε = (Γ tε).2 := hfa ▸ (hγo tε ⟨le_rfl, htε.2⟩).symm
    dsimp only at hanti; rw [hγi, hγε, h2ε] at hanti
    have hε3 : ε ≤ η / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεa : |pertG Rnat Rint ρ hq ε i₀ - s_star| ≤ η / 3 :=
      (hanc.2.2.2.1 ε ⟨hεp, hεδ⟩).trans ((div_le_iff₀ (by linarith [hb.2.2.1])).mpr
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 := abs_sub_le (Γ t₀).2 (pertG Rnat Rint ρ hq ε i₀) s_star
    have h2 : |(Γ tε).2 - (1 - ε)| ≤ |(Γ tε).2 - 1| + ε := by
      rw [show (Γ tε).2 - (1 - ε) = ((Γ tε).2 - 1) + ε by ring]
      simpa [abs_of_pos hεp] using abs_add_le ((Γ tε).2 - 1) ε
    dsimp [η] at hSc hε3 hεa; linarith
  refine ⟨t₀, fun t ↦ ?_⟩
  have hfl := eq_cFlow hq (Γ := fun s ↦ Γ (t₀ + s)) (fun u ↦ shift_sol hsol t₀ u)
    (fun s ↦ hsimp (t₀ + s)) t
  have h0 : Γ (t₀ + 0) = (i₀, s_star) := by rw [add_zero]; exact Prod.ext ht₀I hSe
  rw [add_comm t t₀]; exact hfl.trans (congrArg (cFlow Rnat Rint ρ hq t ·) h0)

/-! ### 3. Above-Line Geometry `(1 - S) * ρ - I < 0` on Rising Arcs (`\label{Delta'}`) -/
section PrivateSec3
variable {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
private noncomputable def eLine (ρ : ℝ) (x : ℝ → ℝ × ℝ) (s : ℝ) : ℝ :=
  ((x s).1 + ρ * (x s).2 - ρ) * Real.exp (ρ * s)
private lemma hd_eLine {x : ℝ → ℝ × ℝ} {S : Set ℝ} {s : ℝ}
    (hx : HasDerivWithinAt x (envF Rnat Rint ρ q (x s)) S s) : HasDerivWithinAt (eLine ρ x)
      ((1 - ρ) * (envF Rnat Rint ρ q (x s)).1 * Real.exp (ρ * s)) S s :=
  ((((hdw1 hx).add ((hdw2 hx).const_mul ρ)).sub_const ρ).mul (by
    simpa [mul_comm] using ((hasDerivAt_id' s).const_mul ρ).exp.hasDerivWithinAt)).congr_deriv
    (by
      dsimp only [Pi.sub_apply, Pi.add_apply]
      rw [envelopeSIRField_fst, envelopeSIRField_snd]; ring)
private lemma eLine_mono (hRint : 0 < Rint) (hR : Rint ≤ Rnat) (hρ₁ : ρ ≤ 1)
    (hq : IsPreisachDensity q) {x : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn x (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivWithinAt x (envF Rnat Rint ρ q
    (x s)) (Ioo a b) s) (hI : ∀ s ∈ Ico a b, 0 ≤ (x s).1) (hn : ∀ s ∈ Ico a b, 1 / envR̂ Rnat Rint q
    (x s).1 ≤ (x s).2) : eLine ρ x a ≤ eLine ρ x b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    ((((continuous_fst.comp_continuousOn hc).add
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hc))).sub
      continuousOn_const).mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn)
    (fun s hs ↦ by rw [interior_Icc] at hs ⊢; exact hd_eLine (hd s hs)) (fun s hs ↦ by
      rw [interior_Icc] at hs; have hs' : s ∈ Ico a b := ⟨hs.1.le, hs.2⟩
      have hRs := envR0_pos hRint hR hq (x s).1
      have hRS := mul_le_mul_of_nonneg_left (hn s hs') hRs.le
      rw [mul_one_div_cancel hRs.ne'] at hRS
      have hI' : 0 ≤ (envF Rnat Rint ρ q (x s)).1 := by
        rw [envelopeSIRField_fst]; nlinarith [hI s hs']
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁) hI') (Real.exp_pos _).le)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
end PrivateSec3
/-- Forward trajectories starting above `(1 - S) ρ - I = 0` stay above it on `[0, T]`. -/
theorem envelope_above_endemic_line_of_Icc {Rnat Rint ρ T : ℝ} (hRint : 1 < Rint) (hR : Rint ≤ Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {x : ℝ → ℝ × ℝ} (hx :
    ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ (x 0) T x) (hI_nn : ∀ s ∈ Icc 0
    T, 0 ≤ (x s).1) (hnull : ∀ s ∈ Icc 0 T, 1 / upperEnvelopeR0 Rnat Rint q (x s).1 ≤ (x s).2)
    (hinit : (1 - (x 0).2) * ρ - (x 0).1 < 0) {t : ℝ} (ht : t ∈ Icc 0 T) : (1 - (x t).2) * ρ - (x
    t).1 < 0 := by
  let _ := hρ; have hm := eLine_mono (zero_lt_one.trans hRint) hR hρ₁.le hq ht.1
    (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hx.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
    (fun s hs ↦ hI_nn s ⟨hs.1, hs.2.le.trans ht.2⟩) (fun s hs ↦ hnull s ⟨hs.1, hs.2.le.trans ht.2⟩)
  have h0 : 0 < eLine ρ x 0 := by dsimp [eLine]; rw [mul_zero, Real.exp_zero, mul_one]; linarith
  linarith [pos_of_mul_pos_left (h0.trans_le hm) (Real.exp_pos _).le]
/-- Along `heteroclinicOrbit`, `(1 - S) * ρ - I < 0` on `(-∞, T]` when `1 / R̂⁰(I) ≤ S`. -/
theorem heteroclinicOrbit_above_endemic_line_of_le_nullcline {Rnat Rint ρ T : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hnull : ∀ s ≤ T, 1 / upperEnvelopeR0 Rnat Rint q (heteroclinicOrbit hRint hR hρ hρ₁.le hq s).1
      ≤ (heteroclinicOrbit hRint hR hρ hρ₁.le hq s).2) {t : ℝ} (ht : t ≤ T) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    (1 - (Γ₀ t).2) * ρ - (Γ₀ t).1 < 0 := by
  intro Γ₀; obtain ⟨hsol, hmem, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  have hb := hPb hRint hR hρ
  have hc : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  have hHm : ∀ {a b}, a ≤ b → b ≤ T → eLine ρ Γ₀ a ≤ eLine ρ Γ₀ b := fun hab hbT ↦
    eLine_mono (by linarith) hR.le hρ₁.le hq hab hc.continuousOn
      (fun s _ ↦ (hsol s).hasDerivWithinAt) (fun s _ ↦ (hmem s).2.1.le)
      fun s hs ↦ hnull s (hs.2.le.trans hbT)
  let s₁ := min (t - 1) (-1); have hs₁n : s₁ < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hs₁t : s₁ < t := (min_le_left _ _).trans_lt (by linarith)
  have hHs : eLine ρ Γ₀ (s₁ - 1) < eLine ρ Γ₀ s₁ := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc (s₁ - 1) s₁) (fun s _ ↦ (hd_eLine (hsol s).hasDerivWithinAt).continuousWithinAt)
    (fun s _ ↦ hd_eLine (hsol s).hasDerivWithinAt) (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hS := (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq
        (hs.2.le.trans hs₁n.le)).2.2.1
      have hRS := envRS_sub_pos (by linarith) hR.le hq
        (one_div_envR0_lt (I := (Γ₀ s).1) (by linarith) hR.le hq (hb.1.trans_le hS))
      have hI' : 0 < (envF Rnat Rint ρ q (Γ₀ s)).1 := by
        rw [envelopeSIRField_fst]; nlinarith [(hmem s).2.1]
      exact mul_pos (mul_pos (sub_pos.mpr hρ₁) hI') (Real.exp_pos _))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hHb0 : Tendsto (fun u : ℝ ↦ (2 + 2 * ρ) * Real.exp (ρ * u)) atBot (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hρ tendsto_id))
  have hHb : Tendsto (eLine ρ Γ₀) atBot (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHb0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; dsimp [eLine]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have := mem_sirSimplex_iff.mp (hmem u).1
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
          (Real.exp_pos _).le)
  have hnn : 0 ≤ eLine ρ Γ₀ (s₁ - 1) := le_of_tendsto hHb
    ((eventually_le_atBot (s₁ - 1)).mono fun u hu ↦ hHm hu (by linarith [hs₁t, ht]))
  linarith [pos_of_mul_pos_left ((hnn.trans_lt hHs).trans_le (hHm hs₁t.le ht)) (Real.exp_pos _).le]

/-! ### 4. Focus Peak `M₀`, Global Maximum `sSup (Set.range (Γ₀ ·).1) = I^0_M`, and `M_ε → M₀` -/
section PrivateSec4
variable {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
private lemma hd_zero_lip {f g : ℝ → ℝ} {t₀ L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ u v, |g u - g v| ≤ L * |u - v|) (hf : HasDerivAt f 0 t₀) :
    HasDerivAt (fun t ↦ g (f t)) 0 t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hL1 : 0 < L + 1 := by linarith
  filter_upwards [hf.bound (div_pos hε hL1)] with h hh
  simp only [smul_zero, sub_zero, Real.norm_eq_abs] at hh ⊢
  calc |g (f (t₀ + h)) - g (f t₀)| ≤ L * |f (t₀ + h) - f t₀| := hg _ _
    _ ≤ L * (ε / (L + 1) * |h|) := mul_le_mul_of_nonneg_left hh hL
    _ ≤ (L + 1) * (ε / (L + 1) * |h|) := by gcongr; linarith
    _ = ε * |h| := by field_simp [hL1.ne']
private lemma peak_post_dec {tM : ℝ} (hRint : 1 < Rint) (hR : Rint ≤ Rnat) (hq : IsPreisachDensity
    q) {x : ℝ → ℝ × ℝ} (hsol : ∀ t, HasDerivAt x (envF Rnat Rint ρ q (x t)) t) (hopen : ∀ t ≥ tM, x
    t ∈ openPosQuadrant) (hcr : (x tM).2 = 1 / envR̂ Rnat Rint q (x tM).1) (hln : (1 - (x tM).2) *
    ρ - (x tM).1 < 0) : ∃ δ > 0, ∀ t ∈ Ioc tM (tM + δ), envR̂ Rnat Rint q (x t).1 * (x t).2 - 1 < 0
    ∧ (x t).1 < (x tM).1 ∧ (x t).2 < (x tM).2 := by
  have hRp := envR0_pos (zero_lt_one.trans hRint) hR hq (x tM).1
  have hRS : envR̂ Rnat Rint q (x tM).1 * (x tM).2 = 1 := by rw [hcr, mul_one_div_cancel hRp.ne']
  have hdI : HasDerivAt (fun t ↦ (x t).1) 0 tM :=
    (hd1 (hsol tM)).congr_deriv (by rw [envelopeSIRField_fst, hRS, one_mul, sub_self])
  have hdS : HasDerivAt (fun t ↦ (x t).2) ((1 - (x tM).2) * ρ - (x tM).1) tM :=
    (hd2 (hsol tM)).congr_deriv (by rw [envelopeSIRField_snd]; linear_combination -((x tM).1 * hRS))
  let ψ : ℝ → ℝ := fun t ↦ envR̂ Rnat Rint q (x t).1 * (x t).2 - 1
  have hdψ : HasDerivAt ψ (envR̂ Rnat Rint q (x tM).1 * ((1 - (x tM).2) * ρ - (x tM).1)) tM :=
    (((hd_zero_lip (mul_nonneg (abs_nonneg _) hq.preisachSup_nonneg)
      (abs_upperEnvelopeR0_sub_le Rnat Rint hq) hdI).mul hdS).sub_const 1).congr_deriv (by ring)
  have hev : ∀ᶠ t in 𝓝[>] tM, ψ t < 0 ∧ (x t).2 < (x tM).2 := by
    filter_upwards [self_mem_nhdsWithin,
      ((hasDerivAt_iff_tendsto_slope.mp hdψ).mono_left
        (nhdsWithin_mono tM fun _ (hs : _ ∈ Ioi tM) ↦ ne_of_gt hs)).eventually
        (Iio_mem_nhds (mul_neg_of_pos_of_neg hRp hln)),
      ((hasDerivAt_iff_tendsto_slope.mp hdS).mono_left
        (nhdsWithin_mono tM fun _ (hs : _ ∈ Ioi tM) ↦ ne_of_gt hs)).eventually
        (Iio_mem_nhds hln)] with t (ht : tM < t) h1 h2
    rw [slope_def_field, show ψ tM = 0 by dsimp [ψ]; linarith, sub_zero,
      div_lt_iff₀ (sub_pos.mpr ht)] at h1
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr ht)] at h2
    exact ⟨by nlinarith [sub_pos.mpr ht], by nlinarith [sub_pos.mpr ht]⟩
  obtain ⟨u, hu, hum⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hsub : ∀ s ∈ Ioc tM (tM + u / 2), ψ s < 0 ∧ (x s).2 < (x tM).2 := fun s hs ↦
    hum (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]) hs.1
  have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc tM (tM + u / 2))
    (fun s _ ↦ (hd1 (hsol s)).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd1 (hsol s)).hasDerivWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs; have hψs := (hsub s ⟨hs.1, hs.2.le⟩).1
      rw [envelopeSIRField_fst]; dsimp [ψ] at hψs; nlinarith [(hopen s hs.1.le).1]
  exact ⟨u / 2, half_pos hu, fun t ht ↦
    ⟨(hsub t ht).1, hanti ⟨le_rfl, by linarith [hu]⟩ ⟨ht.1.le, ht.2⟩ ht.1, (hsub t ht).2⟩⟩
private lemma twoSided_periodic_absurd {P r₂ : ℝ} (hq : IsPreisachDensity q) {Γ : ℝ → ℝ × ℝ}
    (hsol : IsTwoSidedEnvelopeSol Rnat Rint ρ q Γ) (hmem : ∀ t, Γ t ∈ sirSimplex ∧ Γ t ∈
    openPosQuadrant) (hbot : Tendsto Γ atBot (𝓝 infectionFreeEq)) (hP : 0 < P) (heq : Γ (r₂ + P) =
    Γ r₂) : False := by
  have hstep : ∀ v : ℝ, Γ (v - P) = Γ v := fun v ↦ by
    have hf := fun s ↦ eq_cFlow hq hsol (fun t ↦ (hmem t).1) s
    rw [hf (v - P), hf v, show v - P = (v - P - r₂) + r₂ by ring, Flow.map_add, ← hf r₂, ← heq,
      hf (r₂ + P), ← Flow.map_add, show v - P - r₂ + (r₂ + P) = v by ring]
  have hper : ∀ k : ℕ, Γ (-(k : ℝ) * P) = Γ 0 := fun k ↦ by induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, show -((k : ℝ) + 1) * P = -(k : ℝ) * P - P by ring, hstep, ih]
  have h0e := tendsto_nhds_unique tendsto_const_nhds ((hbot.comp <| (tendsto_neg_atTop_atBot.comp
    (Tendsto.atTop_mul_const hP tendsto_natCast_atTop_atTop)).congr
    fun k ↦ (neg_mul _ P).symm).congr hper)
  have h0p : 0 < (Γ 0).1 := (hmem 0).2.1
  rw [h0e, infectionFreeEq_fst] at h0p; exact lt_irrefl 0 h0p
end PrivateSec4
/-- First nullcline crossing time `t^0_M` of `heteroclinicOrbit` in the focus regime. -/
noncomputable def heteroclinicPeakTime {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : ℝ :=
  let Γ₀ := hetΓ hRint hR hρ hρ₁ hq
  sInf {t : ℝ | 0 ≤ t ∧ (Γ₀ t).2 ≤ 1 / envR̂ Rnat Rint q (Γ₀ t).1}
theorem heteroclinicPeakTime_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    heteroclinicPeakTime hRint hR hρ hρ₁ hq =
      let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁ hq
      sInf {t : ℝ | 0 ≤ t ∧ (Γ₀ t).2 ≤ 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t).1} := by rfl
local notation3 "hetPT" => heteroclinicPeakTime
/-- Focus peak state `M₀ = Γ₀(t^0_M) = (I^0_M, S^0_M)` on `S = 1 / R̂⁰(I)`. -/
noncomputable def heteroclinicPeak {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0
    < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : ℝ × ℝ :=
  hetΓ hRint hR hρ hρ₁ hq (hetPT hRint hR hρ hρ₁ hq)
theorem heteroclinicPeak_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : heteroclinicPeak hRint hR hρ hρ₁ hq
    = heteroclinicOrbit hRint hR hρ hρ₁ hq (heteroclinicPeakTime hRint hR hρ hρ₁ hq) := by rfl
/-- Focus peak infection level `I^0_M = (heteroclinicPeak ...).1`. -/
noncomputable def heteroclinicPeakI {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0
    < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : ℝ :=
  (heteroclinicPeak hRint hR hρ hρ₁ hq).1
theorem heteroclinicPeakI_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : heteroclinicPeakI hRint hR hρ hρ₁
    hq = (heteroclinicPeak hRint hR hρ hρ₁ hq).1 := by rfl
/-- **Focus peak specification for `heteroclinicOrbit`**. -/
theorem heteroclinicPeak_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let tM := heteroclinicPeakTime hRint hR hρ hρ₁.le hq
    let M₀ := heteroclinicPeak hRint hR hρ hρ₁.le hq
    let I_M := heteroclinicPeakI hRint hR hρ hρ₁.le hq
    0 < tM ∧ M₀ ∈ sirSimplex ∧ M₀ ∈ openPosQuadrant ∧
      (∀ t < tM, 1 / upperEnvelopeR0 Rnat Rint q (Γ₀ t).1 < (Γ₀ t).2) ∧
      M₀.2 = 1 / upperEnvelopeR0 Rnat Rint q I_M ∧
      StrictMonoOn (fun t ↦ (Γ₀ t).1) (Iic tM) ∧
      (∀ t ≤ tM, (1 - (Γ₀ t).2) * ρ - (Γ₀ t).1 < 0) ∧
      (endemicContinuumEq hRint hR hρ hρ₁.le hq 0).1 < I_M := by
  intro Γ₀ tM M₀ I_M; obtain ⟨hsol, hmem, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  have hb := hPb hRint hR hρ
  have hbn : ∀ t ≤ 0, 1 / envR̂ Rnat Rint q (Γ₀ t).1 < (Γ₀ t).2 := fun t ht ↦ one_div_envR0_lt
    (by linarith) hR.le hq (hb.1.trans_le
      (heteroclinicOrbit_nonpos_bounds hRint hR hρ hρ₁.le hq ht).2.2.1)
  have hln0 : 1 - (Γ₀ 0).1 / ρ ≤ (Γ₀ 0).2 := by
    have hn := heteroclinicOrbit_above_endemic_line_of_le_nullcline hRint hR hρ hρ₁ hq
      (fun s hs ↦ (hbn s hs).le) le_rfl
    have := (lt_div_iff₀ hρ).mpr (by linarith : (1 - (Γ₀ 0).2) * ρ < (Γ₀ 0).1); linarith
  obtain ⟨t₁, ht₁p, ht₁l, ht₁e, _, ht₁E⟩ := exists_nullcline_crossing_of_isEnvelopeFocus hRint hR
    hρ hρ₁ hq hfoc ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ (hsol t).hasDerivWithinAt⟩
    (hmem 0).2 (hbn 0 le_rfl)
  have htMe : tM = t₁ := sInf_first_le_eq ht₁p.le ht₁e.le fun s hs ↦ not_le_of_gt (ht₁l s hs)
  rw [← htMe] at ht₁p ht₁l ht₁e ht₁E
  have hall : ∀ t < tM, 1 / envR̂ Rnat Rint q (Γ₀ t).1 < (Γ₀ t).2 := fun t ht ↦
    (le_or_gt t 0).elim (hbn t) fun hp ↦ ht₁l t ⟨hp.le, ht⟩
  exact ⟨ht₁p, (hmem tM).1, (hmem tM).2, hall, ht₁e, strictMono_I_above (by linarith) hR.le hq
    (convex_Iic tM) (fun t _ ↦ (hd1 (hsol t)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hsol t).hasDerivWithinAt) (fun t _ ↦ (hmem t).2.1)
    (fun t ht ↦ hall t (by rwa [interior_Iic] at ht)),
    fun t ht ↦ heteroclinicOrbit_above_endemic_line_of_le_nullcline hRint hR hρ hρ₁ hq
      (fun s hs ↦ hs.eq_or_lt.elim (fun h ↦ h ▸ ht₁e.ge) fun h ↦ (hall s h).le) ht, ht₁E hln0⟩
/-- **Global upper bound on `heteroclinicOrbit` infection** (§3.5, line 643). -/
theorem heteroclinicOrbit_fst_le_peakI {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ :
    0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR
    hρ hρ₁.le hq) (t : ℝ) : (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1 ≤ heteroclinicPeakI hRint
    hR hρ hρ₁.le hq := by
  let Γ₀ := hetΓ hRint hR hρ hρ₁.le hq; let tM := hetPT hRint hR hρ hρ₁.le hq
  let I_M := heteroclinicPeakI hRint hR hρ hρ₁.le hq
  obtain ⟨hsol, hmem, hbot, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  obtain ⟨htMp, _, _, hall, hcr, hm, hln, _⟩ := heteroclinicPeak_spec hRint hR hρ hρ₁ hq hfoc
  rcases le_or_gt t tM with hle | hgt; · exact hm.monotoneOn hle le_rfl hle
  by_contra hpk; push Not at hpk
  obtain ⟨δ, _, hp⟩ := peak_post_dec hRint hR.le hq hsol (fun s _ ↦ (hmem s).2) hcr (hln tM le_rfl)
  have hdt : tM + δ < t := by_contra fun hle ↦ not_lt_of_ge (hp t ⟨hgt, not_lt.mp hle⟩).2.1.le hpk
  let t₁ := tM + δ / 2
  have ht₁ : t₁ ∈ Ioc tM (tM + δ) := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have hΓc : Continuous Γ₀ := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  let fI : ℝ → ℝ := fun s ↦ (Γ₀ s).1; let fS : ℝ → ℝ := fun s ↦ (Γ₀ s).2
  have hfIc : Continuous fI := continuous_fst.comp hΓc
  obtain ⟨th, hth, hthe, hthl⟩ := exists_first_ge_Icc (g := fI) (by dsimp [t₁]; linarith)
    hfIc.continuousOn (hp t₁ ht₁).2.1 hpk.le
  have hbtw : ∀ s ∈ Ioo tM th, (Γ₀ s).1 < I_M := fun s hs ↦ (lt_or_ge s t₁).elim
    (fun h ↦ (hp s ⟨hs.1, by dsimp [t₁] at h; linarith⟩).2.1) fun h ↦ hthl s ⟨h, hs.2⟩
  have htMh : tM < th := ht₁.1.trans hth.1
  have hdnn : 0 ≤ (envF Rnat Rint ρ q (Γ₀ th)).1 := ge_of_tendsto
    (hd1 (hsol th)).tendsto_slope_zero_left (eventually_nhdsWithin_iff.mpr <|
      Metric.eventually_nhds_iff.mpr ⟨th - tM, sub_pos.mpr htMh,
        fun (h : ℝ) hh (hn : h ∈ Iio 0) ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_neg hn.out] at hh
          exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hn.out.le) (sub_nonpos.mpr
            ((hbtw (th + h) ⟨by linarith, by linarith [hn.out]⟩).le.trans hthe.ge))⟩)
  have hSh : (Γ₀ tM).2 ≤ (Γ₀ th).2 := by
    have hRt := envR0_pos (zero_lt_one.trans hRint) hR.le hq I_M
    have h1 := envelopeSIRField_fst Rnat Rint ρ q (Γ₀ th)
    change (envF Rnat Rint ρ q (Γ₀ th)).1 =
      envR̂ Rnat Rint q (fI th) * (Γ₀ th).2 * fI th - fI th at h1
    rw [show fI th = I_M from hthe] at h1
    have hIMp : 0 < I_M := (hmem tM).2.1
    have hRS : 1 ≤ envR̂ Rnat Rint q I_M * (Γ₀ th).2 := by nlinarith
    have hc' : (Γ₀ tM).2 = 1 / envR̂ Rnat Rint q I_M := hcr; rw [hc', div_le_iff₀' hRt]; exact hRS
  obtain ⟨sm, _, hsm⟩ := isCompact_Icc.exists_isMinOn ⟨tM, le_rfl, htMh.le⟩ hfIc.continuousOn
  have hIb : Tendsto fI atBot (𝓝 0) := by
    simpa [fI, Function.comp_def, infectionFreeEq_fst] using
      continuous_fst.continuousAt.tendsto.comp hbot
  obtain ⟨Tn, hTn⟩ := Filter.eventually_atBot.mp (hIb.eventually (Iio_mem_nhds (hmem sm).2.1))
  let T₀ := min Tn 0; have hT₀ : T₀ ≤ tM := (min_le_right _ _).trans htMp.le
  obtain ⟨hγo, hγc, hτm, _⟩ := curveGraph_on_Icc (zero_lt_one.trans hRint) hR.le hq hT₀
    hΓc.continuousOn (fun s _ ↦ (hsol s).hasDerivWithinAt) (hm.mono Icc_subset_Iic_self)
  let γ₁ : ℝ → ℝ := fun u ↦ (Γ₀ (Function.invFunOn fI (Icc T₀ tM) u)).2
  have hSa : AntitoneOn fS (Icc T₀ tM) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₀ tM)
    (continuous_snd.comp hΓc).continuousOn (fun s _ ↦ (hd2 (hsol s)).hasDerivWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs
      have := envRS_sub_pos (zero_lt_one.trans hRint) hR.le hq (hall s hs.2)
      change (envF Rnat Rint ρ q (Γ₀ s)).2 ≤ 0; rw [envelopeSIRField_snd]
      nlinarith [(hmem s).2.1, hln s hs.2.le]
  have hseg : ∀ s ∈ Icc tM th, fI s ∈ Icc (fI T₀) (fI tM) := fun s hs ↦
    ⟨(hTn T₀ (min_le_left _ _)).le.trans (hsm hs), hs.2.eq_or_lt.elim (fun h ↦ h ▸ hthe.le)
      fun h ↦ hs.1.eq_or_lt.elim (fun h0 ↦ h0 ▸ le_rfl) fun h0 ↦ (hbtw s ⟨h0, h⟩).le⟩
  have hγg : ∀ u ∈ Icc (fI T₀) (fI tM), (Γ₀ tM).2 ≤ γ₁ u := fun u hu ↦
    hSa (hτm u hu).1 ⟨hT₀, le_rfl⟩ (hτm u hu).1.2
  have hφn : fS t₁ - γ₁ (fI t₁) ≤ 0 := by
    linarith [(hp t₁ ht₁).2.2, hγg (fI t₁) (hseg t₁ ⟨ht₁.1.le, hth.1.le⟩)]
  have hφp : 0 ≤ fS th - γ₁ (fI th) := by
    rw [hthe]; have hγM : fS tM = γ₁ (fI tM) := hγo tM ⟨hT₀, le_rfl⟩
    change 0 ≤ fS th - γ₁ (fI tM); rw [← hγM]; exact sub_nonneg.mpr hSh
  obtain ⟨s₂, hs₂, hs₂e⟩ := intermediate_value_Icc (f := fun s ↦ fS s - γ₁ (fI s)) hth.1.le
    ((continuous_snd.comp hΓc).continuousOn.sub (hγc.comp
      (hfIc.continuousOn.mono (Icc_subset_Icc ht₁.1.le le_rfl))
      fun s hs ↦ hseg s ⟨ht₁.1.le.trans hs.1, hs.2⟩)) ⟨hφn, hφp⟩
  let r₂ := Function.invFunOn fI (Icc T₀ tM) (fI s₂)
  have hs₂m := hτm (fI s₂) (hseg s₂ ⟨ht₁.1.le.trans hs₂.1, hs₂.2⟩)
  exact twoSided_periodic_absurd hq hsol hmem hbot
    (sub_pos.mpr (lt_of_le_of_lt hs₂m.1.2 (ht₁.1.trans_le hs₂.1)))
    (by rw [show r₂ + (s₂ - r₂) = s₂ by ring]; exact Prod.ext hs₂m.2.symm (sub_eq_zero.mp hs₂e))
/-- **Global infection supremum of `heteroclinicOrbit`** (§3.5, line 643):
`sSup (Set.range fun t ↦ (Γ₀ t).1) = I^0_M`. -/
theorem heteroclinicOrbit_sSup_fst_eq_peakI {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus
    hRint hR hρ hρ₁.le hq) : sSup (Set.range fun t ↦ (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1)
    = heteroclinicPeakI hRint hR hρ hρ₁.le hq :=
  le_antisymm (csSup_le (range_nonempty _) (by
    rintro _ ⟨t, rfl⟩; exact heteroclinicOrbit_fst_le_peakI hRint hR hρ hρ₁ hq hfoc t))
    (le_csSup ⟨heteroclinicPeakI hRint hR hρ hρ₁.le hq, by
      rintro _ ⟨t, rfl⟩; exact heteroclinicOrbit_fst_le_peakI hRint hR hρ hρ₁ hq hfoc t⟩
      ⟨hetPT hRint hR hρ hρ₁.le hq, rfl⟩)
/-- First nullcline crossing time `t^ε_M` of `perturbedTrajectory Rnat Rint ρ hq ε`. -/
noncomputable def perturbedPeakTime (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε : ℝ) : ℝ :=
  let x := pertX Rnat Rint ρ hq ε; sInf {t : ℝ | 0 ≤ t ∧ (x t).2 ≤ 1 / envR̂ Rnat Rint q (x t).1}
theorem perturbedPeakTime_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (ε : ℝ) :
    perturbedPeakTime Rnat Rint ρ hq ε = let x := perturbedTrajectory Rnat Rint ρ hq ε; sInf {t : ℝ
    | 0 ≤ t ∧ (x t).2 ≤ 1 / upperEnvelopeR0 Rnat Rint q (x t).1} := by rfl
/-- Perturbed peak point `M_ε = x_ε(t^ε_M)` of `O_ε = (ε, 1 - ε)` on `S = 1 / R̂⁰(I)`. -/
noncomputable def perturbedPeak (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε : ℝ) : ℝ × ℝ := pertX Rnat Rint ρ hq ε (perturbedPeakTime Rnat Rint ρ hq ε)
theorem perturbedPeak_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (ε : ℝ) :
    perturbedPeak Rnat Rint ρ hq ε = perturbedTrajectory Rnat Rint ρ hq ε (perturbedPeakTime Rnat
    Rint ρ hq ε) := by rfl
/-- Full rising-arc phase-plane graph `γ_ε : [ε, I^ε_M] → ℝ` of `O_ε` up to `perturbedPeak`. -/
noncomputable def perturbedArcGraph (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε I : ℝ) : ℝ :=
  let x := pertX Rnat Rint ρ hq ε; let tM := perturbedPeakTime Rnat Rint ρ hq ε
  (x (Function.invFunOn (fun t ↦ (x t).1) (Icc 0 tM) I)).2
theorem perturbedArcGraph_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε I : ℝ) :
    perturbedArcGraph Rnat Rint ρ hq ε I =
      let x := perturbedTrajectory Rnat Rint ρ hq ε
      let tM := perturbedPeakTime Rnat Rint ρ hq ε
      (x (Function.invFunOn (fun t ↦ (x t).1) (Icc 0 tM) I)).2 := by rfl
/-- Specification of `perturbedPeakTime` and `perturbedPeak` for `ε ∈ (0, 1 - 1 / Rint)`. -/
theorem perturbedPeak_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) :
    let x := perturbedTrajectory Rnat Rint ρ hq ε
    let tM := perturbedPeakTime Rnat Rint ρ hq ε
    let M_ε := perturbedPeak Rnat Rint ρ hq ε
    0 < tM ∧ M_ε ∈ sirSimplex ∧ M_ε ∈ openPosQuadrant ∧
      (∀ t ∈ Ico 0 tM, 1 / upperEnvelopeR0 Rnat Rint q (x t).1 < (x t).2) ∧
      M_ε.2 = 1 / upperEnvelopeR0 Rnat Rint q M_ε.1 ∧
      StrictMonoOn (fun t ↦ (x t).1) (Icc 0 tM) ∧
      (∀ t ∈ Icc 0 tM, (1 - (x t).2) * ρ - (x t).1 < 0) ∧
      (endemicContinuumEq hRint hR hρ hρ₁.le hq 0).1 < M_ε.1 := by
  intro x tM M_ε; have hinv : 0 < 1 / Rint := div_pos zero_lt_one (by linarith)
  have hxs := pertX_fwd (by linarith) hR.le hρ.le hρ₁.le hq hε.1.le (by linarith [hε.2])
  have hx0 : x 0 ∈ openPosQuadrant := by simpa [x] using ⟨hε.1, by linarith [hε.2]⟩
  have hxo := isPositivelyInvariant_envelopeSIRField_openPosQuadrant (by linarith) hR.le hρ.le hq x
    (hxs.mono_domain (subset_univ _)) hx0
  have hab0 : 1 / envR̂ Rnat Rint q (x 0).1 < (x 0).2 := by
    rw [show x 0 = (ε, 1 - ε) from perturbedTrajectory_zero Rnat Rint ρ hq ε]
    exact one_div_envR0_lt (by linarith) hR.le hq (by linarith [hε.2])
  obtain ⟨t₁, ht₁p, ht₁l, ht₁e, hm, ht₁E⟩ := exists_nullcline_crossing_of_isEnvelopeFocus hRint hR
    hρ hρ₁ hq hfoc (hxs.mono_domain (subset_univ _)) hx0 hab0
  have htMe : tM = t₁ := sInf_first_le_eq ht₁p.le ht₁e.le fun s hs ↦ not_le_of_gt (ht₁l s hs)
  rw [← htMe] at ht₁p ht₁l ht₁e hm ht₁E
  have hln0 : (1 - (x 0).2) * ρ - (x 0).1 < 0 := by
    rw [show x 0 = (ε, 1 - ε) from perturbedTrajectory_zero Rnat Rint ρ hq ε]; nlinarith [hε.1]
  have h0_le : 1 - (x 0).1 / ρ ≤ (x 0).2 := by
    have := (lt_div_iff₀ hρ).mpr (sub_neg.mp hln0); linarith
  exact ⟨ht₁p, hxs.mem_domain ht₁p.le, hxo tM ht₁p.le, ht₁l, ht₁e, hm,
    fun t ht ↦ envelope_above_endemic_line_of_Icc hRint hR.le hρ hρ₁ hq
      ((hxs.mono_domain (subset_univ _)).restrict_Icc ht₁p.le) (fun s hs ↦ (hxo s hs.1).1.le)
      (fun s hs ↦ hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht₁e.ge) fun h ↦ (ht₁l s ⟨hs.1, h⟩).le) hln0 ht,
    ht₁E h0_le⟩
/-- Regularity, graph parameterization, and above-line geometry of `perturbedArcGraph`. -/
theorem perturbedArcGraph_spec {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) :
    let x := perturbedTrajectory Rnat Rint ρ hq ε
    let tM := perturbedPeakTime Rnat Rint ρ hq ε
    let M_ε := perturbedPeak Rnat Rint ρ hq ε
    let γ := perturbedArcGraph Rnat Rint ρ hq ε
    γ ε = 1 - ε ∧ γ M_ε.1 = M_ε.2 ∧ ContinuousOn γ (Icc ε M_ε.1) ∧
      (∀ t ∈ Icc 0 tM, (x t).2 = γ (x t).1) ∧
      (∀ I ∈ Icc ε M_ε.1, (1 - γ I) * ρ - I < 0) ∧
      (∀ I ∈ Ico ε M_ε.1, 1 / upperEnvelopeR0 Rnat Rint q I < γ I ∧
        HasDerivWithinAt γ (envelopePhaseSlope Rnat Rint ρ q I (γ I)) (Icc ε M_ε.1) I) := by
  intro x tM M_ε γ
  obtain ⟨htM, _, _, ht_lt, _, hm, hln, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  have hinv_p : 0 < 1 / Rint := div_pos zero_lt_one (by linarith)
  have hxl := (pertX_fwd (by linarith) hR.le hρ.le hρ₁.le hq hε.1.le
    (by linarith [hε.2])).restrict_Icc htM.le
  obtain ⟨hγo, hγc, hτm, hγd⟩ := curveGraph_on_Icc (by linarith) hR.le hq htM.le hxl.continuousOn
    (fun s hs ↦ hxl.hasDerivWithinAt hs) hm
  have hf0 : (x 0).1 = ε := by simp [x]
  have hfM : (x tM).1 = M_ε.1 := rfl
  rw [hf0, hfM] at hγc hτm hγd
  refine ⟨by dsimp [γ, perturbedArcGraph]; simpa [x] using (hγo 0 ⟨le_rfl, htM.le⟩).symm,
    by dsimp [γ, perturbedArcGraph]; exact (hγo tM ⟨htM.le, le_rfl⟩).symm, hγc, hγo,
    fun I hI ↦ ?_, fun I hI ↦ ?_⟩
  · obtain ⟨hτ, hr⟩ := hτm I hI; have hl := hln _ hτ
    dsimp only [γ, perturbedArcGraph, x, tM] at hr hl ⊢; rwa [hr] at hl
  · obtain ⟨hτ, hr⟩ := hτm I ⟨hI.1, hI.2.le⟩
    have hτl : Function.invFunOn (fun t ↦ (x t).1) (Icc 0 tM) I < tM :=
      lt_of_le_of_ne hτ.2 fun heq ↦ hI.2.ne (by rw [← hr, heq, hfM])
    have hab : 1 / envR̂ Rnat Rint q I < γ I := by have := ht_lt _ ⟨hτ.1, hτl⟩; rwa [hr] at this
    exact ⟨hab, hγd I ⟨hI.1, hI.2.le⟩ (hε.1.trans_le hI.1) hab⟩
/-- **Convergence of perturbed focus peaks `M_ε → M₀`** (Appendix 6.4, line 1221). -/
theorem tendsto_perturbedPeak {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ
    hρ₁.le hq) : Tendsto (perturbedPeak Rnat Rint ρ hq) (𝓝[>] 0) (𝓝 (heteroclinicPeak hRint hR hρ
    hρ₁.le hq)) := by
  have hb := hPb hRint hR hρ; have hanc := heteroclinicAnchorS_spec hRint hR hρ hρ₁.le hq
  obtain ⟨hsol0, hmem0, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  obtain ⟨ht0p, _, _, hall0, hcr0, _, hln0, _⟩ := heteroclinicPeak_spec hRint hR hρ hρ₁ hq hfoc
  obtain ⟨δ₀, hδ₀, hp0⟩ := peak_post_dec hRint hR.le hq hsol0 (fun s _ ↦ (hmem0 s).2) hcr0
    (hln0 _ le_rfl)
  let i₀ := hI0 Rnat Rint ρ; let p₀ := (i₀, heteroclinicAnchorS hRint hR hρ hρ₁.le hq)
  let t₀ := hetPT hRint hR hρ hρ₁.le hq
  let Φ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun z ↦ cFlow Rnat Rint ρ hq z.1 z.2
  have hΦc : Continuous Φ := (cFlow Rnat Rint ρ hq).cont'
  let ψ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ envR̂ Rnat Rint q (Φ z).1 * (Φ z).2 - 1
  have hψc : Continuous ψ := (((continuous_upperEnvelopeR0 Rnat Rint hq).comp
    (continuous_fst.comp hΦc)).mul (continuous_snd.comp hΦc)).sub continuous_const
  let δε := min (hE0 Rint) i₀; have hδεp : 0 < δε := lt_min hb.2.2.2.1 hb.2.2.2.2.2.1
  have hδεl : δε < 1 - 1 / Rint := (min_le_left _ _).trans_lt <| by
    rw [heteroclinicEps0_def, heteroclinicS0_def]; linarith [hb.1]
  let p : ℝ → ℝ × ℝ := fun ε ↦ (i₀, pertG Rnat Rint ρ hq ε i₀)
  let τ : ℝ → ℝ := fun ε ↦ perturbedPeakTime Rnat Rint ρ hq ε - pertT Rnat Rint ρ hq ε
  have hp_lim : Tendsto p (𝓝[>] 0) (𝓝 p₀) := tendsto_const_nhds.prodMk_nhds hanc.2.2.2.2
  have hεp : ∀ ε ∈ Ioo 0 δε, 0 < τ ε ∧ ψ (τ ε, p ε) = 0 ∧ (∀ s ∈ Ico 0 (τ ε), 0 < ψ (s, p ε)) ∧
      perturbedPeak Rnat Rint ρ hq ε = Φ (τ ε, p ε) := fun ε hε ↦ by
    have hsp := perturbedInitGraph_spec hRint hR hρ hρ₁.le hq hε
    have hpk := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc ⟨hε.1, hε.2.trans hδεl⟩
    set t' := pertT Rnat Rint ρ hq ε; set tM := perturbedPeakTime Rnat Rint ρ hq ε
    have hsh : ∀ s, pertX Rnat Rint ρ hq ε (s + t') = Φ (s, p ε) :=
      fun s ↦ pert_shift_flow hRint hR hρ hρ₁.le hq hε s
    have ht'l : t' < tM := by_contra fun hge ↦ by
      have hbd := one_div_envR0_lt (I := (pertX Rnat Rint ρ hq ε tM).1) (zero_lt_one.trans hRint)
        hR.le hq (hb.1.trans (hsp.2.2.2.2.2.1 tM ⟨hpk.1.le, not_lt.mp hge⟩).1)
      rw [← perturbedPeak_def] at hbd; exact absurd hpk.2.2.2.2.1 hbd.ne'
    have hpke : perturbedPeak Rnat Rint ρ hq ε = Φ (τ ε, p ε) := by
      rw [perturbedPeak_def, ← hsh (τ ε)]; dsimp [τ]; rw [sub_add_cancel]
    have hψz : ψ (τ ε, p ε) = 0 := by
      dsimp [ψ]; rw [← hpke, hpk.2.2.2.2.1, mul_one_div_cancel
        (envR0_pos (zero_lt_one.trans hRint) hR.le hq _).ne', sub_self]
    exact ⟨sub_pos.mpr ht'l, hψz, fun s hs ↦ envRS_sub_pos (zero_lt_one.trans hRint) hR.le hq (by
      simpa only [hsh s] using hpk.2.2.2.1 (s + t')
        ⟨add_nonneg hs.1 hsp.1.le, (lt_sub_iff_add_lt.mp hs.2)⟩), hpke⟩
  have hτ_lim : Tendsto τ (𝓝[>] 0) (𝓝 t₀) := Metric.tendsto_nhds.mpr fun r hr ↦ by
    let r' := min (r / 2) (min (t₀ / 2) (δ₀ / 2))
    have hr'p : 0 < r' := lt_min (half_pos hr) (lt_min (half_pos ht0p) (half_pos hδ₀))
    have hr't : r' ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr'd : r' < δ₀ :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀))
    obtain ⟨U, V, _, hVo, hKu, hp0V, hUV⟩ := generalized_tube_lemma
      (s := Icc (0 : ℝ) (t₀ - r')) isCompact_Icc isCompact_singleton (isOpen_Ioi.preimage hψc)
      (fun z hz ↦ by
        change (0 : ℝ) < ψ z
        rw [show z = (z.1, p₀) from Prod.ext rfl (mem_singleton_iff.mp hz.2)]
        exact envRS_sub_pos (zero_lt_one.trans hRint) hR.le hq
          (hall0 z.1 (hz.1.2.trans_lt (sub_lt_self t₀ hr'p))))
    have hW : {q : ℝ × ℝ | ψ (t₀ + r', q) < 0} ∈ 𝓝 p₀ :=
      ((hψc.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
        (Iio_mem_nhds (hp0 (t₀ + r') ⟨lt_add_of_pos_right t₀ hr'p, add_le_add_right hr'd.le t₀⟩).1))
    filter_upwards [Ioo_mem_nhdsGT hδεp, hp_lim.eventually (hVo.mem_nhds (hp0V rfl)),
      hp_lim.eventually hW] with ε hε hpV hpW
    obtain ⟨hτp, hψτ, hψb, _⟩ := hεp ε hε
    have hlo : t₀ - r' < τ ε := by_contra fun hle ↦
      (hUV ⟨hKu ⟨hτp.le, not_lt.mp hle⟩, hpV⟩).ne' hψτ
    have hhi : τ ε < t₀ + r' := by_contra fun hge ↦ (not_lt.mp hge).eq_or_lt.elim
      (fun heq ↦ by
        have : ψ (t₀ + r', p ε) < 0 := hpW; rw [heq, hψτ] at this; exact lt_irrefl 0 this)
      fun hgt ↦ not_lt_of_ge (hψb (t₀ + r') ⟨add_nonneg ht0p.le hr'p.le, hgt⟩).le hpW
    rw [Real.dist_eq]
    exact (abs_lt.mpr ⟨neg_lt_sub_iff_lt_add'.mpr (add_comm (τ ε) r' ▸ sub_lt_iff_lt_add'.mp hlo),
      sub_lt_iff_lt_add'.mpr (add_comm t₀ r' ▸ hhi)⟩).trans
      ((min_le_left _ _).trans_lt (half_lt_self hr))
  have hΦl : Tendsto (fun ε ↦ Φ (τ ε, p ε)) (𝓝[>] 0)
      (𝓝 (heteroclinicPeak hRint hR hρ hρ₁.le hq)) := by
    simpa only [Function.comp_def, Φ, t₀, p₀, i₀, heteroclinicPeak_def, heteroclinicOrbit] using
      hΦc.continuousAt.tendsto.comp (hτ_lim.prodMk_nhds hp_lim)
  exact hΦl.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hδεp) fun ε hε ↦ (hεp ε hε).2.2.2.symm)

/-! ### 5. Lifting Rising Envelope Arcs to Exact Preisach Solutions and Post-Peak Hysteresis Gap -/
private lemma pState_upper {I : ℝ → ℝ} {T t : ℝ} (hm : MonotoneOn I (Icc 0 T)) (ht : t ∈ Icc 0 T)
    {α : ℝ × ℝ} (hα : α ∈ preisachTriangle) :
    preisachState (upperEnvelopeState (I 0)) I t α = upperEnvelopeState (I t) α := by
  classical
  by_cases h2 : α.2 ≤ I t
  · rw [preisachState_eq_one_of_ge ht.1 hα.2.1 h2]; simp [upperEnvelopeState_def, h2]
  have hlt : ∀ τ ∈ Icc 0 t, I τ < α.2 := fun τ hτ ↦
    (hm ⟨hτ.1, hτ.2.trans ht.2⟩ ht hτ.2).trans_lt (not_le.mp h2)
  rw [preisachState_eq_relayOp, relayOp_def,
    show upperEnvelopeState (I t) α = 0 by simp [upperEnvelopeState_def, h2]]
  split_ifs with _ h3
  · rfl
  · exact absurd h3.choose_spec.2.1 (not_le_of_gt (hlt _ h3.choose_spec.1))
  · simp [upperEnvelopeState_def, not_le_of_gt (hlt 0 ⟨le_rfl, ht.1⟩)]
private lemma pOp_upper {Rnat Rint : ℝ} (q : ℝ × ℝ → ℝ) {r₀ I : _} {t : ℝ}
    (hst : ∀ α ∈ preisachTriangle, preisachState r₀ I t α = upperEnvelopeState (I t) α) :
    preisachOp Rnat Rint q r₀ I t = envR̂ Rnat Rint q (I t) := by
  classical
  rw [preisachOp_def, upperEnvelopeR0_def]
  have hsI : ∫ α in preisachTriangle, q α * upperEnvelopeState (I t) α =
      ∫ α in preisachUpperSubtriangle (I t), q α := by
    rw [← integral_indicator measurableSet_preisachTriangle,
      ← integral_indicator (measurableSet_preisachUpperSubtriangle (I t))]
    congr 1; ext α; by_cases hα : α ∈ preisachTriangle <;> by_cases h2 : α.2 ≤ I t <;>
      simp [hα, h2, upperEnvelopeState_def]
  rw [← hsI]; congr 2
  exact setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ by rw [hst α hα]
/-- **Lifting monotone rising envelope trajectories to exact coupled SIR–Preisach solutions**. -/
theorem isPreisachSIRSolutionOn_of_monotone_envelope {Rnat Rint ρ T : ℝ} (q : ℝ × ℝ → ℝ) {x : ℝ →
    ℝ × ℝ} (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) sirSimplex (x 0) T x)
    (hmono : MonotoneOn (fun s ↦ (x s).1) (Icc 0 T)) :
    let r₀ := upperEnvelopeState (x 0).1
    let I := fun s ↦ (x s).1
    let S := fun s ↦ (x s).2
    IsCompatibleInit (I 0) r₀ ∧
      (∀ t ∈ Icc 0 T, ∀ α ∈ preisachTriangle,
        preisachState r₀ I t α = upperEnvelopeState (I t) α) ∧
      (∀ t ∈ Icc 0 T, preisachOp Rnat Rint q r₀ I t = upperEnvelopeR0 Rnat Rint q (I t)) ∧
      IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ I S T :=
  let hst := fun _ ht _ hα ↦ pState_upper hmono ht hα; let hop := fun t ht ↦ pOp_upper q (hst t ht)
  ⟨isCompatibleInit_upperEnvelopeState _, hst, hop,
    continuous_fst.comp_continuousOn hx.continuousOn,
    continuous_snd.comp_continuousOn hx.continuousOn, fun t ht ↦
    ⟨(hdw1 (hx.hasDerivWithinAt ht)).congr_deriv (by rw [envelopeSIRField_fst, hop t ht]),
     (hdw2 (hx.hasDerivWithinAt ht)).congr_deriv (by rw [envelopeSIRField_snd, hop t ht])⟩⟩
/-- **Lifting `heteroclinicOrbit` on `[t₀, t^0_M]` up to the focus peak**. -/
theorem heteroclinicOrbit_isPreisachSIRSolutionOn_to_peak {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {t₀ : ℝ} (ht₀ : t₀ ≤ heteroclinicPeakTime hRint hR hρ hρ₁.le hq) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let T := heteroclinicPeakTime hRint hR hρ hρ₁.le hq - t₀
    let r₀ := upperEnvelopeState (Γ₀ t₀).1
    (∀ s ∈ Icc 0 T, preisachOp Rnat Rint q r₀ (fun u ↦ (Γ₀ (t₀ + u)).1) s =
        upperEnvelopeR0 Rnat Rint q (Γ₀ (t₀ + s)).1) ∧
      IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ (fun u ↦ (Γ₀ (t₀ + u)).1)
        (fun u ↦ (Γ₀ (t₀ + u)).2) T := by
  intro Γ₀ T r₀; obtain ⟨hsol, hmem, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  obtain ⟨_, _, _, _, _, hm, _, _⟩ := heteroclinicPeak_spec hRint hR hρ hρ₁ hq hfoc
  have hl := isPreisachSIRSolutionOn_of_monotone_envelope q (x := fun u ↦ Γ₀ (t₀ + u))
    ⟨sub_nonneg.mpr ht₀, rfl, fun _ _ ↦ (hmem _).1,
      fun u _ ↦ (shift_sol hsol t₀ u).hasDerivWithinAt⟩
    fun u hu v hv _ ↦ hm.monotoneOn (mem_Iic.mpr (by linarith [hu.2]))
      (mem_Iic.mpr (by linarith [hv.2])) (by linarith)
  rw [show upperEnvelopeState (Γ₀ (t₀ + 0)).1 = r₀ by rw [add_zero]] at hl
  exact ⟨hl.2.2.1, hl.2.2.2⟩
/-- **Global Preisach lifting of `heteroclinicOrbit` when `I` is nondecreasing on `ℝ`**. -/
theorem heteroclinicOrbit_isPreisachSIRSolution_of_monotone {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hmono : Monotone fun t ↦ (heteroclinicOrbit hRint hR hρ hρ₁.le hq t).1) (t₀ : ℝ) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let r₀ := upperEnvelopeState (Γ₀ t₀).1
    (∀ s ≥ 0, preisachOp Rnat Rint q r₀ (fun u ↦ (Γ₀ (t₀ + u)).1) s =
        upperEnvelopeR0 Rnat Rint q (Γ₀ (t₀ + s)).1) ∧
      IsPreisachSIRSolution Rnat Rint ρ q r₀ (fun u ↦ (Γ₀ (t₀ + u)).1)
        (fun u ↦ (Γ₀ (t₀ + u)).2) := by
  intro Γ₀ r₀; obtain ⟨hsol, _, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  have hd := shift_sol hsol t₀
  have hc := continuous_iff_continuousAt.mpr fun u ↦ (hd u).continuousAt
  have hop : ∀ s ≥ 0, preisachOp Rnat Rint q r₀ (fun u ↦ (Γ₀ (t₀ + u)).1) s =
      envR̂ Rnat Rint q (Γ₀ (t₀ + s)).1 := fun s hs ↦ pOp_upper q fun α hα ↦ by
    simpa [add_zero] using pState_upper (I := fun u ↦ (Γ₀ (t₀ + u)).1) (T := s)
      (fun u _ v _ _ ↦ hmono (by linarith)) ⟨hs, le_rfl⟩ hα
  exact ⟨hop, (continuous_fst.comp hc).continuousOn, (continuous_snd.comp hc).continuousOn,
    fun s hs ↦ ⟨(hd1 (hd s)).hasDerivWithinAt.congr_deriv (by rw [envelopeSIRField_fst, hop s hs]),
      (hd2 (hd s)).hasDerivWithinAt.congr_deriv (by rw [envelopeSIRField_snd, hop s hs])⟩⟩
/-- **Lifting `perturbedTrajectory` on `[0, t^ε_M]` up to `perturbedPeak`** (`\label{bc2}`). -/
theorem perturbedTrajectory_isPreisachSIRSolutionOn_to_peak {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) :
    let x := perturbedTrajectory Rnat Rint ρ hq ε
    let tM := perturbedPeakTime Rnat Rint ρ hq ε
    let r₀ := upperEnvelopeState ε
    (∀ t ∈ Icc 0 tM, ∀ α ∈ preisachTriangle,
        preisachState r₀ (fun s ↦ (x s).1) t α = upperEnvelopeState (x t).1 α) ∧
      (∀ t ∈ Icc 0 tM, preisachOp Rnat Rint q r₀ (fun s ↦ (x s).1) t =
        upperEnvelopeR0 Rnat Rint q (x t).1) ∧
      IsPreisachSIRSolutionOn Rnat Rint ρ q r₀ (fun s ↦ (x s).1) (fun s ↦ (x s).2) tM := by
  intro x tM r₀; obtain ⟨htM, _, _, _, _, hm, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  have hl := isPreisachSIRSolutionOn_of_monotone_envelope q ((pertX_fwd (by linarith) hR.le hρ.le
    hρ₁.le hq hε.1.le (by linarith [hε.2, div_pos zero_lt_one (by linarith : 0 < Rint)])
    ).restrict_Icc htM.le) hm.monotoneOn
  simpa only [x, perturbedTrajectory_zero, r₀] using And.intro hl.2.1 (And.intro hl.2.2.1 hl.2.2.2)
/-- **Post-peak hysteresis gap on `heteroclinicOrbit`** (§3.5 line 670 erratum). -/
theorem heteroclinicOrbit_postPeak_hysteresis_gap {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) :
    let Γ₀ := heteroclinicOrbit hRint hR hρ hρ₁.le hq
    let tM := heteroclinicPeakTime hRint hR hρ hρ₁.le hq
    let I_M := heteroclinicPeakI hRint hR hρ hρ₁.le hq
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    (∃ δ > 0, ∀ t ∈ Ioc tM (tM + δ), E₀.1 < (Γ₀ t).1 ∧ (Γ₀ t).1 < I_M) ∧
      ∀ t₀ ≤ tM, ∀ t > tM, (Γ₀ t).1 < I_M →
        preisachOp Rnat Rint q (upperEnvelopeState (Γ₀ t₀).1) (fun u ↦ (Γ₀ (t₀ + u)).1) (t - t₀)
          < upperEnvelopeR0 Rnat Rint q (Γ₀ t).1 := by
  intro Γ₀ tM I_M E₀; obtain ⟨hsol, hmem, _, _⟩ := heteroclinicOrbit_spec hRint hR hρ hρ₁ hq
  obtain ⟨_, hMs, _, _, hcr, _, hln, hEM⟩ := heteroclinicPeak_spec hRint hR hρ hρ₁ hq hfoc
  obtain ⟨δ₁, hδ₁, hp⟩ := peak_post_dec hRint hR.le hq hsol
    (fun s _ ↦ (hmem s).2) hcr (hln tM le_rfl)
  have hc := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  obtain ⟨δ₂, hδ₂, hEn⟩ := Metric.eventually_nhds_iff.mp ((continuous_fst.comp
    hc).continuousAt.eventually (Ioi_mem_nhds (show E₀.1 < (Γ₀ tM).1 from hEM)))
  refine ⟨⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂), fun t ht ↦ ⟨hEn (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, min_le_right δ₁ (δ₂ / 2)]),
    (hp t ⟨ht.1, by dsimp [tM] at ht ⊢; linarith [ht.2, min_le_left δ₁ (δ₂ / 2)]⟩).2.1⟩⟩,
    fun t₀ ht₀ t ht hlt ↦ ?_⟩
  let Is : ℝ → ℝ := fun u ↦ (Γ₀ (t₀ + u)).1; let r₀ := upperEnvelopeState (Is 0)
  have hT : 0 < t - t₀ := by linarith
  have hIc : Continuous Is := continuous_fst.comp (hc.comp (continuous_const.add continuous_id))
  have hIe : Is (t - t₀) = (Γ₀ t).1 := by dsimp [Is]; rw [add_sub_cancel]
  refine lt_of_le_of_ne (by simpa only [r₀, Is, add_zero, hIe] using (preisachOp_le_upperEnvelopeR0
    hR.le hq hT.le hIc.continuousOn (isCompatibleInit_upperEnvelopeState _)).2) fun heq ↦ ?_
  have hz := (preisachOp_eq_upperEnvelopeR0_iff hR hq hT.le hIc.continuousOn
    (isCompatibleInit_upperEnvelopeState _)).mp (by simpa only [r₀, Is, add_zero, hIe] using heq)
  obtain ⟨um, _, hum⟩ := isCompact_Icc.exists_isMinOn ⟨tM, le_rfl, ht.le⟩
    (f := fun s ↦ (Γ₀ s).1) (continuous_fst.comp hc).continuousOn
  let m := (Γ₀ um).1; have hm : 0 < m := (hmem um).2.1
  have hmt : m ≤ (Γ₀ t).1 := hum ⟨ht.le, le_rfl⟩
  have hM1 : I_M ≤ 1 := by
    have := mem_sirSimplex_iff.mp hMs; dsimp [I_M, heteroclinicPeakI]; linarith
  let B := Icc (m / 3) (2 * m / 3) ×ˢ Icc ((2 * (Γ₀ t).1 + I_M) / 3) (((Γ₀ t).1 + 2 * I_M) / 3)
  have hBs : B ⊆ preisachTriangle := fun α hα ↦ ⟨by linarith [hα.1.1],
    by linarith [hα.1.2, hα.2.1], by linarith [hα.2.2]⟩
  have hB1 : ∀ α ∈ B, |preisachState r₀ Is (t - t₀) α - upperEnvelopeState (Is (t - t₀)) α| = 1 :=
    fun α hα ↦ by
      classical
      have h1 : preisachState r₀ Is (t - t₀) α = 1 := by
        rw [preisachState_eq_relayOp]
        refine relayOp_eq_one_of_exists (hBs hα).2.1 ⟨tM - t₀, ⟨sub_nonneg.mpr ht₀, by linarith⟩,
          by dsimp [Is]; rw [add_sub_cancel]; change _ ≤ I_M; linarith [hα.2.2], fun τ hτ ↦ ?_⟩
        have hmin : m ≤ (Γ₀ (t₀ + τ)).1 := hum ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        dsimp [Is]; linarith [hα.1.2]
      simp [h1, hIe, upperEnvelopeState_def, show ¬ α.2 ≤ (Γ₀ t).1 by linarith [hα.2.1]]
  have hge := setIntegral_mono_set (((integrableOn_of_isCompatibleInit
    (isCompatibleInit_preisachState hT.le hIc.continuousOn
      (isCompatibleInit_upperEnvelopeState (Is 0)))).sub
    (integrableOn_of_isCompatibleInit (isCompatibleInit_upperEnvelopeState (Is (t - t₀))))).norm)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hBs)
  have hBi : ∫ α in B, |preisachState r₀ Is (t - t₀) α - upperEnvelopeState (Is (t - t₀)) α| =
      (m / 3) * ((I_M - (Γ₀ t).1) / 3) := by
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hB1, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]; ring
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hge
  change ∫ α in B, _ ≤ ∫ α in preisachTriangle, _ at hge
  nlinarith [mul_pos (by positivity : 0 < m / 3) (by linarith : 0 < (I_M - (Γ₀ t).1) / 3)]

end Papers.arxiv_2103_07989
