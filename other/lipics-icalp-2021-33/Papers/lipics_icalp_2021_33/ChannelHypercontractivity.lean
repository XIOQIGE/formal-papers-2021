module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_icalp_2021_33.Basic
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Channel Hypercontractivity and Small-Set Expansion

This module formalizes the discrete memoryless channel and hypercontractivity framework from
Section 3 of Bogdanov–Prakriya (ICALP 2021):

- Weighted `L^p` norms `lpNormPMF` over finite probability mass functions, together with Hölder's
  inequality and exponent monotonicity.
- Discrete memoryless channels (`Channel`), their binary and `n`-fold products (`Channel.prod`,
  `Channel.pi`), and channel composition (`Channel.comp`).
- **Definition 13**: `(p, q)`-hypercontractivity `IsHypercontractive` of a channel `(U, V)`:
  `𝔼[f(U) g(V)] ≤ ‖f(U)‖_{p'} ‖g(V)‖_q` where `p' = p / (p - 1)`.
- **Fact 14**: Tensorization of hypercontractivity for binary and `n`-fold independent products.
- **Theorem 15**: Hypercontractivity of the binary erasure channel `BEC(e)` for all `0 ≤ e ≤ 1/2`
  and `1 < q ≤ p` with `(q - 1) / (p - 1) ≥ 1 - e` (together with a counterexample at
  `e = 9/10, p = 2, q = 11/10` showing the hypothesis `e ≤ 1/2` is necessary).
- **Fact 16**: Data-processing / composition of hypercontractive channels.
- **Claim 17**: Small-set expansion `Pr[U ∈ A] ≤ ρ^{p/q} / θ^p` for `(p, q)`-hypercontractive
  channels.
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section LpNormPMF

variable {α : Type*} [Fintype α]

/-- The `L^p` norm `‖f‖_p = (∑ x, μ(x) |f(x)|^p)^(1/p)` with respect to a finite PMF `μ`. -/
noncomputable def lpNormPMF (μ : PMF α) (p : ℝ) (f : α → ℝ) : ℝ :=
  (∑ x : α, (μ x).toReal * |f x| ^ p) ^ p⁻¹

theorem lpNormPMF_nonneg (μ : PMF α) (p : ℝ) (f : α → ℝ) : 0 ≤ lpNormPMF μ p f := by
  unfold lpNormPMF
  refine Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ ?_) _
  exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)

theorem lpNormPMF_rpow (μ : PMF α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    lpNormPMF μ p f ^ p = ∑ x : α, (μ x).toReal * |f x| ^ p := by
  unfold lpNormPMF
  refine Real.rpow_inv_rpow (Finset.sum_nonneg fun x _ ↦ ?_) hp
  exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)

theorem lpNormPMF_of_nonneg (μ : PMF α) (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    lpNormPMF μ p f = (∑ x : α, (μ x).toReal * f x ^ p) ^ p⁻¹ := by
  unfold lpNormPMF
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [abs_of_nonneg (hf x)]

theorem lpNormPMF_abs (μ : PMF α) (p : ℝ) (f : α → ℝ) :
    lpNormPMF μ p (fun x ↦ |f x|) = lpNormPMF μ p f := by
  simp [lpNormPMF]

theorem lpNormPMF_mono (μ : PMF α) {p : ℝ} (hp : 0 < p) {f g : α → ℝ}
    (hfg : ∀ x, |f x| ≤ |g x|) :
    lpNormPMF μ p f ≤ lpNormPMF μ p g := by
  unfold lpNormPMF
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ ?_) ?_ (inv_nonneg.mpr hp.le)
  · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  · refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact Real.rpow_le_rpow (abs_nonneg _) (hfg x) hp.le

theorem lpNormPMF_one (μ : PMF α) (f : α → ℝ) :
    lpNormPMF μ 1 f = ∑ x : α, (μ x).toReal * |f x| := by
  simp [lpNormPMF]

/-- Weighted Hölder's inequality over a finite probability mass function. -/
theorem sum_mul_le_lpNormPMF_mul (μ : PMF α) {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : α → ℝ) :
    ∑ x : α, (μ x).toReal * |f x * g x| ≤ lpNormPMF μ p f * lpNormPMF μ q g := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hrew :
      (∑ x : α, (μ x).toReal * |f x * g x|) =
        ∑ x : α, ((μ x).toReal ^ p⁻¹ * |f x|) * ((μ x).toReal ^ q⁻¹ * |g x|) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_mul]
    have hμ : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
    have hpow : (μ x).toReal ^ p⁻¹ * (μ x).toReal ^ q⁻¹ = (μ x).toReal := by
      by_cases hx : (μ x).toReal = 0
      · rw [hx, Real.zero_rpow (inv_ne_zero hp.ne'), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne hμ (Ne.symm hx)), hpq.inv_add_inv_eq_one,
          Real.rpow_one]
    calc (μ x).toReal * (|f x| * |g x|)
        = ((μ x).toReal ^ p⁻¹ * (μ x).toReal ^ q⁻¹) * (|f x| * |g x|) := by rw [hpow]
      _ = ((μ x).toReal ^ p⁻¹ * |f x|) * ((μ x).toReal ^ q⁻¹ * |g x|) := by ring
  rw [hrew]
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun x : α ↦ (μ x).toReal ^ p⁻¹ * |f x|)
    (fun x : α ↦ (μ x).toReal ^ q⁻¹ * |g x|) hpq
  have hnonnegL : ∀ x : α, 0 ≤ (μ x).toReal ^ p⁻¹ * |f x| := fun x ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (abs_nonneg _)
  have hnonnegR : ∀ x : α, 0 ≤ (μ x).toReal ^ q⁻¹ * |g x| := fun x ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (abs_nonneg _)
  have hL :
      (∑ x : α, abs ((μ x).toReal ^ p⁻¹ * |f x|) ^ p) ^ p⁻¹ = lpNormPMF μ p f := by
    unfold lpNormPMF
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (hnonnegL x), Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (abs_nonneg _), Real.rpow_inv_rpow ENNReal.toReal_nonneg hp.ne']
  have hR :
      (∑ x : α, abs ((μ x).toReal ^ q⁻¹ * |g x|) ^ q) ^ q⁻¹ = lpNormPMF μ q g := by
    unfold lpNormPMF
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [abs_of_nonneg (hnonnegR x), Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (abs_nonneg _), Real.rpow_inv_rpow ENNReal.toReal_nonneg hq.ne']
  simpa only [one_div, hL, hR] using hholder

/-- Monotonicity of weighted `L^p` norms with respect to the exponent `0 < q ≤ p`. -/
theorem lpNormPMF_le_of_exponent_le (μ : PMF α) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (f : α → ℝ) :
    lpNormPMF μ q f ≤ lpNormPMF μ p f := by
  by_cases hEq : q = p
  · subst hEq; exact le_rfl
  · have hlt : q < p := lt_of_le_of_ne hqp hEq
    have hr : 1 < p / q := (one_lt_div hq).mpr hlt
    have hr_conj : (p / q).HolderConjugate ((p / q) / (p / q - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hr, by
        have hne : p / q - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
        have hp0 : p ≠ 0 := (hq.trans hlt).ne'
        have hq0 : q ≠ 0 := hq.ne'
        field_simp
        ring⟩
    have hsum1 : ∑ x : α, (μ x).toReal = 1 := Cslib.Probability.PMF.sum_toReal μ
    have hH := sum_mul_le_lpNormPMF_mul μ hr_conj (fun x ↦ |f x| ^ q) (fun _ ↦ 1)
    have hLHS :
        (∑ x : α, (μ x).toReal * |(|f x| ^ q * 1)|) = ∑ x : α, (μ x).toReal * |f x| ^ q := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hRHS1 : lpNormPMF μ (p / q) (fun x ↦ |f x| ^ q) = lpNormPMF μ p f ^ q := by
      unfold lpNormPMF
      have hinner :
          (∑ x : α, (μ x).toReal * |(|f x| ^ q)| ^ (p / q)) =
            ∑ x : α, (μ x).toReal * |f x| ^ p := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq.ne']
      rw [hinner, ← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _))]
      congr 1
      field_simp
    have hRHS2 : lpNormPMF μ ((p / q) / (p / q - 1)) (fun _ ↦ 1) = 1 := by
      unfold lpNormPMF
      simp [hsum1]
    rw [hLHS, hRHS1, hRHS2, mul_one] at hH
    have hp0 : 0 < p := hq.trans hlt
    have hgoal : (∑ x : α, (μ x).toReal * |f x| ^ q) ^ q⁻¹ ≤ (lpNormPMF μ p f ^ q) ^ q⁻¹ :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)) hH
        (inv_nonneg.mpr hq.le)
    rw [Real.rpow_rpow_inv (lpNormPMF_nonneg μ p f) hq.ne'] at hgoal
    exact hgoal

/-- `L^p` norm of a `{0, 1}`-valued indicator function is the event probability to the `1/p`. -/
theorem lpNormPMF_indicator (μ : PMF α) {p : ℝ} (hp : p ≠ 0) (P : α → Prop) [DecidablePred P] :
    lpNormPMF μ p (fun x ↦ if P x then (1 : ℝ) else 0) =
      (∑ x : α, if P x then (μ x).toReal else 0) ^ p⁻¹ := by
  unfold lpNormPMF
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P x <;> simp [hx, Real.zero_rpow hp]

end LpNormPMF

section Channels

/-- A discrete memoryless channel from finite input alphabet `α` to finite output alphabet `β`,
equipped with an input distribution `input : PMF α`. -/
@[ext]
structure Channel (α β : Type*) [Fintype α] [Fintype β] where
  /-- Input distribution `U`. -/
  input : PMF α
  /-- Transition kernel `V | U`. -/
  kernel : α → PMF β

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Output marginal distribution `V` of a channel `C`. -/
noncomputable def Channel.output (C : Channel α β) : PMF β :=
  C.input.bind C.kernel

@[simp]
theorem Channel.output_eq (C : Channel α β) : C.output = C.input.bind C.kernel := by
  simp [Channel.output]

/-- Joint expectation `𝔼_{U, V}[f(U) g(V)]` under channel `C`. -/
noncomputable def Channel.expectJoint (C : Channel α β) (f : α → ℝ) (g : β → ℝ) : ℝ :=
  ∑ u : α, (C.input u).toReal * ∑ v : β, (C.kernel u v).toReal * (f u * g v)

theorem Channel.expectJoint_le_abs (C : Channel α β) (f : α → ℝ) (g : β → ℝ) :
    C.expectJoint f g ≤ C.expectJoint (fun u ↦ |f u|) (fun v ↦ |g v|) := by
  unfold Channel.expectJoint
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← abs_mul]
  exact le_abs_self _

/-- **Definition 13 (Hypercontractivity)**: for `1 < p` and `1 ≤ q ≤ p`, a channel `C` is
`(p, q)`-hypercontractive if `𝔼[f(U) g(V)] ≤ ‖f(U)‖_{p'} ‖g(V)‖_q` for all `f, g`, where
`p' = p / (p - 1)` is the Hölder conjugate of `p`. -/
def IsHypercontractive (C : Channel α β) (p q : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ),
    C.expectJoint f g ≤ lpNormPMF C.input (p / (p - 1)) f * lpNormPMF C.output q g

theorem IsHypercontractive.of_nonneg {C : Channel α β} {p q : ℝ}
    (h : ∀ (f : α → ℝ) (g : β → ℝ), (∀ u, 0 ≤ f u) → (∀ v, 0 ≤ g v) →
      C.expectJoint f g ≤ lpNormPMF C.input (p / (p - 1)) f * lpNormPMF C.output q g) :
    IsHypercontractive C p q := by
  intro f g
  calc C.expectJoint f g
      ≤ C.expectJoint (fun u ↦ |f u|) (fun v ↦ |g v|) := C.expectJoint_le_abs f g
    _ ≤ lpNormPMF C.input (p / (p - 1)) (fun u ↦ |f u|) *
        lpNormPMF C.output q (fun v ↦ |g v|) :=
          h _ _ (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    _ = lpNormPMF C.input (p / (p - 1)) f * lpNormPMF C.output q g := by
          rw [lpNormPMF_abs, lpNormPMF_abs]

/-- Monotonicity of hypercontractivity in `q`: if `C` is `(p, q₁)`-hypercontractive and
`0 < q₁ ≤ q₂`, then `C` is `(p, q₂)`-hypercontractive. -/
theorem IsHypercontractive.mono_right {C : Channel α β} {p q₁ q₂ : ℝ}
    (hC : IsHypercontractive C p q₁) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    IsHypercontractive C p q₂ := by
  intro f g
  exact (hC f g).trans (mul_le_mul_of_nonneg_left
    (lpNormPMF_le_of_exponent_le C.output hq₁ hq g) (lpNormPMF_nonneg _ _ _))

/-- Binary independent product of two channels `C₁` and `C₂`. -/
noncomputable def Channel.prod {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] (C₁ : Channel α₁ β₁) (C₂ : Channel α₂ β₂) :
    Channel (α₁ × α₂) (β₁ × β₂) where
  input := C₁.input.bind fun u₁ ↦ C₂.input.map (u₁, ·)
  kernel := fun u ↦ (C₁.kernel u.1).bind fun v₁ ↦ (C₂.kernel u.2).map (v₁, ·)

theorem Channel.prod_input_apply {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] (C₁ : Channel α₁ β₁) (C₂ : Channel α₂ β₂) (u : α₁ × α₂) :
    (C₁.prod C₂).input u = C₁.input u.1 * C₂.input u.2 := by
  classical
  simp only [Channel.prod, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single u.1]
  · rw [Finset.sum_eq_single u.2]
    · simp
    · intro b _ hb
      have hne : u ≠ (u.1, b) := fun h ↦ hb (congrArg Prod.snd h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ u.2) h
  · intro a _ ha
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun b _ ↦ ?_))
    have hne : u ≠ (a, b) := fun h ↦ ha (congrArg Prod.fst h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ u.1) h

theorem Channel.prod_kernel_apply {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] (C₁ : Channel α₁ β₁) (C₂ : Channel α₂ β₂)
    (u : α₁ × α₂) (v : β₁ × β₂) :
    (C₁.prod C₂).kernel u v = C₁.kernel u.1 v.1 * C₂.kernel u.2 v.2 := by
  classical
  simp only [Channel.prod, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single v.1]
  · rw [Finset.sum_eq_single v.2]
    · simp
    · intro b _ hb
      have hne : v ≠ (v.1, b) := fun h ↦ hb (congrArg Prod.snd h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ v.2) h
  · intro a _ ha
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun b _ ↦ ?_))
    have hne : v ≠ (a, b) := fun h ↦ ha (congrArg Prod.fst h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ v.1) h

theorem Channel.prod_output_apply {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] (C₁ : Channel α₁ β₁) (C₂ : Channel α₂ β₂) (v : β₁ × β₂) :
    (C₁.prod C₂).output v = C₁.output v.1 * C₂.output v.2 := by
  simp only [Channel.output, PMF.bind_apply, tsum_fintype, Channel.prod_input_apply,
    Channel.prod_kernel_apply, Fintype.sum_prod_type]
  calc ∑ u₁ : α₁, ∑ u₂ : α₂, C₁.input u₁ * C₂.input u₂ * (C₁.kernel u₁ v.1 * C₂.kernel u₂ v.2)
      = ∑ u₁ : α₁, ∑ u₂ : α₂, (C₁.input u₁ * C₁.kernel u₁ v.1) *
          (C₂.input u₂ * C₂.kernel u₂ v.2) := by
            refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by ring
    _ = (∑ u₁ : α₁, C₁.input u₁ * C₁.kernel u₁ v.1) *
          (∑ u₂ : α₂, C₂.input u₂ * C₂.kernel u₂ v.2) := by
            rw [Finset.sum_mul_sum]

/-- **Fact 14 (Binary tensorization)**: the independent product of two `(p, q)`-hypercontractive
channels is `(p, q)`-hypercontractive (for any `p > 1` and `q > 0`). -/
theorem IsHypercontractive.prod {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] {C₁ : Channel α₁ β₁} {C₂ : Channel α₂ β₂} {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q)
    (h₁ : IsHypercontractive C₁ p q) (h₂ : IsHypercontractive C₂ p q) :
    IsHypercontractive (C₁.prod C₂) p q := by
  refine IsHypercontractive.of_nonneg fun f g hf hg ↦ ?_
  have hp' : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  let F : α₁ → ℝ := fun u₁ ↦ lpNormPMF C₂.input (p / (p - 1)) (fun u₂ ↦ f (u₁, u₂))
  let G : β₁ → ℝ := fun v₁ ↦ lpNormPMF C₂.output q (fun v₂ ↦ g (v₁, v₂))
  have hexp :
      (C₁.prod C₂).expectJoint f g =
        ∑ u₁ : α₁, (C₁.input u₁).toReal *
          ∑ v₁ : β₁, (C₁.kernel u₁ v₁).toReal *
            C₂.expectJoint (fun u₂ ↦ f (u₁, u₂)) (fun v₂ ↦ g (v₁, v₂)) := by
    unfold Channel.expectJoint
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    simp_rw [Channel.prod_input_apply, Channel.prod_kernel_apply, ENNReal.toReal_mul,
      Fintype.sum_prod_type]
    calc ∑ u₂ : α₂, (C₁.input u₁).toReal * (C₂.input u₂).toReal *
          ∑ v₁ : β₁, ∑ v₂ : β₂, (C₁.kernel u₁ v₁).toReal * (C₂.kernel u₂ v₂).toReal *
            (f (u₁, u₂) * g (v₁, v₂))
        = (C₁.input u₁).toReal *
            ∑ u₂ : α₂, ∑ v₁ : β₁, (C₁.kernel u₁ v₁).toReal *
              ((C₂.input u₂).toReal * ∑ v₂ : β₂, (C₂.kernel u₂ v₂).toReal *
                (f (u₁, u₂) * g (v₁, v₂))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
              rw [mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
      _ = (C₁.input u₁).toReal *
            ∑ v₁ : β₁, (C₁.kernel u₁ v₁).toReal *
              ∑ u₂ : α₂, (C₂.input u₂).toReal *
                ∑ v₂ : β₂, (C₂.kernel u₂ v₂).toReal * (f (u₁, u₂) * g (v₁, v₂)) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
              rw [← Finset.mul_sum]
  have hstep1 : (C₁.prod C₂).expectJoint f g ≤ C₁.expectJoint F G := by
    rw [hexp]
    unfold Channel.expectJoint
    refine Finset.sum_le_sum fun u₁ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun v₁ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact h₂ (fun u₂ ↦ f (u₁, u₂)) (fun v₂ ↦ g (v₁, v₂))
  have hstep2 : C₁.expectJoint F G ≤ lpNormPMF C₁.input (p / (p - 1)) F * lpNormPMF C₁.output q G :=
    h₁ F G
  have hFnorm : lpNormPMF C₁.input (p / (p - 1)) F =
      lpNormPMF (C₁.prod C₂).input (p / (p - 1)) f := by
    unfold lpNormPMF
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    have hF0 : 0 ≤ F u₁ := lpNormPMF_nonneg _ _ _
    rw [abs_of_nonneg hF0, lpNormPMF_rpow C₂.input hp'.ne']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Channel.prod_input_apply, ENNReal.toReal_mul, mul_assoc]
  have hGnorm : lpNormPMF C₁.output q G = lpNormPMF (C₁.prod C₂).output q g := by
    unfold lpNormPMF
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    have hG0 : 0 ≤ G v₁ := lpNormPMF_nonneg _ _ _
    rw [abs_of_nonneg hG0, lpNormPMF_rpow C₂.output hq.ne']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [Channel.prod_output_apply, ENNReal.toReal_mul, mul_assoc]
  rw [hFnorm, hGnorm] at hstep2
  exact hstep1.trans hstep2

/-- Hypercontractivity is preserved under equivalences of input and output alphabets. -/
theorem IsHypercontractive.equiv {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] {C₁ : Channel α₁ β₁} {C₂ : Channel α₂ β₂}
    (eα : α₁ ≃ α₂) (eβ : β₁ ≃ β₂)
    (hin : ∀ u, C₂.input (eα u) = C₁.input u)
    (hker : ∀ u v, C₂.kernel (eα u) (eβ v) = C₁.kernel u v)
    {p q : ℝ} (hC₁ : IsHypercontractive C₁ p q) :
    IsHypercontractive C₂ p q := by
  have hout : ∀ v, C₂.output (eβ v) = C₁.output v := by
    intro v
    simp only [Channel.output, PMF.bind_apply, tsum_fintype]
    rw [← Equiv.sum_comp eα]
    refine Finset.sum_congr rfl fun u _ ↦ by rw [hin u, hker u v]
  intro f g
  have hexp : C₂.expectJoint f g = C₁.expectJoint (f ∘ eα) (g ∘ eβ) := by
    unfold Channel.expectJoint
    rw [← Equiv.sum_comp eα]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hin u]
    congr 1
    rw [← Equiv.sum_comp eβ]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hker u v]; rfl
  have hL : lpNormPMF C₂.input (p / (p - 1)) f = lpNormPMF C₁.input (p / (p - 1)) (f ∘ eα) := by
    unfold lpNormPMF
    congr 1
    rw [← Equiv.sum_comp eα]
    refine Finset.sum_congr rfl fun u _ ↦ by rw [hin u]; rfl
  have hR : lpNormPMF C₂.output q g = lpNormPMF C₁.output q (g ∘ eβ) := by
    unfold lpNormPMF
    congr 1
    rw [← Equiv.sum_comp eβ]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hout v]; rfl
  rw [hexp, hL, hR]
  exact hC₁ (f ∘ eα) (g ∘ eβ)

/-- `n`-fold independent product of channels over a finite index type `ι`. -/
noncomputable def Channel.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (C : ∀ i, Channel (α i) (β i)) :
    Channel (∀ i, α i) (∀ i, β i) where
  input := Cslib.Probability.PMF.pi (fun i ↦ (C i).input)
  kernel := fun u ↦ Cslib.Probability.PMF.pi (fun i ↦ (C i).kernel (u i))

@[simp]
theorem Channel.pi_input {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (C : ∀ i, Channel (α i) (β i)) :
    (Channel.pi C).input = Cslib.Probability.PMF.pi (fun i ↦ (C i).input) := by
  simp [Channel.pi]

@[simp]
theorem Channel.pi_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (C : ∀ i, Channel (α i) (β i)) (u : ∀ i, α i) :
    (Channel.pi C).kernel u = Cslib.Probability.PMF.pi (fun i ↦ (C i).kernel (u i)) := by
  simp [Channel.pi]

/-- Any channel on a subsingleton input/output pair is `(p, q)`-hypercontractive. -/
theorem IsHypercontractive.of_subsingleton
    [Subsingleton α] [Subsingleton β] [Nonempty α] [Nonempty β]
    (C : Channel α β) {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    IsHypercontractive C p q := by
  have hp' : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨u₀⟩ := ‹Nonempty α›
  obtain ⟨v₀⟩ := ‹Nonempty β›
  have hiu : C.input u₀ = 1 := by
    have h1 := C.input.tsum_coe
    rw [tsum_fintype, Finset.sum_eq_single u₀] at h1
    · exact h1
    · intro u _ hu; exact absurd (Subsingleton.elim u u₀) hu
    · intro h; exact absurd (Finset.mem_univ u₀) h
  have hkv : C.kernel u₀ v₀ = 1 := by
    have h1 := (C.kernel u₀).tsum_coe
    rw [tsum_fintype, Finset.sum_eq_single v₀] at h1
    · exact h1
    · intro v _ hv; exact absurd (Subsingleton.elim v v₀) hv
    · intro h; exact absurd (Finset.mem_univ v₀) h
  have hov : C.output v₀ = 1 := by
    have h1 := C.output.tsum_coe
    rw [tsum_fintype, Finset.sum_eq_single v₀] at h1
    · exact h1
    · intro v _ hv; exact absurd (Subsingleton.elim v v₀) hv
    · intro h; exact absurd (Finset.mem_univ v₀) h
  refine IsHypercontractive.of_nonneg fun f g hf hg ↦ ?_
  have hexp : C.expectJoint f g = f u₀ * g v₀ := by
    unfold Channel.expectJoint
    rw [Finset.sum_eq_single u₀, Finset.sum_eq_single v₀]
    · simp [hiu, hkv]
    · intro v _ hv; exact absurd (Subsingleton.elim v v₀) hv
    · intro h; exact absurd (Finset.mem_univ v₀) h
    · intro u _ hu; exact absurd (Subsingleton.elim u u₀) hu
    · intro h; exact absurd (Finset.mem_univ u₀) h
  have hL : lpNormPMF C.input (p / (p - 1)) f = f u₀ := by
    rw [lpNormPMF_of_nonneg _ _ hf, Finset.sum_eq_single u₀]
    · rw [hiu, ENNReal.toReal_one, one_mul, Real.rpow_rpow_inv (hf u₀) hp'.ne']
    · intro u _ hu; exact absurd (Subsingleton.elim u u₀) hu
    · intro h; exact absurd (Finset.mem_univ u₀) h
  have hR : lpNormPMF C.output q g = g v₀ := by
    rw [lpNormPMF_of_nonneg _ _ hg, Finset.sum_eq_single v₀]
    · rw [hov, ENNReal.toReal_one, one_mul, Real.rpow_rpow_inv (hg v₀) hq.ne']
    · intro v _ hv; exact absurd (Subsingleton.elim v v₀) hv
    · intro h; exact absurd (Finset.mem_univ v₀) h
  rw [hexp, hL, hR]

/-- **Fact 14 (`n`-fold tensorization)**: an independent product of `(p, q)`-hypercontractive
channels over any finite index type `ι` is `(p, q)`-hypercontractive. -/
theorem IsHypercontractive.pi.{u, v, w} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type v} {β : ι → Type w}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (C : ∀ i, Channel (α i) (β i))
    {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hC : ∀ i, IsHypercontractive (C i) p q) :
    IsHypercontractive (Channel.pi C) p q := by
  suffices ∀ (n : ℕ) (α' : Fin n → Type v) (β' : Fin n → Type w)
      [∀ i, Fintype (α' i)] [∀ i, Fintype (β' i)]
      (C' : ∀ i, Channel (α' i) (β' i)), (∀ i, IsHypercontractive (C' i) p q) →
      IsHypercontractive (Channel.pi C') p q by
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let C' : ∀ k : Fin (Fintype.card ι), Channel (α (e k)) (β (e k)) := fun k ↦ C (e k)
    have hC' : IsHypercontractive (Channel.pi C') p q :=
      this (Fintype.card ι) (fun k ↦ α (e k)) (fun k ↦ β (e k)) C' (fun k ↦ hC (e k))
    let eα : (∀ k, α (e k)) ≃ (∀ i, α i) := Equiv.piCongrLeft α e
    let eβ : (∀ k, β (e k)) ≃ (∀ i, β i) := Equiv.piCongrLeft β e
    refine hC'.equiv eα eβ (fun u ↦ ?_) (fun u v ↦ ?_)
    · simp only [Channel.pi, Cslib.Probability.PMF.pi_apply]
      rw [← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      change (C (e k)).input (Equiv.piCongrLeft α e u (e k)) = (C (e k)).input (u k)
      rw [Equiv.piCongrLeft_apply_apply]
    · simp only [Channel.pi, Cslib.Probability.PMF.pi_apply]
      rw [← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      change (C (e k)).kernel (Equiv.piCongrLeft α e u (e k)) (Equiv.piCongrLeft β e v (e k)) =
        (C (e k)).kernel (u k) (v k)
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  intro n
  induction n with
  | zero =>
    intro α' β' _ _ C' _
    exact IsHypercontractive.of_subsingleton (Channel.pi C') hp hq
  | succ n ih =>
    intro α' β' _ _ C' hC'
    have htail : IsHypercontractive (Channel.pi (fun i : Fin n ↦ C' i.succ)) p q :=
      ih (fun i ↦ α' i.succ) (fun i ↦ β' i.succ) (fun i ↦ C' i.succ) (fun i ↦ hC' i.succ)
    have hprod := (hC' 0).prod hp hq htail
    let eα : (α' 0 × (∀ i : Fin n, α' i.succ)) ≃ (∀ i : Fin (n + 1), α' i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun u ↦ (u 0, fun i ↦ u i.succ)
        left_inv := fun ⟨a, f⟩ ↦ by ext <;> rfl
        right_inv := fun u ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    let eβ : (β' 0 × (∀ i : Fin n, β' i.succ)) ≃ (∀ i : Fin (n + 1), β' i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨a, f⟩ ↦ by ext <;> rfl
        right_inv := fun v ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    refine hprod.equiv eα eβ (fun u ↦ ?_) (fun u v ↦ ?_)
    · simp only [Channel.pi, Channel.prod_input_apply, Cslib.Probability.PMF.pi_apply,
        Fin.prod_univ_succ]
      rfl
    · simp only [Channel.pi, Channel.prod_kernel_apply, Cslib.Probability.PMF.pi_apply,
        Fin.prod_univ_succ]
      rfl

/-- **Definition 13 / Fact 16**: composition of a channel `C : Channel α β` with a second kernel
`K : β → PMF γ`, forming the Markov chain `U → V → W`. -/
noncomputable def Channel.comp (C : Channel α β) (K : β → PMF γ) : Channel α γ where
  input := C.input
  kernel := fun u ↦ (C.kernel u).bind K

@[simp]
theorem Channel.comp_input (C : Channel α β) (K : β → PMF γ) :
    (C.comp K).input = C.input := by
  simp [Channel.comp]

@[simp]
theorem Channel.comp_kernel (C : Channel α β) (K : β → PMF γ) (u : α) :
    (C.comp K).kernel u = (C.kernel u).bind K := by
  simp [Channel.comp]

theorem Channel.comp_output (C : Channel α β) (K : β → PMF γ) :
    (C.comp K).output = C.output.bind K := by
  simp [Channel.comp, Channel.output, PMF.bind_bind]

/-- **Fact 16 (Composition / Data Processing)**: if `(U, V)` is `(p, q)`-hypercontractive (`q ≥ 1`)
and `U → V → W` is a Markov chain, then `(U, W)` is `(p, q)`-hypercontractive. -/
theorem IsHypercontractive.comp {C : Channel α β} {K : β → PMF γ} {p q : ℝ}
    (hq : 1 ≤ q) (hC : IsHypercontractive C p q) :
    IsHypercontractive (C.comp K) p q := by
  refine IsHypercontractive.of_nonneg fun f g hf hg ↦ ?_
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let gbar : β → ℝ := fun v ↦ ∑ w : γ, (K v w).toReal * g w
  have hgbar_nonneg : ∀ v, 0 ≤ gbar v := fun v ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg w)
  have hexp : (C.comp K).expectJoint f g = C.expectJoint f gbar := by
    unfold Channel.expectJoint Channel.comp
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    have hbind := Cslib.Probability.PMF.sum_bind_mul (C.kernel u) K (fun w ↦ f u * g w)
    rw [hbind]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [gbar]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  have hstep1 : (C.comp K).expectJoint f g ≤ lpNormPMF C.input (p / (p - 1)) f *
      lpNormPMF C.output q gbar := by
    rw [hexp]
    exact hC f gbar
  have hjensen : ∀ v, gbar v ^ q ≤ ∑ w : γ, (K v w).toReal * g w ^ q := by
    intro v
    have h1 := lpNormPMF_le_of_exponent_le (K v) zero_lt_one hq g
    rw [lpNormPMF_one, lpNormPMF_of_nonneg _ _ hg] at h1
    have habs : (∑ w : γ, (K v w).toReal * |g w|) = gbar v :=
      Finset.sum_congr rfl fun w _ ↦ by rw [abs_of_nonneg (hg w)]
    rw [habs] at h1
    have hpow := Real.rpow_le_rpow (hgbar_nonneg v) h1 hqpos.le
    rwa [Real.rpow_inv_rpow (Finset.sum_nonneg fun w _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hg w) _)) hqpos.ne'] at hpow
  have hnorm : lpNormPMF C.output q gbar ≤ lpNormPMF (C.comp K).output q g := by
    rw [lpNormPMF_of_nonneg _ _ hgbar_nonneg, lpNormPMF_of_nonneg _ _ hg]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun v _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hgbar_nonneg v) _)) ?_
      (inv_nonneg.mpr hqpos.le)
    calc ∑ v : β, (C.output v).toReal * gbar v ^ q
        ≤ ∑ v : β, (C.output v).toReal * ∑ w : γ, (K v w).toReal * g w ^ q :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hjensen v) ENNReal.toReal_nonneg
      _ = ∑ w : γ, ((C.comp K).output w).toReal * g w ^ q := by
          rw [Channel.comp_output]
          exact (Cslib.Probability.PMF.sum_bind_mul C.output K (fun w ↦ g w ^ q)).symm
  exact hstep1.trans (mul_le_mul_of_nonneg_left hnorm (lpNormPMF_nonneg _ _ _))

/-- **Claim 17 (Small-set expansion)**: if `C` is `(p, q)`-hypercontractive (`p > 1, q > 0`),
`Pr[V ∈ B] = ρ`, and `A = {u | Pr[V ∈ B | U = u] ≥ θ}` (`θ > 0`), then
`Pr[U ∈ A] ≤ ρ^(p/q) / θ^p`. -/
theorem small_set_expansion {C : Channel α β} {p q θ : ℝ} (hp : 1 < p) (hq : 0 < q) (hθ : 0 < θ)
    (hC : IsHypercontractive C p q)
    (B : β → Prop) [DecidablePred B]
    (A : α → Prop) [DecidablePred A]
    (hA : ∀ u, A u → θ ≤ ∑ v : β, if B v then (C.kernel u v).toReal else 0) :
    (∑ u : α, if A u then (C.input u).toReal else 0) ≤
      (∑ v : β, if B v then (C.output v).toReal else 0) ^ (p / q) / θ ^ p := by
  let pA : ℝ := ∑ u : α, if A u then (C.input u).toReal else 0
  let pB : ℝ := ∑ v : β, if B v then (C.output v).toReal else 0
  have hpA0 : 0 ≤ pA := Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity
  have hpB0 : 0 ≤ pB := Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  have hp0 : 0 < p := by linarith
  have hp' : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  let f : α → ℝ := fun u ↦ if A u then 1 else 0
  let g : β → ℝ := fun v ↦ if B v then 1 else 0
  have hhc := hC f g
  rw [lpNormPMF_indicator C.input hp'.ne' A, lpNormPMF_indicator C.output hq.ne' B] at hhc
  have hlower : θ * pA ≤ C.expectJoint f g := by
    dsimp only [pA]
    rw [Finset.mul_sum]
    unfold Channel.expectJoint
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hu : A u
    · simp only [hu, ↓reduceIte, f, one_mul]
      have hsumB :
          (∑ v : β, (C.kernel u v).toReal * g v) =
            ∑ v : β, if B v then (C.kernel u v).toReal else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ by by_cases hv : B v <;> simp [g, hv]
      rw [hsumB, mul_comm]
      exact mul_le_mul_of_nonneg_left (hA u hu) ENNReal.toReal_nonneg
    · simp [hu, f]
  have hineq : θ * pA ≤ pA ^ (p / (p - 1))⁻¹ * pB ^ q⁻¹ := hlower.trans hhc
  change pA ≤ pB ^ (p / q) / θ ^ p
  by_cases hpAz : pA = 0
  · rw [hpAz]; positivity
  · have hpApos : 0 < pA := lt_of_le_of_ne hpA0 (Ne.symm hpAz)
    have hexp_split : pA = pA ^ (p / (p - 1))⁻¹ * pA ^ p⁻¹ := by
      rw [← Real.rpow_add hpApos]
      have hsum : (p / (p - 1))⁻¹ + p⁻¹ = 1 := by
        have hpne : p ≠ 0 := hp0.ne'
        field_simp
        ring
      rw [hsum, Real.rpow_one]
    have hmul : θ * pA ^ p⁻¹ ≤ pB ^ q⁻¹ := by
      have h1 : pA ^ (p / (p - 1))⁻¹ * (θ * pA ^ p⁻¹) ≤ pA ^ (p / (p - 1))⁻¹ * pB ^ q⁻¹ := by
        calc pA ^ (p / (p - 1))⁻¹ * (θ * pA ^ p⁻¹)
            = θ * (pA ^ (p / (p - 1))⁻¹ * pA ^ p⁻¹) := by ring
          _ = θ * pA := by rw [← hexp_split]
          _ ≤ pA ^ (p / (p - 1))⁻¹ * pB ^ q⁻¹ := hineq
      exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hpApos _)
    have hpow := Real.rpow_le_rpow (mul_nonneg hθ.le (Real.rpow_nonneg hpA0 _)) hmul hp0.le
    rw [Real.mul_rpow hθ.le (Real.rpow_nonneg hpA0 _), Real.rpow_inv_rpow hpA0 hp0.ne',
      ← Real.rpow_mul hpB0, inv_mul_eq_div] at hpow
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hθ _)).mpr (by simpa [mul_comm] using hpow)

end Channels

section BEC

/-- Auxiliary scalar inequality: for `0 ≤ θ ≤ 1` and `0 ≤ v ≤ u`,
`(u^(1 + θ) - v^(1 + θ)) / (1 + θ) ≤ (u - v) * ((u + v) / 2)^θ`. -/
private theorem rpow_sub_le_mul_mid {θ u v : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hv : 0 ≤ v) (hvu : v ≤ u) :
    (u ^ (1 + θ) - v ^ (1 + θ)) / (1 + θ) ≤ (u - v) * ((u + v) / 2) ^ θ := by
  by_cases hEq : v = u
  · subst hEq; simp
  have hvlt : v < u := lt_of_le_of_ne hvu hEq
  have h1θ : 0 < 1 + θ := by linarith
  let Φ : ℝ → ℝ := fun x ↦ (x - v) * ((x + v) / 2) ^ θ - (x ^ (1 + θ) - v ^ (1 + θ)) / (1 + θ)
  have hΦv : Φ v = 0 := by simp [Φ]
  have hcont : ContinuousOn Φ (Set.Icc v u) := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ (x - v) * ((x + v) / 2) ^ θ) (Set.Icc v u) := by
      refine (continuous_id.sub continuous_const).continuousOn.mul ?_
      refine ContinuousOn.rpow_const ((continuous_id.add continuous_const).div_const 2).continuousOn
        fun x hx ↦ ?_
      right; exact hθ0
    have hc2 : ContinuousOn (fun x : ℝ ↦ (x ^ (1 + θ) - v ^ (1 + θ)) / (1 + θ)) (Set.Icc v u) := by
      refine ContinuousOn.div_const ?_ _
      refine (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h1θ.le).sub
        continuousOn_const
    exact hc1.sub hc2
  have hderiv : ∀ x ∈ Set.Ioo v u, 0 ≤ deriv Φ x := by
    intro x hx
    have hxpos : 0 < x := lt_of_le_of_lt hv hx.1
    have hmid : 0 < (x + v) / 2 := by linarith
    have hd_mid : HasDerivAt (fun t : ℝ ↦ (t + v) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).add_const v).div_const 2
    have hd_pow : HasDerivAt (fun t : ℝ ↦ ((t + v) / 2) ^ θ)
        (θ * ((x + v) / 2) ^ (θ - 1) * (1 / 2)) x := by
      convert hd_mid.rpow_const (p := θ) (Or.inl hmid.ne') using 1
      ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - v) * ((t + v) / 2) ^ θ)
        (1 * ((x + v) / 2) ^ θ + (x - v) * (θ * ((x + v) / 2) ^ (θ - 1) * (1 / 2))) x :=
      ((hasDerivAt_id x).sub_const v).mul hd_pow
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ (1 + θ) - v ^ (1 + θ)) / (1 + θ))
        (((1 + θ) * x ^ ((1 + θ) - 1)) / (1 + θ)) x := by
      have hxp := (hasDerivAt_id x).rpow_const (p := 1 + θ) (Or.inl hxpos.ne')
      simpa using (hxp.sub_const (v ^ (1 + θ))).div_const (1 + θ)
    have hdΦ : HasDerivAt Φ
        (1 * ((x + v) / 2) ^ θ + (x - v) * (θ * ((x + v) / 2) ^ (θ - 1) * (1 / 2)) -
          ((1 + θ) * x ^ ((1 + θ) - 1)) / (1 + θ)) x := hd1.sub hd2
    rw [hdΦ.deriv]
    have hsimp2 : ((1 + θ) * x ^ ((1 + θ) - 1)) / (1 + θ) = x ^ θ := by
      have h1 : (1 + θ) - 1 = θ := by ring
      rw [h1, mul_div_cancel_left₀ _ h1θ.ne']
    rw [one_mul, hsimp2]
    -- Show `((x + v)/2)^θ + (x - v) * (θ/2) * ((x + v)/2)^(θ - 1) - x^θ ≥ 0`.
    let t : ℝ := ((x + v) / 2) / x
    have htpos : 0 < t := div_pos hmid hxpos
    have hxt : (x + v) / 2 = t * x := by dsimp only [t]; field_simp
    have hxv : (x - v) / 2 = (1 - t) * x := by
      dsimp only [t]
      field_simp
      ring
    have hamgm : t ^ (1 - θ) ≤ (1 - θ) * t + θ := by
      have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ1) hθ0 htpos.le
        zero_le_one (by ring : (1 - θ) + θ = 1)
      simpa using h
    have hpow_t : t ^ θ + θ * (1 - t) * t ^ (θ - 1) = t ^ (θ - 1) * ((1 - θ) * t + θ) := by
      have h1 : t ^ θ = t ^ (θ - 1) * t := by
        rw [← Real.rpow_add_one htpos.ne', sub_add_cancel]
      rw [h1]
      ring
    have hge1 : 1 ≤ t ^ θ + θ * (1 - t) * t ^ (θ - 1) := by
      rw [hpow_t]
      calc (1 : ℝ) = t ^ (θ - 1) * t ^ (1 - θ) := by
            rw [← Real.rpow_add htpos]
            have h0 : (θ - 1) + (1 - θ) = 0 := by ring
            rw [h0, Real.rpow_zero]
        _ ≤ t ^ (θ - 1) * ((1 - θ) * t + θ) :=
            mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg htpos.le _)
    have hscale : x ^ θ ≤ (t * x) ^ θ + (x - v) * (θ * (t * x) ^ (θ - 1) * (1 / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hge1 (Real.rpow_nonneg hxpos.le θ)
      rw [one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [Real.mul_rpow htpos.le hxpos.le, Real.mul_rpow htpos.le hxpos.le]
      have hxpow : x ^ (θ - 1) * x = x ^ θ := by
        rw [← Real.rpow_add_one hxpos.ne', sub_add_cancel]
      have hxv2 : x - v = 2 * ((1 - t) * x) := by linarith [hxv]
      rw [hxv2]
      calc (t ^ θ + θ * (1 - t) * t ^ (θ - 1)) * x ^ θ
          = t ^ θ * x ^ θ + θ * (1 - t) * t ^ (θ - 1) * (x ^ (θ - 1) * x) := by
              rw [hxpow]; ring
        _ = t ^ θ * x ^ θ + 2 * ((1 - t) * x) * (θ * (t ^ (θ - 1) * x ^ (θ - 1)) * (1 / 2)) := by
              ring
    rw [hxt]
    linarith
  have hmono : MonotoneOn Φ (Set.Icc v u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v u) hcont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := lt_of_le_of_lt hv hx.1
      have hmid : 0 < (x + v) / 2 := by linarith
      have hd_mid : HasDerivAt (fun t : ℝ ↦ (t + v) / 2) (1 / 2) x := by
        simpa using ((hasDerivAt_id x).add_const v).div_const 2
      have hd_pow := hd_mid.rpow_const (p := θ) (Or.inl hmid.ne')
      have hd1 := ((hasDerivAt_id x).sub_const v).mul hd_pow
      have hd2 := (((hasDerivAt_id x).rpow_const (p := 1 + θ)
        (Or.inl hxpos.ne')).sub_const (v ^ (1 + θ))).div_const (1 + θ)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hderiv x hx
  have hle := hmono ⟨le_rfl, hvu⟩ ⟨hvu, le_rfl⟩ hvu
  rw [hΦv] at hle
  dsimp only [Φ] at hle
  linarith

/-- Core two-point analytic inequality for `BEC(e)` hypercontractivity (`0 ≤ e ≤ 1/2`):
for `r > 1`, `s = 1 + (r - 1) / (1 - e)`, and `x ∈ [0, 1]`,
`(1 - e) * ((1 + x)^s + (1 - x)^s) / 2 + e ≤ (((1 + x)^r + (1 - x)^r) / 2)^(s / r)`. -/
private theorem bec_two_point_unit {e r x : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hr : 1 < r) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let s := 1 + (r - 1) / (1 - e)
    (1 - e) * ((1 + x) ^ s + (1 - x) ^ s) / 2 + e ≤
      (((1 + x) ^ r + (1 - x) ^ r) / 2) ^ (s / r) := by
  intro s
  have h1e : 0 < 1 - e := by linarith
  have hrpos : 0 < r := by linarith
  have hs_gt : 1 < s := by
    dsimp only [s]
    have : 0 < (r - 1) / (1 - e) := div_pos (by linarith) h1e
    linarith
  have hspos : 0 < s := by linarith
  let θ : ℝ := e / (1 - e)
  have hθ0 : 0 ≤ θ := div_nonneg he0 h1e.le
  have hθ1 : θ ≤ 1 := (div_le_one h1e).mpr (by linarith)
  have hs_eq : s - 1 = (1 + θ) * (r - 1) := by
    dsimp only [s, θ]
    field_simp
    ring
  have hsr_sub : s / r - 1 = θ * (r - 1) / r := by
    have : s - r = θ * (r - 1) := by linarith [hs_eq]
    calc s / r - 1 = (s - r) / r := by field_simp
      _ = θ * (r - 1) / r := by rw [this]
  let A : ℝ → ℝ := fun t ↦ ((1 + t) ^ r + (1 - t) ^ r) / 2
  let Ψ : ℝ → ℝ := fun t ↦ A t ^ (s / r) - ((1 - e) * ((1 + t) ^ s + (1 - t) ^ s) / 2 + e)
  have hΨ0 : Ψ 0 = 0 := by
    dsimp only [Ψ, A]
    norm_num
  have hApos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < A t := by
    intro t ht
    dsimp only [A]
    have h1 : 0 < (1 + t) ^ r := Real.rpow_pos_of_pos (by linarith [ht.1]) r
    have h2 : 0 ≤ (1 - t) ^ r := Real.rpow_nonneg (by linarith [ht.2]) r
    linarith
  have hcont : ContinuousOn Ψ (Set.Icc 0 1) := by
    have hcA : ContinuousOn A (Set.Icc 0 1) := by
      refine ContinuousOn.div_const ?_ 2
      refine (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
        fun _ _ ↦ Or.inr hrpos.le).add ?_
      exact ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
        fun _ _ ↦ Or.inr hrpos.le
    have hc1 : ContinuousOn (fun t ↦ A t ^ (s / r)) (Set.Icc 0 1) :=
      hcA.rpow_const fun _ _ ↦ Or.inr (div_nonneg hspos.le hrpos.le)
    have hc2 : ContinuousOn (fun t ↦ (1 - e) * ((1 + t) ^ s + (1 - t) ^ s) / 2 + e)
        (Set.Icc 0 1) := by
      refine (ContinuousOn.div_const (continuousOn_const.mul ?_) 2).add continuousOn_const
      refine (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
        fun _ _ ↦ Or.inr hspos.le).add ?_
      exact ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
        fun _ _ ↦ Or.inr hspos.le
    exact hc1.sub hc2
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Ψ (s / 2 * (A t ^ (s / r - 1) * ((1 + t) ^ (r - 1) - (1 - t) ^ (r - 1)) -
        (1 - e) * ((1 + t) ^ (s - 1) - (1 - t) ^ (s - 1)))) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hd_p : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ r) (r * (1 + t) ^ (r - 1)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl h1pt.ne')
    have hd_m : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ r) (-(r * (1 - t) ^ (r - 1))) t := by
      have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h := hsub.rpow_const (p := r) (Or.inl h1mt.ne')
      convert h using 1; ring
    have hdA : HasDerivAt A (r / 2 * ((1 + t) ^ (r - 1) - (1 - t) ^ (r - 1))) t := by
      have h := (hd_p.add hd_m).div_const 2
      convert h using 1; ring
    have hdA_pow : HasDerivAt (fun z ↦ A z ^ (s / r))
        (s / 2 * (A t ^ (s / r - 1) * ((1 + t) ^ (r - 1) - (1 - t) ^ (r - 1)))) t := by
      have h := hdA.rpow_const (p := s / r) (Or.inl (hApos t ⟨ht.1.le, ht.2.le⟩).ne')
      convert h using 1
      field_simp
    have hds_p : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ s) (s * (1 + t) ^ (s - 1)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := s) (Or.inl h1pt.ne')
    have hds_m : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ s) (-(s * (1 - t) ^ (s - 1))) t := by
      have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h := hsub.rpow_const (p := s) (Or.inl h1mt.ne')
      convert h using 1; ring
    have hdB : HasDerivAt (fun z ↦ (1 - e) * ((1 + z) ^ s + (1 - z) ^ s) / 2 + e)
        (s / 2 * ((1 - e) * ((1 + t) ^ (s - 1) - (1 - t) ^ (s - 1)))) t := by
      have h := (((hds_p.add hds_m).const_mul (1 - e)).div_const 2).add_const e
      convert h using 1; ring
    have hdΨ := hdA_pow.sub hdB
    convert hdΨ using 1; ring
  have hmono : MonotoneOn Ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      refine mul_nonneg (by positivity) ?_
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      let u : ℝ := (1 + t) ^ (r - 1)
      let v : ℝ := (1 - t) ^ (r - 1)
      have hv0 : 0 ≤ v := Real.rpow_nonneg h1mt.le _
      have hvu : v ≤ u := Real.rpow_le_rpow h1mt.le (by linarith [ht.1]) (by linarith)
      have hu_pow : u ^ (1 + θ) = (1 + t) ^ (s - 1) := by
        dsimp only [u]
        rw [← Real.rpow_mul h1pt.le, mul_comm, hs_eq]
      have hv_pow : v ^ (1 + θ) = (1 - t) ^ (s - 1) := by
        dsimp only [v]
        rw [← Real.rpow_mul h1mt.le, mul_comm, hs_eq]
      have hstep := rpow_sub_le_mul_mid hθ0 hθ1 hv0 hvu
      rw [hu_pow, hv_pow] at hstep
      have h1e_eq : 1 - e = 1 / (1 + θ) := by
        dsimp only [θ]; field_simp; ring
      -- Power-mean monotonicity: `(u + v) / 2 ≤ A t ^ ((r - 1) / r)`.
      have hpm : (u + v) / 2 ≤ A t ^ ((r - 1) / r) := by
        have hfb : ∀ b : Bool, 0 ≤ if b then 1 + t else 1 - t := fun b ↦ by
          cases b <;> simp <;> linarith
        have hpm_aux := lpNormPMF_le_of_exponent_le uniformBoolPMF
          (q := r - 1) (p := r) (by linarith) (by linarith) (fun b ↦ if b then 1 + t else 1 - t)
        rw [lpNormPMF_of_nonneg _ _ hfb, lpNormPMF_of_nonneg _ _ hfb] at hpm_aux
        have hsum_nn : ∀ exp : ℝ, 0 ≤ ∑ b : Bool,
            (uniformBoolPMF b).toReal * (if b then 1 + t else 1 - t) ^ exp := fun exp ↦
          Finset.sum_nonneg fun b _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hfb b) _)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hsum_nn (r - 1)) _)
          hpm_aux (by linarith : 0 ≤ r - 1)
        have hL :
            ((∑ b : Bool, (uniformBoolPMF b).toReal * (if b then 1 + t else 1 - t) ^ (r - 1)) ^
              (r - 1)⁻¹) ^ (r - 1) = (u + v) / 2 := by
          rw [Real.rpow_inv_rpow (hsum_nn (r - 1)) (by linarith)]
          simp only [Fintype.sum_bool, uniformBoolPMF_apply, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true, u, v]
          ring
        have hR :
            ((∑ b : Bool, (uniformBoolPMF b).toReal * (if b then 1 + t else 1 - t) ^ r) ^ r⁻¹) ^
              (r - 1) = A t ^ ((r - 1) / r) := by
          rw [← Real.rpow_mul (hsum_nn r), inv_mul_eq_div]
          congr 1
          simp only [Fintype.sum_bool, uniformBoolPMF_apply, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true, A]
          ring
        rwa [hL, hR] at hpow
      have hpm_θ : ((u + v) / 2) ^ θ ≤ A t ^ (s / r - 1) := by
        calc ((u + v) / 2) ^ θ
            ≤ (A t ^ ((r - 1) / r)) ^ θ :=
              Real.rpow_le_rpow (by linarith) hpm hθ0
          _ = A t ^ (s / r - 1) := by
              rw [← Real.rpow_mul (hApos t ⟨ht.1.le, ht.2.le⟩).le, hsr_sub]
              congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hpm_θ (sub_nonneg.mpr hvu)
      have hfinal : (1 - e) * ((1 + t) ^ (s - 1) - (1 - t) ^ (s - 1)) ≤
          A t ^ (s / r - 1) * ((1 + t) ^ (r - 1) - (1 - t) ^ (r - 1)) := by
        calc (1 - e) * ((1 + t) ^ (s - 1) - (1 - t) ^ (s - 1))
            = ((1 + t) ^ (s - 1) - (1 - t) ^ (s - 1)) / (1 + θ) := by rw [h1e_eq]; ring
          _ ≤ (u - v) * ((u + v) / 2) ^ θ := hstep
          _ ≤ (u - v) * A t ^ (s / r - 1) := hmul
          _ = A t ^ (s / r - 1) * ((1 + t) ^ (r - 1) - (1 - t) ^ (r - 1)) := by ring
      linarith
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  rw [hΨ0] at hle
  dsimp only [Ψ, A] at hle
  linarith

/-- Binary erasure channel `BEC(e)` with uniform Boolean input `U ~ Unif({0, 1})` and output
`V ∈ Option Bool` (`some b` with probability `1 - e`, `none` for `⊥` with probability `e`). -/
noncomputable def becChannel (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) : Channel Bool (Option Bool) where
  input := uniformBoolPMF
  kernel := fun b ↦ PMF.ofFintype
    (fun o : Option Bool ↦ match o with
      | none => ENNReal.ofReal e
      | some c => if c = b then ENNReal.ofReal (1 - e) else 0)
    (by
      cases b <;> simp only [Fintype.sum_option, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add] <;>
      rw [← ENNReal.ofReal_add he0 (by linarith)] <;>
      simp)

@[simp]
theorem becChannel_input (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (becChannel e he0 he1).input = uniformBoolPMF := by
  simp [becChannel]

@[simp]
theorem becChannel_kernel_none (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (b : Bool) :
    (becChannel e he0 he1).kernel b none = ENNReal.ofReal e := by
  simp [becChannel]

@[simp]
theorem becChannel_kernel_some (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (b c : Bool) :
    (becChannel e he0 he1).kernel b (some c) = if c = b then ENNReal.ofReal (1 - e) else 0 := by
  simp [becChannel]

theorem becChannel_output_none (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    ((becChannel e he0 he1).output none).toReal = e := by
  simp only [Channel.output, becChannel, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    uniformBoolPMF_apply, PMF.ofFintype_apply]
  have h1 : (2 : ENNReal)⁻¹ * ENNReal.ofReal e ≠ ⊤ := by finiteness
  rw [ENNReal.toReal_add h1 h1, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal he0]
  ring

theorem becChannel_output_some (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (c : Bool) :
    ((becChannel e he0 he1).output (some c)).toReal = (1 - e) / 2 := by
  simp only [Channel.output, becChannel, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    uniformBoolPMF_apply, PMF.ofFintype_apply]
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
    add_zero, zero_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - e)] <;> ring

/-- **Theorem 15 (Hypercontractivity of `BEC(e)` for `0 ≤ e ≤ 1/2`)**: for `0 ≤ e ≤ 1/2` and
`1 < q ≤ p` satisfying `(q - 1) / (p - 1) ≥ 1 - e`, the binary erasure channel `BEC(e)` is
`(p, q)`-hypercontractive. -/
theorem becChannel_isHypercontractive {e p q : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hq : 1 < q) (hqp : q ≤ p) (hratio : 1 - e ≤ (q - 1) / (p - 1)) :
    IsHypercontractive (becChannel e he0 (by linarith)) p q := by
  have hp : 1 < p := lt_of_lt_of_le hq hqp
  have h1e : 0 < 1 - e := by linarith
  -- Reduce by exponent monotonicity to the tightest exponent `q₀ = 1 + (1 - e) * (p - 1)`.
  let q₀ : ℝ := 1 + (1 - e) * (p - 1)
  have hq₀_gt : 1 < q₀ := by
    dsimp only [q₀]; nlinarith
  have hq₀_le : q₀ ≤ q := by
    dsimp only [q₀]
    have h1 := (le_div_iff₀ (by linarith : 0 < p - 1)).mp hratio
    linarith
  suffices htight : IsHypercontractive (becChannel e he0 (by linarith)) p q₀ from
    htight.mono_right (by linarith) hq₀_le
  refine IsHypercontractive.of_nonneg fun f g hf hg ↦ ?_
  let r : ℝ := p / (p - 1)
  let s : ℝ := q₀ / (q₀ - 1)
  have hr : 1 < r := (one_lt_div (by linarith)).mpr (by linarith)
  have hs_eq : s = 1 + (r - 1) / (1 - e) := by
    dsimp only [r, s, q₀]
    have h1 : p - 1 ≠ 0 := by linarith
    have h2 : 1 - e ≠ 0 := h1e.ne'
    field_simp
    ring
  have hs_conj : s.HolderConjugate q₀ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [s]
      exact (one_lt_div (by linarith)).mpr (by linarith)
    · dsimp only [s]
      have h1 : q₀ - 1 ≠ 0 := by linarith
      have h2 : q₀ ≠ 0 := by linarith
      field_simp
      ring
  let C := becChannel e he0 (by linarith)
  -- Conditional expectation `h(v) = E[f(U) | V = v]`.
  let h : Option Bool → ℝ := fun o ↦ match o with
    | none => (f false + f true) / 2
    | some b => f b
  have hh0 : ∀ o, 0 ≤ h o := fun o ↦ by
    cases o with
    | none => dsimp only [h]; linarith [hf false, hf true]
    | some b => exact hf b
  have hexp : C.expectJoint f g = ∑ o : Option Bool, (C.output o).toReal * (h o * g o) := by
    unfold Channel.expectJoint
    dsimp only [C]
    simp only [Fintype.sum_option, Fintype.sum_bool, becChannel_output_none,
      becChannel_output_some]
    simp only [becChannel, uniformBoolPMF_apply, PMF.ofFintype_apply, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_zero, zero_mul, add_zero, zero_add,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal he0,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - e), h]
    ring
  have hholder : C.expectJoint f g ≤ lpNormPMF C.output s h * lpNormPMF C.output q₀ g := by
    rw [hexp]
    have h1 := sum_mul_le_lpNormPMF_mul C.output hs_conj h g
    have habs : (∑ o : Option Bool, (C.output o).toReal * |h o * g o|) =
        ∑ o : Option Bool, (C.output o).toReal * (h o * g o) :=
      Finset.sum_congr rfl fun o _ ↦ by rw [abs_of_nonneg (mul_nonneg (hh0 o) (hg o))]
    rwa [habs] at h1
  -- It suffices to prove `lpNormPMF C.output s h ≤ lpNormPMF C.input r f`.
  suffices hadj : lpNormPMF C.output s h ≤ lpNormPMF C.input r f from
    hholder.trans (mul_le_mul_of_nonneg_right hadj (lpNormPMF_nonneg _ _ _))
  have hspos : 0 < s := by
    rw [hs_eq]
    have : 0 < (r - 1) / (1 - e) := div_pos (by linarith) h1e
    linarith
  have hrpos : 0 < r := by linarith
  let a : ℝ := f false
  let b : ℝ := f true
  have ha0 : 0 ≤ a := hf false
  have hb0 : 0 ≤ b := hf true
  let m : ℝ := (a + b) / 2
  by_cases hm0 : m = 0
  · have ha : a = 0 := by dsimp only [m] at hm0; linarith
    have hb : b = 0 := by dsimp only [m] at hm0; linarith
    have hhf : ∀ o, h o = 0 := fun o ↦ by
      cases o with
      | none => dsimp only [h]; linarith
      | some c => cases c <;> assumption
    have hL0 : lpNormPMF C.output s h = 0 := by
      rw [lpNormPMF_of_nonneg _ _ hh0]
      simp [hhf, Real.zero_rpow hspos.ne', Real.zero_rpow (inv_ne_zero hspos.ne')]
    rw [hL0]
    exact lpNormPMF_nonneg _ _ _
  · have hmpos : 0 < m := lt_of_le_of_ne (by dsimp only [m]; linarith) (Ne.symm hm0)
    let x : ℝ := |a - b| / (a + b)
    have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (by dsimp only [m] at hmpos; linarith)
    have hx1 : x ≤ 1 := by
      dsimp only [x]
      rw [div_le_one (by dsimp only [m] at hmpos; linarith)]
      rw [abs_le]
      constructor <;> linarith
    have hpow_sym : ∀ t : ℝ, a ^ t + b ^ t = m ^ t * ((1 + x) ^ t + (1 - x) ^ t) := by
      intro t
      have hpair : (a = m * (1 + x) ∧ b = m * (1 - x)) ∨ (a = m * (1 - x) ∧ b = m * (1 + x)) := by
        have hab_pos : a + b ≠ 0 := by dsimp only [m] at hmpos; linarith
        by_cases hab : b ≤ a
        · left
          have h1 : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hab)
          constructor <;> (dsimp only [m, x]; rw [h1]; field_simp; ring)
        · right
          have h1 : |a - b| = b - a := by rw [abs_of_neg (by linarith)]; ring
          constructor <;> (dsimp only [m, x]; rw [h1]; field_simp; ring)
      rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [ha', hb', Real.mul_rpow hmpos.le (by linarith), Real.mul_rpow hmpos.le (by linarith)]
        ring
      · rw [ha', hb', Real.mul_rpow hmpos.le (by linarith), Real.mul_rpow hmpos.le (by linarith)]
        ring
    have hunit := bec_two_point_unit he0 he1 hr hx0 hx1
    rw [← hs_eq] at hunit
    -- Rewrite both norms in terms of `m` and `x`.
    have hnormL : lpNormPMF C.output s h =
        m * ((1 - e) * ((1 + x) ^ s + (1 - x) ^ s) / 2 + e) ^ s⁻¹ := by
      rw [lpNormPMF_of_nonneg _ _ hh0]
      have hsum :
          (∑ o : Option Bool, (C.output o).toReal * h o ^ s) =
            m ^ s * ((1 - e) * ((1 + x) ^ s + (1 - x) ^ s) / 2 + e) := by
        dsimp only [C]
        simp only [Fintype.sum_option, Fintype.sum_bool, becChannel_output_none,
          becChannel_output_some, h]
        change e * m ^ s + ((1 - e) / 2 * b ^ s + (1 - e) / 2 * a ^ s) = _
        have h1 : (1 - e) / 2 * b ^ s + (1 - e) / 2 * a ^ s = (1 - e) / 2 * (a ^ s + b ^ s) := by
          ring
        rw [h1, hpow_sym s]
        ring
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg hmpos.le _) (by positivity),
        Real.rpow_rpow_inv hmpos.le hspos.ne']
    have hnormR : lpNormPMF C.input r f =
        m * (((1 + x) ^ r + (1 - x) ^ r) / 2) ^ r⁻¹ := by
      rw [lpNormPMF_of_nonneg _ _ hf]
      have hsum :
          (∑ u : Bool, (C.input u).toReal * f u ^ r) =
            m ^ r * (((1 + x) ^ r + (1 - x) ^ r) / 2) := by
        simp only [Fintype.sum_bool, C, becChannel, uniformBoolPMF_apply, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        change 2⁻¹ * b ^ r + 2⁻¹ * a ^ r = _
        have h1 : 2⁻¹ * b ^ r + 2⁻¹ * a ^ r = 2⁻¹ * (a ^ r + b ^ r) := by ring
        rw [h1, hpow_sym r]
        ring
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg hmpos.le _) (by positivity),
        Real.rpow_rpow_inv hmpos.le hrpos.ne']
    rw [hnormL, hnormR]
    refine mul_le_mul_of_nonneg_left ?_ hmpos.le
    have hpow := Real.rpow_le_rpow (by positivity) hunit (inv_nonneg.mpr hspos.le)
    refine hpow.trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp

/-- Counterexample showing that Theorem 15 fails for `e > 1/2` (`e = 9/10, p = 2, q = 11/10`),
where `(q - 1) / (p - 1) = 1/10 = 1 - e` holds yet `BEC(9/10)` is NOT `(2, 11/10)`-hypercontractive.
See `README.md` (`## Formalization Notes`). -/
theorem becChannel_not_hypercontractive_nine_tenths :
    ¬ IsHypercontractive (becChannel (9 / 10) (by norm_num) (by norm_num)) 2 (11 / 10) := by
  intro hhc
  let C := becChannel (9 / 10) (by norm_num) (by norm_num)
  let f : Bool → ℝ := fun b ↦ if b then 0 else 1
  let g : Option Bool → ℝ := fun o ↦ match o with | some false => 1 | _ => 0
  have hineq := hhc f g
  have hLHS : C.expectJoint f g = 1 / 20 := by
    unfold Channel.expectJoint
    simp only [Fintype.sum_bool, Fintype.sum_option, C, becChannel, uniformBoolPMF_apply,
      PMF.ofFintype_apply, f, g, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 9 / 10)]
    norm_num
  have hRf : lpNormPMF C.input (2 / (2 - 1)) f = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [h2, lpNormPMF_of_nonneg _ _ (fun b ↦ by cases b <;> simp [f])]
    simp only [Fintype.sum_bool, C, becChannel, uniformBoolPMF_apply, f, ↓reduceIte,
      Bool.false_eq_true, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), Real.one_rpow, mul_zero, mul_one, zero_add,
      one_div]
  have hRg : lpNormPMF C.output (11 / 10) g = (1 / 20 : ℝ) ^ (10 / 11 : ℝ) := by
    have hg0 : ∀ o : Option Bool, 0 ≤ g o := fun o ↦ by
      cases o with
      | none => simp [g]
      | some b => cases b <;> simp [g]
    rw [lpNormPMF_of_nonneg _ _ hg0]
    dsimp only [C]
    simp only [Fintype.sum_option, Fintype.sum_bool, becChannel_output_some, g,
      Real.zero_rpow (by norm_num : (11 / 10 : ℝ) ≠ 0), Real.one_rpow, mul_zero, mul_one, zero_add]
    norm_num
  rw [hLHS, hRf, hRg] at hineq
  -- Raise both sides to the 22nd power: `(1/20)^22 ≤ (1/2)^11 * (1/20)^20`, i.e. `2048 ≤ 400`.
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 20) hineq 22
  have hrhs : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 20 : ℝ) ^ (10 / 11 : ℝ)) ^ (22 : ℕ) =
      (1 / 2 : ℝ) ^ (11 : ℕ) * (1 / 20 : ℝ) ^ (20 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast _ 22, ← Real.rpow_natCast _ 22,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrhs] at hpow
  norm_num at hpow

end BEC

end Papers.lipics_icalp_2021_33
