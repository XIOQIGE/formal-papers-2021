module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import Papers.arxiv_2109_03399.CompositeFirstOrder

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Composite Functions: Second-Order Definitions and Infimal Parabolic Regularity

This module defines the second-order composite optimization objects and basic assumptions used in
Proposition 3.2 of Chieu, Trang, and Tuan (arXiv:2109.03399):

- `lagrangeMultipliers`, `dualBoundTau`, and `SatisfiesBasicAssumptions` (assumptions (H1)–(H3));
- `primalSecondOrderObj`, `primalSecondOrderVal`, `dualSecondOrderObj`, `dualSecondOrderVal`, and
  `dualOptimalSet`;
- `IsInfimallyParabolicallyRegularAtFor`, together with its derivation from sequential parabolic
  regularity (`isInfimallyParabolicallyRegularAtFor_of_isParabolicallyRegularAtFor`) and the
  diagonalization theorem showing that infimal parabolic regularity plus parabolic
  epi-differentiability on the critical cone implies twice epi-differentiability
  (`isTwiceEpiDiffAtFor_of_isInfimallyParabolicallyRegularAtFor`).

All proofs use standard Lean axioms only.
-/

open Filter Set Topology VariationalAnalysis
open scoped InnerProductSpace

public section

namespace Papers.arxiv_2109_03399

/-! ### Private EReal, Sequence, and Diagonalization Helpers -/

section PrivateHelpers

private lemma ereal_liminf_mono {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : u ≤ᶠ[l] v) : Filter.liminf u l ≤ Filter.liminf v l := by
  rw [liminf_eq, liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (ha.and h).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_add_neg_coe_cancel (r : ℝ) (x : EReal) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  cases x with
  | bot | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma ereal_sub_add_coe_cancel (r : ℝ) (x : EReal) :
    x + ((-r : ℝ) : EReal) + (r : EReal) = x := by
  simpa [neg_neg] using ereal_add_neg_coe_cancel (-r) x

private noncomputable def erealOrderIsoAddCoe (r : ℝ) : EReal ≃o EReal where
  toFun x := x + (r : EReal)
  invFun x := x + ((-r : ℝ) : EReal)
  left_inv := ereal_add_neg_coe_cancel r
  right_inv := ereal_sub_add_coe_cancel r
  map_rel_iff' {x y} := ⟨fun h ↦ by
    have h' := add_le_add_left (show x + (r : EReal) ≤ y + (r : EReal) from h) ((-r : ℝ) : EReal)
    rwa [ereal_add_neg_coe_cancel r, ereal_add_neg_coe_cancel r] at h',
    fun h ↦ add_le_add_left h (r : EReal)⟩

private lemma ereal_liminf_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.liminf (fun x ↦ g x + (r : EReal)) l = Filter.liminf g l + (r : EReal) := by
  let e := erealOrderIsoAddCoe r
  change Filter.liminf (fun x ↦ e (g x)) l = e (Filter.liminf g l)
  refine le_antisymm ?_ ?_
  · rw [liminf_eq, sSup_le_iff]; intro c hc; rw [← e.apply_symm_apply c]
    exact e.monotone (by rw [liminf_eq]; exact le_sSup (hc.mono fun _ hx ↦ e.symm_apply_le.2 hx))
  · rw [← e.le_symm_apply, liminf_eq, sSup_le_iff]; intro b hb
    rw [e.le_symm_apply, liminf_eq]; exact le_sSup (hb.mono fun _ hx ↦ e.monotone hx)

private lemma ereal_limsup_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.limsup (fun x ↦ g x + (r : EReal)) l = Filter.limsup g l + (r : EReal) := by
  let e := erealOrderIsoAddCoe r
  change Filter.limsup (fun x ↦ e (g x)) l = e (Filter.limsup g l)
  refine le_antisymm ?_ ?_
  · rw [← e.symm_apply_le]; nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro b hb
    rw [e.symm_apply_le, limsup_eq]; exact sInf_le (hb.mono fun _ hx ↦ e.monotone hx)
  · nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro c hc; rw [← e.apply_symm_apply c]
    exact e.monotone (by rw [limsup_eq]; exact sInf_le (hc.mono fun _ hx ↦ e.le_symm_apply.2 hx))

private lemma ereal_le_of_forall_pos_sub {L R : EReal} {c : ℝ}
    (hε : ∀ ε > (0 : ℝ), L + ((c - ε : ℝ) : EReal) ≤ R) : L + (c : EReal) ≤ R := by
  cases L with
  | bot => simp
  | top => have h1 := hε 1 zero_lt_one; rw [EReal.top_add_coe] at h1; simpa using h1
  | coe a =>
    rw [← EReal.coe_add]
    cases R with
    | bot =>
      have h1 := hε 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact ((EReal.bot_lt_coe _).not_ge h1).elim
    | top => exact le_top
    | coe b =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hεp ↦ ?_
      have h1 := hε ε hεp; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma ereal_le_of_forall_pos_add {L R : EReal} {c : ℝ}
    (hε : ∀ ε > (0 : ℝ), L ≤ R + ((c + ε : ℝ) : EReal)) : L ≤ R + (c : EReal) := by
  cases R with
  | top => simp
  | bot => have h1 := hε 1 zero_lt_one; rw [EReal.bot_add _] at h1; simpa using h1
  | coe a =>
    rw [← EReal.coe_add]
    cases L with
    | bot => exact bot_le
    | top =>
      have h1 := hε 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact ((EReal.coe_lt_top _).not_ge h1).elim
    | coe b =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hεp ↦ ?_
      have h1 := hε ε hεp; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma ereal_liminf_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf u l + (c : EReal) ≤ Filter.liminf (fun x ↦ u x + (v x : EReal)) l :=
  ereal_le_of_forall_pos_sub fun ε hε ↦ by
    rw [← ereal_liminf_add_const]; refine ereal_liminf_mono ?_
    filter_upwards [hv.eventually (Ioi_mem_nhds (show c - ε < c by linarith))] with x hx
    exact add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)

private lemma ereal_liminf_add_tendsto_coe {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf (fun x ↦ u x + (v x : EReal)) l = Filter.liminf u l + (c : EReal) := by
  refine le_antisymm ?_ (ereal_liminf_add_tendsto_coe_le hv)
  have h1 := ereal_liminf_add_tendsto_coe_le (u := fun x ↦ u x + (v x : EReal)) hv.neg
  rw [show (fun x ↦ u x + (v x : EReal) + ((-v x : ℝ) : EReal)) = u from
    funext fun x ↦ ereal_add_neg_coe_cancel (v x) (u x)] at h1
  have h2 := add_le_add_left h1 (c : EReal); rwa [ereal_sub_add_coe_cancel] at h2

private lemma ereal_limsup_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun x ↦ u x + (v x : EReal)) l ≤ Filter.limsup u l + (c : EReal) :=
  ereal_le_of_forall_pos_add fun ε hε ↦ by
    rw [← ereal_limsup_add_const, limsup_eq, limsup_eq]; refine sInf_le_sInf fun b hb ↦ ?_
    filter_upwards [hb, hv.eventually (Iio_mem_nhds (show c < c + ε by linarith))] with x hxb hx
    exact (add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)).trans hxb

private lemma ereal_limsup_add_tendsto_coe {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun x ↦ u x + (v x : EReal)) l = Filter.limsup u l + (c : EReal) := by
  refine le_antisymm (ereal_limsup_add_tendsto_coe_le hv) ?_
  have h1 := ereal_limsup_add_tendsto_coe_le (u := fun x ↦ u x + (v x : EReal)) hv.neg
  rw [show (fun x ↦ u x + (v x : EReal) + ((-v x : ℝ) : EReal)) = u from
    funext fun x ↦ ereal_add_neg_coe_cancel (v x) (u x)] at h1
  have h2 := add_le_add_left h1 (c : EReal); rwa [ereal_sub_add_coe_cancel] at h2

private lemma ereal_tendsto_of_le_liminf_of_limsup_le {u : ℕ → EReal} {L : EReal}
    (hinf : L ≤ Filter.liminf u atTop) (hsup : Filter.limsup u atTop ≤ L) :
    Tendsto u atTop (𝓝 L) :=
  tendsto_of_le_liminf_of_limsup_le hinf hsup (by isBoundedDefault) (by isBoundedDefault)

private lemma ereal_tendsto_of_add_coe {u : ℕ → EReal} {v : ℕ → ℝ} {L : EReal} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hv : Tendsto v atTop (𝓝 c)) :
    Tendsto (fun k ↦ u k + (v k : EReal)) atTop (𝓝 (L + (c : EReal))) :=
  ereal_tendsto_of_le_liminf_of_limsup_le
    (by rw [ereal_liminf_add_tendsto_coe hv, hu.liminf_eq])
    (by rw [ereal_limsup_add_tendsto_coe hv, hu.limsup_eq])

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private def diagN (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => K 0
  | m + 1 => max (diagN K m + 1) (K (m + 1))

private lemma exists_diag_index (K : ℕ → ℕ) :
    ∃ (N idx : ℕ → ℕ), StrictMono N ∧ (∀ m, K m ≤ N m) ∧
      (∀ k, N 0 ≤ k → N (idx k) ≤ k) ∧ (∀ m k, N m ≤ k → m ≤ idx k) := by
  let N := diagN K
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N m)) (le_max_left _ _)
  have hKN : ∀ m, K m ≤ N m := by
    intro m; cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hex : ∀ k, ∃ m, k < N (m + 1) := fun k ↦
    ⟨k, lt_of_le_of_lt (hN_strict.id_le k) (hN_strict (Nat.lt_succ_self k))⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  refine ⟨N, idx, hN_strict, hKN, fun k hk0 ↦ ?_, fun m k hmk ↦ ?_⟩
  · cases h : idx k with
    | zero => exact hk0
    | succ m =>
      have hm_lt : m < Nat.find (hex k) := by
        have h' : Nat.find (hex k) = m + 1 := h
        omega
      have hlt : ¬ k < N (m + 1) := Nat.find_min (hex k) hm_lt
      exact Nat.le_of_not_lt hlt
  · by_contra hlt
    have h1 : idx k + 1 ≤ m := Nat.lt_of_not_ge hlt
    exact (Nat.find_spec (hex k)).not_ge ((hN_strict.monotone h1).trans hmk)

end PrivateHelpers

/-! ### 1. Lagrange Multipliers, Basic Assumptions, and Second-Order Primal/Dual Problems -/

section CompositeSecondOrderDefs

/-- The set of Lagrange multipliers `Λ(x̄, v̄) = {y ∈ ∂g(F(x̄)) | ∇F(x̄)* y = v̄}` associated with
a composite function `g ∘ F` at `(xBar, vBar)`. -/
def lagrangeMultipliers {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂) (vBar : H₁) : Set H₂ :=
  {y : H₂ | y ∈ VariationalAnalysis.innerLimitingSubdiff g (F xBar) ∧ DF.adjoint y = vBar}

/-- Definitional unfolding of `lagrangeMultipliers`. -/
theorem lagrangeMultipliers_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂) (vBar : H₁) :
    lagrangeMultipliers g F xBar DF vBar =
      {y : H₂ | y ∈ VariationalAnalysis.innerLimitingSubdiff g (F xBar) ∧
        DF.adjoint y = vBar} := by rfl

/-- Membership characterization for `lagrangeMultipliers`. -/
@[simp]
theorem mem_lagrangeMultipliers_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂} {vBar : H₁} {y : H₂} :
    y ∈ lagrangeMultipliers g F xBar DF vBar ↔
      y ∈ VariationalAnalysis.innerLimitingSubdiff g (F xBar) ∧ DF.adjoint y = vBar := by rfl

/-- The dual multiplier norm bound `τ := κ ℓ ‖∇F(x̄)‖ + κ ‖v̄‖ + ℓ`. -/
noncomputable def dualBoundTau {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (DF : H₁ →L[ℝ] H₂) (vBar : H₁) (κ ℓ : ℝ) : ℝ :=
  κ * ℓ * ‖DF‖ + κ * ‖vBar‖ + ℓ

/-- Definitional unfolding of `dualBoundTau`. -/
theorem dualBoundTau_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (DF : H₁ →L[ℝ] H₂) (vBar : H₁) (κ ℓ : ℝ) :
    dualBoundTau DF vBar κ ℓ = κ * ℓ * ‖DF‖ + κ * ‖vBar‖ + ℓ := by rfl

/-- The basic second-order assumptions (H1)–(H3) for a composite function `ψ = g ∘ F` at
`(xBar, vBar)` with MSQC constant `κ`:
- (H1) MSQC at `xBar` with modulus `κ`;
- (H2) for each `y ∈ Λ(xBar, vBar)`, `g` is parabolically epi-differentiable at `F xBar` for
  every critical direction `u ∈ K_g(F xBar, y)`;
- (H3) for each `y ∈ Λ(xBar, vBar)`, `g` is parabolically regular at `F xBar` for `y`. -/
def SatisfiesBasicAssumptions {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁)
    (DF : H₁ →L[ℝ] H₂) (vBar : H₁) (κ : ℝ) : Prop :=
  SatisfiesMSQCWith ψ g F xBar κ ∧
    (∀ y ∈ lagrangeMultipliers g F xBar DF vBar,
      ∀ u ∈ VariationalAnalysis.criticalCone g (F xBar) y,
        VariationalAnalysis.IsParabolicallyEpiDiffAtFor g (F xBar) u) ∧
    (∀ y ∈ lagrangeMultipliers g F xBar DF vBar,
      VariationalAnalysis.IsParabolicallyRegularAtFor g (F xBar) y)

/-- Definitional unfolding of `SatisfiesBasicAssumptions`. -/
theorem satisfiesBasicAssumptions_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁)
    (DF : H₁ →L[ℝ] H₂) (vBar : H₁) (κ : ℝ) :
    SatisfiesBasicAssumptions ψ g F xBar DF vBar κ = (SatisfiesMSQCWith ψ g F xBar κ ∧
      (∀ y ∈ lagrangeMultipliers g F xBar DF vBar,
        ∀ u ∈ VariationalAnalysis.criticalCone g (F xBar) y,
          VariationalAnalysis.IsParabolicallyEpiDiffAtFor g (F xBar) u) ∧
      (∀ y ∈ lagrangeMultipliers g F xBar DF vBar,
        VariationalAnalysis.IsParabolicallyRegularAtFor g (F xBar) y)) := by rfl

/-- Logical characterization of `SatisfiesBasicAssumptions`. -/
@[simp]
theorem satisfiesBasicAssumptions_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
    {DF : H₁ →L[ℝ] H₂} {vBar : H₁} {κ : ℝ} :
    SatisfiesBasicAssumptions ψ g F xBar DF vBar κ ↔ SatisfiesMSQCWith ψ g F xBar κ ∧
      (∀ y ∈ lagrangeMultipliers g F xBar DF vBar,
        ∀ u ∈ VariationalAnalysis.criticalCone g (F xBar) y,
          VariationalAnalysis.IsParabolicallyEpiDiffAtFor g (F xBar) u) ∧
      (∀ y ∈ lagrangeMultipliers g F xBar DF vBar,
        VariationalAnalysis.IsParabolicallyRegularAtFor g (F xBar) y) := by rfl

/-- Objective of the primal second-order optimization problem:
`z ↦ -⟪z, v̄⟫ + d²g(F(x̄))(∇F(x̄) w | ∇F(x̄) z + ∇²F(x̄)(w, w))`. -/
noncomputable def primalSecondOrderObj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w z : H₁) : EReal :=
  ((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) +
    VariationalAnalysis.parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w)

/-- Definitional unfolding of `primalSecondOrderObj`. -/
theorem primalSecondOrderObj_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w z : H₁) :
    primalSecondOrderObj g F xBar DF H₂F vBar w z =
      ((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) +
        VariationalAnalysis.parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w) := by rfl

/-- Optimal value of the primal second-order optimization problem:
`⨅ z, (-⟪z, v̄⟫ + d²g(F(x̄))(∇F(x̄) w | ∇F(x̄) z + ∇²F(x̄)(w, w)))`. -/
noncomputable def primalSecondOrderVal {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w : H₁) : EReal :=
  ⨅ z : H₁, primalSecondOrderObj g F xBar DF H₂F vBar w z

/-- Definitional unfolding of `primalSecondOrderVal`. -/
theorem primalSecondOrderVal_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w : H₁) :
    primalSecondOrderVal g F xBar DF H₂F vBar w =
      ⨅ z : H₁, primalSecondOrderObj g F xBar DF H₂F vBar w z := by rfl

/-- Objective of the dual second-order optimization problem:
`y ↦ ⟪y, ∇²F(x̄)(w, w)⟫ + d²g(F(x̄), y)(∇F(x̄) w)`. -/
noncomputable def dualSecondOrderObj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (w : H₁) (y : H₂) : EReal :=
  ((⟪y, H₂F w w⟫_ℝ : ℝ) : EReal) + VariationalAnalysis.secondSubderiv g (F xBar) y (DF w)

/-- Definitional unfolding of `dualSecondOrderObj`. -/
theorem dualSecondOrderObj_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (w : H₁) (y : H₂) :
    dualSecondOrderObj g F xBar DF H₂F w y =
      ((⟪y, H₂F w w⟫_ℝ : ℝ) : EReal) + VariationalAnalysis.secondSubderiv g (F xBar) y (DF w) := by
  rfl

/-- Optimal value of the dual second-order optimization problem over `Λ(xBar, vBar)`. -/
noncomputable def dualSecondOrderVal {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w : H₁) : EReal :=
  ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar, dualSecondOrderObj g F xBar DF H₂F w y

/-- Definitional unfolding of `dualSecondOrderVal`. -/
theorem dualSecondOrderVal_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w : H₁) :
    dualSecondOrderVal g F xBar DF H₂F vBar w =
      ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar, dualSecondOrderObj g F xBar DF H₂F w y := by rfl

/-- The set of optimal dual multipliers `Λ(x̄, v̄, w)` attaining `dualSecondOrderVal`. -/
def dualOptimalSet {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w : H₁) : Set H₂ :=
  {y ∈ lagrangeMultipliers g F xBar DF vBar |
    dualSecondOrderObj g F xBar DF H₂F w y = dualSecondOrderVal g F xBar DF H₂F vBar w}

/-- Definitional unfolding of `dualOptimalSet`. -/
theorem dualOptimalSet_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (DF : H₁ →L[ℝ] H₂)
    (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (vBar w : H₁) :
    dualOptimalSet g F xBar DF H₂F vBar w =
      {y ∈ lagrangeMultipliers g F xBar DF vBar |
        dualSecondOrderObj g F xBar DF H₂F w y = dualSecondOrderVal g F xBar DF H₂F vBar w} := by
  rfl

/-- Membership characterization for `dualOptimalSet`. -/
@[simp]
theorem mem_dualOptimalSet_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁} {DF : H₁ →L[ℝ] H₂}
    {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {vBar w : H₁} {y : H₂} :
    y ∈ dualOptimalSet g F xBar DF H₂F vBar w ↔
      y ∈ lagrangeMultipliers g F xBar DF vBar ∧
        dualSecondOrderObj g F xBar DF H₂F w y = dualSecondOrderVal g F xBar DF H₂F vBar w := by
  rfl

/-- Infimal parabolic regularity of `f : H → EReal` at `xBar` for `vBar`: `f xBar` is finite and
for every critical direction `w ∈ K_f(xBar, vBar)`, the second subderivative equals the infimum
`⨅ z, (d²f(x̄)(w | z) - ⟪z, v̄⟫)`. -/
def IsInfimallyParabolicallyRegularAtFor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (xBar vBar : H) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
    ∀ w ∈ VariationalAnalysis.criticalCone f xBar vBar,
      VariationalAnalysis.secondSubderiv f xBar vBar w =
        ⨅ z : H, (VariationalAnalysis.parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ))

/-- Definitional unfolding of `IsInfimallyParabolicallyRegularAtFor`. -/
theorem isInfimallyParabolicallyRegularAtFor_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (xBar vBar : H) :
    IsInfimallyParabolicallyRegularAtFor f xBar vBar = (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
      ∀ w ∈ VariationalAnalysis.criticalCone f xBar vBar,
        VariationalAnalysis.secondSubderiv f xBar vBar w =
          ⨅ z : H, (VariationalAnalysis.parabolicSubderiv f xBar w z +
            (-(⟪z, vBar⟫_ℝ) : ℝ))) := by rfl

/-- Logical characterization of `IsInfimallyParabolicallyRegularAtFor`. -/
@[simp]
theorem isInfimallyParabolicallyRegularAtFor_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {xBar vBar : H} :
    IsInfimallyParabolicallyRegularAtFor f xBar vBar ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
      ∀ w ∈ VariationalAnalysis.criticalCone f xBar vBar,
        VariationalAnalysis.secondSubderiv f xBar vBar w =
          ⨅ z : H, (VariationalAnalysis.parabolicSubderiv f xBar w z +
            (-(⟪z, vBar⟫_ℝ) : ℝ)) := by rfl

end CompositeSecondOrderDefs

/-! ### 2. Infimal Parabolic Regularity and Twice Epi-Differentiability -/

section InfimalParabolicRegularity

/-- Sequential parabolic regularity implies infimal parabolic regularity on any finite-dimensional
real inner product space. -/
theorem isInfimallyParabolicallyRegularAtFor_of_isParabolicallyRegularAtFor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → EReal} {xBar vBar : H}
    (hv : vBar ∈ VariationalAnalysis.proximalSubdiff f xBar)
    (hreg : VariationalAnalysis.IsParabolicallyRegularAtFor f xBar vBar) :
    IsInfimallyParabolicallyRegularAtFor f xBar vBar :=
  let hreg' := isParabolicallyRegularAtFor_iff.mp hreg
  ⟨hreg'.1, hreg'.2.1, fun _ hw ↦
    secondSubderiv_eq_iInf_parabolicSubderiv_of_isParabolicallyRegularAtFor hv hreg hw⟩

/-- Infimal parabolic regularity together with parabolic epi-differentiability on the critical cone
implies twice epi-differentiability via diagonalization. -/
theorem isTwiceEpiDiffAtFor_of_isInfimallyParabolicallyRegularAtFor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {xBar vBar : H}
    (hv : vBar ∈ VariationalAnalysis.proximalSubdiff f xBar)
    (hreg : IsInfimallyParabolicallyRegularAtFor f xBar vBar)
    (hepi : ∀ w ∈ VariationalAnalysis.criticalCone f xBar vBar,
      VariationalAnalysis.IsParabolicallyEpiDiffAtFor f xBar w) :
    VariationalAnalysis.IsTwiceEpiDiffAtFor f xBar vBar := by
  rw [isTwiceEpiDiffAtFor_iff]
  refine ⟨hreg.1, hreg.2.1, fun w t ht_pos ht_zero ↦ ?_⟩
  by_cases hw_top : secondSubderiv f xBar vBar w = ⊤
  · exact ⟨fun _ ↦ w, tendsto_const_nhds, ereal_tendsto_of_le_liminf_of_limsup_le
      (secondSubderiv_le_liminf_seq hreg.1 hreg.2.1 ht_pos ht_zero tendsto_const_nhds)
      (by rw [hw_top]; exact le_top)⟩
  have hw_crit : w ∈ criticalCone f xBar vBar :=
    by_contra fun hnot ↦ hw_top (secondSubderiv_eq_top_of_notMem_criticalCone hv hnot)
  have hw_bot : secondSubderiv f xBar vBar w ≠ ⊥ :=
    secondSubderiv_ne_bot_of_mem_proximalSubdiff hv w
  set α : ℝ := (secondSubderiv f xBar vBar w).toReal
  have hα_eq : secondSubderiv f xBar vBar w = (α : EReal) := (EReal.coe_toReal hw_top hw_bot).symm
  have hinf_eq : (α : EReal) =
      ⨅ z : H, (parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ)) :=
    hα_eq ▸ hreg.2.2 w hw_crit
  have hex_z : ∀ m : ℕ, ∃ z : H,
      parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ) <
        ((α + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := fun m ↦ by
    have hlt : (⨅ z : H, (parabolicSubderiv f xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ))) <
        ((α + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hinf_eq, EReal.coe_lt_coe_iff]; linarith [inv_nat_pos m]
    exact iInf_lt_iff.mp hlt
  choose z hz_lt using hex_z
  choose zSeq hzSeq_tend hzSeq_val using fun m : ℕ ↦
    (isParabolicallyEpiDiffAtFor_iff.mp (hepi w hw_crit)).2.2.2.2.2 (z m) t ht_pos ht_zero
  have hev_m : ∀ m : ℕ, ∀ᶠ k in atTop,
      (t k / 2) * ‖zSeq m k‖ < 1 / ((m : ℝ) + 1) ∧
      secondDiffQuotient f xBar vBar (t k) (w + (t k / 2) • zSeq m k) <
        ((α + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := fun m ↦ by
    have hnorm_zero : Tendsto (fun k ↦ (t k / 2) * ‖zSeq m k‖) atTop (𝓝 0) := by
      simpa using (ht_zero.div_const (2 : ℝ)).mul (hzSeq_tend m).norm
    have hq_tend : Tendsto (fun k ↦ secondDiffQuotient f xBar vBar (t k)
        (w + (t k / 2) • zSeq m k)) atTop
        (𝓝 (parabolicSubderiv f xBar w (z m) + (-(⟪z m, vBar⟫_ℝ) : ℝ))) := by
      have hinner : Tendsto (fun k ↦ -⟪zSeq m k, vBar⟫_ℝ) atTop (𝓝 (-⟪z m, vBar⟫_ℝ)) :=
        (((continuous_id.inner continuous_const).neg).tendsto (z m)).comp (hzSeq_tend m)
      exact (ereal_tendsto_of_add_coe (hzSeq_val m) hinner).congr fun k ↦
        (secondDiffQuotient_eq_parabolicDiffQuotient_sub_inner hw_crit (ht_pos k) _).symm
    exact (hnorm_zero.eventually (Iio_mem_nhds (inv_nat_pos m))).and
      (hq_tend.eventually (Iio_mem_nhds (hz_lt m)))
  choose K hK using fun m : ℕ ↦ eventually_atTop.mp (hev_m m)
  obtain ⟨N, idx, hN_strict, hKN, hidx_le, hidx_ge⟩ := exists_diag_index K
  let wSeq : ℕ → H := fun k ↦ if N 0 ≤ k then w + (t k / 2) • zSeq (idx k) k else w
  have hwSeq_tend : Tendsto wSeq atTop (𝓝 w) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (N M)] with k hk
    have hk0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
    have hbound := (hK (idx k) k ((hKN (idx k)).trans (hidx_le k hk0))).1
    have hmono : (1 : ℝ) / ((idx k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; exact hidx_ge M k hk)
    dsimp only [wSeq]; simp only [hk0, ↓reduceIte]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by have := ht_pos k; positivity)]
    linarith
  refine ⟨wSeq, hwSeq_tend, ereal_tendsto_of_le_liminf_of_limsup_le
    (secondSubderiv_le_liminf_seq hreg.1 hreg.2.1 ht_pos ht_zero hwSeq_tend) ?_⟩
  have hlim_a : Tendsto (fun M : ℕ ↦ ((α + 1 / ((M : ℝ) + 1) : ℝ) : EReal)) atTop
      (𝓝 (α : EReal)) :=
    (continuous_coe_real_ereal.tendsto α).comp
      (by simpa using (tendsto_const_nhds (x := α)).add tendsto_inv_nat)
  rw [hα_eq]
  refine ge_of_tendsto hlim_a (Filter.Eventually.of_forall fun M ↦ ?_)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (N M)] with k hk
  have hk0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
  have hbound := (hK (idx k) k ((hKN (idx k)).trans (hidx_le k hk0))).2
  have hmono : ((α + 1 / ((idx k : ℝ) + 1) : ℝ) : EReal) ≤
      ((α + 1 / ((M : ℝ) + 1) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by gcongr; exact hidx_ge M k hk)) α)
  dsimp only [wSeq]; simp only [hk0, ↓reduceIte]
  exact hbound.le.trans hmono

end InfimalParabolicRegularity

end Papers.arxiv_2109_03399
