/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.BilevelProblem
public import PaperLib.Optimization.Bilevel.LevelBoundedness
public import PaperLib.Optimization.Bilevel.SequentialConvergence

/-!
# Epiconvergence, Standing Assumptions, and Auxiliary Function Schedules

This module formalizes the variational convergence definitions, standing assumptions, and
sequential penalty/barrier schedule lemmas from Section 4.1 of Liu, Liu, Zeng, Zhang, and Zhang
(`arXiv:2110.04974v1`):

1. **Epiconvergence and standing assumptions**:
   - `Epiconverges` (`\label{def_epic}`, Definition 2) and `epiconverges_iff_tendstoGamma`.
   - `BilevelAssumptions` (`\label{assumption 1}`, Assumption 1) without lower-level convexity
     or LLC assumptions.
2. **Sequential auxiliary function schedules (`\label{lem1}`, Lemma 1)**:
   - `IsSeqPenaltyOrModifiedBarrier`, `IsSeqPenaltyOrModifiedBarrier.comp`,
     `IsStdPenalty.isSeqPenaltyOrModifiedBarrier`,
     `IsStdBarrier.modifiedBarrier_isSeqPenaltyOrModifiedBarrier`, `IsSeqBarrier`, and
     `IsStdBarrier.isSeqBarrier`.

## Main declarations

- `Papers.arxiv_2110_04974.Epiconverges`,
  `Papers.arxiv_2110_04974.epiconverges_iff_tendstoGamma`,
  `Papers.arxiv_2110_04974.BilevelAssumptions`.
- `Papers.arxiv_2110_04974.IsSeqPenaltyOrModifiedBarrier`,
  `Papers.arxiv_2110_04974.IsSeqPenaltyOrModifiedBarrier.comp`,
  `Papers.arxiv_2110_04974.IsStdPenalty.isSeqPenaltyOrModifiedBarrier`,
  `Papers.arxiv_2110_04974.IsStdBarrier.modifiedBarrier_isSeqPenaltyOrModifiedBarrier`,
  `Papers.arxiv_2110_04974.IsSeqBarrier`,
  `Papers.arxiv_2110_04974.IsStdBarrier.isSeqBarrier`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 4.1:
  - Definition 2: `Epiconverges`, `epiconverges_iff_tendstoGamma`.
  - Assumption 1: `BilevelAssumptions`.
  - Lemma 1: `IsSeqPenaltyOrModifiedBarrier` through
    `IsStdBarrier.isSeqBarrier`.

## Formalization Notes

See `README.md#formalization-notes` for details on the multi-constraint (`J' ≥ 2`) strict
feasibility condition relevant to Assumption 1.(4) in Lemma 2 and Theorem 1.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

section EpiconvergenceAndAssumptions

/-- Epiconvergence `φ_k →^e φ` from Definition 2: for every `x : E`,
1. for every sequence `u → x`, `φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop`, and
2. there exists a recovery sequence `u → x` with `limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x`. -/
def Epiconverges {E : Type*} [TopologicalSpace E] (φ_k : ℕ → E → EReal) (φ : E → EReal) :
    Prop :=
  ∀ x : E,
    (∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop) ∧
    (∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x)

/-- Definitional unfolding of `Epiconverges`. -/
theorem epiconverges_def {E : Type*} [TopologicalSpace E]
    (φ_k : ℕ → E → EReal) (φ : E → EReal) :
    Epiconverges φ_k φ =
      (∀ x : E,
        (∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop) ∧
        (∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x)) := rfl

/-- Logical characterization of `Epiconverges`. -/
@[simp, grind =]
theorem epiconverges_iff {E : Type*} [TopologicalSpace E]
    (φ_k : ℕ → E → EReal) (φ : E → EReal) :
    Epiconverges φ_k φ ↔
      ∀ x : E,
        (∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop) ∧
        (∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x) := Iff.rfl

/-- Exact equivalence between Definition 2 (`Epiconverges`) and `TauCeti.TendstoGamma`. -/
theorem epiconverges_iff_tendstoGamma {E : Type*} [TopologicalSpace E]
    (φ_k : ℕ → E → EReal) (φ : E → EReal) :
    Epiconverges φ_k φ ↔ TauCeti.TendstoGamma φ_k φ :=
  ⟨fun h ↦ ⟨fun x u hu ↦ (h x).1 u hu, fun x ↦ (h x).2⟩,
    fun h x ↦ ⟨fun _ hu ↦ h.le_liminf hu, h.exists_tendsto_limsup_le x⟩⟩

/-- Standing assumptions for BVFSM convergence from Assumption 1:
1. `constrLowerSolSet f h x` is nonempty for every `x ∈ X`;
2. `F`, `f`, `H j`, and `h j'` are continuously differentiable (`ContDiff ℝ 1`);
3. `(x, y) ↦ (F (x, y) : EReal)` is level-bounded in `y` locally uniformly on `X`;
4. For every `j'`, `x ∈ X`, and `y : Y`, `h j' (x, y) = 0` implies
   `¬ IsLocalMin (fun z ↦ h j' (x, z)) y`. -/
def BilevelAssumptions {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J J' : ℕ} (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (X : Set E) : Prop :=
  (∀ x ∈ X, (constrLowerSolSet f h x).Nonempty) ∧
  ContDiff ℝ 1 F ∧ ContDiff ℝ 1 f ∧
  (∀ j : Fin J, ContDiff ℝ 1 (H j)) ∧ (∀ j' : Fin J', ContDiff ℝ 1 (h j')) ∧
  IsLevelBoundedLocallyUniformlyOn (fun p ↦ (F p : EReal)) X ∧
  (∀ j' : Fin J', ∀ x ∈ X, ∀ y : Y, h j' (x, y) = 0 → ¬ IsLocalMin (fun z ↦ h j' (x, z)) y)

/-- Definitional unfolding of `BilevelAssumptions`. -/
theorem bilevelAssumptions_def {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J J' : ℕ} (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (X : Set E) :
    BilevelAssumptions F f H h X =
      ((∀ x ∈ X, (constrLowerSolSet f h x).Nonempty) ∧
        ContDiff ℝ 1 F ∧ ContDiff ℝ 1 f ∧
        (∀ j : Fin J, ContDiff ℝ 1 (H j)) ∧ (∀ j' : Fin J', ContDiff ℝ 1 (h j')) ∧
        IsLevelBoundedLocallyUniformlyOn (fun p ↦ (F p : EReal)) X ∧
        (∀ j' : Fin J', ∀ x ∈ X, ∀ y : Y, h j' (x, y) = 0 →
          ¬ IsLocalMin (fun z ↦ h j' (x, z)) y)) := rfl

/-- Logical characterization of `BilevelAssumptions`. -/
@[simp, grind =]
theorem bilevelAssumptions_iff {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J J' : ℕ} (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (X : Set E) :
    BilevelAssumptions F f H h X ↔
      ((∀ x ∈ X, (constrLowerSolSet f h x).Nonempty) ∧
        ContDiff ℝ 1 F ∧ ContDiff ℝ 1 f ∧
        (∀ j : Fin J, ContDiff ℝ 1 (H j)) ∧ (∀ j' : Fin J', ContDiff ℝ 1 (h j')) ∧
        IsLevelBoundedLocallyUniformlyOn (fun p ↦ (F p : EReal)) X ∧
        (∀ j' : Fin J', ∀ x ∈ X, ∀ y : Y, h j' (x, y) = 0 →
          ¬ IsLocalMin (fun z ↦ h j' (x, z)) y)) := Iff.rfl

end EpiconvergenceAndAssumptions

section AuxiliarySequenceProperties

/-- Sequential auxiliary function schedule (`\label{lem1}`, Lemma 1):
1. For every `k : ℕ`, `P k` is monotone, nonnegative on `ℝ`, and lower semicontinuous on `ℝ`;
2. For every `ω ≤ 0`, `Tendsto (fun k ↦ P k ω) atTop (𝓝 0)`;
3. For every real sequence `ω : ℕ → ℝ`, `limsup (fun k ↦ P k (ω k)) atTop < ⊤` implies
   `limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0`. -/
def IsSeqPenaltyOrModifiedBarrier (P : ℕ → ℝ → EReal) : Prop :=
  (∀ k : ℕ, Monotone (P k) ∧ (∀ ω : ℝ, 0 ≤ P k ω) ∧ LowerSemicontinuous (P k)) ∧
  (∀ ω : ℝ, ω ≤ 0 → Tendsto (fun k ↦ P k ω) atTop (𝓝 0)) ∧
  (∀ ω : ℕ → ℝ, limsup (fun k ↦ P k (ω k)) atTop < ⊤ →
    limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0)

/-- Definitional unfolding of `IsSeqPenaltyOrModifiedBarrier`. -/
theorem isSeqPenaltyOrModifiedBarrier_def (P : ℕ → ℝ → EReal) :
    IsSeqPenaltyOrModifiedBarrier P =
      ((∀ k : ℕ, Monotone (P k) ∧ (∀ ω : ℝ, 0 ≤ P k ω) ∧ LowerSemicontinuous (P k)) ∧
        (∀ ω : ℝ, ω ≤ 0 → Tendsto (fun k ↦ P k ω) atTop (𝓝 0)) ∧
        (∀ ω : ℕ → ℝ, limsup (fun k ↦ P k (ω k)) atTop < ⊤ →
          limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0)) := rfl

/-- Logical characterization of `IsSeqPenaltyOrModifiedBarrier`. -/
@[simp, grind =]
theorem isSeqPenaltyOrModifiedBarrier_iff (P : ℕ → ℝ → EReal) :
    IsSeqPenaltyOrModifiedBarrier P ↔
      ((∀ k : ℕ, Monotone (P k) ∧ (∀ ω : ℝ, 0 ≤ P k ω) ∧ LowerSemicontinuous (P k)) ∧
        (∀ ω : ℝ, ω ≤ 0 → Tendsto (fun k ↦ P k ω) atTop (𝓝 0)) ∧
        (∀ ω : ℕ → ℝ, limsup (fun k ↦ P k (ω k)) atTop < ⊤ →
          limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0)) := Iff.rfl

/-- Stability of `IsSeqPenaltyOrModifiedBarrier` under strictly increasing subsequence
reindexing `ψ : ℕ → ℕ`. -/
theorem IsSeqPenaltyOrModifiedBarrier.comp {P : ℕ → ℝ → EReal}
    (hP : IsSeqPenaltyOrModifiedBarrier P) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsSeqPenaltyOrModifiedBarrier (fun s ↦ P (ψ s)) := by
  refine ⟨fun s ↦ hP.1 (ψ s), fun ω hω ↦ (hP.2.1 ω hω).comp hψ.tendsto_atTop, fun u hu ↦ ?_⟩
  classical
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real hu
  have hcb : IsCoboundedUnder (· ≤ ·) atTop (fun s ↦ P (ψ s) (u s)) := by isBoundedDefault
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hM)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((tendsto_order.1 (hP.2.1 0 le_rfl)).2 1 zero_lt_one)
  let ω : ℕ → ℝ := fun k ↦ if h : ∃ s, ψ s = k then u h.choose else 0
  have hbound : ∀ k ≥ max (ψ S₀) K₀, P k (ω k) ≤ ((max M 1 : ℝ) : EReal) := by
    intro k hk
    dsimp only [ω]
    split_ifs with hex
    · set s := hex.choose
      have hs : ψ s = k := hex.choose_spec
      have hSs : S₀ ≤ s := hψ.le_iff_le.1 (hs ▸ (le_max_left (ψ S₀) K₀).trans hk)
      rw [← hs]
      exact (hS₀ s hSs).le.trans (EReal.coe_le_coe_iff.2 (le_max_left M 1))
    · exact (hK₀ k ((le_max_right (ψ S₀) K₀).trans hk)).le.trans
        (EReal.coe_le_coe_iff.2 (le_max_right M 1))
  have hlimsup_le : limsup (fun k ↦ P k (ω k)) atTop ≤ ((max M 1 : ℝ) : EReal) :=
    limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨max (ψ S₀) K₀, hbound⟩)
  have hω_lim : limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0 :=
    hP.2.2 ω (hlimsup_le.trans_lt (EReal.coe_lt_top _))
  have hu_eq : (fun s ↦ (u s : EReal)) = fun s ↦ (ω (ψ s) : EReal) := by
    ext s
    dsimp only [ω]
    split_ifs with hex
    · rw [hψ.injective hex.choose_spec]
    · exact False.elim (hex ⟨s, rfl⟩)
  rw [hu_eq]
  exact (hψ.tendsto_atTop.limsup_comp_le_limsup (u := fun k ↦ (ω k : EReal))).trans hω_lim

/-- **Lemma 1 (`\label{lem1}`, standard penalty case)**: for any `IsStdPenalty ρ` and positive
sequence `σ k > 0` with `σ k → 0`, the schedule `k ↦ ρ · (σ k)` is `C^1`, monotone, nonnegative,
lower semicontinuous, satisfies `ρ ω (σ k) → 0` for `ω ≤ 0`, and forces
`limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0` whenever `limsup (fun k ↦ ρ (ω k) (σ k)) atTop < ⊤`. -/
theorem IsStdPenalty.isSeqPenaltyOrModifiedBarrier {ρ : ℝ → ℝ → EReal} (hρ : IsStdPenalty ρ)
    {σ : ℕ → ℝ} (hσ_pos : ∀ k : ℕ, 0 < σ k) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    IsSeqPenaltyOrModifiedBarrier (fun k ω ↦ ρ ω (σ k)) := by
  have hσ_gt : Tendsto σ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ_lim, Eventually.of_forall hσ_pos⟩
  refine ⟨fun k ↦ ⟨(hρ (σ k) (hσ_pos k)).2.2.1, fun ω ↦ hρ.nonneg (hσ_pos k) ω,
    hρ.lowerSemicontinuous (hσ_pos k)⟩, fun ω hω ↦ ?_, fun ω hlim ↦ ?_⟩
  · have hzero : (fun k ↦ ρ ω (σ k)) = fun _ ↦ (0 : EReal) :=
      funext fun k ↦ (hρ (σ k) (hσ_pos k)).2.2.2.1 ω hω
    rw [hzero]
    exact tendsto_const_nhds
  · by_contra hnot
    obtain ⟨ε, hε0, hεlim⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
    rw [EReal.coe_pos] at hε0
    obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real hlim
    have hcb1 : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ρ (ω k) (σ k)) := by isBoundedDefault
    have hcb2 : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ (ω k : EReal)) := by isBoundedDefault
    have hev_M : ∀ᶠ k in atTop, ρ (ω k) (σ k) < (M : EReal) := eventually_lt_of_limsup_lt hM
    have hfreq_ε : ∃ᶠ k in atTop, (ε : EReal) < (ω k : EReal) :=
      frequently_lt_of_lt_limsup hcb2 hεlim
    have htop_ε : Tendsto (fun k ↦ ρ ε (σ k)) atTop (𝓝 ⊤) :=
      ((hρ (σ 0) (hσ_pos 0)).2.2.2.2 ε hε0).2.comp hσ_gt
    have hev_top : ∀ᶠ k in atTop, (M : EReal) < ρ ε (σ k) :=
      (tendsto_order.1 htop_ε).1 M (EReal.coe_lt_top M)
    obtain ⟨k, ⟨hk_M, hk_top⟩, hk_ε⟩ := ((hev_M.and hev_top).and_frequently hfreq_ε).exists
    exact not_lt_of_ge ((hρ (σ k) (hσ_pos k)).2.2.1 (EReal.coe_lt_coe_iff.1 hk_ε).le)
      (hk_M.trans hk_top)

/-- **Lemma 1 (`\label{lem1}`, modified barrier case)**: for any `IsStdBarrier ρ` and positive
sequences `η k > 0`, `σ₁ k > 0` with `η k → 0` and `ρ (-η k) (σ₁ k) → 0`, the modified barrier
schedule `k ↦ modifiedBarrier ρ (η k) (σ₁ k)` is `C^1` on `(-∞, η k)`, monotone, nonnegative,
lower semicontinuous, satisfies `P_k ω → 0` for `ω ≤ 0`, and forces
`limsup (fun k ↦ (ω k : EReal)) atTop ≤ 0` whenever `limsup (fun k ↦ P_k (ω k)) atTop < ⊤`. -/
theorem IsStdBarrier.modifiedBarrier_isSeqPenaltyOrModifiedBarrier
    {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    {η σ₁ : ℕ → ℝ} (hη_pos : ∀ k : ℕ, 0 < η k) (hη_lim : Tendsto η atTop (𝓝 0))
    (hσ_pos : ∀ k : ℕ, 0 < σ₁ k)
    (hρ_lim : Tendsto (fun k ↦ ρ (-η k) (σ₁ k)) atTop (𝓝 0)) :
    IsSeqPenaltyOrModifiedBarrier (fun k ↦ modifiedBarrier ρ (η k) (σ₁ k)) := by
  refine ⟨fun k ↦ ⟨hρ.modifiedBarrier_monotone (η k) (hσ_pos k),
    fun ω ↦ hρ.nonneg (hσ_pos k) (ω - η k),
    hρ.modifiedBarrier_lowerSemicontinuous (η k) (hσ_pos k)⟩, fun ω hω ↦ ?_, fun ω hlim ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρ_lim
      (fun k ↦ (hρ (σ₁ k) (hσ_pos k)).2.2.2.2.1 (ω - η k) (by linarith [hη_pos k])) (fun k ↦ ?_)
    exact (hρ (σ₁ k) (hσ_pos k)).2.2.2.1 (by linarith)
  · obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real hlim
    have hcb : IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ modifiedBarrier ρ (η k) (σ₁ k) (ω k)) := by isBoundedDefault
    have hev : ∀ᶠ k in atTop, (ω k : EReal) ≤ (η k : EReal) := by
      filter_upwards [eventually_lt_of_limsup_lt hM] with k hk
      by_contra hnot
      have hle : 0 ≤ ω k - η k :=
        sub_nonneg.2 (le_of_not_ge (fun h ↦ hnot (EReal.coe_le_coe_iff.2 h)))
      have htop : modifiedBarrier ρ (η k) (σ₁ k) (ω k) = ⊤ :=
        (hρ (σ₁ k) (hσ_pos k)).2.2.1 _ hle
      rw [htop] at hk
      exact lt_irrefl ⊤ (hk.trans (EReal.coe_lt_top M))
    have hsup : limsup (fun k ↦ (η k : EReal)) atTop = 0 :=
      ((continuous_coe_real_ereal.tendsto 0).comp hη_lim).limsup_eq
    exact (limsup_le_limsup hev).trans_eq hsup

/-- Sequential standard barrier schedule `P_{B,k}` for constrained lower-level value
regularization. -/
def IsSeqBarrier (P_B : ℕ → ℝ → EReal) : Prop :=
  (∀ k : ℕ, Monotone (P_B k) ∧ (∀ ω : ℝ, 0 ≤ P_B k ω) ∧ (∀ ω : ℝ, 0 ≤ ω → P_B k ω = ⊤) ∧
    LowerSemicontinuous (P_B k)) ∧
  (∀ ω : ℝ, ω < 0 → Tendsto (fun k ↦ P_B k ω) atTop (𝓝 0))

/-- Definitional unfolding of `IsSeqBarrier`. -/
theorem isSeqBarrier_def (P_B : ℕ → ℝ → EReal) :
    IsSeqBarrier P_B =
      ((∀ k : ℕ, Monotone (P_B k) ∧ (∀ ω : ℝ, 0 ≤ P_B k ω) ∧ (∀ ω : ℝ, 0 ≤ ω → P_B k ω = ⊤) ∧
        LowerSemicontinuous (P_B k)) ∧
      (∀ ω : ℝ, ω < 0 → Tendsto (fun k ↦ P_B k ω) atTop (𝓝 0))) := rfl

/-- Logical characterization of `IsSeqBarrier`. -/
@[simp, grind =]
theorem isSeqBarrier_iff (P_B : ℕ → ℝ → EReal) :
    IsSeqBarrier P_B ↔
      ((∀ k : ℕ, Monotone (P_B k) ∧ (∀ ω : ℝ, 0 ≤ P_B k ω) ∧ (∀ ω : ℝ, 0 ≤ ω → P_B k ω = ⊤) ∧
        LowerSemicontinuous (P_B k)) ∧
      (∀ ω : ℝ, ω < 0 → Tendsto (fun k ↦ P_B k ω) atTop (𝓝 0))) := Iff.rfl

/-- Every standard barrier function `ρ : ℝ → ℝ → EReal` with positive sequence `σ k > 0`
satisfying `σ k → 0` yields a `IsSeqBarrier` schedule `k ↦ ρ · (σ k)`. -/
theorem IsStdBarrier.isSeqBarrier {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    {σ : ℕ → ℝ} (hσ_pos : ∀ k : ℕ, 0 < σ k) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    IsSeqBarrier (fun k ω ↦ ρ ω (σ k)) := by
  have hσ_gt : Tendsto σ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ_lim, Eventually.of_forall hσ_pos⟩
  exact ⟨fun k ↦ ⟨(hρ (σ k) (hσ_pos k)).2.2.2.1, fun ω ↦ hρ.nonneg (hσ_pos k) ω,
    (hρ (σ k) (hσ_pos k)).2.2.1, hρ.lowerSemicontinuous (hσ_pos k)⟩,
    fun ω hω ↦ ((hρ (σ 0) (hσ_pos 0)).2.2.2.2.2.1 ω hω).comp hσ_gt⟩

end AuxiliarySequenceProperties

end Papers.arxiv_2110_04974
