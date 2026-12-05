module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingcai Ding, Xiaoliang Song, Bo Yu, "An
   inexact proximal DC algorithm with sieving strategy for rank constrained least squares
   semidefinite programming", arXiv:2105.12389 (v1), https://arxiv.org/abs/2105.12389. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2105_12389.PrimalSubproblem

import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sieving Inexact Proximal DC Algorithm, Coercivity, and Subsequential Convergence

Formalizes DC stationarity, the inexact proximal DC algorithm with sieving strategy (s-iPDCA),
restricted isometry property (RIP) and spectral coercivity, finite-serious-step convergence, and
global subsequential convergence from `arxiv-2105.12389`.

## Main declarations

- `Papers.arxiv_2105_12389.IsDCStationaryPt`,
  `Papers.arxiv_2105_12389.isDCStationaryPt_iff`,
  `Papers.arxiv_2105_12389.IsEpsDCStationaryPt`,
  `Papers.arxiv_2105_12389.isEpsDCStationaryPt_iff`,
  `Papers.arxiv_2105_12389.isEpsDCStationaryPt_zero_iff`,
  `Papers.arxiv_2105_12389.IsSeriousStep`, `Papers.arxiv_2105_12389.IsSIPDCASeq`,
  `Papers.arxiv_2105_12389.exists_isSIPDCASeq`, `Papers.arxiv_2105_12389.seriousStepIdx`,
  `Papers.arxiv_2105_12389.strictMono_seriousStepIdx`,
  `Papers.arxiv_2105_12389.U_seriousStepIdx_zero`,
  `Papers.arxiv_2105_12389.W_seriousStepIdx_zero`,
  `Papers.arxiv_2105_12389.U_seriousStepIdx_succ`,
  `Papers.arxiv_2105_12389.U_seriousStepIdx_succ_eq_V`,
  `Papers.arxiv_2105_12389.W_seriousStepIdx_succ`,
  `Papers.arxiv_2105_12389.U_seriousStepIdx_succ_ne`.
- `Papers.arxiv_2105_12389.SatisfiesRIPWith`,
  `Papers.arxiv_2105_12389.restrictedIsometryConst`,
  `Papers.arxiv_2105_12389.SatisfiesRIP`,
  `Papers.arxiv_2105_12389.dclssdpObj_nonneg_of_mem_psdCone`,
  `Papers.arxiv_2105_12389.exists_norm_bound_le_dclssdpObj_of_satisfiesRIP`,
  `Papers.arxiv_2105_12389.tendsto_dclssdpObj_comap_norm_psdCone_atTop`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.sufficient_decrease`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.antitone_dclssdpObj`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.isBounded_range_U`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.isEpsDCStationaryPt_of_eq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.isEpsDCStationaryPt_zero_of_eq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.tendsto_V_succ_and_isDCStationaryPt_of_not_isSeriousStep`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.tendsto_V_succ_and_isDCStationaryPt_of_eventually_const`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.summable_norm_sub_sq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.tendsto_norm_add_sub_zero`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.isDCStationaryPt_of_mapClusterPt_of_infinite`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.isDCStationaryPt_of_mapClusterPt`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.exists_mapClusterPt_isDCStationaryPt_of_infinite`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.exists_mapClusterPt_isDCStationaryPt`.

## Source correspondence

Anchored to `manuscript.tex`:
- ``, ``, ``: `IsSeriousStep`, `IsSIPDCASeq`,
  `exists_isSIPDCASeq`, `seriousStepIdx`.
- ``, ``, ``: `IsDCStationaryPt`, `IsEpsDCStationaryPt`.
- ``: `SatisfiesRIPWith`, `restrictedIsometryConst`, `SatisfiesRIP`.
- ``, ``–``: `dclssdpObj_nonneg_of_mem_psdCone`,
  `exists_norm_bound_le_dclssdpObj_of_satisfiesRIP`, `IsSIPDCASeq.sufficient_decrease`,
  `IsSIPDCASeq.antitone_dclssdpObj`, `IsSIPDCASeq.isBounded_range_U`.
- ``, ``–``: `IsSIPDCASeq.isEpsDCStationaryPt_of_eq`,
  `IsSIPDCASeq.isEpsDCStationaryPt_zero_of_eq`,
  `IsSIPDCASeq.tendsto_V_succ_and_isDCStationaryPt_of_not_isSeriousStep`,
  `IsSIPDCASeq.tendsto_V_succ_and_isDCStationaryPt_of_eventually_const`.
- ``, ``–``: `IsSIPDCASeq.summable_norm_sub_sq`,
  `IsSIPDCASeq.tendsto_norm_add_sub_zero`,
  `IsSIPDCASeq.isDCStationaryPt_of_mapClusterPt_of_infinite`,
  `IsSIPDCASeq.isDCStationaryPt_of_mapClusterPt`,
  `IsSIPDCASeq.exists_mapClusterPt_isDCStationaryPt_of_infinite`,
  `IsSIPDCASeq.exists_mapClusterPt_isDCStationaryPt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_12389

open Filter Set Bornology
open scoped Matrix Topology InnerProductSpace

/-! ### 1. DC Stationarity and $\varepsilon$-Stationarity -/

section StationarityDefs

variable {d p : ℕ} (n r : ℕ) (c : ℝ)
  (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
  (b : EuclideanSpace ℝ (Fin p))

/-- First-order DC stationarity `((∇f₁(U) + N_{𝕊₊ᵈ}(U)) ∩ ∂f₂(U)).Nonempty`. -/
def IsDCStationaryPt (U : Matrix.SymmFrobenius (Fin d)) : Prop :=
  ((fun ζ ↦ dcFirstGrad n c A b U + ζ) '' psdNormalCone U ∩ dcSecondSubdiff r c U).Nonempty

/-- Definitional unfolding of `Papers.arxiv_2105_12389.IsDCStationaryPt`. -/
theorem isDCStationaryPt_def (U : Matrix.SymmFrobenius (Fin d)) :
    IsDCStationaryPt n r c A b U =
      ((fun ζ ↦ dcFirstGrad n c A b U + ζ) '' psdNormalCone U ∩
        dcSecondSubdiff r c U).Nonempty := by rfl

/-- Approximate `η`-DC stationarity of `U ∈ ProperCone.psdCone (Fin d)`. -/
def IsEpsDCStationaryPt (η : ℝ) (U : Matrix.SymmFrobenius (Fin d)) : Prop :=
  U ∈ ProperCone.psdCone (Fin d) ∧
    ∃ W ∈ dcSecondSubdiff r c U, ∃ ζ ∈ psdNormalCone U, ‖dcFirstGrad n c A b U - W + ζ‖ ≤ η

/-- Definitional unfolding of `Papers.arxiv_2105_12389.IsEpsDCStationaryPt`. -/
theorem isEpsDCStationaryPt_def (η : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    IsEpsDCStationaryPt n r c A b η U = (U ∈ ProperCone.psdCone (Fin d) ∧
      ∃ W ∈ dcSecondSubdiff r c U, ∃ ζ ∈ psdNormalCone U, ‖dcFirstGrad n c A b U - W + ζ‖ ≤ η) := by
  rfl

end StationarityDefs

section StationarityLemmas

variable {d p n r : ℕ} {c η η₁ η₂ : ℝ}
  {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {U : Matrix.SymmFrobenius (Fin d)}

@[simp, grind =]
theorem isDCStationaryPt_iff :
    IsDCStationaryPt n r c A b U ↔ U ∈ ProperCone.psdCone (Fin d) ∧
      ∃ W ∈ dcSecondSubdiff r c U, ∃ ζ ∈ psdNormalCone U, dcFirstGrad n c A b U - W + ζ = 0 := by
  rw [isDCStationaryPt_def]
  refine ⟨fun ⟨W, ⟨ζ, hζ, hWeq⟩, hW⟩ ↦ ?_, fun ⟨_, W, hW, ζ, hζ, heq⟩ ↦ ?_⟩
  · dsimp only at hWeq
    exact ⟨(mem_psdNormalCone_iff.mp hζ).1, W, hW, ζ, hζ, by rw [← hWeq]; abel⟩
  · refine ⟨W, ⟨ζ, hζ, ?_⟩, hW⟩
    calc dcFirstGrad n c A b U + ζ = (dcFirstGrad n c A b U - W + ζ) + W := by abel
      _ = W := by rw [heq, zero_add]

@[simp, grind =]
theorem isEpsDCStationaryPt_iff :
    IsEpsDCStationaryPt n r c A b η U ↔ U ∈ ProperCone.psdCone (Fin d) ∧
      ∃ W ∈ dcSecondSubdiff r c U, ∃ ζ ∈ psdNormalCone U, ‖dcFirstGrad n c A b U - W + ζ‖ ≤ η := by
  rfl

/-- Monotonicity of `IsEpsDCStationaryPt` in the tolerance `η`. -/
theorem IsEpsDCStationaryPt.mono (h : IsEpsDCStationaryPt n r c A b η₁ U) (hη : η₁ ≤ η₂) :
    IsEpsDCStationaryPt n r c A b η₂ U := by
  rcases h with ⟨hU, W, hW, ζ, hζ, hnorm⟩; exact ⟨hU, W, hW, ζ, hζ, hnorm.trans hη⟩

/-- Zero-tolerance `IsEpsDCStationaryPt` coincides with exact `IsDCStationaryPt`. -/
theorem isEpsDCStationaryPt_zero_iff :
    IsEpsDCStationaryPt n r c A b 0 U ↔ IsDCStationaryPt n r c A b U := by simp

end StationarityLemmas

/-! ### 2. s-iPDCA Sequences, Sieving Acceptance Test, and Serious-Step Enumeration -/

section SeriousStepOnly

variable {d : ℕ}

/-- Sieving serious-step acceptance test `‖Δ k‖ < ((1 - κ) * α / 2) * ‖V k - U k‖`. -/
def IsSeriousStep (α κ : ℝ) (V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (k : ℕ) : Prop :=
  ‖Δ k‖ < ((1 - κ) * α / 2) * ‖V k - U k‖

/-- Definitional unfolding of `Papers.arxiv_2105_12389.IsSeriousStep`. -/
theorem isSeriousStep_def (α κ : ℝ) (V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (k : ℕ) :
    IsSeriousStep α κ V U Δ k = (‖Δ k‖ < ((1 - κ) * α / 2) * ‖V k - U k‖) := by rfl

@[simp, grind =]
theorem isSeriousStep_iff {α κ : ℝ} {V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)} {k : ℕ} :
    IsSeriousStep α κ V U Δ k ↔ ‖Δ k‖ < ((1 - κ) * α / 2) * ‖V k - U k‖ := by rfl

/-- Any serious step produces a trial point distinct from the current stability center. -/
theorem IsSeriousStep.ne {α κ : ℝ} {V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)} {k : ℕ}
    (hs : IsSeriousStep α κ V U Δ k) : V k ≠ U k := fun heq ↦ by
  rw [isSeriousStep_iff, heq, sub_self, norm_zero, mul_zero] at hs
  exact hs.not_ge (norm_nonneg (Δ k))

private lemma IsSeriousStep.quad_sub_inner_ge {α κ : ℝ}
    {V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)} {k : ℕ} (hs : IsSeriousStep α κ V U Δ k) :
    (κ * α / 2) * ‖V k - U k‖ ^ 2 ≤ (α / 2) * ‖V k - U k‖ ^ 2 - inner ℝ (Δ k) (V k - U k) := by
  have hcs := real_inner_le_norm (Δ k) (V k - U k)
  have hmul : ‖Δ k‖ * ‖V k - U k‖ ≤ ((1 - κ) * α / 2) * ‖V k - U k‖ ^ 2 := by
    simpa only [mul_assoc, sq] using mul_le_mul_of_nonneg_right hs.le (norm_nonneg (V k - U k))
  linarith

/-- Enumeration `k_l = Nat.nth (IsSeriousStep α κ V U Δ) l` of the `l`-th serious step index. -/
noncomputable def seriousStepIdx (α κ : ℝ)
    (V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) : ℕ :=
  Nat.nth (IsSeriousStep α κ V U Δ) l

/-- Definitional unfolding of `Papers.arxiv_2105_12389.seriousStepIdx`. -/
theorem seriousStepIdx_def (α κ : ℝ) (V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    seriousStepIdx α κ V U Δ l = Nat.nth (IsSeriousStep α κ V U Δ) l := by rfl

/-- When infinitely many serious steps occur, `seriousStepIdx` is strictly increasing. -/
theorem strictMono_seriousStepIdx {α κ : ℝ} {V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)}
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    StrictMono (seriousStepIdx α κ V U Δ) := Nat.nth_strictMono hinf

/-- When infinitely many serious steps occur, each `seriousStepIdx α κ V U Δ l` is a serious step.
-/
theorem isSeriousStep_seriousStepIdx {α κ : ℝ} {V U Δ : ℕ → Matrix.SymmFrobenius (Fin d)}
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    IsSeriousStep α κ V U Δ (seriousStepIdx α κ V U Δ l) := Nat.nth_mem_of_infinite hinf l

end SeriousStepOnly

section SIPDCADef

variable {d p : ℕ} (n r : ℕ) (c α κ : ℝ)
  (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
  (b : EuclideanSpace ℝ (Fin p)) (ε : ℕ → ℝ) (U V W Δ : ℕ → Matrix.SymmFrobenius (Fin d))

/-- Predicate characterizing an infinite trajectory `(U, V, W, Δ)` of s-iPDCA.

Relative to `manuscript.tex` (``, ``, ``,
``, ``), Lean uses a clean 0-based index shift: `(V k, Δ k, ε k)`
corresponds to the paper's `(V^{k+1}, Δ^{k+1}, ε_{k+1})` (dropping the unused `V^0 = U^0`),
while `(U k, W k)` matches `(U^k, W^k)`. Accordingly, `V kbar = U kbar` is the paper's
termination condition `V^{kbar+1} = U^{kbar}`, `ε 0` is `ε_1`, and
`Δ (seriousStepIdx α κ V U Δ l)` is `Δ^{k_{l+1}}`. -/
def IsSIPDCASeq : Prop :=
  U 0 ∈ ProperCone.psdCone (Fin d) ∧ W 0 ∈ dcSecondSubdiff r c (U 0) ∧
    ∀ k : ℕ, V k ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (inexactSubprobObj n c α A b (W k) (U k) (Δ k)) (ProperCone.psdCone (Fin d)) (V k) ∧
      ‖Δ k‖ ≤ ε k ∧
      (IsSeriousStep α κ V U Δ k → U (k + 1) = V k ∧ W (k + 1) ∈ dcSecondSubdiff r c (U (k + 1))) ∧
      (¬ IsSeriousStep α κ V U Δ k → U (k + 1) = U k ∧ W (k + 1) = W k)

/-- Definitional unfolding of `Papers.arxiv_2105_12389.IsSIPDCASeq`. -/
theorem isSIPDCASeq_def :
    IsSIPDCASeq n r c α κ A b ε U V W Δ = (U 0 ∈ ProperCone.psdCone (Fin d) ∧
      W 0 ∈ dcSecondSubdiff r c (U 0) ∧ ∀ k : ℕ, V k ∈ ProperCone.psdCone (Fin d) ∧
        IsMinOn (inexactSubprobObj n c α A b (W k) (U k) (Δ k))
          (ProperCone.psdCone (Fin d)) (V k) ∧ ‖Δ k‖ ≤ ε k ∧
        (IsSeriousStep α κ V U Δ k →
          U (k + 1) = V k ∧ W (k + 1) ∈ dcSecondSubdiff r c (U (k + 1))) ∧
        (¬ IsSeriousStep α κ V U Δ k → U (k + 1) = U k ∧ W (k + 1) = W k)) := by rfl

end SIPDCADef

/-- Unconditional existence under standard Lean axioms of an s-iPDCA trajectory starting from
`U0 ∈ psdCone (Fin d)` for `0 ≤ c`, `0 < α`, `κ : ℝ`, and `∀ k, ‖Δ k‖ ≤ ε k`. -/
theorem exists_isSIPDCASeq {d p : ℕ} (n r : ℕ) {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (κ : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) {U0 : Matrix.SymmFrobenius (Fin d)}
    (hU0 : U0 ∈ ProperCone.psdCone (Fin d)) (ε : ℕ → ℝ)
    (Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (hΔ : ∀ k, ‖Δ k‖ ≤ ε k) :
    ∃ U V W : ℕ → Matrix.SymmFrobenius (Fin d),
      U 0 = U0 ∧ IsSIPDCASeq n r c α κ A b ε U V W Δ := by
  classical
  let chooseW (X : Matrix.SymmFrobenius (Fin d)) := (dcSecondSubdiff_nonempty (r := r) hc X).choose
  have hchooseW (X) : chooseW X ∈ dcSecondSubdiff r c X :=
    (dcSecondSubdiff_nonempty (r := r) hc X).choose_spec
  let chooseV (k : ℕ) (X WX : Matrix.SymmFrobenius (Fin d)) :=
    (existsUnique_isMinOn_inexactSubprobObj_psdCone n c hα A b WX X (Δ k)).exists.choose
  have hchooseV (k X WX) :=
    (existsUnique_isMinOn_inexactSubprobObj_psdCone n c hα A b WX X (Δ k)).exists.choose_spec
  let step (k : ℕ) (uw : Matrix.SymmFrobenius (Fin d) × Matrix.SymmFrobenius (Fin d)) :=
    let vk := chooseV k uw.1 uw.2
    if ‖Δ k‖ < ((1 - κ) * α / 2) * ‖vk - uw.1‖ then (vk, chooseW vk) else uw
  let UW : ℕ → Matrix.SymmFrobenius (Fin d) × Matrix.SymmFrobenius (Fin d) :=
    Nat.rec (U0, chooseW U0) step
  let U := fun k ↦ (UW k).1; let W := fun k ↦ (UW k).2; let V := fun k ↦ chooseV k (U k) (W k)
  refine ⟨U, V, W, rfl, hU0, hchooseW U0, fun k ↦
    ⟨(hchooseV k (U k) (W k)).1, (hchooseV k (U k) (W k)).2, hΔ k, fun hs ↦ ?_, fun hns ↦ ?_⟩⟩
  · have hUW : UW (k + 1) = (V k, chooseW (V k)) := by
      change (if ‖Δ k‖ < ((1 - κ) * α / 2) * ‖V k - U k‖ then _ else _) = _
      simp only [isSeriousStep_iff.mp hs, ↓reduceIte]; rfl
    have hUk1 : U (k + 1) = V k := congrArg Prod.fst hUW
    have hWk1 : W (k + 1) = chooseW (V k) := congrArg Prod.snd hUW
    rw [hUk1, hWk1]; exact ⟨rfl, hchooseW (V k)⟩
  · have hUW : UW (k + 1) = UW k := by
      change (if ‖Δ k‖ < ((1 - κ) * α / 2) * ‖V k - U k‖ then _ else _) = _
      simp only [isSeriousStep_iff.not.mp hns, ↓reduceIte]; rfl
    exact ⟨congrArg Prod.fst hUW, congrArg Prod.snd hUW⟩

section SIPDCALemmas

variable {d p n r : ℕ} {c α κ : ℝ}
  {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {ε : ℕ → ℝ} {U V W Δ : ℕ → Matrix.SymmFrobenius (Fin d)}

/-- Every stability center `U k` belongs to `ProperCone.psdCone (Fin d)`. -/
theorem IsSIPDCASeq.mem_psdCone (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) :
    ∀ k : ℕ, U k ∈ ProperCone.psdCone (Fin d)
  | 0 => hseq.1
  | k + 1 => by
    by_cases hs : IsSeriousStep α κ V U Δ k
    · exact (((hseq.2.2 k).2.2.2.1 hs).1).symm ▸ (hseq.2.2 k).1
    · exact (((hseq.2.2 k).2.2.2.2 hs).1).symm ▸ hseq.mem_psdCone k

/-- Every subgradient iterate `W k` belongs to `dcSecondSubdiff r c (U k)`. -/
theorem IsSIPDCASeq.mem_dcSecondSubdiff (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) :
    ∀ k : ℕ, W k ∈ dcSecondSubdiff r c (U k)
  | 0 => hseq.2.1
  | k + 1 => by
    by_cases hs : IsSeriousStep α κ V U Δ k
    · exact ((hseq.2.2 k).2.2.2.1 hs).2
    · obtain ⟨hU, hW⟩ := (hseq.2.2 k).2.2.2.2 hs
      exact hU ▸ hW ▸ hseq.mem_dcSecondSubdiff k

/-- Equivalence between a null step at iteration `k` and `U (k + 1) = U k`. -/
theorem IsSIPDCASeq.not_isSeriousStep_iff_eq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) {k : ℕ} :
    ¬ IsSeriousStep α κ V U Δ k ↔ U (k + 1) = U k :=
  ⟨fun hns ↦ ((hseq.2.2 k).2.2.2.2 hns).1,
    fun heq hs ↦ hs.ne ((((hseq.2.2 k).2.2.2.1 hs).1).symm.trans heq)⟩

/-- Across any interval `[k₁, k₂)` of null steps, both `U` and `W` remain constant. -/
theorem IsSIPDCASeq.eq_of_not_isSeriousStep_range
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hnull : ∀ k, k₁ ≤ k → k < k₂ → ¬ IsSeriousStep α κ V U Δ k) :
    U k₂ = U k₁ ∧ W k₂ = W k₁ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m hm ih =>
    obtain ⟨hUm, hWm⟩ := ih fun k hk1 hkm ↦ hnull k hk1 (Nat.lt_succ_of_lt hkm)
    obtain ⟨hU, hW⟩ := (hseq.2.2 m).2.2.2.2 (hnull m hm (Nat.lt_succ_self m))
    exact ⟨hU.trans hUm, hW.trans hWm⟩

/-- At the initial serious step `seriousStepIdx α κ V U Δ 0`, `U (k_0) = U 0`. -/
theorem U_seriousStepIdx_zero (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) : U (seriousStepIdx α κ V U Δ 0) = U 0 :=
  (hseq.eq_of_not_isSeriousStep_range (Nat.zero_le _) fun _ _ hk hs ↦ hk.not_ge
    ((Nat.isLeast_nth_of_infinite hinf 0).2 ⟨hs, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩)).1

/-- At the initial serious step `seriousStepIdx α κ V U Δ 0`, `W (k_0) = W 0`. -/
theorem W_seriousStepIdx_zero (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) : W (seriousStepIdx α κ V U Δ 0) = W 0 :=
  (hseq.eq_of_not_isSeriousStep_range (Nat.zero_le _) fun _ _ hk hs ↦ hk.not_ge
    ((Nat.isLeast_nth_of_infinite hinf 0).2 ⟨hs, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩)).2

/-- Stability center identity across `(k_l, k_{l+1})`: `U (k_{l+1}) = U (k_l + 1)`. -/
theorem U_seriousStepIdx_succ (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    U (seriousStepIdx α κ V U Δ (l + 1)) = U (seriousStepIdx α κ V U Δ l + 1) :=
  (hseq.eq_of_not_isSeriousStep_range
    (Nat.succ_le_of_lt (strictMono_seriousStepIdx hinf (Nat.lt_succ_self l)))
    fun _ hk1 hk2 hs ↦ (Nat.lt_of_succ_le hk1).not_ge (Nat.le_nth_of_lt_nth_succ hk2 hs)).1

/-- At the `(l + 1)`-th serious step, `U (k_{l+1}) = V (k_l)`. -/
theorem U_seriousStepIdx_succ_eq_V (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    U (seriousStepIdx α κ V U Δ (l + 1)) = V (seriousStepIdx α κ V U Δ l) :=
  (U_seriousStepIdx_succ hseq hinf l).trans
    (((hseq.2.2 (seriousStepIdx α κ V U Δ l)).2.2.2.1 (isSeriousStep_seriousStepIdx hinf l)).1)

/-- Subgradient identity across `(k_l, k_{l+1})`: `W (k_{l+1}) = W (k_l + 1)`. -/
theorem W_seriousStepIdx_succ (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    W (seriousStepIdx α κ V U Δ (l + 1)) = W (seriousStepIdx α κ V U Δ l + 1) :=
  (hseq.eq_of_not_isSeriousStep_range
    (Nat.succ_le_of_lt (strictMono_seriousStepIdx hinf (Nat.lt_succ_self l)))
    fun _ hk1 hk2 hs ↦ (Nat.lt_of_succ_le hk1).not_ge (Nat.le_nth_of_lt_nth_succ hk2 hs)).2

/-- Consecutive serious-step stability centers are distinct: `U (k_{l+1}) ≠ U (k_l)`. -/
theorem U_seriousStepIdx_succ_ne (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    U (seriousStepIdx α κ V U Δ (l + 1)) ≠ U (seriousStepIdx α κ V U Δ l) :=
  U_seriousStepIdx_succ_eq_V hseq hinf l ▸ (isSeriousStep_seriousStepIdx hinf l).ne

end SIPDCALemmas

/-! ### 3. Restricted Isometry Property, Coercivity, Sufficient Decrease, and Boundedness -/

section RIPDefs

variable {d p : ℕ} (r : ℕ) (R : ℝ)
  (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))

/-- Quantitative `r`-restricted isometry bound with constant `R`. -/
def SatisfiesRIPWith : Prop :=
  ∀ U : Matrix.SymmFrobenius (Fin d), U.toMatrix.rank ≤ r →
    (1 - R) * ‖U‖ ^ 2 ≤ ‖A U‖ ^ 2 ∧ ‖A U‖ ^ 2 ≤ (1 + R) * ‖U‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2105_12389.SatisfiesRIPWith`. -/
theorem satisfiesRIPWith_def : SatisfiesRIPWith r R A =
    (∀ U : Matrix.SymmFrobenius (Fin d), U.toMatrix.rank ≤ r →
      (1 - R) * ‖U‖ ^ 2 ≤ ‖A U‖ ^ 2 ∧ ‖A U‖ ^ 2 ≤ (1 + R) * ‖U‖ ^ 2) := by rfl

/-- The `r`-restricted isometry constant `sInf {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A}`. -/
noncomputable def restrictedIsometryConst : ℝ := sInf {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A}

/-- Definitional unfolding of `Papers.arxiv_2105_12389.restrictedIsometryConst`. -/
theorem restrictedIsometryConst_def :
    restrictedIsometryConst r A = sInf {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A} := by rfl

/-- The `r`-restricted isometry property (`r`-RIP): `restrictedIsometryConst r A < 1`. -/
def SatisfiesRIP : Prop := restrictedIsometryConst r A < 1

/-- Definitional unfolding of `Papers.arxiv_2105_12389.SatisfiesRIP`. -/
theorem satisfiesRIP_def : SatisfiesRIP r A = (restrictedIsometryConst r A < 1) := by rfl

end RIPDefs

section RIPLemmas

variable {d p : ℕ}

section ExplicitA

variable (r : ℕ) (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))

/-- Nonemptiness of `{R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A}`. -/
theorem nonempty_setOf_satisfiesRIPWith : {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A}.Nonempty :=
  ⟨max 1 (‖A‖ ^ 2), by positivity, fun U _ ↦
    ⟨(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left 1 (‖A‖ ^ 2)))
        (sq_nonneg ‖U‖)).trans (sq_nonneg ‖A U‖),
      (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm U) 2).trans <|
        (mul_pow ‖A‖ ‖U‖ 2).trans_le <| mul_le_mul_of_nonneg_right
          (by linarith [le_max_right (1 : ℝ) (‖A‖ ^ 2)]) (sq_nonneg ‖U‖)⟩⟩

/-- Lower boundedness of `{R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A}`. -/
theorem bddBelow_setOf_satisfiesRIPWith : BddBelow {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A} :=
  ⟨0, fun _ hR ↦ hR.1⟩

/-- Closedness of `{R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A}` in `ℝ`. -/
theorem isClosed_setOf_satisfiesRIPWith : IsClosed {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A} := by
  have heq : {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A} =
      Set.Ici 0 ∩ ⋂ (U : Matrix.SymmFrobenius (Fin d)) (_ : U.toMatrix.rank ≤ r),
        ({R : ℝ | (1 - R) * ‖U‖ ^ 2 ≤ ‖A U‖ ^ 2} ∩
          {R : ℝ | ‖A U‖ ^ 2 ≤ (1 + R) * ‖U‖ ^ 2}) := by ext R; simp [satisfiesRIPWith_def]
  rw [heq]
  exact isClosed_Ici.inter <| isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_const (by fun_prop))

private lemma isLeast_restrictedIsometryConst :
    IsLeast {R : ℝ | 0 ≤ R ∧ SatisfiesRIPWith r R A} (restrictedIsometryConst r A) :=
  (isClosed_setOf_satisfiesRIPWith r A).isLeast_csInf
    (nonempty_setOf_satisfiesRIPWith r A) (bddBelow_setOf_satisfiesRIPWith r A)

/-- Nonnegativity `0 ≤ restrictedIsometryConst r A`. -/
theorem restrictedIsometryConst_nonneg : 0 ≤ restrictedIsometryConst r A :=
  (isLeast_restrictedIsometryConst r A).1.1

/-- Attainment of `SatisfiesRIPWith` at `restrictedIsometryConst r A`. -/
theorem satisfiesRIPWith_restrictedIsometryConst :
    SatisfiesRIPWith r (restrictedIsometryConst r A) A := (isLeast_restrictedIsometryConst r A).1.2

end ExplicitA

section ImplicitA

variable {r : ℕ} {R : ℝ} {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}

@[simp, grind =]
theorem satisfiesRIPWith_iff : SatisfiesRIPWith r R A ↔
    ∀ U : Matrix.SymmFrobenius (Fin d), U.toMatrix.rank ≤ r →
      (1 - R) * ‖U‖ ^ 2 ≤ ‖A U‖ ^ 2 ∧ ‖A U‖ ^ 2 ≤ (1 + R) * ‖U‖ ^ 2 := by rfl

/-- Minimality of `restrictedIsometryConst r A` among nonnegative RIP constants for `A`. -/
theorem restrictedIsometryConst_le (hR0 : 0 ≤ R) (hRIP : SatisfiesRIPWith r R A) :
    restrictedIsometryConst r A ≤ R := (isLeast_restrictedIsometryConst r A).2 ⟨hR0, hRIP⟩

@[simp, grind =]
theorem satisfiesRIP_iff : SatisfiesRIP r A ↔ restrictedIsometryConst r A < 1 := by rfl

/-- `SatisfiesRIP r A` holds iff there exists `R ∈ [0, 1)` with `SatisfiesRIPWith r R A`. -/
theorem satisfiesRIP_iff_exists :
    SatisfiesRIP r A ↔ ∃ R ∈ Set.Ico (0 : ℝ) 1, SatisfiesRIPWith r R A :=
  ⟨fun h ↦ ⟨restrictedIsometryConst r A, ⟨restrictedIsometryConst_nonneg r A, h⟩,
      satisfiesRIPWith_restrictedIsometryConst r A⟩,
    fun ⟨_, ⟨hR0, hR1⟩, hRIP⟩ ↦ (restrictedIsometryConst_le hR0 hRIP).trans_lt hR1⟩

end ImplicitA

/-- Nonnegativity of `dclssdpObj n r c A b U` on `ProperCone.psdCone (Fin d)` when `0 ≤ c`. -/
theorem dclssdpObj_nonneg_of_mem_psdCone (n r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) : 0 ≤ dclssdpObj n r c A b U :=
  (dclssdpObj_def n r c A b U).symm ▸ add_nonneg (lssdpObj_nonneg n A b U)
    (mul_nonneg hc (kyFanPenaltyGap_nonneg_of_mem_psdCone r hU))

/-- Lower boundedness of `dclssdpObj n r c A b` on `ProperCone.psdCone (Fin d)` when `0 ≤ c`. -/
theorem bddBelow_image_dclssdpObj_psdCone (n r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    BddBelow (dclssdpObj n r c A b '' (ProperCone.psdCone (Fin d) : Set _)) :=
  ⟨0, by rintro _ ⟨U, hU, rfl⟩; exact dclssdpObj_nonneg_of_mem_psdCone n r hc A b hU⟩

private lemma toEuclideanLin_outerSelf_apply (v w : EuclideanSpace ℝ (Fin d)) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix.toEuclideanLin w = inner ℝ v w • v := by
  ext j
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_outerSelf_eq_sq (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.SymmFrobenius.outerSelf u) (Matrix.SymmFrobenius.outerSelf v) =
      inner ℝ u v ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, toEuclideanLin_outerSelf_apply,
    real_inner_smul_right, real_inner_comm v u, sq]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma psd_spectral_top_tail_decomp (r : ℕ)
    {U : Matrix.SymmFrobenius (Fin d)} (hU : U ∈ ProperCone.psdCone (Fin d)) :
    ∃ U_top U_tail : Matrix.SymmFrobenius (Fin d),
      U = U_top + U_tail ∧ U_top.toMatrix.rank ≤ r ∧ ‖U_tail‖ ≤ kyFanPenaltyGap r U := by
  classical
  let T := U.toMatrix.toEuclideanLin
  have hT : T.IsPositive :=
    ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr U.isHermitian_toMatrix, fun x ↦ by
      rw [RCLike.re_to_real, real_inner_comm]
      exact Matrix.SymmFrobenius.posSemidef_toMatrix_iff.mp (ProperCone.mem_psdCone_iff.mp hU) x⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let e := hT.isSymmetric.eigenvectorBasis hd; let ev := hT.isSymmetric.eigenvalues hd
  have hspec : U = ∑ i : Fin d, ev i • Matrix.SymmFrobenius.outerSelf (e i) := by
    refine Matrix.SymmFrobenius.toMatrix_injective (Matrix.toEuclideanLin.injective
      (LinearMap.ext fun w ↦ ?_))
    conv_lhs => rw [← e.sum_repr' w]
    rw [map_sum, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hT.isSymmetric.apply_eigenvectorBasis hd i, map_smul, map_smul,
      LinearMap.smul_apply, toEuclideanLin_outerSelf_apply, smul_smul, smul_smul, mul_comm]; rfl
  let s_top : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < r
  let s_tail : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ¬ (i : ℕ) < r
  let U_top := ∑ i ∈ s_top, ev i • Matrix.SymmFrobenius.outerSelf (e i)
  let U_tail := ∑ i ∈ s_tail, ev i • Matrix.SymmFrobenius.outerSelf (e i)
  have hdecomp : U = U_top + U_tail := by
    rw [hspec, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ (i : ℕ) < r)]
  have hrank : U_top.toMatrix.rank ≤ r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hsub : LinearMap.range U_top.toMatrix.toEuclideanLin ≤
        Submodule.span ℝ (↑(s_top.image e) : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨w, rfl⟩; dsimp only [U_top]; rw [map_sum, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, toEuclideanLin_outerSelf_apply, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hi)))
    have hmap : s_top.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range r := fun k hk ↦ by
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_finset_le_card _).trans
      (Finset.card_image_le.trans ((Finset.card_map _).symm.trans_le
        ((Finset.card_le_card hmap).trans_eq (Finset.card_range r)))))
  have htail_norm_sq : ‖U_tail‖ ^ 2 = ∑ i ∈ s_tail, ev i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [U_tail]; rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, conj_trivial, inner_outerSelf_eq_sq,
        real_inner_self_eq_norm_sq, e.norm_eq_one i]; ring
    · intro j _ hji; rw [inner_smul_left, inner_smul_right, conj_trivial, inner_outerSelf_eq_sq,
        e.orthonormal.2 hji.symm]; ring
    · exact fun hni ↦ absurd hi hni
  have htr_eq : inner ℝ U (symmOne d) = ∑ i : Fin d, ev i := by
    rw [hspec, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
      toMatrix_symmOne, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow, mul_one]
  have hkf_le : T.kyFanSum r ≤ ∑ i ∈ s_top, ev i := by
    have hmin : T.kyFanSum r = T.kyFanSum (min r d) := by
      rcases le_total r d with hrd | hdr
      · rw [min_eq_left hrd]
      · have hrk := (T.finrank_range_le.trans_eq hd).trans (min_eq_right hdr).symm.le
        rw [← T.kyFanSum_min_finrank_range r, ← T.kyFanSum_min_finrank_range (min r d),
          min_eq_right hrk, min_eq_right (hrk.trans (min_le_left r d))]
    obtain ⟨v, hv, hv_eq⟩ := hT.exists_orthonormal_sum_re_inner_eq_kyFanSum
      (k := min r d) ((min_le_right r d).trans_eq hd.symm)
    have hv_le := hT.isSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues hd hv
    simp only [RCLike.re_to_real, Fintype.card_fin] at hv_eq hv_le
    have hv_symm : ∑ k, inner ℝ (T (v k)) (v k) = ∑ k, inner ℝ (v k) (T (v k)) :=
      Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < min r d) = s_top := by
      ext i; simp [s_top]
    rwa [hmin, ← hv_eq, ← hv_symm, ← hfilt]
  have htail_sum_le : ∑ i ∈ s_tail, ev i ≤ kyFanPenaltyGap r U := by
    have htot := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin d ↦ (i : ℕ) < r) ev).symm
    rw [kyFanPenaltyGap_def, htr_eq]; dsimp only [T, s_top, s_tail] at hkf_le ⊢; linarith
  exact ⟨U_top, U_tail, hdecomp, hrank,
    le_of_sq_le_sq ((htail_norm_sq.trans_le
      (sum_sq_le_sq_sum_of_nonneg s_tail fun i _ ↦ hT.nonneg_eigenvalues hd i)).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hT.nonneg_eigenvalues hd i)
          htail_sum_le 2)) (kyFanPenaltyGap_nonneg_of_mem_psdCone r hU)⟩

/-- **Spectral coercivity of `dclssdpObj` on `ProperCone.psdCone (Fin d)`** when `0 < n`, `0 < c`,
and `SatisfiesRIP r A`. -/
theorem exists_norm_bound_le_dclssdpObj_of_satisfiesRIP {n r : ℕ} {c : ℝ} (hn : 0 < n) (hc : 0 < c)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (b : EuclideanSpace ℝ (Fin p)) (hRIP : SatisfiesRIP r A) (M : ℝ) :
    ∃ B : ℝ, ∀ U ∈ ProperCone.psdCone (Fin d), B ≤ ‖U‖ → M ≤ dclssdpObj n r c A b U := by
  set R := restrictedIsometryConst r A
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hRIP
  have hsqrt_pos : 0 < Real.sqrt (1 - R) := Real.sqrt_pos.mpr h1R_pos
  have hRIP_R := satisfiesRIPWith_restrictedIsometryConst r A
  let Mpos : ℝ := max M 0; have hMpos_nn : 0 ≤ Mpos := le_max_right M 0
  let B :=
    (Real.sqrt ((n : ℝ) * Mpos) + ‖A‖ * (Mpos / c) + ‖b‖) / Real.sqrt (1 - R) + Mpos / c + 1
  refine ⟨B, fun U hU hBU ↦ ?_⟩; by_contra! hlt
  have hJ_le_Mpos : dclssdpObj n r c A b U ≤ Mpos := hlt.le.trans (le_max_left M 0)
  obtain ⟨U_top, U_tail, hdecomp, hrank, htail_gap⟩ := psd_spectral_top_tail_decomp r hU
  have htail_le : ‖U_tail‖ ≤ Mpos / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_left htail_gap hc.le).trans
      ((le_add_of_nonneg_left (lssdpObj_nonneg n A b U)).trans
        ((dclssdpObj_def n r c A b U).symm.trans_le hJ_le_Mpos))
  have hfit_le : ‖A U - b‖ ≤ Real.sqrt ((n : ℝ) * Mpos) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (1 / (n : ℝ)) * ‖A U - b‖ ^ 2 ≤ Mpos := (lssdpObj_def n A b U).symm.trans_le <|
      (le_add_of_nonneg_right (mul_nonneg hc.le
        (kyFanPenaltyGap_nonneg_of_mem_psdCone r hU))).trans
        ((dclssdpObj_def n r c A b U).symm.trans_le hJ_le_Mpos)
    have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hmul
  have hAtop_lo : Real.sqrt (1 - R) * ‖U_top‖ ≤ ‖A U_top‖ :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt h1R_pos.le]; exact (hRIP_R U_top hrank).1)
      (norm_nonneg _)
  have hAtop_hi : ‖A U_top‖ ≤ ‖A U - b‖ + ‖A‖ * ‖U_tail‖ + ‖b‖ := by
    have heq : A U_top = (A U - b) - A U_tail + b := by rw [hdecomp, map_add]; abel
    exact (congrArg norm heq).trans_le ((norm_add_le _ _).trans
      ((add_le_add (norm_sub_le _ _) le_rfl).trans (by gcongr; exact A.le_opNorm U_tail)))
  have htop_le :
      ‖U_top‖ ≤ (Real.sqrt ((n : ℝ) * Mpos) + ‖A‖ * (Mpos / c) + ‖b‖) / Real.sqrt (1 - R) := by
    rw [le_div_iff₀ hsqrt_pos, mul_comm]; exact hAtop_lo.trans (hAtop_hi.trans (by gcongr))
  have hU_le : ‖U‖ ≤ ‖U_top‖ + ‖U_tail‖ := hdecomp ▸ norm_add_le U_top U_tail
  dsimp only [B] at hBU; linarith

/-- Filter form of coercivity of `dclssdpObj n r c A b` on `ProperCone.psdCone (Fin d)`. -/
theorem tendsto_dclssdpObj_comap_norm_psdCone_atTop {n r : ℕ} {c : ℝ} (hn : 0 < n) (hc : 0 < c)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (b : EuclideanSpace ℝ (Fin p)) (hRIP : SatisfiesRIP r A) :
    Tendsto (dclssdpObj n r c A b)
      (Filter.comap norm atTop ⊓ 𝓟 (ProperCone.psdCone (Fin d) : Set _)) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨B, hB⟩ := exists_norm_bound_le_dclssdpObj_of_satisfiesRIP hn hc b hRIP M
  exact Filter.mem_of_superset
    (Filter.inter_mem_inf (Filter.preimage_mem_comap (Filter.Ici_mem_atTop B))
      (Filter.mem_principal_self _)) fun U ⟨hBU, hU⟩ ↦ hB U hU hBU

end RIPLemmas

section ConvergenceAnalysis

variable {d p n r : ℕ} {c α κ : ℝ}
  {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {ε : ℕ → ℝ} {U V W Δ : ℕ → Matrix.SymmFrobenius (Fin d)}

/-- Per-iteration sufficient decrease of `dclssdpObj` along any s-iPDCA trajectory. -/
theorem IsSIPDCASeq.sufficient_decrease
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (k : ℕ) :
    (κ * α / 2) * ‖U (k + 1) - U k‖ ^ 2 ≤
      dclssdpObj n r c A b (U k) - dclssdpObj n r c A b (U (k + 1)) := by
  by_cases hs : IsSeriousStep α κ V U Δ k
  · have hUV : U (k + 1) = V k := ((hseq.2.2 k).2.2.2.1 hs).1
    have hmin := isMinOn_iff.mp (hseq.2.2 k).2.1 (U k) (hseq.mem_psdCone k)
    rw [← hUV, inexactSubprobObj_def, inexactSubprobObj_def, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero] at hmin
    have hsub := mem_dcSecondSubdiff_iff.mp (hseq.mem_dcSecondSubdiff k) (U (k + 1))
    rw [inner_sub_left] at hsub
    have hquad := hs.quad_sub_inner_ge; rw [← hUV, inner_sub_right] at hquad
    rw [dclssdpObj_eq_dcFirst_sub_dcSecond, dclssdpObj_eq_dcFirst_sub_dcSecond]; linarith
  · simp [((hseq.2.2 k).2.2.2.2 hs).1]

/-- When `0 ≤ α` and `0 ≤ κ`, `k ↦ dclssdpObj n r c A b (U k)` is `Antitone`. -/
theorem IsSIPDCASeq.antitone_dclssdpObj
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hα : 0 ≤ α) (hκ : 0 ≤ κ) :
    Antitone (fun k ↦ dclssdpObj n r c A b (U k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hnn : 0 ≤ (κ * α / 2) * ‖U (k + 1) - U k‖ ^ 2 := by positivity
    linarith [hseq.sufficient_decrease k]

/-- Boundedness of `Set.range U` under `0 < n`, `0 < c`, `0 ≤ α`, `0 ≤ κ`, and
`SatisfiesRIP r A`. -/
theorem IsSIPDCASeq.isBounded_range_U (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hn : 0 < n) (hc : 0 < c) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hRIP : SatisfiesRIP r A) :
    IsBounded (Set.range U) := by
  obtain ⟨B, hB⟩ := exists_norm_bound_le_dclssdpObj_of_satisfiesRIP hn hc b hRIP
    (dclssdpObj n r c A b (U 0) + 1)
  rw [isBounded_iff_forall_norm_le]; refine ⟨max B 0, ?_⟩
  rintro _ ⟨k, rfl⟩; by_contra! hgt
  linarith [hB (U k) (hseq.mem_psdCone k) ((le_max_left B 0).trans hgt.le),
    hseq.antitone_dclssdpObj hα hκ (Nat.zero_le k)]

/-! ### 4. Finite Serious Steps: Finite Termination and Eventual Null Steps -/

/-- Finite termination at `kbar`: if `0 ≤ α` and `V kbar = U kbar`, then `U kbar` is
`ε kbar`-DC stationary. -/
theorem IsSIPDCASeq.isEpsDCStationaryPt_of_eq (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hα : 0 ≤ α) {kbar : ℕ} (hterm : V kbar = U kbar) :
    IsEpsDCStationaryPt n r c A b (ε kbar) (U kbar) := by
  have hU_psd := hseq.mem_psdCone kbar
  have hmin : IsMinOn (inexactSubprobObj n c α A b (W kbar) (U kbar) (Δ kbar))
      (ProperCone.psdCone (Fin d)) (U kbar) := hterm ▸ (hseq.2.2 kbar).2.1
  obtain ⟨ζ, hζ, heq⟩ := (isMinOn_inexactSubprobObj_psdCone_iff hα hU_psd).mp hmin
  rw [sub_self, smul_zero, add_zero] at heq
  exact ⟨hU_psd, W kbar, hseq.mem_dcSecondSubdiff kbar, ζ, hζ,
    (sub_eq_zero.mp heq) ▸ (hseq.2.2 kbar).2.2.1⟩

/-- Under `Antitone ε`, finite termination `V kbar = U kbar` (`0 ≤ α`) yields an `ε 0`-DC
stationary point `U kbar`. -/
theorem IsSIPDCASeq.isEpsDCStationaryPt_zero_of_eq (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hα : 0 ≤ α) (hε : Antitone ε) {kbar : ℕ} (hterm : V kbar = U kbar) :
    IsEpsDCStationaryPt n r c A b (ε 0) (U kbar) :=
  (hseq.isEpsDCStationaryPt_of_eq hα hterm).mono (hε (Nat.zero_le kbar))

private lemma isDCStationaryPt_of_subseq_tendsto
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hα : 0 ≤ α)
    {idx : ℕ → ℕ} {Ubar Wbar : Matrix.SymmFrobenius (Fin d)}
    (hU : Tendsto (fun i ↦ U (idx i)) atTop (𝓝 Ubar))
    (hV : Tendsto (fun i ↦ V (idx i)) atTop (𝓝 Ubar))
    (hW : Tendsto (fun i ↦ W (idx i)) atTop (𝓝 Wbar))
    (hΔ : Tendsto (fun i ↦ Δ (idx i)) atTop (𝓝 0)) : IsDCStationaryPt n r c A b Ubar := by
  have hWbar := mem_dcSecondSubdiff_of_tendsto hU hW fun i ↦ hseq.mem_dcSecondSubdiff (idx i)
  let ζseq (i : ℕ) :=
    W (idx i) - dcFirstGrad n c A b (V (idx i)) - α • (V (idx i) - U (idx i)) + Δ (idx i)
  have hζ_mem (i : ℕ) : ζseq i ∈ psdNormalCone (V (idx i)) := by
    obtain ⟨ζ, hζ, heq⟩ :=
      (isMinOn_inexactSubprobObj_psdCone_iff hα (hseq.2.2 _).1).mp (hseq.2.2 (idx i)).2.1
    exact (sub_eq_zero.mp (by dsimp only [ζseq]; rw [← neg_zero, ← heq]; abel) : ζseq i = ζ) ▸ hζ
  let ζbar := Wbar - dcFirstGrad n c A b Ubar
  have hζ_lim : Tendsto ζseq atTop (𝓝 ζbar) := by
    have hgrad : Tendsto (fun i ↦ dcFirstGrad n c A b (V (idx i))) atTop
        (𝓝 (dcFirstGrad n c A b Ubar)) := ((continuous_dcFirstGrad n c A b).tendsto _).comp hV
    have hsmul : Tendsto (fun i ↦ α • (V (idx i) - U (idx i))) atTop (𝓝 0) := by
      simpa only [sub_self, smul_zero] using (hV.sub hU).const_smul α
    simpa only [ζbar, sub_zero, add_zero] using ((hW.sub hgrad).sub hsmul).add hΔ
  have hζbar := mem_psdNormalCone_of_tendsto hV hζ_lim hζ_mem
  exact isDCStationaryPt_iff.mpr
    ⟨(mem_psdNormalCone_iff.mp hζbar).1, Wbar, hWbar, ζbar, hζbar, by dsimp [ζbar]; abel⟩

/-- Eventual null steps after `khat`: if `0 < α`, `κ < 1`, `Tendsto ε atTop (𝓝 0)`, and every step
`k > khat` is a null step, then `V (k + 1) → U (khat + 1)` and `U (khat + 1)` is DC stationary. -/
theorem IsSIPDCASeq.tendsto_V_succ_and_isDCStationaryPt_of_not_isSeriousStep
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hα : 0 < α) (hκ : κ < 1)
    (hε : Tendsto ε atTop (𝓝 0)) {khat : ℕ} (hnull : ∀ k > khat, ¬ IsSeriousStep α κ V U Δ k) :
    Tendsto (fun k ↦ V (k + 1)) atTop (𝓝 (U (khat + 1))) ∧
      IsDCStationaryPt n r c A b (U (khat + 1)) := by
  have hconst (k : ℕ) (hk : khat + 1 ≤ k) :=
    hseq.eq_of_not_isSeriousStep_range hk fun m hm _ ↦ hnull m hm
  have hcoef : 0 < (1 - κ) * α / 2 := div_pos (mul_pos (sub_pos.mpr hκ) hα) zero_lt_two
  have hV : Tendsto V atTop (𝓝 (U (khat + 1))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨khat + 1, fun k hk ↦ ?_⟩)
        (by simpa only [mul_zero] using hε.const_mul (((1 - κ) * α / 2)⁻¹))
    have hns := hnull k hk; rw [isSeriousStep_iff, not_lt, (hconst k hk).1] at hns
    calc ‖V k - U (khat + 1)‖
        = ((1 - κ) * α / 2)⁻¹ * (((1 - κ) * α / 2) * ‖V k - U (khat + 1)‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcoef.ne', one_mul]
      _ ≤ ((1 - κ) * α / 2)⁻¹ * ε k :=
          mul_le_mul_of_nonneg_left (hns.trans (hseq.2.2 k).2.2.1) (inv_nonneg.mpr hcoef.le)
  have hΔ : Tendsto Δ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hseq.2.2 k).2.2.1) hε)
  exact ⟨hV.comp (tendsto_add_atTop_nat 1), isDCStationaryPt_of_subseq_tendsto hseq hα.le
    (idx := fun m ↦ m + (khat + 1)) (Wbar := W (khat + 1))
    (tendsto_const_nhds.congr fun m ↦ ((hconst _ (Nat.le_add_left _ _)).1).symm)
    (hV.comp (tendsto_add_atTop_nat (khat + 1)))
    (tendsto_const_nhds.congr fun m ↦ ((hconst _ (Nat.le_add_left _ _)).2).symm)
    (hΔ.comp (tendsto_add_atTop_nat (khat + 1)))⟩

/-- Eventual-constancy form of finite serious steps: if `0 < α`, `κ < 1`, `Tendsto ε atTop (𝓝 0)`,
and `∀ k > khat, U (k + 1) = U (khat + 1) ∧ W (k + 1) = W (khat + 1)`, then
`V (k + 1) → U (khat + 1)` and `U (khat + 1)` is a DC stationary point. -/
theorem IsSIPDCASeq.tendsto_V_succ_and_isDCStationaryPt_of_eventually_const
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hα : 0 < α) (hκ : κ < 1)
    (hε : Tendsto ε atTop (𝓝 0)) {khat : ℕ}
    (hconst : ∀ k > khat, U (k + 1) = U (khat + 1) ∧ W (k + 1) = W (khat + 1)) :
    Tendsto (fun k ↦ V (k + 1)) atTop (𝓝 (U (khat + 1))) ∧
      IsDCStationaryPt n r c A b (U (khat + 1)) := by
  refine hseq.tendsto_V_succ_and_isDCStationaryPt_of_not_isSeriousStep hα hκ hε fun k hk ↦ ?_
  rw [hseq.not_isSeriousStep_iff_eq]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
  · exact (hconst (khat + 1) (Nat.lt_succ_self khat)).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hconst (m + 1) hk).1.trans (hconst m (by omega)).1.symm

/-! ### 5. Global Subsequential Convergence -/

/-- Square-summability `Summable (fun k ↦ ‖U (k + 1) - U k‖ ^ 2)` for `0 ≤ c`, `0 < α`, `0 < κ`. -/
theorem IsSIPDCASeq.summable_norm_sub_sq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 < α) (hκ : 0 < κ) :
    Summable (fun k ↦ ‖U (k + 1) - U k‖ ^ 2) := by
  have hcoef : 0 < κ * α / 2 := div_pos (mul_pos hκ hα) zero_lt_two
  refine summable_of_sum_range_le (c := (κ * α / 2)⁻¹ * dclssdpObj n r c A b (U 0))
    (fun _ ↦ sq_nonneg _) fun K ↦ ?_
  have htele := Finset.sum_range_sub' (fun k ↦ dclssdpObj n r c A b (U k)) K
  have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hseq.sufficient_decrease k
  rw [← Finset.mul_sum] at hle
  have hsum : (κ * α / 2) * ∑ k ∈ Finset.range K, ‖U (k + 1) - U k‖ ^ 2 ≤
      dclssdpObj n r c A b (U 0) := by
    linarith [dclssdpObj_nonneg_of_mem_psdCone n r hc A b (hseq.mem_psdCone K)]
  calc ∑ k ∈ Finset.range K, ‖U (k + 1) - U k‖ ^ 2
      = (κ * α / 2)⁻¹ * ((κ * α / 2) * ∑ k ∈ Finset.range K, ‖U (k + 1) - U k‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcoef.ne', one_mul]
    _ ≤ (κ * α / 2)⁻¹ * dclssdpObj n r c A b (U 0) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcoef.le)

/-- Multi-step asymptotic regularity `lim_{k → ∞} ‖U (k + N) - U k‖ = 0` for all `N : ℕ`. -/
theorem IsSIPDCASeq.tendsto_norm_add_sub_zero (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hc : 0 ≤ c) (hα : 0 < α) (hκ : 0 < κ) (N : ℕ) :
    Tendsto (fun k ↦ ‖U (k + N) - U k‖) atTop (𝓝 0) := by
  have hstep : Tendsto (fun k ↦ ‖U (k + 1) - U k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (hseq.summable_norm_sub_sq hc hα hκ).tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  induction N with
  | zero => simp
  | succ m ih =>
    have hshift : Tendsto (fun k ↦ ‖U ((k + m) + 1) - U (k + m)‖) atTop (𝓝 0) :=
      hstep.comp (tendsto_add_atTop_nat m)
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        have heq : U (k + (m + 1)) - U k = (U ((k + m) + 1) - U (k + m)) + (U (k + m) - U k) := by
          rw [← add_assoc]; abel
        exact heq ▸ norm_add_le _ _) (by simpa only [add_zero] using hshift.add ih)

/-- **Global subsequential convergence under infinitely many serious steps**: if `0 ≤ c`, `0 < α`,
`0 < κ`, and `{k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite`, then every accumulation point `Ubar`
of `U` (`MapClusterPt Ubar atTop U`) is a DC stationary point. -/
theorem IsSIPDCASeq.isDCStationaryPt_of_mapClusterPt_of_infinite
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 < α) (hκ : 0 < κ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite)
    {Ubar : Matrix.SymmFrobenius (Fin d)} (hUbar : MapClusterPt Ubar atTop U) :
    IsDCStationaryPt n r c A b Ubar := by
  classical
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hUbar.tendsto_subseq
  have hex_ge (j : ℕ) : ∃ m : ℕ, φ j ≤ m ∧ IsSeriousStep α κ V U Δ m :=
    let ⟨m, hm_mem, hm_gt⟩ := hinf.exists_gt (φ j); ⟨m, hm_gt.le, hm_mem⟩
  let s (j : ℕ) : ℕ := Nat.find (hex_ge j)
  have hs_ge (j : ℕ) : φ j ≤ s j := (Nat.find_spec (hex_ge j)).1
  have hs_ser (j : ℕ) : IsSeriousStep α κ V U Δ (s j) := (Nat.find_spec (hex_ge j)).2
  have hUW_s (j : ℕ) := hseq.eq_of_not_isSeriousStep_range (hs_ge j)
    fun m h1 h2 hs ↦ Nat.find_min (hex_ge j) h2 ⟨h1, hs⟩
  have hVs_eq (j : ℕ) : U (s j + 1) = V (s j) := ((hseq.2.2 (s j)).2.2.2.1 (hs_ser j)).1
  have hUs_lim : Tendsto (fun j ↦ U (s j)) atTop (𝓝 Ubar) :=
    hφ_lim.congr fun j ↦ ((hUW_s j).1).symm
  have hstep_s : Tendsto (fun j ↦ ‖U (s j + 1) - U (s j)‖) atTop (𝓝 0) :=
    (hseq.tendsto_norm_add_sub_zero hc hα hκ 1).comp
      (tendsto_atTop_mono hs_ge hφ_mono.tendsto_atTop)
  have hdiff_s : Tendsto (fun j ↦ V (s j) - U (s j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [← hVs_eq] using hstep_s)
  have hVs_lim : Tendsto (fun j ↦ V (s j)) atTop (𝓝 Ubar) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_s.add hUs_lim
  have hΔs_lim : Tendsto (fun j ↦ Δ (s j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hs_ser j).le.trans_eq (by rw [← hVs_eq]))
      (by simpa only [mul_zero] using hstep_s.const_mul ((1 - κ) * α / 2))
  have hWs_bdd (j : ℕ) : W (s j) ∈ Metric.closedBall (0 : Matrix.SymmFrobenius (Fin d))
      (c * Real.sqrt r) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_mul_sqrt_of_mem_dcSecondSubdiff hc (hseq.mem_dcSecondSubdiff (s j))
  obtain ⟨Wbar, _, ψ, hψ_mono, hWψ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hWs_bdd
  have hψ := hψ_mono.tendsto_atTop
  exact isDCStationaryPt_of_subseq_tendsto hseq hα.le (idx := fun i ↦ s (ψ i))
    (hUs_lim.comp hψ) (hVs_lim.comp hψ) hWψ_lim (hΔs_lim.comp hψ)

/-- **Unconditional global subsequential convergence of s-iPDCA** (covering both finitely and
infinitely many serious steps). -/
theorem IsSIPDCASeq.isDCStationaryPt_of_mapClusterPt
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hc : 0 ≤ c) (hα : 0 < α) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hε : Tendsto ε atTop (𝓝 0))
    {Ubar : Matrix.SymmFrobenius (Fin d)} (hUbar : MapClusterPt Ubar atTop U) :
    IsDCStationaryPt n r c A b Ubar := by
  rcases {k : ℕ | IsSeriousStep α κ V U Δ k}.finite_or_infinite with hfin | hinf
  · classical
    let khat : ℕ := hfin.toFinset.sup id
    have hnull : ∀ k > khat, ¬ IsSeriousStep α κ V U Δ k := fun k hk hs ↦
      hk.not_ge (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hs))
    have hU_ev : (fun _ ↦ U (khat + 1)) =ᶠ[atTop] U := Filter.eventually_atTop.mpr ⟨khat + 1,
      fun k hk ↦ ((hseq.eq_of_not_isSeriousStep_range hk fun m hm _ ↦ hnull m hm).1).symm⟩
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hUbar.tendsto_subseq
    exact (tendsto_nhds_unique hφ_lim
      ((tendsto_const_nhds.congr' hU_ev).comp hφ_mono.tendsto_atTop)) ▸
      (hseq.tendsto_V_succ_and_isDCStationaryPt_of_not_isSeriousStep hα hκ1 hε hnull).2
  · exact hseq.isDCStationaryPt_of_mapClusterPt_of_infinite hc hα hκ0 hinf hUbar

/-- Existence of a DC stationary accumulation point under infinitely many serious steps when
`0 < n`, `0 < c`, `0 < α`, `0 < κ`, and `SatisfiesRIP r A`. -/
theorem IsSIPDCASeq.exists_mapClusterPt_isDCStationaryPt_of_infinite
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hn : 0 < n) (hc : 0 < c)
    (hα : 0 < α) (hκ : 0 < κ) (hRIP : SatisfiesRIP r A)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    ∃ Ubar : Matrix.SymmFrobenius (Fin d),
      MapClusterPt Ubar atTop U ∧ IsDCStationaryPt n r c A b Ubar := by
  obtain ⟨Ubar, _, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (hseq.isBounded_range_U hn hc hα.le hκ.le hRIP) Set.mem_range_self
  have hcl := MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt
  exact ⟨Ubar, hcl, hseq.isDCStationaryPt_of_mapClusterPt_of_infinite hc.le hα hκ hinf hcl⟩

/-- Unconditional existence of a DC stationary accumulation point of `U` when `0 < n`, `0 < c`,
`0 < α`, `0 < κ`, `κ < 1`, `Tendsto ε atTop (𝓝 0)`, and `SatisfiesRIP r A`. -/
theorem IsSIPDCASeq.exists_mapClusterPt_isDCStationaryPt
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hn : 0 < n) (hc : 0 < c)
    (hα : 0 < α) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hε : Tendsto ε atTop (𝓝 0))
    (hRIP : SatisfiesRIP r A) :
    ∃ Ubar : Matrix.SymmFrobenius (Fin d),
      MapClusterPt Ubar atTop U ∧ IsDCStationaryPt n r c A b Ubar := by
  obtain ⟨Ubar, _, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (hseq.isBounded_range_U hn hc hα.le hκ0.le hRIP) Set.mem_range_self
  have hcl := MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt
  exact ⟨Ubar, hcl, hseq.isDCStationaryPt_of_mapClusterPt hc.le hα hκ0 hκ1 hε hcl⟩

end ConvergenceAnalysis

end Papers.arxiv_2105_12389
