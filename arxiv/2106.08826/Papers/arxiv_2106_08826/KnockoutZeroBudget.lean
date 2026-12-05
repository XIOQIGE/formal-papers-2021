module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_08826.Knockout

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Zero-Budget Safe-Subgraph Reduction and Knockout Witness

Formalization of the Section 3.4 zero-budget (`B = 0`) shortest-path reduction on the safe induced
subgraph `safeGraph G d target Ω` and concrete `Fin 4` non-vacuity and budget-separation witness
from Section 3 of J. E. Beasley, *A discrete optimisation approach for target
path planning whilst evading sensors* (`arXiv:2106.08826`, June 2021, rev. September 2021).

## Main declarations

- `Papers.arxiv_2106_08826.x_eq_zero_of_vulnerable_of_lam_zero`
- `Papers.arxiv_2106_08826.x_eq_zero_of_vulnerable_of_zero_budget`
- `Papers.arxiv_2106_08826.zeroBudget_fixedTarget_feasible_iff`
- `Papers.arxiv_2106_08826.zeroBudget_horizonTarget_feasible_iff`
- `Papers.arxiv_2106_08826.zeroBudget_minTimeObj_eq_safeGraph_iInf`
- `Papers.arxiv_2106_08826.knockout_fin4_witness`

## Source correspondence

Corresponds to `report.tex` (`arXiv:2106.08826`):
- Section 3.4 (`\label{sec3a}`, lines 1088–1096): `B = 0` safe-subgraph reduction and minimum
  time to target characterization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

private lemma exists_eq_one_of_one_le_sum_binary {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) (hle : 1 ≤ ∑ i ∈ s, f i) :
    ∃ i ∈ s, f i = 1 := by
  by_contra hnone; push Not at hnone
  have hzero : ∑ i ∈ s, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hf i hi).eq_zero_of_ne_one (hnone i hi)
  linarith

/-! ### Zero-budget shortest-path reduction on safeGraph (Section 3.4, B = 0) -/

section ZeroBudgetGraph

variable {V α σ : Type*} {T : ℕ} [Fintype V] [Fintype α] [DecidableEq V] [Fintype σ]

omit [Fintype α] in
/-- If all sensors covering a vulnerable vertex `v` are active at time `t ≥ 1`, then no agent
can occupy `v` at time `t`. -/
theorem x_eq_zero_of_vulnerable_of_lam_zero {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {lam : σ → Fin (T + 1) → ℝ}
    {y : σ → α → Fin (T + 1) → ℝ} (hxbin : IsBinaryMovementVars x)
    (hynn : ∀ s a t, 0 ≤ y s a t) (hdeq2 : SatisfiesDetectLower d target Ω x lam y)
    (hdeq3 : SatisfiesDetectLimit Ω y) {a : α} {t : Fin (T + 1)} {v : V} (ht : 0 < t.val)
    (hv : v ∈ vulnerableVertices d target Ω) (hlam0 : ∀ s, d s v = true → lam s t = 0) :
    x a t (some v) = 0 := by
  refine (hxbin a t (some v)).eq_zero_of_ne_one fun hx1 ↦ ?_
  have hcard_le :
      ((Finset.univ.filter (fun s ↦ d s v = true)).card : ℝ) ≤ ∑ s : σ, y s a t := by
    rw [show ((Finset.univ.filter (fun s ↦ d s v = true)).card : ℝ) =
      ∑ _s ∈ Finset.univ.filter (fun s ↦ d s v = true), (1 : ℝ) by simp]
    refine (Finset.sum_le_sum fun s hs ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun s _ _ ↦ hynn s a t))
    have hd : d s v = true := (Finset.mem_filter.mp hs).2
    have hsub := hdeq2 s a t v ht hv hd
    rw [hx1, hlam0 s hd, sub_zero] at hsub; exact hsub
  have hΩle : (Ω : ℝ) ≤ ((Finset.univ.filter (fun s ↦ d s v = true)).card : ℝ) := by
    exact_mod_cast (mem_vulnerableVertices_iff.mp hv).2
  linarith [hdeq3 a t ht]

/-- Under zero knockout budget (`B = 0`) and strictly positive knockout costs, no agent can visit
any vulnerable vertex at any positive time `t ≥ 1`. -/
theorem x_eq_zero_of_vulnerable_of_zero_budget {K : σ → V → Bool} {d : σ → V → Bool} {target : V}
    {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} {M : ℝ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    {lam : σ → Fin (T + 1) → ℝ} {y : σ → α → Fin (T + 1) → ℝ}
    (hxbin : IsBinaryMovementVars x) (hC : ∀ a, 0 < C a)
    (hfeas : IsKnockoutFeasible K d target Ω C 0 Δ M x αVar lam y)
    {a : α} {t : Fin (T + 1)} {v : V} (ht : 0 < t.val)
    (hv : v ∈ vulnerableVertices d target Ω) : x a t (some v) = 0 := by
  have hlam0 := lam_eq_zero_of_budget_nonpos hfeas.binary hC le_rfl hfeas.budget hfeas.disabledUpper
  exact x_eq_zero_of_vulnerable_of_lam_zero hxbin (fun s a t ↦ (hfeas.binary.y s a t).nonneg)
    hfeas.detectLower hfeas.detectLimit ht hv (fun s _ ↦ hlam0 s t ht)

omit [Fintype α] in
private lemma absorbingWalk_safe_walk {G : SimpleGraph V} {d : σ → V → Bool} {target : V} {Ω : ℕ}
    {γ : α → V} {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos)
    {a : α} (hγ : γ a ∈ safeVertices d target Ω)
    (hsafe : ∀ (τ : Fin (T + 1)) (v : V), 0 < τ.val → pos a τ = some v →
      v ∈ safeVertices d target Ω) :
    ∀ k (hk : k < T + 1) (v : V), pos a ⟨k, hk⟩ = some v →
      ∃ hv : v ∈ safeVertices d target Ω,
        ∃ w : (safeGraph G d target Ω).Walk ⟨γ a, hγ⟩ ⟨v, hv⟩, w.length ≤ k := by
  intro k; induction k with
  | zero =>
    intro hk v hp0; have h0 : pos a ⟨0, hk⟩ = some (γ a) := hwalk.init a
    rw [h0] at hp0; obtain rfl := Option.some.inj hp0; exact ⟨hγ, .nil, by simp⟩
  | succ k ih =>
    intro hk v hpk; have hk_prev : k < T + 1 := Nat.lt_trans (Nat.lt_succ_self k) hk
    let stepIdx : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hstep := hwalk.step a stepIdx
    have hcast : stepIdx.castSucc = ⟨k, hk_prev⟩ := Fin.ext rfl
    have hsucc : stepIdx.succ = ⟨k + 1, hk⟩ := Fin.ext rfl
    rw [hcast, hsucc, hpk] at hstep
    cases hprev : pos a ⟨k, hk_prev⟩ with
    | none => rw [hprev] at hstep; simp at hstep
    | some u =>
      rw [hprev, isAbsorbingStep_some_some] at hstep; obtain ⟨_, w, hwlen⟩ := ih hk_prev u hprev
      have hv := hsafe ⟨k + 1, hk⟩ v (Nat.succ_pos k) hpk; rcases hstep with rfl | hadj
      · exact ⟨hv, w.copy rfl rfl, hwlen.trans (Nat.le_succ k)⟩
      · exact ⟨hv, w.concat (safeGraph_adj.mpr hadj),
          by simp [SimpleGraph.Walk.length_concat]; omega⟩

private lemma safe_walk_of_zeroBudget {G : SimpleGraph V} {γ : α → V} {K : σ → V → Bool}
    {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} {M : ℝ}
    {pos : α → Fin (T + 1) → Option V} {αVar : α → Fin (T + 1) → V → ℝ}
    {lam : σ → Fin (T + 1) → ℝ} {y : σ → α → Fin (T + 1) → ℝ}
    (hwalk : IsAbsorbingWalk G γ T pos) (hC : ∀ a, 0 < C a)
    (hkfeas : IsKnockoutFeasible K d target Ω C 0 Δ M (indicatorOfWalk pos) αVar lam y)
    {a : α} (hγ : γ a ∈ safeVertices d target Ω) {t : Fin (T + 1)} (ht : pos a t = some target) :
    ∃ w : (safeGraph G d target Ω).Walk ⟨γ a, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩,
      w.length ≤ t.val := by
  have hsafe : ∀ (τ : Fin (T + 1)) (v : V), 0 < τ.val → pos a τ = some v →
      v ∈ safeVertices d target Ω := fun τ v hτ hpv hv ↦ by
    have hx1 : indicatorOfWalk pos a τ (some v) = 1 := indicatorOfWalk_eq_one_iff.mpr hpv
    have hx0 := x_eq_zero_of_vulnerable_of_zero_budget (isBinaryMovementVars_indicatorOfWalk pos)
      hC hkfeas (a := a) hτ hv
    linarith
  obtain ⟨_, w, hwlen⟩ := absorbingWalk_safe_walk hwalk hγ hsafe t.val t.isLt target ht
  exact ⟨w, hwlen⟩

omit [Fintype V] [Fintype σ] in
private lemma exists_horizon_hit {pos : α → Fin (T + 1) → Option V} {target : V}
    (htgt : SatisfiesHorizonTarget (indicatorOfWalk pos) target) :
    ∃ (a : α) (t : Fin (T + 1)), 0 < t.val ∧ pos a t = some target := by
  have hsum_ge : 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : α × Fin (T + 1) ↦ 0 < p.2.val),
      indicatorOfWalk pos p.1 p.2 (some target) := by
    rw [satisfiesHorizonTarget_iff] at htgt
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simpa only [Finset.sum_filter] using htgt
  obtain ⟨⟨a, t⟩, hmem, h1⟩ := exists_eq_one_of_one_le_sum_binary
    (Finset.univ.filter (fun p : α × Fin (T + 1) ↦ 0 < p.2.val))
    (fun p _ ↦ isBinaryMovementVars_indicatorOfWalk pos p.1 p.2 (some target)) hsum_ge
  exact ⟨a, t, (Finset.mem_filter.mp hmem).2, indicatorOfWalk_eq_one_iff.mp h1⟩

private def walkPosFixed [DecidableEq α] {G : SimpleGraph V} {d : σ → V → Bool} {target : V}
    {Ω : ℕ} (γ : α → V) {T : ℕ} (a₀ : α) {hγ : γ a₀ ∈ safeVertices d target Ω}
    (p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩) :
    α → Fin (T + 1) → Option V :=
  fun a t ↦ if a = a₀ then some (p.getVert t.val).1 else if t.val = 0 then some (γ a) else none

omit [Fintype α] in
private lemma walkPosFixed_isAbsorbingWalk [DecidableEq α] {G : SimpleGraph V} {d : σ → V → Bool}
    {target : V} {Ω : ℕ} (γ : α → V) {T : ℕ} (a₀ : α) {hγ : γ a₀ ∈ safeVertices d target Ω}
    (p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩) :
    IsAbsorbingWalk G γ T (walkPosFixed γ a₀ p) := by
  refine ⟨fun a ↦ by by_cases ha : a = a₀ <;> simp [walkPosFixed, ha], fun a t ↦ ?_⟩
  by_cases ha : a = a₀
  · subst ha; simp only [walkPosFixed, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
      isAbsorbingStep_some_some]
    by_cases ht : t.val < p.length
    · exact Or.inr (safeGraph_adj.mp (p.adj_getVert_succ ht))
    · left; rw [p.getVert_of_length_le (not_lt.mp ht),
        p.getVert_of_length_le (Nat.le_trans (not_lt.mp ht) (Nat.le_succ _))]
  · simp only [walkPosFixed, ha, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]; split_ifs <;> simp

private def walkPosHorizon [DecidableEq α] {G : SimpleGraph V} {d : σ → V → Bool} {target : V}
    {Ω : ℕ} (γ : α → V) {T : ℕ} (a₀ : α) {hγ : γ a₀ ∈ safeVertices d target Ω}
    (p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩) :
    α → Fin (T + 1) → Option V :=
  fun a t ↦ if a = a₀ then if t.val ≤ max 1 p.length then some (p.getVert t.val).1 else none
    else if t.val = 0 then some (γ a) else none

omit [Fintype α] in
private lemma walkPosHorizon_self [DecidableEq α] {G : SimpleGraph V} {d : σ → V → Bool}
    {target : V} {Ω : ℕ} (γ : α → V) {T : ℕ} (a₀ : α) {hγ : γ a₀ ∈ safeVertices d target Ω}
    (p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩)
    (t : Fin (T + 1)) : walkPosHorizon γ a₀ p a₀ t =
      if t.val ≤ max 1 p.length then some (p.getVert t.val).1 else none := by
  simp only [walkPosHorizon, ↓reduceIte]

omit [Fintype α] in
private lemma walkPosHorizon_ne [DecidableEq α] {G : SimpleGraph V} {d : σ → V → Bool}
    {target : V} {Ω : ℕ} (γ : α → V) {T : ℕ} {a₀ a : α} {hγ : γ a₀ ∈ safeVertices d target Ω}
    (p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩)
    (ha : a ≠ a₀) (t : Fin (T + 1)) :
    walkPosHorizon γ a₀ p a t = if t.val = 0 then some (γ a) else none := by
  simp only [walkPosHorizon, ha, ↓reduceIte]

omit [Fintype α] in
private lemma walkPosHorizon_isAbsorbingWalk [DecidableEq α] {G : SimpleGraph V} {d : σ → V → Bool}
    {target : V} {Ω : ℕ} (γ : α → V) {T : ℕ} (a₀ : α) {hγ : γ a₀ ∈ safeVertices d target Ω}
    (p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩) :
    IsAbsorbingWalk G γ T (walkPosHorizon γ a₀ p) := by
  refine ⟨fun a ↦ by by_cases ha : a = a₀ <;> simp [walkPosHorizon, ha], fun a t ↦ ?_⟩
  by_cases ha : a = a₀
  · subst ha; by_cases hsucc : t.val + 1 ≤ max 1 p.length
    · simp only [walkPosHorizon_self, Fin.val_castSucc, Fin.val_succ,
        Nat.le_trans (Nat.le_succ _) hsucc, hsucc, ↓reduceIte, isAbsorbingStep_some_some]
      by_cases ht : t.val < p.length
      · exact Or.inr (safeGraph_adj.mp (p.adj_getVert_succ ht))
      · left; rw [p.getVert_of_length_le (not_lt.mp ht),
          p.getVert_of_length_le (Nat.le_trans (not_lt.mp ht) (Nat.le_succ _))]
    · have hnone : walkPosHorizon γ a p a t.succ = none := by
        rw [walkPosHorizon_self]; simp [Fin.val_succ, hsucc]
      rw [hnone]; cases walkPosHorizon γ a p a t.castSucc <;> trivial
  · have hnone : walkPosHorizon γ a₀ p a t.succ = none := by
      rw [walkPosHorizon_ne γ p ha]; simp [Fin.val_succ]
    rw [hnone]; cases walkPosHorizon γ a₀ p a t.castSucc <;> trivial

private lemma zeroBudget_knockoutFeasible_of_safe {K : σ → V → Bool} {d : σ → V → Bool}
    {target : V} {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} (M : ℝ) (hΩ : 0 < Ω)
    {x : α → Fin (T + 1) → Option V → ℝ} (hxbin : IsBinaryMovementVars x)
    (hsafe : ∀ a (t : Fin (T + 1)) v, 0 < t.val → x a t (some v) = 1 →
      v ∈ safeVertices d target Ω) :
    IsKnockoutFeasible K d target Ω C 0 Δ M x (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  refine ⟨⟨fun _ _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ _ _ ↦ Optimization.isBinary_zero⟩, fun a t v _ ↦ (hxbin a t (some v)).nonneg,
    fun _ _ _ _ _ ↦ rfl, by rw [satisfiesKnockoutBudget_iff]; simp,
    fun s t _ ↦ by rw [knockoutWindowCount_eq_zero_of_zero K Δ (fun _ _ _ _ ↦ rfl) s t],
    fun s t _ ↦ by rw [knockoutWindowCount_eq_zero_of_zero K Δ (fun _ _ _ _ ↦ rfl) s t, zero_div],
    fun s a t v ht hv _ ↦ ?_, fun a t _ ↦ ?_⟩
  · rw [(hxbin a t (some v)).eq_zero_of_ne_one fun hx1 ↦ (hsafe a t v ht hx1) hv, sub_zero]
  · have hΩ1 : (1 : ℝ) ≤ (Ω : ℝ) := by exact_mod_cast hΩ
    simp only [Finset.sum_const_zero]; linarith

omit [Fintype α] in
private lemma edist_safeGraph_le_imp_path {G : SimpleGraph V} {γ : α → V} {d : σ → V → Bool}
    {target : V} {Ω : ℕ} {a₀ : α} {hγ : γ a₀ ∈ safeVertices d target Ω}
    (hed : (safeGraph G d target Ω).edist ⟨γ a₀, hγ⟩
      ⟨target, target_mem_safeVertices d target Ω⟩ ≤ (T : ℕ∞)) :
    ∃ p : (safeGraph G d target Ω).Walk ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩,
      p.IsPath ∧ p.length =
        (safeGraph G d target Ω).dist ⟨γ a₀, hγ⟩ ⟨target, target_mem_safeVertices d target Ω⟩ ∧
      p.length ≤ T := by
  have hreach := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top T) hed)
  obtain ⟨p, hpPath, hplen⟩ := hreach.exists_path_of_dist
  exact ⟨p, hpPath, hplen, Nat.cast_le.mp (by rw [hplen, hreach.coe_dist_eq_edist]; exact hed)⟩

/-- Section 3.4 (`B = 0`, fixed-horizon target arrival): under `∀ a, 0 < C a`, `0 < Ω`, and
`∀ a, γ a ∈ safeVertices d target Ω`, a feasible `B = 0` movement-and-knockout solution reaching
`target` at time `T` exists iff some agent can reach `target` in `safeGraph` in `≤ T` steps. -/
theorem zeroBudget_fixedTarget_feasible_iff {G : SimpleGraph V} {γ : α → V} {K : σ → V → Bool}
    {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} {M : ℝ}
    (hγ : ∀ a, γ a ∈ safeVertices d target Ω) (hC : ∀ a, 0 < C a) (hΩ : 0 < Ω) :
    (∃ x αVar lam y, IsMovementFeasible G γ T x ∧ SatisfiesFixedTarget x target ∧
        IsKnockoutFeasible K d target Ω C 0 Δ M x αVar lam y) ↔
      ∃ a : α, (safeGraph G d target Ω).edist ⟨γ a, hγ a⟩
        ⟨target, target_mem_safeVertices d target Ω⟩ ≤ (T : ℕ∞) := by
  classical
  constructor
  · rintro ⟨x, αVar, lam, y, hxfeas, hfixed, hkfeas⟩
    obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hxfeas
    rw [satisfiesFixedTarget_iff] at hfixed
    obtain ⟨a, _, ha1⟩ := exists_eq_one_of_one_le_sum_binary Finset.univ
      (fun b _ ↦ isBinaryMovementVars_indicatorOfWalk pos b (Fin.last T) (some target)) hfixed
    obtain ⟨w, hwlen⟩ := safe_walk_of_zeroBudget hwalk hC hkfeas (hγ a)
      (indicatorOfWalk_eq_one_iff.mp ha1)
    exact ⟨a, (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hwlen)⟩
  · rintro ⟨a₀, hed⟩
    obtain ⟨p, _, _, hplen⟩ := edist_safeGraph_le_imp_path hed
    let pos := walkPosFixed (T := T) γ a₀ p; let x := indicatorOfWalk pos
    have hxfeas : IsMovementFeasible G γ T x :=
      isMovementFeasible_indicatorOfWalk_iff.mpr (walkPosFixed_isAbsorbingWalk γ a₀ p)
    have hfixed : SatisfiesFixedTarget x target := by
      rw [satisfiesFixedTarget_iff]
      have hx1 : x a₀ (Fin.last T) (some target) = 1 := by
        rw [indicatorOfWalk_eq_one_iff]; change walkPosFixed (T := T) γ a₀ p a₀ (Fin.last T) = _
        simp [walkPosFixed, p.getVert_of_length_le hplen]
      exact hx1.symm.le.trans (Finset.single_le_sum
        (fun a _ ↦ (hxfeas.binary a (Fin.last T) (some target)).nonneg) (Finset.mem_univ a₀))
    have hsafe : ∀ a (t : Fin (T + 1)) v, 0 < t.val → x a t (some v) = 1 →
        v ∈ safeVertices d target Ω := by
      intro a t v ht hx1; have hpos := indicatorOfWalk_eq_one_iff.mp hx1; by_cases ha : a = a₀
      · subst ha; simp only [pos, walkPosFixed, ↓reduceIte, Option.some.injEq] at hpos
        rw [← hpos]; exact (p.getVert t.val).2
      · simp [pos, walkPosFixed, ha, Nat.ne_of_gt ht] at hpos
    exact ⟨x, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, hxfeas, hfixed,
      zeroBudget_knockoutFeasible_of_safe M hΩ hxfeas.binary hsafe⟩

private lemma horizon_witness_of_safeGraph_edist {G : SimpleGraph V} {γ : α → V} {K : σ → V → Bool}
    {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} (M : ℝ) (hT : 0 < T)
    (hΩ : 0 < Ω) {a₀ : α} (hγ : γ a₀ ∈ safeVertices d target Ω)
    (hed : (safeGraph G d target Ω).edist ⟨γ a₀, hγ⟩
      ⟨target, target_mem_safeVertices d target Ω⟩ ≤ (T : ℕ∞)) :
    ∃ x αVar lam y, IsMovementFeasible G γ T x ∧ SatisfiesHorizonTarget x target ∧
      SatisfiesTargetExit x target ∧ SatisfiesExcessAgentsKnockout x αVar target ∧
      IsSingleUsedAgent x ∧ IsKnockoutFeasible K d target Ω C 0 Δ M x αVar lam y ∧
      minTimeObj x target = ((max 1 ((safeGraph G d target Ω).dist ⟨γ a₀, hγ⟩
        ⟨target, target_mem_safeVertices d target Ω⟩) : ℕ) : ℝ) := by
  classical
  obtain ⟨p, hpPath, hplen, hpT⟩ := edist_safeGraph_le_imp_path hed
  let k : ℕ := max 1 p.length; have hk1 : 1 ≤ k := le_max_left 1 p.length
  let pos := walkPosHorizon (T := T) γ a₀ p; let x := indicatorOfWalk pos
  have hxfeas : IsMovementFeasible G γ T x :=
    isMovementFeasible_indicatorOfWalk_iff.mpr (walkPosHorizon_isAbsorbingWalk γ a₀ p)
  let tHit : Fin (T + 1) := ⟨k, Nat.lt_succ_of_le (max_le hT hpT)⟩
  have hit_iff : ∀ a (t : Fin (T + 1)), 0 < t.val →
      (pos a t = some target ↔ a = a₀ ∧ t = tHit) := by
    intro a t htpos; constructor
    · intro hpt; by_cases ha : a = a₀
      · subst ha; refine ⟨rfl, Fin.ext ?_⟩
        dsimp only [pos] at hpt; rw [walkPosHorizon_self] at hpt; split_ifs at hpt with htk
        have hgv : p.getVert t.val = ⟨target, target_mem_safeVertices d target Ω⟩ :=
          Subtype.ext (Option.some.inj hpt)
        change t.val = k; by_cases hp0 : p.length = 0
        · have hk_eq : k = 1 := by simp [k, hp0]
          omega
        · have hk_eq : k = p.length := max_eq_right (Nat.pos_of_ne_zero hp0)
          rw [(hpPath.getVert_eq_end_iff (hk_eq ▸ htk)).mp hgv, hk_eq]
      · dsimp only [pos] at hpt; rw [walkPosHorizon_ne γ p ha] at hpt
        simp [Nat.ne_of_gt htpos] at hpt
    · rintro ⟨rfl, rfl⟩; dsimp only [pos]; rw [walkPosHorizon_self]
      simp only [tHit, show k ≤ max 1 p.length from le_rfl, ↓reduceIte]
      rw [p.getVert_of_length_le (le_max_right 1 p.length)]
  have hHit1 : x a₀ tHit (some target) = 1 :=
    indicatorOfWalk_eq_one_iff.mpr ((hit_iff a₀ tHit hk1).mpr ⟨rfl, rfl⟩)
  have htgt : SatisfiesHorizonTarget x target := by
    rw [satisfiesHorizonTarget_iff]
    exact (hHit1.symm.le.trans (Finset.single_le_sum (fun t _ ↦
      (hxfeas.binary a₀ t (some target)).nonneg) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ tHit, hk1⟩))).trans (Finset.single_le_sum (fun a _ ↦
      Finset.sum_nonneg fun t _ ↦ (hxfeas.binary a t (some target)).nonneg) (Finset.mem_univ a₀))
  have hexit : SatisfiesTargetExit x target := by
    intro a t htpos; rcases hxfeas.binary a t.castSucc (some target) with h0 | h1
    · rw [h0]; exact (hxfeas.binary a t.succ none).nonneg
    · obtain ⟨rfl, hcast⟩ := (hit_iff a t.castSucc htpos).mp (indicatorOfWalk_eq_one_iff.mp h1)
      have hsucc_gt : ¬ (t.succ.val ≤ max 1 p.length) := by
        have htc : t.castSucc.val = k := congrArg Fin.val hcast
        simp only [Fin.val_castSucc] at htc; change ¬ (t.succ.val ≤ k); simp [Fin.val_succ, htc]
      have hnone1 : x a t.succ none = 1 := by
        rw [indicatorOfWalk_eq_one_iff]; dsimp only [pos]
        rw [walkPosHorizon_self]; simp only [hsucc_gt, ↓reduceIte]
      rw [h1, hnone1]
  have hsingle : IsSingleUsedAgent x := by
    intro hTpos; let t1 : Fin (T + 1) := ⟨1, Nat.succ_lt_succ hTpos⟩
    have ha0_none : x a₀ t1 none = 0 := by
      rw [indicatorOfWalk_eq_zero_iff]; dsimp only [pos]; rw [walkPosHorizon_self]; simp [t1]
    have hsum_eq : ∑ a : α, x a t1 none = ∑ a ∈ Finset.univ.erase a₀, (1 : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun a ↦ x a t1 none) (Finset.mem_univ a₀),
        ha0_none, zero_add]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [indicatorOfWalk_eq_one_iff]; dsimp only [pos]
      rw [walkPosHorizon_ne γ p (Finset.mem_erase.mp ha).1]; simp [t1]
    rw [hsum_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a₀⟩), Nat.cast_one]
  have hexcess : SatisfiesExcessAgentsKnockout x (fun _ _ _ ↦ 0) target := by
    refine satisfiesExcessAgentsKnockout_of_satisfiesExcessAgents (fun _ _ _ _ ↦ le_rfl) ?_
    intro a hTpos; by_cases ha : a = a₀
    · subst ha
      have hmem_hit : tHit ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ tHit, Nat.lt_of_lt_of_le Nat.zero_lt_one hk1⟩
      have hsum_ge := hHit1.symm.le.trans (Finset.single_le_sum (f := fun t ↦ x a t (some target))
        (fun t _ ↦ (hxfeas.binary a t (some target)).nonneg) hmem_hit)
      linarith [(hxfeas.binary a ⟨1, Nat.succ_lt_succ hTpos⟩ none).nonneg]
    · have hnone : x a ⟨1, Nat.succ_lt_succ hTpos⟩ none = 1 := by
        rw [indicatorOfWalk_eq_one_iff]; dsimp only [pos]; rw [walkPosHorizon_ne γ p ha]; simp
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          x a t (some target) :=
        Finset.sum_nonneg fun t _ ↦ (hxfeas.binary a t (some target)).nonneg
      linarith
  have hsafe : ∀ a (t : Fin (T + 1)) v, 0 < t.val → x a t (some v) = 1 →
      v ∈ safeVertices d target Ω := by
    intro a t v ht hx1; have hpos := indicatorOfWalk_eq_one_iff.mp hx1; by_cases ha : a = a₀
    · subst ha; dsimp only [pos] at hpos; rw [walkPosHorizon_self] at hpos; split_ifs at hpos
      exact (Option.some.inj hpos) ▸ (p.getVert t.val).2
    · dsimp only [pos] at hpos; rw [walkPosHorizon_ne γ p ha] at hpos
      simp [Nat.ne_of_gt ht] at hpos
  have hobj : minTimeObj x target = (k : ℝ) := by
    rw [minTimeObj_eq_sum_pos, Finset.sum_eq_single a₀ _ (fun h ↦ absurd (Finset.mem_univ a₀) h)]
    · rw [Finset.sum_eq_single tHit _ (fun h ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ tHit, hk1⟩) h), hHit1, mul_one]
      intro t ht hne; rw [(hxfeas.binary a₀ t (some target)).eq_zero_of_ne_one fun h1 ↦
        hne ((hit_iff a₀ t (Finset.mem_filter.mp ht).2).mp (indicatorOfWalk_eq_one_iff.mp h1)).2,
        mul_zero]
    · intro a _ ha; refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [(hxfeas.binary a t (some target)).eq_zero_of_ne_one fun h1 ↦
        ha ((hit_iff a t (Finset.mem_filter.mp ht).2).mp (indicatorOfWalk_eq_one_iff.mp h1)).1,
        mul_zero]
  refine ⟨x, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, hxfeas, htgt, hexit, hexcess,
    hsingle, zeroBudget_knockoutFeasible_of_safe M hΩ hxfeas.binary hsafe, ?_⟩
  rw [hobj, ← hplen]

/-- Section 3.4 (`B = 0`, positive-time target horizon with target exit and excess-agent
elimination): for `0 < T`, a feasible `B = 0` solution exists iff some agent can reach `target`
in `safeGraph` within at most `T` steps. -/
theorem zeroBudget_horizonTarget_feasible_iff {G : SimpleGraph V} {γ : α → V} {K : σ → V → Bool}
    {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} {M : ℝ}
    (hT : 0 < T) (hγ : ∀ a, γ a ∈ safeVertices d target Ω) (hC : ∀ a, 0 < C a) (hΩ : 0 < Ω) :
    (∃ x αVar lam y, IsMovementFeasible G γ T x ∧ SatisfiesHorizonTarget x target ∧
        SatisfiesTargetExit x target ∧ SatisfiesExcessAgentsKnockout x αVar target ∧
        IsKnockoutFeasible K d target Ω C 0 Δ M x αVar lam y) ↔
      ∃ a : α, (safeGraph G d target Ω).edist ⟨γ a, hγ a⟩
        ⟨target, target_mem_safeVertices d target Ω⟩ ≤ (T : ℕ∞) := by
  classical
  constructor
  · rintro ⟨x, αVar, lam, y, hxfeas, htgt, _, _, hkfeas⟩
    obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hxfeas
    obtain ⟨a, t, _, hpt⟩ := exists_horizon_hit (pos := pos) htgt
    obtain ⟨w, hwlen⟩ := safe_walk_of_zeroBudget hwalk hC hkfeas (hγ a) hpt
    exact ⟨a, (SimpleGraph.edist_le w).trans
      (Nat.cast_le.mpr (hwlen.trans (Nat.lt_succ_iff.mp t.isLt)))⟩
  · rintro ⟨a₀, hed⟩
    obtain ⟨x, αVar, lam, y, hxfeas, htgt, hexit, hexcess, _, hkfeas, _⟩ :=
      horizon_witness_of_safeGraph_edist (K := K) (C := C) (Δ := Δ) M hT hΩ (hγ a₀) hed
    exact ⟨x, αVar, lam, y, hxfeas, htgt, hexit, hexcess, hkfeas⟩

/-- Section 3.4 minimum-time optimality (`B = 0`): when `dMin = ⨅ a, edist (γ a) target ≤ T`,
every feasible `B = 0` solution has `minTimeObj x target ≥ max 1 dMin.toNat`, and an optimal
feasible solution exists attaining `minTimeObj x* target = max 1 dMin.toNat` (which equals
`dMin.toNat` whenever `∀ a, γ a ≠ target`). -/
theorem zeroBudget_minTimeObj_eq_safeGraph_iInf {G : SimpleGraph V} {γ : α → V} {K : σ → V → Bool}
    {d : σ → V → Bool} {target : V} {Ω : ℕ} {C : α → ℝ} {Δ : α → ℕ} {M : ℝ}
    (hT : 0 < T) (hγ : ∀ a, γ a ∈ safeVertices d target Ω) (hC : ∀ a, 0 < C a) (hΩ : 0 < Ω)
    (hdMin : (⨅ a : α, (safeGraph G d target Ω).edist ⟨γ a, hγ a⟩
      ⟨target, target_mem_safeVertices d target Ω⟩) ≤ (T : ℕ∞)) :
    let dMin := ⨅ a : α, (safeGraph G d target Ω).edist ⟨γ a, hγ a⟩
      ⟨target, target_mem_safeVertices d target Ω⟩
    (∀ x αVar lam y, IsMovementFeasible G γ T x → SatisfiesHorizonTarget x target →
      IsKnockoutFeasible K d target Ω C 0 Δ M x αVar lam y →
      ((max 1 dMin.toNat : ℕ) : ℝ) ≤ minTimeObj x target) ∧
    (∃ x αVar lam y, IsMovementFeasible G γ T x ∧ SatisfiesHorizonTarget x target ∧
      SatisfiesTargetExit x target ∧ SatisfiesExcessAgentsKnockout x αVar target ∧
      IsSingleUsedAgent x ∧ IsKnockoutFeasible K d target Ω C 0 Δ M x αVar lam y ∧
      minTimeObj x target = ((max 1 dMin.toNat : ℕ) : ℝ) ∧
      ((∀ a, γ a ≠ target) → minTimeObj x target = (dMin.toNat : ℝ))) := by
  classical
  let f : α → ℕ∞ := fun a ↦ (safeGraph G d target Ω).edist ⟨γ a, hγ a⟩
    ⟨target, target_mem_safeVertices d target Ω⟩
  let dMin : ℕ∞ := ⨅ a : α, f a
  have hdMin_ne_top : dMin ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top T) hdMin
  have hNonempty : Nonempty α := by
    by_contra hEmpty; have hIso : IsEmpty α := not_nonempty_iff.mp hEmpty
    exact hdMin_ne_top (iInf_of_empty f)
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hdMin_eq : dMin = f aStar :=
    le_antisymm (iInf_le f aStar) (le_iInf fun a ↦ haStar a (Finset.mem_univ a))
  have hed_aStar : f aStar ≤ (T : ℕ∞) := hdMin_eq ▸ hdMin
  have hdMin_coe : (dMin.toNat : ℕ∞) = dMin := ENat.natCast_toNat hdMin_ne_top
  constructor
  · intro x αVar lam y hxfeas htgt hkfeas
    obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hxfeas
    obtain ⟨a, t, htpos, hpos_t⟩ := exists_horizon_hit (pos := pos) htgt
    obtain ⟨w, hwlen⟩ := safe_walk_of_zeroBudget hwalk hC hkfeas (hγ a) hpos_t
    have hed_le : dMin ≤ (t.val : ℕ∞) :=
      (iInf_le f a).trans ((SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hwlen))
    have hmax_le : max 1 dMin.toNat ≤ t.val :=
      max_le htpos (Nat.cast_le.mp (hdMin_coe.symm ▸ hed_le))
    have hterm_le : (t.val : ℝ) ≤ minTimeObj (indicatorOfWalk pos) target := by
      rw [minTimeObj_def]
      have hinner : (t.val : ℝ) * indicatorOfWalk pos a t (some target) ≤
          ∑ s : Fin (T + 1), (s.val : ℝ) * indicatorOfWalk pos a s (some target) :=
        Finset.single_le_sum (fun s _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (isBinaryMovementVars_indicatorOfWalk pos a s (some target)).nonneg) (Finset.mem_univ t)
      have houter : (∑ s : Fin (T + 1), (s.val : ℝ) * indicatorOfWalk pos a s (some target)) ≤
          ∑ b : α, ∑ s : Fin (T + 1), (s.val : ℝ) * indicatorOfWalk pos b s (some target) :=
        Finset.single_le_sum
          (f := fun b ↦ ∑ s : Fin (T + 1), (s.val : ℝ) * indicatorOfWalk pos b s (some target))
          (fun b _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (isBinaryMovementVars_indicatorOfWalk pos b s (some target)).nonneg)
          (Finset.mem_univ a)
      rw [indicatorOfWalk_eq_one_iff.mpr hpos_t, mul_one] at hinner; linarith
    exact (by exact_mod_cast hmax_le : ((max 1 dMin.toNat : ℕ) : ℝ) ≤ (t.val : ℝ)).trans hterm_le
  · obtain ⟨x, αVar, lam, y, hxfeas, htgt, hexit, hexcess, hsingle, hkfeas, hobj⟩ :=
      horizon_witness_of_safeGraph_edist (K := K) (C := C) (Δ := Δ) M hT hΩ (hγ aStar) hed_aStar
    have hdist_eq : (safeGraph G d target Ω).dist ⟨γ aStar, hγ aStar⟩
        ⟨target, target_mem_safeVertices d target Ω⟩ = dMin.toNat := by
      simp [SimpleGraph.dist, hdMin_eq, f]
    rw [hdist_eq] at hobj
    refine ⟨x, αVar, lam, y, hxfeas, htgt, hexit, hexcess, hsingle, hkfeas, hobj, fun hne ↦ ?_⟩
    have hd_pos : 0 < dMin.toNat := by
      rw [← hdist_eq]
      exact (SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top T)
        hed_aStar)).pos_dist_of_ne fun h ↦ hne aStar (congrArg Subtype.val h)
    exact hobj.trans (by exact_mod_cast max_eq_right hd_pos :
      ((max 1 dMin.toNat : ℕ) : ℝ) = (dMin.toNat : ℝ))

end ZeroBudgetGraph

/-! ### Concrete non-vacuity and budget-separation witness -/

section Witnesses

private def witnessPosFin4 (a : Fin 2) (t : Fin 4) : Option (Fin 4) :=
  if a = 0 then match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => some 3
  else if t.val = 0 then some 0 else none

private def witnessAlphaFin4 (a : Fin 2) (t : Fin 4) (v : Fin 4) : ℝ :=
  if a = 0 ∧ t.val = 1 ∧ v = 1 then 1 else 0

private def witnessLamFin4 (s : Fin 2) (t : Fin 4) : ℝ :=
  if s = 0 ∧ (t.val = 1 ∨ t.val = 2) then 1 else 0

private lemma pathGraph4_no_safe_walk
    (h1 : (1 : Fin 4) ∈ vulnerableVertices (fun (_ : Fin 2) (v : Fin 4) ↦ v == 1 || v == 2) 3 2)
    (h0 : (0 : Fin 4) ∈ safeVertices (fun (_ : Fin 2) (v : Fin 4) ↦ v == 1 || v == 2) 3 2)
    (w : (safeGraph (SimpleGraph.pathGraph 4) (fun (_ : Fin 2) (v : Fin 4) ↦ v == 1 || v == 2)
      3 2).Walk ⟨0, h0⟩ ⟨3, target_mem_safeVertices _ 3 2⟩) : False := by
  cases w with
  | @cons _ v _ hadj _ =>
    rcases v with ⟨v, hv⟩; rw [safeGraph_adj, SimpleGraph.pathGraph_adj] at hadj
    exact hv ((by fin_cases v <;> simp_all : v = 1) ▸ h1)

/-- Concrete `Fin 4` non-vacuity and budget-separation witness (`SimpleGraph.pathGraph 4`,
2 agents, 2 sensors, `Ω = 2`, `C = 1`, `Δ = 1`, `M = 1`, `T = 3`):
1. At `B = 0`, no feasible knockout-evading solution reaching `target = 3` exists for any `T'`.
2. At `B = 1`, a single knockout by agent `0` at `(v = 1, t = 1)` disables sensor `0` across
   `t = 1, 2`, achieving `minTimeObj = 3`. -/
theorem knockout_fin4_witness :
    let G := SimpleGraph.pathGraph 4; let γ : Fin 2 → Fin 4 := fun _ ↦ 0; let target : Fin 4 := 3
    let d : Fin 2 → Fin 4 → Bool := fun _ v ↦ (v == 1 || v == 2)
    let K : Fin 2 → Fin 4 → Bool := fun s v ↦ (s == 0 && v == 1)
    let C : Fin 2 → ℝ := fun _ ↦ 1; let Δ : Fin 2 → ℕ := fun _ ↦ 1
    (∀ s, d s target = false) ∧ (∀ a, γ a ∈ safeVertices d target 2) ∧
    (∀ T' : ℕ, ¬ ∃ x αVar lam y, IsMovementFeasible G γ T' x ∧
      SatisfiesFixedTarget x target ∧ IsKnockoutFeasible K d target 2 C 0 Δ 1 x αVar lam y) ∧
    (∃ x αVar lam y, IsMovementFeasible G γ 3 x ∧ SatisfiesFixedTarget x target ∧
      SatisfiesHorizonTarget x target ∧ SatisfiesExcessAgentsKnockout x αVar target ∧
      IsKnockoutFeasible K d target 2 C 1 Δ 1 x αVar lam y ∧ minTimeObj x target = 3) := by
  let G := SimpleGraph.pathGraph 4; let γ : Fin 2 → Fin 4 := fun _ ↦ 0; let target : Fin 4 := 3
  let d : Fin 2 → Fin 4 → Bool := fun _ v ↦ (v == 1 || v == 2)
  let K : Fin 2 → Fin 4 → Bool := fun s v ↦ (s == 0 && v == 1)
  let C : Fin 2 → ℝ := fun _ ↦ 1; let Δ : Fin 2 → ℕ := fun _ ↦ 1
  have h1_vuln : (1 : Fin 4) ∈ vulnerableVertices d target 2 := by
    rw [mem_vulnerableVertices_iff]; refine ⟨by decide, ?_⟩
    rw [show Finset.univ.filter (fun s : Fin 2 ↦ d s 1 = true) = Finset.univ by ext s; simp [d],
      Finset.card_univ, Fintype.card_fin]
  have h0_safe : ∀ a, γ a ∈ safeVertices d target 2 := fun a ↦ by
    rw [mem_safeVertices_iff, mem_vulnerableVertices_iff]; intro ⟨_, hcard⟩
    rw [show Finset.univ.filter (fun s : Fin 2 ↦ d s 0 = true) = ∅ by ext s; simp [d],
      Finset.card_empty] at hcard; omega
  refine ⟨fun _ ↦ rfl, h0_safe, ?_, ?_⟩
  · intro T' ⟨x, αVar, lam, y, hxfeas, hfixed, hkfeas⟩
    obtain ⟨a, hed⟩ := (zeroBudget_fixedTarget_feasible_iff (T := T') h0_safe
      (fun _ ↦ zero_lt_one) (by omega)).mp ⟨x, αVar, lam, y, hxfeas, hfixed, hkfeas⟩
    obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top T') hed)
    exact pathGraph4_no_safe_walk h1_vuln (h0_safe a) w
  · let x := indicatorOfWalk witnessPosFin4; let y := canonicalDetectVar d target 2 x witnessLamFin4
    have hxfeas : IsMovementFeasible G γ 3 x := isMovementFeasible_indicatorOfWalk_iff.mpr
      ⟨fun a ↦ by fin_cases a <;> rfl, fun a t ↦ by
        fin_cases a <;> fin_cases t <;> simp [witnessPosFin4, G, SimpleGraph.pathGraph_adj]⟩
    have hfixed : SatisfiesFixedTarget x target := by
      rw [satisfiesFixedTarget_iff, Fin.sum_univ_two]
      norm_num [x, indicatorOfWalk_apply, witnessPosFin4, Fin.last, target]
    have htgt : SatisfiesHorizonTarget x target := by
      rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
      simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [x, indicatorOfWalk_apply, witnessPosFin4, target]
    have hexcess : SatisfiesExcessAgentsKnockout x witnessAlphaFin4 target := fun a _ ↦ by
      fin_cases a <;> simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
        norm_num [x, indicatorOfWalk_apply, witnessPosFin4, witnessAlphaFin4, target]
    have hbin_α : ∀ a t v, Optimization.IsBinary (witnessAlphaFin4 a t v) :=
      fun _ _ _ ↦ Optimization.isBinary_ite _
    have hbin_lam : ∀ s t, Optimization.IsBinary (witnessLamFin4 s t) :=
      fun _ _ ↦ Optimization.isBinary_ite _
    have hat : SatisfiesKnockoutAtVertex x witnessAlphaFin4 := fun a t v _ ↦ by
      by_cases h : a = 0 ∧ t.val = 1 ∧ v = 1
      · rcases h with ⟨rfl, ht1, rfl⟩; obtain rfl : t = 1 := Fin.ext ht1
        norm_num [x, indicatorOfWalk_apply, witnessPosFin4, witnessAlphaFin4]
      · simp only [witnessAlphaFin4, h, ↓reduceIte]; exact (hxfeas.binary a t (some v)).nonneg
    have huseful : SatisfiesKnockoutUseful K witnessAlphaFin4 := fun a t v _ hK ↦ by
      by_cases h : a = 0 ∧ t.val = 1 ∧ v = 1
      · have h0 := hK 0; simp [K, h.2.2] at h0
      · simp [witnessAlphaFin4, h]
    have hbud : SatisfiesKnockoutBudget C 1 witnessAlphaFin4 := by
      rw [satisfiesKnockoutBudget_iff, Fin.sum_univ_two]
      simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [C, witnessAlphaFin4]
    have hcnt : ∀ s (t : Fin 4), 0 < t.val →
        knockoutWindowCount K Δ witnessAlphaFin4 s t = witnessLamFin4 s t := fun s t ht ↦ by
      rw [knockoutWindowCount_def]; fin_cases s
      · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ K 0 j = true), _ = witnessLamFin4 0 t
        have hK0 : Finset.univ.filter (fun j : Fin 4 ↦ K 0 j = true) = {1} := by decide
        have ha1 : ∑ τ ∈ Finset.univ.filter (fun τ : Fin 4 ↦
            max 1 (t.val - Δ 1) ≤ τ.val ∧ τ.val ≤ t.val), witnessAlphaFin4 1 τ 1 = 0 :=
          Finset.sum_eq_zero fun τ _ ↦ by simp [witnessAlphaFin4]
        have ha0 : ∀ τ : Fin 4, witnessAlphaFin4 0 τ 1 = if τ = (1 : Fin 4) then 1 else 0 :=
          fun τ ↦ by fin_cases τ <;> simp [witnessAlphaFin4]
        have hmem : ((1 : Fin 4) ∈ Finset.univ.filter (fun τ : Fin 4 ↦
            max 1 (t.val - Δ 0) ≤ τ.val ∧ τ.val ≤ t.val)) ↔ (t.val = 1 ∨ t.val = 2) := by
          fin_cases t <;> decide
        rw [hK0, Finset.sum_singleton, Fin.sum_univ_two, ha1, add_zero,
          Finset.sum_congr rfl (fun τ _ ↦ ha0 τ), Finset.sum_ite_eq']
        simp only [hmem, witnessLamFin4, true_and]
      · change ∑ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ K 1 j = true), _ = witnessLamFin4 1 t
        rw [show Finset.univ.filter (fun j : Fin 4 ↦ K 1 j = true) = ∅ by decide, Finset.sum_empty]
        simp [witnessLamFin4]
    have hdeq3 : SatisfiesDetectLimit 2 y := fun a t ht ↦ by
      have h0_zero : t.val = 1 ∨ t.val = 2 → y 0 a t = 0 := fun ht0 ↦ by
        rw [canonicalDetectVar_eq_zero_iff]; intro ⟨_, hlam0, _⟩
        simp [witnessLamFin4, ht0] at hlam0
      have hle1 : y 1 a t ≤ 1 :=
        (isBinary_canonicalDetectVar d target 2 x witnessLamFin4 1 a t).le_one
      have ht3_zero : t.val = 3 → ∀ s, y s a t = 0 := fun ht3 s ↦ by
        rw [canonicalDetectVar_eq_zero_iff]; intro ⟨_, _, v, hv, _, hx1⟩
        have hpos := indicatorOfWalk_eq_one_iff.mp hx1; fin_cases a
        · have hv3 : v = target :=
            Option.some.inj (hpos.symm.trans (by simp [witnessPosFin4, ht3]; rfl))
          exact target_notMem_vulnerableVertices d target 2 (hv3 ▸ hv)
        · have hne0 : t.val ≠ 0 := by omega
          change witnessPosFin4 1 t = some v at hpos; simp [witnessPosFin4, hne0] at hpos
      rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]; fin_cases t
      · exact absurd ht (by decide)
      · rw [Fin.sum_univ_two, h0_zero (Or.inl rfl), zero_add]; exact hle1
      · rw [Fin.sum_univ_two, h0_zero (Or.inr rfl), zero_add]; exact hle1
      · rw [Fin.sum_univ_two, ht3_zero rfl 0, ht3_zero rfl 1]; norm_num
    have hkfeas : IsKnockoutFeasible K d target 2 C 1 Δ 1 x witnessAlphaFin4 witnessLamFin4 y :=
      ⟨⟨hbin_α, hbin_lam, isBinary_canonicalDetectVar d target 2 x witnessLamFin4⟩,
        hat, huseful, hbud, fun s t ht ↦ by rw [hcnt s t ht],
        fun s t ht ↦ by rw [hcnt s t ht, div_one],
        satisfiesDetectLower_canonicalDetectVar hxfeas.binary hbin_lam, hdeq3⟩
    have hobj : minTimeObj x target = 3 := by
      rw [minTimeObj_def, Fin.sum_univ_two]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [x, indicatorOfWalk_apply, witnessPosFin4, target]
    exact ⟨x, witnessAlphaFin4, witnessLamFin4, y, hxfeas, hfixed, htgt, hexcess, hkfeas, hobj⟩

end Witnesses

end Papers.arxiv_2106_08826
