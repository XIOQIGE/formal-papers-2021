module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.StripRepresentations
public import Papers.arxiv_2105_07808.ChordedCycles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pentagonal Periodic-Strip Distance and Resolving-Neighborhood Engine

Provides the verified linearized strip distance tables, resolving-neighborhood cardinality
formulas, connectivity and edge-existence lemmas, and small-order LP weight checkers for the six
pentagonal rotationally symmetric planar graph families $\mathcal{G}^m(P_1), \dots,
\mathcal{G}^m(P_6)$ (`m ≥ 2`), formalized in Lean with standard Lean axioms.

## Main declarations

* **Computable strip tables & resolving-count formulas**: `pentAdjB`, `pentStepB`,
  `pentBaseEdges`, `pentStripAdjB`, `stripDistFn`, `pentStripDistNat`, `bdyNonResCount`,
  `pentSmallCard`, `linearWindowSlope`, `linearWindowConst`, `fiberNonResSlope`,
  `fiberNonResConst`, `pentEdgeSlope`, `pentEdgeConst`, `pentTable`.
* **Connectivity & reduction theorems**: `connected_periodicStrip_pent`,
  `connected_rotSymm_pent`, `exists_adj_rotSymm_pent`, `card_rotSymm_pent`,
  `minLocalResolvingCard_rotSymm_pent_of_table`, `card_resolvingFinset_rotSymm_pent_v4_v5`,
  `localFracMetricDim_rotSymm_pent_le_of_weights`,
  `two_le_localFracMetricDim_rotSymm_pent_of_pair`,
  `three_div_two_le_localFracMetricDim_rotSymm_pent_of_triangle`.

## Source correspondence

Supports Section 4.1 (``: ``, ``, ``, and Tables
``--``) of `main.tex`
(`arXiv:2105.07808v1`).

## Formalization Notes

None in this engine module; per-family errata and refutation witnesses are recorded in
`Papers/arxiv_2105_07808/Pentagonal.lean`.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Computable Pentagonal Adjacency, Steps, and Base-Copy Edges -/

/-- Computable adjacency predicate for the `i`-th pentagonal chorded cycle on `Fin 5`. -/
@[expose] def pentAdjB (i : Fin 6) (u v : Fin 5) : Bool :=
  decide ((SimpleGraph.cycleGraph 5).Adj u v) ||
    decide (u ≠ v ∧ ((u, v) ∈ pentChords i ∨ (v, u) ∈ pentChords i))

private lemma pentAdjB_eq (i : Fin 6) (u v : Fin 5) :
    pentAdjB i u v = true ↔ (pentChordedCycle i).Adj u v :=
  (by decide : ∀ i u v, pentAdjB i u v = true ↔ (pentChordedCycle i).Adj u v) i u v

/-- Computable strip-step predicate `pentStep (pentChordedCycle i) a b δ`. -/
@[expose] def pentStepB (i : Fin 6) (a b : Fin 3) (δ : ℤ) : Bool :=
  (List.finRange 5).any fun u ↦ (List.finRange 5).any fun v ↦ pentAdjB i u v &&
    decide ((pentEmbed u).2 = a ∧ (pentEmbed v).2 = b ∧ (pentEmbed v).1 - (pentEmbed u).1 = δ)

private lemma pentStepB_eq (i : Fin 6) (a b : Fin 3) (δ : ℤ) :
    pentStepB i a b δ = true ↔ pentStep (pentChordedCycle i) a b δ := by
  simp [pentStepB, pentStep_iff, pentAdjB_eq, List.any_eq_true, List.mem_finRange]

/-- Base-copy edge representatives `(a, b, δ)` covering every orbit of `periodicStripGraph`. -/
@[expose] def pentBaseEdges (i : Fin 6) : List (Fin 3 × Fin 3 × Fin 2) :=
  ((List.finRange 3).flatMap fun a ↦ (List.finRange 3).filterMap fun b ↦
    if a < b ∧ pentStepB i a b 0 then some (a, b, 0) else none) ++
  ((List.finRange 3).flatMap fun a ↦ (List.finRange 3).filterMap fun b ↦
    if pentStepB i a b 1 then some (a, b, 1) else none)

private lemma mem_pentBaseEdges_iff {i : Fin 6} {e : Fin 3 × Fin 3 × Fin 2} :
    e ∈ pentBaseEdges i ↔
      (e.2.2 = 1 ∨ e.1 < e.2.1) ∧ pentStep (pentChordedCycle i) e.1 e.2.1 (e.2.2.val : ℤ) := by
  rcases e with ⟨a, b, δ⟩; simp only [pentBaseEdges, List.mem_append, List.mem_flatMap,
    List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨hord, hstep⟩ ↦ ?_⟩
  · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> split_ifs at h with hxy <;> cases h
    · exact ⟨Or.inr hxy.1, (pentStepB_eq i a b 0).mp hxy.2⟩
    · exact ⟨Or.inl rfl, (pentStepB_eq i a b 1).mp hxy⟩
  · fin_cases δ
    · exact Or.inl ⟨a, b,
        by simp [hord.resolve_left (by decide), (pentStepB_eq i a b 0).mpr hstep]⟩
    · exact Or.inr ⟨a, b, by simp [(pentStepB_eq i a b 1).mpr hstep]⟩

/-- Computable adjacency predicate for `periodicStripGraph (pentStep (pentChordedCycle i)) m`. -/
@[expose] def pentStripAdjB (i : Fin 6) (m : ℕ) (u v : Fin m × Fin 3) : Bool :=
  decide (u ≠ v) && (pentStepB i u.2 v.2 ((v.1 : ℤ) - (u.1 : ℤ) - (m : ℤ)) ||
    pentStepB i u.2 v.2 ((v.1 : ℤ) - (u.1 : ℤ)) ||
    pentStepB i u.2 v.2 ((v.1 : ℤ) - (u.1 : ℤ) + (m : ℤ)) ||
    pentStepB i v.2 u.2 ((u.1 : ℤ) - (v.1 : ℤ) - (m : ℤ)) ||
    pentStepB i v.2 u.2 ((u.1 : ℤ) - (v.1 : ℤ)) ||
    pentStepB i v.2 u.2 ((u.1 : ℤ) - (v.1 : ℤ) + (m : ℤ)))

private lemma pentStripAdjB_eq (i : Fin 6) (m : ℕ) (u v : Fin m × Fin 3) :
    pentStripAdjB i m u v = true ↔
      (periodicStripGraph (pentStep (pentChordedCycle i)) m).Adj u v := by
  rw [periodicStripGraph_adj_iff_three pentStep_abs_le_one]
  simp [pentStripAdjB, pentStepB_eq, or_assoc]

/-! ### 2. Periodic-Strip Orbit Reduction and Linearized Distance Engine -/

private lemma val_intModFin_sub {m : ℕ} (hm0 : 0 < m) (a b : Fin m) :
    (intModFin hm0 ((b.val : ℤ) - (a.val : ℤ))).val = (b.val + m - a.val) % m := by
  have h := coe_intModFin hm0 ((b.val : ℤ) - (a.val : ℤ)); have ha := a.isLt; have hb := b.isLt
  rw [show ((b.val : ℤ) - (a.val : ℤ)) % (m : ℤ) = (((b.val + m - a.val) % m : ℕ) : ℤ) by
    rw [show (b.val : ℤ) - (a.val : ℤ) = ((b.val + m - a.val : ℕ) : ℤ) - (m : ℤ) by omega,
      Int.sub_emod_right, Int.natCast_emod]] at h
  exact Int.ofNat.inj h

private lemma card_resolvingFinset_shift {r m : ℕ} (step : Fin r → Fin r → ℤ → Prop)
    (hm : 2 ≤ m) {x y : Fin m × Fin r} {δ : ℕ} (hδ : δ < m) {q : ℤ}
    (heq : (y.1 : ℤ) - (x.1 : ℤ) = (δ : ℤ) + q * (m : ℤ)) :
    ((periodicStripGraph step m).localResolvingFinset s(x, y)).card =
      ((periodicStripGraph step m).localResolvingFinset
        s((⟨0, by omega⟩, x.2), (⟨δ, hδ⟩, y.2))).card := by
  have hm0 : 0 < m := by omega
  let f := periodicStripShiftIso step hm0 (-(x.1 : ℤ))
  have hfy : f y = (⟨δ, hδ⟩, y.2) := by
    rw [show f y = _ from rfl, periodicStripShiftIso_apply,
      show (y.1 : ℤ) + (-(x.1 : ℤ)) = (δ : ℤ) + q * (m : ℤ) by linarith, intModFin_add_mul]
    congr 1; ext; have hc := coe_intModFin hm0 (δ : ℤ); rw [← Int.natCast_emod] at hc
    exact (Int.ofNat.inj hc).trans (Nat.mod_eq_of_lt hδ)
  rw [← Iso.card_localResolvingFinset_eq f x y, show f x = (⟨0, hm0⟩, x.2) by simp [f], hfy]

private lemma periodicStrip_edge_orbit_dir {r m : ℕ} {step : Fin r → Fin r → ℤ → Prop}
    (hsym : IsSymmStep step) (hbd : ∀ a b δ, step a b δ → |δ| ≤ 1) (hm : 2 ≤ m)
    {x y : Fin m × Fin r} {q : ℤ}
    (hstep : step x.2 y.2 ((y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ))) :
    ∃ (a₁ a₂ : Fin r) (δ : Fin 2), (δ = 1 ∨ a₁ < a₂) ∧ step a₁ a₂ (δ.val : ℤ) ∧
      ((periodicStripGraph step m).localResolvingFinset s(x, y)).card =
        ((periodicStripGraph step m).localResolvingFinset
          s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂))).card := by
  have hsym' := (isSymmStep_iff step).mp hsym; have := abs_le.mp (hbd _ _ _ hstep)
  rcases (by omega : (y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ) = -1 ∨ (y.1 : ℤ) - (x.1 : ℤ) +
      q * (m : ℤ) = 0 ∨ (y.1 : ℤ) - (x.1 : ℤ) + q * (m : ℤ) = 1) with h | h | h
  · refine ⟨y.2, x.2, 1, Or.inl rfl, (hsym'.1 y.2 x.2 1).mpr (by simpa [h] using hstep), ?_⟩
    rw [localResolvingFinset_comm]
    exact card_resolvingFinset_shift step hm (by simp; omega) (q := q) (by simp; linarith)
  · have hne : x.2 ≠ y.2 := fun heq ↦ hsym'.2 x.2 (by rw [← heq] at hstep; simpa [h] using hstep)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨x.2, y.2, 0, Or.inr hlt, by simpa [h] using hstep,
        card_resolvingFinset_shift step hm (by simp; omega) (q := -q) (by simp; linarith)⟩
    · refine ⟨y.2, x.2, 0, Or.inr hlt, (hsym'.1 y.2 x.2 0).mpr (by simpa [h] using hstep), ?_⟩
      rw [localResolvingFinset_comm]
      exact card_resolvingFinset_shift step hm (by simp; omega) (q := q) (by simp; linarith)
  · exact ⟨x.2, y.2, 1, Or.inl rfl, by simpa [h] using hstep,
      card_resolvingFinset_shift step hm (by simp; omega) (q := -q) (by simp; linarith)⟩

private lemma minLocalResolvingCard_periodicStrip_eq {r m : ℕ}
    {step : Fin r → Fin r → ℤ → Prop} (hsym : IsSymmStep step)
    (hbd : ∀ a b δ, step a b δ → |δ| ≤ 1) (hm : 2 ≤ m) (ℓ : ℕ)
    (hmin : ∀ a₁ a₂ : Fin r, ∀ δ : Fin 2, (δ = 1 ∨ a₁ < a₂) → step a₁ a₂ (δ.val : ℤ) →
      ℓ ≤ ((periodicStripGraph step m).localResolvingFinset
        s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂))).card)
    (hex : ∃ (a₁ a₂ : Fin r) (δ : Fin 2), (δ = 1 ∨ a₁ < a₂) ∧ step a₁ a₂ (δ.val : ℤ) ∧
      ((periodicStripGraph step m).localResolvingFinset
        s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂))).card ≤ ℓ) :
    (periodicStripGraph step m).minLocalResolvingCard = ℓ := by
  obtain ⟨a₁, a₂, δ, hord, hstep, hle⟩ := hex
  have hadj₀ : (periodicStripGraph step m).Adj (⟨0, by omega⟩, a₁) (⟨δ.val, by omega⟩, a₂) := by
    rw [periodicStripGraph_adj]; refine ⟨fun heq ↦ ?_, 0, Or.inl (by simpa using hstep)⟩
    rcases Prod.mk.inj heq with ⟨h1, h2⟩; exact hord.elim (fun h ↦ by simp [h] at h1) (·.ne h2)
  refine le_antisymm ((minLocalResolvingCard_le_of_adj hadj₀).trans hle)
    (le_minLocalResolvingCard_of_forall ⟨_, _, hadj₀⟩ fun u v hadj ↦ ?_)
  rw [periodicStripGraph_adj] at hadj; obtain ⟨_, q, h | h⟩ := hadj <;>
    obtain ⟨_, _, _, _, _, hc⟩ := periodicStrip_edge_orbit_dir hsym hbd hm h
  · rw [hc]; exact hmin _ _ _ ‹_› ‹_›
  · rw [localResolvingFinset_comm, hc]; exact hmin _ _ _ ‹_› ‹_›

/-- Linearized strip distance evaluator from `(d(-1), d(0), d(1), d(-2)-2, d(2)-2)`. -/
@[expose] def stripDistFn (e : ℕ × ℕ × ℕ × ℕ × ℕ) (z : ℤ) : ℕ :=
  if z = -1 then e.1 else if z = 0 then e.2.1 else if z = 1 then e.2.2.1
  else if z ≤ -2 then z.natAbs + e.2.2.2.1 else z.natAbs + e.2.2.2.2

private def validStripTable (i : Fin 6) (T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  (List.finRange 3).all (fun a ↦ (T a a).2.1 == 0) &&
  (List.finRange 3).all (fun a ↦ (List.finRange 3).all fun b ↦ let e := T a b
    decide (e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2 ≤ 3 ∧
      e.2.2.1 ≤ 2 + e.2.2.2.2 ∧ e.1 ≤ 2 + e.2.2.2.1 ∧ e.2.1 ≤ 2 + e.2.2.2.2 ∧
      e.2.1 ≤ 6 + e.2.2.2.1 ∧ e.2.2.1 ≤ 5 + e.2.2.2.1 ∧ e.2.2.2.2 ≤ 2 + e.2.2.2.1 ∧
      e.1 ≤ 5 + e.2.2.2.2 ∧ e.2.2.2.1 ≤ 2 + e.2.2.2.2)) &&
  (List.finRange 3).all (fun a ↦ (List.finRange 3).all fun b₁ ↦ (List.finRange 3).all fun b₂ ↦
    ([-1, 0, 1] : List ℤ).all fun δ ↦ !pentStepB i b₁ b₂ δ ||
      ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all fun z ↦
        decide (stripDistFn (T a b₂) (z + δ) ≤ stripDistFn (T a b₁) z + 1)) &&
  (List.finRange 3).all fun a ↦ (List.finRange 3).all fun b ↦
    ([-3, -2, -1, 0, 1, 2, 3] : List ℤ).all fun z ↦ decide ((z, b) = (0, a)) ||
      (List.finRange 3).any fun b' ↦ ([-1, 0, 1] : List ℤ).any fun δ ↦ pentStepB i b' b δ &&
        decide (stripDistFn (T a b) z = stripDistFn (T a b') (z - δ) + 1)

private lemma stripDistFn_pos_tail {e : ℕ × ℕ × ℕ × ℕ × ℕ} {z : ℤ} (hz : 2 ≤ z) :
    stripDistFn e z = z.toNat + e.2.2.2.2 := by dsimp [stripDistFn]; split_ifs <;> omega

private lemma stripDistFn_neg_tail {e : ℕ × ℕ × ℕ × ℕ × ℕ} {z : ℤ} (hz : z ≤ -2) :
    stripDistFn e z = (-z).toNat + e.2.2.2.1 := by dsimp [stripDistFn]; split_ifs <;> omega

private lemma validStripTable_bounds {i : Fin 6} {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ}
    (hT : validStripTable i T = true) (a b : Fin 3) : let e := T a b
    e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2 ≤ 3 ∧
      e.2.2.1 ≤ 2 + e.2.2.2.2 ∧ e.1 ≤ 2 + e.2.2.2.1 ∧ e.2.1 ≤ 2 + e.2.2.2.2 ∧
      e.2.1 ≤ 6 + e.2.2.2.1 ∧ e.2.2.1 ≤ 5 + e.2.2.2.1 ∧ e.2.2.2.2 ≤ 2 + e.2.2.2.1 ∧
      e.1 ≤ 5 + e.2.2.2.2 ∧ e.2.2.2.1 ≤ 2 + e.2.2.2.2 := by
  simp only [validStripTable, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq] at hT; exact hT.1.1.2 a b

private lemma validTable_lip {i : Fin 6} {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ}
    (hT : validStripTable i T = true) (a b₁ b₂ : Fin 3) {δ : ℤ}
    (hstep : pentStep (pentChordedCycle i) b₁ b₂ δ) (z : ℤ) :
    stripDistFn (T a b₂) (z + δ) ≤ stripDistFn (T a b₁) z + 1 := by
  have hbd := abs_le.mp (pentStep_abs_le_one b₁ b₂ δ hstep)
  simp only [validStripTable, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hT
  have hc := (hT.1.2 a b₁ b₂ δ (by simp; omega)).resolve_left
    (by simp [(pentStepB_eq i b₁ b₂ δ).mpr hstep])
  rcases (by omega : z ≤ -4 ∨ (-3 ≤ z ∧ z ≤ 3) ∨ 4 ≤ z) with hz | hz | hz
  · have h3 := hc (-3) (by simp); rw [stripDistFn_neg_tail (by omega),
      stripDistFn_neg_tail (by omega)] at h3
    rw [stripDistFn_neg_tail (by omega), stripDistFn_neg_tail (by omega)]; omega
  · exact hc z (by simp; omega)
  · have h3 := hc 3 (by simp); rw [stripDistFn_pos_tail (by omega),
      stripDistFn_pos_tail (by omega)] at h3
    rw [stripDistFn_pos_tail (by omega), stripDistFn_pos_tail (by omega)]; omega

private lemma validTable_pred {i : Fin 6} {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ}
    (hT : validStripTable i T = true) (a b : Fin 3) (z : ℤ) (hne : (z, b) ≠ (0, a)) :
    ∃ (b' : Fin 3) (δ : ℤ), pentStep (pentChordedCycle i) b' b δ ∧
      stripDistFn (T a b) z = stripDistFn (T a b') (z - δ) + 1 := by
  simp only [validStripTable, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
    true_and, pentStepB_eq] at hT
  have hc z₀ (hz₀ : z₀ ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ)) (hne₀ : (z₀, b) ≠ (0, a)) :=
    (hT.2 a b z₀ hz₀).resolve_left hne₀
  rcases (by omega : z ≤ -4 ∨ (-3 ≤ z ∧ z ≤ 3) ∨ 4 ≤ z) with hz | hz | hz
  · obtain ⟨b', δ, _, hs, heq⟩ := hc (-3) (by simp) (by simp)
    have := abs_le.mp (pentStep_abs_le_one b' b δ hs)
    rw [stripDistFn_neg_tail (by omega), stripDistFn_neg_tail (by omega)] at heq
    exact ⟨b', δ, hs, by
      rw [stripDistFn_neg_tail (by omega), stripDistFn_neg_tail (by omega)]; omega⟩
  · obtain ⟨b', δ, _, hs, heq⟩ := hc z (by simp; omega) hne; exact ⟨b', δ, hs, heq⟩
  · obtain ⟨b', δ, _, hs, heq⟩ := hc 3 (by simp) (by simp)
    have := abs_le.mp (pentStep_abs_le_one b' b δ hs)
    rw [stripDistFn_pos_tail (by omega), stripDistFn_pos_tail (by omega)] at heq
    exact ⟨b', δ, hs, by
      rw [stripDistFn_pos_tail (by omega), stripDistFn_pos_tail (by omega)]; omega⟩

private lemma unrolled_dist_of_validTable {i : Fin 6} {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ}
    (hT : validStripTable i T = true) (a b : Fin 3) (z : ℤ) :
    (unrolledStripGraph (pentStep (pentChordedCycle i))).dist (0, a) (z, b) =
      stripDistFn (T a b) z := by
  have h0 : stripDistFn (T a a) 0 = 0 := by
    simp only [validStripTable, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_true_left, beq_iff_eq] at hT; exact hT.1.1.1 a
  refine dist_eq_of_bellman (u := (0, a)) (f := fun w ↦ stripDistFn (T a w.2) w.1) h0
    (fun x y hadj ↦ ?_) (fun ⟨zw, bw⟩ hne ↦ ?_) (z, b)
  · rw [(isSymmStep_pentStep _).unrolledStripGraph_adj_iff] at hadj
    simpa [add_sub_cancel] using validTable_lip hT a x.2 y.2 hadj x.1
  · obtain ⟨b', δ, hstep, heq⟩ := validTable_pred hT a bw zw hne
    exact ⟨(zw - δ, b'), ((isSymmStep_pentStep _).unrolledStripGraph_adj_iff _ _).mpr
      (by simpa [sub_sub_cancel] using hstep), heq⟩

private lemma unrolled_connected_of_validTable {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true) :
    (unrolledStripGraph (pentStep (pentChordedCycle i))).Connected :=
  connected_of_bellman (0, (0 : Fin 3)) (f := fun w ↦ stripDistFn (T 0 w.2) w.1)
    fun ⟨zw, bw⟩ hne ↦ by
      obtain ⟨b', δ, hstep, heq⟩ := validTable_pred hT 0 bw zw hne
      exact ⟨(zw - δ, b'), ((isSymmStep_pentStep _).unrolledStripGraph_adj_iff _ _).mpr
        (by simpa [sub_sub_cancel] using hstep), heq⟩

private lemma connected_periodicStrip_pent_of_validTable {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true)
    {m : ℕ} (hm : 2 ≤ m) :
    (periodicStripGraph (pentStep (pentChordedCycle i)) m).Connected :=
  periodicStripGraph_connected hm pentStep_abs_le_one (unrolled_connected_of_validTable hT)

/-- Two-sheet periodic-strip distance on `ℕ` coordinates from a distance table `T`. -/
@[expose] def pentStripDistNat (T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ)
    (m k₁ : ℕ) (a₁ : Fin 3) (k₂ : ℕ) (a₂ : Fin 3) : ℕ :=
  let d : ℕ := (k₂ + m - k₁) % m
  min (stripDistFn (T a₁ a₂) (d : ℤ)) (stripDistFn (T a₁ a₂) ((d : ℤ) - (m : ℤ)))

private def pentStripDist (T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ) (m : ℕ)
    (u v : Fin m × Fin 3) : ℕ := pentStripDistNat T m u.1.val u.2 v.1.val v.2

private lemma periodic_dist_of_validTable {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true)
    {m : ℕ} (hm : 2 ≤ m) (u v : Fin m × Fin 3) :
    (periodicStripGraph (pentStep (pentChordedCycle i)) m).dist u v = pentStripDist T m u v := by
  have hm0 : 0 < m := by omega
  have hmono (a b : Fin 3) :
      (∀ z : ℤ, 1 ≤ z → stripDistFn (T a b) z ≤ stripDistFn (T a b) (z + 1)) ∧
      (∀ z : ℤ, z ≤ -1 → stripDistFn (T a b) z ≤ stripDistFn (T a b) (z - 1)) ∧
      stripDistFn (T a b) 0 ≤ stripDistFn (T a b) 2 := by
    obtain ⟨_, _, _, _, _, hp1, hn1, h02', _⟩ := validStripTable_bounds hT a b
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_,
      by rw [stripDistFn_pos_tail (z := 2) (by omega)]; exact h02'⟩
    · rcases eq_or_lt_of_le hz with rfl | h
      · rw [stripDistFn_pos_tail (z := 1 + 1) (by omega)]; exact hp1
      · rw [stripDistFn_pos_tail (z := z) (by omega),
          stripDistFn_pos_tail (z := z + 1) (by omega)]; omega
    · rcases eq_or_lt_of_le hz with rfl | h
      · rw [stripDistFn_neg_tail (z := -1 - 1) (by omega)]; exact hn1
      · rw [stripDistFn_neg_tail (z := z) (by omega),
          stripDistFn_neg_tail (z := z - 1) (by omega)]; omega
  rw [periodicStripGraph_dist_shift hm0 u v]; let k := intModFin hm0 ((v.1 : ℤ) - (u.1 : ℤ))
  have hd := periodicStripGraph_dist_eq_min_of_strip_mono hm pentStep_abs_le_one
    (unrolled_connected_of_validTable hT) u.2 v.2 k
    (fun z hz ↦ by simp only [unrolled_dist_of_validTable hT]; exact (hmono u.2 v.2).1 z hz)
    (fun z hz ↦ by simp only [unrolled_dist_of_validTable hT]; exact (hmono u.2 v.2).2.1 z hz)
    (by simp only [unrolled_dist_of_validTable hT]; exact (hmono u.2 v.2).2.2)
  simp only [unrolled_dist_of_validTable hT] at hd
  exact hd.trans (by rw [val_intModFin_sub hm0 u.1 v.1]; rfl)

private def linearWindowNonResCount (A B C D : ℤ) (m : ℕ) : ℕ :=
  if A = C ∧ B = D then m - 4
  else if A = C then let hi := ((m : ℤ) + min B D - A) / 2
    if hi < 3 then 0 else min (m - 2) hi.toNat - 2
  else if B = D then let lo := ((m : ℤ) + B - min A C + 1) / 2
    if (m : ℤ) - 2 < lo then 0 else m - 1 - max 3 lo.toNat
  else if A < C ∧ D < B then let num := (m : ℤ) + D - A
    if num % 2 = 0 ∧ 6 ≤ num ∧ num ≤ 2 * ((m : ℤ) - 2) then 1 else 0
  else if C < A ∧ B < D then let num := (m : ℤ) + B - C
    if num % 2 = 0 ∧ 6 ≤ num ∧ num ≤ 2 * ((m : ℤ) - 2) then 1 else 0
  else 0

/-- Boundary non-resolving count on `{0, 1, 2, m - 1}` for a fiber `b` along `(a₁, a₂, δ)`. -/
@[expose] def bdyNonResCount (e₁ e₂ : ℕ × ℕ × ℕ × ℕ × ℕ) (δ : Fin 2) : ℕ :=
  (if (if δ = 0 then e₁.2.1 = e₂.2.1 else e₁.2.1 = e₂.1) then 1 else 0) +
  (if (if δ = 0 then e₁.2.2.1 = e₂.2.2.1 else e₁.2.2.1 = e₂.2.1) then 1 else 0) +
  (if (if δ = 0 then 2 + e₁.2.2.2.2 = 2 + e₂.2.2.2.2 else 2 + e₁.2.2.2.2 = e₂.2.2.1)
    then 1 else 0) +
  (if (if δ = 0 then e₁.1 = e₂.1 else e₁.1 = 2 + e₂.2.2.2.1) then 1 else 0)

private def fiberNonResCount (e₁ e₂ : ℕ × ℕ × ℕ × ℕ × ℕ) (δ : Fin 2) (m : ℕ) : ℕ :=
  bdyNonResCount e₁ e₂ δ + linearWindowNonResCount (e₁.2.2.2.2 : ℤ) (e₁.2.2.2.1 : ℤ)
    ((e₂.2.2.2.2 : ℤ) - (δ.val : ℤ)) ((e₂.2.2.2.1 : ℤ) + (δ.val : ℤ)) m

private lemma card_filter_linearWindow (A B C D : ℤ) {m : ℕ} (hm : 6 ≤ m) :
    ((Finset.Icc 3 (m - 2)).filter fun k : ℕ ↦
      min ((k : ℤ) + A) ((m : ℤ) - k + B) = min ((k : ℤ) + C) ((m : ℤ) - k + D)).card =
      linearWindowNonResCount A B C D m := by
  classical
  have hc {P : ℕ → Prop} [DecidablePred P] (s : Finset ℕ)
      (hs : ∀ k, (k ∈ Finset.Icc 3 (m - 2) ∧ P k) ↔ k ∈ s) :
      ((Finset.Icc 3 (m - 2)).filter P).card = s.card :=
    congrArg Finset.card (by ext k; simpa [Finset.mem_filter] using hs k)
  dsimp [linearWindowNonResCount]; by_cases hAC : A = C
  · by_cases hBD : B = D
    · simp [hAC, hBD, Nat.card_Icc]; omega
    · simp only [hAC, hBD, and_false, ↓reduceIte]; set hi := ((m : ℤ) + min B D - C) / 2
      have hiff (k : ℕ) : min ((k : ℤ) + C) ((m : ℤ) - k + B) =
          min ((k : ℤ) + C) ((m : ℤ) - k + D) ↔ (k : ℤ) ≤ hi := by dsimp [hi]; omega
      split_ifs
      · exact hc ∅ fun k ↦ by simp [hiff]; omega
      · exact (hc (Finset.Icc 3 (min (m - 2) hi.toNat)) fun k ↦ by simp [hiff]; omega).trans
          (by rw [Nat.card_Icc]; omega)
  · by_cases hBD : B = D
    · simp only [hAC, hBD, and_true, ↓reduceIte]; set lo := ((m : ℤ) + D - min A C + 1) / 2
      have hiff (k : ℕ) : min ((k : ℤ) + A) ((m : ℤ) - k + D) =
          min ((k : ℤ) + C) ((m : ℤ) - k + D) ↔ lo ≤ (k : ℤ) := by dsimp [lo]; omega
      split_ifs
      · exact hc ∅ fun k ↦ by simp [hiff]; omega
      · exact (hc (Finset.Icc (max 3 lo.toNat) (m - 2)) fun k ↦ by simp [hiff]; omega).trans
          (by rw [Nat.card_Icc]; omega)
    · simp only [hAC, hBD, false_and, ↓reduceIte]; split_ifs
      · exact (hc {(((m : ℤ) + D - A) / 2).toNat} fun k ↦ by simp; omega).trans (by simp)
      · exact hc ∅ fun k ↦ by simp; omega
      · exact (hc {(((m : ℤ) + B - C) / 2).toNat} fun k ↦ by simp; omega).trans (by simp)
      all_goals exact hc ∅ fun k ↦ by simp; omega

private lemma card_fin_filter_split {m : ℕ} (hm : 6 ≤ m) (P : Fin m → Prop) [DecidablePred P]
    (Q : ℕ → Prop) [DecidablePred Q] (hPQ : ∀ k : Fin m, P k ↔ Q k.val) :
    (Finset.univ.filter P).card = (if Q 0 then 1 else 0) + (if Q 1 then 1 else 0) +
      (if Q 2 then 1 else 0) + (if Q (m - 1) then 1 else 0) +
      ((Finset.Icc 3 (m - 2)).filter Q).card := by
  have hmap : (Finset.univ.filter P).map Fin.valEmbedding = (Finset.range m).filter Q := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨x, hx, hxk⟩ ↦ ⟨hxk ▸ x.isLt, hxk ▸ (hPQ x).mp hx⟩,
      fun ⟨hk, hQ⟩ ↦ ⟨⟨k, hk⟩, (hPQ ⟨k, hk⟩).mpr hQ, rfl⟩⟩
  have hrange : Finset.range m =
      insert 0 (insert 1 (insert 2 (insert (m - 1) (Finset.Icc 3 (m - 2))))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← Finset.card_map Fin.valEmbedding, hmap, hrange]; simp only [Finset.card_filter]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), ← Finset.card_filter]
  ring

private lemma card_fiber_eq_fiberNonResCount {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true)
    {m : ℕ} (hm : 6 ≤ m) (a₁ a₂ b : Fin 3) (δ : Fin 2) :
    (Finset.univ.filter fun k : Fin m ↦
      pentStripDist T m (⟨0, by omega⟩, a₁) (k, b) =
        pentStripDist T m (⟨δ.val, by omega⟩, a₂) (k, b)).card =
      fiberNonResCount (T a₁ b) (T a₂ b) δ m := by
  have hb₁ := (validStripTable_bounds hT a₁ b).2.2.2.2.2.2.2.2
  have hb₂ := (validStripTable_bounds hT a₂ b).2.2.2.2.2.2.2.2
  have mz (e : ℕ × ℕ × ℕ × ℕ × ℕ) (h : e.2.1 ≤ 6 + e.2.2.2.1) :
      min (stripDistFn e 0) (stripDistFn e (-(m : ℤ))) = e.2.1 := by
    rw [stripDistFn_neg_tail (z := -(m : ℤ)) (by omega)]; change min e.2.1 _ = _; omega
  have mo (e : ℕ × ℕ × ℕ × ℕ × ℕ) (h : e.2.2.1 ≤ 5 + e.2.2.2.1) :
      min (stripDistFn e 1) (stripDistFn e (1 - (m : ℤ))) = e.2.2.1 := by
    rw [stripDistFn_neg_tail (z := 1 - (m : ℤ)) (by omega)]; change min e.2.2.1 _ = _; omega
  have mt (e : ℕ × ℕ × ℕ × ℕ × ℕ) (h : e.2.2.2.2 ≤ 2 + e.2.2.2.1) :
      min (stripDistFn e 2) (stripDistFn e (2 - (m : ℤ))) = 2 + e.2.2.2.2 := by
    rw [stripDistFn_pos_tail (by omega), stripDistFn_neg_tail (by omega)]; omega
  have mp (e : ℕ × ℕ × ℕ × ℕ × ℕ) (h : e.1 ≤ 5 + e.2.2.2.2) : min (stripDistFn e
      ((m - 1 : ℕ) : ℤ)) (stripDistFn e (((m - 1 : ℕ) : ℤ) - (m : ℤ))) = e.1 := by
    rw [stripDistFn_pos_tail (by omega), show ((m - 1 : ℕ) : ℤ) - (m : ℤ) = -1 by omega]
    change min _ e.1 = _; omega
  let Q : ℕ → Prop := fun k ↦
    min (stripDistFn (T a₁ b) (k : ℤ)) (stripDistFn (T a₁ b) ((k : ℤ) - (m : ℤ))) =
    min (stripDistFn (T a₂ b) ((if k < δ.val then m - 1 else k - δ.val : ℕ) : ℤ))
      (stripDistFn (T a₂ b) (((if k < δ.val then m - 1 else k - δ.val : ℕ) : ℤ) - (m : ℤ)))
  have hPQ (k : Fin m) : (pentStripDist T m (⟨0, by omega⟩, a₁) (k, b) =
      pentStripDist T m (⟨δ.val, by omega⟩, a₂) (k, b)) ↔ Q k.val := by
    have hk := k.isLt; have hd := δ.isLt; dsimp only [pentStripDist, pentStripDistNat, Q]
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [show (k.val + m - δ.val) % m = if k.val < δ.val then m - 1 else k.val - δ.val by
      split_ifs with hkδ
      · rw [show k.val + m - δ.val = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [show k.val + m - δ.val = k.val - δ.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
  have hQ0 : Q 0 ↔ if δ = 0 then (T a₁ b).2.1 = (T a₂ b).2.1 else (T a₁ b).2.1 = (T a₂ b).1 := by
    dsimp only [Q]; fin_cases δ <;> simp [mz _ hb₁.1, mz _ hb₂.1, mp _ hb₂.2.2.2.1]
  have hQ1 : Q 1 ↔
      if δ = 0 then (T a₁ b).2.2.1 = (T a₂ b).2.2.1 else (T a₁ b).2.2.1 = (T a₂ b).2.1 := by
    dsimp only [Q]; fin_cases δ <;> simp [mo _ hb₁.2.1, mo _ hb₂.2.1, mz _ hb₂.1]
  have hQ2 : Q 2 ↔ if δ = 0 then 2 + (T a₁ b).2.2.2.2 = 2 + (T a₂ b).2.2.2.2 else
      2 + (T a₁ b).2.2.2.2 = (T a₂ b).2.2.1 := by
    dsimp only [Q]; fin_cases δ <;> simp [mt _ hb₁.2.2.1, mt _ hb₂.2.2.1, mo _ hb₂.2.1]
  have hQm1 : Q (m - 1) ↔
      if δ = 0 then (T a₁ b).1 = (T a₂ b).1 else (T a₁ b).1 = 2 + (T a₂ b).2.2.2.1 := by
    dsimp only [Q]; fin_cases δ
    · simp [mp _ hb₁.2.2.2.1, mp _ hb₂.2.2.2.1]
    · simp only [show ¬(m - 1 < 1) by omega, ↓reduceIte, show (⟨1, by decide⟩ : Fin 2) ≠ 0 by
        decide]
      rw [show m - 1 - 1 = m - 2 by omega, mp _ hb₁.2.2.2.1,
        stripDistFn_pos_tail (z := ((m - 2 : ℕ) : ℤ)) (by omega),
        stripDistFn_neg_tail (z := ((m - 2 : ℕ) : ℤ) - (m : ℤ)) (by omega),
        Int.toNat_natCast, show (-(((m - 2 : ℕ) : ℤ) - (m : ℤ))).toNat = 2 by omega,
        min_eq_right (by have := hb₂.2.2.2.2; omega)]
  rw [card_fin_filter_split hm _ Q hPQ]; simp only [hQ0, hQ1, hQ2, hQm1]
  rw [show ((Finset.Icc 3 (m - 2)).filter Q).card =
      linearWindowNonResCount ((T a₁ b).2.2.2.2 : ℤ) ((T a₁ b).2.2.2.1 : ℤ)
        (((T a₂ b).2.2.2.2 : ℤ) - (δ.val : ℤ)) (((T a₂ b).2.2.2.1 : ℤ) + (δ.val : ℤ)) m from by
    rw [← card_filter_linearWindow _ _ _ _ hm]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]; refine and_congr_right fun hk ↦ ?_
    have hδ1 : δ.val ≤ 1 := by have := δ.isLt; omega
    dsimp [Q]; rw [ite_eq_right_iff.mpr (by omega), stripDistFn_pos_tail (by omega),
      stripDistFn_neg_tail (by omega), stripDistFn_pos_tail (by omega),
      stripDistFn_neg_tail (by omega)]; zify [show δ.val ≤ k by omega]; omega]; rfl

private lemma card_resolvingFinset_ge_six {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true)
    {m : ℕ} (hm : 6 ≤ m) (a₁ a₂ : Fin 3) (δ : Fin 2) :
    ((periodicStripGraph (pentStep (pentChordedCycle i)) m).localResolvingFinset
      s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂))).card =
      3 * m - (fiberNonResCount (T a₁ 0) (T a₂ 0) δ m +
        fiberNonResCount (T a₁ 1) (T a₂ 1) δ m + fiberNonResCount (T a₁ 2) (T a₂ 2) δ m) := by
  let G := periodicStripGraph (pentStep (pentChordedCycle i)) m
  have hpart := card_localResolvingFinset_add_card_nonResolvingFinset G
    (⟨0, by omega⟩, a₁) (⟨δ.val, by omega⟩, a₂)
  have hconn := connected_periodicStrip_pent_of_validTable hT (by omega : 2 ≤ m)
  rw [show nonResolvingFinset G (⟨0, by omega⟩, a₁) (⟨δ.val, by omega⟩, a₂) =
      Finset.univ.filter fun w : Fin m × Fin 3 ↦
        pentStripDist T m (⟨0, by omega⟩, a₁) w = pentStripDist T m (⟨δ.val, by omega⟩, a₂) w
    from Finset.ext fun w ↦ by
      rw [mem_nonResolvingFinset_iff_dist hconn, periodic_dist_of_validTable hT (by omega),
        periodic_dist_of_validTable hT (by omega)]
      simp, Finset.card_filter, Fintype.sum_prod_type_right] at hpart
  simp_rw [← Finset.card_filter, card_fiber_eq_fiberNonResCount hT hm] at hpart
  rw [Fin.sum_univ_three, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hpart
  dsimp only [G] at hpart; omega

/-! ### 3. Small-Order and Asymptotic Linear Resolving-Count Evaluators -/

/-- Exact resolving-neighborhood size for base edge `(a₁, a₂, δ)` from `T` at order `m`. -/
@[expose] def pentSmallCard (T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ) (a₁ a₂ : Fin 3)
    (δ : Fin 2) (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc k ↦ acc + (List.finRange 3).countP fun b ↦
    decide (pentStripDistNat T m 0 a₁ k b ≠ pentStripDistNat T m δ.val a₂ k b)) 0

/-- Linear slope of the interior non-resolving window count for `m = 2*q₀ + 10 + r`. -/
@[expose] def linearWindowSlope (A B C D : ℤ) : ℕ :=
  if A = C ∧ B = D then 2 else if A = C ∨ B = D then 1 else 0

/-- Constant term of the interior non-resolving window count for `m = 2*q₀+10+r` (`r ≤ 1`). -/
@[expose] def linearWindowConst (A B C D : ℤ) (r : ℕ) : ℕ :=
  if A = C ∧ B = D then 6 + r
  else if A = C then ((10 + (r : ℤ) + min B D - A) / 2 - 2).toNat
  else if B = D then (9 + (r : ℤ) - (11 + (r : ℤ) + B - min A C) / 2).toNat
  else if A < C ∧ D < B then if (10 + (r : ℤ) + D - A) % 2 = 0 then 1 else 0
  else if C < A ∧ B < D then if (10 + (r : ℤ) + B - C) % 2 = 0 then 1 else 0
  else 0

/-- Linear slope of the fiber non-resolving count on `(e₁, e₂, δ)`. -/
@[expose] def fiberNonResSlope (e₁ e₂ : ℕ × ℕ × ℕ × ℕ × ℕ) (δ : Fin 2) : ℕ :=
  linearWindowSlope (e₁.2.2.2.2 : ℤ) (e₁.2.2.2.1 : ℤ)
    ((e₂.2.2.2.2 : ℤ) - (δ.val : ℤ)) ((e₂.2.2.2.1 : ℤ) + (δ.val : ℤ))

/-- Constant term of the fiber non-resolving count on `(e₁, e₂, δ)` at parity `r ≤ 1`. -/
@[expose] def fiberNonResConst (e₁ e₂ : ℕ × ℕ × ℕ × ℕ × ℕ) (δ : Fin 2) (r : ℕ) : ℕ :=
  bdyNonResCount e₁ e₂ δ + linearWindowConst (e₁.2.2.2.2 : ℤ) (e₁.2.2.2.1 : ℤ)
    ((e₂.2.2.2.2 : ℤ) - (δ.val : ℤ)) ((e₂.2.2.2.1 : ℤ) + (δ.val : ℤ)) r

/-- Asymptotic slope of the resolving-neighborhood size along base edge `(a₁, a₂, δ)`. -/
@[expose] def pentEdgeSlope (T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ) (a₁ a₂ : Fin 3)
    (δ : Fin 2) : ℕ :=
  6 - (fiberNonResSlope (T a₁ 0) (T a₂ 0) δ +
       fiberNonResSlope (T a₁ 1) (T a₂ 1) δ + fiberNonResSlope (T a₁ 2) (T a₂ 2) δ)

/-- Asymptotic constant term (for `m = 2*q₀+10+r`, `r ≤ 1`) along `(a₁, a₂, δ)`. -/
@[expose] def pentEdgeConst (T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ) (a₁ a₂ : Fin 3)
    (δ : Fin 2) (r : ℕ) : ℕ :=
  30 + 3 * r - (fiberNonResConst (T a₁ 0) (T a₂ 0) δ r +
    fiberNonResConst (T a₁ 1) (T a₂ 1) δ r + fiberNonResConst (T a₁ 2) (T a₂ 2) δ r)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with | nil => simp | cons x xs ih => simp [ih, add_assoc]

private lemma sum_prod_fin3 {m : ℕ} (f : Fin m × Fin 3 → ℕ) :
    (∑ w : Fin m × Fin 3, f w) = (List.finRange m).foldl
      (fun acc k ↦ acc + (List.finRange 3).foldl (fun acc' b ↦ acc' + f (k, b)) 0) 0 := by
  have hfin {n : ℕ} (g : Fin n → ℕ) :
      (List.finRange n).foldl (fun acc i ↦ acc + g i) 0 = ∑ i : Fin n, g i :=
    (foldl_add_eq_sum _ g 0).trans (by rw [zero_add, ← List.ofFn_eq_map, List.sum_ofFn])
  rw [Fintype.sum_prod_type]; simp_rw [← hfin (fun b ↦ f (_, b))]; exact (hfin _).symm

private lemma card_resolvingFinset_eq_pentSmallCard {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true)
    {m : ℕ} (hm : 2 ≤ m) (a₁ a₂ : Fin 3) (δ : Fin 2) :
    ((periodicStripGraph (pentStep (pentChordedCycle i)) m).localResolvingFinset
      s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂))).card = pentSmallCard T a₁ a₂ δ m := by
  have hrange_sum (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ k : Fin m, f k.val := by
    clear hm; induction m with | zero => simp | succ m ih =>
      simp [List.range_succ, ih, Fin.sum_univ_castSucc]
  let G := periodicStripGraph (pentStep (pentChordedCycle i)) m
  have hconn := connected_periodicStrip_pent_of_validTable hT hm
  rw [show G.localResolvingFinset s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂)) =
      Finset.univ.filter fun w : Fin m × Fin 3 ↦
        pentStripDistNat T m 0 a₁ w.1.val w.2 ≠ pentStripDistNat T m δ.val a₂ w.1.val w.2
      from Finset.ext fun w ↦ by
        rw [mem_localResolvingFinset_iff_dist hconn, periodic_dist_of_validTable hT hm,
          periodic_dist_of_validTable hT hm]
        simp [pentStripDist, pentStripDistNat], Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [show ∀ k : Fin m, (∑ b : Fin 3, if pentStripDistNat T m 0 a₁ k.val b ≠
      pentStripDistNat T m δ.val a₂ k.val b then 1 else 0) = (List.finRange 3).countP fun b ↦
      decide (pentStripDistNat T m 0 a₁ k.val b ≠ pentStripDistNat T m δ.val a₂ k.val b) from
    fun k ↦ by rw [← Finset.card_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 3).filter _)]; congr 1; ext b; simp]
  dsimp [pentSmallCard]; rw [foldl_add_eq_sum, zero_add, hrange_sum]

private lemma linearWindowNonResCount_eq_lin (A B C D : ℤ)
    (hA : 0 ≤ A ∧ A ≤ 3) (hB : 0 ≤ B ∧ B ≤ 3) (hC : -1 ≤ C ∧ C ≤ 3) (hD : 0 ≤ D ∧ D ≤ 4)
    {q₀ r : ℕ} (hr : r ≤ 1) :
    linearWindowNonResCount A B C D (2 * q₀ + 10 + r) =
      linearWindowSlope A B C D * q₀ + linearWindowConst A B C D r ∧
    linearWindowSlope A B C D ≤ 2 ∧ linearWindowConst A B C D r ≤ 6 + r := by
  dsimp [linearWindowNonResCount, linearWindowSlope, linearWindowConst]
  by_cases hAC : A = C <;> by_cases hBD : B = D
  · simp only [hAC, hBD, and_self, ↓reduceIte]; omega
  · simp only [hAC, hBD, and_false, ↓reduceIte, true_or]
    have : (((2 * q₀ + 10 + r : ℕ) : ℤ) + min B D - C) / 2 = (q₀ : ℤ) +
        (10 + (r : ℤ) + min B D - C) / 2 ∧ 3 ≤ (10 + (r : ℤ) + min B D - C) / 2 ∧
        (10 + (r : ℤ) + min B D - C) / 2 ≤ 7 := by omega
    split_ifs <;> omega
  · simp only [hAC, hBD, and_true, ↓reduceIte, or_true]
    have : (((2 * q₀ + 10 + r : ℕ) : ℤ) + D - min A C + 1) / 2 = (q₀ : ℤ) +
        (11 + (r : ℤ) + D - min A C) / 2 ∧ 4 ≤ (11 + (r : ℤ) + D - min A C) / 2 ∧
        (11 + (r : ℤ) + D - min A C) / 2 ≤ 8 := by omega
    split_ifs <;> omega
  · simp only [hAC, hBD, false_and, or_self, ↓reduceIte]
    have : (((2 * q₀ + 10 + r : ℕ) : ℤ) + D - A) % 2 = (10 + (r : ℤ) + D - A) % 2 ∧
      (((2 * q₀ + 10 + r : ℕ) : ℤ) + B - C) % 2 = (10 + (r : ℤ) + B - C) % 2 := by omega
    split_ifs <;> omega

private lemma fiberNonResCount_eq_lin {e₁ e₂ : ℕ × ℕ × ℕ × ℕ × ℕ}
    (he₁ : e₁.2.2.2.1 ≤ 3 ∧ e₁.2.2.2.2 ≤ 3) (he₂ : e₂.2.2.2.1 ≤ 3 ∧ e₂.2.2.2.2 ≤ 3)
    (δ : Fin 2) (q₀ : ℕ) {r : ℕ} (hr : r ≤ 1) :
    fiberNonResCount e₁ e₂ δ (2 * q₀ + 10 + r) =
      fiberNonResSlope e₁ e₂ δ * q₀ + fiberNonResConst e₁ e₂ δ r ∧
    fiberNonResSlope e₁ e₂ δ ≤ 2 ∧ fiberNonResConst e₁ e₂ δ r ≤ 10 + r := by
  have hδ : δ.val ≤ 1 := by have := δ.isLt; omega
  have hwin := linearWindowNonResCount_eq_lin (e₁.2.2.2.2 : ℤ) (e₁.2.2.2.1 : ℤ)
    ((e₂.2.2.2.2 : ℤ) - (δ.val : ℤ)) ((e₂.2.2.2.1 : ℤ) + (δ.val : ℤ))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (q₀ := q₀) hr
  have hbdy : bdyNonResCount e₁ e₂ δ ≤ 4 := by dsimp [bdyNonResCount]; split_ifs <;> omega
  dsimp [fiberNonResCount, fiberNonResSlope, fiberNonResConst]; omega

private lemma sub_lin_add {s0 s1 s2 c0 c1 c2 q₀ r : ℕ}
    (hs : s0 ≤ 2 ∧ s1 ≤ 2 ∧ s2 ≤ 2) (hc : c0 ≤ 10 + r ∧ c1 ≤ 10 + r ∧ c2 ≤ 10 + r) :
    3 * (2 * q₀ + 10 + r) - (s0 * q₀ + c0 + (s1 * q₀ + c1) + (s2 * q₀ + c2)) =
      (6 - (s0 + s1 + s2)) * q₀ + (30 + 3 * r - (c0 + c1 + c2)) := by
  zify [show s0 * q₀ + c0 + (s1 * q₀ + c1) + (s2 * q₀ + c2) ≤ 3 * (2 * q₀ + 10 + r) by
    nlinarith, show s0 + s1 + s2 ≤ 6 by omega, show c0 + c1 + c2 ≤ 30 + 3 * r by omega]
  ring

private lemma card_resolvingFinset_eq_lin {i : Fin 6}
    {T : Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ} (hT : validStripTable i T = true)
    (a₁ a₂ : Fin 3) (δ : Fin 2) {q₀ r : ℕ} (hr : r ≤ 1) :
    ((periodicStripGraph (pentStep (pentChordedCycle i)) (2 * q₀ + 10 + r)).localResolvingFinset
      s((⟨0, by omega⟩, a₁), (⟨δ.val, by omega⟩, a₂))).card =
      pentEdgeSlope T a₁ a₂ δ * q₀ + pentEdgeConst T a₁ a₂ δ r := by
  have hf (b : Fin 3) := fiberNonResCount_eq_lin
    ⟨(validStripTable_bounds hT a₁ b).2.2.2.1, (validStripTable_bounds hT a₁ b).2.2.2.2.1⟩
    ⟨(validStripTable_bounds hT a₂ b).2.2.2.1, (validStripTable_bounds hT a₂ b).2.2.2.2.1⟩ δ q₀ hr
  rw [card_resolvingFinset_ge_six hT (by omega) a₁ a₂ δ, (hf 0).1, (hf 1).1, (hf 2).1]
  exact sub_lin_add ⟨(hf 0).2.1, (hf 1).2.1, (hf 2).2.1⟩ ⟨(hf 0).2.2, (hf 1).2.2, (hf 2).2.2⟩

/-! ### 4. Verified Distance Tables for $P_1, \dots, P_6$ and Public Bridge Theorems -/

/-- Verified strip distance table `(d(-1), d(0), d(1), d(-2)-2, d(2)-2)` for $P_1, \dots, P_6$. -/
@[expose] def pentTable : Fin 6 → Fin 3 → Fin 3 → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => ![![(2,0,2,2,2), (3,2,1,2,0), (3,1,1,3,1)], ![(1,2,3,0,2), (1,0,1,0,0), (2,1,2,1,1)],
    ![(1,1,3,1,3), (2,1,2,1,1), (2,0,2,2,2)]]
  | 1 => ![![(2,0,2,1,1), (3,2,2,2,1), (2,1,1,1,0)], ![(2,2,3,1,2), (1,0,1,0,0), (2,1,2,1,1)],
    ![(1,1,2,0,1), (2,1,2,1,1), (1,0,1,0,0)]]
  | 2 => ![![(2,0,2,2,2), (2,2,2,1,1), (3,1,1,2,1)], ![(2,2,2,1,1), (1,0,1,0,0), (2,1,1,1,0)],
    ![(1,1,3,1,2), (1,1,2,0,1), (2,0,2,1,1)]]
  | 3 => ![![(2,0,2,1,1), (2,1,1,1,0), (3,1,1,2,1)], ![(1,1,2,0,1), (1,0,1,0,0), (2,1,2,1,1)],
    ![(1,1,3,1,2), (2,1,2,1,1), (2,0,2,2,2)]]
  | 4 => ![![(2,0,2,2,2), (2,1,2,1,1), (3,1,1,2,1)], ![(2,1,2,1,1), (1,0,1,0,0), (2,1,1,1,0)],
    ![(1,1,3,1,2), (1,1,2,0,1), (2,0,2,1,1)]]
  | 5 => ![![(2,0,2,1,1), (2,2,2,1,1), (2,1,1,1,0)], ![(2,2,2,1,1), (1,0,1,0,0), (2,1,1,1,0)],
    ![(1,1,2,0,1), (1,1,2,0,1), (1,0,1,0,0)]]

private lemma validPentTable (i : Fin 6) : validStripTable i (pentTable i) = true := by
  fin_cases i <;> decide

/-- The periodic strip graph of $\mathcal{G}^m(P_i)$ is connected for all `m ≥ 2`. -/
theorem connected_periodicStrip_pent (i : Fin 6) {m : ℕ} (hm : 2 ≤ m) :
    (periodicStripGraph (pentStep (pentChordedCycle i)) m).Connected :=
  connected_periodicStrip_pent_of_validTable (validPentTable i) hm

/-- The rotationally symmetric graph $\mathcal{G}^m(P_i)$ is connected for all `m ≥ 2`. -/
theorem connected_rotSymm_pent (i : Fin 6) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).Connected := by
  have hc := connected_periodicStrip_pent i hm
  let e := rotSymmFiveIsoStrip (pentChordedCycle i) hm
  have : Nonempty (RotSymmVert 5 m) := ⟨e.symm hc.nonempty.some⟩
  exact ⟨fun x y ↦ by
    rw [← e.symm_apply_apply x, ← e.symm_apply_apply y]; exact (hc (e x) (e y)).map e.symm.toHom⟩

/-- Every pentagonal rotationally symmetric graph $\mathcal{G}^m(P_i)$ (`m ≥ 2`) has an edge. -/
theorem exists_adj_rotSymm_pent (i : Fin 6) {m : ℕ} (hm : 2 ≤ m) :
    ∃ u v, (rotSymmGraph (pentChordedCycle i) m).Adj u v := by
  have h04 : (SimpleGraph.cycleGraph 5).Adj 0 4 := by decide
  refine ⟨rotSymmMk (⟨0, by omega⟩, (0 : Fin 5)), rotSymmMk (⟨0, by omega⟩, (4 : Fin 5)),
    (rotSymmGraph_adj _ _).mpr ⟨fun h ↦ ?_, (⟨0, by omega⟩, 0), (⟨0, by omega⟩, 4), rfl, rfl,
      rfl, cycleGraph_le_chordedCycle 5 (pentChords i) h04⟩⟩
  have h2 := congrArg (rotSymmVertEquiv (by decide : 5 ≤ 5) hm) h
  rw [rotSymmVertEquiv_mk, rotSymmVertEquiv_mk] at h2; simp [Fin.ext_iff] at h2

/-- Vertex count `Fintype.card (RotSymmVert 5 m) = 3 * m` for `m ≥ 2`. -/
theorem card_rotSymm_pent {m : ℕ} (hm : 2 ≤ m) : Fintype.card (RotSymmVert 5 m) = 3 * m := by
  rw [card_rotSymmVert (by decide : 5 ≤ 5) hm]; omega

/-- Master theorem computing `(rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard = L m`
for all `m ≥ 2` from small-`m` checks on `2 ≤ m ≤ 9` and asymptotic checks on `m ≥ 10`. -/
theorem minLocalResolvingCard_rotSymm_pent_of_table (i : Fin 6) (L : ℕ → ℕ)
    (L_slope L_const0 L_const1 : ℕ)
    (hL_large : ∀ q₀ r : ℕ, r ≤ 1 →
      L (2 * q₀ + 10 + r) = L_slope * q₀ + (if r = 0 then L_const0 else L_const1))
    (hsmall : (List.range' 2 8).all (fun m ↦ (pentBaseEdges i).all (fun e ↦
        decide (L m ≤ pentSmallCard (pentTable i) e.1 e.2.1 e.2.2 m)) &&
      (pentBaseEdges i).any (fun e ↦
        decide (pentSmallCard (pentTable i) e.1 e.2.1 e.2.2 m == L m))) = true)
    (hlin : ([0, 1] : List ℕ).all (fun r ↦ let lc := if r = 0 then L_const0 else L_const1
      (pentBaseEdges i).all (fun e ↦ decide (L_slope ≤ pentEdgeSlope (pentTable i) e.1 e.2.1 e.2.2
        ∧ lc ≤ pentEdgeConst (pentTable i) e.1 e.2.1 e.2.2 r)) &&
      (pentBaseEdges i).any (fun e ↦ decide (pentEdgeSlope (pentTable i) e.1 e.2.1 e.2.2 = L_slope
        ∧ pentEdgeConst (pentTable i) e.1 e.2.1 e.2.2 r = lc))) = true)
    {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard = L m := by
  rw [Iso.minLocalResolvingCard_eq (rotSymmFiveIsoStrip (pentChordedCycle i) hm)]
  by_cases hm10 : m < 10
  · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hsmall
    obtain ⟨hge, e₀, he₀, hc₀⟩ := hsmall m (List.mem_range'.mpr ⟨m - 2, by omega, by omega⟩)
    obtain ⟨hord₀, hs₀⟩ := mem_pentBaseEdges_iff.mp he₀
    refine minLocalResolvingCard_periodicStrip_eq (isSymmStep_pentStep _) pentStep_abs_le_one hm
      (L m) (fun a₁ a₂ δ hord hs ↦ by
        rw [card_resolvingFinset_eq_pentSmallCard (validPentTable i) hm]
        exact hge (a₁, a₂, δ) (mem_pentBaseEdges_iff.mpr ⟨hord, hs⟩))
      ⟨e₀.1, e₀.2.1, e₀.2.2, hord₀, hs₀, by
        rw [card_resolvingFinset_eq_pentSmallCard (validPentTable i) hm, hc₀]⟩
  · obtain ⟨q₀, r, hr, rfl⟩ : ∃ q₀ r : ℕ, r ≤ 1 ∧ m = 2 * q₀ + 10 + r :=
      ⟨(m - 10) / 2, (m - 10) % 2, by omega, by omega⟩
    rw [hL_large q₀ r hr]
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hlin
    obtain ⟨hge, e₀, he₀, hsl₀, hco₀⟩ := hlin r (by simp; omega)
    obtain ⟨hord₀, hs₀⟩ := mem_pentBaseEdges_iff.mp he₀
    refine minLocalResolvingCard_periodicStrip_eq (isSymmStep_pentStep _) pentStep_abs_le_one hm _
      (fun a₁ a₂ δ hord hs ↦ by
        rw [card_resolvingFinset_eq_lin (validPentTable i) a₁ a₂ δ hr]
        obtain ⟨hsl, hco⟩ := hge (a₁, a₂, δ) (mem_pentBaseEdges_iff.mpr ⟨hord, hs⟩)
        exact add_le_add (Nat.mul_le_mul_right q₀ hsl) hco)
      ⟨e₀.1, e₀.2.1, e₀.2.2, hord₀, hs₀, by
        rw [card_resolvingFinset_eq_lin (validPentTable i) e₀.1 e₀.2.1 e₀.2.2 hr, hsl₀, hco₀]⟩

/-- Exact resolving-neighborhood size of `v_4^k v_5^k` in $\mathcal{G}^m(P_i)$ (`m ≥ 2`). -/
theorem card_resolvingFinset_rotSymm_pent_v4_v5 (i : Fin 6) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    ((rotSymmGraph (pentChordedCycle i) m).localResolvingFinset
      s(rotSymmMk (k, 3), rotSymmMk (k, 4))).card =
      if m < 10 then pentSmallCard (pentTable i) 1 2 0 m
      else pentEdgeSlope (pentTable i) 1 2 0 * ((m - 10) / 2) +
        pentEdgeConst (pentTable i) 1 2 0 ((m - 10) % 2) := by
  have hm0 : 0 < m := by omega
  let iso := (rotSymmFiveIsoStrip (pentChordedCycle i) hm).trans
    (periodicStripShiftIso (pentStep (pentChordedCycle i)) hm0 (-(k.val : ℤ)))
  have hpt (a : Fin 5) (b : Fin 3) (hab : a = 3 ∧ b = 1 ∨ a = 4 ∧ b = 2) :
      iso (rotSymmMk (k, a)) = (⟨0, hm0⟩, b) := by
    simp only [iso, RelIso.trans_apply, rotSymmFiveIsoStrip_mk, rotSymmVertEquiv_mk,
      periodicStripShiftIso_apply]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext <;> simp
  rw [← Iso.card_localResolvingFinset_eq iso, hpt 3 1 (.inl ⟨rfl, rfl⟩),
    hpt 4 2 (.inr ⟨rfl, rfl⟩)]
  split_ifs with hm10
  · exact card_resolvingFinset_eq_pentSmallCard (validPentTable i) hm 1 2 0
  · obtain ⟨q₀, r, hr, hm_eq⟩ : ∃ q₀ r : ℕ, r ≤ 1 ∧ m = 2 * q₀ + 10 + r :=
      ⟨(m - 10) / 2, (m - 10) % 2, by omega, by omega⟩
    rw [show (m - 10) / 2 = q₀ by omega, show (m - 10) % 2 = r by omega]; subst hm_eq
    exact card_resolvingFinset_eq_lin (validPentTable i) 1 2 0 hr

/-- Upper bound `(rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤ (∑ wt) / d` verified
by a finite `decide` check on `Fin m × Fin 3`. -/
theorem localFracMetricDim_rotSymm_pent_le_of_weights (i : Fin 6) {m : ℕ} (hm : 2 ≤ m)
    (d : ℕ) (hd : 0 < d) (wt : Fin m × Fin 3 → ℕ)
    (hle : (List.finRange m).all (fun k ↦ (List.finRange 3).all (fun a ↦
      decide (wt (k, a) ≤ d))) = true)
    (hres : (List.finRange m).all (fun k₁ ↦ (List.finRange 3).all (fun a₁ ↦
      (List.finRange m).all (fun k₂ ↦ (List.finRange 3).all (fun a₂ ↦
        !pentStripAdjB i m (k₁, a₁) (k₂, a₂) ||
        decide (d ≤ (List.finRange m).foldl (fun acc k ↦ acc + (List.finRange 3).foldl
          (fun acc' b ↦ acc' +
            if pentStripDistNat (pentTable i) m k.val b k₁.val a₁ ≠
               pentStripDistNat (pentTable i) m k.val b k₂.val a₂
            then wt (k, b) else 0) 0) 0))))) = true) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      (((List.finRange m).foldl (fun acc k ↦ acc + (List.finRange 3).foldl (fun acc' b ↦
        acc' + wt (k, b)) 0) 0 : ℕ) : ℝ) / (d : ℝ) := by
  have hconn := connected_periodicStrip_pent i hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [SimpleGraph.Iso.localFracMetricDim_eq (rotSymmFiveIsoStrip (pentChordedCycle i) hm)]
  let G := periodicStripGraph (pentStep (pentChordedCycle i)) m
  let ϑ : Fin m × Fin 3 → ℝ := fun w ↦ (wt w : ℝ) / (d : ℝ)
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hle hres
  refine (G.localFracMetricDim_le_of_isLocalResolvingFun
    ((SimpleGraph.isLocalResolvingFun_iff G ϑ).mpr ⟨fun ⟨k, a⟩ ↦ ⟨by positivity,
      div_le_one_of_le₀ (Nat.cast_le.mpr (hle k a)) hd_pos.le⟩,
      fun ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ hadj ↦ ?_⟩)).trans_eq (by
    simp only [ϑ, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_prod_fin3 wt])
  refine ((one_le_div hd_pos).mpr (Nat.cast_le.mpr ((hres k₁ a₁ k₂ a₂).resolve_left
    (by simp [(pentStripAdjB_eq i m (k₁, a₁) (k₂, a₂)).mpr hadj])))).trans_eq ?_
  simp only [ϑ, div_eq_mul_inv, ← Finset.sum_mul]; congr 1
  refine (congrArg Nat.cast (sum_prod_fin3 (fun w : Fin m × Fin 3 ↦
    if pentStripDistNat (pentTable i) m w.1.val w.2 k₁.val a₁ ≠
       pentStripDistNat (pentTable i) m w.1.val w.2 k₂.val a₂ then wt w else 0)).symm).trans ?_
  push_cast; rw [← Finset.sum_filter]; congr 1; ext w
  rw [Finset.mem_filter, mem_localResolvingFinset_iff_dist hconn,
    SimpleGraph.dist_comm (u := (k₁, a₁)), SimpleGraph.dist_comm (u := (k₂, a₂))]
  simp [periodic_dist_of_validTable (validPentTable i) hm, pentStripDist, pentStripDistNat]

/-- Lower bound `2 ≤ (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim` from two edges
with disjoint resolving neighborhoods. -/
theorem two_le_localFracMetricDim_rotSymm_pent_of_pair (i : Fin 6) {m : ℕ} (hm : 2 ≤ m)
    (u₁ v₁ u₂ v₂ : Fin m × Fin 3)
    (hadj₁ : pentStripAdjB i m u₁ v₁ = true) (hadj₂ : pentStripAdjB i m u₂ v₂ = true)
    (hdisj : (List.finRange m).all (fun k ↦ (List.finRange 3).all (fun b ↦
      !(decide (pentStripDistNat (pentTable i) m u₁.1.val u₁.2 k.val b ≠
                pentStripDistNat (pentTable i) m v₁.1.val v₁.2 k.val b) &&
        decide (pentStripDistNat (pentTable i) m u₂.1.val u₂.2 k.val b ≠
                pentStripDistNat (pentTable i) m v₂.1.val v₂.2 k.val b)))) = true) :
    (2 : ℝ) ≤ (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim := by
  have hconn := connected_periodicStrip_pent i hm
  rw [SimpleGraph.Iso.localFracMetricDim_eq (rotSymmFiveIsoStrip (pentChordedCycle i) hm)]
  rw [← (by norm_num : (∑ _j ∈ (Finset.univ : Finset (Fin 2)), (1 : ℝ)) = 2)]
  refine localFracMetricDim_ge_of_edge_weights Finset.univ ![u₁, u₂] ![v₁, v₂] (fun _ ↦ 1)
    (fun j _ ↦ ⟨zero_le_one, by fin_cases j <;> [exact (pentStripAdjB_eq i m u₁ v₁).mp hadj₁;
      exact (pentStripAdjB_eq i m u₂ v₂).mp hadj₂]⟩) fun w ↦ ?_
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hdisj
  have hnot : ¬ pentStripDist (pentTable i) m u₁ w ≠ pentStripDist (pentTable i) m v₁ w ∨
    ¬ pentStripDist (pentTable i) m u₂ w ≠ pentStripDist (pentTable i) m v₂ w := hdisj w.1 w.2
  simp_rw [← periodic_dist_of_validTable (validPentTable i) hm] at hnot
  rw [Finset.sum_filter, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_localResolvingFinset_iff_dist hconn]
  split_ifs with h1 h2 <;> first | exact (hnot.elim (· h1) (· h2)).elim | norm_num

/-- Triangle lower bound `3 / 2 ≤ (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim` from
three pairwise strip-adjacent vertices. -/
theorem three_div_two_le_localFracMetricDim_rotSymm_pent_of_triangle (i : Fin 6) {m : ℕ}
    (hm : 2 ≤ m) (u v w : Fin m × Fin 3)
    (huv : pentStripAdjB i m u v = true) (hvw : pentStripAdjB i m v w = true)
    (hwu : pentStripAdjB i m w u = true) :
    (3 : ℝ) / 2 ≤ (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim := by
  rw [SimpleGraph.Iso.localFracMetricDim_eq (rotSymmFiveIsoStrip (pentChordedCycle i) hm)]
  exact three_div_two_le_localFracMetricDim_of_triangle ((pentStripAdjB_eq i m u v).mp huv)
    ((pentStripAdjB_eq i m v w).mp hvw) ((pentStripAdjB_eq i m w u).mp hwu)

end Papers.arxiv_2105_07808
