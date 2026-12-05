module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Lapauw, Maurice Bruynooghe, Marc
   Denecker, "Justifications and a Reconstruction of Parity Game Solving Algorithms",
   arXiv:2102.01440v1, https://arxiv.org/abs/2102.01440v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01440.Zielonka
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Priority Promotion with Justifications (Algorithm 3)

This module formalizes the Priority Promotion reconstruction in Section 5 (`alg:Mmprom`, lines
764–847) of Ruben Lapauw, Maurice Bruynooghe, and Marc Denecker, *Justifications and a
Reconstruction of Parity Game Solving Algorithms* (`arXiv:2102.01440v1`).

## Main definitions

- `Papers.arxiv_2102_01440.IsClosedRegion`: closed `p`-region certificate (lines 770–775).
- `Papers.arxiv_2102_01440.PromoteInv`, `promote`, and `promoteSolve`: repaired priority
  promotion with justifications (Algorithm 3).

## Main results

- `Papers.arxiv_2102_01440.promote_literal_empty_subgame_counterexample`: concrete 4-node
  parity game witnessing that literal line 803 (`R_p = {v ∈ V_SG | jl(v) ≥ p}`) can swallow an
  opponent-won dominion into `R_p`, yielding an unclosed `R_p = V_SG` and empty `V_SSG = ∅`.
- `Papers.arxiv_2102_01440.promote_closed_region_spec`: closedness criterion (line 833)
  certifying that when all priority-`p` nodes of `V_SG` are justified (and no opponent nodes
  have level `> p`), `R_p` is a closed `p`-region with promotion level `l > p`.
- `Papers.arxiv_2102_01440.promoteSolve_solves`: repaired Algorithm 3 terminates and solves
  every finite parity game `PG`.
-/

public section

namespace Papers.arxiv_2102_01440

universe u

variable {V : Type u}

/-! ### Counterexample to Literal Line 803 of Algorithm 3 (`alg:Mmprom`) -/

/-- Counterexample to the literal pseudocode of Algorithm 3 (`alg:Mmprom`, line 803):
on the 4-node game `G₄` with vertices `{0 (Pr=4, O=1), 1 (Pr=3, O=1), 2 (Pr=3, O=0), 3 (Pr=2, O=1)}`
and edges `0→1, 1→1, 2→1, 2→3, 3→3, 3→0`, executing the exact `Justify` steps of Algorithm 3
produces a safe justification `J₃` where:
1. No node is justifiable for `α = 0` at level `≥ 4` (with `v` unjustified or `jl(v) < 4`);
2. Literal line 803 (`R₄ = {v ∈ V | jl(v) ≥ 4}`) equals all of `V` (swallowing the Odd dominion
   `1` which has `H(1) = 1 ≠ 0` and `jl(1) = +∞`), so `V_SSG = V \ R₄ = ∅`;
3. Yet node `0` of priority `4` remains unjustified, so `R₄` is NOT closed! -/
theorem promote_literal_empty_subgame_counterexample :
    ∃ (PG : ParityGame (Fin 4)) (J₃ : Justification PG),
      J₃.Safe ∧
      PG.maxPriority = 4 ∧
      (∀ v : Fin 4, (J₃.IsUnjustified v ∨ J₃.level v < (4 : ENat)) →
        ∀ dj : Set (Fin 4), PG.WinsBy J₃.hyp .even v dj → ¬ (4 : ENat) ≤ J₃.djLevel dj) ∧
      ({ v : Fin 4 | (4 : ENat) ≤ J₃.level v } = Set.univ) ∧
      (∃ v : Fin 4, PG.priority v = 4 ∧ J₃.IsUnjustified v) ∧
      (∃ w : Fin 4, (4 : ENat) ≤ J₃.level w ∧ J₃.hyp w = .odd) := by
  have hfin4 : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  let adj : Fin 4 → Fin 4 → Prop
    | 0, w => w = 1
    | 1, w => w = 1
    | 2, w => w = 1 ∨ w = 3
    | 3, w => w = 3 ∨ w = 0
  let PG : ParityGame (Fin 4) :=
    { graph := ⟨adj⟩
      owner := fun | 0 => .odd | 1 => .odd | 2 => .even | 3 => .odd
      priority := fun | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 2
      hasMove := fun v ↦ by
        rcases hfin4 v with rfl | rfl | rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨1, Or.inl rfl⟩
        · exact ⟨3, Or.inl rfl⟩ }
  let dAdj : Fin 4 → Fin 4 → Prop
    | 0, _ => False
    | 1, w => w = 1
    | 2, w => w = 3
    | 3, w => w = 3 ∨ w = 0
  let J₃ : Justification PG :=
    { graph := ⟨dAdj⟩
      le_game := fun u w h ↦ by
        rcases hfin4 u with rfl | rfl | rfl | rfl
        · exact False.elim h
        · exact h
        · exact Or.inr h
        · exact h
      hyp := fun | 0 => .even | 1 => .odd | 2 => .even | 3 => .even }
  have h0_unj : J₃.IsUnjustified 0 := by
    rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
    rintro ⟨w, hw⟩; exact hw
  have h1_just : J₃.IsJustified 1 := (Justification.isJustified_iff J₃ 1).mpr ⟨1, rfl⟩
  have h2_just : J₃.IsJustified 2 := (Justification.isJustified_iff J₃ 2).mpr ⟨3, rfl⟩
  have h3_just : J₃.IsJustified 3 := (Justification.isJustified_iff J₃ 3).mpr ⟨3, Or.inl rfl⟩
  have h1_only : ∀ x : Fin 4, J₃.Reaches 1 x → x = 1 := by
    intro x hx
    rw [Justification.reaches_iff] at hx
    induction hx with
    | refl => rfl
    | @tail b c _ hadj ih => subst ih; exact hadj
  have h0_lev : J₃.level 0 = (4 : ENat) := Justification.level_of_isUnjustified h0_unj
  have h1_lev : J₃.level 1 = ⊤ := by
    rw [Justification.level_eq_top_iff]
    ext x
    simp only [Justification.mem_reachableParams_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hreach, hunj⟩
    have hx := h1_only x hreach
    subst hx
    exact (Justification.isUnjustified_iff J₃ 1).mp hunj h1_just
  have h3_lev : J₃.level 3 = (4 : ENat) := by
    apply le_antisymm
    · exact Justification.level_le_of_mem_reachableParams
        ((J₃.mem_reachableParams_iff 3 0).mpr ⟨J₃.reaches_single (Or.inr rfl), h0_unj⟩)
    · rw [Justification.le_level_iff]
      intro u hu_par
      obtain ⟨_, hu_unj⟩ := (J₃.mem_reachableParams_iff 3 u).mp hu_par
      rcases hfin4 u with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact False.elim ((Justification.isUnjustified_iff J₃ 1).mp hu_unj h1_just)
      · exact False.elim ((Justification.isUnjustified_iff J₃ 2).mp hu_unj h2_just)
      · exact False.elim ((Justification.isUnjustified_iff J₃ 3).mp hu_unj h3_just)
  have h2_lev : J₃.level 2 = (4 : ENat) := by
    apply le_antisymm
    · exact le_trans (Justification.level_le_of_adj (u := 2) (v := 3) rfl) (le_of_eq h3_lev)
    · rw [Justification.le_level_iff]
      intro u hu_par
      obtain ⟨_, hu_unj⟩ := (J₃.mem_reachableParams_iff 2 u).mp hu_par
      rcases hfin4 u with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact False.elim ((Justification.isUnjustified_iff J₃ 1).mp hu_unj h1_just)
      · exact False.elim ((Justification.isUnjustified_iff J₃ 2).mp hu_unj h2_just)
      · exact False.elim ((Justification.isUnjustified_iff J₃ 3).mp hu_unj h3_just)
  have hww₃ : J₃.WeaklyWinning := by
    rw [Justification.weaklyWinning_iff]
    intro v hvj
    rcases hfin4 v with rfl | rfl | rfl | rfl
    · exact False.elim ((Justification.isUnjustified_iff J₃ 0).mp h0_unj hvj)
    · refine ⟨?_, fun w hw ↦ by
        have h1 : w = 1 := (J₃.mem_outSet_iff 1 w).mp hw
        subst h1; rfl⟩
      have hout : J₃.outSet 1 = {1} := by
        ext w; rw [J₃.mem_outSet_iff]; rfl
      rw [hout]
      exact PG.isDirectJustification_of_owner_eq rfl rfl
    · refine ⟨?_, fun w hw ↦ by
        have h3 : w = 3 := (J₃.mem_outSet_iff 2 w).mp hw
        subst h3; rfl⟩
      have hout : J₃.outSet 2 = {3} := by
        ext w; rw [J₃.mem_outSet_iff]; rfl
      rw [hout]
      exact PG.isDirectJustification_of_owner_eq rfl (Or.inr rfl)
    · refine ⟨?_, fun w hw ↦ by
        rcases (J₃.mem_outSet_iff 3 w).mp hw with rfl | rfl <;> rfl⟩
      have hout : J₃.outSet 3 = { w : Fin 4 | PG.graph.Adj 3 w } := by
        ext w; rw [J₃.mem_outSet_iff]; rfl
      rw [hout]
      exact PG.isDirectJustification_of_owner_ne (by intro h; cases h)
  have hsafe₃ : J₃.Safe := by
    refine ⟨⟨hww₃, fun π hinf ↦ ?_⟩, ?_, ?_⟩
    · have hinf_adj := (Justification.isInfPath_iff J₃ π).mp hinf
      rcases hfin4 (π 0) with h0 | h0 | h0 | h0
      · exact False.elim (by have := hinf_adj 0; rw [h0] at this; exact this)
      · have hall1 : ∀ i : ℕ, π i = 1 := by
          intro i
          induction i with
          | zero => exact h0
          | succ k ih =>
            have := hinf_adj k
            rw [ih] at this
            exact this
        have hπ_const : π = Cslib.ωSequence.const 1 := Cslib.ωSequence.ext hall1
        rw [hπ_const, PG.playWinner_const]
        exact (Player.ofPriority_eq_odd_iff _).mpr (by dsimp [PG])
      · have hπ1 : π 1 = 3 := by have := hinf_adj 0; rw [h0] at this; exact this
        have hall3 : ∀ i : ℕ, π (i + 1) = 3 := by
          intro i
          induction i with
          | zero => exact hπ1
          | succ k ih =>
            have hstep := hinf_adj (k + 1)
            rw [ih] at hstep
            rcases hstep with h3 | h0'
            · exact h3
            · exfalso
              have hnext := hinf_adj (k + 2)
              rw [h0'] at hnext
              exact hnext
        have hdrop : π.drop 1 = Cslib.ωSequence.const 3 := Cslib.ωSequence.ext hall3
        rw [← PG.playWinner_drop π 1, hdrop, PG.playWinner_const, h0]
        exact (Player.ofPriority_eq_even_iff _).mpr (by dsimp [PG])
      · have hall3 : ∀ i : ℕ, π i = 3 := by
          intro i
          induction i with
          | zero => exact h0
          | succ k ih =>
            have hstep := hinf_adj k
            rw [ih] at hstep
            rcases hstep with h3 | h0'
            · exact h3
            · exfalso
              have hnext := hinf_adj (k + 1)
              rw [h0'] at hnext
              exact hnext
        have hπ_const : π = Cslib.ωSequence.const 3 := Cslib.ωSequence.ext hall3
        rw [hπ_const, PG.playWinner_const]
        exact (Player.ofPriority_eq_even_iff _).mpr (by dsimp [PG])
    · intro v hv_unj
      rcases hfin4 v with rfl | rfl | rfl | rfl
      · rw [PG.defaultHyp_eq 0]
        exact ((Player.ofPriority_eq_even_iff _).mpr (by dsimp [PG])).symm
      · exact False.elim ((Justification.isUnjustified_iff J₃ 1).mp hv_unj h1_just)
      · exact False.elim ((Justification.isUnjustified_iff J₃ 2).mp hv_unj h2_just)
      · exact False.elim ((Justification.isUnjustified_iff J₃ 3).mp hv_unj h3_just)
    · intro v
      rcases hfin4 v with rfl | rfl | rfl | rfl
      · rw [h0_lev]; exact le_rfl
      · rw [h1_lev]; exact le_top
      · rw [h2_lev]; exact Nat.cast_le.mpr (by dsimp [PG]; omega)
      · rw [h3_lev]; exact Nat.cast_le.mpr (by dsimp [PG]; omega)
  refine ⟨PG, J₃, hsafe₃, ?_, ?_, ?_, ⟨0, rfl, h0_unj⟩, ⟨1, h1_lev ▸ le_top, rfl⟩⟩
  · apply le_antisymm
    · rw [PG.maxPriority_le_iff]
      intro v
      rcases hfin4 v with rfl | rfl | rfl | rfl <;> (dsimp [PG]; omega)
    · exact PG.priority_le_maxPriority 0
  · intro v hvcond dj hwins _
    rcases hfin4 v with rfl | rfl | rfl | rfl
    · have hdj := hwins.isDJ.eq_out_of_owner_ne (by intro h; cases h)
      have h1_in : (1 : Fin 4) ∈ dj := by rw [hdj]; rfl
      have := hwins.hyp_eq 1 h1_in
      cases this
    · rcases hvcond with hunj | hlt
      · exact (Justification.isUnjustified_iff J₃ 1).mp hunj h1_just
      · rw [h1_lev] at hlt; exact not_lt_of_ge le_top hlt
    · rcases hvcond with hunj | hlt
      · exact (Justification.isUnjustified_iff J₃ 2).mp hunj h2_just
      · rw [h2_lev] at hlt; exact lt_irrefl _ hlt
    · rcases hvcond with hunj | hlt
      · exact (Justification.isUnjustified_iff J₃ 3).mp hunj h3_just
      · rw [h3_lev] at hlt; exact lt_irrefl _ hlt
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases hfin4 v with rfl | rfl | rfl | rfl
    · rw [h0_lev]
    · rw [h1_lev]; exact le_top
    · rw [h2_lev]
    · rw [h3_lev]

/-! ### Repaired Algorithm 3 (`alg:Mmprom`): Priority Promotion with Justifications -/

/-- Closed `p`-region certificate (Section 5, lines 770–775 and 833): `R` is a nonempty subset of
`V_SG` containing all nodes of `V_SG` with priority `p`, every node of `R` is justified with
hypothetical winner `α = p mod 2` and level `≥ l > p`, and every outgoing edge of `R` in `J`
either stays in `R` or escapes to a node outside `V_SG` won by `α` at level `≥ l`. -/
structure IsClosedRegion (PG : ParityGame V) (V_SG : Set V) (p : ℕ)
    (J : Justification PG) (R : Set V) (l : ENat) : Prop where
  /-- `R ⊆ V_SG`. -/
  subset : R ⊆ V_SG
  /-- `R` is nonempty. -/
  nonempty : R.Nonempty
  /-- `R` contains all nodes of `V_SG` with priority `p`. -/
  contains_top : ∀ v ∈ V_SG, PG.priority v = p → v ∈ R
  /-- The promotion level `l` strictly exceeds `p`. -/
  level_gt : (p : ENat) < l
  /-- Every node in `R` is justified with `H(v) = p mod 2` and `jl_J(v) ≥ l`. -/
  nodes_spec : ∀ v ∈ R,
    J.IsJustified v ∧ J.hyp v = Player.ofPriority p ∧ l ≤ J.level v
  /-- Every outgoing edge `(v, w)` in `J` from `v ∈ R` either stays in `R` or escapes outside
  `V_SG` to a node `w` with `H(w) = p mod 2` and `jl_J(w) ≥ l`. -/
  escape_spec : ∀ v ∈ R, ∀ w : V, J.graph.Adj v w →
    w ∈ R ∨ (w ∉ V_SG ∧ J.hyp w = Player.ofPriority p ∧ l ≤ J.level w)

/-- Input invariants of `promote(V_SG, p, J)` (repaired Algorithm 3). -/
structure PromoteInv (PG : ParityGame V) (V_SG : Set V) (p : ℕ)
    (J : Justification PG) : Prop where
  /-- `J` is safe. -/
  safe : J.Safe
  /-- `p` is the maximum priority attained on `V_SG`. -/
  attains_max : ∃ v ∈ V_SG, PG.priority v = p
  /-- Every node of `V_SG` has priority `≤ p`. -/
  max_prio : ∀ v ∈ V_SG, PG.priority v ≤ p
  /-- Every node outside `V_SG` has justification level `≥ p + 1`. -/
  outside_level_gt : ∀ u : V, u ∉ V_SG → ((p + 1 : ℕ) : ENat) ≤ J.level u

/-- Attraction loop at line 801 of Algorithm 3: justifies nodes in `V_SG` (unjustified or with
`jl(v) < p`) for `α = p mod 2` with `jl(dj) ≥ p`. -/
private noncomputable def promoteAttractAlpha [Fintype V] (PG : ParityGame V)
    (V_SG : Set V) (p : ℕ) (J : Justification PG) (hinv : PromoteInv PG V_SG p J) :
    { J' : Justification PG //
      PromoteInv PG V_SG p J' ∧
      AgreesOutside V_SG J J' ∧
      (J' = J ∨ J.sizeLt J') ∧
      (∀ v ∈ V_SG, (J'.IsUnjustified v ∨ J'.level v < (p : ENat)) → ∀ dj : Set V,
        PG.WinsBy J'.hyp (Player.ofPriority p) v dj → ¬ (p : ENat) ≤ J'.djLevel dj) } := by
  classical
  set α := Player.ofPriority p
  let C : Justification PG → Type u := fun J ↦
    PromoteInv PG V_SG p J →
    { J' : Justification PG //
      PromoteInv PG V_SG p J' ∧ AgreesOutside V_SG J J' ∧ (J' = J ∨ J.sizeLt J') ∧
      (∀ v ∈ V_SG, (J'.IsUnjustified v ∨ J'.level v < (p : ENat)) → ∀ dj : Set V,
        PG.WinsBy J'.hyp α v dj → ¬ (p : ENat) ≤ J'.djLevel dj) }
  exact WellFounded.fix (C := C) (Justification.wf_sizeGt PG)
    (fun J ih hinv ↦
      if hex : ∃ v ∈ V_SG, ∃ dj : Set V,
          (J.IsUnjustified v ∨ J.level v < (p : ENat)) ∧
          PG.WinsBy J.hyp α v dj ∧ (p : ENat) ≤ J.djLevel dj then
        let v := hex.choose
        have hvS : v ∈ V_SG := hex.choose_spec.1
        let dj := hex.choose_spec.2.choose
        have hv_cond : J.IsUnjustified v ∨ J.level v < (p : ENat) :=
          hex.choose_spec.2.choose_spec.1
        have hwins : PG.WinsBy J.hyp α v dj := hex.choose_spec.2.choose_spec.2.1
        have hlev : (p : ENat) ≤ J.djLevel dj := hex.choose_spec.2.choose_spec.2.2
        have hEx : J.Executable v dj :=
          ⟨hinv.safe, ⟨α, hwins⟩, fun hunj ↦ by
            rw [Justification.level_of_isUnjustified hunj]
            exact le_trans (Nat.cast_le.mpr (hinv.max_prio v hvS)) hlev,
           fun hj ↦ by
            rcases hv_cond with hunj | hlt
            · exact absurd hj ((Justification.isUnjustified_iff J v).mp hunj)
            · exact lt_of_lt_of_le hlt hlev⟩
        let J₁ := Justification.justify hEx
        have hreach_in : J.hyp v ≠ hEx.winner → ∀ w : V, J.Reaches w v → w ∈ V_SG := by
          intro hne w hw
          by_contra hw_out
          have h1 := hinv.outside_level_gt w hw_out
          have h2 : J.level w ≤ (PG.priority v : ENat) := by
            rw [← Justification.level_of_isUnjustified (hEx.isUnjustified_of_hyp_ne hne)]
            exact Justification.level_le_of_reaches hw
          have h3 : (PG.priority v : ENat) < ((p + 1 : ℕ) : ENat) :=
            Nat.cast_lt.mpr (Nat.lt_succ_of_le (hinv.max_prio v hvS))
          exact not_lt_of_ge (le_trans h1 h2) h3
        have hagree₁ : AgreesOutside V_SG J J₁ := justify_agreesOutside hEx hvS hreach_in
        have hinv₁ : PromoteInv PG V_SG p J₁ := by
          refine ⟨Justification.justify_safe hEx, hinv.attains_max, hinv.max_prio, ?_⟩
          intro u hu
          have hjl := justify_level_ge hEx
          by_cases hHv : J.hyp v = hEx.winner
          · exact le_trans (hinv.outside_level_gt u hu) ((hjl.1 hHv).1 u)
          · have hnot_r : ¬ J.Reaches u v := fun hr ↦ hu (hreach_in hHv u hr)
            rw [(hjl.2 hHv).1 u hnot_r]
            exact hinv.outside_level_gt u hu
        have hlt : J.sizeLt J₁ := Justification.justify_sizeLt hEx
        let res := ih J₁ hlt hinv₁
        ⟨res.1, res.2.1, agreesOutside_trans hagree₁ res.2.2.1, Or.inr (by
          rcases res.2.2.2.1 with heq | hlt2
          · rw [heq]; exact hlt
          · exact Justification.sizeLt_trans hlt hlt2), res.2.2.2.2⟩
      else
        ⟨J, hinv, agreesOutside_refl V_SG J, Or.inl rfl, fun v hvS hv_cond dj hwins hlev ↦
          hex ⟨v, hvS, dj, hv_cond, hwins, hlev⟩⟩)
    J hinv

/-- Closedness criterion (Section 5, line 833): when `J` satisfies `PromoteInv PG V_SG p J`,
no node of `V_SG` has `H(v) = ᾱ` with `jl_J(v) ≥ p + 1`, and all priority-`p` nodes of `V_SG`
are justified, `R_p = { v ∈ V_SG | p ≤ jl_J(v) }` is a closed `p`-region with promotion level
`l = ⨅ v ∈ R_p, jl_J(v) > p`. -/
theorem promote_closed_region_spec {PG : ParityGame V} {V_SG : Set V} {p : ℕ}
    {J : Justification PG} (hinv : PromoteInv PG V_SG p J)
    (hno_oppon_hi : ∀ v ∈ V_SG, J.hyp v = (Player.ofPriority p).opponent →
      ¬ ((p + 1 : ℕ) : ENat) ≤ J.level v)
    (hall_top : ∀ v ∈ V_SG, PG.priority v = p → J.IsJustified v) :
    let R_p := { v ∈ V_SG | (p : ENat) ≤ J.level v }
    let l := ⨅ v ∈ R_p, J.level v
    IsClosedRegion PG V_SG p J R_p l := by
  intro R_p l
  have hR_hyp : ∀ v ∈ R_p, J.hyp v = Player.ofPriority p := by
    intro v ⟨hvS, hlev⟩
    rcases Player.eq_or_eq_opponent (Player.ofPriority p) (J.hyp v) with hα | hα_opp
    · exact hα
    · exfalso
      have hgt : (p : ENat) < J.level v := by
        refine lt_of_le_of_ne hlev ?_
        intro heq
        obtain ⟨u, hu_par, hpu⟩ := Justification.exists_param_of_level_eq_coe heq.symm
        obtain ⟨hreach, hu_unj⟩ := (J.mem_reachableParams_iff v u).mp hu_par
        have hHu := (hinv.safe.winning.weaklyWinning.hyp_eq_of_reaches hreach).symm.trans hα_opp
        have hHu_def : J.hyp u = Player.ofPriority p := by
          rw [hinv.safe.unjustified_hyp u hu_unj, PG.defaultHyp_eq, hpu]
        exact Player.ne_opponent (Player.ofPriority p) (hHu_def.symm.trans hHu)
      have hge1 : ((p + 1 : ℕ) : ENat) ≤ J.level v := by
        cases hlv : J.level v with
        | top => exact le_top
        | coe q =>
          rw [hlv] at hgt
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
      exact hno_oppon_hi v hvS hα_opp hge1
  have hR_just : ∀ v ∈ R_p, J.IsJustified v := by
    intro v ⟨hvS, hlev⟩
    by_contra hnj
    have hunj : J.IsUnjustified v := (Justification.isUnjustified_iff J v).mpr hnj
    rw [Justification.level_of_isUnjustified hunj] at hlev
    have hpv : PG.priority v = p := le_antisymm (hinv.max_prio v hvS) (Nat.cast_le.mp hlev)
    exact hnj (hall_top v hvS hpv)
  have hR_ge1 : ∀ v ∈ R_p, ((p + 1 : ℕ) : ENat) ≤ J.level v := by
    intro v hvR
    rw [Justification.le_level_iff]
    intro u hu_par
    obtain ⟨hreach, hu_unj⟩ := (J.mem_reachableParams_iff v u).mp hu_par
    have hu_not_SG : u ∉ V_SG := by
      intro huS
      have h1 : (p : ENat) ≤ J.level v := hvR.2
      have h2 : J.level v ≤ (PG.priority u : ENat) :=
        Justification.level_le_of_mem_reachableParams hu_par
      have hp_eq : PG.priority u = p :=
        le_antisymm (hinv.max_prio u huS) (Nat.cast_le.mp (le_trans h1 h2))
      exact (Justification.isUnjustified_iff J u).mp hu_unj (hall_top u huS hp_eq)
    have := hinv.outside_level_gt u hu_not_SG
    rwa [Justification.level_of_isUnjustified hu_unj] at this
  have hl_ge1 : ((p + 1 : ℕ) : ENat) ≤ l := by
    simp only [l, le_iInf_iff]
    exact hR_ge1
  refine ⟨fun _ h ↦ h.1, ?_, ?_, lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self p)) hl_ge1,
    ?_, ?_⟩
  · obtain ⟨v, hvS, hpv⟩ := hinv.attains_max
    exact ⟨v, hvS, hpv ▸ hinv.safe.priority_le_level v⟩
  · intro v hvS hpv
    exact ⟨hvS, hpv ▸ hinv.safe.priority_le_level v⟩
  · intro v hvR
    exact ⟨hR_just v hvR, hR_hyp v hvR, iInf₂_le v hvR⟩
  · intro v hvR w hadj
    have hHw : J.hyp w = Player.ofPriority p :=
      (hinv.safe.winning.weaklyWinning.hyp_eq_of_adj hadj).symm.trans (hR_hyp v hvR)
    have hlw : l ≤ J.level w := le_trans (iInf₂_le v hvR) (Justification.level_le_of_adj hadj)
    by_cases hwS : w ∈ V_SG
    · exact Or.inl ⟨hwS, le_trans (Nat.cast_le.mpr (Nat.le_succ p)) (le_trans hl_ge1 hlw)⟩
    · exact Or.inr ⟨hwS, hHw, hlw⟩

/-- Repaired Algorithm 3 (`promote(V_SG, p, J)`): returns a safe justification `J'`, a nonempty
justified region `R ⊆ V_SG`, and promotion level `l > p` such that every `v ∈ R` is justified
with `J'.level v ≥ l`, all nodes outside `V_SG` are untouched, and `J' = J ∨ J.sizeLt J'`. -/
noncomputable def promote [Fintype V] (PG : ParityGame V) :
    (p : ℕ) → (V_SG : Set V) → (J : Justification PG) → PromoteInv PG V_SG p J →
    { res : Justification PG × Set V × ENat //
      res.1.Safe ∧
      res.2.1 ⊆ V_SG ∧
      res.2.1.Nonempty ∧
      (p : ENat) < res.2.2 ∧
      (∀ v ∈ res.2.1, res.1.IsJustified v ∧ res.2.2 ≤ res.1.level v) ∧
      AgreesOutside V_SG J res.1 ∧
      (res.1 = J ∨ J.sizeLt res.1) } := by
  classical
  refine WellFounded.fix (C := fun p ↦ (V_SG : Set V) → (J : Justification PG) →
      PromoteInv PG V_SG p J →
      { res : Justification PG × Set V × ENat //
        res.1.Safe ∧ res.2.1 ⊆ V_SG ∧ res.2.1.Nonempty ∧ (p : ENat) < res.2.2 ∧
        (∀ v ∈ res.2.1, res.1.IsJustified v ∧ res.2.2 ≤ res.1.level v) ∧
        AgreesOutside V_SG J res.1 ∧ (res.1 = J ∨ J.sizeLt res.1) })
    Nat.lt_wfRel.wf fun p recP V_SG J hinv ↦ ?_
  let CLoop : Justification PG → Type u := fun J ↦
    PromoteInv PG V_SG p J →
    { res : Justification PG × Set V × ENat //
      res.1.Safe ∧ res.2.1 ⊆ V_SG ∧ res.2.1.Nonempty ∧ (p : ENat) < res.2.2 ∧
      (∀ v ∈ res.2.1, res.1.IsJustified v ∧ res.2.2 ≤ res.1.level v) ∧
      AgreesOutside V_SG J res.1 ∧ (res.1 = J ∨ J.sizeLt res.1) }
  exact WellFounded.fix (C := CLoop) (Justification.wf_sizeGt PG)
    (fun J loopJ hinv ↦
      let step1 := promoteAttractAlpha PG V_SG p J hinv
      let J₁ := step1.1
      have hinv₁ : PromoteInv PG V_SG p J₁ := step1.2.1
      have hagree₁ : AgreesOutside V_SG J J₁ := step1.2.2.1
      have hord₁ : J₁ = J ∨ J.sizeLt J₁ := step1.2.2.2.1
      have hno_alpha := step1.2.2.2.2
      if hex_opp : ∃ v ∈ V_SG, ∃ dj : Set V,
          J₁.Executable v dj ∧ PG.WinsBy J₁.hyp (Player.ofPriority p).opponent v dj ∧
          ((p + 1 : ℕ) : ENat) ≤ J₁.djLevel dj then
        let v := hex_opp.choose
        have hvS : v ∈ V_SG := hex_opp.choose_spec.1
        let dj := hex_opp.choose_spec.2.choose
        have hEx : J₁.Executable v dj := hex_opp.choose_spec.2.choose_spec.1
        have hlev := hex_opp.choose_spec.2.choose_spec.2.2
        let J₂ := Justification.justify hEx
        have hreach_in : J₁.hyp v ≠ hEx.winner → ∀ w : V, J₁.Reaches w v → w ∈ V_SG := by
          intro hne w hw
          by_contra hw_out
          have h1 := hinv₁.outside_level_gt w hw_out
          have h2 : J₁.level w ≤ (PG.priority v : ENat) := by
            rw [← Justification.level_of_isUnjustified (hEx.isUnjustified_of_hyp_ne hne)]
            exact Justification.level_le_of_reaches hw
          exact not_lt_of_ge (le_trans h1 h2)
            (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hinv₁.max_prio v hvS)))
        have hagree₂ : AgreesOutside V_SG J₁ J₂ := justify_agreesOutside hEx hvS hreach_in
        have hv_lev₂ : ((p + 1 : ℕ) : ENat) ≤ J₂.level v := by
          have hjl := justify_level_ge hEx
          by_cases hHv : J₁.hyp v = hEx.winner
          · exact le_trans hlev (hjl.1 hHv).2
          · rw [(hjl.2 hHv).2.2]; exact hlev
        have hv_just₂ : J₂.IsJustified v := (justify_isJustified_and_hyp hEx).1
        have hlt_J₁_J₂ : J₁.sizeLt J₂ := Justification.justify_sizeLt hEx
        ⟨(J₂, {v}, J₂.level v), Justification.justify_safe hEx,
          Set.singleton_subset_iff.mpr hvS, Set.singleton_nonempty v,
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self p)) hv_lev₂,
          fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]; exact ⟨hv_just₂, le_rfl⟩,
          agreesOutside_trans hagree₁ hagree₂,
          Or.inr (by
            rcases hord₁ with heq | hlt1
            · rw [← heq]; exact hlt_J₁_J₂
            · exact Justification.sizeLt_trans hlt1 hlt_J₁_J₂)⟩
      else if hex_hi : ∃ v ∈ V_SG,
          J₁.hyp v = (Player.ofPriority p).opponent ∧ ((p + 1 : ℕ) : ENat) ≤ J₁.level v then
        let R_opp : Set V :=
          { v ∈ V_SG | J₁.hyp v = (Player.ofPriority p).opponent ∧
            ((p + 1 : ℕ) : ENat) ≤ J₁.level v }
        let l : ENat := ⨅ v ∈ R_opp, J₁.level v
        have hl_ge1 : ((p + 1 : ℕ) : ENat) ≤ l := by
          simp only [l, le_iInf_iff]
          exact fun _ hv ↦ hv.2.2
        ⟨(J₁, R_opp, l), hinv₁.safe, fun _ h ↦ h.1, hex_hi,
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self p)) hl_ge1,
          fun v hvR ↦ ⟨by
            by_contra hnj
            have hunj : J₁.IsUnjustified v := (Justification.isUnjustified_iff J₁ v).mpr hnj
            have h1 := hvR.2.2
            rw [Justification.level_of_isUnjustified hunj] at h1
            exact not_lt_of_ge h1 (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hinv₁.max_prio v hvR.1))),
            iInf₂_le v hvR⟩,
          hagree₁, hord₁⟩
      else
        let R_p : Set V := { v ∈ V_SG | (p : ENat) ≤ J₁.level v }
        if hall_top : ∀ v ∈ V_SG, PG.priority v = p → J₁.IsJustified v then
          let l : ENat := ⨅ v ∈ R_p, J₁.level v
          have hclosed := promote_closed_region_spec hinv₁
            (fun v hvS hH hlev ↦ hex_hi ⟨v, hvS, hH, hlev⟩) hall_top
          ⟨(J₁, R_p, l), hinv₁.safe, hclosed.subset, hclosed.nonempty, hclosed.level_gt,
            fun v hvR ↦ ⟨(hclosed.nodes_spec v hvR).1, (hclosed.nodes_spec v hvR).2.2⟩,
            hagree₁, hord₁⟩
        else
          let V_SSG : Set V := V_SG \ R_p
          have hssg_ne : V_SSG.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            push Not at hall_top
            obtain ⟨v₀, hv₀S, hpv₀, hv₀_nj⟩ := hall_top
            have hv₀_unj : J₁.IsUnjustified v₀ :=
              (Justification.isUnjustified_iff J₁ v₀).mpr hv₀_nj
            have hmin : ∀ u : V, J₁.IsUnjustified u → PG.priority v₀ ≤ PG.priority u := by
              intro u hu_unj
              rw [hpv₀]
              by_cases huS : u ∈ V_SG
              · have hu_in_R : u ∈ R_p := by
                  by_contra hnotR
                  have : u ∈ V_SSG := ⟨huS, hnotR⟩
                  rw [hemp] at this; exact this
                have hlev := hu_in_R.2
                rw [Justification.level_of_isUnjustified hu_unj] at hlev
                exact Nat.cast_le.mp hlev
              · have hlev := hinv₁.outside_level_gt u huS
                rw [Justification.level_of_isUnjustified hu_unj] at hlev
                exact le_trans (Nat.le_succ p) (Nat.cast_le.mp hlev)
            obtain ⟨dj, hEx⟩ := hinv₁.safe.exists_executable_of_min_priority hv₀_unj hmin
            rcases Player.eq_or_eq_opponent (Player.ofPriority p) hEx.winner with hα | hα_opp
            · have hwins : PG.WinsBy J₁.hyp (Player.ofPriority p) v₀ dj := hα ▸ hEx.winsBy
              have hlev : (p : ENat) ≤ J₁.djLevel dj := by
                have := hEx.le_djLevel_of_unjustified hv₀_unj
                rwa [Justification.level_of_isUnjustified hv₀_unj, hpv₀] at this
              exact hno_alpha v₀ hv₀S (Or.inl hv₀_unj) dj hwins hlev
            · have hwins : PG.WinsBy J₁.hyp (Player.ofPriority p).opponent v₀ dj :=
                hα_opp ▸ hEx.winsBy
              have hne_hyp : J₁.hyp v₀ ≠ hEx.winner := by
                rw [hinv₁.safe.unjustified_hyp v₀ hv₀_unj, PG.defaultHyp_eq, hpv₀, hα_opp]
                exact Player.ne_opponent (Player.ofPriority p)
              have hgt := hEx.priority_lt_djLevel_of_hyp_ne hne_hyp
              rw [hpv₀] at hgt
              have hge1 : ((p + 1 : ℕ) : ENat) ≤ J₁.djLevel dj := by
                cases hdl : J₁.djLevel dj with
                | top => exact le_top
                | coe q =>
                  rw [hdl] at hgt
                  exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
              exact hex_opp ⟨v₀, hv₀S, dj, hEx, hwins, hge1⟩
          let mp := maxPrioOn PG V_SSG hssg_ne
          have hp'_lt : mp.1 < p := by
            obtain ⟨v, ⟨hvS, hv_notR⟩, hpv⟩ := mp.2.1
            rw [← hpv]
            refine lt_of_le_of_ne (hinv₁.max_prio v hvS) ?_
            intro heq
            exact hv_notR ⟨hvS, heq ▸ hinv₁.safe.priority_le_level v⟩
          have hsub : V_SSG ⊆ V_SG := Set.sdiff_subset
          have hinv_ssg : PromoteInv PG V_SSG mp.1 J₁ := by
            refine ⟨hinv₁.safe, mp.2.1, mp.2.2, ?_⟩
            intro u hu_not
            have hp_ge : ((mp.1 + 1 : ℕ) : ENat) ≤ (p : ENat) :=
              Nat.cast_le.mpr (Nat.succ_le_of_lt hp'_lt)
            by_cases huS : u ∈ V_SG
            · have huR : u ∈ R_p := by
                by_contra hnotR
                exact hu_not ⟨huS, hnotR⟩
              exact le_trans hp_ge huR.2
            · exact le_trans hp_ge
                (le_trans (Nat.cast_le.mpr (Nat.le_succ p)) (hinv₁.outside_level_gt u huS))
          let recRes := recP mp.1 hp'_lt V_SSG J₁ hinv_ssg
          have hs₂ : recRes.1.1.Safe := recRes.2.1
          have hR'_sub : recRes.1.2.1 ⊆ V_SSG := recRes.2.2.1
          have hR'_ne : recRes.1.2.1.Nonempty := recRes.2.2.2.1
          have hl_gt_p' : (mp.1 : ENat) < recRes.1.2.2 := recRes.2.2.2.2.1
          have hR'_spec := recRes.2.2.2.2.2.1
          have hagree₂_ssg : AgreesOutside V_SSG J₁ recRes.1.1 := recRes.2.2.2.2.2.2.1
          have hagree₂ : AgreesOutside V_SG J₁ recRes.1.1 := agreesOutside_mono hsub hagree₂_ssg
          have hord₂ : recRes.1.1 = J₁ ∨ J₁.sizeLt recRes.1.1 := recRes.2.2.2.2.2.2.2
          if hl_gt : (p : ENat) < recRes.1.2.2 then
            ⟨(recRes.1.1, recRes.1.2.1, recRes.1.2.2), hs₂, hR'_sub.trans hsub, hR'_ne, hl_gt,
              hR'_spec, agreesOutside_trans hagree₁ hagree₂,
              by
                rcases hord₁ with heq1 | hlt1
                · rcases hord₂ with heq2 | hlt2
                  · exact Or.inl (heq2.trans heq1)
                  · exact Or.inr (heq1 ▸ hlt2)
                · rcases hord₂ with heq2 | hlt2
                  · exact Or.inr (heq2.symm ▸ hlt1)
                  · exact Or.inr (Justification.sizeLt_trans hlt1 hlt2)⟩
          else
            have hlt_J₁_J₂ : J₁.sizeLt recRes.1.1 := by
              rcases hord₂ with heq | hlt
              · exfalso
                obtain ⟨v, hvR'⟩ := hR'_ne
                have hv_ssg : v ∈ V_SSG := hR'_sub hvR'
                have hv_ge_p : (p : ENat) ≤ recRes.1.1.level v := by
                  rw [Justification.le_level_iff]
                  intro u hu_par
                  obtain ⟨_, hu_unj⟩ := (recRes.1.1.mem_reachableParams_iff v u).mp hu_par
                  have hu_gt_p' : (mp.1 : ENat) < (PG.priority u : ENat) :=
                    lt_of_lt_of_le hl_gt_p' (le_trans (hR'_spec v hvR').2
                      (Justification.level_le_of_mem_reachableParams hu_par))
                  have hu_not_ssg : u ∉ V_SSG := fun hu_in ↦
                    not_lt_of_ge (mp.2.2 u hu_in) (Nat.cast_lt.mp hu_gt_p')
                  have hu_unj₁ : J₁.IsUnjustified u := by
                    rw [Justification.isUnjustified_iff]
                    intro hj
                    exact (Justification.isUnjustified_iff recRes.1.1 u).mp hu_unj
                      ((agreesOutside_isJustified_iff hagree₂_ssg hu_not_ssg).mpr hj)
                  by_cases huS : u ∈ V_SG
                  · have huR : u ∈ R_p := by
                      by_contra hnotR
                      exact hu_not_ssg ⟨huS, hnotR⟩
                    have hlev := huR.2
                    rwa [Justification.level_of_isUnjustified hu_unj₁] at hlev
                  · have hlev := hinv₁.outside_level_gt u huS
                    rw [Justification.level_of_isUnjustified hu_unj₁] at hlev
                    exact le_trans (Nat.cast_le.mpr (Nat.le_succ p)) hlev
                rw [heq] at hv_ge_p
                exact hv_ssg.2 ⟨hv_ssg.1, hv_ge_p⟩
              · exact hlt
            have hlt_J_J₂ : J.sizeLt recRes.1.1 := by
              rcases hord₁ with heq | hlt1
              · rw [← heq]; exact hlt_J₁_J₂
              · exact Justification.sizeLt_trans hlt1 hlt_J₁_J₂
            have hinv₂ : PromoteInv PG V_SG p recRes.1.1 := by
              refine ⟨hs₂, hinv₁.attains_max, hinv₁.max_prio, ?_⟩
              intro u hu
              have hno_reach : ∀ x : V, J₁.Reaches u x → x ∉ V_SSG := by
                intro x hux hx_ssg
                have h1 := hinv₁.outside_level_gt u hu
                have h2 : J₁.level u ≤ J₁.level x := Justification.level_le_of_reaches hux
                have h3 : J₁.level x < (p : ENat) :=
                  lt_of_not_ge fun hge ↦ hx_ssg.2 ⟨hx_ssg.1, hge⟩
                exact not_lt_of_ge (le_trans (Nat.cast_le.mpr (Nat.le_succ p)) (le_trans h1 h2)) h3
              rw [agreesOutside_level_eq hagree₂_ssg hno_reach]
              exact hinv₁.outside_level_gt u hu
            let nextRes := loopJ recRes.1.1 hlt_J_J₂ hinv₂
            ⟨nextRes.1, nextRes.2.1, nextRes.2.2.1, nextRes.2.2.2.1, nextRes.2.2.2.2.1,
              nextRes.2.2.2.2.2.1,
              agreesOutside_trans hagree₁
                (agreesOutside_trans hagree₂ nextRes.2.2.2.2.2.2.1),
              Or.inr (by
                rcases nextRes.2.2.2.2.2.2.2 with heq | hlt3
                · rw [heq]; exact hlt_J_J₂
                · exact Justification.sizeLt_trans hlt_J_J₂ hlt3)⟩)
    J hinv

/-- Inner loop at line 787–789 of Algorithm 3: attract all nodes in `V_SG` justifiable with
`jl(dj) = +∞`. -/
private noncomputable def promoteAttractTop [Fintype V] (PG : ParityGame V)
    (V_SG : Set V) (J : Justification PG) (hs : J.Safe) :
    { J' : Justification PG // J'.Safe ∧ (J' = J ∨ J.sizeLt J') } := by
  classical
  let C : Justification PG → Type u := fun J ↦
    J.Safe → { J' : Justification PG // J'.Safe ∧ (J' = J ∨ J.sizeLt J') }
  exact WellFounded.fix (C := C) (Justification.wf_sizeGt PG)
    (fun J ih hs ↦
      if hex : ∃ v ∈ V_SG, ∃ dj : Set V, J.Executable v dj ∧ J.djLevel dj = ⊤ then
        let v := hex.choose
        let dj := hex.choose_spec.2.choose
        have hEx : J.Executable v dj := hex.choose_spec.2.choose_spec.1
        let J₁ := Justification.justify hEx
        have hlt : J.sizeLt J₁ := Justification.justify_sizeLt hEx
        let res := ih J₁ hlt (Justification.justify_safe hEx)
        ⟨res.1, res.2.1, Or.inr (by
          rcases res.2.2 with heq | hlt2
          · rw [heq]; exact hlt
          · exact Justification.sizeLt_trans hlt hlt2)⟩
      else
        ⟨J, hs, Or.inl rfl⟩)
    J hs

/-- Repaired Algorithm 3 (`alg:Mmprom`, lines 781–790): outer loop removing `R_{+∞}`, calling
`promote` on `V \ R_{+∞}`, and attracting nodes to `+∞` until all nodes are justified. -/
noncomputable def promoteSolve [Fintype V] (PG : ParityGame V) :
    { J : Justification PG // J.Safe ∧ ∀ v : V, J.IsJustified v } := by
  classical
  let C : Justification PG → Type u := fun J ↦
    J.Safe → { J' : Justification PG // J'.Safe ∧ ∀ v : V, J'.IsJustified v }
  exact WellFounded.fix (C := C) (Justification.wf_sizeGt PG)
    (fun J ih hs ↦
      if hun : ∃ v : V, J.IsUnjustified v then
        let V_SG : Set V := { v : V | J.level v ≠ ⊤ }
        have hsg_ne : V_SG.Nonempty := by
          obtain ⟨v, hv_unj⟩ := hun
          refine ⟨v, ?_⟩
          rw [Set.mem_ofPred_eq, Justification.level_of_isUnjustified hv_unj]
          exact ENat.natCast_ne_top _
        let mp := maxPrioOn PG V_SG hsg_ne
        have hinv : PromoteInv PG V_SG mp.1 J :=
          ⟨hs, mp.2.1, mp.2.2, fun u hu ↦ by
            have htop : J.level u = ⊤ := by
              by_contra hne
              exact hu hne
            rw [htop]
            exact le_top⟩
        let promRes := promote PG mp.1 V_SG J hinv
        have hs₁ : promRes.1.1.Safe := promRes.2.1
        have hR'_sub : promRes.1.2.1 ⊆ V_SG := promRes.2.2.1
        have hR'_ne : promRes.1.2.1.Nonempty := promRes.2.2.2.1
        have hl_gt_p : (mp.1 : ENat) < promRes.1.2.2 := promRes.2.2.2.2.1
        have hR'_spec := promRes.2.2.2.2.2.1
        have hagree₁ : AgreesOutside V_SG J promRes.1.1 := promRes.2.2.2.2.2.2.1
        have hord₁ : promRes.1.1 = J ∨ J.sizeLt promRes.1.1 := promRes.2.2.2.2.2.2.2
        have hlt_J_J₁ : J.sizeLt promRes.1.1 := by
          rcases hord₁ with heq | hlt
          · exfalso
            obtain ⟨v, hvR'⟩ := hR'_ne
            have hv_top : promRes.1.1.level v = ⊤ := by
              rw [eq_top_iff, Justification.le_level_iff]
              intro u hu_par
              exfalso
              obtain ⟨_, hu_unj⟩ := (promRes.1.1.mem_reachableParams_iff v u).mp hu_par
              have hu_gt_p : (mp.1 : ENat) < (PG.priority u : ENat) :=
                lt_of_lt_of_le hl_gt_p (le_trans (hR'_spec v hvR').2
                  (Justification.level_le_of_mem_reachableParams hu_par))
              have hu_not_SG : u ∉ V_SG := fun hu_in ↦
                not_lt_of_ge (mp.2.2 u hu_in) (Nat.cast_lt.mp hu_gt_p)
              have hu_top_J : J.level u = ⊤ := by
                by_contra hne; exact hu_not_SG hne
              have hu_just_J : J.IsJustified u := by
                by_contra hnj
                have hunj := (Justification.isUnjustified_iff J u).mpr hnj
                rw [Justification.level_of_isUnjustified hunj] at hu_top_J
                exact ENat.natCast_ne_top _ hu_top_J
              exact (Justification.isUnjustified_iff promRes.1.1 u).mp hu_unj
                ((agreesOutside_isJustified_iff hagree₁ hu_not_SG).mpr hu_just_J)
            rw [heq] at hv_top
            exact hR'_sub hvR' hv_top
          · exact hlt
        let topRes := promoteAttractTop PG V_SG promRes.1.1 hs₁
        have hlt_J_J₂ : J.sizeLt topRes.1 := by
          rcases topRes.2.2 with heq | hlt2
          · rw [heq]; exact hlt_J_J₁
          · exact Justification.sizeLt_trans hlt_J_J₁ hlt2
        ih topRes.1 hlt_J_J₂ topRes.2.1
      else
        ⟨J, hs, fun v ↦ by
          by_contra hnj
          exact hun ⟨v, (Justification.isUnjustified_iff J v).mpr hnj⟩⟩)
    (Justification.emptySafe PG) (Justification.emptySafe_safe PG)

/-- Correctness and termination of repaired Algorithm 3 (`alg:Mmprom`): `promoteSolve PG` returns
a safe justification with all nodes justified, solving `PG`. -/
theorem promoteSolve_solves [Fintype V] (PG : ParityGame V) :
    let res := promoteSolve PG
    res.1.Safe ∧ (∀ v : V, res.1.IsJustified v) ∧
      PG.IsSolution res.1.hyp
        (res.1.inducedStrategy res.2.1.winning.weaklyWinning .even)
        (res.1.inducedStrategy res.2.1.winning.weaklyWinning .odd) := by
  set res := promoteSolve PG
  exact ⟨res.2.1, res.2.2, res.2.1.winning.solves_game res.2.2⟩

end Papers.arxiv_2102_01440
