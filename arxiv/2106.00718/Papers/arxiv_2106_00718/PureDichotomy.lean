module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.PureDichotomyBase
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pure Nash Equilibria in Directed Public Goods Games — NP-Completeness Dichotomy

Completes Section 3 of *Public Goods Games in Directed Networks*
(`arXiv:2106.00718`) by proving the master gadget equivalence for `cnfToPureNEGraphRaw`, the
four CNF reductions (`EUThreeSAT`, `NAEEUThreeSAT`, `PositiveOneInExactThreeSAT`, and the
2-in-3SAT variant), and the full NP-completeness dichotomy under standard Lean axioms.

## Main results

* `Papers.arxiv_2106_00718.hasPureNash_cnfToPureNEGraphRaw_iff`: exact equivalence between
  pure Nash equilibria of the compiled gadget network and clause-count satisfaction of `φ`.
* `maxPublicGoodsPureNELang_npComplete`: **Theorem 3.1**: deciding pure Nash equilibrium
  existence under max utility is
  NP-complete.
* `Papers.arxiv_2106_00718.generalPublicGoodsPureNELang_npHard`,
  `generalPublicGoodsPureNELang_npComplete`: **Theorem 3.4**: every non-flat, non-steep,
  non-alternating no-tie utility makes the
  pure Nash equilibrium problem NP-hard (and NP-complete whenever its step predicate is in `P`).
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Local decidability instance for `G.toDigraph.Adj` in `PureDichotomy`. -/
local instance instDecidableRelGraphToDigraph' (G : Graph) : DecidableRel G.toDigraph.Adj :=
  graphDigraphDec G

private theorem mem_distinctVars_of_mem_clause {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ)
    {l : Literal ℕ} (hl : l ∈ c) : l.1 ∈ φ.distinctVars := by
  have hmem : l.1 ∈ φ.vars := by
    rw [CNF.vars]
    exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
  exact CNF.mem_distinctVars.mpr hmem

/-- **Master equivalence lemma** for the unified gadget construction: for any exact-3
distinct-variable CNF `φ`, `cnfToPureNEGraphRaw k clauseOffset flipLit φ` admits a pure Nash
equilibrium iff there is a Boolean assignment `σ` making
`X (clauseOffset + count + 1) < X (clauseOffset + count) + p` on every clause. -/
theorem hasPureNash_cnfToPureNEGraphRaw_iff {X : ℕ → ℝ} {p : ℝ} (hnt : NoTies X p)
    {k clauseOffset : ℕ} (hco : clauseOffset ≤ k)
    (hb0 : X 0 + p < X 1) (hbk : X k + p < X (k + 1)) (hbk1 : X (k + 2) < X (k + 1) + p)
    (flipLit : Bool) {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    @HasPureNash _ _ _ (cnfToPureNEGraphRaw k clauseOffset flipLit φ).toDigraph
        (graphDigraphDec (cnfToPureNEGraphRaw k clauseOffset flipLit φ)) X p ↔
      ∃ σ : ℕ → Bool, ∀ c ∈ φ,
        X (clauseOffset + c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)) + 1) <
          X (clauseOffset + c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit))) + p := by
  let G := cnfToPureNEGraphRaw k clauseOffset flipLit φ
  have hvSrc : ∀ r < k, vSrc r ∈ G.vertices := fun r hr ↦
    mem_cnfToPureNEGraphRaw_vertices_iff.mpr (Or.inl ⟨r, hr, rfl⟩)
  have hvPos : ∀ v ∈ φ.distinctVars, vPos v ∈ G.vertices := fun v hv ↦
    mem_cnfToPureNEGraphRaw_vertices_iff.mpr (Or.inr (Or.inl ⟨v, hv, Or.inl rfl⟩))
  have hvNeg : ∀ v ∈ φ.distinctVars, vNeg v ∈ G.vertices := fun v hv ↦
    mem_cnfToPureNEGraphRaw_vertices_iff.mpr (Or.inr (Or.inl ⟨v, hv, Or.inr rfl⟩))
  have hvC : ∀ pr ∈ φ.zipIdx, ∀ slot < 5, vC pr.2 slot ∈ G.vertices :=
    fun pr hpr slot hslot ↦
      mem_cnfToPureNEGraphRaw_vertices_iff.mpr
        (Or.inr (Or.inr ⟨pr, hpr, vC_mem_clauseVertices hslot⟩))
  have hedge_iff : ∀ u w : ℕ, (u, w) ∈ G.edges ↔
      (∃ v ∈ φ.distinctVars,
        (u = vPos v ∧ w = vNeg v) ∨ (u = vNeg v ∧ w = vPos v) ∨
        (w = vPos v ∧ ∃ r < k, u = vSrc r) ∨ (w = vNeg v ∧ ∃ r < k, u = vSrc r)) ∨
      (∃ pr ∈ φ.zipIdx,
        (w = vC pr.2 0 ∧ ∃ l ∈ pr.1, u = litNode flipLit l) ∨
        (u = vC pr.2 0 ∧ w = vC pr.2 1) ∨
        (u = vC pr.2 1 ∧ w = vC pr.2 2) ∨
        (u = vC pr.2 2 ∧ w = vC pr.2 3) ∨
        (u = vC pr.2 3 ∧ w = vC pr.2 4) ∨
        (u = vC pr.2 4 ∧ w = vC pr.2 2) ∨
        (w = vC pr.2 0 ∧ ∃ r < clauseOffset, u = vSrc r) ∨
        (w = vC pr.2 1 ∧ ∃ r < k, u = vSrc r) ∨
        (w = vC pr.2 2 ∧ ∃ r < k, u = vSrc r) ∨
        (w = vC pr.2 3 ∧ ∃ r < k, u = vSrc r) ∨
        (w = vC pr.2 4 ∧ ∃ r < k, u = vSrc r)) :=
    fun _ _ ↦ mem_cnfToPureNEGraphRaw_edges_iff
  have hzip_uniq : ∀ {p₁ p₂ : Clause ℕ × ℕ}, p₁ ∈ φ.zipIdx → p₂ ∈ φ.zipIdx →
      p₁.2 = p₂.2 → p₁ = p₂ := by
    intro p₁ p₂ h₁ h₂ heq
    rw [List.mem_zipIdx_iff_getElem?] at h₁ h₂
    rcases p₁ with ⟨c₁, i₁⟩; rcases p₂ with ⟨c₂, i₂⟩
    dsimp only at heq; subst heq
    have : some c₁ = some c₂ := h₁.symm.trans h₂
    exact Prod.ext (Option.some.inj this) rfl
  -- Helper: counting in-neighbors for nodes receiving k sources + 1 main predecessor
  have hcnt_src_plus_one : ∀ (s : {x // x ∈ G.vertices} → Bool)
      (u w : ℕ) (hu : u ∈ G.vertices) (hw : w ∈ G.vertices),
      u ≠ w → u % 4 ≠ 0 → w % 4 ≠ 0 →
      (∀ z, (z, w) ∈ G.edges ↔ z = u ∨ ∃ r < k, z = vSrc r) →
      inNeighborCount G.toDigraph s ⟨w, hw⟩ =
        ((Finset.range k).filter fun r ↦
          if hr : r < k then s ⟨vSrc r, hvSrc r hr⟩ = true else false).card +
        (if s ⟨u, hu⟩ then 1 else 0) := by
    intro s u w hu hw hne hu0 hw0 hpred
    let S0 : Finset ℕ := ((Finset.range k).filter fun r ↦
      if hr : r < k then s ⟨vSrc r, hvSrc r hr⟩ = true else false).image vSrc
    have hcard0 : S0.card = ((Finset.range k).filter fun r ↦
        if hr : r < k then s ⟨vSrc r, hvSrc r hr⟩ = true else false).card :=
      Finset.card_image_of_injective _ (fun a b hab ↦ vSrc_inj hab)
    have huNot : u ∉ S0 := by
      simp only [S0, Finset.mem_image, Finset.mem_filter, Finset.mem_range, not_exists, not_and]
      intro r _ hru; exact hu0 (hru ▸ vSrc_mod r)
    by_cases hsu : s ⟨u, hu⟩ = true
    · rw [inNeighborCount_eq_card_nat (S := insert u S0)]
      · rw [Finset.card_insert_of_notMem huNot, hcard0, hsu]; simp
      · intro z
        simp only [Finset.mem_insert, S0, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨r, ⟨hr, hsr⟩, rfl⟩)
          · exact ⟨hu, hne, (hpred z).mpr (Or.inl rfl), hsu⟩
          · simp only [hr, dite_true] at hsr
            exact ⟨hvSrc r hr, fun heq ↦ hw0 (heq ▸ vSrc_mod r),
              (hpred _).mpr (Or.inr ⟨r, hr, rfl⟩), hsr⟩
        · rintro ⟨_, _, hedge, hsz⟩
          rcases (hpred z).mp hedge with rfl | ⟨r, hr, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨r, ⟨hr, by simpa [hr] using hsz⟩, rfl⟩
    · rw [inNeighborCount_eq_card_nat (S := S0)]
      · rw [hcard0]; simp [hsu]
      · intro z
        simp only [S0, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨r, ⟨hr, hsr⟩, rfl⟩
          simp only [hr, dite_true] at hsr
          exact ⟨hvSrc r hr, fun heq ↦ hw0 (heq ▸ vSrc_mod r),
            (hpred _).mpr (Or.inr ⟨r, hr, rfl⟩), hsr⟩
        · rintro ⟨_, _, hedge, hsz⟩
          rcases (hpred z).mp hedge with rfl | ⟨r, hr, rfl⟩
          · exact absurd hsz hsu
          · exact ⟨r, ⟨hr, by simpa [hr] using hsz⟩, rfl⟩
  -- Helper: incoming edges for each node class
  have hin_src : ∀ r < k, ∀ z, ¬ (z, vSrc r) ∈ G.edges := by
    intro r _ z hz
    rw [hedge_iff] at hz
    rcases hz with ⟨_, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ |
        ⟨_, _, (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ <;>
      · have hm := congrArg (· % 4) h
        first
        | rw [vSrc_mod, vPos_mod] at hm
        | rw [vSrc_mod, vNeg_mod] at hm
        | rw [vSrc_mod, vC_mod] at hm
        omega
  have hin_pos : ∀ v ∈ φ.distinctVars, ∀ z,
      (z, vPos v) ∈ G.edges ↔ z = vNeg v ∨ ∃ r < k, z = vSrc r := by
    intro v hv z
    rw [hedge_iff]
    constructor
    · rintro (⟨v', _, (⟨_, h⟩ | ⟨rfl, h⟩ | ⟨h, r, hr, rfl⟩ | ⟨h, _⟩)⟩ |
          ⟨_, _, (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩)
      · have hm := congrArg (· % 4) h; rw [vPos_mod, vNeg_mod] at hm; omega
      · exact Or.inl (congrArg vNeg (vPos_inj h).symm)
      · exact Or.inr ⟨r, hr, rfl⟩
      · have hm := congrArg (· % 4) h; rw [vPos_mod, vNeg_mod] at hm; omega
      all_goals
        have hm := congrArg (· % 4) h; rw [vPos_mod, vC_mod] at hm; omega
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl ⟨v, hv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inl ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨rfl, r, hr, rfl⟩))⟩
  have hin_neg : ∀ v ∈ φ.distinctVars, ∀ z,
      (z, vNeg v) ∈ G.edges ↔ z = vPos v ∨ ∃ r < k, z = vSrc r := by
    intro v hv z
    rw [hedge_iff]
    constructor
    · rintro (⟨v', _, (⟨rfl, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, r, hr, rfl⟩)⟩ |
          ⟨_, _, (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩)
      · exact Or.inl (congrArg vPos (vNeg_inj h).symm)
      · have hm := congrArg (· % 4) h; rw [vNeg_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vNeg_mod, vPos_mod] at hm; omega
      · exact Or.inr ⟨r, hr, rfl⟩
      all_goals
        have hm := congrArg (· % 4) h; rw [vNeg_mod, vC_mod] at hm; omega
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨v, hv, Or.inr (Or.inr (Or.inr ⟨rfl, r, hr, rfl⟩))⟩
  have hin_c0 : ∀ pr ∈ φ.zipIdx, ∀ z,
      (z, vC pr.2 0) ∈ G.edges ↔ (∃ l ∈ pr.1, z = litNode flipLit l) ∨
        ∃ r < clauseOffset, z = vSrc r := by
    intro pr hpr z
    rw [hedge_iff]
    constructor
    · rintro (⟨_, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ |
          ⟨pr', hpr', (⟨h, l, hl, rfl⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨h, r, hr, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩)
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · have heq := hzip_uniq hpr hpr' (vC_inj (by omega) (by omega) h).1
        subst heq; exact Or.inl ⟨l, hl, rfl⟩
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inr ⟨r, hr, rfl⟩
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
    · rintro (⟨l, hl, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨pr, hpr, Or.inl ⟨rfl, l, hl, rfl⟩⟩
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, r, hr, rfl⟩))))))⟩
  have hin_c1 : ∀ pr ∈ φ.zipIdx, ∀ z,
      (z, vC pr.2 1) ∈ G.edges ↔ z = vC pr.2 0 ∨ ∃ r < k, z = vSrc r := by
    intro pr hpr z; rw [hedge_iff]
    constructor
    · rintro (⟨_, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ |
          ⟨pr', hpr', (⟨h, _⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨h, _⟩ | ⟨h, r, hr, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩)
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inl (congrArg (fun i ↦ vC i 0) (vC_inj (by omega) (by omega) h).1.symm)
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inr ⟨r, hr, rfl⟩
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨rfl, r, hr, rfl⟩)))))))⟩
  have hin_c2 : ∀ pr ∈ φ.zipIdx, ∀ z,
      (z, vC pr.2 2) ∈ G.edges ↔ z = vC pr.2 1 ∨ z = vC pr.2 4 ∨ ∃ r < k, z = vSrc r := by
    intro pr hpr z; rw [hedge_iff]
    constructor
    · rintro (⟨_, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ |
          ⟨pr', hpr', (⟨h, _⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, r, hr, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩)
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inl (congrArg (fun i ↦ vC i 1) (vC_inj (by omega) (by omega) h).1.symm)
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inr (Or.inl (congrArg (fun i ↦ vC i 4) (vC_inj (by omega) (by omega) h).1.symm))
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
    · rintro (rfl | rfl | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨rfl, r, hr, rfl⟩))))))))⟩
  have hin_c3 : ∀ pr ∈ φ.zipIdx, ∀ z,
      (z, vC pr.2 3) ∈ G.edges ↔ z = vC pr.2 2 ∨ ∃ r < k, z = vSrc r := by
    intro pr hpr z; rw [hedge_iff]
    constructor
    · rintro (⟨_, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ |
          ⟨pr', hpr', (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, r, hr, rfl⟩ | ⟨h, _⟩)⟩)
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inl (congrArg (fun i ↦ vC i 2) (vC_inj (by omega) (by omega) h).1.symm)
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inr ⟨r, hr, rfl⟩
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, r, hr, rfl⟩)))))))))⟩
  have hin_c4 : ∀ pr ∈ φ.zipIdx, ∀ z,
      (z, vC pr.2 4) ∈ G.edges ↔ z = vC pr.2 3 ∨ ∃ r < k, z = vSrc r := by
    intro pr hpr z; rw [hedge_iff]
    constructor
    · rintro (⟨_, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ |
          ⟨pr', hpr', (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, r, hr, rfl⟩)⟩)
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vPos_mod] at hm; omega
      · have hm := congrArg (· % 4) h; rw [vC_mod, vNeg_mod] at hm; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inl (congrArg (fun i ↦ vC i 3) (vC_inj (by omega) (by omega) h).1.symm)
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exfalso; have := (vC_inj (by omega) (by omega) h).2; omega
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      · exact Or.inr ⟨pr, hpr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r, hr, rfl⟩)))))))))⟩
  constructor
  -- Forward direction: pure NE → satisfying assignment
  · rintro ⟨s, hs⟩
    rw [isPureNash_iff_of_noTies G.toDigraph hnt] at hs
    have hsSrc : ∀ r (hr : r < k), s ⟨vSrc r, hvSrc r hr⟩ = true := by
      intro r hr
      apply (hs ⟨vSrc r, hvSrc r hr⟩).mpr
      have hcnt : inNeighborCount G.toDigraph s ⟨vSrc r, hvSrc r hr⟩ = 0 := by
        rw [inNeighborCount_eq_card_nat (S := ∅)]
        · simp
        · intro u; simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
          intro _ _ hedge _; exact hin_src r hr u hedge
      rw [hcnt]; exact hb0
    have hsrcCard : ∀ m ≤ k, ((Finset.range m).filter fun r ↦
        if hr : r < k then s ⟨vSrc r, hvSrc r hr⟩ = true else false).card = m := by
      intro m hm
      have heq : (Finset.range m).filter (fun r ↦
          if hr : r < k then s ⟨vSrc r, hvSrc r hr⟩ = true else false) = Finset.range m := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hr; have hrk : r < k := lt_of_lt_of_le hr hm
        simp [hrk, hsSrc r hrk]
      rw [heq, Finset.card_range]
    have hneg_eq : ∀ v (hv : v ∈ φ.distinctVars),
        s ⟨vNeg v, hvNeg v hv⟩ = !s ⟨vPos v, hvPos v hv⟩ := by
      intro v hv
      have hcnt := hcnt_src_plus_one s (vPos v) (vNeg v) (hvPos v hv) (hvNeg v hv)
        (vPos_ne_vNeg v v) (by rw [vPos_mod]; omega) (by rw [vNeg_mod]; omega)
        (hin_neg v hv)
      rw [hsrcCard k le_rfl] at hcnt
      have hsw := hs ⟨vNeg v, hvNeg v hv⟩
      rw [hcnt] at hsw
      cases hsp : s ⟨vPos v, hvPos v hv⟩
      · rw [hsp] at hsw
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hbk, iff_true] at hsw
        simp [hsw]
      · rw [hsp] at hsw
        simp only [↓reduceIte] at hsw
        have hnot : ¬ (X (k + 1) + p < X (k + 1 + 1)) := by linarith
        simp only [hnot, iff_false, Bool.not_eq_true] at hsw
        simp [hsw]
    let σ : ℕ → Bool := fun v ↦ if hv : v ∈ φ.distinctVars then s ⟨vPos v, hvPos v hv⟩ else false
    refine ⟨σ, fun c hc ↦ ?_⟩
    obtain ⟨idx, hpr⟩ : ∃ idx, (c, idx) ∈ φ.zipIdx := by
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨idx, by rw [List.mem_zipIdx_iff_getElem?]; simp [hlt]⟩
    have h4 : s ⟨vC idx 1, hvC _ hpr 1 (by omega)⟩ = !s ⟨vC idx 0, hvC _ hpr 0 (by omega)⟩ := by
      have hcnt := hcnt_src_plus_one s (vC idx 0) (vC idx 1)
        (hvC _ hpr 0 (by omega)) (hvC _ hpr 1 (by omega))
        (vC_ne_of_ne (by omega) (by omega) (by omega)) (by rw [vC_mod]; omega)
        (by rw [vC_mod]; omega) (hin_c1 _ hpr)
      rw [hsrcCard k le_rfl] at hcnt
      have hsw := hs ⟨vC idx 1, hvC _ hpr 1 (by omega)⟩
      rw [hcnt] at hsw
      cases h0 : s ⟨vC idx 0, hvC _ hpr 0 (by omega)⟩
      · rw [h0] at hsw
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hbk, iff_true] at hsw; simp [hsw]
      · rw [h0] at hsw
        simp only [↓reduceIte] at hsw
        have hnot : ¬ (X (k + 1) + p < X (k + 1 + 1)) := by linarith
        simp only [hnot, iff_false, Bool.not_eq_true] at hsw; simp [hsw]
    have h6 : s ⟨vC idx 3, hvC _ hpr 3 (by omega)⟩ = !s ⟨vC idx 2, hvC _ hpr 2 (by omega)⟩ := by
      have hcnt := hcnt_src_plus_one s (vC idx 2) (vC idx 3)
        (hvC _ hpr 2 (by omega)) (hvC _ hpr 3 (by omega))
        (vC_ne_of_ne (by omega) (by omega) (by omega)) (by rw [vC_mod]; omega)
        (by rw [vC_mod]; omega) (hin_c3 _ hpr)
      rw [hsrcCard k le_rfl] at hcnt
      have hsw := hs ⟨vC idx 3, hvC _ hpr 3 (by omega)⟩
      rw [hcnt] at hsw
      cases h2 : s ⟨vC idx 2, hvC _ hpr 2 (by omega)⟩
      · rw [h2] at hsw
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hbk, iff_true] at hsw; simp [hsw]
      · rw [h2] at hsw
        simp only [↓reduceIte] at hsw
        have hnot : ¬ (X (k + 1) + p < X (k + 1 + 1)) := by linarith
        simp only [hnot, iff_false, Bool.not_eq_true] at hsw; simp [hsw]
    have h7 : s ⟨vC idx 4, hvC _ hpr 4 (by omega)⟩ = !s ⟨vC idx 3, hvC _ hpr 3 (by omega)⟩ := by
      have hcnt := hcnt_src_plus_one s (vC idx 3) (vC idx 4)
        (hvC _ hpr 3 (by omega)) (hvC _ hpr 4 (by omega))
        (vC_ne_of_ne (by omega) (by omega) (by omega)) (by rw [vC_mod]; omega)
        (by rw [vC_mod]; omega) (hin_c4 _ hpr)
      rw [hsrcCard k le_rfl] at hcnt
      have hsw := hs ⟨vC idx 4, hvC _ hpr 4 (by omega)⟩
      rw [hcnt] at hsw
      cases h3 : s ⟨vC idx 3, hvC _ hpr 3 (by omega)⟩
      · rw [h3] at hsw
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hbk, iff_true] at hsw; simp [hsw]
      · rw [h3] at hsw
        simp only [↓reduceIte] at hsw
        have hnot : ¬ (X (k + 1) + p < X (k + 1 + 1)) := by linarith
        simp only [hnot, iff_false, Bool.not_eq_true] at hsw; simp [hsw]
    have hc0_false : s ⟨vC idx 0, hvC _ hpr 0 (by omega)⟩ = false := by
      by_contra htrue
      have hc0 : s ⟨vC idx 0, hvC _ hpr 0 (by omega)⟩ = true := Bool.eq_true_of_not_eq_false htrue
      have hc4 : s ⟨vC idx 1, hvC _ hpr 1 (by omega)⟩ = false := by rw [h4, hc0]; rfl
      have hcnt5 : inNeighborCount G.toDigraph s ⟨vC idx 2, hvC _ hpr 2 (by omega)⟩ =
          k + if s ⟨vC idx 4, hvC _ hpr 4 (by omega)⟩ then 1 else 0 := by
        let S0 : Finset ℕ := (Finset.range k).image vSrc
        have hcard0 : S0.card = k := by
          rw [Finset.card_image_of_injective _ (fun a b hab ↦ vSrc_inj hab), Finset.card_range]
        have h7not : vC idx 4 ∉ S0 := by
          simp only [S0, Finset.mem_image, Finset.mem_range, not_exists, not_and]
          intro r _ hr; have hm := congrArg (· % 4) hr; rw [vSrc_mod, vC_mod] at hm; omega
        by_cases h7t : s ⟨vC idx 4, hvC _ hpr 4 (by omega)⟩ = true
        · rw [inNeighborCount_eq_card_nat (S := insert (vC idx 4) S0)]
          · rw [Finset.card_insert_of_notMem h7not, hcard0, h7t]; simp
          · intro z
            simp only [Finset.mem_insert, S0, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro (rfl | ⟨r, hr, rfl⟩)
              · exact ⟨hvC _ hpr 4 (by omega), vC_ne_of_ne (by omega) (by omega) (by omega),
                  (hin_c2 _ hpr _).mpr (Or.inr (Or.inl rfl)), h7t⟩
              · exact ⟨hvSrc r hr,
                  fun heq ↦ by have hm := congrArg (· % 4) heq; rw [vSrc_mod, vC_mod] at hm; omega,
                  (hin_c2 _ hpr _).mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩)), hsSrc r hr⟩
            · rintro ⟨_, _, hedge, hsz⟩
              rcases (hin_c2 _ hpr _).mp hedge with rfl | rfl | ⟨r, hr, rfl⟩
              · exact absurd hsz (by rw [hc4]; decide)
              · exact Or.inl rfl
              · exact Or.inr ⟨r, hr, rfl⟩
        · rw [inNeighborCount_eq_card_nat (S := S0)]
          · rw [hcard0]; simp [h7t]
          · intro z
            simp only [S0, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨r, hr, rfl⟩
              exact ⟨hvSrc r hr,
                fun heq ↦ by have hm := congrArg (· % 4) heq; rw [vSrc_mod, vC_mod] at hm; omega,
                (hin_c2 _ hpr _).mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩)), hsSrc r hr⟩
            · rintro ⟨_, _, hedge, hsz⟩
              rcases (hin_c2 _ hpr _).mp hedge with rfl | rfl | ⟨r, hr, rfl⟩
              · exact absurd hsz (by rw [hc4]; decide)
              · exact absurd hsz h7t
              · exact ⟨r, hr, rfl⟩
      have hs5 := hs ⟨vC idx 2, hvC _ hpr 2 (by omega)⟩
      rw [hcnt5] at hs5
      have h5eq : s ⟨vC idx 2, hvC _ hpr 2 (by omega)⟩ =
          !s ⟨vC idx 4, hvC _ hpr 4 (by omega)⟩ := by
        cases h7v : s ⟨vC idx 4, hvC _ hpr 4 (by omega)⟩
        · rw [h7v] at hs5
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hbk, iff_true] at hs5; simp [hs5]
        · rw [h7v] at hs5
          simp only [↓reduceIte] at hs5
          have hnot : ¬ (X (k + 1) + p < X (k + 1 + 1)) := by linarith
          simp only [hnot, iff_false, Bool.not_eq_true] at hs5; simp [hs5]
      rw [h7, h6, Bool.not_not] at h5eq
      cases h5v : s ⟨vC idx 2, hvC _ hpr 2 (by omega)⟩ <;> simp [h5v] at h5eq
    -- Compute inNeighborCount at node 3 (vC idx 0)
    have hcnt3 : inNeighborCount G.toDigraph s ⟨vC idx 0, hvC _ hpr 0 (by omega)⟩ =
        clauseOffset + c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)) := by
      let Ssrc : Finset ℕ := (Finset.range clauseOffset).image vSrc
      let Slit : Finset ℕ :=
        (c.filter fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)).toFinset.image (litNode flipLit)
      have hdisj : Disjoint Ssrc Slit := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Ssrc, Finset.mem_image, Finset.mem_range] at hz1
        simp only [Slit, Finset.mem_image] at hz2
        rcases hz1 with ⟨r, _, rfl⟩
        rcases hz2 with ⟨l, _, hl⟩
        have hm := congrArg (· % 4) hl
        rcases litNode_mod flipLit l with hm1 | hm2 <;> rw [vSrc_mod] at hm <;> omega
      have hcExact := hφ c hc
      have hnodup_c : c.Nodup := by
        rw [Clause.isExactThreeDistinct_iff] at hcExact
        rcases hcExact with ⟨l₁, l₂, l₃, rfl, h12, h13, h23⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true, not_false_eq_true]
        refine ⟨?_, ?_⟩
        · rintro (h | h) <;> [exact h12 (congrArg Prod.fst h); exact h13 (congrArg Prod.fst h)]
        · intro h; exact h23 (congrArg Prod.fst h)
      have hcard_lit : Slit.card = c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)) := by
        rw [Finset.card_image_of_injOn]
        · rw [List.toFinset_card_of_nodup (hnodup_c.filter _), List.countP_eq_length_filter]
        · intro l₁ hl₁ l₂ hl₂ heq
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hl₁ hl₂
          by_contra hne
          rw [Clause.isExactThreeDistinct_iff] at hcExact
          rcases hcExact with ⟨a₁, a₂, a₃, rfl, h12, h13, h23⟩
          have hfst : l₁.1 ≠ l₂.1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
            rcases hl₁.1 with rfl | rfl | rfl <;> rcases hl₂.1 with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact h12
            · exact h13
            · exact h12.symm
            · exact absurd rfl hne
            · exact h23
            · exact h13.symm
            · exact h23.symm
            · exact absurd rfl hne
          exact litNode_inj_of_fst_ne hfst heq
      have hcard_src : Ssrc.card = clauseOffset := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ vSrc_inj hab), Finset.card_range]
      have hlit_val : ∀ l ∈ c, ∃ hlV : litNode flipLit l ∈ G.vertices,
          s ⟨litNode flipLit l, hlV⟩ = Literal.eval σ (l.1, l.2 != flipLit) := by
        intro l hl
        have hv : l.1 ∈ φ.distinctVars := mem_distinctVars_of_mem_clause hc hl
        cases hpol : (l.2 != flipLit)
        · have hln : litNode flipLit l = vNeg l.1 := litNode_of_bne_false hpol
          refine ⟨hln ▸ hvNeg l.1 hv, ?_⟩
          have hsub : (⟨litNode flipLit l, hln ▸ hvNeg l.1 hv⟩ : {x // x ∈ G.vertices}) =
              ⟨vNeg l.1, hvNeg l.1 hv⟩ := Subtype.ext hln
          rw [hsub, hneg_eq l.1 hv, Literal.eval_mk]
          simp only [σ, hv, dite_true, beq_false]
        · have hln : litNode flipLit l = vPos l.1 := litNode_of_bne_true hpol
          refine ⟨hln ▸ hvPos l.1 hv, ?_⟩
          have hsub : (⟨litNode flipLit l, hln ▸ hvPos l.1 hv⟩ : {x // x ∈ G.vertices}) =
              ⟨vPos l.1, hvPos l.1 hv⟩ := Subtype.ext hln
          rw [hsub, Literal.eval_mk]
          simp only [σ, hv, dite_true, beq_true]
      rw [inNeighborCount_eq_card_nat (S := Ssrc ∪ Slit), Finset.card_union_of_disjoint hdisj,
        hcard_src, hcard_lit]
      intro z
      simp only [Finset.mem_union, Ssrc, Slit, Finset.mem_image, Finset.mem_range,
        List.mem_toFinset, List.mem_filter]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨l, ⟨hl, heval⟩, rfl⟩)
        · have hrk : r < k := lt_of_lt_of_le hr hco
          exact ⟨hvSrc r hrk,
            fun heq ↦ by have hm := congrArg (· % 4) heq; rw [vSrc_mod, vC_mod] at hm; omega,
            (hin_c0 _ hpr _).mpr (Or.inr ⟨r, hr, rfl⟩), hsSrc r hrk⟩
        · obtain ⟨hlV, hval⟩ := hlit_val l hl
          exact ⟨hlV, fun heq ↦ by
              have hm := congrArg (· % 4) heq
              rcases litNode_mod flipLit l with hm1 | hm2 <;> rw [vC_mod] at hm <;> omega,
            (hin_c0 _ hpr _).mpr (Or.inl ⟨l, hl, rfl⟩), hval.trans heval⟩
      · rintro ⟨_, _, hedge, hsz⟩
        rcases (hin_c0 _ hpr _).mp hedge with ⟨l, hl, rfl⟩ | ⟨r, hr, rfl⟩
        · obtain ⟨_, hval⟩ := hlit_val l hl
          exact Or.inr ⟨l, ⟨hl, hval.symm.trans hsz⟩, rfl⟩
        · exact Or.inl ⟨r, hr, rfl⟩
    have hs3 := hs ⟨vC idx 0, hvC _ hpr 0 (by omega)⟩
    rw [hc0_false, hcnt3] at hs3
    have hnotlt : ¬ (X (clauseOffset + c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit))) +
        p < X (clauseOffset + c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)) + 1)) := by
      simpa using hs3
    have hne := hnt (clauseOffset + c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)))
    exact lt_of_le_of_ne (not_lt.mp hnotlt) hne
  -- Backward direction: satisfying assignment → pure NE
  · rintro ⟨σ, hσ⟩
    let val : ℕ → Bool := fun z ↦
      if z % 4 = 0 then true
      else if z % 4 = 1 then σ (z / 4)
      else if z % 4 = 2 then !σ (z / 4)
      else
        let slot := (z / 4) % 5
        if slot = 1 ∨ slot = 3 then true else false
    refine ⟨fun x ↦ val x.1, ?_⟩
    rw [isPureNash_iff_of_noTies G.toDigraph hnt]
    have hvalSrc : ∀ r, val (vSrc r) = true := fun r ↦ by
      simp [val, vSrc_mod]
    have hvalPos : ∀ v, val (vPos v) = σ v := fun v ↦ by
      simp [val, vPos_mod, vPos_div_four]
    have hvalNeg : ∀ v, val (vNeg v) = !σ v := fun v ↦ by
      simp [val, vNeg_mod, vNeg_div_four]
    have hvalC : ∀ idx slot, slot < 5 →
        val (vC idx slot) = (if slot = 1 ∨ slot = 3 then true else false) := by
      intro idx slot hslot
      simp [val, vC_mod, vC_div_four_mod_five hslot]
    have hsrcCard : ∀ m ≤ k, ((Finset.range m).filter fun r ↦
        if hr : r < k then val (vSrc r) = true else false).card = m := by
      intro m hm
      have heq : (Finset.range m).filter (fun r ↦
          if hr : r < k then val (vSrc r) = true else false) = Finset.range m := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hr; have hrk : r < k := lt_of_lt_of_le hr hm
        simp [hrk, hvalSrc r]
      rw [heq, Finset.card_range]
    intro ⟨z, hz⟩
    have hz' := mem_cnfToPureNEGraphRaw_vertices_iff.mp hz
    rcases hz' with ⟨r, hr, rfl⟩ | ⟨v, hv, (rfl | rfl)⟩ | ⟨pr, hpr, hcV⟩
    · -- Source node
      have hcnt : inNeighborCount G.toDigraph (fun x ↦ val x.1) ⟨vSrc r, hz⟩ = 0 := by
        rw [inNeighborCount_eq_card_nat (S := ∅)]
        · simp
        · intro u; simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
          intro _ _ hedge _; exact hin_src r hr u hedge
      rw [hcnt, hvalSrc]; simp [hb0]
    · -- Positive literal node vPos v
      have hcnt := hcnt_src_plus_one (fun x ↦ val x.1) (vNeg v) (vPos v) (hvNeg v hv) hz
        (vPos_ne_vNeg v v).symm (by rw [vNeg_mod]; omega) (by rw [vPos_mod]; omega)
        (hin_pos v hv)
      rw [hsrcCard k le_rfl, hvalNeg] at hcnt
      rw [hcnt, hvalPos]
      cases hsv : σ v
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_lt]; linarith
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero, true_iff]; exact hbk
    · -- Negative literal node vNeg v
      have hcnt := hcnt_src_plus_one (fun x ↦ val x.1) (vPos v) (vNeg v) (hvPos v hv) hz
        (vPos_ne_vNeg v v) (by rw [vPos_mod]; omega) (by rw [vNeg_mod]; omega)
        (hin_neg v hv)
      rw [hsrcCard k le_rfl, hvalPos] at hcnt
      rw [hcnt, hvalNeg]
      cases hsv : σ v
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false, true_iff]; exact hbk
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, false_iff, not_lt]; linarith
    · -- Clause gadget node
      rw [mem_clauseVertices_iff] at hcV
      rcases hcV with rfl | rfl | rfl | rfl | rfl
      · -- Node 3 (vC pr.2 0)
        have hcMem : pr.1 ∈ φ := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hpr)
        have hcExact := hφ pr.1 hcMem
        let Ssrc : Finset ℕ := (Finset.range clauseOffset).image vSrc
        let Slit : Finset ℕ :=
          (pr.1.filter fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)).toFinset.image
            (litNode flipLit)
        have hdisj : Disjoint Ssrc Slit := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          simp only [Ssrc, Finset.mem_image, Finset.mem_range] at hu1
          simp only [Slit, Finset.mem_image] at hu2
          rcases hu1 with ⟨r, _, rfl⟩; rcases hu2 with ⟨l, _, hl⟩
          have hm := congrArg (· % 4) hl
          rcases litNode_mod flipLit l with hm1 | hm2 <;> rw [vSrc_mod] at hm <;> omega
        have hnodup_c : pr.1.Nodup := by
          rw [Clause.isExactThreeDistinct_iff] at hcExact
          rcases hcExact with ⟨l₁, l₂, l₃, hEq, h12, h13, h23⟩
          rw [hEq]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_false_eq_true]
          refine ⟨?_, ?_⟩
          · rintro (h | h) <;> [exact h12 (congrArg Prod.fst h); exact h13 (congrArg Prod.fst h)]
          · intro h; exact h23 (congrArg Prod.fst h)
        have hcard_lit :
            Slit.card = pr.1.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)) := by
          rw [Finset.card_image_of_injOn]
          · rw [List.toFinset_card_of_nodup (hnodup_c.filter _), List.countP_eq_length_filter]
          · intro l₁ hl₁ l₂ hl₂ heq
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hl₁ hl₂
            by_contra hne
            rw [Clause.isExactThreeDistinct_iff] at hcExact
            rcases hcExact with ⟨a₁, a₂, a₃, hEq, h12, h13, h23⟩
            rw [hEq] at hl₁ hl₂
            have hfst : l₁.1 ≠ l₂.1 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
              rcases hl₁.1 with rfl | rfl | rfl <;> rcases hl₂.1 with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact h12
              · exact h13
              · exact h12.symm
              · exact absurd rfl hne
              · exact h23
              · exact h13.symm
              · exact h23.symm
              · exact absurd rfl hne
            exact litNode_inj_of_fst_ne hfst heq
        have hcard_src : Ssrc.card = clauseOffset := by
          rw [Finset.card_image_of_injective _ (fun a b hab ↦ vSrc_inj hab), Finset.card_range]
        have hlit_val : ∀ l ∈ pr.1, ∃ hlV : litNode flipLit l ∈ G.vertices,
            val (litNode flipLit l) = Literal.eval σ (l.1, l.2 != flipLit) := by
          intro l hl
          have hv : l.1 ∈ φ.distinctVars := mem_distinctVars_of_mem_clause hcMem hl
          cases hpol : (l.2 != flipLit)
          · have hln : litNode flipLit l = vNeg l.1 := litNode_of_bne_false hpol
            refine ⟨hln ▸ hvNeg l.1 hv, ?_⟩
            rw [hln, hvalNeg, Literal.eval_mk]; simp
          · have hln : litNode flipLit l = vPos l.1 := litNode_of_bne_true hpol
            refine ⟨hln ▸ hvPos l.1 hv, ?_⟩
            rw [hln, hvalPos, Literal.eval_mk]; simp
        have hcnt3 : inNeighborCount G.toDigraph (fun x ↦ val x.1) ⟨vC pr.2 0, hz⟩ =
            clauseOffset + pr.1.countP (fun l ↦ Literal.eval σ (l.1, l.2 != flipLit)) := by
          rw [inNeighborCount_eq_card_nat (S := Ssrc ∪ Slit), Finset.card_union_of_disjoint hdisj,
            hcard_src, hcard_lit]
          intro u
          simp only [Finset.mem_union, Ssrc, Slit, Finset.mem_image, Finset.mem_range,
            List.mem_toFinset, List.mem_filter]
          constructor
          · rintro (⟨r, hr, rfl⟩ | ⟨l, ⟨hl, heval⟩, rfl⟩)
            · have hrk : r < k := lt_of_lt_of_le hr hco
              exact ⟨hvSrc r hrk,
                fun heq ↦ by have hm := congrArg (· % 4) heq; rw [vSrc_mod, vC_mod] at hm; omega,
                (hin_c0 _ hpr _).mpr (Or.inr ⟨r, hr, rfl⟩), hvalSrc r⟩
            · obtain ⟨hlV, hval⟩ := hlit_val l hl
              exact ⟨hlV, fun heq ↦ by
                  have hm := congrArg (· % 4) heq
                  rcases litNode_mod flipLit l with hm1 | hm2 <;> rw [vC_mod] at hm <;> omega,
                (hin_c0 _ hpr _).mpr (Or.inl ⟨l, hl, rfl⟩), hval.trans heval⟩
          · rintro ⟨_, _, hedge, hsu⟩
            rcases (hin_c0 _ hpr _).mp hedge with ⟨l, hl, rfl⟩ | ⟨r, hr, rfl⟩
            · obtain ⟨_, hval⟩ := hlit_val l hl
              exact Or.inr ⟨l, ⟨hl, hval.symm.trans hsu⟩, rfl⟩
            · exact Or.inl ⟨r, hr, rfl⟩
        rw [hcnt3, hvalC pr.2 0 (by omega)]
        simp only [OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, ↓reduceIte,
          Bool.false_eq_true, false_iff, not_lt]
        linarith [hσ pr.1 hcMem]
      · -- Node 4 (vC pr.2 1): true, in-neighbors = k sources + node 3 (false)
        have hcnt := hcnt_src_plus_one (fun x ↦ val x.1) (vC pr.2 0) (vC pr.2 1)
          (hvC _ hpr 0 (by omega)) hz
          (vC_ne_of_ne (by omega) (by omega) (by omega)) (by rw [vC_mod]; omega)
          (by rw [vC_mod]; omega) (hin_c1 _ hpr)
        rw [hsrcCard k le_rfl, hvalC pr.2 0 (by omega)] at hcnt
        rw [hcnt, hvalC pr.2 1 (by omega)]
        simp only [true_or, ↓reduceIte, OfNat.zero_ne_ofNat, true_iff]
        exact hbk
      · -- Node 5 (vC pr.2 2): false, in-neighbors = k sources + node 4 (true) + node 7 (false)
        let S0 : Finset ℕ := (Finset.range k).image vSrc
        have hcard0 : S0.card = k := by
          rw [Finset.card_image_of_injective _ (fun a b hab ↦ vSrc_inj hab), Finset.card_range]
        have h4not : vC pr.2 1 ∉ S0 := by
          simp only [S0, Finset.mem_image, Finset.mem_range, not_exists, not_and]
          intro r _ hr; have hm := congrArg (· % 4) hr; rw [vSrc_mod, vC_mod] at hm; omega
        have hcnt5 : inNeighborCount G.toDigraph (fun x ↦ val x.1) ⟨vC pr.2 2, hz⟩ = k + 1 := by
          rw [inNeighborCount_eq_card_nat (S := insert (vC pr.2 1) S0)]
          · rw [Finset.card_insert_of_notMem h4not, hcard0]
          · intro u
            simp only [Finset.mem_insert, S0, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro (rfl | ⟨r, hr, rfl⟩)
              · exact ⟨hvC _ hpr 1 (by omega), vC_ne_of_ne (by omega) (by omega) (by omega),
                  (hin_c2 _ hpr _).mpr (Or.inl rfl), by rw [hvalC pr.2 1 (by omega)]; simp⟩
              · exact ⟨hvSrc r hr, fun heq ↦ by
                    have hm := congrArg (· % 4) heq; rw [vSrc_mod, vC_mod] at hm; omega,
                  (hin_c2 _ hpr _).mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩)), hvalSrc r⟩
            · rintro ⟨_, _, hedge, hsu⟩
              rcases (hin_c2 _ hpr _).mp hedge with rfl | rfl | ⟨r, hr, rfl⟩
              · exact Or.inl rfl
              · rw [hvalC pr.2 4 (by omega)] at hsu; simp at hsu
              · exact Or.inr ⟨r, hr, rfl⟩
        rw [hcnt5, hvalC pr.2 2 (by omega)]
        simp only [Nat.reduceEqDiff, or_self, ↓reduceIte, Bool.false_eq_true, false_iff, not_lt]
        linarith
      · -- Node 6 (vC pr.2 3): true, in-neighbors = k sources + node 5 (false)
        have hcnt := hcnt_src_plus_one (fun x ↦ val x.1) (vC pr.2 2) (vC pr.2 3)
          (hvC _ hpr 2 (by omega)) hz
          (vC_ne_of_ne (by omega) (by omega) (by omega)) (by rw [vC_mod]; omega)
          (by rw [vC_mod]; omega) (hin_c3 _ hpr)
        rw [hsrcCard k le_rfl, hvalC pr.2 2 (by omega)] at hcnt
        rw [hcnt, hvalC pr.2 3 (by omega)]
        simp only [or_true, ↓reduceIte, Nat.reduceEqDiff, or_self, Bool.false_eq_true,
          add_zero, true_iff]
        exact hbk
      · -- Node 7 (vC pr.2 4): false, in-neighbors = k sources + node 6 (true)
        have hcnt := hcnt_src_plus_one (fun x ↦ val x.1) (vC pr.2 3) (vC pr.2 4)
          (hvC _ hpr 3 (by omega)) hz
          (vC_ne_of_ne (by omega) (by omega) (by omega)) (by rw [vC_mod]; omega)
          (by rw [vC_mod]; omega) (hin_c4 _ hpr)
        rw [hsrcCard k le_rfl, hvalC pr.2 3 (by omega)] at hcnt
        rw [hcnt, hvalC pr.2 4 (by omega)]
        simp only [Nat.reduceEqDiff, or_self, ↓reduceIte, or_true, Bool.false_eq_true,
          false_iff, not_lt]
        linarith

/-! ### Four Reduction Corollaries and Theorems 3.1 & 3.4 -/

private theorem reduce_EUThreeSAT {X : ℕ → ℝ} {p : ℝ} (hnt : NoTies X p)
    {k : ℕ} (hb0 : X 0 + p < X 1) (hbk : X k + p < X (k + 1))
    (hbk1 : X (k + 2) < X (k + 1) + p)
    (hbk2 : X (k + 3) < X (k + 2) + p)
    (hbk3 : X (k + 4) < X (k + 3) + p) :
    PolyTimeReducible encCNF encGraph EUThreeSAT (publicGoodsPureNELang X p) := by
  refine ⟨cnfToPureNEGraph EUThreeSAT.syntaxCheck k k false,
    computableInPolyTime_cnfToPureNEGraph EUThreeSAT.computableInPolyTime_syntaxCheck k k false,
    fun φ ↦ ?_⟩
  by_cases hs : EUThreeSAT.syntaxCheck φ = true
  · have hφ : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hs
    rw [cnfToPureNEGraph_of_guard_eq_true hs]
    change (φ.IsExactThreeDistinct ∧ φ.Satisfiable) ↔
      @HasPureNash _ _ _ (cnfToPureNEGraphRaw k k false φ).toDigraph
        (graphDigraphDec (cnfToPureNEGraphRaw k k false φ)) X p
    rw [hasPureNash_cnfToPureNEGraphRaw_iff hnt le_rfl hb0 hbk hbk1 false hφ]
    simp only [hφ, true_and, CNF.Satisfiable]
    refine exists_congr fun σ ↦ ?_
    simp only [CNF.eval_eq_true_iff]
    refine forall₂_congr fun c hc ↦ ?_
    have hc3 : c.length = 3 := (hφ c hc).1
    have hle3 : c.countP (Literal.eval σ) ≤ 3 := hc3 ▸ List.countP_le_length
    have hflip : c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != false)) =
        c.countP (Literal.eval σ) := by congr 1; funext l; simp
    rw [hflip]
    have hsat : Clause.eval σ c = true ↔ 1 ≤ c.countP (Literal.eval σ) := by
      rw [Clause.eval_eq_true_iff]
      have hpos : (∃ l ∈ c, σ l.1 = l.2) ↔ 0 < c.countP (Literal.eval σ) := by
        rw [List.countP_pos_iff]
        exact exists_congr fun l ↦ and_congr_right fun _ ↦ by
          rcases l with ⟨v, b⟩; simp [Literal.eval_mk]
      rw [hpos]; omega
    rw [hsat]
    interval_cases hcnt : c.countP (Literal.eval σ)
    · simp only [add_zero]; exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
    · simp only [le_refl, true_iff]; exact hbk1
    · simp only [Nat.one_le_ofNat, true_iff]; exact hbk2
    · simp only [Nat.one_le_ofNat, true_iff]; exact hbk3
  · have hnot : ¬ φ.IsExactThreeDistinct := fun h ↦ hs ((EUThreeSAT.syntaxCheck_iff φ).mpr h)
    have hnotMem : φ ∉ EUThreeSAT := fun h ↦ hnot h.1
    rw [cnfToPureNEGraph_of_guard_eq_false (Bool.eq_false_iff.mpr hs)]
    simp only [hnotMem, false_iff]
    exact not_hasPureNash_noEquilibriumGraph hnt hb0 hbk hbk1

private theorem reduce_NAEEUThreeSAT {X : ℕ → ℝ} {p : ℝ} (hnt : NoTies X p)
    {k : ℕ} (hb0 : X 0 + p < X 1) (hbk : X k + p < X (k + 1))
    (hbk1 : X (k + 2) < X (k + 1) + p)
    (hbk2 : X (k + 3) < X (k + 2) + p)
    (hbk3 : X (k + 3) + p < X (k + 4)) :
    PolyTimeReducible encCNF encGraph NAEEUThreeSAT (publicGoodsPureNELang X p) := by
  refine ⟨cnfToPureNEGraph EUThreeSAT.syntaxCheck k k false,
    computableInPolyTime_cnfToPureNEGraph EUThreeSAT.computableInPolyTime_syntaxCheck k k false,
    fun φ ↦ ?_⟩
  by_cases hs : EUThreeSAT.syntaxCheck φ = true
  · have hφ : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hs
    rw [cnfToPureNEGraph_of_guard_eq_true hs]
    change (φ.IsExactThreeDistinct ∧ φ.NAESatisfiable) ↔
      @HasPureNash _ _ _ (cnfToPureNEGraphRaw k k false φ).toDigraph
        (graphDigraphDec (cnfToPureNEGraphRaw k k false φ)) X p
    rw [hasPureNash_cnfToPureNEGraphRaw_iff hnt le_rfl hb0 hbk hbk1 false hφ]
    simp only [hφ, true_and, CNF.NAESatisfiable, CNF.evalNAE, Bool.and_eq_true,
      CNF.eval_eq_true_iff]
    refine exists_congr fun σ ↦ ?_
    rw [← forall_and]
    refine forall_congr' fun c ↦ ?_
    rw [← imp_and]
    refine imp_congr_right fun hc ↦ ?_
    have hc3 : c.length = 3 := (hφ c hc).1
    have hle3 : c.countP (Literal.eval σ) ≤ 3 := hc3 ▸ List.countP_le_length
    have hflip : c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != false)) =
        c.countP (Literal.eval σ) := by congr 1; funext l; simp
    rw [hflip]
    have hnae : (Clause.eval σ c = true ∧ Clause.eval (fun v ↦ !σ v) c = true) ↔
        (c.countP (Literal.eval σ) = 1 ∨ c.countP (Literal.eval σ) = 2) := by
      rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      have hcomp : c.countP (fun l ↦ !Literal.eval σ l) + c.countP (Literal.eval σ) = c.length := by
        have hneg : c.countP (fun l ↦ !Literal.eval σ l) =
            c.countP (fun l ↦ decide (¬ Literal.eval σ l = true)) :=
          congrArg (List.countP · c) (funext fun l ↦ by cases Literal.eval σ l <;> rfl)
        rw [hneg, add_comm]
        exact (List.length_eq_countP_add_countP (l := c) (Literal.eval σ)).symm
      have hpos1 : (∃ l ∈ c, σ l.1 = l.2) ↔ 0 < c.countP (Literal.eval σ) := by
        rw [List.countP_pos_iff]
        exact exists_congr fun l ↦ and_congr_right fun _ ↦ by
          rcases l with ⟨v, b⟩; simp [Literal.eval_mk]
      have hpos2 : (∃ l ∈ c, (!σ l.1) = l.2) ↔ 0 < c.countP (fun l ↦ !Literal.eval σ l) := by
        rw [List.countP_pos_iff]
        exact exists_congr fun l ↦ and_congr_right fun _ ↦ by
          rcases l with ⟨v, b⟩; simp only [Literal.eval_mk]; cases σ v <;> cases b <;> decide
      rw [hpos1, hpos2]; omega
    rw [hnae]
    interval_cases hcnt : c.countP (Literal.eval σ)
    · simp only [add_zero, Nat.reduceEqDiff, or_self, false_iff, not_lt]; linarith
    · simp only [true_or, true_iff]; exact hbk1
    · simp only [or_true, true_iff]; exact hbk2
    · simp only [Nat.reduceEqDiff, or_self, false_iff, not_lt]; linarith
  · have hnot : ¬ φ.IsExactThreeDistinct := fun h ↦ hs ((EUThreeSAT.syntaxCheck_iff φ).mpr h)
    have hnotMem : φ ∉ NAEEUThreeSAT := fun h ↦ hnot h.1
    rw [cnfToPureNEGraph_of_guard_eq_false (Bool.eq_false_iff.mpr hs)]
    simp only [hnotMem, false_iff]
    exact not_hasPureNash_noEquilibriumGraph hnt hb0 hbk hbk1

private theorem reduce_OneInThreeSAT {X : ℕ → ℝ} {p : ℝ} (hnt : NoTies X p)
    {k : ℕ} (hb0 : X 0 + p < X 1) (hbk : X k + p < X (k + 1))
    (hbk1 : X (k + 2) < X (k + 1) + p)
    (hbk2 : X (k + 2) + p < X (k + 3))
    (hbk3 : X (k + 3) + p < X (k + 4)) :
    PolyTimeReducible encCNF encGraph PositiveOneInExactThreeSAT (publicGoodsPureNELang X p) := by
  refine ⟨cnfToPureNEGraph PositiveOneInExactThreeSAT.syntaxCheck k k false,
    computableInPolyTime_cnfToPureNEGraph
      PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck k k false,
    fun φ ↦ ?_⟩
  by_cases hs : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · have hsyn := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hs
    have hφ : φ.IsExactThreeDistinct := hsyn.1
    rw [cnfToPureNEGraph_of_guard_eq_true hs]
    change φ ∈ PositiveOneInExactThreeSAT ↔
      @HasPureNash _ _ _ (cnfToPureNEGraphRaw k k false φ).toDigraph
        (graphDigraphDec (cnfToPureNEGraphRaw k k false φ)) X p
    rw [hasPureNash_cnfToPureNEGraphRaw_iff hnt le_rfl hb0 hbk hbk1 false hφ]
    have hmem_iff : φ ∈ PositiveOneInExactThreeSAT ↔
        ∃ σ, ∀ c ∈ φ, c.countP (Literal.eval σ) = 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hφ, hsyn.2, ?_⟩⟩
      · obtain ⟨σ, hσ⟩ := h.2.2
        exact ⟨σ, fun c hc ↦ (Clause.evalOne_eq_true_iff _ _).mp
          ((CNF.evalOne_eq_true_iff _ _).mp hσ c hc)⟩
      · obtain ⟨σ, hσ⟩ := h
        exact ⟨σ, (CNF.evalOne_eq_true_iff _ _).mpr fun c hc ↦
          (Clause.evalOne_eq_true_iff _ _).mpr (hσ c hc)⟩
    rw [hmem_iff]
    refine exists_congr fun σ ↦ forall₂_congr fun c hc ↦ ?_
    have hc3 : c.length = 3 := (hφ c hc).1
    have hle3 : c.countP (Literal.eval σ) ≤ 3 := hc3 ▸ List.countP_le_length
    have hflip : c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != false)) =
        c.countP (Literal.eval σ) := by congr 1; funext l; simp
    rw [hflip]
    interval_cases hcnt : c.countP (Literal.eval σ)
    · rw [add_zero]; exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
    · exact ⟨fun _ ↦ hbk1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
    · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
  · have hnotMem : φ ∉ PositiveOneInExactThreeSAT := fun h ↦
      hs ((PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mpr ⟨h.1, h.2.1⟩)
    rw [cnfToPureNEGraph_of_guard_eq_false (Bool.eq_false_iff.mpr hs)]
    simp only [hnotMem, false_iff]
    exact not_hasPureNash_noEquilibriumGraph hnt hb0 hbk hbk1

private theorem reduce_TwoInThreeSAT {X : ℕ → ℝ} {p : ℝ} (hnt : NoTies X p)
    {k : ℕ} (hk : 1 ≤ k) (hb0 : X 0 + p < X 1)
    (hbkm1 : X (k - 1) + p < X k) (hbk : X k + p < X (k + 1))
    (hbk1 : X (k + 2) < X (k + 1) + p) (hbk2 : X (k + 2) + p < X (k + 3)) :
    PolyTimeReducible encCNF encGraph PositiveOneInExactThreeSAT (publicGoodsPureNELang X p) := by
  refine ⟨cnfToPureNEGraph PositiveOneInExactThreeSAT.syntaxCheck k (k - 1) true,
    computableInPolyTime_cnfToPureNEGraph
      PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck k (k - 1) true,
    fun φ ↦ ?_⟩
  by_cases hs : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · have hsyn := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mp hs
    have hφ : φ.IsExactThreeDistinct := hsyn.1
    rw [cnfToPureNEGraph_of_guard_eq_true hs]
    change φ ∈ PositiveOneInExactThreeSAT ↔
      @HasPureNash _ _ _ (cnfToPureNEGraphRaw k (k - 1) true φ).toDigraph
        (graphDigraphDec (cnfToPureNEGraphRaw k (k - 1) true φ)) X p
    rw [hasPureNash_cnfToPureNEGraphRaw_iff hnt (Nat.sub_le k 1) hb0 hbk hbk1 true hφ]
    have hmem_iff : φ ∈ PositiveOneInExactThreeSAT ↔
        ∃ σ, ∀ c ∈ φ, c.countP (Literal.eval σ) = 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hφ, hsyn.2, ?_⟩⟩
      · obtain ⟨σ, hσ⟩ := h.2.2
        exact ⟨σ, fun c hc ↦ (Clause.evalOne_eq_true_iff _ _).mp
          ((CNF.evalOne_eq_true_iff _ _).mp hσ c hc)⟩
      · obtain ⟨σ, hσ⟩ := h
        exact ⟨σ, (CNF.evalOne_eq_true_iff _ _).mpr fun c hc ↦
          (Clause.evalOne_eq_true_iff _ _).mpr (hσ c hc)⟩
    rw [hmem_iff]
    refine exists_congr fun σ ↦ forall₂_congr fun c hc ↦ ?_
    have hc3 : c.length = 3 := (hφ c hc).1
    have hle3 : c.countP (Literal.eval σ) ≤ 3 := hc3 ▸ List.countP_le_length
    have hcomp : c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != true)) +
        c.countP (Literal.eval σ) = 3 := by
      have h1 : (fun l : Literal ℕ ↦ Literal.eval σ (l.1, l.2 != true)) =
          (fun l : Literal ℕ ↦ decide (¬ Literal.eval σ l = true)) := by
        funext ⟨v, b⟩; cases b <;> cases σ v <;> simp [Literal.eval_mk]
      rw [h1, add_comm, ← hc3]
      exact (List.length_eq_countP_add_countP (l := c) (Literal.eval σ)).symm
    have hflip : c.countP (fun l ↦ Literal.eval σ (l.1, l.2 != true)) =
        3 - c.countP (Literal.eval σ) := by omega
    rw [hflip]
    have hsub1 : k - 1 + 1 = k := by omega
    have hsub2 : k - 1 + 2 = k + 1 := by omega
    have hsub3 : k - 1 + 3 = k + 2 := by omega
    interval_cases hcnt : c.countP (Literal.eval σ)
    · rw [Nat.sub_zero, hsub3]; exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
    · simp only [Nat.reduceSub, hsub2]; exact ⟨fun _ ↦ hbk1, fun _ ↦ trivial⟩
    · simp only [Nat.reduceSub, hsub1]; exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
    · rw [Nat.sub_self, add_zero, hsub1]; exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
  · have hnotMem : φ ∉ PositiveOneInExactThreeSAT := fun h ↦
      hs ((PositiveOneInExactThreeSAT.syntaxCheck_iff φ).mpr ⟨h.1, h.2.1⟩)
    rw [cnfToPureNEGraph_of_guard_eq_false (Bool.eq_false_iff.mpr hs)]
    simp only [hnotMem, false_iff]
    exact not_hasPureNash_noEquilibriumGraph hnt hb0 hbk hbk1

/-- **Theorem 3.1 (`\label{thm:np-hard}`, `main.tex:461-557`)**: Deciding whether a pure Nash
equilibrium exists in an indivisible public goods game with the max social composition function
(`0 < p < 1`) is NP-complete. -/
theorem maxPublicGoodsPureNELang_npComplete {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    NPComplete encGraph (publicGoodsPureNELang maxComposition p) := by
  refine ⟨maxPublicGoodsPureNELang_mem_NP hp0 hp1, ?_⟩
  have hred := reduce_EUThreeSAT (noTies_maxComposition hp0 hp1) (k := 0)
    (by simp; linarith)
    (by simp; linarith)
    (by simp; linarith)
    (by simp; linarith)
    (by simp; linarith)
  exact EUThreeSAT_npHard.trans hred

/-- **Theorem 3.4 (`\label{thm:np-hardgen}`, `main.tex:589-610`, NP-hardness)**: For every
no-tie utility function `(X, p)` with `X 0 = 0` that is neither flat, steep, nor alternating,
deciding pure Nash equilibrium existence in directed networks is NP-hard. -/
theorem generalPublicGoodsPureNELang_npHard {X : ℕ → ℝ} {p : ℝ}
    (h0 : X 0 = 0) (hnt : NoTies X p)
    (hNotFlat : ¬ IsFlat X p) (hNotSteep : ¬ IsSteep X p) (hNotAlt : ¬ IsAlternating X p) :
    NPHard encGraph (publicGoodsPureNELang X p) := by
  classical
  have hb0 : X 0 + p < X 1 := by
    rw [isFlat_iff] at hNotFlat; push Not at hNotFlat; linarith
  have hexFalse : ∃ m : ℕ, X (m + 1) < X m + p := by
    rw [isSteep_iff] at hNotSteep; push Not at hNotSteep
    rcases hNotSteep with ⟨m, hm⟩
    exact ⟨m, hm⟩
  have hm₀_spec : X (Nat.find hexFalse + 1) < X (Nat.find hexFalse) + p := Nat.find_spec hexFalse
  have hm₀_min : ∀ j < Nat.find hexFalse, X j + p < X (j + 1) := by
    intro j hj
    have hnot : ¬ (X (j + 1) < X j + p) := Nat.find_min hexFalse hj
    exact lt_of_le_of_ne (not_lt.mp hnot) (hnt j).symm
  generalize hm₀_def : Nat.find hexFalse = m₀ at hm₀_spec hm₀_min
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h
    have hz : m₀ = 0 := by omega
    rw [hz] at hm₀_spec
    linarith
  let k₀ : ℕ := m₀ - 1
  have hk₀_eq : k₀ + 1 = m₀ := by omega
  have hbk₀ : X k₀ + p < X (k₀ + 1) := hm₀_min k₀ (by omega)
  have hbk₀1 : X (k₀ + 2) < X (k₀ + 1) + p := by
    rw [hk₀_eq, show k₀ + 2 = m₀ + 1 by omega]
    exact hm₀_spec
  by_cases htail : ∀ j : ℕ, (Even j → X (k₀ + j) + p < X (k₀ + j + 1)) ∧
      (Odd j → X (k₀ + j + 1) < X (k₀ + j) + p)
  · -- Tail starting at k₀ is alternating; hence k₀ ≥ 1 and we apply the (k₀ - 1)-offset gadget.
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h
      have hz : k₀ = 0 := by omega
      apply hNotAlt
      intro j
      simpa [hz] using htail j
    have hbkm1 : X (k₀ - 1) + p < X k₀ := by
      have := hm₀_min (k₀ - 1) (by omega)
      rwa [show k₀ - 1 + 1 = k₀ by omega] at this
    have hbk₀2 : X (k₀ + 2) + p < X (k₀ + 3) := (htail 2).1 ⟨1, rfl⟩
    exact PositiveOneInExactThreeSAT_npHard.trans
      (reduce_TwoInThreeSAT hnt hk₀_pos hb0 hbkm1 hbk₀ hbk₀1 hbk₀2)
  · -- Tail starting at k₀ is not alternating; find the first breaking index j₀ ≥ 2.
    have hexBreak : ∃ j : ℕ,
        ¬ ((Even j → X (k₀ + j) + p < X (k₀ + j + 1)) ∧
           (Odd j → X (k₀ + j + 1) < X (k₀ + j) + p)) := by
      push Not at htail; rcases htail with ⟨j, hj⟩; exact ⟨j, by push Not; exact hj⟩
    have hj₀_spec := Nat.find_spec hexBreak
    have hj₀_min : ∀ j < Nat.find hexBreak,
        (Even j → X (k₀ + j) + p < X (k₀ + j + 1)) ∧
        (Odd j → X (k₀ + j + 1) < X (k₀ + j) + p) := fun j hj ↦ by
      by_contra h; exact Nat.find_min hexBreak hj h
    generalize hj₀_def : Nat.find hexBreak = j₀ at hj₀_spec hj₀_min
    have hj₀_ge2 : 2 ≤ j₀ := by
      by_contra h
      interval_cases j₀
      · exact hj₀_spec ⟨fun _ ↦ by simpa using hbk₀, fun ⟨q, hq⟩ ↦ by omega⟩
      · exact hj₀_spec ⟨fun ⟨q, hq⟩ ↦ by omega, fun _ ↦ by simpa using hbk₀1⟩
    let t : ℕ := (j₀ - 2) / 2
    let k : ℕ := k₀ + 2 * t
    have h2t_lt : 2 * t < j₀ := by omega
    have h2t1_lt : 2 * t + 1 < j₀ := by omega
    have hbk : X k + p < X (k + 1) := (hj₀_min (2 * t) h2t_lt).1 ⟨t, by omega⟩
    have hbk1 : X (k + 2) < X (k + 1) + p := by
      simpa [k, add_assoc] using (hj₀_min (2 * t + 1) h2t1_lt).2 ⟨t, by omega⟩
    have hnotTF : ¬ (X (k + 2) + p < X (k + 3) ∧ X (k + 4) < X (k + 3) + p) := by
      rintro ⟨h2, h3⟩
      rcases Nat.even_or_odd j₀ with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hj₀_eq : j₀ = 2 * t + 2 := by omega
        apply hj₀_spec
        refine ⟨fun _ ↦ ?_, fun ⟨r, hr⟩ ↦ by omega⟩
        rw [hj₀_eq, show k₀ + (2 * t + 2) = k + 2 by omega]
        exact h2
      · have hj₀_eq : j₀ = 2 * t + 3 := by omega
        apply hj₀_spec
        refine ⟨fun ⟨r, hr⟩ ↦ by omega, fun _ ↦ ?_⟩
        rw [hj₀_eq, show k₀ + (2 * t + 3) = k + 3 by omega]
        exact h3
    rcases lt_or_gt_of_ne (hnt (k + 2)) with h2lt | h2gt <;>
      rcases lt_or_gt_of_ne (hnt (k + 3)) with h3lt | h3gt
    · -- Case 1: F, F -> EUThreeSAT
      exact EUThreeSAT_npHard.trans (reduce_EUThreeSAT hnt hb0 hbk hbk1 h2lt h3lt)
    · -- Case 2: F, T -> NAEEUThreeSAT
      exact NAEEUThreeSAT_npHard.trans (reduce_NAEEUThreeSAT hnt hb0 hbk hbk1 h2lt h3gt)
    · -- Impossible (T, F contradicts hnotTF)
      exact absurd ⟨h2gt, h3lt⟩ hnotTF
    · -- Case 3: T, T -> PositiveOneInExactThreeSAT
      exact PositiveOneInExactThreeSAT_npHard.trans
        (reduce_OneInThreeSAT hnt hb0 hbk hbk1 h2gt h3gt)

/-- **Theorem 3.4 (`\label{thm:np-hardgen}`, `main.tex:589-610`, NP-completeness)**: Full
NP-completeness for any non-flat, non-steep, non-alternating no-tie utility `(X, p)` whose
step-threshold predicate `k ↦ decide (X k + p < X (k + 1))` is computable in polynomial time. -/
theorem generalPublicGoodsPureNELang_npComplete {X : ℕ → ℝ} {p : ℝ}
    (h0 : X 0 = 0) (hnt : NoTies X p)
    (hNotFlat : ¬ IsFlat X p) (hNotSteep : ¬ IsSteep X p) (hNotAlt : ¬ IsAlternating X p)
    {stepPred : ℕ → Bool} (hstep : ComputableInPolyTime stepPred encUnary encBool)
    (hstep_spec : ∀ k : ℕ, stepPred k = true ↔ X k + p < X (k + 1)) :
    NPComplete encGraph (publicGoodsPureNELang X p) := by
  have hneg : ComputableInPolyTime (fun k ↦ !stepPred k) encUnary encBool :=
    ComputableInPolyTime.bool_not.comp hstep
  refine ⟨publicGoodsPureNELang_mem_NP hstep hneg ?_ ?_,
    generalPublicGoodsPureNELang_npHard h0 hnt hNotFlat hNotSteep hNotAlt⟩
  · intro k
    rw [hstep_spec]
    have hne := hnt k
    constructor <;> intro h
    · linarith
    · exact lt_of_le_of_ne (by linarith) hne.symm
  · intro k
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hstep_spec]
    have hne := hnt k
    constructor <;> intro h <;> linarith

end Papers.arxiv_2106_00718
