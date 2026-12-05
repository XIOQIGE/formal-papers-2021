module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.ConstantSizesBorderPoly

import CslibFrontier.Computability.Complexity.Problems.TwoSAT
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 5 (Part I): Polynomial-Time Border-Block Systems — Proposition 8

Formalization of **Proposition 8 (`prop:P-border-blocks` / `prop:P-size2`)** of *Parameterized
String Equations* (`arXiv:2104.14171`), together with a counterexample refuting the literal
parenthetical deduction at `main.tex:514`:

- `weakBorderBlocks_counterexample`: refutes the parenthetical claim at `main.tex:514` that
  `HasWeakOnlyBorderBlocks` implies every system border block occurs only as a border block of
  every equation containing it.
- `prop_8_StringEquations_onlyBorderBlocks_mem_P`: `StringEquations` restricted to systems with
  only border blocks (`HasOnlyBorderBlocks`, i.e., every interior block is a joker) belongs to `P`,
  proved via polynomial-time reduction to `Cslib.Complexity.TwoSAT`.
- `prop_8_StringEquations_size2_mem_P`: corollary for equation size `c ≤ 2`.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped List

/-! ### Counterexample to the parenthetical deduction at `main.tex:514` -/

/-- Counterexample to the parenthetical deduction at `main.tex:514` (`arXiv:2104.14171`, §5):
the satisfiable, duplicate-free 2-equation system `{[0, 1] → [0, 2], [2, 0, 1] → [1, 0, 3]}`
satisfies `HasWeakOnlyBorderBlocks` (every block variable is a border block of at least one
equation), yet block `0` is a system border block that appears in the interior of the second
equation (`¬HasOnlyBorderBlocks`). -/
theorem weakBorderBlocks_counterexample :
    ∃ sys : StringEquationsSystem,
      sys.WellFormed ∧
      sys.IsDuplicateFree ∧
      sys.HasWeakOnlyBorderBlocks ∧
      (∃ b ∈ sys.blockVars, sys.IsSystemBorderBlock b ∧
        ∃ eq ∈ sys.equations, b ∈ eq.blocks ∧ ¬eq.IsBorderBlock b) ∧
      ¬sys.HasOnlyBorderBlocks ∧
      sys ∈ StringEquations := by
  let eq₀ : StringEquation := ⟨[0, 1], [0, 2]⟩
  let eq₁ : StringEquation := ⟨[2, 0, 1], [1, 0, 3]⟩
  let sys : StringEquationsSystem := ⟨[eq₀, eq₁]⟩
  have hbv : sys.blockVars = [0, 2, 1, 3] := by decide
  have hwf : sys.WellFormed := by
    simp [sys, eq₀, eq₁, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff]
  have hdf : sys.IsDuplicateFree := by
    simp [sys, eq₀, eq₁, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff]
  refine ⟨sys, hwf, hdf, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [hbv] at hb
    intro hnot
    exfalso
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact hnot ⟨eq₀, List.mem_cons_self, Or.inl rfl⟩
    · exact hnot ⟨eq₀, List.mem_cons_self, Or.inr rfl⟩
    · exact hnot ⟨eq₁, List.mem_cons_of_mem _ List.mem_cons_self, Or.inl rfl⟩
    · exact hnot ⟨eq₁, List.mem_cons_of_mem _ List.mem_cons_self, Or.inr rfl⟩
  · exact ⟨0, by rw [hbv]; simp, ⟨eq₀, List.mem_cons_self, Or.inl rfl⟩,
      eq₁, List.mem_cons_of_mem _ List.mem_cons_self, by simp [eq₁],
      by simp [eq₁, StringEquation.isBorderBlock_iff]⟩
  · intro h
    have hj : sys.IsJoker 0 := h eq₁ (List.mem_cons_of_mem _ List.mem_cons_self) 1
      (by decide) (by decide) (by decide)
    have hc : sys.occCount 0 = 2 := by decide
    simp only [StringEquationsSystem.isJoker_iff] at hj
    omega
  · refine ⟨hwf, fun b ↦ if b = 0 then [0] else if b = 1 then [2] else [1],
      fun b _ ↦ by dsimp only; split_ifs <;> simp, fun eq heq ↦ ?_⟩
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl <;> rfl


private theorem borderBlocksToTwoSAT_width (sys : StringEquationsSystem) :
    ∀ c ∈ borderBlocksToTwoSAT sys, c.length ≤ 2 := by
  simp only [borderBlocksToTwoSAT_eq]
  split_ifs with hbad
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide
  · intro c hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨p, _, hc⟩ | ⟨eq, _, hc⟩
    · simp only [List.mem_map] at hc
      rcases hc with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
    · split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      · simp only [List.mem_append] at hc
        rcases hc with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1; simp
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2; split_ifs <;> simp
      · simp only [List.nil_append] at hc
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc; split_ifs <;> simp

private theorem borderVarId_inj {t p₁ ℓ₁ p₂ ℓ₂ : ℕ} (h1 : ℓ₁ ≤ t) (h2 : ℓ₂ ≤ t)
    (heq : borderVarId t p₁ ℓ₁ = borderVarId t p₂ ℓ₂) : p₁ = p₂ ∧ ℓ₁ = ℓ₂ := by
  simp only [borderVarId_eq] at heq
  have hp : p₁ = p₂ := by
    have := congrArg (· / (t + 1)) heq
    rw [Nat.mul_comm p₁ (t + 1), Nat.mul_comm p₂ (t + 1),
      Nat.mul_add_div (Nat.succ_pos t), Nat.mul_add_div (Nat.succ_pos t),
      Nat.div_eq_of_lt (show ℓ₁ < t + 1 by omega),
      Nat.div_eq_of_lt (show ℓ₂ < t + 1 by omega)] at this
    omega
  subst hp; exact ⟨rfl, by omega⟩

private theorem isValidLengthBool_eq_true_iff (sys : StringEquationsSystem) (b ℓ : ℕ) :
    isValidLengthBool sys b ℓ = true ↔
      (∀ eq ∈ sys.equations, eq.blocks.getD 0 0 = b → ℓ ≤ eq.target.length) ∧
      (∀ eq ∈ sys.equations, eq.blocks.getD (eq.blocks.length - 1) 0 = b → ℓ ≤ eq.target.length) ∧
      (∀ u ∈ borderSubstrings sys b ℓ, ∀ v ∈ borderSubstrings sys b ℓ, u = v) := by
  simp only [isValidLengthBool_eq]
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hs, he⟩, hall⟩
    refine ⟨fun eq heq hb ↦ ?_, fun eq heq hb ↦ ?_, fun u hu v hv ↦ ?_⟩
    · have h := hs eq heq
      simp only [hb, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · have h := he eq heq
      simp only [hb, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · cases hstrs : borderSubstrings sys b ℓ with
      | nil => rw [hstrs] at hu; simp at hu
      | cons s rest =>
        rw [hstrs] at hall hu hv
        simp only [List.all_eq_true, decide_eq_true_eq] at hall
        have hu_eq : u = s := by
          rcases List.mem_cons.1 hu with rfl | hur
          · rfl
          · exact hall u hur
        have hv_eq : v = s := by
          rcases List.mem_cons.1 hv with rfl | hvr
          · rfl
          · exact hall v hvr
        rw [hu_eq, hv_eq]
  · rintro ⟨hs, he, hall⟩
    refine ⟨⟨fun eq heq ↦ ?_, fun eq heq ↦ ?_⟩, ?_⟩
    · split_ifs with hb
      · exact decide_eq_true (hs eq heq (beq_iff_eq.1 hb))
      · rfl
    · split_ifs with hb
      · exact decide_eq_true (he eq heq (beq_iff_eq.1 hb))
      · rfl
    · cases hstrs : borderSubstrings sys b ℓ with
      | nil => rfl
      | cons s rest =>
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro u hu
        exact hall u (hstrs ▸ List.mem_cons_of_mem s hu) s (hstrs ▸ List.mem_cons_self)

private theorem borderBlocksToTwoSAT_mem_iff (sys : StringEquationsSystem) :
    (sys.HasOnlyBorderBlocks ∧ sys ∈ StringEquations) ↔ borderBlocksToTwoSAT sys ∈ TwoSAT := by
  rw [mem_TwoSAT]
  refine ⟨fun h ↦ ⟨borderBlocksToTwoSAT_width sys, ?_⟩, fun ⟨_, hsat⟩ ↦ ?_⟩
  · rcases h with ⟨hbord, hwf, σ, hne, hsat⟩
    have hlen_ok : sys.equations.all (fun eq ↦ decide (eq.blocks.length ≤ eq.target.length)) =
        true := by
      rw [List.all_eq_true]
      intro eq heq
      rw [decide_eq_true_eq, ← hsat eq heq]
      simp only [evalBlocks_eq_flatMap]
      rw [List.length_flatMap]
      have hge : ∀ bs : List ℕ, (∀ b ∈ bs, 1 ≤ (σ b).length) →
        bs.length ≤ (bs.map (fun b ↦ (σ b).length)).sum := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hbs a List.mem_cons_self
          have := ih fun x hx ↦ hbs x (List.mem_cons_of_mem a hx)
          omega
      exact hge eq.blocks fun b hb ↦
        List.length_pos_iff_ne_nil.2 (hne b (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq,
          hb⟩))
    have hpre : (wellFormedBool sys && hasOnlyBorderBlocksBool sys &&
        sys.equations.all fun eq ↦ decide (eq.blocks.length ≤ eq.target.length)) = true := by
      simp [wellFormedBool_eq_true_iff.2 hwf, hasOnlyBorderBlocksBool_eq_true_iff.2 hbord, hlen_ok]
    simp only [borderBlocksToTwoSAT_eq]
    simp only [hpre, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    set bs := sys.blockVars
    set k := bs.length
    set t := sys.maxTargetLen
    let τ : ℕ → Bool := fun v ↦
      let p := v / (t + 1)
      let ℓ := v % (t + 1)
      decide ((σ (bs.getD p 0)).length ≤ ℓ)
    have hτ_val : ∀ p ℓ, ℓ ≤ t → τ (borderVarId t p ℓ) = decide ((σ (bs.getD p 0)).length ≤ ℓ) := by
      intro p ℓ hℓ
      have hdiv : borderVarId t p ℓ / (t + 1) = p := by
        simp only [borderVarId_eq]
        rw [Nat.mul_comm p (t +
          1), Nat.mul_add_div (Nat.succ_pos t),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : borderVarId t p ℓ % (t + 1) = ℓ := by
        simp only [borderVarId_eq]
        rw [Nat.mul_comm p (t +
          1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [τ, hdiv, hmod]
    have hσ_head : ∀ eq ∈ sys.equations,
        σ (eq.blocks.getD 0 0) = eq.target.take (σ (eq.blocks.getD 0 0)).length ∧
          (σ (eq.blocks.getD 0 0)).length ≤ eq.target.length := by
      intro eq heq
      have hblks_ne : eq.blocks ≠ [] := (hwf eq heq).2
      rcases hbl : eq.blocks with _ | ⟨b₀, rest⟩
      · exact absurd hbl hblks_ne
      · have hsat_eq : evalBlocks σ eq.blocks = eq.target := hsat eq heq
        rw [hbl, evalBlocks_cons] at hsat_eq
        have hlen_le : (σ b₀).length ≤ eq.target.length := by
          rw [← hsat_eq, List.length_append]; omega
        refine ⟨?_, by simpa [hbl] using hlen_le⟩
        simp only [List.getD_cons_zero]
        rw [← hsat_eq, List.take_append_of_le_length le_rfl, List.take_length]
    have hσ_last : ∀ eq ∈ sys.equations,
        σ (eq.blocks.getD (eq.blocks.length - 1) 0) =
            eq.target.drop (eq.target.length - (σ (eq.blocks.getD (eq.blocks.length -
              1) 0)).length) ∧
          (σ (eq.blocks.getD (eq.blocks.length - 1) 0)).length ≤ eq.target.length := by
      intro eq heq
      have hblks_ne : eq.blocks ≠ [] := (hwf eq heq).2
      rcases List.eq_nil_or_concat eq.blocks with hnil | ⟨init, bL, hbl⟩
      · exact absurd hnil hblks_ne
      have hgetL : eq.blocks.getD (eq.blocks.length - 1) 0 = bL := by
        simp [hbl, List.getD_eq_getElem?_getD]
      have hsat_eq : evalBlocks σ eq.blocks = eq.target := hsat eq heq
      rw [hbl, List.concat_eq_append, evalBlocks_append, evalBlocks_cons, evalBlocks_nil,
        List.append_nil] at hsat_eq
      have hlen_eq : eq.target.length = (evalBlocks σ init).length + (σ bL).length := by
        rw [← hsat_eq, List.length_append]
      rw [hgetL]
      refine ⟨?_, by omega⟩
      rw [← hsat_eq, List.length_append, Nat.add_sub_cancel, List.drop_left]
    refine ⟨τ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    constructor
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro p hp
      have hp_lt : p < k := List.mem_range.1 hp
      have hb_mem : bs.getD p 0 ∈ sys.blockVars := by
        simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
        exact List.getElem_mem hp_lt
      have hlen_pos : 1 ≤ (σ (bs.getD p 0)).length :=
        List.length_pos_iff_ne_nil.2 (hne _ hb_mem)
      have hlen_le_t : (σ (bs.getD p 0)).length ≤ t := by
        obtain ⟨eq, heq, hb_eq⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb_mem
        obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hb_eq
        have hsat_eq : evalBlocks σ eq.blocks = eq.target := hsat eq heq
        rw [hsp, evalBlocks_append, evalBlocks_cons] at hsat_eq
        have h1 : (σ (bs.getD p 0)).length ≤ eq.target.length := by
          rw [← hsat_eq, List.length_append, List.length_append]; omega
        exact h1.trans (sys.target_length_le_maxTargetLen heq)
      simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        hτ_val p 0 (Nat.zero_le _), hτ_val p t le_rfl]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa only [beq_iff_eq, decide_eq_false_iff_not, Nat.le_zero, List.length_eq_zero_iff]
          using hne _ hb_mem
      · simpa only [beq_iff_eq, decide_eq_true_eq] using hlen_le_t
      · rw [CNF.eval_map_eq_true_iff]
        intro ℓ hℓ
        have hℓ_lt : ℓ < t := List.mem_range.1 hℓ
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          hτ_val p ℓ (Nat.le_of_lt hℓ_lt), hτ_val p (ℓ + 1) hℓ_lt, Bool.or_eq_true, beq_iff_eq,
          decide_eq_false_iff_not, decide_eq_true_eq]
        omega
      · rw [CNF.eval_map_eq_true_iff]
        intro ℓ hℓ
        simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hℓ
        obtain ⟨hℓ_lt, hinv⟩ := hℓ
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          hτ_val p (ℓ + 1) hℓ_lt, hτ_val p ℓ (Nat.le_of_lt hℓ_lt), Bool.or_eq_true, beq_iff_eq,
          decide_eq_false_iff_not, decide_eq_true_eq]
        by_contra hcon
        push Not at hcon
        have hlen_eq : (σ (bs.getD p 0)).length = ℓ + 1 := by omega
        have hval : isValidLengthBool sys (bs.getD p 0) (ℓ + 1) = true := by
          rw [isValidLengthBool_eq_true_iff]
          refine ⟨fun eq heq hb ↦ ?_, fun eq heq hb ↦ ?_, fun u hu v hv ↦ ?_⟩
          · have := (hσ_head eq heq).2; rw [hb, hlen_eq] at this; exact this
          · have := (hσ_last eq heq).2; rw [hb, hlen_eq] at this; exact this
          · have hmem_eq : ∀ w ∈ borderSubstrings sys (bs.getD p 0) (ℓ + 1), w =
            σ (bs.getD p 0) := by
              intro w hw
              simp only [borderSubstrings_eq, List.mem_append, List.mem_map, List.mem_filter,
                beq_iff_eq] at hw
              rcases hw with ⟨eq, ⟨heq, hb⟩, rfl⟩ | ⟨eq, ⟨heq, hb⟩, rfl⟩
              · have := (hσ_head eq heq).1; rw [hb, hlen_eq] at this; exact this.symm
              · have := (hσ_last eq heq).1; rw [hb, hlen_eq] at this; exact this.symm
            rw [hmem_eq u hu, hmem_eq v hv]
        rw [hval] at hinv; exact Bool.noConfusion hinv
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro eq heq
      set m := eq.blocks.length
      set L := eq.target.length
      have hL_le : L ≤ t := sys.target_length_le_maxTargetLen heq
      have hm_pos : 1 ≤ m := List.length_pos_iff_ne_nil.2 (hwf eq heq).2
      have h0_mem : eq.blocks.getD 0 0 ∈ bs := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_pos, Option.getD_some]
        exact StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, List.getElem_mem hm_pos⟩
      have hL_mem : eq.blocks.getD (m - 1) 0 ∈ bs := by
        have hm1 : m - 1 < m := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
        exact StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, List.getElem_mem hm1⟩
      obtain ⟨_, hp_eq⟩ := idxOfNat_eq sys.nodup_blockVars h0_mem
      obtain ⟨_, hq_eq⟩ := idxOfNat_eq sys.nodup_blockVars hL_mem
      set p := idxOfNat bs (eq.blocks.getD 0 0)
      set q := idxOfNat bs (eq.blocks.getD (m - 1) 0)
      by_cases hm1 : m = 1
      · simp only [hm1, beq_self_eq_true, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk]
        have hbl : eq.blocks = [eq.blocks.getD 0 0] := by
          rcases h : eq.blocks with _ | ⟨a, rest⟩
          · simp [m, h] at hm1
          · cases rest with
            | nil => simp
            | cons _ _ => simp [m, h] at hm1
        have hsat_eq : evalBlocks σ eq.blocks = eq.target := hsat eq heq
        rw [hbl, evalBlocks_cons, evalBlocks_nil, List.append_nil] at hsat_eq
        have hσp_len : (σ (bs.getD p 0)).length = L := by
          rw [hp_eq, hsat_eq]
        have hL_pos : 1 ≤ L := by
          have := List.length_pos_iff_ne_nil.2 (hne _ h0_mem)
          rw [← hp_eq] at this; dsimp only [bs] at hσp_len; omega
        rw [hτ_val p (L - 1) (by omega), hτ_val p L hL_le, hσp_len]
        simp [show ¬L ≤ L - 1 by omega]
      · have hm_ge2 : 2 ≤ m := by omega
        simp only [beq_eq_false_iff_ne.2 hm1, Bool.false_eq_true, ↓reduceIte, CNF.eval_append,
          Bool.and_eq_true]
        have hsum_eq : ∃ mid : List ℕ, mid.length = m - 2 ∧
            eq.blocks = [eq.blocks.getD 0 0] ++ mid ++ [eq.blocks.getD (m - 1) 0] := by
          rcases h : eq.blocks with _ | ⟨a, rest⟩
          · simp [m, h] at hm_ge2
          · have hrest_ne : rest ≠ [] := by
              intro hn; rw [hn] at h; simp [m, h] at hm_ge2
            rcases List.eq_nil_or_concat rest with hnil | ⟨mid, b, hrest⟩
            · exact absurd hnil hrest_ne
            have hm_eq : m = mid.length + 2 := by
              have := congrArg List.length h
              simp only [hrest, List.length_cons, List.concat_eq_append, List.length_append] at this
              dsimp only [m]; omega
            refine ⟨mid, by omega, ?_⟩
            have h0 : (a :: rest).getD 0 0 = a := rfl
            have hlast : (a :: rest).getD (m - 1) 0 = b := by
              have hml : m - 1 = mid.length + 1 := by omega
              simp [hrest, hml, List.concat_eq_append, List.getD_eq_getElem?_getD]
            rw [h0, hlast, hrest, List.concat_eq_append]; simp
        obtain ⟨mid, hmid_len, hbl_split⟩ := hsum_eq
        have hsat_eq : evalBlocks σ eq.blocks = eq.target := hsat eq heq
        rw [hbl_split, evalBlocks_append, evalBlocks_append, evalBlocks_cons, evalBlocks_nil,
          evalBlocks_cons, evalBlocks_nil, List.append_nil, List.append_nil] at hsat_eq
        have hL_sum : (σ (bs.getD p 0)).length + (evalBlocks σ mid).length +
            (σ (bs.getD q 0)).length = L := by
          dsimp only [L]
          rw [hp_eq, hq_eq, ← hsat_eq, List.length_append, List.length_append]
        have hmid_ge : m - 2 ≤ (evalBlocks σ mid).length := by
          rw [← hmid_len]
          simp only [evalBlocks_eq_flatMap]
          rw [List.length_flatMap]
          have hge : ∀ ls : List ℕ, (∀ b ∈ ls, 1 ≤ (σ b).length) →
              ls.length ≤ (ls.map fun b ↦ (σ b).length).sum := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons a as ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have := hls a List.mem_cons_self
              have := ih fun x hx ↦ hls x (List.mem_cons_of_mem a hx)
              omega
          exact hge mid fun b hb ↦ List.length_pos_iff_ne_nil.2 (hne b
            (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, by rw [hbl_split]; simp [hb]⟩))
        have hq_pos : 1 ≤ (σ (bs.getD q 0)).length := by
          rw [hq_eq]; exact List.length_pos_iff_ne_nil.2 (hne _ hL_mem)
        constructor
        · split_ifs with hm2
          · have hm2' : m = 2 := beq_iff_eq.1 hm2
            have hmid_nil : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hmid_nil, evalBlocks_nil, List.length_nil, Nat.add_zero] at hL_sum
            rw [CNF.eval_map_eq_true_iff]
            intro ℓ hℓ
            have hℓ_lt : ℓ < L := List.mem_range.1 hℓ
            simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              hτ_val p ℓ (by omega), hτ_val q (L - 1 - ℓ) (by omega), Bool.or_eq_true, beq_iff_eq,
              decide_eq_false_iff_not]
            omega
          · rfl
        · rw [CNF.eval_map_eq_true_iff]
          intro ℓ hℓ
          have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.1 (List.mem_range.1 hℓ)
          split_ifs with hfit
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              hτ_val p ℓ (hℓ_le.trans hL_le), hτ_val q (L + 1 - m - ℓ) (by omega),
              Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
            omega
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              hτ_val p ℓ (hℓ_le.trans hL_le), beq_iff_eq, decide_eq_true_eq]
            omega
  · simp only [borderBlocksToTwoSAT_eq] at hsat
    split_ifs at hsat with hbad
    · obtain ⟨τ, hτ⟩ := hsat
      simp at hτ
    · have hgood : (wellFormedBool sys && hasOnlyBorderBlocksBool sys &&
          sys.equations.all fun eq ↦ decide (eq.blocks.length ≤ eq.target.length)) = true := by
        cases h : (wellFormedBool sys && hasOnlyBorderBlocksBool sys &&
            sys.equations.all fun eq ↦ decide (eq.blocks.length ≤ eq.target.length))
        · simp [h] at hbad
        · rfl
      simp only [Bool.and_eq_true, wellFormedBool_eq_true_iff,
        hasOnlyBorderBlocksBool_eq_true_iff, List.all_eq_true, decide_eq_true_eq] at hgood
      obtain ⟨⟨hwf, hbord⟩, hlen_ok⟩ := hgood
      obtain ⟨τ, hτ⟩ := hsat
      rw [CNF.eval_append, Bool.and_eq_true] at hτ
      obtain ⟨hτ_blk, hτ_eq⟩ := hτ
      rw [CNF.eval_flatMap_eq_true_iff] at hτ_blk hτ_eq
      set bs := sys.blockVars
      set k := bs.length
      set t := sys.maxTargetLen
      have hτ_mono : ∀ p < k, ∀ ℓ₁ ℓ₂, ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ t →
          τ (borderVarId t p ℓ₁) = true → τ (borderVarId t p ℓ₂) = true := by
        intro p hp ℓ₁ ℓ₂ h12 h2t h1
        have hblkp := hτ_blk p (List.mem_range.2 hp)
        simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Bool.and_eq_true] at hblkp
        have hstep := (CNF.eval_map_eq_true_iff _ _ _).1 hblkp.1.2
        have hind : ∀ d : ℕ, ℓ₁ + d ≤ t → τ (borderVarId t p (ℓ₁ + d)) = true := by
          intro d hd
          induction d with
          | zero => simpa using h1
          | succ d ih =>
            have hprev := ih (by omega)
            have hcl := hstep (ℓ₁ + d) (List.mem_range.2 (by omega))
            simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, hprev,
              Bool.or_eq_true, beq_iff_eq] at hcl
            rcases hcl with hfalse | htrue
            · exact absurd hfalse Bool.noConfusion
            · simpa [Nat.add_assoc] using htrue
        simpa [show ℓ₁ + (ℓ₂ - ℓ₁) = ℓ₂ by omega] using hind (ℓ₂ - ℓ₁) (by omega)
      have hex_min : ∀ p < k, ∃ ℓ ≤ t, 1 ≤ ℓ ∧ τ (borderVarId t p ℓ) = true ∧
          τ (borderVarId t p (ℓ - 1)) = false ∧ isValidLengthBool sys (bs.getD p 0) ℓ = true := by
        intro p hp
        have hblkp := hτ_blk p (List.mem_range.2 hp)
        simp only [CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Literal.eval_mk, beq_iff_eq] at hblkp
        have h0 : τ (borderVarId t p 0) = false := hblkp.1.1.1
        have ht : τ (borderVarId t p t) = true := hblkp.1.1.2
        have hval_cl := (CNF.eval_map_eq_true_iff _ _ _).1 hblkp.2
        classical
        have hex : ∃ ℓ, τ (borderVarId t p ℓ) = true := ⟨t, ht⟩
        let ℓ := Nat.find hex
        have hℓ_true : τ (borderVarId t p ℓ) = true := Nat.find_spec hex
        have hℓ_le : ℓ ≤ t := Nat.find_min' hex ht
        have hℓ_pos : 1 ≤ ℓ := by
          by_contra hle0
          have hℓ0 : ℓ = 0 := by omega
          rw [hℓ0, h0] at hℓ_true
          exact Bool.noConfusion hℓ_true
        have hℓ_prev : τ (borderVarId t p (ℓ - 1)) = false := by
          have hmin : ¬τ (borderVarId t p (ℓ - 1)) = true := Nat.find_min hex (by omega)
          exact Bool.eq_false_iff.2 hmin
        have hvalid : isValidLengthBool sys (bs.getD p 0) ℓ = true := by
          by_contra hnv
          have hnv' : !(isValidLengthBool sys (bs.getD p 0) ((ℓ - 1) + 1)) = true := by
            rw [show ℓ - 1 + 1 = ℓ by omega, Bool.not_eq_true']
            exact Bool.eq_false_iff.2 hnv
          have hcl := hval_cl (ℓ - 1) (List.mem_filter.2 ⟨List.mem_range.2 (by omega), hnv'⟩)
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
            show ℓ - 1 + 1 = ℓ by omega, hℓ_true, hℓ_prev, Bool.or_eq_true, beq_iff_eq] at hcl
          rcases hcl with h | h <;> exact Bool.noConfusion h
        exact ⟨ℓ, hℓ_le, hℓ_pos, hℓ_true, hℓ_prev, hvalid⟩
      classical
      choose! lenFn hlen_le hlen_pos hlen_true hlen_prev hlen_valid using hex_min
      have hlen_le_iff : ∀ p < k, ∀ ℓ ≤ t, τ (borderVarId t p ℓ) = true ↔ lenFn p ≤ ℓ := by
        intro p hp ℓ hℓ
        constructor
        · intro htrue
          by_contra hlt
          have hle : ℓ ≤ lenFn p - 1 := by omega
          have := hτ_mono p hp ℓ (lenFn p - 1) hle (by have := hlen_le p hp; omega) htrue
          rw [hlen_prev p hp] at this
          exact Bool.noConfusion this
        · intro hle
          exact hτ_mono p hp (lenFn p) ℓ hle hℓ (hlen_true p hp)
      -- Define border assignment for all blocks, and override interior joker blocks per equation
      let σBorder : ℕ → List ℕ := fun b ↦
        if hb : b ∈ bs then
          let p := idxOfNat bs b
          match borderSubstrings sys b (lenFn p) with
          | [] => [0]
          | s :: _ => s
        else [0]
      have hσBorder_eq : ∀ eq ∈ sys.equations,
          let p := idxOfNat bs (eq.blocks.getD 0 0)
          let q := idxOfNat bs (eq.blocks.getD (eq.blocks.length - 1) 0)
          lenFn p ≤ eq.target.length ∧ lenFn q ≤ eq.target.length ∧
            σBorder (eq.blocks.getD 0 0) = eq.target.take (lenFn p) ∧
            σBorder (eq.blocks.getD (eq.blocks.length - 1) 0) =
              eq.target.drop (eq.target.length - lenFn q) := by
        intro eq heq
        have hm_pos : 1 ≤ eq.blocks.length := List.length_pos_iff_ne_nil.2 (hwf eq heq).2
        have h0_mem : eq.blocks.getD 0 0 ∈ bs := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_pos, Option.getD_some]
          exact StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, List.getElem_mem hm_pos⟩
        have hL_mem : eq.blocks.getD (eq.blocks.length - 1) 0 ∈ bs := by
          have hm1 : eq.blocks.length - 1 < eq.blocks.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
          exact StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, List.getElem_mem hm1⟩
        obtain ⟨hp_lt, hp_eq⟩ := idxOfNat_eq sys.nodup_blockVars h0_mem
        obtain ⟨hq_lt, hq_eq⟩ := idxOfNat_eq sys.nodup_blockVars hL_mem
        have hv_p := (isValidLengthBool_eq_true_iff sys _ _).1 (hp_eq ▸ hlen_valid _ hp_lt)
        have hv_q := (isValidLengthBool_eq_true_iff sys _ _).1 (hq_eq ▸ hlen_valid _ hq_lt)
        refine ⟨hv_p.1 eq heq rfl, hv_q.2.1 eq heq rfl, ?_, ?_⟩
        · have hmem_take : eq.target.take (lenFn (idxOfNat bs (eq.blocks.getD 0 0))) ∈
              borderSubstrings sys (eq.blocks.getD 0 0) (lenFn (idxOfNat bs (eq.blocks.getD 0 0)))
                := by
            simp only [borderSubstrings_eq, List.mem_append, List.mem_map, List.mem_filter,
              beq_iff_eq]
            exact Or.inl ⟨eq, ⟨heq, rfl⟩, rfl⟩
          simp only [σBorder, h0_mem, ↓reduceDIte]
          cases hstr : borderSubstrings sys (eq.blocks.getD 0 0)
            (lenFn (idxOfNat bs (eq.blocks.getD 0 0))) with
          | nil => rw [hstr] at hmem_take; simp at hmem_take
          | cons s rest =>
            exact hv_p.2.2 s (hstr ▸ List.mem_cons_self) _ hmem_take
        · have hmem_drop : eq.target.drop (eq.target.length -
          lenFn (idxOfNat bs (eq.blocks.getD (eq.blocks.length - 1) 0))) ∈
              borderSubstrings sys (eq.blocks.getD (eq.blocks.length - 1) 0)
                (lenFn (idxOfNat bs (eq.blocks.getD (eq.blocks.length - 1) 0))) := by
            simp only [borderSubstrings_eq, List.mem_append, List.mem_map, List.mem_filter,
              beq_iff_eq]
            exact Or.inr ⟨eq, ⟨heq, rfl⟩, rfl⟩
          simp only [σBorder, hL_mem, ↓reduceDIte]
          cases hstr : borderSubstrings sys (eq.blocks.getD (eq.blocks.length - 1) 0)
              (lenFn (idxOfNat bs (eq.blocks.getD (eq.blocks.length - 1) 0))) with
          | nil => rw [hstr] at hmem_drop; simp at hmem_drop
          | cons s rest =>
            exact hv_q.2.2 s (hstr ▸ List.mem_cons_self) _ hmem_drop
      -- Show length constraints for every equation from `hτ_eq`
      have heq_lens : ∀ eq ∈ sys.equations,
          let m := eq.blocks.length
          let L := eq.target.length
          let p := idxOfNat bs (eq.blocks.getD 0 0)
          let q := idxOfNat bs (eq.blocks.getD (m - 1) 0)
          (m = 1 → lenFn p = L) ∧
          (m = 2 → lenFn p + lenFn q = L) ∧
          (3 ≤ m → lenFn p + lenFn q + (m - 2) ≤ L) := by
        intro eq heq
        set m := eq.blocks.length
        set L := eq.target.length
        have hL_le : L ≤ t := sys.target_length_le_maxTargetLen heq
        have hm_pos : 1 ≤ m := List.length_pos_iff_ne_nil.2 (hwf eq heq).2
        have hm_le_L : m ≤ L := hlen_ok eq heq
        have h0_mem : eq.blocks.getD 0 0 ∈ bs := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_pos, Option.getD_some]
          exact StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, List.getElem_mem hm_pos⟩
        have hL_mem : eq.blocks.getD (m - 1) 0 ∈ bs := by
          have hm1 : m - 1 < m := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
          exact StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, List.getElem_mem hm1⟩
        obtain ⟨hp_lt, _⟩ := idxOfNat_eq sys.nodup_blockVars h0_mem
        obtain ⟨hq_lt, _⟩ := idxOfNat_eq sys.nodup_blockVars hL_mem
        set p := idxOfNat bs (eq.blocks.getD 0 0)
        set q := idxOfNat bs (eq.blocks.getD (m - 1) 0)
        have hcl := hτ_eq eq heq
        have hlp_pos : 1 ≤ lenFn p := hlen_pos p hp_lt
        have hlq_pos : 1 ≤ lenFn q := hlen_pos q hq_lt
        have hlp_leL : lenFn p ≤ L := (hσBorder_eq eq heq).1
        refine ⟨fun hm1 ↦ ?_, fun hm2 ↦ ?_, fun hm3 ↦ ?_⟩
        · simp only [show eq.blocks.length = 1 from hm1, beq_self_eq_true, ↓reduceIte,
            CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
            Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq] at hcl
          have h1 : ¬lenFn p ≤ L - 1 := by
            intro hle
            have := (hlen_le_iff p hp_lt (L - 1) (by omega)).2 hle
            rw [hcl.1] at this; exact Bool.noConfusion this
          have h2 : lenFn p ≤ L := (hlen_le_iff p hp_lt L hL_le).1 hcl.2
          omega
        · simp only [show eq.blocks.length = 2 from hm2, beq_iff_eq, OfNat.ofNat_ne_one,
            ↓reduceIte, CNF.eval_append, Bool.and_eq_true] at hcl
          have hcTwo := (CNF.eval_map_eq_true_iff _ _ _).1 hcl.1
          have hcSmall := (CNF.eval_map_eq_true_iff _ _ _).1 hcl.2
          have hsmall_inst := hcSmall (lenFn p - 1) (List.mem_range.2 (by omega))
          have hfit : lenFn p - 1 + 2 ≤ eq.target.length + 1 := by omega
          have hprev_p : τ (borderVarId t (idxOfNat bs (eq.blocks.getD 0 0)) (lenFn p - 1)) =
              false := hlen_prev p hp_lt
          simp only [hfit, ↓reduceIte, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
            Literal.eval_mk, hprev_p, Bool.or_eq_true, beq_iff_eq] at hsmall_inst
          have hq_eq : idxOfNat bs (eq.blocks.getD (2 - 1) 0) = q := by dsimp only [q]; rw [hm2]
          have hupper : lenFn q ≤ L - lenFn p := by
            rcases hsmall_inst with h | h
            · exact absurd h Bool.noConfusion
            · rw [hq_eq] at h
              have := (hlen_le_iff q hq_lt (L + 1 - 2 - (lenFn p - 1)) (by omega)).1 h
              omega
          have htwo_inst := hcTwo (lenFn p) (List.mem_range.2 (by omega))
          have htrue_p : τ (borderVarId t (idxOfNat bs (eq.blocks.getD 0 0)) (lenFn p)) =
              true := hlen_true p hp_lt
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
            htrue_p, Bool.or_eq_true, beq_iff_eq] at htwo_inst
          have hlower : ¬lenFn q ≤ L - 1 - lenFn p := by
            rcases htwo_inst with h | h
            · exact absurd h Bool.noConfusion
            · intro hle
              rw [hq_eq] at h
              have := (hlen_le_iff q hq_lt (L - 1 - lenFn p) (by omega)).2 hle
              rw [h] at this; exact Bool.noConfusion this
          change lenFn p + lenFn q = L
          omega
        · have hm_ne1 : eq.blocks.length ≠ 1 := by dsimp only [m] at hm3; omega
          simp only [beq_eq_false_iff_ne.2 hm_ne1, Bool.false_eq_true, ↓reduceIte,
            CNF.eval_append, Bool.and_eq_true] at hcl
          have hcSmall := (CNF.eval_map_eq_true_iff _ _ _).1 hcl.2
          have hsmall_inst := hcSmall (lenFn p - 1) (List.mem_range.2 (by omega))
          have hprev_p : τ (borderVarId t (idxOfNat bs (eq.blocks.getD 0 0)) (lenFn p - 1)) =
              false := hlen_prev p hp_lt
          split_ifs at hsmall_inst with hfit
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              hprev_p, Bool.or_eq_true, beq_iff_eq] at hsmall_inst
            rcases hsmall_inst with h | h
            · exact absurd h Bool.noConfusion
            · have hle_q := (hlen_le_iff q hq_lt (L + 1 - m - (lenFn p - 1)) (by omega)).1 h
              have hq_def : q = idxOfNat bs (eq.blocks.getD (m - 1) 0) := rfl
              rw [← hq_def]
              omega
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              hprev_p, beq_iff_eq] at hsmall_inst
            exact absurd hsmall_inst Bool.noConfusion
      -- Build the full assignment `σ` assigning interior jokers to the middle slice of their unique
      -- equation
      let isInterior (b : ℕ) : Prop :=
        ∃ (i : ℕ) (hi : i < sys.equations.length) (r : ℕ) (hr : r < sys.equations[i].blocks.length),
          0 < r ∧ r + 1 < sys.equations[i].blocks.length ∧ sys.equations[i].blocks[r] = b
      have hinterior_uniq : ∀ (i₁ : ℕ) (hi₁ : i₁ < sys.equations.length)
          (r₁ : ℕ) (hr₁ : r₁ < sys.equations[i₁].blocks.length)
          (i₂ : ℕ) (hi₂ : i₂ < sys.equations.length)
          (r₂ : ℕ) (hr₂ : r₂ < sys.equations[i₂].blocks.length),
          0 < r₁ → r₁ + 1 < sys.equations[i₁].blocks.length →
          sys.equations[i₁].blocks[r₁] = sys.equations[i₂].blocks[r₂] → i₁ = i₂ ∧ r₁ = r₂ := by
        intro i₁ hi₁ r₁ hr₁ i₂ hi₂ r₂ hr₂ h0₁ h1₁ heq_b
        have hjok : sys.occCount sys.equations[i₁].blocks[r₁] = 1 :=
          hbord sys.equations[i₁] (List.getElem_mem hi₁) r₁ hr₁ h0₁ h1₁
        set b := sys.equations[i₁].blocks[r₁]
        have hcount_flat : ∀ (l : List StringEquation) (a : ℕ),
            (l.flatMap StringEquation.blocks).count a = (l.map fun e ↦ e.blocks.count a).sum := by
          intro l a
          induction l with
          | nil => simp
          | cons e es ih => simp [List.flatMap_cons, List.count_append, ih]
        have hcnt_sum : (sys.equations.map fun e ↦ e.blocks.count b).sum = 1 := by
          simpa [StringEquationsSystem.occCount_eq, hcount_flat] using hjok
        have hhi : i₁ = i₂ := by
          by_contra hne_i
          have h1 : 1 ≤ sys.equations[i₁].blocks.count b :=
            List.count_pos_iff.2 (List.getElem_mem hr₁)
          have h2 : 1 ≤ sys.equations[i₂].blocks.count b :=
            List.count_pos_iff.2 (heq_b ▸ List.getElem_mem hr₂)
          have htwo : ∀ (ls : List ℕ) (u v : ℕ) (hu : u < ls.length) (hv : v < ls.length),
              u ≠ v → ls[u] + ls[v] ≤ ls.sum := by
            intro ls
            induction ls with
            | nil => intro u _ hu; simp at hu
            | cons a as ih =>
              intro u v hu hv huv
              cases u with
              | zero =>
                cases v with
                | zero => exact absurd rfl huv
                | succ v' =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
                  have := List.le_sum_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hv))
                  omega
              | succ u' =>
                cases v with
                | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
                  have := List.le_sum_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hu))
                  omega
                | succ v' =>
                  simp only [List.getElem_cons_succ, List.sum_cons]
                  have := ih u' v' (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv)
                    (by omega)
                  omega
          have hsum2 := htwo (sys.equations.map fun e ↦ e.blocks.count b) i₁ i₂
            (by simp [hi₁]) (by simp [hi₂]) hne_i
          simp only [List.getElem_map] at hsum2
          omega
        subst hhi
        refine ⟨rfl, ?_⟩
        have hcnt1 : sys.equations[i₁].blocks.count b ≤ 1 :=
          (List.le_sum_of_mem (List.mem_map.2 ⟨sys.equations[i₁], List.getElem_mem hi₁, rfl⟩)).trans
            (le_of_eq hcnt_sum)
        by_contra hne_r
        have hcnt_ge2 : ∀ (ls : List ℕ) (u v : ℕ) (hu : u < ls.length) (hv : v < ls.length),
            u ≠ v → ls[u] = b → ls[v] = b → 2 ≤ ls.count b := by
          intro ls
          induction ls with
          | nil => intro u _ hu; simp at hu
          | cons a as ih =>
            intro u v hu hv huv hau hav
            cases u with
            | zero =>
              cases v with
              | zero => exact absurd rfl huv
              | succ v' =>
                simp only [List.getElem_cons_zero] at hau
                simp only [List.getElem_cons_succ] at hav
                subst hau
                rw [List.count_cons_self]
                have := List.count_pos_iff.2 (hav ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hv))
                omega
            | succ u' =>
              cases v with
              | zero =>
                simp only [List.getElem_cons_succ] at hau
                simp only [List.getElem_cons_zero] at hav
                subst hav
                rw [List.count_cons_self]
                have := List.count_pos_iff.2 (hau ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hu))
                omega
              | succ v' =>
                rw [List.count_cons]
                have := ih u' v' (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv)
                  (by omega) hau hav
                omega
        have := hcnt_ge2 sys.equations[i₁].blocks r₁ r₂ hr₁ hr₂ hne_r rfl heq_b.symm
        omega
      let interiorPiece (eq : StringEquation) (r : ℕ) : List ℕ :=
        let m := eq.blocks.length
        let L := eq.target.length
        let lp := lenFn (idxOfNat bs (eq.blocks.getD 0 0))
        let lq := lenFn (idxOfNat bs (eq.blocks.getD (m - 1) 0))
        let mid := (eq.target.drop lp).take (L - lp - lq)
        if r + 2 < m then [mid.getD (r - 1) 0] else mid.drop (m - 3)
      let σ : ℕ → List ℕ := fun b ↦
        if h : isInterior b then
          let i := Classical.choose h
          let hi := Classical.choose (Classical.choose_spec h)
          let r := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
          interiorPiece sys.equations[i] r
        else
          σBorder b
      have hσ_interior : ∀ (i : ℕ) (hi : i < sys.equations.length)
          (r : ℕ) (hr : r < sys.equations[i].blocks.length),
          0 < r → r + 1 < sys.equations[i].blocks.length →
          σ sys.equations[i].blocks[r] = interiorPiece sys.equations[i] r := by
        intro i hi r hr h0 h1
        have h : isInterior sys.equations[i].blocks[r] := ⟨i, hi, r, hr, h0, h1, rfl⟩
        simp only [σ, h, ↓reduceDIte]
        have hr'_spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
        obtain ⟨hr', h0', h1', heq'⟩ := hr'_spec
        obtain ⟨hei, her⟩ := hinterior_uniq _ (Classical.choose (Classical.choose_spec h))
          _ hr' i hi r hr h0' h1' heq'
        have hcong : ∀ (i₁ : ℕ) (hi₁ : i₁ < sys.equations.length) (r₁ : ℕ),
            i₁ = i → r₁ = r →
              interiorPiece sys.equations[i₁] r₁ = interiorPiece sys.equations[i] r := by
          rintro _ _ _ rfl rfl; rfl
        exact hcong _ _ _ hei her
      have hσ_border : ∀ (i : ℕ) (hi : i < sys.equations.length)
          (r : ℕ) (hr : r < sys.equations[i].blocks.length),
          (r = 0 ∨ r + 1 = sys.equations[i].blocks.length) →
          σ sys.equations[i].blocks[r] = σBorder sys.equations[i].blocks[r] := by
        intro i hi r hr hbr
        have hnot : ¬isInterior sys.equations[i].blocks[r] := by
          rintro ⟨i', hi', r', hr', h0', h1', heq'⟩
          obtain ⟨hei, her⟩ := hinterior_uniq i' hi' r' hr' i hi r hr h0' h1' heq'
          subst hei; subst her; omega
        simp only [σ, hnot, ↓reduceDIte]
      refine ⟨hbord, hwf, σ, ?_, ?_⟩
      · intro b hb
        by_cases hint : isInterior b
        · obtain ⟨i, hi, r, hr, h0, h1, rfl⟩ := hint
          rw [hσ_interior i hi r hr h0 h1]
          unfold interiorPiece; dsimp only
          have hm3 : 3 ≤ sys.equations[i].blocks.length := by omega
          have hsum := (heq_lens sys.equations[i] (List.getElem_mem hi)).2.2 hm3
          have hlp_le := (hσBorder_eq sys.equations[i] (List.getElem_mem hi)).1
          split_ifs
          · simp
          · refine List.ne_nil_of_length_pos ?_
            simp only [List.length_drop, List.length_take]
            omega
        · have hb' : b ∈ bs := hb
          simp only [σ, hint, ↓reduceDIte, σBorder, hb']
          have hp_lt : idxOfNat bs b < k := (idxOfNat_eq sys.nodup_blockVars hb).1
          cases hstr : borderSubstrings sys b (lenFn (idxOfNat bs b)) with
          | nil => simp
          | cons s rest =>
            dsimp only
            have hs_mem : s ∈ borderSubstrings sys b (lenFn (idxOfNat bs b)) :=
              hstr ▸ List.mem_cons_self
            have hlp_pos : 1 ≤ lenFn (idxOfNat bs b) := hlen_pos _ hp_lt
            have hv := (isValidLengthBool_eq_true_iff sys _ _).1
              ((idxOfNat_eq sys.nodup_blockVars hb).2 ▸ hlen_valid _ hp_lt)
            simp only [borderSubstrings_eq, List.mem_append, List.mem_map, List.mem_filter,
              beq_iff_eq] at hs_mem
            rcases hs_mem with ⟨eq, ⟨heq, hb0⟩, hs_eq⟩ | ⟨eq, ⟨heq, hbL⟩, hs_eq⟩
            · have hle := hv.1 eq heq hb0
              rw [← hs_eq]
              exact List.ne_nil_of_length_pos (by simp only [List.length_take]; omega)
            · have hle := hv.2.1 eq heq hbL
              rw [← hs_eq]
              exact List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega)
      · intro eq heq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
        set e := sys.equations[i]
        set m := e.blocks.length
        have hm_i : m = sys.equations[i].blocks.length := rfl
        set L := e.target.length
        have hm_pos : 1 ≤ m := List.length_pos_iff_ne_nil.2 (hwf e heq).2
        have h0_eq : e.blocks.getD 0 0 = e.blocks[0] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_pos]
        have hL_eq : e.blocks.getD (m - 1) 0 = e.blocks[m - 1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m - 1 < m by omega)]
        obtain ⟨hlp_le, hlq_le, htake_eq, hdrop_eq⟩ := hσBorder_eq e heq
        obtain ⟨h1, h2, h3⟩ := heq_lens e heq
        set lp := lenFn (idxOfNat bs (e.blocks.getD 0 0))
        set lq := lenFn (idxOfNat bs (e.blocks.getD (m - 1) 0))
        have hσ0 : σ (e.blocks.getD 0 0) = e.target.take lp := by
          rw [h0_eq, hσ_border i hi 0 hm_pos (Or.inl rfl), ← h0_eq, htake_eq]
        have hσlast : σ (e.blocks.getD (m - 1) 0) = e.target.drop (L - lq) := by
          have hm1_lt : m - 1 < sys.equations[i].blocks.length := by omega
          have hm1_eq : m - 1 + 1 = sys.equations[i].blocks.length := by omega
          rw [hL_eq, hσ_border i hi (m - 1) hm1_lt (Or.inr hm1_eq), ← hL_eq, hdrop_eq]
        simp only [satisfiesEquation_iff]
        by_cases hm1 : m = 1
        · have hbl : e.blocks = [e.blocks.getD 0 0] := by
            rcases h : e.blocks with _ | ⟨a, rest⟩
            · simp [m, h] at hm1
            · cases rest with
              | nil => simp
              | cons _ _ => simp [m, h] at hm1
          rw [hbl, evalBlocks_cons, evalBlocks_nil, List.append_nil, hσ0, h1 hm1, List.take_length]
        · by_cases hm2 : m = 2
          · have hbl : e.blocks = [e.blocks.getD 0 0, e.blocks.getD (m - 1) 0] := by
              rcases h : e.blocks with _ | ⟨a, rest⟩
              · simp [m, h] at hm2
              · rcases rest with _ | ⟨b, rest'⟩
                · simp [m, h] at hm2
                · cases rest' with
                  | nil => simp [m, h]
                  | cons _ _ => simp [m, h] at hm2
            have hsum := h2 hm2
            rw [hbl, evalBlocks_cons, evalBlocks_cons, evalBlocks_nil, List.append_nil, hσ0, hσlast,
              show L - lq = lp by omega, List.take_append_drop]
          · have hm3 : 3 ≤ m := by omega
            have hsum := h3 hm3
            set mid := (e.target.drop lp).take (L - lp - lq)
            have hmid_len : mid.length = L - lp - lq := by
              simp only [mid, List.length_take, List.length_drop]; omega
            have hbl_split : e.blocks = [e.blocks.getD 0 0] ++
                ((List.range (m - 2)).map fun j ↦ e.blocks.getD (j + 1) 0) ++
                [e.blocks.getD (m - 1) 0] := by
              refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
              rcases Nat.eq_zero_or_pos r with rfl | hr_pos
              · simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, h0_eq]
              · by_cases hr_last : r = m - 1
                · subst hr_last
                  have hle_pre : ([e.blocks.getD 0 0] ++
                      ((List.range (m - 2)).map fun j ↦ e.blocks.getD (j + 1) 0)).length ≤
                        m - 1 := by
                    simp only [List.length_append, List.length_singleton, List.length_map,
                      List.length_range]; omega
                  rw [List.getElem_append_right hle_pre]
                  simp only [List.length_append, List.length_singleton, List.length_map,
                    List.length_range, show m - 1 - (1 + (m - 2)) = 0 by omega,
                    List.getElem_singleton, hL_eq]
                · have hlt_pre : r < ([e.blocks.getD 0 0] ++
                      ((List.range (m - 2)).map fun j ↦ e.blocks.getD (j + 1) 0)).length := by
                    simp only [List.length_append, List.length_singleton, List.length_map,
                      List.length_range]; omega
                  have hge1 : ([e.blocks.getD 0 0]).length ≤ r := by simp; omega
                  rw [List.getElem_append_left hlt_pre, List.getElem_append_right hge1]
                  simp only [List.length_singleton, List.getElem_map, List.getElem_range,
                    show r - 1 + 1 = r by omega, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hr, Option.getD_some]
            have hmid_eval : evalBlocks σ
                ((List.range (m - 2)).map fun j ↦ e.blocks.getD (j + 1) 0) = mid := by
              have hpiece_eq : ∀ j < m - 2,
                  σ (e.blocks.getD (j + 1) 0) =
                    if j + 1 < m - 2 then [mid.getD j 0] else mid.drop (m - 3) := by
                intro j hj
                have hj1_lt : j + 1 < sys.equations[i].blocks.length := by omega
                have hj2_lt : j + 1 + 1 < sys.equations[i].blocks.length := by omega
                have hget : e.blocks.getD (j + 1) 0 = sys.equations[i].blocks[j + 1] := by
                  simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1_lt]
                rw [hget, hσ_interior i hi (j + 1) hj1_lt (by omega) hj2_lt]
                unfold interiorPiece; dsimp only
                have hcond : (j + 1 + 2 < m) ↔ (j + 1 < m - 2) := by omega
                simp only [e, m, L, lp, lq, mid, hcond, Nat.add_sub_cancel]
              have hsplit_r : List.range (m - 2) = List.range (m - 3) ++ [m - 3] := by
                rw [show m - 2 = m - 3 + 1 by omega, List.range_succ]
              rw [hsplit_r, List.map_append, List.map_singleton, evalBlocks_append, evalBlocks_cons,
                evalBlocks_nil, List.append_nil, hpiece_eq (m - 3) (by omega),
                show (if m - 3 + 1 < m - 2 then [mid.getD (m - 3) 0] else mid.drop (m - 3)) =
                  mid.drop (m - 3) from by simp [show ¬(m - 3 + 1 < m - 2) by omega]]
              have hpre : evalBlocks σ
                  ((List.range (m - 3)).map fun j ↦ e.blocks.getD (j + 1) 0) =
                  mid.take (m - 3) := by
                simp only [evalBlocks_eq_flatMap]
                rw [List.flatMap_map,
                  List.flatMap_def]
                have hmap : ((List.range (m - 3)).map fun j ↦ σ (e.blocks.getD (j + 1) 0)) =
                    (mid.take (m - 3)).map fun a ↦ [a] := by
                  refine List.ext_getElem (by simp [hmid_len]; omega) fun j hj _ ↦ ?_
                  simp only [List.length_map, List.length_range] at hj
                  rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_take,
                    hpiece_eq j (by omega),
                    show (if j + 1 < m - 2 then [mid.getD j 0] else mid.drop (m - 3)) =
                      [mid.getD j 0] from by simp [show j + 1 < m - 2 by omega],
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]
                rw [hmap]
                clear hmap
                induction mid.take (m - 3) with
                | nil => simp
                | cons a as iha => simp [iha]
              rw [hpre, List.take_append_drop]
            rw [hbl_split, evalBlocks_append, evalBlocks_append, evalBlocks_cons, evalBlocks_nil,
              evalBlocks_cons, evalBlocks_nil, List.append_nil, List.append_nil, hσ0, hmid_eval,
              hσlast]
            have hdecomp : e.target.take lp ++ mid ++ e.target.drop (L - lq) = e.target := by
              have h1 : e.target.take lp ++ mid = e.target.take (L - lq) := by
                have h2 : mid = (e.target.take (L - lq)).drop lp := by
                  simp only [mid, List.drop_take]
                  rw [show L - lp - lq = L - lq - lp by omega]
                have h3 : e.target.take lp = (e.target.take (L - lq)).take lp := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rw [h2, h3, List.take_append_drop]
              rw [h1, List.take_append_drop]
            exact hdecomp


/-- **Proposition 8 (Part 1, `prop:P-border-blocks`, `arXiv:2104.14171`, §5)**:
`StringEquations` restricted to systems with only border blocks (`HasOnlyBorderBlocks`, i.e., every
interior block is a joker) belongs to `P` (both as an ambient language and on the restricted
subtype). -/
theorem prop_8_StringEquations_onlyBorderBlocks_mem_P :
    {sys : StringEquationsSystem | sys.HasOnlyBorderBlocks ∧ sys ∈ StringEquations} ∈
        P encStringEquations ∧
      {sys : {s : StringEquationsSystem // s.HasOnlyBorderBlocks} | sys.1 ∈ StringEquations} ∈
        P (encRestricted encStringEquations StringEquationsSystem.HasOnlyBorderBlocks) := by
  have hred : PolyTimeReducible encStringEquations encCNF
      {sys | sys.HasOnlyBorderBlocks ∧ sys ∈ StringEquations} TwoSAT :=
    ⟨borderBlocksToTwoSAT, computableInPolyTime_borderBlocksToTwoSAT,
      borderBlocksToTwoSAT_mem_iff⟩
  have hamb : {sys | sys.HasOnlyBorderBlocks ∧ sys ∈ StringEquations} ∈ P encStringEquations :=
    hred.mem_P TwoSAT.mem_P
  have hsub : PolyTimeReducible
      (encRestricted encStringEquations StringEquationsSystem.HasOnlyBorderBlocks) encCNF
      {sys | sys.1 ∈ StringEquations} TwoSAT :=
    ⟨fun s ↦ borderBlocksToTwoSAT s.1,
      computableInPolyTime_borderBlocksToTwoSAT.comp
        (computableInPolyTime_restricted_val ComputableInPolyTime.id'),
      fun s ↦ by rw [← borderBlocksToTwoSAT_mem_iff]; exact ⟨fun h ↦ ⟨s.2, h⟩, fun h ↦ h.2⟩⟩
  exact ⟨hamb, hsub.mem_P TwoSAT.mem_P⟩

/-- **Proposition 8 (Part 2, `prop:P-size2`, `arXiv:2104.14171`, §5)**:
`StringEquations` with equation size `c ≤ 2` belongs to `P` (both as an ambient language and on
the restricted subtype). -/
theorem prop_8_StringEquations_size2_mem_P :
    {sys : StringEquationsSystem | sys.maxEqSize ≤ 2 ∧ sys ∈ StringEquations} ∈
        P encStringEquations ∧
      {sys : {s : StringEquationsSystem // s.maxEqSize ≤ 2} | sys.1 ∈ StringEquations} ∈
        P (encRestricted encStringEquations fun s ↦ s.maxEqSize ≤ 2) := by
  have hred : PolyTimeReducible encStringEquations encCNF
      {sys | sys.maxEqSize ≤ 2 ∧ sys ∈ StringEquations} TwoSAT := by
    refine ⟨fun sys ↦ if decide (sys.maxEqSize ≤ 2) then borderBlocksToTwoSAT sys else [[]],
      ?_, fun sys ↦ ?_⟩
    · have hle2 := ComputableInPolyTime.unary_le'
        (computableInPolyTime_maxEqSize ComputableInPolyTime.id')
        (ComputableInPolyTime.const 2)
      exact ComputableInPolyTime.ite' hle2 computableInPolyTime_borderBlocksToTwoSAT
        (ComputableInPolyTime.const [[]])
    · by_cases hc : sys.maxEqSize ≤ 2
      · simp only [Set.mem_ofPred_eq, hc, decide_true, ↓reduceIte, true_and]
        rw [← borderBlocksToTwoSAT_mem_iff]
        exact ⟨fun h ↦ ⟨sys.hasOnlyBorderBlocks_of_maxEqSize_le_two hc, h⟩, fun h ↦ h.2⟩
      · simp only [Set.mem_ofPred_eq, hc, decide_false, Bool.false_eq_true, ↓reduceIte, false_and,
          false_iff, mem_TwoSAT, not_and]
        intro _ ⟨τ, hτ⟩
        simp at hτ
  have hamb : {sys | sys.maxEqSize ≤ 2 ∧ sys ∈ StringEquations} ∈ P encStringEquations :=
    hred.mem_P TwoSAT.mem_P
  have hsub : PolyTimeReducible
      (encRestricted encStringEquations fun s ↦ s.maxEqSize ≤ 2) encCNF
      {sys | sys.1 ∈ StringEquations} TwoSAT :=
    ⟨fun s ↦ borderBlocksToTwoSAT s.1,
      computableInPolyTime_borderBlocksToTwoSAT.comp
        (computableInPolyTime_restricted_val ComputableInPolyTime.id'),
      fun s ↦ by
        rw [← borderBlocksToTwoSAT_mem_iff]
        exact ⟨fun h ↦ ⟨s.1.hasOnlyBorderBlocks_of_maxEqSize_le_two s.2, h⟩, fun h ↦ h.2⟩⟩
  exact ⟨hamb, hsub.mem_P TwoSAT.mem_P⟩

/-- Non-vacuity witness for Proposition 8: a non-degenerate border-block system with an interior
joker (`c = 3`, `r = 2`, `k = 4`) and a non-degenerate size-`2` system (`c = 2`, `r = 2`, `k = 3`),
both satisfiable. -/
theorem prop_8_nonvacuous :
    (∃ sys : StringEquationsSystem,
        sys.HasOnlyBorderBlocks ∧ sys.maxEqSize = 3 ∧ sys.numEquations = 2 ∧
          sys ∈ StringEquations) ∧
      (∃ sys : StringEquationsSystem,
        sys.maxEqSize = 2 ∧ sys.numEquations = 2 ∧ sys.numBlocks = 3 ∧
          sys ∈ StringEquations) := by
  let sys1 : StringEquationsSystem := ⟨[⟨[0, 1, 2, 3], [0, 2, 1]⟩, ⟨[0, 1, 3], [0, 1]⟩]⟩
  let sys2 : StringEquationsSystem := ⟨[⟨[0, 1, 2], [0, 1]⟩, ⟨[0, 2], [0, 2]⟩]⟩
  refine ⟨⟨sys1, ?_, by decide, by decide, ?_⟩, ⟨sys2, by decide, by decide, by decide, ?_⟩⟩
  · intro eq heq q hq h0 h1
    simp only [sys1, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl
    · have hq1 : q = 1 := by simp at hq h1; omega
      subst hq1; change sys1.occCount 2 = 1; decide
    · simp at h1; omega
  · refine ⟨by simp [sys1, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
      fun b ↦ if b = 0 then [0, 1] else if b = 1 then [3] else [2],
      fun b _ ↦ by dsimp only; split_ifs <;> simp, fun eq heq ↦ ?_⟩
    simp only [sys1, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl <;> rfl
  · refine ⟨by simp [sys2, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
      fun b ↦ if b = 0 then [0] else if b = 1 then [1, 2] else [2],
      fun b _ ↦ by dsimp only; split_ifs <;> simp, fun eq heq ↦ ?_⟩
    simp only [sys2, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl <;> rfl

end Papers.arxiv_2104_14171
