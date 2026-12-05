module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.Soundness
import Mathlib.Data.List.Basic

/-!
# Unconditional Refutational Completeness of `MRes` and `MRes-R`

This module proves unconditional refutational completeness of Merge Resolution (`mres_complete`)
by induction on the quantifier prefix, and combines it with `theorem_3` and `claim_4` from
`Soundness.lean` to establish full soundness and refutational completeness of every proof system
in `MRes-R` (`mresR_complete`, Section 4.2 of `arXiv:2112.11044`, `samplepaper.tex:507-547`).

## Main results

- `Papers.arxiv_2112_11044.mres_complete`: every false well-formed closed prenex CNF QBF admits
  a valid `MRes` refutation.
- `Papers.arxiv_2112_11044.mresR_complete`: for every complete representation `R`, a well-formed
  closed prenex CNF QBF is false iff it admits an `MRes-R` refutation.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL

universe v

section Completeness

variable {V : Type v} [DecidableEq V]

/-- Restrict a CNF matrix by fixing variable `v` to Boolean value `b`. -/
private def restrictMatrix (φ : CNF V) (v : V) (b : Bool) : CNF V :=
  (φ.filter fun c ↦ (v, b) ∉ c).map (List.filter (· ≠ (v, !b)))

/-- Restricting a matrix preserves `WellFormed` after dropping the outermost variable. -/
private theorem wellFormed_restrict {v : V} {isEx : Bool} {qs : List (V × Bool)} {φ : CNF V}
    (hΦ : (PCNF.mk ((v, isEx) :: qs) φ).WellFormed) (b : Bool) :
    (PCNF.mk qs (restrictMatrix φ v b)).WellFormed := by
  have hnd : v ∉ qs.map Prod.fst ∧ (qs.map Prod.fst).Nodup := by
    simpa [PCNF.prefixVars_eq_map] using hΦ.nodup_prefix
  refine ⟨hnd.2, ?_, ?_⟩
  · intro c hc l hl
    simp only [restrictMatrix, List.mem_map, List.mem_filter] at hc
    obtain ⟨d, ⟨hdφ, hvd⟩, rfl⟩ := hc
    have ⟨hld, hlne⟩ := List.mem_filter.1 hl
    have hmem := hΦ.closed_matrix d hdφ l hld
    simp only [PCNF.prefixVars_eq_map, List.map_cons, List.mem_cons] at hmem
    rcases hmem with hlv | hqs
    · exfalso
      rcases l with ⟨w, pol⟩
      simp only at hlv
      subst hlv
      cases pol <;> cases b <;> simp_all
    · exact hqs
  · intro c hc
    simp only [restrictMatrix, List.mem_map, List.mem_filter] at hc
    obtain ⟨d, ⟨hdφ, _⟩, rfl⟩ := hc
    exact (hΦ.nonTaut_matrix d hdφ).subset fun _ hl ↦ (List.mem_filter.1 hl).1

/-- Semantic correspondence between `restrictMatrix` and `Function.update`. -/
private theorem eval_restrictMatrix {φ : CNF V} {v : V} {b : Bool} {σ : V → Bool}
    (hσ : σ v = b) : (restrictMatrix φ v b).eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    by_cases hvb : (v, b) ∈ c
    · exact (Clause.eval_eq_true_iff _ _).2 ⟨(v, b), hvb, hσ⟩
    · have hmem : c.filter (· ≠ (v, !b)) ∈ restrictMatrix φ v b :=
        List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using hvb⟩, rfl⟩
      obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff _ _).1 (h _ hmem)
      exact (Clause.eval_eq_true_iff _ _).2 ⟨l, (List.mem_filter.1 hl).1, hval⟩
  · intro h c hc
    simp only [restrictMatrix, List.mem_map, List.mem_filter] at hc
    obtain ⟨d, ⟨hdφ, _⟩, rfl⟩ := hc
    obtain ⟨l, hld, hval⟩ := (Clause.eval_eq_true_iff _ _).1 (h d hdφ)
    refine (Clause.eval_eq_true_iff _ _).2 ⟨l, List.mem_filter.2 ⟨hld, ?_⟩, hval⟩
    simp only [decide_eq_true_eq]
    rintro rfl
    rw [hσ] at hval
    cases b <;> cases hval

/-- Evaluating `quantify qs (QBF.ofCNF (restrictMatrix φ v b))` matches updating `v` to `b`. -/
private theorem eval_quantify_restrictMatrix {qs : List (V × Bool)} {φ : CNF V} {v : V} {b : Bool}
    (hv : v ∉ qs.map Prod.fst) (σ : V → Bool) :
    (PCNF.quantify qs (QBF.ofCNF (restrictMatrix φ v b))).eval σ =
      (PCNF.quantify qs (QBF.ofCNF φ)).eval (Function.update σ v b) := by
  induction qs generalizing σ with
  | nil =>
    simp only [PCNF.quantify_nil, QBF.eval_ofCNF]
    have hcongr : (restrictMatrix φ v b).eval σ =
        (restrictMatrix φ v b).eval (Function.update σ v b) := by
      apply CNF.eval_congr
      intro w hw
      rw [CNF.mem_vars] at hw
      obtain ⟨c, hc, pol, hl⟩ := hw
      simp only [restrictMatrix, List.mem_map, List.mem_filter] at hc
      obtain ⟨d, ⟨_, hvd⟩, rfl⟩ := hc
      have ⟨hld, hne⟩ := List.mem_filter.1 hl
      have hwv : w ≠ v := by
        rintro rfl
        cases pol <;> cases b <;> simp_all
      exact (Function.update_of_ne hwv _ _).symm
    rw [hcongr, eval_restrictMatrix (by simp)]
  | cons q qs ih =>
    rcases q with ⟨w, isEx⟩
    have hwv : w ≠ v := fun h ↦ hv (by simp [h])
    have hv' : v ∉ qs.map Prod.fst := fun h ↦ hv (by simp [h])
    have hswap : ∀ c : Bool,
        Function.update (Function.update σ w c) v b =
          Function.update (Function.update σ v b) w c := fun c ↦
      Function.update_comm hwv c b σ
    cases isEx
    · simp only [PCNF.quantify_cons_false, QBF.eval_all, ih hv', hswap]
    · simp only [PCNF.quantify_cons_true, QBF.eval_ex, ih hv', hswap]

/-- Choose a parent clause in `φ` for each clause of `restrictMatrix φ v b`. -/
private theorem exists_parent_restrict (φ : CNF V) (v : V) (b : Bool) (c : Clause V)
    (hc : c ∈ restrictMatrix φ v b) :
    ∃ d ∈ φ, (v, b) ∉ d ∧ d.filter (· ≠ (v, !b)) = c := by
  simp only [restrictMatrix, List.mem_map, List.mem_filter] at hc
  obtain ⟨d, ⟨hd, hnot⟩, heq⟩ := hc
  exact ⟨d, hd, by simpa using hnot, heq⟩

/-- Single-step helper for lifting an `MRes` derivation across an outermost universal `∀ u`. -/
private noncomputable def liftUnivStep (u : V) (φ : CNF V) (b : Bool)
    (prev : List (MResLine V)) (L : MResLine V) : MResLine V :=
  match L.step with
  | .axiomStep c =>
    let d := if h : c ∈ restrictMatrix φ u b then (exists_parent_restrict φ u b c h).choose else c
    let strat : V → MergeMap V := fun w ↦
      if w = u then MergeMap.leaf (PCNF.falsifyingLit d u) else L.strategy w
    ⟨L.clause, strat, .axiomStep d⟩
  | .resStep a bIdx x =>
    let uStrat : MergeMap V :=
      if ha : a < prev.length then
        if hb : bIdx < prev.length then
          have := Classical.propDecidable ((prev[a]'ha).strategy u = MergeMap.leaf (some b))
          if (prev[a]'ha).strategy u = MergeMap.leaf (some b) then
            MergeMap.leaf (some b)
          else
            (prev[bIdx]'hb).strategy u
        else MergeMap.leaf none
      else MergeMap.leaf none
    let strat : V → MergeMap V := fun w ↦ if w = u then uStrat else L.strategy w
    ⟨L.clause, strat, .resStep a bIdx x⟩

/-- Recursive helper lifting an `MRes` derivation across an outermost universal `∀ u`. -/
private noncomputable def liftUnivAux (u : V) (φ : CNF V) (b : Bool) (lines : List (MResLine V)) :
    (k : ℕ) → k ≤ lines.length → List (MResLine V)
  | 0, _ => []
  | k + 1, hk =>
    let prev := liftUnivAux u φ b lines k (Nat.le_of_succ_le hk)
    let L := lines[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    prev ++ [liftUnivStep u φ b prev L]

private theorem liftUnivAux_length (u : V) (φ : CNF V) (b : Bool) (lines : List (MResLine V)) :
    ∀ k (hk : k ≤ lines.length), (liftUnivAux u φ b lines k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [liftUnivAux, liftUnivAux_length u φ b lines k (Nat.le_of_succ_le hk)]

private theorem liftUnivAux_getElem_lt (u : V) (φ : CNF V) (b : Bool) (lines : List (MResLine V)) :
    ∀ k (hk : k ≤ lines.length) i (hi : i < k),
      (liftUnivAux u φ b lines k hk)[i]'(by rw [liftUnivAux_length]; exact hi) =
        (liftUnivAux u φ b lines (i + 1) (by omega))[i]'(by
          rw [liftUnivAux_length]; exact Nat.lt_succ_self i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    by_cases hik : i = k
    · subst hik; rfl
    · have hik' : i < k := by omega
      have hklen := liftUnivAux_length u φ b lines k (Nat.le_of_succ_le hk)
      simp only [liftUnivAux]
      rw [List.getElem_append_left (by omega)]
      exact liftUnivAux_getElem_lt u φ b lines k (Nat.le_of_succ_le hk) i hik'

/-- Lifting a refutation from `restrictMatrix φ u b` when `∀ u` is outermost. -/
private theorem lift_mres_univ {u : V} {qs : List (V × Bool)} {φ : CNF V} {b : Bool}
    (hΦ : (PCNF.mk ((u, false) :: qs) φ).WellFormed)
    {lines : List (MResLine V)}
    (hπ : MResRefutation (PCNF.mk qs (restrictMatrix φ u b)) lines) :
    ∃ lines' : List (MResLine V), MResRefutation (PCNF.mk ((u, false) :: qs) φ) lines' := by
  classical
  set Φ := PCNF.mk ((u, false) :: qs) φ
  set Φ' := PCNF.mk qs (restrictMatrix φ u b)
  have hnd : u ∉ qs.map Prod.fst := (List.nodup_cons.1 hΦ.nodup_prefix).1
  obtain ⟨hproof, hne, hlast⟩ := hπ
  let lines' := liftUnivAux u φ b lines lines.length le_rfl
  have hlen' : lines'.length = lines.length := liftUnivAux_length u φ b lines lines.length le_rfl
  have hclause : ∀ i (hi : i < lines.length),
      (lines'[i]'(by rw [hlen']; exact hi)).clause = (lines[i]'hi).clause := by
    intro i hi
    have hst := liftUnivAux_getElem_lt u φ b lines lines.length le_rfl i hi
    have hl := liftUnivAux_length u φ b lines i (by omega)
    simp only [lines', hst, liftUnivAux]
    rw [List.getElem_append_right (by omega)]
    simp only [hl, Nat.sub_self, List.getElem_cons_zero, liftUnivStep]
    cases (lines[i]'hi).step <;> rfl
  have hother : ∀ i (hi : i < lines.length) w, w ≠ u →
      (lines'[i]'(by rw [hlen']; exact hi)).strategy w = (lines[i]'hi).strategy w := by
    intro i hi w hwu
    have hst := liftUnivAux_getElem_lt u φ b lines lines.length le_rfl i hi
    have hl := liftUnivAux_length u φ b lines i (by omega)
    simp only [lines', hst, liftUnivAux]
    rw [List.getElem_append_right (by omega)]
    simp only [hl, Nat.sub_self, List.getElem_cons_zero, liftUnivStep]
    cases (lines[i]'hi).step <;> simp [hwu]
  have huForm : ∀ i (hi : i < lines.length),
      (lines'[i]'(by rw [hlen']; exact hi)).strategy u = MergeMap.leaf (some b) ∨
      (lines'[i]'(by rw [hlen']; exact hi)).strategy u = MergeMap.leaf none := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hst := liftUnivAux_getElem_lt u φ b lines lines.length le_rfl i hi
      have hv := hproof i hi
      have hl := liftUnivAux_length u φ b lines i (by omega)
      rcases hstep : (lines[i]'hi).step with c | ⟨a, bIdx, x⟩
      · rw [mresLineValid_axiomStep_iff hstep] at hv
        have hc : c ∈ restrictMatrix φ u b := hv.2.2.1
        set d := (exists_parent_restrict φ u b c hc).choose
        have hdSpec : d ∈ φ ∧ (u, b) ∉ d ∧ d.filter (· ≠ (u, !b)) = c :=
          (exists_parent_restrict φ u b c hc).choose_spec
        have hstratU : (lines'[i]'(by rw [hlen']; exact hi)).strategy u =
            MergeMap.leaf (PCNF.falsifyingLit d u) := by
          simp only [lines', hst, liftUnivAux]
          rw [List.getElem_append_right (by omega)]
          simp [hl, liftUnivStep, hstep, hc, d]
        rw [hstratU]
        have hnot : (u, b) ∉ d := hdSpec.2.1
        cases hb : b
        · simp only [hb] at hnot
          by_cases hneg : (u, true) ∈ d
          · exact Or.inl (by rw [PCNF.falsifyingLit_eq_some_false hneg])
          · exact Or.inr (by rw [PCNF.falsifyingLit_eq_none hneg hnot])
        · simp only [hb] at hnot
          by_cases hneg : (u, false) ∈ d
          · exact Or.inl (by rw [PCNF.falsifyingLit_eq_some_true hnot hneg])
          · exact Or.inr (by rw [PCNF.falsifyingLit_eq_none hnot hneg])
      · rw [mresLineValid_resStep_iff hstep] at hv
        obtain ⟨ha, hbIdx, -⟩ := hv.2.2
        have hstratU : (lines'[i]'(by rw [hlen']; exact hi)).strategy u =
            if (lines'[a]'(by rw [hlen']; omega)).strategy u = MergeMap.leaf (some b) then
              MergeMap.leaf (some b)
            else (lines'[bIdx]'(by rw [hlen']; omega)).strategy u := by
          simp only [lines', hst, liftUnivAux]
          rw [List.getElem_append_right (by omega)]
          simp only [hl, Nat.sub_self, List.getElem_cons_zero, liftUnivStep, hstep, ↓reduceIte,
            ha, hbIdx, ↓reduceDIte]
          have hga := (liftUnivAux_getElem_lt u φ b lines i (by omega) a ha).trans
            (liftUnivAux_getElem_lt u φ b lines lines.length le_rfl a (Nat.lt_trans ha hi)).symm
          have hgb := (liftUnivAux_getElem_lt u φ b lines i (by omega) bIdx hbIdx).trans
            (liftUnivAux_getElem_lt u φ b lines lines.length le_rfl bIdx
              (Nat.lt_trans hbIdx hi)).symm
          rw [hga, hgb]
        rw [hstratU]
        split_ifs
        · exact Or.inl rfl
        · exact ih bIdx hbIdx (Nat.lt_trans hbIdx hi)
  have hExEq : ∀ x, Φ.isExistential x ↔ Φ'.isExistential x := fun x ↦ by
    simp [Φ, Φ', PCNF.isExistential_iff_mem]
  refine ⟨lines', ⟨?_, ?_⟩⟩
  · intro i hi
    have hi₀ : i < lines.length := by omega
    have hv := hproof i hi₀
    have hcl := hclause i hi₀
    have hst := liftUnivAux_getElem_lt u φ b lines lines.length le_rfl i hi₀
    have hl := liftUnivAux_length u φ b lines i (by omega)
    rcases hstep : (lines[i]'hi₀).step with c | ⟨a, bIdx, x⟩
    · rw [mresLineValid_axiomStep_iff hstep] at hv
      obtain ⟨hnt, hex, hcMem, hCeq, hMstrat⟩ := hv
      have hcR : c ∈ restrictMatrix φ u b := hcMem
      set d := (exists_parent_restrict φ u b c hcR).choose
      have hdSpec : d ∈ φ ∧ (u, b) ∉ d ∧ d.filter (· ≠ (u, !b)) = c :=
        (exists_parent_restrict φ u b c hcR).choose_spec
      have hlineEq : lines'[i]'hi =
          ⟨(lines[i]'hi₀).clause,
            fun w ↦ if w = u then MergeMap.leaf (PCNF.falsifyingLit d u)
              else (lines[i]'hi₀).strategy w,
            .axiomStep d⟩ := by
        simp only [lines', hst, liftUnivAux]
        rw [List.getElem_append_right (by omega)]
        simp [hl, liftUnivStep, hstep, hcR, d]
      rw [mresLineValid_axiomStep_iff (by rw [hlineEq]), hlineEq]
      refine ⟨hnt, fun l hl' ↦ (hExEq l.1).2 (hex l hl'), hdSpec.1, ?_, fun w hw ↦ ?_⟩
      · rw [hCeq, ← hdSpec.2.2]
        simp only [PCNF.existentialSubclause_eq_filter, List.filter_filter]
        refine List.filter_congr fun l _ ↦ ?_
        by_cases hlu : l.1 = u
        · have hnotEx : ¬ Φ.isExistential l.1 := by
            rw [hlu]; exact fun h ↦ hΦ.not_existential_and_universal h List.mem_cons_self
          have hnotEx' : ¬ Φ'.isExistential l.1 := fun h ↦ hnotEx ((hExEq l.1).2 h)
          simp [hnotEx, hnotEx']
        · have hne : l ≠ (u, !b) := fun h ↦ hlu (congrArg Prod.fst h)
          simp [hne, hExEq]
      · by_cases hwu : w = u
        · subst hwu; simp
        · have hw' : Φ'.isUniversal w := by
            rcases List.mem_cons.1 hw with hEq | hmem
            · cases hEq; exact absurd rfl hwu
            · exact hmem
          simp only [hwu, ↓reduceIte, hMstrat w hw']
          congr 1
          have hmem : ∀ pol : Bool, (w, pol) ∈ c ↔ (w, pol) ∈ d := fun pol ↦ by
            rw [← hdSpec.2.2, List.mem_filter]
            simp [hwu]
          simp [PCNF.falsifyingLit_eq_ite, hmem true, hmem false]
    · rw [mresLineValid_resStep_iff hstep] at hv
      obtain ⟨hnt, hex, ha, hbIdx, hxEx, hxA, hxB, hCeq, hMrule⟩ := hv
      have hstep' : (lines'[i]'hi).step = .resStep a bIdx x := by
        simp only [lines', hst, liftUnivAux]
        rw [List.getElem_append_right (by omega)]
        simp [hl, liftUnivStep, hstep]
      rw [mresLineValid_resStep_iff hstep']
      refine ⟨hcl ▸ hnt, fun l hl' ↦ (hExEq l.1).2 (hex l (hcl ▸ hl')),
        ha, hbIdx, (hExEq x).2 hxEx,
        (hclause a (Nat.lt_trans ha hi₀)).symm ▸ hxA,
        (hclause bIdx (Nat.lt_trans hbIdx hi₀)).symm ▸ hxB,
        ?_, fun w hw ↦ ?_⟩
      · rw [hcl, hclause a (Nat.lt_trans ha hi₀), hclause bIdx (Nat.lt_trans hbIdx hi₀)]
        exact hCeq
      by_cases hwu : w = u
      · subst w
        left
        have hAu := huForm a (Nat.lt_trans ha hi₀)
        have hBu := huForm bIdx (Nat.lt_trans hbIdx hi₀)
        have hIu : (lines'[i]'hi).strategy u =
            if (lines'[a]'(by rw [hlen']; omega)).strategy u = MergeMap.leaf (some b) then
              MergeMap.leaf (some b)
            else
              (lines'[bIdx]'(by rw [hlen']; omega)).strategy u := by
          simp only [lines', hst, liftUnivAux]
          rw [List.getElem_append_right (by omega)]
          simp only [hl, Nat.sub_self, List.getElem_cons_zero, liftUnivStep, hstep, ↓reduceIte,
            ha, hbIdx, ↓reduceDIte]
          have hga := (liftUnivAux_getElem_lt u φ b lines i (by omega) a ha).trans
            (liftUnivAux_getElem_lt u φ b lines lines.length le_rfl a (Nat.lt_trans ha hi₀)).symm
          have hgb := (liftUnivAux_getElem_lt u φ b lines i (by omega) bIdx hbIdx).trans
            (liftUnivAux_getElem_lt u φ b lines lines.length le_rfl bIdx
              (Nat.lt_trans hbIdx hi₀)).symm
          rw [hga, hgb]
        rw [hIu]
        rcases hAu with hA1 | hA2 <;> rcases hBu with hB1 | hB2
        · rw [hA1, hB1]; simp only [↓reduceIte]
          exact Or.inl ⟨⟨MergeMap.Iso.refl _⟩, Or.inl rfl⟩
        · rw [hA1, hB2]; simp only [↓reduceIte]
          exact Or.inr (Or.inr ⟨MergeMap.isTrivial_leaf_none, rfl⟩)
        · rw [hA2, hB1]
          have hneLeaf : MergeMap.leaf (V := V) none ≠ MergeMap.leaf (some b) := by
            intro h; have := congrArg (fun M ↦ M.eval (fun _ ↦ false)) h; simp at this
          simp only [hneLeaf, ↓reduceIte]
          exact Or.inr (Or.inl ⟨MergeMap.isTrivial_leaf_none, rfl⟩)
        · rw [hA2, hB2]
          have hneLeaf : MergeMap.leaf (V := V) none ≠ MergeMap.leaf (some b) := by
            intro h; have := congrArg (fun M ↦ M.eval (fun _ ↦ false)) h; simp at this
          simp only [hneLeaf, ↓reduceIte]
          exact Or.inl ⟨⟨MergeMap.Iso.refl _⟩, Or.inl rfl⟩
      · have hw' : Φ'.isUniversal w := by
          rcases List.mem_cons.1 hw with hEq | hmem
          · cases hEq; exact absurd rfl hwu
          · exact hmem
        rw [hother i hi₀ w hwu, hother a (Nat.lt_trans ha hi₀) w hwu,
          hother bIdx (Nat.lt_trans hbIdx hi₀) w hwu]
        rcases hMrule w hw' with hsel | ⟨hlt, hite⟩
        · exact Or.inl hsel
        · right
          refine ⟨?_, hite⟩
          have hxu : x ≠ u := fun h ↦ hnd (h ▸ PCNF.mem_prefixVars_iff.2 (Or.inl hxEx))
          simp only [PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, Φ, Φ', PCNF.prefixVars_eq_map,
            List.map_cons] at hlt ⊢
          rw [List.idxOf_cons_ne _ hxu.symm, List.idxOf_cons_ne _ (Ne.symm hwu)]
          exact Nat.succ_lt_succ hlt
  · have hne' : lines' ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen'
      exact hne (List.eq_nil_of_length_eq_zero hlen'.symm)
    refine ⟨hne', ?_⟩
    have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos
    rw [List.getLast_eq_getElem hne']
    have hidx : lines'.length - 1 = lines.length - 1 := by omega
    simp only [hidx]
    rw [hclause (lines.length - 1) hlt]
    simpa [List.getLast_eq_getElem hne] using hlast

/-- Single-step helper for lifting an `MRes` derivation across an outermost existential `∃ x`. -/
private noncomputable def liftExStep (x : V) (qs : List (V × Bool)) (φ : CNF V) (b : Bool)
    (prev : List (MResLine V)) (L : MResLine V) : MResLine V :=
  match L.step with
  | .axiomStep c =>
    let d := if h : c ∈ restrictMatrix φ x b then (exists_parent_restrict φ x b c h).choose else c
    ⟨(PCNF.mk ((x, true) :: qs) φ).existentialSubclause d, L.strategy, .axiomStep d⟩
  | .resStep a bIdx y =>
    let cl :=
      if ha : a < prev.length then
        if hb : bIdx < prev.length then
          (prev[a]'ha).clause.resolvent (prev[bIdx]'hb).clause y
        else []
      else []
    ⟨cl, L.strategy, .resStep a bIdx y⟩

/-- Recursive helper lifting an `MRes` derivation across an outermost existential `∃ x`. -/
private noncomputable def liftExAux (x : V) (qs : List (V × Bool)) (φ : CNF V) (b : Bool)
    (lines : List (MResLine V)) : (k : ℕ) → k ≤ lines.length → List (MResLine V)
  | 0, _ => []
  | k + 1, hk =>
    let prev := liftExAux x qs φ b lines k (Nat.le_of_succ_le hk)
    let L := lines[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    prev ++ [liftExStep x qs φ b prev L]

private theorem liftExAux_length (x : V) (qs : List (V × Bool)) (φ : CNF V) (b : Bool)
    (lines : List (MResLine V)) :
    ∀ k (hk : k ≤ lines.length), (liftExAux x qs φ b lines k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [liftExAux, liftExAux_length x qs φ b lines k (Nat.le_of_succ_le hk)]

private theorem liftExAux_getElem_lt (x : V) (qs : List (V × Bool)) (φ : CNF V) (b : Bool)
    (lines : List (MResLine V)) :
    ∀ k (hk : k ≤ lines.length) i (hi : i < k),
      (liftExAux x qs φ b lines k hk)[i]'(by rw [liftExAux_length]; exact hi) =
        (liftExAux x qs φ b lines (i + 1) (by omega))[i]'(by
          rw [liftExAux_length]; exact Nat.lt_succ_self i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    by_cases hik : i = k
    · subst hik; rfl
    · have hik' : i < k := by omega
      have hklen := liftExAux_length x qs φ b lines k (Nat.le_of_succ_le hk)
      simp only [liftExAux]
      rw [List.getElem_append_left (by omega)]
      exact liftExAux_getElem_lt x qs φ b lines k (Nat.le_of_succ_le hk) i hik'

/-- Lifting a refutation from `restrictMatrix φ x b` when `∃ x` is outermost.
Either derives the empty clause directly, or derives a clause containing only `(x, !b)`. -/
private theorem lift_mres_ex {x : V} {qs : List (V × Bool)} {φ : CNF V} {b : Bool}
    (hΦ : (PCNF.mk ((x, true) :: qs) φ).WellFormed)
    {lines : List (MResLine V)}
    (hπ : MResRefutation (PCNF.mk qs (restrictMatrix φ x b)) lines) :
    ∃ (lines' : List (MResLine V)) (hne : lines' ≠ []),
      MResProof (PCNF.mk ((x, true) :: qs) φ) lines' ∧
      ((lines'.getLast hne).clause = [] ∨
        (∀ l ∈ (lines'.getLast hne).clause, l = (x, !b)) ∧
          (x, !b) ∈ (lines'.getLast hne).clause) := by
  classical
  set Φ := PCNF.mk ((x, true) :: qs) φ
  set Φ' := PCNF.mk qs (restrictMatrix φ x b)
  have hnd : x ∉ qs.map Prod.fst := (List.nodup_cons.1 hΦ.nodup_prefix).1
  obtain ⟨hproof, hne, hlast⟩ := hπ
  let lines' := liftExAux x qs φ b lines lines.length le_rfl
  have hlen' : lines'.length = lines.length := liftExAux_length x qs φ b lines lines.length le_rfl
  have hstrat : ∀ i (hi : i < lines.length),
      (lines'[i]'(by rw [hlen']; exact hi)).strategy = (lines[i]'hi).strategy := by
    intro i hi
    have hst := liftExAux_getElem_lt x qs φ b lines lines.length le_rfl i hi
    have hl := liftExAux_length x qs φ b lines i (by omega)
    simp only [lines', hst, liftExAux]
    rw [List.getElem_append_right (by omega)]
    simp only [hl, Nat.sub_self, List.getElem_cons_zero, liftExStep]
    cases (lines[i]'hi).step <;> rfl
  have hmain : ∀ i (hi : i < lines.length),
      MResLineValid Φ lines' i (by rw [hlen']; exact hi) ∧
      (∀ l ∈ (lines[i]'hi).clause, l ∈ (lines'[i]'(by rw [hlen']; exact hi)).clause) ∧
      (∀ l ∈ (lines'[i]'(by rw [hlen']; exact hi)).clause,
        l ∈ (lines[i]'hi).clause ∨ l = (x, !b)) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hv := hproof i hi
      have hst := liftExAux_getElem_lt x qs φ b lines lines.length le_rfl i hi
      have hl := liftExAux_length x qs φ b lines i (by omega)
      have hUnivEq : ∀ u, Φ.isUniversal u ↔ Φ'.isUniversal u := fun u ↦ by
        simp [Φ, Φ', PCNF.isUniversal_iff_mem]
      have hnotMemX : ∀ l ∈ (lines[i]'hi).clause, l.1 ≠ x := by
        intro l hlc heq
        have hex' := hv.2.1 l hlc
        exact hnd (heq ▸ PCNF.mem_prefixVars_iff.2 (Or.inl hex'))
      rcases hstep : (lines[i]'hi).step with c | ⟨a, bIdx, y⟩
      · rw [mresLineValid_axiomStep_iff hstep] at hv
        obtain ⟨hnt, hex, hcMem, hCeq, hMstrat⟩ := hv
        have hcR : c ∈ restrictMatrix φ x b := hcMem
        set d := (exists_parent_restrict φ x b c hcR).choose
        have hdSpec : d ∈ φ ∧ (x, b) ∉ d ∧ d.filter (· ≠ (x, !b)) = c :=
          (exists_parent_restrict φ x b c hcR).choose_spec
        have hlineEq : lines'[i]'(by rw [hlen']; exact hi) =
            ⟨Φ.existentialSubclause d, (lines[i]'hi).strategy, .axiomStep d⟩ := by
          simp only [lines', hst, liftExAux]
          rw [List.getElem_append_right (by omega)]
          simp [hl, liftExStep, hstep, hcR, d, Φ]
        have hsub : ∀ l ∈ (lines[i]'hi).clause, l ∈ Φ.existentialSubclause d := by
          intro l hlc
          rw [hCeq, PCNF.mem_existentialSubclause_iff] at hlc
          rw [← hdSpec.2.2, List.mem_filter] at hlc
          exact PCNF.mem_existentialSubclause_iff.2 ⟨hlc.1.1, List.mem_cons_of_mem _ hlc.2⟩
        have hsup : ∀ l ∈ Φ.existentialSubclause d, l ∈ (lines[i]'hi).clause ∨ l = (x, !b) := by
          intro l hld
          rw [PCNF.mem_existentialSubclause_iff] at hld
          by_cases hlx : l = (x, !b)
          · exact Or.inr hlx
          · left
            rw [hCeq, PCNF.mem_existentialSubclause_iff]
            refine ⟨?_, ?_⟩
            · rw [← hdSpec.2.2, List.mem_filter]
              exact ⟨hld.1, by simpa using hlx⟩
            · rcases List.mem_cons.1 hld.2 with hEq | hqs
              · exfalso
                have hl1 : l.1 = x := congrArg Prod.fst hEq
                rcases l with ⟨w, pol⟩
                simp only at hl1; subst hl1
                cases pol <;> cases b <;> simp_all
              · exact hqs
        refine ⟨?_, by rw [hlineEq]; exact hsub, by rw [hlineEq]; exact hsup⟩
        rw [mresLineValid_axiomStep_iff (by rw [hlineEq]), hlineEq]
        refine ⟨PCNF.nonTautological_existentialSubclause (hΦ.nonTaut_matrix d hdSpec.1),
          fun l hl' ↦ (PCNF.mem_existentialSubclause_iff.1 hl').2, hdSpec.1, rfl, fun u hu ↦ ?_⟩
        have hu' : Φ'.isUniversal u := (hUnivEq u).1 hu
        have hux : u ≠ x := fun h ↦ hnd (h ▸ PCNF.mem_prefixVars_iff.2 (Or.inr hu'))
        rw [hMstrat u hu']
        congr 1
        have hmem : ∀ pol : Bool, (u, pol) ∈ c ↔ (u, pol) ∈ d := fun pol ↦ by
          rw [← hdSpec.2.2, List.mem_filter]
          simp [hux]
        simp [PCNF.falsifyingLit_eq_ite, hmem true, hmem false]
      · rw [mresLineValid_resStep_iff hstep] at hv
        obtain ⟨hnt, hex, ha, hbIdx, hyEx, hyA, hyB, hCeq, hMrule⟩ := hv
        have iha := ih a ha (Nat.lt_trans ha hi)
        have ihb := ih bIdx hbIdx (Nat.lt_trans hbIdx hi)
        have hyx : y ≠ x := fun h ↦ hnd (h ▸ PCNF.mem_prefixVars_iff.2 (Or.inl hyEx))
        have hlineEq : lines'[i]'(by rw [hlen']; exact hi) =
            ⟨(lines'[a]'(by rw [hlen']; omega)).clause.resolvent
                (lines'[bIdx]'(by rw [hlen']; omega)).clause y,
              (lines[i]'hi).strategy, .resStep a bIdx y⟩ := by
          simp only [lines', hst, liftExAux]
          rw [List.getElem_append_right (by omega)]
          simp only [hl, Nat.sub_self, List.getElem_cons_zero, liftExStep, hstep,
            ha, hbIdx, ↓reduceDIte]
          have hga := (liftExAux_getElem_lt x qs φ b lines i (by omega) a ha).trans
            (liftExAux_getElem_lt x qs φ b lines lines.length le_rfl a (Nat.lt_trans ha hi)).symm
          have hgb := (liftExAux_getElem_lt x qs φ b lines i (by omega) bIdx hbIdx).trans
            (liftExAux_getElem_lt x qs φ b lines lines.length le_rfl bIdx
              (Nat.lt_trans hbIdx hi)).symm
          rw [hga, hgb]
        have hsub : ∀ l ∈ (lines[i]'hi).clause,
            l ∈ (lines'[i]'(by rw [hlen']; exact hi)).clause := by
          intro l hlc
          rw [hlineEq]
          rw [hCeq] at hlc
          exact Clause.resolvent_subset_resolvent iha.2.1 ihb.2.1 l hlc
        have hsup : ∀ l ∈ (lines'[i]'(by rw [hlen']; exact hi)).clause,
            l ∈ (lines[i]'hi).clause ∨ l = (x, !b) := by
          intro l hlc
          rw [hlineEq] at hlc
          rw [hCeq]
          exact Clause.resolvent_subset_resolvent_or_eq iha.2.2 ihb.2.2 l hlc
        have hnt' : ClauseNonTautological (lines'[i]'(by rw [hlen']; exact hi)).clause := by
          intro w ⟨ht, hf⟩
          rcases hsup _ ht with ht' | ht' <;> rcases hsup _ hf with hf' | hf'
          · exact hnt w ⟨ht', hf'⟩
          · have hwx : w = x := congrArg Prod.fst hf'
            exact hnotMemX (w, true) ht' hwx
          · have hwx : w = x := congrArg Prod.fst ht'
            exact hnotMemX (w, false) hf' hwx
          · cases b <;> simp_all
        have hex' : ∀ l ∈ (lines'[i]'(by rw [hlen']; exact hi)).clause, Φ.isExistential l.1 := by
          intro l hlc
          rcases hsup l hlc with hl' | rfl
          · exact List.mem_cons_of_mem _ (hex l hl')
          · exact List.mem_cons_self
        refine ⟨?_, hsub, hsup⟩
        rw [mresLineValid_resStep_iff (by rw [hlineEq])]
        refine ⟨hnt', hex', ?_⟩
        rw [hlineEq]
        refine ⟨ha, hbIdx, List.mem_cons_of_mem _ hyEx, iha.2.1 _ hyA, ihb.2.1 _ hyB, rfl,
          fun u hu ↦ ?_⟩
        have hu' : Φ'.isUniversal u := (hUnivEq u).1 hu
        have hux : u ≠ x := fun h ↦ hnd (h ▸ PCNF.mem_prefixVars_iff.2 (Or.inr hu'))
        rw [hstrat a (Nat.lt_trans ha hi), hstrat bIdx (Nat.lt_trans hbIdx hi)]
        rcases hMrule u hu' with hsel | ⟨hlt, hite⟩
        · exact Or.inl hsel
        · right
          refine ⟨?_, hite⟩
          simp only [PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, Φ, Φ', PCNF.prefixVars_eq_map,
            List.map_cons] at hlt ⊢
          rw [List.idxOf_cons_ne _ hyx.symm, List.idxOf_cons_ne _ hux.symm]
          exact Nat.succ_lt_succ hlt
  have hne' : lines' ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen'
    exact hne (List.eq_nil_of_length_eq_zero hlen'.symm)
  refine ⟨lines', hne', fun i hi ↦ (hmain i (by omega)).1, ?_⟩
  have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
    Nat.one_pos
  have hlastSup : ∀ l ∈ (lines'.getLast hne').clause, l = (x, !b) := by
    intro l hl
    rw [List.getLast_eq_getElem hne'] at hl
    have hidx : lines'.length - 1 = lines.length - 1 := by omega
    simp only [hidx] at hl
    rcases (hmain (lines.length - 1) hlt).2.2 l hl with hnil | heq
    · have hget : lines[lines.length - 1]'hlt = lines.getLast hne :=
        (List.getLast_eq_getElem hne).symm
      rw [hget, hlast] at hnil
      cases hnil
    · exact heq
  cases hcl : (lines'.getLast hne').clause with
  | nil => exact Or.inl rfl
  | cons l rest =>
    right
    refine ⟨fun l' hl' ↦ hlastSup l' (hcl ▸ hl'), ?_⟩
    have hlEq : l = (x, !b) := hlastSup l (hcl ▸ List.mem_cons_self)
    exact hlEq ▸ List.mem_cons_self

/-- Shift indices of `MResStep` by an offset `k`. -/
private def shiftStep (k : ℕ) : MResStep V → MResStep V
  | .axiomStep c => .axiomStep c
  | .resStep a b x => .resStep (k + a) (k + b) x

/-- Concatenate two `MRes` derivations of the same QBF `Φ`. -/
private theorem mresProof_append {Φ : PCNF V} {π₁ π₂ : List (MResLine V)}
    (h₁ : MResProof Φ π₁) (h₂ : MResProof Φ π₂) :
    MResProof Φ (π₁ ++ π₂.map fun L ↦ ⟨L.clause, L.strategy, shiftStep π₁.length L.step⟩) := by
  set res : List (MResLine V) :=
    π₁ ++ π₂.map fun L ↦ ⟨L.clause, L.strategy, shiftStep π₁.length L.step⟩
  intro i hi
  by_cases h1 : i < π₁.length
  · have hget : res[i]'hi = π₁[i]'h1 := List.getElem_append_left h1
    have hv := h₁ i h1
    rcases hstep : (π₁[i]'h1).step with c | ⟨a, b, x⟩
    · rw [mresLineValid_axiomStep_iff hstep] at hv
      rw [mresLineValid_axiomStep_iff (by rw [hget]; exact hstep), hget]
      exact hv
    · rw [mresLineValid_resStep_iff hstep] at hv
      rw [mresLineValid_resStep_iff (by rw [hget]; exact hstep), hget]
      obtain ⟨hnt, hex, ha, hb, hxEx, hxA, hxB, hCeq, hMrule⟩ := hv
      refine ⟨hnt, hex, ha, hb, hxEx, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (Nat.lt_trans ha h1)]; exact hxA
      · rw [List.getElem_append_left (Nat.lt_trans hb h1)]; exact hxB
      · rw [List.getElem_append_left (Nat.lt_trans ha h1),
          List.getElem_append_left (Nat.lt_trans hb h1)]; exact hCeq
      · intro u hu
        rw [List.getElem_append_left (Nat.lt_trans ha h1),
          List.getElem_append_left (Nat.lt_trans hb h1)]
        exact hMrule u hu
  · have hj : i - π₁.length < π₂.length := by
      simp only [res, List.length_append, List.length_map] at hi; omega
    have hget : res[i]'hi =
        ⟨(π₂[i - π₁.length]'hj).clause, (π₂[i - π₁.length]'hj).strategy,
          shiftStep π₁.length (π₂[i - π₁.length]'hj).step⟩ := by
      simp only [res]
      rw [List.getElem_append_right (by omega), List.getElem_map]
    have hv := h₂ (i - π₁.length) hj
    rcases hstep : (π₂[i - π₁.length]'hj).step with c | ⟨a, b, x⟩
    · rw [mresLineValid_axiomStep_iff hstep] at hv
      rw [mresLineValid_axiomStep_iff (by rw [hget, hstep]; rfl), hget]
      exact hv
    · rw [mresLineValid_resStep_iff hstep] at hv
      rw [mresLineValid_resStep_iff (by rw [hget, hstep]; rfl), hget]
      obtain ⟨hnt, hex, ha, hb, hxEx, hxA, hxB, hCeq, hMrule⟩ := hv
      have ha' : π₁.length + a < i := by omega
      have hb' : π₁.length + b < i := by omega
      have hgetA : res[π₁.length + a]'(Nat.lt_trans ha' hi) =
          ⟨(π₂[a]'(Nat.lt_trans ha hj)).clause, (π₂[a]'(Nat.lt_trans ha hj)).strategy,
            shiftStep π₁.length (π₂[a]'(Nat.lt_trans ha hj)).step⟩ := by
        simp only [res]
        rw [List.getElem_append_right (by omega), List.getElem_map]
        simp
      have hgetB : res[π₁.length + b]'(Nat.lt_trans hb' hi) =
          ⟨(π₂[b]'(Nat.lt_trans hb hj)).clause, (π₂[b]'(Nat.lt_trans hb hj)).strategy,
            shiftStep π₁.length (π₂[b]'(Nat.lt_trans hb hj)).step⟩ := by
        simp only [res]
        rw [List.getElem_append_right (by omega), List.getElem_map]
        simp
      refine ⟨hnt, hex, ha', hb', hxEx, ?_, ?_, ?_, ?_⟩
      · rw [hgetA]; exact hxA
      · rw [hgetB]; exact hxB
      · rw [hgetA, hgetB]; exact hCeq
      · intro u hu
        rw [hgetA, hgetB]
        exact hMrule u hu

/-- **Unconditional Refutational Completeness of `MRes`**: Every false well-formed closed prenex
CNF QBF admits a valid `MRes` refutation. -/
theorem mres_complete {Φ : PCNF V} (hΦ : Φ.WellFormed) (hfalse : Φ.IsFalse) :
    ∃ lines : List (MResLine V), MResRefutation Φ lines := by
  rcases Φ with ⟨qs, φ⟩
  induction qs generalizing φ with
  | nil =>
    have hnilMem : [] ∈ φ := by
      have hev : φ.eval (fun _ ↦ false) = false := by
        simpa [PCNF.isFalse_iff_quantify] using hfalse
      rw [Bool.eq_false_iff, ne_eq, CNF.eval_eq_true_iff] at hev
      push Not at hev
      obtain ⟨c, hcφ, _⟩ := hev
      cases c with
      | nil => exact hcφ
      | cons l rest =>
        exfalso
        exact List.not_mem_nil (hΦ.closed_matrix (l :: rest) hcφ l List.mem_cons_self)
    refine ⟨[⟨[], fun _ ↦ MergeMap.leaf none, .axiomStep []⟩], ⟨?_, List.cons_ne_nil _ _, rfl⟩⟩
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    refine ⟨clauseNonTautological_nil, fun _ h ↦ absurd h List.not_mem_nil,
      hnilMem, rfl, fun u hu ↦ by cases hu⟩
  | cons q qs ih =>
    rcases q with ⟨v, isEx⟩
    have hnd : v ∉ qs.map Prod.fst := (List.nodup_cons.1 hΦ.nodup_prefix).1
    cases isEx
    · rw [PCNF.isFalse_iff_quantify, PCNF.quantify_cons_false, QBF.eval_all,
        Bool.and_eq_false_iff] at hfalse
      have ⟨b, hb⟩ : ∃ b : Bool, (PCNF.mk qs (restrictMatrix φ v b)).IsFalse := by
        rcases hfalse with h0 | h1
        · exact ⟨false, by
            rw [PCNF.isFalse_iff_quantify, eval_quantify_restrictMatrix hnd]; exact h0⟩
        · exact ⟨true, by
            rw [PCNF.isFalse_iff_quantify, eval_quantify_restrictMatrix hnd]; exact h1⟩
      obtain ⟨π', hπ'⟩ := ih (φ := restrictMatrix φ v b) (wellFormed_restrict hΦ b) hb
      exact lift_mres_univ hΦ hπ'
    · rw [PCNF.isFalse_iff_quantify, PCNF.quantify_cons_true, QBF.eval_ex,
        Bool.or_eq_false_iff] at hfalse
      have h0 : (PCNF.mk qs (restrictMatrix φ v false)).IsFalse := by
        rw [PCNF.isFalse_iff_quantify, eval_quantify_restrictMatrix hnd]; exact hfalse.1
      have h1 : (PCNF.mk qs (restrictMatrix φ v true)).IsFalse := by
        rw [PCNF.isFalse_iff_quantify, eval_quantify_restrictMatrix hnd]; exact hfalse.2
      obtain ⟨π₀, hπ₀⟩ := ih (φ := restrictMatrix φ v false) (wellFormed_restrict hΦ false) h0
      obtain ⟨π₁, hπ₁⟩ := ih (φ := restrictMatrix φ v true) (wellFormed_restrict hΦ true) h1
      obtain ⟨L₀, hne₀, hp₀, hlast₀⟩ := lift_mres_ex hΦ hπ₀
      obtain ⟨L₁, hne₁, hp₁, hlast₁⟩ := lift_mres_ex hΦ hπ₁
      rcases hlast₀ with hnil₀ | ⟨honly₀, hmem₀⟩
      · exact ⟨L₀, hp₀, hne₀, hnil₀⟩
      · rcases hlast₁ with hnil₁ | ⟨honly₁, hmem₁⟩
        · exact ⟨L₁, hp₁, hne₁, hnil₁⟩
        · set L₁' : List (MResLine V) :=
            L₁.map fun L ↦ ⟨L.clause, L.strategy, shiftStep L₀.length L.step⟩
          set base : List (MResLine V) := L₀ ++ L₁'
          have hbase : MResProof (PCNF.mk ((v, true) :: qs) φ) base := mresProof_append hp₀ hp₁
          set i₀ := L₀.length - 1
          set i₁ := L₀.length + (L₁.length - 1)
          have hi₀ : i₀ < base.length := by
            have := List.length_pos_of_ne_nil hne₀; simp [base, L₁', i₀]; omega
          have hi₁ : i₁ < base.length := by
            have := List.length_pos_of_ne_nil hne₁; simp [base, L₁', i₁]; omega
          have hget₀ : base[i₀]'hi₀ = L₀.getLast hne₀ := by
            rw [List.getElem_append_left (by have := List.length_pos_of_ne_nil hne₀; omega)]
            exact (List.getLast_eq_getElem hne₀).symm
          have hget₁cl : (base[i₁]'hi₁).clause = (L₁.getLast hne₁).clause := by
            simp only [base, i₁]
            rw [List.getElem_append_right (by omega)]
            simp only [Nat.add_sub_cancel_left, L₁', List.getElem_map]
            exact congrArg MResLine.clause (List.getLast_eq_getElem hne₁).symm
          have hresNil : (base[i₀]'hi₀).clause.resolvent (base[i₁]'hi₁).clause v = [] := by
            rw [hget₀, hget₁cl, Clause.resolvent, List.append_eq_nil_iff]
            constructor <;> rw [List.filter_eq_nil_iff]
            · intro l hl; simp [honly₀ l hl]
            · intro l hl; simp [honly₁ l hl]
          let fin : MResLine V :=
            ⟨[], fun u ↦ MergeMap.branchOn v
              ((base[i₀]'hi₀).strategy u) ((base[i₁]'hi₁).strategy u),
              .resStep i₀ i₁ v⟩
          refine ⟨base ++ [fin], ⟨?_, by simp, by simp [fin]⟩⟩
          intro i hi
          by_cases hlt : i < base.length
          · have hv := hbase i hlt
            rcases hstep : (base[i]'hlt).step with c | ⟨a, bIdx, y⟩
            · rw [mresLineValid_axiomStep_iff hstep] at hv
              rw [mresLineValid_axiomStep_iff (by rw [List.getElem_append_left hlt]; exact hstep),
                List.getElem_append_left hlt]
              exact hv
            · rw [mresLineValid_resStep_iff hstep] at hv
              rw [mresLineValid_resStep_iff (by rw [List.getElem_append_left hlt]; exact hstep),
                List.getElem_append_left hlt]
              obtain ⟨hnt, hex, ha, hbIdx, hyEx, hyA, hyB, hCeq, hMrule⟩ := hv
              refine ⟨hnt, hex, ha, hbIdx, hyEx, ?_, ?_, ?_, ?_⟩
              · rw [List.getElem_append_left (Nat.lt_trans ha hlt)]; exact hyA
              · rw [List.getElem_append_left (Nat.lt_trans hbIdx hlt)]; exact hyB
              · rw [List.getElem_append_left (Nat.lt_trans ha hlt),
                  List.getElem_append_left (Nat.lt_trans hbIdx hlt)]; exact hCeq
              · intro u hu
                rw [List.getElem_append_left (Nat.lt_trans ha hlt),
                  List.getElem_append_left (Nat.lt_trans hbIdx hlt)]
                exact hMrule u hu
          · have hiEq : i = base.length := by simp at hi; omega
            have hstepFin : ((base ++ [fin])[i]'hi).step = .resStep i₀ i₁ v := by
              rw [List.getElem_append_right (by omega)]
              simp [hiEq, fin]
            rw [mresLineValid_resStep_iff hstepFin, List.getElem_append_right (by omega)]
            simp only [hiEq, Nat.sub_self, List.getElem_cons_zero, fin]
            refine ⟨clauseNonTautological_nil, fun _ h ↦ absurd h List.not_mem_nil,
              hi₀, hi₁, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
            · rw [List.getElem_append_left hi₀, hget₀]; simpa using hmem₀
            · rw [List.getElem_append_left hi₁, hget₁cl]; simpa using hmem₁
            · rw [List.getElem_append_left hi₀, List.getElem_append_left hi₁]; exact hresNil.symm
            · intro u hu
              right
              have huv : u ≠ v := by
                rintro rfl
                exact hΦ.not_existential_and_universal List.mem_cons_self hu
              refine ⟨?_, ?_⟩
              · simp only [PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, PCNF.prefixVars_eq_map,
                  List.map_cons]
                rw [List.idxOf_cons_self, List.idxOf_cons_ne _ huv.symm]
                exact Nat.zero_lt_succ _
              · rw [List.getElem_append_left hi₀, List.getElem_append_left hi₁]
                funext α; exact MergeMap.eval_branchOn v _ _ α

/-- **Refutational completeness of every `MRes-R` proof system** (`samplepaper.tex:507-547`):
for any complete representation `R`, a well-formed QBF `Φ` is false iff it admits an `MRes-R`
refutation. -/
theorem mresR_complete {Φ : PCNF V} (hΦ : Φ.WellFormed) (R : StrategyRepr.{v, v} V) :
    Φ.IsFalse ↔ ∃ lines : List (MResRLine V R), MResRRefutation Φ R lines := by
  refine ⟨fun hfalse ↦ ?_, fun ⟨_, hπ⟩ ↦ mresR_sound hΦ hπ⟩
  obtain ⟨π₀, hπ₀⟩ := mres_complete hΦ hfalse
  obtain ⟨hπM, -⟩ := theorem_3 hΦ hπ₀
  obtain ⟨πR, -, hπR, -⟩ := claim_4 hΦ R hπM
  exact ⟨πR, hπR⟩

end Completeness

end Papers.arxiv_2112_11044
