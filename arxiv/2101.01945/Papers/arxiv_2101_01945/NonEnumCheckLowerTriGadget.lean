module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.NonEnumCheckEquivSpec
public import Papers.arxiv_2101_01945.WilliamsWilliamsEq

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Theorem 5.6: Combinatorial BMM / Triangle Lower Bound)

Formalizes **Theorem 5.6 (`CCCheckLowerTriangleBoundsTheorem`)**:
If any of `RPQ-Test`, `RPQ-Boole`, or `RPQ-Witness` can be solved in time
`O(|V_D|^{3 - ε} + |q|^{3 - ε})` for some `ε > 0` by an algorithm in a combinatorial class `𝒞`
closed under our linear/quadratic Word-RAM reductions and the Williams–Williams `bmmOfTriangle`
reduction, then `ComBMMHypothesis 𝒞` fails.

Note: In `main.tex:661`, the arcs `(s', #, s_1)` and `(t_n, #, t')` are written inside the indexed
set `1 ≤ i ≤ n - 1` (which would omit them when `n = 1`); our formalization includes both arcs
unconditionally for all `n ≥ 1`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Semantic Reduction `Triangle → RPQ-Boole` over `Fin 2` -/

/-- Symbol `a` in the 2-letter alphabet `Fin 2`, aligned with `optionCode (some triSymA) = 1`. -/
@[expose] noncomputable def triSymA : Fin 2 := (Fintype.equivFin (Fin 2)).symm 0

/-- Symbol `#` in the 2-letter alphabet `Fin 2`, aligned with `optionCode (some triSymH) = 2`. -/
@[expose] noncomputable def triSymH : Fin 2 := (Fintype.equivFin (Fin 2)).symm 1

theorem triSymA_ne_triSymH : triSymA ≠ triSymH := by
  intro h
  have := congrArg (Fintype.equivFin (Fin 2)) h
  simp [triSymA, triSymH] at this

theorem optionCode_triSymA : (optionCode (some triSymA)).val = 1 := by
  simp [optionCode_some, triSymA]

theorem optionCode_triSymH : (optionCode (some triSymH)).val = 2 := by
  simp [optionCode_some, triSymH]

theorem optionCode_symm_fin2_0 : (optionCode (Sym := Fin 2)).symm ⟨0, by decide⟩ = none := by
  apply (optionCode (Sym := Fin 2)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_none.symm

theorem optionCode_symm_fin2_1 :
    (optionCode (Sym := Fin 2)).symm ⟨1, by decide⟩ = some triSymA := by
  apply (optionCode (Sym := Fin 2)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_triSymA.symm

theorem optionCode_symm_fin2_2 :
    (optionCode (Sym := Fin 2)).symm ⟨2, by decide⟩ = some triSymH := by
  apply (optionCode (Sym := Fin 2)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_triSymH.symm

/-- Regular expression `a^{k + 1}` (right-associated concatenation of `k + 1` copies of `a`). -/
@[expose] noncomputable def triPowA : ℕ → RE (Fin 2)
  | 0 => .atom (some triSymA)
  | k + 1 => .concat (.atom (some triSymA)) (triPowA k)

theorem triPowA_lang (k : ℕ) : (triPowA k).lang = {List.replicate (k + 1) triSymA} := by
  induction k with
  | zero => ext w; simp [triPowA]
  | succ k ih =>
    ext w
    simp only [triPowA, RE.lang_atom_some, RE.lang_concat,
      ih, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [show u = [triSymA] from hu, show v = List.replicate (k + 1) triSymA from hv]
      change _ = _
      simp [List.replicate_succ]
    · intro hw
      rw [show w = List.replicate (k + 2) triSymA from hw]
      exact ⟨[triSymA], rfl, List.replicate (k + 1) triSymA, rfl, by simp [List.replicate_succ]⟩

theorem triPowA_nodeCount (k : ℕ) : (triPowA k).nodeCount = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [triPowA, ih]; omega

theorem triPowA_size (k : ℕ) : (triPowA k).size = 4 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [triPowA, ih]; omega

theorem triPowA_toPrefixTokens_getD (k i : ℕ) :
    (triPowA k).toPrefixTokens.getD i 0 =
      if i < 2 * k then (if i % 2 = 0 then 4 else 1)
      else if i = 2 * k then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    have ha : (triPowA 0).toPrefixTokens = [1] := by
      simp [triPowA, triSymA]
    rw [ha]; cases i <;> simp
  | succ k ih =>
    have hstep : (triPowA (k + 1)).toPrefixTokens = 4 :: 1 :: (triPowA k).toPrefixTokens := by
      simp [triPowA, triSymA]
    rw [hstep]
    match i with
    | 0 => simp
    | 1 => simp; omega
    | i + 2 =>
      simp only [List.getD_cons_succ, ih i]
      have hmod : (i + 2) % 2 = i % 2 := by omega
      rw [hmod]; split_ifs <;> omega

/-- Query `q_n = # · a^{n + 4} · #` for Theorem 5.6. -/
@[expose] noncomputable def triQuery (n : ℕ) : RE (Fin 2) :=
  .concat (.atom (some triSymH)) (.concat (triPowA (n + 3)) (.atom (some triSymH)))

theorem triQuery_lang (n : ℕ) :
    (triQuery n).lang = {triSymH :: (List.replicate (n + 4) triSymA ++ [triSymH])} := by
  ext w
  simp only [triQuery, RE.lang_atom_some, RE.lang_concat,
    triPowA_lang, Language.mem_mul]
  constructor
  · rintro ⟨u₁, hu₁, v₁, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩
    rw [show u₁ = [triSymH] from hu₁, show u₂ = List.replicate (n + 4) triSymA from hu₂,
      show v₂ = [triSymH] from hv₂]
    rfl
  · intro hw
    rw [show w = triSymH :: (List.replicate (n + 4) triSymA ++ [triSymH]) from hw]
    exact ⟨[triSymH], rfl, List.replicate (n + 4) triSymA ++ [triSymH],
      ⟨List.replicate (n + 4) triSymA, rfl, [triSymH], rfl, rfl⟩, rfl⟩

theorem triQuery_nodeCount (n : ℕ) : (triQuery n).nodeCount = 2 * n + 11 := by
  simp [triQuery, triPowA_nodeCount]; omega

theorem triQuery_size (n : ℕ) : (triQuery n).size = 4 * n + 21 := by
  simp [triQuery, triPowA_size]; omega

theorem triQuery_toPrefixTokens_getD (n i : ℕ) :
    (triQuery n).toPrefixTokens.getD i 0 =
      if i = 0 then 4
      else if i = 1 then 2
      else if i = 2 then 4
      else if i < 2 * n + 9 then (if (i - 3) % 2 = 0 then 4 else 1)
      else if i = 2 * n + 9 then 1
      else if i = 2 * n + 10 then 2
      else 0 := by
  have htok : (triQuery n).toPrefixTokens =
      4 :: 2 :: 4 :: ((triPowA (n + 3)).toPrefixTokens ++ [2]) := by
    simp [triQuery, triSymH]
  rw [htok]
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | i + 3 =>
    simp only [List.getD_cons_succ, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega,
      show i + 3 ≠ 2 by omega, ↓reduceIte, show i + 3 - 3 = i by omega]
    have hlen : (triPowA (n + 3)).toPrefixTokens.length = 2 * n + 7 := by
      rw [RE.length_toPrefixTokens, triPowA_nodeCount]; omega
    by_cases hlt : i < 2 * n + 7
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [List.length_append, hlen]; omega), Option.getD_some,
        List.getElem_append_left (by omega)]
      have hg := triPowA_toPrefixTokens_getD (n + 3) i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hg
      rw [hg]; split_ifs <;> omega
    · by_cases heq : i = 2 * n + 7
      · subst heq
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [List.length_append, hlen]), Option.getD_some,
          List.getElem_append_right (by omega)]
        simp [hlen]
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [List.length_append, hlen]; omega)]
        simp only [show ¬ i + 3 < 2 * n + 9 by omega, show i + 3 ≠ 2 * n + 9 by omega,
          show i + 3 ≠ 2 * n + 10 by omega, ↓reduceIte]
        rfl

/-- Adjacency-list graph database `D_G` for Theorem 5.6 (`n = G.n ≥ 1`, `6n + 2` vertices):
- `0` = `s'`, `1` = `t'`,
- `2 + i` = `s_i` (`i < n`),
- `2 + n + i` = `t_i` (`i < n`),
- `2 + 2n + l * n + x` = `(x, l)` (`l < 4`, `x < n`). -/
@[expose] noncomputable def triDB (G : TriangleInst) (hn : 1 ≤ G.n) : AdjGraphDB (Fin 2) where
  numVerts := 6 * G.n + 2
  adj := fun u x ↦
    match x with
    | none => []
    | some c =>
      let n := G.n
      if c = triSymH then
        if u.val = 0 then [⟨2, by omega⟩]
        else if u.val = 2 + 2 * n - 1 then [⟨1, by omega⟩]
        else []
      else
        if h2 : 2 ≤ u.val ∧ u.val < 2 + n then
          let i := u.val - 2
          if hlt : i + 1 < n then
            [⟨2 + i + 1, by omega⟩, ⟨2 + 2 * n + i, by omega⟩]
          else
            [⟨2 + 2 * n + i, by omega⟩]
        else if h3 : 2 + n ≤ u.val ∧ u.val < 2 + 2 * n then
          let i := u.val - (2 + n)
          if hlt : i + 1 < n then [⟨2 + n + i + 1, by omega⟩] else []
        else if h4 : 2 + 2 * n ≤ u.val ∧ u.val < 2 + 5 * n then
          let off := u.val - (2 + 2 * n)
          let l := off / n
          let xv : Fin n := ⟨off % n, Nat.mod_lt _ (by omega)⟩
          have hl : l < 3 := Nat.div_lt_of_lt_mul (by omega)
          ((List.finRange n).filter (fun y ↦ G.adj xv y)).map
            (fun y ↦ ⟨2 + 2 * n + (l + 1) * n + y.val, by
              have hy := y.isLt
              have hmul : (l + 1) * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
              omega⟩)
        else if h5 : 2 + 5 * n ≤ u.val then
          let xv := u.val - (2 + 5 * n)
          [⟨2 + n + xv, by have := u.isLt; omega⟩]
        else []
  adj_nodup := fun u x ↦ by
    cases x with
    | none => exact List.nodup_nil
    | some c =>
      dsimp only
      split_ifs
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_singleton, Fin.ext_iff]; omega
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · refine List.Nodup.map ?_ ((List.nodup_finRange G.n).filter _)
        intro y₁ y₂ heq; simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega)
      · exact List.nodup_singleton _
      · exact List.nodup_nil
  adj_none_empty := fun _ ↦ rfl

theorem triDB_numVerts (G : TriangleInst) (hn : 1 ≤ G.n) :
    (triDB G hn).numVerts = 6 * G.n + 2 := rfl

private theorem triDB_edge_iff (G : TriangleInst) (hn : 1 ≤ G.n)
    (u v : Fin (6 * G.n + 2)) (x : Option (Fin 2)) :
    (u, x, v) ∈ (triDB G hn).toGraphDB.edges ↔
      (x = some triSymH ∧
        ((u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 + 2 * G.n - 1 ∧ v.val = 1))) ∨
      (x = some triSymA ∧
        ((∃ i < G.n, u.val = 2 + i ∧
            ((i + 1 < G.n ∧ v.val = 2 + i + 1) ∨ v.val = 2 + 2 * G.n + i)) ∨
         (∃ i < G.n, u.val = 2 + G.n + i ∧ i + 1 < G.n ∧ v.val = 2 + G.n + i + 1) ∨
         (∃ l < 3, ∃ a b : Fin G.n,
            u.val = 2 + 2 * G.n + l * G.n + a.val ∧
            v.val = 2 + 2 * G.n + (l + 1) * G.n + b.val ∧
            G.adj a b = true) ∨
         (∃ a : Fin G.n, u.val = 2 + 5 * G.n + a.val ∧ v.val = 2 + G.n + a.val))) := by
  have hc_or : ∀ c : Fin 2, c = triSymH ∨ c = triSymA := fun c ↦ by
    have hlt : (Fintype.equivFin (Fin 2) c).val < 2 := by
      simpa using (Fintype.equivFin (Fin 2) c).isLt
    rcases (by omega : (Fintype.equivFin (Fin 2) c).val = 0 ∨
        (Fintype.equivFin (Fin 2) c).val = 1) with h0 | h1
    · right; apply (Fintype.equivFin (Fin 2)).injective; apply Fin.ext; simp [triSymA, h0]
    · left; apply (Fintype.equivFin (Fin 2)).injective; apply Fin.ext; simp [triSymH, h1]
  have hm_eq : (u, x, v) ∈ (triDB G hn).toGraphDB.edges ↔
      @Membership.mem (Fin (6 * G.n + 2)) (List (Fin (6 * G.n + 2)))
        List.instMembership ((triDB G hn).adj u x) v :=
    AdjSigmaGraph.mem_toSigmaGraph_edges (triDB G hn).toAdjSigmaGraph u x v
  rw [hm_eq]
  cases x with
  | none =>
    simp only [triDB, List.not_mem_nil, false_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> nomatch h
  | some c =>
    rcases hc_or c with rfl | rfl
    · simp only [triDB, ↓reduceIte, Option.some.injEq,
        triSymA_ne_triSymH.symm, false_and, or_false, true_and]
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceIte, List.mem_singleton, Fin.ext_iff, true_and]
        exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun h' ↦ by omega)⟩
      · by_cases hut : u.val = 2 + 2 * G.n - 1
        · have h2n0 : 2 + 2 * G.n - 1 ≠ 0 := by omega
          simp only [hut, h2n0, ↓reduceIte, List.mem_singleton, Fin.ext_iff, false_and,
            false_or, true_and]
        · simp only [hu0, hut, ↓reduceIte, List.not_mem_nil, false_and, or_self]
    · simp only [triDB, triSymA_ne_triSymH, ↓reduceIte,
        Option.some.injEq, false_and, false_or, true_and]
      have hu_lt := u.isLt
      by_cases h2 : 2 ≤ u.val ∧ u.val < 2 + G.n
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        constructor
        · intro hv; left; refine ⟨u.val - 2, by omega, by omega, ?_⟩
          split_ifs at hv with hlt
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hv
            rcases hv with hv | hv <;> [left; right] <;> [exact ⟨hlt, by omega⟩; omega]
          · simp only [List.mem_singleton, Fin.ext_iff] at hv; right; omega
        · rintro (⟨i, hi, hui, hrest⟩ | ⟨i, _, hui, _⟩ | ⟨l, _, a, _, hui, _⟩ | ⟨a, hui, _⟩)
          · split_ifs with hlt
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
              rcases hrest with ⟨_, hv⟩ | hv <;> [left; right] <;> omega
            · simp only [List.mem_singleton, Fin.ext_iff]
              rcases hrest with ⟨hlt', _⟩ | hv <;> omega
          · omega
          · omega
          · omega
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : 2 + G.n ≤ u.val ∧ u.val < 2 + 2 * G.n
        · rw [dite_eq_left_of_eq_true (eq_true h3)]
          constructor
          · intro hv; right; left
            split_ifs at hv with hlt
            · simp only [List.mem_singleton, Fin.ext_iff] at hv
              exact ⟨u.val - (2 + G.n), by omega, by omega, hlt, by omega⟩
            · exact False.elim (List.not_mem_nil hv)
          · rintro (⟨i, _, hui, _⟩ | ⟨i, hi, hui, hlt, hv⟩ | ⟨l, _, a, _, hui, _⟩ | ⟨a, hui, _⟩)
            · omega
            · rw [dite_eq_left_of_eq_true (eq_true (show u.val - (2 + G.n) + 1 < G.n by omega))]
              simp only [List.mem_singleton, Fin.ext_iff]; omega
            · omega
            · omega
        · rw [dite_eq_right_of_eq_false (eq_false h3)]
          by_cases h4 : 2 + 2 * G.n ≤ u.val ∧ u.val < 2 + 5 * G.n
          · rw [dite_eq_left_of_eq_true (eq_true h4)]
            constructor
            · intro hv; right; right; left
              simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hv
              rcases hv with ⟨y, hadj, hy⟩
              set off := u.val - (2 + 2 * G.n)
              have hl : off / G.n < 3 := Nat.div_lt_of_lt_mul (by omega)
              refine ⟨off / G.n, hl, ⟨off % G.n, Nat.mod_lt _ (by omega)⟩, y, ?_, ?_, hadj⟩
              · have hdm := Nat.div_add_mod off G.n; rw [Nat.mul_comm] at hdm
                dsimp only; omega
              · have := congrArg Fin.val hy; exact this.symm
            · rintro (⟨i, _, hui, _⟩ | ⟨i, _, hui, _⟩ | ⟨l, hl, a, b, hui, hvi, hadj⟩ | ⟨a, hui, _⟩)
              · omega
              · omega
              · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
                have hoff : u.val - (2 + 2 * G.n) = l * G.n + a.val := by omega
                have hdiv : (u.val - (2 + 2 * G.n)) / G.n = l := by
                  rw [hoff, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < G.n),
                    Nat.div_eq_of_lt a.isLt, Nat.zero_add]
                have hmod : (u.val - (2 + 2 * G.n)) % G.n = a.val := by
                  rw [hoff, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
                refine ⟨b, ?_, Fin.ext (by simp [hdiv, hvi])⟩
                have ha_eq : (⟨(u.val - (2 + 2 * G.n)) % G.n,
                    Nat.mod_lt _ (by omega)⟩ : Fin G.n) = a := Fin.ext hmod
                rw [ha_eq]; exact hadj
              · omega
          · rw [dite_eq_right_of_eq_false (eq_false h4)]
            by_cases h5 : 2 + 5 * G.n ≤ u.val
            · rw [dite_eq_left_of_eq_true (eq_true h5)]
              constructor
              · intro hv; right; right; right
                simp only [List.mem_singleton, Fin.ext_iff] at hv
                exact ⟨⟨u.val - (2 + 5 * G.n), by omega⟩,
                  by dsimp only; omega, by dsimp only; omega⟩
              · rintro (⟨i, _, hui, _⟩ | ⟨i, _, hui, _⟩ | ⟨l, hl, a, _, hui, _⟩ | ⟨a, hui, hv⟩)
                · omega
                · omega
                · have : l * G.n + a.val < 3 * G.n := by
                    calc l * G.n + a.val < l * G.n + G.n := by have := a.isLt; omega
                      _ = (l + 1) * G.n := by ring
                      _ ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
                  omega
                · simp only [List.mem_singleton, Fin.ext_iff]; omega
            · rw [dite_eq_right_of_eq_false (eq_false h5)]
              simp only [List.not_mem_nil, false_iff]
              rintro (⟨i, _, hui, _⟩ | ⟨i, _, hui, _⟩ | ⟨l, _, a, _, hui, _⟩ | ⟨a, hui,
                _⟩) <;> omega

private lemma triDB_cons_replicate_a {G : TriangleInst} (hn : 1 ≤ G.n)
    {u w v : Fin (6 * G.n + 2)} {x : Option (Fin 2)}
    (he : (u, x, w) ∈ (triDB G hn).toGraphDB.graph.edges)
    (rest : (triDB G hn).toGraphDB.graph.Path w v) {k : ℕ}
    (hk : (SigmaGraph.Path.cons he rest).word = List.replicate k triSymA) :
    ∃ k', k = k' + 1 ∧ rest.word = List.replicate k' triSymA ∧
      ((∃ i < G.n, u.val = 2 + i ∧
          ((i + 1 < G.n ∧ w.val = 2 + i + 1) ∨ w.val = 2 + 2 * G.n + i)) ∨
       (∃ i < G.n, u.val = 2 + G.n + i ∧ i + 1 < G.n ∧ w.val = 2 + G.n + i + 1) ∨
       (∃ l < 3, ∃ a b : Fin G.n,
          u.val = 2 + 2 * G.n + l * G.n + a.val ∧
          w.val = 2 + 2 * G.n + (l + 1) * G.n + b.val ∧
          G.adj a b = true) ∨
       (∃ a : Fin G.n, u.val = 2 + 5 * G.n + a.val ∧ w.val = 2 + G.n + a.val)) := by
  rcases (triDB_edge_iff G hn u w x).mp he with ⟨rfl, _⟩ | ⟨rfl, hcases⟩
  · cases k with
    | zero =>
      change triSymH :: rest.word = [] at hk
      exact False.elim (List.cons_ne_nil _ _ hk)
    | succ k' =>
      change triSymH :: rest.word = triSymA :: List.replicate k' triSymA at hk
      exact False.elim (triSymA_ne_triSymH (List.cons.inj hk).1.symm)
  · cases k with
    | zero =>
      change triSymA :: rest.word = [] at hk
      exact False.elim (List.cons_ne_nil _ _ hk)
    | succ k' =>
      change triSymA :: rest.word = triSymA :: List.replicate k' triSymA at hk
      exact ⟨k', rfl, (List.cons.inj hk).2, hcases⟩

private theorem triDB_path_T {G : TriangleInst} (hn : 1 ≤ G.n) :
    ∀ {u v : Fin (6 * G.n + 2)} (p : (triDB G hn).toGraphDB.graph.Path u v) (k : ℕ),
      p.word = List.replicate k triSymA →
      ∀ j < G.n, u.val = 2 + G.n + j → v.val = 2 + 2 * G.n - 1 → j + k = G.n - 1 := by
  intro u v p
  induction p with
  | nil _ =>
    intro k hk j hj hu hv
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ _ =>
        change [] = triSymA :: _ at hk
        exact False.elim (List.cons_ne_nil _ _ hk.symm)
    omega
  | @cons u w v x he rest ih =>
    intro k hk j hj hu hv
    obtain ⟨k', rfl, hrest_w, hcases⟩ := triDB_cons_replicate_a hn he rest hk
    rcases hcases with ⟨i, _, hui, _⟩ | ⟨i, hi, hui, hlt, hw⟩ | ⟨l, _, a, _, hui, _⟩ |
        ⟨a, hui, _⟩
    · omega
    · have := ih k' hrest_w (i + 1) hlt hw hv; omega
    · omega
    · omega

private theorem triDB_path_L3 {G : TriangleInst} (hn : 1 ≤ G.n)
    {u v : Fin (6 * G.n + 2)} (p : (triDB G hn).toGraphDB.graph.Path u v) (k : ℕ)
    (hk : p.word = List.replicate k triSymA) (a : Fin G.n)
    (hu : u.val = 2 + 5 * G.n + a.val) (hv : v.val = 2 + 2 * G.n - 1) :
    1 ≤ k ∧ a.val + k = G.n := by
  cases p with
  | nil _ => omega
  | @cons _ w _ x he rest =>
    obtain ⟨k', rfl, hrest_w, hcases⟩ := triDB_cons_replicate_a hn he rest hk
    rcases hcases with ⟨i, _, hui, _⟩ | ⟨i, _, hui, _⟩ | ⟨l, hl, b, _, hui, _⟩ | ⟨b, hui, hw⟩
    · omega
    · omega
    · have : l * G.n + b.val < 3 * G.n := by
        calc l * G.n + b.val < l * G.n + G.n := by have := b.isLt; omega
          _ = (l + 1) * G.n := by ring
          _ ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
      omega
    · have hT := triDB_path_T hn rest k' hrest_w b.val b.isLt hw hv
      have : a.val = b.val := by omega
      omega

private theorem triDB_path_L {G : TriangleInst} (hn : 1 ≤ G.n)
    (l : ℕ) (hl : l < 3) {u v : Fin (6 * G.n + 2)}
    (p : (triDB G hn).toGraphDB.graph.Path u v) (k : ℕ)
    (hk : p.word = List.replicate k triSymA) (a : Fin G.n)
    (hu : u.val = 2 + 2 * G.n + l * G.n + a.val) (hv : v.val = 2 + 2 * G.n - 1) :
    ∃ (b : Fin G.n) (w : Fin (6 * G.n + 2)) (rest : (triDB G hn).toGraphDB.graph.Path w v),
      1 ≤ k ∧ G.adj a b = true ∧ w.val = 2 + 2 * G.n + (l + 1) * G.n + b.val ∧
      rest.word = List.replicate (k - 1) triSymA := by
  have hmul_lt : l * G.n + a.val < 3 * G.n := by
    calc l * G.n + a.val < l * G.n + G.n := by have := a.isLt; omega
      _ = (l + 1) * G.n := by ring
      _ ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
  cases p with
  | nil _ => omega
  | @cons _ w _ x he rest =>
    obtain ⟨k', rfl, hrest_w, hcases⟩ := triDB_cons_replicate_a hn he rest hk
    rcases hcases with ⟨i, _, hui, _⟩ | ⟨i, _, hui, _⟩ |
        ⟨l', hl', a', b', hui, hwi, hadj⟩ | ⟨b, hui, _⟩
    · omega
    · omega
    · have hl_eq : l' = l := by
        have heq : l * G.n + a.val = l' * G.n + a'.val := by omega
        have h1 : (l * G.n + a.val) / G.n = l := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < G.n),
            Nat.div_eq_of_lt a.isLt, Nat.zero_add]
        have h2 : (l' * G.n + a'.val) / G.n = l' := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < G.n),
            Nat.div_eq_of_lt a'.isLt, Nat.zero_add]
        rw [heq] at h1; exact h2.symm.trans h1
      subst hl_eq
      have ha_eq : a' = a := Fin.ext (by omega)
      subst ha_eq
      exact ⟨b', w, rest, by omega, hadj, hwi, by simpa using hrest_w⟩
    · omega

private theorem triDB_path_S {G : TriangleInst} (hn : 1 ≤ G.n) :
    ∀ {u v : Fin (6 * G.n + 2)} (p : (triDB G hn).toGraphDB.graph.Path u v) (k : ℕ),
      p.word = List.replicate k triSymA →
      ∀ i < G.n, u.val = 2 + i → v.val = 2 + 2 * G.n - 1 →
      ∃ r y z w : Fin G.n,
        G.adj r y = true ∧ G.adj y z = true ∧ G.adj z w = true ∧
        i ≤ r.val ∧ r.val + G.n + 4 = i + w.val + k := by
  intro u v p
  induction p with
  | nil _ => intro _ _ i hi hu hv; omega
  | @cons u w v x he rest ih =>
    intro k hk i hi hu hv
    obtain ⟨k', rfl, hrest_w, hcases⟩ := triDB_cons_replicate_a hn he rest hk
    rcases hcases with ⟨i', _, hui, hrest⟩ | ⟨i', _, hui, _⟩ |
        ⟨l, _, a, _, hui, _⟩ | ⟨a, hui, _⟩
    · have hi_eq : i' = i := by omega
      subst i'
      rcases hrest with ⟨hlt, hw⟩ | hw
      · obtain ⟨r, y, z, t, h1, h2, h3, hir, hlen⟩ := ih k' hrest_w (i + 1) hlt hw hv
        exact ⟨r, y, z, t, h1, h2, h3, by omega, by omega⟩
      · obtain ⟨y, w₁, r₁, hk1, h1, hw1, hword1⟩ :=
          triDB_path_L hn 0 (by omega) rest k' hrest_w ⟨i, hi⟩ (by simpa using hw) hv
        obtain ⟨z, w₂, r₂, hk2, h2, hw2, hword2⟩ :=
          triDB_path_L hn 1 (by omega) r₁ (k' - 1) hword1 y hw1 hv
        obtain ⟨t, w₃, r₃, hk3, h3, hw3, hword3⟩ :=
          triDB_path_L hn 2 (by omega) r₂ (k' - 1 - 1) hword2 z hw2 hv
        have h3' := triDB_path_L3 hn r₃ (k' - 1 - 1 - 1) hword3 t (by omega) hv
        exact ⟨⟨i, hi⟩, y, z, t, h1, h2, h3, le_rfl, by dsimp only; omega⟩
    · omega
    · omega
    · omega

/-- Exact semantic equivalence for Theorem 5.6: `triQuery G.n` evaluates to non-empty on
`triDB G hn` if and only if `G` contains a triangle. -/
theorem triDB_boole_iff (G : TriangleInst) (hn : 1 ≤ G.n) :
    rpqBoolePred (triDB G hn, triQuery G.n) ↔ G.HasTriangle := by
  rw [rpqBoolePred_iff, rpqBoole_iff]
  constructor
  · rintro ⟨⟨u, v⟩, _, _, p, hpw⟩
    rw [triQuery_lang] at hpw
    change p.word = _ at hpw
    cases p with
    | nil _ =>
      change [] = triSymH :: _ at hpw
      exact False.elim (List.cons_ne_nil _ _ hpw.symm)
    | @cons u w v x he rest =>
      have hmem := (triDB_edge_iff G hn u w x).mp he
      rcases hmem with ⟨rfl, (⟨hu0, hw2⟩ | ⟨_, hw1⟩)⟩ | ⟨rfl, _⟩
      · change triSymH :: rest.word =
          triSymH :: (List.replicate (G.n + 4) triSymA ++ [triSymH]) at hpw
        replace hpw := (List.cons.inj hpw).2
        obtain ⟨c, q', hc, hqw⟩ := by
          have hsplit' : ∀ {a b : Fin (6 * G.n + 2)} (q : (triDB G hn).toGraphDB.graph.Path a b)
              (m : ℕ), 2 ≤ a.val → q.word = List.replicate m triSymA ++ [triSymH] →
              ∃ c : Fin (6 * G.n + 2), ∃ q' : (triDB G hn).toGraphDB.graph.Path a c,
                c.val = 2 + 2 * G.n - 1 ∧ q'.word = List.replicate m triSymA := by
            intro a b q
            induction q with
            | nil _ =>
              intro m _ hm
              change [] = _ ++ [triSymH] at hm
              exact False.elim
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hm.symm)
            | @cons a d b y hey qrest ih =>
              intro m ha2 hm
              have hmy := (triDB_edge_iff G hn a d y).mp hey
              rcases hmy with ⟨rfl, (⟨ha0, _⟩ | ⟨hat, _⟩)⟩ | ⟨rfl, hcases⟩
              · omega
              · cases m with
                | zero => exact ⟨a, .nil (Finset.mem_univ a), hat, rfl⟩
                | succ m' =>
                  change triSymH :: qrest.word =
                    triSymA :: (List.replicate m' triSymA ++ [triSymH]) at hm
                  exact False.elim (triSymA_ne_triSymH (List.cons.inj hm).1.symm)
              · cases m with
                | zero =>
                  change triSymA :: qrest.word = [triSymH] at hm
                  exact False.elim (triSymA_ne_triSymH (List.cons.inj hm).1)
                | succ m' =>
                  change triSymA :: qrest.word =
                    triSymA :: (List.replicate m' triSymA ++ [triSymH]) at hm
                  have hd2 : 2 ≤ d.val := by
                    rcases hcases with ⟨_, _, _, (⟨_, hd⟩ | hd)⟩ | ⟨_, _, _, _, hd⟩ |
                        ⟨_, _, _, _, _, hd, _⟩ | ⟨_, _, hd⟩ <;> omega
                  obtain ⟨c, q', hc, hqw⟩ := ih m' hd2 (List.cons.inj hm).2
                  exact ⟨c, .cons hey q', hc, congrArg (triSymA :: ·) hqw⟩
          exact hsplit' rest (G.n + 4) (by omega) hpw
        obtain ⟨r, y, z, t, h1, h2, h3, _, hlen⟩ :=
          triDB_path_S hn q' (G.n + 4) hqw 0 (by omega) hw2 hc
        have hrt : t = r := Fin.ext (by omega)
        rw [hrt] at h3
        exact ⟨r, y, z, h1, h2, by rw [G.symm]; exact h3⟩
      · -- `w = 1` has no outgoing edges, contradicting `rest.word = a^{n+4} ++ [#]`
        change triSymH :: rest.word =
          triSymH :: (List.replicate (G.n + 4) triSymA ++ [triSymH]) at hpw
        replace hpw := (List.cons.inj hpw).2
        cases rest with
        | nil _ =>
          change [] = _ ++ [triSymH] at hpw
          exact False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hpw.symm)
        | @cons _ z _ y hey _ =>
          have hmy := (triDB_edge_iff G hn _ z y).mp hey
          rcases hmy with ⟨_, (⟨h0, _⟩ | ⟨ht, _⟩)⟩ | ⟨_, hcases⟩
          · omega
          · omega
          · rcases hcases with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, h,
            _⟩ <;> omega
      · change triSymA :: rest.word = triSymH :: _ at hpw
        exact False.elim (triSymA_ne_triSymH (List.cons.inj hpw).1)
  · rintro ⟨i, j, k, hij, hjk, hik⟩
    let D := (triDB G hn).toGraphDB.graph
    have hnv : (triDB G hn).numVerts = 6 * G.n + 2 := rfl
    have hki : G.adj k i = true := by rw [G.symm]; exact hik
    -- Build chain s_0 → ... → s_i (word a^i)
    have hSchain : ∀ m (hm : m < G.n),
        ∃ p : D.Path ⟨2, by omega⟩ ⟨2 + m, by omega⟩, p.word = List.replicate m triSymA := by
      intro m
      induction m with
      | zero => intro _; exact ⟨.nil (Finset.mem_univ _), rfl⟩
      | succ m ih =>
        intro hm
        obtain ⟨p, hp⟩ := ih (by omega)
        have he : (⟨2 + m, by omega⟩, some triSymA, ⟨2 + m + 1, by omega⟩) ∈ D.edges := by
          exact (triDB_edge_iff G hn _ _ _).mpr
            (Or.inr ⟨rfl, Or.inl ⟨m, by omega, rfl, Or.inl ⟨hm, rfl⟩⟩⟩)
        refine ⟨p.append (.single he), ?_⟩
        rw [SigmaGraph.Path.word_append, hp, show (SigmaGraph.Path.single he).word =
          [triSymA] from rfl]
        exact (List.replicate_succ' (a := triSymA) (n := m)).symm
    -- Build chain t_m → ... → t_{n-1} (word a^{n - 1 - m})
    have hTchain : ∀ d (hd : d < G.n),
        ∃ p : D.Path ⟨2 + G.n + (G.n - 1 - d), by omega⟩ ⟨2 + 2 * G.n - 1, by omega⟩,
          p.word = List.replicate d triSymA := by
      intro d
      induction d with
      | zero =>
        intro _
        have heq : (⟨2 + G.n + (G.n - 1 - 0), by omega⟩ : Fin (triDB G hn).numVerts) =
            ⟨2 + 2 * G.n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact ⟨.nil (Finset.mem_univ _), rfl⟩
      | succ d ih =>
        intro hd
        obtain ⟨p, hp⟩ := ih (by omega)
        have he : (⟨2 + G.n + (G.n - 1 - (d + 1)), by omega⟩, some triSymA,
            ⟨2 + G.n + (G.n - 1 - d), by omega⟩) ∈ D.edges := by
          exact (triDB_edge_iff G hn _ _ _).mpr
            (Or.inr ⟨rfl, Or.inr (Or.inl ⟨G.n - 1 - (d + 1), by omega, rfl, by omega,
              by dsimp only; omega⟩)⟩)
        refine ⟨.cons he p, ?_⟩
        exact congrArg (triSymA :: ·) hp
    obtain ⟨pS, hpS⟩ := hSchain i.val i.isLt
    obtain ⟨pT, hpT⟩ := hTchain (G.n - 1 - i.val) (by omega)
    have hpT' : ∃ p : D.Path ⟨2 + G.n + i.val, by omega⟩ ⟨2 + 2 * G.n - 1, by omega⟩,
        p.word = List.replicate (G.n - 1 - i.val) triSymA := by
      have heq : (⟨2 + G.n + (G.n - 1 - (G.n - 1 - i.val)), by omega⟩ :
            Fin (triDB G hn).numVerts) =
          ⟨2 + G.n + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact heq ▸ ⟨pT, hpT⟩
    obtain ⟨pT, hpT⟩ := hpT'
    have he0 : (⟨0, by omega⟩, some triSymH, ⟨2, by omega⟩) ∈ D.edges :=
      (triDB_edge_iff G hn _ _ _).mpr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    have heS : (⟨2 + i.val, by omega⟩, some triSymA, ⟨2 + 2 * G.n +
      i.val, by omega⟩) ∈ D.edges :=
      (triDB_edge_iff G hn _ _ _).mpr (Or.inr ⟨rfl, Or.inl ⟨i.val, i.isLt, rfl, Or.inr rfl⟩⟩)
    have he1 : (⟨2 + 2 * G.n + i.val, by omega⟩, some triSymA,
        ⟨2 + 2 * G.n + G.n + j.val, by omega⟩) ∈ D.edges := by
      apply (triDB_edge_iff G hn _ _ _).mpr
      right; refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨0, by omega, i, j, ?_, ?_, hij⟩))⟩
      · simp
      · simp
    have he2 : (⟨2 + 2 * G.n + G.n + j.val, by omega⟩, some triSymA,
        ⟨2 + 2 * G.n + 2 * G.n + k.val, by omega⟩) ∈ D.edges := by
      apply (triDB_edge_iff G hn _ _ _).mpr
      right; refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨1, by omega, j, k, ?_, ?_, hjk⟩))⟩
      · simp
      · simp
    have he3 : (⟨2 + 2 * G.n + 2 * G.n + k.val, by omega⟩, some triSymA,
        ⟨2 + 5 * G.n + i.val, by omega⟩) ∈ D.edges := by
      apply (triDB_edge_iff G hn _ _ _).mpr
      right; refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨2, by omega, k, i, ?_, ?_, hki⟩))⟩
      · simp
      · simp; omega
    have he4 : (⟨2 + 5 * G.n + i.val, by omega⟩, some triSymA,
        ⟨2 + G.n + i.val, by omega⟩) ∈ D.edges :=
      (triDB_edge_iff G hn _ _ _).mpr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))⟩)
    have heF : (⟨2 + 2 * G.n - 1, by omega⟩, some triSymH, ⟨1, by omega⟩) ∈ D.edges :=
      (triDB_edge_iff G hn _ _ _).mpr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
    let pMid : D.Path ⟨2 + i.val, by omega⟩ ⟨2 + G.n + i.val, by omega⟩ :=
      .cons heS (.cons he1 (.cons he2 (.cons he3 (.single he4))))
    let pFull : D.Path ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      .cons he0 ((pS.append pMid).append (pT.append (.single heF)))
    refine ⟨(⟨0, by change 0 < 6 * G.n + 2; omega⟩, ⟨1, by change 1 < 6 * G.n + 2; omega⟩),
      Finset.mem_univ _, Finset.mem_univ _, pFull, ?_⟩
    rw [triQuery_lang]
    change pFull.word = _
    have hwMid : pMid.word = List.replicate 5 triSymA := rfl
    have hwFull : pFull.word =
        triSymH :: ((List.replicate i.val triSymA ++ List.replicate 5 triSymA) ++
          (List.replicate (G.n - 1 - i.val) triSymA ++ [triSymH])) := by
      change triSymH :: ((pS.append pMid).append (pT.append (.single heF))).word = _
      rw [SigmaGraph.Path.word_append, SigmaGraph.Path.word_append, SigmaGraph.Path.word_append,
        hpS, hwMid, hpT]
      rfl
    rw [hwFull, ← List.replicate_add, ← List.append_assoc, ← List.replicate_add,
      show i.val + 5 + (G.n - 1 - i.val) = G.n + 4 by have := i.isLt; omega]

/-! ### 2. Word-RAM Reduction Program `triDBPrep` and `triangleToBooleWrap` -/

/-- `O(n^2)` Word-RAM preparation program mapping `encodeTriangle G` (`n = G.n ≥ 1`) to
`encodeDBQuery (triDB G hn, triQuery G.n)` in banks `10..13`, with length registers `10..14` and
bank index registers `15..19`, keeping registers `≥ 40` and banks `≥ 400` zeroed. -/
@[expose] def triDBPrep : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0) -- n
    , .assign 1 (.binOp .add (.binOp .mul (.lit 6) (.reg 0)) (.lit 2)) -- N = 6n + 2
    , .assign 2 (.lit 1) -- cur = 1 (after edge (s', #, s_0))
    -- Vertex 0 (s'): off[0..2] = 0, edge[0] = 2
    , .store (.lit 11) (.lit 0) (.lit 0)
    , .store (.lit 11) (.lit 1) (.lit 0)
    , .store (.lit 11) (.lit 2) (.lit 0)
    , .store (.lit 12) (.lit 0) (.lit 2)
    -- Vertex 1 (t'): off[3..5] = 1
    , .store (.lit 11) (.lit 3) (.lit 1)
    , .store (.lit 11) (.lit 4) (.lit 1)
    , .store (.lit 11) (.lit 5) (.lit 1)
    -- Vertices 2 + i (s_i, i = 0 .. n - 1)
    , .forRange 20 (.reg 0)
        (RAMProg.seqList
          [ .assign 23 (.binOp .mul (.lit 3) (.binOp .add (.lit 2) (.reg 20)))
          , .store (.lit 11) (.reg 23) (.reg 2)
          , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
          , .ite (.binOp .lt (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
              (RAMProg.seqList
                [ .store (.lit 12) (.reg 2) (.binOp .add (.lit 3) (.reg 20))
                , .assign 2 (.binOp .add (.reg 2) (.lit 1))
                ])
              .skip
          , .store (.lit 12) (.reg 2)
              (.binOp .add (.binOp .add (.lit 2) (.binOp .mul (.lit 2) (.reg 0))) (.reg 20))
          , .assign 2 (.binOp .add (.reg 2) (.lit 1))
          , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2)
          ])
    -- Vertices 2 + n + i (t_i, i = 0 .. n - 1)
    , .forRange 20 (.reg 0)
        (RAMProg.seqList
          [ .assign 23 (.binOp .mul (.lit 3)
              (.binOp .add (.binOp .add (.lit 2) (.reg 0)) (.reg 20)))
          , .store (.lit 11) (.reg 23) (.reg 2)
          , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
          , .ite (.binOp .lt (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
              (RAMProg.seqList
                [ .store (.lit 12) (.reg 2)
                    (.binOp .add (.binOp .add (.lit 3) (.reg 0)) (.reg 20))
                , .assign 2 (.binOp .add (.reg 2) (.lit 1))
                ])
              .skip
          , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2)
          , .ite (.binOp .eq (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
              (RAMProg.seqList
                [ .store (.lit 12) (.reg 2) (.lit 1)
                , .assign 2 (.binOp .add (.reg 2) (.lit 1))
                ])
              .skip
          ])
    -- Layers l = 0, 1, 2: vertices 2 + 2n + l*n + x
    , .forRange 21 (.lit 3)
        (.forRange 20 (.reg 0)
          (RAMProg.seqList
            [ .assign 23 (.binOp .mul (.lit 3)
                (.binOp .add (.binOp .add (.lit 2)
                  (.binOp .mul (.binOp .add (.lit 2) (.reg 21)) (.reg 0))) (.reg 20)))
            , .store (.lit 11) (.reg 23) (.reg 2)
            , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
            , .assign 24 (.binOp .add (.lit 2)
                (.binOp .mul (.binOp .add (.lit 3) (.reg 21)) (.reg 0)))
            , .forRange 22 (.reg 0)
                (RAMProg.seqList
                  [ .readIn 25 1 (.binOp .add (.binOp .mul (.reg 20) (.reg 0)) (.reg 22))
                  , .ite (.reg 25)
                      (RAMProg.seqList
                        [ .store (.lit 12) (.reg 2) (.binOp .add (.reg 24) (.reg 22))
                        , .assign 2 (.binOp .add (.reg 2) (.lit 1))
                        ])
                      .skip
                  ])
            , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2)
            ]))
    -- Layer l = 3: vertices 2 + 5n + x
    , .forRange 20 (.reg 0)
        (RAMProg.seqList
          [ .assign 23 (.binOp .mul (.lit 3)
              (.binOp .add (.binOp .add (.lit 2) (.binOp .mul (.lit 5) (.reg 0))) (.reg 20)))
          , .store (.lit 11) (.reg 23) (.reg 2)
          , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
          , .store (.lit 12) (.reg 2)
              (.binOp .add (.binOp .add (.lit 2) (.reg 0)) (.reg 20))
          , .assign 2 (.binOp .add (.reg 2) (.lit 1))
          , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2)
          ])
    -- Sentinel + bank 10 metadata
    , .store (.lit 11) (.binOp .mul (.lit 3) (.reg 1)) (.reg 2)
    , .store (.lit 10) (.lit 0) (.reg 1)
    , .store (.lit 10) (.lit 1) (.lit 3)
    , .store (.lit 10) (.lit 2) (.reg 2)
    -- Query bank 13: [4, 2, 4] ++ repeat(n+3, [4, 1]) ++ [1, 2]
    , .store (.lit 13) (.lit 0) (.lit 4)
    , .store (.lit 13) (.lit 1) (.lit 2)
    , .store (.lit 13) (.lit 2) (.lit 4)
    , .forRange 20 (.binOp .add (.reg 0) (.lit 3))
        (RAMProg.seqList
          [ .store (.lit 13) (.binOp .add (.lit 3) (.binOp .mul (.lit 2) (.reg 20))) (.lit 4)
          , .store (.lit 13) (.binOp .add (.lit 4) (.binOp .mul (.lit 2) (.reg 20))) (.lit 1)
          ])
    , .store (.lit 13) (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 9)) (.lit 1)
    , .store (.lit 13) (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 10)) (.lit 2)
    -- Length regs 10..14 and bank regs 15..19
    , .assign 10 (.lit 3)
    , .assign 11 (.binOp .add (.binOp .mul (.lit 3) (.reg 1)) (.lit 1))
    , .assign 12 (.reg 2)
    , .assign 13 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 11))
    , .assign 14 (.lit 0)
    , .assign 15 (.lit 10)
    , .assign 16 (.lit 11)
    , .assign 17 (.lit 12)
    , .assign 18 (.lit 13)
    , .assign 19 (.lit 14)
    ]

/-- Length-register mapping for `triDBPrep`. -/
@[expose] def triLenReg (b : ℕ) : ℕ :=
  if b = 0 then 10 else if b = 1 then 11 else if b = 2 then 12 else if b = 3 then 13 else 14

theorem triLenReg_eq (b : ℕ) :
    triLenReg b =
      if b = 0 then 10 else if b = 1 then 11 else if b = 2 then 12 else if b = 3 then 13 else 14 :=
        rfl

/-- Bank-register mapping for `triDBPrep`. -/
@[expose] def triBankReg (b : ℕ) : ℕ :=
  if b = 0 then 15 else if b = 1 then 16 else if b = 2 then 17 else if b = 3 then 18 else 19

theorem triBankReg_eq (b : ℕ) :
    triBankReg b =
      if b = 0 then 15 else if b = 1 then 16 else if b = 2 then 17 else if b = 3 then 18 else 19 :=
        rfl

/-- Raw composition of `triDBPrep` with an `RPQ-Boole` decider `M` (used when `G.n ≥ 1`). -/
@[expose] def triangleToBooleCore (M : WordRAM) : WordRAM :=
  WordRAM.composeReduce triDBPrep 40 39 triLenReg triBankReg 3 M

theorem triangleToBooleCore_eq (M : WordRAM) :
    triangleToBooleCore M = WordRAM.composeReduce triDBPrep 40 39 triLenReg triBankReg 3 M := rfl

/-- Full reduction wrapper turning any `RPQ-Boole` decider `M` over `Fin 2` into a `Triangle`
decider (guarding `n = 0` in `O(1)` time without writing to any bank, since `RAMState.init.mem` is
already zero). -/
@[expose] def triangleToBooleWrap (M : WordRAM) : WordRAM where
  wExp := (triangleToBooleCore M).wExp
  hwExp := (triangleToBooleCore M).hwExp
  outBanks := 1
  outLenReg := fun _ ↦ (triangleToBooleCore M).outLenReg 0
  outBank := fun _ ↦ (triangleToBooleCore M).outBank 0
  prog := RAMProg.seq (.readIn 0 0 (.lit 0))
    (.ite (.reg 0)
      (RAMProg.seq (.assign 0 (.lit 0)) (triangleToBooleCore M).prog)
      (.assign ((triangleToBooleCore M).outLenReg 0) (.lit 1)))

theorem triangleToBooleWrap_wExp (M : WordRAM) :
    (triangleToBooleWrap M).wExp = (triangleToBooleCore M).wExp := rfl
theorem triangleToBooleWrap_outBanks (M : WordRAM) :
    (triangleToBooleWrap M).outBanks = 1 := rfl
theorem triangleToBooleWrap_outLenReg (M : WordRAM) :
    (triangleToBooleWrap M).outLenReg = fun _ ↦ (triangleToBooleCore M).outLenReg 0 := rfl
theorem triangleToBooleWrap_outBank (M : WordRAM) :
    (triangleToBooleWrap M).outBank = fun _ ↦ (triangleToBooleCore M).outBank 0 := rfl
theorem triangleToBooleWrap_prog (M : WordRAM) :
    (triangleToBooleWrap M).prog =
      RAMProg.seq (.readIn 0 0 (.lit 0))
        (.ite (.reg 0)
          (RAMProg.seq (.assign 0 (.lit 0)) (triangleToBooleCore M).prog)
          (.assign ((triangleToBooleCore M).outLenReg 0) (.lit 1))) := rfl

/-! ### 3. Block-Level Verification of `triDBPrep` -/

/-- Adjacency list (as vertex indices) of `(triDB G hn)` for vertex `u` and option code `c`. -/
@[expose] noncomputable def triBlkList (G : TriangleInst) (hn : 1 ≤ G.n) (u c : ℕ) : List ℕ :=
  if hu : u < 6 * G.n + 2 then
    if hc : c < 3 then
      ((triDB G hn).adj ⟨u, hu⟩ ((optionCode (Sym := Fin 2)).symm ⟨c, by simpa using hc⟩)).map
        Fin.val
    else []
  else []

theorem triBlkList_eq (G : TriangleInst) (hn : 1 ≤ G.n) (u c : ℕ) :
    triBlkList G hn u c =
      if hu : u < 6 * G.n + 2 then
          if hc : c < 3 then
            ((triDB G hn).adj ⟨u, hu⟩ ((optionCode (Sym := Fin 2)).symm ⟨c, by simpa using hc⟩)).map
              Fin.val
          else []
        else [] := rfl

/-- CSR prefix invariant stating that banks `11` and `12` match `triBlkList` for `u < uptoV`. -/
@[expose] def triBlocksOk (G : TriangleInst) (hn : 1 ≤ G.n) (uptoV : ℕ) (s : RAMState) : Prop :=
  (0 < uptoV → s.mem 11 0 = 0) ∧
  (∀ u < uptoV, ∀ c < 3,
    let idx := 3 * u + c
    let nextOff := if idx + 1 = 3 * uptoV then s.regs 2 else s.mem 11 (idx + 1)
    let lst := triBlkList G hn u c
    nextOff = s.mem 11 idx + lst.length ∧
    ∀ k (hk : k < lst.length), s.mem 12 (s.mem 11 idx + k) = lst[k]) ∧
  (∀ a ≥ 3 * uptoV, s.mem 11 a = 0) ∧
  (∀ a ≥ s.regs 2, s.mem 12 a = 0)

theorem triBlocksOk_iff (G : TriangleInst) (hn : 1 ≤ G.n) (uptoV : ℕ) (s : RAMState) :
    triBlocksOk G hn uptoV s ↔
      (0 < uptoV → s.mem 11 0 = 0) ∧
        (∀ u < uptoV, ∀ c < 3,
          let idx := 3 * u + c
          let nextOff := if idx + 1 = 3 * uptoV then s.regs 2 else s.mem 11 (idx + 1)
          let lst := triBlkList G hn u c
          nextOff = s.mem 11 idx + lst.length ∧
          ∀ k (hk : k < lst.length), s.mem 12 (s.mem 11 idx + k) = lst[k]) ∧
        (∀ a ≥ 3 * uptoV, s.mem 11 a = 0) ∧
        (∀ a ≥ s.regs 2, s.mem 12 a = 0) := Iff.rfl

theorem triBlocksOk_off_le (G : TriangleInst) (hn : 1 ≤ G.n) (uptoV : ℕ) (s : RAMState)
    (h : triBlocksOk G hn uptoV s) :
    ∀ idx < 3 * uptoV, s.mem 11 idx ≤ s.regs 2 := by
  have hwalk : ∀ d idx, idx + d ≤ 3 * uptoV →
      s.mem 11 idx ≤ (if idx + d = 3 * uptoV then s.regs 2 else s.mem 11 (idx + d)) := by
    intro d
    induction d with
    | zero =>
      intro idx hd
      by_cases he : idx = 3 * uptoV
      · subst he; simp [h.2.2.1 (3 * uptoV) le_rfl]
      · simp [he]
    | succ d ih =>
      intro idx hd
      have hidx_lt : idx < 3 * uptoV := by omega
      have h1 := h.2.1 (idx / 3) (by omega) (idx % 3) (Nat.mod_lt _ (by omega))
      have hidx_eq : 3 * (idx / 3) + idx % 3 = idx := Nat.div_add_mod idx 3
      rw [hidx_eq] at h1
      have hstep : s.mem 11 idx ≤
          (if idx + 1 = 3 * uptoV then s.regs 2 else s.mem 11 (idx + 1)) := by omega
      by_cases h1eq : idx + 1 = 3 * uptoV
      · have hd0 : d = 0 := by omega
        subst hd0; simpa [h1eq] using hstep
      · simp only [h1eq, ↓reduceIte] at hstep
        have h2 := ih (idx + 1) (by omega)
        rw [show idx + 1 + d = idx + (d + 1) by omega] at h2
        exact hstep.trans h2
  intro idx hidx
  have h1 := hwalk (3 * uptoV - idx) idx (by omega)
  rw [show idx + (3 * uptoV - idx) = 3 * uptoV by omega] at h1
  simpa using h1

theorem triDB_adj_map_val (G : TriangleInst) (hn : 1 ≤ G.n) (u c : ℕ)
    (hu : u < 6 * G.n + 2) (hc : c < 3) :
    triBlkList G hn u c =
      if c = 0 then []
      else if c = 1 then
        if h2 : 2 ≤ u ∧ u < 2 + G.n then
          let i := u - 2
          if i + 1 < G.n then [2 + i + 1, 2 + 2 * G.n + i] else [2 + 2 * G.n + i]
        else if h3 : 2 + G.n ≤ u ∧ u < 2 + 2 * G.n then
          let i := u - (2 + G.n)
          if i + 1 < G.n then [2 + G.n + i + 1] else []
        else if h4 : 2 + 2 * G.n ≤ u ∧ u < 2 + 5 * G.n then
          let off := u - (2 + 2 * G.n)
          let l := off / G.n
          let xv : Fin G.n := ⟨off % G.n, Nat.mod_lt _ (by omega)⟩
          ((List.finRange G.n).filter (fun y ↦ G.adj xv y)).map
            (fun y ↦ 2 + 2 * G.n + (l + 1) * G.n + y.val)
        else if 2 + 5 * G.n ≤ u then [2 + G.n + (u - (2 + 5 * G.n))]
        else []
      else
        if u = 0 then [2] else if u = 2 + 2 * G.n - 1 then [1] else [] := by
  dsimp only [triBlkList]
  simp only [hu, hc, ↓reduceDIte]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · rw [show (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) = ⟨0, by decide⟩ from rfl,
      optionCode_symm_fin2_0]
    simp [triDB]
  · rw [show (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) = ⟨1, by decide⟩ from rfl,
      optionCode_symm_fin2_1]
    simp only [triDB, triSymA_ne_triSymH, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    split_ifs <;> simp [List.map_map]
  · rw [show (⟨2, by decide⟩ : Fin (Fintype.card (Fin 2) + 1)) = ⟨2, by decide⟩ from rfl,
      optionCode_symm_fin2_2]
    simp only [triDB, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    split_ifs <;> simp

theorem seqList_append_exec_tri (inp : RAMInput) (l₁ l₂ : List RAMProg) (s : RAMState) :
    (RAMProg.seqList (l₁ ++ l₂)).exec inp s =
      let r1 := (RAMProg.seqList l₁).exec inp s
      let r2 := (RAMProg.seqList l₂).exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
  induction l₁ generalizing s with
  | nil => simp
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b bs => simp only [List.singleton_append,
                     RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
                     RAMProg.exec_seq]
    | cons a as =>
      simp only [List.cons_append,
        RAMProg.seqList_cons_cons,
        RAMProg.exec_seq]
      rw [← List.cons_append, ih]
      dsimp only
      refine Prod.ext rfl
        (Prod.ext (by dsimp only; simp only [Nat.add_assoc])
          (by dsimp only; simp only [max_assoc]))


end

end Papers.arxiv_2101_01945
