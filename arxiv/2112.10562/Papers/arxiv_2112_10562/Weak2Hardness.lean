module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Breen-McKay, Brian Lavallee, Blair
   D. Sullivan, "Hardness of the Generalized Coloring Numbers", arXiv:2112.10562,
   https://arxiv.org/abs/2112.10562, DOI: https://doi.org/10.1016/j.ejc.2023.103709. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10562.Preliminaries
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 3.1: `Weak 2-Orderable` is Para-NP-hard

This module formalizes Section 3.1 of Breen-McKay, Lavallee, and Sullivan, *Hardness of the
Generalized Coloring Numbers* (`arXiv:2112.10562`):

- **Definition 3.1 (`def:wcol2_redux`)**: the gadget graph `wcol2Graph φ` on `Wcol2Vert φ` and its
  polynomial-time encoded counterpart `toWeak2Graph : CNF ℕ → Graph` (with isomorphism
  `wcol2GraphIso`).
- **Lemma 3.2 (`lem:sat-wcol2`)**: `sat_imp_wcol2_le_five` (`φ.Satisfiable → wcol_2(G(φ)) ≤ 5`).
- **Lemma 3.3 (`lem:wcol2-sat`)**: `wcol2_le_five_imp_sat` (`wcol_2(G(φ)) ≤ 5 → φ.Satisfiable`).
- **Theorem 3.4 (`thm:wcol2-hardness`)**: `weak2Orderable_paraNPHard` and
  `weak2Orderable_paraNPComplete` (plus `k = 5` slice NP-completeness
  `weak2Orderable_slice_five_npComplete`).
- **Corollary 3.5 (`cor:wcol2-apx-hardness`)**: unconditional `PromiseProblem.NPHard` of the
  `[5, 6]` gap problem `gapMin_minWeak2Orderability_npHard`, ruling out polynomial-time
  `c`-approximation for every `c < 6 / 5` (`not_isPolyTimeMinApprox_minWeak2Orderability`) and
  strict `6 / 5`-approximation (`not_isStrictPolyTimeMinApprox_minWeak2Orderability`) unless
  `P = NP`.
- **Corollary 3.6 (`cor:wcol2-xp-hardness`)**: `weak2Orderable_notMem_XP` and
  `weak2Orderable_mem_XP_iff_pEqNP`.
-/

public section

namespace Papers.arxiv_2112_10562

open _root_.SimpleGraph PaperLib.SimpleGraph PaperLib.Computability Cslib.Complexity
open Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Finset

/-! ### Definition 3.1: The `Weak 2-Orderable` reduction graph `G(φ)` -/

/-- Vertex set of the reduction graph `G(φ)` from Definition 3.1
(`sections/weak2_hardness.tex:8-15`):
- `clause i ℓ` represents `u_i^ℓ` (`ℓ ∈ Fin 6`) for clause `c_i`,
- `pad i b` represents `f_i` (`b = false`) and `f'_i` (`b = true`) when `|c_i| = 2`,
- `lit v b` represents `v_j` (`b = true`, literal `x_j`) and `v'_j` (`b = false`, literal
  `\overline{x}_j`) for each variable `x_j` occurring in `φ`. -/
inductive Wcol2Vert (φ : CNF ℕ) : Type
  | clause (i : Fin φ.length) (l : Fin 6)
  | pad (i : {i : Fin φ.length // φ[i.1].length = 2}) (b : Bool)
  | lit (v : {v : ℕ // v ∈ φ.distinctVars}) (b : Bool)
  deriving DecidableEq

/-- Finite type instance on `Wcol2Vert φ`. -/
instance instFintypeWcol2Vert (φ : CNF ℕ) : Fintype (Wcol2Vert φ) :=
  let e : Wcol2Vert φ ≃
      (Fin φ.length × Fin 6) ⊕
        (({i : Fin φ.length // φ[i.1].length = 2} × Bool) ⊕
          ({v : ℕ // v ∈ φ.distinctVars} × Bool)) :=
    { toFun
        | .clause i l => .inl (i, l)
        | .pad i b => .inr (.inl (i, b))
        | .lit v b => .inr (.inr (v, b))
      invFun
        | .inl (i, l) => .clause i l
        | .inr (.inl (i, b)) => .pad i b
        | .inr (.inr (v, b)) => .lit v b
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Adjacency relation of Definition 3.1 (`sections/weak2_hardness.tex:8-15`). -/
def wcol2Adj (φ : CNF ℕ) : Wcol2Vert φ → Wcol2Vert φ → Prop
  | .lit v₁ b₁, .lit v₂ b₂ => v₁ = v₂ ∧ b₁ ≠ b₂
  | .lit v b, .clause i _ => (v.1, b) ∈ φ[i.1]
  | .clause i _, .lit v b => (v.1, b) ∈ φ[i.1]
  | .pad i _, .clause j _ => i.1 = j
  | .clause j _, .pad i _ => i.1 = j
  | _, _ => False

/-- The reduction graph `G(φ)` of Definition 3.1 (`sections/weak2_hardness.tex:8-15`). -/
def wcol2Graph (φ : CNF ℕ) : SimpleGraph (Wcol2Vert φ) where
  Adj := wcol2Adj φ
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [wcol2Adj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp [wcol2Adj] at h⟩

private lemma mem_distinctVars_of_mem_clause {φ : CNF ℕ} {i : Fin φ.length} {l : Literal ℕ}
    (hl : l ∈ φ[i.1]) : l.1 ∈ φ.distinctVars :=
  CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, l.2, by rcases l with ⟨_, _⟩; exact hl⟩)

private lemma mem_weakReach2_iff {V : Type*} {G : SimpleGraph V} (σ : LinearOrder V) {x y : V} :
    y ∈ weakReachSet G σ.lt 2 x ↔
      σ.lt x y ∧ (G.Adj x y ∨ ∃ m : V, G.Adj x m ∧ G.Adj m y ∧ σ.lt m y) := by
  let _ : LinearOrder V := σ
  constructor
  · rintro ⟨p, hne, _, hlen, hny, hint⟩
    have hxy : x < y := lt_of_le_of_ne (not_lt.mp hny) hne
    refine ⟨hxy, ?_⟩
    match p with
    | Walk.nil => exact (hne rfl).elim
    | Walk.cons hadj Walk.nil => exact Or.inl hadj
    | Walk.cons (v := m) h1 (Walk.cons h2 Walk.nil) =>
      exact Or.inr ⟨m, h1, h2,
        hint m (by simp) (fun h ↦ G.ne_of_adj h1 h.symm) (fun h ↦ G.ne_of_adj h2 h)⟩
    | Walk.cons _ (Walk.cons _ (Walk.cons _ _)) => simp at hlen
  · rintro ⟨hxy, hadj | ⟨m, h1, h2, hmy⟩⟩
    · exact mem_prefixWeakReachSet_of_adj (by omega) hadj (not_lt_of_gt hxy)
    · refine mem_prefixWeakReachSet_of_walk hxy.ne (not_lt_of_gt hxy)
        (Walk.cons h1 (Walk.cons h2 Walk.nil)) (by simp) fun z hz hzx hzy ↦ ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hzx rfl).elim
      · exact hmy
      · exact (hzy rfl).elim

/-! ### Lemma 3.2: `φ` satisfiable implies `wcol_2(G(φ)) ≤ 5` -/

/-- **Lemma 3.2 (`lem:sat-wcol2`, `sections/weak2_hardness.tex:35-38`)**: for every `2C-3SAT`
instance `φ`, if `φ` is satisfiable then `wcol_2(G(φ)) ≤ 5`. -/
theorem sat_imp_wcol2_le_five {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ) (hsat : φ.Satisfiable) :
    wcol (wcol2Graph φ) 2 ≤ 5 := by
  classical
  obtain ⟨A, hA⟩ := hsat
  let rank : Wcol2Vert φ → ℕ × ℕ × ℕ × ℕ
    | .clause i l => (0, i.1, 0, l.1)
    | .pad i b => (0, i.1, 1, b.toNat)
    | .lit v b => (1, v.1, if A v.1 == b then 1 else 0, 0)
  have hrank_inj : Function.Injective rank := by
    intro a b h
    cases a <;> cases b <;> simp only [rank, Prod.mk.injEq] at h
    · exact congrArg₂ Wcol2Vert.clause (Fin.ext h.2.1) (Fin.ext h.2.2.2)
    · exact absurd h.2.2.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.2.2.1 (by decide)
    · rename_i i₁ b₁ i₂ b₂
      exact congrArg₂ Wcol2Vert.pad (Subtype.ext (Fin.ext h.2.1))
        (by have hb := h.2.2.2; cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at hb ⊢)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · rename_i v₁ b₁ v₂ b₂
      obtain rfl : v₁ = v₂ := Subtype.ext h.2.1
      have hb := h.2.2.1
      refine congrArg (Wcol2Vert.lit v₁) ?_
      cases b₁ <;> cases b₂ <;> cases hAv : A v₁.1 <;> simp [hAv] at hb ⊢
  let key : Wcol2Vert φ → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := fun x ↦
    toLex ((rank x).1, toLex ((rank x).2.1, toLex (rank x).2.2))
  let σ : LinearOrder (Wcol2Vert φ) := LinearOrder.lift' key fun a b h ↦ by
    apply hrank_inj
    rcases ha : rank a with ⟨a₁, a₂, a₃, a₄⟩
    rcases hb : rank b with ⟨b₁, b₂, b₃, b₄⟩
    have h' : (a₁, a₂, a₃, a₄) = (b₁, b₂, b₃, b₄) := by simpa [key, ha, hb] using h
    exact h'
  have hcl_lt_lit (i : Fin φ.length) (l : Fin 6) (v : {v // v ∈ φ.distinctVars}) (b : Bool) :
      σ.lt (.clause i l) (.lit v b) :=
    Prod.Lex.left _ _ (show (0 : ℕ) < 1 by decide)
  have hpad_lt_lit (i : {i : Fin φ.length // φ[i.1].length = 2}) (b : Bool)
      (v : {v // v ∈ φ.distinctVars}) (c : Bool) : σ.lt (.pad i b) (.lit v c) :=
    Prod.Lex.left _ _ (show (0 : ℕ) < 1 by decide)
  have hcl_lt_pad (i : {i : Fin φ.length // φ[i.1].length = 2}) (l : Fin 6) (b : Bool) :
      σ.lt (.clause i.1 l) (.pad i b) :=
    Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (show (0 : ℕ) < 1 by decide)))
  have hlit_order (v : {v // v ∈ φ.distinctVars}) (b : Bool) :
      σ.lt (.lit v b) (.lit v (!b)) ↔ A v.1 ≠ b := by
    change key (.lit v b) < key (.lit v (!b)) ↔ A v.1 ≠ b
    cases b <;> cases hAv : A v.1 <;>
      simp [key, rank, hAv, Prod.Lex.lt_iff]
  refine weakColoringNumber_le_iff_exists_linearOrder.mpr ⟨σ, prefixWcol_le_iff.mpr fun u ↦ ?_⟩
  cases u with
  | clause i l =>
    obtain ⟨h2, h3, hnd_vars⟩ := hφ.1 φ[i.1] (List.getElem_mem i.2)
    have hnd_cl : φ[i.1].Nodup := List.Nodup.of_map Prod.fst hnd_vars
    let mkLit (x : {x : Literal ℕ // x ∈ φ[i.1]}) (neg : Bool) : Wcol2Vert φ :=
      .lit ⟨x.1.1, mem_distinctVars_of_mem_clause x.2⟩ (if neg then !x.1.2 else x.1.2)
    let Clit : Finset (Wcol2Vert φ) :=
      φ[i.1].toFinset.attach.biUnion fun x ↦
        let hx : x.1 ∈ φ[i.1] := List.mem_toFinset.mp x.2
        {mkLit ⟨x.1, hx⟩ false, mkLit ⟨x.1, hx⟩ true}
    let Cpad : Finset (Wcol2Vert φ) :=
      if h2 : φ[i.1].length = 2 then {.pad ⟨i, h2⟩ false, .pad ⟨i, h2⟩ true} else ∅
    have hcard_C : #(Clit ∪ Cpad) ≤ 6 := by
      have hcl : #Clit ≤ 2 * φ[i.1].length := by
        calc #Clit ≤ ∑ _x ∈ φ[i.1].toFinset.attach, 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)
          _ = 2 * φ[i.1].length := by
              rw [Finset.sum_const, Finset.card_attach, List.toFinset_card_of_nodup hnd_cl,
                smul_eq_mul, mul_comm]
      by_cases h2 : φ[i.1].length = 2
      · calc #(Clit ∪ Cpad) ≤ #Clit + #Cpad := Finset.card_union_le _ _
          _ ≤ 2 * 2 + 2 := Nat.add_le_add (h2 ▸ hcl)
              (by simp only [Cpad, h2, ↓reduceDIte]; exact Finset.card_le_two)
          _ = 6 := by decide
      · have h3 : φ[i.1].length = 3 := by omega
        simpa [Cpad, h2, h3] using hcl
    -- Satisfying literal `(v₀, b₀) ∈ φ[i.1]` witnesses `lit v₀ (!b₀) ∈ Clit \ W_2(u)`
    have hcl_sat := (CNF.eval_eq_true_iff A φ).mp hA φ[i.1] (List.getElem_mem i.2)
    obtain ⟨l₀, hl₀, hl₀_eval⟩ := (Clause.eval_eq_true_iff A φ[i.1]).mp hcl_sat
    have hAl₀ : A l₀.1 = l₀.2 := by
      simpa [Literal.eval] using hl₀_eval
    let bad : Wcol2Vert φ := mkLit ⟨l₀, hl₀⟩ true
    have hbad_mem : bad ∈ Clit ∪ Cpad := Finset.mem_union_left _ <|
      Finset.mem_biUnion.mpr ⟨⟨l₀, List.mem_toFinset.mpr hl₀⟩, Finset.mem_attach _ _, by simp [bad]⟩
    have hbad_not : bad ∉ weakReachSet (wcol2Graph φ) σ.lt 2 (.clause i l) := by
      rw [mem_weakReach2_iff σ]
      rintro ⟨_, hadj | ⟨m, h1, h2, hmy⟩⟩
      · change (l₀.1, !l₀.2) ∈ φ[i.1] at hadj
        have hne : (l₀.1, !l₀.2) ≠ l₀ := by cases l₀; simp
        have hperm := List.nodup_map_iff_inj_on hnd_cl |>.mp hnd_vars
        exact hne (hperm _ hadj _ hl₀ rfl)
      · cases m with
        | clause _ _ => exact h1
        | pad _ _ => exact h2
        | lit v b =>
          obtain ⟨hveq, hbne⟩ : v = ⟨l₀.1, mem_distinctVars_of_mem_clause hl₀⟩ ∧ b ≠ !l₀.2 := h2
          subst hveq
          have hbeq : b = l₀.2 := by cases b <;> cases hl : l₀.2 <;> simp_all
          subst hbeq
          exact ((hlit_order _ l₀.2).mp hmy) hAl₀
    have hsub : weakReachSet (wcol2Graph φ) σ.lt 2 (.clause i l) ⊆
        ((Clit ∪ Cpad).erase bad : Set (Wcol2Vert φ)) := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun h ↦ hbad_not (h ▸ hy), ?_⟩
      obtain ⟨_, hadj | ⟨m, h1, h2, hmy⟩⟩ := (mem_weakReach2_iff σ).mp hy
      · cases y with
        | clause _ _ => exact hadj.elim
        | pad j b =>
          obtain rfl : j.1 = i := hadj
          refine Finset.mem_union_right _ ?_
          simp only [Cpad, j.2, ↓reduceDIte]
          cases b <;> simp
        | lit v b =>
          have hmem : (v.1, b) ∈ φ[i.1] := hadj
          exact Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
            ⟨⟨(v.1, b), List.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, by simp [mkLit]⟩
      · cases m with
        | clause _ _ => exact h1.elim
        | pad j b =>
          cases y with
          | clause k l' =>
            obtain rfl : j.1 = k := h2
            exact (IsPrefixOrder.asym (hcl_lt_pad j l' b) hmy).elim
          | pad _ _ => exact h2.elim
          | lit _ _ => exact h2.elim
        | lit v b =>
          have hmem : (v.1, b) ∈ φ[i.1] := h1
          cases y with
          | clause k l' => exact (IsPrefixOrder.asym (hcl_lt_lit k l' v b) hmy).elim
          | pad j c => exact (IsPrefixOrder.asym (hpad_lt_lit j c v b) hmy).elim
          | lit w c =>
            obtain ⟨rfl, hbc⟩ : v = w ∧ b ≠ c := h2
            have hc : c = !b := by cases b <;> cases c <;> simp_all
            subst hc
            exact Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
              ⟨⟨(v.1, b), List.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, by simp [mkLit]⟩
    calc (weakReachSet (wcol2Graph φ) σ.lt 2 (.clause i l)).ncard
        ≤ #((Clit ∪ Cpad).erase bad) := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = #(Clit ∪ Cpad) - 1 := Finset.card_erase_of_mem hbad_mem
      _ ≤ 5 := by omega
  | pad i b =>
    have hnd_cl : φ[i.1.1].Nodup :=
      List.Nodup.of_map Prod.fst (hφ.1 φ[i.1.1] (List.getElem_mem i.1.2)).2.2
    let S : Finset (Wcol2Vert φ) :=
      insert (.pad i (!b)) (φ[i.1].toFinset.attach.image fun x ↦
        .lit ⟨x.1.1, mem_distinctVars_of_mem_clause (List.mem_toFinset.mp x.2)⟩ x.1.2)
    have hsub : weakReachSet (wcol2Graph φ) σ.lt 2 (.pad i b) ⊆ (S : Set (Wcol2Vert φ)) := by
      intro y hy
      obtain ⟨huy, hadj | ⟨m, h1, h2, hmy⟩⟩ := (mem_weakReach2_iff σ).mp hy
      · cases y with
        | clause j l =>
          obtain rfl : i.1 = j := hadj
          exact (IsPrefixOrder.asym (hcl_lt_pad i l b) huy).elim
        | pad _ _ => exact hadj.elim
        | lit _ _ => exact hadj.elim
      · cases m with
        | pad _ _ => exact h1.elim
        | lit _ _ => exact h1.elim
        | clause j l =>
          obtain rfl : i.1 = j := h1
          cases y with
          | clause _ _ => exact h2.elim
          | pad k c =>
            have hki : k.1 = i.1 := h2
            have hk : k = i := Subtype.ext hki
            subst hk
            have hcb : c = !b := by
              cases b <;> cases c
              · exact (IsPrefixOrder.irrefl _ huy).elim
              · rfl
              · rfl
              · exact (IsPrefixOrder.irrefl _ huy).elim
            subst hcb
            exact Finset.mem_insert_self _ _
          | lit v c =>
            have hmem : (v.1, c) ∈ φ[i.1] := h2
            exact Finset.mem_insert_of_mem <| Finset.mem_image.mpr
              ⟨⟨(v.1, c), List.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, rfl⟩
    calc (weakReachSet (wcol2Graph φ) σ.lt 2 (.pad i b)).ncard
        ≤ #S := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ 1 + φ[i.1].toFinset.attach.card := by
          rw [add_comm]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      _ = 3 := by simp [Finset.card_attach, List.toFinset_card_of_nodup hnd_cl, i.2]
      _ ≤ 5 := by decide
  | lit v b =>
    let I : Finset (Fin φ.length) := Finset.univ.filter fun i ↦ (v.1, b) ∈ φ[i.1]
    have hI_card : #I = 2 := by
      have hcnt : litClauseCount φ v.1 b = 2 := hφ.2 v.1 (CNF.mem_distinctVars.mp v.2) b
      have heq : ∀ l : List (Clause ℕ),
          litClauseCount l v.1 b =
            #(Finset.univ.filter fun i : Fin l.length ↦ (v.1, b) ∈ l[i.1]) := by
        intro l
        induction l with
        | nil => rfl
        | cons c cs ih =>
          rw [Fin.univ_succ, Finset.filter_cons]
          change (c :: cs).countP (fun d ↦ decide ((v.1, b) ∈ d)) = _
          rw [List.countP_cons]
          change litClauseCount cs v.1 b + (if decide ((v.1, b) ∈ c) then 1 else 0) = _
          rw [ih]
          by_cases hc : (v.1, b) ∈ c <;> simp [hc, Finset.filter_map, Nat.add_comm]
      exact (heq φ).symm.trans hcnt
    let others (i : Fin φ.length) : Finset (Wcol2Vert φ) :=
      ((φ[i.1].toFinset.erase (v.1, b)).attach).image fun x ↦
        .lit ⟨x.1.1, mem_distinctVars_of_mem_clause
          (List.mem_toFinset.mp (Finset.mem_of_mem_erase x.2))⟩ x.1.2
    let S : Finset (Wcol2Vert φ) := insert (.lit v (!b)) (I.biUnion others)
    have hsub : weakReachSet (wcol2Graph φ) σ.lt 2 (.lit v b) ⊆ (S : Set (Wcol2Vert φ)) := by
      intro y hy
      obtain ⟨huy, hadj | ⟨m, h1, h2, _⟩⟩ := (mem_weakReach2_iff σ).mp hy
      · cases y with
        | clause _ _ => exact (IsPrefixOrder.asym (hcl_lt_lit _ _ v b) huy).elim
        | pad _ _ => exact hadj.elim
        | lit w c =>
          obtain ⟨rfl, hbc⟩ : v = w ∧ b ≠ c := hadj
          have hc : c = !b := by cases b <;> cases c <;> simp_all
          subst hc
          exact Finset.mem_insert_self _ _
      · cases y with
        | clause k l' => exact (IsPrefixOrder.asym (hcl_lt_lit k l' v b) huy).elim
        | pad j c => exact (IsPrefixOrder.asym (hpad_lt_lit j c v b) huy).elim
        | lit w c =>
          cases m with
          | pad _ _ => exact h1.elim
          | lit m_v m_b =>
            obtain ⟨rfl, h1b⟩ : v = m_v ∧ b ≠ m_b := h1
            obtain ⟨rfl, h2b⟩ : v = w ∧ m_b ≠ c := h2
            have hc : c = b := by cases b <;> cases m_b <;> cases c <;> simp_all
            subst hc
            exact (IsPrefixOrder.irrefl _ huy).elim
          | clause i _ =>
            have hvi : (v.1, b) ∈ φ[i.1] := h1
            have hwi : (w.1, c) ∈ φ[i.1] := h2
            have hne_lit : (w.1, c) ≠ (v.1, b) := fun h ↦ by
              have hvw : w = v := Subtype.ext (congrArg Prod.fst h)
              have hcb : c = b := congrArg Prod.snd h
              subst hvw hcb
              exact IsPrefixOrder.irrefl _ huy
            have hxe : (w.1, c) ∈ φ[i.1].toFinset.erase (v.1, b) :=
              Finset.mem_erase.mpr ⟨hne_lit, List.mem_toFinset.mpr hwi⟩
            exact Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩,
                Finset.mem_image.mpr ⟨⟨(w.1, c), hxe⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hothers_le : ∀ i ∈ I, #(others i) ≤ 2 := by
      intro i hi
      have hvi : (v.1, b) ∈ φ[i.1].toFinset := List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
      have hcl := hφ.1 φ[i.1] (List.getElem_mem i.2)
      have hnd : φ[i.1].Nodup := List.Nodup.of_map Prod.fst hcl.2.2
      calc #(others i) ≤ #((φ[i.1].toFinset.erase (v.1, b)).attach) := Finset.card_image_le
        _ = φ[i.1].length - 1 := by
            rw [Finset.card_attach, Finset.card_erase_of_mem hvi, List.toFinset_card_of_nodup hnd]
        _ ≤ 2 := by omega
    calc (weakReachSet (wcol2Graph φ) σ.lt 2 (.lit v b)).ncard
        ≤ #S := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ 1 + ∑ i ∈ I, #(others i) := by
          rw [add_comm]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le 1)
      _ ≤ 1 + ∑ _i ∈ I, 2 := Nat.add_le_add_left (Finset.sum_le_sum hothers_le) 1
      _ = 5 := by simp [hI_card]

/-! ### Lemma 3.3: `wcol_2(G(φ)) ≤ 5` implies `φ` satisfiable -/

/-- **Lemma 3.3 (`lem:wcol2-sat`, `sections/weak2_hardness.tex:73-76`)**: for every `2C-3SAT`
instance `φ`, if `wcol_2(G(φ)) ≤ 5` then `φ` is satisfiable. -/
theorem wcol2_le_five_imp_sat {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ)
    (hwcol : wcol (wcol2Graph φ) 2 ≤ 5) : φ.Satisfiable := by
  classical
  obtain ⟨σ, hσ⟩ := weakColoringNumber_le_iff_exists_linearOrder.mp hwcol
  let _ : LinearOrder (Wcol2Vert φ) := σ
  have hreach_le (x : Wcol2Vert φ) : (weakReachSet (wcol2Graph φ) σ.lt 2 x).ncard ≤ 5 :=
    prefixWcol_le_iff.mp hσ x
  let A : ℕ → Bool := fun v ↦
    if hv : v ∈ φ.distinctVars then
      decide (¬ σ.lt (.lit ⟨v, hv⟩ true) (.lit ⟨v, hv⟩ false))
    else false
  refine ⟨A, (CNF.eval_eq_true_iff A φ).mpr fun c hc ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  let i : Fin φ.length := ⟨idx, hidx⟩
  by_contra hunsat
  have hfalse : ∀ l ∈ φ[i.1], ∀ hv : l.1 ∈ φ.distinctVars,
      σ.lt (.lit ⟨l.1, hv⟩ l.2) (.lit ⟨l.1, hv⟩ (!l.2)) := by
    intro l hl hv
    have hl_f : A l.1 ≠ l.2 := fun heq ↦ hunsat <|
      (Clause.eval_eq_true_iff A φ[i.1]).mpr ⟨l, hl, by simp [heq]⟩
    simp only [A, hv, ↓reduceDIte] at hl_f
    rcases l with ⟨v, b⟩
    cases b
    · have hnot : ¬ σ.lt (.lit ⟨v, hv⟩ true) (.lit ⟨v, hv⟩ false) := fun h ↦ hl_f (by simp [h])
      exact lt_of_le_of_ne (not_lt.mp hnot) (by simp)
    · by_contra hnot
      exact hl_f (decide_eq_true fun hlt ↦ hnot hlt)
  -- Choose the `σ`-earliest vertex `u₀` among `u_i^0, …, u_i^5`
  let U : Finset (Wcol2Vert φ) := Finset.univ.image (Wcol2Vert.clause i)
  have hU_card : #U = 6 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by cases h; rfl, Finset.card_fin]
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let u₀ : Wcol2Vert φ := @Finset.min' _ σ U hU_ne
  have hu₀_mem : u₀ ∈ U := @Finset.min'_mem _ σ U hU_ne
  obtain ⟨l₀, -, hu₀_eq⟩ := Finset.mem_image.mp hu₀_mem
  -- No neighbor of all `U` may precede `u₀`
  have hno_before {x : Wcol2Vert φ} (hadj : ∀ l : Fin 6, (wcol2Graph φ).Adj x (.clause i l)) :
      σ.lt u₀ x := by
    have hxu : x ≠ u₀ := fun h ↦ (wcol2Graph φ).ne_of_adj (h ▸ hu₀_eq ▸ hadj l₀) rfl
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) hxu.symm
    have hsub : (U : Set (Wcol2Vert φ)) ⊆ weakReachSet (wcol2Graph φ) σ.lt 2 x := by
      intro y hy
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hy
      have hxlt : σ.lt x (.clause i l) := lt_of_lt_of_le hlt (@Finset.min'_le _ σ U _ hy)
      exact mem_prefixWeakReachSet_of_adj (by omega) (hadj l) (not_lt_of_gt hxlt)
    have h6 : 6 ≤ (weakReachSet (wcol2Graph φ) σ.lt 2 x).ncard := by
      rw [← hU_card, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact absurd (h6.trans (hreach_le x)) (by omega)
  -- Every literal `(v, b) ∈ φ[i.1]` places both `lit v b` and `lit v (!b)` in `W_2(u₀)`
  have hlit_in : ∀ l ∈ φ[i.1], ∀ (hv : l.1 ∈ φ.distinctVars) (neg : Bool),
      Wcol2Vert.lit ⟨l.1, hv⟩ (if neg then !l.2 else l.2) ∈
        weakReachSet (wcol2Graph φ) σ.lt 2 u₀ := by
    intro l hl hv neg
    have hu_lit : σ.lt u₀ (.lit ⟨l.1, hv⟩ l.2) := hno_before fun _ ↦ hl
    have hadj1 : (wcol2Graph φ).Adj u₀ (.lit ⟨l.1, hv⟩ l.2) := by rw [← hu₀_eq]; exact hl
    cases neg
    · exact (mem_weakReach2_iff σ).mpr ⟨hu_lit, Or.inl hadj1⟩
    · have hpair := hfalse l hl hv
      exact (mem_weakReach2_iff σ).mpr ⟨hu_lit.trans hpair,
        Or.inr ⟨.lit ⟨l.1, hv⟩ l.2, hadj1, ⟨rfl, by cases l.2 <;> decide⟩, hpair⟩⟩
  obtain ⟨h2_le, h3_le, hnd_vars⟩ := hφ.1 φ[i.1] (List.getElem_mem i.2)
  have hvars_inj : ∀ {a b : Fin φ[i.1].length}, a ≠ b → φ[i.1][a.1].1 ≠ φ[i.1][b.1].1 := by
    intro a b hab heq
    have hinj := List.nodup_iff_injective_get.mp hnd_vars
    have hab' := @hinj ⟨a.1, by simp⟩ ⟨b.1, by simp⟩ (by simpa using heq)
    exact hab (Fin.ext (Fin.mk.inj hab'))
  have hcontra : 6 ≤ (weakReachSet (wcol2Graph φ) σ.lt 2 u₀).ncard := by
    by_cases h2 : φ[i.1].length = 2
    · let mkL (a : Fin 2) (neg : Bool) : Wcol2Vert φ :=
        let l := φ[i.1][a.1]'(by omega)
        .lit ⟨l.1, mem_distinctVars_of_mem_clause (List.getElem_mem _)⟩
          (if neg then !l.2 else l.2)
      let f : Fin 2 × Bool ⊕ Bool → Wcol2Vert φ
        | .inl (a, neg) => mkL a neg
        | .inr b => .pad ⟨i, h2⟩ b
      have hfinj : Function.Injective f := by
        rintro (⟨a₁, n₁⟩ | b₁) (⟨a₂, n₂⟩ | b₂) h
        · simp only [f, mkL, Wcol2Vert.lit.injEq, Subtype.mk.injEq] at h
          have ha : a₁ = a₂ := by
            by_contra hne
            have hne' : (⟨a₁.1, by omega⟩ : Fin φ[i.1].length) ≠ ⟨a₂.1, by omega⟩ :=
              fun hh ↦ hne (Fin.ext (Fin.mk.inj hh))
            exact hvars_inj hne' h.1
          subst ha
          have hn : n₁ = n₂ := by
            have hb := h.2
            cases n₁ <;> cases n₂ <;> revert hb <;>
              cases (φ[i.1][a₁.1]'(by omega)).2 <;> decide
          exact congrArg Sum.inl (Prod.ext rfl hn)
        · cases h
        · cases h
        · simp only [f, Wcol2Vert.pad.injEq, true_and] at h
          exact congrArg Sum.inr h
      have hsub : ((Finset.univ.image f : Finset (Wcol2Vert φ)) : Set (Wcol2Vert φ)) ⊆
          weakReachSet (wcol2Graph φ) σ.lt 2 u₀ := by
        intro y hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rcases x with ⟨a, neg⟩ | b
        · exact hlit_in _ (List.getElem_mem _) _ neg
        · have hlt := hno_before (x := .pad ⟨i, h2⟩ b) fun _ ↦ rfl
          exact (mem_weakReach2_iff σ).mpr ⟨hlt, Or.inl (by rw [← hu₀_eq]; rfl)⟩
      have hcard6 : #(Finset.univ.image f) = 6 := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_sum,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [← hcard6, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    · have h3 : φ[i.1].length = 3 := by omega
      let f : Fin 3 × Bool → Wcol2Vert φ := fun ⟨a, neg⟩ ↦
        let l := φ[i.1][a.1]'(by omega)
        .lit ⟨l.1, mem_distinctVars_of_mem_clause (List.getElem_mem _)⟩
          (if neg then !l.2 else l.2)
      have hfinj : Function.Injective f := by
        rintro ⟨a₁, n₁⟩ ⟨a₂, n₂⟩ h
        simp only [f, Wcol2Vert.lit.injEq, Subtype.mk.injEq] at h
        have ha : a₁ = a₂ := by
          by_contra hne
          have hne' : (⟨a₁.1, by omega⟩ : Fin φ[i.1].length) ≠ ⟨a₂.1, by omega⟩ :=
            fun hh ↦ hne (Fin.ext (Fin.mk.inj hh))
          exact hvars_inj hne' h.1
        subst ha
        have hn : n₁ = n₂ := by
          have hb := h.2
          cases n₁ <;> cases n₂ <;> revert hb <;>
            cases (φ[i.1][a₁.1]'(by omega)).2 <;> decide
        exact Prod.ext rfl hn
      have hsub : ((Finset.univ.image f : Finset (Wcol2Vert φ)) : Set (Wcol2Vert φ)) ⊆
          weakReachSet (wcol2Graph φ) σ.lt 2 u₀ := by
        intro y hy
        obtain ⟨⟨a, neg⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact hlit_in _ (List.getElem_mem _) _ neg
      have hcard6 : #(Finset.univ.image f) = 6 := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]
      rw [← hcard6, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact absurd (hcontra.trans (hreach_le u₀)) (by omega)

/-- Exact equivalence combining Lemmas 3.2 and 3.3: for any `2C-3SAT` instance `φ`,
`φ.Satisfiable ↔ wcol_2(G(φ)) ≤ 5`. -/
theorem wcol2_le_five_iff_sat {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ) :
    wcol (wcol2Graph φ) 2 ≤ 5 ↔ φ.Satisfiable :=
  ⟨wcol2_le_five_imp_sat hφ, sat_imp_wcol2_le_five hφ⟩

/-! ### Polynomial-time encoded reduction `toWeak2Graph` -/

private def isTwoClause3Bool (φ : CNF ℕ) : Bool :=
  (φ.all fun c ↦
    (decide (c.length = 2) || decide (c.length = 3)) &&
      c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)) &&
    φ.distinctVars.all fun v ↦
      decide ((φ.countP fun c ↦ c.any fun l ↦ decide (l = (v, true))) = 2) &&
      decide ((φ.countP fun c ↦ c.any fun l ↦ decide (l = (v, false))) = 2)

private lemma isTwoClause3Bool_eq_true_iff (φ : CNF ℕ) :
    isTwoClause3Bool φ = true ↔ IsTwoClause3SAT φ := by
  have hnodup_map (c : Clause ℕ) :
      (c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)) = true ↔
        (c.map Prod.fst).Nodup := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.1 < c.length := by simpa using a.2
      have hb : b.1 < c.length := by simpa using b.2
      have ea := h (c[a.1], a.1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ha]))
      have eb := h (c[b.1], b.1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hb]))
      have heq : c[a.1].1 = c[b.1].1 := by simpa using hab
      rw [heq] at ea
      exact Fin.ext (ea.symm.trans eb)
    · intro hnd e he
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
      rw [← heq]
      have hlt' : e.2 < (c.map Prod.fst).length := by simpa using hlt
      simpa using hnd.idxOf_getElem e.2 hlt'
  have hcnt_eq (v : ℕ) (b : Bool) :
      (φ.countP fun c ↦ c.any fun x ↦ decide (x = (v, b))) = litClauseCount φ v b :=
    List.countP_congr fun _ _ ↦ by simp
  simp only [isTwoClause3Bool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, hnodup_map, hcnt_eq, CNF.mem_distinctVars]
  exact and_congr (forall₂_congr fun c _ ↦ ⟨fun ⟨h, hnd⟩ ↦ ⟨by omega, by omega, hnd⟩,
      fun ⟨h2, h3, hnd⟩ ↦ ⟨by omega, hnd⟩⟩)
    (forall₂_congr fun _ _ ↦ ⟨fun ⟨ht, hf⟩ b ↦ by cases b <;> assumption,
      fun h ↦ ⟨h true, h false⟩⟩)

private lemma computableInPolyTime_isTwoClause3Bool :
    ComputableInPolyTime isTwoClause3Bool encCNF encBool := by
  have hcl_ok : ComputableInPolyTime
      (fun c : Clause ℕ ↦
        (decide (c.length = 2) || decide (c.length = 3)) &&
          (c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)))
      (encList (encPair encNat encBool)) encBool := by
    have hcl_len : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length)
        (encList (encPair encNat encBool)) encNat :=
      unary_to_binary.comp (length_list (encPair encNat encBool))
    have heq2 : ComputableInPolyTime (fun c : Clause ℕ ↦ decide (c.length = 2))
        (encList (encPair encNat encBool)) encBool := decide_eq' hcl_len (const 2)
    have heq3 : ComputableInPolyTime (fun c : Clause ℕ ↦ decide (c.length = 3))
        (encList (encPair encNat encBool)) encBool := decide_eq' hcl_len (const 3)
    have hnd : ComputableInPolyTime
        (fun c : Clause ℕ ↦ c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2))
        (encList (encPair encNat encBool)) encBool := by fun_prop
    exact bool_and' (bool_or' heq2 heq3) hnd
  have hcnt : ∀ b : Bool, ComputableInPolyTime
      (fun q : CNF ℕ × ℕ ↦ q.1.countP fun c ↦ c.any fun l ↦ decide (l = (q.2, b)))
      (encPair encCNF encNat) encNat := fun b ↦ by
    have hany : ComputableInPolyTime
        (fun r : (CNF ℕ × ℕ) × Clause ℕ ↦ r.2.any fun l ↦ decide (l = (r.1.2, b)))
        (encPair (encPair encCNF encNat) (encList (encPair encNat encBool))) encBool :=
      anyWithInput (snd _ _) (by fun_prop)
    exact unary_to_binary.comp (countPWithInput (fst _ _) hany)
  have hvars_ok : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.all fun v ↦
        decide ((φ.countP fun c ↦ c.any fun x ↦ decide (x = (v, true))) = 2) &&
        decide ((φ.countP fun c ↦ c.any fun x ↦ decide (x = (v, false))) = 2))
      encCNF encBool :=
    allWithInput (CNF.computableInPolyTime_distinctVars encNat)
      (bool_and' (decide_eq' (hcnt true) (const 2)) (decide_eq' (hcnt false) (const 2)))
  exact bool_and' (allWithInput id' (hcl_ok.comp (snd _ _))) hvars_ok

private def encW2Clause (i l : ℕ) : ℕ := 4 * (6 * i + l)
private def encW2Pad (i : ℕ) (b : Bool) : ℕ := 4 * (2 * i + b.toNat) + 1
private def encW2Lit (v : ℕ) (b : Bool) : ℕ := 4 * (2 * v + b.toNat) + 2

private def buildWeak2Graph (φ : CNF ℕ) : Graph where
  vertices :=
    ((List.range φ.length).flatMap fun i ↦ (List.range 6).map fun l ↦ encW2Clause i l) ++
    (φ.zipIdx.flatMap fun ci ↦
      if ci.1.length == 2 then [encW2Pad ci.2 false, encW2Pad ci.2 true] else []) ++
    (φ.distinctVars.flatMap fun v ↦ [encW2Lit v false, encW2Lit v true])
  edges :=
    (φ.distinctVars.map fun v ↦ (encW2Lit v false, encW2Lit v true)) ++
    (φ.zipIdx.flatMap fun ci ↦
      (ci.1.flatMap fun l ↦
        (List.range 6).map fun k ↦ (encW2Lit l.1 l.2, encW2Clause ci.2 k)) ++
      if ci.1.length == 2 then
        (List.range 6).flatMap fun k ↦
          [(encW2Pad ci.2 false, encW2Clause ci.2 k), (encW2Pad ci.2 true, encW2Clause ci.2 k)]
      else [])

/-- Total polynomial-time graph construction reducing `2C-3SAT` to `Weak 2-Orderable` at `k = 5`
(returning `G(φ)` from Definition 3.1 on valid `2C-3SAT` inputs and `K_7` on malformed inputs). -/
def toWeak2Graph (φ : CNF ℕ) : Graph :=
  if isTwoClause3Bool φ then buildWeak2Graph φ else completeGraphEncoded 7

/-- Polynomial-time computability of `toWeak2Graph`. -/
@[fun_prop]
theorem computableInPolyTime_toWeak2Graph :
    ComputableInPolyTime toWeak2Graph encCNF encGraph := by
  have hlin (a b : ℕ) : ComputableInPolyTime (fun n : ℕ ↦ a * n + b) encNat encNat :=
    binary_add' (binary_mul.comp (prod (const a) id')) (const b)
  have hcl_enc (l : ℕ) : ComputableInPolyTime (fun i : ℕ ↦ encW2Clause i l) encUnary encNat :=
    (binary_mul.comp (prod (const 4)
      (binary_add' (binary_mul.comp (prod (const 6) id')) (const l)))).comp unary_to_binary
  have hpad_enc (b : Bool) : ComputableInPolyTime (fun i : ℕ ↦ encW2Pad i b) encUnary encNat :=
    (hlin 4 1).comp ((hlin 2 b.toNat).comp unary_to_binary)
  have hlit_enc (b : Bool) : ComputableInPolyTime (fun v : ℕ ↦ encW2Lit v b) encNat encNat :=
    (hlin 4 2).comp (hlin 2 b.toNat)
  have hlit_dyn : ComputableInPolyTime (fun l : Literal ℕ ↦ encW2Lit l.1 l.2)
      (encPair encNat encBool) encNat :=
    ((snd encNat encBool).ite ((hlit_enc true).comp (fst encNat encBool))
      ((hlit_enc false).comp (fst encNat encBool))).of_enc_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  let encCI := encPair (encList (encPair encNat encBool)) encUnary
  have hci_is2 : ComputableInPolyTime (fun ci : Clause ℕ × ℕ ↦ ci.1.length == 2) encCI encBool :=
    (unary_beq (length_list (encPair encNat encBool)) (const 2)).comp (fst _ _)
  have hv1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun i ↦
        (List.range 6).map fun l ↦ encW2Clause i l) encCNF (encList encNat) :=
    flatMapWithInput (range.comp (length_list _))
      (mapConst (List.range 6) fun l _ ↦ (hcl_enc l).comp (snd _ _))
  have hv2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦
        if ci.1.length == 2 then [encW2Pad ci.2 false, encW2Pad ci.2 true] else [])
      encCNF (encList encNat) :=
    flatMapWithInput (zipIdx _)
      ((hci_is2.ite
        (cons' ((hpad_enc false).comp (snd _ _))
          (cons' ((hpad_enc true).comp (snd _ _)) (const [])))
        (const [])).comp (snd _ _))
  have hv3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap fun v ↦ [encW2Lit v false, encW2Lit v true])
      encCNF (encList encNat) :=
    flatMapWithInput (CNF.computableInPolyTime_distinctVars encNat)
      ((cons' (hlit_enc false) (cons' (hlit_enc true) (const []))).comp (snd _ _))
  have hverts : ComputableInPolyTime (fun φ ↦ (buildWeak2Graph φ).vertices)
      encCNF (encList encNat) :=
    (listAppend encNat).comp (prod ((listAppend encNat).comp (prod hv1 hv2)) hv3)
  have he1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.map fun v ↦ (encW2Lit v false, encW2Lit v true))
      encCNF (encList (encPair encNat encNat)) :=
    (map (prod (hlit_enc false) (hlit_enc true))).comp
      (CNF.computableInPolyTime_distinctVars encNat)
  have he_ci : ComputableInPolyTime
      (fun ci : Clause ℕ × ℕ ↦
        (ci.1.flatMap fun l ↦
          (List.range 6).map fun k ↦ (encW2Lit l.1 l.2, encW2Clause ci.2 k)) ++
        if ci.1.length == 2 then
          (List.range 6).flatMap fun k ↦
            [(encW2Pad ci.2 false, encW2Clause ci.2 k), (encW2Pad ci.2 true, encW2Clause ci.2 k)]
        else [])
      encCI (encList (encPair encNat encNat)) := by
    have ha : ComputableInPolyTime
        (fun ci : Clause ℕ × ℕ ↦ ci.1.flatMap fun l ↦
          (List.range 6).map fun k ↦ (encW2Lit l.1 l.2, encW2Clause ci.2 k))
        encCI (encList (encPair encNat encNat)) :=
      flatMapWithInput (fst _ _)
        (mapConst (List.range 6) fun k _ ↦
          prod (hlit_dyn.comp (snd _ _)) ((hcl_enc k).comp ((snd _ _).comp (fst _ _))))
    have hb : ComputableInPolyTime
        (fun ci : Clause ℕ × ℕ ↦
          if ci.1.length == 2 then
            (List.range 6).flatMap fun k ↦
              [(encW2Pad ci.2 false, encW2Clause ci.2 k),
               (encW2Pad ci.2 true, encW2Clause ci.2 k)]
          else [])
        encCI (encList (encPair encNat encNat)) :=
      hci_is2.ite
        (flatMapConst (List.range 6) fun k _ ↦
          cons' (prod ((hpad_enc false).comp (snd _ _)) ((hcl_enc k).comp (snd _ _)))
            (cons' (prod ((hpad_enc true).comp (snd _ _)) ((hcl_enc k).comp (snd _ _)))
              (const [])))
        (const [])
    exact (listAppend (encPair encNat encNat)).comp (prod ha hb)
  have he2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦
        (ci.1.flatMap fun l ↦
          (List.range 6).map fun k ↦ (encW2Lit l.1 l.2, encW2Clause ci.2 k)) ++
        if ci.1.length == 2 then
          (List.range 6).flatMap fun k ↦
            [(encW2Pad ci.2 false, encW2Clause ci.2 k), (encW2Pad ci.2 true, encW2Clause ci.2 k)]
        else [])
      encCNF (encList (encPair encNat encNat)) :=
    flatMapWithInput (zipIdx (encList (encPair encNat encBool))) (he_ci.comp (snd _ _))
  have hedges : ComputableInPolyTime (fun φ ↦ (buildWeak2Graph φ).edges)
      encCNF (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (prod he1 he2)
  have hbuild : ComputableInPolyTime buildWeak2Graph encCNF encGraph :=
    encGraph_mk_polyTime hverts hedges
  exact computableInPolyTime_isTwoClause3Bool.ite hbuild (const (completeGraphEncoded 7))

private def encodeWcol2Vert (φ : CNF ℕ) : Wcol2Vert φ → ℕ
  | .clause i l => encW2Clause i.1 l.1
  | .pad i b => encW2Pad i.1.1 b
  | .lit v b => encW2Lit v.1 b

private lemma encodeWcol2Vert_injective (φ : CNF ℕ) : Function.Injective (encodeWcol2Vert φ) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [encodeWcol2Vert, encW2Clause, encW2Pad, encW2Lit] at h
  · rename_i i₁ l₁ i₂ l₂
    exact congrArg₂ Wcol2Vert.clause (Fin.ext (by omega)) (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · rename_i i₁ b₁ i₂ b₂
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at h ⊢ <;> omega
    subst hb
    exact congrArg₂ Wcol2Vert.pad (Subtype.ext (Fin.ext (by omega))) rfl
  · omega
  · omega
  · omega
  · rename_i v₁ b₁ v₂ b₂
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at h ⊢ <;> omega
    subst hb
    exact congrArg₂ Wcol2Vert.lit (Subtype.ext (by omega)) rfl

private lemma mem_buildWeak2Graph_vertices_iff (φ : CNF ℕ) (n : ℕ) :
    n ∈ (buildWeak2Graph φ).vertices ↔ ∃ x : Wcol2Vert φ, encodeWcol2Vert φ x = n := by
  simp only [buildWeak2Graph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_zipIdx_iff_getElem?, beq_iff_eq]
  constructor
  · rintro ((⟨i, hi, l, hl, rfl⟩ | ⟨⟨c, i⟩, hci, hmem⟩) | ⟨v, hv, hmem⟩)
    · exact ⟨.clause ⟨i, hi⟩ ⟨l, hl⟩, rfl⟩
    · dsimp only at hci hmem
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hci
      by_cases h2 : φ[i].length = 2
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨.pad ⟨⟨i, hi⟩, h2⟩ false, rfl⟩
        · exact ⟨.pad ⟨⟨i, hi⟩, h2⟩ true, rfl⟩
      · simp [h2] at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨.lit ⟨v, hv⟩ false, rfl⟩
      · exact ⟨.lit ⟨v, hv⟩ true, rfl⟩
  · rintro ⟨x, rfl⟩
    cases x with
    | clause i l => exact Or.inl (Or.inl ⟨i.1, i.2, l.1, l.2, rfl⟩)
    | pad i b =>
      refine Or.inl (Or.inr ⟨(φ[i.1.1], i.1.1), by simp [i.1.2], ?_⟩)
      cases b <;> simp [i.2, encodeWcol2Vert]
    | lit v b =>
      refine Or.inr ⟨v.1, v.2, ?_⟩
      cases b <;> simp [encodeWcol2Vert]

private lemma mem_buildWeak2Graph_edges_iff (φ : CNF ℕ) (x y : Wcol2Vert φ) :
    (encodeWcol2Vert φ x, encodeWcol2Vert φ y) ∈ (buildWeak2Graph φ).edges ↔
      (∃ v, x = .lit v false ∧ y = .lit v true) ∨
      (∃ v b i l, x = .lit v b ∧ y = .clause i l ∧ (v.1, b) ∈ φ[i.1]) ∨
      (∃ i b l, x = .pad i b ∧ y = .clause i.1 l) := by
  simp only [buildWeak2Graph, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, List.mem_range,
    beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨v, hv, hx, hy⟩ | ⟨⟨c, i⟩, ⟨hi, hci⟩, ⟨lit, hlit, k, hk, hx, hy⟩ | hpad⟩)
    · refine Or.inl ⟨⟨v, hv⟩, encodeWcol2Vert_injective φ hx.symm,
        encodeWcol2Vert_injective φ hy.symm⟩
    · rw [← hci] at hlit
      let vs : {v // v ∈ φ.distinctVars} :=
        ⟨lit.1, mem_distinctVars_of_mem_clause (i := ⟨i, hi⟩) hlit⟩
      exact Or.inr (Or.inl ⟨vs, lit.2, ⟨i, hi⟩, ⟨k, hk⟩,
        encodeWcol2Vert_injective φ hx.symm, encodeWcol2Vert_injective φ hy.symm, hlit⟩)
    · dsimp only at hci hpad
      rw [← hci] at hpad
      by_cases h2 : φ[i].length = 2
      · simp only [h2, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hpad
        obtain ⟨k, hk, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := hpad
        · exact Or.inr (Or.inr ⟨⟨⟨i, hi⟩, h2⟩, false, ⟨k, hk⟩,
            encodeWcol2Vert_injective φ hx, encodeWcol2Vert_injective φ hy⟩)
        · exact Or.inr (Or.inr ⟨⟨⟨i, hi⟩, h2⟩, true, ⟨k, hk⟩,
            encodeWcol2Vert_injective φ hx, encodeWcol2Vert_injective φ hy⟩)
      · simp [h2] at hpad
  · rintro (⟨v, rfl, rfl⟩ | ⟨v, b, i, l, rfl, rfl, hmem⟩ | ⟨i, b, l, rfl, rfl⟩)
    · exact Or.inl ⟨v.1, v.2, rfl, rfl⟩
    · exact Or.inr ⟨(φ[i.1], i.1), ⟨i.2, rfl⟩, Or.inl ⟨(v.1, b), hmem, l.1, l.2, rfl, rfl⟩⟩
    · refine Or.inr ⟨(φ[i.1.1], i.1.1), ⟨i.1.2, rfl⟩, Or.inr ?_⟩
      simp only [i.2, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq]
      exact ⟨l.1, l.2, by cases b <;> simp [encodeWcol2Vert]⟩

/-- Graph isomorphism `G(φ) ≃g (toWeak2Graph φ).induced` for every valid `2C-3SAT` formula `φ`. -/
noncomputable def wcol2GraphIso {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ) :
    wcol2Graph φ ≃g (toWeak2Graph φ).induced := by
  have hb : isTwoClause3Bool φ = true := (isTwoClause3Bool_eq_true_iff φ).mpr hφ
  have hmem (x : Wcol2Vert φ) : encodeWcol2Vert φ x ∈ (toWeak2Graph φ).vertices := by
    simp only [toWeak2Graph, hb, ↓reduceIte]
    exact (mem_buildWeak2Graph_vertices_iff φ _).mpr ⟨x, rfl⟩
  have hsurj (y : {n // n ∈ (toWeak2Graph φ).vertices}) :
      ∃ x : Wcol2Vert φ, encodeWcol2Vert φ x = y.1 := by
    have hy := y.2
    simp only [toWeak2Graph, hb, ↓reduceIte] at hy
    exact (mem_buildWeak2Graph_vertices_iff φ y.1).mp hy
  refine
    { toFun := fun x ↦ ⟨encodeWcol2Vert φ x, hmem x⟩
      invFun := fun y ↦ (hsurj y).choose
      left_inv := fun x ↦ encodeWcol2Vert_injective φ (hsurj ⟨_, hmem x⟩).choose_spec
      right_inv := fun y ↦ Subtype.ext (hsurj y).choose_spec
      map_rel_iff' := fun {x y} ↦ ?_ }
  change (toWeak2Graph φ).toSimpleGraph.Adj (encodeWcol2Vert φ x) (encodeWcol2Vert φ y) ↔
    (wcol2Graph φ).Adj x y
  simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, toWeak2Graph, hb, ↓reduceIte,
    Ne, (encodeWcol2Vert_injective φ).eq_iff, mem_buildWeak2Graph_edges_iff]
  constructor
  · rintro ⟨_, (⟨v, rfl, rfl⟩ | ⟨v, b, i, l, rfl, rfl, hm⟩ | ⟨i, b, l, rfl, rfl⟩) |
      (⟨v, rfl, rfl⟩ | ⟨v, b, i, l, rfl, rfl, hm⟩ | ⟨i, b, l, rfl, rfl⟩)⟩
    · exact ⟨rfl, by decide⟩
    · exact hm
    · exact rfl
    · exact ⟨rfl, by decide⟩
    · exact hm
    · exact rfl
  · intro hadj
    refine ⟨(wcol2Graph φ).ne_of_adj hadj, ?_⟩
    cases x <;> cases y <;> simp only [wcol2Graph, wcol2Adj] at hadj
    · obtain rfl := hadj; exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, hadj⟩))
    · obtain rfl := hadj; exact Or.inl (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl, hadj⟩))
    · obtain ⟨rfl, hne⟩ := hadj
      rename_i v b₁ b₂
      cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · exact Or.inl (Or.inl ⟨v, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨v, rfl, rfl⟩)
      · exact (hne rfl).elim

/-- Gap property of `toWeak2Graph`: every `φ ∈ TwoClause3SAT` maps to a graph with
`wcol_2 ≤ 5`, and every `φ ∉ TwoClause3SAT` maps to a graph with `wcol_2 ≥ 6`. -/
theorem toWeak2Graph_gap (φ : CNF ℕ) :
    (φ ∈ TwoClause3SAT → minWeakROrderability 2 (toWeak2Graph φ) ≤ 5) ∧
      (φ ∉ TwoClause3SAT → 6 ≤ minWeakROrderability 2 (toWeak2Graph φ)) := by
  refine ⟨fun ⟨hφ, hsat⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · change (toWeak2Graph φ).induced.weakColoringNumber 2 ≤ 5
    rw [← weakColoringNumber_congr (wcol2GraphIso hφ) 2]
    exact sat_imp_wcol2_le_five hφ hsat
  · by_cases hφ : IsTwoClause3SAT φ
    · have hunsat : ¬ φ.Satisfiable := fun hs ↦ hnot ⟨hφ, hs⟩
      change 6 ≤ (toWeak2Graph φ).induced.weakColoringNumber 2
      rw [← weakColoringNumber_congr (wcol2GraphIso hφ) 2]
      by_contra hlt
      exact hunsat (wcol2_le_five_imp_sat hφ (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))
    · have hfalse : isTwoClause3Bool φ = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hφ ((isTwoClause3Bool_eq_true_iff φ).mp ht)
      have htg : toWeak2Graph φ = completeGraphEncoded 7 := by simp [toWeak2Graph, hfalse]
      have hval : minWeakROrderability 2 (toWeak2Graph φ) = 6 := by
        rw [htg]; exact wcol_completeGraphEncoded 7 (r := 2) (by decide)
      omega

/-! ### Theorem 3.4, Corollary 3.5, Corollary 3.6, and non-vacuity witnesses -/

/-- Deciding whether `wcol_2(G) ≤ 5` (the `k = 5` slice of `Weak 2-Orderable`) is NP-complete
(`sections/weak2_hardness.tex:100, 108`). -/
theorem weak2Orderable_slice_five_npComplete :
    NPComplete encOrderable (paramSlice orderableParam (WeakROrderable 2) 5) := by
  refine ⟨?_, ?_⟩
  · let noInst : OrderableInstance := ⟨completeGraphEncoded 7, 5⟩
    have hred : PolyTimeReducible encOrderable encOrderable
        (paramSlice orderableParam (WeakROrderable 2) 5) (WeakROrderable 2) :=
      ⟨fun x ↦ if decide (x.bound = 5) then x else noInst,
        (decide_eq' computableInPolyTime_orderable_bound (const 5)).ite id' (const noInst),
        fun x ↦ by
          by_cases hx : x.bound = 5
          · simp only [hx, decide_true, ↓reduceIte]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
          · have h7 : wcol (completeGraphEncoded 7).induced 2 = 6 :=
              wcol_completeGraphEncoded 7 (r := 2) (by decide)
            simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun h ↦ (hx h.2).elim, fun hle ↦ by
              have hle' : wcol (completeGraphEncoded 7).induced 2 ≤ 5 := hle; omega⟩⟩
    exact hred.mem_NP (weakROrderable_mem_NP 2)
  · refine twoClause3SAT_npComplete.2.trans
      ⟨fun φ ↦ ⟨toWeak2Graph φ, 5⟩,
        computableInPolyTime_orderable_mk computableInPolyTime_toWeak2Graph (const 5), fun φ ↦ ?_⟩
    obtain ⟨hyes, hno⟩ := toWeak2Graph_gap φ
    exact ⟨fun h ↦ ⟨hyes h, rfl⟩, fun ⟨hle, _⟩ ↦ Classical.byContradiction fun hn ↦
      Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 5 < 6) (hno hn)) hle⟩

/-- **Theorem 3.4 (`thm:wcol2-hardness`, `sections/weak2_hardness.tex:103-105`)**:
`Weak 2-Orderable` parameterized by the natural parameter `k` is para-NP-hard. -/
theorem weak2Orderable_paraNPHard : ParaNPHard encOrderable orderableParam (WeakROrderable 2) :=
  ParaNPHard.of_const_param_reduction twoClause3SAT_npComplete.2
    (f := fun φ ↦ ⟨toWeak2Graph φ, 5⟩) (k := 5)
    (computableInPolyTime_orderable_mk computableInPolyTime_toWeak2Graph (const 5))
    (fun _ ↦ rfl) fun φ ↦ by
      obtain ⟨hyes, hno⟩ := toWeak2Graph_gap φ
      exact ⟨fun h ↦ hyes h, fun hle ↦ Classical.byContradiction fun hn ↦
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 5 < 6) (hno hn)) hle⟩

/-- `Weak 2-Orderable` parameterized by `k` is para-NP-complete. -/
theorem weak2Orderable_paraNPComplete :
    ParaNPComplete encOrderable orderableParam (WeakROrderable 2) :=
  ⟨weakROrderable_mem_ParaNP 2, weak2Orderable_paraNPHard⟩

/-- **Corollary 3.5 (`cor:wcol2-apx-hardness`, `sections/weak2_hardness.tex:111-113`)**, promise
form: distinguishing `wcol_2(G) ≤ 5` from `wcol_2(G) ≥ 6` is unconditionally `NP`-hard (ratio
`6 / 5`). -/
theorem gapMin_minWeak2Orderability_npHard :
    PromiseProblem.NPHard encGraph
      (PromiseProblem.gapMin (fun G ↦ (minWeakROrderability 2 G : ℝ)) (fun _ ↦ (5 : ℝ))
        (fun _ ↦ ((5 + 1 : ℕ) : ℝ))) :=
  gapMin_npHard_of_nat_gap_reduction twoClause3SAT_npComplete.2
    computableInPolyTime_toWeak2Graph (fun φ h ↦ (toWeak2Graph_gap φ).1 h)
    (fun φ h ↦ (toWeak2Graph_gap φ).2 h)

/-- **Corollary 3.5 (`cor:wcol2-apx-hardness`)**, strict ratio `< 6 / 5`: unless `P = NP`, no
polynomial-time algorithm computes an upper bound strictly less than `(6 / 5) * wcol_2(G)`. -/
theorem not_isStrictPolyTimeMinApprox_minWeak2Orderability (hPneNP : ¬ PEqNP) :
    ¬ ∃ apx : Graph → ℕ,
        IsStrictPolyTimeMinApprox encGraph (minWeakROrderability 2) apx ((6 : ℝ) / 5) := by
  rintro ⟨apx, hapx⟩
  refine not_isStrictPolyTimeMinApprox_of_gap_reduction (a := 5) (by decide)
    gapMin_minWeak2Orderability_npHard hPneNP (alg := apx) ?_
  simpa [show ((5 + 1 : ℕ) : ℝ) = 6 by norm_num] using hapx

/-- **Corollary 3.5 (`cor:wcol2-apx-hardness`)**, factor `c < 6 / 5`: for every `c : ℝ` with
`c < 6 / 5`, unless `P = NP`, no polynomial-time algorithm approximates `Minimum Weak
2-Orderability` within factor `c`. -/
theorem not_isPolyTimeMinApprox_minWeak2Orderability {c : ℝ} (hc : c < (6 : ℝ) / 5)
    (hPneNP : ¬ PEqNP) :
    ¬ ∃ apx : Graph → ℕ, IsPolyTimeMinApprox encGraph (minWeakROrderability 2) apx c := by
  rintro ⟨apx, hapx⟩
  exact not_isPolyTimeMinApprox_of_gap_reduction (a := 5) (by decide)
    gapMin_minWeak2Orderability_npHard
    (by simpa [show ((5 + 1 : ℕ) : ℝ) = 6 by norm_num] using hc) hPneNP hapx

/-- **Corollary 3.6 (`cor:wcol2-xp-hardness`, `sections/weak2_hardness.tex:115-118`)**: unless
`P = NP`, `Weak 2-Orderable` parameterized by `k` is not in `XP` (no `O(n^{f(k)})`-time
algorithm exists). -/
theorem weak2Orderable_notMem_XP (hPneNP : ¬ PEqNP) :
    WeakROrderable 2 ∉ XP encOrderable orderableParam :=
  weak2Orderable_paraNPHard.notMem_XP hPneNP

/-- Exact `XP` collapse equivalence for Corollary 3.6: `Weak 2-Orderable ∈ XP ↔ P = NP`. -/
theorem weak2Orderable_mem_XP_iff_pEqNP :
    WeakROrderable 2 ∈ XP encOrderable orderableParam ↔ PEqNP :=
  weak2Orderable_paraNPComplete.mem_XP_iff_pEqNP

/-- Unconditional non-degenerate satisfiable and unsatisfiable `2C-3SAT` witnesses exhibiting both
sides (`wcol_2(G(φ_yes)) ≤ 5` and `6 ≤ wcol_2(G(φ_no))`) of the Section 3.1 reduction. -/
theorem wcol2_reduction_witnesses :
    ∃ φ_yes φ_no : CNF ℕ,
      IsTwoClause3SAT φ_yes ∧ φ_yes.Satisfiable ∧ wcol (wcol2Graph φ_yes) 2 ≤ 5 ∧
      IsTwoClause3SAT φ_no ∧ ¬ φ_no.Satisfiable ∧ 6 ≤ wcol (wcol2Graph φ_no) 2 := by
  let φ_yes : CNF ℕ :=
    [[(0, true), (1, true)], [(0, true), (1, true)],
     [(0, false), (1, false)], [(0, false), (1, false)]]
  let φ_no : CNF ℕ :=
    [[(0, true), (1, true)], [(0, true), (1, false)],
     [(0, false), (1, true)], [(0, false), (1, false)]]
  have hyes_2c : IsTwoClause3SAT φ_yes := (isTwoClause3Bool_eq_true_iff φ_yes).mp (by decide)
  have hno_2c : IsTwoClause3SAT φ_no := (isTwoClause3Bool_eq_true_iff φ_no).mp (by decide)
  have hyes_sat : φ_yes.Satisfiable :=
    ⟨fun n ↦ n == 0, by simp [φ_yes, CNF.eval, Clause.eval, Literal.eval]⟩
  have hno_unsat : ¬ φ_no.Satisfiable := by
    rintro ⟨A, hA⟩
    cases h0 : A 0 <;> cases h1 : A 1 <;>
      simp [φ_no, CNF.eval, Clause.eval, Literal.eval, h0, h1] at hA
  have hno_ge : 6 ≤ wcol (wcol2Graph φ_no) 2 := by
    by_contra hlt
    exact hno_unsat (wcol2_le_five_imp_sat hno_2c (by omega))
  exact ⟨φ_yes, φ_no, hyes_2c, hyes_sat, sat_imp_wcol2_le_five hyes_2c hyes_sat,
    hno_2c, hno_unsat, hno_ge⟩

end Papers.arxiv_2112_10562
