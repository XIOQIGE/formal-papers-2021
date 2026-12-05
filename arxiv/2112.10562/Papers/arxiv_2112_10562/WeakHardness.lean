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

public import Papers.arxiv_2112_10562.Weak2Hardness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 3.2: `Weak r-Orderable` is Para-NP-hard

This module formalizes Section 3.2 of Breen-McKay, Lavallee, and Sullivan, *Hardness of the
Generalized Coloring Numbers* (`arXiv:2112.10562`):

- **Definition 3.7 (`def:wcol_redux`)**: the $(r - 2)$-subdivided reduction graph `wcolGraph r φ`
  on `WcolVert r φ` and its polynomial-time encoded counterpart `toWeakRGraph r : CNF ℕ → Graph`
  (with isomorphism `wcolGraphIso`).
- **Lemma 3.8 (`lem:sat-wcol`)**: `sat_imp_wcol_le` (`φ.Satisfiable → wcol_r(G(φ)) ≤ 2 * r - 1`
  for `r ≥ 3`).
- **Lemma 3.9 (`lem:wcol-sat`)**: `wcol_le_imp_sat` (`wcol_r(G(φ)) ≤ 2 * r - 1 → φ.Satisfiable`
  for `r ≥ 3`).
- **Theorem 3.10 (`thm:wcol-hardness`)**: `weakROrderable_paraNPHard` and
  `weakROrderable_paraNPComplete` for every `r ≥ 2` (and `k = 2 * r - 1` slice NP-completeness
  `weakROrderable_slice_npComplete` for every `r ≥ 3`).
- **Corollary 3.11 (`cor:wcol-apx-hardness`)**: unconditional `PromiseProblem.NPHard` of the
  `[2 * r - 1, 2 * r]` gap problem `gapMin_minWeakROrderability_npHard` (`r ≥ 3`), ruling out
  polynomial-time `c`-approximation for every `c < 2 * r / (2 * r - 1)` and strict
  `2 * r / (2 * r - 1)`-approximation unless `P = NP`.
- **Corollary 3.12 (`cor:wcol-xp-hardness`)**: `weakROrderable_notMem_XP` and
  `weakROrderable_mem_XP_iff_pEqNP` for every `r ≥ 2`.
-/

public section

namespace Papers.arxiv_2112_10562

open _root_.SimpleGraph PaperLib.SimpleGraph PaperLib.Computability Cslib.Complexity
open Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Finset

/-! ### Definition 3.7: The `Weak r-Orderable` reduction graph `G(φ)` (`r ≥ 3`) -/

/-- Vertex set of the reduction graph `G(φ)` from Definition 3.7
(`sections/weak_hardness.tex:12-18`):
- `clause i ℓ` (`ℓ : Fin (2 * r)`): clause copies `u_i^1, …, u_i^{2r}` for clause `c_i`,
- `lit v b`: literal vertices `v_j` (`b = true`) and `v'_j` (`b = false`) for `x_j` in `φ`,
- `sub i ℓ t copy s` (`copy : Bool`, `s : Fin (r - 2)`): the `r - 2` internal subdivision
  vertices along each of the two parallel $(r - 2)$-subdivided edges connecting `u_i^ℓ` to the
  `t`-th literal of `c_i`. -/
inductive WcolVert (r : ℕ) (φ : CNF ℕ) : Type
  | clause (i : Fin φ.length) (l : Fin (2 * r))
  | lit (v : {v : ℕ // v ∈ φ.distinctVars}) (b : Bool)
  | sub (i : Fin φ.length) (l : Fin (2 * r)) (t : Fin φ[i.1].length) (copy : Bool)
      (s : Fin (r - 2))
  deriving DecidableEq

/-- Finite type instance on `WcolVert r φ`. -/
instance instFintypeWcolVert (r : ℕ) (φ : CNF ℕ) : Fintype (WcolVert r φ) :=
  let e : WcolVert r φ ≃
      (Fin φ.length × Fin (2 * r)) ⊕
        (({v : ℕ // v ∈ φ.distinctVars} × Bool) ⊕
          (Σ i : Fin φ.length, Fin (2 * r) × Fin φ[i.1].length × Bool × Fin (r - 2))) :=
    { toFun
        | .clause i l => .inl (i, l)
        | .lit v b => .inr (.inl (v, b))
        | .sub i l t c s => .inr (.inr ⟨i, l, t, c, s⟩)
      invFun
        | .inl (i, l) => .clause i l
        | .inr (.inl (v, b)) => .lit v b
        | .inr (.inr ⟨i, l, t, c, s⟩) => .sub i l t c s
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Adjacency relation of Definition 3.7 (`sections/weak_hardness.tex:12-18`) for `r ≥ 3`. -/
def wcolAdj (r : ℕ) (φ : CNF ℕ) : WcolVert r φ → WcolVert r φ → Prop
  | .lit v₁ b₁, .lit v₂ b₂ => v₁ = v₂ ∧ b₁ ≠ b₂
  | .clause i l, .sub i' l' _ _ s => i = i' ∧ l = l' ∧ s.1 = 0
  | .sub i' l' _ _ s, .clause i l => i = i' ∧ l = l' ∧ s.1 = 0
  | .sub i l t c s, .sub i' l' t' c' s' =>
      i = i' ∧ l = l' ∧ t.1 = t'.1 ∧ c = c' ∧ (s.1 + 1 = s'.1 ∨ s'.1 + 1 = s.1)
  | .sub i _ t _ s, .lit v b => s.1 + 1 = r - 2 ∧ φ[i.1][t.1] = (v.1, b)
  | .lit v b, .sub i _ t _ s => s.1 + 1 = r - 2 ∧ φ[i.1][t.1] = (v.1, b)
  | _, _ => False

/-- The reduction graph `G(φ)` of Definition 3.7 (`sections/weak_hardness.tex:12-18`). -/
def wcolGraph (r : ℕ) (φ : CNF ℕ) : SimpleGraph (WcolVert r φ) where
  Adj := wcolAdj r φ
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [wcolAdj] at h ⊢
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp [wcolAdj] at h⟩

private lemma mem_dvars {φ : CNF ℕ} {i : Fin φ.length} {t : Fin φ[i.1].length} :
    φ[i.1][t.1].1 ∈ φ.distinctVars :=
  CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, φ[i.1][t.1].2,
      by have h := List.getElem_mem t.2; rcases eq : φ[i.1][t.1] with ⟨_, _⟩; rwa [eq] at h⟩)

private def wcolClauseLit (r : ℕ) {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length) :
    WcolVert r φ :=
  .lit ⟨φ[i.1][t.1].1, mem_dvars⟩ φ[i.1][t.1].2

private lemma wcolAdj_sub_last {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (l : Fin (2 * r))
    (t : Fin φ[i.1].length) (copy : Bool) (s : Fin (r - 2)) (hs : s.1 + 1 = r - 2) :
    (wcolGraph r φ).Adj (.sub i l t copy s) (wcolClauseLit r i t) := ⟨hs, Prod.mk.eta.symm⟩

private lemma wcolAdj_sub_step {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (l : Fin (2 * r))
    (t : Fin φ[i.1].length) (copy : Bool) (s s' : Fin (r - 2)) (hs : s.1 + 1 = s'.1) :
    (wcolGraph r φ).Adj (.sub i l t copy s) (.sub i l t copy s') :=
  ⟨rfl, rfl, rfl, rfl, Or.inl hs⟩

private lemma wcolAdj_cl_sub0 {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (l : Fin (2 * r))
    (t : Fin φ[i.1].length) (copy : Bool) (s : Fin (r - 2)) (hs : s.1 = 0) :
    (wcolGraph r φ).Adj (.clause i l) (.sub i l t copy s) := ⟨rfl, rfl, hs⟩

private def wcolSubTail {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (l : Fin (2 * r))
    (t : Fin φ[i.1].length) (copy : Bool) :
    (k : ℕ) → (s : Fin (r - 2)) → (hk : s.1 + 1 + k = r - 2) →
      (wcolGraph r φ).Walk (.sub i l t copy s) (wcolClauseLit r i t)
  | 0, s, hk => Walk.cons (wcolAdj_sub_last i l t copy s (by omega)) Walk.nil
  | k + 1, s, hk =>
    Walk.cons (wcolAdj_sub_step i l t copy s ⟨s.1 + 1, by omega⟩ rfl)
      (wcolSubTail i l t copy k ⟨s.1 + 1, by omega⟩ (by dsimp; omega))

private lemma wcolSubTail_props {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (l : Fin (2 * r))
    (t : Fin φ[i.1].length) (copy : Bool) :
    ∀ (k : ℕ) (s : Fin (r - 2)) (hk : s.1 + 1 + k = r - 2),
      (wcolSubTail i l t copy k s hk).length = k + 1 ∧
      (∀ x ∈ (wcolSubTail i l t copy k s hk).support,
        x = wcolClauseLit r i t ∨ ∃ s' : Fin (r - 2), s.1 ≤ s'.1 ∧ x = .sub i l t copy s') ∧
      (wcolSubTail i l t copy k s hk).IsPath := by
  intro k; induction k with
  | zero =>
    intro s hk
    refine ⟨rfl, fun x hx ↦ ?_, Walk.IsPath.cons Walk.IsPath.nil (by simp [wcolClauseLit])⟩
    change x ∈ [WcolVert.sub i l t copy s, wcolClauseLit r i t] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun h ↦ Or.inr ⟨s, le_rfl, h⟩) Or.inl
  | succ k ih =>
    intro s hk
    obtain ⟨hlen, hsup, hpath⟩ := ih ⟨s.1 + 1, by omega⟩ (by dsimp; omega)
    refine ⟨congrArg (· + 1) hlen, fun x hx ↦ ?_, Walk.IsPath.cons hpath fun hmem ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr ⟨s, le_rfl, rfl⟩
      · exact (hsup x hx').imp_right fun ⟨s'', hs'', hs⟩ ↦ ⟨s'', by dsimp at hs''; omega, hs⟩
    · rcases hsup _ hmem with hlit | ⟨s'', hs'', hsub⟩ <;>
        [cases hlit; (cases hsub; dsimp at hs''; omega)]

private def wcolSubdivWalk {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (i : Fin φ.length) (l : Fin (2 * r))
    (t : Fin φ[i.1].length) (copy : Bool) :
    (wcolGraph r φ).Walk (.clause i l) (wcolClauseLit r i t) :=
  Walk.cons (wcolAdj_cl_sub0 i l t copy ⟨0, by omega⟩ rfl)
    (wcolSubTail i l t copy (r - 3) ⟨0, by omega⟩ (by dsimp; omega))

private lemma wcolSubdivWalk_props {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (i : Fin φ.length)
    (l : Fin (2 * r)) (t : Fin φ[i.1].length) (copy : Bool) :
    (wcolSubdivWalk hr i l t copy).IsPath ∧ (wcolSubdivWalk hr i l t copy).length = r - 1 ∧
      ∀ x ∈ (wcolSubdivWalk hr i l t copy).support,
        x = .clause i l ∨ x = wcolClauseLit r i t ∨
          ∃ s : Fin (r - 2), x = .sub i l t copy s := by
  obtain ⟨hlen, hsup, hpath⟩ := wcolSubTail_props i l t copy (r - 3) ⟨0, by omega⟩ (by dsimp; omega)
  have hcl_len : (wcolSubdivWalk hr i l t copy).length = (r - 3 + 1) + 1 := congrArg (· + 1) hlen
  refine ⟨Walk.IsPath.cons hpath fun hm ↦ ?_, by omega, fun x hx ↦ ?_⟩
  · rcases hsup _ hm with h | ⟨_, _, h⟩ <;> cases h
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr ((hsup x hx').imp id fun ⟨s', _, hs⟩ ↦ ⟨s', hs⟩)

/-! ### Metric and component helpers for `wcolGraph` -/

private lemma wcol_dist_clause {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (i₀ : Fin φ.length)
    (l₀ : Fin (2 * r)) :
    let d : WcolVert r φ → ℕ
      | .clause i l => if i = i₀ ∧ l = l₀ then 0 else 2 * (r - 1)
      | .sub i l _ _ s => if i = i₀ ∧ l = l₀ then s.1 + 1 else 2 * (r - 1) - (s.1 + 1)
      | .lit _ _ => r - 1
    ∀ {a b : WcolVert r φ} (p : (wcolGraph r φ).Walk a b), d b ≤ d a + p.length := by
  intro d
  have hstep : ∀ {x y : WcolVert r φ}, (wcolGraph r φ).Adj x y → d y ≤ d x + 1 := by
    intro x y h
    cases x <;> cases y <;> simp only [wcolGraph, wcolAdj] at h
    · rename_i i l i' l' _ _ s; have := s.2; obtain ⟨rfl, rfl, hs⟩ := h
      by_cases hc : i = i₀ ∧ l = l₀ <;> simp [d, hc, hs]; omega
    · simp [d]
    · rename_i _ _ i l _ _ s; have := s.2; obtain ⟨hs, _⟩ := h
      by_cases hc : i = i₀ ∧ l = l₀ <;> simp [d, hc] <;> omega
    · rename_i i' l' _ _ s i l; have := s.2; obtain ⟨rfl, rfl, hs⟩ := h
      by_cases hc : i = i₀ ∧ l = l₀ <;> simp [d, hc, hs]; omega
    · rename_i i l _ _ s _ _; have := s.2; obtain ⟨hs, _⟩ := h
      by_cases hc : i = i₀ ∧ l = l₀ <;> simp [d, hc] <;> omega
    · rename_i i l _ _ s₁ i' l' _ _ s₂; obtain ⟨rfl, rfl, _, _, _⟩ := h
      have := s₁.2; have := s₂.2
      by_cases hc : i = i₀ ∧ l = l₀ <;> simp [d, hc] <;> omega
  intro a b p
  induction p with
  | nil => simp
  | cons hadj _ ih => have := hstep hadj; simp; omega

private lemma wcol_dist_lit {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ}
    (v₀ : {v : ℕ // v ∈ φ.distinctVars}) :
    let d : WcolVert r φ → ℕ
      | .lit v _ => if v = v₀ then 0 else 2 * (r - 1)
      | .sub i _ t _ s => if φ[i.1][t.1].1 = v₀.1 then r - 1 - (s.1 + 1) else r - 1 + (s.1 + 1)
      | .clause _ _ => r - 1
    ∀ {a b : WcolVert r φ} (p : (wcolGraph r φ).Walk a b), d b ≤ d a + p.length := by
  intro d
  have hstep : ∀ {x y : WcolVert r φ}, (wcolGraph r φ).Adj x y → d y ≤ d x + 1 := by
    intro x y h
    cases x <;> cases y <;> simp only [wcolGraph, wcolAdj] at h
    · rename_i i _ t _ s; obtain ⟨_, _, hs⟩ := h
      by_cases hc : φ[i.1][t.1].1 = v₀.1 <;> simp [d, hc, hs]; omega
    · rename_i v _ _ _; obtain ⟨rfl, _⟩ := h
      by_cases hc : v = v₀ <;> simp [d, hc]
    · rename_i v _ i _ t _ s; obtain ⟨hs, heq⟩ := h
      have hv_eq : (φ[i.1][t.1].1 = v₀.1) = (v = v₀) :=
        propext (by rw [heq]; exact Subtype.ext_iff.symm)
      by_cases hc : v = v₀ <;> (simp [d, hc, hv_eq]; omega)
    · rename_i i _ t _ s _ _; obtain ⟨_, _, hs⟩ := h
      by_cases hc : φ[i.1][t.1].1 = v₀.1 <;> (simp [d, hc, hs]; omega)
    · rename_i i _ t _ s v _; obtain ⟨hs, heq⟩ := h
      have hv_eq : (φ[i.1][t.1].1 = v₀.1) = (v = v₀) :=
        propext (by rw [heq]; exact Subtype.ext_iff.symm)
      by_cases hc : v = v₀ <;> simp [d, hc, hv_eq]; omega
    · rename_i i _ t₁ _ s₁ i' _ t₂ _ s₂; obtain ⟨rfl, _, ht, _, _⟩ := h
      obtain rfl : t₁ = t₂ := Fin.ext ht
      have := s₁.2; have := s₂.2
      by_cases hc : φ[i.1][t₁.1].1 = v₀.1 <;> simp [d, hc] <;> omega
  intro a b p
  induction p with
  | nil => simp
  | cons hadj _ ih => have := hstep hadj; simp; omega

private def isLitVert {r : ℕ} {φ : CNF ℕ} : WcolVert r φ → Prop
  | .lit _ _ => True
  | _ => False

private def clauseGroup {r : ℕ} {φ : CNF ℕ} : WcolVert r φ → Option (Fin φ.length × Fin (2 * r))
  | .clause i l => some (i, l)
  | .sub i l _ _ _ => some (i, l)
  | .lit _ _ => none

private lemma walk_avoid_lit_end {r : ℕ} {φ : CNF ℕ} {a b : WcolVert r φ}
    (p : (wcolGraph r φ).Walk a b) (hnolit : ∀ x ∈ p.support, x ≠ b → ¬ isLitVert x)
    {i : Fin φ.length} {l : Fin (2 * r)} (ha : clauseGroup a = some (i, l)) :
    (¬ isLitVert b → clauseGroup b = some (i, l)) ∧
      (∀ v c, b = .lit v c → ∃ t : Fin φ[i.1].length, b = wcolClauseLit r i t) := by
  have hstep {x y : WcolVert r φ} (hadj : (wcolGraph r φ).Adj x y)
      (hx : clauseGroup x = some (i, l)) (hny : ¬ isLitVert y) :
      clauseGroup y = some (i, l) := by
    cases x with
    | lit _ _ => cases hx
    | clause i₁ l₁ =>
      simp only [clauseGroup, Option.some.injEq, Prod.mk.injEq] at hx
      cases y with
      | clause _ _ => exact hadj.elim
      | lit _ _ => exact (hny trivial).elim
      | sub i₂ l₂ _ _ _ =>
        exact congrArg some (Prod.ext (hadj.1.symm.trans hx.1) (hadj.2.1.symm.trans hx.2))
    | sub i₁ l₁ _ _ _ =>
      simp only [clauseGroup, Option.some.injEq, Prod.mk.injEq] at hx
      cases y with
      | clause i₂ l₂ => exact congrArg some (Prod.ext (hadj.1.trans hx.1) (hadj.2.1.trans hx.2))
      | lit _ _ => exact (hny trivial).elim
      | sub i₂ l₂ _ _ _ =>
        exact congrArg some (Prod.ext (hadj.1.symm.trans hx.1) (hadj.2.1.symm.trans hx.2))
  induction p with
  | nil => exact ⟨fun _ ↦ ha, fun _ _ hb ↦ by subst hb; cases ha⟩
  | @cons x y z hadj q ih =>
    by_cases hyz : y = z
    · subst hyz
      refine ⟨hstep hadj ha, fun v c hy ↦ ?_⟩
      subst hy
      cases x with
      | clause _ _ => exact hadj.elim
      | lit _ _ => cases ha
      | sub i₁ l₁ t _ _ =>
        simp only [clauseGroup, Option.some.injEq, Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        exact ⟨t, by simp only [wcolClauseLit, hadj.2]⟩
    · have hny : ¬ isLitVert y := hnolit y (List.mem_cons_of_mem x q.start_mem_support) hyz
      exact ih (fun w hw hwz ↦ hnolit w (List.mem_cons_of_mem x hw) hwz) (hstep hadj ha hny)

private lemma walk_only_sub {r : ℕ} {φ : CNF ℕ} {i : Fin φ.length} {l : Fin (2 * r)}
    {t : Fin φ[i.1].length} {copy : Bool} {s : Fin (r - 2)} {b : WcolVert r φ}
    (p : (wcolGraph r φ).Walk (.sub i l t copy s) b)
    (hsub : ∀ x ∈ p.support, x ≠ b → ∃ i' l' t' c' s', x = .sub i' l' t' c' s') :
    b = .clause i l ∨ b = wcolClauseLit r i t ∨ ∃ s' : Fin (r - 2), b = .sub i l t copy s' := by
  have haux {a c : WcolVert r φ} (q : (wcolGraph r φ).Walk a c) :
      ∀ s₀ : Fin (r - 2), a = .sub i l t copy s₀ →
        (∀ x ∈ q.support, x ≠ c → ∃ i' l' t' c' s', x = .sub i' l' t' c' s') →
        c = .clause i l ∨ c = wcolClauseLit r i t ∨
          ∃ s' : Fin (r - 2), c = .sub i l t copy s' := by
    induction q with
    | nil => rintro s₀ rfl _; exact Or.inr (Or.inr ⟨s₀, rfl⟩)
    | @cons _ y z hadj q' ih =>
      rintro s₀ rfl hs
      by_cases hyz : y = z
      · subst hyz
        cases y <;> simp only [wcolGraph, wcolAdj] at hadj
        · obtain ⟨rfl, rfl, _⟩ := hadj; exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp [wcolClauseLit, hadj.2]))
        · rename_i i' l' t' c' s'; obtain ⟨rfl, rfl, ht, rfl, _⟩ := hadj
          obtain rfl : t = t' := Fin.ext ht
          exact Or.inr (Or.inr ⟨s', rfl⟩)
      · obtain ⟨i', l', t', c', s', rfl⟩ := hs y (List.mem_cons_of_mem _ q'.start_mem_support) hyz
        obtain ⟨rfl, rfl, ht, rfl, _⟩ : i = i' ∧ l = l' ∧ t.1 = t'.1 ∧ copy = c' ∧ _ := hadj
        obtain rfl : t = t' := Fin.ext ht
        exact ih s' rfl fun w hw hwz ↦ hs w (List.mem_cons_of_mem _ hw) hwz
  exact haux p s rfl hsub

private lemma exists_first_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (P : V → Prop) (hu : ¬ P u) (hw : P w) :
    ∃ (z : V) (hz : z ∈ p.support), P z ∧
      ∀ x ∈ (p.takeUntil z hz).support, x ≠ z → ¬ P x := by
  induction p with
  | nil => exact (hu hw).elim
  | @cons u' v' _ hadj q ih =>
    by_cases hv' : P v'
    · refine ⟨v', List.mem_cons_of_mem u' q.start_mem_support, hv', fun x hx hxn ↦ ?_⟩
      rw [Walk.takeUntil_cons q.start_mem_support hadj.ne, Walk.takeUntil_first] at hx
      simp at hx
      exact hx.elim (fun h ↦ by rwa [h]) fun h ↦ (hxn h).elim
    · obtain ⟨z, hz', hPz, hf⟩ := ih hv' hw
      refine ⟨z, List.mem_cons_of_mem u' hz', hPz, fun x hx hxn ↦ ?_⟩
      rw [Walk.takeUntil_cons hz' (fun h ↦ hu (by rwa [h])), Walk.support_cons,
        List.mem_cons] at hx
      exact hx.elim (fun h ↦ by rwa [h]) fun hx' ↦ hf x hx' hxn

private lemma walk_max_mem_weakReachSet {V : Type*} {G : SimpleGraph V}
    (σ : LinearOrder V) {r : ℕ} {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length ≤ r)
    (huv : σ.lt u v) :
    ∃ m ∈ p.support, m ≠ u ∧ σ.le v m ∧ m ∈ weakReachSet G σ.lt r u := by
  classical
  let _ : LinearOrder V := σ
  let S : Finset V := p.support.toFinset
  have hvS : v ∈ S := List.mem_toFinset.mpr p.end_mem_support
  let m : V := @Finset.max' V σ S ⟨v, hvS⟩
  have hmS : m ∈ p.support := List.mem_toFinset.mp (@Finset.max'_mem V σ S ⟨v, hvS⟩)
  have hvm : v ≤ m := @Finset.le_max' V σ S v hvS
  have hum : u < m := lt_of_lt_of_le huv hvm
  let q := p.takeUntil m hmS
  have hqlen : q.length ≤ r := by
    have hsum : q.length + (p.dropUntil m hmS).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec p hmS]
    omega
  refine ⟨m, hmS, hum.ne', hvm, q, hum.ne, hp.takeUntil hmS, hqlen, not_lt_of_gt hum,
    fun x hx _ hxm ↦ lt_of_le_of_ne
      (@Finset.le_max' V σ S x (List.mem_toFinset.mpr (p.support_takeUntil_subset_support hmS hx)))
      hxm⟩

/-! ### Lemma 3.8: `φ` satisfiable implies `wcol_r(G(φ)) ≤ 2 * r - 1` -/

/-- **Lemma 3.8 (`lem:sat-wcol`, `sections/weak_hardness.tex:39-42`)**: for every `r ≥ 3` and
instance `φ` of `r-SAT` (`φ.IsExactDistinct r`), if `φ` is satisfiable then
`wcol_r(G(φ)) ≤ 2 * r - 1`. -/
theorem sat_imp_wcol_le {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (hφ : φ.IsExactDistinct r)
    (hsat : φ.Satisfiable) : wcol (wcolGraph r φ) r ≤ 2 * r - 1 := by
  classical
  obtain ⟨A, hA⟩ := hsat
  let rank : WcolVert r φ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    | .sub i l t c s => (0, i.1, l.1, t.1, c.toNat, s.1)
    | .clause i l => (1, i.1, l.1, 0, 0, 0)
    | .lit v b => (2, v.1, if A v.1 == b then 1 else 0, 0, 0, 0)
  have hrank_inj : Function.Injective rank := by
    intro a b h
    cases a <;> cases b <;> simp only [rank, Prod.mk.injEq] at h
    · exact congrArg₂ WcolVert.clause (Fin.ext h.2.1) (Fin.ext h.2.2.1)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · rename_i v₁ b₁ v₂ b₂; obtain rfl : v₁ = v₂ := Subtype.ext h.2.1
      have hb := h.2.2.1
      exact congrArg (WcolVert.lit v₁)
        (by cases b₁ <;> cases b₂ <;> cases hAv : A v₁.1 <;> simp [hAv] at hb ⊢)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · rename_i i₁ l₁ t₁ c₁ s₁ i₂ l₂ t₂ c₂ s₂
      obtain rfl : i₁ = i₂ := Fin.ext h.2.1
      obtain rfl : l₁ = l₂ := Fin.ext h.2.2.1
      obtain rfl : t₁ = t₂ := Fin.ext h.2.2.2.1
      have hc : c₁ = c₂ := by
        have hcc := h.2.2.2.2.1; cases c₁ <;> cases c₂ <;> simp [Bool.toNat] at hcc ⊢
      exact congrArg₂ (WcolVert.sub i₁ l₁ t₁) hc (Fin.ext h.2.2.2.2.2)
  let key : WcolVert r φ → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := fun x ↦
    let q := rank x
    toLex (q.1, toLex (q.2.1, toLex (q.2.2.1, toLex (q.2.2.2.1, toLex q.2.2.2.2))))
  let σ : LinearOrder (WcolVert r φ) := LinearOrder.lift' key fun a b h ↦ by
    apply hrank_inj
    rcases ha : rank a with ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
    rcases hb : rank b with ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    have h' : (a₁, a₂, a₃, a₄, a₅, a₆) = (b₁, b₂, b₃, b₄, b₅, b₆) := by simpa [key, ha, hb] using h
    exact h'
  have hlt_of_tier {x y : WcolVert r φ} (ht : (rank x).1 < (rank y).1) : σ.lt x y :=
    Prod.Lex.left _ _ ht
  have hlit_order (v : {v // v ∈ φ.distinctVars}) (b : Bool) :
      σ.lt (.lit v b) (.lit v (!b)) ↔ A v.1 ≠ b := by
    change key (.lit v b) < key (.lit v (!b)) ↔ A v.1 ≠ b
    cases b <;> cases hAv : A v.1 <;> simp [key, rank, Prod.Lex.lt_iff, hAv]
  refine weakColoringNumber_le_iff_exists_linearOrder.mpr ⟨σ, prefixWcol_le_iff.mpr fun u ↦ ?_⟩
  cases u with
  | lit v₀ b₀ =>
    have hsub : weakReachSet (wcolGraph r φ) σ.lt r (.lit v₀ b₀) ⊆ {.lit v₀ (!b₀)} := by
      rintro y ⟨p, hne, _, hlen, hny, _⟩
      cases y with
      | sub _ _ _ _ _ => exact (hny (hlt_of_tier (by simp [rank]))).elim
      | clause _ _ => exact (hny (hlt_of_tier (by simp [rank]))).elim
      | lit v c =>
        have hdist := wcol_dist_lit hr v₀ p
        have hv : v = v₀ := by
          by_contra hnv
          simp only [hnv, ↓reduceIte, ↓reduceIte] at hdist
          omega
        subst hv
        have hc : c = !b₀ := by
          cases b₀ <;> cases c <;> first | exact (hne rfl).elim | rfl
        exact Set.mem_singleton_iff.mpr (hc ▸ rfl)
    calc (weakReachSet (wcolGraph r φ) σ.lt r (.lit v₀ b₀)).ncard
        ≤ ({.lit v₀ (!b₀)} : Set (WcolVert r φ)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
      _ ≤ 2 * r - 1 := by omega
  | clause i₀ l₀ =>
    obtain ⟨hcl_len, hnd_vars⟩ := hφ φ[i₀.1] (List.getElem_mem i₀.2)
    let mkL (t : Fin φ[i₀.1].length) (neg : Bool) : WcolVert r φ :=
      .lit ⟨φ[i₀.1][t.1].1, mem_dvars⟩ (if neg then !φ[i₀.1][t.1].2 else φ[i₀.1][t.1].2)
    let C : Finset (WcolVert r φ) :=
      (Finset.univ : Finset (Fin φ[i₀.1].length × Bool)).image fun p ↦ mkL p.1 p.2
    have hC_card : #C ≤ 2 * r := by
      calc #C ≤ Fintype.card (Fin φ[i₀.1].length × Bool) := Finset.card_image_le
        _ = 2 * r := by simp [hcl_len, mul_comm]
    have hcl_sat := (CNF.eval_eq_true_iff A φ).mp hA φ[i₀.1] (List.getElem_mem i₀.2)
    obtain ⟨lit₀, hlit₀, heval₀⟩ := (Clause.eval_eq_true_iff A φ[i₀.1]).mp hcl_sat
    obtain ⟨idx₀, hidx₀, hget₀⟩ := List.getElem_of_mem hlit₀
    let t₀ : Fin φ[i₀.1].length := ⟨idx₀, hidx₀⟩
    have hAt₀ : A φ[i₀.1][t₀.1].1 = φ[i₀.1][t₀.1].2 := by
      simpa [t₀, hget₀, Literal.eval] using heval₀
    let bad : WcolVert r φ := mkL t₀ true
    have hbad_C : bad ∈ C := Finset.mem_image.mpr ⟨(t₀, true), Finset.mem_univ _, rfl⟩
    have hreach_char : ∀ y ∈ weakReachSet (wcolGraph r φ) σ.lt r (.clause i₀ l₀),
        ∃ t : Fin φ[i₀.1].length, y = mkL t false ∨ (y = mkL t true ∧
          A φ[i₀.1][t.1].1 ≠ φ[i₀.1][t.1].2) := by
      rintro y ⟨p, hne, _, hlen, hny, hint⟩
      cases y with
      | sub _ _ _ _ _ => exact (hny (hlt_of_tier (by simp [rank]))).elim
      | clause i l =>
        have hdist := wcol_dist_clause hr i₀ l₀ p
        have hne_pair : ¬ (i = i₀ ∧ l = l₀) := fun ⟨h1, h2⟩ ↦ hne (by rw [h1, h2])
        simp only [hne_pair, and_self, ↓reduceIte] at hdist
        omega
      | lit w c =>
        obtain ⟨z, hz, hzl, hfirst⟩ :=
          exists_first_walk p isLitVert (by simp [isLitVert]) (by simp [isLitVert])
        let p₁ := p.takeUntil z hz
        let p₂ := p.dropUntil z hz
        have hsum : p₁.length + p₂.length = p.length := by
          rw [← Walk.length_append, Walk.take_spec p hz]
        cases z with
        | clause _ _ => exact hzl.elim
        | sub _ _ _ _ _ => exact hzl.elim
        | lit vz bz =>
          obtain ⟨t, hzt⟩ := (walk_avoid_lit_end p₁ hfirst (i := i₀) (l := l₀) rfl).2 vz bz rfl
          have hp₁_ge : r - 1 ≤ p₁.length := by
            simpa using wcol_dist_clause hr i₀ l₀ p₁
          have hp₂_le : p₂.length ≤ 1 := by omega
          by_cases hzy : (WcolVert.lit vz bz : WcolVert r φ) = .lit w c
          · exact ⟨t, Or.inl (hzy.symm.trans hzt)⟩
          · have hadj2 : (wcolGraph r φ).Adj (.lit vz bz) (.lit w c) := by
              have hlen1 : p₂.length = 1 := by
                have hne0 : p₂.length ≠ 0 := fun h0 ↦ hzy (Walk.eq_of_length_eq_zero h0)
                omega
              exact p₂.adj_of_length_eq_one hlen1
            obtain ⟨rfl, hbc⟩ : vz = w ∧ bz ≠ c := hadj2
            have hc : c = !bz := by cases bz <;> cases c <;> simp_all
            subst hc
            have hlt_z : σ.lt (.lit vz bz) (.lit vz (!bz)) := hint _ hz (by simp) hzy
            have hA_ne : A vz.1 ≠ bz := (hlit_order vz bz).mp hlt_z
            have hvb : (vz.1, bz) = φ[i₀.1][t.1] := by
              simp only [wcolClauseLit, WcolVert.lit.injEq] at hzt
              exact Prod.ext (congrArg Subtype.val hzt.1) hzt.2
            exact ⟨t, Or.inr ⟨by simp [mkL, ← hvb], by rw [← hvb]; exact hA_ne⟩⟩
    have hbad_not : bad ∉ weakReachSet (wcolGraph r φ) σ.lt r (.clause i₀ l₀) := by
      intro hmem
      have hvars_eq : ∀ t : Fin φ[i₀.1].length, φ[i₀.1][t.1].1 = φ[i₀.1][t₀.1].1 → t = t₀ := by
        intro t heq
        have hinj := List.nodup_iff_injective_get.mp hnd_vars
        have h' := @hinj ⟨t.1, by simp⟩ ⟨t₀.1, by simp⟩ (by simpa using heq)
        exact Fin.ext (Fin.mk.inj h')
      obtain ⟨t, h1 | ⟨h2, hneA⟩⟩ := hreach_char bad hmem
      · simp only [bad, mkL, WcolVert.lit.injEq, Subtype.mk.injEq, ↓reduceIte] at h1
        obtain rfl := hvars_eq t h1.1.symm
        cases hb : φ[i₀.1][t₀.1].2 <;> simp [hb] at h1
      · simp only [bad, mkL, WcolVert.lit.injEq, Subtype.mk.injEq, ↓reduceIte] at h2
        obtain rfl := hvars_eq t h2.1.symm
        exact hneA hAt₀
    have hsub : weakReachSet (wcolGraph r φ) σ.lt r (.clause i₀ l₀) ⊆ (C.erase bad : Set _) := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨fun h ↦ hbad_not (h ▸ hy), ?_⟩
      obtain ⟨t, rfl | ⟨rfl, _⟩⟩ := hreach_char y hy
      · exact Finset.mem_image.mpr ⟨(t, false), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(t, true), Finset.mem_univ _, rfl⟩
    calc (weakReachSet (wcolGraph r φ) σ.lt r (.clause i₀ l₀)).ncard
        ≤ #(C.erase bad) := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = #C - 1 := Finset.card_erase_of_mem hbad_C
      _ ≤ 2 * r - 1 := by omega
  | sub i₀ l₀ t₀ copy₀ s₀ =>
    have hcl_len : φ[i₀.1].length = r := (hφ φ[i₀.1] (List.getElem_mem i₀.2)).1
    let v₀ : {v // v ∈ φ.distinctVars} := ⟨φ[i₀.1][t₀.1].1, mem_dvars⟩
    let b₀ : Bool := φ[i₀.1][t₀.1].2
    let Ssub : Finset (WcolVert r φ) :=
      (Finset.univ.erase s₀).image (WcolVert.sub i₀ l₀ t₀ copy₀)
    let Sown : Finset (WcolVert r φ) := {.clause i₀ l₀, .lit v₀ b₀, .lit v₀ (!b₀)}
    let Soth : Finset (WcolVert r φ) :=
      (Finset.univ.erase t₀).image (wcolClauseLit r i₀)
    let S : Finset (WcolVert r φ) := Ssub ∪ (Sown ∪ Soth)
    have hsub : weakReachSet (wcolGraph r φ) σ.lt r (.sub i₀ l₀ t₀ copy₀ s₀) ⊆ (S : Set _) := by
      rintro y ⟨p, hne, _, hlen, _, hint⟩
      cases y with
      | sub i l t c s =>
        have honly : ∀ x ∈ p.support, x ≠ .sub i l t c s →
            ∃ i' l' t' c' s', x = .sub i' l' t' c' s' := by
          intro x hx hxy
          by_cases hxu : x = .sub i₀ l₀ t₀ copy₀ s₀
          · exact ⟨_, _, _, _, _, hxu⟩
          · have hlt := hint x hx hxu hxy
            cases x with
            | sub i' l' t' c' s' => exact ⟨i', l', t', c', s', rfl⟩
            | clause _ _ => exact (IsPrefixOrder.asym (hlt_of_tier (by simp [rank])) hlt).elim
            | lit _ _ => exact (IsPrefixOrder.asym (hlt_of_tier (by simp [rank])) hlt).elim
        rcases walk_only_sub p honly with h | h | ⟨s', hs'⟩
        · cases h
        · cases h
        · cases hs'
          have hss : s ≠ s₀ := fun h ↦ hne (h ▸ rfl)
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hss, Finset.mem_univ s⟩, rfl⟩)
      | clause i l =>
        have hnolit : ∀ x ∈ p.support, x ≠ .clause i l → ¬ isLitVert x := by
          intro x hx hxy hl
          cases x with
          | clause _ _ => exact hl
          | sub _ _ _ _ _ => exact hl
          | lit _ _ =>
            exact IsPrefixOrder.asym (hlt_of_tier (by simp [rank])) (hint _ hx (by simp) hxy)
        have hgrp := (walk_avoid_lit_end p hnolit (i := i₀) (l := l₀) rfl).1 (by simp [isLitVert])
        simp only [clauseGroup, Option.some.injEq, Prod.mk.injEq] at hgrp
        rw [hgrp.1, hgrp.2]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [Sown]))
      | lit w c =>
        obtain ⟨z, hz, hzl, hfirst⟩ :=
          exists_first_walk p isLitVert (by simp [isLitVert]) (by simp [isLitVert])
        let p₁ := p.takeUntil z hz
        let p₂ := p.dropUntil z hz
        have hsum : p₁.length + p₂.length = p.length := by
          rw [← Walk.length_append, Walk.take_spec p hz]
        by_cases hcl_in : WcolVert.clause i₀ l₀ ∈ p₁.support
        · let p₁a := p₁.takeUntil (.clause i₀ l₀) hcl_in
          let p₁b := p₁.dropUntil (.clause i₀ l₀) hcl_in
          have hsum1 : p₁a.length + p₁b.length = p₁.length := by
            rw [← Walk.length_append, Walk.take_spec p₁ hcl_in]
          have ha_ge : s₀.1 + 1 ≤ p₁a.length := by
            have := wcol_dist_clause hr i₀ l₀ p₁a.reverse
            simpa using this
          have hb_ge : r - 1 ≤ p₁b.length := by
            have := wcol_dist_clause hr i₀ l₀ p₁b
            cases z <;> first | exact hzl.elim | simpa using this
          have hp₂_0 : p₂.length = 0 := by omega
          have hzy : z = .lit w c := Walk.eq_of_length_eq_zero hp₂_0
          subst hzy
          obtain ⟨t, ht_eq⟩ := (walk_avoid_lit_end p₁ hfirst (i := i₀) (l := l₀) rfl).2 w c rfl
          rw [ht_eq]
          by_cases htt : t = t₀
          · subst htt
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (by simp [Sown, wcolClauseLit, v₀, b₀]))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htt, Finset.mem_univ t⟩, rfl⟩))
        · have hz_eq : z = wcolClauseLit r i₀ t₀ := by
            have haux {a c : WcolVert r φ} (q : (wcolGraph r φ).Walk a c) :
                isLitVert c → ∀ (s : Fin (r - 2)), a = .sub i₀ l₀ t₀ copy₀ s →
                (∀ x ∈ q.support, x ≠ c → ¬ isLitVert x) →
                WcolVert.clause i₀ l₀ ∉ q.support → c = wcolClauseLit r i₀ t₀ := by
              induction q with
              | nil => rintro hc _ rfl _ _; exact hc.elim
              | @cons _ y c' hadj q' ih =>
                rintro hc s rfl hnl hnc
                by_cases hyz : y = c'
                · subst hyz
                  cases y <;> first | exact hc.elim |
                    (simp only [wcolGraph, wcolAdj] at hadj; simp [wcolClauseLit, hadj.2])
                · have hny := hnl y (List.mem_cons_of_mem _ q'.start_mem_support) hyz
                  cases y with
                  | lit _ _ => exact (hny trivial).elim
                  | clause i' l' =>
                    obtain ⟨rfl, rfl, _⟩ : i' = i₀ ∧ l' = l₀ ∧ _ := hadj
                    exact (hnc (List.mem_cons_of_mem _ q'.start_mem_support)).elim
                  | sub i' l' t' c₀ s' =>
                    obtain ⟨rfl, rfl, ht, rfl, _⟩ :
                      i₀ = i' ∧ l₀ = l' ∧ t₀.1 = t'.1 ∧ copy₀ = c₀ ∧ _ := hadj
                    obtain rfl : t₀ = t' := Fin.ext ht
                    exact ih hc s' rfl (fun a ha ↦ hnl a (List.mem_cons_of_mem _ ha))
                      (fun h ↦ hnc (List.mem_cons_of_mem _ h))
            exact haux p₁ hzl s₀ rfl hfirst hcl_in
          have hp₁_pos : 1 ≤ p₁.length :=
            Nat.pos_of_ne_zero fun h0 ↦ by
              have he := Walk.eq_of_length_eq_zero h0; rw [hz_eq] at he; cases he
          have hdist2 : (if w = v₀ then 0 else 2 * (r - 1)) ≤ 0 + p₂.length := by
            rw [← Walk.length_copy p₂ hz_eq rfl]
            simpa [wcolClauseLit, v₀] using wcol_dist_lit hr v₀ (p₂.copy hz_eq rfl)
          have hwv : w = v₀ := by
            by_contra hne_w; simp only [hne_w, ↓reduceIte] at hdist2; omega
          subst hwv
          refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          cases c <;> cases hb : b₀ <;> simp [Sown, hb]
    have hcard_sub : #Ssub ≤ r - 3 :=
      Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem]; omega)
    have hcard_own : #Sown ≤ 3 := Finset.card_le_three
    have hcard_oth : #Soth ≤ r - 1 :=
      Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem, hcl_len])
    calc (weakReachSet (wcolGraph r φ) σ.lt r (.sub i₀ l₀ t₀ copy₀ s₀)).ncard
        ≤ #S := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ #Ssub + (#Sown + #Soth) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 2 * r - 1 := by omega

/-! ### Lemma 3.9: `wcol_r(G(φ)) ≤ 2 * r - 1` implies `φ` satisfiable -/

/-- **Lemma 3.9 (`lem:wcol-sat`, `sections/weak_hardness.tex:75-78`)**: for every `r ≥ 3` and
instance `φ` of `r-SAT` (`φ.IsExactDistinct r`), if `wcol_r(G(φ)) ≤ 2 * r - 1` then `φ` is
satisfiable. -/
theorem wcol_le_imp_sat {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (hφ : φ.IsExactDistinct r)
    (hwcol : wcol (wcolGraph r φ) r ≤ 2 * r - 1) : φ.Satisfiable := by
  classical
  obtain ⟨σ, hσ⟩ := weakColoringNumber_le_iff_exists_linearOrder.mp hwcol
  let _ : LinearOrder (WcolVert r φ) := σ
  have hreach_le (x : WcolVert r φ) : (weakReachSet (wcolGraph r φ) σ.lt r x).ncard ≤ 2 * r - 1 :=
    prefixWcol_le_iff.mp hσ x
  let A : ℕ → Bool := fun v ↦
    if hv : v ∈ φ.distinctVars then
      decide (¬ σ.lt (.lit ⟨v, hv⟩ true) (.lit ⟨v, hv⟩ false))
    else false
  refine ⟨A, (CNF.eval_eq_true_iff A φ).mpr fun c hc ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  let i : Fin φ.length := ⟨idx, hidx⟩
  obtain ⟨hcl_len, hnd_vars⟩ := hφ φ[i.1] (List.getElem_mem i.2)
  by_contra hunsat
  let posLit (t : Fin φ[i.1].length) : WcolVert r φ := wcolClauseLit r i t
  let negLit (t : Fin φ[i.1].length) : WcolVert r φ :=
    .lit ⟨φ[i.1][t.1].1, mem_dvars⟩ (!φ[i.1][t.1].2)
  have hfalse (t : Fin φ[i.1].length) : σ.lt (posLit t) (negLit t) := by
    have hneA : A φ[i.1][t.1].1 ≠ φ[i.1][t.1].2 := fun heq ↦ hunsat <|
      (Clause.eval_eq_true_iff A φ[i.1]).mpr ⟨φ[i.1][t.1], List.getElem_mem t.2, by simp [heq]⟩
    have hv : φ[i.1][t.1].1 ∈ φ.distinctVars := mem_dvars
    simp only [A, hv, ↓reduceDIte] at hneA
    simp only [posLit, negLit, wcolClauseLit]
    cases hb : φ[i.1][t.1].2
    · rw [hb] at hneA
      have hnot : ¬ σ.lt (.lit ⟨φ[i.1][t.1].1, hv⟩ true) (.lit ⟨φ[i.1][t.1].1, hv⟩ false) :=
        fun h ↦ hneA (decide_eq_false (not_not.mpr h))
      exact lt_of_le_of_ne (not_lt.mp hnot) (by simp)
    · rw [hb] at hneA
      by_contra h; exact hneA (decide_eq_true h)
  have hvars_inj {t₁ t₂ : Fin φ[i.1].length} (h : φ[i.1][t₁.1].1 = φ[i.1][t₂.1].1) : t₁ = t₂ := by
    have hinj := List.nodup_iff_injective_get.mp hnd_vars
    have h' := @hinj ⟨t₁.1, by simp⟩ ⟨t₂.1, by simp⟩ (by simpa using h)
    exact Fin.ext (Fin.mk.inj h')
  -- Pick `σ`-earliest clause vertex `u₀ = clause i l₀`
  let U : Finset (WcolVert r φ) := Finset.univ.image (WcolVert.clause i)
  have hU_ne : U.Nonempty :=
    ⟨.clause i ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let u₀ : WcolVert r φ := @Finset.min' _ σ U hU_ne
  obtain ⟨l₀, -, hu₀_eq'⟩ := Finset.mem_image.mp (@Finset.min'_mem _ σ U hU_ne)
  have hu₀_eq : u₀ = .clause i l₀ := hu₀_eq'.symm
  have hu₀_le (l : Fin (2 * r)) : σ.le u₀ (.clause i l) :=
    @Finset.min'_le _ σ U _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  -- Case 1: some `posLit t < u₀` reaches `2 * r` distinct vertices (one per `l : Fin (2 * r)`)
  by_cases hex : ∃ t : Fin φ[i.1].length, σ.lt (posLit t) u₀
  · obtain ⟨t, hlt_u₀⟩ := hex
    have hex_l (l : Fin (2 * r)) :
        ∃ m ∈ weakReachSet (wcolGraph r φ) σ.lt r (posLit t),
          m = .clause i l ∨ ∃ s : Fin (r - 2), m = .sub i l t false s := by
      obtain ⟨hpath, hlen, hsup⟩ := wcolSubdivWalk_props hr i l t false
      let q := (wcolSubdivWalk hr i l t false).reverse
      obtain ⟨m, hm, hne_m, _, hmW⟩ := walk_max_mem_weakReachSet (r := r) σ q hpath.reverse
        (by rw [Walk.length_reverse, hlen]; omega) (lt_of_lt_of_le hlt_u₀ (hu₀_le l))
      have hm' : m ∈ (wcolSubdivWalk hr i l t false).support := by
        simpa [q, Walk.support_reverse] using hm
      rcases hsup m hm' with hcl | hlit | hsub
      · exact ⟨m, hmW, Or.inl hcl⟩
      · exact (hne_m hlit).elim
      · exact ⟨m, hmW, Or.inr hsub⟩
    let pick (l : Fin (2 * r)) : WcolVert r φ := (hex_l l).choose
    have hpick_inj : Function.Injective pick := by
      intro l₁ l₂ h
      rcases (hex_l l₁).choose_spec.2 with h1 | ⟨s₁, h1⟩ <;>
        rcases (hex_l l₂).choose_spec.2 with h2 | ⟨s₂, h2⟩ <;>
        (rw [show pick l₁ = _ from h1, show pick l₂ = _ from h2] at h; cases h) <;> rfl
    have hsub : ((Finset.univ.image pick : Finset _) : Set _) ⊆
        weakReachSet (wcolGraph r φ) σ.lt r (posLit t) := by
      intro _ hy; obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (hex_l l).choose_spec.1
    have h2r : 2 * r ≤ (weakReachSet (wcolGraph r φ) σ.lt r (posLit t)).ncard := by
      calc 2 * r = #(Finset.univ.image pick) := by
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
        _ ≤ _ := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact absurd (h2r.trans (hreach_le (posLit t))) (by omega)
  -- Case 2: `u₀ < posLit t < negLit t` for every `t : Fin φ[i].length`
  · have hu₀_lt (t : Fin φ[i.1].length) : σ.lt u₀ (posLit t) :=
      lt_of_le_of_ne (not_lt.mp fun h ↦ hex ⟨t, h⟩) (by rw [hu₀_eq]; simp [posLit, wcolClauseLit])
    let inBucket (t : Fin φ[i.1].length) (x : WcolVert r φ) : Prop :=
      x = posLit t ∨ x = negLit t ∨ ∃ copy s, x = .sub i l₀ t copy s
    have hbucket_disj {t₁ t₂ : Fin φ[i.1].length} {x : WcolVert r φ}
        (h1 : inBucket t₁ x) (h2 : inBucket t₂ x) : t₁ = t₂ := by
      rcases h1 with rfl | rfl | ⟨c₁, s₁, rfl⟩ <;> rcases h2 with h | h | ⟨c₂, s₂, h⟩
      · simp only [posLit, wcolClauseLit, WcolVert.lit.injEq, Subtype.mk.injEq] at h
        exact hvars_inj h.1
      · simp only [posLit, negLit, wcolClauseLit, WcolVert.lit.injEq, Subtype.mk.injEq] at h
        exact hvars_inj h.1
      · cases h
      · simp only [posLit, negLit, wcolClauseLit, WcolVert.lit.injEq, Subtype.mk.injEq] at h
        exact hvars_inj h.1
      · simp only [negLit, WcolVert.lit.injEq, Subtype.mk.injEq] at h
        exact hvars_inj h.1
      · cases h
      · cases h
      · cases h
      · cases h; rfl
    have hex_pair (t : Fin φ[i.1].length) :
        ∃ a b : WcolVert r φ, a ≠ b ∧ inBucket t a ∧ inBucket t b ∧
          a ∈ weakReachSet (wcolGraph r φ) σ.lt r u₀ ∧
          b ∈ weakReachSet (wcolGraph r φ) σ.lt r u₀ := by
      by_cases hclean : ∃ copy : Bool, ∀ s : Fin (r - 2), σ.lt (.sub i l₀ t copy s) (posLit t)
      · obtain ⟨copy, hcopy⟩ := hclean
        obtain ⟨hpath, hlen, hsup⟩ := wcolSubdivWalk_props hr i l₀ t copy
        let w₁ := wcolSubdivWalk hr i l₀ t copy
        have hpos_mem : posLit t ∈ weakReachSet (wcolGraph r φ) σ.lt r u₀ := by
          have hlt' : σ.lt (.clause i l₀) (posLit t) := hu₀_eq ▸ hu₀_lt t
          rw [hu₀_eq]
          refine mem_prefixWeakReachSet_of_walk (by simp [posLit, wcolClauseLit])
            (IsPrefixOrder.asym hlt') w₁ (show w₁.length ≤ r by rw [hlen]; omega)
            fun x hx hxu hxp ↦ ?_
          rcases hsup x hx with rfl | h | ⟨s, rfl⟩
          · exact (hxu rfl).elim
          · exact (hxp h).elim
          · exact hcopy s
        have hadj_pn : (wcolGraph r φ).Adj (posLit t) (negLit t) :=
          ⟨rfl, by cases φ[i.1][t.1].2 <;> decide⟩
        have hneg_mem : negLit t ∈ weakReachSet (wcolGraph r φ) σ.lt r u₀ := by
          have hlt' : σ.lt (.clause i l₀) (negLit t) := hu₀_eq ▸ (hu₀_lt t).trans (hfalse t)
          rw [hu₀_eq]
          refine mem_prefixWeakReachSet_of_walk (by simp [negLit]) (IsPrefixOrder.asym hlt')
            (w₁.append (Walk.cons hadj_pn Walk.nil))
            (by rw [Walk.length_append]; have hw1 : w₁.length = r - 1 := hlen; simp [hw1]; omega)
            fun x hx hxu hxn ↦ ?_
          rw [Walk.support_append, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · rcases hsup x hx1 with rfl | h | ⟨s, rfl⟩
            · exact (hxu rfl).elim
            · exact h ▸ hfalse t
            · exact (hcopy s).trans (hfalse t)
          · exact (hxn (List.mem_singleton.mp hx2)).elim
        exact ⟨posLit t, negLit t, by simp [posLit, negLit, wcolClauseLit],
          Or.inl rfl, Or.inr (Or.inl rfl), hpos_mem, hneg_mem⟩
      · have hex_copy (copy : Bool) :
            ∃ s : Fin (r - 2), WcolVert.sub i l₀ t copy s ∈
              weakReachSet (wcolGraph r φ) σ.lt r u₀ := by
          have hex_s : ∃ s : Fin (r - 2), σ.lt (posLit t) (.sub i l₀ t copy s) := by
            by_contra hall
            exact hclean ⟨copy, fun s ↦ lt_of_le_of_ne
              (not_lt.mp fun h ↦ hall ⟨s, h⟩) (by simp [posLit, wcolClauseLit])⟩
          obtain ⟨s₁, hs₁⟩ := hex_s
          obtain ⟨hpath, hlen, hsup⟩ := wcolSubdivWalk_props hr i l₀ t copy
          let w := wcolSubdivWalk hr i l₀ t copy
          have hs₁_in : WcolVert.sub i l₀ t copy s₁ ∈ w.support := by
            have htail : ∀ (k : ℕ) (s : Fin (r - 2)) (hk : s.1 + 1 + k = r - 2),
                s.1 ≤ s₁.1 → WcolVert.sub i l₀ t copy s₁ ∈
                  (wcolSubTail i l₀ t copy k s hk).support := by
              intro k; induction k with
              | zero =>
                intro s hk hle
                have heq : s = s₁ := Fin.ext (by have := s₁.2; omega)
                subst heq; exact (wcolSubTail i l₀ t copy 0 s hk).start_mem_support
              | succ k ih =>
                intro s hk hle
                rcases eq_or_lt_of_le hle with h | hlt
                · have heq : s = s₁ := Fin.ext h
                  subst heq; exact (wcolSubTail i l₀ t copy (k + 1) s hk).start_mem_support
                · exact List.mem_cons_of_mem _ (ih ⟨s.1 + 1, by omega⟩ (by dsimp; omega) hlt)
            exact List.mem_cons_of_mem _
              (htail (r - 3) ⟨0, by omega⟩ (by dsimp; omega) (Nat.zero_le _))
          let S := w.support.toFinset
          let m' := @Finset.max' _ σ S ⟨_, List.mem_toFinset.mpr hs₁_in⟩
          have hm'_supp : m' ∈ w.support :=
            List.mem_toFinset.mp (@Finset.max'_mem _ σ S ⟨_, List.mem_toFinset.mpr hs₁_in⟩)
          have hpos_lt_m' : σ.lt (posLit t) m' :=
            lt_of_lt_of_le hs₁ (@Finset.le_max' _ σ S _ (List.mem_toFinset.mpr hs₁_in))
          have hu_lt_m' : σ.lt (.clause i l₀) m' := (hu₀_eq ▸ hu₀_lt t).trans hpos_lt_m'
          rcases hsup m' hm'_supp with hcl | hlit | ⟨sStar, hsStar⟩
          · exact (IsPrefixOrder.irrefl _ (hcl ▸ hu_lt_m')).elim
          · exact (IsPrefixOrder.irrefl _ (hlit ▸ hpos_lt_m')).elim
          · refine ⟨sStar, ?_⟩
            rw [hu₀_eq, ← hsStar]
            let q := w.takeUntil m' hm'_supp
            have hql : q.length ≤ r := by
              have hsum : q.length + (w.dropUntil m' hm'_supp).length = w.length := by
                rw [← Walk.length_append, Walk.take_spec w hm'_supp]
              have hwl : w.length = r - 1 := hlen
              omega
            exact ⟨q, hu_lt_m'.ne, hpath.takeUntil hm'_supp, hql, IsPrefixOrder.asym hu_lt_m',
              fun x hx _ hxm ↦ lt_of_le_of_ne
                (@Finset.le_max' _ σ S x
                  (List.mem_toFinset.mpr (w.support_takeUntil_subset_support hm'_supp hx))) hxm⟩
        obtain ⟨sf, hsf⟩ := hex_copy false
        obtain ⟨st, hst⟩ := hex_copy true
        exact ⟨.sub i l₀ t false sf, .sub i l₀ t true st, by simp,
          Or.inr (Or.inr ⟨false, sf, rfl⟩), Or.inr (Or.inr ⟨true, st, rfl⟩), hsf, hst⟩
    let pick (p : Fin φ[i.1].length × Bool) : WcolVert r φ :=
      if p.2 then (hex_pair p.1).choose_spec.choose else (hex_pair p.1).choose
    have hpick_inj : Function.Injective pick := by
      rintro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ h
      have hb1 : inBucket t₁ (pick (t₁, b₁)) := by
        cases b₁ <;> simp only [pick, Bool.false_eq_true, ↓reduceIte]
        · exact (hex_pair t₁).choose_spec.choose_spec.2.1
        · exact (hex_pair t₁).choose_spec.choose_spec.2.2.1
      have hb2 : inBucket t₂ (pick (t₂, b₂)) := by
        cases b₂ <;> simp only [pick, Bool.false_eq_true, ↓reduceIte]
        · exact (hex_pair t₂).choose_spec.choose_spec.2.1
        · exact (hex_pair t₂).choose_spec.choose_spec.2.2.1
      obtain rfl := hbucket_disj hb1 (h ▸ hb2)
      refine Prod.ext rfl ?_
      have hne_ab := (hex_pair t₁).choose_spec.choose_spec.1
      cases b₁ <;> cases b₂ <;>
        [rfl; exact (hne_ab h).elim; exact (hne_ab h.symm).elim; rfl]
    have hsub : ((Finset.univ.image pick : Finset _) : Set _) ⊆
        weakReachSet (wcolGraph r φ) σ.lt r u₀ := by
      intro _ hy; obtain ⟨⟨t, b⟩, -, rfl⟩ := Finset.mem_image.mp hy
      cases b <;> simp only [pick, Bool.false_eq_true, ↓reduceIte]
      · exact (hex_pair t).choose_spec.choose_spec.2.2.2.1
      · exact (hex_pair t).choose_spec.choose_spec.2.2.2.2
    have h2r : 2 * r ≤ (weakReachSet (wcolGraph r φ) σ.lt r u₀).ncard := by
      calc 2 * r = #(Finset.univ.image pick) := by
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_bool, hcl_len, mul_comm]
        _ ≤ _ := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact absurd (h2r.trans (hreach_le u₀)) (by omega)

/-- Exact equivalence combining Lemmas 3.8 and 3.9 (`r ≥ 3`). -/
theorem wcol_le_iff_sat {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (hφ : φ.IsExactDistinct r) :
    wcol (wcolGraph r φ) r ≤ 2 * r - 1 ↔ φ.Satisfiable :=
  ⟨wcol_le_imp_sat hr hφ, sat_imp_wcol_le hr hφ⟩

/-! ### Polynomial-time encoded reduction `toWeakRGraph` (`r ≥ 3`) -/

private def isExactRBool (r : ℕ) (φ : CNF ℕ) : Bool :=
  φ.all fun c ↦
    decide (c.length = r) &&
      c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)

private lemma isExactRBool_eq_true_iff (r : ℕ) (φ : CNF ℕ) :
    isExactRBool r φ = true ↔ φ.IsExactDistinct r := by
  simp only [isExactRBool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    CNF.IsExactDistinct]
  refine forall₂_congr fun c _ ↦ and_congr Iff.rfl ⟨fun h ↦ ?_, fun hnd e he ↦ ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.1 < c.length := by simpa using a.2
    have hb : b.1 < c.length := by simpa using b.2
    have ea := h (c[a.1], a.1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ha]))
    have eb := h (c[b.1], b.1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hb]))
    have heq : c[a.1].1 = c[b.1].1 := by simpa using hab
    rw [heq] at ea
    exact Fin.ext (ea.symm.trans eb)
  · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    rw [← heq]
    have hlt' : e.2 < (c.map Prod.fst).length := by simpa using hlt
    simpa using hnd.idxOf_getElem e.2 hlt'

private def encWRClause (r i l : ℕ) : ℕ := 4 * (2 * r * i + l)
private def encWRLit (v : ℕ) (b : Bool) : ℕ := 4 * (2 * v + b.toNat) + 1
private def encWRSub (r i l t : ℕ) (copy : Bool) (s : ℕ) : ℕ :=
  4 * ((((i * (2 * r) + l) * r + t) * 2 + copy.toNat) * (r - 2) + s) + 2

private def buildWeakRGraph (r : ℕ) (φ : CNF ℕ) : Graph where
  vertices :=
    ((List.range φ.length).flatMap fun i ↦
      (List.range (2 * r)).map fun l ↦ encWRClause r i l) ++
    (φ.distinctVars.flatMap fun v ↦ [encWRLit v false, encWRLit v true]) ++
    (φ.zipIdx.flatMap fun ci ↦
      (List.range (2 * r)).flatMap fun l ↦
        (List.range ci.1.length).flatMap fun t ↦
          [false, true].flatMap fun copy ↦
            (List.range (r - 2)).map fun s ↦ encWRSub r ci.2 l t copy s)
  edges :=
    (φ.distinctVars.map fun v ↦ (encWRLit v false, encWRLit v true)) ++
    (φ.zipIdx.flatMap fun ci ↦
      (List.range (2 * r)).flatMap fun l ↦
        ci.1.zipIdx.flatMap fun lt ↦
          [false, true].flatMap fun copy ↦
            [(encWRClause r ci.2 l, encWRSub r ci.2 l lt.2 copy 0),
             (encWRSub r ci.2 l lt.2 copy (r - 3), encWRLit lt.1.1 lt.1.2)] ++
            (List.range (r - 3)).map fun s ↦
              (encWRSub r ci.2 l lt.2 copy s, encWRSub r ci.2 l lt.2 copy (s + 1)))

/-- Total polynomial-time graph construction reducing `r-SAT` to `Weak r-Orderable` at
`k = 2 * r - 1` (`r ≥ 3`), returning `G(φ)` from Definition 3.7 on valid `r-SAT` inputs and
`K_{2r + 1}` on malformed inputs. -/
def toWeakRGraph (r : ℕ) (φ : CNF ℕ) : Graph :=
  if isExactRBool r φ then buildWeakRGraph r φ else completeGraphEncoded (2 * r + 1)

private lemma poly_encWRClause (r l : ℕ) :
    ComputableInPolyTime (fun i : ℕ ↦ encWRClause r i l) encUnary encNat :=
  binary_mul' (const 4) (binary_add' (binary_mul' (const (2 * r)) unary_to_binary) (const l))

private lemma poly_encWRLit (b : Bool) :
    ComputableInPolyTime (fun v : ℕ ↦ encWRLit v b) encNat encNat :=
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' (const 2) id') (const b.toNat)))
    (const 1)

private lemma poly_encWRSub (r l : ℕ) (copy : Bool) (s : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ encWRSub r p.1 l p.2 copy s)
      (encPair encUnary encUnary) encNat :=
  let hi := unary_to_binary.comp (fst encUnary encUnary)
  let ht := unary_to_binary.comp (snd encUnary encUnary)
  let h1 := binary_add' (binary_mul' hi (const (2 * r))) (const l)
  let h2 := binary_add' (binary_mul' h1 (const r)) ht
  let h3 := binary_add' (binary_mul' h2 (const 2)) (const copy.toNat)
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' h3 (const (r - 2))) (const s)))
    (const 2)

private lemma poly_encWRClause_pair (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ encWRClause r p.1 p.2)
      (encPair encUnary encUnary) encNat :=
  binary_mul' (const 4) (binary_add'
    (binary_mul' (const (2 * r)) (unary_to_binary.comp (fst _ _)))
    (unary_to_binary.comp (snd _ _)))

private lemma poly_encWRSub_fix (r : ℕ) (copy : Bool) (s : ℕ) :
    ComputableInPolyTime
      (fun p : ((Clause ℕ × ℕ) × ℕ) × (Literal ℕ × ℕ) ↦ encWRSub r p.1.1.2 p.1.2 p.2.2 copy s)
      (encPair (encPair (encPair (encList (encPair encNat encBool)) encUnary) encUnary)
        (encPair (encPair encNat encBool) encUnary)) encNat :=
  let hi := unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  let hl := unary_to_binary.comp ((snd _ _).comp (fst _ _))
  let ht := unary_to_binary.comp ((snd _ _).comp (snd _ _))
  let h1 := binary_add' (binary_mul' hi (const (2 * r))) hl
  let h2 := binary_add' (binary_mul' h1 (const r)) ht
  let h3 := binary_add' (binary_mul' h2 (const 2)) (const copy.toNat)
  binary_add' (binary_mul' (const 4)
    (binary_add' (binary_mul' h3 (const (r - 2))) (const s))) (const 2)

private lemma poly_encWRSub_edge (r : ℕ) (copy : Bool) (d : ℕ) :
    ComputableInPolyTime
      (fun q : (((Clause ℕ × ℕ) × ℕ) × (Literal ℕ × ℕ)) × ℕ ↦
        encWRSub r q.1.1.1.2 q.1.1.2 q.1.2.2 copy (q.2 + d))
      (encPair (encPair (encPair (encPair (encList (encPair encNat encBool)) encUnary) encUnary)
        (encPair (encPair encNat encBool) encUnary)) encUnary) encNat :=
  let hi := unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  let hl := unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  let ht := unary_to_binary.comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  let hs := binary_add' (unary_to_binary.comp (snd _ _)) (const d)
  let h1 := binary_add' (binary_mul' hi (const (2 * r))) hl
  let h2 := binary_add' (binary_mul' h1 (const r)) ht
  let h3 := binary_add' (binary_mul' h2 (const 2)) (const copy.toNat)
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' h3 (const (r - 2))) hs)) (const 2)

private lemma poly_weakR_edge_copy (r : ℕ) (copy : Bool) :
    ComputableInPolyTime
      (fun p : ((Clause ℕ × ℕ) × ℕ) × (Literal ℕ × ℕ) ↦
        [(encWRClause r p.1.1.2 p.1.2, encWRSub r p.1.1.2 p.1.2 p.2.2 copy 0),
         (encWRSub r p.1.1.2 p.1.2 p.2.2 copy (r - 3), encWRLit p.2.1.1 p.2.1.2)] ++
        (List.range (r - 3)).map fun s ↦
          (encWRSub r p.1.1.2 p.1.2 p.2.2 copy s, encWRSub r p.1.1.2 p.1.2 p.2.2 copy (s + 1)))
      (encPair (encPair (encPair (encList (encPair encNat encBool)) encUnary) encUnary)
        (encPair (encPair encNat encBool) encUnary))
      (encList (encPair encNat encNat)) := by
  have hlit_dyn : ComputableInPolyTime (fun l : Literal ℕ ↦ encWRLit l.1 l.2)
      (encPair encNat encBool) encNat :=
    ((snd encNat encBool).ite ((poly_encWRLit true).comp (fst encNat encBool))
      ((poly_encWRLit false).comp (fst encNat encBool))).of_enc_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  have hcl : ComputableInPolyTime
      (fun p : ((Clause ℕ × ℕ) × ℕ) × (Literal ℕ × ℕ) ↦ encWRClause r p.1.1.2 p.1.2)
      (encPair (encPair (encPair (encList (encPair encNat encBool)) encUnary) encUnary)
        (encPair (encPair encNat encBool) encUnary)) encNat :=
    (poly_encWRClause_pair r).comp
      (prod ((snd _ _).comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)))
  have hhead := cons' (prod hcl (poly_encWRSub_fix r copy 0))
    (cons' (prod (poly_encWRSub_fix r copy (r - 3))
      (hlit_dyn.comp ((fst _ _).comp (snd _ _)))) (const []))
  exact hhead.listAppend' (mapWithInput (range.comp (const (r - 3)))
    (prod ((poly_encWRSub_edge r copy 0).of_enc_eq fun _ ↦ rfl) (poly_encWRSub_edge r copy 1)))

private lemma poly_encWRSub_dyn (r : ℕ) (copy : Bool) (d : ℕ) :
    ComputableInPolyTime
      (fun q : (((Clause ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ encWRSub r q.1.1.1.2 q.1.1.2 q.1.2 copy (q.2 + d))
      (encPair (encPair (encPair (encPair (encList (encPair encNat encBool)) encUnary) encUnary)
        encUnary) encUnary) encNat :=
  let hi := unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  let hl := unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  let ht := unary_to_binary.comp ((snd _ _).comp (fst _ _))
  let hs := binary_add' (unary_to_binary.comp (snd _ _)) (const d)
  let h1 := binary_add' (binary_mul' hi (const (2 * r))) hl
  let h2 := binary_add' (binary_mul' h1 (const r)) ht
  let h3 := binary_add' (binary_mul' h2 (const 2)) (const copy.toNat)
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' h3 (const (r - 2))) hs)) (const 2)

private lemma poly_buildWeakRGraph_verts (r : ℕ) :
    ComputableInPolyTime (fun φ ↦ (buildWeakRGraph r φ).vertices) encCNF (encList encNat) := by
  let encL := encPair encNat encBool
  let encCI := encPair (encList encL) encUnary
  have hv1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun i ↦
        (List.range (2 * r)).map fun l ↦ encWRClause r i l) encCNF (encList encNat) :=
    flatMapWithInput (range.comp (length_list (encList encL)))
      (mapWithInput (range.comp (const (2 * r)))
        ((poly_encWRClause_pair r).comp
          (prod ((snd _ _).comp (fst _ _)) (snd _ _))))
  have hv2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap fun v ↦ [encWRLit v false, encWRLit v true])
      encCNF (encList encNat) :=
    flatMapWithInput (CNF.computableInPolyTime_distinctVars encNat)
      ((cons' (poly_encWRLit false) (cons' (poly_encWRLit true) (const []))).comp (snd _ _))
  have hv3_ci : ComputableInPolyTime
      (fun ci : Clause ℕ × ℕ ↦ (List.range (2 * r)).flatMap fun l ↦
        (List.range ci.1.length).flatMap fun t ↦ [false, true].flatMap fun copy ↦
          (List.range (r - 2)).map fun s ↦ encWRSub r ci.2 l t copy s)
      encCI (encList encNat) :=
    flatMapWithInput (range.comp (const (2 * r)))
      (flatMapWithInput (range.comp ((length_list encL).comp ((fst _ _).comp (fst _ _))))
        (flatMapConst [false, true] fun copy _ ↦
          mapWithInput (range.comp (const (r - 2)))
            ((poly_encWRSub_dyn r copy 0).of_enc_eq fun _ ↦ rfl)))
  have hv3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦
        (List.range (2 * r)).flatMap fun l ↦
          (List.range ci.1.length).flatMap fun t ↦ [false, true].flatMap fun copy ↦
            (List.range (r - 2)).map fun s ↦ encWRSub r ci.2 l t copy s)
      encCNF (encList encNat) :=
    flatMapWithInput (zipIdx (encList encL)) (hv3_ci.comp (snd _ _))
  exact (hv1.listAppend' hv2).listAppend' hv3

/-- Polynomial-time computability of `toWeakRGraph r` for every fixed `r : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_toWeakRGraph (r : ℕ) :
    ComputableInPolyTime (toWeakRGraph r) encCNF encGraph := by
  let encL := encPair encNat encBool
  let encCI := encPair (encList encL) encUnary
  let encE := encPair encNat encNat
  have hcheck : ComputableInPolyTime (isExactRBool r) encCNF encBool := by
    have hlen : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length) (encList encL) encNat :=
      unary_to_binary.comp (length_list encL)
    have hnd : ComputableInPolyTime
        (fun c : Clause ℕ ↦ c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2))
        (encList encL) encBool := by fun_prop
    exact allWithInput id' ((bool_and' (decide_eq' hlen (const r)) hnd).comp (snd _ _))
  have he1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.map fun v ↦ (encWRLit v false, encWRLit v true))
      encCNF (encList encE) :=
    mapWithInput (CNF.computableInPolyTime_distinctVars encNat)
      ((prod (poly_encWRLit false) (poly_encWRLit true)).comp (snd _ _))
  have he2_ci : ComputableInPolyTime
      (fun ci : Clause ℕ × ℕ ↦ (List.range (2 * r)).flatMap fun l ↦
        ci.1.zipIdx.flatMap fun lt ↦ [false, true].flatMap fun copy ↦
          [(encWRClause r ci.2 l, encWRSub r ci.2 l lt.2 copy 0),
           (encWRSub r ci.2 l lt.2 copy (r - 3), encWRLit lt.1.1 lt.1.2)] ++
          (List.range (r - 3)).map fun s ↦
            (encWRSub r ci.2 l lt.2 copy s, encWRSub r ci.2 l lt.2 copy (s + 1)))
      encCI (encList encE) :=
    flatMapWithInput (range.comp (const (2 * r)))
      (flatMapWithInput ((zipIdx encL).comp ((fst _ _).comp (fst _ _)))
        (flatMapConst [false, true] fun copy _ ↦ poly_weakR_edge_copy r copy))
  have he2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦
        (List.range (2 * r)).flatMap fun l ↦
          ci.1.zipIdx.flatMap fun lt ↦ [false, true].flatMap fun copy ↦
            [(encWRClause r ci.2 l, encWRSub r ci.2 l lt.2 copy 0),
             (encWRSub r ci.2 l lt.2 copy (r - 3), encWRLit lt.1.1 lt.1.2)] ++
            (List.range (r - 3)).map fun s ↦
              (encWRSub r ci.2 l lt.2 copy s, encWRSub r ci.2 l lt.2 copy (s + 1)))
      encCNF (encList encE) :=
    flatMapWithInput (zipIdx (encList encL)) (he2_ci.comp (snd _ _))
  exact hcheck.ite (encGraph_mk_polyTime (poly_buildWeakRGraph_verts r) (he1.listAppend' he2))
    (const (completeGraphEncoded (2 * r + 1)))

private def encodeWcolVert (r : ℕ) (φ : CNF ℕ) : WcolVert r φ → ℕ
  | .clause i l => encWRClause r i.1 l.1
  | .lit v b => encWRLit v.1 b
  | .sub i l t c s => encWRSub r i.1 l.1 t.1 c s.1

private lemma mixed_inj {m a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm : 0 < m := by omega
  have hd : (a₁ * m + b₁) / m = (a₂ * m + b₂) / m := congrArg (· / m) h
  rw [Nat.mul_comm a₁ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb₁,
    Nat.mul_comm a₂ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb₂] at hd
  have ha : a₁ = a₂ := by omega
  subst ha
  exact ⟨rfl, by omega⟩

private lemma encodeWcolVert_injective {r : ℕ} (_hr : 3 ≤ r) {φ : CNF ℕ}
    (hφ : φ.IsExactDistinct r) : Function.Injective (encodeWcolVert r φ) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [encodeWcolVert, encWRClause, encWRLit, encWRSub] at h
  · rename_i i₁ l₁ i₂ l₂
    have h0 : i₁.1 * (2 * r) + l₁.1 = i₂.1 * (2 * r) + l₂.1 := by
      rw [Nat.mul_comm (2 * r) i₁.1, Nat.mul_comm (2 * r) i₂.1] at h; omega
    obtain ⟨hi, hl⟩ := mixed_inj l₁.2 l₂.2 h0
    exact congrArg₂ WcolVert.clause (Fin.ext hi) (Fin.ext hl)
  · omega
  · omega
  · omega
  · rename_i v₁ b₁ v₂ b₂
    have hb₁ : b₁.toNat < 2 := by cases b₁ <;> decide
    have hb₂ : b₂.toNat < 2 := by cases b₂ <;> decide
    have h0 : v₁.1 * 2 + b₁.toNat = v₂.1 * 2 + b₂.toNat := by omega
    obtain ⟨hv, hb⟩ := mixed_inj hb₁ hb₂ h0
    exact congrArg₂ WcolVert.lit (Subtype.ext hv)
      (by cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at hb ⊢)
  · omega
  · omega
  · omega
  · rename_i i₁ l₁ t₁ c₁ s₁ i₂ l₂ t₂ c₂ s₂
    have ht₁ : t₁.1 < r := by rw [← (hφ φ[i₁.1] (List.getElem_mem i₁.2)).1]; exact t₁.2
    have ht₂ : t₂.1 < r := by rw [← (hφ φ[i₂.1] (List.getElem_mem i₂.2)).1]; exact t₂.2
    have h0 : (((i₁.1 * (2 * r) + l₁.1) * r + t₁.1) * 2 + c₁.toNat) * (r - 2) + s₁.1 =
      (((i₂.1 * (2 * r) + l₂.1) * r + t₂.1) * 2 + c₂.toNat) * (r - 2) + s₂.1 := by omega
    have hc₁ : c₁.toNat < 2 := by cases c₁ <;> decide
    have hc₂ : c₂.toNat < 2 := by cases c₂ <;> decide
    obtain ⟨h1, hs⟩ := mixed_inj s₁.2 s₂.2 h0
    obtain ⟨h2, hc⟩ := mixed_inj hc₁ hc₂ h1
    obtain ⟨h3, ht⟩ := mixed_inj ht₁ ht₂ h2
    obtain ⟨hi, hl⟩ := mixed_inj l₁.2 l₂.2 h3
    obtain rfl : i₁ = i₂ := Fin.ext hi
    obtain rfl : l₁ = l₂ := Fin.ext hl
    obtain rfl : t₁ = t₂ := Fin.ext ht
    obtain rfl : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> simp [Bool.toNat] at hc ⊢
    obtain rfl : s₁ = s₂ := Fin.ext hs
    rfl

private lemma mem_buildWeakRGraph_vertices_iff (r : ℕ) (φ : CNF ℕ) (n : ℕ) :
    n ∈ (buildWeakRGraph r φ).vertices ↔ ∃ x : WcolVert r φ, encodeWcolVert r φ x = n := by
  simp only [buildWeakRGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · rintro ((⟨i, hi, l, hl, rfl⟩ | ⟨v, hv, hmem⟩) |
      ⟨⟨c, i⟩, ⟨hi, hci⟩, l, hl, t, ht, copy, _, s, hs, rfl⟩)
    · exact ⟨.clause ⟨i, hi⟩ ⟨l, hl⟩, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨.lit ⟨v, hv⟩ false, rfl⟩
      · exact ⟨.lit ⟨v, hv⟩ true, rfl⟩
    · dsimp only at hci ht ⊢; exact ⟨.sub ⟨i, hi⟩ ⟨l, hl⟩ ⟨t, hci ▸ ht⟩ copy ⟨s, hs⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    cases x with
    | clause i l => exact Or.inl (Or.inl ⟨i.1, i.2, l.1, l.2, rfl⟩)
    | lit v b => exact Or.inl (Or.inr ⟨v.1, v.2, by cases b <;> simp [encodeWcolVert]⟩)
    | sub i l t copy s =>
      exact Or.inr ⟨(φ[i.1], i.1), ⟨i.2, rfl⟩, l.1, l.2, t.1, t.2, copy, by cases copy <;> simp,
        s.1, s.2, rfl⟩

/-- Graph isomorphism `G(φ) ≃g (toWeakRGraph r φ).induced` for `r ≥ 3` and `φ.IsExactDistinct r`. -/
noncomputable def wcolGraphIso {r : ℕ} (hr : 3 ≤ r) {φ : CNF ℕ} (hφ : φ.IsExactDistinct r) :
    wcolGraph r φ ≃g (toWeakRGraph r φ).induced := by
  have hb : isExactRBool r φ = true := (isExactRBool_eq_true_iff r φ).mpr hφ
  have hinj := encodeWcolVert_injective hr hφ
  have hmem (x : WcolVert r φ) : encodeWcolVert r φ x ∈ (toWeakRGraph r φ).vertices := by
    simp only [toWeakRGraph, hb, ↓reduceIte]
    exact (mem_buildWeakRGraph_vertices_iff r φ _).mpr ⟨x, rfl⟩
  have hsurj (y : {n // n ∈ (toWeakRGraph r φ).vertices}) :
      ∃ x : WcolVert r φ, encodeWcolVert r φ x = y.1 := by
    have hy := y.2; simp only [toWeakRGraph, hb, ↓reduceIte] at hy
    exact (mem_buildWeakRGraph_vertices_iff r φ y.1).mp hy
  have hedge (x y : WcolVert r φ) :
      (encodeWcolVert r φ x, encodeWcolVert r φ y) ∈ (buildWeakRGraph r φ).edges ↔
        (∃ v, x = .lit v false ∧ y = .lit v true) ∨
        (∃ i l t c, x = .clause i l ∧ y = .sub i l t c ⟨0, by omega⟩) ∨
        (∃ i l t c, x = .sub i l t c ⟨r - 3, by omega⟩ ∧ y = wcolClauseLit r i t) ∨
        (∃ (i : _) (l : _) (t : _) (c : _) (s : ℕ) (hs : s < r - 3),
          x = .sub i l t c ⟨s, by omega⟩ ∧ y = .sub i l t c ⟨s + 1, by omega⟩) := by
    simp only [buildWeakRGraph, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨v, hv, hx, hy⟩ | ⟨⟨c_el, i⟩, ⟨hi, hci⟩, l, hl, ⟨lit_el, t⟩, ⟨ht, hlt⟩, c, _,
        (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨s, hs, hx, hy⟩⟩)
      · exact Or.inl ⟨⟨v, hv⟩, hinj hx.symm, hinj hy.symm⟩
      · dsimp only at hci ht hlt hx hy
        exact Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨t, hci ▸ ht⟩, c, hinj hx, hinj hy⟩)
      · dsimp only at hci ht hlt hx hy
        have ht' : t < φ[i].length := hci ▸ ht
        have hlt' : φ[i][t] = lit_el := by simp [hci, hlt]
        rw [← hlt'] at hy
        exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨t, ht'⟩, c, hinj hx, hinj hy⟩))
      · dsimp only at hci ht hlt hx hy
        exact Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨t, hci ▸ ht⟩, c, s, hs,
          hinj hx.symm, hinj hy.symm⟩))
    · rintro (⟨v, rfl, rfl⟩ | ⟨i, l, t, c, rfl, rfl⟩ | ⟨i, l, t, c, rfl, rfl⟩ |
        ⟨i, l, t, c, s, hs, rfl, rfl⟩)
      · exact Or.inl ⟨v.1, v.2, rfl, rfl⟩
      · exact Or.inr ⟨(φ[i.1], i.1), ⟨i.2, rfl⟩, l.1, l.2, (φ[i.1][t.1], t.1), ⟨t.2, rfl⟩,
          c, by cases c <;> simp, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inr ⟨(φ[i.1], i.1), ⟨i.2, rfl⟩, l.1, l.2, (φ[i.1][t.1], t.1), ⟨t.2, rfl⟩,
          c, by cases c <;> simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · exact Or.inr ⟨(φ[i.1], i.1), ⟨i.2, rfl⟩, l.1, l.2, (φ[i.1][t.1], t.1), ⟨t.2, rfl⟩,
          c, by cases c <;> simp, Or.inr ⟨s, hs, rfl, rfl⟩⟩
  refine
    { toFun := fun x ↦ ⟨encodeWcolVert r φ x, hmem x⟩
      invFun := fun y ↦ (hsurj y).choose
      left_inv := fun x ↦ hinj (hsurj ⟨_, hmem x⟩).choose_spec
      right_inv := fun y ↦ Subtype.ext (hsurj y).choose_spec
      map_rel_iff' := fun {x y} ↦ ?_ }
  change (toWeakRGraph r φ).toSimpleGraph.Adj (encodeWcolVert r φ x) (encodeWcolVert r φ y) ↔
    (wcolGraph r φ).Adj x y
  simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, toWeakRGraph, hb, ↓reduceIte,
    Ne, hinj.eq_iff, hedge]
  constructor
  · rintro ⟨_, (⟨v, rfl, rfl⟩ | ⟨i, l, t, c, rfl, rfl⟩ | ⟨i, l, t, c, rfl, rfl⟩ |
        ⟨i, l, t, c, s, hs, rfl, rfl⟩) |
      (⟨v, rfl, rfl⟩ | ⟨i, l, t, c, rfl, rfl⟩ | ⟨i, l, t, c, rfl, rfl⟩ |
        ⟨i, l, t, c, s, hs, rfl, rfl⟩)⟩
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨by dsimp; omega, Prod.mk.eta.symm⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨by dsimp; omega, Prod.mk.eta.symm⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  · intro hadj
    refine ⟨(wcolGraph r φ).ne_of_adj hadj, ?_⟩
    cases x <;> cases y <;> simp only [wcolGraph, wcolAdj] at hadj
    · rename_i i l i' l' t c s; obtain ⟨rfl, rfl, hs⟩ := hadj
      exact Or.inl (Or.inr (Or.inl ⟨i, l, t, c, rfl, congrArg (WcolVert.sub i l t c) (Fin.ext hs)⟩))
    · rename_i v b₁ v' b₂; obtain ⟨rfl, hne⟩ := hadj
      cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · exact Or.inl (Or.inl ⟨v, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨v, rfl, rfl⟩)
      · exact (hne rfl).elim
    · rename_i v b i l t c s; obtain ⟨hs, heq⟩ := hadj
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, t, c,
        congrArg (WcolVert.sub i l t c) (Fin.ext (by dsimp; omega)),
        by simp [wcolClauseLit, heq]⟩)))
    · rename_i i' l' t c s i l; obtain ⟨rfl, rfl, hs⟩ := hadj
      exact Or.inr (Or.inr (Or.inl ⟨i, l, t, c, rfl, congrArg (WcolVert.sub i l t c) (Fin.ext hs)⟩))
    · rename_i i l t c s v b; obtain ⟨hs, heq⟩ := hadj
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨i, l, t, c,
        congrArg (WcolVert.sub i l t c) (Fin.ext (by dsimp; omega)),
        by simp [wcolClauseLit, heq]⟩)))
    · rename_i i l t c s₁ i' l' t' c' s₂; obtain ⟨rfl, rfl, ht, rfl, h1 | h2⟩ := hadj
      · obtain rfl : t = t' := Fin.ext ht
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨i, l, t, c, s₁.1, by have := s₂.2; omega, rfl,
          congrArg (WcolVert.sub i l t c) (Fin.ext h1.symm)⟩)))
      · obtain rfl : t = t' := Fin.ext ht
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, l, t, c, s₂.1, by have := s₁.2; omega, rfl,
          congrArg (WcolVert.sub i l t c) (Fin.ext h2.symm)⟩)))

/-- Gap property of `toWeakRGraph r` (`r ≥ 3`): every `φ ∈ ExactRSAT r` maps to a graph with
`wcol_r ≤ 2 * r - 1`, and every `φ ∉ ExactRSAT r` maps to a graph with `wcol_r ≥ 2 * r`. -/
theorem toWeakRGraph_gap {r : ℕ} (hr : 3 ≤ r) (φ : CNF ℕ) :
    (φ ∈ ExactRSAT r → minWeakROrderability r (toWeakRGraph r φ) ≤ 2 * r - 1) ∧
      (φ ∉ ExactRSAT r → 2 * r ≤ minWeakROrderability r (toWeakRGraph r φ)) := by
  refine ⟨fun ⟨hφ, hsat⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · change (toWeakRGraph r φ).induced.weakColoringNumber r ≤ 2 * r - 1
    rw [← weakColoringNumber_congr (wcolGraphIso hr hφ) r]
    exact sat_imp_wcol_le hr hφ hsat
  · by_cases hφ : φ.IsExactDistinct r
    · change 2 * r ≤ (toWeakRGraph r φ).induced.weakColoringNumber r
      rw [← weakColoringNumber_congr (wcolGraphIso hr hφ) r]
      by_contra hlt
      exact hnot ⟨hφ, wcol_le_imp_sat hr hφ (by
        have hlt' : wcol (wcolGraph r φ) r < 2 * r := Nat.lt_of_not_ge hlt; omega)⟩
    · have hf : isExactRBool r φ = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hφ ((isExactRBool_eq_true_iff r φ).mp ht)
      have htg : toWeakRGraph r φ = completeGraphEncoded (2 * r + 1) := by simp [toWeakRGraph, hf]
      have hval : minWeakROrderability r (toWeakRGraph r φ) = 2 * r := by
        rw [htg]
        exact (wcol_completeGraphEncoded (2 * r + 1) (r := r) (by omega)).trans (by omega)
      omega

/-! ### Theorem 3.10, Corollary 3.11, Corollary 3.12, and non-vacuity witnesses -/

/-- For every `r ≥ 3`, deciding whether `wcol_r(G) ≤ 2 * r - 1` is NP-complete
(`sections/weak_hardness.tex:101, 109`). -/
theorem weakROrderable_slice_npComplete {r : ℕ} (hr : 3 ≤ r) :
    NPComplete encOrderable (paramSlice orderableParam (WeakROrderable r) (2 * r - 1)) := by
  refine ⟨?_, ?_⟩
  · let noInst : OrderableInstance := ⟨completeGraphEncoded (2 * r + 1), 2 * r - 1⟩
    have hred : PolyTimeReducible encOrderable encOrderable
        (paramSlice orderableParam (WeakROrderable r) (2 * r - 1)) (WeakROrderable r) :=
      ⟨fun x ↦ if decide (x.bound = 2 * r - 1) then x else noInst,
        (decide_eq' computableInPolyTime_orderable_bound (const (2 * r - 1))).ite id'
          (const noInst), fun x ↦ by
          by_cases hx : x.bound = 2 * r - 1
          · simp only [hx, decide_true, ↓reduceIte]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
          · have hk : wcol (completeGraphEncoded (2 * r + 1)).induced r = 2 * r := by
              simpa using wcol_completeGraphEncoded (2 * r + 1) (r := r) (by omega)
            simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun h ↦ (hx h.2).elim, fun hle ↦ by
              have hle' : wcol (completeGraphEncoded (2 * r + 1)).induced r ≤ 2 * r - 1 := hle
              omega⟩⟩
    exact hred.mem_NP (weakROrderable_mem_NP r)
  · refine (exactRSAT_npComplete hr).2.trans
      ⟨fun φ ↦ ⟨toWeakRGraph r φ, 2 * r - 1⟩,
        computableInPolyTime_orderable_mk (computableInPolyTime_toWeakRGraph r)
          (const (2 * r - 1)),
        fun φ ↦ ?_⟩
    obtain ⟨hyes, hno⟩ := toWeakRGraph_gap hr φ
    exact ⟨fun h ↦ ⟨hyes h, rfl⟩, fun ⟨hle, _⟩ ↦ Classical.byContradiction fun hn ↦
      Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by omega : 2 * r - 1 < 2 * r) (hno hn)) hle⟩

/-- **Theorem 3.10 (`thm:wcol-hardness`, `sections/weak_hardness.tex:104-106`)**: for every
`r ≥ 2`, `Weak r-Orderable` parameterized by the natural parameter `k` is para-NP-hard. -/
theorem weakROrderable_paraNPHard {r : ℕ} (hr : 2 ≤ r) :
    ParaNPHard encOrderable orderableParam (WeakROrderable r) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · exact weak2Orderable_paraNPHard
  · exact ParaNPHard.of_const_param_reduction (exactRSAT_npComplete hr3).2
      (f := fun φ ↦ ⟨toWeakRGraph r φ, 2 * r - 1⟩) (k := 2 * r - 1)
      (computableInPolyTime_orderable_mk (computableInPolyTime_toWeakRGraph r)
        (const (2 * r - 1)))
      (fun _ ↦ rfl) fun φ ↦ by
        obtain ⟨hyes, hno⟩ := toWeakRGraph_gap hr3 φ
        exact ⟨fun h ↦ hyes h, fun hle ↦ Classical.byContradiction fun hn ↦
          Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by omega : 2 * r - 1 < 2 * r) (hno hn)) hle⟩

/-- For every `r ≥ 2`, `Weak r-Orderable` parameterized by `k` is para-NP-complete. -/
theorem weakROrderable_paraNPComplete {r : ℕ} (hr : 2 ≤ r) :
    ParaNPComplete encOrderable orderableParam (WeakROrderable r) :=
  ⟨weakROrderable_mem_ParaNP r, weakROrderable_paraNPHard hr⟩

/-- **Corollary 3.11 (`cor:wcol-apx-hardness`, `sections/weak_hardness.tex:112-114`)**, promise
form: for every `r ≥ 3`, distinguishing `wcol_r(G) ≤ 2 * r - 1` from `wcol_r(G) ≥ 2 * r` is
unconditionally `NP`-hard (ratio `2 * r / (2 * r - 1)`). -/
theorem gapMin_minWeakROrderability_npHard {r : ℕ} (hr : 3 ≤ r) :
    PromiseProblem.NPHard encGraph
      (PromiseProblem.gapMin (fun G ↦ (minWeakROrderability r G : ℝ))
        (fun _ ↦ ((2 * r - 1 : ℕ) : ℝ)) (fun _ ↦ ((2 * r - 1 + 1 : ℕ) : ℝ))) :=
  gapMin_npHard_of_nat_gap_reduction (exactRSAT_npComplete hr).2
    (computableInPolyTime_toWeakRGraph r) (fun φ h ↦ (toWeakRGraph_gap hr φ).1 h)
    (fun φ h ↦ by simpa [show 2 * r - 1 + 1 = 2 * r by omega] using (toWeakRGraph_gap hr φ).2 h)

/-- **Corollary 3.11 (`cor:wcol-apx-hardness`)**, strict ratio `< 2 * r / (2 * r - 1)` (`r ≥ 3`). -/
theorem not_isStrictPolyTimeMinApprox_minWeakROrderability {r : ℕ} (hr : 3 ≤ r)
    (hPneNP : ¬ PEqNP) :
    ¬ ∃ apx : Graph → ℕ,
        IsStrictPolyTimeMinApprox encGraph (minWeakROrderability r) apx
          (((2 * r : ℕ) : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) := by
  rintro ⟨apx, hapx⟩
  exact not_isStrictPolyTimeMinApprox_of_gap_reduction (a := 2 * r - 1) (by omega)
    (gapMin_minWeakROrderability_npHard hr) hPneNP
    (by simpa [show 2 * r - 1 + 1 = 2 * r by omega] using hapx)

/-- **Corollary 3.11 (`cor:wcol-apx-hardness`)**, factor `c < 2 * r / (2 * r - 1)` (`r ≥ 3`). -/
theorem not_isPolyTimeMinApprox_minWeakROrderability {r : ℕ} (hr : 3 ≤ r) {c : ℝ}
    (hc : c < ((2 * r : ℕ) : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (hPneNP : ¬ PEqNP) :
    ¬ ∃ apx : Graph → ℕ, IsPolyTimeMinApprox encGraph (minWeakROrderability r) apx c := by
  rintro ⟨apx, hapx⟩
  exact not_isPolyTimeMinApprox_of_gap_reduction (a := 2 * r - 1) (by omega)
    (gapMin_minWeakROrderability_npHard hr)
    (by simpa [show 2 * r - 1 + 1 = 2 * r by omega] using hc) hPneNP hapx

/-- **Corollary 3.12 (`cor:wcol-xp-hardness`, `sections/weak_hardness.tex:116-119`)**: for every
fixed `r ≥ 2`, unless `P = NP`, `Weak r-Orderable` parameterized by `k` is not in `XP`. -/
theorem weakROrderable_notMem_XP {r : ℕ} (hr : 2 ≤ r) (hPneNP : ¬ PEqNP) :
    WeakROrderable r ∉ XP encOrderable orderableParam :=
  (weakROrderable_paraNPHard hr).notMem_XP hPneNP

/-- Exact `XP` collapse equivalence for Corollary 3.12 (`r ≥ 2`). -/
theorem weakROrderable_mem_XP_iff_pEqNP {r : ℕ} (hr : 2 ≤ r) :
    WeakROrderable r ∈ XP encOrderable orderableParam ↔ PEqNP :=
  (weakROrderable_paraNPComplete hr).mem_XP_iff_pEqNP

/-- Unconditional non-degenerate `3-SAT` witnesses for Section 3.2 (`r = 3`, gap `[5, 6]`). -/
theorem wcol_reduction_witnesses :
    ∃ φ_yes φ_no : CNF ℕ,
      φ_yes.IsExactDistinct 3 ∧ φ_yes.Satisfiable ∧ wcol (wcolGraph 3 φ_yes) 3 ≤ 5 ∧
      φ_no.IsExactDistinct 3 ∧ ¬ φ_no.Satisfiable ∧ 6 ≤ wcol (wcolGraph 3 φ_no) 3 := by
  let φ_yes : CNF ℕ := [[(0, true), (1, true), (2, true)]]
  let φ_no : CNF ℕ :=
    ([false, true].flatMap fun b₀ ↦
      [false, true].flatMap fun b₁ ↦
        [false, true].map fun b₂ ↦ [(0, b₀), (1, b₁), (2, b₂)])
  have hyes_ed : φ_yes.IsExactDistinct 3 := (isExactRBool_eq_true_iff 3 φ_yes).mp (by decide)
  have hno_ed : φ_no.IsExactDistinct 3 := (isExactRBool_eq_true_iff 3 φ_no).mp (by decide)
  have hyes_sat : φ_yes.Satisfiable :=
    ⟨fun _ ↦ true, by simp [φ_yes, CNF.eval, Clause.eval, Literal.eval]⟩
  have hno_unsat : ¬ φ_no.Satisfiable := by
    rintro ⟨A, hA⟩
    have hc : [(0, !A 0), (1, !A 1), (2, !A 2)] ∈ φ_no := by
      cases A 0 <;> cases A 1 <;> cases A 2 <;> decide
    have he := (CNF.eval_eq_true_iff A φ_no).mp hA _ hc
    simp [Clause.eval, Literal.eval] at he
  have hno_ge : 6 ≤ wcol (wcolGraph 3 φ_no) 3 := by
    by_contra hlt
    exact hno_unsat (wcol_le_imp_sat (r := 3) (by decide) hno_ed
      (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))
  exact ⟨φ_yes, φ_no, hyes_ed, hyes_sat,
    sat_imp_wcol_le (r := 3) (by decide) hyes_ed hyes_sat, hno_ed, hno_unsat, hno_ge⟩

end Papers.arxiv_2112_10562
