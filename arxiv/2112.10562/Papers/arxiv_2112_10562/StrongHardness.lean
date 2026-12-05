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
# Section 3.3: `r-Orderable` is Para-NP-Hard

This module formalizes Section 3.3 of Breen-McKay, Lavallee, and Sullivan, *Hardness of the
Generalized Coloring Numbers* (`arXiv:2112.10562`):

- **Definition 3.13 (`def:col_redux`)**: the $(r - 1)$-subdivided 7-clique reduction graph
  `colGraph r φ` on `ColVert r φ` and its polynomial-time encoded counterpart
  `toStrongRGraph r : CNF ℕ → Graph` (with isomorphism `colGraphIso`).
- **Lemma 3.14 (`lem:sat-col`)**: `sat_imp_col_le_six` (`φ.Satisfiable → col_r(G(φ)) ≤ 6` for
  `r ≥ 2`).
- **Lemma 3.15 (`lem:col-sat`)**: `col_le_six_imp_sat` (`col_r(G(φ)) ≤ 6 → φ.Satisfiable` for
  `r ≥ 2`).
- **Theorem 3.16 (`thm:col_paranphard`)**: `rOrderable_paraNPHard` and `rOrderable_paraNPComplete`
  for every `r ≥ 2` (plus `k = 6` slice NP-completeness `rOrderable_slice_six_npComplete`).
- **Corollary 3.17 (`cor:col-apx-hardness`)**: unconditional `PromiseProblem.NPHard` of the
  `[6, 7]` gap problem `gapMin_minROrderability_npHard` (`r ≥ 2`), ruling out polynomial-time
  `c`-approximation for every `c < 7 / 6` and strict `7 / 6`-approximation unless `P = NP`.
- **Corollary 3.18 (`cor:col-xp-hardness`)**: `rOrderable_notMem_XP` and
  `rOrderable_mem_XP_iff_pEqNP` for every `r ≥ 2`.
-/

public section

namespace Papers.arxiv_2112_10562

open _root_.SimpleGraph PaperLib.SimpleGraph PaperLib.Computability Cslib.Complexity
open Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Finset

/-! ### Definition 3.13: The `r-Orderable` reduction graph `G(φ)` (`r ≥ 2`) -/

/-- Vertex set of the reduction graph `G(φ)` from Definition 3.13
(`sections/strong_hardness.tex:7-16`):
- `clause i`: clause vertex `u_i` for clause `c_i`,
- `lit v b`: literal vertices `v_j` (`b = true`) and `v'_j` (`b = false`) for `x_j` in `φ`,
- `sub i t s` (`s : Fin (r - 1)`): the `r - 1` internal vertices along the $(r - 1)$-subdivided
  edge connecting `u_i` to the `t`-th literal of `c_i`,
- `clique m` (`m : Fin 7`): the 7-clique vertices `w_1, …, w_7` (0-indexed as `0, …, 6`). -/
inductive ColVert (r : ℕ) (φ : CNF ℕ) : Type
  | clause (i : Fin φ.length)
  | lit (v : {v : ℕ // v ∈ φ.distinctVars}) (b : Bool)
  | sub (i : Fin φ.length) (t : Fin φ[i.1].length) (s : Fin (r - 1))
  | clique (m : Fin 7)
  deriving DecidableEq

/-- Finite type instance on `ColVert r φ`. -/
instance instFintypeColVert (r : ℕ) (φ : CNF ℕ) : Fintype (ColVert r φ) :=
  let e : ColVert r φ ≃
      Fin φ.length ⊕
        (({v : ℕ // v ∈ φ.distinctVars} × Bool) ⊕
          ((Σ i : Fin φ.length, Fin φ[i.1].length × Fin (r - 1)) ⊕ Fin 7)) :=
    { toFun
        | .clause i => .inl i
        | .lit v b => .inr (.inl (v, b))
        | .sub i t s => .inr (.inr (.inl ⟨i, t, s⟩))
        | .clique m => .inr (.inr (.inr m))
      invFun
        | .inl i => .clause i
        | .inr (.inl (v, b)) => .lit v b
        | .inr (.inr (.inl ⟨i, t, s⟩)) => .sub i t s
        | .inr (.inr (.inr m)) => .clique m
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with _ | ⟨_, _⟩ | ⟨_, _, _⟩ | _ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Adjacency relation of Definition 3.13 (`sections/strong_hardness.tex:7-16`) for `r ≥ 2`. -/
def colAdj (r : ℕ) (φ : CNF ℕ) : ColVert r φ → ColVert r φ → Prop
  | .lit v₁ b₁, .lit v₂ b₂ => v₁ = v₂ ∧ b₁ ≠ b₂
  | .clause i, .sub i' _ s => i = i' ∧ s.1 = 0
  | .sub i' _ s, .clause i => i = i' ∧ s.1 = 0
  | .sub i t s, .sub i' t' s' =>
      i = i' ∧ t.1 = t'.1 ∧ (s.1 + 1 = s'.1 ∨ s'.1 + 1 = s.1)
  | .sub i t s, .lit v b => s.1 + 1 = r - 1 ∧ φ[i.1][t.1] = (v.1, b)
  | .lit v b, .sub i t s => s.1 + 1 = r - 1 ∧ φ[i.1][t.1] = (v.1, b)
  | .clique m₁, .clique m₂ => m₁ ≠ m₂
  | .clause i, .clique m => m.1 < 4 ∨ (φ[i.1].length = 2 ∧ m.1 = 4)
  | .clique m, .clause i => m.1 < 4 ∨ (φ[i.1].length = 2 ∧ m.1 = 4)
  | .lit _ b, .clique m => if b then 1 ≤ m.1 ∧ m.1 ≤ 3 else 4 ≤ m.1
  | .clique m, .lit _ b => if b then 1 ≤ m.1 ∧ m.1 ≤ 3 else 4 ≤ m.1
  | _, _ => False

/-- The reduction graph `G(φ)` of Definition 3.13 (`sections/strong_hardness.tex:7-16`). -/
def colGraph (r : ℕ) (φ : CNF ℕ) : SimpleGraph (ColVert r φ) where
  Adj := colAdj r φ
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [colAdj] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp [colAdj] at h⟩

private lemma col_mem_dvars {φ : CNF ℕ} {i : Fin φ.length} {t : Fin φ[i.1].length} :
    φ[i.1][t.1].1 ∈ φ.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[i.1], List.getElem_mem i.2, φ[i.1][t.1].2,
    by have h := List.getElem_mem t.2; rcases eq : φ[i.1][t.1] with ⟨_, _⟩; rwa [eq] at h⟩)

private def colClauseLit (r : ℕ) {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length) :
    ColVert r φ :=
  .lit ⟨φ[i.1][t.1].1, col_mem_dvars⟩ φ[i.1][t.1].2

private lemma colAdj_sub_last {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length)
    (s : Fin (r - 1)) (hs : s.1 + 1 = r - 1) :
    (colGraph r φ).Adj (.sub i t s) (colClauseLit r i t) := ⟨hs, Prod.mk.eta.symm⟩

private lemma colAdj_sub_step {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length)
    (s s' : Fin (r - 1)) (hs : s.1 + 1 = s'.1) :
    (colGraph r φ).Adj (.sub i t s) (.sub i t s') := ⟨rfl, rfl, Or.inl hs⟩

private lemma colAdj_cl_sub0 {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length)
    (s : Fin (r - 1)) (hs : s.1 = 0) : (colGraph r φ).Adj (.clause i) (.sub i t s) := ⟨rfl, hs⟩

private def colSubTail {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length) :
    (k : ℕ) → (s : Fin (r - 1)) → (hk : s.1 + 1 + k = r - 1) →
      (colGraph r φ).Walk (.sub i t s) (colClauseLit r i t)
  | 0, s, hk => Walk.cons (colAdj_sub_last i t s (by omega)) Walk.nil
  | k + 1, s, hk =>
    Walk.cons (colAdj_sub_step i t s ⟨s.1 + 1, by omega⟩ rfl)
      (colSubTail i t k ⟨s.1 + 1, by omega⟩ (by dsimp; omega))

private lemma colSubTail_props {r : ℕ} {φ : CNF ℕ} (i : Fin φ.length) (t : Fin φ[i.1].length) :
    ∀ (k : ℕ) (s : Fin (r - 1)) (hk : s.1 + 1 + k = r - 1),
      (colSubTail i t k s hk).length = k + 1 ∧
      (∀ x ∈ (colSubTail i t k s hk).support,
        x = colClauseLit r i t ∨ ∃ s' : Fin (r - 1), s.1 ≤ s'.1 ∧ x = .sub i t s') ∧
      (colSubTail i t k s hk).IsPath := by
  intro k; induction k with
  | zero =>
    intro s hk
    refine ⟨rfl, fun x hx ↦ ?_, Walk.IsPath.cons Walk.IsPath.nil (by simp [colClauseLit])⟩
    change x ∈ [ColVert.sub i t s, colClauseLit r i t] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun h ↦ Or.inr ⟨s, le_rfl, h⟩) Or.inl
  | succ k ih =>
    intro s hk
    obtain ⟨hlen, hsup, hpath⟩ := ih ⟨s.1 + 1, by omega⟩ (by dsimp; omega)
    refine ⟨congrArg (· + 1) hlen, fun x hx ↦ ?_, Walk.IsPath.cons hpath fun hm ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr ⟨s, le_rfl, rfl⟩
      · exact (hsup x hx').imp_right fun ⟨s'', hs'', hs⟩ ↦ ⟨s'', by dsimp at hs''; omega, hs⟩
    · rcases hsup _ hm with hl | ⟨s'', hs'', hs⟩ <;> [cases hl; (cases hs; dsimp at hs''; omega)]

private def colSubdivWalk {r : ℕ} (hr : 2 ≤ r) {φ : CNF ℕ} (i : Fin φ.length)
    (t : Fin φ[i.1].length) : (colGraph r φ).Walk (.clause i) (colClauseLit r i t) :=
  Walk.cons (colAdj_cl_sub0 i t ⟨0, by omega⟩ rfl)
    (colSubTail i t (r - 2) ⟨0, by omega⟩ (by dsimp; omega))

private lemma colSubdivWalk_props {r : ℕ} (hr : 2 ≤ r) {φ : CNF ℕ} (i : Fin φ.length)
    (t : Fin φ[i.1].length) :
    (colSubdivWalk hr i t).IsPath ∧ (colSubdivWalk hr i t).length = r ∧
      ∀ x ∈ (colSubdivWalk hr i t).support, x = .clause i ∨ x = colClauseLit r i t ∨
        ∃ s : Fin (r - 1), x = .sub i t s := by
  have h0 : (⟨0, by omega⟩ : Fin (r - 1)).1 + 1 + (r - 2) = r - 1 := by
    change 1 + (r - 2) = r - 1; omega
  obtain ⟨hlen, hsup, hpath⟩ := colSubTail_props i t (r - 2) ⟨0, by omega⟩ h0
  have hcl_len : (colSubdivWalk hr i t).length = (r - 2 + 1) + 1 := congrArg (· + 1) hlen
  refine ⟨Walk.IsPath.cons hpath fun hm ↦ ?_, by omega, fun x hx ↦ ?_⟩
  · rcases hsup _ hm with h | ⟨_, _, h⟩ <;> cases h
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr ((hsup x hx').imp id fun ⟨s', _, hs⟩ ↦ ⟨s', hs⟩)

private lemma walk_first_mem_reachSet {V : Type*} {G : SimpleGraph V}
    (σ : LinearOrder V) {r : ℕ} {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length ≤ r)
    (huv : σ.lt u v) : ∃ m ∈ p.support, m ≠ u ∧ m ∈ reachSet G σ.lt r u := by
  classical
  let _ : LinearOrder V := σ
  have hfirst {a b : V} (q : G.Walk a b) : u < b → ¬ u < a →
      ∃ (m : V) (hm : m ∈ q.support), u < m ∧
        ∀ x ∈ (q.takeUntil m hm).support, x ≠ m → ¬ u < x := by
    induction q with
    | nil => intro hub hna; exact (hna hub).elim
    | @cons a' b' _ hadj q' ih =>
      intro hub hna
      by_cases hb : u < b'
      · refine ⟨b', List.mem_cons_of_mem a' q'.start_mem_support, hb, fun x hx hxn ↦ ?_⟩
        rw [Walk.takeUntil_cons q'.start_mem_support hadj.ne, Walk.takeUntil_first] at hx
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        exact hx.elim (fun h ↦ by rwa [h]) fun h ↦ (hxn h).elim
      · obtain ⟨m, hm', hum, hf⟩ := ih hub hb
        refine ⟨m, List.mem_cons_of_mem a' hm', hum, fun x hx hxn ↦ ?_⟩
        rw [Walk.takeUntil_cons hm' (fun h ↦ hna (by rwa [h])), Walk.support_cons,
          List.mem_cons] at hx
        exact hx.elim (fun h ↦ by rwa [h]) fun hx' ↦ hf x hx' hxn
  obtain ⟨m, hm, hum, hf⟩ := hfirst p huv (lt_irrefl u)
  have hql : (p.takeUntil m hm).length ≤ r := by
    have := Walk.length_append (p.takeUntil m hm) (p.dropUntil m hm)
    rw [Walk.take_spec p hm] at this; omega
  exact ⟨m, hm, hum.ne', p.takeUntil m hm, hum.ne, hp.takeUntil hm, hql, not_lt_of_gt hum,
    fun x hx hxu hxm ↦ lt_of_le_of_ne (not_lt.mp (hf x hx hxm)) hxu⟩

private lemma sub_path_exit {r : ℕ} {φ : CNF ℕ} {i : Fin φ.length} {t : Fin φ[i.1].length}
    {s₀ : Fin (r - 1)} {y : ColVert r φ} (p : (colGraph r φ).Walk (.sub i t s₀) y) (hp : p.IsPath)
    (hint : ∀ x ∈ p.support, x ≠ .sub i t s₀ → x ≠ y →
      ∃ i' t' s', x = .sub i' t' s' ∧ (i' = i → t'.1 = t.1 → s'.1 < s₀.1))
    (hy_not : ¬ ∃ s : Fin (r - 1), s.1 ≤ s₀.1 ∧ y = .sub i t s) :
    y = .clause i ∨ (if h : s₀.1 + 1 < r - 1 then y = .sub i t ⟨s₀.1 + 1, h⟩
      else y = colClauseLit r i t) := by
  have hdec {a c : ColVert r φ} (q : (colGraph r φ).Walk a c) :
      (¬ ∃ s : Fin (r - 1), s.1 ≤ s₀.1 ∧ c = .sub i t s) →
      ∀ (s : Fin (r - 1)), a = .sub i t s → s.1 < s₀.1 →
      (∀ x ∈ q.support, x ≠ c →
        ∃ i' t' s', x = .sub i' t' s' ∧ (i' = i → t'.1 = t.1 → s'.1 < s₀.1)) →
      c = .clause i := by
    induction q with
    | nil => rintro hcn s rfl hs _; exact (hcn ⟨s, hs.le, rfl⟩).elim
    | @cons _ z c' hadj q' ih =>
      rintro hcn s rfl hs hall
      by_cases hzy : z = c'
      · subst hzy
        cases z <;> simp only [colGraph, colAdj] at hadj
        · exact congrArg ColVert.clause hadj.1
        · have := s₀.2; omega
        · rename_i i' t' s'; obtain ⟨rfl, ht, _⟩ := hadj; obtain rfl : t = t' := Fin.ext ht
          exact (hcn ⟨s', by omega, rfl⟩).elim
      · obtain ⟨i', t', s', rfl, hlt⟩ := hall z (List.mem_cons_of_mem _ q'.start_mem_support) hzy
        obtain ⟨rfl, ht, _⟩ : i = i' ∧ t.1 = t'.1 ∧ _ := hadj; obtain rfl : t = t' := Fin.ext ht
        exact ih hcn s' rfl (hlt rfl rfl) fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
  cases p with
  | nil => exact (hy_not ⟨s₀, le_rfl, rfl⟩).elim
  | @cons _ z _ hadj q =>
    have hnot_u : ColVert.sub i t s₀ ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
    by_cases hzy : z = y
    · subst hzy
      cases z <;> simp only [colGraph, colAdj] at hadj
      · exact Or.inl (congrArg ColVert.clause hadj.1)
      · have hnlt : ¬ s₀.1 + 1 < r - 1 := by omega
        exact Or.inr (by simp [hnlt, colClauseLit, hadj.2])
      · rename_i i' t' s'; obtain ⟨rfl, ht, h1 | h2⟩ := hadj
        · obtain rfl : t = t' := Fin.ext ht
          have hlt : s₀.1 + 1 < r - 1 := h1 ▸ s'.2
          exact Or.inr (by simp [hlt, show s' = ⟨s₀.1 + 1, hlt⟩ from Fin.ext h1.symm])
        · obtain rfl : t = t' := Fin.ext ht; exact (hy_not ⟨s', by omega, rfl⟩).elim
    · obtain ⟨i', t', s₁, rfl, hlt⟩ :=
        hint z (List.mem_cons_of_mem _ q.start_mem_support) ((colGraph r φ).ne_of_adj hadj).symm hzy
      obtain ⟨rfl, ht, _⟩ : i = i' ∧ t.1 = t'.1 ∧ _ := hadj; obtain rfl : t = t' := Fin.ext ht
      exact Or.inl (hdec q hy_not s₁ rfl (hlt rfl rfl) fun x hx hxy ↦
        hint x (List.mem_cons_of_mem _ hx) (fun h ↦ hnot_u (h ▸ hx)) hxy)

private lemma sub_walk_to_end {r : ℕ} {φ : CNF ℕ} {i : Fin φ.length} {t : Fin φ[i.1].length}
    {s : Fin (r - 1)} {y : ColVert r φ} (q : (colGraph r φ).Walk (.sub i t s) y)
    (hsub : ∀ x ∈ q.support, x ≠ y → ∃ i' t' s', x = .sub i' t' s')
    (hynot : ¬ ∃ i' t' s', y = .sub i' t' s') :
    (y = .clause i ∧ s.1 + 1 ≤ q.length) ∨
      (y = colClauseLit r i t ∧ r - 1 - s.1 ≤ q.length) := by
  have haux {a c : ColVert r φ} (w : (colGraph r φ).Walk a c) :
      (¬ ∃ i' t' s', c = .sub i' t' s') → ∀ (s' : Fin (r - 1)), a = .sub i t s' →
      (∀ x ∈ w.support, x ≠ c → ∃ i' t' s'', x = .sub i' t' s'') →
      (c = .clause i ∧ s'.1 + 1 ≤ w.length) ∨
        (c = colClauseLit r i t ∧ r - 1 - s'.1 ≤ w.length) := by
    induction w with
    | nil => rintro hcn s' rfl _; exact (hcn ⟨i, t, s', rfl⟩).elim
    | @cons _ z c' hadj q' ih =>
      rintro hcn s' rfl hs'
      by_cases hzy : z = c'
      · subst hzy
        have hlen1 : 1 ≤ (Walk.cons hadj q').length := by simp
        cases z <;> simp only [colGraph, colAdj] at hadj
        · exact Or.inl ⟨congrArg ColVert.clause hadj.1, by omega⟩
        · exact Or.inr ⟨by simp [colClauseLit, hadj.2], by omega⟩
        · exact (hcn ⟨_, _, _, rfl⟩).elim
      · obtain ⟨i', t', s'', rfl⟩ := hs' z (List.mem_cons_of_mem _ q'.start_mem_support) hzy
        have hlc : (Walk.cons hadj q').length = q'.length + 1 := rfl
        have ⟨hi, ht, _⟩ : i = i' ∧ t.1 = t'.1 ∧ _ := hadj
        subst hi; obtain rfl : t = t' := Fin.ext ht
        exact (ih hcn s'' rfl fun x hx ↦ hs' x (List.mem_cons_of_mem _ hx)).imp
          (fun ⟨hy, hl⟩ ↦ ⟨hy, by omega⟩) (fun ⟨hy, hl⟩ ↦ ⟨hy, by omega⟩)
  exact haux q hynot s rfl hsub

/-! ### Lemma 3.14: `φ` satisfiable implies `col_r(G(φ)) ≤ 6` -/

/-- **Lemma 3.14 (`lem:sat-col`, `sections/strong_hardness.tex:39-42`)**: for every `r ≥ 2` and
`2C-3SAT` instance `φ`, if `φ` is satisfiable then `col_r(G(φ)) ≤ 6`. -/
theorem sat_imp_col_le_six {r : ℕ} (hr : 2 ≤ r) {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ)
    (hsat : φ.Satisfiable) : col (colGraph r φ) r ≤ 6 := by
  classical
  obtain ⟨A, hA⟩ := hsat
  let rank : ColVert r φ → ℕ × ℕ × ℕ × ℕ
    | .sub i t s => (0, i.1, t.1, s.1)
    | .lit v b => (if A v.1 == b then 1 else 3, v.1, b.toNat, 0)
    | .clause i => (2, i.1, 0, 0)
    | .clique m => (4, m.1, 0, 0)
  have hrank_inj : Function.Injective rank := by
    intro a b h
    cases a <;> cases b <;> simp only [rank, Prod.mk.injEq] at h
    · exact congrArg ColVert.clause (Fin.ext h.2.1)
    · split_ifs at h <;> exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · split_ifs at h <;> exact absurd h.1 (by decide)
    · rename_i v₁ b₁ v₂ b₂; obtain rfl : v₁ = v₂ := Subtype.ext h.2.1
      exact congrArg (ColVert.lit v₁) (by cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at h ⊢)
    · split_ifs at h <;> exact absurd h.1 (by decide)
    · split_ifs at h <;> exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · split_ifs at h <;> exact absurd h.1 (by decide)
    · rename_i i₁ t₁ s₁ i₂ t₂ s₂; obtain rfl : i₁ = i₂ := Fin.ext h.2.1
      exact congrArg₂ (ColVert.sub i₁) (Fin.ext h.2.2.1) (Fin.ext h.2.2.2)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · split_ifs at h <;> exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact congrArg ColVert.clique (Fin.ext h.2.1)
  let key : ColVert r φ → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := fun x ↦
    toLex ((rank x).1, toLex ((rank x).2.1, toLex (rank x).2.2))
  let σ : LinearOrder (ColVert r φ) := LinearOrder.lift' key fun a b h ↦ by
    apply hrank_inj
    rcases ha : rank a with ⟨a₁, a₂, a₃, a₄⟩
    rcases hb : rank b with ⟨b₁, b₂, b₃, b₄⟩
    have h' : (a₁, a₂, a₃, a₄) = (b₁, b₂, b₃, b₄) := by simpa [key, ha, hb] using h
    exact h'
  have hlt_tier {x y : ColVert r φ} (h : (rank x).1 < (rank y).1) : σ.lt x y :=
    Prod.Lex.left _ _ h
  have htier_le {x y : ColVert r φ} (h : σ.lt x y) : (rank x).1 ≤ (rank y).1 := by
    by_contra hgt
    exact IsPrefixOrder.asym (hlt_tier (by omega)) h
  refine strongColoringNumber_le_iff_exists_linearOrder.mpr ⟨σ, prefixCol_le_iff.mpr fun u ↦ ?_⟩
  cases u with
  | clique m =>
    let S : Finset (ColVert r φ) := (Finset.univ.erase m).image ColVert.clique
    have hsub : reachSet (colGraph r φ) σ.lt r (.clique m) ⊆ (S : Set _) := by
      rintro y ⟨_, hne, _, _, hny, _⟩
      have hty : 4 ≤ (rank y).1 := htier_le (lt_of_le_of_ne (not_lt.mp hny) hne)
      cases y with
      | clique m' =>
        exact Finset.mem_image.mpr
          ⟨m', Finset.mem_erase.mpr ⟨fun h ↦ hne (h ▸ rfl), Finset.mem_univ _⟩, rfl⟩
      | sub _ _ _ => simp [rank] at hty
      | clause _ => simp [rank] at hty
      | lit _ _ => simp [rank] at hty; split_ifs at hty <;> omega
    calc (reachSet (colGraph r φ) σ.lt r (.clique m)).ncard
        ≤ #S := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ 6 := Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])
  | sub i₀ t₀ s₀ =>
    let rightV : ColVert r φ :=
      if h : s₀.1 + 1 < r - 1 then .sub i₀ t₀ ⟨s₀.1 + 1, h⟩ else colClauseLit r i₀ t₀
    let S : Finset (ColVert r φ) := {.clause i₀, rightV}
    have hsub : reachSet (colGraph r φ) σ.lt r (.sub i₀ t₀ s₀) ⊆ (S : Set _) := by
      rintro y ⟨p, hne, hp, _, hny, hint⟩
      have huy : σ.lt (.sub i₀ t₀ s₀) y := lt_of_le_of_ne (not_lt.mp hny) hne
      have hint' : ∀ x ∈ p.support, x ≠ .sub i₀ t₀ s₀ → x ≠ y →
          ∃ i' t' s', x = .sub i' t' s' ∧ (i' = i₀ → t'.1 = t₀.1 → s'.1 < s₀.1) := by
        intro x hx hxu hxy
        have hlt := hint x hx hxu hxy
        have ht0 := htier_le hlt
        cases x with
        | clause _ => simp [rank] at ht0
        | clique _ => simp [rank] at ht0
        | lit v b => cases hAv : (A v.1 == b) <;> simp [rank, hAv] at ht0
        | sub i' t' s' =>
          refine ⟨i', t', s', rfl, fun hi ht ↦ ?_⟩
          subst hi
          obtain rfl : t' = t₀ := Fin.ext ht
          change key (.sub i' t' s') < key (.sub i' t' s₀) at hlt
          simpa [key, rank, Prod.Lex.lt_iff] using hlt
      have hynot : ¬ ∃ s : Fin (r - 1), s.1 ≤ s₀.1 ∧ y = .sub i₀ t₀ s := by
        rintro ⟨s, hle, rfl⟩
        exact Nat.not_lt_of_ge hle
          (by change key (.sub i₀ t₀ s₀) < key (.sub i₀ t₀ s) at huy
              simpa [key, rank, Prod.Lex.lt_iff] using huy)
      rcases sub_path_exit p hp hint' hynot with rfl | hr_eq
      · simp [S]
      · simp only [S, rightV, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (by split_ifs at hr_eq ⊢ <;> exact hr_eq)
    calc (reachSet (colGraph r φ) σ.lt r (.sub i₀ t₀ s₀)).ncard
        ≤ #S := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
      _ ≤ 6 := Finset.card_le_two.trans (by decide)
  | clause i₀ =>
    obtain ⟨h2_le, h3_le, hnd_vars⟩ := hφ.1 φ[i₀.1] (List.getElem_mem i₀.2)
    have hcl_sat := (CNF.eval_eq_true_iff A φ).mp hA φ[i₀.1] (List.getElem_mem i₀.2)
    obtain ⟨lit₀, hlit₀, heval₀⟩ := (Clause.eval_eq_true_iff A φ[i₀.1]).mp hcl_sat
    obtain ⟨idx₀, hidx₀, hget₀⟩ := List.getElem_of_mem hlit₀
    let t₀ : Fin φ[i₀.1].length := ⟨idx₀, hidx₀⟩
    have hAt₀ : (A φ[i₀.1][t₀.1].1 == φ[i₀.1][t₀.1].2) = true := by
      simpa [t₀, hget₀, Literal.eval] using heval₀
    let Sclq : Finset (ColVert r φ) :=
      (Finset.univ.filter fun m : Fin 7 ↦ m.1 < 4 ∨ (φ[i₀.1].length = 2 ∧ m.1 = 4)).image
        ColVert.clique
    let Slit : Finset (ColVert r φ) :=
      (Finset.univ.erase t₀).image (colClauseLit r i₀)
    have hsub : reachSet (colGraph r φ) σ.lt r (.clause i₀) ⊆ ((Sclq ∪ Slit : Finset _) : Set _)
      := by
      rintro y ⟨p, hne, hp, hlen, hny, hint⟩
      have huy : σ.lt (.clause i₀) y := lt_of_le_of_ne (not_lt.mp hny) hne
      have hty : 2 ≤ (rank y).1 := htier_le huy
      match p with
      | Walk.nil => exact (hne rfl).elim
      | Walk.cons (v := z) hadj q =>
        have hu_not_q : ColVert.clause i₀ ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp).2
        by_cases hzy : z = y
        · subst hzy
          cases z <;> simp only [colGraph, colAdj] at hadj
          · simp [rank] at hty
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
        · cases z with
          | clause _ => exact hadj.elim
          | lit _ _ => exact hadj.elim
          | clique _ =>
            have hlt := hint _ (List.mem_cons_of_mem _ q.start_mem_support) (by simp) hzy
            have := htier_le hlt; simp [rank] at this
          | sub i' t s =>
            obtain ⟨rfl, hs0⟩ : i₀ = i' ∧ s.1 = 0 := hadj
            -- Walk `q` from `sub i₀ t 0` has length `≤ r - 1`; find first non-`sub` vertex on `q`
            have hfirst_nonsub : ∃ (w : ColVert r φ) (hw : w ∈ q.support),
                (¬ ∃ i'' t'' s'', w = .sub i'' t'' s'') ∧
                ∀ x ∈ (q.takeUntil w hw).support, x ≠ w → ∃ i'' t'' s'', x = .sub i'' t'' s'' := by
              have hyn : ¬ ∃ i'' t'' s'', y = .sub i'' t'' s'' := by
                rintro ⟨_, _, _, rfl⟩; simp [rank] at hty
              have haux {a c : ColVert r φ} (w0 : (colGraph r φ).Walk a c) :
                  (¬ ∃ i'' t'' s'', c = .sub i'' t'' s'') → (∃ i'' t'' s'', a = .sub i'' t'' s'') →
                  ∃ (w : ColVert r φ) (hw : w ∈ w0.support),
                    (¬ ∃ i'' t'' s'', w = .sub i'' t'' s'') ∧
                    ∀ x ∈ (w0.takeUntil w hw).support, x ≠ w →
                      ∃ i'' t'' s'', x = .sub i'' t'' s'' := by
                induction w0 with
                | nil => intro hcn ha; exact (hcn ha).elim
                | @cons a' b' _ hadj' w' ih =>
                  intro hcn ha
                  by_cases hb : ∃ i'' t'' s'', b' = .sub i'' t'' s''
                  · obtain ⟨w, hw', hnw, hf⟩ := ih hcn hb
                    refine ⟨w, List.mem_cons_of_mem a' hw', hnw, fun x hx hxw ↦ ?_⟩
                    rw [Walk.takeUntil_cons hw' (fun h ↦ hnw (h ▸ ha)), Walk.support_cons,
                      List.mem_cons] at hx
                    exact hx.elim (fun h ↦ h ▸ ha) fun hx' ↦ hf x hx' hxw
                  · refine ⟨b', List.mem_cons_of_mem a' w'.start_mem_support, hb, fun x hx hxb ↦ ?_⟩
                    rw [Walk.takeUntil_cons w'.start_mem_support hadj'.ne,
                      Walk.takeUntil_first] at hx
                    simp at hx; exact hx.elim (fun h ↦ h ▸ ha) fun h ↦ (hxb h).elim
              exact haux q hyn ⟨i₀, t, s, rfl⟩
            obtain ⟨w, hw, hnw, hf⟩ := hfirst_nonsub
            have hqsum : (q.takeUntil w hw).length + (q.dropUntil w hw).length = q.length := by
              rw [← Walk.length_append, Walk.take_spec q hw]
            rcases sub_walk_to_end (q.takeUntil w hw) hf hnw with ⟨hwc, _⟩ | ⟨hwl, hwlen⟩
            · exact (hu_not_q (hwc ▸ hw)).elim
            · have hqlen : q.length ≤ r - 1 := by
                have : q.length + 1 ≤ r := hlen; omega
              have hdrop0 : (q.dropUntil w hw).length = 0 := by rw [hs0] at hwlen; omega
              have hwy : y = w := (Walk.eq_of_length_eq_zero hdrop0).symm
              rw [hwy, hwl] at hty ⊢
              have htt : t ≠ t₀ := fun h ↦ by
                subst h; simp only [colClauseLit, rank, hAt₀, ↓reduceIte] at hty; omega
              exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htt, Finset.mem_univ t⟩, rfl⟩)
    have hcard : #(Sclq ∪ Slit) ≤ 6 := by
      by_cases h2 : φ[i₀.1].length = 2
      · have hc1 : #Sclq ≤ 5 := Finset.card_image_le.trans (by
          simp only [h2, true_and]
          exact le_of_eq (by decide : #(Finset.univ.filter fun m : Fin 7 ↦ m.1 < 4 ∨ m.1 = 4) = 5))
        have hc2 : #Slit ≤ 1 := Finset.card_image_le.trans
          (by simp [Finset.card_erase_of_mem, h2])
        exact (Finset.card_union_le _ _).trans (by omega)
      · have h3 : φ[i₀.1].length = 3 := by omega
        have hc1 : #Sclq ≤ 4 := Finset.card_image_le.trans (by
          simp only [h2, false_and, or_false]
          exact le_of_eq (by decide : #(Finset.univ.filter fun m : Fin 7 ↦ m.1 < 4) = 4))
        have hc2 : #Slit ≤ 2 := Finset.card_image_le.trans
          (by simp [Finset.card_erase_of_mem, h3])
        exact (Finset.card_union_le _ _).trans (by omega)
    calc (reachSet (colGraph r φ) σ.lt r (.clause i₀)).ncard
        ≤ #(Sclq ∪ Slit) := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ 6 := hcard
  | lit v₀ b₀ =>
    by_cases htrue : (A v₀.1 == b₀) = true
    · -- True literal (tier 1): reaches `lit v₀ (!b₀)`, its 2 clause vertices, and 3 clique vertices
      let I : Finset (Fin φ.length) := Finset.univ.filter fun i ↦ (v₀.1, b₀) ∈ φ[i.1]
      have hI_card : #I = 2 := by
        have hcnt : litClauseCount φ v₀.1 b₀ = 2 := hφ.2 v₀.1 (CNF.mem_distinctVars.mp v₀.2) b₀
        have heq : ∀ l : List (Clause ℕ),
            litClauseCount l v₀.1 b₀ =
              #(Finset.univ.filter fun i : Fin l.length ↦ (v₀.1, b₀) ∈ l[i.1]) := by
          intro l; induction l with
          | nil => rfl
          | cons c cs ih =>
            rw [Fin.univ_succ, Finset.filter_cons]
            change (c :: cs).countP (fun d ↦ decide ((v₀.1, b₀) ∈ d)) = _
            rw [List.countP_cons]
            change litClauseCount cs v₀.1 b₀ + (if decide ((v₀.1, b₀) ∈ c) then 1 else 0) = _
            rw [ih]
            by_cases hc : (v₀.1, b₀) ∈ c <;> simp [hc, Finset.filter_map, Nat.add_comm]
        exact (heq φ).symm.trans hcnt
      let Sclq : Finset (ColVert r φ) :=
        (Finset.univ.filter fun m : Fin 7 ↦ if b₀ then 1 ≤ m.1 ∧ m.1 ≤ 3 else 4 ≤ m.1).image
          ColVert.clique
      let S : Finset (ColVert r φ) := insert (.lit v₀ (!b₀)) (Sclq ∪ I.image ColVert.clause)
      have hsub : reachSet (colGraph r φ) σ.lt r (.lit v₀ b₀) ⊆ (S : Set _) := by
        rintro y ⟨p, hne, hp, _, hny, hint⟩
        have hty : 1 ≤ (rank y).1 := by
          have := htier_le (lt_of_le_of_ne (not_lt.mp hny) hne)
          simpa [rank, htrue] using this
        have hyn_sub : ¬ ∃ i' t' s', y = .sub i' t' s' := by
          rintro ⟨_, _, _, rfl⟩; simp [rank] at hty
        match p with
        | Walk.nil => exact (hne rfl).elim
        | Walk.cons (v := z) hadj q =>
          have ⟨hpq, hu_not_q⟩ := (Walk.cons_isPath_iff hadj q).mp hp
          by_cases hzy : z = y
          · subst hzy
            cases z with
            | clause _ => exact hadj.elim
            | sub _ _ _ => exact (hyn_sub ⟨_, _, _, rfl⟩).elim
            | lit v' b' =>
              have ⟨hv', hbc⟩ : v₀ = v' ∧ b₀ ≠ b' := hadj; subst hv'
              obtain rfl : b' = !b₀ := by cases b₀ <;> cases b' <;>
                [exact (hbc rfl).elim; rfl; rfl; exact (hbc rfl).elim]
              exact Finset.mem_insert_self _ _
            | clique m =>
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hadj⟩, rfl⟩))
          · have hzt : (rank z).1 ≤ 1 := by
              have := htier_le (hint z (List.mem_cons_of_mem _ q.start_mem_support)
                hadj.ne.symm hzy)
              simpa [rank, htrue] using this
            cases z with
            | clause _ => exact hadj.elim
            | clique _ => simp [rank] at hzt
            | lit v' b' =>
              have ⟨hv', hbc⟩ : v₀ = v' ∧ b₀ ≠ b' := hadj; subst hv'
              have hfalse' : (A v₀.1 == b') = false := by
                cases b₀ <;> cases b' <;> first | exact (hbc rfl).elim |
                  (cases hAv : A v₀.1 <;> simp [hAv] at htrue ⊢)
              simp [rank, hfalse'] at hzt
            | sub i t s =>
              have hlit_eq : φ[i.1][t.1] = (v₀.1, b₀) := hadj.2
              have hq_only_sub : ∀ x ∈ q.support, x ≠ y → ∃ i' t' s', x = .sub i' t' s' := by
                have hwalk' {a₀ y₀ : ColVert r φ} (w : (colGraph r φ).Walk a₀ y₀) :
                    ∀ (s' : Fin (r - 1)), a₀ = .sub i t s' →
                    w.IsPath → ColVert.lit v₀ b₀ ∉ w.support →
                    (∀ c ∈ w.support, c ≠ y₀ → (rank c).1 ≤ 1) →
                    ∀ c ∈ w.support, c ≠ y₀ → ∃ i' t' s'', c = .sub i' t' s'' := by
                  induction w with
                  | nil => rintro _ rfl _ _ _ _ hc hcy; exact (hcy (by simpa using hc)).elim
                  | @cons _ b y₁ hadj' w' ih =>
                    rintro s' rfl hpw hnu hrk c hc hcy
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · exact ⟨i, t, s', rfl⟩
                    · by_cases hby : b = y₁
                      · subst hby; cases w'.isPath_iff_nil.mp hpw.of_cons
                        exact (hcy (by simpa using hc')).elim
                      · cases b with
                        | clause _ =>
                          have := hrk _ (List.mem_cons_of_mem _ w'.start_mem_support) hby
                          simp [rank] at this
                        | clique _ =>
                          have := hrk _ (List.mem_cons_of_mem _ w'.start_mem_support) hby
                          simp [rank] at this
                        | lit v' b' =>
                          obtain ⟨_, heq⟩ : _ ∧ φ[i.1][t.1] = (v'.1, b') := hadj'
                          rw [hlit_eq] at heq
                          obtain rfl : v' = v₀ := Subtype.ext (congrArg Prod.fst heq).symm
                          obtain rfl : b' = b₀ := (congrArg Prod.snd heq).symm
                          exact (hnu (List.mem_cons_of_mem _ w'.start_mem_support)).elim
                        | sub i' t' s'' =>
                          obtain ⟨rfl, ht, _⟩ : i = i' ∧ t.1 = t'.1 ∧ _ := hadj'
                          obtain rfl : t = t' := Fin.ext ht
                          exact ih s'' rfl hpw.of_cons (fun h ↦ hnu (List.mem_cons_of_mem _ h))
                            (fun d hd ↦ hrk d (List.mem_cons_of_mem _ hd)) c hc' hcy
                exact hwalk' q s rfl hpq hu_not_q fun c hc hcy ↦ by
                  have := htier_le (hint c (List.mem_cons_of_mem _ hc)
                    (fun h ↦ hu_not_q (h ▸ hc)) hcy)
                  simpa [rank, htrue] using this
              rcases sub_walk_to_end q hq_only_sub hyn_sub with ⟨rfl, _⟩ | ⟨hyl, _⟩
              · have hvi : (v₀.1, b₀) ∈ φ[i.1] := by rw [← hlit_eq]; exact List.getElem_mem t.2
                exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, rfl⟩))
              · have hyu : y = .lit v₀ b₀ := by simp [hyl, colClauseLit, hlit_eq]
                exact (hne hyu.symm).elim
      have hclq_card : #Sclq ≤ 3 := Finset.card_image_le.trans (by cases b₀ <;> decide)
      calc (reachSet (colGraph r φ) σ.lt r (.lit v₀ b₀)).ncard
          ≤ #S := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
        _ ≤ 1 + (#Sclq + #I) := by
            rw [add_comm]
            refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        _ ≤ 6 := by omega
    · -- False literal (tier 3): reaches only `{clique 1, …, clique 6}`
      have hfalse_eq : (A v₀.1 == b₀) = false := Bool.eq_false_iff.mpr htrue
      let d : ColVert r φ → ℕ
        | .lit v _ => if v = v₀ then 0 else 2 * r
        | .sub i t s => if φ[i.1][t.1].1 = v₀.1 then r - (s.1 + 1) else r + (s.1 + 1)
        | .clause _ => r
        | .clique _ => 0
      have hd_step : ∀ {a b : ColVert r φ}, (colGraph r φ).Adj a b →
          (∀ m, a ≠ .clique m) → (∀ m, b ≠ .clique m) → d b ≤ d a + 1 := by
        intro a b hadj hna hnb
        cases a <;> cases b <;>
          first | exact (hna _ rfl).elim | exact (hnb _ rfl).elim |
            simp only [colGraph, colAdj] at hadj
        · rename_i _ i t _; obtain ⟨_, hs⟩ := hadj
          by_cases hc : φ[i.1][t.1].1 = v₀.1 <;> simp [d, hc, hs]; omega
        · rename_i v _ _ _; obtain ⟨rfl, _⟩ := hadj
          by_cases hc : v = v₀ <;> simp [d, hc]
        · obtain ⟨hs, heq⟩ := hadj; rename_i v _ i t s
          have hv : (φ[i.1][t.1].1 = v₀.1) = (v = v₀) :=
            propext (by rw [heq]; exact Subtype.ext_iff.symm)
          by_cases hc : v = v₀ <;> (simp [d, hc, hv]; omega)
        · rename_i i t _ _; obtain ⟨_, hs⟩ := hadj
          by_cases hc : φ[i.1][t.1].1 = v₀.1 <;> (simp [d, hc, hs]; omega)
        · obtain ⟨hs, heq⟩ := hadj; rename_i i t s v _
          have hv : (φ[i.1][t.1].1 = v₀.1) = (v = v₀) :=
            propext (by rw [heq]; exact Subtype.ext_iff.symm)
          by_cases hc : v = v₀ <;> simp [d, hc, hv]; omega
        · rename_i i t₁ s₁ i' t₂ s₂; obtain ⟨rfl, ht, _⟩ := hadj
          obtain rfl : t₁ = t₂ := Fin.ext ht; have := s₁.2; have := s₂.2
          by_cases hc : φ[i.1][t₁.1].1 = v₀.1 <;> simp [d, hc] <;> omega
      have hd_walk : ∀ {a b : ColVert r φ} (w : (colGraph r φ).Walk a b),
          (∀ x ∈ w.support, ∀ m, x ≠ .clique m) → d b ≤ d a + w.length := by
        intro a b w
        induction w with
        | nil => intro _; simp
        | @cons a' b' _ hadj w' ih =>
          intro hnc
          have h1 := hd_step hadj (hnc a' (List.mem_cons_self ..))
            (hnc b' (List.mem_cons_of_mem _ w'.start_mem_support))
          have h2 := ih fun x hx ↦ hnc x (List.mem_cons_of_mem _ hx)
          simp; omega
      let S : Finset (ColVert r φ) := (Finset.univ.erase (0 : Fin 7)).image ColVert.clique
      have hsub : reachSet (colGraph r φ) σ.lt r (.lit v₀ b₀) ⊆ (S : Set _) := by
        rintro y ⟨p, hne, hp_f, hlen, hny, hint⟩
        have huy : σ.lt (.lit v₀ b₀) y := lt_of_le_of_ne (not_lt.mp hny) hne
        have hty : 3 ≤ (rank y).1 := by simpa [rank, hfalse_eq] using htier_le huy
        have hint_noclq : ∀ x ∈ p.support, x ≠ y → ∀ m, x ≠ .clique m := by
          intro x hx hxy m hxm
          by_cases hxu : x = .lit v₀ b₀
          · cases hxu.symm.trans hxm
          · have := htier_le (hint x hx hxu hxy)
            rw [hxm] at this; simp [rank, hfalse_eq] at this
        cases y with
        | sub _ _ _ => simp [rank] at hty
        | clause _ => simp [rank] at hty
        | lit w c =>
          have hnc : ∀ x ∈ p.support, ∀ m, x ≠ .clique m := fun x hx m hxm ↦
            if hxy : x = .lit w c then by cases hxy.symm.trans hxm else hint_noclq x hx hxy m hxm
          have hdw := hd_walk p hnc
          have hwv : w = v₀ := by
            by_contra hnw; simp [d, hnw] at hdw; omega
          subst hwv
          have hc : c = !b₀ := by cases b₀ <;> cases c <;> first | exact (hne rfl).elim | rfl
          subst hc
          have ht_c : (A w.1 == !b₀) = true := by
            cases b₀ <;> cases hAw : A w.1 <;> simp [hAw] at hfalse_eq ⊢
          simp [rank, ht_c] at hty
        | clique m =>
          refine Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨fun hm0 ↦ ?_, Finset.mem_univ m⟩,
            rfl⟩
          subst hm0
          have hpos : 1 ≤ p.length :=
            Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
          let prev := p.getVert (p.length - 1)
          have hadj_last : (colGraph r φ).Adj prev (.clique 0) := by
            have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
            rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
          have hps : prev ∈ p.support := p.getVert_mem_support (p.length - 1)
          have hp_ne0 : prev ≠ .clique 0 := (colGraph r φ).ne_of_adj hadj_last
          have hp_cl : ∃ i, prev = .clause i := by
            cases hpv : prev with
            | clause i => exact ⟨i, rfl⟩
            | sub _ _ _ => rw [hpv] at hadj_last; exact hadj_last.elim
            | lit _ b => rw [hpv] at hadj_last; cases b <;> simp [colGraph, colAdj] at hadj_last
            | clique m' => exact (hint_noclq prev hps hp_ne0 m' hpv).elim
          obtain ⟨i, hpi⟩ := hp_cl
          let q := p.takeUntil prev hps
          have hq_sum : q.length + (p.dropUntil prev hps).length = p.length := by
            rw [← Walk.length_append, Walk.take_spec p hps]
          have hdrop_pos : 1 ≤ (p.dropUntil prev hps).length :=
            Nat.pos_of_ne_zero fun h0 ↦ hp_ne0 (Walk.eq_of_length_eq_zero h0)
          have hnc' : ∀ x ∈ q.support, ∀ m', x ≠ .clique m' := by
            intro x hx m' hxm
            by_cases hx0 : x = .clique 0
            · subst hx0
              have hnd := hp_f.support_nodup
              rw [← p.take_spec hps, Walk.support_append, List.nodup_append] at hnd
              have htail : ∀ {a : ColVert r φ} (r₀ : (colGraph r φ).Walk a (.clique 0)),
                  a ≠ .clique 0 → ColVert.clique 0 ∈ r₀.support.tail := by
                intro a r₀ han
                cases r₀ with
                | nil => exact (han rfl).elim
                | cons _ r' => exact r'.end_mem_support
              exact hnd.2.2 _ hx _ (htail (p.dropUntil prev hps) hp_ne0) rfl
            · exact hint_noclq x (p.support_takeUntil_subset_support hps hx) hx0 m' hxm
          have hdq : d prev ≤ d (.lit v₀ b₀) + q.length := hd_walk q hnc'
          have hdp : d prev = r := by rw [hpi]
          have hd0 : d (.lit v₀ b₀) = 0 := by simp [d]
          omega
      calc (reachSet (colGraph r φ) σ.lt r (.lit v₀ b₀)).ncard
          ≤ #S := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub S.finite_toSet
        _ ≤ 6 := Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])

/-! ### Lemma 3.15: `col_r(G(φ)) ≤ 6` implies `φ` satisfiable -/

/-- **Lemma 3.15 (`lem:col-sat`, `sections/strong_hardness.tex:75-78`)**: for every `r ≥ 2` and
`2C-3SAT` instance `φ`, if `col_r(G(φ)) ≤ 6` then `φ` is satisfiable. -/
theorem col_le_six_imp_sat {r : ℕ} (hr : 2 ≤ r) {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ)
    (hcol : col (colGraph r φ) r ≤ 6) : φ.Satisfiable := by
  classical
  obtain ⟨σ, hσ⟩ := strongColoringNumber_le_iff_exists_linearOrder.mp hcol
  let _ : LinearOrder (ColVert r φ) := σ
  have hreach_le (x : ColVert r φ) : (reachSet (colGraph r φ) σ.lt r x).ncard ≤ 6 :=
    prefixCol_le_iff.mp hσ x
  let A : ℕ → Bool := fun v ↦
    if hv : v ∈ φ.distinctVars then
      decide (σ.lt (.lit ⟨v, hv⟩ true) (.lit ⟨v, hv⟩ false))
    else false
  refine ⟨A, (CNF.eval_eq_true_iff A φ).mpr fun c hc ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  let i : Fin φ.length := ⟨idx, hidx⟩
  obtain ⟨h2_le, h3_le, hnd_vars⟩ := hφ.1 φ[i.1] (List.getElem_mem i.2)
  by_contra hunsat
  have hvars_inj {t₁ t₂ : Fin φ[i.1].length} (h : φ[i.1][t₁.1].1 = φ[i.1][t₂.1].1) : t₁ = t₂ := by
    have hinj := List.nodup_iff_injective_get.mp hnd_vars
    exact Fin.ext (Fin.mk.inj (@hinj ⟨t₁.1, by simp⟩ ⟨t₂.1, by simp⟩ (by simpa using h)))
  have hneg_lt (t : Fin φ[i.1].length) :
      σ.lt (.lit ⟨φ[i.1][t.1].1, col_mem_dvars⟩ (!φ[i.1][t.1].2))
        (.lit ⟨φ[i.1][t.1].1, col_mem_dvars⟩ φ[i.1][t.1].2) := by
    let v : {v // v ∈ φ.distinctVars} := ⟨φ[i.1][t.1].1, col_mem_dvars⟩
    have hneA : A v.1 ≠ φ[i.1][t.1].2 := fun heq ↦ hunsat <|
      (Clause.eval_eq_true_iff A φ[i.1]).mpr ⟨φ[i.1][t.1], List.getElem_mem t.2, by simp [v, heq]⟩
    simp only [A, v.2, ↓reduceDIte] at hneA
    cases hb : φ[i.1][t.1].2
    · rw [hb] at hneA; by_contra h; exact hneA (decide_eq_false h)
    · rw [hb] at hneA
      exact lt_of_le_of_ne (not_lt.mp fun h ↦ hneA (decide_eq_true h)) (by simp)
  -- `σ`-earliest clause literal `z = .lit v₀ b₀` and `σ`-earliest clique vertex `w₀ = .clique m₀`
  have ⟨t₀, hz_le⟩ : ∃ t₀ : Fin φ[i.1].length,
      ∀ t : Fin φ[i.1].length, σ.le (colClauseLit r i t₀) (colClauseLit r i t) := by
    let Lset : Finset (ColVert r φ) := Finset.univ.image (colClauseLit r i)
    have hne : Lset.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
    obtain ⟨t₀, -, ht₀⟩ := Finset.mem_image.mp (@Finset.min'_mem _ σ Lset hne)
    exact ⟨t₀, fun t ↦ ht₀.symm ▸
      @Finset.min'_le _ σ Lset _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩
  have ⟨m₀, hw₀_le⟩ : ∃ m₀ : Fin 7, ∀ m : Fin 7, σ.le (.clique m₀) (.clique m) := by
    let Wset : Finset (ColVert r φ) := Finset.univ.image ColVert.clique
    have hne : Wset.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    obtain ⟨m₀, -, hm₀⟩ := Finset.mem_image.mp (@Finset.min'_mem _ σ Wset hne)
    exact ⟨m₀, fun m ↦ hm₀.symm ▸
      @Finset.min'_le _ σ Wset _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))⟩
  let v₀ : {v // v ∈ φ.distinctVars} := ⟨φ[i.1][t₀.1].1, col_mem_dvars⟩
  let b₀ : Bool := φ[i.1][t₀.1].2
  let z : ColVert r φ := .lit v₀ b₀
  have hz_eq : colClauseLit r i t₀ = z := rfl
  have hz_lit : z = .lit v₀ b₀ := rfl
  let z' : ColVert r φ := .lit v₀ (!b₀)
  have hz'_lt_z : σ.lt z' z := hneg_lt t₀
  let w₀ : ColVert r φ := .clique m₀
  have hw₀_eq : w₀ = .clique m₀ := rfl
  have h2step {x m y : ColVert r φ} (hxy : σ.lt x y) (h1 : (colGraph r φ).Adj x m)
      (h2 : (colGraph r φ).Adj m y) (hmx : σ.lt m x) : y ∈ reachSet (colGraph r φ) σ.lt r x :=
    mem_prefixReachSet_of_walk hxy.ne (not_lt_of_gt hxy)
      (Walk.cons h1 (Walk.cons h2 Walk.nil)) (by simpa using hr) fun a ha hax hay ↦ by
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact (hax rfl).elim
        · rcases List.mem_cons.mp ha1 with rfl | ha2
          · exact hmx
          · exact (hay (List.mem_singleton.mp ha2)).elim
  -- Case split on the `σ`-minimum of `{w₀, .clause i, z}`
  by_cases hw_min : σ.lt w₀ (.clause i) ∧ σ.lt w₀ z
  · -- Case 1: `w₀ < u_i, z` gives `|R_r(w₀)| ≥ 7`
    obtain ⟨hw_u, hw_z⟩ := hw_min
    have hex_extra : ∃ e ∈ reachSet (colGraph r φ) σ.lt r w₀, ∀ m, e ≠ .clique m := by
      by_cases hm4 : m₀.1 < 4
      · exact ⟨.clause i, mem_prefixReachSet_of_adj (by omega)
          (by rw [hw₀_eq]; exact Or.inl hm4) (IsPrefixOrder.asym hw_u), fun _ h ↦ by cases h⟩
      · have hge4 : 4 ≤ m₀.1 := by omega
        cases hb₀ : b₀
        · exact ⟨z, mem_prefixReachSet_of_adj (by omega)
            (by rw [hw₀_eq, hz_lit, hb₀]; exact hge4) (IsPrefixOrder.asym hw_z),
            fun _ h ↦ by rw [hz_lit] at h; cases h⟩
        · have hz'f : z' = .lit v₀ false := by simp only [z', hb₀, Bool.not_true]
          have hadj' : (colGraph r φ).Adj w₀ z' := by rw [hw₀_eq, hz'f]; exact hge4
          rcases @lt_trichotomy _ σ w₀ z' with hw_z' | heq | hz'_w
          · exact ⟨z', mem_prefixReachSet_of_adj (by omega) hadj' (IsPrefixOrder.asym hw_z'),
              fun _ h ↦ by rw [hz'f] at h; cases h⟩
          · rw [hw₀_eq, hz'f] at heq; cases heq
          · exact ⟨z, h2step hw_z hadj' (by rw [hz'f, hz_lit, hb₀]; exact ⟨rfl, by decide⟩) hz'_w,
              fun _ h ↦ by rw [hz_lit] at h; cases h⟩
    obtain ⟨e, heR, he_nc⟩ := hex_extra
    let S : Finset (ColVert r φ) := insert e ((Finset.univ.erase m₀).image ColVert.clique)
    have he_not : e ∉ (Finset.univ.erase m₀).image ColVert.clique := by
      rintro h; obtain ⟨m, -, hm⟩ := Finset.mem_image.mp h; exact he_nc m hm.symm
    have hsub : (S : Set _) ⊆ reachSet (colGraph r φ) σ.lt r w₀ := fun y hy ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · exact heR
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy'
        have hne : m₀ ≠ m := (Finset.mem_erase.mp hm).1.symm
        have hlt : σ.lt w₀ (.clique m) :=
          lt_of_le_of_ne (hw₀_le m) fun h ↦ hne (by rw [hw₀_eq] at h; cases h; rfl)
        exact mem_prefixReachSet_of_adj (by omega) (by rw [hw₀_eq]; exact hne)
          (IsPrefixOrder.asym hlt)
    have h7 : 7 ≤ (reachSet (colGraph r φ) σ.lt r w₀).ncard := by
      calc 7 = #S := by
            rw [Finset.card_insert_of_notMem he_not,
              Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
            simp [Finset.card_erase_of_mem]
        _ ≤ _ := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact absurd (h7.trans (hreach_le w₀)) (by omega)
  · by_cases hu_min : σ.lt (.clause i) z ∧ σ.lt (.clause i) w₀
    · -- Case 2: `u_i < z, w₀` gives `|R_r(u_i)| ≥ 7`
      obtain ⟨hu_z, hu_w⟩ := hu_min
      have hex_t (t : Fin φ[i.1].length) :
          ∃ y ∈ reachSet (colGraph r φ) σ.lt r (.clause i),
            y = colClauseLit r i t ∨ ∃ s : Fin (r - 1), y = .sub i t s := by
        obtain ⟨hp, hlen, hsup⟩ := colSubdivWalk_props hr i t
        obtain ⟨y, hy, hyne, hyR⟩ := walk_first_mem_reachSet (r := r) σ (colSubdivWalk hr i t) hp
          hlen.le (lt_of_lt_of_le hu_z (hz_le t))
        rcases hsup y hy with rfl | hl | hs
        · exact (hyne rfl).elim
        · exact ⟨y, hyR, Or.inl hl⟩
        · exact ⟨y, hyR, Or.inr hs⟩
      let pick (t : Fin φ[i.1].length) : ColVert r φ := (hex_t t).choose
      have hpick_inj : Function.Injective pick := fun t₁ t₂ h ↦ by
        rcases (hex_t t₁).choose_spec.2 with h1 | ⟨s₁, h1⟩ <;>
          rcases (hex_t t₂).choose_spec.2 with h2 | ⟨s₂, h2⟩ <;>
          rw [show pick t₁ = _ from h1, show pick t₂ = _ from h2] at h
        · simp only [colClauseLit, ColVert.lit.injEq, Subtype.mk.injEq] at h; exact hvars_inj h.1
        · cases h
        · cases h
        · cases h; rfl
      let Cset : Finset (ColVert r φ) :=
        (Finset.univ.filter fun m : Fin 7 ↦ m.1 < 4 ∨ φ[i.1].length = 2 ∧ m.1 = 4).image .clique
      let Pset : Finset (ColVert r φ) := Finset.univ.image pick
      have hdisj : Disjoint Pset Cset := Finset.disjoint_left.mpr fun x hxP hxC ↦ by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hxP
        obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hxC
        rcases (hex_t t).choose_spec.2 with h1 | ⟨s, h1⟩ <;>
          (rw [show pick t = _ from h1] at hm; cases hm)
      have hsub : ((Pset ∪ Cset : Finset _) : Set _) ⊆
          reachSet (colGraph r φ) σ.lt r (.clause i) := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hxP | hxC
        · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hxP; exact (hex_t t).choose_spec.1
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hxC
          exact mem_prefixReachSet_of_adj (by omega) (Finset.mem_filter.mp hm).2
            (not_lt_of_gt (lt_of_lt_of_le hu_w (hw₀_le m)))
      have hcard7 : #(Pset ∪ Cset) = 7 := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hpick_inj,
          Finset.card_fin, Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
        by_cases h2 : φ[i.1].length = 2
        · simp only [h2, true_and]
          exact show 2 + #(Finset.univ.filter fun m : Fin 7 ↦ m.1 < 4 ∨ m.1 = 4) = 7 by decide
        · have h3 : φ[i.1].length = 3 := by omega
          simp only [h3]
          exact show 3 + #(Finset.univ.filter fun m : Fin 7 ↦ m.1 < 4 ∨ 3 = 2 ∧ m.1 = 4) = 7 by
            decide
      have h7 : 7 ≤ (reachSet (colGraph r φ) σ.lt r (.clause i)).ncard := by
        rw [← hcard7, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact absurd (h7.trans (hreach_le (.clause i))) (by omega)
    · -- Case 3: `z < u_i, w₀` gives `|R_r(z)| ≥ 7` (`{w_2, …, w_7}` plus first exit toward `u_i`)
      have hne_wu : w₀ ≠ .clause i := by rw [hw₀_eq]; simp
      have hne_wz : w₀ ≠ z := by rw [hw₀_eq, hz_lit]; simp
      have hne_uz : ColVert.clause i ≠ z := by rw [hz_lit]; simp
      have hz_u : σ.lt z (.clause i) := by
        by_contra h
        have huz : σ.lt (.clause i) z := lt_of_le_of_ne (not_lt.mp h) hne_uz
        have hwu : σ.lt w₀ (.clause i) :=
          lt_of_le_of_ne (not_lt.mp fun huw ↦ hu_min ⟨huz, huw⟩) hne_wu
        exact hw_min ⟨hwu, hwu.trans huz⟩
      have hz_w : σ.lt z w₀ := by
        by_contra h; have hwz := lt_of_le_of_ne (not_lt.mp h) hne_wz
        exact hw_min ⟨hwz.trans hz_u, hwz⟩
      obtain ⟨hp, hlen, hsup⟩ := colSubdivWalk_props hr i t₀
      let q := (colSubdivWalk hr i t₀).reverse
      obtain ⟨e, he, _, heR⟩ := walk_first_mem_reachSet (r := r) σ (q.copy hz_eq rfl)
        (by rw [Walk.isPath_copy]; exact hp.reverse) (by simp [q, hlen]) hz_u
      have he_nc (m : Fin 7) (hem : e = .clique m) : False := by
        have he' : e ∈ (colSubdivWalk hr i t₀).support := by
          simpa [q, Walk.support_copy, Walk.support_reverse] using he
        rcases hsup e he' with h | h | ⟨_, h⟩ <;> (rw [hem] at h; cases h)
      let C6 : Finset (ColVert r φ) := (Finset.univ.erase (0 : Fin 7)).image ColVert.clique
      have he_not : e ∉ C6 := fun hm ↦ by
        obtain ⟨m, -, h⟩ := Finset.mem_image.mp hm; exact he_nc m h.symm
      have hsub : ((insert e C6 : Finset _) : Set _) ⊆ reachSet (colGraph r φ) σ.lt r z :=
        fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact heR
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy'
          have hm_pos : 1 ≤ m.1 :=
            Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h0)
          have hlt_m : σ.lt z (.clique m) := lt_of_lt_of_le hz_w (hw₀_le m)
          have hadj_zz' : (colGraph r φ).Adj z z' := by
            rw [hz_lit]; exact ⟨rfl, by cases b₀ <;> decide⟩
          by_cases hm3 : m.1 ≤ 3
          · cases hb₀ : b₀
            · exact h2step hlt_m hadj_zz' (by simp [z', hb₀, colGraph, colAdj, hm_pos, hm3])
                hz'_lt_z
            · exact mem_prefixReachSet_of_adj (by omega)
                (by rw [hz_lit, hb₀]; exact ⟨hm_pos, hm3⟩) (not_lt_of_gt hlt_m)
          · have hm4 : 4 ≤ m.1 := by omega
            cases hb₀ : b₀
            · exact mem_prefixReachSet_of_adj (by omega) (by rw [hz_lit, hb₀]; exact hm4)
                (not_lt_of_gt hlt_m)
            · exact h2step hlt_m hadj_zz' (by simp [z', hb₀, colGraph, colAdj, hm4]) hz'_lt_z
      have h7 : 7 ≤ (reachSet (colGraph r φ) σ.lt r z).ncard := by
        calc 7 = #(insert e C6) := by
              rw [Finset.card_insert_of_notMem he_not,
                Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
              simp [Finset.card_erase_of_mem]
          _ ≤ _ := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      exact absurd (h7.trans (hreach_le z)) (by omega)

/-- Exact equivalence combining Lemmas 3.14 and 3.15 (`r ≥ 2`). -/
theorem col_le_six_iff_sat {r : ℕ} (hr : 2 ≤ r) {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ) :
    col (colGraph r φ) r ≤ 6 ↔ φ.Satisfiable :=
  ⟨col_le_six_imp_sat hr hφ, sat_imp_col_le_six hr hφ⟩

/-! ### Polynomial-time encoded reduction `toStrongRGraph` (`r ≥ 2`) -/

private def isTwoClause3BoolS (φ : CNF ℕ) : Bool :=
  (φ.all fun c ↦
    (decide (c.length = 2) || decide (c.length = 3)) &&
      c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)) &&
    φ.distinctVars.all fun v ↦
      decide ((φ.countP fun c ↦ c.any fun l ↦ decide (l = (v, true))) = 2) &&
      decide ((φ.countP fun c ↦ c.any fun l ↦ decide (l = (v, false))) = 2)

private lemma isTwoClause3BoolS_iff (φ : CNF ℕ) :
    isTwoClause3BoolS φ = true ↔ IsTwoClause3SAT φ := by
  have hnd (c : Clause ℕ) :
      (c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)) = true ↔
        (c.map Prod.fst).Nodup := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun h ↦ List.nodup_iff_injective_getElem.mpr fun a b hab ↦ ?_, fun hnd e he ↦ ?_⟩
    · have ha : a.1 < c.length := by simpa using a.2
      have hb : b.1 < c.length := by simpa using b.2
      have ea := h (c[a.1], a.1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ha]))
      have eb := h (c[b.1], b.1) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hb]))
      have heq : c[a.1].1 = c[b.1].1 := by simpa using hab
      rw [heq] at ea; exact Fin.ext (ea.symm.trans eb)
    · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
      rw [← heq]
      have hlt' : e.2 < (c.map Prod.fst).length := by simpa using hlt
      simpa using hnd.idxOf_getElem e.2 hlt'
  have hcnt (v : ℕ) (b : Bool) :
      (φ.countP fun c ↦ c.any fun x ↦ decide (x = (v, b))) = litClauseCount φ v b :=
    List.countP_congr fun _ _ ↦ by simp
  simp only [isTwoClause3BoolS, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, hnd, hcnt, CNF.mem_distinctVars]
  exact and_congr (forall₂_congr fun _ _ ↦ ⟨fun ⟨h, hn⟩ ↦ ⟨by omega, by omega, hn⟩,
      fun ⟨h2, h3, hn⟩ ↦ ⟨by omega, hn⟩⟩)
    (forall₂_congr fun _ _ ↦ ⟨fun ⟨ht, hf⟩ b ↦ by cases b <;> assumption,
      fun h ↦ ⟨h true, h false⟩⟩)

private def encSRClause (i : ℕ) : ℕ := 4 * i
private def encSRLit (v : ℕ) (b : Bool) : ℕ := 4 * (2 * v + b.toNat) + 1
private def encSRSub (r i t s : ℕ) : ℕ := 4 * ((i * 3 + t) * (r - 1) + s) + 2
private def encSRClique (m : ℕ) : ℕ := 4 * m + 3

private def buildStrongRGraph (r : ℕ) (φ : CNF ℕ) : Graph where
  vertices :=
    ((List.range φ.length).map encSRClause) ++
    (φ.distinctVars.flatMap fun v ↦ [encSRLit v false, encSRLit v true]) ++
    (φ.zipIdx.flatMap fun ci ↦
      (List.range ci.1.length).flatMap fun t ↦
        (List.range (r - 1)).map fun s ↦ encSRSub r ci.2 t s) ++
    ((List.range 7).map encSRClique)
  edges :=
    (φ.distinctVars.map fun v ↦ (encSRLit v false, encSRLit v true)) ++
    (φ.zipIdx.flatMap fun ci ↦
      ci.1.zipIdx.flatMap fun lt ↦
        [(encSRClause ci.2, encSRSub r ci.2 lt.2 0),
         (encSRSub r ci.2 lt.2 (r - 2), encSRLit lt.1.1 lt.1.2)] ++
        (List.range (r - 2)).map fun s ↦
          (encSRSub r ci.2 lt.2 s, encSRSub r ci.2 lt.2 (s + 1))) ++
    ((List.range 7).flatMap fun m₁ ↦
      (List.range 7).map fun m₂ ↦ (encSRClique m₁, encSRClique m₂)) ++
    (φ.zipIdx.flatMap fun ci ↦
      ((List.range 4).map fun m ↦ (encSRClause ci.2, encSRClique m)) ++
      if ci.1.length == 2 then [(encSRClause ci.2, encSRClique 4)] else []) ++
    (φ.distinctVars.flatMap fun v ↦
      [1, 2, 3].map (fun m ↦ (encSRLit v true, encSRClique m)) ++
      [4, 5, 6].map (fun m ↦ (encSRLit v false, encSRClique m)))

/-- Total polynomial-time graph construction reducing `2C-3SAT` to `r-Orderable` at `k = 6`
(`r ≥ 2`), returning `G(φ)` from Definition 3.13 on valid `2C-3SAT` inputs and `K_8` on malformed
inputs. -/
def toStrongRGraph (r : ℕ) (φ : CNF ℕ) : Graph :=
  if isTwoClause3BoolS φ then buildStrongRGraph r φ else completeGraphEncoded 8

private lemma computableInPolyTime_isTwoClause3BoolS :
    ComputableInPolyTime isTwoClause3BoolS encCNF encBool := by
  have hcl_ok : ComputableInPolyTime
      (fun c : Clause ℕ ↦
        (decide (c.length = 2) || decide (c.length = 3)) &&
          (c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2)))
      (encList (encPair encNat encBool)) encBool := by
    have hcl_len : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length)
        (encList (encPair encNat encBool)) encNat :=
      unary_to_binary.comp (length_list (encPair encNat encBool))
    have hnd : ComputableInPolyTime
        (fun c : Clause ℕ ↦ c.zipIdx.all fun e ↦ decide ((c.map Prod.fst).idxOf e.1.1 = e.2))
        (encList (encPair encNat encBool)) encBool := by fun_prop
    exact bool_and' (bool_or' (decide_eq' hcl_len (const 2)) (decide_eq' hcl_len (const 3))) hnd
  have hcnt (b : Bool) : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ ↦ q.1.countP fun c ↦ c.any fun l ↦ decide (l = (q.2, b)))
      (encPair encCNF encNat) encNat :=
    unary_to_binary.comp (countPWithInput (fst _ _) (anyWithInput (snd _ _) (by fun_prop)))
  have hvars_ok : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.all fun v ↦
        decide ((φ.countP fun c ↦ c.any fun x ↦ decide (x = (v, true))) = 2) &&
        decide ((φ.countP fun c ↦ c.any fun x ↦ decide (x = (v, false))) = 2))
      encCNF encBool :=
    allWithInput (CNF.computableInPolyTime_distinctVars encNat)
      (bool_and' (decide_eq' (hcnt true) (const 2)) (decide_eq' (hcnt false) (const 2)))
  exact bool_and' (allWithInput id' (hcl_ok.comp (snd _ _))) hvars_ok

private lemma poly_encSRClause : ComputableInPolyTime encSRClause encUnary encNat :=
  binary_mul' (const 4) unary_to_binary

private lemma poly_encSRLit (b : Bool) :
    ComputableInPolyTime (fun v : ℕ ↦ encSRLit v b) encNat encNat :=
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' (const 2) id') (const b.toNat)))
    (const 1)

private lemma poly_encSRSub (r s : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ encSRSub r p.1 p.2 s)
      (encPair encUnary encUnary) encNat :=
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul'
    (binary_add' (binary_mul' (unary_to_binary.comp (fst _ _)) (const 3))
      (unary_to_binary.comp (snd _ _))) (const (r - 1))) (const s))) (const 2)

private lemma poly_encSRSub_all (r : ℕ) :
    ComputableInPolyTime (fun q : ((Clause ℕ × ℕ) × ℕ) × ℕ ↦ encSRSub r q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList (encPair encNat encBool)) encUnary) encUnary) encUnary)
      encNat :=
  let hi := unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  let ht := unary_to_binary.comp ((snd _ _).comp (fst _ _))
  let hs := unary_to_binary.comp (snd _ _)
  binary_add' (binary_mul' (const 4) (binary_add' (binary_mul'
    (binary_add' (binary_mul' hi (const 3)) ht) (const (r - 1))) hs)) (const 2)

private lemma poly_buildStrongRGraph_verts (r : ℕ) :
    ComputableInPolyTime (fun φ ↦ (buildStrongRGraph r φ).vertices) encCNF (encList encNat) := by
  let encL := encPair encNat encBool
  have hv1 : ComputableInPolyTime (fun φ : CNF ℕ ↦ (List.range φ.length).map encSRClause)
      encCNF (encList encNat) :=
    mapWithInput (range.comp (length_list (encList encL))) (poly_encSRClause.comp (snd _ _))
  have hv2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap fun v ↦ [encSRLit v false, encSRLit v true])
      encCNF (encList encNat) :=
    flatMapWithInput (CNF.computableInPolyTime_distinctVars encNat)
      ((cons' (poly_encSRLit false) (cons' (poly_encSRLit true) (const []))).comp (snd _ _))
  have hv3_ci : ComputableInPolyTime
      (fun ci : Clause ℕ × ℕ ↦ (List.range ci.1.length).flatMap fun t ↦
        (List.range (r - 1)).map fun s ↦ encSRSub r ci.2 t s)
      (encPair (encList encL) encUnary) (encList encNat) :=
    flatMapWithInput (range.comp ((length_list encL).comp (fst _ _)))
      (mapWithInput (range.comp (const (r - 1))) (poly_encSRSub_all r))
  have hv3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦ (List.range ci.1.length).flatMap fun t ↦
        (List.range (r - 1)).map fun s ↦ encSRSub r ci.2 t s)
      encCNF (encList encNat) := flatMapWithInput (zipIdx (encList encL)) (hv3_ci.comp (snd _ _))
  have hv4 : ComputableInPolyTime (fun _ : CNF ℕ ↦ (List.range 7).map encSRClique)
      encCNF (encList encNat) := const ((List.range 7).map encSRClique)
  exact ((hv1.listAppend' hv2).listAppend' hv3).listAppend' hv4

/-- Polynomial-time computability of `toStrongRGraph r` for every fixed `r : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_toStrongRGraph (r : ℕ) :
    ComputableInPolyTime (toStrongRGraph r) encCNF encGraph := by
  let encL := encPair encNat encBool
  let encCI := encPair (encList encL) encUnary
  let encE := encPair encNat encNat
  have hlit_dyn : ComputableInPolyTime (fun l : Literal ℕ ↦ encSRLit l.1 l.2) encL encNat :=
    ((snd encNat encBool).ite ((poly_encSRLit true).comp (fst encNat encBool))
      ((poly_encSRLit false).comp (fst encNat encBool))).of_enc_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  have hci_is2 : ComputableInPolyTime (fun ci : Clause ℕ × ℕ ↦ ci.1.length == 2) encCI encBool :=
    (unary_beq (length_list encL) (const 2)).comp (fst _ _)
  have he1 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.map fun v ↦ (encSRLit v false, encSRLit v true))
      encCNF (encList encE) :=
    mapWithInput (CNF.computableInPolyTime_distinctVars encNat)
      ((prod (poly_encSRLit false) (poly_encSRLit true)).comp (snd _ _))
  have he2_ci : ComputableInPolyTime
      (fun ci : Clause ℕ × ℕ ↦ ci.1.zipIdx.flatMap fun lt ↦
        [(encSRClause ci.2, encSRSub r ci.2 lt.2 0),
         (encSRSub r ci.2 lt.2 (r - 2), encSRLit lt.1.1 lt.1.2)] ++
        (List.range (r - 2)).map fun s ↦
          (encSRSub r ci.2 lt.2 s, encSRSub r ci.2 lt.2 (s + 1)))
      encCI (encList encE) := by
    let encP := encPair encCI (encPair encL encUnary)
    have hci2 : ComputableInPolyTime (fun p : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ p.1.2)
        encP encUnary := (snd _ _).comp (fst _ _)
    have hlt1 : ComputableInPolyTime (fun p : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ p.2.1)
        encP encL := (fst _ _).comp (snd _ _)
    have hlt2 : ComputableInPolyTime (fun p : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ p.2.2)
        encP encUnary := (snd _ _).comp (snd _ _)
    have hpair := prod hci2 hlt2
    have hhead := cons' (prod (poly_encSRClause.comp hci2) ((poly_encSRSub r 0).comp hpair))
      (cons' (prod ((poly_encSRSub r (r - 2)).comp hpair) (hlit_dyn.comp hlt1)) (const []))
    have hs1 := unary_to_binary.comp (snd encP encUnary)
    have hsub_dyn (d : ℕ) : ComputableInPolyTime
        (fun q : ((Clause ℕ × ℕ) × (Literal ℕ × ℕ)) × ℕ ↦ encSRSub r q.1.1.2 q.1.2.2 (q.2 + d))
        (encPair encP encUnary) encNat :=
      binary_add' (binary_mul' (const 4) (binary_add' (binary_mul'
        (binary_add' (binary_mul' (unary_to_binary.comp (hci2.comp (fst _ _))) (const 3))
          (unary_to_binary.comp (hlt2.comp (fst _ _)))) (const (r - 1)))
        (binary_add' hs1 (const d)))) (const 2)
    have htail : ComputableInPolyTime
        (fun p : (Clause ℕ × ℕ) × (Literal ℕ × ℕ) ↦ (List.range (r - 2)).map fun s ↦
          (encSRSub r p.1.2 p.2.2 s, encSRSub r p.1.2 p.2.2 (s + 1))) encP (encList encE) :=
      mapWithInput (range.comp (const (r - 2)))
        (prod ((hsub_dyn 0).of_enc_eq fun _ ↦ rfl) (hsub_dyn 1))
    exact flatMapWithInput ((zipIdx encL).comp (fst _ _)) (hhead.listAppend' htail)
  have he2 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦ ci.1.zipIdx.flatMap fun lt ↦
        [(encSRClause ci.2, encSRSub r ci.2 lt.2 0),
         (encSRSub r ci.2 lt.2 (r - 2), encSRLit lt.1.1 lt.1.2)] ++
        (List.range (r - 2)).map fun s ↦
          (encSRSub r ci.2 lt.2 s, encSRSub r ci.2 lt.2 (s + 1))) encCNF (encList encE) :=
    flatMapWithInput (zipIdx (encList encL)) (he2_ci.comp (snd _ _))
  have he3 : ComputableInPolyTime
      (fun _ : CNF ℕ ↦ (List.range 7).flatMap fun m₁ ↦
        (List.range 7).map fun m₂ ↦ (encSRClique m₁, encSRClique m₂))
      encCNF (encList encE) := const _
  have he4_ci : ComputableInPolyTime
      (fun ci : Clause ℕ × ℕ ↦
        ((List.range 4).map fun m ↦ (encSRClause ci.2, encSRClique m)) ++
        if ci.1.length == 2 then [(encSRClause ci.2, encSRClique 4)] else [])
      encCI (encList encE) :=
    (mapConst (List.range 4) fun m _ ↦
      prod (poly_encSRClause.comp (snd _ _)) (const (encSRClique m))).listAppend'
      (hci_is2.ite (cons' (prod (poly_encSRClause.comp (snd _ _)) (const (encSRClique 4)))
        (const [])) (const []))
  have he4 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap fun ci ↦
        ((List.range 4).map fun m ↦ (encSRClause ci.2, encSRClique m)) ++
        if ci.1.length == 2 then [(encSRClause ci.2, encSRClique 4)] else [])
      encCNF (encList encE) :=
    flatMapWithInput (zipIdx (encList encL)) (he4_ci.comp (snd _ _))
  have he5 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap fun v ↦
        [1, 2, 3].map (fun m ↦ (encSRLit v true, encSRClique m)) ++
        [4, 5, 6].map (fun m ↦ (encSRLit v false, encSRClique m)))
      encCNF (encList encE) :=
    flatMapWithInput (CNF.computableInPolyTime_distinctVars encNat)
      (((mapConst [1, 2, 3] fun m _ ↦ prod (poly_encSRLit true)
        (const (encSRClique m))).listAppend'
        (mapConst [4, 5, 6] fun m _ ↦ prod (poly_encSRLit false)
          (const (encSRClique m)))).comp (snd _ _))
  have hedges : ComputableInPolyTime (fun φ ↦ (buildStrongRGraph r φ).edges)
      encCNF (encList encE) :=
    (((he1.listAppend' he2).listAppend' he3).listAppend' he4).listAppend' he5
  exact computableInPolyTime_isTwoClause3BoolS.ite
    (encGraph_mk_polyTime (poly_buildStrongRGraph_verts r) hedges)
    (const (completeGraphEncoded 8))

private def encodeColVert (r : ℕ) (φ : CNF ℕ) : ColVert r φ → ℕ
  | .clause i => encSRClause i.1
  | .lit v b => encSRLit v.1 b
  | .sub i t s => encSRSub r i.1 t.1 s.1
  | .clique m => encSRClique m.1

private lemma mixed_injS {m a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm : 0 < m := by omega
  have hd := congrArg (· / m) h
  rw [Nat.mul_comm a₁ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb₁,
    Nat.mul_comm a₂ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb₂] at hd
  have ha : a₁ = a₂ := by omega
  subst ha; exact ⟨rfl, by omega⟩

private lemma encodeColVert_injective {r : ℕ} (_hr : 2 ≤ r) {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ) :
    Function.Injective (encodeColVert r φ) := fun a b h ↦ by
  cases a <;> cases b <;>
    simp only [encodeColVert, encSRClause, encSRLit, encSRSub, encSRClique] at h <;> try omega
  · exact congrArg ColVert.clause (Fin.ext (by omega))
  · rename_i v₁ b₁ v₂ b₂
    obtain ⟨hv, hb⟩ := mixed_injS (m := 2) (by cases b₁ <;> decide) (by cases b₂ <;> decide)
      (show v₁.1 * 2 + b₁.toNat = v₂.1 * 2 + b₂.toNat by omega)
    exact congrArg₂ ColVert.lit (Subtype.ext hv)
      (by cases b₁ <;> cases b₂ <;> simp [Bool.toNat] at hb ⊢)
  · rename_i i₁ t₁ s₁ i₂ t₂ s₂
    obtain ⟨h1, hs⟩ := mixed_injS s₁.2 s₂.2
      (show (i₁.1 * 3 + t₁.1) * (r - 1) + s₁.1 = (i₂.1 * 3 + t₂.1) * (r - 1) + s₂.1 by omega)
    obtain ⟨hi, ht⟩ := mixed_injS (lt_of_lt_of_le t₁.2 (hφ.1 φ[i₁.1] (List.getElem_mem i₁.2)).2.1)
      (lt_of_lt_of_le t₂.2 (hφ.1 φ[i₂.1] (List.getElem_mem i₂.2)).2.1) h1
    obtain rfl : i₁ = i₂ := Fin.ext hi
    exact congrArg₂ (ColVert.sub i₁) (Fin.ext ht) (Fin.ext hs)
  · exact congrArg ColVert.clique (Fin.ext (by omega))

/-- Graph isomorphism `G(φ) ≃g (toStrongRGraph r φ).induced` for `r ≥ 2` and `IsTwoClause3SAT φ`. -/
noncomputable def colGraphIso {r : ℕ} (hr : 2 ≤ r) {φ : CNF ℕ} (hφ : IsTwoClause3SAT φ) :
    colGraph r φ ≃g (toStrongRGraph r φ).induced := by
  have hb : isTwoClause3BoolS φ = true := (isTwoClause3BoolS_iff φ).mpr hφ
  have hinj := encodeColVert_injective hr hφ
  have hv_iff (n : ℕ) :
      n ∈ (buildStrongRGraph r φ).vertices ↔ ∃ x : ColVert r φ, encodeColVert r φ x = n := by
    simp only [buildStrongRGraph, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    · rintro (((⟨i, hi, rfl⟩ | ⟨v, hv, hm⟩) | ⟨⟨c, i⟩, ⟨hi, hci⟩, t, ht, s, hs, rfl⟩) | ⟨m, hm,
      rfl⟩)
      · exact ⟨.clause ⟨i, hi⟩, rfl⟩
      · simp at hm; exact hm.elim (fun h ↦ ⟨.lit ⟨v, hv⟩ false, h.symm⟩)
          fun h ↦ ⟨.lit ⟨v, hv⟩ true, h.symm⟩
      · dsimp only at hci ht ⊢; exact ⟨.sub ⟨i, hi⟩ ⟨t, by rwa [hci]⟩ ⟨s, hs⟩, rfl⟩
      · exact ⟨.clique ⟨m, hm⟩, rfl⟩
    · cases x with
      | clause i => exact Or.inl (Or.inl (Or.inl ⟨i.1, i.2, rfl⟩))
      | lit v b => exact Or.inl (Or.inl (Or.inr ⟨v.1, v.2, by cases b <;> simp [encodeColVert]⟩))
      | sub i t s => exact Or.inl (Or.inr ⟨(φ[i.1], i.1), ⟨i.2, rfl⟩, t.1, t.2, s.1, s.2, rfl⟩)
      | clique m => exact Or.inr ⟨m.1, m.2, rfl⟩
  have hmem (x : ColVert r φ) : encodeColVert r φ x ∈ (toStrongRGraph r φ).vertices := by
    simp only [toStrongRGraph, hb, ↓reduceIte]; exact (hv_iff _).mpr ⟨x, rfl⟩
  have hsurj (y : {n // n ∈ (toStrongRGraph r φ).vertices}) :
      ∃ x : ColVert r φ, encodeColVert r φ x = y.1 := by
    have hy := y.2; simp only [toStrongRGraph, hb, ↓reduceIte] at hy; exact (hv_iff y.1).mp hy
  have hdir (x y : ColVert r φ) (hne : x ≠ y)
      (he : (encodeColVert r φ x, encodeColVert r φ y) ∈ (buildStrongRGraph r φ).edges) :
      (colGraph r φ).Adj x y := by
    simp only [buildStrongRGraph, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, List.mem_range, Prod.mk.injEq] at he
    rcases he with (((⟨v, hv, hx, hy⟩ |
      ⟨⟨c, i⟩, ⟨hi, hci⟩, ⟨lit, t⟩, ⟨ht, hlt⟩, hm | ⟨s, hs, hx, hy⟩⟩) |
      ⟨m₁, hm₁, m₂, hm₂, hx, hy⟩) | ⟨⟨c, i⟩, ⟨hi, hci⟩, ⟨m, hm, hx, hy⟩ | h5⟩) |
      ⟨v, hv, ⟨m, hm, hx, hy⟩ | ⟨m, hm, hx, hy⟩⟩
    · rw [show x = .lit ⟨v, hv⟩ false from hinj hx.symm,
        show y = .lit ⟨v, hv⟩ true from hinj hy.symm]; exact ⟨rfl, by decide⟩
    · dsimp only at hci ht hlt hm; have ht' : t < φ[i].length := hci ▸ ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [show x = .clause ⟨i, hi⟩ from hinj hx,
          show y = .sub ⟨i, hi⟩ ⟨t, ht'⟩ ⟨0, by omega⟩ from hinj hy]; exact ⟨rfl, rfl⟩
      · have hlt' : φ[i][t] = lit := by simp [hci, hlt]
        rw [← hlt'] at hy
        rw [show x = .sub ⟨i, hi⟩ ⟨t, ht'⟩ ⟨r - 2, by omega⟩ from hinj hx,
          show y = colClauseLit r ⟨i, hi⟩ ⟨t, ht'⟩ from hinj hy]
        exact ⟨by dsimp; omega, Prod.mk.eta.symm⟩
    · dsimp only at hci ht hx hy; have ht' : t < φ[i].length := hci ▸ ht
      rw [show x = .sub ⟨i, hi⟩ ⟨t, ht'⟩ ⟨s, by omega⟩ from hinj hx.symm,
        show y = .sub ⟨i, hi⟩ ⟨t, ht'⟩ ⟨s + 1, by omega⟩ from hinj hy.symm]
      exact ⟨rfl, rfl, Or.inl rfl⟩
    · have hx' : x = .clique ⟨m₁, hm₁⟩ := hinj hx.symm
      have hy' : y = .clique ⟨m₂, hm₂⟩ := hinj hy.symm
      rw [hx', hy']; exact fun h ↦ hne (hx'.trans ((congrArg ColVert.clique h).trans hy'.symm))
    · dsimp only at hx hy
      rw [show x = .clause ⟨i, hi⟩ from hinj hx.symm,
        show y = .clique ⟨m, by omega⟩ from hinj hy.symm]; exact Or.inl hm
    · dsimp only at hci h5; rw [← hci] at h5
      by_cases h2 : φ[i].length = 2
      · simp only [h2, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h5
        rw [show x = .clause ⟨i, hi⟩ from hinj h5.1,
          show y = .clique 4 from hinj h5.2]; exact Or.inr ⟨h2, rfl⟩
      · simp [beq_false_of_ne h2] at h5
    · have hm' : 1 ≤ m ∧ m ≤ 3 ∧ m < 7 := by simp at hm; omega
      rw [show x = .lit ⟨v, hv⟩ true from hinj hx.symm,
        show y = .clique ⟨m, hm'.2.2⟩ from hinj hy.symm]; exact ⟨hm'.1, hm'.2.1⟩
    · have hm' : 4 ≤ m ∧ m < 7 := by simp at hm; omega
      rw [show x = .lit ⟨v, hv⟩ false from hinj hx.symm,
        show y = .clique ⟨m, hm'.2⟩ from hinj hy.symm]; exact hm'.1
  refine
    { toFun := fun x ↦ ⟨encodeColVert r φ x, hmem x⟩
      invFun := fun y ↦ (hsurj y).choose
      left_inv := fun x ↦ hinj (hsurj ⟨_, hmem x⟩).choose_spec
      right_inv := fun y ↦ Subtype.ext (hsurj y).choose_spec
      map_rel_iff' := fun {x y} ↦ ?_ }
  change (toStrongRGraph r φ).toSimpleGraph.Adj (encodeColVert r φ x) (encodeColVert r φ y) ↔
    (colGraph r φ).Adj x y
  simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, toStrongRGraph, hb, ↓reduceIte,
    Ne, hinj.eq_iff]
  refine ⟨fun ⟨hne, hor⟩ ↦ hor.elim (hdir x y hne) fun h2 ↦ (hdir y x (Ne.symm hne) h2).symm,
    fun hadj ↦ ⟨(colGraph r φ).ne_of_adj hadj, ?_⟩⟩
  -- Helper lemmas for edge membership in `buildStrongRGraph`
  have hmem_lit (v : {v // v ∈ φ.distinctVars}) :
      (encSRLit v.1 false, encSRLit v.1 true) ∈ (buildStrongRGraph r φ).edges :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨v.1, v.2, rfl⟩))))
  have hmem_sub0 (i : Fin φ.length) (t : Fin φ[i.1].length) :
      (encSRClause i.1, encSRSub r i.1 t.1 0) ∈ (buildStrongRGraph r φ).edges :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(φ[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
          List.mem_flatMap.mpr ⟨(φ[i.1][t.1], t.1),
            List.mem_zipIdx_iff_getElem?.mpr (by simp [t.2]), by simp⟩⟩))))
  have hmem_subL (i : Fin φ.length) (t : Fin φ[i.1].length) :
      (encSRSub r i.1 t.1 (r - 2), encSRLit φ[i.1][t.1].1 φ[i.1][t.1].2) ∈
        (buildStrongRGraph r φ).edges :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(φ[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
          List.mem_flatMap.mpr ⟨(φ[i.1][t.1], t.1),
            List.mem_zipIdx_iff_getElem?.mpr (by simp [t.2]), by simp⟩⟩))))
  have hmem_subS (i : Fin φ.length) (t : Fin φ[i.1].length) (s : ℕ) (hs : s < r - 2) :
      (encSRSub r i.1 t.1 s, encSRSub r i.1 t.1 (s + 1)) ∈ (buildStrongRGraph r φ).edges :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(φ[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
          List.mem_flatMap.mpr ⟨(φ[i.1][t.1], t.1),
            List.mem_zipIdx_iff_getElem?.mpr (by simp [t.2]),
            List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)⟩⟩))))
  have hmem_clq (m₁ m₂ : Fin 7) :
      (encSRClique m₁.1, encSRClique m₂.1) ∈ (buildStrongRGraph r φ).edges :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨m₁.1, List.mem_range.mpr m₁.2,
        List.mem_map.mpr ⟨m₂.1, List.mem_range.mpr m₂.2, rfl⟩⟩)))
  have hmem_c_clq (i : Fin φ.length) (m : Fin 7) (hm : m.1 < 4 ∨ (φ[i.1].length = 2 ∧ m.1 = 4)) :
      (encSRClause i.1, encSRClique m.1) ∈ (buildStrongRGraph r φ).edges :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(φ[i.1], i.1), List.mem_zipIdx_iff_getElem?.mpr (by simp [i.2]),
        hm.elim (fun h4 ↦ List.mem_append_left _ (List.mem_map.mpr ⟨m.1, List.mem_range.mpr h4,
          rfl⟩))
          fun ⟨h2, hm4⟩ ↦ List.mem_append_right _ (by simp [h2, hm4])⟩))
  have hmem_l_clq (v : {v // v ∈ φ.distinctVars}) (b : Bool) (m : Fin 7)
      (hm : if b then 1 ≤ m.1 ∧ m.1 ≤ 3 else 4 ≤ m.1) :
      (encSRLit v.1 b, encSRClique m.1) ∈ (buildStrongRGraph r φ).edges :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨v.1, v.2, by
      cases b
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨m.1, ?_, rfl⟩)
        fin_cases m <;> simp_all
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨m.1, ?_, rfl⟩)
        fin_cases m <;> simp_all⟩)
  cases x <;> cases y <;> simp only [colGraph, colAdj, encodeColVert] at hadj ⊢
  · obtain ⟨rfl, hs⟩ := hadj; rw [hs]; exact Or.inl (hmem_sub0 _ _)
  · exact Or.inl (hmem_c_clq _ _ hadj)
  · obtain ⟨rfl, hne⟩ := hadj; rename_i v b₁ b₂
    cases b₁ <;> cases b₂ <;> [exact (hne rfl).elim; exact Or.inl (hmem_lit v);
      exact Or.inr (hmem_lit v); exact (hne rfl).elim]
  · rename_i v b i t s; obtain ⟨hs, heq⟩ := hadj
    have hm := hmem_subL i t; rw [heq] at hm; rw [show s.1 = r - 2 by omega]; exact Or.inr hm
  · exact Or.inl (hmem_l_clq _ _ _ hadj)
  · obtain ⟨rfl, hs⟩ := hadj; rw [hs]; exact Or.inr (hmem_sub0 _ _)
  · rename_i i t s v b; obtain ⟨hs, heq⟩ := hadj
    have hm := hmem_subL i t; rw [heq] at hm; rw [show s.1 = r - 2 by omega]; exact Or.inl hm
  · rename_i i t₁ s₁ i' t₂ s₂; obtain ⟨rfl, ht, h1 | h2⟩ := hadj
    · rw [← ht, ← h1]; exact Or.inl (hmem_subS i t₁ s₁.1 (by have := s₂.2; omega))
    · rw [← ht, ← h2]; exact Or.inr (hmem_subS i t₁ s₂.1 (by have := s₁.2; omega))
  · exact Or.inr (hmem_c_clq _ _ hadj)
  · exact Or.inr (hmem_l_clq _ _ _ hadj)
  · exact Or.inl (hmem_clq _ _)

/-- Gap property of `toStrongRGraph r` (`r ≥ 2`): every `φ ∈ TwoClause3SAT` maps to a graph with
`col_r ≤ 6`, and every `φ ∉ TwoClause3SAT` maps to a graph with `col_r ≥ 7`. -/
theorem toStrongRGraph_gap {r : ℕ} (hr : 2 ≤ r) (φ : CNF ℕ) :
    (φ ∈ TwoClause3SAT → minROrderability r (toStrongRGraph r φ) ≤ 6) ∧
      (φ ∉ TwoClause3SAT → 7 ≤ minROrderability r (toStrongRGraph r φ)) := by
  refine ⟨fun ⟨hφ, hsat⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · change (toStrongRGraph r φ).induced.strongColoringNumber r ≤ 6
    rw [← strongColoringNumber_congr (colGraphIso hr hφ) r]
    exact sat_imp_col_le_six hr hφ hsat
  · by_cases hφ : IsTwoClause3SAT φ
    · change 7 ≤ (toStrongRGraph r φ).induced.strongColoringNumber r
      rw [← strongColoringNumber_congr (colGraphIso hr hφ) r]
      by_contra hlt
      exact hnot ⟨hφ, col_le_six_imp_sat hr hφ (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))⟩
    · have hf : isTwoClause3BoolS φ = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hφ ((isTwoClause3BoolS_iff φ).mp ht)
      have htg : toStrongRGraph r φ = completeGraphEncoded 8 := by simp [toStrongRGraph, hf]
      have hval : minROrderability r (toStrongRGraph r φ) = 7 := by
        rw [htg]; exact col_completeGraphEncoded 8 (r := r) (by omega)
      omega

/-! ### Theorem 3.16, Corollary 3.17, Corollary 3.18, and non-vacuity witnesses -/

/-- For every `r ≥ 2`, deciding whether `col_r(G) ≤ 6` (the `k = 6` slice of `r-Orderable`) is
NP-complete (`sections/strong_hardness.tex:107, 115`). -/
theorem rOrderable_slice_six_npComplete {r : ℕ} (hr : 2 ≤ r) :
    NPComplete encOrderable (paramSlice orderableParam (ROrderable r) 6) := by
  refine ⟨?_, ?_⟩
  · let noInst : OrderableInstance := ⟨completeGraphEncoded 8, 6⟩
    have hred : PolyTimeReducible encOrderable encOrderable
        (paramSlice orderableParam (ROrderable r) 6) (ROrderable r) :=
      ⟨fun x ↦ if decide (x.bound = 6) then x else noInst,
        (decide_eq' computableInPolyTime_orderable_bound (const 6)).ite id' (const noInst),
        fun x ↦ by
          by_cases hx : x.bound = 6
          · simp only [hx, decide_true, ↓reduceIte]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
          · have h8 : col (completeGraphEncoded 8).induced r = 7 :=
              col_completeGraphEncoded 8 (r := r) (by omega)
            simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun h ↦ (hx h.2).elim, fun hle ↦ by
              have hle' : col (completeGraphEncoded 8).induced r ≤ 6 := hle; omega⟩⟩
    exact hred.mem_NP (rOrderable_mem_NP r)
  · refine twoClause3SAT_npComplete.2.trans
      ⟨fun φ ↦ ⟨toStrongRGraph r φ, 6⟩,
        computableInPolyTime_orderable_mk (computableInPolyTime_toStrongRGraph r) (const 6),
        fun φ ↦ ?_⟩
    obtain ⟨hyes, hno⟩ := toStrongRGraph_gap hr φ
    exact ⟨fun h ↦ ⟨hyes h, rfl⟩, fun ⟨hle, _⟩ ↦ Classical.byContradiction fun hn ↦
      Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 6 < 7) (hno hn)) hle⟩

/-- **Theorem 3.16 (`thm:col_paranphard`, `sections/strong_hardness.tex:110-112`)**: for every
`r ≥ 2`, `r-Orderable` parameterized by the natural parameter `k` is para-NP-hard. -/
theorem rOrderable_paraNPHard {r : ℕ} (hr : 2 ≤ r) :
    ParaNPHard encOrderable orderableParam (ROrderable r) :=
  ParaNPHard.of_const_param_reduction twoClause3SAT_npComplete.2
    (f := fun φ ↦ ⟨toStrongRGraph r φ, 6⟩) (k := 6)
    (computableInPolyTime_orderable_mk (computableInPolyTime_toStrongRGraph r) (const 6))
    (fun _ ↦ rfl) fun φ ↦ by
      obtain ⟨hyes, hno⟩ := toStrongRGraph_gap hr φ
      exact ⟨fun h ↦ hyes h, fun hle ↦ Classical.byContradiction fun hn ↦
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 6 < 7) (hno hn)) hle⟩

/-- For every `r ≥ 2`, `r-Orderable` parameterized by `k` is para-NP-complete. -/
theorem rOrderable_paraNPComplete {r : ℕ} (hr : 2 ≤ r) :
    ParaNPComplete encOrderable orderableParam (ROrderable r) :=
  ⟨rOrderable_mem_ParaNP r, rOrderable_paraNPHard hr⟩

/-- **Corollary 3.17 (`cor:col-apx-hardness`, `sections/strong_hardness.tex:118-120`)**, promise
form: for every `r ≥ 2`, distinguishing `col_r(G) ≤ 6` from `col_r(G) ≥ 7` is unconditionally
`NP`-hard (ratio `7 / 6`). -/
theorem gapMin_minROrderability_npHard {r : ℕ} (hr : 2 ≤ r) :
    PromiseProblem.NPHard encGraph
      (PromiseProblem.gapMin (fun G ↦ (minROrderability r G : ℝ)) (fun _ ↦ (6 : ℝ))
        (fun _ ↦ ((6 + 1 : ℕ) : ℝ))) :=
  gapMin_npHard_of_nat_gap_reduction twoClause3SAT_npComplete.2
    (computableInPolyTime_toStrongRGraph r) (fun φ h ↦ (toStrongRGraph_gap hr φ).1 h)
    (fun φ h ↦ (toStrongRGraph_gap hr φ).2 h)

/-- **Corollary 3.17 (`cor:col-apx-hardness`)**, strict ratio `< 7 / 6` (`r ≥ 2`). -/
theorem not_isStrictPolyTimeMinApprox_minROrderability {r : ℕ} (hr : 2 ≤ r)
    (hPneNP : ¬ PEqNP) :
    ¬ ∃ apx : Graph → ℕ,
        IsStrictPolyTimeMinApprox encGraph (minROrderability r) apx ((7 : ℝ) / 6) :=
  fun ⟨_, hapx⟩ ↦ not_isStrictPolyTimeMinApprox_of_gap_reduction (a := 6) (by decide)
    (gapMin_minROrderability_npHard hr) hPneNP
    (by simpa [show ((6 + 1 : ℕ) : ℝ) = 7 by norm_num] using hapx)

/-- **Corollary 3.17 (`cor:col-apx-hardness`)**, factor `c < 7 / 6` (`r ≥ 2`). -/
theorem not_isPolyTimeMinApprox_minROrderability {r : ℕ} (hr : 2 ≤ r) {c : ℝ}
    (hc : c < (7 : ℝ) / 6) (hPneNP : ¬ PEqNP) :
    ¬ ∃ apx : Graph → ℕ, IsPolyTimeMinApprox encGraph (minROrderability r) apx c :=
  fun ⟨_, hapx⟩ ↦ not_isPolyTimeMinApprox_of_gap_reduction (a := 6) (by decide)
    (gapMin_minROrderability_npHard hr)
    (by simpa [show ((6 + 1 : ℕ) : ℝ) = 7 by norm_num] using hc) hPneNP hapx

/-- **Corollary 3.18 (`cor:col-xp-hardness`, `sections/strong_hardness.tex:122-125`)**: for every
fixed `r ≥ 2`, unless `P = NP`, `r-Orderable` parameterized by `k` is not in `XP`. -/
theorem rOrderable_notMem_XP {r : ℕ} (hr : 2 ≤ r) (hPneNP : ¬ PEqNP) :
    ROrderable r ∉ XP encOrderable orderableParam :=
  (rOrderable_paraNPHard hr).notMem_XP hPneNP

/-- Exact `XP` collapse equivalence for Corollary 3.18 (`r ≥ 2`). -/
theorem rOrderable_mem_XP_iff_pEqNP {r : ℕ} (hr : 2 ≤ r) :
    ROrderable r ∈ XP encOrderable orderableParam ↔ PEqNP :=
  (rOrderable_paraNPComplete hr).mem_XP_iff_pEqNP

/-- Unconditional non-degenerate `2C-3SAT` witnesses for Section 3.3 (`r = 2`, gap `[6, 7]`). -/
theorem col_reduction_witnesses :
    ∃ φ_yes φ_no : CNF ℕ,
      IsTwoClause3SAT φ_yes ∧ φ_yes.Satisfiable ∧ col (colGraph 2 φ_yes) 2 ≤ 6 ∧
      IsTwoClause3SAT φ_no ∧ ¬ φ_no.Satisfiable ∧ 7 ≤ col (colGraph 2 φ_no) 2 := by
  let φ_yes : CNF ℕ :=
    [[(0, true), (1, true)], [(0, true), (1, true)],
     [(0, false), (1, false)], [(0, false), (1, false)]]
  let φ_no : CNF ℕ :=
    [[(0, true), (1, true)], [(0, true), (1, false)],
     [(0, false), (1, true)], [(0, false), (1, false)]]
  have hyes_2c : IsTwoClause3SAT φ_yes := (isTwoClause3BoolS_iff φ_yes).mp (by decide)
  have hno_2c : IsTwoClause3SAT φ_no := (isTwoClause3BoolS_iff φ_no).mp (by decide)
  have hyes_sat : φ_yes.Satisfiable :=
    ⟨fun n ↦ n == 0, by simp [φ_yes, CNF.eval, Clause.eval, Literal.eval]⟩
  have hno_unsat : ¬ φ_no.Satisfiable := by
    rintro ⟨A, hA⟩
    cases h0 : A 0 <;> cases h1 : A 1 <;>
      simp [φ_no, CNF.eval, Clause.eval, Literal.eval, h0, h1] at hA
  have hno_ge : 7 ≤ col (colGraph 2 φ_no) 2 := by
    by_contra hlt
    exact hno_unsat (col_le_six_imp_sat (r := 2) (by decide) hno_2c
      (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))
  exact ⟨φ_yes, φ_no, hyes_2c, hyes_sat,
    sat_imp_col_le_six (r := 2) (by decide) hyes_2c hyes_sat, hno_2c, hno_unsat, hno_ge⟩

end Papers.arxiv_2112_10562
