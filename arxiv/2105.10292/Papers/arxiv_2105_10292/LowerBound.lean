module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2105_10292.Synthesis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Exponential Lower Bounds for Synthesising the Tail

This module formalizes Section 5.3 ("Lower Bounds for Synthesising the Tail") and Appendices E and
F of Larrauri and Bloem, *Minimization and Synthesis of the Tail in Sequential Compositions of
Mealy Machines* (`arXiv:2105.10292`):

- **Lemma 2** (`\label{thm:big_spec}`, `main.tex:1204-1220`): family `expSpecOM` of consistent
  observation machines of degree $2$ and linear size $\le 17(n+2)$ whose every implementation has
  at least $2^{n+2}$ states.
- **Lemma 3** (`\label{thm:split}`, `main.tex:1223-1277` and Appendix F `\label{app:split}`):
  splitting a consistent OM $N$ of degree $k$ into Mealy machines `splitHead N` and `splitTarget N`
  of size $|S_N| + 1$.
- **Theorem 3** (`\label{thm:lower_bound}`, `main.tex:1173-1183`):
  - `not_exp_lower_bound_in_product_size`: disproof of the literal product-size exponent
    $a \cdot c^{|S_{M_n}| \cdot |S_{H_n}|}$ whenever $|S_{M_n}| \to \infty$ (via the universal
    upper bound `exists_tail_card_le_pow`).
  - `tail_synthesis_exponential_lower_bound`: sharp repair establishing a
    $2^{\Omega(|S_{H_n}| + |S_{M_n}|)}$ (and $2^{\Omega(\sqrt{|S_{M_n}| \cdot |S_{H_n}|})}$)
    lower bound over fixed alphabets.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_10292

/-! ## Lemma 2: OMs with Exponentially Large Implementations -/

/-- State space of the family of linear-size, degree-2 observation machines `expSpecOM m`
requiring at least $2^m$ states in any implementation (`main.tex:1204-1216`). -/
inductive ExpSpecState (m : ℕ) : Type
  /-- Reading prefix position `i < m` before the separator `none`. -/
  | phase1 (i : Fin m)
  /-- Countdown register holding stored bit `b` with `k` pre-separator steps remaining. -/
  | reg (b : Bool) (k : Fin m)
  /-- Post-separator countdown holding stored bit `b` with `k` `false`-steps remaining. -/
  | after (b : Bool) (k : Fin m)
  /-- Terminal sink state reached after emitting the recalled bit. -/
  | done
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (ExpSpecState m)` and its exact cardinality
$5m + 1$. -/
@[expose]
def expSpecStateEquiv (m : ℕ) :
    ExpSpecState m ≃ Fin m ⊕ (Bool × Fin m) ⊕ (Bool × Fin m) ⊕ Unit where
  toFun
    | .phase1 i => Sum.inl i
    | .reg b k => Sum.inr (Sum.inl (b, k))
    | .after b k => Sum.inr (Sum.inr (Sum.inl (b, k)))
    | .done => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl i => .phase1 i
    | Sum.inr (Sum.inl (b, k)) => .reg b k
    | Sum.inr (Sum.inr (Sum.inl (b, k))) => .after b k
    | Sum.inr (Sum.inr (Sum.inr ())) => .done
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with i | (⟨b, k⟩ | (⟨b, k⟩ | ⟨⟩)) <;> rfl

instance instFintypeExpSpecState (m : ℕ) : Fintype (ExpSpecState m) :=
  Fintype.ofEquiv _ (expSpecStateEquiv m).symm

/-- Exact state count: `Fintype.card (ExpSpecState m) = 5 * m + 1`. -/
theorem card_expSpecState (m : ℕ) : Fintype.card (ExpSpecState m) = 5 * m + 1 := by
  rw [Fintype.card_congr (expSpecStateEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  omega

/-- Output function of `expSpecOM m`. -/
@[expose]
def expSpecOut {m : ℕ} (s : ExpSpecState m) (y : Option Bool) : Option (Option Bool) :=
  match s, y with
  | .phase1 _, some _ => some none
  | .phase1 _, none => none
  | .reg _ k, some _ => if 0 < k.val then some none else none
  | .reg _ _, none => some none
  | .after _ k, some false => if 0 < k.val then some none else none
  | .after b k, some true => if k.val = 0 then some (some b) else none
  | .after _ _, none => none
  | .done, _ => none

/-- Transition set function of `expSpecOM m`. -/
@[expose]
def expSpecDelta {m : ℕ} (hm : 2 ≤ m) (s : ExpSpecState m) (y : Option Bool) :
    Set (ExpSpecState m) :=
  match s, y with
  | .phase1 i, some b =>
    if h : i.val + 1 < m then
      {.phase1 ⟨i.val + 1, h⟩, .reg b ⟨m - 1, by omega⟩}
    else
      {.reg b ⟨m - 1, by omega⟩}
  | .phase1 _, none => ∅
  | .reg b k, some _ =>
    if h : 0 < k.val then {.reg b ⟨k.val - 1, by omega⟩} else ∅
  | .reg b k, none => {.after b k}
  | .after b k, some false =>
    if h : 0 < k.val then {.after b ⟨k.val - 1, by omega⟩} else ∅
  | .after _ k, some true =>
    if k.val = 0 then {.done} else ∅
  | .after _ _, none => ∅
  | .done, _ => ∅

/-- Family of degree-2 observation machines over fixed alphabets `Y = Option Bool`
(`some false = a`, `some true = b`, `none = #`) and `Z = Option Bool` (`none = ⊤`, `some b = b`)
having $5m + 1$ states, total size $\le 17m$, and requiring $\ge 2^m$ states in any implementation
(**Lemma 2**, `main.tex:1204-1216`). -/
@[expose]
def expSpecOM (m : ℕ) (hm : 2 ≤ m) :
    ObservationMachine (Option Bool) (Option Bool) (ExpSpecState m) where
  out := expSpecOut
  delta := expSpecDelta hm
  init := .phase1 ⟨0, by omega⟩
  delta_nonempty s y z h := by
    cases s with
    | phase1 i =>
      cases y with
      | none => cases h
      | some b =>
        dsimp only [expSpecDelta]
        split_ifs
        · exact ⟨_, Set.mem_insert _ _⟩
        · exact ⟨_, Set.mem_singleton _⟩
    | reg b k =>
      cases y with
      | none => exact ⟨_, Set.mem_singleton _⟩
      | some _ =>
        dsimp only [expSpecOut, expSpecDelta] at h ⊢
        by_cases hk : 0 < k.val
        · simp [hk]
        · simp [hk] at h
    | after b k =>
      cases y with
      | none => cases h
      | some a =>
        cases a with
        | false =>
          dsimp only [expSpecOut, expSpecDelta] at h ⊢
          by_cases hk : 0 < k.val
          · simp [hk]
          · simp [hk] at h
        | true =>
          dsimp only [expSpecOut, expSpecDelta] at h ⊢
          by_cases hk : k.val = 0
          · simp [hk]
          · simp [hk] at h
    | done => cases y <;> cases h
  delta_empty s y h := by
    cases s with
    | phase1 i =>
      cases y with
      | none => rfl
      | some _ => cases h
    | reg b k =>
      cases y with
      | none => cases h
      | some _ =>
        dsimp only [expSpecOut, expSpecDelta] at h ⊢
        by_cases hk : 0 < k.val
        · simp [hk] at h
        · simp [hk]
    | after b k =>
      cases y with
      | none => rfl
      | some a =>
        cases a with
        | false =>
          dsimp only [expSpecOut, expSpecDelta] at h ⊢
          by_cases hk : 0 < k.val
          · simp [hk] at h
          · simp [hk]
        | true =>
          dsimp only [expSpecOut, expSpecDelta] at h ⊢
          by_cases hk : k.val = 0
          · simp [hk] at h
          · simp [hk]
    | done => cases y <;> rfl

/-- Helper invariant characterizing every state reachable in `expSpecOM m hm` after reading a word
`w` from the initial state. -/
private theorem expSpecOM_run_invariant (m : ℕ) (hm : 2 ≤ m)
    (w : List (Option Bool)) (z : List (Option Bool)) (t : ExpSpecState m)
    (hrun : (expSpecOM m hm).HasRunFrom (expSpecOM m hm).init w z t) :
    (match t with
     | .phase1 i =>
       w.length = i.val ∧ (∀ a ∈ w, a.isSome) ∧ z = List.replicate w.length none
     | .reg b k =>
       ∃ idx : ℕ, idx + 1 + (m - 1 - k.val) = w.length ∧
         (∀ a ∈ w, a.isSome) ∧ w[idx]? = some (some b) ∧
         z = List.replicate w.length none
     | .after b k =>
       ∃ pre suf : List (Option Bool),
         w = pre ++ [none] ++ suf ∧
         (∀ a ∈ pre, a.isSome) ∧
         suf = List.replicate suf.length (some false) ∧
         ∃ idx : ℕ, idx + 1 + (m - 1 - (k.val + suf.length)) = pre.length ∧
           k.val + suf.length < m ∧
           pre[idx]? = some (some b) ∧
           z = List.replicate w.length none
     | .done =>
       ∃ pre suf : List (Option Bool),
         w = pre ++ [none] ++ suf ++ [some true] ∧
         (∀ a ∈ pre, a.isSome) ∧
         suf = List.replicate suf.length (some false) ∧
         ∃ idx : ℕ, idx + 1 + (m - 1 - suf.length) = pre.length ∧
           suf.length < m ∧
           ∃ b : Bool, pre[idx]? = some (some b) ∧
           z = List.replicate (pre.length + 1 + suf.length) none ++ [some b]) := by
  induction w using List.reverseRecOn generalizing z t with
  | nil =>
    cases hrun
    simp [expSpecOM]
  | append_singleton w y ih =>
    obtain ⟨s, z₁, z₂, rfl, hpre, hlast⟩ := ((expSpecOM m hm).hasRunFrom_append_iff).mp hrun
    cases hlast with
    | @cons _ t' _ _ o _ zs hout hstep hrest =>
      cases hrest
      have hs := ih z₁ s hpre
      cases s with
      | phase1 i =>
        rcases hs with ⟨hlen, hall, hz₁⟩
        cases y with
        | none => cases hout
        | some b =>
          simp only [expSpecOM, expSpecOut, expSpecDelta, Option.some.injEq] at hout hstep
          subst hout
          have hall' : ∀ a ∈ w ++ [some b], a.isSome := by
            intro a ha
            simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | rfl
            · exact hall a ha
            · rfl
          have hz' : z₁ ++ [none] = List.replicate (w ++ [some b]).length none := by
            rw [hz₁]
            simp [List.replicate_succ']
          by_cases hi : i.val + 1 < m
          · simp only [hi, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
            rcases hstep with rfl | rfl
            · exact ⟨by simp [hlen], hall', hz'⟩
            · refine ⟨i.val, by simp [hlen], hall', ?_, hz'⟩
              rw [← hlen]; simp
          · simp only [hi, ↓reduceDIte, Set.mem_singleton_iff] at hstep
            subst hstep
            refine ⟨i.val, by simp [hlen], hall', ?_, hz'⟩
            rw [← hlen]; simp
      | reg b k =>
        rcases hs with ⟨idx, hidx, hall, hget, hz₁⟩
        cases y with
        | none =>
          simp only [expSpecOM, expSpecOut, expSpecDelta, Option.some.injEq,
            Set.mem_singleton_iff] at hout hstep
          subst hout
          subst hstep
          refine ⟨w, [], by simp, hall, rfl, idx, by simpa using hidx, by simp, hget,
            by rw [hz₁]; simp [List.replicate_succ']⟩
        | some a =>
          simp only [expSpecOM, expSpecOut, expSpecDelta] at hout hstep
          by_cases hk : 0 < k.val
          · simp only [hk, ↓reduceIte, ↓reduceDIte, Option.some.injEq,
              Set.mem_singleton_iff] at hout hstep
            subst hout
            subst hstep
            have hidx_lt : idx < w.length := by omega
            refine ⟨idx, by simp only [List.length_append, List.length_singleton]; omega, ?_,
              by rw [List.getElem?_append_left hidx_lt]; exact hget,
              by rw [hz₁]; simp [List.replicate_succ']⟩
            intro c hc
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hall c hc
            · rfl
          · simp [hk] at hout
      | after b k =>
        rcases hs with ⟨pre, suf, hw, hall, hsuf, idx, hidx, hkm, hget, hz₁⟩
        cases y with
        | none => cases hout
        | some a =>
          cases a with
          | false =>
            simp only [expSpecOM, expSpecOut, expSpecDelta] at hout hstep
            by_cases hk : 0 < k.val
            · simp only [hk, ↓reduceIte, ↓reduceDIte, Option.some.injEq,
                Set.mem_singleton_iff] at hout hstep
              subst hout
              subst hstep
              refine ⟨pre, suf ++ [some false], by rw [hw]; simp [List.append_assoc], hall,
                ?_, idx, ?_, by simp only [List.length_append, List.length_singleton]; omega,
                hget, by rw [hz₁]; simp [List.replicate_succ']⟩
              · conv_lhs => rw [hsuf]
                simp [List.replicate_succ']
              · simp only [List.length_append, List.length_singleton]
                have : k.val - 1 + (suf.length + 1) = k.val + suf.length := by omega
                rw [this]
                exact hidx
            · simp [hk] at hout
          | true =>
            simp only [expSpecOM, expSpecOut, expSpecDelta] at hout hstep
            by_cases hk : k.val = 0
            · simp only [hk, ↓reduceIte, Option.some.injEq, Set.mem_singleton_iff] at hout hstep
              subst hout
              subst hstep
              have hlenw : w.length = pre.length + 1 + suf.length := by
                rw [hw]; simp; omega
              refine ⟨pre, suf, by rw [hw], hall, hsuf, idx,
                by simpa [hk] using hidx, by omega, b, hget, ?_⟩
              rw [hz₁, hlenw]
            · simp [hk] at hout
      | done => cases y <;> cases hout

/-- Every `expSpecOM m hm` is consistent (`main.tex:1204-1216`). -/
theorem expSpecOM_isConsistent (m : ℕ) (hm : 2 ≤ m) : (expSpecOM m hm).IsConsistent := by
  intro w z₁ z₂ t₁ t₂ h₁ h₂
  have inv₁ := expSpecOM_run_invariant m hm w z₁ t₁ h₁
  have inv₂ := expSpecOM_run_invariant m hm w z₂ t₂ h₂
  have hnot_none : ∀ l : List (Option Bool), (∀ a ∈ l, a.isSome) → none ∉ l := by
    intro l hall hmem
    have := hall none hmem
    simp at this
  have hsplit_unique : ∀ (pre₁ suf₁ pre₂ suf₂ : List (Option Bool)),
      (∀ a ∈ pre₁, a.isSome) → (∀ a ∈ pre₂, a.isSome) →
      pre₁ ++ [none] ++ suf₁ = pre₂ ++ [none] ++ suf₂ →
      pre₁ = pre₂ ∧ suf₁ = suf₂ := by
    intro pre₁ suf₁ pre₂ suf₂ h₁ h₂ heq
    have h₁' : none ∉ pre₁ := hnot_none pre₁ h₁
    have h₂' : none ∉ pre₂ := hnot_none pre₂ h₂
    have hlen : pre₁.length = pre₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg := congrArg (fun l => l[pre₁.length]?) heq
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (le_refl _),
          List.getElem?_append_left hlt] at hg
        simp only [Nat.sub_self] at hg
        exact h₂' (List.mem_of_getElem? hg.symm)
      · have hg := congrArg (fun l => l[pre₂.length]?) heq
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left hgt,
          List.getElem?_append_right (le_refl _)] at hg
        simp only [Nat.sub_self] at hg
        exact h₁' (List.mem_of_getElem? hg)
    rw [List.append_assoc, List.append_assoc] at heq
    obtain ⟨hpre, hrest⟩ := List.append_inj heq hlen
    exact ⟨hpre, (List.cons.inj hrest).2⟩
  have hnon_done : ∀ {z : List (Option Bool)} {t : ExpSpecState m},
      t ≠ .done → (expSpecOM m hm).HasRunFrom (expSpecOM m hm).init w z t →
      z = List.replicate w.length none ∧
      ∀ (pre suf : List (Option Bool)), (∀ a ∈ pre, a.isSome) →
        w ≠ pre ++ [none] ++ suf ++ [some true] := by
    intro z t ht hrun
    have hinv := expSpecOM_run_invariant m hm w z t hrun
    cases t with
    | phase1 i =>
      rcases hinv with ⟨_, hall, hz⟩
      exact ⟨hz, fun pre suf _ hw => hnot_none w hall (by rw [hw]; simp)⟩
    | reg b k =>
      rcases hinv with ⟨_, _, hall, _, hz⟩
      exact ⟨hz, fun pre suf _ hw => hnot_none w hall (by rw [hw]; simp)⟩
    | after b k =>
      rcases hinv with ⟨pre₁, suf₁, hw₁, hall₁, hsuf₁, _, _, _, _, hz⟩
      refine ⟨hz, fun pre₂ suf₂ hall₂ hw₂ => ?_⟩
      have heq : pre₁ ++ [none] ++ suf₁ = pre₂ ++ [none] ++ (suf₂ ++ [some true]) := by
        rw [← hw₁, hw₂]
        simp [List.append_assoc]
      obtain ⟨_, hsuf_eq⟩ := hsplit_unique pre₁ suf₁ pre₂ (suf₂ ++ [some true]) hall₁ hall₂ heq
      have hmem : some true ∈ suf₁ := by rw [hsuf_eq]; simp
      rw [hsuf₁] at hmem
      simp at hmem
    | done => exact absurd rfl ht
  by_cases ht₁ : t₁ = .done
  · subst ht₁
    by_cases ht₂ : t₂ = .done
    · subst ht₂
      rcases inv₁ with ⟨pre₁, suf₁, hw₁, hall₁, _, idx₁, hidx₁, _, b₁, hget₁, rfl⟩
      rcases inv₂ with ⟨pre₂, suf₂, hw₂, hall₂, _, idx₂, hidx₂, _, b₂, hget₂, rfl⟩
      have heq : pre₁ ++ [none] ++ (suf₁ ++ [some true]) =
          pre₂ ++ [none] ++ (suf₂ ++ [some true]) := by
        have := hw₁.symm.trans hw₂
        simpa [List.append_assoc] using this
      obtain ⟨rfl, hsuf_app⟩ := hsplit_unique pre₁ _ pre₂ _ hall₁ hall₂ heq
      have hsuf_eq : suf₁ = suf₂ := List.append_cancel_right hsuf_app
      subst hsuf_eq
      have hidx_eq : idx₁ = idx₂ := by omega
      subst hidx_eq
      rw [hget₁] at hget₂
      simp only [Option.some.injEq] at hget₂
      subst hget₂
      rfl
    · rcases inv₁ with ⟨pre, suf, hw, hall, _, _, _, _, _, _, _⟩
      exact absurd hw ((hnon_done ht₂ h₂).2 pre suf hall)
  · by_cases ht₂ : t₂ = .done
    · subst ht₂
      rcases inv₂ with ⟨pre, suf, hw, hall, _, _, _, _, _, _, _⟩
      exact absurd hw ((hnon_done ht₁ h₁).2 pre suf hall)
    · exact (hnon_done ht₁ h₁).1.trans (hnon_done ht₂ h₂).1.symm

/-- Helper: every transition set of `expSpecOM m hm` has cardinality at most `2`. -/
private theorem expSpecOM_natCard_delta_le_two (m : ℕ) (hm : 2 ≤ m)
    (s : ExpSpecState m) (y : Option Bool) :
    Nat.card ((expSpecOM m hm).delta s y) ≤ 2 := by
  classical
  have hpair : ∀ a b : ExpSpecState m, Nat.card ({a, b} : Set (ExpSpecState m)) ≤ 2 := by
    intro a b
    rw [Nat.card_coe_set_eq]
    calc ({a, b} : Set (ExpSpecState m)).ncard
        ≤ ({a} : Set (ExpSpecState m)).ncard + ({b} : Set (ExpSpecState m)).ncard :=
          Set.ncard_union_le {a} {b}
      _ = 1 + 1 := by simp
      _ = 2 := rfl
  have hsing : ∀ a : ExpSpecState m, Nat.card ({a} : Set (ExpSpecState m)) ≤ 2 := by
    intro a
    rw [Nat.card_eq_fintype_card]
    simp
  cases s with
  | phase1 i =>
    cases y with
    | none => simp [expSpecOM, expSpecDelta]
    | some b =>
      dsimp only [expSpecOM, expSpecDelta]
      split_ifs
      · exact hpair _ _
      · exact hsing _
  | reg b k =>
    cases y with
    | none => exact hsing _
    | some _ =>
      dsimp only [expSpecOM, expSpecDelta]
      split_ifs
      · exact hsing _
      · simp
  | after b k =>
    cases y with
    | none => simp [expSpecOM, expSpecDelta]
    | some a =>
      cases a <;> dsimp only [expSpecOM, expSpecDelta] <;> split_ifs
      · exact hsing _
      · simp
      · exact hsing _
      · simp
  | done => cases y <;> simp [expSpecOM, expSpecDelta]

/-- Every `expSpecOM m hm` ($m \ge 2$) has exact degree `2` (`main.tex:1215`). -/
theorem expSpecOM_degree (m : ℕ) (hm : 2 ≤ m) : (expSpecOM m hm).degree = 2 := by
  apply le_antisymm
  · exact ((expSpecOM m hm).degree_le_iff 2).mpr (expSpecOM_natCard_delta_le_two m hm)
  · have hle := (expSpecOM m hm).natCard_delta_le_degree (.phase1 ⟨0, by omega⟩) (some false)
    have hne : (ExpSpecState.phase1 ⟨1, by omega⟩ : ExpSpecState m) ≠
        .reg false ⟨m - 1, by omega⟩ := by simp
    have hcard : Nat.card ((expSpecOM m hm).delta (.phase1 ⟨0, by omega⟩) (some false)) = 2 := by
      have h1 : (0 : ℕ) + 1 < m := by omega
      simp only [expSpecOM, expSpecDelta, h1, ↓reduceDIte]
      rw [Nat.card_coe_set_eq]
      exact Set.ncard_pair hne
    omega

/-- Linear size upper bound: `(expSpecOM m hm).size ≤ 17 * m`. -/
theorem expSpecOM_size_le (m : ℕ) (hm : 2 ≤ m) : (expSpecOM m hm).size ≤ 17 * m := by
  rw [ObservationMachine.size_eq, card_expSpecState]
  have hsing : ∀ a : ExpSpecState m, Nat.card ({a} : Set (ExpSpecState m)) = 1 := by
    intro a; rw [Nat.card_eq_fintype_card]; simp
  have hsum3 : ∀ f : Option Bool → ℕ,
      (∑ y : Option Bool, f y) = f none + f (some false) + f (some true) := by
    intro f
    rw [Fintype.sum_option, Fintype.sum_bool]
    omega
  let f : ExpSpecState m → ℕ := fun s => ∑ y : Option Bool, Nat.card ((expSpecOM m hm).delta s y)
  let g : ExpSpecState m → ℕ := fun s =>
    match s with
    | .phase1 _ => 4
    | .reg _ _ => 3
    | .after _ _ => 1
    | .done => 0
  have hper : ∀ s : ExpSpecState m, f s ≤ g s := by
    intro s
    dsimp only [f, g]
    rw [hsum3]
    cases s with
    | phase1 i =>
      dsimp only
      have h0 : Nat.card ((expSpecOM m hm).delta (.phase1 i) none) = 0 := by
        simp [expSpecOM, expSpecDelta]
      have h1 := expSpecOM_natCard_delta_le_two m hm (.phase1 i) (some false)
      have h2 := expSpecOM_natCard_delta_le_two m hm (.phase1 i) (some true)
      omega
    | reg b k =>
      dsimp only
      have h0 : Nat.card ((expSpecOM m hm).delta (.reg b k) none) = 1 := hsing _
      have h1 : Nat.card ((expSpecOM m hm).delta (.reg b k) (some false)) ≤ 1 := by
        dsimp only [expSpecOM, expSpecDelta]; split_ifs
        · exact (hsing _).le
        · simp
      have h2 : Nat.card ((expSpecOM m hm).delta (.reg b k) (some true)) ≤ 1 := by
        dsimp only [expSpecOM, expSpecDelta]; split_ifs
        · exact (hsing _).le
        · simp
      omega
    | after b k =>
      dsimp only
      have h0 : Nat.card ((expSpecOM m hm).delta (.after b k) none) = 0 := by
        simp [expSpecOM, expSpecDelta]
      by_cases hk : k.val = 0
      · have h1 : Nat.card ((expSpecOM m hm).delta (.after b k) (some false)) = 0 := by
          simp [expSpecOM, expSpecDelta, hk]
        have h2 : Nat.card ((expSpecOM m hm).delta (.after b k) (some true)) = 1 := by
          simp only [expSpecOM, expSpecDelta, hk, ↓reduceIte]; exact hsing _
        omega
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
        have h1 : Nat.card ((expSpecOM m hm).delta (.after b k) (some false)) = 1 := by
          simp only [expSpecOM, expSpecDelta, hkpos, ↓reduceDIte]; exact hsing _
        have h2 : Nat.card ((expSpecOM m hm).delta (.after b k) (some true)) = 0 := by
          simp [expSpecOM, expSpecDelta, hk]
        omega
    | done => simp [expSpecOM, expSpecDelta]
  rw [Fintype.sum_prod_type]
  change 5 * m + 1 + ∑ s : ExpSpecState m, f s ≤ 17 * m
  have hcalc : ∑ s : ExpSpecState m, g s = 12 * m := by
    rw [Fintype.sum_equiv (expSpecStateEquiv m) g (fun x =>
      match x with
      | Sum.inl _ => 4
      | Sum.inr (Sum.inl _) => 3
      | Sum.inr (Sum.inr (Sum.inl _)) => 1
      | Sum.inr (Sum.inr (Sum.inr _)) => 0)]
    · simp only [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, smul_eq_mul]
      omega
    · intro s; cases s <;> rfl
  let s₀ : ExpSpecState m := .reg false ⟨0, by omega⟩
  have hreg0 : f s₀ = 1 := by
    dsimp only [f, s₀]
    rw [hsum3]
    simp [expSpecOM, expSpecDelta]
  have hg0 : g s₀ = 3 := rfl
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ s₀)
  have hsplit2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ s₀)
  have herase : ∑ s ∈ Finset.univ.erase s₀, f s ≤ ∑ s ∈ Finset.univ.erase s₀, g s :=
    Finset.sum_le_sum fun s _ => hper s
  omega

/-- Helper: exhibit the explicit run of `expSpecOM m hm` on `(List.ofFn (some ∘ u)) ++ [none] ++
replicate i (some false) ++ [some true]` outputting `u i` at the final symbol. -/
private theorem expSpecOM_hasRun_recall (m : ℕ) (hm : 2 ≤ m)
    (u : Fin m → Bool) (i : Fin m) :
    (expSpecOM m hm).HasRunFrom (expSpecOM m hm).init
      (List.ofFn (fun j : Fin m => some (u j)) ++
        ([none] ++ List.replicate i.val (some false) ++ [some true]))
      (List.replicate (m + 1 + i.val) none ++ [some (u i)]) .done := by
  have hphase1 : ∀ (k : ℕ) (hk : k < m),
      (expSpecOM m hm).HasRunFrom (expSpecOM m hm).init
        ((List.ofFn (fun j : Fin m => some (u j))).take k)
        (List.replicate k none) (.phase1 ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ObservationMachine.HasRunFrom.nil _
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have htake : (List.ofFn (fun j : Fin m => some (u j))).take (k + 1) =
          (List.ofFn (fun j : Fin m => some (u j))).take k ++ [some (u ⟨k, hk'⟩)] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk'])]
        simp
      rw [htake, List.replicate_succ']
      refine (ih hk').append ?_
      refine ObservationMachine.HasRunFrom.cons rfl ?_ (ObservationMachine.HasRunFrom.nil _)
      simp [expSpecOM, expSpecDelta, hk]
  have hreg : ∀ (b : Bool) (l : List (Option Bool)) (k : Fin m),
      l.length ≤ k.val → (∀ a ∈ l, a.isSome) →
      (expSpecOM m hm).HasRunFrom (.reg b k) l (List.replicate l.length none)
        (.reg b ⟨k.val - l.length, by omega⟩) := by
    intro b l
    induction l with
    | nil =>
      intro k _ _
      exact ObservationMachine.HasRunFrom.nil _
    | cons a as ih =>
      intro k hlen hall
      cases a with
      | none =>
        have := hall none (by simp)
        simp at this
      | some c =>
        have hkpos : 0 < k.val := by simp only [List.length_cons] at hlen; omega
        have hstep : ExpSpecState.reg b ⟨k.val - 1, by omega⟩ ∈
            (expSpecOM m hm).delta (.reg b k) (some c) := by
          simp [expSpecOM, expSpecDelta, hkpos]
        have hout : (expSpecOM m hm).out (.reg b k) (some c) = some none := by
          simp [expSpecOM, expSpecOut, hkpos]
        have hrest := ih ⟨k.val - 1, by omega⟩
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        have hidx : (⟨k.val - 1 - as.length, by omega⟩ : Fin m) =
            ⟨k.val - (some c :: as).length, by omega⟩ := by
          ext; simp only [List.length_cons]; omega
        rw [hidx] at hrest
        exact ObservationMachine.HasRunFrom.cons hout hstep hrest
  have hafter : ∀ (b : Bool) (r : ℕ) (hr : r < m),
      (expSpecOM m hm).HasRunFrom (.after b ⟨r, hr⟩)
        (List.replicate r (some false)) (List.replicate r none) (.after b ⟨0, by omega⟩) := by
    intro b r
    induction r with
    | zero =>
      intro _
      exact ObservationMachine.HasRunFrom.nil _
    | succ r ih =>
      intro hr
      rw [List.replicate_succ, List.replicate_succ]
      refine ObservationMachine.HasRunFrom.cons ?_ ?_ (ih (by omega))
      · simp [expSpecOM, expSpecOut]
      · simp [expSpecOM, expSpecDelta]
  let wFull := List.ofFn (fun j : Fin m => some (u j))
  have hsplit : wFull = wFull.take i.val ++ [some (u i)] ++ wFull.drop (i.val + 1) := by
    have h1 := (List.take_append_drop i.val wFull).symm
    have h2 : wFull.drop i.val = some (u i) :: wFull.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [wFull, i.isLt])]
      simp [wFull]
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have hr1 := hphase1 i.val i.isLt
  have hr2 : (expSpecOM m hm).HasRunFrom (.phase1 i) [some (u i)] [none]
      (.reg (u i) ⟨m - 1, by omega⟩) := by
    refine ObservationMachine.HasRunFrom.cons rfl ?_ (ObservationMachine.HasRunFrom.nil _)
    dsimp only [expSpecOM, expSpecDelta]
    split_ifs <;> simp
  have hdrop_len : (wFull.drop (i.val + 1)).length = m - 1 - i.val := by
    simp [wFull]; omega
  have hdrop_isSome : ∀ a ∈ wFull.drop (i.val + 1), a.isSome := by
    intro a ha
    have hmem := List.mem_of_mem_drop ha
    simp only [wFull, List.mem_ofFn] at hmem
    rcases hmem with ⟨j, rfl⟩
    rfl
  have hr3 := hreg (u i) (wFull.drop (i.val + 1)) ⟨m - 1, by omega⟩
    (by simp only [hdrop_len]; omega) hdrop_isSome
  have hfin_eq : (⟨m - 1 - (wFull.drop (i.val + 1)).length, by omega⟩ : Fin m) = i := by
    ext; simp only [hdrop_len]; omega
  rw [hfin_eq, hdrop_len] at hr3
  have hr4 : (expSpecOM m hm).HasRunFrom (.reg (u i) i) [none] [none] (.after (u i) i) :=
    ObservationMachine.HasRunFrom.cons rfl (by simp [expSpecOM, expSpecDelta])
      (ObservationMachine.HasRunFrom.nil _)
  have hr5 := hafter (u i) i.val i.isLt
  have hr6 : (expSpecOM m hm).HasRunFrom (.after (u i) ⟨0, by omega⟩)
      [some true] [some (u i)] .done :=
    ObservationMachine.HasRunFrom.cons (by simp [expSpecOM, expSpecOut])
      (by simp [expSpecOM, expSpecDelta]) (ObservationMachine.HasRunFrom.nil _)
  have hcomb := (((((hr1.append hr2).append hr3).append hr4).append hr5).append hr6)
  have hwin : wFull.take i.val ++ [some (u i)] ++ wFull.drop (i.val + 1) ++ [none] ++
      List.replicate i.val (some false) ++ [some true] =
      wFull ++ ([none] ++ List.replicate i.val (some false) ++ [some true]) := by
    rw [← hsplit]
    simp [List.append_assoc]
  have hzout : List.replicate i.val none ++ [none] ++ List.replicate (m - 1 - i.val) none ++
      [none] ++ List.replicate i.val none ++ [some (u i)] =
      List.replicate (m + 1 + i.val) none ++ [some (u i)] := by
    have hlen_rep : i.val + 1 + (m - 1 - i.val) + 1 + i.val = m + 1 + i.val := by omega
    simp only [show ([none] : List (Option Bool)) = List.replicate 1 none from rfl]
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
      hlen_rep]
  rw [hwin, hzout] at hcomb
  exact hcomb

/-- **Exponential state lower bound on implementations of `expSpecOM m hm`**: every completely
specified Mealy machine `T` implementing `expSpecOM m hm` has at least $2^m$ states. -/
theorem expSpecOM_impl_card_ge (m : ℕ) (hm : 2 ≤ m) {S_T : Type*} [Fintype S_T]
    (T : MealyMachine (Option Bool) (Option Bool) S_T)
    (himp : (expSpecOM m hm).Implements T) :
    2 ^ m ≤ Fintype.card S_T := by
  let f : (Fin m → Bool) → S_T := fun u => T.evalDelta (List.ofFn (fun j : Fin m => some (u j)))
  have hf_inj : Function.Injective f := by
    intro u v heq
    funext i
    by_contra hne
    let suf : List (Option Bool) := [none] ++ List.replicate i.val (some false) ++ [some true]
    have hu := himp _ _ _ (expSpecOM_hasRun_recall m hm u i)
    have hv := himp _ _ _ (expSpecOM_hasRun_recall m hm v i)
    rw [T.evalLambda_append] at hu hv
    have htail_eq : T.evalLambdaFrom (f u) suf = T.evalLambdaFrom (f v) suf :=
      congrArg (fun s => T.evalLambdaFrom s suf) heq
    have hlast_u : (T.evalLambdaFrom (f u) suf).getLast? = some (some (u i)) := by
      have hg := congrArg List.getLast? hu
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_concat] at hg
      exact hg
    have hlast_v : (T.evalLambdaFrom (f v) suf).getLast? = some (some (v i)) := by
      have hg := congrArg List.getLast? hv
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_concat] at hg
      exact hg
    rw [htail_eq, hlast_v] at hlast_u
    simp only [Option.some.injEq] at hlast_u
    exact hne hlast_u.symm
  have hle := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- **Lemma 2** (`\label{thm:big_spec}`, `main.tex:1204-1216`): there exist finite alphabets `Y, Z`
and a family of consistent, increasingly large OMs `{N_n}` of maximum degree `2` such that every
implementation `T_n` of `N_n` has size bounded below by an exponential function $c^{|N_n|}$
($c > 1$). -/
theorem lemma_big_spec :
    ∃ (Y Z : Type) (_ : Fintype Y) (_ : Fintype Z)
      (S : ℕ → Type) (_ : ∀ n, Fintype (S n))
      (N : ∀ n, ObservationMachine Y Z (S n))
      (c : ℝ), 1 < c ∧
      (∀ n, (N n).IsConsistent) ∧
      (∀ n, (N n).degree = 2) ∧
      (∀ n, Fintype.card (S n) < Fintype.card (S (n + 1))) ∧
      (∀ n {S_T : Type*} [Fintype S_T] (T : MealyMachine Y Z S_T),
        (N n).Implements T → c ^ (N n).size ≤ (Fintype.card S_T : ℝ)) := by
  refine ⟨Option Bool, Option Bool, inferInstance, inferInstance,
    fun n => ExpSpecState (n + 2), fun n => inferInstance,
    fun n => expSpecOM (n + 2) (by omega),
    (2 : ℝ) ^ ((1 : ℝ) / 17), ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.one_lt_rpow (by norm_num) (by norm_num)
  · intro n; exact expSpecOM_isConsistent (n + 2) (by omega)
  · intro n; exact expSpecOM_degree (n + 2) (by omega)
  · intro n
    rw [card_expSpecState, card_expSpecState]
    omega
  · intro n S_T _ T himp
    have hcard : 2 ^ (n + 2) ≤ Fintype.card S_T :=
      expSpecOM_impl_card_ge (n + 2) (by omega) T himp
    have hsize : (expSpecOM (n + 2) (by omega)).size ≤ 17 * (n + 2) :=
      expSpecOM_size_le (n + 2) (by omega)
    have hc1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 17) :=
      (Real.one_lt_rpow (by norm_num) (by norm_num)).le
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 17)) ^ (expSpecOM (n + 2) (by omega)).size ≤
        ((2 : ℝ) ^ ((1 : ℝ) / 17)) ^ (17 * (n + 2)) :=
      pow_le_pow_right₀ hc1 hsize
    have hsimp : ((2 : ℝ) ^ ((1 : ℝ) / 17)) ^ (17 * (n + 2)) = (2 : ℝ) ^ (n + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hmul : (1 : ℝ) / 17 * ((17 * (n + 2) : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hmul, Real.rpow_natCast]
    calc ((2 : ℝ) ^ ((1 : ℝ) / 17)) ^ (expSpecOM (n + 2) (by omega)).size
        ≤ (2 : ℝ) ^ (n + 2) := hsimp ▸ hpow
      _ = ((2 ^ (n + 2) : ℕ) : ℝ) := by norm_cast
      _ ≤ (Fintype.card S_T : ℝ) := by exact_mod_cast hcard

/-! ## Lemma 3: Splitting a Consistent OM into Head and Target -/

/-- Canonical edge-labeling selector `splitEdgeTarget N s y i`: maps index `i : Fin N.degree`
injectively onto the elements of `N.delta s y`, returning `none` for unused indices
(`main.tex:1251-1259`). -/
noncomputable def splitEdgeTarget {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) (s : S) (y : Y) (i : Fin N.degree) : Option S := by
  classical
  exact if h : i.val < Nat.card (N.delta s y) then
    some ((Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm ⟨i.val, h⟩).1
  else
    none

private theorem splitEdgeTarget_mem {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) {s t : S} {y : Y} {i : Fin N.degree}
    (h : splitEdgeTarget N s y i = some t) : t ∈ N.delta s y := by
  classical
  unfold splitEdgeTarget at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h
    subst h
    exact ((Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm ⟨i.val, hlt⟩).2

private theorem exists_splitEdgeTarget_eq {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) {s t : S} {y : Y} (ht : t ∈ N.delta s y) :
    ∃ i : Fin N.degree, splitEdgeTarget N s y i = some t := by
  classical
  let e : (N.delta s y) ≃ Fin (Nat.card (N.delta s y)) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let k : Fin (Nat.card (N.delta s y)) := e ⟨t, ht⟩
  have hle : Nat.card (N.delta s y) ≤ N.degree := N.natCard_delta_le_degree s y
  refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩, ?_⟩
  unfold splitEdgeTarget
  simp only [k.isLt, ↓reduceDIte, Option.some.injEq]
  have hidx : (⟨k.val, k.isLt⟩ : Fin (Nat.card (N.delta s y))) = k := Fin.ext rfl
  rw [hidx]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)

/-- Head machine `H` of the splitting construction (**Lemma 3**, `main.tex:1260-1273`). -/
noncomputable def splitHead {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) :
    MealyMachine (Y × Fin N.degree) (Option Y) (Option S) where
  delta s x :=
    match s with
    | none => none
    | some s₀ => splitEdgeTarget N s₀ x.1 x.2
  lambda s x :=
    match s with
    | none => none
    | some s₀ =>
      match splitEdgeTarget N s₀ x.1 x.2 with
      | some _ => some x.1
      | none => none
  init := some N.init

/-- Target machine `M` of the splitting construction (**Lemma 3**, `main.tex:1260-1273`). -/
noncomputable def splitTarget {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) :
    MealyMachine (Y × Fin N.degree) (Option Z) (Option S) where
  delta s x :=
    match s with
    | none => none
    | some s₀ => splitEdgeTarget N s₀ x.1 x.2
  lambda s x :=
    match s with
    | none => none
    | some s₀ =>
      match splitEdgeTarget N s₀ x.1 x.2 with
      | some _ => N.out s₀ x.1
      | none => none
  init := some N.init

/-- Characterization of joint outputs of `(splitHead N, splitTarget N)` (Appendix F,
`main.tex:1552-1573`). -/
private theorem split_outputs_decomp {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) (x : List (Y × Fin N.degree)) :
    (∃ w z t, N.HasRunFrom N.init w z t ∧
        (splitHead N).evalDelta x = some t ∧
        (splitTarget N).evalDelta x = some t ∧
        (splitHead N).evalLambda x = w.map some ∧
        (splitTarget N).evalLambda x = z.map some) ∨
    (∃ w z t k, N.HasRunFrom N.init w z t ∧
        (splitHead N).evalDelta x = none ∧
        (splitTarget N).evalDelta x = none ∧
        (splitHead N).evalLambda x = w.map some ++ List.replicate k none ∧
        (splitTarget N).evalLambda x = z.map some ++ List.replicate k none) := by
  induction x using List.reverseRecOn with
  | nil =>
    left
    exact ⟨[], [], N.init, ObservationMachine.HasRunFrom.nil N.init, rfl, rfl, rfl, rfl⟩
  | append_singleton xs a ih =>
    rcases ih with ⟨w, z, t, hrun, hdH, hdM, hlH, hlM⟩ |
      ⟨w, z, t, k, hrun, hdH, hdM, hlH, hlM⟩
    · rw [(splitHead N).evalDelta_append, (splitTarget N).evalDelta_append,
        (splitHead N).evalLambda_append, (splitTarget N).evalLambda_append,
        hdH, hdM, hlH, hlM]
      cases htar : splitEdgeTarget N t a.1 a.2 with
      | some t' =>
        left
        have hmem : t' ∈ N.delta t a.1 := splitEdgeTarget_mem N htar
        obtain ⟨o, ho⟩ := N.out_isSome_of_mem_delta hmem
        refine ⟨w ++ [a.1], z ++ [o], t',
          hrun.append (ObservationMachine.HasRunFrom.cons ho hmem
            (ObservationMachine.HasRunFrom.nil t')), ?_, ?_, ?_, ?_⟩
        · simp [splitHead, htar]
        · simp [splitTarget, htar]
        · simp [splitHead, htar]
        · simp [splitTarget, htar, ho]
      | none =>
        right
        refine ⟨w, z, t, 1, hrun, ?_, ?_, ?_, ?_⟩
        · simp [splitHead, htar]
        · simp [splitTarget, htar]
        · simp [splitHead, htar]
        · simp [splitTarget, htar]
    · right
      rw [(splitHead N).evalDelta_append, (splitTarget N).evalDelta_append,
        (splitHead N).evalLambda_append, (splitTarget N).evalLambda_append,
        hdH, hdM, hlH, hlM]
      refine ⟨w, z, t, k + 1, hrun, rfl, rfl, ?_, ?_⟩
      · simp [splitHead, List.replicate_succ', List.append_assoc]
      · simp [splitTarget, List.replicate_succ', List.append_assoc]

/-- Lifting any run of `N` to a label word `x : List (Y × Fin N.degree)` on which `splitHead N`
emits `w.map some` and `splitTarget N` emits `z.map some` (Appendix F, `main.tex:1540-1551`). -/
private theorem split_lift_run {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) {s t : S} {w : List Y} {z : List Z}
    (hrun : N.HasRunFrom s w z t) :
    ∃ x : List (Y × Fin N.degree),
      (splitHead N).evalLambdaFrom (some s) x = w.map some ∧
      (splitTarget N).evalLambdaFrom (some s) x = z.map some := by
  induction hrun with
  | nil s => exact ⟨[], rfl, rfl⟩
  | @cons s s' t y o ys zs ho hstep _ ih =>
    obtain ⟨i, hi⟩ := exists_splitEdgeTarget_eq N hstep
    obtain ⟨xs, hH, hM⟩ := ih
    refine ⟨(y, i) :: xs, ?_, ?_⟩
    · rw [MealyMachine.evalLambdaFrom_cons]
      have hlam : (splitHead N).lambda (some s) (y, i) = some y := by simp [splitHead, hi]
      have hdel : (splitHead N).delta (some s) (y, i) = some s' := by simp [splitHead, hi]
      rw [hlam, hdel, hH]; rfl
    · rw [MealyMachine.evalLambdaFrom_cons]
      have hlam : (splitTarget N).lambda (some s) (y, i) = some o := by simp [splitTarget, hi, ho]
      have hdel : (splitTarget N).delta (some s) (y, i) = some s' := by simp [splitTarget, hi]
      rw [hlam, hdel, hM]; rfl

private theorem map_some_append_replicate_none_inj {α : Type*}
    {w₁ w₂ : List α} {k₁ k₂ : ℕ}
    (h : w₁.map some ++ List.replicate k₁ none = w₂.map some ++ List.replicate k₂ none) :
    w₁ = w₂ ∧ k₁ = k₂ := by
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg := congrArg (fun l => l[w₁.length]?) h
      have hlt2 : w₁.length < (w₂.map some).length := by simpa using hlt
      rw [List.getElem?_append_right (by simp), List.getElem?_append_left hlt2] at hg
      simp only [List.length_map, Nat.sub_self, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some] at hg
      cases k₁ with
      | zero => simp at hg
      | succ k₁' => simp at hg
    · have hg := congrArg (fun l => l[w₂.length]?) h
      have hlt1 : w₂.length < (w₁.map some).length := by simpa using hgt
      rw [List.getElem?_append_left hlt1, List.getElem?_append_right (by simp)] at hg
      simp only [List.length_map, Nat.sub_self, List.getElem?_map,
        List.getElem?_eq_getElem hgt, Option.map_some] at hg
      cases k₂ with
      | zero => simp at hg
      | succ k₂' => simp at hg
  obtain ⟨hmap, hrep⟩ := List.append_inj h (by simp [hlen])
  refine ⟨List.map_injective_iff.mpr (Option.some_injective α) hmap, ?_⟩
  have hrl := congrArg List.length hrep
  simpa using hrl

/-- **Lemma 3** (`\label{thm:split}`, `main.tex:1223-1242`, Appendix F `\label{app:split}`):
for any consistent OM `N`, `(splitHead N, splitTarget N)` has state spaces of size $|S_N| + 1$,
is a feasible synthesis instance, and every solution `T` of $T \circ H \equiv M$ agrees with `N`
on all defined words $\Omega_N$. -/
theorem lemma_split.{u} {Y Z S : Type*} [Fintype S] [Fintype Y]
    (N : ObservationMachine Y Z S) (hcons : N.IsConsistent) :
    Fintype.card (Option S) = Fintype.card S + 1 ∧
    TailSynthesisFeasiblePred (splitHead N) (splitTarget N) ∧
    (∃ (m : ℕ) (T : MealyMachine (Option Y) (Option Z) (Fin m)),
      (T.cascade (splitHead N)).Equiv (splitTarget N)) ∧
    (∀ {S_T : Type u} (T : MealyMachine (Option Y) (Option Z) S_T),
      (T.cascade (splitHead N)).Equiv (splitTarget N) →
      ∀ w z t, N.HasRunFrom N.init w z t → T.evalLambda (w.map some) = z.map some) := by
  have hfeas : TailSynthesisFeasiblePred (splitHead N) (splitTarget N) := by
    intro x₁ x₂ hH
    have hd₁ : ∃ w₁ z₁ t₁ k₁, N.HasRunFrom N.init w₁ z₁ t₁ ∧
        (splitHead N).evalLambda x₁ = w₁.map some ++ List.replicate k₁ none ∧
        (splitTarget N).evalLambda x₁ = z₁.map some ++ List.replicate k₁ none := by
      rcases split_outputs_decomp N x₁ with ⟨w, z, t, hr, _, _, hlH, hlM⟩ |
        ⟨w, z, t, k, hr, _, _, hlH, hlM⟩
      · exact ⟨w, z, t, 0, hr, by simpa using hlH, by simpa using hlM⟩
      · exact ⟨w, z, t, k, hr, hlH, hlM⟩
    have hd₂ : ∃ w₂ z₂ t₂ k₂, N.HasRunFrom N.init w₂ z₂ t₂ ∧
        (splitHead N).evalLambda x₂ = w₂.map some ++ List.replicate k₂ none ∧
        (splitTarget N).evalLambda x₂ = z₂.map some ++ List.replicate k₂ none := by
      rcases split_outputs_decomp N x₂ with ⟨w, z, t, hr, _, _, hlH, hlM⟩ |
        ⟨w, z, t, k, hr, _, _, hlH, hlM⟩
      · exact ⟨w, z, t, 0, hr, by simpa using hlH, by simpa using hlM⟩
      · exact ⟨w, z, t, k, hr, hlH, hlM⟩
    rcases hd₁ with ⟨w₁, z₁, t₁, k₁, hr₁, hlH₁, hlM₁⟩
    rcases hd₂ with ⟨w₂, z₂, t₂, k₂, hr₂, hlH₂, hlM₂⟩
    rw [hlH₁, hlH₂] at hH
    obtain ⟨rfl, rfl⟩ := map_some_append_replicate_none_inj hH
    have hz : z₁ = z₂ := hcons w₁ z₁ z₂ t₁ t₂ hr₁ hr₂
    rw [hlM₁, hlM₂, hz]
  refine ⟨Fintype.card_option, hfeas, ?_, ?_⟩
  · obtain ⟨m, T, _, heq⟩ := exists_tail_card_le_pow (splitHead N) (splitTarget N) hfeas
    exact ⟨m, T, heq⟩
  · intro S_T T heq w z t hrun
    obtain ⟨x, hxH, hxM⟩ := split_lift_run N hrun
    have h := heq x
    rw [T.cascade_evalLambda] at h
    change T.evalLambda ((splitHead N).evalLambdaFrom (some N.init) x) =
      (splitTarget N).evalLambdaFrom (some N.init) x at h
    rw [hxH, hxM] at h
    exact h

/-! ## Theorem 3: Product-Exponent Disproof and Sharp Repair -/

/-- **Disproof of the literal product-size exponential lower bound** (`\label{thm:lower_bound}`,
`main.tex:1182`): because every feasible instance `(H, M)` admits a solution `T` of size at most
$(|S_M| + 1)^{|S_H|}$ (`exists_tail_card_le_pow`), for any base $c > 1$, constant $a > 0$, and
any feasible families $\{H_n\}, \{M_n\}$ with $|S_{M_n}| \to \infty$, it is impossible that every
solution $T_n$ satisfies $a \cdot c^{|S_{M_n}| \cdot |S_{H_n}|} \le |S_{T_n}|$. -/
theorem not_exp_lower_bound_in_product_size {X Y Z : Type*} [Nonempty Z]
    {S_H S_M : ℕ → Type*} [∀ n, Fintype (S_H n)] [∀ n, Fintype (S_M n)]
    (H : ∀ n, MealyMachine X Y (S_H n)) (M : ∀ n, MealyMachine X Z (S_M n))
    (hfeas : ∀ n, TailSynthesisFeasiblePred (H n) (M n))
    (hgrow : Filter.Tendsto (fun n => Fintype.card (S_M n)) Filter.atTop Filter.atTop)
    {c a : ℝ} (hc : 1 < c) (ha : 0 < a) :
    ¬ (∀ n (m : ℕ) (T : MealyMachine Y Z (Fin m)),
        (T.cascade (H n)).Equiv (M n) →
        a * c ^ (Fintype.card (S_M n) * Fintype.card (S_H n)) ≤ (m : ℝ)) := by
  intro hlb
  have hc0 : 0 < c := by linarith
  have hlim : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / c ^ k)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hc
    have h2 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / c ^ k) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hc
      simpa using h0
    have hsum := h1.add h2
    simp only [add_zero, pow_one] at hsum
    refine hsum.congr fun k => ?_
    push_cast
    ring
  have hcomp := hlim.comp hgrow
  have hev : ∀ᶠ n in Filter.atTop,
      (((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n)) < min 1 a :=
    Filter.Tendsto.eventually_lt_const (lt_min one_pos ha) hcomp
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨m, T, hcard, heq⟩ := exists_tail_card_le_pow (H n) (M n) (hfeas n)
  have hbound := hlb n m T heq
  have hhpos : 1 ≤ Fintype.card (S_H n) :=
    Fintype.card_pos_iff.mpr ⟨(H n).init⟩
  have hratio_nonneg :
      0 ≤ ((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc0.le _)
  have hratio_lt1 :
      ((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n) < 1 :=
    lt_of_lt_of_le hn (min_le_left _ _)
  have hratio_lta :
      ((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n) < a :=
    lt_of_lt_of_le hn (min_le_right _ _)
  have hpow_lt :
      (((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n)) ^
        Fintype.card (S_H n) < a := by
    calc (((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n)) ^
            Fintype.card (S_H n)
        ≤ (((Fintype.card (S_M n) + 1 : ℕ) : ℝ) / c ^ Fintype.card (S_M n)) ^ 1 :=
          pow_le_pow_of_le_one hratio_nonneg hratio_lt1.le hhpos
      _ < a := by simpa using hratio_lta
  have hdenom_pos : 0 < (c ^ Fintype.card (S_M n)) ^ Fintype.card (S_H n) :=
    pow_pos (pow_pos hc0 _) _
  have hlt : (((Fintype.card (S_M n) + 1 : ℕ) : ℝ)) ^ Fintype.card (S_H n) <
      a * c ^ (Fintype.card (S_M n) * Fintype.card (S_H n)) := by
    rw [div_pow, div_lt_iff₀ hdenom_pos] at hpow_lt
    simpa [pow_mul] using hpow_lt
  have hcard_real : (m : ℝ) ≤
      (((Fintype.card (S_M n) + 1 : ℕ) : ℝ)) ^ Fintype.card (S_H n) := by
    exact_mod_cast hcard
  linarith

/-- **Theorem 3 (sharp repair)** (`\label{thm:lower_bound}`, `main.tex:1173-1183`):
there exist fixed finite alphabets `X, Y, Z` and strictly increasing families of Mealy machines
`{H_n}` (from `X` to `Y`) and `{M_n}` (from `X` to `Z`) such that each synthesis instance
`(H_n, M_n)` is feasible, every solution `T_n` of $T_n \circ H_n \equiv M_n$ has at least
$2^{n+2}$ states, and its size is bounded below by an exponential function of the combined input
size $|S_{H_n}| + |S_{M_n}|$ (specifically $a \cdot c^{|S_{H_n}| + |S_{M_n}|} \le |S_{T_n}|$ with
$c = 2^{1/10} > 1$ and $a = 2^{-2/5} > 0$, as well as $2^{\Omega(\sqrt{|S_{M_n}| |S_{H_n}|})}$). -/
theorem tail_synthesis_exponential_lower_bound :
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
      (S : ℕ → Type) (_ : ∀ n, Fintype (S n))
      (H : ∀ n, MealyMachine X Y (S n))
      (M : ∀ n, MealyMachine X Z (S n))
      (c a : ℝ), 1 < c ∧ 0 < a ∧
      (∀ n, Fintype.card (S n) < Fintype.card (S (n + 1))) ∧
      (∀ n, TailSynthesisFeasiblePred (H n) (M n)) ∧
      (∀ n, ∃ (S_T : Type) (_ : Fintype S_T) (T : MealyMachine Y Z S_T),
        (T.cascade (H n)).Equiv (M n)) ∧
      (∀ n {S_T : Type*} [Fintype S_T] (T : MealyMachine Y Z S_T),
        (T.cascade (H n)).Equiv (M n) →
        2 ^ (n + 2) ≤ Fintype.card S_T ∧
        a * c ^ (Fintype.card (S n) + Fintype.card (S n)) ≤ (Fintype.card S_T : ℝ)) := by
  let N : ∀ n, ObservationMachine (Option Bool) (Option Bool) (ExpSpecState (n + 2)) :=
    fun n => expSpecOM (n + 2) (by omega)
  have hdeg : ∀ n, (N n).degree = 2 := fun n => expSpecOM_degree (n + 2) (by omega)
  let eDeg : ∀ n, Fin 2 ≃ Fin (N n).degree := fun n => Equiv.cast (by rw [hdeg n])
  let H : ∀ n, MealyMachine (Option Bool × Fin 2) (Option (Option Bool))
      (Option (ExpSpecState (n + 2))) :=
    fun n =>
      { delta := fun s x => (splitHead (N n)).delta s (x.1, eDeg n x.2)
        lambda := fun s x => (splitHead (N n)).lambda s (x.1, eDeg n x.2)
        init := (splitHead (N n)).init }
  let M : ∀ n, MealyMachine (Option Bool × Fin 2) (Option (Option Bool))
      (Option (ExpSpecState (n + 2))) :=
    fun n =>
      { delta := fun s x => (splitTarget (N n)).delta s (x.1, eDeg n x.2)
        lambda := fun s x => (splitTarget (N n)).lambda s (x.1, eDeg n x.2)
        init := (splitTarget (N n)).init }
  have hH_eval : ∀ n (w : List (Option Bool × Fin 2)),
      (H n).evalLambda w = (splitHead (N n)).evalLambda (w.map fun x => (x.1, eDeg n x.2)) := by
    intro n w
    suffices ∀ s (w : List (Option Bool × Fin 2)),
        (H n).evalLambdaFrom s w =
          (splitHead (N n)).evalLambdaFrom s (w.map fun x => (x.1, eDeg n x.2)) from
      this (H n).init w
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a as ih => simp [H, ih]
  have hM_eval : ∀ n (w : List (Option Bool × Fin 2)),
      (M n).evalLambda w = (splitTarget (N n)).evalLambda (w.map fun x => (x.1, eDeg n x.2)) := by
    intro n w
    suffices ∀ s (w : List (Option Bool × Fin 2)),
        (M n).evalLambdaFrom s w =
          (splitTarget (N n)).evalLambdaFrom s (w.map fun x => (x.1, eDeg n x.2)) from
      this (M n).init w
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a as ih => simp [M, ih]
  have hfeas_all : ∀ n, TailSynthesisFeasiblePred (H n) (M n) := by
    intro n x₁ x₂ hH
    have hsplit := (lemma_split.{0} (N n) (expSpecOM_isConsistent (n + 2) (by omega))).2.1
    rw [hH_eval, hH_eval] at hH
    rw [hM_eval, hM_eval]
    exact hsplit _ _ hH
  refine ⟨Option Bool × Fin 2, Option (Option Bool), Option (Option Bool),
    inferInstance, inferInstance, inferInstance,
    fun n => Option (ExpSpecState (n + 2)), fun n => inferInstance,
    H, M, (2 : ℝ) ^ ((1 : ℝ) / 10), (2 : ℝ) ^ (-(2 : ℝ) / 5),
    Real.one_lt_rpow (by norm_num) (by norm_num),
    Real.rpow_pos_of_pos (by norm_num) _, ?_, hfeas_all, ?_, ?_⟩
  · intro n
    rw [Fintype.card_option, Fintype.card_option, card_expSpecState, card_expSpecState]
    omega
  · intro n
    exact (exists_tail_iff_output_determined.{0} (H n) (M n)).mpr (hfeas_all n)
  · intro n S_T _ T heq
    have heq' : (T.cascade (splitHead (N n))).Equiv (splitTarget (N n)) := by
      intro w
      let w' := w.map fun x => (x.1, (eDeg n).symm x.2)
      have hmap : w'.map (fun x => (x.1, eDeg n x.2)) = w := by
        simp [w', List.map_map, Function.comp_def]
      have hw' := heq w'
      rw [T.cascade_evalLambda, hH_eval, hM_eval, hmap] at hw'
      simpa [T.cascade_evalLambda] using hw'
    have hagree := (lemma_split (N n) (expSpecOM_isConsistent (n + 2) (by omega))).2.2.2 T heq'
    let T' : MealyMachine (Option Bool) (Option Bool) S_T :=
      { delta := fun s y => T.delta s (some y)
        lambda := fun s y => (T.lambda s (some y)).getD none
        init := T.init }
    have hT'_eval : ∀ w : List (Option Bool),
        (T.evalLambda (w.map some)).map (fun o => o.getD none) = T'.evalLambda w := by
      intro w
      suffices ∀ s (w : List (Option Bool)),
          (T.evalLambdaFrom s (w.map some)).map (fun o => o.getD none) = T'.evalLambdaFrom s w from
        this T.init w
      intro s w
      induction w generalizing s with
      | nil => rfl
      | cons y ys ih => simp [T', ih]
    have himp : (N n).Implements T' := by
      intro w z t hrun
      have h1 := hagree w z t hrun
      have h2 := congrArg (List.map fun o : Option (Option Bool) => o.getD none) h1
      rw [hT'_eval] at h2
      simpa [List.map_map] using h2
    have hge : 2 ^ (n + 2) ≤ Fintype.card S_T :=
      expSpecOM_impl_card_ge (n + 2) (by omega) T' himp
    refine ⟨hge, ?_⟩
    have hcard_sum : Fintype.card (Option (ExpSpecState (n + 2))) +
        Fintype.card (Option (ExpSpecState (n + 2))) = 10 * (n + 2) + 4 := by
      rw [Fintype.card_option, card_expSpecState]
      omega
    rw [hcard_sum]
    have hexp_eq : (2 : ℝ) ^ (-(2 : ℝ) / 5) *
        ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 * (n + 2) + 4) = (2 : ℝ) ^ (n + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      have hmul : -(2 : ℝ) / 5 + (1 : ℝ) / 10 * ((10 * (n + 2) + 4 : ℕ) : ℝ) =
          ((n + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hmul, Real.rpow_natCast]
    rw [hexp_eq]
    exact_mod_cast hge

end Papers.arxiv_2105_10292
