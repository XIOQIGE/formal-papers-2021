module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Computability.Language
public import Mathlib.Computability.Primrec.List

/-!
# Finite transducers and rational relations

This module formalizes the foundational definitions and closure properties of finite transducers
and rational relations from Section 2 of Vesa Halava,
*Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
(`arXiv:2111.15420`, `main.tex:127-192`).

## Main definitions

- `Papers.arxiv_2111_15420.FiniteTransducer`: finite transducers over alphabets `α` and `β`.
- `Papers.arxiv_2111_15420.FiniteTransducer.relation`: the relation `O(T) ⊆ α* × β*`.
- `Papers.arxiv_2111_15420.FiniteTransducer.acceptedLanguage`: accepted language `L(T) ⊆ α*`.
- `Papers.arxiv_2111_15420.IsRationalRelation`: rational relations `Rat(α* × β*)`.

## Main results

- `Papers.arxiv_2111_15420.IsRationalRelation.union`,
  `Papers.arxiv_2111_15420.IsRationalRelation.mul`,
  `Papers.arxiv_2111_15420.IsRationalRelation.star`: closure of rational relations under
  union, concatenation, and Kleene star (`main.tex:174-191`).
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### Finite transducers and rational relations -/

/-- A finite transducer `(Q, Σ, Δ, E, q₀, F)` with finite state set represented in `ℕ`,
initial state `init`, finite list of final states `final`, and finite list of transitions
`(q, a, b, q') ∈ Q × Σ* × Δ* × Q` (`main.tex:133-147`). -/
@[ext]
structure FiniteTransducer (α β : Type*) where
  /-- Initial state `q₀`. -/
  init : ℕ
  /-- Finite list of final states `F`. -/
  final : List ℕ
  /-- Finite list of transitions `(q, a, b, q')`. -/
  transitions : List (ℕ × List α × List β × ℕ)
  deriving DecidableEq

namespace FiniteTransducer

variable {α β γ : Type*}

/-- Tuple equivalence for primitive-recursive encoding of finite transducers. -/
def equivProd :
    FiniteTransducer α β ≃ ℕ × List ℕ × List (ℕ × List α × List β × ℕ) where
  toFun T := (T.init, T.final, T.transitions)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Primcodable α] [Primcodable β] : Primcodable (FiniteTransducer α β) :=
  Primcodable.ofEquiv _ equivProd

/-- A valid run of finite transducer `T` from state `q` to state `q'` reading `w` and
outputting `y`. -/
inductive Run (T : FiniteTransducer α β) : ℕ → List α → List β → ℕ → Prop where
  | nil (q : ℕ) : Run T q [] [] q
  | cons {q q₁ q₂ : ℕ} {a w : List α} {b y : List β} :
      (q, a, b, q₁) ∈ T.transitions →
      Run T q₁ w y q₂ →
      Run T q (a ++ w) (b ++ y) q₂

/-- Concatenation of two transducer runs. -/
theorem Run.append {T : FiniteTransducer α β} {q₁ q₂ q₃ : ℕ} {w₁ w₂ : List α} {y₁ y₂ : List β}
    (h₁ : T.Run q₁ w₁ y₁ q₂) (h₂ : T.Run q₂ w₂ y₂ q₃) :
    T.Run q₁ (w₁ ++ w₂) (y₁ ++ y₂) q₃ := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons htr _ ih =>
    simpa [List.append_assoc] using Run.cons htr (ih h₂)

/-- The relation `O(T) ⊆ Σ* × Δ*` recognized by finite transducer `T` (`main.tex:153-162`). -/
def relation (T : FiniteTransducer α β) : Set (List α × List β) :=
  { p | ∃ qf ∈ T.final, T.Run T.init p.1 p.2 qf }

/-- Membership characterization of `FiniteTransducer.relation`. -/
theorem mem_relation_iff {T : FiniteTransducer α β} {w : List α} {y : List β} :
    (w, y) ∈ T.relation ↔ ∃ qf ∈ T.final, T.Run T.init w y qf :=
  Iff.rfl

/-- `FiniteTransducer` instantiates Cslib's `Cslib.Automata.Transducer` interface. -/
instance {α β : Type _} : Cslib.Automata.Transducer (FiniteTransducer α β) α β where
  Translates T w y := (w, y) ∈ T.relation

/-- The language `L(T) ⊆ Σ*` accepted by finite transducer `T` (`main.tex:164-168`). -/
def acceptedLanguage (T : FiniteTransducer α β) : Language α :=
  { w | ∃ y : List β, (w, y) ∈ T.relation }

/-- Membership characterization of `FiniteTransducer.acceptedLanguage`. -/
theorem mem_acceptedLanguage_iff {T : FiniteTransducer α β} {w : List α} :
    w ∈ T.acceptedLanguage ↔ ∃ y : List β, (w, y) ∈ T.relation :=
  Iff.rfl

end FiniteTransducer

/-! ### Operations on word-pair relations and rational relations -/

/-- A subset of `Σ* × Δ*` is a rational relation if it is recognized by some finite transducer
(`main.tex:170-172`). -/
def IsRationalRelation {α β : Type*} (R : Set (List α × List β)) : Prop :=
  ∃ T : FiniteTransducer α β, T.relation = R

/-- Product (concatenation) `A · B` of two relations on words (`main.tex:176-177`). -/
def relMul {α β : Type*} (A B : Set (List α × List β)) : Set (List α × List β) :=
  { p | ∃ w₁ w₂ y₁ y₂, (w₁, y₁) ∈ A ∧ (w₂, y₂) ∈ B ∧ p.1 = w₁ ++ w₂ ∧ p.2 = y₁ ++ y₂ }

/-- `n`-th power `U^n` of a relation on words (`main.tex:190-191`). -/
def relPow {α β : Type*} (U : Set (List α × List β)) : ℕ → Set (List α × List β)
  | 0 => {([], [])}
  | n + 1 => relMul U (relPow U n)

/-- Kleene star `U* = ⋃_{i ≥ 0} U^i` of a relation on words (`main.tex:185-191`). -/
def relStar {α β : Type*} (U : Set (List α × List β)) : Set (List α × List β) :=
  ⋃ i : ℕ, relPow U i

/-- Kleene plus `U+ = U · U*` of a relation on words. -/
def relPlus {α β : Type*} (U : Set (List α × List β)) : Set (List α × List β) :=
  relMul U (relStar U)

/-- Membership characterization of `relMul`. -/
theorem mem_relMul_iff {α β : Type*} {A B : Set (List α × List β)} {w : List α} {y : List β} :
    (w, y) ∈ relMul A B ↔
      ∃ w₁ w₂ y₁ y₂, (w₁, y₁) ∈ A ∧ (w₂, y₂) ∈ B ∧ w = w₁ ++ w₂ ∧ y = y₁ ++ y₂ :=
  Iff.rfl

/-- Membership characterization of `relStar`. -/
theorem mem_relStar_iff {α β : Type*} {U : Set (List α × List β)} {p : List α × List β} :
    p ∈ relStar U ↔ ∃ n : ℕ, p ∈ relPow U n :=
  Set.mem_iUnion

/-- Membership characterization of `relPlus`. -/
theorem mem_relPlus_iff {α β : Type*} {U : Set (List α × List β)} {w : List α} {y : List β} :
    (w, y) ∈ relPlus U ↔ (w, y) ∈ relMul U (relStar U) :=
  Iff.rfl

/-- Base case for `relStar`. -/
theorem nil_mem_relStar {α β : Type*} {U : Set (List α × List β)} :
    (([] : List α), ([] : List β)) ∈ relStar U :=
  Set.mem_iUnion.mpr ⟨0, rfl⟩

/-- Step closure of `relStar`. -/
theorem relMul_mem_relStar {α β : Type*} {U : Set (List α × List β)}
    {w₁ w₂ : List α} {y₁ y₂ : List β}
    (h₁ : (w₁, y₁) ∈ U) (h₂ : (w₂, y₂) ∈ relStar U) :
    (w₁ ++ w₂, y₁ ++ y₂) ∈ relStar U := by
  rcases Set.mem_iUnion.mp h₂ with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n + 1, w₁, w₂, y₁, y₂, h₁, hn, rfl, rfl⟩

/-- Transitivity (concatenation closure) of `relStar`. -/
theorem relStar_append {α β : Type*} {U : Set (List α × List β)}
    {w₁ w₂ : List α} {y₁ y₂ : List β}
    (h₁ : (w₁, y₁) ∈ relStar U) (h₂ : (w₂, y₂) ∈ relStar U) :
    (w₁ ++ w₂, y₁ ++ y₂) ∈ relStar U := by
  rcases Set.mem_iUnion.mp h₁ with ⟨n, hn⟩
  clear h₁
  induction n generalizing w₁ y₁ with
  | zero =>
    have hp : w₁ = [] ∧ y₁ = [] := Prod.mk.inj hn
    simpa [hp.1, hp.2] using h₂
  | succ n ih =>
    rcases hn with ⟨u₁, u₂, v₁, v₂, hu₁, hu₂, rfl, rfl⟩
    simpa [List.append_assoc] using relMul_mem_relStar hu₁ (ih hu₂)

/-- `relStar` characterizes lists of pairs drawn from `U`. -/
theorem mem_relStar_iff_exists_list {α β : Type*} {U : Set (List α × List β)}
    {w : List α} {y : List β} :
    (w, y) ∈ relStar U ↔
      ∃ ps : List (List α × List β), (∀ p ∈ ps, p ∈ U) ∧
        w = (ps.map Prod.fst).flatten ∧ y = (ps.map Prod.snd).flatten := by
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
    clear h
    induction n generalizing w y with
    | zero =>
      have hp : w = [] ∧ y = [] := Prod.mk.inj hn
      exact ⟨[], by simp, hp.1, hp.2⟩
    | succ n ih =>
      rcases hn with ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
      rcases ih h₂ with ⟨ps, hps, rfl, rfl⟩
      refine ⟨(w₁, y₁) :: ps, ?_, by simp, by simp⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h₁
      · exact hps p hp'
  · rintro ⟨ps, hps, rfl, rfl⟩
    induction ps with
    | nil => exact nil_mem_relStar
    | cons p ps ih =>
      have h₁ : p ∈ U := hps p List.mem_cons_self
      have h₂ : ((ps.map Prod.fst).flatten, (ps.map Prod.snd).flatten) ∈ relStar U :=
        ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      simpa using relMul_mem_relStar h₁ h₂

/-- `relPlus` characterizes nonempty lists of pairs drawn from `U`. -/
theorem mem_relPlus_iff_exists_list {α β : Type*} {U : Set (List α × List β)}
    {w : List α} {y : List β} :
    (w, y) ∈ relPlus U ↔
      ∃ ps : List (List α × List β), ps ≠ [] ∧ (∀ p ∈ ps, p ∈ U) ∧
        w = (ps.map Prod.fst).flatten ∧ y = (ps.map Prod.snd).flatten := by
  constructor
  · rintro ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
    rcases mem_relStar_iff_exists_list.mp h₂ with ⟨ps, hps, rfl, rfl⟩
    refine ⟨(w₁, y₁) :: ps, List.cons_ne_nil _ _, ?_, by simp, by simp⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h₁
    · exact hps p hp'
  · rintro ⟨ps, hne, hps, rfl, rfl⟩
    rcases List.exists_cons_of_ne_nil hne with ⟨⟨w₁, y₁⟩, ps', rfl⟩
    refine ⟨w₁, (ps'.map Prod.fst).flatten, y₁, (ps'.map Prod.snd).flatten,
      hps _ List.mem_cons_self, ?_, by simp, by simp⟩
    exact mem_relStar_iff_exists_list.mpr
      ⟨ps', fun q hq => hps q (List.mem_cons_of_mem _ hq), rfl, rfl⟩

/-! ### Explicit finite-transducer constructions and closure properties -/

namespace FiniteTransducer

variable {α β γ : Type*}

/-- Shift every state index in a transition list by a function `f : ℕ → ℕ`. -/
def mapStates (f : ℕ → ℕ) (ts : List (ℕ × List α × List β × ℕ)) :
    List (ℕ × List α × List β × ℕ) :=
  ts.map fun t => (f t.1, t.2.1, t.2.2.1, f t.2.2.2)

private theorem run_mapStates_of_run {T : FiniteTransducer α β} {f : ℕ → ℕ}
    {T' : FiniteTransducer α β}
    (hsub : ∀ t ∈ mapStates f T.transitions, t ∈ T'.transitions)
    {q₁ q₂ : ℕ} {w : List α} {y : List β} (h : T.Run q₁ w y q₂) :
    T'.Run (f q₁) w y (f q₂) := by
  induction h with
  | nil q => exact Run.nil (f q)
  | cons htr _ ih =>
    refine Run.cons (hsub _ ?_) ih
    exact List.mem_map.mpr ⟨_, htr, rfl⟩

/-- Empty finite transducer recognizing `∅`. -/
def empty : FiniteTransducer α β :=
  ⟨0, [], []⟩

/-- `empty` recognizes the empty relation. -/
@[simp]
theorem relation_empty : (empty : FiniteTransducer α β).relation = ∅ := by
  ext ⟨w, y⟩
  simp [relation, empty]

/-- Finite transducer recognizing a finite list of word pairs. -/
def ofPairs (ps : List (List α × List β)) : FiniteTransducer α β :=
  ⟨0, [1], ps.map fun p => (0, p.1, p.2, 1)⟩

/-- `ofPairs ps` recognizes exactly the set of pairs in `ps`. -/
theorem relation_ofPairs (ps : List (List α × List β)) :
    (ofPairs ps).relation = { p | p ∈ ps } := by
  ext ⟨w, y⟩
  simp only [relation, ofPairs, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
  constructor
  · intro h
    cases h with
    | cons htr hrest =>
      rcases List.mem_map.mp htr with ⟨⟨a, b⟩, hab, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨-, rfl, rfl, h1⟩
      subst h1
      cases hrest with
      | nil => simpa using hab
      | cons htr2 _ =>
        rcases List.mem_map.mp htr2 with ⟨_, _, heq2⟩
        simp at heq2
  · intro h
    have htr : (0, w, y, 1) ∈ ps.map (fun p => (0, p.1, p.2, 1)) :=
      List.mem_map.mpr ⟨(w, y), h, rfl⟩
    simpa using Run.cons htr (Run.nil 1)

/-- Disjoint-state union of two finite transducers (`main.tex:179-181`). -/
def union (T₁ T₂ : FiniteTransducer α β) : FiniteTransducer α β where
  init := 0
  final := T₁.final.map (fun q => 2 * q + 1) ++ T₂.final.map (fun q => 2 * q + 2)
  transitions :=
    (0, [], [], 2 * T₁.init + 1) ::
    (0, [], [], 2 * T₂.init + 2) ::
    (mapStates (fun q => 2 * q + 1) T₁.transitions ++
      mapStates (fun q => 2 * q + 2) T₂.transitions)

private theorem run_union_odd {T₁ T₂ : FiniteTransducer α β}
    {q₁ q₂ : ℕ} {w : List α} {y : List β}
    (h : (T₁.union T₂).Run q₁ w y q₂) :
    ∀ k₁, q₁ = 2 * k₁ + 1 → ∃ k₂, q₂ = 2 * k₂ + 1 ∧ T₁.Run k₁ w y k₂ := by
  induction h with
  | nil q =>
    intro k₁ hq
    exact ⟨k₁, hq, Run.nil k₁⟩
  | cons htr _ ih =>
    intro k₁ hq
    simp only [union, List.mem_cons, List.mem_append, mapStates, List.mem_map] at htr
    rcases htr with heq | heq | ⟨⟨s, a', b', t⟩, hmem, heq⟩ | ⟨⟨s, a', b', t⟩, hmem, heq⟩
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hs, rfl, rfl, rfl⟩
      have hsk : s = k₁ := by omega
      subst hsk
      rcases ih t rfl with ⟨k₂, rfl, hrun⟩
      exact ⟨k₂, rfl, Run.cons hmem hrun⟩
    · simp only [Prod.mk.injEq] at heq; omega

private theorem run_union_even {T₁ T₂ : FiniteTransducer α β}
    {q₁ q₂ : ℕ} {w : List α} {y : List β}
    (h : (T₁.union T₂).Run q₁ w y q₂) :
    ∀ k₁, q₁ = 2 * k₁ + 2 → ∃ k₂, q₂ = 2 * k₂ + 2 ∧ T₂.Run k₁ w y k₂ := by
  induction h with
  | nil q =>
    intro k₁ hq
    exact ⟨k₁, hq, Run.nil k₁⟩
  | cons htr _ ih =>
    intro k₁ hq
    simp only [union, List.mem_cons, List.mem_append, mapStates, List.mem_map] at htr
    rcases htr with heq | heq | ⟨⟨s, a', b', t⟩, hmem, heq⟩ | ⟨⟨s, a', b', t⟩, hmem, heq⟩
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hs, rfl, rfl, rfl⟩
      have hsk : s = k₁ := by omega
      subst hsk
      rcases ih t rfl with ⟨k₂, rfl, hrun⟩
      exact ⟨k₂, rfl, Run.cons hmem hrun⟩

/-- `T₁.union T₂` recognizes `T₁.relation ∪ T₂.relation`. -/
theorem relation_union (T₁ T₂ : FiniteTransducer α β) :
    (T₁.union T₂).relation = T₁.relation ∪ T₂.relation := by
  ext ⟨w, y⟩
  simp only [relation, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    cases hrun with
    | nil =>
      simp only [union, List.mem_append, List.mem_map] at hqf
      rcases hqf with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    | cons htr hrest =>
      simp only [union, List.mem_cons, List.mem_append, mapStates, List.mem_map] at htr
      rcases htr with heq | heq | ⟨⟨s, _, _, _⟩, _, heq⟩ | ⟨⟨s, _, _, _⟩, _, heq⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨-, rfl, rfl, rfl⟩
        rcases run_union_odd hrest T₁.init rfl with ⟨k₂, hqf2, hrun1⟩
        simp only [union, List.mem_append, List.mem_map] at hqf
        rcases hqf with ⟨q, hq, hqeq⟩ | ⟨q, _, hqeq⟩
        · have hk : q = k₂ := by omega
          subst hk
          exact Or.inl ⟨q, hq, by simpa using hrun1⟩
        · omega
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨-, rfl, rfl, rfl⟩
        rcases run_union_even hrest T₂.init rfl with ⟨k₂, hqf2, hrun2⟩
        simp only [union, List.mem_append, List.mem_map] at hqf
        rcases hqf with ⟨q, _, hqeq⟩ | ⟨q, hq, hqeq⟩
        · omega
        · have hk : q = k₂ := by omega
          subst hk
          exact Or.inr ⟨q, hq, by simpa using hrun2⟩
      · simp only [Prod.mk.injEq] at heq; omega
      · simp only [Prod.mk.injEq] at heq; omega
  · rintro (⟨qf, hqf, hrun⟩ | ⟨qf, hqf, hrun⟩)
    · refine ⟨2 * qf + 1, ?_, ?_⟩
      · simp only [union, List.mem_append, List.mem_map]
        exact Or.inl ⟨qf, hqf, rfl⟩
      · have h1 : (T₁.union T₂).Run (2 * T₁.init + 1) w y (2 * qf + 1) :=
          run_mapStates_of_run (f := fun q => 2 * q + 1) (fun t ht => by simp [union, ht]) hrun
        simpa using Run.cons (a := []) (b := []) (q₁ := 2 * T₁.init + 1) (by simp [union]) h1
    · refine ⟨2 * qf + 2, ?_, ?_⟩
      · simp only [union, List.mem_append, List.mem_map]
        exact Or.inr ⟨qf, hqf, rfl⟩
      · have h2 : (T₁.union T₂).Run (2 * T₂.init + 2) w y (2 * qf + 2) :=
          run_mapStates_of_run (f := fun q => 2 * q + 2) (fun t ht => by simp [union, ht]) hrun
        simpa using Run.cons (a := []) (b := []) (q₁ := 2 * T₂.init + 2) (by simp [union]) h2

/-- Concatenation (product) of two finite transducers (`main.tex:181-183`). -/
def concat (T₁ T₂ : FiniteTransducer α β) : FiniteTransducer α β where
  init := 2 * T₁.init + 1
  final := T₂.final.map (fun q => 2 * q + 2)
  transitions :=
    mapStates (fun q => 2 * q + 1) T₁.transitions ++
    mapStates (fun q => 2 * q + 2) T₂.transitions ++
    T₁.final.map (fun q => (2 * q + 1, [], [], 2 * T₂.init + 2))

private theorem run_concat_even {T₁ T₂ : FiniteTransducer α β}
    {q₁ q₂ : ℕ} {w : List α} {y : List β}
    (h : (T₁.concat T₂).Run q₁ w y q₂) :
    ∀ k₁, q₁ = 2 * k₁ + 2 → ∃ k₂, q₂ = 2 * k₂ + 2 ∧ T₂.Run k₁ w y k₂ := by
  induction h with
  | nil q =>
    intro k₁ hq
    exact ⟨k₁, hq, Run.nil k₁⟩
  | cons htr _ ih =>
    intro k₁ hq
    simp only [concat, List.mem_append, mapStates, List.mem_map] at htr
    rcases htr with (⟨⟨s, _, _, _⟩, _, heq⟩ | ⟨⟨s, a', b', t⟩, hmem, heq⟩) | ⟨_, _, heq⟩
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hs, rfl, rfl, rfl⟩
      have hsk : s = k₁ := by omega
      subst hsk
      rcases ih t rfl with ⟨k₂, rfl, hrun⟩
      exact ⟨k₂, rfl, Run.cons hmem hrun⟩
    · simp only [Prod.mk.injEq] at heq; omega

private theorem run_concat_odd_to_even {T₁ T₂ : FiniteTransducer α β}
    {q₁ q₂ : ℕ} {w : List α} {y : List β}
    (h : (T₁.concat T₂).Run q₁ w y q₂) :
    ∀ k₁ k₂, q₁ = 2 * k₁ + 1 → q₂ = 2 * k₂ + 2 →
      ∃ w₁ w₂ y₁ y₂ qf,
        qf ∈ T₁.final ∧ T₁.Run k₁ w₁ y₁ qf ∧ T₂.Run T₂.init w₂ y₂ k₂ ∧
        w = w₁ ++ w₂ ∧ y = y₁ ++ y₂ := by
  induction h with
  | nil q =>
    intro k₁ k₂ h1 h2; omega
  | cons htr hrest ih =>
    intro k₁ k₂ h1 h2
    simp only [concat, List.mem_append, mapStates, List.mem_map] at htr
    rcases htr with (⟨⟨s, a', b', t⟩, hmem, heq⟩ | ⟨⟨s, _, _, _⟩, _, heq⟩) | ⟨qf, hqf, heq⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hs, rfl, rfl, rfl⟩
      have hsk : s = k₁ := by omega
      subst hsk
      rcases ih t k₂ rfl h2 with ⟨w₁, w₂, y₁, y₂, qf, hqf, hr1, hr2, rfl, rfl⟩
      exact ⟨a' ++ w₁, w₂, b' ++ y₁, y₂, qf, hqf, Run.cons hmem hr1, hr2,
        by simp [List.append_assoc], by simp [List.append_assoc]⟩
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hs, rfl, rfl, rfl⟩
      have hqk : qf = k₁ := by omega
      subst hqk
      rcases run_concat_even hrest T₂.init rfl with ⟨k₂', hk2', hr2⟩
      have hk : k₂' = k₂ := by omega
      subst hk
      exact ⟨[], _, [], _, qf, hqf, Run.nil qf, hr2, by simp, by simp⟩

/-- `T₁.concat T₂` recognizes `relMul T₁.relation T₂.relation`. -/
theorem relation_concat (T₁ T₂ : FiniteTransducer α β) :
    (T₁.concat T₂).relation = relMul T₁.relation T₂.relation := by
  ext ⟨w, y⟩
  simp only [relation, relMul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    simp only [concat, List.mem_map] at hqf
    rcases hqf with ⟨k₂, hk₂, rfl⟩
    rcases run_concat_odd_to_even hrun T₁.init k₂ rfl rfl with
      ⟨w₁, w₂, y₁, y₂, qf₁, hqf₁, hr1, hr2, hw, hy⟩
    exact ⟨w₁, w₂, y₁, y₂, ⟨qf₁, hqf₁, hr1⟩, ⟨k₂, hk₂, hr2⟩, hw, hy⟩
  · rintro ⟨w₁, w₂, y₁, y₂, ⟨qf₁, hqf₁, hr1⟩, ⟨qf₂, hqf₂, hr2⟩, rfl, rfl⟩
    refine ⟨2 * qf₂ + 2, List.mem_map.mpr ⟨qf₂, hqf₂, rfl⟩, ?_⟩
    have h1 : (T₁.concat T₂).Run (2 * T₁.init + 1) w₁ y₁ (2 * qf₁ + 1) :=
      run_mapStates_of_run (f := fun q => 2 * q + 1) (fun t ht => by simp [concat, ht]) hr1
    have h2 : (T₁.concat T₂).Run (2 * T₂.init + 2) w₂ y₂ (2 * qf₂ + 2) :=
      run_mapStates_of_run (f := fun q => 2 * q + 2) (fun t ht => by simp [concat, ht]) hr2
    have hbridge : (2 * qf₁ + 1, ([] : List α), ([] : List β), 2 * T₂.init + 2) ∈
        (T₁.concat T₂).transitions := by
      simp only [concat, List.mem_append, List.mem_map]
      exact Or.inr ⟨qf₁, hqf₁, rfl⟩
    have h2' : (T₁.concat T₂).Run (2 * qf₁ + 1) w₂ y₂ (2 * qf₂ + 2) := by
      simpa using Run.cons hbridge h2
    exact h1.append h2'

/-- Kleene star of a finite transducer (`main.tex:185-191`). -/
def star (T : FiniteTransducer α β) : FiniteTransducer α β where
  init := 0
  final := [0]
  transitions :=
    (0, [], [], T.init + 1) ::
    (mapStates (· + 1) T.transitions ++
      T.final.map (fun q => (q + 1, [], [], 0)))

private theorem run_star_pos_to_zero {T : FiniteTransducer α β}
    {q₁ q₂ : ℕ} {w : List α} {y : List β}
    (h : T.star.Run q₁ w y q₂) :
    q₂ = 0 →
      (q₁ = 0 → (w, y) ∈ relStar T.relation) ∧
      (∀ k₁, q₁ = k₁ + 1 →
        ∃ w₁ w₂ y₁ y₂ qf,
          qf ∈ T.final ∧ T.Run k₁ w₁ y₁ qf ∧ (w₂, y₂) ∈ relStar T.relation ∧
          w = w₁ ++ w₂ ∧ y = y₁ ++ y₂) := by
  induction h with
  | nil q =>
    intro hq2
    subst hq2
    exact ⟨fun _ => nil_mem_relStar, fun _ h => by omega⟩
  | cons htr _ ih =>
    intro hq2
    rcases ih hq2 with ⟨ih0, ihpos⟩
    constructor
    · intro hq1
      subst hq1
      simp only [star, List.mem_cons, List.mem_append, mapStates, List.mem_map] at htr
      rcases htr with heq | ⟨⟨s, _, _, _⟩, _, heq⟩ | ⟨_, _, heq⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨-, rfl, rfl, rfl⟩
        rcases ihpos T.init rfl with ⟨w₁, w₂, y₁, y₂, qf, hqf, hr1, hr2, rfl, rfl⟩
        have hmem1 : (w₁, y₁) ∈ T.relation := ⟨qf, hqf, hr1⟩
        simpa using relMul_mem_relStar hmem1 hr2
      · simp only [Prod.mk.injEq] at heq; omega
      · simp only [Prod.mk.injEq] at heq; omega
    · intro k₁ hq1
      subst hq1
      simp only [star, List.mem_cons, List.mem_append, mapStates, List.mem_map] at htr
      rcases htr with heq | ⟨⟨s, a', b', t⟩, hmem, heq⟩ | ⟨qf, hqf, heq⟩
      · simp only [Prod.mk.injEq] at heq; omega
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hs, rfl, rfl, rfl⟩
        have hsk : s = k₁ := by omega
        subst hsk
        rcases ihpos t rfl with ⟨w₁, w₂, y₁, y₂, qf, hqf, hr1, hr2, rfl, rfl⟩
        exact ⟨a' ++ w₁, w₂, b' ++ y₁, y₂, qf, hqf, Run.cons hmem hr1, hr2,
          by simp [List.append_assoc], by simp [List.append_assoc]⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hs, rfl, rfl, rfl⟩
        have hqk : qf = k₁ := by omega
        subst hqk
        exact ⟨[], _, [], _, qf, hqf, Run.nil qf, ih0 rfl, by simp, by simp⟩

/-- `T.star` recognizes `relStar T.relation`. -/
theorem relation_star (T : FiniteTransducer α β) :
    T.star.relation = relStar T.relation := by
  ext ⟨w, y⟩
  simp only [relation, star, List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq]
  constructor
  · intro hrun
    exact (run_star_pos_to_zero hrun rfl).1 rfl
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
    clear h
    induction n generalizing w y with
    | zero =>
      have hp : w = [] ∧ y = [] := Prod.mk.inj hn
      rw [hp.1, hp.2]
      exact Run.nil 0
    | succ n ih =>
      rcases hn with ⟨w₁, w₂, y₁, y₂, ⟨qf, hqf, hr1⟩, h₂, rfl, rfl⟩
      have hstep : T.star.Run (T.init + 1) w₁ y₁ (qf + 1) :=
        run_mapStates_of_run (f := (· + 1)) (fun t ht => by simp [star, ht]) hr1
      have hback : (qf + 1, ([] : List α), ([] : List β), 0) ∈ T.star.transitions := by
        simp only [star, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨qf, hqf, rfl⟩)
      have hloop : T.star.Run 0 w₁ y₁ 0 := by
        have h1 : T.star.Run 0 ([] ++ w₁) ([] ++ y₁) (qf + 1) :=
          Run.cons (by simp [star]) hstep
        have h2 : T.star.Run (qf + 1) ([] ++ []) ([] ++ []) 0 :=
          Run.cons hback (Run.nil 0)
        simpa using h1.append h2
      exact hloop.append (ih w₂ y₂ h₂)

/-- Kleene plus of a finite transducer (`T · T*`). -/
def plus (T : FiniteTransducer α β) : FiniteTransducer α β :=
  T.concat T.star

/-- `T.plus` recognizes `relPlus T.relation`. -/
theorem relation_plus (T : FiniteTransducer α β) :
    T.plus.relation = relPlus T.relation := by
  rw [plus, relation_concat, relation_star, relPlus]

/-- Finite union of a list of finite transducers. -/
def unionList (Ts : List (FiniteTransducer α β)) : FiniteTransducer α β :=
  Ts.foldr union empty

/-- `unionList Ts` recognizes the union of the relations of `Ts`. -/
theorem relation_unionList (Ts : List (FiniteTransducer α β)) :
    (unionList Ts).relation = ⋃ T ∈ Ts, T.relation := by
  induction Ts with
  | nil =>
    simp [unionList, relation_empty]
  | cons T Ts ih =>
    simp only [unionList, List.foldr_cons, relation_union, List.mem_cons,
      Set.iUnion_iUnion_eq_or_left]
    rw [← unionList, ih]

/-- Encode the input labels of a finite transducer using a word homomorphism `c : Σ → List Γ`. -/
def mapInput (c : α → List γ) (T : FiniteTransducer α β) : FiniteTransducer γ β where
  init := T.init
  final := T.final
  transitions := T.transitions.map fun t => (t.1, t.2.1.flatMap c, t.2.2.1, t.2.2.2)

private theorem run_mapInput_iff {c : α → List γ} {T : FiniteTransducer α β}
    {q₁ q₂ : ℕ} {w' : List γ} {y : List β} :
    (T.mapInput c).Run q₁ w' y q₂ ↔ ∃ w : List α, w.flatMap c = w' ∧ T.Run q₁ w y q₂ := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨[], rfl, Run.nil q⟩
    | cons htr _ ih =>
      rcases List.mem_map.mp htr with ⟨⟨s, a, b, t⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rcases ih with ⟨w, rfl, hrun⟩
      exact ⟨a ++ w, List.flatMap_append, Run.cons hmem hrun⟩
  · rintro ⟨w, rfl, hrun⟩
    induction hrun with
    | nil q => exact Run.nil q
    | cons htr _ ih =>
      rw [List.flatMap_append]
      exact Run.cons (List.mem_map.mpr ⟨_, htr, rfl⟩) ih

/-- Characterization of the relation recognized by `T.mapInput c`. -/
theorem relation_mapInput (c : α → List γ) (T : FiniteTransducer α β) :
    (T.mapInput c).relation = { p | ∃ w : List α, w.flatMap c = p.1 ∧ (w, p.2) ∈ T.relation } := by
  ext ⟨w', y⟩
  simp only [relation, mapInput, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    rcases run_mapInput_iff.mp hrun with ⟨w, hw, hrun'⟩
    exact ⟨w, hw, qf, hqf, hrun'⟩
  · rintro ⟨w, hw, qf, hqf, hrun'⟩
    exact ⟨qf, hqf, run_mapInput_iff.mpr ⟨w, hw, hrun'⟩⟩

/-- An injective letter coding preserves relation inclusion under `mapInput`. -/
theorem relation_mapInput_subset_iff {c : α → List γ}
    (hc : Function.Injective fun w : List α => w.flatMap c)
    (T₁ T₂ : FiniteTransducer α β) :
    (T₁.mapInput c).relation ⊆ (T₂.mapInput c).relation ↔ T₁.relation ⊆ T₂.relation := by
  constructor
  · intro h ⟨w, y⟩ h1
    have h' : (w.flatMap c, y) ∈ (T₂.mapInput c).relation :=
      h (by rw [relation_mapInput]; exact ⟨w, rfl, h1⟩)
    rw [relation_mapInput] at h'
    rcases h' with ⟨w', hw', h2⟩
    exact (hc hw') ▸ h2
  · intro h ⟨w', y⟩ h1
    rw [relation_mapInput] at h1 ⊢
    rcases h1 with ⟨w, hw, hmem⟩
    exact ⟨w, hw, h hmem⟩

/-- An injective letter coding preserves relation equality under `mapInput`. -/
theorem relation_mapInput_eq_iff {c : α → List γ}
    (hc : Function.Injective fun w : List α => w.flatMap c)
    (T₁ T₂ : FiniteTransducer α β) :
    (T₁.mapInput c).relation = (T₂.mapInput c).relation ↔ T₁.relation = T₂.relation := by
  simp only [Set.Subset.antisymm_iff, relation_mapInput_subset_iff hc]

end FiniteTransducer

/-! ### Closure of rational relations (`main.tex:174-191`) -/

/-- Rational relations are closed under union (`main.tex:174-181`). -/
theorem IsRationalRelation.union {α β : Type*} {A B : Set (List α × List β)}
    (hA : IsRationalRelation A) (hB : IsRationalRelation B) :
    IsRationalRelation (A ∪ B) := by
  rcases hA with ⟨T₁, rfl⟩
  rcases hB with ⟨T₂, rfl⟩
  exact ⟨T₁.union T₂, FiniteTransducer.relation_union T₁ T₂⟩

/-- Rational relations are closed under concatenation (`main.tex:176-183`). -/
theorem IsRationalRelation.mul {α β : Type*} {A B : Set (List α × List β)}
    (hA : IsRationalRelation A) (hB : IsRationalRelation B) :
    IsRationalRelation (relMul A B) := by
  rcases hA with ⟨T₁, rfl⟩
  rcases hB with ⟨T₂, rfl⟩
  exact ⟨T₁.concat T₂, FiniteTransducer.relation_concat T₁ T₂⟩

/-- Rational relations are closed under Kleene star (`main.tex:185-191`). -/
theorem IsRationalRelation.star {α β : Type*} {U : Set (List α × List β)}
    (hU : IsRationalRelation U) :
    IsRationalRelation (relStar U) := by
  rcases hU with ⟨T, rfl⟩
  exact ⟨T.star, FiniteTransducer.relation_star T⟩

/-! ### Primitive recursiveness of finite-transducer constructors -/

section PrimrecFT

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

private theorem primrec_ft_init : Primrec (FiniteTransducer.init : FiniteTransducer α β → ℕ) :=
  Primrec.fst.comp Primrec.of_equiv

private theorem primrec_ft_final :
    Primrec (FiniteTransducer.final : FiniteTransducer α β → List ℕ) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

private theorem primrec_ft_transitions :
    Primrec (FiniteTransducer.transitions :
      FiniteTransducer α β → List (ℕ × List α × List β × ℕ)) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)

private theorem primrec_ft_mk {ι : Type*} [Primcodable ι]
    {fi : ι → ℕ} {ff : ι → List ℕ} {ft : ι → List (ℕ × List α × List β × ℕ)}
    (hi : Primrec fi) (hf : Primrec ff) (ht : Primrec ft) :
    Primrec fun a => (⟨fi a, ff a, ft a⟩ : FiniteTransducer α β) :=
  (Primrec.of_equiv_symm.comp (hi.pair (hf.pair ht))).of_eq fun _ => rfl

private theorem primrec_mapStates {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec (FiniteTransducer.mapStates f :
      List (ℕ × List α × List β × ℕ) → List (ℕ × List α × List β × ℕ)) := by
  refine Primrec.list_map Primrec.id ?_
  have h1 : Primrec fun p : List (ℕ × List α × List β × ℕ) × (ℕ × List α × List β × ℕ) =>
      f p.2.1 := hf.comp (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec fun p : List (ℕ × List α × List β × ℕ) × (ℕ × List α × List β × ℕ) =>
      p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h3 : Primrec fun p : List (ℕ × List α × List β × ℕ) × (ℕ × List α × List β × ℕ) =>
      p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h4 : Primrec fun p : List (ℕ × List α × List β × ℕ) × (ℕ × List α × List β × ℕ) =>
      f p.2.2.2.2 :=
    hf.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (h1.pair (h2.pair (h3.pair h4))).to₂

/-- `FiniteTransducer.ofPairs` is primitive recursive. -/
theorem primrec_ofPairs :
    Primrec (FiniteTransducer.ofPairs : List (List α × List β) → FiniteTransducer α β) := by
  refine primrec_ft_mk (Primrec.const 0) (Primrec.const [1]) ?_
  refine Primrec.list_map Primrec.id ?_
  exact ((Primrec.const 0).pair
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.const 1)))).to₂

/-- `FiniteTransducer.union` is primitive recursive. -/
theorem primrec₂_union :
    Primrec₂ (FiniteTransducer.union :
      FiniteTransducer α β → FiniteTransducer α β → FiniteTransducer α β) := by
  have hodd : Primrec fun q : ℕ => 2 * q + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  have heven : Primrec fun q : ℕ => 2 * q + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)
  refine primrec_ft_mk (ι := FiniteTransducer α β × FiniteTransducer α β)
    (Primrec.const 0) ?_ ?_
  · exact Primrec.list_append.comp
      (Primrec.list_map (primrec_ft_final.comp Primrec.fst) (hodd.comp Primrec.snd).to₂)
      (Primrec.list_map (primrec_ft_final.comp Primrec.snd) (heven.comp Primrec.snd).to₂)
  · have he1 : Primrec fun p : FiniteTransducer α β × FiniteTransducer α β =>
        (0, ([] : List α), ([] : List β), 2 * p.1.init + 1) :=
      (Primrec.const 0).pair ((Primrec.const []).pair ((Primrec.const []).pair
        (hodd.comp (primrec_ft_init.comp Primrec.fst))))
    have he2 : Primrec fun p : FiniteTransducer α β × FiniteTransducer α β =>
        (0, ([] : List α), ([] : List β), 2 * p.2.init + 2) :=
      (Primrec.const 0).pair ((Primrec.const []).pair ((Primrec.const []).pair
        (heven.comp (primrec_ft_init.comp Primrec.snd))))
    have hts : Primrec fun p : FiniteTransducer α β × FiniteTransducer α β =>
        FiniteTransducer.mapStates (fun q => 2 * q + 1) p.1.transitions ++
        FiniteTransducer.mapStates (fun q => 2 * q + 2) p.2.transitions :=
      Primrec.list_append.comp
        ((primrec_mapStates hodd).comp (primrec_ft_transitions.comp Primrec.fst))
        ((primrec_mapStates heven).comp (primrec_ft_transitions.comp Primrec.snd))
    exact Primrec.list_cons.comp he1 (Primrec.list_cons.comp he2 hts)

/-- `FiniteTransducer.concat` is primitive recursive. -/
theorem primrec₂_concat :
    Primrec₂ (FiniteTransducer.concat :
      FiniteTransducer α β → FiniteTransducer α β → FiniteTransducer α β) := by
  have hodd : Primrec fun q : ℕ => 2 * q + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  have heven : Primrec fun q : ℕ => 2 * q + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)
  refine primrec_ft_mk (ι := FiniteTransducer α β × FiniteTransducer α β)
    (hodd.comp (primrec_ft_init.comp Primrec.fst)) ?_ ?_
  · exact Primrec.list_map (primrec_ft_final.comp Primrec.snd) (heven.comp Primrec.snd).to₂
  · have hbridge : Primrec fun p : FiniteTransducer α β × FiniteTransducer α β =>
        p.1.final.map fun q => (2 * q + 1, ([] : List α), ([] : List β), 2 * p.2.init + 2) :=
      Primrec.list_map (primrec_ft_final.comp Primrec.fst)
        (((hodd.comp Primrec.snd).pair ((Primrec.const []).pair ((Primrec.const []).pair
          (heven.comp (primrec_ft_init.comp (Primrec.snd.comp Primrec.fst)))))).to₂)
    exact Primrec.list_append.comp
      (Primrec.list_append.comp
        ((primrec_mapStates hodd).comp (primrec_ft_transitions.comp Primrec.fst))
        ((primrec_mapStates heven).comp (primrec_ft_transitions.comp Primrec.snd)))
      hbridge

/-- `FiniteTransducer.star` is primitive recursive. -/
theorem primrec_star :
    Primrec (FiniteTransducer.star : FiniteTransducer α β → FiniteTransducer α β) := by
  have hsucc : Primrec fun q : ℕ => q + 1 := Primrec.succ
  refine primrec_ft_mk (Primrec.const 0) (Primrec.const [0]) ?_
  have he1 : Primrec fun T : FiniteTransducer α β =>
      (0, ([] : List α), ([] : List β), T.init + 1) :=
    (Primrec.const 0).pair ((Primrec.const []).pair ((Primrec.const []).pair
      (hsucc.comp primrec_ft_init)))
  have hback : Primrec fun T : FiniteTransducer α β =>
      T.final.map fun q => (q + 1, ([] : List α), ([] : List β), 0) :=
    Primrec.list_map primrec_ft_final
      (((hsucc.comp Primrec.snd).pair ((Primrec.const []).pair ((Primrec.const []).pair
        (Primrec.const 0)))).to₂)
  exact Primrec.list_cons.comp he1
    (Primrec.list_append.comp ((primrec_mapStates hsucc).comp primrec_ft_transitions) hback)

/-- `FiniteTransducer.plus` is primitive recursive. -/
theorem primrec_plus :
    Primrec (FiniteTransducer.plus : FiniteTransducer α β → FiniteTransducer α β) :=
  primrec₂_concat.comp Primrec.id primrec_star

/-- `FiniteTransducer.unionList` is primitive recursive. -/
theorem primrec_unionList :
    Primrec (FiniteTransducer.unionList : List (FiniteTransducer α β) → FiniteTransducer α β) :=
  Primrec.list_foldr Primrec.id (Primrec.const FiniteTransducer.empty)
    (primrec₂_union.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- `FiniteTransducer.mapInput` is primitive recursive for primitive-recursive codings. -/
theorem primrec_mapInput {c : α → List γ} (hc : Primrec c) :
    Primrec (FiniteTransducer.mapInput c : FiniteTransducer α β → FiniteTransducer γ β) := by
  refine primrec_ft_mk primrec_ft_init primrec_ft_final ?_
  refine Primrec.list_map primrec_ft_transitions ?_
  have hflat : Primrec fun w : List α => w.flatMap c :=
    Primrec.list_flatMap Primrec.id (hc.comp Primrec.snd).to₂
  have h1 : Primrec fun p : FiniteTransducer α β × (ℕ × List α × List β × ℕ) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have h2 : Primrec fun p : FiniteTransducer α β × (ℕ × List α × List β × ℕ) =>
      p.2.2.1.flatMap c :=
    hflat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have h3 : Primrec fun p : FiniteTransducer α β × (ℕ × List α × List β × ℕ) => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h4 : Primrec fun p : FiniteTransducer α β × (ℕ × List α × List β × ℕ) => p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (h1.pair (h2.pair (h3.pair h4))).to₂

end PrimrecFT

end Papers.arxiv_2111_15420
