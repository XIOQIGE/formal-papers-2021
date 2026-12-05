module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Avadhanam, Siddhartha G. Jena,
   "Restricted Positional Games", arXiv:2108.12839 (v1), https://arxiv.org/abs/2108.12839.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.Achievement
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

/-!
# General Framework of Restricted Positional Games

General formalization of two-player strong *restricted positional games* `(X, F, 𝒜)` on a finite
board `X` (`arXiv:2108.12839v1`, Sections 1, 3, and 4), equipping a winning hypergraph `F` with a
history-dependent availability map `𝒜 : List X → Finset X` satisfying `𝒜(p) ⊆ X \ p` (so both
unrestricted games with `𝒜(∅) = X` and gravity-restricted games with `𝒜(∅) = L₁` are instances).

## Main declarations

- `Papers.arxiv_2108_12839.RestrictedPositionalGame`,
  `Papers.arxiv_2108_12839.unrestrictedPositionalGame`
- `Papers.arxiv_2108_12839.RestrictedPositionalGame.IsValidPartialPlay`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.partialPlays`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.nonEmptyPartialPlays`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.IsValidPlay`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.plays`,
  `Papers.arxiv_2108_12839.card_plays_unrestrictedPositionalGame`
- `Papers.arxiv_2108_12839.firstPlayerStones`, `Papers.arxiv_2108_12839.secondPlayerStones`,
  `Papers.arxiv_2108_12839.moverStones`, `Papers.arxiv_2108_12839.opponentStones`,
  `Papers.arxiv_2108_12839.partialPosition`, `Papers.arxiv_2108_12839.terminalPosition`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.terminalPositions`,
  `Papers.arxiv_2108_12839.mem_terminalPositions_unrestrictedPositionalGame_iff`,
  `Papers.arxiv_2108_12839.card_terminalPositions_unrestrictedPositionalGame`
- `Papers.arxiv_2108_12839.RestrictedPositionalGame.winningUpperSet`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.MoverWinsRestricted`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.OpponentDrawsRestricted`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.MoverDrawsRestricted`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.moverWinsRestricted_or_opponentDrawsRestricted`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.FirstPlayerWins`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.FirstPlayerDrawsOrWins`,
  `Papers.arxiv_2108_12839.RestrictedPositionalGame.SecondPlayerDrawsOrWins`,
  `Papers.arxiv_2108_12839.moverWinsRestricted_unrestrictedPositionalGame_iff`,
  `Papers.arxiv_2108_12839.opponentDrawsRestricted_unrestrictedPositionalGame_iff`,
  `Papers.arxiv_2108_12839.moverDrawsRestricted_unrestrictedPositionalGame_iff`,
  `Papers.arxiv_2108_12839.firstPlayerDrawsOrWins_unrestrictedPositionalGame`

## Source correspondence

- `arXiv:2108.12839v1`, Sections 1, 3, and 4 (`main.tex`, lines 31–41, 56–69, 72–75).
-/

@[expose] public section

namespace Papers.arxiv_2108_12839

open Combinatorics
/-- A two-player strong *restricted positional game* `(X, F, 𝒜)` on a finite board `X`. -/
@[ext]
structure RestrictedPositionalGame (X : Type*) [Fintype X] where
  /-- The hypergraph family of winning subsets of the board `X`. -/
  winningSets : Set (Finset X)
  /-- The move-restriction map assigning available next moves to each move sequence. -/
  available : List X → Finset X
  /-- Every available vertex is previously unclaimed in the partial play. -/
  available_notMem : ∀ (p : List X) {x : X}, x ∈ available p → x ∉ p

namespace RestrictedPositionalGame
section Basic
variable {X : Type*} [Fintype X]
@[simp] lemma available_subset_sdiff [DecidableEq X] (G : RestrictedPositionalGame X) (p : List X) :
    G.available p ⊆ Finset.univ \ p.toFinset := fun x hx ↦
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, List.mem_toFinset.not.mpr (G.available_notMem p hx)⟩
@[simp] lemma available_eq_empty_of_length_eq (G : RestrictedPositionalGame X) {p : List X}
    (hnd : p.Nodup) (hlen : p.length = Fintype.card X) : G.available p = ∅ := by
  classical
  have huniv : p.toFinset = Finset.univ :=
    Finset.eq_univ_of_card p.toFinset (by rw [List.toFinset_card_of_nodup hnd, hlen])
  have hsub := G.available_subset_sdiff p; rw [huniv, sdiff_self] at hsub
  exact Finset.subset_empty.mp hsub
end Basic
end RestrictedPositionalGame
/-- The standard unrestricted strong positional game `(X, F)` with `available p = X \ p`. -/
def unrestrictedPositionalGame (X : Type*) [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    RestrictedPositionalGame X where
  winningSets := F
  available p := Finset.univ \ p.toFinset
  available_notMem _ _ hx := List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hx).2
@[simp, grind =] lemma winningSets_unrestrictedPositionalGame (X : Type*) [Fintype X]
    [DecidableEq X] (F : Set (Finset X)) : (unrestrictedPositionalGame X F).winningSets = F := rfl
@[simp, grind =] lemma available_unrestrictedPositionalGame (X : Type*) [Fintype X] [DecidableEq X]
    (F : Set (Finset X)) (p : List X) :
    (unrestrictedPositionalGame X F).available p = Finset.univ \ p.toFinset := rfl
/-- At the initial empty play `[]`, every vertex is available in an unrestricted game. -/
lemma available_unrestrictedPositionalGame_nil (X : Type*) [Fintype X] [DecidableEq X]
    (F : Set (Finset X)) :
    (unrestrictedPositionalGame X F).available [] = Finset.univ := by simp

namespace RestrictedPositionalGame
section Plays
variable {X : Type*} [Fintype X]
/-- Inductive predicate characterizing valid partial plays of `G`. -/
inductive IsValidPartialPlay (G : RestrictedPositionalGame X) : List X → Prop where
  | nil : G.IsValidPartialPlay []
  | snoc {p : List X} {m : X} :
      G.IsValidPartialPlay p → m ∈ G.available p → G.IsValidPartialPlay (p ++ [m])
@[simp] lemma isValidPartialPlay_nil (G : RestrictedPositionalGame X) :
    G.IsValidPartialPlay [] := .nil
@[simp, grind =] lemma isValidPartialPlay_snoc_iff (G : RestrictedPositionalGame X) (p : List X)
    (m : X) : G.IsValidPartialPlay (p ++ [m]) ↔ G.IsValidPartialPlay p ∧ m ∈ G.available p := by
  refine ⟨?_, fun ⟨hp, hm⟩ ↦ .snoc hp hm⟩
  generalize hq : p ++ [m] = q; intro h; cases h with
  | nil => simp at hq
  | snoc hp' hm' =>
    obtain ⟨rfl, hEq⟩ := List.append_inj' hq.symm rfl
    simp only [List.cons.injEq, and_true] at hEq; exact hEq ▸ ⟨hp', hm'⟩
/-- Every valid partial play consists of pairwise distinct vertices. -/
lemma IsValidPartialPlay.nodup {G : RestrictedPositionalGame X} {p : List X}
    (h : G.IsValidPartialPlay p) : p.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @snoc p m _ hm ih =>
    exact List.nodup_append.mpr ⟨ih, List.nodup_singleton m, fun x hx y hy hxy ↦
      G.available_notMem p hm ((List.mem_singleton.mp hy ▸ hxy) ▸ hx)⟩
/-- The length of any valid partial play is at most `Fintype.card X`. -/
lemma IsValidPartialPlay.length_le_card {G : RestrictedPositionalGame X} {p : List X}
    (h : G.IsValidPartialPlay p) : p.length ≤ Fintype.card X := by
  classical simpa [List.toFinset_card_of_nodup h.nodup] using Finset.card_le_univ p.toFinset
/-- Valid partial plays are closed under left prefixes (`p` from `p ++ q`). -/
lemma IsValidPartialPlay.of_append_left {G : RestrictedPositionalGame X} {p q : List X}
    (h : G.IsValidPartialPlay (p ++ q)) : G.IsValidPartialPlay p := by
  induction q using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton q' m ih =>
    rw [← List.append_assoc, isValidPartialPlay_snoc_iff] at h; exact ih h.1
/-- Valid partial plays are closed under `List.take`. -/
lemma IsValidPartialPlay.take {G : RestrictedPositionalGame X} {p : List X}
    (h : G.IsValidPartialPlay p) (k : ℕ) : G.IsValidPartialPlay (p.take k) := by
  rw [← List.take_append_drop k p] at h; exact h.of_append_left
lemma IsValidPartialPlay.mono_available {G₁ G₂ : RestrictedPositionalGame X}
    (hsub : ∀ p, G₁.available p ⊆ G₂.available p) {p : List X}
    (hp : G₁.IsValidPartialPlay p) : G₂.IsValidPartialPlay p := by
  induction hp with
  | nil => exact .nil
  | snoc _ hm ih => exact .snoc ih (hsub _ hm)
/-- The finite set `𝒫_k` of valid partial plays of `G` of exact length `k`. -/
noncomputable def partialPlays (G : RestrictedPositionalGame X) (k : ℕ) : Finset (List X) :=
  @Finset.filter (List X) G.IsValidPartialPlay (Classical.decPred _)
    (Finset.univ.map ⟨List.ofFn (n := k), List.ofFn_injective⟩)
@[simp, grind =] lemma mem_partialPlays (G : RestrictedPositionalGame X) (k : ℕ) (p : List X) :
    p ∈ G.partialPlays k ↔ G.IsValidPartialPlay p ∧ p.length = k := by
  unfold partialPlays; rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_map]
  refine ⟨?_, fun ⟨hp, hlen⟩ ↦ ⟨⟨fun i : Fin k ↦ p[i.val]'(by omega), Finset.mem_univ _,
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp⟩, hp⟩⟩
  rintro ⟨⟨f, _, rfl⟩, hp⟩; exact ⟨hp, List.length_ofFn⟩
/-- The finite set `𝒫 = ⋃_{i=1}^{|X|} 𝒫_i` of all nonempty valid partial plays of `G`. -/
noncomputable def nonEmptyPartialPlays [DecidableEq X] (G : RestrictedPositionalGame X) :
    Finset (List X) := (Finset.Icc 1 (Fintype.card X)).biUnion G.partialPlays
lemma nonEmptyPartialPlays_def [DecidableEq X] (G : RestrictedPositionalGame X) :
    G.nonEmptyPartialPlays = (Finset.Icc 1 (Fintype.card X)).biUnion G.partialPlays := rfl
@[simp, grind =] lemma mem_nonEmptyPartialPlays [DecidableEq X] (G : RestrictedPositionalGame X)
    (p : List X) : p ∈ G.nonEmptyPartialPlays ↔ G.IsValidPartialPlay p ∧ p ≠ [] := by
  simp only [nonEmptyPartialPlays, Finset.mem_biUnion, Finset.mem_Icc, mem_partialPlays]
  exact ⟨fun ⟨_, ⟨hk₁, _⟩, hp, hlen⟩ ↦ ⟨hp, List.ne_nil_of_length_pos (by omega)⟩, fun ⟨hp, hne⟩ ↦
    ⟨p.length, ⟨Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne), hp.length_le_card⟩, hp, rfl⟩⟩
/-- A *valid full play* of `G` is a valid partial play of length `Fintype.card X`. -/
def IsValidPlay (G : RestrictedPositionalGame X) (p : List X) : Prop :=
  G.IsValidPartialPlay p ∧ p.length = Fintype.card X
lemma isValidPlay_def (G : RestrictedPositionalGame X) (p : List X) :
    G.IsValidPlay p ↔ G.IsValidPartialPlay p ∧ p.length = Fintype.card X := Iff.rfl
/-- The finite set `Pl_G` of all valid full plays of `G`. -/
noncomputable def plays (G : RestrictedPositionalGame X) : Finset (List X) :=
  G.partialPlays (Fintype.card X)
lemma plays_def (G : RestrictedPositionalGame X) : G.plays = G.partialPlays (Fintype.card X) := rfl
@[simp, grind =] lemma mem_plays (G : RestrictedPositionalGame X) (p : List X) :
    p ∈ G.plays ↔ G.IsValidPlay p := G.mem_partialPlays (Fintype.card X) p
/-- Monotonicity of `plays` under pointwise inclusion of available moves. -/
lemma plays_subset_of_available_subset {G₁ G₂ : RestrictedPositionalGame X}
    (h : ∀ p, G₁.available p ⊆ G₂.available p) : G₁.plays ⊆ G₂.plays := fun _ hp ↦ by
  rw [mem_plays, isValidPlay_def] at hp ⊢; exact ⟨hp.1.mono_available h, hp.2⟩
/-- Every valid full play of `G` is a valid full play of the unrestricted game (`Pl_G ⊆ Pl`). -/
lemma plays_subset_unrestricted [DecidableEq X] (G : RestrictedPositionalGame X) :
    G.plays ⊆ (unrestrictedPositionalGame X G.winningSets).plays :=
  plays_subset_of_available_subset G.available_subset_sdiff
end Plays
end RestrictedPositionalGame

section UnrestrictedPlays
variable {X : Type*} [Fintype X] [DecidableEq X]
@[simp, grind =] lemma isValidPartialPlay_unrestrictedPositionalGame_iff (F : Set (Finset X))
    (p : List X) : (unrestrictedPositionalGame X F).IsValidPartialPlay p ↔ p.Nodup := by
  refine ⟨RestrictedPositionalGame.IsValidPartialPlay.nodup, fun hnd ↦ ?_⟩
  induction p using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton p' m ih =>
    rw [List.nodup_append] at hnd
    have hm : m ∉ p' := fun hm ↦ hnd.2.2 m hm m (List.mem_singleton_self m) rfl
    exact .snoc (ih hnd.1) (by simp [hm])
@[simp, grind =] lemma isValidPlay_unrestrictedPositionalGame_iff (F : Set (Finset X))
    (p : List X) :
    (unrestrictedPositionalGame X F).IsValidPlay p ↔ p.Nodup ∧ p.length = Fintype.card X := by
  rw [RestrictedPositionalGame.isValidPlay_def, isValidPartialPlay_unrestrictedPositionalGame_iff]
private noncomputable def nodupLengthEquivPerm :
    {p : List X // p.Nodup ∧ p.length = Fintype.card X} ≃ (Fin (Fintype.card X) ≃ X) where
  toFun p := Equiv.ofBijective (fun i : Fin (Fintype.card X) ↦ p.1[i.val]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hij ↦ Fin.ext
      ((List.Nodup.getElem_inj_iff p.2.1).mp hij), Fintype.card_fin _⟩)
  invFun σ := ⟨List.ofFn σ, List.nodup_ofFn.mpr σ.injective, List.length_ofFn⟩
  left_inv p := Subtype.ext (List.ext_getElem (by simp [p.2.2]) fun i _ _ ↦ by simp)
  right_inv σ := by ext i; simp
/-- The number of full plays in an unrestricted positional game on `X` is `(|X|)!`. -/
theorem card_plays_unrestrictedPositionalGame (F : Set (Finset X)) :
    (unrestrictedPositionalGame X F).plays.card = (Fintype.card X).factorial := by
  rw [← Fintype.card_coe]
  have e₁ : {p // p ∈ (unrestrictedPositionalGame X F).plays} ≃
      {p : List X // p.Nodup ∧ p.length = Fintype.card X} :=
    Equiv.subtypeEquivRight fun p ↦ by simp
  have e₂ : (Fin (Fintype.card X) ≃ X) ≃ Equiv.Perm (Fin (Fintype.card X)) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin X)
  rw [Fintype.card_congr ((e₁.trans nodupLengthEquivPerm).trans e₂), Fintype.card_perm,
    Fintype.card_fin]
end UnrestrictedPlays
private lemma snoc_snoc {X : Type*} (p : List X) (m r : X) : (p ++ [m]) ++ [r] = p ++ [m, r] := by
  simp

section Positions
variable {X : Type*} [DecidableEq X]
/-- Vertices claimed by the first player (`"X"` / `true`, 0-based even indices `0, 2, 4, …`). -/
def firstPlayerStones (p : List X) : Finset X :=
  ((Finset.univ : Finset (Fin p.length)).filter fun i ↦ Even i.val).image fun i ↦ p[i.val]
/-- Vertices claimed by the second player (`"O"` / `false`, 0-based odd indices `1, 3, 5, …`). -/
def secondPlayerStones (p : List X) : Finset X :=
  ((Finset.univ : Finset (Fin p.length)).filter fun i ↦ ¬ Even i.val).image fun i ↦ p[i.val]
/-- Stone set held by the active mover after partial play `p`. -/
def moverStones (p : List X) : Finset X :=
  if Even p.length then firstPlayerStones p else secondPlayerStones p
/-- Stone set held by the waiting opponent after partial play `p`. -/
def opponentStones (p : List X) : Finset X :=
  if Even p.length then secondPlayerStones p else firstPlayerStones p
lemma mem_firstPlayerStones {p : List X} {x : X} :
    x ∈ firstPlayerStones p ↔ ∃ (i : ℕ) (hi : i < p.length), Even i ∧ p[i] = x := by
  simp only [firstPlayerStones, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.exists_iff]
lemma mem_secondPlayerStones {p : List X} {x : X} :
    x ∈ secondPlayerStones p ↔ ∃ (i : ℕ) (hi : i < p.length), ¬ Even i ∧ p[i] = x := by
  simp only [secondPlayerStones, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.exists_iff]
lemma moverStones_def (p : List X) :
    moverStones p = if Even p.length then firstPlayerStones p else secondPlayerStones p := rfl
lemma opponentStones_def (p : List X) :
    opponentStones p = if Even p.length then secondPlayerStones p else firstPlayerStones p := rfl
@[simp, grind =] lemma firstPlayerStones_nil : firstPlayerStones ([] : List X) = ∅ := by
  ext x; simp [mem_firstPlayerStones]
@[simp, grind =] lemma secondPlayerStones_nil : secondPlayerStones ([] : List X) = ∅ := by
  ext x; simp [mem_secondPlayerStones]
@[simp, grind =] lemma moverStones_nil : moverStones ([] : List X) = ∅ := by simp [moverStones]
@[simp, grind =] lemma opponentStones_nil : opponentStones ([] : List X) = ∅ := by
  simp [opponentStones]
private lemma image_filter_snoc (P : ℕ → Prop) [DecidablePred P] (p : List X) (m : X) :
    (((Finset.univ : Finset (Fin (p ++ [m]).length)).filter fun i ↦ P i.val).image
      fun i ↦ (p ++ [m])[i.val]) =
    if P p.length then insert m (((Finset.univ : Finset (Fin p.length)).filter
      fun i ↦ P i.val).image fun i ↦ p[i.val])
    else ((Finset.univ : Finset (Fin p.length)).filter fun i ↦ P i.val).image fun i ↦ p[i.val] := by
  split_ifs with hP <;> ext x
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.exists_iff, List.length_append, List.length_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, hiP, hEq⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨i, hlt, hiP, by rwa [List.getElem_append_left hlt] at hEq⟩
      · exact Or.inl (by simpa using hEq.symm)
    · rintro (rfl | ⟨i, hi, hiP, rfl⟩)
      · exact ⟨p.length, Nat.lt_succ_self _, hP, by simp⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hiP, List.getElem_append_left hi⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.exists_iff,
      List.length_append, List.length_singleton]
    constructor
    · rintro ⟨i, hi, hiP, hEq⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ⟨i, hlt, hiP, by rwa [List.getElem_append_left hlt] at hEq⟩
      · exact absurd hiP hP
    · rintro ⟨i, hi, hiP, rfl⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hiP, List.getElem_append_left hi⟩
@[simp, grind =] lemma firstPlayerStones_snoc (p : List X) (m : X) :
    firstPlayerStones (p ++ [m]) =
      if Even p.length then insert m (firstPlayerStones p) else firstPlayerStones p :=
  image_filter_snoc Even p m
@[simp, grind =] lemma secondPlayerStones_snoc (p : List X) (m : X) :
    secondPlayerStones (p ++ [m]) =
      if Even p.length then secondPlayerStones p else insert m (secondPlayerStones p) := by
  rw [secondPlayerStones, secondPlayerStones, image_filter_snoc (fun n ↦ ¬ Even n) p m, ite_not]
@[simp, grind =] lemma moverStones_snoc (p : List X) (m : X) :
    moverStones (p ++ [m]) = opponentStones p := by
  simp only [moverStones, opponentStones, List.length_append, List.length_singleton,
    Nat.even_add_one, firstPlayerStones_snoc, secondPlayerStones_snoc]; split_ifs <;> rfl
@[simp, grind =] lemma opponentStones_snoc (p : List X) (m : X) :
    opponentStones (p ++ [m]) = insert m (moverStones p) := by
  simp only [moverStones, opponentStones, List.length_append, List.length_singleton,
    Nat.even_add_one, firstPlayerStones_snoc, secondPlayerStones_snoc]; split_ifs <;> rfl
private lemma moverStones_snoc_snoc (p : List X) (m r : X) :
    moverStones (p ++ [m, r]) = insert m (moverStones p) := by
  rw [← snoc_snoc, moverStones_snoc, opponentStones_snoc]
private lemma opponentStones_snoc_snoc (p : List X) (m r : X) :
    opponentStones (p ++ [m, r]) = insert r (opponentStones p) := by
  rw [← snoc_snoc, opponentStones_snoc, moverStones_snoc]
@[simp] lemma firstPlayerStones_union_secondPlayerStones (p : List X) :
    firstPlayerStones p ∪ secondPlayerStones p = p.toFinset := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p' m ih =>
    have hTo : (p' ++ [m]).toFinset = insert m p'.toFinset := by ext x; simp
    rw [hTo, firstPlayerStones_snoc, secondPlayerStones_snoc]; split_ifs
    · rw [Finset.insert_union, ih]
    · rw [Finset.union_insert, ih]
@[simp] lemma moverStones_union_opponentStones (p : List X) :
    moverStones p ∪ opponentStones p = p.toFinset := by
  simp only [moverStones, opponentStones]; split_ifs
  · exact firstPlayerStones_union_secondPlayerStones p
  · rw [Finset.union_comm, firstPlayerStones_union_secondPlayerStones]
/-- For a duplicate-free move sequence, the two players' stone sets are disjoint. -/
lemma disjoint_firstPlayerStones_secondPlayerStones {p : List X} (hnd : p.Nodup) :
    Disjoint (firstPlayerStones p) (secondPlayerStones p) := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p' m ih =>
    rw [List.nodup_append] at hnd
    have hm : m ∉ firstPlayerStones p' ∪ secondPlayerStones p' := by
      rw [firstPlayerStones_union_secondPlayerStones, List.mem_toFinset]
      exact fun hm ↦ hnd.2.2 m hm m (List.mem_singleton_self m) rfl
    rw [Finset.mem_union, not_or] at hm
    simp only [firstPlayerStones_snoc, secondPlayerStones_snoc]; split_ifs
    · exact Finset.disjoint_insert_left.mpr ⟨hm.2, ih hnd.1⟩
    · exact Finset.disjoint_insert_right.mpr ⟨hm.1, ih hnd.1⟩
lemma disjoint_moverStones_opponentStones {p : List X} (hnd : p.Nodup) :
    Disjoint (moverStones p) (opponentStones p) := by
  simp only [moverStones, opponentStones]; split_ifs
  · exact disjoint_firstPlayerStones_secondPlayerStones hnd
  · exact (disjoint_firstPlayerStones_secondPlayerStones hnd).symm
/-- In a duplicate-free partial play `p`, the first player holds `(p.length + 1) / 2` stones. -/
lemma card_firstPlayerStones {p : List X} (hnd : p.Nodup) :
    (firstPlayerStones p).card = (p.length + 1) / 2 := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p' m ih =>
    rw [List.nodup_append] at hnd
    have hm : m ∉ firstPlayerStones p' := fun h ↦ hnd.2.2 m (List.mem_toFinset.mp
      (firstPlayerStones_union_secondPlayerStones p' ▸ Finset.mem_union_left _ h))
      m (List.mem_singleton_self m) rfl
    simp only [firstPlayerStones_snoc, List.length_append, List.length_singleton]
    split_ifs with hEv
    · rw [Finset.card_insert_of_notMem hm, ih hnd.1]; obtain ⟨k, hk⟩ := hEv; omega
    · rw [ih hnd.1]; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hEv; omega
/-- In a duplicate-free partial play `p`, the second player holds `p.length / 2` stones. -/
lemma card_secondPlayerStones {p : List X} (hnd : p.Nodup) :
    (secondPlayerStones p).card = p.length / 2 := by
  have hsum : (firstPlayerStones p).card + (secondPlayerStones p).card = p.length := by
    rw [← Finset.card_union_of_disjoint (disjoint_firstPlayerStones_secondPlayerStones hnd),
      firstPlayerStones_union_secondPlayerStones, List.toFinset_card_of_nodup hnd]
  have h₁ := card_firstPlayerStones hnd; omega
/-- The *partial position* induced by `p`: `some true` (`"X"`), `some false` (`"O"`), or `none`. -/
def partialPosition (p : List X) (x : X) : Option Bool :=
  if x ∈ firstPlayerStones p then some true
  else if x ∈ secondPlayerStones p then some false else none
lemma partialPosition_def (p : List X) (x : X) :
    partialPosition p x = if x ∈ firstPlayerStones p then some true
      else if x ∈ secondPlayerStones p then some false else none := rfl
@[simp] lemma partialPosition_nil (x : X) : partialPosition ([] : List X) x = none := by
  simp [partialPosition]
@[simp, grind =] lemma partialPosition_eq_none_iff (p : List X) (x : X) :
    partialPosition p x = none ↔ x ∉ p := by
  have hmem : x ∈ p ↔ x ∈ firstPlayerStones p ∨ x ∈ secondPlayerStones p := by
    rw [← List.mem_toFinset, ← firstPlayerStones_union_secondPlayerStones, Finset.mem_union]
  rw [hmem, partialPosition]; split_ifs <;> simp_all
/-- The *terminal position* (`X → Bool`) induced by `p`: `true` on first-player stones. -/
def terminalPosition (p : List X) (x : X) : Bool := decide (x ∈ firstPlayerStones p)
lemma terminalPosition_def (p : List X) (x : X) :
    terminalPosition p x = decide (x ∈ firstPlayerStones p) := rfl
@[simp, grind =] lemma terminalPosition_eq_true_iff (p : List X) (x : X) :
    terminalPosition p x = true ↔ x ∈ firstPlayerStones p := decide_eq_true_iff
@[simp, grind =] lemma terminalPosition_eq_false_iff (p : List X) (x : X) :
    terminalPosition p x = false ↔ x ∉ firstPlayerStones p := decide_eq_false_iff_not
end Positions

section TerminalPositions
variable {X : Type*} [Fintype X] [DecidableEq X]
/-- The set of vertices colored `true` in `terminalPosition p` is `firstPlayerStones p`. -/
lemma filter_terminalPosition_eq_true (p : List X) :
    Finset.univ.filter (fun x ↦ terminalPosition p x = true) = firstPlayerStones p := by
  ext x; simp

/-- For a full duplicate-free play `p`, the set of vertices colored `false` in `terminalPosition p`
is `secondPlayerStones p`. -/
lemma filter_terminalPosition_eq_false {p : List X} (hnd : p.Nodup)
    (hlen : p.length = Fintype.card X) :
    Finset.univ.filter (fun x ↦ terminalPosition p x = false) = secondPlayerStones p := by
  have hunion : firstPlayerStones p ∪ secondPlayerStones p = Finset.univ := by
    rw [firstPlayerStones_union_secondPlayerStones]
    exact Finset.eq_univ_of_card p.toFinset (by rw [List.toFinset_card_of_nodup hnd, hlen])
  have hdisj := Finset.disjoint_left.mp (disjoint_firstPlayerStones_secondPlayerStones hnd)
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, terminalPosition_eq_false_iff]
  exact ⟨fun hx₁ ↦ (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left hx₁,
    fun hx₂ hx₁ ↦ hdisj hx₁ hx₂⟩
/-- Any full duplicate-free play assigns `false` to `Fintype.card X / 2` vertices. -/
lemma card_filter_terminalPosition_eq_false {p : List X} (hnd : p.Nodup)
    (hlen : p.length = Fintype.card X) :
    (Finset.univ.filter (fun x ↦ terminalPosition p x = false)).card = Fintype.card X / 2 := by
  rw [filter_terminalPosition_eq_false hnd hlen, card_secondPlayerStones hnd, hlen]
/-- Any full duplicate-free play assigns `true` to `(Fintype.card X + 1) / 2` vertices. -/
lemma card_filter_terminalPosition_eq_true {p : List X} (hnd : p.Nodup)
    (hlen : p.length = Fintype.card X) :
    (Finset.univ.filter (fun x ↦ terminalPosition p x = true)).card =
      (Fintype.card X + 1) / 2 := by
  rw [filter_terminalPosition_eq_true, card_firstPlayerStones hnd, hlen]

namespace RestrictedPositionalGame
/-- The finite set `TP_G` of terminal board colorings reachable by valid full plays of `G`. -/
noncomputable def terminalPositions (G : RestrictedPositionalGame X) : Finset (X → Bool) :=
  G.plays.image terminalPosition
lemma terminalPositions_def (G : RestrictedPositionalGame X) :
    G.terminalPositions = G.plays.image terminalPosition := rfl
@[simp, grind =] lemma mem_terminalPositions (G : RestrictedPositionalGame X) (c : X → Bool) :
    c ∈ G.terminalPositions ↔ ∃ p ∈ G.plays, terminalPosition p = c := Finset.mem_image
lemma card_filter_terminalPosition_eq_false_of_mem_plays {G : RestrictedPositionalGame X}
    {p : List X} (hp : p ∈ G.plays) :
    (Finset.univ.filter (fun x ↦ terminalPosition p x = false)).card = Fintype.card X / 2 := by
  rw [mem_plays] at hp; exact card_filter_terminalPosition_eq_false hp.1.nodup hp.2
lemma card_filter_terminalPosition_eq_true_of_mem_plays {G : RestrictedPositionalGame X}
    {p : List X} (hp : p ∈ G.plays) :
    (Finset.univ.filter (fun x ↦ terminalPosition p x = true)).card =
      (Fintype.card X + 1) / 2 := by
  rw [mem_plays] at hp; exact card_filter_terminalPosition_eq_true hp.1.nodup hp.2
/-- Every terminal position of `G` belongs to the unrestricted terminal positions (`TP_G ⊆ TP`). -/
lemma terminalPositions_subset_unrestricted (G : RestrictedPositionalGame X) :
    G.terminalPositions ⊆ (unrestrictedPositionalGame X G.winningSets).terminalPositions :=
  Finset.image_subset_image G.plays_subset_unrestricted
end RestrictedPositionalGame
/-- The terminal positions of an unrestricted positional game on `X` are precisely the *halving
colorings* assigning `false` (`"O"`) to `⌊|X| / 2⌋` vertices. -/
theorem mem_terminalPositions_unrestrictedPositionalGame_iff (F : Set (Finset X)) (c : X → Bool) :
    c ∈ (unrestrictedPositionalGame X F).terminalPositions ↔
      (Finset.univ.filter (fun x ↦ c x = false)).card = Fintype.card X / 2 := by
  rw [RestrictedPositionalGame.mem_terminalPositions]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸
    RestrictedPositionalGame.card_filter_terminalPosition_eq_false_of_mem_plays hp, fun hScard ↦ ?_⟩
  set T := Finset.univ.filter (fun x : X ↦ c x = true)
  set S := Finset.univ.filter (fun x : X ↦ c x = false)
  have hTS : T.card + S.card = Fintype.card X := by
    have hU : T ∪ S = Finset.univ := by ext x; cases h : c x <;> simp [T, S, h]
    have hD : Disjoint T S := Finset.disjoint_left.mpr fun x hxT hxS ↦ by
      have h₁ := (Finset.mem_filter.mp hxT).2; have h₂ := (Finset.mem_filter.mp hxS).2; simp_all
    rw [← Finset.card_union_of_disjoint hD, hU, Finset.card_univ]
  let eT : Fin ((Fintype.card X + 1) / 2) ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  let eS : Fin (Fintype.card X / 2) ≃ {x // x ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hScard])
  have hcT (a) : c (eT a).val = true := (Finset.mem_filter.mp (eT a).2).2
  have hcS (b) : c (eS b).val = false := (Finset.mem_filter.mp (eS b).2).2
  let f : Fin (Fintype.card X) → X := fun i ↦
    if hEv : Even i.val then (eT ⟨i.val / 2, by obtain ⟨k, hk⟩ := hEv; omega⟩).val
    else (eS ⟨i.val / 2, by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hEv; omega⟩).val
  have hf_inj : Function.Injective f := by
    intro i j hij; dsimp only [f] at hij; split_ifs at hij with hi hj hj
    · have heq := Fin.mk.inj_iff.mp (eT.injective (Subtype.ext hij))
      obtain ⟨ki, _⟩ := hi; obtain ⟨kj, _⟩ := hj; exact Fin.ext (by omega)
    · have h := hcT ⟨i.val / 2, by obtain ⟨k, hk⟩ := hi; omega⟩; rw [hij, hcS] at h; cases h
    · have h := hcS ⟨i.val / 2, by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hi; omega⟩
      rw [hij, hcT] at h; cases h
    · have heq := Fin.mk.inj_iff.mp (eS.injective (Subtype.ext hij))
      obtain ⟨ki, _⟩ := Nat.not_even_iff_odd.mp hi
      obtain ⟨kj, _⟩ := Nat.not_even_iff_odd.mp hj; exact Fin.ext (by omega)
  refine ⟨List.ofFn f, by simp [List.nodup_ofFn.mpr hf_inj], ?_⟩
  ext x; cases hcx : c x
  · rw [terminalPosition_eq_false_iff, mem_firstPlayerStones]; rintro ⟨i, hi, hiEv, hpi⟩
    rw [List.length_ofFn] at hi; rw [List.getElem_ofFn] at hpi
    simp only [f, hiEv, ↓reduceDIte] at hpi
    have h := hcT ⟨i / 2, by obtain ⟨k, hk⟩ := hiEv; omega⟩; rw [hpi, hcx] at h; cases h
  · rw [terminalPosition_eq_true_iff, mem_firstPlayerStones]
    set k := eT.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩⟩
    have hklt : 2 * k.val < Fintype.card X := by have := k.isLt; omega
    have hEv : Even (2 * k.val) := ⟨k.val, by omega⟩
    refine ⟨2 * k.val, by simpa using hklt, hEv, ?_⟩
    rw [List.getElem_ofFn]; simp only [f, hEv, ↓reduceDIte]
    have hfin : (⟨2 * k.val / 2, by omega⟩ : Fin ((Fintype.card X + 1) / 2)) = k :=
      Fin.ext (Nat.mul_div_right k.val (by omega))
    rw [hfin, eT.apply_symm_apply]
/-- The number of terminal positions in an unrestricted game on `X` is `binom(|X|, ⌊|X| / 2⌋)`. -/
theorem card_terminalPositions_unrestrictedPositionalGame (F : Set (Finset X)) :
    (unrestrictedPositionalGame X F).terminalPositions.card =
      (Fintype.card X).choose (Fintype.card X / 2) := by
  have hbij : (unrestrictedPositionalGame X F).terminalPositions.card =
      (Finset.powersetCard (Fintype.card X / 2) (Finset.univ : Finset X)).card := by
    refine Finset.card_bij (fun c _ ↦ Finset.univ.filter (fun x ↦ c x = false))
      (fun c hc ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (mem_terminalPositions_unrestrictedPositionalGame_iff F c).mp hc⟩)
      (fun c₁ _ c₂ _ hEq ↦ funext fun x ↦ ?_) fun S hS ↦ ?_
    · have hiff : c₁ x = false ↔ c₂ x = false := by
        simpa [Finset.ext_iff] using congr_arg (x ∈ ·) hEq
      cases h₁ : c₁ x <;> cases h₂ : c₂ x <;> simp_all
    · refine ⟨fun x ↦ decide (x ∉ S), ?_, by ext x; simp⟩
      rw [mem_terminalPositions_unrestrictedPositionalGame_iff]
      convert (Finset.mem_powersetCard.mp hS).2 using 2; ext x; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]
end TerminalPositions

namespace RestrictedPositionalGame
section GameTree
variable {X : Type*} [Fintype X]
/-- The upward closure of `G.winningSets`. -/
def winningUpperSet (G : RestrictedPositionalGame X) : Set (Finset X) :=
  {S | ∃ h ∈ G.winningSets, h ⊆ S}
lemma winningUpperSet_def (G : RestrictedPositionalGame X) :
    G.winningUpperSet = {S | ∃ h ∈ G.winningSets, h ⊆ S} := rfl
@[simp, grind =] lemma mem_winningUpperSet {G : RestrictedPositionalGame X} {S : Finset X} :
    S ∈ G.winningUpperSet ↔ ∃ h ∈ G.winningSets, h ⊆ S := Iff.rfl
/-- The family `G.winningUpperSet` is upward closed under subset inclusion. -/
lemma isUpperSet_winningUpperSet (G : RestrictedPositionalGame X) : IsUpperSet G.winningUpperSet :=
  fun _ _ hST ⟨h, hh, hSub⟩ ↦ ⟨h, hh, hSub.trans hST⟩

section Decidable
variable [DecidableEq X]
/-- History-indexed winning predicate for the active mover at partial play `p` in `G`. -/
inductive MoverWinsRestricted (G : RestrictedPositionalGame X) : List X → Prop where
  | now {p : List X} (m : X) (hm : m ∈ G.available p)
      (hWin : insert m (moverStones p) ∈ G.winningUpperSet) : G.MoverWinsRestricted p
  | step {p : List X} (m : X) (hm : m ∈ G.available p)
      (hne : (G.available (p ++ [m])).Nonempty)
      (hSafe : ∀ r ∈ G.available (p ++ [m]), insert r (opponentStones p) ∉ G.winningUpperSet)
      (hWins : ∀ r ∈ G.available (p ++ [m]), G.MoverWinsRestricted (p ++ [m, r])) :
      G.MoverWinsRestricted p
/-- History-indexed two-ply drawing predicate for the waiting opponent at partial play `p`. -/
inductive OpponentDrawsRestricted (G : RestrictedPositionalGame X) : List X → Prop where
  | step {p : List X}
      (hSafe : ∀ m ∈ G.available p, insert m (moverStones p) ∉ G.winningUpperSet)
      (reply : ∀ m ∈ G.available p, (G.available (p ++ [m])).Nonempty → X)
      (hMem : ∀ (m : X) (hm : m ∈ G.available p) (hne : (G.available (p ++ [m])).Nonempty),
        reply m hm hne ∈ G.available (p ++ [m]))
      (hNext : ∀ (m : X) (hm : m ∈ G.available p) (hne : (G.available (p ++ [m])).Nonempty),
        insert (reply m hm hne) (opponentStones p) ∉ G.winningUpperSet →
        G.OpponentDrawsRestricted (p ++ [m, reply m hm hne])) :
      G.OpponentDrawsRestricted p
/-- History-indexed mover draw-or-win predicate at partial play `p` in `G`. -/
def MoverDrawsRestricted (G : RestrictedPositionalGame X) (p : List X) : Prop :=
  G.available p = ∅ ∨ (∃ m ∈ G.available p, insert m (moverStones p) ∈ G.winningUpperSet) ∨
    (∃ m ∈ G.available p, G.OpponentDrawsRestricted (p ++ [m]))
lemma moverWinsRestricted_iff {G : RestrictedPositionalGame X} {p : List X} :
    G.MoverWinsRestricted p ↔ ∃ m ∈ G.available p, insert m (moverStones p) ∈ G.winningUpperSet ∨
      ((G.available (p ++ [m])).Nonempty ∧
       (∀ r ∈ G.available (p ++ [m]), insert r (opponentStones p) ∉ G.winningUpperSet) ∧
       (∀ r ∈ G.available (p ++ [m]), G.MoverWinsRestricted (p ++ [m, r]))) := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, h⟩ ↦ h.elim (.now m hm) fun ⟨hne, hs, hw⟩ ↦ .step m hm hne hs hw⟩
  cases h with
  | now m hm hWin => exact ⟨m, hm, Or.inl hWin⟩
  | step m hm hne hSafe hWins => exact ⟨m, hm, Or.inr ⟨hne, hSafe, hWins⟩⟩
/-- Existential two-ply introduction rule for `OpponentDrawsRestricted`. -/
lemma OpponentDrawsRestricted.of_step {G : RestrictedPositionalGame X} {p : List X}
    (hSafe : ∀ m ∈ G.available p, insert m (moverStones p) ∉ G.winningUpperSet)
    (hReply : ∀ m ∈ G.available p, G.available (p ++ [m]) = ∅ ∨
      (∃ r ∈ G.available (p ++ [m]), insert r (opponentStones p) ∈ G.winningUpperSet) ∨
      (∃ r ∈ G.available (p ++ [m]), G.OpponentDrawsRestricted (p ++ [m, r]))) :
    G.OpponentDrawsRestricted p := by
  classical
  have hEx : ∀ (m : X) (hm : m ∈ G.available p) (_ : (G.available (p ++ [m])).Nonempty),
      ∃ r ∈ G.available (p ++ [m]), insert r (opponentStones p) ∈ G.winningUpperSet ∨
        G.OpponentDrawsRestricted (p ++ [m, r]) := fun m hm hne ↦ by
    rcases hReply m hm with hEmpty | ⟨r, hr, hW⟩ | ⟨r, hr, hD⟩
    · exact absurd hEmpty hne.ne_empty
    · exact ⟨r, hr, Or.inl hW⟩
    · exact ⟨r, hr, Or.inr hD⟩
  exact .step hSafe (fun m hm hne ↦ (hEx m hm hne).choose)
    (fun m hm hne ↦ (hEx m hm hne).choose_spec.1)
    (fun m hm hne hNW ↦ (hEx m hm hne).choose_spec.2.resolve_left hNW)
lemma opponentDrawsRestricted_iff {G : RestrictedPositionalGame X} {p : List X} :
    G.OpponentDrawsRestricted p ↔
      (∀ m ∈ G.available p, insert m (moverStones p) ∉ G.winningUpperSet) ∧
      (∀ m ∈ G.available p, G.available (p ++ [m]) = ∅ ∨
        (∃ r ∈ G.available (p ++ [m]), insert r (opponentStones p) ∈ G.winningUpperSet) ∨
        (∃ r ∈ G.available (p ++ [m]), G.OpponentDrawsRestricted (p ++ [m, r]))) := by
  refine ⟨fun ⟨hSafe, reply, hMem, hNext⟩ ↦ ⟨hSafe, fun m hm ↦ ?_⟩,
    fun ⟨hSafe, hReply⟩ ↦ OpponentDrawsRestricted.of_step hSafe hReply⟩
  by_cases hEmpty : G.available (p ++ [m]) = ∅
  · exact Or.inl hEmpty
  · have hne : (G.available (p ++ [m])).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    by_cases hWin : insert (reply m hm hne) (opponentStones p) ∈ G.winningUpperSet
    · exact Or.inr (Or.inl ⟨reply m hm hne, hMem m hm hne, hWin⟩)
    · exact Or.inr (Or.inr ⟨reply m hm hne, hMem m hm hne, hNext m hm hne hWin⟩)
lemma moverDrawsRestricted_def (G : RestrictedPositionalGame X) (p : List X) :
    G.MoverDrawsRestricted p ↔ G.available p = ∅ ∨
      (∃ m ∈ G.available p, insert m (moverStones p) ∈ G.winningUpperSet) ∨
      (∃ m ∈ G.available p, G.OpponentDrawsRestricted (p ++ [m])) := Iff.rfl
lemma moverDrawsRestricted_iff {G : RestrictedPositionalGame X} {p : List X} :
    G.MoverDrawsRestricted p ↔ G.available p = ∅ ∨ ∃ m ∈ G.available p,
      insert m (moverStones p) ∈ G.winningUpperSet ∨ G.OpponentDrawsRestricted (p ++ [m]) := by
  rw [moverDrawsRestricted_def]; aesop
lemma opponentDrawsRestricted_iff_moverDrawsRestricted {G : RestrictedPositionalGame X}
    {p : List X} : G.OpponentDrawsRestricted p ↔ G.available p = ∅ ∨
      ((∀ m ∈ G.available p, insert m (moverStones p) ∉ G.winningUpperSet) ∧
       (∀ m ∈ G.available p, G.MoverDrawsRestricted (p ++ [m]))) := by
  rw [opponentDrawsRestricted_iff]; refine ⟨fun ⟨hSafe, hReply⟩ ↦ ?_, ?_⟩
  · by_cases hEmpty : G.available p = ∅
    · exact Or.inl hEmpty
    · refine Or.inr ⟨hSafe, fun m hm ↦ ?_⟩
      rw [moverDrawsRestricted_def, moverStones_snoc]; simpa only [snoc_snoc] using hReply m hm
  · rintro (hEmpty | ⟨hSafe, hMoves⟩)
    · exact ⟨fun m hm ↦ absurd (hEmpty ▸ hm) (Finset.notMem_empty m),
        fun m hm ↦ absurd (hEmpty ▸ hm) (Finset.notMem_empty m)⟩
    · refine ⟨hSafe, fun m hm ↦ ?_⟩; have hMD := hMoves m hm
      rw [moverDrawsRestricted_def, moverStones_snoc] at hMD; simpa only [snoc_snoc] using hMD
/-- Mutual exclusion: a mover who can force a win at `p` denies the opponent even a draw. -/
theorem MoverWinsRestricted.not_opponentDrawsRestricted {G : RestrictedPositionalGame X}
    {p : List X} (h : G.MoverWinsRestricted p) : ¬ G.OpponentDrawsRestricted p := by
  induction h with
  | now m hm hWin => exact fun hd ↦ (opponentDrawsRestricted_iff.mp hd).1 m hm hWin
  | step m hm hne hSafe _ ih =>
    intro hd
    rcases (opponentDrawsRestricted_iff.mp hd).2 m hm with hFull | ⟨r, hr, hWin⟩ | ⟨r, hr, hd'⟩
    · exact hne.ne_empty hFull
    · exact hSafe r hr hWin
    · exact ih r hr hd'
private lemma moverWinsRestricted_or_opponentDrawsRestricted_aux (G : RestrictedPositionalGame X) :
    ∀ k : ℕ, ∀ p : List X, Fintype.card X - p.toFinset.card = k →
      G.MoverWinsRestricted p ∨ G.OpponentDrawsRestricted p := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk; by_cases hWin : G.MoverWinsRestricted p
    · exact Or.inl hWin
    · refine Or.inr (OpponentDrawsRestricted.of_step
        (fun m hm hW ↦ hWin (.now m hm hW)) fun m hm ↦ ?_)
      by_cases hEmpty : G.available (p ++ [m]) = ∅
      · exact Or.inl hEmpty
      · have hne : (G.available (p ++ [m])).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        by_cases hSafe : ∀ r ∈ G.available (p ++ [m]),
            insert r (opponentStones p) ∉ G.winningUpperSet
        · have hEx : ∃ r ∈ G.available (p ++ [m]), ¬ G.MoverWinsRestricted (p ++ [m, r]) := by
            by_contra hCon; exact hWin (.step m hm hne hSafe fun r hr ↦
              Classical.byContradiction fun hnr ↦ hCon ⟨r, hr, hnr⟩)
          obtain ⟨r, hr, hnr⟩ := hEx
          have hmNot : m ∉ p.toFinset := List.mem_toFinset.not.mpr (G.available_notMem p hm)
          have hrNot : r ∉ insert m p.toFinset := by
            have hrp := G.available_notMem (p ++ [m]) hr
            rw [List.mem_append, List.mem_singleton, not_or] at hrp; rw [Finset.mem_insert, not_or]
            exact ⟨hrp.2, List.mem_toFinset.not.mpr hrp.1⟩
          have hTo : (p ++ [m, r]).toFinset = insert r (insert m p.toFinset) := by
            ext x; simp [or_left_comm]
          have hCardEq : (p ++ [m, r]).toFinset.card = p.toFinset.card + 2 := by
            rw [hTo, Finset.card_insert_of_notMem hrNot, Finset.card_insert_of_notMem hmNot]
          have hLe : (p ++ [m, r]).toFinset.card ≤ Fintype.card X := Finset.card_le_univ _
          exact Or.inr (Or.inr ⟨r, hr, (ih _ (by omega) (p ++ [m, r]) rfl).resolve_left hnr⟩)
        · push Not at hSafe; exact Or.inr (Or.inl hSafe)
/-- **Finite Zermelo Determinacy** for restricted positional games. -/
theorem moverWinsRestricted_or_opponentDrawsRestricted (G : RestrictedPositionalGame X)
    (p : List X) : G.MoverWinsRestricted p ∨ G.OpponentDrawsRestricted p :=
  moverWinsRestricted_or_opponentDrawsRestricted_aux G (Fintype.card X - p.toFinset.card) p rfl
/-- The opponent forces at least a draw at `p` iff the active mover cannot force a win at `p`. -/
theorem opponentDrawsRestricted_iff_not_moverWinsRestricted (G : RestrictedPositionalGame X)
    {p : List X} : G.OpponentDrawsRestricted p ↔ ¬ G.MoverWinsRestricted p :=
  ⟨fun hd hw ↦ hw.not_opponentDrawsRestricted hd,
    (G.moverWinsRestricted_or_opponentDrawsRestricted p).resolve_left⟩
/-- A mover who can force a win at `p` can in particular force at least a draw at `p`. -/
theorem MoverWinsRestricted.moverDrawsRestricted {G : RestrictedPositionalGame X} {p : List X}
    (h : G.MoverWinsRestricted p) : G.MoverDrawsRestricted p := by
  induction h with
  | now m hm hWin => exact Or.inr (Or.inl ⟨m, hm, hWin⟩)
  | step m hm _ hSafe _ ih =>
    refine Or.inr (Or.inr ⟨m, hm, opponentDrawsRestricted_iff_moverDrawsRestricted.mpr
      (Or.inr ⟨by simpa only [moverStones_snoc] using hSafe, fun r hr ↦ ?_⟩)⟩)
    simpa only [snoc_snoc] using ih r hr
/-- The first player has a forced winning strategy from `[]` in `G`. -/
def FirstPlayerWins (G : RestrictedPositionalGame X) : Prop := G.MoverWinsRestricted []
/-- The first player has a strategy forcing at least a draw from `[]` in `G`. -/
def FirstPlayerDrawsOrWins (G : RestrictedPositionalGame X) : Prop := G.MoverDrawsRestricted []
/-- The second player has a strategy forcing at least a draw from `[]` in `G`. -/
def SecondPlayerDrawsOrWins (G : RestrictedPositionalGame X) : Prop := G.OpponentDrawsRestricted []
lemma firstPlayerWins_def (G : RestrictedPositionalGame X) :
    G.FirstPlayerWins ↔ G.MoverWinsRestricted [] := Iff.rfl
lemma firstPlayerDrawsOrWins_def (G : RestrictedPositionalGame X) :
    G.FirstPlayerDrawsOrWins ↔ G.MoverDrawsRestricted [] := Iff.rfl
lemma secondPlayerDrawsOrWins_def (G : RestrictedPositionalGame X) :
    G.SecondPlayerDrawsOrWins ↔ G.OpponentDrawsRestricted [] := Iff.rfl
end Decidable
end GameTree
end RestrictedPositionalGame

section UnrestrictedBridge
variable {X : Type*} [Fintype X] [DecidableEq X]
private lemma available_unrestricted_eq_sdiff (F : Set (Finset X)) (p : List X) :
    (unrestrictedPositionalGame X F).available p =
      Finset.univ \ (moverStones p ∪ opponentStones p) := by
  rw [available_unrestrictedPositionalGame, moverStones_union_opponentStones]
private lemma available_unrestricted_snoc_eq_sdiff (F : Set (Finset X)) (p : List X) (m : X) :
    (unrestrictedPositionalGame X F).available (p ++ [m]) =
      Finset.univ \ (insert m (moverStones p) ∪ opponentStones p) := by
  rw [available_unrestricted_eq_sdiff, moverStones_snoc, opponentStones_snoc, Finset.union_comm]
private lemma moverWins_to_restricted_aux (F : Set (Finset X)) :
    ∀ {A C : Finset X},
      MoverWins Finset.univ (unrestrictedPositionalGame X F).winningUpperSet A C →
      ∀ p : List X, A = moverStones p → C = opponentStones p →
        (unrestrictedPositionalGame X F).MoverWinsRestricted p := by
  intro A C h; induction h with
  | now m hm hWin =>
    intro p rfl rfl; exact .now m ((available_unrestricted_eq_sdiff F p).symm ▸ hm) hWin
  | step m hm hne hSafe _ ih =>
    intro p rfl rfl
    refine .step m ((available_unrestricted_eq_sdiff F p).symm ▸ hm)
      ((available_unrestricted_snoc_eq_sdiff F p m).symm ▸ hne)
      (fun r hr ↦ hSafe r (available_unrestricted_snoc_eq_sdiff F p m ▸ hr)) fun r hr ↦ ?_
    exact ih r (available_unrestricted_snoc_eq_sdiff F p m ▸ hr) (p ++ [m, r])
      (moverStones_snoc_snoc p m r).symm (opponentStones_snoc_snoc p m r).symm
/-- **Exact Bridge (`MoverWins`)**: on an unrestricted positional game `(X, F)`, history-based
winning in `RestrictedPositionalGame` coincides with `Combinatorics.MoverWins` on stone sets. -/
theorem moverWinsRestricted_unrestrictedPositionalGame_iff (F : Set (Finset X)) (p : List X) :
    (unrestrictedPositionalGame X F).MoverWinsRestricted p ↔
      MoverWins Finset.univ (unrestrictedPositionalGame X F).winningUpperSet
        (moverStones p) (opponentStones p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ moverWins_to_restricted_aux F h p rfl rfl⟩
  induction h with
  | @now p m hm hWin => exact .now m (available_unrestricted_eq_sdiff F p ▸ hm) hWin
  | @step p m hm hne hSafe _ ih =>
    refine .step m (available_unrestricted_eq_sdiff F p ▸ hm)
      (available_unrestricted_snoc_eq_sdiff F p m ▸ hne)
      (fun r hr ↦ hSafe r ((available_unrestricted_snoc_eq_sdiff F p m).symm ▸ hr)) fun r hr ↦ ?_
    have hRes := ih r ((available_unrestricted_snoc_eq_sdiff F p m).symm ▸ hr)
    rwa [moverStones_snoc_snoc, opponentStones_snoc_snoc] at hRes
/-- **Exact Bridge (`OpponentDraws`)**: on an unrestricted positional game `(X, F)`, history-based
opponent draw-forcing coincides with `Combinatorics.OpponentDraws` on stone sets. -/
theorem opponentDrawsRestricted_unrestrictedPositionalGame_iff (F : Set (Finset X)) (p : List X) :
    (unrestrictedPositionalGame X F).OpponentDrawsRestricted p ↔
      OpponentDraws Finset.univ (unrestrictedPositionalGame X F).winningUpperSet
        (moverStones p) (opponentStones p) := by
  rw [(unrestrictedPositionalGame X F).opponentDrawsRestricted_iff_not_moverWinsRestricted,
    opponentDraws_iff_not_moverWins, moverWinsRestricted_unrestrictedPositionalGame_iff]
/-- **Exact Bridge (`MoverDraws`)**: on an unrestricted positional game `(X, F)`, history-based
mover draw-forcing coincides with `Combinatorics.MoverDraws` on stone sets. -/
theorem moverDrawsRestricted_unrestrictedPositionalGame_iff (F : Set (Finset X)) (p : List X) :
    (unrestrictedPositionalGame X F).MoverDrawsRestricted p ↔
      MoverDraws Finset.univ (unrestrictedPositionalGame X F).winningUpperSet
        (moverStones p) (opponentStones p) := by
  rw [RestrictedPositionalGame.moverDrawsRestricted_def, moverDraws_def,
    available_unrestricted_eq_sdiff]
  refine or_congr_right (or_congr_right
    ⟨fun ⟨m, hm, hd⟩ ↦ ⟨m, hm, ?_⟩, fun ⟨m, hm, hd⟩ ↦ ⟨m, hm, ?_⟩⟩)
  · rwa [opponentDrawsRestricted_unrestrictedPositionalGame_iff, moverStones_snoc,
      opponentStones_snoc] at hd
  · rwa [opponentDrawsRestricted_unrestrictedPositionalGame_iff, moverStones_snoc,
      opponentStones_snoc]
/-- **Strategy-Stealing Theorem** for unrestricted strong positional games. -/
theorem firstPlayerDrawsOrWins_unrestrictedPositionalGame (F : Set (Finset X)) :
    (unrestrictedPositionalGame X F).FirstPlayerDrawsOrWins := by
  rw [RestrictedPositionalGame.firstPlayerDrawsOrWins_def,
    moverDrawsRestricted_unrestrictedPositionalGame_iff, moverStones_nil, opponentStones_nil]
  exact moverDraws_empty (unrestrictedPositionalGame X F).isUpperSet_winningUpperSet Finset.univ
end UnrestrictedBridge

section Benchmarks
/-- Restricted game on `Fin 2` with singleton winning set `{0}` and dead-end restriction. -/
def benchmarkRestrictedGameFin2 : RestrictedPositionalGame (Fin 2) where
  winningSets := {{0}}
  available p := if p = [] then Finset.univ else ∅
  available_notMem p x hx := by split_ifs at hx with hp <;> simp [hp] at hx ⊢
/-- On `benchmarkRestrictedGameFin2`, the first player wins immediately by claiming `0`. -/
theorem firstPlayerWins_benchmarkRestrictedGameFin2 :
    benchmarkRestrictedGameFin2.FirstPlayerWins :=
  .now 0 (Finset.mem_univ 0) ⟨{0}, Set.mem_singleton _, Finset.Subset.refl _⟩
/-- Gravity-style restricted game on `Fin 3` separating restricted from unrestricted play. -/
def gravitySeparationGameFin3 : RestrictedPositionalGame (Fin 3) where
  winningSets := {{0, 2}}
  available p := if p = [] then Finset.univ else if p = [0] then {1} else if p = [0, 1] then {2}
    else ∅
  available_notMem p x hx := by split_ifs at hx with h₀ h₁ h₂ <;> simp_all
/-- Move restrictions can turn a drawn hypergraph into a forced first-player win. -/
theorem firstPlayerWins_gravitySeparationGameFin3_and_not_unrestricted :
    gravitySeparationGameFin3.FirstPlayerWins ∧
      ¬ (unrestrictedPositionalGame (Fin 3) {{0, 2}}).FirstPlayerWins := by
  refine ⟨.step 0 (Finset.mem_univ 0) ⟨1, by simp [gravitySeparationGameFin3]⟩ (fun r hr ↦ ?_)
    (fun r hr ↦ ?_), ?_⟩
  · obtain rfl := Finset.mem_singleton.mp hr; rintro ⟨h, hh, hSub⟩
    dsimp only [gravitySeparationGameFin3] at hh; rw [Set.mem_singleton_iff] at hh; subst hh
    have h0 := hSub (by simp : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))); simp at h0
  · obtain rfl := Finset.mem_singleton.mp hr
    exact .now 2 (by simp [gravitySeparationGameFin3]) ⟨{0, 2}, Set.mem_singleton _, by decide⟩
  · rw [RestrictedPositionalGame.firstPlayerWins_def,
      moverWinsRestricted_unrestrictedPositionalGame_iff, moverStones_nil, opponentStones_nil,
      ← opponentDraws_iff_not_moverWins]
    refine opponentDraws_empty_of_pairing {{0, 2}} (fun _ _ ↦ Finset.subset_univ _)
      (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; decide)
      (fun p hp q hq hpq ↦ absurd (by rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq])
        hpq) fun W ⟨h, hh, hSub⟩ _ ↦ ?_
    simp only [winningSets_unrestrictedPositionalGame, Set.mem_singleton_iff] at hh
    exact ⟨{0, 2}, Finset.mem_singleton_self _, hh ▸ hSub⟩
end Benchmarks

end Papers.arxiv_2108_12839
