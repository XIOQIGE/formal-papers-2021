module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.Preliminaries

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Generalized Regular Expression Size Game (`GRES`)

This module formalizes the generalized regular expression size game $\mathrm{GRES}(k, s, A, B)$
from Section 3 of Miikka Vilander, *Games for Succinctness of Regular Expressions*
(`arXiv:2109.08324v1`), together with shared move-separation helpers used by the companion game
modules `RESAndRESFS` and `ChainEquiv`.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `GRES.SamsonWins`, `GRES.DelilahWins`: inductive characterization of Samson's and Delilah's
  winning strategies in $\mathrm{GRES}(k, s, A, B)$.
- `GRES.SamsonWins.mono_sets`, `GRES.DelilahWins.mono_sets`: monotonicity in the separated sets.
- `GRES.exists_gre_of_samsonWins`, `GRES.samsonWins_of_exists_gre`,
  `GRES.samsonWins_iff_exists_gre`: **Theorem 3.1 (`\label{thm:gpeli}`)**.
- `GRES.delilahWins_of_mem_inter`: **Lemma 3.4 (`\label{lem:sama}`)** for $\mathrm{GRES}$.
- `GRES.LiteralBoundedSamsonWins`, `GRES.literalBounded_counterexample`: formal counterexample
  showing why enforcing $k \ge s$ on intermediate positions (combined with $\neg$-moves
  $(k - 1, s)$) blocks `Theorem 3.1` at boundary $k = s$.

## Source correspondence

Corresponds to Section 3 of `regame.tex`:
- Definition of $\mathrm{GRES}(k, s, A, B)$ (lines 176–187) — `GRES.SamsonWins`, `GRES.DelilahWins`.
- `\label{thm:gpeli}` — `GRES.samsonWins_iff_exists_gre`.
- `\label{lem:sama}` — `GRES.delilahWins_of_mem_inter`.

## Formalization notes

See `README.md#formalization-notes` (Section 3, $\mathrm{GRES}$ position invariant):
requiring $k \ge s$ at every position while transitioning $(k, s) \mapsto (k - 1, s)$ on a
$\neg$-move and setting $s_2 = s - s_1$ in the $\cup$-move/cat-move completeness proof prevents
valid moves when $k = s$ (for example, $k = s = 2$, $A = \{[\mathrm{false}], [\mathrm{true}]\}$,
$B = \{[]\}$ separated by $\neg 1$, as witnessed by `GRES.literalBounded_counterexample`).
Dropping the redundant position invariant $k \ge s$ restores `Theorem 3.1` for all $k, s \in
\mathbb{N}$, and in particular whenever $s \le k$.
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

section MoveHelpers

lemma language_eq_zero_of_separates_zero {α : Type*} {A B : Language α}
    (hsep : LanguageSeparates (0 : Language α) A B) : A = 0 := by
  ext w
  exact ⟨fun hw => absurd (hsep.1 w hw) (Language.notMem_zero w),
    fun hw => absurd hw (Language.notMem_zero w)⟩

lemma exists_pair_of_separates_mul {α : Type*} {L₁ L₂ A B : Language α}
    (hsep : LanguageSeparates (L₁ * L₂) A B) {w : List α} (hw : w ∈ A) :
    ∃ p : List α × List α, p.1 ∈ L₁ ∧ p.2 ∈ L₂ ∧ p.1 ++ p.2 = w := by
  have hmem : w ∈ L₁ * L₂ := hsep.1 w hw
  rw [Language.mem_mul] at hmem
  rcases hmem with ⟨u, hu, v, hv, hcat⟩
  exact ⟨(u, v), hu, hv, hcat⟩

lemma exists_nonempty_split_of_separates_kstar {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) {w : List α} (hw : w ∈ A) (hne : w ≠ []) :
    ∃ ws : List (List α), ws ≠ [] ∧ ws.flatten = w ∧ ∀ u ∈ ws, u ∈ L ∧ u ≠ [] := by
  have hmem : w ∈ L∗ := hsep.1 w hw
  rw [Language.mem_kstar_iff_exists_nonempty] at hmem
  rcases hmem with ⟨ws, hflat, hws⟩
  refine ⟨ws, ?_, hflat.symm, hws⟩
  intro hnil; subst hnil; exact hne hflat

lemma exists_bad_piece_of_separates_kstar {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) {v : List α} (hv : v ∈ B) (vs : List (List α))
    (hflat : vs.flatten = v) :
    ∃ i : Fin vs.length, vs.get i ∉ L := by
  by_contra hall
  push Not at hall
  have hmem : v ∈ L∗ := by
    rw [Language.mem_kstar]
    refine ⟨vs, hflat.symm, fun u hu => ?_⟩
    rcases List.mem_iff_get.mp hu with ⟨i, rfl⟩
    exact hall i
  exact hsep.2 v hv hmem

lemma union_inter_self {α : Type*} {L₁ L₂ A B : Language α}
    (hsep : LanguageSeparates (L₁ + L₂) A B) :
    (A ⊓ L₁) + (A ⊓ L₂) = A := by
  ext w
  constructor
  · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  · intro hw
    rcases hsep.1 w hw with h1 | h2
    · exact Or.inl ⟨hw, h1⟩
    · exact Or.inr ⟨hw, h2⟩

/-- Witness 2-split function for `A` extracted from `LanguageSeparates (L₁ * L₂) A B`. -/
noncomputable def catSplitA {α : Type*} {L₁ L₂ A B : Language α}
    (hsep : LanguageSeparates (L₁ * L₂) A B) : ∀ w : List α, w ∈ A → List α × List α :=
  fun _ hw => (exists_pair_of_separates_mul hsep hw).choose

/-- Witness side-selection function for `B` under concatenation separation by `L₁`. -/
noncomputable def catChooseB {α : Type*} (L₁ : Language α) {B : Language α} :
    ∀ v : List α, v ∈ B → ∀ v₁ v₂ : List α, v₁ ++ v₂ = v → Bool := by
  classical
  exact fun _ _ v₁ _ _ => if v₁ ∈ L₁ then true else false

lemma cat_separates_left {α : Type*} {L₁ L₂ A B : Language α}
    (hsep : LanguageSeparates (L₁ * L₂) A B) :
    LanguageSeparates L₁
      {u | ∃ w, ∃ hw : w ∈ A, (catSplitA hsep w hw).1 = u}
      {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
        catChooseB L₁ v hv v₁ v₂ h = false ∧ v₁ = u} := by
  classical
  refine ⟨?_, ?_⟩
  · rintro u ⟨_, hw, rfl⟩; exact (exists_pair_of_separates_mul hsep hw).choose_spec.1
  · rintro u ⟨_, _, v₁, _, _, hc, rfl⟩
    simp only [catChooseB, ite_eq_right_iff, Bool.true_eq_false, imp_false] at hc
    exact hc

lemma cat_separates_right {α : Type*} {L₁ L₂ A B : Language α}
    (hsep : LanguageSeparates (L₁ * L₂) A B) :
    LanguageSeparates L₂
      {u | ∃ w, ∃ hw : w ∈ A, (catSplitA hsep w hw).2 = u}
      {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
        catChooseB L₁ v hv v₁ v₂ h = true ∧ v₂ = u} := by
  classical
  refine ⟨?_, ?_⟩
  · rintro u ⟨_, hw, rfl⟩; exact (exists_pair_of_separates_mul hsep hw).choose_spec.2.1
  · rintro u ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hmemQ
    simp only [catChooseB, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hc
    exact hsep.2 v hv (hcat ▸ Language.append_mem_mul hc hmemQ)

/-- Witness nonempty multi-split function for `A` extracted from `LanguageSeparates (L∗) A B`. -/
noncomputable def starSplitA {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) : ∀ w : List α, w ∈ A → w ≠ [] → List (List α) :=
  fun _ hw hne => (exists_nonempty_split_of_separates_kstar hsep hw hne).choose

/-- Witness failing-piece selector for `B` extracted from `LanguageSeparates (L∗) A B`. -/
noncomputable def starChooseB {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) :
    ∀ v : List α, v ∈ B → ∀ vs : List (List α), vs.flatten = v → Fin vs.length :=
  fun _ hv vs hflat => (exists_bad_piece_of_separates_kstar hsep hv vs hflat).choose

lemma starSplitA_ne {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) (w : List α) (hw : w ∈ A) (hne : w ≠ []) :
    starSplitA hsep w hw hne ≠ [] :=
  (exists_nonempty_split_of_separates_kstar hsep hw hne).choose_spec.1

lemma starSplitA_flatten {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) (w : List α) (hw : w ∈ A) (hne : w ≠ []) :
    (starSplitA hsep w hw hne).flatten = w :=
  (exists_nonempty_split_of_separates_kstar hsep hw hne).choose_spec.2.1

lemma starSplitA_mem_ne {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) (w : List α) (hw : w ∈ A) (hne : w ≠ [])
    (u : List α) (hu : u ∈ starSplitA hsep w hw hne) : u ≠ [] :=
  ((exists_nonempty_split_of_separates_kstar hsep hw hne).choose_spec.2.2 u hu).2

lemma star_separates {α : Type*} {L A B : Language α}
    (hsep : LanguageSeparates (L∗) A B) :
    LanguageSeparates L
      {u | ∃ w, ∃ hw : w ∈ A, ∃ hne : w ≠ [], u ∈ starSplitA hsep w hw hne}
      {u | ∃ v, ∃ hv : v ∈ B, ∃ vs : List (List α), ∃ h : vs.flatten = v,
        vs.get (starChooseB hsep v hv vs h) = u} := by
  refine ⟨?_, ?_⟩
  · rintro u ⟨_, hw, hne, hu⟩
    exact ((exists_nonempty_split_of_separates_kstar hsep hw hne).choose_spec.2.2 u hu).1
  · rintro u ⟨_, hv, vs, hflat, rfl⟩
    exact (exists_bad_piece_of_separates_kstar hsep hv vs hflat).choose_spec

end MoveHelpers

namespace GRES

variable {α : Type*}

/-- Samson has a winning strategy from position `(k, s, A, B)` in the generalized regular
expression size game $\mathrm{GRES}(k, s, A, B)$.

Every move requires `k > 0` (so at `k = 0` no constructor applies and Delilah wins immediately)
and strictly decreases the size budget `k`, so every play terminates in at most `k` moves. -/
inductive SamsonWins : ℕ → ℕ → Language α → Language α → Prop
  | charMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (a : Option α)
      (hA : ∀ w ∈ A, w = a.toList) (hB : a.toList ∉ B) :
      SamsonWins k s A B
  | emptyMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (hA : A = 0) :
      SamsonWins k s A B
  | unionMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (A₁ A₂ : Language α) (hA₁ : A₁ ≤ A) (hA₂ : A₂ ≤ A) (hU : A₁ + A₂ = A)
      (k₁ k₂ s₁ s₂ : ℕ)
      (hksum : k₁ + k₂ + 1 = k) (hssum : s₁ + s₂ = s)
      (h₁ : SamsonWins k₁ s₁ A₁ B) (h₂ : SamsonWins k₂ s₂ A₂ B) :
      SamsonWins k s A B
  | catMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (splitA : ∀ w : List α, w ∈ A → List α × List α)
      (hsplitA : ∀ w (hw : w ∈ A), (splitA w hw).1 ++ (splitA w hw).2 = w)
      (chooseB : ∀ v : List α, v ∈ B → ∀ v₁ v₂ : List α, v₁ ++ v₂ = v → Bool)
      (k₁ k₂ s₁ s₂ : ℕ)
      (hksum : k₁ + k₂ + 1 = k) (hssum : s₁ + s₂ = s)
      (h₁ : SamsonWins k₁ s₁
        {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).1 = u}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
          chooseB v hv v₁ v₂ h = false ∧ v₁ = u})
      (h₂ : SamsonWins k₂ s₂
        {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).2 = u}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
          chooseB v hv v₁ v₂ h = true ∧ v₂ = u}) :
      SamsonWins k s A B
  | starMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hs : 0 < s)
      (hnilB : [] ∉ B)
      (splitA : ∀ w : List α, w ∈ A → w ≠ [] → List (List α))
      (hsplitA_ne : ∀ w (hw : w ∈ A) (hne : w ≠ []), splitA w hw hne ≠ [])
      (hsplitA_flat : ∀ w (hw : w ∈ A) (hne : w ≠ []), (splitA w hw hne).flatten = w)
      (hsplitA_elem_ne : ∀ w (hw : w ∈ A) (hne : w ≠ []), ∀ u ∈ splitA w hw hne, u ≠ [])
      (chooseB : ∀ v : List α, v ∈ B → ∀ vs : List (List α), vs.flatten = v → Fin vs.length)
      (hnext : SamsonWins (k - 1) (s - 1)
        {u | ∃ w, ∃ hw : w ∈ A, ∃ hne : w ≠ [], u ∈ splitA w hw hne}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ vs : List (List α), ∃ h : vs.flatten = v,
          vs.get (chooseB v hv vs h) = u}) :
      SamsonWins k s A B
  | negMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (hnext : SamsonWins (k - 1) s B A) :
      SamsonWins k s A B

/-- Delilah has a winning strategy from position `(k, s, A, B)` in $\mathrm{GRES}(k, s, A, B)$.
Since $\mathrm{GRES}$ is a finite-horizon game of perfect information (every move strictly
decreases `k`), Delilah has a winning strategy if and only if Samson does not. -/
def DelilahWins (k s : ℕ) (A B : Language α) : Prop :=
  ¬ SamsonWins k s A B

lemma delilahWins_def (k s : ℕ) (A B : Language α) :
    DelilahWins k s A B ↔ ¬ SamsonWins k s A B := Iff.rfl

@[simp] lemma not_samsonWins_zero (s : ℕ) (A B : Language α) :
    ¬ SamsonWins 0 s A B := by
  intro h
  cases h <;> omega

@[simp] lemma delilahWins_zero (s : ℕ) (A B : Language α) :
    DelilahWins 0 s A B :=
  not_samsonWins_zero s A B

/-- Monotonicity of Samson's winning positions with respect to shrinking `A` and `B`. -/
theorem SamsonWins.mono_sets {k s : ℕ} {A A' B B' : Language α}
    (h : SamsonWins k s A B) (hA : A' ≤ A) (hB : B' ≤ B) :
    SamsonWins k s A' B' := by
  induction h generalizing A' B' with
  | charMove hk a hAs hBs =>
    exact .charMove hk a (fun w hw => hAs w (hA hw)) (fun hb => hBs (hB hb))
  | emptyMove hk hAe =>
    refine .emptyMove hk ?_
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    have hmem : w ∈ (0 : Language α) := hAe ▸ hA hw
    exact Language.notMem_zero w hmem
  | unionMove hk A₁ A₂ _ _ hU k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    refine .unionMove hk (A₁ ⊓ A') (A₂ ⊓ A') inf_le_right inf_le_right
      ?_ k₁ k₂ s₁ s₂ hksum hssum
      (ih₁ inf_le_left hB) (ih₂ inf_le_left hB)
    ext w
    constructor
    · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact hw
    · intro hw
      have hmem : w ∈ A₁ + A₂ := hU.symm ▸ hA hw
      rcases hmem with h1 | h2
      · exact Or.inl ⟨h1, hw⟩
      · exact Or.inr ⟨h2, hw⟩
  | catMove hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    refine .catMove hk
      (fun w hw => splitA w (hA hw)) (fun w hw => hsplitA w (hA hw))
      (fun v hv v₁ v₂ h => chooseB v (hB hv) v₁ v₂ h)
      k₁ k₂ s₁ s₂ hksum hssum ?_ ?_
    · refine ih₁ ?_ ?_
      · rintro u ⟨w, hw, rfl⟩; exact ⟨w, hA hw, rfl⟩
      · rintro u ⟨v, hv, v₁, v₂, h, hc, rfl⟩; exact ⟨v, hB hv, v₁, v₂, h, hc, rfl⟩
    · refine ih₂ ?_ ?_
      · rintro u ⟨w, hw, rfl⟩; exact ⟨w, hA hw, rfl⟩
      · rintro u ⟨v, hv, v₁, v₂, h, hc, rfl⟩; exact ⟨v, hB hv, v₁, v₂, h, hc, rfl⟩
  | starMove hk hs hnilB splitA hne hflat helem chooseB _ ih =>
    refine .starMove hk hs (fun hb => hnilB (hB hb))
      (fun w hw hwn => splitA w (hA hw) hwn)
      (fun w hw hwn => hne w (hA hw) hwn)
      (fun w hw hwn => hflat w (hA hw) hwn)
      (fun w hw hwn => helem w (hA hw) hwn)
      (fun v hv vs h => chooseB v (hB hv) vs h) ?_
    refine ih ?_ ?_
    · rintro u ⟨w, hw, hwn, hu⟩; exact ⟨w, hA hw, hwn, hu⟩
    · rintro u ⟨v, hv, vs, h, rfl⟩; exact ⟨v, hB hv, vs, h, rfl⟩
  | negMove hk _ ih =>
    exact .negMove hk (ih hB hA)

/-- Monotonicity of Delilah's winning positions with respect to enlarging `A` and `B`. -/
theorem DelilahWins.mono_sets {k s : ℕ} {A A' B B' : Language α}
    (h : DelilahWins k s A B) (hA : A ≤ A') (hB : B ≤ B') :
    DelilahWins k s A' B' :=
  fun hS => h (hS.mono_sets hA hB)

/-- Soundness of the GRE size game (Theorem 3.1, direction 1 ⇒ 2): if Samson has a winning
strategy in $\mathrm{GRES}(k, s, A, B)$, then there exists a generalized regular expression
separating $A$ from $B$ of size at most $k$ and with at most $s$ stars. -/
theorem exists_gre_of_samsonWins {k s : ℕ} {A B : Language α}
    (h : SamsonWins k s A B) :
    ∃ R : GeneralizedRegularExpression α,
      LanguageSeparates R.matches' A B ∧ R.size ≤ k ∧ R.starCount ≤ s := by
  induction h with
  | charMove hk a hA hB =>
    cases a with
    | none =>
      refine ⟨1, ⟨?_, ?_⟩, by simp; omega, by simp⟩
      · intro w hw
        rw [GeneralizedRegularExpression.matches'_one, Language.mem_one]
        exact hA w hw
      · intro w hw hmem
        rw [GeneralizedRegularExpression.matches'_one, Language.mem_one] at hmem
        subst hmem
        exact hB hw
    | some c =>
      refine ⟨.char c, ⟨?_, ?_⟩, by simp; omega, by simp⟩
      · intro w hw
        rw [GeneralizedRegularExpression.matches'_char]
        exact hA w hw
      · intro w hw hmem
        rw [GeneralizedRegularExpression.matches'_char] at hmem
        change w = [c] at hmem
        subst hmem
        exact hB hw
  | emptyMove hk hA =>
    refine ⟨0, ⟨?_, ?_⟩, by simp; omega, by simp⟩
    · intro w hw; exact absurd (hA ▸ hw) (Language.notMem_zero w)
    · intro w _ hmem; exact Language.notMem_zero w hmem
  | unionMove hk A₁ A₂ _ _ hU k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hsep₁, hsz₁, hst₁⟩
    rcases ih₂ with ⟨R₂, hsep₂, hsz₂, hst₂⟩
    refine ⟨R₁ + R₂, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      have hmem : w ∈ A₁ + A₂ := hU.symm ▸ hw
      rcases hmem with h1 | h2
      · exact Or.inl (hsep₁.1 w h1)
      · exact Or.inr (hsep₂.1 w h2)
    · intro w hw hmem
      rcases hmem with h1 | h2
      · exact hsep₁.2 w hw h1
      · exact hsep₂.2 w hw h2
    · simp only [GeneralizedRegularExpression.size_add]; omega
    · simp only [GeneralizedRegularExpression.starCount_add]; omega
  | catMove hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hsep₁, hsz₁, hst₁⟩
    rcases ih₂ with ⟨R₂, hsep₂, hsz₂, hst₂⟩
    refine ⟨R₁ * R₂, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rw [GeneralizedRegularExpression.matches'_mul, Language.mem_mul]
      refine ⟨(splitA w hw).1, hsep₁.1 _ ⟨w, hw, rfl⟩,
        (splitA w hw).2, hsep₂.1 _ ⟨w, hw, rfl⟩, hsplitA w hw⟩
    · intro v hv hmem
      rw [GeneralizedRegularExpression.matches'_mul, Language.mem_mul] at hmem
      rcases hmem with ⟨v₁, hv₁, v₂, hv₂, hcat⟩
      cases hc : chooseB v hv v₁ v₂ hcat with
      | false =>
        exact hsep₁.2 v₁ ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hv₁
      | true =>
        exact hsep₂.2 v₂ ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hv₂
    · simp only [GeneralizedRegularExpression.size_mul]; omega
    · simp only [GeneralizedRegularExpression.starCount_mul]; omega
  | starMove hk hs hnilB splitA hne hflat helem chooseB _ ih =>
    rcases ih with ⟨R, hsep, hsz, hst⟩
    refine ⟨.star R, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rw [GeneralizedRegularExpression.matches'_star]
      by_cases hwn : w = []
      · subst hwn; exact Language.nil_mem_kstar _
      · rw [Language.mem_kstar]
        exact ⟨splitA w hw hwn, (hflat w hw hwn).symm,
          fun u hu => hsep.1 u ⟨w, hw, hwn, hu⟩⟩
    · intro v hv hmem
      rw [GeneralizedRegularExpression.matches'_star, Language.mem_kstar] at hmem
      rcases hmem with ⟨vs, hvflat, hvs⟩
      let hidx := chooseB v hv vs hvflat.symm
      exact hsep.2 (vs.get hidx) ⟨v, hv, vs, hvflat.symm, rfl⟩ (hvs _ (List.get_mem vs hidx))
    · simp only [GeneralizedRegularExpression.size_star]; omega
    · simp only [GeneralizedRegularExpression.starCount_star]; omega
  | negMove hk _ ih =>
    rcases ih with ⟨R, hsep, hsz, hst⟩
    refine ⟨.neg R, ?_, ?_, hst⟩
    · rw [GeneralizedRegularExpression.matches'_neg, languageSeparates_compl_left_iff]
      exact hsep
    · simp only [GeneralizedRegularExpression.size_neg]; omega

/-- Completeness of the GRE size game (Theorem 3.1, direction 2 ⇒ 1): if a generalized regular
expression separates $A$ from $B$ with size at most $k$ and at most $s$ stars, then Samson has a
winning strategy in $\mathrm{GRES}(k, s, A, B)$. -/
theorem samsonWins_of_exists_gre {k s : ℕ} {A B : Language α}
    (h : ∃ R : GeneralizedRegularExpression α,
      LanguageSeparates R.matches' A B ∧ R.size ≤ k ∧ R.starCount ≤ s) :
    SamsonWins k s A B := by
  classical
  rcases h with ⟨R, hsep, hsz, hst⟩
  induction R generalizing k s A B with
  | zero =>
    exact .emptyMove (lt_of_lt_of_le (by simp [GeneralizedRegularExpression.zero_eq]) hsz)
      (language_eq_zero_of_separates_zero hsep)
  | epsilon =>
    have hk : 0 < k := lt_of_lt_of_le (by simp [GeneralizedRegularExpression.epsilon_eq]) hsz
    refine .charMove hk none ?_ ?_
    · intro w hw
      exact (Language.mem_one w).mp (hsep.1 w hw)
    · intro hnil
      exact hsep.2 [] hnil Language.nil_mem_one
  | char c =>
    have hk : 0 < k := lt_of_lt_of_le (by simp) hsz
    refine .charMove hk (some c) ?_ ?_
    · intro w hw
      exact hsep.1 w hw
    · intro hc
      exact hsep.2 [c] hc rfl
  | plus P Q ihP ihQ =>
    have hP_pos := P.size_pos
    have hQ_pos := Q.size_pos
    change P.size + Q.size + 1 ≤ k at hsz
    change P.starCount + Q.starCount ≤ s at hst
    have hk : 0 < k := by omega
    set k₁ := P.size
    set k₂ := k - k₁ - 1
    set s₁ := P.starCount
    set s₂ := s - s₁
    refine .unionMove hk (A ⊓ P.matches') (A ⊓ Q.matches')
      inf_le_left inf_le_left (union_inter_self hsep)
      k₁ k₂ s₁ s₂ (by omega) (by omega) ?_ ?_
    · refine ihP ⟨fun w hw => hw.2, ?_⟩ le_rfl le_rfl
      intro v hv hmem
      exact hsep.2 v hv (Or.inl hmem)
    · refine ihQ ⟨fun w hw => hw.2, ?_⟩ (by omega) (by omega)
      intro v hv hmem
      exact hsep.2 v hv (Or.inr hmem)
  | comp P Q ihP ihQ =>
    have hP_pos := P.size_pos
    have hQ_pos := Q.size_pos
    change P.size + Q.size + 1 ≤ k at hsz
    change P.starCount + Q.starCount ≤ s at hst
    refine .catMove (by omega) (catSplitA hsep)
      (fun _ hw => (exists_pair_of_separates_mul hsep hw).choose_spec.2.2) (catChooseB P.matches')
      P.size (k - P.size - 1) P.starCount (s - P.starCount) (by omega) (by omega)
      (ihP (cat_separates_left hsep) le_rfl le_rfl)
      (ihQ (cat_separates_right hsep) (by omega) (by omega))
  | star P ihP =>
    have hP_pos := P.size_pos
    change P.size + 1 ≤ k at hsz
    change P.starCount + 1 ≤ s at hst
    refine .starMove (by omega) (by omega) (fun hb => hsep.2 [] hb (Language.nil_mem_kstar _))
      (starSplitA hsep) (starSplitA_ne hsep) (starSplitA_flatten hsep) (starSplitA_mem_ne hsep)
      (starChooseB hsep) (ihP (star_separates hsep) (by omega) (by omega))
  | neg P ihP =>
    have hP_pos := P.size_pos
    change P.size + 1 ≤ k at hsz
    change P.starCount ≤ s at hst
    have hk : 0 < k := by omega
    refine .negMove hk (ihP ?_ (by omega) hst)
    rwa [GeneralizedRegularExpression.matches'_neg, languageSeparates_compl_left_iff] at hsep

/-- **Theorem 3.1 (`\label{thm:gpeli}`)** of Vilander (2021): Samson has a winning strategy in
$\mathrm{GRES}(k, s, A, B)$ if and only if there is a generalized regular expression separating
$A$ from $B$ with size at most $k$ and at most $s$ stars. -/
theorem samsonWins_iff_exists_gre {k s : ℕ} {A B : Language α} :
    SamsonWins k s A B ↔
      ∃ R : GeneralizedRegularExpression α,
        LanguageSeparates R.matches' A B ∧ R.size ≤ k ∧ R.starCount ≤ s :=
  ⟨exists_gre_of_samsonWins, samsonWins_of_exists_gre⟩

/-- **Lemma 3.4 (`\label{lem:sama}`)** of Vilander (2021) for $\mathrm{GRES}$: if a word $w$
belongs to both $A$ and $B$, then Delilah has a winning strategy from $(k, s, A, B)$. -/
theorem delilahWins_of_mem_inter {k s : ℕ} {A B : Language α} {w : List α}
    (hwA : w ∈ A) (hwB : w ∈ B) : DelilahWins k s A B := by
  intro hS
  induction hS generalizing w with
  | charMove hk a hA hB =>
    have heq : w = a.toList := hA w hwA
    exact hB (heq ▸ hwB)
  | emptyMove hk hA =>
    have : w ∈ (0 : Language α) := hA ▸ hwA
    exact Language.notMem_zero w this
  | unionMove hk A₁ A₂ _ _ hU _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hmem : w ∈ A₁ + A₂ := hU.symm ▸ hwA
    rcases hmem with h1 | h2
    · exact ih₁ h1 hwB
    · exact ih₂ h2 hwB
  | catMove hk splitA hsplitA chooseB _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    cases hc : chooseB w hwB (splitA w hwA).1 (splitA w hwA).2 (hsplitA w hwA) with
    | false =>
      exact ih₁ ⟨w, hwA, rfl⟩ ⟨w, hwB, (splitA w hwA).1, (splitA w hwA).2, hsplitA w hwA, hc, rfl⟩
    | true =>
      exact ih₂ ⟨w, hwA, rfl⟩ ⟨w, hwB, (splitA w hwA).1, (splitA w hwA).2, hsplitA w hwA, hc, rfl⟩
  | starMove hk hs hnilB splitA hne hflat helem chooseB _ ih =>
    by_cases hwn : w = []
    · exact hnilB (hwn ▸ hwB)
    · set ws := splitA w hwA hwn
      set idx := chooseB w hwB ws (hflat w hwA hwn)
      exact ih ⟨w, hwA, hwn, List.get_mem ws idx⟩ ⟨w, hwB, ws, hflat w hwA hwn, rfl⟩
  | negMove hk _ ih =>
    exact ih hwB hwA

/-- Literal game variant from Section 3 requiring `s ≤ k` on every intermediate position and
preserving `s` across `¬`-moves (`(k - 1, s, B, A)`). -/
inductive LiteralBoundedSamsonWins : ℕ → ℕ → Language α → Language α → Prop
  | charMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hsk : s ≤ k)
      (a : Option α) (hA : ∀ w ∈ A, w = a.toList) (hB : a.toList ∉ B) :
      LiteralBoundedSamsonWins k s A B
  | emptyMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hsk : s ≤ k) (hA : A = 0) :
      LiteralBoundedSamsonWins k s A B
  | unionMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hsk : s ≤ k)
      (A₁ A₂ : Language α) (hA₁ : A₁ ≤ A) (hA₂ : A₂ ≤ A) (hU : A₁ + A₂ = A)
      (k₁ k₂ s₁ s₂ : ℕ) (h₁le : s₁ ≤ k₁) (h₂le : s₂ ≤ k₂)
      (hksum : k₁ + k₂ + 1 = k) (hssum : s₁ + s₂ = s)
      (h₁ : LiteralBoundedSamsonWins k₁ s₁ A₁ B)
      (h₂ : LiteralBoundedSamsonWins k₂ s₂ A₂ B) :
      LiteralBoundedSamsonWins k s A B
  | catMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hsk : s ≤ k)
      (splitA : ∀ w : List α, w ∈ A → List α × List α)
      (hsplitA : ∀ w (hw : w ∈ A), (splitA w hw).1 ++ (splitA w hw).2 = w)
      (chooseB : ∀ v : List α, v ∈ B → ∀ v₁ v₂ : List α, v₁ ++ v₂ = v → Bool)
      (k₁ k₂ s₁ s₂ : ℕ) (h₁le : s₁ ≤ k₁) (h₂le : s₂ ≤ k₂)
      (hksum : k₁ + k₂ + 1 = k) (hssum : s₁ + s₂ = s)
      (h₁ : LiteralBoundedSamsonWins k₁ s₁
        {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).1 = u}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
          chooseB v hv v₁ v₂ h = false ∧ v₁ = u})
      (h₂ : LiteralBoundedSamsonWins k₂ s₂
        {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).2 = u}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
          chooseB v hv v₁ v₂ h = true ∧ v₂ = u}) :
      LiteralBoundedSamsonWins k s A B
  | starMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hs : 0 < s) (hsk : s ≤ k)
      (hnilB : [] ∉ B)
      (splitA : ∀ w : List α, w ∈ A → w ≠ [] → List (List α))
      (hsplitA_ne : ∀ w (hw : w ∈ A) (hne : w ≠ []), splitA w hw hne ≠ [])
      (hsplitA_flat : ∀ w (hw : w ∈ A) (hne : w ≠ []), (splitA w hw hne).flatten = w)
      (hsplitA_elem_ne : ∀ w (hw : w ∈ A) (hne : w ≠ []), ∀ u ∈ splitA w hw hne, u ≠ [])
      (chooseB : ∀ v : List α, v ∈ B → ∀ vs : List (List α), vs.flatten = v → Fin vs.length)
      (hnext : LiteralBoundedSamsonWins (k - 1) (s - 1)
        {u | ∃ w, ∃ hw : w ∈ A, ∃ hne : w ≠ [], u ∈ splitA w hw hne}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ vs : List (List α), ∃ h : vs.flatten = v,
          vs.get (chooseB v hv vs h) = u}) :
      LiteralBoundedSamsonWins k s A B
  | negMove {k s : ℕ} {A B : Language α} (hk : 0 < k) (hsk : s ≤ k) (hnext_le : s ≤ k - 1)
      (hnext : LiteralBoundedSamsonWins (k - 1) s B A) :
      LiteralBoundedSamsonWins k s A B

/-- Counterexample showing why `Theorem 3.1` fails under the literal position invariant `s ≤ k`:
`R = ¬1` has size `2 ≤ 2` and `0 ≤ 2` stars and separates `A = {[false], [true]}` from `B = {[]}`
over `Bool`, yet Samson has no valid move in `LiteralBoundedSamsonWins 2 2 A B`. -/
theorem literalBounded_counterexample :
    ∃ R : GeneralizedRegularExpression Bool,
      LanguageSeparates R.matches' ({[false], [true]} : Language Bool) {[]} ∧
        R.size ≤ 2 ∧ R.starCount ≤ 2 ∧
        ¬ LiteralBoundedSamsonWins 2 2 ({[false], [true]} : Language Bool) {[]} := by
  refine ⟨.neg 1, ⟨?_, ?_⟩, by simp, by simp, ?_⟩
  · rintro w (rfl | rfl) h <;> cases h
  · rintro w rfl h; exact h rfl
  · intro h
    cases h with
    | charMove _ _ a hA _ =>
      have h0 : [false] = a.toList := hA [false] (Or.inl rfl)
      have h1 : [true] = a.toList := hA [true] (Or.inr rfl)
      have := h0.trans h1.symm
      simp at this
    | emptyMove _ _ hA =>
      have h0 : ([false] : List Bool) ∈ (0 : Language Bool) :=
        hA ▸ (Or.inl rfl : [false] ∈ ({[false], [true]} : Language Bool))
      exact Language.notMem_zero _ h0
    | unionMove _ _ _ _ _ _ _ k₁ k₂ s₁ s₂ h₁le h₂le hksum hssum _ _ => omega
    | catMove _ _ _ _ _ k₁ k₂ s₁ s₂ h₁le h₂le hksum hssum _ _ => omega
    | starMove _ _ _ hnilB => exact hnilB rfl
    | negMove _ _ hnext_le => omega

end GRES

end Papers.arxiv_2109_08324
