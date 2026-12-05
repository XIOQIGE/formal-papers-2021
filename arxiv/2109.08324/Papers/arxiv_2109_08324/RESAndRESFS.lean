module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.GRES

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Size Games for Regular Expressions (`RES`) and RE over Star-Free Expressions (`RESFS`)

This module formalizes the two specialized size games from Section 3 of Miikka Vilander,
*Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`):

- $\mathrm{RES}(k, A, B)$ (`RES.SamsonWins`, `RES.DelilahWins`), obtained from $\mathrm{GRES}$ by
  removing the $\neg$-move and the star budget $s$, together with
  **Theorem 3.2 (`\label{thm:peli}`)** (`RES.samsonWins_iff_exists_re`) and
  **Lemma 3.4 (`\label{lem:sama}`)** (`RES.delilahWins_of_mem_inter`).
- $\mathrm{RESFS}(k, s, A, B)$ (`RESFS.SamsonWins`, `RESFS.DelilahWins`), obtained from
  $\mathrm{GRES}$ by resetting the star budget to `0` on every $\neg$-move (`(k - 1, 0, B, A)`),
  together with **Theorem 3.3 (`\label{thm:speli}`)** (`RESFS.samsonWins_iff_exists_reOverStarFree`)
  and **Lemma 3.4 (`\label{lem:sama}`)** (`RESFS.delilahWins_of_mem_inter`).

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `RES.SamsonWins`, `RES.DelilahWins`, `RES.samsonWins_iff_exists_re` (**Theorem 3.2**).
- `RES.delilahWins_of_mem_inter` (**Lemma 3.4** for $\mathrm{RES}$).
- `RESFS.SamsonWins`, `RESFS.DelilahWins`, `RESFS.samsonWins_iff_exists_reOverStarFree`
  (**Theorem 3.3**).
- `RESFS.delilahWins_of_mem_inter` (**Lemma 3.4** for $\mathrm{RESFS}$).
- `RESFS.LiteralUnchangedNegSamsonWins`, `RESFS.literalUnchangedNeg_counterexample`: counterexample
  showing why the $\neg$-move must decrement $k$ to $(k - 1, 0, B, A)$ rather than keeping $k$.

## Source correspondence

Corresponds to Section 3 of `regame.tex`:
- `\label{thm:peli}` — `RES.samsonWins_iff_exists_re`.
- `\label{thm:speli}` — `RESFS.samsonWins_iff_exists_reOverStarFree`.
- `\label{lem:sama}` — `RES.delilahWins_of_mem_inter`, `RESFS.delilahWins_of_mem_inter`.

## Formalization notes

See `README.md#formalization-notes` (Section 3, $\mathrm{RESFS}$ $\neg$-move transition):
line 241 of `regame.tex` writes $(k, 0, B, A)$ instead of $(k - 1, 0, B, A)$ after a $\neg$-move;
without decrementing $k$, Samson could apply $\neg$-moves indefinitely and win at $k = 1, s = 0$
when separating $A = \{[\mathrm{false}], [\mathrm{true}]\}$ from $B = \{[]\}$ (which requires size
$\ge 2$), as witnessed by `RESFS.literalUnchangedNeg_counterexample`. Using $(k - 1, 0, B, A)$
restores **Theorem 3.3 (`\label{thm:speli}`)** and Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

/-! ### Regular expression size game $\mathrm{RES}$ -/

namespace RES

variable {α : Type*}

/-- Samson has a winning strategy from position `(k, A, B)` in the regular expression size game
$\mathrm{RES}(k, A, B)$ (obtained from $\mathrm{GRES}$ by removing the $\neg$-move and the star
budget $s$). -/
inductive SamsonWins : ℕ → Language α → Language α → Prop
  | charMove {k : ℕ} {A B : Language α} (hk : 0 < k)
      (a : Option α)
      (hA : ∀ w ∈ A, w = a.toList) (hB : a.toList ∉ B) :
      SamsonWins k A B
  | emptyMove {k : ℕ} {A B : Language α} (hk : 0 < k)
      (hA : A = 0) :
      SamsonWins k A B
  | unionMove {k : ℕ} {A B : Language α} (hk : 0 < k)
      (A₁ A₂ : Language α) (hA₁ : A₁ ≤ A) (hA₂ : A₂ ≤ A) (hU : A₁ + A₂ = A)
      (k₁ k₂ : ℕ) (hksum : k₁ + k₂ + 1 = k)
      (h₁ : SamsonWins k₁ A₁ B) (h₂ : SamsonWins k₂ A₂ B) :
      SamsonWins k A B
  | catMove {k : ℕ} {A B : Language α} (hk : 0 < k)
      (splitA : ∀ w : List α, w ∈ A → List α × List α)
      (hsplitA : ∀ w (hw : w ∈ A), (splitA w hw).1 ++ (splitA w hw).2 = w)
      (chooseB : ∀ v : List α, v ∈ B → ∀ v₁ v₂ : List α, v₁ ++ v₂ = v → Bool)
      (k₁ k₂ : ℕ) (hksum : k₁ + k₂ + 1 = k)
      (h₁ : SamsonWins k₁
        {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).1 = u}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
          chooseB v hv v₁ v₂ h = false ∧ v₁ = u})
      (h₂ : SamsonWins k₂
        {u | ∃ w, ∃ hw : w ∈ A, (splitA w hw).2 = u}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ v₁ v₂, ∃ h : v₁ ++ v₂ = v,
          chooseB v hv v₁ v₂ h = true ∧ v₂ = u}) :
      SamsonWins k A B
  | starMove {k : ℕ} {A B : Language α} (hk : 0 < k)
      (hnilB : [] ∉ B)
      (splitA : ∀ w : List α, w ∈ A → w ≠ [] → List (List α))
      (hsplitA_ne : ∀ w (hw : w ∈ A) (hne : w ≠ []), splitA w hw hne ≠ [])
      (hsplitA_flat : ∀ w (hw : w ∈ A) (hne : w ≠ []), (splitA w hw hne).flatten = w)
      (hsplitA_elem_ne : ∀ w (hw : w ∈ A) (hne : w ≠ []), ∀ u ∈ splitA w hw hne, u ≠ [])
      (chooseB : ∀ v : List α, v ∈ B → ∀ vs : List (List α), vs.flatten = v → Fin vs.length)
      (hnext : SamsonWins (k - 1)
        {u | ∃ w, ∃ hw : w ∈ A, ∃ hne : w ≠ [], u ∈ splitA w hw hne}
        {u | ∃ v, ∃ hv : v ∈ B, ∃ vs : List (List α), ∃ h : vs.flatten = v,
          vs.get (chooseB v hv vs h) = u}) :
      SamsonWins k A B

/-- Delilah has a winning strategy from position `(k, A, B)` in $\mathrm{RES}(k, A, B)$. -/
def DelilahWins (k : ℕ) (A B : Language α) : Prop :=
  ¬ SamsonWins k A B

lemma delilahWins_def (k : ℕ) (A B : Language α) :
    DelilahWins k A B ↔ ¬ SamsonWins k A B := Iff.rfl

@[simp] lemma not_samsonWins_zero (A B : Language α) :
    ¬ SamsonWins 0 A B := by
  intro h; cases h <;> omega

@[simp] lemma delilahWins_zero (A B : Language α) :
    DelilahWins 0 A B :=
  not_samsonWins_zero A B

/-- Soundness of $\mathrm{RES}$ (Theorem 3.2, direction 1 ⇒ 2). -/
theorem exists_re_of_samsonWins {k : ℕ} {A B : Language α}
    (h : SamsonWins k A B) :
    ∃ R : RegularExpression α, LanguageSeparates R.matches' A B ∧ reSize R ≤ k := by
  induction h with
  | charMove hk a hA hB =>
    cases a with
    | none =>
      refine ⟨1, ⟨?_, ?_⟩, by simp; omega⟩
      · intro w hw
        rw [RegularExpression.matches'_epsilon, Language.mem_one]
        exact hA w hw
      · intro w hw hmem
        rw [RegularExpression.matches'_epsilon, Language.mem_one] at hmem
        subst hmem; exact hB hw
    | some c =>
      refine ⟨.char c, ⟨?_, ?_⟩, by simp; omega⟩
      · intro w hw
        rw [RegularExpression.matches'_char]
        exact hA w hw
      · intro w hw hmem
        rw [RegularExpression.matches'_char] at hmem
        change w = [c] at hmem
        subst hmem; exact hB hw
  | emptyMove hk hA =>
    refine ⟨0, ⟨?_, ?_⟩, by simp; omega⟩
    · intro w hw; exact absurd (hA ▸ hw) (Language.notMem_zero w)
    · intro w _ hmem; exact Language.notMem_zero w hmem
  | unionMove hk A₁ A₂ _ _ hU k₁ k₂ hksum _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hsep₁, hsz₁⟩
    rcases ih₂ with ⟨R₂, hsep₂, hsz₂⟩
    refine ⟨R₁ + R₂, ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      have hmem : w ∈ A₁ + A₂ := hU.symm ▸ hw
      rcases hmem with h1 | h2
      · exact Or.inl (hsep₁.1 w h1)
      · exact Or.inr (hsep₂.1 w h2)
    · intro w hw hmem
      rcases hmem with h1 | h2
      · exact hsep₁.2 w hw h1
      · exact hsep₂.2 w hw h2
    · simp only [reSize_add]; omega
  | catMove hk splitA hsplitA chooseB k₁ k₂ hksum _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hsep₁, hsz₁⟩
    rcases ih₂ with ⟨R₂, hsep₂, hsz₂⟩
    refine ⟨R₁ * R₂, ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      rw [RegularExpression.matches'_mul, Language.mem_mul]
      refine ⟨(splitA w hw).1, hsep₁.1 _ ⟨w, hw, rfl⟩,
        (splitA w hw).2, hsep₂.1 _ ⟨w, hw, rfl⟩, hsplitA w hw⟩
    · intro v hv hmem
      rw [RegularExpression.matches'_mul, Language.mem_mul] at hmem
      rcases hmem with ⟨v₁, hv₁, v₂, hv₂, hcat⟩
      cases hc : chooseB v hv v₁ v₂ hcat with
      | false => exact hsep₁.2 v₁ ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hv₁
      | true => exact hsep₂.2 v₂ ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hv₂
    · simp only [reSize_mul]; omega
  | starMove hk hnilB splitA hne hflat helem chooseB _ ih =>
    rcases ih with ⟨R, hsep, hsz⟩
    refine ⟨.star R, ⟨?_, ?_⟩, ?_⟩
    · intro w hw
      rw [RegularExpression.matches'_star]
      by_cases hwn : w = []
      · subst hwn; exact Language.nil_mem_kstar _
      · rw [Language.mem_kstar]
        exact ⟨splitA w hw hwn, (hflat w hw hwn).symm, fun u hu => hsep.1 u ⟨w, hw, hwn, hu⟩⟩
    · intro v hv hmem
      rw [RegularExpression.matches'_star, Language.mem_kstar] at hmem
      rcases hmem with ⟨vs, hvflat, hvs⟩
      let hidx := chooseB v hv vs hvflat.symm
      exact hsep.2 (vs.get hidx) ⟨v, hv, vs, hvflat.symm, rfl⟩ (hvs _ (List.get_mem vs hidx))
    · simp only [reSize_star]; omega

/-- Completeness of $\mathrm{RES}$ (Theorem 3.2, direction 2 ⇒ 1). -/
theorem samsonWins_of_exists_re {k : ℕ} {A B : Language α}
    (h : ∃ R : RegularExpression α, LanguageSeparates R.matches' A B ∧ reSize R ≤ k) :
    SamsonWins k A B := by
  classical
  rcases h with ⟨R, hsep, hsz⟩
  induction R generalizing k A B with
  | zero =>
    exact .emptyMove (lt_of_lt_of_le (by simp) hsz) (language_eq_zero_of_separates_zero hsep)
  | epsilon =>
    have hk : 0 < k := lt_of_lt_of_le (by simp) hsz
    refine .charMove hk none ?_ ?_
    · intro w hw; exact (Language.mem_one w).mp (hsep.1 w hw)
    · intro hnil; exact hsep.2 [] hnil Language.nil_mem_one
  | char c =>
    have hk : 0 < k := lt_of_lt_of_le (by simp) hsz
    refine .charMove hk (some c) ?_ ?_
    · intro w hw; exact hsep.1 w hw
    · intro hc; exact hsep.2 [c] hc rfl
  | plus P Q ihP ihQ =>
    have hP_pos := reSize_pos P
    have hQ_pos := reSize_pos Q
    change reSize P + reSize Q + 1 ≤ k at hsz
    have hk : 0 < k := by omega
    set k₁ := reSize P
    set k₂ := k - k₁ - 1
    refine .unionMove hk (A ⊓ P.matches') (A ⊓ Q.matches') inf_le_left inf_le_left
      (union_inter_self hsep) k₁ k₂ (by omega) ?_ ?_
    · refine ihP ⟨fun w hw => hw.2, ?_⟩ le_rfl
      intro v hv hmem; exact hsep.2 v hv (Or.inl hmem)
    · refine ihQ ⟨fun w hw => hw.2, ?_⟩ (by omega)
      intro v hv hmem; exact hsep.2 v hv (Or.inr hmem)
  | comp P Q ihP ihQ =>
    have hP_pos := reSize_pos P
    have hQ_pos := reSize_pos Q
    change reSize P + reSize Q + 1 ≤ k at hsz
    refine .catMove (by omega) (catSplitA hsep)
      (fun _ hw => (exists_pair_of_separates_mul hsep hw).choose_spec.2.2) (catChooseB P.matches')
      (reSize P) (k - reSize P - 1) (by omega)
      (ihP (cat_separates_left hsep) le_rfl)
      (ihQ (cat_separates_right hsep) (by omega))
  | star P ihP =>
    have hP_pos := reSize_pos P
    change reSize P + 1 ≤ k at hsz
    refine .starMove (by omega) (fun hb => hsep.2 [] hb (Language.nil_mem_kstar _))
      (starSplitA hsep) (starSplitA_ne hsep) (starSplitA_flatten hsep) (starSplitA_mem_ne hsep)
      (starChooseB hsep) (ihP (star_separates hsep) (by omega))

/-- **Theorem 3.2 (`\label{thm:peli}`)** of Vilander (2021): Samson has a winning strategy in
$\mathrm{RES}(k, A, B)$ if and only if there is a regular expression separating $A$ from $B$ with
size at most $k$. -/
theorem samsonWins_iff_exists_re {k : ℕ} {A B : Language α} :
    SamsonWins k A B ↔
      ∃ R : RegularExpression α, LanguageSeparates R.matches' A B ∧ reSize R ≤ k :=
  ⟨exists_re_of_samsonWins, samsonWins_of_exists_re⟩

/-- **Lemma 3.4 (`\label{lem:sama}`)** for $\mathrm{RES}$: if a word belongs to both $A$ and $B$,
then Delilah wins $\mathrm{RES}(k, A, B)$. -/
theorem delilahWins_of_mem_inter {k : ℕ} {A B : Language α} {w : List α}
    (hwA : w ∈ A) (hwB : w ∈ B) : DelilahWins k A B := by
  intro hS
  rcases exists_re_of_samsonWins hS with ⟨R, hsep, _⟩
  exact hsep.2 w hwB (hsep.1 w hwA)

end RES

/-! ### RE over star-free size game $\mathrm{RESFS}$ -/

namespace RESFS

variable {α : Type*}

/-- Samson has a winning strategy from position `(k, s, A, B)` in the RE over star-free size game
$\mathrm{RESFS}(k, s, A, B)$, obtained from $\mathrm{GRES}$ by setting the star resource to `0`
on every $\neg$-move (`(k - 1, 0, B, A)`). -/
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
      (hnext : SamsonWins (k - 1) 0 B A) :
      SamsonWins k s A B

/-- Delilah has a winning strategy from position `(k, s, A, B)` in $\mathrm{RESFS}(k, s, A, B)$. -/
def DelilahWins (k s : ℕ) (A B : Language α) : Prop :=
  ¬ SamsonWins k s A B

lemma delilahWins_def (k s : ℕ) (A B : Language α) :
    DelilahWins k s A B ↔ ¬ SamsonWins k s A B := Iff.rfl

@[simp] lemma not_samsonWins_zero (s : ℕ) (A B : Language α) :
    ¬ SamsonWins 0 s A B := by
  intro h; cases h <;> omega

@[simp] lemma delilahWins_zero (s : ℕ) (A B : Language α) :
    DelilahWins 0 s A B :=
  not_samsonWins_zero s A B

/-- Every winning strategy for Samson in $\mathrm{RESFS}(k, s, A, B)$ is also a winning strategy
in $\mathrm{GRES}(k, s, A, B)$. -/
theorem SamsonWins.toGRES {k s : ℕ} {A B : Language α} (h : SamsonWins k s A B) :
    GRES.SamsonWins k s A B := by
  induction h with
  | charMove hk a hA hB => exact .charMove hk a hA hB
  | emptyMove hk hA => exact .emptyMove hk hA
  | unionMove hk A₁ A₂ hA₁ hA₂ hU k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    exact .unionMove hk A₁ A₂ hA₁ hA₂ hU k₁ k₂ s₁ s₂ hksum hssum ih₁ ih₂
  | catMove hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    exact .catMove hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum ih₁ ih₂
  | starMove hk hs hnilB splitA hne hflat helem chooseB _ ih =>
    exact .starMove hk hs hnilB splitA hne hflat helem chooseB ih
  | negMove hk _ ih =>
    rcases GRES.exists_gre_of_samsonWins ih with ⟨R, hsep, hsz, hst⟩
    exact GRES.samsonWins_of_exists_gre ⟨.neg R,
      by rwa [GeneralizedRegularExpression.matches'_neg, languageSeparates_compl_left_iff],
      by simp; omega, by simp; omega⟩

/-- At star budget `0`, $\mathrm{RESFS}(k, 0, A, B)$ and $\mathrm{GRES}(k, 0, A, B)$ coincide. -/
theorem samsonWins_zero_iff_gres {k : ℕ} {A B : Language α} :
    SamsonWins k 0 A B ↔ GRES.SamsonWins k 0 A B := by
  constructor
  · exact SamsonWins.toGRES
  · intro h
    suffices ∀ {k s : ℕ} {A B : Language α}, GRES.SamsonWins k s A B → s = 0 →
        SamsonWins k 0 A B from this h rfl
    intro k' s' A' B' hG hs0
    induction hG with
    | charMove hk a hA hB => exact .charMove hk a hA hB
    | emptyMove hk hA => exact .emptyMove hk hA
    | unionMove hk A₁ A₂ hA₁ hA₂ hU k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
      have hs1 : s₁ = 0 := by omega
      have hs2 : s₂ = 0 := by omega
      exact .unionMove hk A₁ A₂ hA₁ hA₂ hU k₁ k₂ 0 0 hksum rfl (ih₁ hs1) (ih₂ hs2)
    | catMove hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
      have hs1 : s₁ = 0 := by omega
      have hs2 : s₂ = 0 := by omega
      exact .catMove hk splitA hsplitA chooseB k₁ k₂ 0 0 hksum rfl (ih₁ hs1) (ih₂ hs2)
    | starMove hk hs => omega
    | negMove hk _ ih => exact .negMove hk (ih hs0)

/-- Soundness of $\mathrm{RESFS}$ (Theorem 3.3, direction 1 ⇒ 2). -/
theorem exists_reOverStarFree_of_samsonWins {k s : ℕ} {A B : Language α}
    (h : SamsonWins k s A B) :
    ∃ R : GeneralizedRegularExpression α,
      R.IsReOverStarFree ∧ LanguageSeparates R.matches' A B ∧ R.size ≤ k ∧ R.starCount ≤ s := by
  induction h with
  | charMove hk a hA hB =>
    cases a with
    | none =>
      refine ⟨1, GeneralizedRegularExpression.isReOverStarFree_one, ⟨?_, ?_⟩,
        by simp; omega, by simp⟩
      · intro w hw
        rw [GeneralizedRegularExpression.matches'_one, Language.mem_one]
        exact hA w hw
      · intro w hw hmem
        rw [GeneralizedRegularExpression.matches'_one, Language.mem_one] at hmem
        subst hmem; exact hB hw
    | some c =>
      refine ⟨.char c, GeneralizedRegularExpression.isReOverStarFree_char c, ⟨?_, ?_⟩,
        by simp; omega, by simp⟩
      · intro w hw
        rw [GeneralizedRegularExpression.matches'_char]
        exact hA w hw
      · intro w hw hmem
        rw [GeneralizedRegularExpression.matches'_char] at hmem
        change w = [c] at hmem
        subst hmem; exact hB hw
  | emptyMove hk hA =>
    refine ⟨0, GeneralizedRegularExpression.isReOverStarFree_zero, ⟨?_, ?_⟩,
      by simp; omega, by simp⟩
    · intro w hw; exact absurd (hA ▸ hw) (Language.notMem_zero w)
    · intro w _ hmem; exact Language.notMem_zero w hmem
  | unionMove hk A₁ A₂ _ _ hU k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hsf₁, hsep₁, hsz₁, hst₁⟩
    rcases ih₂ with ⟨R₂, hsf₂, hsep₂, hsz₂, hst₂⟩
    refine ⟨R₁ + R₂, .plus hsf₁ hsf₂, ⟨?_, ?_⟩, ?_, ?_⟩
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
    rcases ih₁ with ⟨R₁, hsf₁, hsep₁, hsz₁, hst₁⟩
    rcases ih₂ with ⟨R₂, hsf₂, hsep₂, hsz₂, hst₂⟩
    refine ⟨R₁ * R₂, .comp hsf₁ hsf₂, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rw [GeneralizedRegularExpression.matches'_mul, Language.mem_mul]
      refine ⟨(splitA w hw).1, hsep₁.1 _ ⟨w, hw, rfl⟩,
        (splitA w hw).2, hsep₂.1 _ ⟨w, hw, rfl⟩, hsplitA w hw⟩
    · intro v hv hmem
      rw [GeneralizedRegularExpression.matches'_mul, Language.mem_mul] at hmem
      rcases hmem with ⟨v₁, hv₁, v₂, hv₂, hcat⟩
      cases hc : chooseB v hv v₁ v₂ hcat with
      | false => exact hsep₁.2 v₁ ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hv₁
      | true => exact hsep₂.2 v₂ ⟨v, hv, v₁, v₂, hcat, hc, rfl⟩ hv₂
    · simp only [GeneralizedRegularExpression.size_mul]; omega
    · simp only [GeneralizedRegularExpression.starCount_mul]; omega
  | starMove hk hs hnilB splitA hne hflat helem chooseB _ ih =>
    rcases ih with ⟨R, hsf, hsep, hsz, hst⟩
    refine ⟨.star R, .star hsf, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rw [GeneralizedRegularExpression.matches'_star]
      by_cases hwn : w = []
      · subst hwn; exact Language.nil_mem_kstar _
      · rw [Language.mem_kstar]
        exact ⟨splitA w hw hwn, (hflat w hw hwn).symm, fun u hu => hsep.1 u ⟨w, hw, hwn, hu⟩⟩
    · intro v hv hmem
      rw [GeneralizedRegularExpression.matches'_star, Language.mem_kstar] at hmem
      rcases hmem with ⟨vs, hvflat, hvs⟩
      let hidx := chooseB v hv vs hvflat.symm
      exact hsep.2 (vs.get hidx) ⟨v, hv, vs, hvflat.symm, rfl⟩ (hvs _ (List.get_mem vs hidx))
    · simp only [GeneralizedRegularExpression.size_star]; omega
    · simp only [GeneralizedRegularExpression.starCount_star]; omega
  | negMove hk _ ih =>
    rcases ih with ⟨R, _, hsep, hsz, hst⟩
    have hsf : R.IsStarFree := Nat.eq_zero_of_le_zero hst
    refine ⟨.neg R, .of_isStarFree hsf, ?_, ?_, ?_⟩
    · rw [GeneralizedRegularExpression.matches'_neg, languageSeparates_compl_left_iff]
      exact hsep
    · simp only [GeneralizedRegularExpression.size_neg]; omega
    · simp only [GeneralizedRegularExpression.starCount_neg]; omega

/-- Completeness of $\mathrm{RESFS}$ (Theorem 3.3, direction 2 ⇒ 1). -/
theorem samsonWins_of_exists_reOverStarFree {k s : ℕ} {A B : Language α}
    (h : ∃ R : GeneralizedRegularExpression α,
      R.IsReOverStarFree ∧ LanguageSeparates R.matches' A B ∧ R.size ≤ k ∧ R.starCount ≤ s) :
    SamsonWins k s A B := by
  classical
  rcases h with ⟨R, hsf, hsep, hsz, hst⟩
  induction R generalizing k s A B with
  | zero =>
    exact .emptyMove (lt_of_lt_of_le (by simp [GeneralizedRegularExpression.zero_eq]) hsz)
      (language_eq_zero_of_separates_zero hsep)
  | epsilon =>
    have hk : 0 < k := lt_of_lt_of_le (by simp [GeneralizedRegularExpression.epsilon_eq]) hsz
    refine .charMove hk none ?_ ?_
    · intro w hw; exact (Language.mem_one w).mp (hsep.1 w hw)
    · intro hnil; exact hsep.2 [] hnil Language.nil_mem_one
  | char c =>
    have hk : 0 < k := lt_of_lt_of_le (by simp) hsz
    refine .charMove hk (some c) ?_ ?_
    · intro w hw; exact hsep.1 w hw
    · intro hc; exact hsep.2 [c] hc rfl
  | plus P Q ihP ihQ =>
    have hP_pos := P.size_pos
    have hQ_pos := Q.size_pos
    have hsf' : P.IsReOverStarFree ∧ Q.IsReOverStarFree :=
      GeneralizedRegularExpression.isReOverStarFree_add_iff.mp hsf
    change P.size + Q.size + 1 ≤ k at hsz
    change P.starCount + Q.starCount ≤ s at hst
    have hk : 0 < k := by omega
    set k₁ := P.size
    set k₂ := k - k₁ - 1
    set s₁ := P.starCount
    set s₂ := s - s₁
    refine .unionMove hk (A ⊓ P.matches') (A ⊓ Q.matches') inf_le_left inf_le_left
      (union_inter_self hsep) k₁ k₂ s₁ s₂ (by omega) (by omega) ?_ ?_
    · refine ihP hsf'.1 ⟨fun w hw => hw.2, ?_⟩ le_rfl le_rfl
      intro v hv hmem; exact hsep.2 v hv (Or.inl hmem)
    · refine ihQ hsf'.2 ⟨fun w hw => hw.2, ?_⟩ (by omega) (by omega)
      intro v hv hmem; exact hsep.2 v hv (Or.inr hmem)
  | comp P Q ihP ihQ =>
    have hP_pos := P.size_pos
    have hQ_pos := Q.size_pos
    have hsf' : P.IsReOverStarFree ∧ Q.IsReOverStarFree :=
      GeneralizedRegularExpression.isReOverStarFree_mul_iff.mp hsf
    change P.size + Q.size + 1 ≤ k at hsz
    change P.starCount + Q.starCount ≤ s at hst
    refine .catMove (by omega) (catSplitA hsep)
      (fun _ hw => (exists_pair_of_separates_mul hsep hw).choose_spec.2.2) (catChooseB P.matches')
      P.size (k - P.size - 1) P.starCount (s - P.starCount) (by omega) (by omega)
      (ihP hsf'.1 (cat_separates_left hsep) le_rfl le_rfl)
      (ihQ hsf'.2 (cat_separates_right hsep) (by omega) (by omega))
  | star P ihP =>
    have hP_pos := P.size_pos
    have hsf' : P.IsReOverStarFree :=
      GeneralizedRegularExpression.isReOverStarFree_star_iff.mp hsf
    change P.size + 1 ≤ k at hsz
    change P.starCount + 1 ≤ s at hst
    refine .starMove (by omega) (by omega) (fun hb => hsep.2 [] hb (Language.nil_mem_kstar _))
      (starSplitA hsep) (starSplitA_ne hsep) (starSplitA_flatten hsep) (starSplitA_mem_ne hsep)
      (starChooseB hsep) (ihP hsf' (star_separates hsep) (by omega) (by omega))
  | neg P ihP =>
    have hP_pos := P.size_pos
    have hsf' : P.IsStarFree :=
      GeneralizedRegularExpression.isReOverStarFree_neg_iff.mp hsf
    change P.size + 1 ≤ k at hsz
    have hk : 0 < k := by omega
    refine .negMove hk (ihP (.of_isStarFree hsf') ?_ (by omega) (by rw [hsf']))
    rwa [GeneralizedRegularExpression.matches'_neg, languageSeparates_compl_left_iff] at hsep

/-- **Theorem 3.3 (`\label{thm:speli}`)** of Vilander (2021): Samson has a winning strategy in
$\mathrm{RESFS}(k, s, A, B)$ if and only if there is an RE over star-free expression separating
$A$ from $B$ with size at most $k$ and at most $s$ stars. -/
theorem samsonWins_iff_exists_reOverStarFree {k s : ℕ} {A B : Language α} :
    SamsonWins k s A B ↔
      ∃ R : GeneralizedRegularExpression α,
        R.IsReOverStarFree ∧ LanguageSeparates R.matches' A B ∧ R.size ≤ k ∧ R.starCount ≤ s :=
  ⟨exists_reOverStarFree_of_samsonWins, samsonWins_of_exists_reOverStarFree⟩

/-- **Lemma 3.4 (`\label{lem:sama}`)** for $\mathrm{RESFS}$: if a word belongs to both $A$ and
$B$, then Delilah wins $\mathrm{RESFS}(k, s, A, B)$. -/
theorem delilahWins_of_mem_inter {k s : ℕ} {A B : Language α} {w : List α}
    (hwA : w ∈ A) (hwB : w ∈ B) : DelilahWins k s A B :=
  fun hS => GRES.delilahWins_of_mem_inter hwA hwB hS.toGRES

/-- Literal transition variant from Section 3 (line 241 of `regame.tex`) where a $\neg$-move
from `(k, s, A, B)` moves to `(k, 0, B, A)` instead of `(k - 1, 0, B, A)`. -/
inductive LiteralUnchangedNegSamsonWins : ℕ → ℕ → Language α → Language α → Prop
  | charMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (a : Option α)
      (hA : ∀ w ∈ A, w = a.toList) (hB : a.toList ∉ B) :
      LiteralUnchangedNegSamsonWins k s A B
  | emptyMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (hA : A = 0) :
      LiteralUnchangedNegSamsonWins k s A B
  | negMove {k s : ℕ} {A B : Language α} (hk : 0 < k)
      (hnext : LiteralUnchangedNegSamsonWins k 0 B A) :
      LiteralUnchangedNegSamsonWins k s A B

/-- Counterexample showing why `RESFS` must transition `(k, s, A, B) ↦ (k - 1, 0, B, A)` rather
than `(k, 0, B, A)`: with unchanged `k`, Samson wins at `k = 1, s = 0` for
`A = {[false], [true]}` and `B = {[]}`, even though no GRE of size `≤ 1` separates `A` from `B`. -/
theorem literalUnchangedNeg_counterexample :
    LiteralUnchangedNegSamsonWins 1 0 ({[false], [true]} : Language Bool) {[]} ∧
      ∀ R : GeneralizedRegularExpression Bool,
        LanguageSeparates R.matches' ({[false], [true]} : Language Bool) {[]} → 2 ≤ R.size := by
  refine ⟨.negMove Nat.one_pos
      (.charMove Nat.one_pos none (fun w hw => hw) (by rintro (h | h) <;> cases h)), ?_⟩
  intro R hsep
  have hS : GRES.SamsonWins R.size R.starCount ({[false], [true]} : Language Bool) {[]} :=
    GRES.samsonWins_of_exists_gre ⟨R, hsep, le_rfl, le_rfl⟩
  by_contra hlt
  have hsz1 : R.size = 1 := by have := R.size_pos; omega
  rw [hsz1] at hS
  cases hS with
  | charMove _ a hA _ =>
    have h0 : [false] = a.toList := hA [false] (Or.inl rfl)
    have h1 : [true] = a.toList := hA [true] (Or.inr rfl)
    have := h0.trans h1.symm
    simp at this
  | emptyMove _ hA =>
    have h0 : ([false] : List Bool) ∈ (0 : Language Bool) :=
      hA ▸ (Or.inl rfl : [false] ∈ ({[false], [true]} : Language Bool))
    exact Language.notMem_zero _ h0
  | unionMove _ _ _ _ _ _ k₁ _ _ _ hksum _ h₁ _ =>
    have hk₁ : k₁ = 0 := by omega
    rw [hk₁] at h₁
    exact GRES.not_samsonWins_zero _ _ _ h₁
  | catMove _ _ _ _ k₁ _ _ _ hksum _ h₁ _ =>
    have hk₁ : k₁ = 0 := by omega
    rw [hk₁] at h₁
    exact GRES.not_samsonWins_zero _ _ _ h₁
  | starMove _ _ hnilB => exact hnilB ((Language.mem_one _).mpr rfl)
  | negMove _ hnext => exact GRES.not_samsonWins_zero _ _ _ hnext

end RESFS

end Papers.arxiv_2109_08324
