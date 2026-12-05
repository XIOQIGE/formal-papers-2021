module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.MaskLowerBound
public import Papers.arxiv_2101_07495.Tameness

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Witness Languages Not in `P(DA)` and `sp`-Variety Proof for `DA` (`arXiv:2101.07495`, Section 4)

Under standard Lean axioms, this module formalizes Proposition 4.2, Lemma 4.3, and the
consequence that `DA` (`MonoidVariety.da`) is an `sp`-variety (and hence tame):

* Witness languages `langCAB` (`(c + ab)*` over `Fin 3`), `langBAB` (`(b + ab)*` over `Bool`), and
  `langModA k` (`b* ((a b*)^k)*` over `Bool` for `k ≥ 2`), together with safety of their underlying
  word sets (`isSafeDelta_deltaCAB`, `isSafeDelta_deltaBAB`, `isSafeDelta_deltaAB`).
* **Proposition 4.2 (`\label{prop-main-PDA}`)**: `prop_main_PDA`, proving that `langCAB`, `langBAB`,
  and `langModA k` (`k ≥ 2`) are regular languages not in `ProgVariety _ MonoidVariety.da`.
* **Lemma 4.3 (`\label{lem:DA-Witness_languages_non-membership}`)**:
  `da_witness_languages_non_membership`, proving from first principles that if `S¹ ∉ DA` for a
  finite non-empty semigroup `S`, then one of `langCAB`, `langBAB`, or `langModA k` (`k ≥ 2`) is
  recognized by a morphism `μ : Σ* →* S¹` mapping `Σ⁺` into `S`.
* `isSpVariety_da : IsSpVariety MonoidVariety.da` and `isTame_da : IsTame MonoidVariety.da`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib Cslib.BranchingPrograms

/-! ### 1. The Three Witness Languages and Their Regularity -/

/-- Block set `Δ_CAB = {[2], [0, 1]}` representing `{c, ab}` over `Fin 3`
(`0 = a, 1 = b, 2 = c`, Section 4, p. 13). -/
@[expose]
def deltaCAB : Finset (List (Fin 3)) :=
  {[2], [0, 1]}

@[simp]
theorem two_mem_deltaCAB : ([2] : List (Fin 3)) ∈ deltaCAB := by
  simp [deltaCAB]

@[simp]
theorem zero_one_mem_deltaCAB : ([0, 1] : List (Fin 3)) ∈ deltaCAB := by
  simp [deltaCAB]

/-- Membership characterization for `deltaCAB`. -/
theorem mem_deltaCAB_iff {u : List (Fin 3)} :
    u ∈ deltaCAB ↔ u = [2] ∨ u = [0, 1] := by
  simp [deltaCAB]

/-- Witness language `(c + ab)*` over `Fin 3` (`0 = a, 1 = b, 2 = c`, Section 4, p. 13). -/
@[expose]
def langCAB : _root_.Language (Fin 3) :=
  {w : List (Fin 3) | InDeltaStar deltaCAB w}

/-- Block set `Δ_BAB = {[false], [true, false]}` representing `{b, ab}` over `Bool`
(`true = a, false = b`, Section 4, p. 13). -/
@[expose]
def deltaBAB : Finset (List Bool) :=
  {[false], [true, false]}

@[simp]
theorem false_mem_deltaBAB : ([false] : List Bool) ∈ deltaBAB := by
  simp [deltaBAB]

@[simp]
theorem true_false_mem_deltaBAB : ([true, false] : List Bool) ∈ deltaBAB := by
  simp [deltaBAB]

/-- Membership characterization for `deltaBAB`. -/
theorem mem_deltaBAB_iff {u : List Bool} :
    u ∈ deltaBAB ↔ u = [false] ∨ u = [true, false] := by
  simp [deltaBAB]

/-- Witness language `(b + ab)*` over `Bool` (`true = a, false = b`, Section 4, p. 13). -/
@[expose]
def langBAB : _root_.Language Bool :=
  {w : List Bool | InDeltaStar deltaBAB w}

/-- Block set `Δ_AB = {[true], [false]}` representing `{a, b}` over `Bool` (Section 4, p. 15). -/
@[expose]
def deltaAB : Finset (List Bool) :=
  {[true], [false]}

/-- Witness language `b* ((a b*)^k)*` of words over `Bool` (`true = a, false = b`) whose number of
`true` letters is divisible by `k` (Section 4, p. 13). -/
@[expose]
def langModA (k : ℕ) : _root_.Language Bool :=
  {w : List Bool | w.count true % k = 0}

/-- Exact local characterization of `w ∈ (b + ab)*` (`InDeltaStar deltaBAB w`): every `true`
occurrence is immediately followed by `false`. -/
theorem inDeltaStar_deltaBAB_iff (w : List Bool) :
    InDeltaStar deltaBAB w ↔
      ∀ (k : ℕ) (hk : k < w.length), w[k]'hk = true →
        ∃ hk1 : k + 1 < w.length, w[k + 1]'hk1 = false := by
  constructor
  · intro h
    induction h with
    | nil => intro k hk; simp at hk
    | @append u v hu _ ih =>
      simp only [deltaBAB, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · intro k hk hget
        rcases k with _ | k'
        · simp at hget
        · simp only [List.singleton_append, List.length_cons, add_lt_add_iff_right] at hk
          simp only [List.singleton_append, List.getElem_cons_succ] at hget
          obtain ⟨hk1, hnext⟩ := ih k' hk hget
          exact ⟨Nat.succ_lt_succ hk1, hnext⟩
      · intro k hk hget
        rcases k with _ | ⟨_ | k'⟩
        · exact ⟨by rw [List.length_append, List.length_cons, List.length_cons,
            List.length_nil] at hk ⊢; omega, rfl⟩
        · simp at hget
        · have hk' : k' < v.length := by
            rw [List.length_append, List.length_cons, List.length_cons, List.length_nil] at hk
            omega
          have hget' : v[k']'hk' = true := by simpa using hget
          obtain ⟨hk1, hnext⟩ := ih k' hk' hget'
          exact ⟨by
            rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
            omega, by simpa using hnext⟩
  · revert w
    suffices ∀ (n : ℕ) (w : List Bool), w.length = n →
        (∀ (k : ℕ) (hk : k < w.length), w[k]'hk = true →
          ∃ hk1 : k + 1 < w.length, w[k + 1]'hk1 = false) →
        InDeltaStar deltaBAB w by
      intro w hw; exact this w.length w rfl hw
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen hw
      rcases w with _ | ⟨x, rest⟩
      · exact .nil
      · cases x
        · have hmem : ([false] : List Bool) ∈ deltaBAB := by simp [deltaBAB]
          change InDeltaStar deltaBAB ([false] ++ rest)
          refine .append hmem (ih rest.length (by simp [← hlen]) rest rfl fun k hk hget ↦ ?_)
          obtain ⟨hk1, hnext⟩ := hw (k + 1) (Nat.succ_lt_succ hk) hget
          exact ⟨Nat.lt_of_succ_lt_succ hk1, hnext⟩
        · obtain ⟨hk1, hnext⟩ := hw 0 (Nat.succ_pos _) rfl
          rcases rest with _ | ⟨y, rest'⟩
          · simp at hk1
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnext
            subst hnext
            have hmem : ([true, false] : List Bool) ∈ deltaBAB := by simp [deltaBAB]
            change InDeltaStar deltaBAB ([true, false] ++ rest')
            refine .append hmem (ih rest'.length
              (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl
              fun k hk hget ↦ ?_)
            obtain ⟨hk2, hnext2⟩ := hw (k + 2)
              (by rw [List.length_cons, List.length_cons]; omega) (by simpa using hget)
            exact ⟨by rw [List.length_cons, List.length_cons] at hk2; omega,
              by simpa using hnext2⟩

/-- Exact local characterization of `w ∈ (c + ab)*` (`InDeltaStar deltaCAB w`): every `0` is
immediately followed by `1`, and every `1` is immediately preceded by `0`. -/
theorem inDeltaStar_deltaCAB_iff (w : List (Fin 3)) :
    InDeltaStar deltaCAB w ↔
      (∀ (k : ℕ) (hk : k < w.length), w[k]'hk = 0 →
        ∃ hk1 : k + 1 < w.length, w[k + 1]'hk1 = 1) ∧
      (∀ (k : ℕ) (hk : k < w.length), w[k]'hk = 1 →
        ∃ hk0 : 0 < k, w[k - 1]'(by omega) = 0) := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨fun _ hk ↦ by simp at hk, fun _ hk ↦ by simp at hk⟩
    | @append u v hu _ ih =>
      simp only [deltaCAB, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · refine ⟨fun k hk h0 ↦ ?_, fun k hk h1 ↦ ?_⟩
        · rcases k with _ | k'
          · exact absurd h0 (by simp)
          · obtain ⟨hk1, hn⟩ := ih.1 k' (Nat.lt_of_succ_lt_succ hk) h0
            exact ⟨Nat.succ_lt_succ hk1, hn⟩
        · rcases k with _ | ⟨_ | k'⟩
          · exact absurd h1 (by simp)
          · obtain ⟨hk0, _⟩ := ih.2 0 (Nat.lt_of_succ_lt_succ hk) h1
            omega
          · obtain ⟨_, hp⟩ := ih.2 (k' + 1) (Nat.lt_of_succ_lt_succ hk) h1
            exact ⟨Nat.succ_pos _, hp⟩
      · refine ⟨fun k hk h0 ↦ ?_, fun k hk h1 ↦ ?_⟩
        · rcases k with _ | ⟨_ | k'⟩
          · exact ⟨by rw [List.length_append, List.length_cons, List.length_cons,
              List.length_nil] at hk ⊢; omega, rfl⟩
          · exact absurd h0 (by simp)
          · obtain ⟨hk1, hn⟩ := ih.1 k'
              (by rw [List.length_append, List.length_cons, List.length_cons,
                List.length_nil] at hk; omega) h0
            exact ⟨by rw [List.length_append, List.length_cons, List.length_cons,
              List.length_nil]; omega, hn⟩
        · rcases k with _ | ⟨_ | ⟨_ | k'⟩⟩
          · exact absurd h1 (by simp)
          · exact ⟨Nat.one_pos, rfl⟩
          · obtain ⟨hk0, _⟩ := ih.2 0
              (by rw [List.length_append, List.length_cons, List.length_cons,
                List.length_nil] at hk; omega) h1
            omega
          · obtain ⟨_, hp⟩ := ih.2 (k' + 1)
              (by rw [List.length_append, List.length_cons, List.length_cons,
                List.length_nil] at hk; omega) h1
            exact ⟨Nat.succ_pos _, hp⟩
  · revert w
    suffices ∀ (n : ℕ) (w : List (Fin 3)), w.length = n →
        (∀ (k : ℕ) (hk : k < w.length), w[k]'hk = 0 →
          ∃ hk1 : k + 1 < w.length, w[k + 1]'hk1 = 1) →
        (∀ (k : ℕ) (hk : k < w.length), w[k]'hk = 1 →
          ∃ hk0 : 0 < k, w[k - 1]'(by omega) = 0) →
        InDeltaStar deltaCAB w by
      intro w ⟨h0, h1⟩; exact this w.length w rfl h0 h1
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen h0 h1
      rcases w with _ | ⟨x, rest⟩
      · exact .nil
      · fin_cases x
        · obtain ⟨hk1, hnext⟩ := h0 0 (Nat.succ_pos _) rfl
          rcases rest with _ | ⟨y, rest'⟩
          · simp at hk1
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnext
            subst hnext
            have hmem : ([0, 1] : List (Fin 3)) ∈ deltaCAB := by simp [deltaCAB]
            change InDeltaStar deltaCAB ([0, 1] ++ rest')
            refine .append hmem (ih rest'.length
              (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl
              (fun k hk hg0 ↦ ?_) (fun k hk hg1 ↦ ?_))
            · obtain ⟨hk2, hn2⟩ := h0 (k + 2)
                (by rw [List.length_cons, List.length_cons]; omega) hg0
              exact ⟨by rw [List.length_cons, List.length_cons] at hk2; omega, hn2⟩
            · rcases k with _ | k'
              · obtain ⟨_, hp⟩ := h1 2 (by rw [List.length_cons, List.length_cons]; omega) hg1
                exact absurd hp (by simp)
              · obtain ⟨_, hp⟩ := h1 (k' + 3)
                  (by rw [List.length_cons, List.length_cons]; omega) hg1
                exact ⟨Nat.succ_pos _, hp⟩
        · obtain ⟨hk0, _⟩ := h1 0 (Nat.succ_pos _) rfl
          omega
        · have hmem : ([2] : List (Fin 3)) ∈ deltaCAB := by simp [deltaCAB]
          change InDeltaStar deltaCAB ([2] ++ rest)
          refine .append hmem (ih rest.length (by simp [← hlen]) rest rfl
            (fun k hk hg0 ↦ ?_) (fun k hk hg1 ↦ ?_))
          · obtain ⟨hk1, hn1⟩ := h0 (k + 1) (Nat.succ_lt_succ hk) hg0
            exact ⟨Nat.lt_of_succ_lt_succ hk1, hn1⟩
          · rcases k with _ | k'
            · obtain ⟨_, hp⟩ := h1 1 (Nat.succ_lt_succ hk) hg1
              exact absurd hp (by simp)
            · obtain ⟨_, hp⟩ := h1 (k' + 2) (Nat.succ_lt_succ hk) hg1
              exact ⟨Nat.succ_pos _, hp⟩

private def cabStep : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 0
  | 1, 1 => 0
  | 1, _ => 2
  | 2, _ => 2

@[ext]
private structure EndofunMon (n : ℕ) where
  fn : Fin n → Fin n

private instance instFiniteEndofunMon (n : ℕ) : Finite (EndofunMon n) :=
  Finite.of_injective EndofunMon.fn fun _ _ ↦ EndofunMon.ext

private instance instMonoidEndofunMon (n : ℕ) : Monoid (EndofunMon n) where
  mul f g := ⟨fun s ↦ g.fn (f.fn s)⟩
  one := ⟨id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- `langCAB` is a regular language. -/
theorem isRegular_langCAB : langCAB.IsRegular := by
  let φ : FreeMonoid (Fin 3) →* EndofunMon 3 :=
    FreeMonoid.lift fun a ↦ ⟨fun s ↦ cabStep s a⟩
  have hfold : ∀ (w : List (Fin 3)) (s : Fin 3),
      (φ (FreeMonoid.ofList w)).fn s = w.foldl cabStep s := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a w ih =>
      intro s
      have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
      rw [h1, map_mul, FreeMonoid.lift_eval_of]
      exact ih (cabStep s a)
  have hdead : ∀ w : List (Fin 3), w.foldl cabStep 2 = 2 := by
    intro w; induction w with
    | nil => rfl
    | cons a w ih =>
      have h2 : cabStep 2 a = 2 := by fin_cases a <;> rfl
      simpa [h2] using ih
  have hiff : ∀ w : List (Fin 3), w.foldl cabStep 0 = 0 ↔ InDeltaStar deltaCAB w := by
    intro w
    refine ⟨?_, fun h ↦ ?_⟩
    · revert w
      suffices ∀ (n : ℕ) (w : List (Fin 3)), w.length = n →
          w.foldl cabStep 0 = 0 → InDeltaStar deltaCAB w by
        intro w; exact this w.length w rfl
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro w hlen hf
        rcases w with _ | ⟨x, rest⟩
        · exact .nil
        · fin_cases x
          · rcases rest with _ | ⟨y, rest'⟩
            · exact absurd hf (by decide)
            · fin_cases y
              · simp only [List.foldl_cons, cabStep, hdead] at hf
                exact absurd hf (by decide)
              · have hmem : ([0, 1] : List (Fin 3)) ∈ deltaCAB := by simp [deltaCAB]
                exact .append hmem (ih rest'.length
                  (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl hf)
              · simp only [List.foldl_cons, cabStep, hdead] at hf
                exact absurd hf (by decide)
          · simp only [List.foldl_cons, cabStep, hdead] at hf
            exact absurd hf (by decide)
          · have hmem : ([2] : List (Fin 3)) ∈ deltaCAB := by simp [deltaCAB]
            exact .append hmem (ih rest.length (by simp [← hlen]) rest rfl hf)
    · induction h with
      | nil => rfl
      | @append u v hu _ ih =>
        simp only [deltaCAB, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact ih
  have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' {f : EndofunMon 3 | f.fn 0 = 0} :
      _root_.Language (Fin 3)) = langCAB := by
    ext w
    change (φ (FreeMonoid.ofList w)).fn 0 = 0 ↔ InDeltaStar deltaCAB w
    rw [hfold, hiff]
  rw [← hEq]
  exact _root_.Language.IsRegular.of_finite_monoid φ _

private def babStep : Fin 3 → Bool → Fin 3
  | 0, false => 0
  | 0, true => 1
  | 1, false => 0
  | 1, true => 2
  | 2, _ => 2

/-- `langBAB` is a regular language. -/
theorem isRegular_langBAB : langBAB.IsRegular := by
  let φ : FreeMonoid Bool →* EndofunMon 3 :=
    FreeMonoid.lift fun a ↦ ⟨fun s ↦ babStep s a⟩
  have hfold : ∀ (w : List Bool) (s : Fin 3),
      (φ (FreeMonoid.ofList w)).fn s = w.foldl babStep s := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons a w ih =>
      intro s
      have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
      rw [h1, map_mul, FreeMonoid.lift_eval_of]
      exact ih (babStep s a)
  have hdead : ∀ w : List Bool, w.foldl babStep 2 = 2 := by
    intro w; induction w with
    | nil => rfl
    | cons a w ih => cases a <;> exact ih
  have hiff : ∀ w : List Bool, w.foldl babStep 0 = 0 ↔ InDeltaStar deltaBAB w := by
    intro w
    refine ⟨?_, fun h ↦ ?_⟩
    · revert w
      suffices ∀ (n : ℕ) (w : List Bool), w.length = n →
          w.foldl babStep 0 = 0 → InDeltaStar deltaBAB w by
        intro w; exact this w.length w rfl
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro w hlen hf
        rcases w with _ | ⟨x, rest⟩
        · exact .nil
        · cases x
          · have hmem : ([false] : List Bool) ∈ deltaBAB := by simp [deltaBAB]
            exact .append hmem (ih rest.length (by simp [← hlen]) rest rfl hf)
          · rcases rest with _ | ⟨y, rest'⟩
            · exact absurd hf (by decide)
            · cases y
              · have hmem : ([true, false] : List Bool) ∈ deltaBAB := by simp [deltaBAB]
                exact .append hmem (ih rest'.length
                  (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl hf)
              · simp only [List.foldl_cons, babStep, hdead] at hf
                exact absurd hf (by decide)
    · induction h with
      | nil => rfl
      | @append u v hu _ ih =>
        simp only [deltaBAB, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact ih
  have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' {f : EndofunMon 3 | f.fn 0 = 0} :
      _root_.Language Bool) = langBAB := by
    ext w
    change (φ (FreeMonoid.ofList w)).fn 0 = 0 ↔ InDeltaStar deltaBAB w
    rw [hfold, hiff]
  rw [← hEq]
  exact _root_.Language.IsRegular.of_finite_monoid φ _

/-- `langModA k` is a regular language for every `k ≥ 2`. -/
theorem isRegular_langModA {k : ℕ} (hk : 2 ≤ k) : (langModA k).IsRegular := by
  have hk_pos : 0 < k := by omega
  let _ : NeZero k := ⟨Nat.ne_of_gt hk_pos⟩
  let φ : FreeMonoid Bool →* Multiplicative (ZMod k) :=
    FreeMonoid.lift fun b ↦ Multiplicative.ofAdd (if b then (1 : ZMod k) else 0)
  have hφ : ∀ w : List Bool,
      Multiplicative.toAdd (φ (FreeMonoid.ofList w)) = (w.count true : ZMod k) := by
    intro w; induction w with
    | nil => simp
    | cons b w ih =>
      have h1 : FreeMonoid.ofList (b :: w) = FreeMonoid.of b * FreeMonoid.ofList w := rfl
      rw [h1, map_mul, toAdd_mul, FreeMonoid.lift_eval_of, toAdd_ofAdd, ih]
      cases b <;> simp [add_comm]
  have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' {1} : _root_.Language Bool) = langModA k := by
    ext w
    change φ (FreeMonoid.ofList w) = 1 ↔ w.count true % k = 0
    have h1 : φ (FreeMonoid.ofList w) = 1 ↔
        Multiplicative.toAdd (φ (FreeMonoid.ofList w)) = 0 :=
      ⟨fun h ↦ by rw [h, toAdd_one], fun h ↦ Multiplicative.toAdd.injective h⟩
    rw [h1, hφ w, ← ZMod.val_eq_zero, ZMod.val_natCast]
  rw [← hEq]
  have _ : Finite (Multiplicative (ZMod k)) :=
    Finite.of_equiv (ZMod k) Multiplicative.ofAdd
  exact _root_.Language.IsRegular.of_finite_monoid φ {1}

/-! ### 2. Safety of `deltaAB`, `deltaBAB`, and `deltaCAB` (`IsSafeDelta`) -/

theorem inDeltaStar_deltaAB_all : ∀ w : List Bool, InDeltaStar deltaAB w
  | [] => .nil
  | b :: w => by
    have hmem : [b] ∈ deltaAB := by cases b <;> simp [deltaAB]
    exact .append hmem (inDeltaStar_deltaAB_all w)

theorem maxDeltaLen_deltaAB : maxDeltaLen deltaAB = 1 := by
  decide

theorem maxDeltaLen_deltaBAB : maxDeltaLen deltaBAB = 2 := by
  decide

theorem maxDeltaLen_deltaCAB : maxDeltaLen deltaCAB = 2 := by
  decide

/-- `deltaAB = {[true], [false]}` is safe (`IsSafeDelta`). -/
theorem isSafeDelta_deltaAB : IsSafeDelta deltaAB := by
  refine ⟨⟨[true], by simp [deltaAB]⟩, ?_, fun mask ⟨w₀, hw₀, _⟩ i hdang a ↦ ?_⟩
  · intro u hu
    simp only [deltaAB, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact List.cons_ne_nil _ _
  · have hmi : mask i = none := by
      cases h : mask i with
      | none => rfl
      | some c => exact absurd (isDangerous_of_isSome deltaAB mask (by rw [h]; rfl)) hdang
    refine ⟨Function.update w₀ i a, fun j b hupd ↦ ?_, inDeltaStar_deltaAB_all _⟩
    by_cases hji : j = i
    · subst hji
      have hupd' : some a = some b := by simpa [Function.update] using hupd
      simpa [Function.update] using Option.some.inj hupd'
    · have hupd' : mask j = some b := by simpa [Function.update, hji] using hupd
      simpa [Function.update, hji] using hw₀ j b hupd'

/-- `deltaBAB = {[false], [true, false]}` is safe (`IsSafeDelta`). -/
theorem isSafeDelta_deltaBAB : IsSafeDelta deltaBAB := by
  refine ⟨⟨[false], by simp [deltaBAB]⟩, ?_, fun {n} mask ⟨w₀, hw₀_comp, hw₀_star⟩ i hdang a ↦ ?_⟩
  · intro u hu
    simp only [deltaBAB, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact List.cons_ne_nil _ _
  · have hl : maxDeltaLen deltaBAB = 2 := maxDeltaLen_deltaBAB
    have hi_ge1 : 1 ≤ i.val := by
      by_contra hlt
      exact hdang (Or.inl (by rw [hl]; omega))
    have hi_lt_end : i.val + 1 < n := by
      by_contra hge
      exact hdang (Or.inr (Or.inl (by rw [hl]; omega)))
    have hnone_nbh : ∀ j : Fin n, j.val ≤ i.val + 2 → i.val ≤ j.val + 2 → mask j = none := by
      intro j hj1 hj2
      cases hmj : mask j with
      | none => rfl
      | some c =>
        exfalso
        exact hdang (Or.inr (Or.inr ⟨j, by rw [hmj]; rfl, by rw [hl]; omega, by rw [hl]; omega⟩))
    have hw₀_char : ∀ k : Fin n, w₀ k = true →
        ∃ hk1 : k.val + 1 < n, w₀ ⟨k.val + 1, hk1⟩ = false := by
      have h := (inDeltaStar_deltaBAB_iff (List.ofFn w₀)).mp hw₀_star
      intro k hk_t
      obtain ⟨hk1, hnext⟩ := h k.val (by rw [List.length_ofFn]; exact k.isLt) (by simpa using hk_t)
      rw [List.length_ofFn] at hk1
      exact ⟨hk1, by simpa using hnext⟩
    cases a
    · let w' : Fin n → Bool := fun k ↦
        if k.val = i.val ∨ k.val + 1 = i.val then false else w₀ k
      refine ⟨w', fun j b hupd ↦ ?_, (inDeltaStar_deltaBAB_iff (List.ofFn w')).mpr ?_⟩
      · by_cases hji : j = i
        · subst hji
          have hb : false = b := Option.some.inj (by simpa [Function.update] using hupd)
          subst hb
          dsimp [w']; simp
        · have hupd' : mask j = some b := by simpa [Function.update, hji] using hupd
          have hne_prev : j.val + 1 ≠ i.val := fun heq ↦ by
            have := hnone_nbh j (by omega) (by omega)
            rw [this] at hupd'; cases hupd'
          have hne_val : j.val ≠ i.val := fun heq ↦ hji (Fin.ext heq)
          have hnot_j : ¬(j.val = i.val ∨ j.val + 1 = i.val) := by
            rintro (h1 | h2)
            · exact hne_val h1
            · exact hne_prev h2
          dsimp [w']
          simp only [hnot_j, ↓reduceIte]
          exact hw₀_comp j b hupd'
      · intro k hk hget
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hget
        dsimp [w'] at hget
        by_cases hcond : k = i.val ∨ k + 1 = i.val
        · simp only [hcond, ↓reduceIte] at hget; cases hget
        · simp only [hcond, ↓reduceIte] at hget
          obtain ⟨hk1, hnext⟩ := hw₀_char ⟨k, hk⟩ hget
          refine ⟨by rw [List.length_ofFn]; exact hk1, ?_⟩
          rw [List.getElem_ofFn]
          dsimp [w']
          by_cases hc2 : k + 1 = i.val ∨ k + 1 + 1 = i.val
          · simp only [hc2, ↓reduceIte]
          · simp only [hc2, ↓reduceIte]; exact hnext
    · let w' : Fin n → Bool := fun k ↦
        if k.val = i.val then true
        else if k.val + 1 = i.val ∨ k.val = i.val + 1 then false
        else w₀ k
      refine ⟨w', fun j b hupd ↦ ?_, (inDeltaStar_deltaBAB_iff (List.ofFn w')).mpr ?_⟩
      · by_cases hji : j = i
        · subst hji
          have hb : true = b := Option.some.inj (by simpa [Function.update] using hupd)
          subst hb
          dsimp [w']; simp
        · have hupd' : mask j = some b := by simpa [Function.update, hji] using hupd
          have hne_val : j.val ≠ i.val := fun heq ↦ hji (Fin.ext heq)
          have hne_adj : ¬(j.val + 1 = i.val ∨ j.val = i.val + 1) := fun hadj ↦ by
            have := hnone_nbh j (by omega) (by omega)
            rw [this] at hupd'; cases hupd'
          dsimp [w']
          simp only [hne_val, ↓reduceIte]
          simp only [hne_adj, ↓reduceIte]
          exact hw₀_comp j b hupd'
      · intro k hk hget
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hget
        dsimp [w'] at hget
        by_cases hki : k = i.val
        · refine ⟨by rw [List.length_ofFn, hki]; exact hi_lt_end, ?_⟩
          rw [List.getElem_ofFn]
          dsimp [w']
          have hne1 : k + 1 ≠ i.val := by omega
          have hor2 : k + 1 + 1 = i.val ∨ k + 1 = i.val + 1 := Or.inr (by omega)
          simp only [hne1, ↓reduceIte]
          simp only [hor2, ↓reduceIte]
        · simp only [hki, ↓reduceIte] at hget
          by_cases hadj : k + 1 = i.val ∨ k = i.val + 1
          · simp only [hadj, ↓reduceIte] at hget; cases hget
          · simp only [hadj, ↓reduceIte] at hget
            obtain ⟨hk1, hnext⟩ := hw₀_char ⟨k, hk⟩ hget
            refine ⟨by rw [List.length_ofFn]; exact hk1, ?_⟩
            rw [List.getElem_ofFn]
            dsimp [w']
            have hne_i : k + 1 ≠ i.val := fun h ↦ hadj (Or.inl h)
            simp only [hne_i, ↓reduceIte]
            by_cases hadj2 : k + 1 + 1 = i.val ∨ k + 1 = i.val + 1
            · simp only [hadj2, ↓reduceIte]
            · simp only [hadj2, ↓reduceIte]; exact hnext

/-- `deltaCAB = {[2], [0, 1]}` is safe (`IsSafeDelta`). -/
theorem isSafeDelta_deltaCAB : IsSafeDelta deltaCAB := by
  refine ⟨⟨[2], by simp [deltaCAB]⟩, ?_, fun {n} mask ⟨w₀, hw₀_comp, hw₀_star⟩ i hdang a ↦ ?_⟩
  · intro u hu
    simp only [deltaCAB, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact List.cons_ne_nil _ _
  · have hl : maxDeltaLen deltaCAB = 2 := maxDeltaLen_deltaCAB
    have hi_ge1 : 1 ≤ i.val := by
      by_contra hlt
      exact hdang (Or.inl (by rw [hl]; omega))
    have hi_lt_end : i.val + 1 < n := by
      by_contra hge
      exact hdang (Or.inr (Or.inl (by rw [hl]; omega)))
    have hnone_nbh : ∀ j : Fin n, j.val ≤ i.val + 2 → i.val ≤ j.val + 2 → mask j = none := by
      intro j hj1 hj2
      cases hmj : mask j with
      | none => rfl
      | some c =>
        exfalso
        exact hdang (Or.inr (Or.inr ⟨j, by rw [hmj]; rfl, by rw [hl]; omega, by rw [hl]; omega⟩))
    obtain ⟨hw₀_0, hw₀_1⟩ := (inDeltaStar_deltaCAB_iff (List.ofFn w₀)).mp hw₀_star
    have h0_step : ∀ k : Fin n, w₀ k = 0 →
        ∃ hk1 : k.val + 1 < n, w₀ ⟨k.val + 1, hk1⟩ = 1 := fun k hk0 ↦ by
      obtain ⟨hk1, hn⟩ := hw₀_0 k.val (by rw [List.length_ofFn]; exact k.isLt) (by simpa using hk0)
      rw [List.length_ofFn] at hk1
      exact ⟨hk1, by simpa using hn⟩
    have h1_step : ∀ k : Fin n, w₀ k = 1 →
        ∃ hk0 : 0 < k.val, w₀ ⟨k.val - 1, by omega⟩ = 0 := fun k hk1 ↦ by
      obtain ⟨hk0, hp⟩ := hw₀_1 k.val (by rw [List.length_ofFn]; exact k.isLt) (by simpa using hk1)
      exact ⟨hk0, by simpa using hp⟩
    fin_cases a
    · -- Case `a = 0`: place `(0, 1)` at `(i, i + 1)` and clean `i - 1`, `i + 2` if needed
      let w' : Fin n → Fin 3 := fun k ↦
        if k.val = i.val then 0
        else if k.val = i.val + 1 then 1
        else if (k.val + 1 = i.val ∧ w₀ k = 0) ∨ (k.val = i.val + 2 ∧ w₀ k = 1) then 2
        else w₀ k
      refine ⟨w', fun j b hupd ↦ ?_, (inDeltaStar_deltaCAB_iff (List.ofFn w')).mpr ⟨?_, ?_⟩⟩
      · by_cases hji : j = i
        · subst hji
          have hb : (0 : Fin 3) = b := Option.some.inj (by simpa [Function.update] using hupd)
          subst hb; dsimp [w']; simp
        · have hupd' : mask j = some b := by simpa [Function.update, hji] using hupd
          have hne0 : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
          have hfar : ¬(j.val = i.val + 1 ∨ j.val + 1 = i.val ∨ j.val = i.val + 2) := fun hf ↦ by
            have := hnone_nbh j (by omega) (by omega)
            rw [this] at hupd'; cases hupd'
          have hne1 : j.val ≠ i.val + 1 := fun h ↦ hfar (Or.inl h)
          have hne2 : ¬((j.val + 1 = i.val ∧ w₀ j = 0) ∨ (j.val = i.val + 2 ∧ w₀ j = 1)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hfar (Or.inr (Or.inl h))
            · exact hfar (Or.inr (Or.inr h))
          dsimp [w']
          simp only [hne0, ↓reduceIte]
          simp only [hne1, ↓reduceIte]
          simp only [hne2, ↓reduceIte]
          exact hw₀_comp j b hupd'
      · intro k hk hg0
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hg0
        dsimp [w'] at hg0
        by_cases hki : k = i.val
        · refine ⟨by rw [List.length_ofFn, hki]; exact hi_lt_end, ?_⟩
          rw [List.getElem_ofFn]; dsimp [w']
          have h1 : k + 1 ≠ i.val := by omega
          have h2 : k + 1 = i.val + 1 := by omega
          simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
        · simp only [hki, ↓reduceIte] at hg0
          by_cases hki1 : k = i.val + 1
          · simp only [hki1, ↓reduceIte] at hg0; exact absurd hg0 (by decide)
          · simp only [hki1, ↓reduceIte] at hg0
            by_cases hclean : (k + 1 = i.val ∧ w₀ ⟨k, hk⟩ = 0) ∨
                (k = i.val + 2 ∧ w₀ ⟨k, hk⟩ = 1)
            · simp only [hclean, ↓reduceIte] at hg0; exact absurd hg0 (by decide)
            · simp only [hclean, ↓reduceIte] at hg0
              obtain ⟨hk1, hnext⟩ := h0_step ⟨k, hk⟩ hg0
              have hne_prev : k + 1 ≠ i.val := fun h ↦ hclean (Or.inl ⟨h, hg0⟩)
              refine ⟨by rw [List.length_ofFn]; exact hk1, ?_⟩
              rw [List.getElem_ofFn]; dsimp [w']
              have hne_1 : k + 1 ≠ i.val + 1 := by omega
              have hne_c : ¬((k + 1 + 1 = i.val ∧ w₀ ⟨k + 1, hk1⟩ = 0) ∨
                  (k + 1 = i.val + 2 ∧ w₀ ⟨k + 1, hk1⟩ = 1)) := by
                rintro (⟨_, h0'⟩ | ⟨h2', _⟩)
                · rw [hnext] at h0'; exact absurd h0' (by decide)
                · omega
              simp only [hne_prev, ↓reduceIte]
              simp only [hne_1, ↓reduceIte]
              simp only [hne_c, ↓reduceIte]
              exact hnext
      · intro k hk hg1
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hg1
        dsimp [w'] at hg1
        by_cases hki : k = i.val
        · simp only [hki, ↓reduceIte] at hg1; exact absurd hg1 (by decide)
        · simp only [hki, ↓reduceIte] at hg1
          by_cases hki1 : k = i.val + 1
          · refine ⟨by omega, ?_⟩
            rw [List.getElem_ofFn]; dsimp [w']
            have hsub : k - 1 = i.val := by omega
            simp only [hsub, ↓reduceIte]
          · simp only [hki1, ↓reduceIte] at hg1
            by_cases hclean : (k + 1 = i.val ∧ w₀ ⟨k, hk⟩ = 0) ∨
                (k = i.val + 2 ∧ w₀ ⟨k, hk⟩ = 1)
            · simp only [hclean, ↓reduceIte] at hg1; exact absurd hg1 (by decide)
            · simp only [hclean, ↓reduceIte] at hg1
              obtain ⟨hk0, hprev⟩ := h1_step ⟨k, hk⟩ hg1
              have hk0' : 0 < k := hk0
              have hne_i2 : k ≠ i.val + 2 := fun h ↦ hclean (Or.inr ⟨h, hg1⟩)
              refine ⟨hk0, ?_⟩
              rw [List.getElem_ofFn]; dsimp [w']
              have hne_a : k - 1 ≠ i.val := by omega
              have hne_b : k - 1 ≠ i.val + 1 := by omega
              have hne_c : ¬((k - 1 + 1 = i.val ∧ w₀ ⟨k - 1, by omega⟩ = 0) ∨
                  (k - 1 = i.val + 2 ∧ w₀ ⟨k - 1, by omega⟩ = 1)) := by
                rintro (⟨h1', _⟩ | ⟨_, h2'⟩)
                · omega
                · rw [hprev] at h2'; exact absurd h2' (by decide)
              simp only [hne_a, ↓reduceIte]
              simp only [hne_b, ↓reduceIte]
              simp only [hne_c, ↓reduceIte]
              exact hprev
    · -- Case `a = 1`: place `(0, 1)` at `(i - 1, i)` and clean `i - 2`, `i + 1` if needed
      let w' : Fin n → Fin 3 := fun k ↦
        if k.val + 1 = i.val then 0
        else if k.val = i.val then 1
        else if (k.val + 2 = i.val ∧ w₀ k = 0) ∨ (k.val = i.val + 1 ∧ w₀ k = 1) then 2
        else w₀ k
      refine ⟨w', fun j b hupd ↦ ?_, (inDeltaStar_deltaCAB_iff (List.ofFn w')).mpr ⟨?_, ?_⟩⟩
      · by_cases hji : j = i
        · subst hji
          have hb : (1 : Fin 3) = b := Option.some.inj (by simpa [Function.update] using hupd)
          subst hb; dsimp [w']
          have hne : j.val + 1 ≠ j.val := by omega
          simp only [hne, ↓reduceIte]
        · have hupd' : mask j = some b := by simpa [Function.update, hji] using hupd
          have hne0 : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
          have hfar : ¬(j.val + 1 = i.val ∨ j.val + 2 = i.val ∨ j.val = i.val + 1) := fun hf ↦ by
            have := hnone_nbh j (by omega) (by omega)
            rw [this] at hupd'; cases hupd'
          have hne1 : j.val + 1 ≠ i.val := fun h ↦ hfar (Or.inl h)
          have hne2 : ¬((j.val + 2 = i.val ∧ w₀ j = 0) ∨ (j.val = i.val + 1 ∧ w₀ j = 1)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hfar (Or.inr (Or.inl h))
            · exact hfar (Or.inr (Or.inr h))
          dsimp [w']
          simp only [hne1, ↓reduceIte]
          simp only [hne0, ↓reduceIte]
          simp only [hne2, ↓reduceIte]
          exact hw₀_comp j b hupd'
      · intro k hk hg0
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hg0
        dsimp [w'] at hg0
        by_cases hki1 : k + 1 = i.val
        · refine ⟨by rw [List.length_ofFn]; omega, ?_⟩
          rw [List.getElem_ofFn]; dsimp [w']
          have hne : k + 1 + 1 ≠ i.val := by omega
          simp only [hne, ↓reduceIte]
          simp only [hki1, ↓reduceIte]
        · simp only [hki1, ↓reduceIte] at hg0
          by_cases hki : k = i.val
          · simp only [hki, ↓reduceIte] at hg0; exact absurd hg0 (by decide)
          · simp only [hki, ↓reduceIte] at hg0
            by_cases hclean : (k + 2 = i.val ∧ w₀ ⟨k, hk⟩ = 0) ∨
                (k = i.val + 1 ∧ w₀ ⟨k, hk⟩ = 1)
            · simp only [hclean, ↓reduceIte] at hg0; exact absurd hg0 (by decide)
            · simp only [hclean, ↓reduceIte] at hg0
              obtain ⟨hk1, hnext⟩ := h0_step ⟨k, hk⟩ hg0
              have hne_i2 : k + 2 ≠ i.val := fun h ↦ hclean (Or.inl ⟨h, hg0⟩)
              refine ⟨by rw [List.length_ofFn]; exact hk1, ?_⟩
              rw [List.getElem_ofFn]; dsimp [w']
              have hne_a : k + 1 + 1 ≠ i.val := hne_i2
              have hne_b : k + 1 ≠ i.val := hki1
              have hne_c : ¬((k + 1 + 2 = i.val ∧ w₀ ⟨k + 1, hk1⟩ = 0) ∨
                  (k + 1 = i.val + 1 ∧ w₀ ⟨k + 1, hk1⟩ = 1)) := by
                rintro (⟨_, h0'⟩ | ⟨h1', _⟩)
                · rw [hnext] at h0'; exact absurd h0' (by decide)
                · omega
              simp only [hne_a, ↓reduceIte]
              simp only [hne_b, ↓reduceIte]
              simp only [hne_c, ↓reduceIte]
              exact hnext
      · intro k hk hg1
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hg1
        dsimp [w'] at hg1
        by_cases hki1 : k + 1 = i.val
        · simp only [hki1, ↓reduceIte] at hg1; exact absurd hg1 (by decide)
        · simp only [hki1, ↓reduceIte] at hg1
          by_cases hki : k = i.val
          · refine ⟨by omega, ?_⟩
            rw [List.getElem_ofFn]; dsimp [w']
            have hsub : k - 1 + 1 = i.val := by omega
            simp only [hsub, ↓reduceIte]
          · simp only [hki, ↓reduceIte] at hg1
            by_cases hclean : (k + 2 = i.val ∧ w₀ ⟨k, hk⟩ = 0) ∨
                (k = i.val + 1 ∧ w₀ ⟨k, hk⟩ = 1)
            · simp only [hclean, ↓reduceIte] at hg1; exact absurd hg1 (by decide)
            · simp only [hclean, ↓reduceIte] at hg1
              obtain ⟨hk0, hprev⟩ := h1_step ⟨k, hk⟩ hg1
              have hk0' : 0 < k := hk0
              have hne_next : k ≠ i.val + 1 := fun h ↦ hclean (Or.inr ⟨h, hg1⟩)
              refine ⟨hk0, ?_⟩
              rw [List.getElem_ofFn]; dsimp [w']
              have hne_a : k - 1 + 1 ≠ i.val := by omega
              have hne_b : k - 1 ≠ i.val := by omega
              have hne_c : ¬((k - 1 + 2 = i.val ∧ w₀ ⟨k - 1, by omega⟩ = 0) ∨
                  (k - 1 = i.val + 1 ∧ w₀ ⟨k - 1, by omega⟩ = 1)) := by
                rintro (⟨h1', _⟩ | ⟨_, h2'⟩)
                · omega
                · rw [hprev] at h2'; exact absurd h2' (by decide)
              simp only [hne_a, ↓reduceIte]
              simp only [hne_b, ↓reduceIte]
              simp only [hne_c, ↓reduceIte]
              exact hprev
    · -- Case `a = 2`: set `i` (and its partner `i - 1` or `i + 1`) to `2`
      let w' : Fin n → Fin 3 := fun k ↦
        if k.val = i.val ∨ (k.val + 1 = i.val ∧ w₀ k = 0) ∨ (k.val = i.val + 1 ∧ w₀ k = 1) then 2
        else w₀ k
      refine ⟨w', fun j b hupd ↦ ?_, (inDeltaStar_deltaCAB_iff (List.ofFn w')).mpr ⟨?_, ?_⟩⟩
      · by_cases hji : j = i
        · subst hji
          have hb : (2 : Fin 3) = b := Option.some.inj (by simpa [Function.update] using hupd)
          subst hb; dsimp [w']; simp
        · have hupd' : mask j = some b := by simpa [Function.update, hji] using hupd
          have hfar : ¬(j.val = i.val ∨ (j.val + 1 = i.val ∧ w₀ j = 0) ∨
              (j.val = i.val + 1 ∧ w₀ j = 1)) := by
            rintro (h0 | ⟨h1, _⟩ | ⟨h2, _⟩)
            · exact hji (Fin.ext h0)
            · have := hnone_nbh j (by omega) (by omega); rw [this] at hupd'; cases hupd'
            · have := hnone_nbh j (by omega) (by omega); rw [this] at hupd'; cases hupd'
          dsimp [w']
          simp only [hfar, ↓reduceIte]
          exact hw₀_comp j b hupd'
      · intro k hk hg0
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hg0
        dsimp [w'] at hg0
        by_cases hclean : k = i.val ∨ (k + 1 = i.val ∧ w₀ ⟨k, hk⟩ = 0) ∨
            (k = i.val + 1 ∧ w₀ ⟨k, hk⟩ = 1)
        · simp only [hclean, ↓reduceIte] at hg0; exact absurd hg0 (by decide)
        · simp only [hclean, ↓reduceIte] at hg0
          obtain ⟨hk1, hnext⟩ := h0_step ⟨k, hk⟩ hg0
          have hne_prev : k + 1 ≠ i.val := fun h ↦ hclean (Or.inr (Or.inl ⟨h, hg0⟩))
          refine ⟨by rw [List.length_ofFn]; exact hk1, ?_⟩
          rw [List.getElem_ofFn]; dsimp [w']
          have hne_c : ¬(k + 1 = i.val ∨ (k + 1 + 1 = i.val ∧ w₀ ⟨k + 1, hk1⟩ = 0) ∨
              (k + 1 = i.val + 1 ∧ w₀ ⟨k + 1, hk1⟩ = 1)) := by
            rintro (h0 | ⟨_, h1'⟩ | ⟨h2', _⟩)
            · exact hne_prev h0
            · rw [hnext] at h1'; exact absurd h1' (by decide)
            · omega
          simp only [hne_c, ↓reduceIte]
          exact hnext
      · intro k hk hg1
        rw [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hg1
        dsimp [w'] at hg1
        by_cases hclean : k = i.val ∨ (k + 1 = i.val ∧ w₀ ⟨k, hk⟩ = 0) ∨
            (k = i.val + 1 ∧ w₀ ⟨k, hk⟩ = 1)
        · simp only [hclean, ↓reduceIte] at hg1; exact absurd hg1 (by decide)
        · simp only [hclean, ↓reduceIte] at hg1
          obtain ⟨hk0, hprev⟩ := h1_step ⟨k, hk⟩ hg1
          have hk0' : 0 < k := hk0
          have hne_cur : k ≠ i.val := fun h ↦ hclean (Or.inl h)
          have hne_next : k ≠ i.val + 1 := fun h ↦ hclean (Or.inr (Or.inr ⟨h, hg1⟩))
          refine ⟨hk0, ?_⟩
          rw [List.getElem_ofFn]; dsimp [w']
          have hne_c : ¬(k - 1 = i.val ∨ (k - 1 + 1 = i.val ∧ w₀ ⟨k - 1, by omega⟩ = 0) ∨
              (k - 1 = i.val + 1 ∧ w₀ ⟨k - 1, by omega⟩ = 1)) := by
            rintro (h0 | ⟨h1', _⟩ | ⟨_, h2'⟩)
            · omega
            · omega
            · rw [hprev] at h2'; exact absurd h2' (by decide)
          simp only [hne_c, ↓reduceIte]
          exact hprev

/-! ### 3. Proposition 4.2: Non-Membership of the Witness Languages in `P(DA)` -/

private lemma bound_mono_exp {l h₁ h₂ : ℕ} (hl : 1 ≤ l) (hh : h₁ ≤ h₂) :
    (2 ^ h₁ * 6 * l) ^ (2 ^ h₁) ≤ (2 ^ h₂ * 6 * l) ^ (2 ^ h₂) := by
  have hpow2 : 2 ^ h₁ ≤ 2 ^ h₂ := Nat.pow_le_pow_right (by decide) hh
  have hbase_pos : 1 ≤ 2 ^ h₂ * 6 * l :=
    Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (by decide)) hl
  calc
    (2 ^ h₁ * 6 * l) ^ (2 ^ h₁) ≤ (2 ^ h₂ * 6 * l) ^ (2 ^ h₁) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right l (Nat.mul_le_mul_right 6 hpow2)) _
    _ ≤ (2 ^ h₂ * 6 * l) ^ (2 ^ h₂) := Nat.pow_le_pow_right hbase_pos hpow2

private lemma exists_clean_window {α : Type*} {m : ℕ} (mask : Mask α (6 * m))
    (hcnt : fixedCount mask < m) :
    ∃ r : Fin m, ∀ j : Fin (6 * m), 6 * r.val ≤ j.val → j.val < 6 * r.val + 6 → mask j = none := by
  classical
  by_contra hall
  have hex : ∀ r : Fin m, ∃ j : Fin (6 * m),
      6 * r.val ≤ j.val ∧ j.val < 6 * r.val + 6 ∧ (mask j).isSome := fun r ↦ by
    by_contra hno
    apply hall
    refine ⟨r, fun j hj1 hj2 ↦ ?_⟩
    cases hmj : mask j with
    | none => rfl
    | some _ => exact False.elim (hno ⟨j, hj1, hj2, by rw [hmj]; rfl⟩)
  let pick : Fin m → Fin (6 * m) := fun r ↦ Classical.choose (hex r)
  have hpick : ∀ r : Fin m,
      6 * r.val ≤ (pick r).val ∧ (pick r).val < 6 * r.val + 6 ∧ (mask (pick r)).isSome :=
    fun r ↦ Classical.choose_spec (hex r)
  have hinj : ∀ r₁ r₂ : Fin m, pick r₁ = pick r₂ → r₁ = r₂ := fun r₁ r₂ hEq ↦ by
    have h1 := hpick r₁
    have h2 := hpick r₂
    have hv : (pick r₁).val = (pick r₂).val := congrArg Fin.val hEq
    ext; omega
  have hle : m ≤ fixedCount mask :=
    card_le_fixedCount_of_inj mask pick (fun r ↦ (hpick r).2.2) hinj
  omega

private lemma count_zero_eq_count_one_of_langCAB {w : List (Fin 3)}
    (h : InDeltaStar deltaCAB w) : w.count 0 = w.count 1 := by
  induction h with
  | nil => rfl
  | @append u v hu _ ih =>
    simp only [deltaCAB, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simpa using ih
    · simp [ih]

private lemma count_ofFn_split {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (i : Fin n)
    (x : α) :
    (List.ofFn w).count x =
      ((List.ofFn w).take i.val).count x + (if w i = x then 1 else 0) +
        ((List.ofFn w).drop (i.val + 1)).count x := by
  have hi : i.val < (List.ofFn w).length := by rw [List.length_ofFn]; exact i.isLt
  conv_lhs =>
    rw [← List.take_append_drop i.val (List.ofFn w), List.drop_eq_getElem_cons hi]
  simp only [List.count_append, List.count_cons, List.getElem_ofFn, Fin.eta, beq_iff_eq,
    Nat.add_assoc]
  omega

private lemma take_drop_ofFn_update {α : Type*} {n : ℕ} (w : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn (Function.update w i a)).take i.val = (List.ofFn w).take i.val ∧
      (List.ofFn (Function.update w i a)).drop (i.val + 1) = (List.ofFn w).drop (i.val + 1) := by
  refine ⟨List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_,
    List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_⟩
  · rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn,
      Function.update_of_ne]
    intro hEq
    have hv : j = i.val := congrArg Fin.val hEq
    rw [List.length_take, List.length_ofFn] at hj1; omega
  · rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn,
      Function.update_of_ne]
    intro hEq
    have hv : i.val + 1 + j = i.val := congrArg Fin.val hEq
    omega

theorem not_mem_progVariety_da_langCAB : langCAB ∉ ProgVariety (Fin 3) MonoidVariety.da := by
  rintro ⟨M, _, _, hVM, s, _, hP⟩
  classical
  have hDA : IsDA M := (MonoidVariety.contains_da_iff M).mp hVM
  let _ : Fintype M := Fintype.ofFinite M
  let H_max := 2 * Fintype.card M ^ 2
  let B := (2 ^ H_max * 6 * 2) ^ (2 ^ H_max)
  let m := B + 1
  let n := 6 * m
  obtain ⟨P, F, hPF, _⟩ := hP n
  let mask₀ : Mask (Fin 3) n := fun _ ↦ none
  have hfc₀ : fixedCount mask₀ = 0 := fixedCount_const_none
  have hrep_cab : ∀ k : ℕ, InDeltaStar deltaCAB (List.replicate k (2 : Fin 3)) := by
    intro k; induction k with
    | zero => exact .nil
    | succ k ih =>
      have hmem : ([2] : List (Fin 3)) ∈ deltaCAB := by simp [deltaCAB]
      exact .append hmem ih
  have hcompat₀ : IsDeltaCompatible deltaCAB mask₀ := by
    refine ⟨fun _ ↦ 2, ⟨fun _ _ h ↦ (by cases h), ?_⟩⟩
    have hfn : List.ofFn (fun _ : Fin n ↦ (2 : Fin 3)) = List.replicate n 2 :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_replicate])
        (fun _ _ _ ↦ by rw [List.getElem_ofFn, List.getElem_replicate])
    rw [hfn]; exact hrep_cab n
  let q₀ : MaskQuad (Fin 3) M n := ⟨mask₀, P, 1, 1⟩
  obtain ⟨t, mask', _, hcompat', hcnt', heval'⟩ := lemma_R hDA isSafeDelta_deltaCAB q₀ hcompat₀
  have hH_le : quadHeight deltaCAB q₀ ≤ H_max :=
    Nat.le_of_lt (quadHeight_lt_two_mul_card_sq deltaCAB q₀)
  have hcnt_B : fixedCount mask' ≤ B := by
    have h1 : fixedCount mask' ≤
        (2 ^ quadHeight deltaCAB q₀ * 6 * maxDeltaLen deltaCAB) ^
          (2 ^ quadHeight deltaCAB q₀) * 1 := by
      simpa [q₀, hfc₀] using hcnt'
    rw [Nat.mul_one, maxDeltaLen_deltaCAB] at h1
    exact h1.trans (bound_mono_exp (by decide) hH_le)
  obtain ⟨r, hr_clean⟩ := exists_clean_window mask' (Nat.lt_succ_of_le hcnt_B)
  let i₀ : Fin n := ⟨6 * r.val + 2, by have := r.isLt; dsimp [n]; omega⟩
  have hi₀_val : i₀.val = 6 * r.val + 2 := rfl
  have hi₀_safe : ¬ IsDangerous deltaCAB mask' i₀ := by
    rintro (h1 | h2 | ⟨j, hjs, hj1, hj2⟩)
    · rw [maxDeltaLen_deltaCAB, hi₀_val] at h1; omega
    · rw [maxDeltaLen_deltaCAB, hi₀_val] at h2; have := r.isLt; dsimp [n] at h2; omega
    · rw [maxDeltaLen_deltaCAB, hi₀_val] at hj1 hj2
      have hnone := hr_clean j (by omega) (by omega)
      rw [hnone] at hjs; cases hjs
  rcases hcompat' with ⟨w₀, hw₀_comp, hw₀_star⟩
  have hw₀_safe : IsSafeCompletion deltaCAB mask' w₀ := ⟨w₀, hw₀_comp, hw₀_star, fun _ _ ↦ rfl⟩
  let c_new : Fin 3 := if w₀ i₀ = 0 then 2 else 0
  let w₁ : Fin n → Fin 3 := Function.update w₀ i₀ c_new
  have hw₁_safe : IsSafeCompletion deltaCAB mask' w₁ := by
    refine ⟨w₀, hw₀_comp, hw₀_star, fun j hj ↦ ?_⟩
    have hne : j ≠ i₀ := fun hEq ↦ hi₀_safe (hEq ▸ hj)
    dsimp [w₁, Function.update]
    simp only [hne, ↓reduceDIte]
  have hev₀ : P.eval w₀ = t := by simpa [q₀] using heval' w₀ hw₀_safe
  have hev₁ : P.eval w₁ = t := by simpa [q₀] using heval' w₁ hw₁_safe
  have hw₀_mem : List.ofFn w₀ ∈ langCAB := hw₀_star
  have hw₁_mem : List.ofFn w₁ ∈ langCAB := by
    have h0 := (Language.slice_eq_true_iff.symm.trans (hPF w₀)).mp hw₀_mem
    rw [hev₀, ← hev₁] at h0
    exact (Language.slice_eq_true_iff.symm.trans (hPF w₁)).mpr h0
  have hc₀ := count_zero_eq_count_one_of_langCAB hw₀_mem
  have hc₁ := count_zero_eq_count_one_of_langCAB hw₁_mem
  have hsp0_w₀ := count_ofFn_split w₀ i₀ 0
  have hsp1_w₀ := count_ofFn_split w₀ i₀ 1
  have hsp0_w₁ := count_ofFn_split w₁ i₀ 0
  have hsp1_w₁ := count_ofFn_split w₁ i₀ 1
  have htd := take_drop_ofFn_update w₀ i₀ c_new
  rw [hsp0_w₀, hsp1_w₀] at hc₀
  rw [hsp0_w₁, hsp1_w₁] at hc₁
  dsimp [w₁] at hc₁
  simp only [htd.1, htd.2, Function.update_self] at hc₁
  by_cases hw0 : w₀ i₀ = 0
  · have hc_val : c_new = 2 := by dsimp [c_new]; simp only [hw0, ↓reduceIte]
    rw [hw0] at hc₀
    rw [hc_val] at hc₁
    have h00 : (if (0 : Fin 3) = 0 then 1 else 0) = 1 := rfl
    have h01 : (if (0 : Fin 3) = 1 then 1 else 0) = 0 := rfl
    have h20 : (if (2 : Fin 3) = 0 then 1 else 0) = 0 := rfl
    have h21 : (if (2 : Fin 3) = 1 then 1 else 0) = 0 := rfl
    rw [h00, h01] at hc₀
    rw [h20, h21] at hc₁
    omega
  · have hc_val : c_new = 0 := by dsimp [c_new]; simp only [hw0, ↓reduceIte]
    have hn0 : (if w₀ i₀ = 0 then 1 else 0) = 0 := by simp only [hw0, ↓reduceIte]
    have h00 : (if (0 : Fin 3) = 0 then 1 else 0) = 1 := rfl
    have h01 : (if (0 : Fin 3) = 1 then 1 else 0) = 0 := rfl
    rw [hn0] at hc₀
    rw [hc_val, h00, h01] at hc₁
    by_cases hw1 : w₀ i₀ = 1
    · have h11 : (if w₀ i₀ = 1 then 1 else 0) = 1 := by simp only [hw1, ↓reduceIte]
      rw [h11] at hc₀; omega
    · have hn1 : (if w₀ i₀ = 1 then 1 else 0) = 0 := by simp only [hw1, ↓reduceIte]
      rw [hn1] at hc₀; omega

theorem not_mem_progVariety_da_langBAB : langBAB ∉ ProgVariety Bool MonoidVariety.da := by
  rintro ⟨M, _, _, hVM, s, _, hP⟩
  classical
  have hDA : IsDA M := (MonoidVariety.contains_da_iff M).mp hVM
  let _ : Fintype M := Fintype.ofFinite M
  let H_max := 2 * Fintype.card M ^ 2
  let B := (2 ^ H_max * 6 * 2) ^ (2 ^ H_max)
  let m := B + 1
  let n := 6 * m
  obtain ⟨P, F, hPF, _⟩ := hP n
  let mask₀ : Mask Bool n := fun _ ↦ none
  have hfc₀ : fixedCount mask₀ = 0 := fixedCount_const_none
  have hrep_bab : ∀ k : ℕ, InDeltaStar deltaBAB (List.replicate k false) := by
    intro k; induction k with
    | zero => exact .nil
    | succ k ih =>
      have hmem : ([false] : List Bool) ∈ deltaBAB := by simp [deltaBAB]
      exact .append hmem ih
  have hcompat₀ : IsDeltaCompatible deltaBAB mask₀ := by
    refine ⟨fun _ ↦ false, ⟨fun _ _ h ↦ (by cases h), ?_⟩⟩
    have hfn : List.ofFn (fun _ : Fin n ↦ false) = List.replicate n false :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_replicate])
        (fun _ _ _ ↦ by rw [List.getElem_ofFn, List.getElem_replicate])
    rw [hfn]; exact hrep_bab n
  let q₀ : MaskQuad Bool M n := ⟨mask₀, P, 1, 1⟩
  obtain ⟨t, mask', _, hcompat', hcnt', heval'⟩ := lemma_R hDA isSafeDelta_deltaBAB q₀ hcompat₀
  have hH_le : quadHeight deltaBAB q₀ ≤ H_max :=
    Nat.le_of_lt (quadHeight_lt_two_mul_card_sq deltaBAB q₀)
  have hcnt_B : fixedCount mask' ≤ B := by
    have h1 : fixedCount mask' ≤
        (2 ^ quadHeight deltaBAB q₀ * 6 * maxDeltaLen deltaBAB) ^
          (2 ^ quadHeight deltaBAB q₀) * 1 := by
      simpa [q₀, hfc₀] using hcnt'
    rw [Nat.mul_one, maxDeltaLen_deltaBAB] at h1
    exact h1.trans (bound_mono_exp (by decide) hH_le)
  obtain ⟨r, hr_clean⟩ := exists_clean_window mask' (Nat.lt_succ_of_le hcnt_B)
  let i₀ : Fin n := ⟨6 * r.val + 2, by have := r.isLt; dsimp [n]; omega⟩
  let i₁ : Fin n := ⟨6 * r.val + 3, by have := r.isLt; dsimp [n]; omega⟩
  have hi₀_val : i₀.val = 6 * r.val + 2 := rfl
  have hi₁_val : i₁.val = 6 * r.val + 3 := rfl
  have hi₀_safe : ¬ IsDangerous deltaBAB mask' i₀ := by
    rintro (h1 | h2 | ⟨j, hjs, hj1, hj2⟩)
    · rw [maxDeltaLen_deltaBAB, hi₀_val] at h1; omega
    · rw [maxDeltaLen_deltaBAB, hi₀_val] at h2; have := r.isLt; dsimp [n] at h2; omega
    · rw [maxDeltaLen_deltaBAB, hi₀_val] at hj1 hj2
      have hnone := hr_clean j (by omega) (by omega)
      rw [hnone] at hjs; cases hjs
  have hi₁_safe : ¬ IsDangerous deltaBAB mask' i₁ := by
    rintro (h1 | h2 | ⟨j, hjs, hj1, hj2⟩)
    · rw [maxDeltaLen_deltaBAB, hi₁_val] at h1; omega
    · rw [maxDeltaLen_deltaBAB, hi₁_val] at h2; have := r.isLt; dsimp [n] at h2; omega
    · rw [maxDeltaLen_deltaBAB, hi₁_val] at hj1 hj2
      have hnone := hr_clean j (by omega) (by omega)
      rw [hnone] at hjs; cases hjs
  rcases hcompat' with ⟨w₀, hw₀_comp, hw₀_star⟩
  have hw₀_safe : IsSafeCompletion deltaBAB mask' w₀ := ⟨w₀, hw₀_comp, hw₀_star, fun _ _ ↦ rfl⟩
  let w₁ : Fin n → Bool := fun j ↦ if j = i₀ ∨ j = i₁ then true else w₀ j
  have hw₁_safe : IsSafeCompletion deltaBAB mask' w₁ := by
    refine ⟨w₀, hw₀_comp, hw₀_star, fun j hj ↦ ?_⟩
    have h0 : j ≠ i₀ := fun hEq ↦ hi₀_safe (hEq ▸ hj)
    have h1 : j ≠ i₁ := fun hEq ↦ hi₁_safe (hEq ▸ hj)
    dsimp [w₁]; simp [h0, h1]
  have hev₀ : P.eval w₀ = t := by simpa [q₀] using heval' w₀ hw₀_safe
  have hev₁ : P.eval w₁ = t := by simpa [q₀] using heval' w₁ hw₁_safe
  have hw₁_mem : List.ofFn w₁ ∈ langBAB := by
    have h0 := (Language.slice_eq_true_iff.symm.trans (hPF w₀)).mp hw₀_star
    rw [hev₀, ← hev₁] at h0
    exact (Language.slice_eq_true_iff.symm.trans (hPF w₁)).mpr h0
  have hchar := (inDeltaStar_deltaBAB_iff (List.ofFn w₁)).mp hw₁_mem
  have hg₀ : (List.ofFn w₁)[i₀.val]'(by rw [List.length_ofFn]; exact i₀.isLt) = true := by
    rw [List.getElem_ofFn]; dsimp [w₁]; simp
  obtain ⟨hk1, hnext⟩ := hchar i₀.val (by rw [List.length_ofFn]; exact i₀.isLt) hg₀
  rw [List.getElem_ofFn] at hnext
  have hidx_eq : (⟨i₀.val + 1, by rw [List.length_ofFn] at hk1; exact hk1⟩ : Fin n) = i₁ := by
    ext; rfl
  rw [hidx_eq] at hnext
  have hg₁ : w₁ i₁ = true := by dsimp [w₁]; simp
  rw [hg₁] at hnext
  cases hnext

theorem not_mem_progVariety_da_langModA {k : ℕ} (hk : 2 ≤ k) :
    langModA k ∉ ProgVariety Bool MonoidVariety.da := by
  rintro ⟨M, _, _, hVM, s, _, hP⟩
  classical
  have hDA : IsDA M := (MonoidVariety.contains_da_iff M).mp hVM
  let _ : Fintype M := Fintype.ofFinite M
  let H_max := 2 * Fintype.card M ^ 2
  let B := (2 ^ H_max * 6 * 1) ^ (2 ^ H_max)
  let n := B + k
  obtain ⟨P, F, hPF, _⟩ := hP n
  let mask₀ : Mask Bool n := fun _ ↦ none
  have hfc₀ : fixedCount mask₀ = 0 := fixedCount_const_none
  have hcompat₀ : IsDeltaCompatible deltaAB mask₀ :=
    ⟨fun _ ↦ false, ⟨fun _ _ h ↦ (by cases h), inDeltaStar_deltaAB_all _⟩⟩
  let q₀ : MaskQuad Bool M n := ⟨mask₀, P, 1, 1⟩
  obtain ⟨t, mask', _, _, hcnt', heval'⟩ := lemma_R hDA isSafeDelta_deltaAB q₀ hcompat₀
  have hH_le : quadHeight deltaAB q₀ ≤ H_max :=
    Nat.le_of_lt (quadHeight_lt_two_mul_card_sq deltaAB q₀)
  have hcnt_B : fixedCount mask' ≤ B := by
    have h1 : fixedCount mask' ≤
        (2 ^ quadHeight deltaAB q₀ * 6 * maxDeltaLen deltaAB) ^
          (2 ^ quadHeight deltaAB q₀) * 1 := by
      simpa [q₀, hfc₀] using hcnt'
    rw [Nat.mul_one, maxDeltaLen_deltaAB] at h1
    exact h1.trans (bound_mono_exp (by decide) hH_le)
  have hdang_iff : ∀ i : Fin n, IsDangerous deltaAB mask' i ↔ (mask' i).isSome := fun i ↦ by
    refine ⟨?_, isDangerous_of_isSome deltaAB mask'⟩
    rintro (h1 | h2 | ⟨j, hjs, hj1, hj2⟩)
    · rw [maxDeltaLen_deltaAB] at h1; omega
    · rw [maxDeltaLen_deltaAB] at h2; have := i.isLt; omega
    · rw [maxDeltaLen_deltaAB] at hj1 hj2
      have hji : i = j := by ext; omega
      rwa [hji]
  let FreeS : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ !(mask' i).isSome
  have hFree_card : k ≤ FreeS.card := by
    have hpart : FreeS.card + fixedCount mask' = n := by
      let FixS : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (mask' i).isSome
      have hdisj : Disjoint FreeS FixS := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        rw [a2] at a1; cases a1
      have hunion : FreeS ∪ FixS = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, FreeS, FixS]
        cases (mask' i).isSome <;> simp
      change FreeS.card + FixS.card = n
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    dsimp [n] at hpart
    omega
  let w_base : Fin n → Bool := fun i ↦ (mask' i).getD false
  have hw_base_comp : IsCompletion w_base mask' := fun i a hmi ↦ by
    dsimp [w_base]; rw [hmi]; rfl
  let FixedTrue : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ mask' i = some true
  have hcount_ofFn : ∀ w : Fin n → Bool,
      (List.ofFn w).count true = (Finset.univ.filter fun i : Fin n ↦ w i = true).card := fun w ↦ by
    have h1 : ∀ (m : ℕ) (f : Fin m → Bool),
        (List.ofFn f).count true = (Finset.univ.filter fun i : Fin m ↦ f i = true).card := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro f
        rw [List.ofFn_succ, List.count_cons, ih (fun i ↦ f i.succ)]
        let S_tail := (Finset.univ : Finset (Fin m)).filter fun i ↦ f i.succ = true
        let S_all := (Finset.univ : Finset (Fin (m + 1))).filter fun i ↦ f i = true
        by_cases hf0 : f 0 = true
        · have hbij : S_all = insert 0 (S_tail.map ⟨Fin.succ, Fin.succ_injective m⟩) := by
            ext j
            simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_map]
            refine Fin.cases (by simp [hf0]) (fun i ↦ ?_) j
            simp [Fin.succ_ne_zero]
          have hnot0 : (0 : Fin (m + 1)) ∉ S_tail.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
            simp
          change S_tail.card + (if (f 0 == true) = true then 1 else 0) = S_all.card
          rw [hbij, Finset.card_insert_of_notMem hnot0, Finset.card_map, hf0]
          simp [Nat.add_comm]
        · have hbij : S_all = S_tail.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
            ext j
            simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_map]
            refine Fin.cases (by simp [hf0]) (fun i ↦ by simp) j
          change S_tail.card + (if (f 0 == true) = true then 1 else 0) = S_all.card
          rw [hbij, Finset.card_map]
          cases hfv : f 0
          · simp
          · exact absurd hfv hf0
    exact h1 n w
  have hex_eval_r : ∀ r : ℕ, r ≤ k →
      ∃ w : Fin n → Bool, P.eval w = t ∧ (List.ofFn w).count true = FixedTrue.card + r := by
    intro r hr
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (hr.trans hFree_card)
    let w : Fin n → Bool := fun i ↦ if i ∈ T then true else w_base i
    have hw_safe : IsSafeCompletion deltaAB mask' w := by
      refine ⟨w_base, hw_base_comp, inDeltaStar_deltaAB_all _, fun i hd ↦ ?_⟩
      have hsome := (hdang_iff i).mp hd
      have hiT : i ∉ T := fun hmem ↦ by
        have hfree := (Finset.mem_filter.mp (hT_sub hmem)).2
        rw [hsome] at hfree; simp at hfree
      dsimp [w]; simp [hiT]
    have hev : P.eval w = t := by simpa [q₀] using heval' w hw_safe
    have hset_eq : (Finset.univ.filter fun i : Fin n ↦ w i = true) = FixedTrue ∪ T := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, FixedTrue, w,
        w_base]
      by_cases hiT : i ∈ T
      · simp [hiT]
      · simp only [hiT, ↓reduceIte, or_false]
        cases hmi : mask' i with
        | none => simp
        | some b => cases b <;> simp
    have hdisj : Disjoint FixedTrue T := Finset.disjoint_left.mpr fun i hiF hiT ↦ by
      have hm1 := (Finset.mem_filter.mp hiF).2
      have hm2 := (Finset.mem_filter.mp (hT_sub hiT)).2
      rw [hm1] at hm2; simp at hm2
    refine ⟨w, hev, ?_⟩
    rw [hcount_ofFn w, hset_eq, Finset.card_union_of_disjoint hdisj, hT_card]
  let c := FixedTrue.card
  let r₀ := (k - c % k) % k
  let r₁ := (k + 1 - c % k) % k
  have hk_pos : 0 < k := by omega
  obtain ⟨w_in, hev_in, hcnt_in⟩ := hex_eval_r r₀ (Nat.le_of_lt (Nat.mod_lt _ hk_pos))
  obtain ⟨w_out, hev_out, hcnt_out⟩ := hex_eval_r r₁ (Nat.le_of_lt (Nat.mod_lt _ hk_pos))
  have hmod_in : (c + r₀) % k = 0 := by
    dsimp [r₀]
    rw [Nat.add_mod, Nat.mod_mod]
    have hlt : c % k < k := Nat.mod_lt c hk_pos
    by_cases hc0 : c % k = 0
    · rw [hc0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hlt2 : k - c % k < k := by omega
      rw [Nat.mod_eq_of_lt hlt2, show c % k + (k - c % k) = k by omega, Nat.mod_self]
  have hmod_out : (c + r₁) % k = 1 := by
    dsimp [r₁]
    rw [Nat.add_mod, Nat.mod_mod]
    have hlt : c % k < k := Nat.mod_lt c hk_pos
    by_cases hc0 : c % k = 0
    · have h1k : (k + 1) % k = 1 := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      rw [hc0, Nat.sub_zero, h1k, Nat.zero_add, Nat.mod_eq_of_lt hk]
    · by_cases hc1 : c % k = 1
      · rw [hc1, Nat.add_sub_cancel, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hk]
      · have hlt2 : k + 1 - c % k < k := by omega
        rw [Nat.mod_eq_of_lt hlt2,
          show c % k + (k + 1 - c % k) = 1 + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hin_L : List.ofFn w_in ∈ langModA k := by
    change (List.ofFn w_in).count true % k = 0
    rw [hcnt_in]; exact hmod_in
  have hout_L : List.ofFn w_out ∉ langModA k := by
    change (List.ofFn w_out).count true % k ≠ 0
    rw [hcnt_out, hmod_out]; decide
  have hF_in : t ∈ F := hev_in ▸ (Language.slice_eq_true_iff.symm.trans (hPF w_in)).mp hin_L
  have hF_out : t ∉ F := fun hF ↦
    hout_L ((Language.slice_eq_true_iff.symm.trans (hPF w_out)).mpr (hev_out.symm ▸ hF))
  exact hF_out hF_in

/-- **Proposition 4.2 (`\label{prop-main-PDA}`, Section 4, p. 13)**: `(c + ab)*`, `(b + ab)*`, and
`b* ((a b*)^k)*` for every integer `k ≥ 2` are regular languages not in `ProgVariety _ DA`. -/
theorem prop_main_PDA :
    (langCAB.IsRegular ∧ langCAB ∉ ProgVariety (Fin 3) MonoidVariety.da) ∧
    (langBAB.IsRegular ∧ langBAB ∉ ProgVariety Bool MonoidVariety.da) ∧
    (∀ k : ℕ, 2 ≤ k → (langModA k).IsRegular ∧ langModA k ∉ ProgVariety Bool MonoidVariety.da) :=
  ⟨⟨isRegular_langCAB, not_mem_progVariety_da_langCAB⟩,
   ⟨isRegular_langBAB, not_mem_progVariety_da_langBAB⟩,
   fun _ hk ↦ ⟨isRegular_langModA hk, not_mem_progVariety_da_langModA hk⟩⟩

end Papers.arxiv_2101_07495
