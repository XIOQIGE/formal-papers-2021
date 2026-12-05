module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacques Peyrière, "Moore machines duality", arXiv:2106.13124 (v1, 2021-06-24),
https://arxiv.org/abs/2106.13124. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, examples, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_2106_13124.Duality
public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Combinatorics.Words.NonErasingMorphism
public import PaperLib.Computability.AutomaticSequence.UniformMorphism

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Substitution Schemes, Constant-Length Substitutions, and Bidual Reduction

Formalization of Section 4 of `arXiv:2106.13124v1` (`MooreMachines.tex`, lines 384–433), connecting
general substitutions on `FreeMonoid Q` and constant-length substitutions to Moore machines,
base-`q` digit evaluation (`\eqref{enum1}`), `TauCeti.IsAutomatic`, and bidual state reduction.

## Main declarations

- General schemes: `wordMorphismEquivFreeMonoidEnd`, `maxSubLen`, `subProjectedSeq`,
  `constLen_one_not_prolongable_witness`, `erasing_not_prolongable_witness`.
- Constant-length & `\eqref{enum1}`: `constLenUniformMorphism`, `constLenMachine`,
  `isProlongable_of_constLen_of_step_zero`, `subProjectedSeq_eq_constLenMachine_compute`,
  `isAutomatic_subProjectedSeq`, `baseDigitsLSB`, `paddedDigitsLSB`,
  `getElem_iterWord_eq_leftAct_baseDigitsLSB`, `getElem_iterWord_eq_leftAct_paddedDigitsLSB`.
- Bidual reduction: `bidualUniformMorphism`, `bidualWordMorphism`,
  `bidual_constLenMachine_card_le`, `sub_iterWord_bidual_eq`,
  `subProjectedSeq_bidualWordMorphism_eq`, `threeStateSub`, `threeStateMachine_bidual_card_lt`.

## Source correspondence

- `MooreMachines.tex` (lines 384–433, `arXiv:2106.13124v1`):
  substitution schemes (`wordMorphismEquivFreeMonoidEnd`, `maxSubLen`, `subProjectedSeq`),
  constant-length substitutions (`constLenUniformMorphism`, `constLenMachine`), `\eqref{enum1}`
  (`getElem_iterWord_eq_leftAct_baseDigitsLSB`, `getElem_iterWord_eq_leftAct_paddedDigitsLSB`),
  automaticity (`isAutomatic_subProjectedSeq`), and bidual reduction (`bidualUniformMorphism`,
  `bidualWordMorphism`, `bidual_constLenMachine_card_le`, `sub_iterWord_bidual_eq`,
  `subProjectedSeq_bidualWordMorphism_eq`).

## Formalization Notes

- At line 406 of `MooreMachines.tex`, `δ(init, 0) = init` is stated without requiring
  `|σ^n(init)| → ∞`. Length-`1` substitutions and erasing tail letters keep `|σ^n(init)|`
  bounded (`constLen_one_not_prolongable_witness`, `erasing_not_prolongable_witness`);
  `WordMorphism.IsProlongable` (and `2 ≤ q` in the constant-length case) captures convergence.
-/

public section

namespace Papers.arxiv_2106_13124

open TauCeti

section GeneralSubstitutions

variable {Q Δ : Type*}

/-- Equivalence between `WordMorphism Q` and monoid endomorphisms `FreeMonoid Q →* FreeMonoid Q`,
via `FreeMonoid.ofWordMorphism` and `FreeMonoid.toWordMorphism`. -/
def wordMorphismEquivFreeMonoidEnd : WordMorphism Q ≃ (FreeMonoid Q →* FreeMonoid Q) where
  toFun := FreeMonoid.ofWordMorphism
  invFun := FreeMonoid.toWordMorphism
  left_inv := FreeMonoid.toWordMorphism_ofWordMorphism
  right_inv := FreeMonoid.ofWordMorphism_toWordMorphism

/-- Definitional unfolding of `wordMorphismEquivFreeMonoidEnd`. -/
theorem wordMorphismEquivFreeMonoidEnd_def :
    (wordMorphismEquivFreeMonoidEnd : WordMorphism Q ≃ (FreeMonoid Q →* FreeMonoid Q)) =
      { toFun := FreeMonoid.ofWordMorphism
        invFun := FreeMonoid.toWordMorphism
        left_inv := FreeMonoid.toWordMorphism_ofWordMorphism
        right_inv := FreeMonoid.ofWordMorphism_toWordMorphism } := by rfl

/-- Applying the free-monoid endomorphism corresponding to `σ` agrees with `σ.expand`. -/
@[simp, grind =]
theorem wordMorphismEquivFreeMonoidEnd_apply (σ : WordMorphism Q) (w : FreeMonoid Q) :
    wordMorphismEquivFreeMonoidEnd σ w = FreeMonoid.ofList (σ.expand w.toList) := by
  ext1
  simpa [wordMorphismEquivFreeMonoidEnd] using FreeMonoid.toList_ofWordMorphism_ofList σ w.toList

/-- Recovering generator images from `wordMorphismEquivFreeMonoidEnd.symm`. -/
@[simp, grind =]
theorem wordMorphismEquivFreeMonoidEnd_symm_apply
    (f : FreeMonoid Q →* FreeMonoid Q) (a : Q) :
    (wordMorphismEquivFreeMonoidEnd.symm f).mapLetter a = (f (FreeMonoid.of a)).toList := by
  simp [wordMorphismEquivFreeMonoidEnd]

/-- Composition of word morphisms corresponds to composition of free-monoid endomorphisms. -/
theorem wordMorphismEquivFreeMonoidEnd_comp (ψ φ : WordMorphism Q) :
    wordMorphismEquivFreeMonoidEnd (ψ.comp φ) =
      (wordMorphismEquivFreeMonoidEnd ψ).comp (wordMorphismEquivFreeMonoidEnd φ) := by
  ext1 w; simp

/-- Iterated application of `wordMorphismEquivFreeMonoidEnd σ` agrees with `σ.pow k`. -/
theorem wordMorphismEquivFreeMonoidEnd_pow (σ : WordMorphism Q) (k : ℕ) (w : FreeMonoid Q) :
    wordMorphismEquivFreeMonoidEnd (σ.pow k) w = (wordMorphismEquivFreeMonoidEnd σ)^[k] w := by
  induction k generalizing w with
  | zero => simp [WordMorphism.pow_zero]
  | succ k ih =>
    rw [WordMorphism.pow_succ, wordMorphismEquivFreeMonoidEnd_comp, MonoidHom.comp_apply, ih,
      Function.iterate_succ_apply']

/-- Maximum image length `max_{a ∈ Q} |σ(a)|` of a substitution on a finite alphabet `Q`. -/
def maxSubLen [Fintype Q] (σ : WordMorphism Q) : ℕ :=
  Finset.univ.sup fun a : Q ↦ (σ.mapLetter a).length

/-- Definitional unfolding of `maxSubLen`. -/
theorem maxSubLen_def [Fintype Q] (σ : WordMorphism Q) :
    maxSubLen σ = Finset.univ.sup fun a : Q ↦ (σ.mapLetter a).length := by rfl

/-- Every letter image under `σ` has length at most `maxSubLen σ`. -/
theorem length_mapLetter_le_maxSubLen [Fintype Q] (σ : WordMorphism Q) (a : Q) :
    (σ.mapLetter a).length ≤ maxSubLen σ := by
  rw [maxSubLen_def]
  exact Finset.le_sup (f := fun x : Q ↦ (σ.mapLetter x).length) (Finset.mem_univ a)

/-- When every letter image has constant length `q` on a nonempty finite alphabet,
`maxSubLen σ = q`. -/
theorem maxSubLen_eq_of_constLen [Fintype Q] [Nonempty Q] (σ : WordMorphism Q) {q : ℕ}
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) : maxSubLen σ = q := by
  apply le_antisymm
  · rw [maxSubLen_def]; apply Finset.sup_le; intro a _; exact (hconst a).le
  · obtain ⟨a⟩ := ‹Nonempty Q›
    exact (hconst a).symm.le.trans (length_mapLetter_le_maxSubLen σ a)

/-- Letter-by-letter projection `λ(σ^∞(i)) : ℕ → Δ` of the prolongable fixed point of `σ`. -/
noncomputable def subProjectedSeq (σ : WordMorphism Q) {i : Q} (hprol : σ.IsProlongable i)
    (lam : Q → Δ) : ℕ → Δ :=
  lam ∘ σ.fixedPoint hprol

/-- Definitional unfolding of `subProjectedSeq`. -/
theorem subProjectedSeq_def (σ : WordMorphism Q) {i : Q} (hprol : σ.IsProlongable i)
    (lam : Q → Δ) : subProjectedSeq σ hprol lam = lam ∘ σ.fixedPoint hprol := by rfl

/-- Pointwise evaluation of `subProjectedSeq`. -/
@[simp, grind =]
theorem subProjectedSeq_apply (σ : WordMorphism Q) {i : Q} (hprol : σ.IsProlongable i)
    (lam : Q → Δ) (n : ℕ) : subProjectedSeq σ hprol lam n = lam (σ.fixedPoint hprol n) := by rfl

/-- Any in-bounds position `n` of `σ.iterWord i k` projects to `subProjectedSeq σ hprol lam n`. -/
theorem getElem_iterWord_subProjectedSeq (σ : WordMorphism Q) {i : Q}
    (hprol : σ.IsProlongable i) (lam : Q → Δ) (k : ℕ) {n : ℕ}
    (hn : n < (σ.iterWord i k).length) :
    lam ((σ.iterWord i k)[n]) = subProjectedSeq σ hprol lam n := by
  rw [subProjectedSeq_apply, WordMorphism.getElem_iterWord_eq_fixedPoint hprol k hn]

/-- Erratum witness: a length-`1` constant substitution satisfies `[false] <+: σ(false)` yet
`|(σ^k)(false)| = 1` for all `k`, so it is not prolongable. -/
theorem constLen_one_not_prolongable_witness :
    ∃ (σ : WordMorphism Bool), (∀ a : Bool, (σ.mapLetter a).length = 1) ∧
      [false] <+: σ.mapLetter false ∧ ¬ σ.IsProlongable false := by
  have hlen : ∀ m : ℕ, (WordMorphism.id.iterWord false m).length = 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rwa [WordMorphism.iterWord_succ, WordMorphism.expand_id]
  refine ⟨WordMorphism.id, fun _ ↦ rfl, List.prefix_rfl, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.2 1
  have hk1 := hlen k; omega

/-- Erratum witness: an erasing non-uniform substitution can satisfy `[false] <+: σ(false)`
with `|σ(false)| = 2`, yet have `|σ^k(false)| ≤ 2` for all `k`. -/
theorem erasing_not_prolongable_witness :
    ∃ (σ : WordMorphism Bool), [false] <+: σ.mapLetter false ∧
      2 ≤ (σ.mapLetter false).length ∧ ¬ σ.IsProlongable false := by
  let σ : WordMorphism Bool := ⟨fun b ↦ if b then [] else [false, true]⟩
  have hconst : ∀ m : ℕ, σ.iterWord false (m + 1) = [false, true] := by
    intro m; induction m with
    | zero => simp [σ, WordMorphism.iterWord_one]
    | succ m ih => rw [WordMorphism.iterWord_succ, ih]; simp [σ]
  refine ⟨σ, ⟨[true], rfl⟩, by simp [σ], fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.2 2
  cases k with
  | zero => simp at hk
  | succ k => rw [hconst k] at hk; simp at hk

end GeneralSubstitutions

section ConstantLengthSubstitutions

variable {Q Δ : Type*}

/-- View a constant-length substitution `σ` as `TauCeti.UniformMorphism q Q`. -/
def constLenUniformMorphism {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) : UniformMorphism q Q where
  block a j := (σ.mapLetter a)[j.1]'(hconst a ▸ j.isLt)

/-- Definitional unfolding of `constLenUniformMorphism`. -/
theorem constLenUniformMorphism_def {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) :
    constLenUniformMorphism σ hconst =
      ⟨fun a j ↦ (σ.mapLetter a)[j.1]'(hconst a ▸ j.isLt)⟩ := by rfl

/-- Block entry evaluation for `constLenUniformMorphism`. -/
@[simp, grind =]
theorem constLenUniformMorphism_block {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (a : Q) (j : Fin q) :
    (constLenUniformMorphism σ hconst).block a j =
      (σ.mapLetter a)[j.1]'(hconst a ▸ j.isLt) := by rfl

/-- Each word block of `constLenUniformMorphism σ hconst` recovers `σ.mapLetter a`. -/
@[simp, grind =]
theorem wordBlock_constLenUniformMorphism {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (a : Q) :
    (constLenUniformMorphism σ hconst).wordBlock a = σ.mapLetter a := by
  refine List.ext_getElem (by simp [hconst]) fun j _ _ ↦ ?_
  rw [UniformMorphism.getElem_wordBlock, constLenUniformMorphism_block]

/-- Converting `constLenUniformMorphism σ hconst` back to `WordMorphism Q` yields `σ`. -/
@[simp, grind =]
theorem ofUniformMorphism_constLenUniformMorphism {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) :
    WordMorphism.ofUniformMorphism (constLenUniformMorphism σ hconst) = σ := by ext a; simp

/-- Iterated words of `constLenUniformMorphism σ hconst` agree with `σ.iterWord`. -/
theorem iterWord_constLenUniformMorphism {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (a : Q) (k : ℕ) :
    (constLenUniformMorphism σ hconst).iterWord a k = σ.iterWord a k := by
  rw [← WordMorphism.iterWord_ofUniformMorphism, ofUniformMorphism_constLenUniformMorphism]

/-- Every `k`-th iterate of a constant-length substitution of length `q` has length `q ^ k`. -/
theorem length_iterWord_of_constLen {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (a : Q) (k : ℕ) :
    (σ.iterWord a k).length = q ^ k := by
  rw [← iterWord_constLenUniformMorphism σ hconst, UniformMorphism.length_iterWord]

/-- Moore machine `M = (Q, Fin q, Δ, δ, λ, i)` associated to a constant-length substitution. -/
def constLenMachine {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (i : Q) (lam : Q → Δ) : DFAO (Fin q) Q Δ :=
  (constLenUniformMorphism σ hconst).toDFAO i lam

/-- Definitional unfolding of `constLenMachine`. -/
theorem constLenMachine_def {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (i : Q) (lam : Q → Δ) :
    constLenMachine σ hconst i lam = (constLenUniformMorphism σ hconst).toDFAO i lam := by rfl

/-- Transition function of `constLenMachine` is `δ(a, j) = σ(a)_j`. -/
@[simp, grind =]
theorem constLenMachine_step {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (i : Q) (lam : Q → Δ) (a : Q) (j : Fin q) :
    (constLenMachine σ hconst i lam).step a j = (σ.mapLetter a)[j.1]'(hconst a ▸ j.isLt) := by
  rw [constLenMachine_def, UniformMorphism.toDFAO_step, constLenUniformMorphism_block]

/-- Initial state of `constLenMachine` is `i`. -/
@[simp, grind =]
theorem constLenMachine_start {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (i : Q) (lam : Q → Δ) :
    (constLenMachine σ hconst i lam).start = i := by
  rw [constLenMachine_def, UniformMorphism.toDFAO_start]

/-- Output map of `constLenMachine` is `lam`. -/
@[simp, grind =]
theorem constLenMachine_output {q : ℕ} (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (i : Q) (lam : Q → Δ) :
    (constLenMachine σ hconst i lam).output = lam := by
  rw [constLenMachine_def, UniformMorphism.toDFAO_output]

/-- If `δ(i, 0) = i` for `constLenMachine`, then `constLenUniformMorphism` is prolongable. -/
theorem isProlongable_constLenUniformMorphism_of_step_zero {q : ℕ} [NeZero q]
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hstep : (constLenMachine σ hconst i lam).step i 0 = i) :
    (constLenUniformMorphism σ hconst).IsProlongable i := by
  rw [UniformMorphism.isProlongable_iff, constLenUniformMorphism_block]
  simpa [constLenMachine_step] using hstep

/-- For `2 ≤ q` and `δ(i, 0) = i`, the constant-length substitution `σ` is prolongable at `i`. -/
theorem isProlongable_of_constLen_of_step_zero {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hstep : (constLenMachine σ hconst i lam).step i 0 = i) :
    σ.IsProlongable i := by
  have hprolW := WordMorphism.isProlongable_ofUniformMorphism hq
    (isProlongable_constLenUniformMorphism_of_step_zero σ hconst i lam hstep)
  rwa [ofUniformMorphism_constLenUniformMorphism] at hprolW

/-- Any prolongable constant-length substitution satisfies `δ(i, 0) = i`. -/
theorem step_zero_of_isProlongable {q : ℕ} [NeZero q]
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    {i : Q} (hprol : σ.IsProlongable i) (lam : Q → Δ) :
    (constLenMachine σ hconst i lam).step i 0 = i := by
  obtain ⟨t, ht⟩ := hprol.1
  have h0 : (σ.mapLetter i)[0]'(hconst i ▸ (0 : Fin q).isLt) = ([i] ++ t)[0]'(by simp) := by
    congr 1; exact ht.symm
  simpa [constLenMachine_step] using h0

/-- The general prolongable fixed point of `σ` coincides with the `UniformMorphism` fixed point
of `constLenUniformMorphism σ hconst`. -/
theorem fixedPoint_eq_constLenUniformMorphism_fixedPoint {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    {i : Q} (hprol : σ.IsProlongable i) :
    σ.fixedPoint hprol = (constLenUniformMorphism σ hconst).fixedPoint i := by
  have hprolU := isProlongable_constLenUniformMorphism_of_step_zero σ hconst i id
    (step_zero_of_isProlongable σ hconst hprol id)
  symm; refine (WordMorphism.eq_fixedPoint_iff hprol).mpr fun k ↦ ?_
  rw [← iterWord_constLenUniformMorphism σ hconst, UniformMorphism.length_iterWord,
    List.infPrefix_def, hprolU.iterWord_eq_map_range hq k]

/-- `subProjectedSeq σ hprol lam` agrees with evaluating `constLenMachine σ hconst i lam` on
the reversed canonical base-`q` digits of `n`. -/
theorem subProjectedSeq_eq_constLenMachine_compute {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hprol : σ.IsProlongable i) (n : ℕ) :
    subProjectedSeq σ hprol lam n =
      (constLenMachine σ hconst i lam).compute
        (((Nat.digits q n).map (Fin.ofNat q)).reverse) := by
  rw [subProjectedSeq_apply, fixedPoint_eq_constLenUniformMorphism_fixedPoint hq σ hconst hprol,
    DFAO.compute_def, constLenMachine_def, UniformMorphism.eval_toDFAO_digits_reverse,
    UniformMorphism.toDFAO_output]

/-- Over a finite alphabet `Q`, `subProjectedSeq σ hprol lam` is `q`-automatic for `2 ≤ q`. -/
theorem isAutomatic_subProjectedSeq [Finite Q] {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hprol : σ.IsProlongable i) :
    IsAutomatic q (subProjectedSeq σ hprol lam) := by
  have hfp : subProjectedSeq σ hprol lam =
      fun n ↦ lam ((constLenUniformMorphism σ hconst).fixedPoint i n) := by
    ext n; rw [subProjectedSeq_apply,
      fixedPoint_eq_constLenUniformMorphism_fixedPoint hq σ hconst hprol]
  rw [hfp]; exact (constLenUniformMorphism σ hconst).isAutomatic_map_fixedPoint i lam

/-- Length-`k` little-endian base-`q` digit list `[n % q, (n / q) % q, ...]` over `Fin q`. -/
def baseDigitsLSB (q : ℕ) [NeZero q] : ℕ → ℕ → List (Fin q)
  | 0, _ => []
  | k + 1, n => ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ :: baseDigitsLSB q k (n / q)

/-- Definitional unfolding of `baseDigitsLSB` at length `0`. -/
theorem baseDigitsLSB_zero (q : ℕ) [NeZero q] (n : ℕ) : baseDigitsLSB q 0 n = [] := by rfl

/-- Definitional unfolding of `baseDigitsLSB` at length `k + 1`. -/
theorem baseDigitsLSB_succ (q : ℕ) [NeZero q] (k n : ℕ) :
    baseDigitsLSB q (k + 1) n =
      ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ :: baseDigitsLSB q k (n / q) := by rfl

/-- The list `baseDigitsLSB q k n` always has length `k`. -/
@[simp, grind =]
theorem length_baseDigitsLSB (q : ℕ) [NeZero q] (k n : ℕ) :
    (baseDigitsLSB q k n).length = k := by
  induction k generalizing n with
  | zero => rw [baseDigitsLSB_zero, List.length_nil]
  | succ k ih => rw [baseDigitsLSB_succ, List.length_cons, ih]

/-- For `j < k`, the `j`-th entry of `baseDigitsLSB q k n` is `(n / q ^ j) % q`. -/
theorem getElem_baseDigitsLSB (q : ℕ) [NeZero q] (k n j : ℕ) (hj : j < k) :
    ((baseDigitsLSB q k n)[j]'(by rw [length_baseDigitsLSB]; exact hj) : Fin q) =
      ⟨(n / q ^ j) % q, Nat.mod_lt (n / q ^ j) (NeZero.pos q)⟩ := by
  induction k generalizing n j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [baseDigitsLSB_succ]
    | succ j =>
      simpa [baseDigitsLSB_succ, Nat.div_div_eq_div_mul, pow_succ', mul_comm] using
        ih (n / q) j (Nat.succ_lt_succ_iff.mp hj)

private lemma div_lt_pow_of_lt_pow_succ {q k n : ℕ} (hn : n < q ^ (k + 1)) : n / q < q ^ k :=
  Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hn)

/-- Base-`q` reconstruction sum over `Fin k` for `n < q ^ k`:
`∑ j : Fin k, (baseDigitsLSB q k n)[j] * q ^ j = n`. -/
theorem sum_baseDigitsLSB {q : ℕ} [NeZero q] (k n : ℕ) (hn : n < q ^ k) :
    ∑ j : Fin k,
      ((baseDigitsLSB q k n)[j.1]'(by rw [length_baseDigitsLSB]; exact j.isLt)).1 * q ^ j.1 =
      n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hdiv_lt : n / q < q ^ k := div_lt_pow_of_lt_pow_succ hn
    have hhead : ((baseDigitsLSB q (k + 1) n)[(0 : Fin (k + 1)).1]'(by
        rw [length_baseDigitsLSB]; exact (0 : Fin (k + 1)).isLt)).1 *
        q ^ (0 : Fin (k + 1)).1 = n % q := by simp [baseDigitsLSB_succ]
    have hcongr :
        (∑ j : Fin k, ((baseDigitsLSB q (k + 1) n)[j.succ.1]'(by
          rw [length_baseDigitsLSB]; exact j.succ.isLt)).1 * q ^ j.succ.1) =
        (∑ j : Fin k, ((baseDigitsLSB q k (n / q))[j.1]'(by
          rw [length_baseDigitsLSB]; exact j.isLt)).1 * q ^ j.1) * q := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [baseDigitsLSB_succ, pow_succ, mul_assoc]
    rw [hhead, hcongr, ih (n / q) hdiv_lt]; exact Nat.mod_add_div' n q

/-- `Nat.ofDigits q` on `baseDigitsLSB q k n` reconstructs `n` whenever `n < q ^ k`. -/
theorem ofDigits_baseDigitsLSB {q : ℕ} [NeZero q] (k n : ℕ) (hn : n < q ^ k) :
    Nat.ofDigits q ((baseDigitsLSB q k n).map Fin.val) = n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; rw [baseDigitsLSB_zero]; rfl
  | succ k ih =>
    have hdiv_lt : n / q < q ^ k := div_lt_pow_of_lt_pow_succ hn
    rw [baseDigitsLSB_succ, List.map_cons, Nat.ofDigits_cons, ih (n / q) hdiv_lt]
    exact Nat.mod_add_div n q

/-- Literal equation for constant-length substitutions: for `n < q ^ k`, the `n`-th letter of
`σ^k(a)` equals the left Moore-machine action of the length-`k` little-endian base-`q` digit
word `n₀ n₁ ... n_{k-1}` on state `a`. -/
theorem getElem_iterWord_eq_leftAct_baseDigitsLSB {q : ℕ} [NeZero q]
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (a : Q) (k n : ℕ) (hn : n < q ^ k) :
    (σ.iterWord a k)[n]'(by rw [length_iterWord_of_constLen σ hconst]; exact hn) =
      leftAct (constLenMachine σ hconst i lam) (FreeMonoid.ofList (baseDigitsLSB q k n)) a := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [baseDigitsLSB_zero]
  | succ k ih =>
    have hdiv_lt : n / q < q ^ k := div_lt_pow_of_lt_pow_succ hn
    have hn_exp : n < ((constLenUniformMorphism σ hconst).expandWord
        ((constLenUniformMorphism σ hconst).iterWord a k)).length := by
      simpa [UniformMorphism.length_expandWord, UniformMorphism.length_iterWord, pow_succ']
        using hn
    have hlhs : (σ.iterWord a (k + 1))[n]'(by rw [length_iterWord_of_constLen σ hconst]; exact hn) =
        (constLenUniformMorphism σ hconst).block
          ((σ.iterWord a k)[n / q]'(by rw [length_iterWord_of_constLen σ hconst]; exact hdiv_lt))
          ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ := by
      simp only [← iterWord_constLenUniformMorphism σ hconst, UniformMorphism.iterWord_succ]
      exact UniformMorphism.getElem_expandWord _ _ n hn_exp
    have hrhs : leftAct (constLenMachine σ hconst i lam)
        (FreeMonoid.ofList (baseDigitsLSB q (k + 1) n)) a =
        (constLenUniformMorphism σ hconst).block (leftAct (constLenMachine σ hconst i lam)
          (FreeMonoid.ofList (baseDigitsLSB q k (n / q))) a)
          ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ := by
      rw [baseDigitsLSB_succ, FreeMonoid.ofList_cons, leftAct_of_mul, constLenMachine_def,
        UniformMorphism.toDFAO_step]
    rw [hlhs, hrhs, ih (n / q) hdiv_lt]

/-- Zero-padded length-`k` little-endian `Nat.digits q n` word over `Fin q`. -/
def paddedDigitsLSB (q k n : ℕ) [NeZero q] : List (Fin q) := paddedDigitsWord q k n

/-- Definitional unfolding of `paddedDigitsLSB`. -/
theorem paddedDigitsLSB_def (q k n : ℕ) [NeZero q] :
    paddedDigitsLSB q k n =
      (Nat.digits q n ++ List.replicate (k - (Nat.digits q n).length) 0).map (Fin.ofNat q) := by
  rw [paddedDigitsLSB, paddedDigitsWord_def]

/-- For `2 ≤ q` and `n < q ^ k`, `paddedDigitsLSB q k n` has length `k`. -/
@[simp, grind =]
theorem length_paddedDigitsLSB {q k n : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : n < q ^ k) :
    (paddedDigitsLSB q k n).length = k := by
  rw [paddedDigitsLSB]; exact length_paddedDigitsWord hq hn

/-- For `2 ≤ q` and `n < q ^ k`, `baseDigitsLSB q k n` coincides with `paddedDigitsLSB q k n`. -/
theorem baseDigitsLSB_eq_paddedDigitsLSB {q k n : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : n < q ^ k) :
    baseDigitsLSB q k n = paddedDigitsLSB q k n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [baseDigitsLSB_zero, paddedDigitsLSB_def]
  | succ k ih =>
    have hdiv_lt : n / q < q ^ k := div_lt_pow_of_lt_pow_succ hn
    have ih' := ih hdiv_lt
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.zero_div] at ih'
      have h0 : (⟨0 % q, Nat.mod_lt 0 (NeZero.pos q)⟩ : Fin q) = 0 := Fin.ext (Nat.zero_mod q)
      rw [baseDigitsLSB_succ, Nat.zero_div, h0, ih', paddedDigitsLSB_def, paddedDigitsLSB_def]
      simp [List.replicate_succ]
    · have hne : n % q ≠ 0 ∨ n / q ≠ 0 := by
        by_contra h; push Not at h
        exact hn0 (by rw [← Nat.mod_add_div n q, h.1, h.2, mul_zero, add_zero])
      have hdig : Nat.digits q n = (n % q) :: Nat.digits q (n / q) := by
        have hd := Nat.digits_add q hq (n % q) (n / q) (Nat.mod_lt n (NeZero.pos q)) hne
        rwa [Nat.mod_add_div n q] at hd
      have hfin : Fin.ofNat q (n % q) = ⟨n % q, Nat.mod_lt n (NeZero.pos q)⟩ :=
        Fin.ext (Nat.mod_mod n q)
      rw [baseDigitsLSB_succ, ih', paddedDigitsLSB_def, paddedDigitsLSB_def, hdig,
        List.cons_append, List.map_cons, List.length_cons, Nat.add_sub_add_right, hfin]

/-- `Nat.digits` formulation of the constant-length index formula for `2 ≤ q` and `n < q ^ k`. -/
theorem getElem_iterWord_eq_leftAct_paddedDigitsLSB {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (a : Q) (k n : ℕ) (hn : n < q ^ k) :
    (σ.iterWord a k)[n]'(by rw [length_iterWord_of_constLen σ hconst]; exact hn) =
      leftAct (constLenMachine σ hconst i lam)
        (FreeMonoid.ofList (paddedDigitsLSB q k n)) a := by
  rw [← baseDigitsLSB_eq_paddedDigitsLSB hq hn]
  exact getElem_iterWord_eq_leftAct_baseDigitsLSB σ hconst i lam a k n hn

/-- When `δ(i, 0) = i`, trailing zero padding drops out of the left action at `a = i`. -/
theorem getElem_iterWord_eq_leftAct_digits {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hstep : (constLenMachine σ hconst i lam).step i 0 = i)
    (k n : ℕ) (hn : n < q ^ k) :
    (σ.iterWord i k)[n]'(by rw [length_iterWord_of_constLen σ hconst]; exact hn) =
      leftAct (constLenMachine σ hconst i lam)
        (FreeMonoid.ofList ((Nat.digits q n).map (Fin.ofNat q))) i := by
  rw [getElem_iterWord_eq_leftAct_paddedDigitsLSB hq σ hconst i lam i k n hn]
  simp only [leftAct_ofList, paddedDigitsLSB_def, List.map_append, List.map_replicate,
    List.reverse_append, List.reverse_replicate]
  exact (constLenMachine σ hconst i lam).evalFrom_replicate_append_of_step_eq hstep _ _

end ConstantLengthSubstitutions

section BidualSubstitution

variable {q : ℕ} {Q Δ : Type*}

/-- The `q`-uniform morphism associated to the bidual Moore machine `bidual M`. -/
def bidualUniformMorphism (M : DFAO (Fin q) Q Δ) : UniformMorphism q (BidualState M) where
  block g j := (bidual M).step g j

/-- Definitional unfolding of `bidualUniformMorphism`. -/
theorem bidualUniformMorphism_def (M : DFAO (Fin q) Q Δ) :
    bidualUniformMorphism M = ⟨fun g j ↦ (bidual M).step g j⟩ := by rfl

/-- Block evaluation of `bidualUniformMorphism M`. -/
@[simp, grind =]
theorem bidualUniformMorphism_block (M : DFAO (Fin q) Q Δ) (g : BidualState M) (j : Fin q) :
    (bidualUniformMorphism M).block g j = (bidual M).step g j := by rfl

/-- Converting `bidualUniformMorphism M` back to a `DFAO` yields `bidual M`. -/
theorem toDFAO_bidualUniformMorphism (M : DFAO (Fin q) Q Δ) :
    (bidualUniformMorphism M).toDFAO (bidual M).start (bidual M).output = bidual M := by
  ext <;> simp [UniformMorphism.toDFAO_step, UniformMorphism.toDFAO_start,
    UniformMorphism.toDFAO_output]

/-- The constant-length substitution `WordMorphism (BidualState M)` induced by `bidual M`. -/
def bidualWordMorphism (M : DFAO (Fin q) Q Δ) : WordMorphism (BidualState M) :=
  WordMorphism.ofUniformMorphism (bidualUniformMorphism M)

/-- Definitional unfolding of `bidualWordMorphism`. -/
theorem bidualWordMorphism_def (M : DFAO (Fin q) Q Δ) :
    bidualWordMorphism M = WordMorphism.ofUniformMorphism (bidualUniformMorphism M) := by rfl

/-- Letter images of `bidualWordMorphism M` are the `wordBlock`s of `bidualUniformMorphism M`. -/
@[simp, grind =]
theorem bidualWordMorphism_mapLetter (M : DFAO (Fin q) Q Δ) (g : BidualState M) :
    (bidualWordMorphism M).mapLetter g = (bidualUniformMorphism M).wordBlock g := by
  rw [bidualWordMorphism_def, WordMorphism.ofUniformMorphism_mapLetter]

/-- Every letter image of `bidualWordMorphism M` has constant length `q`. -/
theorem bidualWordMorphism_length (M : DFAO (Fin q) Q Δ) (g : BidualState M) :
    ((bidualWordMorphism M).mapLetter g).length = q := by
  rw [bidualWordMorphism_mapLetter, UniformMorphism.length_wordBlock]

/-- Converting `bidualWordMorphism M` to `UniformMorphism` recovers `bidualUniformMorphism M`. -/
theorem constLenUniformMorphism_bidualWordMorphism (M : DFAO (Fin q) Q Δ) :
    constLenUniformMorphism (bidualWordMorphism M) (bidualWordMorphism_length M) =
      bidualUniformMorphism M := by
  ext g j; simp [UniformMorphism.getElem_wordBlock]

/-- The `constLenMachine` attached to `bidualWordMorphism M` recovers `bidual M`. -/
theorem constLenMachine_bidualWordMorphism (M : DFAO (Fin q) Q Δ) :
    constLenMachine (bidualWordMorphism M) (bidualWordMorphism_length M)
      (bidual M).start (bidual M).output = bidual M := by
  rw [constLenMachine_def, constLenUniformMorphism_bidualWordMorphism,
    toDFAO_bidualUniformMorphism]

/-- State-space size reduction: the bidual substitution alphabet is no larger than `Q`. -/
theorem bidual_constLenMachine_card_le [Finite Q]
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) :
    Nat.card (BidualState (constLenMachine σ hconst i lam)) ≤ Nat.card Q :=
  bidual_card_le

/-- Left-action output duality for `constLenMachine σ hconst i lam` and its bidual. -/
theorem leftOutput_bidual_constLenMachine (σ : WordMorphism Q)
    (hconst : ∀ a : Q, (σ.mapLetter a).length = q) (i : Q) (lam : Q → Δ)
    (w : FreeMonoid (Fin q)) :
    leftOutput (bidual (constLenMachine σ hconst i lam)) w =
      leftOutput (constLenMachine σ hconst i lam) w :=
  (mooreEquiv_bidual (constLenMachine σ hconst i lam)).leftOutput_eq w

/-- Finite-iterate equivalence: for all `k` and `n < q ^ k`, the `n`-th projected symbol of
`σ^k(i)` matches the `n`-th bidual output of `(bidualWordMorphism M)^k(i^♮)`. -/
theorem sub_iterWord_bidual_eq [NeZero q]
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (k n : ℕ) (hn : n < q ^ k) :
    lam ((σ.iterWord i k)[n]'(by rw [length_iterWord_of_constLen σ hconst]; exact hn)) =
      (bidual (constLenMachine σ hconst i lam)).output
        (((bidualWordMorphism (constLenMachine σ hconst i lam)).iterWord
          (bidual (constLenMachine σ hconst i lam)).start k)[n]'(by
            rw [length_iterWord_of_constLen _ (bidualWordMorphism_length _)]; exact hn)) := by
  let M := constLenMachine σ hconst i lam
  rw [getElem_iterWord_eq_leftAct_baseDigitsLSB σ hconst i lam i k n hn,
    getElem_iterWord_eq_leftAct_baseDigitsLSB (bidualWordMorphism M)
      (bidualWordMorphism_length M) (bidual M).start (bidual M).output (bidual M).start k n hn,
    constLenMachine_bidualWordMorphism]
  simpa [leftOutput_def] using
    (leftOutput_bidual_constLenMachine σ hconst i lam
      (FreeMonoid.ofList (baseDigitsLSB q k n))).symm

/-- Whenever `M.step M.start 0 = M.start`, `bidualUniformMorphism M` is prolongable at
`(bidual M).start`. -/
theorem isProlongable_bidualUniformMorphism [NeZero q] (M : DFAO (Fin q) Q Δ)
    (hstep : M.step M.start 0 = M.start) :
    (bidualUniformMorphism M).IsProlongable (bidual M).start := by
  rw [UniformMorphism.isProlongable_iff, bidualUniformMorphism_block]
  apply LeftDualState.ext; ext f
  simpa [bidual_step_val, bidual_start_val, funcRightAct_apply, leftAct_rightDual_val,
    funcLeftAct_apply, rightAct_of] using congrArg f.val hstep

/-- For `2 ≤ q` and `M.step M.start 0 = M.start`, `bidualWordMorphism M` is prolongable at
`(bidual M).start`. -/
theorem isProlongable_bidualWordMorphism [NeZero q] (hq : 2 ≤ q) (M : DFAO (Fin q) Q Δ)
    (hstep : M.step M.start 0 = M.start) :
    (bidualWordMorphism M).IsProlongable (bidual M).start :=
  WordMorphism.isProlongable_ofUniformMorphism hq (isProlongable_bidualUniformMorphism M hstep)

/-- Infinite projected fixed-point equivalence: for `2 ≤ q`, the bidual substitution generates
the exact same infinite sequence as the original constant-length substitution. -/
theorem subProjectedSeq_bidualWordMorphism_eq [NeZero q] (hq : 2 ≤ q)
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hprol : σ.IsProlongable i)
    (hprolB :
      (bidualWordMorphism (constLenMachine σ hconst i lam)).IsProlongable
        (bidual (constLenMachine σ hconst i lam)).start) :
    subProjectedSeq (bidualWordMorphism (constLenMachine σ hconst i lam)) hprolB
        (bidual (constLenMachine σ hconst i lam)).output =
      subProjectedSeq σ hprol lam := by
  let M := constLenMachine σ hconst i lam
  ext n
  have hn_lt : n < q ^ (n + 1) :=
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) Nat.lt_two_pow_self.le).trans_le
      (Nat.pow_le_pow_left hq (n + 1))
  have hn_lhs : n < ((bidualWordMorphism M).iterWord (bidual M).start (n + 1)).length := by
    rw [length_iterWord_of_constLen _ (bidualWordMorphism_length M)]; exact hn_lt
  have hn_rhs : n < (σ.iterWord i (n + 1)).length := by
    rw [length_iterWord_of_constLen σ hconst]; exact hn_lt
  rw [← getElem_iterWord_subProjectedSeq (bidualWordMorphism M) hprolB (bidual M).output
    (n + 1) hn_lhs,
    ← getElem_iterWord_subProjectedSeq σ hprol lam (n + 1) hn_rhs,
    sub_iterWord_bidual_eq σ hconst i lam (n + 1) n hn_lt]

/-- Finite-iterate word equivalence: projecting `σ^k(i)` by `lam` yields the exact same list
as projecting `(bidualWordMorphism M)^k(i^♮)` by `(bidual M).output`. -/
theorem map_output_iterWord_bidualWordMorphism [NeZero q]
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (k : ℕ) :
    (σ.iterWord i k).map lam =
      ((bidualWordMorphism (constLenMachine σ hconst i lam)).iterWord
        (bidual (constLenMachine σ hconst i lam)).start k).map
        (bidual (constLenMachine σ hconst i lam)).output := by
  let M := constLenMachine σ hconst i lam
  refine List.ext_getElem ?_ fun n hn₁ _ ↦ ?_
  · rw [List.length_map, List.length_map, length_iterWord_of_constLen σ hconst,
      length_iterWord_of_constLen _ (bidualWordMorphism_length _)]
  · rw [List.length_map, length_iterWord_of_constLen σ hconst] at hn₁
    simp only [List.getElem_map]
    exact sub_iterWord_bidual_eq σ hconst i lam k n hn₁

/-- Infinite projected fixed-point equivalence for `2 ≤ q` without requiring an external
prolongability witness for the bidual substitution (inferred automatically from `hprol`). -/
theorem subProjectedSeq_bidualWordMorphism_eq_of_isProlongable [NeZero q] (hq : 2 ≤ q)
    (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hprol : σ.IsProlongable i) :
    let M := constLenMachine σ hconst i lam
    have hprolB : (bidualWordMorphism M).IsProlongable (bidual M).start :=
      isProlongable_bidualWordMorphism hq M (by
        rw [constLenMachine_start]
        exact step_zero_of_isProlongable σ hconst hprol lam)
    subProjectedSeq (bidualWordMorphism M) hprolB (bidual M).output =
      subProjectedSeq σ hprol lam :=
  subProjectedSeq_bidualWordMorphism_eq hq σ hconst i lam hprol _

/-- Automaticity of the projected fixed point of the bidual substitution on a finite alphabet
`Q` when `2 ≤ q` and `σ` is prolongable at `i`. -/
theorem isAutomatic_subProjectedSeq_bidualWordMorphism [Finite Q] {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (σ : WordMorphism Q) (hconst : ∀ a : Q, (σ.mapLetter a).length = q)
    (i : Q) (lam : Q → Δ) (hprol : σ.IsProlongable i)
    (hprolB :
      (bidualWordMorphism (constLenMachine σ hconst i lam)).IsProlongable
        (bidual (constLenMachine σ hconst i lam)).start) :
    IsAutomatic q
      (subProjectedSeq (bidualWordMorphism (constLenMachine σ hconst i lam)) hprolB
        (bidual (constLenMachine σ hconst i lam)).output) := by
  rw [subProjectedSeq_bidualWordMorphism_eq hq σ hconst i lam hprol hprolB]
  exact isAutomatic_subProjectedSeq hq σ hconst i lam hprol

end BidualSubstitution

section ConcreteExample

/-- Concrete `2`-uniform substitution on `Fin 3` (`0 ↦ 01`, `1 ↦ 20`, `2 ↦ 10`) whose reachable
Moore machine minimizes under biduality to a `2`-state substitution. -/
def threeStateSub : WordMorphism (Fin 3) where
  mapLetter a := if a = 0 then [0, 1] else if a = 1 then [2, 0] else [1, 0]

/-- Definitional unfolding of `threeStateSub`. -/
theorem threeStateSub_def :
    threeStateSub =
      ⟨fun a : Fin 3 ↦ if a = 0 then [0, 1] else if a = 1 then [2, 0] else [1, 0]⟩ := by rfl

/-- Evaluation of `threeStateSub.mapLetter`. -/
@[simp, grind =]
theorem threeStateSub_mapLetter (a : Fin 3) :
    threeStateSub.mapLetter a =
      if a = 0 then [0, 1] else if a = 1 then [2, 0] else [1, 0] := by rfl

/-- Boolean projection `0 ↦ false`, `1, 2 ↦ true` for `threeStateSub`. -/
def threeStateOut (a : Fin 3) : Bool := decide (a ≠ 0)

/-- Definitional unfolding of `threeStateOut`. -/
theorem threeStateOut_def : threeStateOut = fun a : Fin 3 ↦ decide (a ≠ 0) := by rfl

/-- Evaluation of `threeStateOut`. -/
@[simp, grind =]
theorem threeStateOut_apply (a : Fin 3) : threeStateOut a = decide (a ≠ 0) := by rfl

/-- `threeStateSub` has constant length `2`. -/
theorem threeStateSub_constLen (a : Fin 3) : (threeStateSub.mapLetter a).length = 2 := by
  fin_cases a <;> simp

/-- The initial step of the associated machine fixes `0`. -/
theorem threeStateMachine_step_zero :
    (constLenMachine threeStateSub threeStateSub_constLen 0 threeStateOut).step 0 0 = 0 := by simp

/-- `threeStateSub` is prolongable at `0`. -/
theorem threeStateSub_prolongable : threeStateSub.IsProlongable 0 :=
  isProlongable_of_constLen_of_step_zero (by decide) threeStateSub threeStateSub_constLen 0
    threeStateOut threeStateMachine_step_zero

/-- The 3-state machine for `threeStateSub` is reachable and strictly reduces under biduality
from `3` states to `2` states. -/
theorem threeStateMachine_bidual_card_lt :
    let M := constLenMachine threeStateSub threeStateSub_constLen 0 threeStateOut
    IsRightReachable M ∧
      Nat.card (BidualState M) = 2 ∧ Nat.card (BidualState M) < Nat.card (Fin 3) := by
  dsimp only
  let M := constLenMachine threeStateSub threeStateSub_constLen 0 threeStateOut
  have hreach : IsRightReachable M := by
    rw [isRightReachable_def]; intro q; fin_cases q
    · exact ⟨1, by simp [M]⟩
    · exact ⟨FreeMonoid.of 1, by simp [M]⟩
    · exact ⟨FreeMonoid.of 1 * FreeMonoid.of 0, by simp [M]⟩
  have hstep12 : ∀ (u v : Fin 3) (j : Fin 2),
      ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ u = v) →
        ((M.step u j = 1 ∧ M.step v j = 2) ∨
         (M.step u j = 2 ∧ M.step v j = 1) ∨ M.step u j = M.step v j) := by
    intro u v j h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · fin_cases j <;> simp [M]
    · fin_cases j <;> simp [M]
    · exact Or.inr (Or.inr rfl)
  have heval12 : ∀ (l : List (Fin 2)) (u v : Fin 3),
      ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ u = v) →
        ((M.evalFrom u l = 1 ∧ M.evalFrom v l = 2) ∨
         (M.evalFrom u l = 2 ∧ M.evalFrom v l = 1) ∨ M.evalFrom u l = M.evalFrom v l) := by
    intro l; induction l with
    | nil => intro u v h; simpa [DFAO.evalFrom_nil] using h
    | cons j l ih =>
      intro u v h; simpa [DFAO.evalFrom_cons] using ih (M.step u j) (M.step v j) (hstep12 u v j h)
  have h12 : tauMap M 1 = tauMap M 2 := by
    rw [tauMap_eq_iff]; intro w
    have hp := heval12 w.toList 1 2 (Or.inl ⟨rfl, rfl⟩)
    rw [← rightAct_def, ← rightAct_def] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h12_eq
    · simp [M, h1, h2]
    · simp [M, h1, h2]
    · rw [h12_eq]
  let g₀ : BidualState M := (bidual M).start
  let g₁ : BidualState M := (bidual M).step g₀ 1
  have hg₀_val : g₀.val = tauMap M 0 := by
    simpa [g₀, M, rightAct_one] using rightAct_bidual_start_val M 1
  have hg₁_val : g₁.val = tauMap M 1 := by
    simpa [g₁, g₀, M, rightAct_of] using rightAct_bidual_start_val M (FreeMonoid.of 1)
  let toBidual : Bool → BidualState M := fun b ↦ if b then g₁ else g₀
  let ofBidual : BidualState M → Bool := fun g ↦ (bidual M).output g
  have hleft : Function.LeftInverse ofBidual toBidual := by
    intro b; cases b <;> simp [toBidual, ofBidual, bidual_output, hg₀_val, hg₁_val, M]
  have hright : Function.RightInverse ofBidual toBidual := by
    intro g; obtain ⟨a, ha⟩ := tauMap_surjective M g
    have h01 : ∀ c : BidualState M, c.val = tauMap M 0 → toBidual (ofBidual c) = c := fun c hc ↦ by
      have h : c = g₀ := LeftDualState.ext (hc.trans hg₀_val.symm)
      subst h; simp [toBidual, ofBidual, bidual_output, hg₀_val, M]
    have h02 : ∀ c : BidualState M, c.val = tauMap M 1 → toBidual (ofBidual c) = c := fun c hc ↦ by
      have h : c = g₁ := LeftDualState.ext (hc.trans hg₁_val.symm)
      subst h; simp [toBidual, ofBidual, bidual_output, hg₁_val, M]
    fin_cases a
    · exact h01 g ha.symm
    · exact h02 g ha.symm
    · exact h02 g (ha.symm.trans h12.symm)
  have hcard2 : Nat.card (BidualState M) = 2 := by
    rw [← Nat.card_congr (⟨toBidual, ofBidual, hleft, hright⟩ : Bool ≃ BidualState M)]; simp
  exact ⟨hreach, hcard2, by rw [hcard2, Nat.card_fin 3]; decide⟩

/-- Non-vacuity and non-triviality of bidual reduction on `threeStateSub`: the 2-state bidual
substitution generates the exact same non-constant binary sequence as `threeStateSub`. -/
theorem threeStateSub_bidual_eq_nonconstant :
    let M := constLenMachine threeStateSub threeStateSub_constLen 0 threeStateOut
    ∃ hprolB : (bidualWordMorphism M).IsProlongable (bidual M).start,
      subProjectedSeq (bidualWordMorphism M) hprolB (bidual M).output =
        subProjectedSeq threeStateSub threeStateSub_prolongable threeStateOut ∧
      subProjectedSeq threeStateSub threeStateSub_prolongable threeStateOut 0 = false ∧
      subProjectedSeq threeStateSub threeStateSub_prolongable threeStateOut 1 = true := by
  dsimp only
  let M := constLenMachine threeStateSub threeStateSub_constLen 0 threeStateOut
  have hstepM : M.step M.start 0 = M.start := by simp [M]
  have hprolB : (bidualWordMorphism M).IsProlongable (bidual M).start :=
    isProlongable_bidualWordMorphism (by decide) M hstepM
  refine ⟨hprolB,
    subProjectedSeq_bidualWordMorphism_eq (by decide) threeStateSub threeStateSub_constLen 0
      threeStateOut threeStateSub_prolongable hprolB, by simp, ?_⟩
  have h1 : 1 < (threeStateSub.iterWord 0 1).length := by
    rw [length_iterWord_of_constLen threeStateSub threeStateSub_constLen]; decide
  rw [← getElem_iterWord_subProjectedSeq threeStateSub threeStateSub_prolongable threeStateOut
    1 h1]
  simp [WordMorphism.iterWord_one]

end ConcreteExample

end Papers.arxiv_2106_13124
