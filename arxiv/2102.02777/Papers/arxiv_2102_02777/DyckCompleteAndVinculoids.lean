module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.NaturalGrammar
public import Papers.arxiv_2102_02777.RationalRPF

import PaperLib.Analysis.Fourier.Quasiperiodic
import PaperLib.Computability.ContextFree.Closure
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Dyck-Complete Interpretations, Euler Hierarchy, and Vinculoid Theorems

Formalization of Section 4 (`loc:DyckCompleteInterpretations`, `fig:EulerRPF`) of Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), together with the
Section 5.5 Vinculoid results retained from `v1`, unconditionally under standard Lean axioms.

## Main declarations

* `Interpretation.IsDyckComplete`, `rpfNatEvalDyck`, `stdDyckCompleteNatInterp`: Dyck-complete
  interpretations and the standard Dyck-complete natural interpretation `RPF_{ℕ_r}`.
* `rpfNatEqRel`, `rpfNatSetoid`, `rpfNatClass`, `rpfNatClass_zero`, `rpfNatClass_one`,
  `exists_unique_mem_stdMinNatRPFLang_in_rpfNatClass`: evaluation equivalence relation `R_ℕ`,
  classes `T_n` (`S_n` in `v1`, including `T_0 = {ε}` and `T_1 = {(), ()(), ...}`), and unique
  minimal members.
* `rpfRealEvalDyck`, `not_exists_dyckComplete_rat_eval_extending_rpfRealEval`,
  `stdDyckCompleteRealRangeInterp`, `dyckRationalEvalLang`, `stdRatEvalPreimageInterp`:
  impossibility of `ℚ`-codomain for `rpfRealEvalDyck` and canonical range/preimage constructions.
* `stdMinNatRPFLang_ssubset_stdMinIntRPFLang`, `stdMinIntRPFLang_ssubset_stdMinRatRPFLang`,
  `stdQuasiMinRPFLang_ssubset_dyckLanguage`, `standard_rpf_language_hierarchy`: strict hierarchy of
  standard RPF languages refining `fig:EulerRPF`.
* `not_languageRepresents_real`, `vinculoidLang`, `vinculoidCFG`, `conjecture_5_3_vinculoid_cfg`,
  `countable_contextFree_languages`: countable-alphabet impossibility and constructive Vinculoid
  context-free grammar results retained from `v1`.

## Source correspondence & notes

* `RPFs.tex` Section 4 (`def:DyckComplete`–`def:StdDyckCompleteRationalInterpretation`,
  `fig:EulerRPF`, lines 1716–1770), plus Section 5.5 (`loc:VinculoidConjectures`, retained from
  `v1`).
* In `v4`, `def:StdDyckCompleteRationalInterpretation` (`RPFs.tex` L1730) and `fig:EulerRPF`
  (`RPFs.tex` L1745–1769) were updated to target `𝕊` (`RPF_{𝕊_r}`, `RPF_{𝕊_{r_min}}`) and
  classes were renamed `S_n → T_n` (`RPFs.tex` L1738). See `SuperrationalSchanuel.lean` for the
  conditional analysis over `𝕊`.
-/

public section

namespace Papers.arxiv_2102_02777

open scoped Topology Computability

private lemma dyckWord_toList_zero : ((0 : DyckWord) : List DyckStep) = [] := rfl

private lemma dyckWord_toList_add (p q : DyckWord) :
    ((p + q : DyckWord) : List DyckStep) = (p : List DyckStep) ++ (q : List DyckStep) := rfl

private lemma dyckWord_toList_nest (p : DyckWord) :
    (p.nest : List DyckStep) = [DyckStep.U] ++ (p : List DyckStep) ++ [DyckStep.D] := rfl

private def dyckWordOfMem {w : List DyckStep} (hw : w ∈ dyckLanguage) : DyckWord :=
  ⟨w, ((mem_dyckLanguage_iff w).mp hw).2, ((mem_dyckLanguage_iff w).mp hw).1⟩

@[simp]
private lemma dyckWordOfMem_toList {w : List DyckStep} (hw : w ∈ dyckLanguage) :
    (dyckWordOfMem hw).toList = w := rfl

@[simp]
private lemma dyckWordOfMem_of_dyckWord (d : DyckWord) :
    dyckWordOfMem (toList_mem_dyckLanguage d) = d :=
  DyckWord.ext rfl

/-! ### Section 4: Dyck-complete interpretations and equivalence classes `T_n` (`v1`: `S_n`) -/

/-- An interpretation `I` over `DyckStep` is Dyck-complete when its underlying language is
`dyckLanguage`. -/
def Interpretation.IsDyckComplete {S : Type*} (I : Interpretation DyckStep S) : Prop :=
  I.lang = dyckLanguage

theorem interpretation_isDyckComplete_def {S : Type*} (I : Interpretation DyckStep S) :
    I.IsDyckComplete = (I.lang = dyckLanguage) := by rfl

@[simp]
theorem interpretation_isDyckComplete_iff {S : Type*} (I : Interpretation DyckStep S) :
    I.IsDyckComplete ↔ I.lang = dyckLanguage := by rfl

/-- Standard RPF natural evaluation `α_{ℕ_r}` viewed on `{ w : List DyckStep // w ∈ dyckLanguage }`.
-/
noncomputable def rpfNatEvalDyck (w : { w : List DyckStep // w ∈ dyckLanguage }) : ℕ :=
  rpfNatEval (dyckWordOfMem w.2)

theorem rpfNatEvalDyck_def (w : { w : List DyckStep // w ∈ dyckLanguage }) :
    rpfNatEvalDyck w =
      rpfNatEval ⟨w.1, ((mem_dyckLanguage_iff w.1).mp w.2).2,
        ((mem_dyckLanguage_iff w.1).mp w.2).1⟩ := by
  rfl

theorem rpfNatEvalDyck_apply_eq {w : { w : List DyckStep // w ∈ dyckLanguage }}
    {d : DyckWord} (hd : d.toList = w.1) : rpfNatEvalDyck w = rpfNatEval d := by
  rw [rpfNatEvalDyck_def]
  congr 1
  exact (DyckWord.ext hd).symm

@[simp]
theorem rpfNatEvalDyck_apply (d : DyckWord) :
    rpfNatEvalDyck ⟨d.toList, toList_mem_dyckLanguage d⟩ = rpfNatEval d :=
  rpfNatEvalDyck_apply_eq rfl

theorem rpfNatEvalDyck_surjective : Function.Surjective rpfNatEvalDyck := fun n ↦
  ⟨⟨(rpfNatSpellWord n).toList, toList_mem_dyckLanguage _⟩, by
    rw [rpfNatEvalDyck_apply, rpfNatEval_rpfNatSpellWord]⟩

/-- The standard RPF Dyck-complete natural interpretation `RPF_{ℕ_r} = (𝒟, ℕ, α_{ℕ_r})`. -/
noncomputable def stdDyckCompleteNatInterp : Interpretation DyckStep ℕ where
  lang := dyckLanguage
  eval := rpfNatEvalDyck
  surjective := rpfNatEvalDyck_surjective

@[simp]
theorem stdDyckCompleteNatInterp_lang : stdDyckCompleteNatInterp.lang = dyckLanguage := by rfl

@[simp]
theorem stdDyckCompleteNatInterp_eval_apply
    (w : { w : List DyckStep // w ∈ stdDyckCompleteNatInterp.lang }) :
    stdDyckCompleteNatInterp.eval w =
      rpfNatEvalDyck ⟨w.1, stdDyckCompleteNatInterp_lang ▸ w.2⟩ := by rfl

theorem stdDyckCompleteNatInterp_isDyckComplete : stdDyckCompleteNatInterp.IsDyckComplete :=
  (interpretation_isDyckComplete_iff _).mpr rfl

theorem stdDyckCompleteNatInterp_not_isMinimal : ¬ stdDyckCompleteNatInterp.IsMinimal := by
  intro hmin
  rw [Interpretation.isMinimal_iff] at hmin
  let w₁ : { w : List DyckStep // w ∈ stdDyckCompleteNatInterp.lang } :=
    ⟨emptyPair.toList, toList_mem_dyckLanguage _⟩
  let w₂ : { w : List DyckStep // w ∈ stdDyckCompleteNatInterp.lang } :=
    ⟨(contiguousEmptyPairs 2).toList, toList_mem_dyckLanguage _⟩
  have heq : stdDyckCompleteNatInterp.eval w₁ = stdDyckCompleteNatInterp.eval w₂ := by
    simp only [stdDyckCompleteNatInterp_eval_apply, w₁, w₂, rpfNatEvalDyck_apply]
    simp
  have hlen := congrArg (fun x : { w : List DyckStep // w ∈ stdDyckCompleteNatInterp.lang } ↦
    x.1.length) (hmin.1 heq)
  dsimp only [w₁, w₂] at hlen
  rw [emptyPair_toList, length_toList_contiguousEmptyPairs] at hlen
  simp at hlen

theorem stdDyckCompleteNatInterp_isNumeralSystem : stdDyckCompleteNatInterp.IsNumeralSystem :=
  stdDyckCompleteNatInterp.isNumeralSystem_of_charZero

/-- Equivalence relation `R_ℕ` on `𝒟`: `w₁, w₂ ∈ 𝒟` with equal `rpfNatEval`. -/
def rpfNatEqRel (w₁ w₂ : List DyckStep) : Prop :=
  ∃ (h₁ : w₁ ∈ dyckLanguage) (h₂ : w₂ ∈ dyckLanguage),
    rpfNatEvalDyck ⟨w₁, h₁⟩ = rpfNatEvalDyck ⟨w₂, h₂⟩

theorem rpfNatEqRel_def (w₁ w₂ : List DyckStep) :
    rpfNatEqRel w₁ w₂ = (∃ (h₁ : w₁ ∈ dyckLanguage) (h₂ : w₂ ∈ dyckLanguage),
      rpfNatEvalDyck ⟨w₁, h₁⟩ = rpfNatEvalDyck ⟨w₂, h₂⟩) := by rfl

@[simp]
theorem toList_rpfNatEqRel_iff (d₁ d₂ : DyckWord) :
    rpfNatEqRel d₁.toList d₂.toList ↔ rpfNatEval d₁ = rpfNatEval d₂ := by
  rw [rpfNatEqRel_def]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using h,
    fun h ↦ ⟨toList_mem_dyckLanguage d₁, toList_mem_dyckLanguage d₂, by simpa using h⟩⟩

/-- `Setoid` structure on `{ w : List DyckStep // w ∈ dyckLanguage }` induced by `rpfNatEvalDyck`.
-/
noncomputable def rpfNatSetoid : Setoid { w : List DyckStep // w ∈ dyckLanguage } :=
  Setoid.ker rpfNatEvalDyck

@[simp]
theorem rpfNatSetoid_rel_iff (w₁ w₂ : { w : List DyckStep // w ∈ dyckLanguage }) :
    @Setoid.r _ rpfNatSetoid w₁ w₂ ↔ rpfNatEqRel w₁.1 w₂.1 := by
  change rpfNatEvalDyck w₁ = rpfNatEvalDyck w₂ ↔ _
  exact ⟨fun h ↦ ⟨w₁.2, w₂.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- The `n`-th equivalence class `T_n = { w ∈ 𝒟 | α_{ℕ_r}(w) = n }` (`v1`: `S_n`) under `R_ℕ`. -/
def rpfNatClass (n : ℕ) : Set (List DyckStep) :=
  { w : List DyckStep | ∃ hw : w ∈ dyckLanguage, rpfNatEvalDyck ⟨w, hw⟩ = n }

theorem rpfNatClass_def (n : ℕ) :
    rpfNatClass n =
      { w : List DyckStep | ∃ hw : w ∈ dyckLanguage, rpfNatEvalDyck ⟨w, hw⟩ = n } := by rfl

@[simp]
theorem toList_mem_rpfNatClass_iff (d : DyckWord) (n : ℕ) :
    d.toList ∈ rpfNatClass n ↔ rpfNatEval d = n := by
  rw [rpfNatClass_def]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨toList_mem_dyckLanguage d, by simpa using h⟩⟩

/-- Equivalence class `T_0` (`v1`: `S_0`) is the singleton `{ε}`. -/
theorem rpfNatClass_zero : rpfNatClass 0 = ({[]} : Set (List DyckStep)) := by
  ext w
  simp only [rpfNatClass_def, Set.mem_singleton_iff]
  change (∃ hw : w ∈ dyckLanguage, rpfNatEvalDyck ⟨w, hw⟩ = 0) ↔ w = []
  refine ⟨fun ⟨hw, hev⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hd0 : dyckWordOfMem hw ≠ 0 := fun h0 ↦ hne (congrArg DyckWord.toList h0)
    have hpos := rpfNatEval_pos hd0
    rw [rpfNatEvalDyck_apply_eq (dyckWordOfMem_toList hw)] at hev
    omega
  · rintro rfl
    refine ⟨dyckWord_toList_zero ▸ toList_mem_dyckLanguage 0, ?_⟩
    rw [rpfNatEvalDyck_apply_eq dyckWord_toList_zero, rpfNatEval_zero]

/-- Equivalence class `T_1` (`v1`: `S_1`) consists of all nonempty strings of contiguous empty
pairs. -/
theorem rpfNatClass_one :
    rpfNatClass 1 =
      { w : List DyckStep | ∃ k : ℕ, 1 ≤ k ∧ (contiguousEmptyPairs k).toList = w } := by
  ext w
  simp only [rpfNatClass_def]
  change (∃ hw : w ∈ dyckLanguage, rpfNatEvalDyck ⟨w, hw⟩ = 1) ↔
    ∃ k : ℕ, 1 ≤ k ∧ (contiguousEmptyPairs k).toList = w
  refine ⟨fun ⟨hw, hev⟩ ↦ ?_, fun ⟨k, hk, hkw⟩ ↦ ?_⟩
  · have h1 : rpfNatEval (dyckWordOfMem hw) = 1 :=
      (rpfNatEvalDyck_apply_eq (dyckWordOfMem_toList hw)).symm.trans hev
    obtain ⟨k, hk, hdk⟩ := (rpfNatEval_eq_one_iff _).mp h1
    exact ⟨k, hk, (congrArg DyckWord.toList hdk).symm⟩
  · subst hkw
    refine ⟨toList_mem_dyckLanguage _, ?_⟩
    rw [rpfNatEvalDyck_apply, rpfNatEval_contiguousEmptyPairs]
    simp [Nat.ne_of_gt hk]

theorem rpfNatClass_pairwise_rel {n : ℕ} {w₁ w₂ : List DyckStep} (h₁ : w₁ ∈ rpfNatClass n)
    (h₂ : w₂ ∈ rpfNatClass n) : rpfNatEqRel w₁ w₂ := by
  rcases h₁ with ⟨hw₁, he₁⟩
  rcases h₂ with ⟨hw₂, he₂⟩
  exact ⟨hw₁, hw₂, he₁.trans he₂.symm⟩

theorem iUnion_rpfNatClass :
    (⋃ n : ℕ, rpfNatClass n) = { w : List DyckStep | w ∈ dyckLanguage } := by
  ext w
  simp only [Set.mem_iUnion, rpfNatClass_def]
  change (∃ i : ℕ, ∃ hw : w ∈ dyckLanguage, rpfNatEvalDyck ⟨w, hw⟩ = i) ↔ w ∈ dyckLanguage
  exact ⟨fun ⟨_, hw, _⟩ ↦ hw, fun hw ↦ ⟨rpfNatEvalDyck ⟨w, hw⟩, hw, rfl⟩⟩

theorem rpfNatClass_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (rpfNatClass m) (rpfNatClass n) := by
  rw [Set.disjoint_left]
  rintro w ⟨hm, rfl⟩ ⟨hn, heq⟩
  exact hmn heq

/-- Every equivalence class `T_n` (`v1`: `S_n`) contains a unique member of `stdMinNatRPFLang`,
namely `(rpfNatSpell n).1`. -/
theorem exists_unique_mem_stdMinNatRPFLang_in_rpfNatClass (n : ℕ) :
    ∃! w : List DyckStep, w ∈ stdMinNatRPFLang ∧ w ∈ rpfNatClass n := by
  refine ⟨(rpfNatSpellWord n).toList,
    ⟨rpfNatSpellWord_mem_stdMinNatRPFLang n, (toList_mem_rpfNatClass_iff _ n).mpr
      (rpfNatEval_rpfNatSpellWord n)⟩,
    fun w ⟨hw_min, hw_cls⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := (mem_stdMinNatRPFLang_iff w).mp hw_min
  rw [toList_mem_rpfNatClass_iff, rpfNatEval_rpfNatSpellWord] at hw_cls
  rw [hw_cls]

/-- A word `d.toList ∈ T_n` (`v1`: `S_n`) belongs to `stdMinNatRPFLang` iff `d` equals the
spelling of its evaluation `rpfNatSpellWord (rpfNatEval d)`. -/
theorem mem_rpfNatClass_and_stdMinNatRPFLang_iff {n : ℕ} {d : DyckWord}
    (_hd : d.toList ∈ rpfNatClass n) :
    d.toList ∈ stdMinNatRPFLang ↔ d = rpfNatSpellWord (rpfNatEval d) :=
  (eq_rpfNatSpellWord_rpfNatEval_iff_mem_stdMinNatRPFLang d).symm

/-! ### Dyck-complete rational evaluation `α_{ℚ_r}`: disproof & repairs -/

/-- Exact real-valued extension of `α_{ℚ_r}` to `{ w : List DyckStep // w ∈ dyckLanguage }`. -/
noncomputable def rpfRealEvalDyck (w : { w : List DyckStep // w ∈ dyckLanguage }) : ℝ :=
  rpfRealEval (dyckWordOfMem w.2)

theorem rpfRealEvalDyck_def (w : { w : List DyckStep // w ∈ dyckLanguage }) :
    rpfRealEvalDyck w =
      rpfRealEval ⟨w.1, ((mem_dyckLanguage_iff w.1).mp w.2).2,
        ((mem_dyckLanguage_iff w.1).mp w.2).1⟩ := by
  rfl

theorem rpfRealEvalDyck_apply_eq {w : { w : List DyckStep // w ∈ dyckLanguage }}
    {d : DyckWord} (hd : d.toList = w.1) : rpfRealEvalDyck w = rpfRealEval d := by
  rw [rpfRealEvalDyck_def]
  congr 1
  exact (DyckWord.ext hd).symm

@[simp]
theorem rpfRealEvalDyck_apply (d : DyckWord) :
    rpfRealEvalDyck ⟨d.toList, toList_mem_dyckLanguage d⟩ = rpfRealEval d :=
  rpfRealEvalDyck_apply_eq rfl

/-- Refutation of a `ℚ`-valued Dyck-complete interpretation (`v1`
`def:StdDyckCompleteRationalInterpretation`; `v4` `RPFs.tex` L1730 shifted the target to `𝕊`):
no Dyck-complete `ℚ`-valued interpretation can agree with `rpfRealEval` on all `DyckWord`s,
because `ratCounterexampleWord = ((()()))` evaluates to `√2 ∉ ℚ`. -/
theorem not_exists_dyckComplete_rat_eval_extending_rpfRealEval :
    ¬ ∃ I : Interpretation DyckStep ℚ,
      I.IsDyckComplete ∧
        ∀ (d : DyckWord) (hd : d.toList ∈ I.lang), (I.eval ⟨d.toList, hd⟩ : ℝ) = rpfRealEval d := by
  rintro ⟨I, hcomp, heval⟩
  have hcomp' : I.lang = dyckLanguage := (interpretation_isDyckComplete_iff I).mp hcomp
  have hmem : ratCounterexampleWord.toList ∈ I.lang :=
    hcomp'.symm ▸ toList_mem_dyckLanguage ratCounterexampleWord
  exact not_exists_rat_eq_rpfRealEval_ratCounterexampleWord
    ⟨I.eval ⟨ratCounterexampleWord.toList, hmem⟩, (heval ratCounterexampleWord hmem).symm⟩

/-- Standing-hypothesis non-vacuity witness for the rational and Dyck-complete RPF interpretations:
both `stdQuasiMinRPFLang` and `dyckLanguage` contain genuine `DyckWord`s evaluating rationally
(such as `()(()(()))` = `-2/9` on `-2/9` and `()` = `1`) as well as the irrational counterexample
`((()()))` = `√2`, while `stdMinimalRatInterp` and `stdDyckCompleteNatInterp` satisfy all
standing interpretation hypotheses (`IsMinimal`, `IsDyckComplete`, `IsNumeralSystem`). -/
theorem standing_rpf_interpretations_nonvacuous :
    (∃ I : Interpretation DyckStep ℚ,
        I.IsMinimal ∧ I.IsNumeralSystem ∧
          ∀ (d : DyckWord) (hd : d.toList ∈ I.lang),
            (I.eval ⟨d.toList, hd⟩ : ℝ) = rpfRealEval d) ∧
      (∃ I : Interpretation DyckStep ℕ, I.IsDyckComplete ∧ I.IsNumeralSystem) ∧
      (ratCounterexampleWord.toList ∈ stdQuasiMinRPFLang ∧
        ratCounterexampleWord.toList ∈ dyckLanguage) ∧
      (∃ d : DyckWord, d.toList ∈ stdMinRatRPFLang ∧ rpfRealEval d = (-2 / 9 : ℝ)) := by
  refine ⟨⟨stdMinimalRatInterp, stdMinimalRatInterp_isMinimal,
      stdMinimalRatInterp_isNumeralSystem, fun d hd ↦ ?_⟩,
    ⟨stdDyckCompleteNatInterp, stdDyckCompleteNatInterp_isDyckComplete,
      stdDyckCompleteNatInterp_isNumeralSystem⟩,
    ⟨ratCounterexampleWord_mem_stdQuasiMinRPFLang, toList_mem_dyckLanguage _⟩,
    ⟨rpfRatSpellWord (-2 / 9), rpfRatSpellWord_mem_stdMinRatRPFLang _, by simp⟩⟩
  rw [stdMinimalRatInterp_eval_apply]
  exact coe_rpfRatEvalMin_eq_rpfRealEval ⟨d.toList, stdMinimalRatInterp_lang ▸ hd⟩ rfl

/-- Codomain repair of `RPF_{ℚ_r}`: Dyck-complete interpretation onto `Set.range rpfRealEval ⊆ ℝ`.
-/
noncomputable def stdDyckCompleteRealRangeInterp :
    Interpretation DyckStep (Set.range rpfRealEval) where
  lang := dyckLanguage
  eval w := ⟨rpfRealEvalDyck w, ⟨dyckWordOfMem w.2, rfl⟩⟩
  surjective := by
    rintro ⟨y, d, rfl⟩
    exact ⟨⟨d.toList, toList_mem_dyckLanguage d⟩, Subtype.ext (by simp)⟩

theorem stdDyckCompleteRealRangeInterp_isDyckComplete :
    stdDyckCompleteRealRangeInterp.IsDyckComplete :=
  (interpretation_isDyckComplete_iff _).mpr rfl

theorem stdDyckCompleteRealRangeInterp_not_isMinimal :
    ¬ stdDyckCompleteRealRangeInterp.IsMinimal := by
  intro hmin
  rw [Interpretation.isMinimal_iff] at hmin
  let d₁ : DyckWord := (0 : DyckWord).nest.nest
  let d₂ : DyckWord := d₁ + contiguousEmptyPairs 2
  have heq : stdDyckCompleteRealRangeInterp.eval ⟨d₁.toList, toList_mem_dyckLanguage d₁⟩ =
      stdDyckCompleteRealRangeInterp.eval ⟨d₂.toList, toList_mem_dyckLanguage d₂⟩ := by
    apply Subtype.ext
    dsimp [stdDyckCompleteRealRangeInterp]
    rw [rpfRealEvalDyck_apply, rpfRealEvalDyck_apply]
    dsimp only [d₁, d₂]
    rw [rpfRealEval_add_contiguousEmptyPairs DyckWord.nest_ne_zero]
    simp
  have hlen := congrArg (fun x : { w : List DyckStep // w ∈ stdDyckCompleteRealRangeInterp.lang } ↦
    x.1.length) (hmin.1 heq)
  dsimp only [d₁, d₂] at hlen
  rw [← DyckWord.two_mul_semilength_eq_length, ← DyckWord.two_mul_semilength_eq_length] at hlen
  simp at hlen

theorem stdDyckCompleteRealRangeInterp_covers_rationals (q : ℚ) :
    ∃ r : Set.range rpfRealEval, r.1 = (q : ℝ) :=
  ⟨⟨(q : ℝ), rpfRatSpellWord q, rpfRealEval_rpfRatSpellWord q⟩, rfl⟩

/-- Domain repair of `RPF_{ℚ_r}`: the maximal sublanguage of `dyckLanguage` on which `rpfRealEval`
takes rational values. -/
noncomputable def dyckRationalEvalLang : Language DyckStep :=
  { w : List DyckStep | ∃ hw : w ∈ dyckLanguage, ∃ q : ℚ, rpfRealEvalDyck ⟨w, hw⟩ = (q : ℝ) }

theorem dyckRationalEvalLang_def :
    dyckRationalEvalLang =
      { w : List DyckStep | ∃ hw : w ∈ dyckLanguage, ∃ q : ℚ, rpfRealEvalDyck ⟨w, hw⟩ = (q : ℝ) } :=
  by rfl

@[simp]
theorem mem_dyckRationalEvalLang_iff (w : List DyckStep) :
    w ∈ dyckRationalEvalLang ↔
      ∃ hw : w ∈ dyckLanguage, ∃ q : ℚ, rpfRealEvalDyck ⟨w, hw⟩ = (q : ℝ) := by
  rfl

theorem stdMinRatRPFLang_le_dyckRationalEvalLang : stdMinRatRPFLang ≤ dyckRationalEvalLang := by
  intro w hw
  obtain ⟨q, rfl⟩ := (mem_stdMinRatRPFLang_iff w).mp hw
  exact (mem_dyckRationalEvalLang_iff _).mpr ⟨toList_mem_dyckLanguage _, q, by simp⟩

theorem dyckRationalEvalLang_ssubset_dyckLanguage : dyckRationalEvalLang < dyckLanguage := by
  refine lt_of_le_of_ne (fun w hw ↦ ((mem_dyckRationalEvalLang_iff w).mp hw).1) fun heq ↦ ?_
  have hmem : ratCounterexampleWord.toList ∈ dyckRationalEvalLang :=
    heq.symm ▸ toList_mem_dyckLanguage ratCounterexampleWord
  rcases (mem_dyckRationalEvalLang_iff _).mp hmem with ⟨hw, q, hq⟩
  rw [rpfRealEvalDyck_apply] at hq
  exact not_exists_rat_eq_rpfRealEval_ratCounterexampleWord ⟨q, hq⟩

/-- Maximal rational-valued nonminimal interpretation `(dyckRationalEvalLang, ℚ, α_{ℚ_r})`. -/
noncomputable def stdRatEvalPreimageInterp : Interpretation DyckStep ℚ where
  lang := dyckRationalEvalLang
  eval w := Classical.choose ((mem_dyckRationalEvalLang_iff w.1).mp w.2).2
  surjective q := by
    have hmem : (rpfRatSpellWord q).toList ∈ dyckRationalEvalLang :=
      stdMinRatRPFLang_le_dyckRationalEvalLang (rpfRatSpellWord_mem_stdMinRatRPFLang q)
    refine ⟨⟨(rpfRatSpellWord q).toList, hmem⟩, ?_⟩
    have hspec := Classical.choose_spec
      ((mem_dyckRationalEvalLang_iff (rpfRatSpellWord q).toList).mp hmem).2
    refine Rat.cast_injective (α := ℝ) ?_
    exact hspec.symm.trans (by rw [rpfRealEvalDyck_apply, rpfRealEval_rpfRatSpellWord])

@[simp]
theorem stdRatEvalPreimageInterp_lang : stdRatEvalPreimageInterp.lang = dyckRationalEvalLang := by
  rfl

theorem stdRatEvalPreimageInterp_eval_eq (w : { w : List DyckStep // w ∈ dyckRationalEvalLang }) :
    (stdRatEvalPreimageInterp.eval ⟨w.1, stdRatEvalPreimageInterp_lang.symm ▸ w.2⟩ : ℝ) =
      rpfRealEvalDyck ⟨w.1, ((mem_dyckRationalEvalLang_iff w.1).mp w.2).1⟩ :=
  (Classical.choose_spec ((mem_dyckRationalEvalLang_iff w.1).mp w.2).2).symm

theorem stdRatEvalPreimageInterp_not_isDyckComplete :
    ¬ stdRatEvalPreimageInterp.IsDyckComplete := by
  rw [interpretation_isDyckComplete_iff, stdRatEvalPreimageInterp_lang]
  exact dyckRationalEvalLang_ssubset_dyckLanguage.ne

theorem stdRatEvalPreimageInterp_not_isMinimal : ¬ stdRatEvalPreimageInterp.IsMinimal := by
  intro hmin
  rw [Interpretation.isMinimal_iff] at hmin
  let d₁ : DyckWord := (0 : DyckWord).nest.nest
  let d₂ : DyckWord := d₁ + contiguousEmptyPairs 2
  have hd₁_eq : d₁ = rpfRatSpellWord 2 := by
    have h2 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
    rw [h2, rpfRatSpellWord_natCast]
    simpa [d₁] using rpfNatSpellWord_two.symm
  have hd₁_lang : d₁.toList ∈ dyckRationalEvalLang :=
    stdMinRatRPFLang_le_dyckRationalEvalLang (hd₁_eq ▸ rpfRatSpellWord_mem_stdMinRatRPFLang 2)
  have hd₂_lang : d₂.toList ∈ dyckRationalEvalLang :=
    (mem_dyckRationalEvalLang_iff _).mpr ⟨toList_mem_dyckLanguage d₂, 2, by
      rw [rpfRealEvalDyck_apply, rpfRealEval_add_contiguousEmptyPairs DyckWord.nest_ne_zero]
      have hd1r : rpfRealEval ((0 : DyckWord).nest.nest) = (2 : ℝ) := by
        change rpfRealEval d₁ = (2 : ℝ)
        rw [hd₁_eq, rpfRealEval_rpfRatSpellWord]
        norm_num
      rw [hd1r]
      simp⟩
  have hd₁ : d₁.toList ∈ stdRatEvalPreimageInterp.lang := stdRatEvalPreimageInterp_lang ▸ hd₁_lang
  have hd₂ : d₂.toList ∈ stdRatEvalPreimageInterp.lang := stdRatEvalPreimageInterp_lang ▸ hd₂_lang
  have heq : stdRatEvalPreimageInterp.eval ⟨d₁.toList, hd₁⟩ =
      stdRatEvalPreimageInterp.eval ⟨d₂.toList, hd₂⟩ := by
    apply Rat.cast_injective (α := ℝ)
    rw [stdRatEvalPreimageInterp_eval_eq ⟨d₁.toList, hd₁_lang⟩,
      stdRatEvalPreimageInterp_eval_eq ⟨d₂.toList, hd₂_lang⟩,
      rpfRealEvalDyck_apply, rpfRealEvalDyck_apply,
      rpfRealEval_add_contiguousEmptyPairs DyckWord.nest_ne_zero]
    simp
  have hlen := congrArg (fun x : { w : List DyckStep // w ∈ stdRatEvalPreimageInterp.lang } ↦
    x.1.length) (hmin.1 heq)
  dsimp only [d₁, d₂] at hlen
  rw [← DyckWord.two_mul_semilength_eq_length, ← DyckWord.two_mul_semilength_eq_length] at hlen
  simp at hlen

theorem stdRatEvalPreimageInterp_isNumeralSystem : stdRatEvalPreimageInterp.IsNumeralSystem :=
  stdRatEvalPreimageInterp.isNumeralSystem_of_charZero

/-! ### Euler diagram hierarchy (`fig:EulerRPF`) -/

/-- `stdMinNatRPFLang < stdMinIntRPFLang` (witnessed by `()() = γ_{ℚ_r}(-1)`). -/
theorem stdMinNatRPFLang_ssubset_stdMinIntRPFLang : stdMinNatRPFLang < stdMinIntRPFLang := by
  refine lt_of_le_of_ne ?_ fun heq ↦ ?_
  · intro w hw
    obtain ⟨n, rfl⟩ := (mem_stdMinNatRPFLang_iff w).mp hw
    exact (mem_stdMinIntRPFLang_iff _).mpr ⟨(n : ℤ), by simp⟩
  · have hmem : (contiguousEmptyPairs 2).toList ∈ stdMinIntRPFLang :=
      (mem_stdMinIntRPFLang_iff _).mpr ⟨-1, by simp⟩
    rw [← heq] at hmem
    have h0 := (stdInfDegree_eq_zero_iff (contiguousEmptyPairs 2)).mpr hmem
    rw [stdInfDegree_contiguousEmptyPairs] at h0
    omega

/-- `stdMinIntRPFLang < stdMinRatRPFLang` (witnessed by `(()()) = γ_{ℚ_r}(1/2)`). -/
theorem stdMinIntRPFLang_ssubset_stdMinRatRPFLang : stdMinIntRPFLang < stdMinRatRPFLang := by
  refine lt_of_le_of_ne ?_ fun heq ↦ ?_
  · intro w hw
    obtain ⟨z, rfl⟩ := (mem_stdMinIntRPFLang_iff w).mp hw
    exact rpfRatSpellWord_mem_stdMinRatRPFLang (z : ℚ)
  · have hmem : (rpfRatSpellWord (1 / 2 : ℚ)).toList ∈ stdMinRatRPFLang :=
      rpfRatSpellWord_mem_stdMinRatRPFLang (1 / 2)
    rw [← heq] at hmem
    obtain ⟨z, hz⟩ := (mem_stdMinIntRPFLang_iff _).mp hmem
    have hq : (z : ℚ) = 1 / 2 := rpfRatSpellWord_injective (DyckWord.ext hz)
    have hreal := congrArg (fun x : ℚ ↦ (x : ℝ)) hq
    norm_num at hreal
    have hz1 : 2 * z = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = 1)
    omega

/-- `stdQuasiMinRPFLang < dyckLanguage` (witnessed by `()()()`, of inflationary degree `2`). -/
theorem stdQuasiMinRPFLang_ssubset_dyckLanguage : stdQuasiMinRPFLang < dyckLanguage := by
  refine lt_of_le_of_ne (fun _ hw ↦ (mem_stdQuasiMinRPFLang_iff_avoids _).mp hw |>.1) fun heq ↦ ?_
  have hmem : (contiguousEmptyPairs 3).toList ∈ stdQuasiMinRPFLang :=
    heq.symm ▸ toList_mem_dyckLanguage _
  have hle := (toList_mem_stdQuasiMinRPFLang_iff (contiguousEmptyPairs 3)).mp hmem
  rw [stdInfDegree_contiguousEmptyPairs] at hle
  omega

/-- Complete strict language hierarchy refining `fig:EulerRPF`:
`𝒟_{r_min}^{(ℕ)} < 𝒟_{r_min}^{(ℤ)} < 𝒟_{r_min}^{(ℚ)} < 𝒟_{r_qmin} < 𝒟`, together with strict
separations refuting both equalities claimed in `v1` `fig:EulerRPF` (in `v4`,
`fig:EulerRPF` shifted to `𝕊` while retaining `L_{RPF_{𝕊_r}} = 𝒟`, resolved conditionally over
`𝕊` in `SuperrationalSchanuel.lean`). -/
theorem standard_rpf_language_hierarchy :
    stdMinNatRPFLang < stdMinIntRPFLang ∧
      stdMinIntRPFLang < stdMinRatRPFLang ∧
      stdMinRatRPFLang < stdQuasiMinRPFLang ∧
      stdQuasiMinRPFLang < dyckLanguage ∧
      stdMinRatRPFLang ≠ stdQuasiMinRPFLang ∧
      dyckRationalEvalLang ≠ dyckLanguage :=
  ⟨stdMinNatRPFLang_ssubset_stdMinIntRPFLang,
    stdMinIntRPFLang_ssubset_stdMinRatRPFLang,
    stdMinRatRPFLang_ssubset_stdQuasiMinRPFLang,
    stdQuasiMinRPFLang_ssubset_dyckLanguage,
    stdMinRatRPFLang_ssubset_stdQuasiMinRPFLang.ne,
    dyckRationalEvalLang_ssubset_dyckLanguage.ne⟩

/-! ### Section 5.5: The Vinculoid Conjectures -/

/-- Negative answer to `v1` Conjecture 5.2 (`v1` `RPFs.tex` L1475–1477): no formal language over a
countable (in particular finite) alphabet can represent `ℝ` by words of finite length. -/
theorem not_languageRepresents_real {α : Type*} [Countable α] (L : Language α) :
    ¬ LanguageRepresents L ℝ := by
  intro hrep
  rw [languageRepresents_def] at hrep
  obtain ⟨f, hf⟩ := hrep
  have h_cnt : Countable ℝ := @Function.Injective.countable ℝ { w : List α // w ∈ L } _
    (Function.surjInv hf) (Function.injective_surjInv hf)
  exact Cardinal.not_countable_real (@Set.countable_univ ℝ h_cnt)

private def nonemptyWordDFA : DFA DyckStep Bool where
  step _ _ := true
  start := false
  accept := {true}

private lemma nonemptyWordDFA_evalFrom_true (w : List DyckStep) :
    nonemptyWordDFA.evalFrom true w = true := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    rw [DFA.evalFrom_cons]
    exact ih

private lemma nonemptyWordDFA_accepts_eq :
    nonemptyWordDFA.accepts = ({ w : List DyckStep | w ≠ [] } : Language DyckStep) := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  cases w with
  | nil =>
    change false ∈ ({true} : Set Bool) ↔ ([] : List DyckStep) ≠ []
    simp
  | cons a w =>
    rw [DFA.evalFrom_cons]
    change nonemptyWordDFA.evalFrom true w ∈ ({true} : Set Bool) ↔ (a :: w) ≠ []
    rw [nonemptyWordDFA_evalFrom_true]
    simp

private lemma nonemptyWordLang_isRegular :
    Language.IsRegular ({ w : List DyckStep | w ≠ [] } : Language DyckStep) := by
  rw [← nonemptyWordDFA_accepts_eq]
  exact Language.isRegular_iff.{0, 0}.mpr ⟨Bool, inferInstance, nonemptyWordDFA, rfl⟩

/-- Sublanguage of nonempty minimal natural RPF words (`𝒟_{r_min} \ {ε}`). -/
def stdMinNatPosLang : Language DyckStep :=
  stdMinNatRPFLang ⊓ { w : List DyckStep | w ≠ [] }

theorem stdMinNatPosLang_def :
    stdMinNatPosLang = stdMinNatRPFLang ⊓ { w : List DyckStep | w ≠ [] } := by rfl

@[simp]
theorem mem_stdMinNatPosLang_iff (w : List DyckStep) :
    w ∈ stdMinNatPosLang ↔ w ∈ stdMinNatRPFLang ∧ w ≠ [] := by rfl

theorem stdMinNatPosLang_isContextFree : stdMinNatPosLang.IsContextFree :=
  stdMinNatRPFLang_isContextFree.inf_isRegular nonemptyWordLang_isRegular

/-- Positive Vinculoid language generating `{γ_{ℚ_r}(2^a * 3^(-b)) | a ≥ 0, b ≥ 1}`. -/
def vinculoidPosLang : Language DyckStep :=
  ({[DyckStep.U]} : Language DyckStep) * (stdMinNatPosLang + ({[]} : Language DyckStep)) *
    ({[DyckStep.D, DyckStep.U]} : Language DyckStep) * stdMinNatPosLang *
    ({[DyckStep.U, DyckStep.D, DyckStep.D]} : Language DyckStep)

/-- Full Vinculoid language generating `{γ_{ℚ_r}(± 2^a * 3^(-b)) | a ≥ 0, b ≥ 1}`. -/
def vinculoidLang : Language DyckStep :=
  vinculoidPosLang + vinculoidPosLang * ({[DyckStep.U, DyckStep.D]} : Language DyckStep)

theorem vinculoidLang_isContextFree : vinculoidLang.IsContextFree := by
  have hpos : vinculoidPosLang.IsContextFree :=
    ((((Language.isContextFree_singleton [DyckStep.U]).mul
      (stdMinNatPosLang_isContextFree.add (Language.isContextFree_singleton []))).mul
        (Language.isContextFree_singleton [DyckStep.D, DyckStep.U])).mul
          stdMinNatPosLang_isContextFree).mul
            (Language.isContextFree_singleton [DyckStep.U, DyckStep.D, DyckStep.D])
  exact hpos.add (hpos.mul (Language.isContextFree_singleton [DyckStep.U, DyckStep.D]))

private lemma prod_two_three_zpow (a b : ℕ) :
    (∏ i : Fin ([(a : ℤ), -(b : ℤ)] : List ℤ).length,
      (Nat.nth Nat.Prime i.1 : ℚ) ^ ([(a : ℤ), -(b : ℤ)] : List ℤ)[i]) =
      (2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ)) := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := by simp
  change (∏ i : Fin 2, (Nat.nth Nat.Prime i.1 : ℚ) ^ ([(a : ℤ), -(b : ℤ)] : List ℤ)[i.1]) = _
  rw [Fin.prod_univ_two]
  simp [Nat.nth_prime_zero_eq_two, hp1]

private lemma rpfRatSpellWord_two_pow_mul_three_neg_pow (a b : ℕ) (hb : 1 ≤ b) :
    (rpfRatSpellWord ((2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ)))).toList =
      [DyckStep.U] ++ (rpfNatSpellWord a).toList ++ [DyckStep.D, DyckStep.U] ++
        (rpfNatSpellWord b).toList ++ [DyckStep.U, DyckStep.D, DyckStep.D] := by
  have hexp := rpfRatSpellWord_prod_nthPrime (exps := [(a : ℤ), -(b : ℤ)])
    (by simp) (by simp; omega)
  rw [prod_two_three_zpow] at hexp
  have hb_neg : rpfRatSpellWord ((-(b : ℤ) : ℤ) : ℚ) = rpfNatSpellWord b + emptyPair := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact rpfRatSpellWord_neg_natCast (n := b) (by omega)
  have ha_nat : rpfRatSpellWord (((a : ℤ) : ℤ) : ℚ) = rpfNatSpellWord a := by
    rw [Int.cast_natCast, rpfRatSpellWord_natCast]
  rw [hexp, List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, ha_nat, hb_neg]
  rw [dyckWord_toList_add, dyckWord_toList_nest, dyckWord_toList_nest, dyckWord_toList_add,
    emptyPair_toList]
  simp [List.append_assoc]

theorem rpfRatSpellWord_two_pow_mul_three_neg_pow_mem_vinculoidPosLang (a b : ℕ) (hb : 1 ≤ b) :
    (rpfRatSpellWord ((2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ)))).toList ∈ vinculoidPosLang := by
  rw [rpfRatSpellWord_two_pow_mul_three_neg_pow a b hb]
  have ha_mem : (rpfNatSpellWord a).toList ∈ stdMinNatPosLang + ({[]} : Language DyckStep) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · right
      rw [rpfNatSpellWord_zero, dyckWord_toList_zero]
      rfl
    · left
      refine ⟨rpfNatSpellWord_mem_stdMinNatRPFLang a, fun h0 ↦ ?_⟩
      exact absurd (DyckWord.toList_eq_nil.mp h0)
        ((rpfNatSpellWord_eq_zero_iff a).not.mpr ha_pos.ne')
  have hb_mem : (rpfNatSpellWord b).toList ∈ stdMinNatPosLang :=
    ⟨rpfNatSpellWord_mem_stdMinNatRPFLang b, fun h0 ↦
      absurd (DyckWord.toList_eq_nil.mp h0) ((rpfNatSpellWord_eq_zero_iff b).not.mpr (by omega))⟩
  change _ ∈ {[DyckStep.U]} * (stdMinNatPosLang + {[]}) * {[DyckStep.D, DyckStep.U]} *
      stdMinNatPosLang * {[DyckStep.U, DyckStep.D, DyckStep.D]}
  rw [Language.mem_mul]
  refine ⟨[DyckStep.U] ++ (rpfNatSpellWord a).toList ++ [DyckStep.D, DyckStep.U] ++
      (rpfNatSpellWord b).toList, ?_, [DyckStep.U, DyckStep.D, DyckStep.D], rfl, ?_⟩
  · rw [Language.mem_mul]
    refine ⟨[DyckStep.U] ++ (rpfNatSpellWord a).toList ++ [DyckStep.D, DyckStep.U], ?_,
      (rpfNatSpellWord b).toList, hb_mem, ?_⟩
    · rw [Language.mem_mul]
      refine ⟨[DyckStep.U] ++ (rpfNatSpellWord a).toList, ?_, [DyckStep.D, DyckStep.U], rfl, ?_⟩
      · rw [Language.mem_mul]
        exact ⟨[DyckStep.U], rfl, (rpfNatSpellWord a).toList, ha_mem, rfl⟩
      · simp only [List.append_assoc]
    · simp only [List.append_assoc]
  · simp only [List.append_assoc]

theorem rpfRatSpellWord_neg_two_pow_mul_three_neg_pow_mem_vinculoidLang (a b : ℕ) (hb : 1 ≤ b) :
    (rpfRatSpellWord (-((2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ))))).toList ∈ vinculoidLang := by
  set q : ℚ := (2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ))
  have hq_pos : 0 < q := mul_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)
  have hrw : rpfRatSpellWord (-q) = rpfRatSpellWord q + emptyPair := by
    rw [rpfRatSpellWord_of_neg (neg_lt_zero.mpr hq_pos), abs_neg, abs_of_pos hq_pos]
  have hmem : (rpfRatSpellWord (-q)).toList ∈
      vinculoidPosLang * ({[DyckStep.U, DyckStep.D]} : Language DyckStep) := by
    rw [hrw, dyckWord_toList_add, emptyPair_toList, Language.mem_mul]
    exact ⟨(rpfRatSpellWord q).toList,
      rpfRatSpellWord_two_pow_mul_three_neg_pow_mem_vinculoidPosLang a b hb,
      [DyckStep.U, DyckStep.D], rfl, rfl⟩
  exact Or.inr hmem

private lemma mem_vinculoidPosLang_iff (w : List DyckStep) :
    w ∈ vinculoidPosLang ↔
      ∃ a b : ℕ, 1 ≤ b ∧
        w = (rpfRatSpellWord ((2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ)))).toList := by
  refine ⟨fun hw ↦ ?_, fun ⟨a, b, hb, hw⟩ ↦ hw ▸
    rpfRatSpellWord_two_pow_mul_three_neg_pow_mem_vinculoidPosLang a b hb⟩
  change w ∈ {[DyckStep.U]} * (stdMinNatPosLang + {[]}) * {[DyckStep.D, DyckStep.U]} *
      stdMinNatPosLang * {[DyckStep.U, DyckStep.D, DyckStep.D]} at hw
  rcases Language.mem_mul.mp hw with ⟨w₄, hw₄, _, rfl, rfl⟩
  rcases Language.mem_mul.mp hw₄ with ⟨w₃, hw₃, v, hv, rfl⟩
  rcases Language.mem_mul.mp hw₃ with ⟨w₂, hw₂, _, rfl, rfl⟩
  rcases Language.mem_mul.mp hw₂ with ⟨_, rfl, u, hu, rfl⟩
  have ha : ∃ a : ℕ, u = (rpfNatSpellWord a).toList := by
    rcases hu with hu_pos | hu_nil
    · obtain ⟨a, ha⟩ := (mem_stdMinNatRPFLang_iff u).mp hu_pos.1
      exact ⟨a, ha.symm⟩
    · have hu0 : u = [] := hu_nil
      subst hu0
      exact ⟨0, by simp [dyckWord_toList_zero]⟩
  obtain ⟨b, hb_eq⟩ := (mem_stdMinNatRPFLang_iff v).mp hv.1
  have hb_pos : 1 ≤ b := by
    by_contra h0
    obtain rfl : b = 0 := by omega
    rw [rpfNatSpellWord_zero, dyckWord_toList_zero] at hb_eq
    exact hv.2 hb_eq.symm
  rcases ha with ⟨a, rfl⟩
  refine ⟨a, b, hb_pos, ?_⟩
  rw [rpfRatSpellWord_two_pow_mul_three_neg_pow a b hb_pos, ← hb_eq]

theorem vinculoidLang_le_stdMinRatRPFLang : vinculoidLang ≤ stdMinRatRPFLang := by
  intro w hw
  rcases hw with hw_pos | hw_neg
  · obtain ⟨a, b, _, rfl⟩ := (mem_vinculoidPosLang_iff w).mp hw_pos
    exact rpfRatSpellWord_mem_stdMinRatRPFLang _
  · rcases Language.mem_mul.mp hw_neg with ⟨w₀, hw₀, _, rfl, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := (mem_vinculoidPosLang_iff w₀).mp hw₀
    set q : ℚ := (2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ))
    have hq_pos : 0 < q := mul_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)
    have hrw : (rpfRatSpellWord (-q)).toList =
        (rpfRatSpellWord q).toList ++ [DyckStep.U, DyckStep.D] := by
      rw [rpfRatSpellWord_of_neg (neg_lt_zero.mpr hq_pos), abs_neg, abs_of_pos hq_pos,
        dyckWord_toList_add, emptyPair_toList]
    rw [← hrw]
    exact rpfRatSpellWord_mem_stdMinRatRPFLang _

theorem vinculoidLang_le_stdQuasiMinRPFLang : vinculoidLang ≤ stdQuasiMinRPFLang :=
  vinculoidLang_le_stdMinRatRPFLang.trans stdMinRatRPFLang_le_stdQuasiMinRPFLang

/-! ### Density of `{2^a * 3^(-b) | a ≥ 0, b ≥ 1}` in `(0, ∞)` and Conjecture 5.3 -/

private def log23Subgroup : AddSubgroup ℝ where
  carrier := { x : ℝ | ∃ m n : ℤ, (m : ℝ) * Real.log 2 + (n : ℝ) * Real.log 3 = x }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

private lemma log23Subgroup_dense : Dense (log23Subgroup : Set ℝ) := by
  refine AddSubgroup.dense_or_isCyclic log23Subgroup |>.resolve_right fun hcyc ↦ ?_
  rw [AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq] at hcyc
  obtain ⟨g, hg⟩ := hcyc
  have hlog2_mem : Real.log 2 ∈ AddSubgroup.zmultiples g := by
    rw [hg]; exact ⟨1, 0, by simp⟩
  have hlog3_mem : Real.log 3 ∈ AddSubgroup.zmultiples g := by
    rw [hg]; exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hlog2_mem
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hlog3_mem
  have hm_val : (m : ℝ) * g = Real.log 2 := by simpa [zsmul_eq_mul] using hm
  have hn_val : (n : ℝ) * g = Real.log 3 := by simpa [zsmul_eq_mul] using hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hm_val; linarith
  have hn0 : n ≠ 0 := fun h ↦ by subst h; simp at hn_val; linarith
  have hmul : (n : ℝ) * Real.log 2 = (m : ℝ) * Real.log 3 := by
    rw [← hm_val, ← hn_val]; ring
  have habs := congrArg abs hmul
  simp only [abs_mul, abs_of_pos hl2, abs_of_pos hl3] at habs
  have hcast : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z ↦ by
    rcases le_total 0 z with hz | hz
    · have hzn : (z.natAbs : ℤ) = z := by omega
      rw [abs_of_nonneg (by exact_mod_cast hz), ← Int.cast_natCast]
      exact congrArg Int.cast hzn.symm
    · have hzn : (z.natAbs : ℤ) = -z := by omega
      rw [abs_of_nonpos (by exact_mod_cast hz), ← Int.cast_natCast, ← Int.cast_neg]
      exact congrArg Int.cast hzn.symm
  rw [hcast, hcast] at habs
  exact Real.not_exists_pos_nat_mul_log_eq_mul_log Nat.prime_two Nat.prime_three (by norm_num)
    ⟨n.natAbs, m.natAbs, Int.natAbs_pos.mpr hn0, Int.natAbs_pos.mpr hm0, habs⟩

private lemma exists_small_pos_neg_log23 {δ : ℝ} (hδ : 0 < δ) :
    (∃ a₁ b₁ : ℕ, 1 ≤ b₁ ∧ 0 < (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 ∧
      (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 < δ) ∧
    (∃ a₂ b₂ : ℕ, 1 ≤ b₂ ∧ -δ < (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 ∧
      (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 < 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  let δ' : ℝ := min δ (Real.log 2)
  have hδ' : 0 < δ' := lt_min hδ hl2
  obtain ⟨u, hu_Ioo, hu_mem⟩ := log23Subgroup_dense.inter_open_nonempty
    (Set.Ioo 0 δ') isOpen_Ioo ⟨δ' / 2, by linarith, by linarith⟩
  obtain ⟨hu_pos, hu_lt⟩ := hu_Ioo
  obtain ⟨m, n, hmn⟩ := hu_mem
  have hδ'_le : δ' ≤ Real.log 2 := min_le_right _ _
  have hδ'_le2 : δ' ≤ δ := min_le_left _ _
  have hpos_step : ∀ {a₁ b₁ : ℕ}, 1 ≤ b₁ →
      0 < (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 →
      (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 < δ →
      ∃ a₂ b₂ : ℕ, 1 ≤ b₂ ∧ -δ < (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 ∧
        (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 < 0 := by
    intro a₁ b₁ _ hup_pos hup_lt
    let u₀ : ℝ := (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.log 3 / u₀)
    have hK_pos : 0 ≤ (K : ℝ) * u₀ - Real.log 3 := by
      have h1 : Real.log 3 < (K : ℝ) * u₀ := (div_lt_iff₀ hup_pos).mp hK
      linarith
    classical
    have hex : ∃ n : ℕ, 0 ≤ (n : ℝ) * u₀ - Real.log 3 := ⟨K, hK_pos⟩
    let k := Nat.find hex
    have hk_spec : 0 ≤ (k : ℝ) * u₀ - Real.log 3 := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      simp at hk_spec
      linarith
    have hk1_lt : ((k - 1 : ℕ) : ℝ) * u₀ - Real.log 3 < 0 :=
      lt_of_not_ge (Nat.find_min hex (by omega : k - 1 < k))
    have hk1_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hk_pos).symm
    have hlow : -δ < ((k - 1 : ℕ) : ℝ) * u₀ - Real.log 3 := by
      rw [hk1_eq] at hk_spec
      linarith
    refine ⟨(k - 1) * a₁, (k - 1) * b₁ + 1, by omega, ?_, ?_⟩
    · have hrw : (((k - 1) * a₁ : ℕ) : ℝ) * Real.log 2 -
          (((k - 1) * b₁ + 1 : ℕ) : ℝ) * Real.log 3 =
          ((k - 1 : ℕ) : ℝ) * u₀ - Real.log 3 := by
        push_cast; simp only [u₀]; ring
      rwa [hrw]
    · have hrw : (((k - 1) * a₁ : ℕ) : ℝ) * Real.log 2 -
          (((k - 1) * b₁ + 1 : ℕ) : ℝ) * Real.log 3 =
          ((k - 1 : ℕ) : ℝ) * u₀ - Real.log 3 := by
        push_cast; simp only [u₀]; ring
      rwa [hrw]
  have hneg_step : ∀ {a₂ b₂ : ℕ}, 1 ≤ b₂ →
      -δ < (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 →
      (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 < 0 →
      (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 > -Real.log 2 →
      ∃ a₁ b₁ : ℕ, 1 ≤ b₁ ∧ 0 < (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 ∧
        (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 < δ := by
    intro a₂ b₂ hb₂ hum_gt hum_lt hum_gt2
    let u₁ : ℝ := (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.log 2 / (-u₁))
    have hK_le : Real.log 2 + (K : ℝ) * u₁ ≤ 0 := by
      have h1 : Real.log 2 < (K : ℝ) * (-u₁) := (div_lt_iff₀ (by linarith)).mp hK
      linarith
    classical
    have hex : ∃ n : ℕ, Real.log 2 + (n : ℝ) * u₁ ≤ 0 := ⟨K, hK_le⟩
    let k := Nat.find hex
    have hk_spec : Real.log 2 + (k : ℝ) * u₁ ≤ 0 := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      simp at hk_spec
      linarith
    have hk1_gt : 0 < Real.log 2 + ((k - 1 : ℕ) : ℝ) * u₁ :=
      lt_of_not_ge (Nat.find_min hex (by omega : k - 1 < k))
    have hk1_pos : 1 ≤ k - 1 := by
      by_contra h0
      have hk10 : k - 1 = 0 := by omega
      have hke1 : k = 1 := by omega
      rw [hke1] at hk_spec
      simp only [Nat.cast_one, one_mul] at hk_spec
      linarith
    have hk1_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hk_pos).symm
    have hup : Real.log 2 + ((k - 1 : ℕ) : ℝ) * u₁ < δ := by
      rw [hk1_eq] at hk_spec
      linarith
    refine ⟨1 + (k - 1) * a₂, (k - 1) * b₂, Nat.mul_pos hk1_pos hb₂, ?_, ?_⟩
    · have hrw : ((1 + (k - 1) * a₂ : ℕ) : ℝ) * Real.log 2 -
          (((k - 1) * b₂ : ℕ) : ℝ) * Real.log 3 =
          Real.log 2 + ((k - 1 : ℕ) : ℝ) * u₁ := by
        push_cast; simp only [u₁]; ring
      rwa [hrw]
    · have hrw : ((1 + (k - 1) * a₂ : ℕ) : ℝ) * Real.log 2 -
          (((k - 1) * b₂ : ℕ) : ℝ) * Real.log 3 =
          Real.log 2 + ((k - 1 : ℕ) : ℝ) * u₁ := by
        push_cast; simp only [u₁]; ring
      rwa [hrw]
  have hnot_both_nonneg : ¬ (0 ≤ m ∧ 0 ≤ n) := by
    rintro ⟨hm0, hn0⟩
    rcases eq_or_lt_of_le hm0 with rfl | hm_pos
    · rcases eq_or_lt_of_le hn0 with rfl | hn_pos
      · simp at hmn; linarith
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have : Real.log 3 ≤ u := by
          rw [← hmn]
          simp only [Int.cast_zero, zero_mul, zero_add]
          exact le_mul_of_one_le_left hl3.le hn1
        linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hn0' : (0 : ℝ) ≤ (n : ℝ) * Real.log 3 := mul_nonneg (by exact_mod_cast hn0) hl3.le
      have : Real.log 2 ≤ u := by
        rw [← hmn]; nlinarith
      linarith
  have hnot_both_nonpos : ¬ (m ≤ 0 ∧ n ≤ 0) := by
    rintro ⟨hm0, hn0⟩
    have : u ≤ 0 := by
      rw [← hmn]
      have h1 : (m : ℝ) * Real.log 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) hl2.le
      have h2 : (n : ℝ) * Real.log 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn0) hl3.le
      linarith
    linarith
  rcases lt_or_ge 0 m with hm_pos | hm_le
  · have hn_neg : n < 0 := by
      by_contra hge
      exact hnot_both_nonneg ⟨hm_pos.le, by omega⟩
    let a₁ := m.natAbs
    let b₁ := n.natAbs
    have hb₁ : 1 ≤ b₁ := Int.natAbs_pos.mpr hn_neg.ne
    have hm_cast : (a₁ : ℝ) = (m : ℝ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_pos.le]
    have hn_cast : (b₁ : ℝ) = -(n : ℝ) := by
      have hn_eq : (b₁ : ℤ) = -n := by dsimp only [b₁]; omega
      exact_mod_cast hn_eq
    have hval : (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3 = u := by
      rw [hm_cast, hn_cast, ← hmn]; ring
    exact ⟨⟨a₁, b₁, hb₁, by linarith, by linarith⟩,
      hpos_step hb₁ (by linarith) (by linarith)⟩
  · have hn_pos : 0 < n := by
      by_contra hle
      exact hnot_both_nonpos ⟨hm_le, by omega⟩
    have hm_neg : m < 0 := by
      rcases eq_or_lt_of_le hm_le with rfl | hm_lt
      · exfalso; exact hnot_both_nonneg ⟨le_rfl, hn_pos.le⟩
      · exact hm_lt
    let a₂ := m.natAbs
    let b₂ := n.natAbs
    have hb₂ : 1 ≤ b₂ := Int.natAbs_pos.mpr hn_pos.ne'
    have hm_cast : (a₂ : ℝ) = -(m : ℝ) := by
      have hm_eq : (a₂ : ℤ) = -m := by dsimp only [a₂]; omega
      exact_mod_cast hm_eq
    have hn_cast : (b₂ : ℝ) = (n : ℝ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn_pos.le]
    have hval : (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 = -u := by
      rw [hm_cast, hn_cast, ← hmn]; ring
    exact ⟨hneg_step hb₂ (by linarith) (by linarith) (by linarith),
      ⟨a₂, b₂, hb₂, by linarith, by linarith⟩⟩

private lemma exists_nat_sub_log_two_three_near (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℕ, 1 ≤ b ∧ |(a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3 - t| < δ := by
  obtain ⟨⟨a₁, b₁, _, hup_pos, hup_lt⟩, ⟨a₂, b₂, _, hum_gt, hum_lt⟩⟩ :=
    exists_small_pos_neg_log23 hδ
  let y₀ : ℝ := -Real.log 3
  let uPos : ℝ := (a₁ : ℝ) * Real.log 2 - (b₁ : ℝ) * Real.log 3
  let uNeg : ℝ := (a₂ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3
  rcases le_or_gt y₀ t with hy_le | ht_lt
  · obtain ⟨K, hK⟩ := exists_nat_gt ((t - y₀) / uPos)
    have hK_ge : t ≤ y₀ + (K : ℝ) * uPos := by
      have h1 : t - y₀ < (K : ℝ) * uPos := (div_lt_iff₀ hup_pos).mp hK
      linarith
    classical
    have hex : ∃ n : ℕ, t ≤ y₀ + (n : ℝ) * uPos := ⟨K, hK_ge⟩
    let k := Nat.find hex
    have hk_spec : t ≤ y₀ + (k : ℝ) * uPos := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0] at hk_spec
      simp only [Nat.cast_zero, zero_mul, add_zero] at hk_spec
      refine ⟨0, 1, le_rfl, ?_⟩
      have heq : t = y₀ := le_antisymm hk_spec hy_le
      simpa [y₀, heq]
    · have hk1_lt : y₀ + ((k - 1 : ℕ) : ℝ) * uPos < t :=
        lt_of_not_ge (Nat.find_min hex (by omega : k - 1 < k))
      have hk1_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hk_pos).symm
      rw [hk1_eq] at hk_spec
      refine ⟨(k - 1) * a₁, 1 + (k - 1) * b₁, by omega, ?_⟩
      have hrw : (((k - 1) * a₁ : ℕ) : ℝ) * Real.log 2 -
          ((1 + (k - 1) * b₁ : ℕ) : ℝ) * Real.log 3 =
          y₀ + ((k - 1 : ℕ) : ℝ) * uPos := by
        push_cast; simp only [y₀, uPos]; ring
      rw [hrw, abs_lt]
      constructor <;> linarith
  · obtain ⟨K, hK⟩ := exists_nat_gt ((y₀ - t) / (-uNeg))
    have hK_le : y₀ + (K : ℝ) * uNeg ≤ t := by
      have h1 : y₀ - t < (K : ℝ) * (-uNeg) := (div_lt_iff₀ (by linarith)).mp hK
      linarith
    classical
    have hex : ∃ n : ℕ, y₀ + (n : ℝ) * uNeg ≤ t := ⟨K, hK_le⟩
    let k := Nat.find hex
    have hk_spec : y₀ + (k : ℝ) * uNeg ≤ t := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      simp at hk_spec
      linarith
    have hk1_gt : t < y₀ + ((k - 1 : ℕ) : ℝ) * uNeg :=
      lt_of_not_ge (Nat.find_min hex (by omega : k - 1 < k))
    have hk1_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hk_pos).symm
    rw [hk1_eq] at hk_spec
    refine ⟨(k - 1) * a₂, 1 + (k - 1) * b₂, by omega, ?_⟩
    have hrw : (((k - 1) * a₂ : ℕ) : ℝ) * Real.log 2 -
        ((1 + (k - 1) * b₂ : ℕ) : ℝ) * Real.log 3 =
        y₀ + ((k - 1 : ℕ) : ℝ) * uNeg := by
      push_cast; simp only [y₀, uNeg]; ring
    rw [hrw, abs_lt]
    constructor <;> linarith

/-- The set `{2^a * 3^(-b) | a ≥ 0, b ≥ 1}` approximates every positive real number arbitrarily
closely. -/
theorem dense_two_pow_mul_three_neg_pow {y : ℝ} (hy : 0 < y) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ, 1 ≤ b ∧
      |(( (2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ)) : ℚ ) : ℝ) - y| < ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := Real.log y)) ε hε
  obtain ⟨a, b, hb, hab⟩ := exists_nat_sub_log_two_three_near (Real.log y) hδ
  refine ⟨a, b, hb, ?_⟩
  have hexp : Real.exp ((a : ℝ) * Real.log 2 - (b : ℝ) * Real.log 3) =
      (((2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ)) : ℚ) : ℝ) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
    push_cast
    rw [zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hdist := hcont (by simpa [Real.dist_eq] using hab)
  rw [Real.dist_eq, hexp, Real.exp_log hy] at hdist
  exact hdist

/-- Uniform Vinculoid context-free grammar generating `vinculoidLang`. -/
noncomputable def vinculoidCFG : ContextFreeGrammar DyckStep :=
  Classical.choose vinculoidLang_isContextFree

theorem vinculoidCFG_language_eq : vinculoidCFG.language = vinculoidLang :=
  Classical.choose_spec vinculoidLang_isContextFree

theorem vinculoidCFG_language_le_stdMinRatRPFLang :
    vinculoidCFG.language ≤ stdMinRatRPFLang :=
  vinculoidCFG_language_eq ▸ vinculoidLang_le_stdMinRatRPFLang

theorem vinculoidCFG_language_le_stdQuasiMinRPFLang :
    vinculoidCFG.language ≤ stdQuasiMinRPFLang :=
  vinculoidCFG_language_eq ▸ vinculoidLang_le_stdQuasiMinRPFLang

private lemma exists_vinculoid_word_near {x ε : ℝ} (hx : Irrational x) (hε : 0 < ε) :
    ∃ w : { w : List DyckStep // w ∈ dyckLanguage },
      w.1 ∈ vinculoidCFG.language ∧ dist (rpfRealEvalDyck w) x < ε := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · obtain ⟨a, b, hb, hab⟩ := dense_two_pow_mul_three_neg_pow (neg_pos.mpr hneg) hε
    set q : ℚ := (2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ))
    let d := rpfRatSpellWord (-q)
    refine ⟨⟨d.toList, toList_mem_dyckLanguage d⟩, ?_, ?_⟩
    · rw [vinculoidCFG_language_eq]
      exact rpfRatSpellWord_neg_two_pow_mul_three_neg_pow_mem_vinculoidLang a b hb
    · rw [rpfRealEvalDyck_apply, rpfRealEval_rpfRatSpellWord, Real.dist_eq, Rat.cast_neg]
      rw [show -(q : ℝ) - x = -((q : ℝ) - (-x)) by ring, abs_neg]
      exact hab
  · exfalso
    exact hx.ne_rat 0 Rat.cast_zero.symm
  · obtain ⟨a, b, hb, hab⟩ := dense_two_pow_mul_three_neg_pow hpos hε
    set q : ℚ := (2 : ℚ) ^ (a : ℤ) * (3 : ℚ) ^ (-(b : ℤ))
    let d := rpfRatSpellWord q
    refine ⟨⟨d.toList, toList_mem_dyckLanguage d⟩, ?_, ?_⟩
    · rw [vinculoidCFG_language_eq]
      exact Or.inl (rpfRatSpellWord_two_pow_mul_three_neg_pow_mem_vinculoidPosLang a b hb)
    · rw [rpfRealEvalDyck_apply, rpfRealEval_rpfRatSpellWord, Real.dist_eq]
      exact hab

private lemma irrational_rpfRealEvalDyck_ne {x : ℝ} (hx : Irrational x) {w : List DyckStep}
    (hw_vinc : w ∈ vinculoidCFG.language) (hw_dyck : w ∈ dyckLanguage) :
    rpfRealEvalDyck ⟨w, hw_dyck⟩ ≠ x := by
  have hrat : w ∈ stdMinRatRPFLang := vinculoidCFG_language_le_stdMinRatRPFLang hw_vinc
  obtain ⟨q, hq⟩ := (mem_stdMinRatRPFLang_iff w).mp hrat
  rw [rpfRealEvalDyck_apply_eq hq, rpfRealEval_rpfRatSpellWord]
  exact (hx.ne_rat q).symm

private noncomputable def approxSeqStep {x : ℝ} (hx : Irrational x) (n : ℕ)
    (prev : { w : List DyckStep // w ∈ dyckLanguage ∧ w ∈ vinculoidCFG.language }) :
    { w : List DyckStep // w ∈ dyckLanguage ∧ w ∈ vinculoidCFG.language } :=
  let ε : ℝ := min (1 / (n + 2 : ℝ)) (dist (rpfRealEvalDyck ⟨prev.1, prev.2.1⟩) x)
  have hε : 0 < ε := lt_min (by positivity)
    (dist_pos.mpr (irrational_rpfRealEvalDyck_ne hx prev.2.2 prev.2.1))
  let hex := exists_vinculoid_word_near hx hε
  let w := Classical.choose hex
  ⟨w.1, w.2, (Classical.choose_spec hex).1⟩

private lemma approxSeqStep_dist_lt {x : ℝ} (hx : Irrational x) (n : ℕ)
    (prev : { w : List DyckStep // w ∈ dyckLanguage ∧ w ∈ vinculoidCFG.language }) :
    dist (rpfRealEvalDyck ⟨(approxSeqStep hx n prev).1, (approxSeqStep hx n prev).2.1⟩) x <
      min (1 / (n + 2 : ℝ)) (dist (rpfRealEvalDyck ⟨prev.1, prev.2.1⟩) x) := by
  dsimp only [approxSeqStep]
  have hε : 0 < min (1 / (n + 2 : ℝ)) (dist (rpfRealEvalDyck ⟨prev.1, prev.2.1⟩) x) :=
    lt_min (by positivity) (dist_pos.mpr (irrational_rpfRealEvalDyck_ne hx prev.2.2 prev.2.1))
  exact (Classical.choose_spec (exists_vinculoid_word_near hx hε)).2

private noncomputable def approxSeq {x : ℝ} (hx : Irrational x) :
    ℕ → { w : List DyckStep // w ∈ dyckLanguage ∧ w ∈ vinculoidCFG.language }
  | 0 =>
    let hex := exists_vinculoid_word_near hx (by positivity : (0 : ℝ) < 1)
    let w := Classical.choose hex
    ⟨w.1, w.2, (Classical.choose_spec hex).1⟩
  | n + 1 => approxSeqStep hx n (approxSeq hx n)

private lemma approxSeq_dist_lt_inv {x : ℝ} (hx : Irrational x) (n : ℕ) :
    dist (rpfRealEvalDyck ⟨(approxSeq hx n).1, (approxSeq hx n).2.1⟩) x < 1 / (n + 1 : ℝ) := by
  cases n with
  | zero =>
    dsimp only [approxSeq]
    simpa using (Classical.choose_spec
      (exists_vinculoid_word_near hx (by positivity : (0 : ℝ) < 1))).2
  | succ n =>
    have hlt := approxSeqStep_dist_lt hx n (approxSeq hx n)
    have hle : min (1 / (n + 2 : ℝ))
        (dist (rpfRealEvalDyck ⟨(approxSeq hx n).1, (approxSeq hx n).2.1⟩) x) ≤
        1 / (n + 2 : ℝ) := min_le_left _ _
    have hcast : (n + 2 : ℝ) = ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
    rw [← hcast]
    exact lt_of_lt_of_le hlt hle

private lemma approxSeq_dist_strictAnti {x : ℝ} (hx : Irrational x) :
    StrictAnti fun n : ℕ ↦ dist (rpfRealEvalDyck ⟨(approxSeq hx n).1, (approxSeq hx n).2.1⟩) x := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  exact lt_of_lt_of_le (approxSeqStep_dist_lt hx n (approxSeq hx n)) (min_le_right _ _)

/-- Constructive proof of `v1` Conjecture 5.3 (`v1` `cnj:VinculoidAsCfg`): for every irrational
number `x`, there exists a context-free grammar `G` (namely `vinculoidCFG`) generating an
injective infinite sequence `(s_i)` of Dyck rationals whose `rpfRealEval` evaluations converge to
`x`. -/
theorem conjecture_5_3_vinculoid_cfg {x : ℝ} (hx : Irrational x) :
    ∃ (G : ContextFreeGrammar DyckStep) (s : ℕ → { w : List DyckStep // w ∈ dyckLanguage }),
      G.language ≤ stdMinRatRPFLang ∧
      G.language ≤ stdQuasiMinRPFLang ∧
      Function.Injective s ∧
      (∀ i : ℕ, (s i).1 ∈ G.language) ∧
      Filter.Tendsto (fun i : ℕ ↦ rpfRealEvalDyck (s i)) Filter.atTop (𝓝 x) := by
  refine ⟨vinculoidCFG, fun i ↦ ⟨(approxSeq hx i).1, (approxSeq hx i).2.1⟩,
    vinculoidCFG_language_le_stdMinRatRPFLang, vinculoidCFG_language_le_stdQuasiMinRPFLang,
    ?_, fun i ↦ (approxSeq hx i).2.2, ?_⟩
  · intro i j hij
    have heq : rpfRealEvalDyck ⟨(approxSeq hx i).1, (approxSeq hx i).2.1⟩ =
        rpfRealEvalDyck ⟨(approxSeq hx j).1, (approxSeq hx j).2.1⟩ :=
      congrArg rpfRealEvalDyck hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd := (approxSeq_dist_strictAnti hx) hlt
      dsimp only at hd
      rw [heq] at hd
      exact absurd hd (lt_irrefl _)
    · have hd := (approxSeq_dist_strictAnti hx) hgt
      dsimp only at hd
      rw [heq] at hd
      exact absurd hd (lt_irrefl _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun i hi ↦ ?_⟩
    have h1 : dist (rpfRealEvalDyck ⟨(approxSeq hx i).1, (approxSeq hx i).2.1⟩) x <
        1 / (i + 1 : ℝ) := approxSeq_dist_lt_inv hx i
    have h2 : (1 : ℝ) / (i + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1)
    exact lt_trans (lt_of_lt_of_le h1 h2) hN

/-! ### Countability of context-free languages -/

private noncomputable def evalFinCFG {α : Type*}
    (p : Σ n : ℕ, Fin n × List (ContextFreeRule α (Fin n))) : Language α := by
  classical
  exact ({ NT := Fin p.1, initial := p.2.1, rules := p.2.2.toFinset } :
    ContextFreeGrammar α).language

private lemma exists_fin_cfg_language_eq {α : Type*} (g : ContextFreeGrammar α) :
    ∃ p : Σ n : ℕ, Fin n × List (ContextFreeRule α (Fin n)), evalFinCFG p = g.language := by
  classical
  let usedNTs : Finset g.NT := insert g.initial
    (g.rules.biUnion fun r ↦ insert r.input
      (r.output.toFinset.biUnion fun sym ↦ match sym with
        | .terminal _ => ∅
        | .nonterminal N => {N}))
  let n := usedNTs.card
  let e : usedNTs ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe usedNTs)
  have hin : g.initial ∈ usedNTs := Finset.mem_insert_self _ _
  let d0 : Fin n := e ⟨g.initial, hin⟩
  let toFin : g.NT → Fin n := fun N ↦ if h : N ∈ usedNTs then e ⟨N, h⟩ else d0
  let mapSym : Symbol α g.NT → Symbol α (Fin n)
    | .terminal a => .terminal a
    | .nonterminal N => .nonterminal (toFin N)
  let mapRule (r : ContextFreeRule α g.NT) : ContextFreeRule α (Fin n) :=
    ⟨toFin r.input, r.output.map mapSym⟩
  let rsFin : Finset (ContextFreeRule α (Fin n)) := g.rules.image mapRule
  let g' : ContextFreeGrammar α :=
    { NT := Fin n, initial := d0, rules := rsFin }
  have hinit : toFin g.initial = d0 := by
    dsimp only [toFin]
    split_ifs
    rfl
  have htoFin_inj : ∀ {N₁ N₂ : g.NT}, N₁ ∈ usedNTs → N₂ ∈ usedNTs →
      toFin N₁ = toFin N₂ → N₁ = N₂ := fun h₁ h₂ heq ↦ by
    simp only [toFin, h₁, ↓reduceDIte, h₂] at heq
    exact congrArg Subtype.val (e.injective heq)
  have hr_in : ∀ r ∈ g.rules, r.input ∈ usedNTs ∧
      ∀ N, Symbol.nonterminal N ∈ r.output → N ∈ usedNTs := fun r hr ↦ by
    refine ⟨Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩),
      fun N hN ↦ Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨.nonterminal N, List.mem_toFinset.mpr hN,
          Finset.mem_singleton_self _⟩)⟩)⟩
  have hmapSym_map : ∀ (s : List (Symbol α g.NT)) (p' q' : List (Symbol α (Fin n)))
      (k : Fin n), s.map mapSym = p' ++ [.nonterminal k] ++ q' →
      ∃ p q : List (Symbol α g.NT), ∃ N : g.NT,
        s = p ++ [.nonterminal N] ++ q ∧ p.map mapSym = p' ∧ toFin N = k ∧
          q.map mapSym = q' := by
    intro s p' q' k hs
    have hlen : p'.length < s.length := by
      have hl := congrArg List.length hs
      simp at hl; omega
    let p := s.take p'.length
    let Nsym := s[p'.length]
    let q := s.drop (p'.length + 1)
    have hsp : s = p ++ [Nsym] ++ q := by
      simp [p, Nsym, q, List.take_append_getElem]
    have hmap_p : p.map mapSym = p' := by
      have ht := congrArg (List.take p'.length) hs
      rw [← List.map_take, List.append_assoc, List.take_append_of_le_length le_rfl,
        List.take_of_length_le le_rfl] at ht
      exact ht
    have hmap_elem : mapSym Nsym = .nonterminal k := by
      have hg := congrArg (·[p'.length]?) hs
      rw [List.getElem?_map, List.getElem?_eq_getElem hlen, List.append_assoc] at hg
      have hg2 : (p' ++ ([Symbol.nonterminal k] ++ q'))[p'.length]? =
          some (Symbol.nonterminal k) := by
        simp
      rw [hg2] at hg
      exact Option.some.inj (by simpa using hg)
    have hmap_q : q.map mapSym = q' := by
      have hd := congrArg (List.drop (p'.length + 1)) hs
      have hp1 : (p' ++ [Symbol.nonterminal k]).length = p'.length + 1 := by simp
      have hdrop : (p' ++ [Symbol.nonterminal k] ++ q').drop (p'.length + 1) = q' := by
        rw [← hp1, List.drop_left]
      rw [← List.map_drop, hdrop] at hd
      exact hd
    cases hN : Nsym with
    | terminal a => simp [hN, mapSym] at hmap_elem
    | nonterminal N =>
      rw [hN] at hsp hmap_elem
      exact ⟨p, q, N, hsp, hmap_p, Symbol.nonterminal.inj hmap_elem, hmap_q⟩
  have hlang : g'.language = g.language := by
    refine Language.ext fun w ↦ ?_
    simp only [ContextFreeGrammar.mem_language_iff]
    refine ⟨fun hd' ↦ ?_, fun hd ↦ ?_⟩
    · suffices ∀ s' : List (Symbol α (Fin n)), g'.Derives [.nonterminal d0] s' →
          ∃ s : List (Symbol α g.NT), (∀ N, .nonterminal N ∈ s → N ∈ usedNTs) ∧
            s.map mapSym = s' ∧ g.Derives [.nonterminal g.initial] s by
        obtain ⟨s, _, hs_map, hs_der⟩ := this _ hd'
        have hs_eq : s = w.map Symbol.terminal := by
          refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
          · have hl := congrArg List.length hs_map; simp only [List.length_map] at hl ⊢; exact hl
          · have hget := congrArg (·[i]?) hs_map
            have hiw : i < w.length := by simpa using hi2
            rw [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_map,
              List.getElem?_eq_getElem hiw] at hget
            have helem := Option.some.inj (by simpa using hget)
            cases hs_i : s[i] with
            | terminal a => simp [hs_i, mapSym] at helem; simp [helem]
            | nonterminal N => simp [hs_i, mapSym] at helem
        exact hs_eq ▸ hs_der
      intro s' hs'
      induction hs' with
      | refl =>
        exact ⟨[.nonterminal g.initial], fun N hN ↦ by
          simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hN; exact hN ▸ hin,
          by simp [mapSym, hinit], .refl _⟩
      | @tail b' c' _ hbc ih =>
        rcases ih with ⟨s, hs_used, rfl, hs_der⟩
        rcases hbc with ⟨r', hr', hrew'⟩
        rcases Finset.mem_image.mp hr' with ⟨r, hr_mem, rfl⟩
        rcases hrew'.exists_parts with ⟨p', q', hsp', rfl⟩
        obtain ⟨p, q, N, hsp, rfl, hN_eq, rfl⟩ := hmapSym_map s p' q' (toFin r.input) hsp'
        have hN_used : N ∈ usedNTs := hs_used N (by simp [hsp])
        have hN_eq_in : N = r.input := htoFin_inj hN_used (hr_in r hr_mem).1 hN_eq
        subst hN_eq_in
        refine ⟨p ++ r.output ++ q, fun M hM ↦ ?_, ?_, hs_der.trans_produces ⟨r, hr_mem, ?_⟩⟩
        · simp only [List.mem_append] at hM
          rcases hM with (hMp | hMo) | hMq
          · exact hs_used M (by simp [hsp, hMp])
          · exact (hr_in r hr_mem).2 M hMo
          · exact hs_used M (by simp [hsp, hMq])
        · simp [mapRule, List.map_append]
        · rw [hsp]; exact ContextFreeRule.rewrites_of_exists_parts r p q
    · suffices ∀ s : List (Symbol α g.NT), g.Derives [.nonterminal g.initial] s →
          g'.Derives [.nonterminal d0] (s.map mapSym) by
        have h1 := this _ hd
        have hmap_w : (w.map Symbol.terminal).map mapSym = w.map Symbol.terminal := by
          simp [List.map_map, Function.comp_def, mapSym]
        rwa [hmap_w] at h1
      intro s hs
      induction hs with
      | refl => simp only [List.map_cons, List.map_nil, mapSym, hinit]; exact .refl _
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨r, hrmem, hrew⟩
        rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
        refine ih.trans_produces ⟨mapRule r, Finset.mem_image_of_mem mapRule hrmem, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, mapSym]
        exact ContextFreeRule.rewrites_of_exists_parts (mapRule r) (p.map mapSym) (q.map mapSym)
  refine ⟨⟨n, d0, rsFin.toList⟩, ?_⟩
  rw [← hlang]
  unfold evalFinCFG
  congr 2
  exact Finset.ext fun r ↦ by simp

private lemma countable_list_of {γ : Type*} [Countable γ] : Countable (List γ) :=
  inferInstance

private lemma countable_prod_of {α β : Type*} [Countable α] [Countable β] :
    Countable (α × β) :=
  inferInstance

private lemma countable_sigma_of {ι : Type*} {π : ι → Type*} [Countable ι]
    [∀ i, Countable (π i)] : Countable (Σ i, π i) :=
  inferInstance

private lemma countable_symbol {α β : Type*} [Countable α] [Countable β] :
    Countable (Symbol α β) := by
  refine Countable.of_equiv (α ⊕ β)
    { toFun := fun x ↦ match x with | .inl a => .terminal a | .inr b => .nonterminal b
      invFun := fun s ↦ match s with | .terminal a => .inl a | .nonterminal b => .inr b
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

private lemma countable_contextFreeRule {α β : Type*} [Countable α] [Countable β] :
    Countable (ContextFreeRule α β) := by
  have hsym : Countable (Symbol α β) := countable_symbol
  have hlist : Countable (List (Symbol α β)) := @countable_list_of _ hsym
  have hprod : Countable (β × List (Symbol α β)) := @countable_prod_of _ _ inferInstance hlist
  exact @Countable.of_equiv (ContextFreeRule α β) (β × List (Symbol α β)) hprod
    { toFun := fun ⟨i, o⟩ ↦ ⟨i, o⟩
      invFun := fun r ↦ ⟨r.input, r.output⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma countable_dyckStep : Countable DyckStep :=
  Countable.of_equiv Bool
    { toFun := fun b ↦ if b then .U else .D
      invFun := fun s ↦ match s with | .U => true | .D => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Over any countable alphabet `α`, the collection of context-free languages is countable. -/
theorem countable_contextFree_languages {α : Type*} [Countable α] :
    Set.Countable { L : Language α | L.IsContextFree } := by
  have hc_list : ∀ n : ℕ, Countable (List (ContextFreeRule α (Fin n))) := fun n ↦
    @countable_list_of _ (@countable_contextFreeRule α (Fin n) _ _)
  have hc_prod : ∀ n : ℕ, Countable (Fin n × List (ContextFreeRule α (Fin n))) := fun n ↦
    @countable_prod_of _ _ inferInstance (hc_list n)
  have hc_tuple : Countable (Σ n : ℕ, Fin n × List (ContextFreeRule α (Fin n))) :=
    @countable_sigma_of ℕ (fun n ↦ Fin n × List (ContextFreeRule α (Fin n))) _ hc_prod
  have hsub : { L : Language α | L.IsContextFree } ⊆ Set.range (evalFinCFG (α := α)) := by
    rintro L ⟨g, rfl⟩
    exact exists_fin_cfg_language_eq g
  exact (@Set.countable_range _ _ hc_tuple (evalFinCFG (α := α))).mono hsub

/-- No injective map assigns a distinct context-free language to each irrational number (so the
uniform CFG `vinculoidCFG` or shared grammars are essential in Conjecture 5.3). -/
theorem not_exists_injective_irrational_to_contextFree_language :
    ¬ ∃ f : { x : ℝ // Irrational x } → { L : Language DyckStep // L.IsContextFree },
      Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcnt : Countable { L : Language DyckStep // L.IsContextFree } :=
    (@countable_contextFree_languages DyckStep countable_dyckStep).to_subtype
  have hIrr : Countable { x : ℝ // Irrational x } := @Function.Injective.countable _ _ hcnt f hf
  have hIrrSet : ({ x : ℝ | Irrational x } : Set ℝ).Countable := hIrr
  have hRatSet : ({ x : ℝ | ¬ Irrational x } : Set ℝ).Countable := by
    have heq : { x : ℝ | ¬ Irrational x } = Set.range ((↑) : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [heq]
    exact Set.countable_range _
  have huniv : (Set.univ : Set ℝ).Countable := by
    have heq : (Set.univ : Set ℝ) = { x : ℝ | Irrational x } ∪ { x : ℝ | ¬ Irrational x } := by
      ext x; simp [em]
    rw [heq]
    exact hIrrSet.union hRatSet
  exact Cardinal.not_countable_real huniv

end Papers.arxiv_2102_02777
