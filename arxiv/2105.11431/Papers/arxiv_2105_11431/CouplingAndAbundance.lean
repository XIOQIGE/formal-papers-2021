module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.RGAProcess
public import Papers.arxiv_2105_11431.BinomialSafeAbsorber
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Basic

/-!
# Uniform Coupling Between Algorithm 1 and Binomial Subsets, and Abundance of Absorbers

Formalization of the uniform-$[0, 1]$ coupling between the random greedy toroidal $n$-queens
algorithm (`rgaMeasure n T`) and the binomial random subset $R(p)$ (`setBer(Set.univ, p)`),
Claim `clm:tR contained in QT`, and Lemma `lem:an abundance of absorbers` from Luria and Simkin
(`arXiv:2105.11431v2`, Section 4).

## Source correspondence

* `torus.tex`:
  - Section `` (`torus.tex:520-524`): i.i.d. uniform-$[0, 1]$ weight space
    `uniformBoardMeasure`, binomial subset `binomialSub` / `binomialSubFinset`, and coupled
    greedy trajectory `coupledRGATraj`.
  - Claim `` (`torus.tex:526-534`):
    `nonThreatenedSet_subset_rgaBoard_of_card_le`, `clm_tR_contained_in_QT`.
  - Lemma `` (`torus.tex:380-382, 536`):
    `lem_an_abundance_of_absorbers_exp`, `lem_an_abundance_of_absorbers`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators unitInterval

/-! ### Uniform-[0, 1] Product Measure and Binomial Marginals -/

private noncomputable abbrev unifIccMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbUnifIccMeasure : IsProbabilityMeasure unifIccMeasure := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- The i.i.d. uniform-$[0, 1]$ product probability measure on weight assignments
$w : [n]^2 \to \mathbb{R}$ (`torus.tex:520`). -/
noncomputable def uniformBoardMeasure (n : ℕ) : Measure (Board n → ℝ) :=
  Measure.pi fun _ : Board n => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `uniformBoardMeasure`. -/
theorem uniformBoardMeasure_def (n : ℕ) :
    uniformBoardMeasure n =
      Measure.pi fun _ : Board n => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `uniformBoardMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUniformBoardMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformBoardMeasure n) := by
  rw [uniformBoardMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- The threshold subset $R(q) = \{x \in [n]^2 : w(x) < q\}$ induced by weights `w`
(`torus.tex:520`). -/
def binomialSub {n : ℕ} (q : ℝ) (w : Board n → ℝ) : Set (Board n) :=
  {x : Board n | w x < q}

/-- Definitional unfolding of `binomialSub`. -/
theorem binomialSub_def {n : ℕ} (q : ℝ) (w : Board n → ℝ) :
    binomialSub q w = {x : Board n | w x < q} := by rfl

@[simp, grind =]
theorem mem_binomialSub_iff {n : ℕ} {q : ℝ} {w : Board n → ℝ} {x : Board n} :
    x ∈ binomialSub q w ↔ w x < q := Iff.rfl

/-- Finset version of `binomialSub q w`. -/
noncomputable def binomialSubFinset {n : ℕ} (q : ℝ) (w : Board n → ℝ) : Finset (Board n) := by
  classical exact (binomialSub q w).toFinset

/-- Definitional unfolding of `binomialSubFinset`. -/
theorem binomialSubFinset_def {n : ℕ} (q : ℝ) (w : Board n → ℝ) :
    binomialSubFinset q w = (by classical exact (binomialSub q w).toFinset) := by
  rfl

@[simp, grind =]
theorem mem_binomialSubFinset_iff {n : ℕ} {q : ℝ} {w : Board n → ℝ} {x : Board n} :
    x ∈ binomialSubFinset q w ↔ w x < q := by
  classical simp [binomialSubFinset_def]

private theorem unifIccMeasure_Iio (p : unitInterval) :
    unifIccMeasure (Set.Iio (p : ℝ)) = ENNReal.ofReal (p : ℝ) := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have hEq : Set.Iio (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (p : ℝ) := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans p.2.2⟩⟩
  rw [hEq, Real.volume_Ico, sub_zero]

private theorem unifIccMeasure_Ici (p : unitInterval) :
    unifIccMeasure (Set.Ici (p : ℝ)) = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [Measure.restrict_apply measurableSet_Ici]
  have hEq : Set.Ici (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (p : ℝ) 1 := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, p.2.1.trans h1, h2⟩⟩
  rw [hEq, Real.volume_Icc]

private theorem measurable_decide_lt (q : ℝ) : Measurable (fun r : ℝ => decide (r < q)) := by
  classical
  intro s _
  have hpre : (fun r : ℝ => decide (r < q)) ⁻¹' s =
      (if true ∈ s then Set.Iio q else ∅) ∪ (if false ∈ s then Set.Ici q else ∅) := by
    ext r; by_cases hr : r < q
    · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [hr, ht, hf, not_le.mpr hr]
    · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [hr, ht, hf, le_of_not_gt hr]
  rw [hpre]
  have h1 : MeasurableSet (if true ∈ s then Set.Iio q else ∅) := by
    split_ifs <;> simp [measurableSet_Iio]
  have h2 : MeasurableSet (if false ∈ s then Set.Ici q else ∅) := by
    split_ifs <;> simp [measurableSet_Ici]
  exact h1.union h2

private theorem map_decide_lt_unifIcc (p : unitInterval) :
    unifIccMeasure.map (fun r : ℝ => decide (r < (p : ℝ))) = bernoulliMeasure true false p := by
  have hm := measurable_decide_lt (p : ℝ)
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply hm (MeasurableSet.singleton b)]
  cases b with
  | true =>
    have hpre : (fun r : ℝ => decide (r < (p : ℝ))) ⁻¹' {true} = Set.Iio (p : ℝ) := by
      ext r; simp
    rw [hpre, unifIccMeasure_Iio,
      bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton true) rfl (by simp),
      ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
  | false =>
    have hpre : (fun r : ℝ => decide (r < (p : ℝ))) ⁻¹' {false} = Set.Ici (p : ℝ) := by
      ext r; simp [not_lt]
    rw [hpre, unifIccMeasure_Ici,
      bernoulliMeasure_apply_of_notMem_of_mem p (MeasurableSet.singleton false) (by simp) rfl,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl

private theorem measurable_binomialSub {n : ℕ} (q : ℝ) : Measurable (binomialSub (n := n) q) := by
  have hfac : binomialSub (n := n) q =
      (fun b : Board n → Bool => {x | b x = true}) ∘ (fun w x => decide (w x < q)) := by
    funext w; ext x; simp [binomialSub_def]
  rw [hfac]
  exact Measurable.of_discrete.comp
    (Measurable.of_eval fun x => (measurable_decide_lt q).comp (measurable_pi_apply x))

/-- Under `uniformBoardMeasure n`, the threshold set `binomialSub (p : ℝ)` has the binomial
random subset law `setBer(Set.univ, p)` (`torus.tex:520`). -/
theorem map_binomialSub_uniformBoardMeasure (n : ℕ) (p : unitInterval) :
    (uniformBoardMeasure n).map (binomialSub (p : ℝ)) =
      setBer((Set.univ : Set (Board n)), p) := by
  have hfac : binomialSub (n := n) (p : ℝ) =
      (fun b : Board n → Bool => {x | b x = true}) ∘ (fun w x => decide (w x < (p : ℝ))) := by
    funext w; ext x; simp [binomialSub_def]
  have hm1 : Measurable (fun w : Board n → ℝ => fun x : Board n => decide (w x < (p : ℝ))) :=
    Measurable.of_eval fun x => (measurable_decide_lt (p : ℝ)).comp (measurable_pi_apply x)
  rw [hfac, ← Measure.map_map Measurable.of_discrete hm1, uniformBoardMeasure_def,
    Measure.pi_map_pi (fun _ => (measurable_decide_lt (p : ℝ)).aemeasurable)]
  simp_rw [map_decide_lt_unifIcc p]
  exact map_setOf_bernoulliMeasure_pi p

private theorem uniformBoardMeasure_eq_coord_zero {n : ℕ} {x y : Board n} (hxy : x ≠ y) :
    uniformBoardMeasure n {w : Board n → ℝ | w x = w y} = 0 := by
  have hind : IndepFun (fun w : Board n → ℝ => w x) (fun w : Board n → ℝ => w y)
      (uniformBoardMeasure n) := by
    rw [uniformBoardMeasure_def]
    exact (iIndepFun_pi (fun _ => aemeasurable_id)).indepFun hxy
  have hmap : (uniformBoardMeasure n).map (fun w : Board n → ℝ => (w x, w y)) =
      unifIccMeasure.prod unifIccMeasure := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply x).aemeasurable
      (measurable_pi_apply y).aemeasurable] at hind
    rw [hind, uniformBoardMeasure_def,
      (measurePreserving_eval (fun _ : Board n => unifIccMeasure) x).map_eq,
      (measurePreserving_eval (fun _ : Board n => unifIccMeasure) y).map_eq]
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {w : Board n → ℝ | w x = w y} =
      (fun w : Board n → ℝ => (w x, w y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply x).prodMk (measurable_pi_apply y)) hdiag,
    hmap, Measure.prod_apply hdiag]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)).mpr ?_
  refine Filter.Eventually.of_forall fun a => ?_
  change unifIccMeasure (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
  have hset : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by ext b; simp [eq_comm]
  rw [hset]
  exact le_antisymm ((Measure.restrict_le_self {a}).trans (by simp)) bot_le

/-- Almost surely under `uniformBoardMeasure n`, all $n^2$ weights are pairwise distinct. -/
theorem ae_injective_uniformBoardMeasure (n : ℕ) :
    ∀ᵐ w ∂(uniformBoardMeasure n), Function.Injective w := by
  rw [ae_iff]
  have hsub : {w : Board n → ℝ | ¬Function.Injective w} ⊆
      ⋃ x : Board n, ⋃ y : Board n, ⋃ (_ : x ≠ y), {w : Board n → ℝ | w x = w y} := by
    intro w hw; simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hw
    rcases hw with ⟨x, y, hEq, hne⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hne, hEq⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun x => measure_iUnion_null fun y => measure_iUnion_null fun hxy => ?_
  exact uniformBoardMeasure_eq_coord_zero hxy

/-! ### Coupled Greedy Trajectory and Permutation Equivalence -/

private noncomputable def boardRank (n : ℕ) : Board n ≃ Fin (Fintype.card (Board n)) :=
  Fintype.equivFin (Board n)

private noncomputable def argminFinset {α β : Type*} [LinearOrder β] (A : Finset α)
    (hA : A.Nonempty) (f : α → β) : α :=
  Classical.choose (A.exists_min_image f hA)

private theorem argminFinset_mem {α β : Type*} [LinearOrder β] {A : Finset α}
    (hA : A.Nonempty) (f : α → β) : argminFinset A hA f ∈ A :=
  (Classical.choose_spec (A.exists_min_image f hA)).1

private theorem argminFinset_le {α β : Type*} [LinearOrder β] {A : Finset α}
    (hA : A.Nonempty) (f : α → β) {y : α} (hy : y ∈ A) :
    f (argminFinset A hA f) ≤ f y :=
  (Classical.choose_spec (A.exists_min_image f hA)).2 y hy

private theorem argminFinset_eq_of_lt {α β : Type*} [LinearOrder β] {A : Finset α}
    (hA : A.Nonempty) (f : α → β) {x : α} (hx : x ∈ A)
    (hlt : ∀ y ∈ A, y ≠ x → f x < f y) : argminFinset A hA f = x := by
  by_contra hne
  exact absurd (argminFinset_le hA f hx) (not_le.mpr (hlt _ (argminFinset_mem hA f) hne))

private theorem argminFinset_eq_of_order_iff {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {A : Finset α} (hA : A.Nonempty) {f : α → β} {g : α → γ}
    (hg : Function.Injective g) (hiff : ∀ x ∈ A, ∀ y ∈ A, g x < g y → f x < f y) :
    argminFinset A hA f = argminFinset A hA g := by
  refine argminFinset_eq_of_lt hA f (argminFinset_mem hA g) fun y hy hne => hiff _
    (argminFinset_mem hA g) y hy ?_
  exact lt_of_le_of_ne (argminFinset_le hA g hy) (fun h => hne (hg h.symm))

private theorem option_argmin_congr_set {α β : Type*} [LinearOrder β] {A B : Finset α}
    (hAB : A = B) (f : α → β) :
    (if hA : A.Nonempty then some (argminFinset A hA f) else none) =
    (if hB : B.Nonempty then some (argminFinset B hB f) else none) := by
  subst hAB; rfl

/-- The coupled greedy trajectory $\tilde{Q}(0), \dots, \tilde{Q}(T)$ defined from weights
$w : [n]^2 \to \mathbb{R}$ by picking the minimum-weight available square at each step
(breaking ties by `boardRank`) (`torus.tex:522`). -/
noncomputable def coupledRGATraj (n : ℕ) : ∀ T : ℕ, (Board n → ℝ) → RGATraj n T
  | 0, _ => Fin.elim0
  | T + 1, w =>
    let pref := coupledRGATraj n T w
    let A := rgaAvail pref T
    Fin.snoc pref (if hA : A.Nonempty then
      some (argminFinset A hA fun x => toLex (w x, boardRank n x)) else none)

/-- The permutation-driven greedy trajectory picking the available square minimizing
`boardRank n (π x)` at each step. -/
noncomputable def permRGATraj (n : ℕ) : ∀ T : ℕ, Equiv.Perm (Board n) → RGATraj n T
  | 0, _ => Fin.elim0
  | T + 1, π =>
    let pref := permRGATraj n T π
    let A := rgaAvail pref T
    Fin.snoc pref (if hA : A.Nonempty then
      some (argminFinset A hA fun x => boardRank n (π x)) else none)

private theorem rgaAvail_snoc_eq {n T : ℕ} (pref : RGATraj n T) (x : Option (Board n))
    {s : ℕ} (hs : s ≤ T) : rgaAvail (Fin.snoc pref x) s = rgaAvail pref s := by
  simp only [rgaAvail_def]; congr 1; ext q; simp only [mem_rgaBoard_iff]
  refine ⟨fun ⟨i, hi, hiq⟩ => ⟨⟨i.1, lt_of_lt_of_le hi hs⟩, hi, ?_⟩,
    fun ⟨i, hi, hiq⟩ => ⟨Fin.castSucc i, hi, by simpa [Fin.snoc_castSucc] using hiq⟩⟩
  have hcast : i = Fin.castSucc ⟨i.1, lt_of_lt_of_le hi hs⟩ := Fin.ext rfl
  rwa [hcast, Fin.snoc_castSucc] at hiq

private theorem coupledRGATraj_apply {n T : ℕ} (w : Board n → ℝ) (i : Fin T) :
    coupledRGATraj n T w i =
      if hA : (rgaAvail (coupledRGATraj n T w) i.1).Nonempty then
        some (argminFinset _ hA fun x => toLex (w x, boardRank n x))
      else none := by
  induction T with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [coupledRGATraj, Fin.snoc_last, Fin.val_last]
      exact option_argmin_congr_set (rgaAvail_snoc_eq _ _ le_rfl).symm _
    · simp only [coupledRGATraj, Fin.snoc_castSucc, Fin.val_castSucc]
      exact (ih j).trans (option_argmin_congr_set (rgaAvail_snoc_eq _ _ j.isLt.le).symm _)

/-- Every coupled greedy trajectory is a valid Algorithm 1 trajectory. -/
theorem isValidRGATraj_coupledRGATraj (n T : ℕ) (w : Board n → ℝ) :
    IsValidRGATraj (coupledRGATraj n T w) := by
  rw [isValidRGATraj_def]
  intro i
  rw [coupledRGATraj_apply]
  by_cases hA : (rgaAvail (coupledRGATraj n T w) i.1).Nonempty
  · exact Or.inl ⟨hA, _, argminFinset_mem hA (fun x => toLex (w x, boardRank n x)), by simp [hA]⟩
  · exact Or.inr ⟨Finset.not_nonempty_iff_eq_empty.mp hA, by simp [hA]⟩

private def permCone (n : ℕ) (π : Equiv.Perm (Board n)) : Set (Board n → ℝ) :=
  {w : Board n → ℝ | ∀ x y : Board n, boardRank n (π x) < boardRank n (π y) → w x < w y}

private theorem measurableSet_permCone (n : ℕ) (π : Equiv.Perm (Board n)) :
    MeasurableSet (permCone n π) := by
  have hEq : permCone n π =
      ⋂ x : Board n, ⋂ y : Board n,
        ⋂ (_ : boardRank n (π x) < boardRank n (π y)), {w : Board n → ℝ | w x < w y} := by
    ext w; simp [permCone]
  rw [hEq]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply x) (measurable_pi_apply y)

private theorem injective_of_mem_permCone {n : ℕ} {π : Equiv.Perm (Board n)} {w : Board n → ℝ}
    (hw : w ∈ permCone n π) : Function.Injective w := by
  intro x y hxy
  by_contra hne
  have hne' : boardRank n (π x) ≠ boardRank n (π y) :=
    fun h => hne (π.injective ((boardRank n).injective h))
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact absurd hxy (hw x y hlt).ne
  · exact absurd hxy.symm (hw y x hgt).ne

private theorem pairwiseDisjoint_permCone (n : ℕ) :
    Pairwise fun π₁ π₂ => Disjoint (permCone n π₁) (permCone n π₂) := by
  intro π₁ π₂ hne
  rw [Set.disjoint_left]
  intro w hw1 hw2
  apply hne
  let e : Equiv.Perm (Fin (Fintype.card (Board n))) :=
    (boardRank n).symm.trans (π₁.symm.trans (π₂.trans (boardRank n)))
  have hmono : StrictMono e := by
    intro a b hab
    have hlt1 : boardRank n (π₁ (π₁.symm ((boardRank n).symm a))) <
        boardRank n (π₁ (π₁.symm ((boardRank n).symm b))) := by simpa using hab
    have hwlt := hw1 _ _ hlt1
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with hEq | hgt
    · exact hab.ne (e.injective hEq.symm)
    · exact lt_asymm hwlt (hw2 _ _ (by simpa [e] using hgt))
  have hid : ∀ i : Fin (Fintype.card (Board n)), e i = i := by
    intro i
    have h1 : i ≤ e i := hmono.id_le i
    have hmono_symm : StrictMono e.symm := by
      intro a b hab
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with hEq | hgt
      · exact hab.ne (e.symm.injective hEq.symm)
      · exact lt_asymm hab (by simpa using hmono hgt)
    have h2 : e i ≤ i := by simpa using hmono_symm.id_le (e i)
    exact le_antisymm h2 h1
  refine Equiv.ext fun x => ?_
  have hx := hid (boardRank n (π₁ x))
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply] at hx
  exact ((boardRank n).injective hx).symm

private noncomputable def rankOf {n : ℕ} (w : Board n → ℝ) (x : Board n) : ℕ :=
  (Finset.univ.filter fun y : Board n => w y < w x).card

private theorem rankOf_lt_card {n : ℕ} (w : Board n → ℝ) (x : Board n) :
    rankOf w x < Fintype.card (Board n) := by
  have hss : (Finset.univ.filter fun y : Board n => w y < w x) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun h => by
      have hx : x ∈ Finset.univ.filter (fun y : Board n => w y < w x) := by
        rw [h]; exact Finset.mem_univ x
      simp at hx
  exact (Finset.card_lt_card hss).trans_eq Finset.card_univ

private theorem rankOf_strictMono {n : ℕ} {w : Board n → ℝ} {x y : Board n} (hxy : w x < w y) :
    rankOf w x < rankOf w y := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hxy
  · have hx : x ∈ Finset.univ.filter (fun z : Board n => w z < w y) := by simp [hxy]
    have hx' := h hx
    simp at hx'

private theorem iUnion_permCone (n : ℕ) :
    (⋃ π : Equiv.Perm (Board n), permCone n π) = {w : Board n → ℝ | Function.Injective w} := by
  ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨π, hπ⟩ => injective_of_mem_permCone hπ, fun hw => ?_⟩
  let f : Board n → Fin (Fintype.card (Board n)) := fun x => ⟨rankOf w x, rankOf_lt_card w x⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hw h)) with hlt | hgt
    · exact (rankOf_strictMono hlt).ne (congrArg Fin.val hxy)
    · exact (rankOf_strictMono hgt).ne (congrArg Fin.val hxy).symm
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by simp⟩
  let π : Equiv.Perm (Board n) := (Equiv.ofBijective f hf_bij).trans (boardRank n).symm
  refine ⟨π, fun x y hlt => ?_⟩
  have hrank : rankOf w x < rankOf w y := by simpa [π, f] using hlt
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with hEq | hgt
  · have := hw hEq; subst this; exact lt_irrefl _ hrank
  · exact lt_asymm hrank (rankOf_strictMono hgt)

private theorem uniformBoardMeasure_permCone (n : ℕ) (π : Equiv.Perm (Board n)) :
    uniformBoardMeasure n (permCone n π) =
      (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹ := by
  have hconst : ∀ τ : Equiv.Perm (Board n),
      uniformBoardMeasure n (permCone n τ) = uniformBoardMeasure n (permCone n 1) := by
    intro τ
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Board n => ℝ) τ)
        (uniformBoardMeasure n) (uniformBoardMeasure n) := by
      rw [uniformBoardMeasure_def]
      exact measurePreserving_piCongrLeft (fun _ : Board n => unifIccMeasure) τ
    have happ : ∀ (w : Board n → ℝ) (u : Board n),
        MeasurableEquiv.piCongrLeft (fun _ : Board n => ℝ) τ w u = w (τ.symm u) := fun w u => by
      have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Board n => ℝ) τ w (τ.symm u)
      simpa [MeasurableEquiv.coe_piCongrLeft] using h
    have hpre : MeasurableEquiv.piCongrLeft (fun _ : Board n => ℝ) τ ⁻¹' permCone n 1 =
        permCone n τ := by
      ext w
      simp only [Set.mem_preimage, permCone, Set.mem_ofPred_eq, Equiv.Perm.one_apply, happ]
      constructor
      · intro h x y hlt
        simpa using h (τ x) (τ y) hlt
      · intro h u v hlt
        exact h (τ.symm u) (τ.symm v) (by simpa using hlt)
    rw [← hpre, hmp.measure_preimage (measurableSet_permCone n 1).nullMeasurableSet]
  have hunion : uniformBoardMeasure n (⋃ τ : Equiv.Perm (Board n), permCone n τ) = 1 := by
    rw [iUnion_permCone]
    have hc : uniformBoardMeasure n {w : Board n → ℝ | Function.Injective w}ᶜ = 0 :=
      ae_iff.mp (ae_injective_uniformBoardMeasure n)
    have hmeas : MeasurableSet {w : Board n → ℝ | Function.Injective w} := by
      rw [← iUnion_permCone]
      exact MeasurableSet.iUnion (measurableSet_permCone n)
    have hsum := measure_add_measure_compl hmeas (μ := uniformBoardMeasure n)
    rw [hc, add_zero, measure_univ] at hsum
    exact hsum
  have hsum : ∑ τ : Equiv.Perm (Board n), uniformBoardMeasure n (permCone n τ) = 1 := by
    calc ∑ τ : Equiv.Perm (Board n), uniformBoardMeasure n (permCone n τ)
        = ∑' τ : Equiv.Perm (Board n), uniformBoardMeasure n (permCone n τ) := (tsum_fintype _).symm
      _ = uniformBoardMeasure n (⋃ τ : Equiv.Perm (Board n), permCone n τ) :=
          (measure_iUnion (pairwiseDisjoint_permCone n) (measurableSet_permCone n)).symm
      _ = 1 := hunion
  simp_rw [hconst] at hsum
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [hconst π]
  have hcard_ne : (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard_top : (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc uniformBoardMeasure n (permCone n 1)
      = (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞) *
            uniformBoardMeasure n (permCone n 1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne hcard_top, one_mul]
    _ = (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

private theorem coupledRGATraj_eq_permRGATraj_of_mem_permCone {n T : ℕ}
    {π : Equiv.Perm (Board n)} {w : Board n → ℝ} (hw : w ∈ permCone n π) :
    coupledRGATraj n T w = permRGATraj n T π := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [coupledRGATraj, permRGATraj, ih]
    by_cases hA : (rgaAvail (permRGATraj n t π) t).Nonempty
    · simp only [hA, ↓reduceDIte]
      congr 2
      exact argminFinset_eq_of_order_iff hA (fun x y h => π.injective ((boardRank n).injective h))
        fun x _ y _ hlt => Prod.Lex.left _ _ (hw x y hlt)
    · simp [hA]

private theorem permRGATraj_init {n T : ℕ} (π : Equiv.Perm (Board n)) :
    Fin.init (permRGATraj n (T + 1) π) = permRGATraj n T π :=
  Fin.init_snoc _ _

private theorem permRGATraj_swap_eq {n t : ℕ} {π : Equiv.Perm (Board n)} {a b : Board n}
    (ha : a ∈ rgaAvail (permRGATraj n t π) t) (hb : b ∈ rgaAvail (permRGATraj n t π) t) :
    permRGATraj n t (π * Equiv.swap a b) = permRGATraj n t π := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hsub : rgaAvail (permRGATraj n (s + 1) π) (s + 1) ⊆ rgaAvail (permRGATraj n s π) s := by
      have h1 : rgaAvail (permRGATraj n (s + 1) π) (s + 1) ⊆
          rgaAvail (permRGATraj n (s + 1) π) s := by
        simp only [rgaAvail_def]
        exact availablePositions_antitone (rgaBoard_mono _ (Nat.le_succ s))
      have h2 : rgaAvail (permRGATraj n (s + 1) π) s = rgaAvail (permRGATraj n s π) s := by
        have := Fin.snoc_init_self (permRGATraj n (s + 1) π)
        rw [permRGATraj_init] at this
        rw [← this, rgaAvail_snoc_eq _ _ le_rfl]
      exact h2 ▸ h1
    have ih' := ih (hsub ha) (hsub hb)
    simp only [permRGATraj, ih']
    by_cases hA : (rgaAvail (permRGATraj n s π) s).Nonempty
    · simp only [hA, ↓reduceDIte]
      set q := argminFinset (rgaAvail (permRGATraj n s π) s) hA (fun x => boardRank n (π x))
      have hq_board : q ∈ rgaBoard (permRGATraj n (s + 1) π) (s + 1) := by
        rw [rgaBoard_succ _ (Nat.lt_succ_self s), Finset.mem_union]
        right
        have hlast : permRGATraj n (s + 1) π ⟨s, Nat.lt_succ_self s⟩ = some q := by
          change permRGATraj n (s + 1) π (Fin.last s) = some q
          simp [permRGATraj, hA, q]
        simp [hlast]
      have hqa : a ≠ q := fun h =>
        Finset.disjoint_left.mp (disjoint_availablePositions _) (rgaAvail_def _ _ ▸ ha)
          (h ▸ hq_board)
      have hqb : b ≠ q := fun h =>
        Finset.disjoint_left.mp (disjoint_availablePositions _) (rgaAvail_def _ _ ▸ hb)
          (h ▸ hq_board)
      have hswap_q : Equiv.swap a b q = q := Equiv.swap_apply_of_ne_of_ne hqa.symm hqb.symm
      congr 2
      refine argminFinset_eq_of_lt hA _ (argminFinset_mem hA _) fun y hy hne => ?_
      have hswap_mem : Equiv.swap a b y ∈ rgaAvail (permRGATraj n s π) s := by
        by_cases hya : y = a
        · subst hya; simp [hsub hb]
        · by_cases hyb : y = b
          · subst hyb; simp [hsub ha]
          · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
      have hswap_ne : Equiv.swap a b y ≠ q := fun h =>
        hne ((Equiv.swap a b).injective (h.trans hswap_q.symm))
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hswap_q]
      exact lt_of_le_of_ne (argminFinset_le hA (fun x => boardRank n (π x)) hswap_mem) fun h =>
        hswap_ne (π.injective ((boardRank n).injective h.symm))
    · simp [hA]

private theorem card_filter_permRGATraj_eq_rgaPMF (n T : ℕ) (ω : RGATraj n T) :
    ((Finset.univ.filter fun π : Equiv.Perm (Board n) => permRGATraj n T π = ω).card : ℝ≥0∞) *
        (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹ =
      rgaPMF n T ω := by
  classical
  induction T with
  | zero =>
    obtain rfl : ω = Fin.elim0 := funext fun i => i.elim0
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Board n) =>
        permRGATraj n 0 π = Fin.elim0) = Finset.univ := by
      ext π; simp [permRGATraj]
    rw [hfilt, Finset.card_univ, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), rgaPMF_apply_eq_prod]
    have hv : IsValidRGATraj (Fin.elim0 : RGATraj n 0) :=
      (isValidRGATraj_def _).mpr fun i => i.elim0
    simp [hv]
  | succ t ih =>
    let pref : RGATraj n t := Fin.init ω
    let x : Option (Board n) := ω (Fin.last t)
    have hω : Fin.snoc pref x = ω := Fin.snoc_init_self ω
    let A : Finset (Board n) := rgaAvail pref t
    have hval_iff : IsValidRGATraj ω ↔ IsValidRGATraj pref ∧
        ((A.Nonempty ∧ ∃ q ∈ A, x = some q) ∨ (A = ∅ ∧ x = none)) := by
      rw [← hω, isValidRGATraj_def, isValidRGATraj_def, Fin.forall_fin_succ']
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun s => by simpa [rgaAvail_snoc_eq pref x s.isLt.le] using h1 s,
          by simpa [A, rgaAvail_snoc_eq pref x le_rfl] using h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun s => by simpa [rgaAvail_snoc_eq pref x s.isLt.le] using h1 s,
          by simpa [A, rgaAvail_snoc_eq pref x le_rfl] using h2⟩⟩
    have hprod_eq :
        (∏ s : Fin (t + 1), if (rgaAvail ω s.val).Nonempty then
            ((rgaAvail ω s.val).card : ℝ≥0∞)⁻¹ else 1) =
        (∏ s : Fin t, if (rgaAvail pref s.val).Nonempty then
            ((rgaAvail pref s.val).card : ℝ≥0∞)⁻¹ else 1) *
          (if A.Nonempty then (A.card : ℝ≥0∞)⁻¹ else 1) := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · exact Finset.prod_congr rfl fun s _ => by
          rw [Fin.val_castSucc, ← hω, rgaAvail_snoc_eq pref x s.isLt.le]
      · rw [Fin.val_last, ← hω, rgaAvail_snoc_eq pref x le_rfl]
    let Fpref := Finset.univ.filter fun π : Equiv.Perm (Board n) => permRGATraj n t π = pref
    let Fω := Finset.univ.filter fun π : Equiv.Perm (Board n) => permRGATraj n (t + 1) π = ω
    by_cases hA : A.Nonempty
    · cases hx : x with
      | none =>
        have hF : Fω = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro π hπ
          simp only [Fω, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          have hinit : permRGATraj n t π = pref := by rw [← permRGATraj_init π, hπ]
          have hlast := congrFun hπ (Fin.last t)
          simp only [permRGATraj, hinit, Fin.snoc_last] at hlast
          have hA' : (rgaAvail pref t).Nonempty := hA
          simp only [hA', ↓reduceDIte] at hlast
          exact absurd hlast (by simp [x, hx])
        have hnv : ¬IsValidRGATraj ω := by rw [hval_iff, hx]; simp [hA.ne_empty]
        rw [show (Finset.univ.filter fun π => permRGATraj n (t + 1) π = ω) = Fω from rfl, hF,
          rgaPMF_apply_eq_prod]
        simp [hnv]
      | some q =>
        by_cases hq : q ∈ A
        · let Fa (a : Board n) : Finset (Equiv.Perm (Board n)) :=
            Finset.univ.filter fun π => permRGATraj n (t + 1) π = Fin.snoc pref (some a)
          have hswap_map : ∀ {a b : Board n}, a ∈ A → b ∈ A →
              ∀ π ∈ Fa a, π * Equiv.swap a b ∈ Fa b := by
            intro a b ha hb π hπ
            simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
            have hinit : permRGATraj n t π = pref := by
              have := congrArg Fin.init hπ
              rwa [permRGATraj_init, Fin.init_snoc] at this
            have ha' : a ∈ rgaAvail (permRGATraj n t π) t := by rwa [hinit]
            have hb' : b ∈ rgaAvail (permRGATraj n t π) t := by rwa [hinit]
            have hsw := permRGATraj_swap_eq ha' hb'
            have hlast := congrFun hπ (Fin.last t)
            have hA' : (rgaAvail pref t).Nonempty := hA
            simp only [permRGATraj, hinit, Fin.snoc_last, hA', ↓reduceDIte,
              Option.some.injEq] at hlast
            simp only [permRGATraj, hsw, hinit, hA', ↓reduceDIte]
            congr 2
            refine argminFinset_eq_of_lt hA' _ hb fun y hy hne => ?_
            have hsw_mem : Equiv.swap a b y ∈ A := by
              by_cases hya : y = a
              · subst hya; simp [hb]
              · by_cases hyb : y = b
                · subst hyb; simp [ha]
                · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
            have hsw_ne : Equiv.swap a b y ≠ a := fun h =>
              hne ((Equiv.swap a b).injective (h.trans (Equiv.swap_apply_right a b).symm))
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
            have hle := argminFinset_le hA' (fun z => boardRank n (π z)) hsw_mem
            rw [hlast] at hle
            exact lt_of_le_of_ne hle fun h => hsw_ne (π.injective ((boardRank n).injective h.symm))
          have hFa_eq : ∀ a ∈ A, ∀ b ∈ A, (Fa a).card = (Fa b).card := by
            intro a ha b hb
            refine Finset.card_bij (fun π _ => π * Equiv.swap a b)
              (fun π hπ => hswap_map ha hb π hπ)
              (fun _ _ _ _ hEq => mul_right_cancel hEq)
              (fun π hπ => ⟨π * Equiv.swap a b,
                by rw [Equiv.swap_comm]; exact hswap_map hb ha π hπ, by simp [mul_assoc]⟩)
          have hpart : Fpref = A.biUnion Fa := by
            ext π; simp only [Fpref, Fa, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion]
            constructor
            · intro hinit
              have hA' : (rgaAvail pref t).Nonempty := hA
              refine ⟨argminFinset A hA' (fun z => boardRank n (π z)), argminFinset_mem hA' _, ?_⟩
              simp only [permRGATraj, hinit, hA', ↓reduceDIte]; rfl
            · rintro ⟨a, _, hπ⟩
              have := congrArg Fin.init hπ
              rwa [permRGATraj_init, Fin.init_snoc] at this
          have hdisj : Set.PairwiseDisjoint (A : Set (Board n)) Fa := by
            intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro π haπ hbπ
            simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and] at haπ hbπ
            have := congrFun (haπ.symm.trans hbπ) (Fin.last t)
            simp only [Fin.snoc_last, Option.some.injEq] at this
            exact hab this
          have hcard_pref : Fpref.card = A.card * (Fa q).card := by
            rw [hpart, Finset.card_biUnion hdisj,
              Finset.sum_congr rfl fun a ha => hFa_eq a ha q hq,
              Finset.sum_const, smul_eq_mul]
          have hFω_eq : Fω = Fa q := by simp only [Fω, Fa, ← hω, hx]
          have hA_ne : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
          have hA_top : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hlhs : ((Fω.card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹) =
              rgaPMF n t pref * (A.card : ℝ≥0∞)⁻¹ := by
            rw [← ih pref, hFω_eq]
            have hcast : (Fpref.card : ℝ≥0∞) = (A.card : ℝ≥0∞) * ((Fa q).card : ℝ≥0∞) := by
              exact_mod_cast hcard_pref
            change ((Fa q).card : ℝ≥0∞) * _ = (Fpref.card : ℝ≥0∞) * _ * _
            rw [hcast]
            calc ((Fa q).card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹
                = ((A.card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹) *
                    (((Fa q).card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹) := by
                  rw [ENNReal.mul_inv_cancel hA_ne hA_top, one_mul]
              _ = (A.card : ℝ≥0∞) * ((Fa q).card : ℝ≥0∞) *
                    (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹ * (A.card : ℝ≥0∞)⁻¹ := by
                  ring
          rw [show (Finset.univ.filter fun π => permRGATraj n (t + 1) π = ω) = Fω from rfl,
            hlhs, rgaPMF_apply_eq_prod, rgaPMF_apply_eq_prod, hprod_eq]
          by_cases hvp : IsValidRGATraj pref
          · have hvω : IsValidRGATraj ω := hval_iff.mpr ⟨hvp, Or.inl ⟨hA, q, hq, hx⟩⟩
            simp [hvp, hvω, hA]
          · have hnv : ¬IsValidRGATraj ω := fun h => hvp (hval_iff.mp h).1
            simp [hvp, hnv]
        · have hF : Fω = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro π hπ
            simp only [Fω, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
            have hinit : permRGATraj n t π = pref := by rw [← permRGATraj_init π, hπ]
            have hlast := congrFun hπ (Fin.last t)
            have hA' : (rgaAvail pref t).Nonempty := hA
            simp only [permRGATraj, hinit, Fin.snoc_last, hA', ↓reduceDIte] at hlast
            change some _ = x at hlast
            rw [hx, Option.some.injEq] at hlast
            exact hq (hlast ▸ argminFinset_mem hA' _)
          have hnv : ¬IsValidRGATraj ω := by rw [hval_iff, hx]; simp [hA.ne_empty, hq]
          rw [show (Finset.univ.filter fun π => permRGATraj n (t + 1) π = ω) = Fω from rfl, hF,
            rgaPMF_apply_eq_prod]
          simp [hnv]
    · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hA' : ¬(rgaAvail pref t).Nonempty := hA
      cases hx : x with
      | none =>
        have hF : Fω = Fpref := by
          ext π; simp only [Fω, Fpref, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => by rw [← permRGATraj_init π, h], fun hinit => ?_⟩
          rw [← hω, hx]; simp only [permRGATraj, hinit, hA', ↓reduceDIte]
        rw [show (Finset.univ.filter fun π => permRGATraj n (t + 1) π = ω) = Fω from rfl, hF,
          show (Fpref.card : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Board n)) : ℝ≥0∞)⁻¹ =
            rgaPMF n t pref from ih pref,
          rgaPMF_apply_eq_prod, rgaPMF_apply_eq_prod, hprod_eq]
        by_cases hvp : IsValidRGATraj pref
        · have hvω : IsValidRGATraj ω := hval_iff.mpr ⟨hvp, Or.inr ⟨hAe, hx⟩⟩
          simp [hvp, hvω, hA]
        · have hnv : ¬IsValidRGATraj ω := fun h => hvp (hval_iff.mp h).1
          simp [hvp, hnv]
      | some q =>
        have hF : Fω = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro π hπ
          simp only [Fω, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          have hinit : permRGATraj n t π = pref := by rw [← permRGATraj_init π, hπ]
          have hlast := congrFun hπ (Fin.last t)
          simp only [permRGATraj, hinit, Fin.snoc_last, hA', ↓reduceDIte] at hlast
          exact absurd hlast (by simp [x, hx])
        have hnv : ¬IsValidRGATraj ω := by rw [hval_iff, hx]; simp [hA]
        rw [show (Finset.univ.filter fun π => permRGATraj n (t + 1) π = ω) = Fω from rfl, hF,
          rgaPMF_apply_eq_prod]
        simp [hnv]

private theorem aemeasurable_coupledRGATraj (n T : ℕ) :
    AEMeasurable (coupledRGATraj n T) (uniformBoardMeasure n) := by
  classical
  have _ := discreteMeasurableSpace_rgaTraj n T
  let g : (Board n → ℝ) → RGATraj n T := fun w =>
    if h : ∃ π : Equiv.Perm (Board n), w ∈ permCone n π then
      permRGATraj n T (Classical.choose h)
    else coupledRGATraj n T 0
  have hg_meas : Measurable g := by
    intro s _
    have hpre : g ⁻¹' s =
        (⋃ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Board n) => permRGATraj n T π ∈ s),
          permCone n π) ∪
        (if coupledRGATraj n T 0 ∈ s then (⋃ π : Equiv.Perm (Board n), permCone n π)ᶜ else ∅) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hex : ∃ π : Equiv.Perm (Board n), w ∈ permCone n π
      · rcases hex with ⟨π₀, hπ₀⟩
        have hex0 : ∃ π : Equiv.Perm (Board n), w ∈ permCone n π := ⟨π₀, hπ₀⟩
        have hch : Classical.choose hex0 = π₀ := by
          by_contra hne
          exact Set.disjoint_left.mp (pairwiseDisjoint_permCone n hne)
            (Classical.choose_spec hex0) hπ₀
        simp only [g, hex0, ↓reduceDIte, hch]
        constructor
        · intro hs; exact Or.inl ⟨π₀, hs, hπ₀⟩
        · rintro (⟨π₁, hπ₁s, hπ₁⟩ | hnot)
          · have hEq : π₁ = π₀ := by
              by_contra hne
              exact Set.disjoint_left.mp (pairwiseDisjoint_permCone n hne) hπ₁ hπ₀
            exact hEq ▸ hπ₁s
          · split_ifs at hnot
            · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hnot
              exact absurd hπ₀ (hnot π₀)
            · exact False.elim hnot
      · simp only [g, hex, ↓reduceDIte]
        constructor
        · intro hs
          refine Or.inr ?_
          simp only [hs, ↓reduceIte, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
          exact fun π hπ => hex ⟨π, hπ⟩
        · rintro (⟨π, _, hπ⟩ | hnot)
          · exact absurd ⟨π, hπ⟩ hex
          · by_cases hs : coupledRGATraj n T 0 ∈ s
            · exact hs
            · simp [hs] at hnot
    rw [hpre]
    refine (MeasurableSet.iUnion fun π => MeasurableSet.iUnion fun _ =>
      measurableSet_permCone n π).union ?_
    split_ifs
    · exact (MeasurableSet.iUnion (measurableSet_permCone n)).compl
    · exact MeasurableSet.empty
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [ae_injective_uniformBoardMeasure n] with w hw
  have hex : ∃ π : Equiv.Perm (Board n), w ∈ permCone n π := by
    rw [← Set.mem_iUnion, iUnion_permCone]; exact hw
  simp only [g, hex, ↓reduceDIte]
  exact coupledRGATraj_eq_permRGATraj_of_mem_permCone (Classical.choose_spec hex)

/-- The coupled greedy trajectory `coupledRGATraj n T` under `uniformBoardMeasure n` has the exact
same distribution as Algorithm 1 (`rgaMeasure n T`) (`torus.tex:522`). -/
theorem map_coupledRGATraj_uniformBoardMeasure (n T : ℕ) :
    (uniformBoardMeasure n).map (coupledRGATraj n T) = rgaMeasure n T := by
  classical
  have _ := discreteMeasurableSpace_rgaTraj n T
  refine Measure.ext_of_singleton fun ω => ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_coupledRGATraj n T)
      (MeasurableSet.singleton ω),
    rgaMeasure_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω),
    ← card_filter_permRGATraj_eq_rgaPMF n T ω]
  let S : Set (Board n → ℝ) := ⋃ π : Equiv.Perm (Board n), permCone n π
  have hSc : uniformBoardMeasure n Sᶜ = 0 := by
    rw [show S = {w : Board n → ℝ | Function.Injective w} from iUnion_permCone n]
    exact ae_iff.mp (ae_injective_uniformBoardMeasure n)
  have hpre_eq : uniformBoardMeasure n (coupledRGATraj n T ⁻¹' {ω}) =
      uniformBoardMeasure n ((coupledRGATraj n T ⁻¹' {ω}) ∩ S) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc uniformBoardMeasure n (coupledRGATraj n T ⁻¹' {ω})
        ≤ uniformBoardMeasure n ((coupledRGATraj n T ⁻¹' {ω}) ∩ S ∪ Sᶜ) :=
          measure_mono fun w hw => by by_cases h : w ∈ S <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr h]
      _ ≤ uniformBoardMeasure n ((coupledRGATraj n T ⁻¹' {ω}) ∩ S) + uniformBoardMeasure n Sᶜ :=
          measure_union_le _ _
      _ = uniformBoardMeasure n ((coupledRGATraj n T ⁻¹' {ω}) ∩ S) := by rw [hSc, add_zero]
  have hinter : (coupledRGATraj n T ⁻¹' {ω}) ∩ S =
      ⋃ π : {π : Equiv.Perm (Board n) // permRGATraj n T π = ω}, permCone n π.1 := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, S, Set.mem_iUnion,
      Subtype.exists]
    constructor
    · rintro ⟨hω, π, hπ⟩
      exact ⟨π, (coupledRGATraj_eq_permRGATraj_of_mem_permCone hπ).symm.trans hω, hπ⟩
    · rintro ⟨π, hEq, hπ⟩
      exact ⟨(coupledRGATraj_eq_permRGATraj_of_mem_permCone hπ).trans hEq, π, hπ⟩
  rw [hpre_eq, hinter, measure_iUnion
    (fun a b hab => pairwiseDisjoint_permCone n (fun h => hab (Subtype.ext h)))
    (fun a => measurableSet_permCone n a.1), tsum_fintype]
  simp_rw [uniformBoardMeasure_permCone n]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]

/-! ### Claim `clm:tR contained in QT` (`torus.tex:526-534`) -/

/-- Deterministic inclusion behind Claim `clm:tR contained in QT`: if the weights `w` are
injective and $|R(q)| \le T$, then every non-threatened square in $\widetilde{R(q)}$ is placed by
step $T$ of the coupled greedy process (`torus.tex:533`). -/
theorem nonThreatenedSet_subset_rgaBoard_of_card_le {n T : ℕ} {q : ℝ} {w : Board n → ℝ}
    (hw : Function.Injective w) (hcard : (binomialSubFinset q w).card ≤ T) :
    nonThreatenedSet (binomialSubFinset q w) ⊆ rgaBoard (coupledRGATraj n T w) T := by
  let R := binomialSubFinset q w
  let ω := coupledRGATraj n T w
  intro x hx
  by_contra hxnot
  have hstep : ∀ s : ℕ, s ≤ T → x ∈ rgaAvail ω s ∧ ∀ y ∈ rgaBoard ω s, w y < w x := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have hs' : s < T := Nat.lt_of_succ_le hs
      obtain ⟨hxA, hlt⟩ := ih hs'.le
      have hA : (rgaAvail ω s).Nonempty := ⟨x, hxA⟩
      have hωs : ω ⟨s, hs'⟩ = some (argminFinset (rgaAvail ω s) hA
          fun z => toLex (w z, boardRank n z)) := by
        simpa [ω, hA] using coupledRGATraj_apply w ⟨s, hs'⟩
      set m := argminFinset (rgaAvail ω s) hA (fun z => toLex (w z, boardRank n z))
      have hm_board : m ∈ rgaBoard ω (s + 1) := by
        rw [rgaBoard_succ ω hs', Finset.mem_union]
        exact Or.inr (by simp [hωs])
      have hmx : m ≠ x := fun h => hxnot (rgaBoard_mono ω hs (h ▸ hm_board))
      have hwm_le : w m ≤ w x := by
        have hlex := argminFinset_le hA (fun z => toLex (w z, boardRank n z)) hxA
        rcases Prod.Lex.le_iff.mp hlex with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hwm_lt : w m < w x := lt_of_le_of_ne hwm_le fun h => hmx (hw h)
      have hxR : x ∈ R := (mem_nonThreatenedSet_iff.mp hx).1
      have hmR : m ∈ R := mem_binomialSubFinset_iff.mpr
        (hwm_lt.trans (mem_binomialSubFinset_iff.mp hxR))
      have hns : ¬ShareLine x m := (mem_nonThreatenedSet_iff.mp hx).2 m hmR hmx
      refine ⟨?_, ?_⟩
      · rw [rgaAvail_def, mem_availablePositions_iff]
        intro y hy
        rw [rgaBoard_succ ω hs', Finset.mem_union, hωs, Option.toFinset_some,
          Finset.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact (mem_availablePositions_iff.mp (rgaAvail_def _ _ ▸ hxA)) y hy
        · exact hns
      · intro y hy
        rw [rgaBoard_succ ω hs', Finset.mem_union, hωs, Option.toFinset_some,
          Finset.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hlt y hy
        · exact hwm_lt
  have hno : ∀ i : Fin T, i.1 < T → (ω i).isSome := by
    intro i _
    have hA : (rgaAvail ω i.1).Nonempty := ⟨x, (hstep i.1 i.isLt.le).1⟩
    simp [ω, coupledRGATraj_apply w i, hA]
  have hcard_Q : (rgaBoard ω T).card = T :=
    card_rgaBoard_of_nonAbort (isValidRGATraj_coupledRGATraj n T w) le_rfl hno
  have hsub : rgaBoard ω T ⊆ R.erase x := by
    intro y hy
    have hlt := (hstep T le_rfl).2 y hy
    have hxR := (mem_nonThreatenedSet_iff.mp hx).1
    refine Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hlt), ?_⟩
    exact mem_binomialSubFinset_iff.mpr (hlt.trans (mem_binomialSubFinset_iff.mp hxR))
  have hle : T ≤ (R.erase x).card := hcard_Q ▸ Finset.card_le_card hsub
  have hxR : x ∈ R := (mem_nonThreatenedSet_iff.mp hx).1
  have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨x, hxR⟩
  have hRcard : R.card ≤ T := hcard
  rw [Finset.card_erase_of_mem hxR] at hle
  omega

private theorem uniformBoardMeasure_card_gt_horizon_le :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (uniformBoardMeasure n).real
          {w : Board n → ℝ | rgaHorizon n < (binomialSubFinset (tRProb n : ℝ) w).card} ≤
        Real.exp (-(1 / 12 : ℝ) * n) := by
  have hα : 0 < rgaAlpha := by rw [rgaAlpha_def]; norm_num
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-rgaAlpha)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-rgaAlpha) < 1 / 4 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max 4 N₁, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 N₁).trans hn
  have hn1 : 1 ≤ n := by omega
  have hpow : (n : ℝ) ^ (-rgaAlpha) < 1 / 4 := hN₁ n ((le_max_right 4 N₁).trans hn)
  have hT_ge : (n : ℝ) / 2 ≤ (rgaHorizon n : ℝ) := by
    rw [rgaHorizon_def]
    have hlt := Nat.lt_floor_add_one ((1 - (n : ℝ) ^ (-rgaAlpha)) * n)
    have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    nlinarith
  let X : Board n → (Board n → ℝ) → ℝ :=
    fun i w => if w i < (tRProb n : ℝ) then 1 else 0
  have hXm : ∀ i : Board n, Measurable (X i) := fun i =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hind : iIndepFun X (uniformBoardMeasure n) := by
    rw [uniformBoardMeasure_def]
    exact iIndepFun_pi fun i =>
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aemeasurable
  have h01 : ∀ i ∈ (Finset.univ : Finset (Board n)),
      ∀ᵐ w ∂(uniformBoardMeasure n), X i w ∈ Set.Icc (0 : ℝ) 1 := fun i _ =>
    Filter.Eventually.of_forall fun w => by dsimp [X]; split_ifs <;> norm_num
  have hint_i : ∀ i : Board n, (uniformBoardMeasure n)[X i] = (tRProb n : ℝ) := by
    intro i
    have hXind : X i = ({w : Board n → ℝ | w i < (tRProb n : ℝ)} : Set (Board n → ℝ)).indicator
        1 := by
      ext w; simp [X, Set.indicator]
    rw [hXind, integral_indicator_one (measurableSet_lt (measurable_pi_apply i) measurable_const),
      measureReal_def, uniformBoardMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Board n => unifIccMeasure) i
    have hpre : {w : Board n → ℝ | w i < (tRProb n : ℝ)} =
        (fun w : Board n → ℝ => w i) ⁻¹' Set.Iio (tRProb n : ℝ) := rfl
    rw [hpre, hmp.measure_preimage measurableSet_Iio.nullMeasurableSet,
      unifIccMeasure_Iio (tRProb n), ENNReal.toReal_ofReal (tRProb n).2.1]
  have hmean : ∑ i : Board n, (uniformBoardMeasure n)[X i] = (n : ℝ) / 4 := by
    simp_rw [hint_i]
    rw [Finset.sum_const, Finset.card_univ, card_board, nsmul_eq_mul, tRProb_coe hn1]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  have hsum_card : ∀ w : Board n → ℝ,
      ∑ i : Board n, X i w = ((binomialSubFinset (tRProb n : ℝ) w).card : ℝ) := by
    intro w
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hfilt : binomialSubFinset (tRProb n : ℝ) w =
        Finset.univ.filter (fun i : Board n => w i < (tRProb n : ℝ)) := by
      classical ext i; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by simp [X]
  have hsub : {w : Board n → ℝ | rgaHorizon n < (binomialSubFinset (tRProb n : ℝ) w).card} ⊆
      {w : Board n → ℝ | (n : ℝ) / 2 ≤ ∑ i : Board n, X i w} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [hsum_card w]
    have hlt : (rgaHorizon n : ℝ) < ((binomialSubFinset (tRProb n : ℝ) w).card : ℝ) := by
      exact_mod_cast hw
    linarith
  have hX_int : ∀ i : Board n, Integrable (X i) (uniformBoardMeasure n) := fun i =>
    Integrable.of_mem_Icc 0 1 (hXm i).aemeasurable (h01 i (Finset.mem_univ i))
  have hexp_pt : ∀ (i : Board n) (w : Board n → ℝ),
      Real.exp (Real.log 2 * X i w) = 1 + X i w := by
    intro i w
    dsimp [X]
    split_ifs
    · rw [mul_one, Real.exp_log (by norm_num)]
      norm_num
    · rw [mul_zero, Real.exp_zero, add_zero]
  have hexp_int_i : ∀ i : Board n,
      Integrable (fun w => Real.exp (Real.log 2 * X i w)) (uniformBoardMeasure n) := fun i =>
    integrable_exp_mul_of_mem_Icc (hXm i).aemeasurable (h01 i (Finset.mem_univ i))
  have hmgf_i : ∀ i : Board n,
      mgf (X i) (uniformBoardMeasure n) (Real.log 2) ≤
        Real.exp ((uniformBoardMeasure n)[X i]) := by
    intro i
    rw [mgf]
    simp_rw [hexp_pt i]
    rw [integral_add (integrable_const (1 : ℝ)) (hX_int i), integral_const,
      probReal_univ, one_smul, add_comm]
    exact Real.add_one_le_exp _
  have hsum_int :
      Integrable (fun w => Real.exp (Real.log 2 * ∑ i : Board n, X i w))
        (uniformBoardMeasure n) :=
    hind.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
      (fun i _ => (hXm i).aemeasurable) (fun i _ => hexp_int_i i)
  have hsum_mgf :
      mgf (fun w => ∑ i : Board n, X i w) (uniformBoardMeasure n) (Real.log 2) ≤
        Real.exp ((n : ℝ) / 4) := by
    have h := hind.mgf_sum_le_exp_sum (s := Finset.univ)
      (b := fun i => (uniformBoardMeasure n)[X i])
      (fun i _ => (hXm i).aemeasurable) (fun i _ => hmgf_i i)
    rwa [hmean] at h
  have hchern := measure_ge_le_exp_mul_mgf (μ := uniformBoardMeasure n)
    (X := fun w => ∑ i : Board n, X i w) (t := Real.log 2)
    ((n : ℝ) / 2) (Real.log_nonneg (by norm_num)) hsum_int
  have hbound :
      (uniformBoardMeasure n).real {w : Board n → ℝ | (n : ℝ) / 2 ≤ ∑ i : Board n, X i w} ≤
        Real.exp ((n : ℝ) / 4 - Real.log 2 * ((n : ℝ) / 2)) := by
    refine hchern.trans ?_
    calc Real.exp (-Real.log 2 * ((n : ℝ) / 2)) *
          mgf (fun w => ∑ i : Board n, X i w) (uniformBoardMeasure n) (Real.log 2)
        ≤ Real.exp (-Real.log 2 * ((n : ℝ) / 2)) * Real.exp ((n : ℝ) / 4) := by gcongr
      _ = Real.exp ((n : ℝ) / 4 - Real.log 2 * ((n : ℝ) / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hexp_le : (n : ℝ) / 4 - Real.log 2 * ((n : ℝ) / 2) ≤ -(1 / 12 : ℝ) * n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact (measureReal_mono hsub).trans (hbound.trans (Real.exp_le_exp.mpr hexp_le))

/-- Claim `clm:tR contained in QT` (`torus.tex:526-534`): under the uniform coupling, the
non-threatened binomial subset $\widetilde{R}$ is contained in $Q(T)$ with probability
$1 - \exp(-\Omega(n))$. -/
theorem clm_tR_contained_in_QT :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (uniformBoardMeasure n).real
          {w | ¬(nonThreatenedSet (binomialSubFinset (tRProb n : ℝ) w) ⊆
            rgaBoard (coupledRGATraj n (rgaHorizon n) w) (rgaHorizon n))} ≤
        Real.exp (-c * n) := by
  obtain ⟨N₀, hN₀⟩ := uniformBoardMeasure_card_gt_horizon_le
  refine ⟨1 / 12, by norm_num, N₀, fun n hn => ?_⟩
  have hsub : {w : Board n → ℝ | ¬(nonThreatenedSet (binomialSubFinset (tRProb n : ℝ) w) ⊆
      rgaBoard (coupledRGATraj n (rgaHorizon n) w) (rgaHorizon n))} ⊆
      {w : Board n → ℝ | ¬Function.Injective w} ∪
        {w : Board n → ℝ | rgaHorizon n < (binomialSubFinset (tRProb n : ℝ) w).card} := by
    intro w hw
    by_cases hinj : Function.Injective w
    · refine Or.inr ?_
      by_contra hle
      exact hw (nonThreatenedSet_subset_rgaBoard_of_card_le hinj (not_lt.mp hle))
    · exact Or.inl hinj
  have hnull : (uniformBoardMeasure n).real {w : Board n → ℝ | ¬Function.Injective w} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_injective_uniformBoardMeasure n), ENNReal.toReal_zero]
  calc (uniformBoardMeasure n).real _
      ≤ (uniformBoardMeasure n).real ({w : Board n → ℝ | ¬Function.Injective w} ∪
          {w : Board n → ℝ | rgaHorizon n < (binomialSubFinset (tRProb n : ℝ) w).card}) :=
        measureReal_mono hsub
    _ ≤ (uniformBoardMeasure n).real {w : Board n → ℝ | ¬Function.Injective w} +
          (uniformBoardMeasure n).real
            {w : Board n → ℝ | rgaHorizon n < (binomialSubFinset (tRProb n : ℝ) w).card} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(1 / 12 : ℝ) * n) := by
        rw [hnull, zero_add]; exact hN₀ n hn

/-! ### Lemma `lem:an abundance of absorbers` (`torus.tex:380-382, 536`) -/

/-- Exponential-tail form of Lemma `lem:an abundance of absorbers` (`torus.tex:380-382, 536`):
under `rgaMeasure n (rgaHorizon n)`, the board $Q(T)$ fails to be `(safeAbsorberBeta * n)`-absorbing
with probability at most $\exp(-c n)$ for all sufficiently large $n$. -/
theorem lem_an_abundance_of_absorbers_exp :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (rgaMeasure n (rgaHorizon n)).real
          {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))} ≤
        Real.exp (-c * n) := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := clm_tR_contained_in_QT
  obtain ⟨c₂, hc₂, N₂, hN₂⟩ := clm_tR_has_lots_of_safe_absorbers_exp
  let c₀ : ℝ := min c₁ c₂
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
  let c : ℝ := c₀ / 2
  have hc : 0 < c := half_pos hc₀
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)).const_mul 2
    rw [mul_zero] at h0
    exact h0.congr fun n => by simp only [Function.comp_def, neg_mul]
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.exp (-c * (n : ℝ)) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₃, hN₃⟩ := hev
  refine ⟨c, hc, max (max N₁ N₂) N₃, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ N₃).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ N₃).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ N₃).trans hn
  have _ := discreteMeasurableSpace_rgaTraj n (rgaHorizon n)
  let A : Set (RGATraj n (rgaHorizon n)) :=
    {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))}
  let B : Set (Set (Board n)) :=
    {R | ¬∀ rc : Board n, safeAbsorberBeta * n ≤
      ((safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc).card : ℝ)}
  let E₁ : Set (Board n → ℝ) :=
    {w | ¬(nonThreatenedSet (binomialSubFinset (tRProb n : ℝ) w) ⊆
      rgaBoard (coupledRGATraj n (rgaHorizon n) w) (rgaHorizon n))}
  have hA_eq : (rgaMeasure n (rgaHorizon n)).real A =
      (uniformBoardMeasure n).real (coupledRGATraj n (rgaHorizon n) ⁻¹' A) := by
    rw [← map_coupledRGATraj_uniformBoardMeasure n (rgaHorizon n), measureReal_def,
      Measure.map_apply_of_aemeasurable (aemeasurable_coupledRGATraj n (rgaHorizon n))
        MeasurableSet.of_discrete, measureReal_def]
  have hB_eq : (uniformBoardMeasure n).real (binomialSub (tRProb n : ℝ) ⁻¹' B) =
      (setBer((Set.univ : Set (Board n)), tRProb n)).real B := by
    rw [← map_binomialSub_uniformBoardMeasure n (tRProb n), measureReal_def, measureReal_def,
      Measure.map_apply (measurable_binomialSub (tRProb n : ℝ)) (Set.toFinite B).measurableSet]
  have hsub : coupledRGATraj n (rgaHorizon n) ⁻¹' A ⊆
      E₁ ∪ binomialSub (tRProb n : ℝ) ⁻¹' B := by
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, B, Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hnot
    rcases hnot with ⟨hinc, hsafe⟩
    have htoFinset : (by classical exact (binomialSub (tRProb n : ℝ) w).toFinset) =
        binomialSubFinset (tRProb n : ℝ) w := by
      classical ext x; simp
    have htor : IsPartialToroidalNQueens n
        (rgaBoard (coupledRGATraj n (rgaHorizon n) w) (rgaHorizon n)) :=
      isPartialToroidalNQueens_rgaBoard (isValidRGATraj_coupledRGATraj n (rgaHorizon n) w) _
    apply hw
    rw [isAbsorbing_iff]
    intro rc
    have hrc := hsafe rc
    rw [htoFinset] at hrc
    refine hrc.trans ?_
    exact_mod_cast Finset.card_le_card
      ((safeAbsorbers_mono_of_toroidal htor hinc rc).trans
        (safeAbsorbers_subset_absorbers_of_toroidal htor rc))
  have hsum_le : (rgaMeasure n (rgaHorizon n)).real A ≤ 2 * Real.exp (-c₀ * (n : ℝ)) := by
    calc (rgaMeasure n (rgaHorizon n)).real A
        = (uniformBoardMeasure n).real (coupledRGATraj n (rgaHorizon n) ⁻¹' A) := hA_eq
      _ ≤ (uniformBoardMeasure n).real (E₁ ∪ binomialSub (tRProb n : ℝ) ⁻¹' B) :=
          measureReal_mono hsub
      _ ≤ (uniformBoardMeasure n).real E₁ +
            (uniformBoardMeasure n).real (binomialSub (tRProb n : ℝ) ⁻¹' B) :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-c₁ * (n : ℝ)) + Real.exp (-c₂ * (n : ℝ)) := by
          rw [hB_eq]; exact add_le_add (hN₁ n hn1) (hN₂ n hn2)
      _ ≤ Real.exp (-c₀ * (n : ℝ)) + Real.exp (-c₀ * (n : ℝ)) := by
          refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
          · nlinarith [min_le_left c₁ c₂, Nat.cast_nonneg (α := ℝ) n]
          · nlinarith [min_le_right c₁ c₂, Nat.cast_nonneg (α := ℝ) n]
      _ = 2 * Real.exp (-c₀ * (n : ℝ)) := by ring
  refine hsum_le.trans ?_
  rw [show -c₀ * (n : ℝ) = -c * (n : ℝ) + -c * (n : ℝ) by dsimp [c]; ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hN₃ n hn3).le

/-- Lemma `lem:an abundance of absorbers` (`torus.tex:380-382, 536`): there exists a constant
$\beta > 0$ such that with high probability $Q(T)$ is $(\beta n)$-absorbing. -/
theorem lem_an_abundance_of_absorbers :
    ∃ β > 0, Filter.Tendsto
      (fun n => (rgaMeasure n (rgaHorizon n)).real
        {ω | IsAbsorbing n (β * n) (rgaBoard ω (rgaHorizon n))})
      Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := lem_an_abundance_of_absorbers_exp
  refine ⟨safeAbsorberBeta, safeAbsorberBeta_pos, ?_⟩
  have hfail : Filter.Tendsto
      (fun n : ℕ => (rgaMeasure n (rgaHorizon n)).real
        {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))})
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      (Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩) ?_
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have hcompl : ∀ n : ℕ, (rgaMeasure n (rgaHorizon n)).real
        {ω | IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))} =
      1 - (rgaMeasure n (rgaHorizon n)).real
        {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))} := by
    intro n
    have _ := discreteMeasurableSpace_rgaTraj n (rgaHorizon n)
    have h1 := probReal_compl_eq_one_sub (μ := rgaMeasure n (rgaHorizon n))
      (s := {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))})
      MeasurableSet.of_discrete
    have hset : ({ω : RGATraj n (rgaHorizon n) |
        ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))})ᶜ =
        {ω | IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω (rgaHorizon n))} := by
      ext ω; simp
    rwa [hset] at h1
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hfail

end Papers.arxiv_2105_11431
