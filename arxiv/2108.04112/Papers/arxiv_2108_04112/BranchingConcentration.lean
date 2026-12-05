module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.BranchingProcess
public import Papers.arxiv_2108_04112.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalProbability

/-!
# Branching-Walk Counterexample and Independent-Walk Box Concentration

This module formalizes the Proposition 3.3 counterexample and valid i.i.d.-walk McDiarmid core
from Section 3 (``, L559–646) of Ivan Kryven and Rik Versendaal, *Giant
component in the configuration model under geometric constraints* (`arXiv:2108.04112`), under
standard Lean axioms:

1. **Erratum #2 (`` counterexample)**:
   - `exists_prop_multitype_concentration_counterexample`: refutes Proposition 3.3 for every
     `δ > 0` in `d = 1` with `ν = PMF.pure 2`, uniform 1D lazy walk `p`, `Z₀ = single 0 1`,
     `M_n = 2 ^ n`, and `r = 0`, by drifting generation `3n/4` to `(3n/4) * e₀`.
2. **Valid i.i.d.-walk McDiarmid core**:
   - `independentWalk_box_concentration`: applies `mcdiarmid_vector_inequality_fintype` on
     `[-r, r]^d` (`(2r + 1)^d` coordinates) to `M` independent `n`-step `d`-dimensional lazy walks.

The canonical Ulam–Harris lazy branching process and Many-to-Two spatial spreading repair live in
`Papers.arxiv_2108_04112.UlamHarrisBranching` and `Papers.arxiv_2108_04112.BranchingSpreading`.

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 3 ``, L559–646):
- Proposition 3.3 (``, L562–639): refuted as stated by
  `exists_prop_multitype_concentration_counterexample`; valid i.i.d.-walk core in
  `independentWalk_box_concentration`.

## Formalization Notes

- Proposition 3.3 (``) fails for every `δ > 0` due to the
  exponential ancestral correlation inherited from Proposition 3.1
  (``). Repaired via Many-to-Two second-moment estimates and
  Paley–Zygmund in `Papers.arxiv_2108_04112.BranchingSpreading`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Erratum #2: Counterexample to Proposition 3.3 -/

section ErratumProp33

/-- Scoped discrete measurable space on `(Fin 1 → ℤ) →₀ ℕ` for multitype branching laws. -/
scoped instance instMeasurableSpaceFin1NatFinsupp :
    MeasurableSpace ((Fin 1 → ℤ) →₀ ℕ) := ⊤

/-- Scoped discrete-measurability witness on `(Fin 1 → ℤ) →₀ ℕ`. -/
scoped instance instDiscreteMeasurableSpaceFin1NatFinsupp :
    DiscreteMeasurableSpace ((Fin 1 → ℤ) →₀ ℕ) := ⟨fun _ ↦ trivial⟩

private lemma le_pmfMap {α β : Type*} (p : PMF α) (f : α → β) (a : α) :
    p a ≤ (p.map f) (f a) := by
  classical
  rw [PMF.map_apply]
  refine le_trans ?_ (le_tsum (fun x ↦ if f a = f x then p x else 0) a)
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma le_addConvPMF {M : Type*} [AddCommMonoid M] (μ₁ μ₂ : PMF M) (a b : M) :
    μ₁ a * μ₂ b ≤ addConvPMF μ₁ μ₂ (a + b) := by
  rw [addConvPMF_def, PMF.bind_apply]
  exact (mul_le_mul_of_nonneg_left (le_pmfMap μ₂ (a + ·) b) zero_le).trans
    (le_tsum (fun x ↦ μ₁ x * (μ₂.map (x + ·)) (a + b)) a)

private lemma pow_le_natConvPMF {M : Type*} [AddCommMonoid M] (q : PMF M) (a : M) (m : ℕ) :
    q a ^ m ≤ natConvPMF m q (m • a) := by
  induction m with
  | zero => simp [natConvPMF_zero]
  | succ m ih =>
    rw [pow_succ, natConvPMF_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (le_addConvPMF _ _ _ _)

private lemma mem_support_addConvPMF_iff {M : Type*} [AddCommMonoid M] {μ₁ μ₂ : PMF M} {z : M} :
    z ∈ (addConvPMF μ₁ μ₂).support ↔ ∃ a ∈ μ₁.support, ∃ b ∈ μ₂.support, a + b = z := by
  rw [addConvPMF_def, PMF.mem_support_bind_iff]; constructor
  · rintro ⟨a, ha, h⟩; rw [PMF.mem_support_map_iff] at h
    rcases h with ⟨b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, hab⟩; refine ⟨a, ha, ?_⟩
    rw [PMF.mem_support_map_iff]; exact ⟨b, hb, hab⟩

private lemma mem_support_natConvPMF_prop {M : Type*} [AddCommMonoid M]
    (P : M → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    {q : PMF M} (hq : ∀ x ∈ q.support, P x) (m : ℕ) {U : M}
    (hU : U ∈ (natConvPMF m q).support) : P U := by
  induction m generalizing U with
  | zero => simp_all [natConvPMF_zero]
  | succ m ih =>
    rw [natConvPMF_succ, mem_support_addConvPMF_iff] at hU
    rcases hU with ⟨U₁, hU₁, U₂, hU₂, rfl⟩; exact hadd _ _ (ih hU₁) (hq U₂ hU₂)

private lemma mem_support_fold_addConvPMF_prop {I M : Type*} [AddCommMonoid M]
    (P : M → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (f : I → PMF M) (s : Finset I) (hf : ∀ i ∈ s, ∀ x ∈ (f i).support, P x)
    {U : M} (hU : U ∈ (s.fold addConvPMF (PMF.pure 0) f).support) : P U := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simp_all
  | @insert i s hi ih =>
    rw [Finset.fold_insert hi, mem_support_addConvPMF_iff] at hU
    rcases hU with ⟨U₁, hU₁, U₂, hU₂, rfl⟩
    exact hadd _ _ (hf i (Finset.mem_insert_self i s) U₁ hU₁)
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hU₂)

private lemma support_multitypeMultinomialStepPMF_sum' {I : Type*} [DecidableEq I] {ν : PMF ℕ}
    {p : I → PMF I} {Z W : I →₀ ℕ} (hconst : ∀ r ∈ ν.support, r = 2)
    (hW : W ∈ (multitypeMultinomialStepPMF ν p Z).support) :
    W.sum (fun _ c ↦ c) = 2 * Z.sum (fun _ c ↦ c) := by
  have hsingle (i : I) {U : I →₀ ℕ} (hU : U ∈ (singleParentOffspringPMF ν p i).support) :
      U.sum (fun _ c ↦ c) = 2 := by
    rw [singleParentOffspringPMF_def, PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨r, hr, hU'⟩; rw [hconst r hr] at hU'
    exact sum_of_mem_support_multinomialCountPMF hU'
  have hnat (m : ℕ) (i : I) {U : I →₀ ℕ}
      (hU : U ∈ (natConvPMF m (singleParentOffspringPMF ν p i)).support) :
      U.sum (fun _ c ↦ c) = 2 * m := by
    induction m generalizing U with
    | zero => simp_all [natConvPMF_zero]
    | succ m ih =>
      rw [natConvPMF_succ, mem_support_addConvPMF_iff] at hU
      rcases hU with ⟨U₁, hU₁, U₂, hU₂, rfl⟩
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih hU₁, hsingle i hU₂]; ring
  have hfold (s : Finset I) {U : I →₀ ℕ}
      (hU : U ∈ (s.fold addConvPMF (PMF.pure 0)
        fun i ↦ natConvPMF (Z i) (singleParentOffspringPMF ν p i)).support) :
      U.sum (fun _ c ↦ c) = 2 * ∑ i ∈ s, Z i := by
    classical
    induction s using Finset.induction_on generalizing U with
    | empty => simp_all
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, mem_support_addConvPMF_iff] at hU
      rcases hU with ⟨U₁, hU₁, U₂, hU₂, rfl⟩
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hnat (Z a) a hU₁, ih hU₂,
        Finset.sum_insert ha]; ring
  rw [multitypeMultinomialStepPMF_def] at hW; simpa [Finsupp.sum] using hfold Z.support hW

private lemma support_multitypeMultinomialGenPMF_sum {I : Type*} [DecidableEq I] {ν : PMF ℕ}
    {p : I → PMF I} (hconst : ∀ r ∈ ν.support, r = 2) (Z₀ : I →₀ ℕ) (n : ℕ) :
    ∀ Z ∈ (multitypeMultinomialGenPMF ν p Z₀ n).support,
      Z.sum (fun _ c ↦ c) = 2 ^ n * Z₀.sum (fun _ c ↦ c) := by
  induction n with
  | zero => intro Z hZ; simp_all
  | succ n ih =>
    intro Z hZ; rw [multitypeMultinomialGenPMF_succ, PMF.mem_support_bind_iff] at hZ
    rcases hZ with ⟨Z₁, hZ₁, hZ₂⟩
    rw [support_multitypeMultinomialStepPMF_sum' hconst hZ₂, ih Z₁ hZ₁, pow_succ', mul_assoc]

private lemma multitypeMultinomialGenPMF_add {I : Type*} [DecidableEq I] (ν : PMF ℕ)
    (p : I → PMF I) (Z₀ : I →₀ ℕ) (t k : ℕ) :
    multitypeMultinomialGenPMF ν p Z₀ (t + k) =
      (multitypeMultinomialGenPMF ν p Z₀ t).bind fun W ↦ multitypeMultinomialGenPMF ν p W k := by
  induction k with
  | zero => simp [multitypeMultinomialGenPMF_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, multitypeMultinomialGenPMF_succ, ih, PMF.bind_bind]
    simp only [multitypeMultinomialGenPMF_succ]

private lemma support_multinomialCountPMF_prop' {I : Type*} [DecidableEq I] {r : ℕ} {q : PMF I}
    {P : I → Prop} (hq : ∀ y ∈ q.support, P y) {W : I →₀ ℕ}
    (hW : W ∈ (multinomialCountPMF r q).support) : ∀ y ∈ W.support, P y := by
  induction r generalizing W with
  | zero => simp_all
  | succ r ih =>
    rw [multinomialCountPMF_succ, PMF.mem_support_bind_iff] at hW
    rcases hW with ⟨c, hc, hW'⟩; rw [PMF.mem_support_map_iff] at hW'
    rcases hW' with ⟨j, hj, rfl⟩; intro y hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with hyc | hyj
    · exact ih hc y hyc
    · exact (by simpa using Finsupp.support_single_subset hyj : y = j) ▸ hq j hj

private lemma support_multitypeMultinomialGenPMF_coord_ge (ν : PMF ℕ)
    {p : (Fin 1 → ℤ) → PMF (Fin 1 → ℤ)} (hp : ∀ i y, y ∈ (p i).support → i 0 - 1 ≤ y 0)
    {a : ℤ} {W : (Fin 1 → ℤ) →₀ ℕ} (hW : ∀ x ∈ W.support, a ≤ x 0) (k : ℕ) :
    ∀ Z ∈ (multitypeMultinomialGenPMF ν p W k).support,
      ∀ y ∈ Z.support, a - (k : ℤ) ≤ y 0 := by
  induction k with
  | zero => intro Z hZ; simp_all
  | succ k ih =>
    intro Z hZ y hy; rw [multitypeMultinomialGenPMF_succ, PMF.mem_support_bind_iff] at hZ
    rcases hZ with ⟨Z₁, hZ₁, hZ₂⟩; rw [multitypeMultinomialStepPMF_def] at hZ₂
    let P : ((Fin 1 → ℤ) →₀ ℕ) → Prop := fun U ↦ ∀ z ∈ U.support, a - ((k + 1 : ℕ) : ℤ) ≤ z 0
    exact mem_support_fold_addConvPMF_prop P (fun z hz ↦ by simp at hz)
      (fun A B hA hB z hz ↦ (Finset.mem_union.mp (Finsupp.support_add hz)).elim (hA z) (hB z))
      (fun i ↦ natConvPMF (Z₁ i) (singleParentOffspringPMF ν p i)) Z₁.support (fun i hi U hU ↦
        mem_support_natConvPMF_prop P (fun z hz ↦ by simp at hz)
          (fun A B hA hB z hz ↦
            (Finset.mem_union.mp (Finsupp.support_add hz)).elim (hA z) (hB z))
          (fun V hV ↦ by
            rw [singleParentOffspringPMF_def, PMF.mem_support_bind_iff] at hV
            rcases hV with ⟨r, _, hV'⟩
            exact support_multinomialCountPMF_prop' (fun z hz ↦ by
              have h1 := ih Z₁ hZ₁ i hi; have h2 := hp i z hz; push_cast at h1 ⊢; linarith) hV')
          (Z₁ i) hU) hZ₂ y hy

private lemma sq_add_two_le_two_pow {m : ℕ} (hm : 6 ≤ m) : (m + 2) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    exact (by nlinarith : (m + 1 + 2) ^ 2 ≤ 2 * (m + 2) ^ 2).trans
      ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))

/-- **Erratum #2 (Proposition 3.3 counterexample)**: Proposition 3.3
(``) fails for every `δ > 0` even when `d = 1`,
`ν = PMF.pure 2`, `p` is the uniform 1D lazy random walk (`-1, 0, 1` with probability `1/3`),
`Z₀ = Finsupp.single 0 1`, `M_n = 2 ^ n`, and `r = 0`. -/
theorem exists_prop_multitype_concentration_counterexample :
    ∃ (p : (Fin 1 → ℤ) → PMF (Fin 1 → ℤ)) (ν : PMF ℕ) (Z₀ : (Fin 1 → ℤ) →₀ ℕ),
      (∀ i j : Fin 1 → ℤ,
        p i j = if j 0 - i 0 ∈ ({-1, 0, 1} : Finset ℤ) then (1 / 3 : ℝ≥0∞) else 0) ∧
      (∀ n : ℕ, (multitypeMultinomialGenPMF ν p Z₀ n).toMeasure
        {Z | Z.sum (fun _ c ↦ c) = 2 ^ n} = 1) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
        2 * Real.exp (-δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ))) <
          (multitypeMultinomialGenPMF ν p Z₀ n).toMeasure.real
            {Z | Z 0 = 0 ∧ 2 ^ n ≤ Z.sum (fun _ c ↦ c)} ∧
        ((multitypeMultinomialGenPMF ν p Z₀ n).toMeasure[{Z |
          δ * (2 ^ n : ℝ) / Real.sqrt (n : ℝ) ≤ (Z 0 : ℝ)} |
          {Z | 2 ^ n ≤ Z.sum (fun _ c ↦ c)}]).toReal <
          1 - 2 * Real.exp (-δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ))) := by
  let I := Fin 1 → ℤ
  let stepSet : Finset I := {fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1}
  have hstep_card : #stepSet = 3 := by decide
  have hstep_ne : stepSet.Nonempty := ⟨fun _ ↦ 0, by simp [stepSet]⟩
  let p : I → PMF I := fun i ↦ (uniformFinsetPMF stepSet hstep_ne).map (fun s ↦ i + s)
  let ν : PMF ℕ := PMF.pure 2; let Z₀ : I →₀ ℕ := Finsupp.single 0 1
  have hp_eval (i j : I) :
      p i j = if j 0 - i 0 ∈ ({-1, 0, 1} : Finset ℤ) then (1 / 3 : ℝ≥0∞) else 0 := by
    rw [PMF.map_apply, tsum_eq_single (j - i)]
    · have hmem : j - i ∈ stepSet ↔ j 0 - i 0 ∈ ({-1, 0, 1} : Finset ℤ) := by
        simp only [stepSet, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with h | h | h <;> [left; (right; left); (right; right)] <;> exact congrFun h 0
        · rcases h with h | h | h <;> [left; (right; left); (right; right)] <;>
            exact funext fun k ↦ by rw [Fin.fin_one_eq_zero k]; exact h
      split_ifs with h₁ h₂
      · rw [uniformFinsetPMF_apply, hstep_card,
          ite_eq_left_iff.mpr fun h ↦ (h (hmem.mpr h₂)).elim]; norm_num
      · rw [uniformFinsetPMF_apply, ite_eq_right_iff.mpr fun h ↦ ((mt hmem.mp h₂) h).elim]
      all_goals exact (h₁ (add_sub_cancel i j).symm).elim
    · intro s hs; split_ifs with h <;> [exact (hs (by rw [h]; simp)).elim; rfl]
  have hconst : ∀ r ∈ ν.support, r = 2 := fun r hr ↦ by simpa [ν] using hr
  have hsum_full (n : ℕ) :
      (multitypeMultinomialGenPMF ν p Z₀ n).toMeasure {Z | Z.sum (fun _ c ↦ c) = 2 ^ n} = 1 := by
    rw [PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]; intro Z hZ
    simpa [show Z₀.sum (fun _ c ↦ c) = 1 from Finsupp.sum_single_index rfl] using
      support_multitypeMultinomialGenPMF_sum hconst Z₀ n Z hZ
  have hp_ge (i y : I) (hy : y ∈ (p i).support) : i 0 - 1 ≤ y 0 := by
    have h0 := (PMF.mem_support_iff _ _).mp hy; rw [hp_eval] at h0
    split_ifs at h0 with hm <;> [simp only [Finset.mem_insert, Finset.mem_singleton] at hm;
      exact (h0 rfl).elim]; omega
  let pt : ℤ → I := fun x _ ↦ x
  have hstep_drift (x : ℤ) (m : ℕ) (hm : 1 ≤ m) :
      (1 / 3 : ℝ≥0∞) ^ (2 * m) ≤ multitypeMultinomialStepPMF ν p (Finsupp.single (pt x) m)
          (Finsupp.single (pt (x + 1)) (2 * m)) := by
    rw [multitypeMultinomialStepPMF_def, Finsupp.support_single (pt x) (by omega),
      Finset.fold_singleton, Finsupp.single_eq_same, addConvPMF_pure_zero]
    have hp_r : p (pt x) (pt (x + 1)) = (1 / 3 : ℝ≥0∞) := by
      rw [hp_eval, ite_eq_left_iff.mpr fun h ↦ (h (by simp [pt])).elim]
    have hsingle : singleParentOffspringPMF ν p (pt x) (Finsupp.single (pt (x + 1)) 2) =
        (1 / 3 : ℝ≥0∞) ^ 2 := by
      rw [singleParentOffspringPMF_def]; dsimp only [ν]
      rw [PMF.pure_bind, multinomialCountPMF_single, hp_r]
    have hnsmul : m • Finsupp.single (pt (x + 1)) 2 = Finsupp.single (pt (x + 1)) (2 * m) := by
      ext z; simp [Finsupp.single_apply]; split_ifs <;> ring
    rw [pow_mul, ← hsingle, ← hnsmul]; exact pow_le_natConvPMF _ _ _
  have hgen_drift (t : ℕ) : (1 / 3 : ℝ≥0∞) ^ (2 ^ (t + 1)) ≤
      multitypeMultinomialGenPMF ν p Z₀ t (Finsupp.single (pt (t : ℤ)) (2 ^ t)) := by
    induction t with
    | zero =>
      rw [multitypeMultinomialGenPMF_zero, ← show Z₀ = Finsupp.single (pt ((0 : ℕ) : ℤ)) (2 ^ 0)
          from by ext z; simp [Z₀, pt]; rfl, PMF.pure_apply_self]
      exact pow_le_one₀ zero_le (by norm_num)
    | succ t ih =>
      rw [multitypeMultinomialGenPMF_succ, PMF.bind_apply]
      refine le_trans ?_ (le_tsum (fun W ↦ multitypeMultinomialGenPMF ν p Z₀ t W *
        multitypeMultinomialStepPMF ν p W (Finsupp.single (pt ((t + 1 : ℕ) : ℤ)) (2 ^ (t + 1))))
        (Finsupp.single (pt (t : ℤ)) (2 ^ t)))
      have hstep := hstep_drift (t : ℤ) (2 ^ t) Nat.one_le_two_pow
      rw [show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
        show 2 * 2 ^ t = 2 ^ (t + 1) by ring] at hstep
      calc (1 / 3 : ℝ≥0∞) ^ (2 ^ (t + 1 + 1))
          = (1 / 3 : ℝ≥0∞) ^ (2 ^ (t + 1)) * (1 / 3 : ℝ≥0∞) ^ (2 ^ (t + 1)) := by
              rw [← pow_add]; congr 1; ring
        _ ≤ _ := mul_le_mul' ih hstep
  have hprob_lower {n : ℕ} (hn : 4 ≤ n) : (1 / 3 : ℝ) ^ (2 ^ (3 * n / 4 + 1)) ≤
      (multitypeMultinomialGenPMF ν p Z₀ n).toMeasure.real
        {Z | Z 0 = 0 ∧ 2 ^ n ≤ Z.sum (fun _ c ↦ c)} := by
    let t : ℕ := 3 * n / 4; let k : ℕ := n - t
    have htk : t + k = n := Nat.add_sub_of_le (by omega); have hkt : k < t := by omega
    let W₀ : I →₀ ℕ := Finsupp.single (pt (t : ℤ)) (2 ^ t)
    let S : Set (I →₀ ℕ) := {Z | Z 0 = 0 ∧ 2 ^ n ≤ Z.sum (fun _ c ↦ c)}
    have hS_sub : (multitypeMultinomialGenPMF ν p W₀ k).support ⊆ S := fun Z hZ ↦ ⟨by
      by_contra hne0
      have hge := support_multitypeMultinomialGenPMF_coord_ge ν hp_ge (a := (t : ℤ)) (W := W₀)
        (fun x hx ↦ by have := Finsupp.support_single_subset hx; simp_all [pt])
        k Z hZ 0 (Finsupp.mem_support_iff.mpr hne0)
      have : (0 : I) 0 = 0 := rfl; rw [this] at hge; omega, by
      rw [support_multitypeMultinomialGenPMF_sum hconst W₀ k Z hZ,
        show W₀.sum (fun _ c ↦ c) = 2 ^ t from Finsupp.sum_single_index rfl,
        ← pow_add, Nat.add_comm k t, htk]⟩
    have henn :
        (1 / 3 : ℝ≥0∞) ^ (2 ^ (t + 1)) ≤ (multitypeMultinomialGenPMF ν p Z₀ n).toMeasure S := by
      rw [← htk, multitypeMultinomialGenPMF_add,
        PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
      refine le_trans ?_ (le_tsum (fun W ↦ (multitypeMultinomialGenPMF ν p Z₀ t) W *
        (multitypeMultinomialGenPMF ν p W k).toMeasure S) W₀)
      rw [(PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).mpr hS_sub, mul_one]
      exact hgen_drift t
    simpa [Measure.real, ENNReal.toReal_pow] using ENNReal.toReal_mono (measure_ne_top _ _) henn
  refine ⟨p, ν, Z₀, hp_eval, hsum_full, fun δ hδ ↦ ?_⟩
  have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3_lt : (3 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_one_gt_d9]
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (288 / δ ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max 28 (4 * (M + 1)))] with n hn
  have hbound := hprob_lower (by omega : 4 ≤ n); let m : ℕ := n / 4 - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_le : (2 : ℝ) ^ (3 * n / 4 + 1) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hkey1 : 9 * (n : ℝ) ≤ δ ^ 2 * (2 : ℝ) ^ m / 8 := by
    have hm_ge : (M : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : M ≤ m + 2)
    have hsq_m : ((m : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ m := by
      exact_mod_cast sq_add_two_le_two_pow (by omega)
    have hn_le : (n : ℝ) ≤ 4 * ((m : ℝ) + 2) := by exact_mod_cast (by omega : n ≤ 4 * (m + 2))
    nlinarith [(div_lt_iff₀ (sq_pos_of_pos hδ)).mp (hM.trans_le hm_ge),
      show (0 : ℝ) < (m : ℝ) + 2 by positivity]
  have hexp_cmp : 1 + 2 * (2 : ℝ) ^ (3 * n / 4 + 1) < δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * n / 4 + 1) := one_le_pow₀ (by norm_num)
    have h2 : 3 * (2 : ℝ) ^ (3 * n / 4 + 1) < δ ^ 2 * (2 : ℝ) ^ n / (8 * (n : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hpow_le (sq_nonneg δ)]
    linarith [show (2 ^ n : ℝ) = (2 : ℝ) ^ n by norm_cast]
  have h_strict : 2 * Real.exp (-δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ))) <
      (1 / 3 : ℝ) ^ (2 ^ (3 * n / 4 + 1)) := by
    have hprod : 2 * (3 : ℝ) ^ (2 ^ (3 * n / 4 + 1)) <
        Real.exp (δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ))) :=
      calc 2 * (3 : ℝ) ^ (2 ^ (3 * n / 4 + 1))
          < Real.exp 1 * (Real.exp 2) ^ (2 ^ (3 * n / 4 + 1)) := by gcongr
        _ = Real.exp (1 + 2 * (2 : ℝ) ^ (3 * n / 4 + 1)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        _ < Real.exp (δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ))) := Real.exp_lt_exp.mpr hexp_cmp
    rw [show -δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ)) = -(δ ^ 2 * (2 ^ n : ℝ) / (8 * (n : ℝ))) by
        ring, Real.exp_neg, one_div, inv_pow, mul_inv_lt_iff₀ (Real.exp_pos _),
      lt_inv_mul_iff₀ (by positivity)]
    simpa [mul_comm] using hprod
  refine ⟨h_strict.trans_le hbound, ?_⟩
  let μ := (multitypeMultinomialGenPMF ν p Z₀ n).toMeasure
  let B : Set (I →₀ ℕ) := {Z | 2 ^ n ≤ Z.sum (fun _ c ↦ c)}
  let A : Set (I →₀ ℕ) := {Z | δ * (2 ^ n : ℝ) / Real.sqrt (n : ℝ) ≤ (Z 0 : ℝ)}
  let E₀ : Set (I →₀ ℕ) := {Z | Z 0 = 0 ∧ 2 ^ n ≤ Z.sum (fun _ c ↦ c)}
  have hB1 : μ B = 1 := le_antisymm (measure_mono (Set.subset_univ B) |>.trans_eq measure_univ)
    ((hsum_full n).symm.trans_le (measure_mono fun Z (hZ : Z.sum (fun _ c ↦ c) = 2 ^ n) ↦
      le_of_eq hZ.symm))
  have hdisj : Disjoint (B ∩ A) E₀ := Set.disjoint_left.mpr fun Z hBA hE₀ ↦ by
    have hge : δ * (2 ^ n : ℝ) / Real.sqrt (n : ℝ) ≤ (Z 0 : ℝ) := hBA.2
    rw [hE₀.1, Nat.cast_zero] at hge
    linarith [div_pos (mul_pos hδ (pow_pos zero_lt_two n)) (Real.sqrt_pos.mpr hn_pos)]
  have hunion : μ.real (B ∩ A) + μ.real E₀ ≤ 1 := by
    rw [← measureReal_union hdisj MeasurableSet.of_discrete]; exact measureReal_le_one
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hB1, inv_one, one_mul]
  change μ.real (B ∩ A) < _; linarith [h_strict.trans_le hbound]

end ErratumProp33

/-! ### 2. Valid i.i.d.-Walk McDiarmid Box Concentration -/

section IndependentWalkConcentration

private lemma card_lInfBox {d r : ℕ} :
    #(Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)) = (2 * r + 1) ^ d := by
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

/-- Valid McDiarmid core of Proposition 3.3 for `M` independent `n`-step `d`-dimensional lazy
lattice random walks (`1 ≤ d`). -/
theorem independentWalk_box_concentration {d : ℕ} (hd : 1 ≤ d) :
    ∃ δ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (r : ℕ), (r : ℝ) ≤ Real.sqrt (n : ℝ) →
        ∀ (M : ℕ) [NeZero M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          [IsProbabilityMeasure P] {X : Fin M → Ω → Fin d → ℤ},
          iIndepFun X P →
          (∀ i : Fin M, HasLaw (X i) (ProbabilityTheory.lazyLatticePositionMeasure d n) P) →
          P.real {ω | ∃ k : Fin d → ℤ, (∑ j : Fin d, (k j).natAbs) ≤ r ∧
              (#(Finset.univ.filter fun i : Fin M ↦ X i ω = k) : ℝ) <
                (δ / 2) * (M : ℝ) / (n : ℝ) ^ ((d : ℝ) / 2)} ≤
            2 * (2 * (r : ℝ) + 1) ^ d * Real.exp (-δ ^ 2 * (M : ℝ) / (8 * (n : ℝ) ^ d)) := by
  obtain ⟨c, _, hc_pos, _, hdiag⟩ := ProbabilityTheory.exists_lazyLatticeWalk_diag_bounds hd
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := ProbabilityTheory.exists_lazyLatticeWalk_ball_lower hd
  refine ⟨δ₀ * c, mul_pos hδ₀_pos hc_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hdiag, hball] with n hn_ge hdiag_n hball_n
    r hr_sqrt M hM_ne Ω _ P _ X hX_indep hX_law
  let μₙ := ProbabilityTheory.lazyLatticePositionMeasure d n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hnd_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  let Box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hmem_Box {k : Fin d → ℤ} (hk : (∑ j : Fin d, (k j).natAbs) ≤ r) : k ∈ Box :=
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (by
      have hkj : ((k j).natAbs : ℤ) ≤ r := Int.ofNat_le.mpr
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hk)
      omega)
  let F : (Fin M → Fin d → ℤ) → (Box → ℝ) := fun x k ↦
    (#(Finset.univ.filter fun i : Fin M ↦ x i = k.1) : ℝ)
  have hF_meas : Measurable F := Measurable.of_eval fun k ↦ by
    rw [show (fun x : Fin M → Fin d → ℤ ↦ F x k) =
        fun x ↦ ∑ i : Fin M, if x i = k.1 then (1 : ℝ) else 0 by ext x; simp [F]]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_of_countable fun z : Fin d → ℤ ↦ if z = k.1 then (1 : ℝ) else 0).comp
        (measurable_pi_apply i)
  have hc_bd : ∀ (i : Fin M) (x : Fin M → Fin d → ℤ) (y : Fin d → ℤ),
      ‖F x - F (Function.update x i y)‖ ≤ (fun _ : Fin M ↦ (1 : ℝ)) i := fun i x y ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hsum (z : Fin M → Fin d → ℤ) :
          F z k = ∑ j : Fin M, if z j = k.1 then (1 : ℝ) else 0 := by simp [F]
      have herase :
          ∑ j ∈ Finset.univ.erase i, (if Function.update x i y j = k.1 then (1 : ℝ) else 0) =
            ∑ j ∈ Finset.univ.erase i, (if x j = k.1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hsum x, hsum (Function.update x i y),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ if x j = k.1 then (1 : ℝ) else 0)
          (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ
          (fun j ↦ if Function.update x i y j = k.1 then (1 : ℝ) else 0)
          (Finset.mem_univ i),
        Function.update_self, herase, add_sub_add_right_eq_sub]
      split_ifs <;> norm_num
  have hX_meas : ∀ i : Fin M, AEMeasurable (X i) P := fun i ↦ (hX_law i).aemeasurable
  have hint_coord : ∀ k : Box, Integrable (fun ω ↦ F (fun i ↦ X i ω) k) P :=
    integrable_pi_iff.mp
      (integrable_pi_comp_of_norm_sub_update_le P hX_indep hX_meas hF_meas hc_bd)
  have hmean_eq (k : Box) : ∫ ω', F (fun i ↦ X i ω') k ∂P = (M : ℝ) * μₙ.real {k.1} := by
    let ind : (Fin d → ℤ) → ℝ := ({k.1} : Set (Fin d → ℤ)).indicator 1
    have hind_meas : Measurable ind := measurable_of_countable ind
    have hint_term (i : Fin M) : Integrable (fun ω' ↦ ind (X i ω')) P :=
      (integrable_const (1 : ℝ)).mono'
        (hind_meas.aestronglyMeasurable.comp_aemeasurable (hX_meas i))
        (Filter.Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs]; dsimp [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
    have hterm_int (i : Fin M) : ∫ ω', ind (X i ω') ∂P = μₙ.real {k.1} := by
      rw [← integral_map (hX_meas i) hind_meas.aestronglyMeasurable, (hX_law i).map_eq,
        integral_indicator_one (measurableSet_singleton k.1)]
    rw [show (fun ω' ↦ F (fun i ↦ X i ω') k) = fun ω' ↦ ∑ i : Fin M, ind (X i ω') by
          ext ω'; simp only [F, ind, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
            Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero],
      integral_finsetSum _ fun i _ ↦ hint_term i]
    simp_rw [hterm_int, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  let ε : ℝ := (δ₀ * c / 2) * (M : ℝ) / (n : ℝ) ^ ((d : ℝ) / 2)
  have hsub : {ω | ∃ k : Fin d → ℤ, (∑ j : Fin d, (k j).natAbs) ≤ r ∧
        (#(Finset.univ.filter fun i : Fin M ↦ X i ω = k) : ℝ) < ε} ⊆
      {ω | ε ≤ ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖} := by
    intro ω ⟨k, hk_sum, hk_lt⟩
    have hlow : (δ₀ * c) * (n : ℝ) ^ (-(d : ℝ) / 2) ≤ μₙ.real {k} :=
      (mul_le_mul_of_nonneg_left hdiag_n.1 hδ₀_pos.le).trans' (by rw [mul_assoc]) |>.trans
        (hball_n k ((Nat.cast_le.mpr hk_sum).trans hr_sqrt))
    let kb : Box := ⟨k, hmem_Box hk_sum⟩
    have hmean_ge : 2 * ε ≤ ∫ ω', F (fun i ↦ X i ω') kb ∂P := by
      rw [hmean_eq kb, show 2 * ε = (δ₀ * c) * (M : ℝ) / (n : ℝ) ^ ((d : ℝ) / 2) by
          dsimp [ε]; ring,
        div_eq_mul_inv, ← show (n : ℝ) ^ (-(d : ℝ) / 2) = ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ by
          rw [← Real.rpow_neg hn_pos.le]; congr 1; ring]
      nlinarith [hlow]
    have hdiff_ge : ε ≤ |(F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P) kb| := by
      rw [Pi.sub_apply, eval_integral hint_coord kb, abs_sub_comm]
      exact le_trans (by linarith [show F (fun i ↦ X i ω) kb < ε by simpa [F, kb] using hk_lt])
        (le_abs_self _)
    exact hdiff_ge.trans (by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P) kb)
  have hexp_eq : -ε ^ 2 / (2 * ∑ _i : Fin M, (1 : ℝ) ^ 2) =
      -(δ₀ * c) ^ 2 * (M : ℝ) / (8 * (n : ℝ) ^ d) := by
    have hrpow_sq : ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (n : ℝ) ^ d := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le,
        show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    dsimp [ε]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one, div_pow, mul_pow]
    have hnd_ne : ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2 ≠ 0 := (pow_pos hnd_pos 2).ne'
    calc -((δ₀ * c / 2) ^ 2 * (M : ℝ) ^ 2 / ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2) / (2 * (M : ℝ))
        = -((δ₀ * c) ^ 2 * (M : ℝ) / (8 * ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2)) := by
            field_simp [hM_pos.ne', hnd_ne]; ring
      _ = -(δ₀ * c) ^ 2 * (M : ℝ) / (8 * (n : ℝ) ^ d) := by rw [hrpow_sq]; ring
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((mcdiarmid_vector_inequality_fintype P hX_indep hX_meas hF_meas hc_bd
      (by positivity : 0 < ε)).trans_eq ?_)
  rw [Fintype.card_coe, card_lInfBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, hexp_eq]

end IndependentWalkConcentration

end Papers.arxiv_2108_04112
