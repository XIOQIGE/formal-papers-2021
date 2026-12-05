module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Papers.arxiv_2112_04992.ConfigObservables

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Bounded Pointwise Closure of Configuration Observables

Formalization of Proposition 2.9(ii) of Jasińska–Kozitsky: the bounded pointwise
(`bp`) closure of the linear span of $\mathcal{F}_\Theta$ equals all of $B_b(\widehat{\Gamma})$.

## Main declarations

- `Papers.arxiv_2112_04992.IsBpClosed`, `Papers.arxiv_2112_04992.bpClosure`,
  `Papers.arxiv_2112_04992.bpClosure_span_configObsFamily_eq_univ`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.3):
- Proposition 2.9(ii): `bpClosure_span_configObsFamily_eq_univ`.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Polynomial Topology

section BpClosure

/-- Predicate asserting that `S : Set (BoundedBorelMap E ℝ)` is closed under uniformly bounded
pointwise sequential limits (`bp`-closed). -/
def IsBpClosed {E : Type*} [MeasurableSpace E] (S : Set (BoundedBorelMap E ℝ)) : Prop :=
  ∀ (f : ℕ → BoundedBorelMap E ℝ) (g : BoundedBorelMap E ℝ),
    (∀ n, f n ∈ S) → (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) →
    (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 (g x))) → g ∈ S

/-- Definitional unfolding of `IsBpClosed`. -/
theorem isBpClosed_def {E : Type*} [MeasurableSpace E] (S : Set (BoundedBorelMap E ℝ)) :
    IsBpClosed S = ∀ (f : ℕ → BoundedBorelMap E ℝ) (g : BoundedBorelMap E ℝ),
      (∀ n, f n ∈ S) → (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) →
      (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 (g x))) → g ∈ S := by rfl

@[simp, grind =] theorem isBpClosed_iff {E : Type*} [MeasurableSpace E]
    {S : Set (BoundedBorelMap E ℝ)} :
    IsBpClosed S ↔ ∀ (f : ℕ → BoundedBorelMap E ℝ) (g : BoundedBorelMap E ℝ),
      (∀ n, f n ∈ S) → (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) →
      (∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 (g x))) → g ∈ S := by rfl

/-- Bounded pointwise closure (`bp`-closure) of `S : Set (BoundedBorelMap E ℝ)`. -/
def bpClosure {E : Type*} [MeasurableSpace E] (S : Set (BoundedBorelMap E ℝ)) :
    Set (BoundedBorelMap E ℝ) :=
  ⋂ (T : Set (BoundedBorelMap E ℝ)) (_ : S ⊆ T) (_ : IsBpClosed T), T

/-- Definitional unfolding of `bpClosure`. -/
theorem bpClosure_def {E : Type*} [MeasurableSpace E] (S : Set (BoundedBorelMap E ℝ)) :
    bpClosure S =
      ⋂ (T : Set (BoundedBorelMap E ℝ)) (_ : S ⊆ T) (_ : IsBpClosed T), T := by rfl

@[simp, grind =] theorem mem_bpClosure_iff {E : Type*} [MeasurableSpace E]
    {S : Set (BoundedBorelMap E ℝ)} {f : BoundedBorelMap E ℝ} :
    f ∈ bpClosure S ↔ ∀ T : Set (BoundedBorelMap E ℝ), S ⊆ T → IsBpClosed T → f ∈ T := by
  simp [bpClosure_def]

/-- Inclusion `S ⊆ bpClosure S`. -/
theorem subset_bpClosure {E : Type*} [MeasurableSpace E] (S : Set (BoundedBorelMap E ℝ)) :
    S ⊆ bpClosure S := fun _ hf ↦ mem_bpClosure_iff.mpr fun _ hST _ ↦ hST hf

/-- `bpClosure S` is itself `bp`-closed. -/
theorem isBpClosed_bpClosure {E : Type*} [MeasurableSpace E]
    (S : Set (BoundedBorelMap E ℝ)) : IsBpClosed (bpClosure S) := by
  intro f g hf hbd hpt
  rw [mem_bpClosure_iff]
  intro T hST hT
  exact hT f g (fun n ↦ (mem_bpClosure_iff.mp (hf n)) T hST hT) hbd hpt

/-- Minimality of `bpClosure S` among `bp`-closed supersets of `S`. -/
theorem bpClosure_minimal {E : Type*} [MeasurableSpace E] {S T : Set (BoundedBorelMap E ℝ)}
    (hST : S ⊆ T) (hT : IsBpClosed T) : bpClosure S ⊆ T :=
  fun _ hf ↦ (mem_bpClosure_iff.mp hf) T hST hT

private def bbmMul {E : Type*} [MeasurableSpace E] (f g : BoundedBorelMap E ℝ) :
    BoundedBorelMap E ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ f x * g x) (f.measurable.mul g.measurable)
    ⟨‖f‖ * ‖g‖, mul_nonneg (norm_nonneg f) (norm_nonneg g), fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
        (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x)
        (abs_nonneg _) (norm_nonneg f)⟩

private lemma bbmMul_apply {E : Type*} [MeasurableSpace E] (f g : BoundedBorelMap E ℝ)
    (x : E) : bbmMul f g x = f x * g x := by
  simp [bbmMul]

private lemma bbmMul_zero_left {E : Type*} [MeasurableSpace E] (g : BoundedBorelMap E ℝ) :
    bbmMul 0 g = 0 := by
  ext x; simp [bbmMul_apply]

private lemma bbmMul_zero_right {E : Type*} [MeasurableSpace E] (f : BoundedBorelMap E ℝ) :
    bbmMul f 0 = 0 := by
  ext x; simp [bbmMul_apply]

private lemma bbmMul_add_left {E : Type*} [MeasurableSpace E]
    (f₁ f₂ g : BoundedBorelMap E ℝ) :
    bbmMul (f₁ + f₂) g = bbmMul f₁ g + bbmMul f₂ g := by
  ext x; simp [bbmMul_apply, add_mul]

private lemma bbmMul_add_right {E : Type*} [MeasurableSpace E]
    (f g₁ g₂ : BoundedBorelMap E ℝ) :
    bbmMul f (g₁ + g₂) = bbmMul f g₁ + bbmMul f g₂ := by
  ext x; simp [bbmMul_apply, mul_add]

private lemma bbmMul_smul_left {E : Type*} [MeasurableSpace E] (c : ℝ)
    (f g : BoundedBorelMap E ℝ) :
    bbmMul (c • f) g = c • bbmMul f g := by
  ext x; simp [bbmMul_apply, mul_assoc]

private lemma bbmMul_smul_right {E : Type*} [MeasurableSpace E] (c : ℝ)
    (f g : BoundedBorelMap E ℝ) :
    bbmMul f (c • g) = c • bbmMul f g := by
  ext x; simp [bbmMul_apply]; ring

private lemma bbmMul_ofBoundedContinuousFunction {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (f g : E →ᵇ ℝ) :
    bbmMul (BoundedBorelMap.ofBoundedContinuousFunction f)
        (BoundedBorelMap.ofBoundedContinuousFunction g) =
      BoundedBorelMap.ofBoundedContinuousFunction (f * g) := by
  ext x; simp [bbmMul_apply]

private def bbmPow {E : Type*} [MeasurableSpace E] (f : BoundedBorelMap E ℝ) :
    ℕ → BoundedBorelMap E ℝ
  | 0 => BoundedBorelMap.const 1
  | n + 1 => bbmMul f (bbmPow f n)

private lemma bbmPow_apply {E : Type*} [MeasurableSpace E] (f : BoundedBorelMap E ℝ)
    (n : ℕ) (x : E) : bbmPow f n x = (f x) ^ n := by
  induction n with
  | zero => simp [bbmPow]
  | succ n ih => simp [bbmPow, bbmMul_apply, pow_succ', ih]

private def bbmPowSucc {E : Type*} [MeasurableSpace E] (f : BoundedBorelMap E ℝ) :
    ℕ → BoundedBorelMap E ℝ
  | 0 => f
  | n + 1 => bbmMul f (bbmPowSucc f n)

private lemma bbmPowSucc_apply {E : Type*} [MeasurableSpace E] (f : BoundedBorelMap E ℝ)
    (n : ℕ) (x : E) : bbmPowSucc f n x = (f x) ^ (n + 1) := by
  induction n with
  | zero => simp [bbmPowSucc]
  | succ n ih => simp [bbmPowSucc, bbmMul_apply, pow_succ', ih]

private def bbmIndicator {E : Type*} [MeasurableSpace E] (A : Set E) (hA : MeasurableSet A) :
    BoundedBorelMap E ℝ :=
  BoundedBorelMap.ofFunction (A.indicator 1) (measurable_const.indicator hA)
    ⟨1, zero_le_one, fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]⟩

private lemma bbmIndicator_apply {E : Type*} [MeasurableSpace E] (A : Set E)
    (hA : MeasurableSet A) (x : E) : bbmIndicator A hA x = A.indicator 1 x := by
  dsimp only [bbmIndicator]
  exact BoundedBorelMap.ofFunction_apply _ _ _ x

private lemma bbmIndicator_empty {E : Type*} [MeasurableSpace E] :
    bbmIndicator (∅ : Set E) MeasurableSet.empty = 0 := by
  ext x; simp [bbmIndicator_apply]

private lemma bbmIndicator_compl {E : Type*} [MeasurableSpace E] {A : Set E}
    (hA : MeasurableSet A) :
    bbmIndicator Aᶜ hA.compl = BoundedBorelMap.const 1 - bbmIndicator A hA := by
  ext x; by_cases hx : x ∈ A <;> simp [bbmIndicator_apply, hx]

private lemma bbmIndicator_inter {E : Type*} [MeasurableSpace E] {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    bbmIndicator (A ∩ B) (hA.inter hB) = bbmMul (bbmIndicator A hA) (bbmIndicator B hB) := by
  ext x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [bbmIndicator_apply, bbmMul_apply, hxA, hxB]

private def bbmCompBCF {E : Type*} [MeasurableSpace E] (ψ : ℝ →ᵇ ℝ)
    (g : BoundedBorelMap E ℝ) : BoundedBorelMap E ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ ψ (g x)) (ψ.continuous.measurable.comp g.measurable)
    ⟨‖ψ‖, norm_nonneg ψ, fun x ↦ by
      simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm (g x)⟩

private lemma bbmCompBCF_apply {E : Type*} [MeasurableSpace E] (ψ : ℝ →ᵇ ℝ)
    (g : BoundedBorelMap E ℝ) (x : E) : bbmCompBCF ψ g x = ψ (g x) := by
  dsimp only [bbmCompBCF]
  exact BoundedBorelMap.ofFunction_apply _ _ _ x

private lemma bbm_finset_sum_apply {E : Type*} [MeasurableSpace E] {ι : Type*}
    (s : Finset ι) (f : ι → BoundedBorelMap E ℝ) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, BoundedBorelMap.add_apply, ih]

private lemma bpClosure_add_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)} {f g : BoundedBorelMap E ℝ}
    (hf : f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    (hg : g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    f + g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  let M : Set (BoundedBorelMap E ℝ) := bpClosure (S : Set (BoundedBorelMap E ℝ))
  have hS_left : ∀ a ∈ S, ∀ b ∈ M, a + b ∈ M := fun a ha b hb ↦ by
    refine bpClosure_minimal (T := {b | a + b ∈ M})
      (fun b hbS ↦ subset_bpClosure _ (S.add_mem ha hbS)) ?_ hb
    intro u v hu ⟨C, hC⟩ hpt
    refine isBpClosed_bpClosure _ (fun n ↦ a + u n) (a + v) hu ⟨‖a‖ + C, fun n ↦ ?_⟩ fun x ↦ ?_
    · linarith [norm_add_le a (u n), hC n]
    · simpa using tendsto_const_nhds.add (hpt x)
  refine bpClosure_minimal (T := {a | a + g ∈ M})
    (fun a haS ↦ hS_left a haS g hg) ?_ hf
  intro u v hu ⟨C, hC⟩ hpt
  refine isBpClosed_bpClosure _ (fun n ↦ u n + g) (v + g) hu ⟨C + ‖g‖, fun n ↦ ?_⟩ fun x ↦ ?_
  · linarith [norm_add_le (u n) g, hC n]
  · simpa using (hpt x).add tendsto_const_nhds

private lemma bpClosure_smul_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)} (c : ℝ) {f : BoundedBorelMap E ℝ}
    (hf : f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    c • f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  let M : Set (BoundedBorelMap E ℝ) := bpClosure (S : Set (BoundedBorelMap E ℝ))
  refine bpClosure_minimal (T := {a | c • a ∈ M})
    (fun a ha ↦ subset_bpClosure _ (S.smul_mem c ha)) ?_ hf
  intro u v hu ⟨C, hC⟩ hpt
  refine isBpClosed_bpClosure _ (fun n ↦ c • u n) (c • v) hu ⟨|c| * C, fun n ↦ ?_⟩ fun x ↦ ?_
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)
  · simpa using (hpt x).const_mul c

private lemma bpClosure_sub_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)} {f g : BoundedBorelMap E ℝ}
    (hf : f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    (hg : g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    f - g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  exact bpClosure_add_mem hf (bpClosure_smul_mem (-1) hg)

private lemma bpClosure_mul_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (hSmul : ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S)
    {f g : BoundedBorelMap E ℝ} (hf : f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    (hg : g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    bbmMul f g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  let M : Set (BoundedBorelMap E ℝ) := bpClosure (S : Set (BoundedBorelMap E ℝ))
  have hS_left : ∀ a ∈ S, ∀ b ∈ M, bbmMul a b ∈ M := fun a ha b hb ↦ by
    refine bpClosure_minimal (T := {b | bbmMul a b ∈ M})
      (fun b hbS ↦ subset_bpClosure _ (hSmul a ha b hbS)) ?_ hb
    intro u v hu ⟨C, hC⟩ hpt
    refine isBpClosed_bpClosure _ (fun n ↦ bbmMul a (u n)) (bbmMul a v) hu
      ⟨‖a‖ * C, fun n ↦ ?_⟩ fun x ↦ ?_
    · refine (BoundedBorelMap.norm_le (mul_nonneg (norm_nonneg a)
        ((norm_nonneg (u 0)).trans (hC 0)))).mpr fun x ↦ ?_
      have ha_le : |a x| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm x
      have hu_le : |(u n) x| ≤ ‖u n‖ := by
        simpa [Real.norm_eq_abs] using (u n).norm_coe_le_norm x
      rw [bbmMul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ha_le (hu_le.trans (hC n)) (abs_nonneg _) (norm_nonneg a)
    · simpa [bbmMul_apply] using tendsto_const_nhds.mul (hpt x)
  refine bpClosure_minimal (T := {a | bbmMul a g ∈ M})
    (fun a ha ↦ hS_left a ha g hg) ?_ hf
  intro u v hu ⟨C, hC⟩ hpt
  refine isBpClosed_bpClosure _ (fun n ↦ bbmMul (u n) g) (bbmMul v g) hu
    ⟨C * ‖g‖, fun n ↦ ?_⟩ fun x ↦ ?_
  · refine (BoundedBorelMap.norm_le (mul_nonneg ((norm_nonneg (u 0)).trans (hC 0))
      (norm_nonneg g))).mpr fun x ↦ ?_
    have hu_le : |(u n) x| ≤ ‖u n‖ := by
      simpa [Real.norm_eq_abs] using (u n).norm_coe_le_norm x
    have hg_le : |g x| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
    rw [bbmMul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hu_le.trans (hC n)) hg_le (abs_nonneg _) ((norm_nonneg (u n)).trans (hC n))
  · simpa [bbmMul_apply] using (hpt x).mul tendsto_const_nhds

private lemma bpClosure_tendsto_norm {E : Type*} [MeasurableSpace E]
    {S : Set (BoundedBorelMap E ℝ)} {f : ℕ → BoundedBorelMap E ℝ} {g : BoundedBorelMap E ℝ}
    (hf : ∀ n, f n ∈ bpClosure S) (htend : Filter.Tendsto f Filter.atTop (𝓝 g)) :
    g ∈ bpClosure S := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend 1 zero_lt_one)
  let C : ℝ := ‖g‖ + 1 + ∑ k ∈ Finset.range N, ‖f k‖
  refine isBpClosed_bpClosure S f g hf ⟨C, fun n ↦ ?_⟩ fun x ↦ ?_
  · by_cases hn : N ≤ n
    · have hdist : ‖f n - g‖ < 1 := by simpa [dist_eq_norm] using hN n hn
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖f k‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      calc ‖f n‖ ≤ ‖f n - g‖ + ‖g‖ := norm_le_norm_sub_add (f n) g
        _ ≤ ‖g‖ + 1 := by linarith
        _ ≤ C := le_add_of_nonneg_right hsum_nn
    · have hle : ‖f n‖ ≤ ∑ k ∈ Finset.range N, ‖f k‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k))
          (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      have h1 : 0 ≤ ‖g‖ + 1 := by positivity
      linarith
  · have hcomp : Filter.Tendsto (fun n ↦ (BoundedBorelMap.evalCLM x) (f n))
        Filter.atTop (𝓝 ((BoundedBorelMap.evalCLM x) g)) :=
      ((BoundedBorelMap.evalCLM x).continuous.tendsto g).comp htend
    simpa only [BoundedBorelMap.evalCLM_apply] using hcomp

private lemma bpClosure_finset_sum {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)} {ι : Type*} (s : Finset ι)
    (f : ι → BoundedBorelMap E ℝ)
    (hf : ∀ i ∈ s, f i ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    (∑ i ∈ s, f i) ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subset_bpClosure _ S.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bpClosure_add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bpClosure_pow_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (hSmul : ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S)
    (h1 : BoundedBorelMap.const (1 : ℝ) ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    {f : BoundedBorelMap E ℝ} (hf : f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) (n : ℕ) :
    bbmPow f n ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  induction n with
  | zero => exact h1
  | succ n ih => exact bpClosure_mul_mem hSmul hf ih

private lemma bpClosure_powSucc_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (hSmul : ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S)
    {f : BoundedBorelMap E ℝ} (hf : f ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) (n : ℕ) :
    bbmPowSucc f n ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact bpClosure_mul_mem hSmul hf ih

private lemma bpClosure_compContinuous_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (hSmul : ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S)
    (h1 : BoundedBorelMap.const (1 : ℝ) ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    {g : BoundedBorelMap E ℝ} (hg : g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) (ψ : ℝ →ᵇ ℝ) :
    bbmCompBCF ψ g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  have hex : ∀ n : ℕ, ∃ p : ℝ[X],
      ∀ r ∈ Set.Icc (-‖g‖) ‖g‖, |p.eval r - ψ r| < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_polynomial_near_of_continuousOn (-‖g‖) ‖g‖ ψ
      ψ.continuous.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp using hex
  let approx : ℕ → BoundedBorelMap E ℝ := fun n ↦
    ∑ i ∈ Finset.range ((p n).natDegree + 1), (p n).coeff i • bbmPow g i
  have happrox_mem : ∀ n, approx n ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := fun n ↦
    bpClosure_finset_sum _ _ fun i _ ↦
      bpClosure_smul_mem _ (bpClosure_pow_mem hSmul h1 hg i)
  have happrox_eval : ∀ n x, approx n x = (p n).eval (g x) := fun n x ↦ by
    simp only [approx, bbm_finset_sum_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
      bbmPow_apply]
    exact (Polynomial.eval_eq_sum_range (g x)).symm
  have hnorm_le : ∀ n : ℕ, ‖approx n - bbmCompBCF ψ g‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    refine (BoundedBorelMap.norm_le (by positivity)).mpr fun x ↦ ?_
    have hgx : g x ∈ Set.Icc (-‖g‖) ‖g‖ :=
      Set.mem_Icc.mpr (abs_le.mp (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x))
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, happrox_eval, bbmCompBCF_apply]
    exact (hp n (g x) hgx).le
  refine bpClosure_tendsto_norm happrox_mem (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
  exact (hnorm_le n).trans_lt (hinv.trans_lt hN)

private lemma bpClosure_indicator_preimage_isOpen_mem {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (hSmul : ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S)
    (h1 : BoundedBorelMap.const (1 : ℝ) ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    {g : BoundedBorelMap E ℝ} (hg : g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    {U : Set ℝ} (hU : IsOpen U) (hmeas : MeasurableSet ((g : E → ℝ) ⁻¹' U)) :
    bbmIndicator ((g : E → ℝ) ⁻¹' U) hmeas ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  by_cases hUniv : U = Set.univ
  · subst hUniv
    have hconst : bbmIndicator ((g : E → ℝ) ⁻¹' Set.univ) hmeas = BoundedBorelMap.const 1 := by
      ext x; simp [bbmIndicator_apply]
    rw [hconst]
    exact h1
  · have hUc_ne : Uᶜ.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt Set.compl_empty_iff.mp hUniv)
    let ψ : ℕ → ℝ →ᵇ ℝ := fun n ↦
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun r ↦ min 1 ((n : ℝ) * Metric.infDist r Uᶜ))
        (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))) 1
        fun r ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n)
              Metric.infDist_nonneg))]
          exact min_le_left _ _
    have hcomp_mem : ∀ n, bbmCompBCF (ψ n) g ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) :=
      fun n ↦ bpClosure_compContinuous_mem hSmul h1 hg (ψ n)
    have hψ_bd : ∀ n r, |(ψ n) r| ≤ 1 := fun n r ↦ by
      change |min 1 ((n : ℝ) * Metric.infDist r Uᶜ)| ≤ 1
      rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n)
        Metric.infDist_nonneg))]
      exact min_le_left _ _
    have hcomp_bd : ∀ n, ‖bbmCompBCF (ψ n) g‖ ≤ 1 := fun n ↦
      (BoundedBorelMap.norm_le zero_le_one).mpr fun x ↦ by
        rw [bbmCompBCF_apply, Real.norm_eq_abs]
        exact hψ_bd n (g x)
    refine isBpClosed_bpClosure (S : Set (BoundedBorelMap E ℝ)) (fun n ↦ bbmCompBCF (ψ n) g)
      (bbmIndicator ((g : E → ℝ) ⁻¹' U) hmeas) hcomp_mem ⟨1, hcomp_bd⟩ fun x ↦ ?_
    rw [bbmIndicator_apply]
    by_cases hx : g x ∈ U
    · have hnot : g x ∉ Uᶜ := fun h ↦ h hx
      have hd_ne : Metric.infDist (g x) Uᶜ ≠ 0 :=
        mt (hU.isClosed_compl.mem_iff_infDist_zero hUc_ne).mpr hnot
      have hd_pos : 0 < Metric.infDist (g x) Uᶜ :=
        lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm
      rw [Set.indicator_of_mem (Set.mem_preimage.mpr hx), Pi.one_apply]
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Metric.infDist (g x) Uᶜ)⁻¹)
        fun n hn ↦ ?_
      have hceil : (Metric.infDist (g x) Uᶜ)⁻¹ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hmul1 : 1 ≤ (n : ℝ) * Metric.infDist (g x) Uᶜ := by
        calc (1 : ℝ) = (Metric.infDist (g x) Uᶜ)⁻¹ * Metric.infDist (g x) Uᶜ :=
              (inv_mul_cancel₀ hd_pos.ne').symm
          _ ≤ (n : ℝ) * Metric.infDist (g x) Uᶜ :=
              mul_le_mul_of_nonneg_right hceil hd_pos.le
      rw [bbmCompBCF_apply]
      change min 1 ((n : ℝ) * Metric.infDist (g x) Uᶜ) = 1
      exact min_eq_left hmul1
    · have hmem : g x ∈ Uᶜ := hx
      rw [Set.indicator_of_notMem (show x ∉ (g : E → ℝ) ⁻¹' U from hx)]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      rw [bbmCompBCF_apply]
      change min 1 ((n : ℝ) * Metric.infDist (g x) Uᶜ) = 0
      rw [Metric.infDist_zero_of_mem hmem, mul_zero]
      exact min_eq_right zero_le_one

private lemma bpClosure_indicator_of_generateFrom {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (h1 : BoundedBorelMap.const (1 : ℝ) ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)))
    {piSys : Set (Set E)}
    (h_eq : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom piSys)
    (h_inter : IsPiSystem piSys)
    (h_basic : ∀ s ∈ piSys, ∀ hs : MeasurableSet s,
      bbmIndicator s hs ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    ∀ A (hA : MeasurableSet A),
      bbmIndicator A hA ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
  refine MeasurableSpace.induction_on_inter h_eq h_inter ?_ ?_ ?_ ?_
  · rw [bbmIndicator_empty]
    exact subset_bpClosure _ S.zero_mem
  · intro t ht
    exact h_basic t ht _
  · intro t htm ih
    rw [bbmIndicator_compl htm]
    exact bpClosure_sub_mem h1 ih
  · intro f hdisj hfm ih
    let F : ℕ → BoundedBorelMap E ℝ := fun n ↦ ∑ i ∈ Finset.range n, bbmIndicator (f i) (hfm i)
    have hF_mem : ∀ n, F n ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := fun n ↦
      bpClosure_finset_sum _ _ fun i _ ↦ ih i
    have hF_eval : ∀ n x,
        F n x = (⋃ i ∈ Finset.range n, f i).indicator (1 : E → ℝ) x := fun n x ↦ by
      simp only [F, bbm_finset_sum_apply, bbmIndicator_apply]
      by_cases hex : ∃ i ∈ Finset.range n, x ∈ f i
      · rcases hex with ⟨i₀, hi₀, hxi₀⟩
        have hxU : x ∈ ⋃ i ∈ Finset.range n, f i := Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hxi₀⟩
        rw [Set.indicator_of_mem hxU, Pi.one_apply]
        rw [Finset.sum_eq_single i₀
          (fun j _ hji ↦ Set.indicator_of_notMem (fun hj ↦ disjoint_left.mp (hdisj hji) hj hxi₀) _)
          (fun hnot ↦ absurd hi₀ hnot)]
        exact Set.indicator_of_mem hxi₀ _
      · push Not at hex
        have hxU : x ∉ ⋃ i ∈ Finset.range n, f i := by
          simpa only [Set.mem_iUnion, not_exists] using hex
        rw [Set.indicator_of_notMem hxU]
        exact Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hex i hi) _
    have hF_bd : ∀ n, ‖F n‖ ≤ 1 := fun n ↦
      (BoundedBorelMap.norm_le zero_le_one).mpr fun x ↦ by
        rw [Real.norm_eq_abs, hF_eval n x]
        by_cases hx : x ∈ ⋃ i ∈ Finset.range n, f i
        · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_one]
        · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one
    refine isBpClosed_bpClosure (S : Set (BoundedBorelMap E ℝ)) F
      (bbmIndicator (⋃ i, f i) (MeasurableSet.iUnion hfm)) hF_mem ⟨1, hF_bd⟩ fun x ↦ ?_
    rw [bbmIndicator_apply]
    by_cases hx : x ∈ ⋃ i, f i
    · rcases Set.mem_iUnion.mp hx with ⟨i₀, hxi₀⟩
      rw [Set.indicator_of_mem hx, Pi.one_apply]
      refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun n hn ↦ ?_
      rw [hF_eval n x, Set.indicator_of_mem (Set.mem_iUnion₂.mpr
        ⟨i₀, Finset.mem_range.mpr (by omega), hxi₀⟩), Pi.one_apply]
    · rw [Set.indicator_of_notMem hx]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      rw [hF_eval n x, Set.indicator_of_notMem]
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨i, _, hxi⟩
      exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)

private lemma bpClosure_eq_univ_of_forall_indicator {E : Type*} [MeasurableSpace E]
    {S : Submodule ℝ (BoundedBorelMap E ℝ)}
    (hind : ∀ A (hA : MeasurableSet A),
      bbmIndicator A hA ∈ bpClosure (S : Set (BoundedBorelMap E ℝ))) :
    bpClosure (S : Set (BoundedBorelMap E ℝ)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun f ↦ ?_
  let sf : ℕ → MeasureTheory.SimpleFunc E ℝ := fun n ↦
    MeasureTheory.SimpleFunc.approxOn (f : E → ℝ) f.measurable Set.univ 0 (Set.mem_univ 0) n
  let bbmSf : ℕ → BoundedBorelMap E ℝ := fun n ↦
    BoundedBorelMap.ofFunction (sf n) (sf n).measurable
      ⟨2 * ‖f‖, by positivity, fun x ↦ by
        have h1 := MeasureTheory.SimpleFunc.norm_approxOn_zero_le f.measurable
          (Set.mem_univ (0 : ℝ)) x n
        have h2 : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
        linarith⟩
  have hbbmSf_eq : ∀ n, bbmSf n = ∑ c ∈ (sf n).range,
      c • bbmIndicator ((sf n) ⁻¹' {c}) ((sf n).measurableSet_fiber c) := fun n ↦ by
    ext x
    rw [bbm_finset_sum_apply]
    simp only [bbmSf, BoundedBorelMap.ofFunction_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
      bbmIndicator_apply]
    rw [Finset.sum_eq_single ((sf n) x)]
    · rw [Set.indicator_of_mem rfl, Pi.one_apply, mul_one]
    · intro c _ hc
      rw [Set.indicator_of_notMem (fun (h : (sf n) x = c) ↦ hc h.symm), mul_zero]
    · intro hnot
      exact absurd (MeasureTheory.SimpleFunc.mem_range_self (sf n) x) hnot
  have hbbmSf_mem : ∀ n, bbmSf n ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := fun n ↦ by
    rw [hbbmSf_eq n]
    exact bpClosure_finset_sum _ _ fun c _ ↦
      bpClosure_smul_mem c (hind _ ((sf n).measurableSet_fiber c))
  have hbbmSf_bd : ∀ n, ‖bbmSf n‖ ≤ 2 * ‖f‖ := fun n ↦
    (BoundedBorelMap.norm_le (by positivity)).mpr fun x ↦ by
      rw [BoundedBorelMap.ofFunction_apply]
      have h1 := MeasureTheory.SimpleFunc.norm_approxOn_zero_le f.measurable
        (Set.mem_univ (0 : ℝ)) x n
      linarith [f.norm_coe_le_norm x]
  refine isBpClosed_bpClosure (S : Set (BoundedBorelMap E ℝ)) bbmSf f hbbmSf_mem
    ⟨2 * ‖f‖, hbbmSf_bd⟩ fun x ↦ ?_
  simpa only [bbmSf, BoundedBorelMap.ofFunction_apply] using
    MeasureTheory.SimpleFunc.tendsto_approxOn f.measurable (Set.mem_univ (0 : ℝ))
      (by simp : f x ∈ closure (Set.univ : Set ℝ))

private lemma bbmMul_mem_span_configObsFamily {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    let S : Submodule ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
      Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ)
    ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S := by
  intro S f hf g hg
  induction hf using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨fa, hfa, rfl⟩
    induction hg using Submodule.span_induction with
    | mem b hb =>
      rcases hb with ⟨fb, hfb, rfl⟩
      rw [bbmMul_ofBoundedContinuousFunction]
      exact Submodule.subset_span ⟨fa * fb, configObsFamily_mul_mem V σ hfa hfb, rfl⟩
    | zero => rw [bbmMul_zero_right]; exact S.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [bbmMul_add_right]; exact S.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [bbmMul_smul_right]; exact S.smul_mem c ih
  | zero => rw [bbmMul_zero_left]; exact S.zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [bbmMul_add_left]; exact S.add_mem ih₁ ih₂
  | smul c _ _ ih => rw [bbmMul_smul_left]; exact S.smul_mem c ih

private lemma const_one_mem_bpClosure_span_configObsFamily {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [LocallyCompactSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    BoundedBorelMap.const (1 : ℝ) ∈ bpClosure (Submodule.span ℝ
      (BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ) :
      Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
  let S : Submodule ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
    Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ)
  let θ₀ : TestPotentialIdx := TestPotentialIdx.single (1, 1, 1)
  let f₀ : BoundedBorelMap (MarkedConfig V σ) ℝ := configObsBorel V σ θ₀
  have hf₀_mem : f₀ ∈ bpClosure (S : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    refine subset_bpClosure _ (Submodule.subset_span ?_)
    exact ⟨configObsBCF V σ θ₀, (mem_configObsFamily_iff V σ).mpr ⟨θ₀, rfl⟩,
      (configObsBorel_def V σ θ₀).symm⟩
  let P : ℕ → BoundedBorelMap (MarkedConfig V σ) ℝ := fun N ↦
    ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * ((N + 1).choose (k + 1) : ℝ)) • bbmPowSucc f₀ k
  have hP_mem : ∀ N, P N ∈ bpClosure (S : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := fun N ↦
    bpClosure_finset_sum _ _ fun k _ ↦
      bpClosure_smul_mem _ (bpClosure_powSucc_mem (bbmMul_mem_span_configObsFamily V σ) hf₀_mem k)
  have hP_eval : ∀ N γ, P N γ = 1 - (1 - f₀ γ) ^ (N + 1) := fun N γ ↦ by
    have hbin : (1 - f₀ γ) ^ (N + 1) =
        ∑ j ∈ Finset.range (N + 2), (-f₀ γ) ^ j * (1 : ℝ) ^ (N + 1 - j) *
          ((N + 1).choose j : ℝ) := by
      rw [sub_eq_add_neg, add_comm (1 : ℝ) (-f₀ γ)]
      exact add_pow (-f₀ γ) 1 (N + 1)
    rw [Finset.sum_range_succ'] at hbin
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right,
      Nat.cast_one] at hbin
    have hsum_eq : P N γ =
        -∑ k ∈ Finset.range (N + 1), (-f₀ γ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℝ) := by
      rw [bbm_finset_sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [BoundedBorelMap.smul_apply, smul_eq_mul, bbmPowSucc_apply,
        show -f₀ γ = (-1 : ℝ) * f₀ γ by ring, mul_pow, pow_succ]
      ring
    linarith
  have hP_bd : ∀ N, ‖P N‖ ≤ 1 := fun N ↦
    (BoundedBorelMap.norm_le zero_le_one).mpr fun γ ↦ by
      have hpos : 0 < f₀ γ := by
        simpa [f₀, configObsBorel_apply] using configObs_pos V σ θ₀ γ
      have hle : f₀ γ ≤ 1 := by
        simpa [f₀, configObsBorel_apply] using configObs_le_one V σ θ₀ γ
      have hpow_nn : 0 ≤ (1 - f₀ γ) ^ (N + 1) := pow_nonneg (sub_nonneg.mpr hle) _
      have hpow_le : (1 - f₀ γ) ^ (N + 1) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hle) (by linarith)
      rw [Real.norm_eq_abs, hP_eval N γ, abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      linarith
  refine isBpClosed_bpClosure (S : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) P
    (BoundedBorelMap.const 1) hP_mem ⟨1, hP_bd⟩ fun γ ↦ ?_
  have hpos : 0 < f₀ γ := by
    simpa [f₀, configObsBorel_apply] using configObs_pos V σ θ₀ γ
  have hle : f₀ γ ≤ 1 := by
    simpa [f₀, configObsBorel_apply] using configObs_le_one V σ θ₀ γ
  have hpow : Filter.Tendsto (fun N : ℕ ↦ (1 - f₀ γ) ^ (N + 1)) Filter.atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hle) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 - (1 - f₀ γ) ^ (N + 1)) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  simpa only [hP_eval, sub_zero, BoundedBorelMap.const_apply] using hlim

/-- Proposition 2.9(ii): $B_b(\widehat{\Gamma})$ is the $bp$-closure of the
linear span of $\mathcal{F}_\Theta$. -/
theorem bpClosure_span_configObsFamily_eq_univ {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    bpClosure (Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction ''
        configObsFamily V σ) : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) = Set.univ := by
  classical
  let E := MarkedConfig V σ
  let S : Submodule ℝ (BoundedBorelMap E ℝ) :=
    Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ)
  have hSmul : ∀ f ∈ S, ∀ g ∈ S, bbmMul f g ∈ S := bbmMul_mem_span_configObsFamily V σ
  have h1 : BoundedBorelMap.const (1 : ℝ) ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) :=
    const_one_mem_bpClosure_span_configObsFamily V σ
  let piSys : Set (Set E) :=
    {s : Set E | ∃ (T : Finset (E →ᵇ ℝ)) (U : (E →ᵇ ℝ) → Set ℝ),
      (↑T ⊆ configObsFamily V σ) ∧ (∀ f ∈ T, IsOpen (U f)) ∧
      s = ⋂ f ∈ T, (f : E → ℝ) ⁻¹' U f}
  have h_inter : IsPiSystem piSys := by
    rintro s₁ ⟨T₁, U₁, hT₁, hU₁, rfl⟩ s₂ ⟨T₂, U₂, hT₂, hU₂, rfl⟩ _
    refine ⟨T₁ ∪ T₂, fun f ↦
      (if f ∈ T₁ then U₁ f else Set.univ) ∩ (if f ∈ T₂ then U₂ f else Set.univ), ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hT₁ hT₂
    · intro f _
      refine IsOpen.inter ?_ ?_
      · by_cases hf₁ : f ∈ T₁
        · simp [hf₁, hU₁ f hf₁]
        · simp [hf₁, isOpen_univ]
      · by_cases hf₂ : f ∈ T₂
        · simp [hf₂, hU₂ f hf₂]
        · simp [hf₂, isOpen_univ]
    · ext γ
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
      constructor
      · rintro ⟨h₁, h₂⟩ f (hf₁ | hf₂)
        · refine ⟨by simpa [hf₁] using h₁ f hf₁, ?_⟩
          by_cases hf₂ : f ∈ T₂
          · simpa [hf₂] using h₂ f hf₂
          · simp [hf₂]
        · refine ⟨?_, by simpa [hf₂] using h₂ f hf₂⟩
          by_cases hf₁ : f ∈ T₁
          · simpa [hf₁] using h₁ f hf₁
          · simp [hf₁]
      · intro h
        refine ⟨fun f hf₁ ↦ ?_, fun f hf₂ ↦ ?_⟩
        · have hf := (h f (Or.inl hf₁)).1
          simpa [hf₁] using hf
        · have hf := (h f (Or.inr hf₂)).2
          simpa [hf₂] using hf
  have h_eq : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom piSys := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_configObsFamily V σ]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro s ⟨f, hf, U, hU, rfl⟩
      refine ⟨{f}, fun _ ↦ U, Finset.singleton_subset_set_iff.mpr hf, fun _ _ ↦ hU, ?_⟩
      ext γ; simp
    · rintro s ⟨T, U, _, hU, rfl⟩
      have hs_open : IsOpen (⋂ f ∈ T, (f : E → ℝ) ⁻¹' U f) :=
        isOpen_biInter_finset fun f hf ↦ (hU f hf).preimage f.continuous
      exact hs_open.measurableSet
  have h_basic : ∀ s ∈ piSys, ∀ hs : MeasurableSet s,
      bbmIndicator s hs ∈ bpClosure (S : Set (BoundedBorelMap E ℝ)) := by
    rintro s ⟨T, U, hT, hU, rfl⟩ hs
    revert hs
    induction T using Finset.induction_on with
    | empty =>
      intro hs
      have hconst : bbmIndicator (⋂ f ∈ (∅ : Finset (E →ᵇ ℝ)), (f : E → ℝ) ⁻¹' U f) hs =
          BoundedBorelMap.const 1 := by
        ext γ; simp [bbmIndicator_apply]
      rw [hconst]
      exact h1
    | insert f T hfT ih =>
      intro hs
      have hT_sub : (↑T : Set (E →ᵇ ℝ)) ⊆ configObsFamily V σ :=
        (Finset.coe_subset.mpr (Finset.subset_insert f T)).trans hT
      have hU_T : ∀ g ∈ T, IsOpen (U g) := fun g hg ↦ hU g (Finset.mem_insert_of_mem hg)
      have hf_fam : f ∈ configObsFamily V σ := hT (Finset.mem_coe.mpr (Finset.mem_insert_self f T))
      have hUf : IsOpen (U f) := hU f (Finset.mem_insert_self f T)
      have hA_meas : MeasurableSet
          ((BoundedBorelMap.ofBoundedContinuousFunction f : E → ℝ) ⁻¹' U f) :=
        (BoundedBorelMap.ofBoundedContinuousFunction f).measurable hUf.measurableSet
      have hB_meas : MeasurableSet (⋂ g ∈ T, (g : E → ℝ) ⁻¹' U g) :=
        (isOpen_biInter_finset fun g hg ↦ (hU_T g hg).preimage g.continuous).measurableSet
      have hsplit : (⋂ g ∈ insert f T, (g : E → ℝ) ⁻¹' U g) =
          ((BoundedBorelMap.ofBoundedContinuousFunction f : E → ℝ) ⁻¹' U f) ∩
            (⋂ g ∈ T, (g : E → ℝ) ⁻¹' U g) := by
        ext γ; simp [BoundedBorelMap.ofBoundedContinuousFunction_apply]
      have hA_mem : bbmIndicator
          ((BoundedBorelMap.ofBoundedContinuousFunction f : E → ℝ) ⁻¹' U f) hA_meas ∈
          bpClosure (S : Set (BoundedBorelMap E ℝ)) :=
        bpClosure_indicator_preimage_isOpen_mem hSmul h1
          (subset_bpClosure _ (Submodule.subset_span ⟨f, hf_fam, rfl⟩)) hUf hA_meas
      have hB_mem : bbmIndicator (⋂ g ∈ T, (g : E → ℝ) ⁻¹' U g) hB_meas ∈
          bpClosure (S : Set (BoundedBorelMap E ℝ)) :=
        ih hT_sub hU_T hB_meas
      have hind_eq : bbmIndicator (⋂ g ∈ insert f T, (g : E → ℝ) ⁻¹' U g) hs =
          bbmMul (bbmIndicator _ hA_meas) (bbmIndicator _ hB_meas) := by
        ext γ
        have heq : (⋂ g ∈ insert f T, (g : E → ℝ) ⁻¹' U g).indicator (1 : E → ℝ) γ =
            (((BoundedBorelMap.ofBoundedContinuousFunction f : E → ℝ) ⁻¹' U f) ∩
              (⋂ g ∈ T, (g : E → ℝ) ⁻¹' U g)).indicator (1 : E → ℝ) γ := by
          rw [hsplit]
        rw [bbmIndicator_apply, heq, ← bbmIndicator_apply _ (hA_meas.inter hB_meas),
          bbmIndicator_inter hA_meas hB_meas]
      rw [hind_eq]
      exact bpClosure_mul_mem hSmul hA_mem hB_mem
  exact bpClosure_eq_univ_of_forall_indicator
    (bpClosure_indicator_of_generateFrom h1 h_eq h_inter h_basic)

end BpClosure

end

end Papers.arxiv_2112_04992
