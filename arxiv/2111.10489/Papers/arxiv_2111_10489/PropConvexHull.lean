module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10489.BouligandJacobian

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Hull

/-!
# Clarke Jacobian Convex-Hull Characterization (`prop:convex-hull`) and Counterexamples

This module completes the Clarke Jacobian characterization from Section 3.2 of Dominic Yang,
Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems Involving Neural
Network Surrogates* (`arXiv:2111.10489v1`), proving `` and its
degeneracy counterexamples.

## Main declarations

* `Papers.arxiv_2111_10489.admissibleJacobianCLMs_subset_convexHull_vertexJacobianCLMs`,
  `Papers.arxiv_2111_10489.convexHull_admissibleJacobianCLMs_eq_convexHull_vertexJacobianCLMs`.
* `Papers.arxiv_2111_10489.clarkeJacobian_eq_convexHull_admissibleJacobianCLMs`
  and `clarkeJacobian_eq_convexHull_admissibleJacobianCLMs_of_isInGeneralPosition`.
* `Papers.arxiv_2111_10489.convex_admissibleJacobianCLMs_one_layer`,
  `Papers.arxiv_2111_10489.clarkeJacobian_eq_admissibleJacobianCLMs_one_layer`.
* `Papers.arxiv_2111_10489.counterexampleTwoLayerNet`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayerX`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayer_preAct`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayer_evalEuclidean`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayer_generalPosition`,
  `Papers.arxiv_2111_10489.counterexampleTwoLayer_scaledJacobian_formula`,
  `Papers.arxiv_2111_10489.exists_propConvexHull_counterexample`.
* `Papers.arxiv_2111_10489.exists_twoLayer_cancellation_counterexample`,
  `Papers.arxiv_2111_10489.exists_oneLayer_threeNeuron_counterexample`.

## Source correspondence

* Section 3.2 (`embedded.tex`, lines 134–156), ``:
  `clarkeJacobian_eq_convexHull_admissibleJacobianCLMs` (repaired convex-hull equality for
  arbitrary depth `L`), `clarkeJacobian_eq_admissibleJacobianCLMs_one_layer` (exact equality for
  depth `L = 1`), and `exists_propConvexHull_counterexample` (`L = 2` counterexample).
* Section 3.2 (`embedded.tex`, lines 163–176), degeneracy counterexamples without region
  nonemptiness: `exists_twoLayer_cancellation_counterexample` and
  `exists_oneLayer_threeNeuron_counterexample`.

## Formalization notes

See `Papers/arxiv_2111_10489/README.md#formalization-notes` for `` at
depth $L \ge 2$.
-/

public section

namespace Papers.arxiv_2111_10489

open Matrix Filter Set VariationalAnalysis
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Convex-Hull Characterization (`prop:convex-hull`) and Depth-1 Exactness -/

section PropConvexHull

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

private lemma scaledWeight_convex_comb (net : FeedforwardNet L width)
    {κ κ₀ κ₁ : (l : Fin L) → Fin (width l.succ) → ℝ} (l₀ : Fin L) {a b : ℝ}
    (h0 : ∀ i, κ l₀ i = a * κ₀ l₀ i + b * κ₁ l₀ i) :
    scaledWeight net κ l₀ = a • scaledWeight net κ₀ l₀ + b • scaledWeight net κ₁ l₀ := by
  ext r j
  simp only [scaledWeight_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0]
  ring

private lemma scaledJacobianPrefix_convex_comb (net : FeedforwardNet L width)
    (l₀ : Fin L) (i₀ : Fin (width l₀.succ))
    (κ_base : (l : Fin L) → Fin (width l.succ) → ℝ) (t : ℝ) :
    let κ : (l : Fin L) → Fin (width l.succ) → ℝ :=
      fun l i ↦ if ⟨l, i⟩ = (⟨l₀, i₀⟩ : (l : Fin L) × Fin (width l.succ)) then t else κ_base l i
    let κ₀ : (l : Fin L) → Fin (width l.succ) → ℝ :=
      fun l i ↦ if ⟨l, i⟩ = (⟨l₀, i₀⟩ : (l : Fin L) × Fin (width l.succ)) then 0 else κ_base l i
    let κ₁ : (l : Fin L) → Fin (width l.succ) → ℝ :=
      fun l i ↦ if ⟨l, i⟩ = (⟨l₀, i₀⟩ : (l : Fin L) × Fin (width l.succ)) then 1 else κ_base l i
    ∀ m : Fin (L + 1),
      scaledJacobianPrefix net κ m =
        (1 - t) • scaledJacobianPrefix net κ₀ m + t • scaledJacobianPrefix net κ₁ m := by
  intro κ κ₀ κ₁ m
  induction m using Fin.induction with
  | zero =>
    simp only [scaledJacobianPrefix_zero]
    rw [← add_smul, sub_add_cancel, one_smul]
  | succ l ih =>
    simp only [scaledJacobianPrefix_succ]
    by_cases hl : l = l₀
    · subst hl
      have heq0 :
          scaledJacobianPrefix net κ₀ l.castSucc = scaledJacobianPrefix net κ l.castSucc := by
        clear ih
        have hprefix : ∀ (k : Fin (L + 1)), k.val ≤ l.val →
            scaledJacobianPrefix net κ₀ k = scaledJacobianPrefix net κ k := by
          intro k hk
          induction k using Fin.induction with
          | zero => simp
          | succ m ihm =>
            simp only [scaledJacobianPrefix_succ]
            have hm_lt : m.val < l.val := hk
            have hm_ne : m ≠ l := fun h ↦ by subst h; exact Nat.lt_irrefl _ hm_lt
            have hweight : scaledWeight net κ₀ m = scaledWeight net κ m := by
              ext r j
              simp [κ₀, κ, hm_ne]
            rw [ihm hm_lt.le, hweight]
        exact hprefix l.castSucc (by simp)
      have heq1 :
          scaledJacobianPrefix net κ₁ l.castSucc = scaledJacobianPrefix net κ l.castSucc := by
        clear ih
        have hprefix : ∀ (k : Fin (L + 1)), k.val ≤ l.val →
            scaledJacobianPrefix net κ₁ k = scaledJacobianPrefix net κ k := by
          intro k hk
          induction k using Fin.induction with
          | zero => simp
          | succ m ihm =>
            simp only [scaledJacobianPrefix_succ]
            have hm_lt : m.val < l.val := hk
            have hm_ne : m ≠ l := fun h ↦ by subst h; exact Nat.lt_irrefl _ hm_lt
            have hweight : scaledWeight net κ₁ m = scaledWeight net κ m := by
              ext r j
              simp [κ₁, κ, hm_ne]
            rw [ihm hm_lt.le, hweight]
        exact hprefix l.castSucc (by simp)
      have hwt : scaledWeight net κ l =
          (1 - t) • scaledWeight net κ₀ l + t • scaledWeight net κ₁ l := by
        refine scaledWeight_convex_comb net l fun j ↦ ?_
        by_cases hj : j = i₀
        · subst hj; simp [κ, κ₀, κ₁]
        · have hne : (⟨l, j⟩ : (l : Fin L) × Fin (width l.succ)) ≠ ⟨l, i₀⟩ := fun h ↦
            hj (by simpa using h)
          simp only [κ, κ₀, κ₁, hne, ↓reduceIte]
          ring
      rw [hwt, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, heq0, heq1]
    · have hw0 : scaledWeight net κ₀ l = scaledWeight net κ l := by
        ext r j; simp [κ₀, κ, hl]
      have hw1 : scaledWeight net κ₁ l = scaledWeight net κ l := by
        ext r j; simp [κ₁, κ, hl]
      rw [ih, hw0, hw1, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

/-- Every factored Jacobian `scaledJacobianCLM net κ` with `IsAdmissibleScaling net x κ` belongs to
the convex hull of `vertexJacobianCLMs net x`. -/
theorem admissibleJacobianCLMs_subset_convexHull_vertexJacobianCLMs (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) :
    admissibleJacobianCLMs net x ⊆ convexHull ℝ (vertexJacobianCLMs net x) := by
  classical
  rintro _ ⟨κ, hκ, rfl⟩
  suffices h : ∀ (T : Finset ((l : Fin L) × Fin (width l.succ)))
      (α : (l : Fin L) → Fin (width l.succ) → ℝ),
      IsAdmissibleScaling net x α →
      (∀ p, p ∉ T → α p.1 p.2 = 0 ∨ α p.1 p.2 = 1) →
      scaledJacobianCLM net α ∈ convexHull ℝ (vertexJacobianCLMs net x) from
    h Finset.univ κ hκ fun p hp ↦ False.elim (hp (Finset.mem_univ p))
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro α hα hbin
    let N : Set ((l : Fin L) × Fin (width l.succ)) := {p | α p.1 p.2 = 1}
    have hmask : α = patternMask N := by
      ext l i
      rcases hbin ⟨l, i⟩ (Finset.notMem_empty _) with h0 | h1
      · have hnm : ⟨l, i⟩ ∉ N := fun h ↦ by
          change α l i = 1 at h
          linarith
        rw [h0, patternMask_apply_of_notMem hnm]
      · have hm : ⟨l, i⟩ ∈ N := h1
        rw [h1, patternMask_apply_of_mem hm]
    have hsub : activeNeurons net x ⊆ N := fun p hp ↦ hα.1 p.1 p.2 hp
    have hsup : N ⊆ activeNeurons net x ∪ zeroNeurons net x := fun p hp ↦ by
      rcases lt_trichotomy (net.preAct x p.1 p.2) 0 with hlt | heq | hgt
      · have h0 := hα.2.2 p.1 p.2 hlt
        change α p.1 p.2 = 1 at hp
        linarith
      · exact Or.inr heq
      · exact Or.inl hgt
    rw [hmask]
    exact subset_convexHull ℝ _ ⟨N, hsub, hsup, rfl⟩
  | @insert p₀ T hp₀ ih =>
    intro α hα hbin
    let t := α p₀.1 p₀.2
    let κ₀ : (l : Fin L) → Fin (width l.succ) → ℝ :=
      fun l i ↦ if ⟨l, i⟩ = p₀ then 0 else α l i
    let κ₁ : (l : Fin L) → Fin (width l.succ) → ℝ :=
      fun l i ↦ if ⟨l, i⟩ = p₀ then 1 else α l i
    by_cases hp0 : p₀ ∈ zeroNeurons net x
    · have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := hα.2.1 p₀.1 p₀.2 hp0
      have hκ₀_adm : IsAdmissibleScaling net x κ₀ := by
        refine ⟨fun l i ha ↦ ?_, fun l i hz ↦ ?_, fun l i hi ↦ ?_⟩
        · have hne : (⟨l, i⟩ : (l : Fin L) × Fin (width l.succ)) ≠ p₀ := fun h ↦
            Set.disjoint_left.mp (disjoint_activeNeurons_zeroNeurons net x) ha (h ▸ hp0)
          simp only [κ₀, hne, ↓reduceIte]; exact hα.1 l i ha
        · by_cases hpeq : ⟨l, i⟩ = p₀
          · simp only [κ₀, hpeq, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
          · simp only [κ₀, hpeq, ↓reduceIte]; exact hα.2.1 l i hz
        · have hne : (⟨l, i⟩ : (l : Fin L) × Fin (width l.succ)) ≠ p₀ := fun h ↦
            Set.disjoint_left.mp (disjoint_zeroNeurons_inactiveNeurons net x) (h ▸ hp0) hi
          simp only [κ₀, hne, ↓reduceIte]; exact hα.2.2 l i hi
      have hκ₁_adm : IsAdmissibleScaling net x κ₁ := by
        refine ⟨fun l i ha ↦ ?_, fun l i hz ↦ ?_, fun l i hi ↦ ?_⟩
        · have hne : (⟨l, i⟩ : (l : Fin L) × Fin (width l.succ)) ≠ p₀ := fun h ↦
            Set.disjoint_left.mp (disjoint_activeNeurons_zeroNeurons net x) ha (h ▸ hp0)
          simp only [κ₁, hne, ↓reduceIte]; exact hα.1 l i ha
        · by_cases hpeq : ⟨l, i⟩ = p₀
          · simp only [κ₁, hpeq, ↓reduceIte]; exact ⟨zero_le_one, le_rfl⟩
          · simp only [κ₁, hpeq, ↓reduceIte]; exact hα.2.1 l i hz
        · have hne : (⟨l, i⟩ : (l : Fin L) × Fin (width l.succ)) ≠ p₀ := fun h ↦
            Set.disjoint_left.mp (disjoint_zeroNeurons_inactiveNeurons net x) (h ▸ hp0) hi
          simp only [κ₁, hne, ↓reduceIte]; exact hα.2.2 l i hi
      have hmem₀ := ih κ₀ hκ₀_adm fun p hp ↦ by
        by_cases hpeq : p = p₀
        · left; simp [κ₀, hpeq]
        · have hnot : p ∉ insert p₀ T := fun h ↦ (Finset.mem_insert.mp h).elim hpeq hp
          simp only [κ₀, hpeq, ↓reduceIte]; exact hbin p hnot
      have hmem₁ := ih κ₁ hκ₁_adm fun p hp ↦ by
        by_cases hpeq : p = p₀
        · right; simp [κ₁, hpeq]
        · have hnot : p ∉ insert p₀ T := fun h ↦ (Finset.mem_insert.mp h).elim hpeq hp
          simp only [κ₁, hpeq, ↓reduceIte]; exact hbin p hnot
      have hcomb : scaledJacobianCLM net α =
          (1 - t) • scaledJacobianCLM net κ₀ + t • scaledJacobianCLM net κ₁ := by
        have hmat : scaledJacobian net α =
            (1 - t) • scaledJacobian net κ₀ + t • scaledJacobian net κ₁ := by
          have heq : α = fun l i ↦ if ⟨l, i⟩ = p₀ then t else α l i := by
            ext l i
            by_cases h : ⟨l, i⟩ = p₀
            · subst h; simp [t]
            · simp [h]
          conv_lhs => rw [heq]
          exact scaledJacobianPrefix_convex_comb net p₀.1 p₀.2 α t (Fin.last L)
        simp only [scaledJacobianCLM_def, hmat, Matrix.transpose_add, Matrix.transpose_smul,
          map_add, map_smul]
      rw [hcomb]
      exact (convex_convexHull ℝ (vertexJacobianCLMs net x)) hmem₀ hmem₁
        (sub_nonneg.mpr ht_icc.2) ht_icc.1 (sub_add_cancel 1 t)
    · have hα_bin : α p₀.1 p₀.2 = 0 ∨ α p₀.1 p₀.2 = 1 := by
        rcases lt_trichotomy (net.preAct x p₀.1 p₀.2) 0 with hlt | heq | hgt
        · exact Or.inl (hα.2.2 p₀.1 p₀.2 hlt)
        · exact False.elim (hp0 heq)
        · exact Or.inr (hα.1 p₀.1 p₀.2 hgt)
      refine ih α hα fun p hp ↦ ?_
      by_cases hpeq : p = p₀
      · subst hpeq; exact hα_bin
      · exact hbin p fun h ↦ (Finset.mem_insert.mp h).elim hpeq hp

/-- Unconditional convex-hull identity `conv(S) = conv(V)`: the convex hull of admissible factored
Jacobians equals the convex hull of the vertex Jacobians. -/
theorem convexHull_admissibleJacobianCLMs_eq_convexHull_vertexJacobianCLMs
    (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    convexHull ℝ (admissibleJacobianCLMs net x) = convexHull ℝ (vertexJacobianCLMs net x) :=
  le_antisymm
    (convexHull_min (admissibleJacobianCLMs_subset_convexHull_vertexJacobianCLMs net x)
      (convex_convexHull ℝ _))
    (convexHull_mono (vertexJacobianCLMs_subset_admissibleJacobianCLMs net x))

/-- Convex-hull identity for the Clarke generalized Jacobian at arbitrary depth `L`:
if `R(I^+(x) ∪ M)` is nonempty for every `M ⊆ I^0(x)`, then
`clarkeJacobian net.evalEuclidean x = convexHull ℝ (admissibleJacobianCLMs net x.ofLp)`. -/
theorem clarkeJacobian_eq_convexHull_admissibleJacobianCLMs (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hreg : ∀ M ⊆ zeroNeurons net x.ofLp,
      (activationRegion net (activeNeurons net x.ofLp ∪ M)).Nonempty) :
    clarkeJacobian net.evalEuclidean x = convexHull ℝ (admissibleJacobianCLMs net x.ofLp) := by
  rw [clarkeJacobian_def, bouligandJacobian_evalEuclidean_eq_vertexJacobianCLMs net x hreg,
    convexHull_admissibleJacobianCLMs_eq_convexHull_vertexJacobianCLMs]

/-- Under `IsZeroNeuronHyperplanesGeneralPosition net x`, the Clarke generalized Jacobian equals
`convexHull ℝ (admissibleJacobianCLMs net x.ofLp)`. -/
theorem clarkeJacobian_eq_convexHull_admissibleJacobianCLMs_of_isInGeneralPosition
    (net : FeedforwardNet L width) (x : EuclideanSpace ℝ (Fin (width 0)))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x) :
    clarkeJacobian net.evalEuclidean x = convexHull ℝ (admissibleJacobianCLMs net x.ofLp) :=
  clarkeJacobian_eq_convexHull_admissibleJacobianCLMs net x
    fun _ hM ↦ nonempty_activationRegion_of_isInGeneralPosition net x hgp hM

/-- For a 1-layer network (`L = 1`), `admissibleJacobianCLMs net x` is already convex. -/
theorem convex_admissibleJacobianCLMs_one_layer {width : Fin 2 → ℕ}
    (net : FeedforwardNet 1 width) (x : Fin (width 0) → ℝ) :
    Convex ℝ (admissibleJacobianCLMs net x) := by
  rintro _ ⟨κ₁, hκ₁, rfl⟩ _ ⟨κ₂, hκ₂, rfl⟩ a b ha hb hab
  let κ : (l : Fin 1) → Fin (width l.succ) → ℝ := fun l i ↦ a * κ₁ l i + b * κ₂ l i
  have hκ_adm : IsAdmissibleScaling net x κ := by
    refine ⟨fun l i h ↦ ?_, fun l i h ↦ ?_, fun l i h ↦ ?_⟩
    · simp only [κ, hκ₁.1 l i h, hκ₂.1 l i h, mul_one]; exact hab
    · obtain ⟨h1l, h1u⟩ := hκ₁.2.1 l i h
      obtain ⟨h2l, h2u⟩ := hκ₂.2.1 l i h
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [κ, hκ₁.2.2 l i h, hκ₂.2.2 l i h, mul_zero, add_zero]
  refine ⟨κ, hκ_adm, ?_⟩
  have hmat : scaledJacobian net κ = a • scaledJacobian net κ₁ + b • scaledJacobian net κ₂ := by
    have h1 : ∀ α : (l : Fin 1) → Fin (width l.succ) → ℝ,
        scaledJacobian net α = scaledWeight net α 0 := fun α ↦ by
      rw [scaledJacobian_def]
      exact (scaledJacobianPrefix_succ net α 0).trans (by
        ext i j
        simp [scaledJacobianPrefix_zero])
    rw [h1 κ, h1 κ₁, h1 κ₂]
    exact scaledWeight_convex_comb net 0 fun _ ↦ rfl
  simp only [scaledJacobianCLM_def, hmat, Matrix.transpose_add, Matrix.transpose_smul,
    map_add, map_smul]

/-- For depth `L = 1`, if `R(I^+(x) ∪ M)` is nonempty for every `M ⊆ I^0(x)`, then
`clarkeJacobian net.evalEuclidean x = admissibleJacobianCLMs net x.ofLp`. -/
theorem clarkeJacobian_eq_admissibleJacobianCLMs_one_layer {width : Fin 2 → ℕ}
    (net : FeedforwardNet 1 width) (x : EuclideanSpace ℝ (Fin (width 0)))
    (hreg : ∀ M ⊆ zeroNeurons net x.ofLp,
      (activationRegion net (activeNeurons net x.ofLp ∪ M)).Nonempty) :
    clarkeJacobian net.evalEuclidean x = admissibleJacobianCLMs net x.ofLp := by
  rw [clarkeJacobian_eq_convexHull_admissibleJacobianCLMs net x hreg]
  exact (convex_admissibleJacobianCLMs_one_layer net x.ofLp).convexHull_eq

end PropConvexHull

/-! ### 2. Multi-Layer Nonconvexity and Paper Degeneracy Counterexamples -/

section Counterexamples

/-- Two-layer ReLU counterexample network of architecture `(2, 2, 2)` with `W^0 = I`, `b^0 = 0`,
`W^1 = [[1, -1], [0, 1]]`, `b^1 = (1, -1)`. -/
def counterexampleTwoLayerNet : FeedforwardNet 2 (fun _ ↦ 2) where
  weight l :=
    if l = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
    else Matrix.of ![ ![1, -1], ![0, 1] ]
  bias l :=
    if l = 0 then 0 else ![1, -1]

/-- Evaluation point `x^* = (0, 1)` for `counterexampleTwoLayerNet`. -/
def counterexampleTwoLayerX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

@[simp, grind =]
lemma counterexampleTwoLayerX_zero : counterexampleTwoLayerX 0 = 0 := by rfl

@[simp, grind =]
lemma counterexampleTwoLayerX_one : counterexampleTwoLayerX 1 = 1 := by rfl

/-- Norm of `counterexampleTwoLayerX`. -/
theorem counterexampleTwoLayerX_norm : ‖counterexampleTwoLayerX‖ = 1 := by
  simp only [EuclideanSpace.norm_eq, counterexampleTwoLayerX, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  norm_num

private lemma counterexampleTwoLayerNet_weight_zero :
    counterexampleTwoLayerNet.weight 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Weight matrix at layer `1` of `counterexampleTwoLayerNet`. -/
lemma counterexampleTwoLayerNet_weight_one :
    counterexampleTwoLayerNet.weight 1 = Matrix.of ![ ![1, -1], ![0, 1] ] := by
  dsimp only [counterexampleTwoLayerNet]
  simp

private lemma counterexampleTwoLayerNet_bias_zero : counterexampleTwoLayerNet.bias 0 = 0 := rfl

private lemma counterexampleTwoLayerNet_bias_one : counterexampleTwoLayerNet.bias 1 = ![1, -1] := by
  dsimp only [counterexampleTwoLayerNet]
  simp

/-- Exact layerwise pre-activations of `counterexampleTwoLayerNet` at `counterexampleTwoLayerX`. -/
theorem counterexampleTwoLayer_preAct :
    counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 = 0 ∧
      counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 = 1 ∧
      counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 = 1 ∧
      counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 = 0 := by
  have hpre00 : counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 = 0 := by
    rw [FeedforwardNet.preAct_apply, show (0 : Fin 2).castSucc = 0 from rfl,
      FeedforwardNet.evalLayer_zero, dotProduct, Fin.sum_univ_two]
    simp [counterexampleTwoLayerNet_weight_zero, counterexampleTwoLayerNet_bias_zero]
  have hpre01 : counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 = 1 := by
    rw [FeedforwardNet.preAct_apply, show (0 : Fin 2).castSucc = 0 from rfl,
      FeedforwardNet.evalLayer_zero, dotProduct, Fin.sum_univ_two]
    simp [counterexampleTwoLayerNet_weight_zero, counterexampleTwoLayerNet_bias_zero]
  have heval10 : counterexampleTwoLayerNet.evalLayer counterexampleTwoLayerX.ofLp 1 0 = 0 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      FeedforwardNet.evalLayer_succ_eq_relu_preAct, hpre00]
    norm_num [Real.relu_def]
  have heval11 : counterexampleTwoLayerNet.evalLayer counterexampleTwoLayerX.ofLp 1 1 = 1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      FeedforwardNet.evalLayer_succ_eq_relu_preAct, hpre01]
    norm_num [Real.relu_def]
  have hpre10 : counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 = 1 := by
    rw [FeedforwardNet.preAct_apply, show (1 : Fin 2).castSucc = 1 from rfl, dotProduct,
      Fin.sum_univ_two]
    simp [counterexampleTwoLayerNet_weight_one, counterexampleTwoLayerNet_bias_one,
      heval10, heval11]
  have hpre11 : counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 = 0 := by
    rw [FeedforwardNet.preAct_apply, show (1 : Fin 2).castSucc = 1 from rfl, dotProduct,
      Fin.sum_univ_two]
    simp [counterexampleTwoLayerNet_weight_one, counterexampleTwoLayerNet_bias_one,
      heval10, heval11]
  exact ⟨hpre00, hpre01, hpre10, hpre11⟩

/-- Network output of `counterexampleTwoLayerNet` at `counterexampleTwoLayerX`. -/
theorem counterexampleTwoLayer_evalEuclidean :
    counterexampleTwoLayerNet.evalEuclidean counterexampleTwoLayerX = WithLp.toLp 2 ![1, 0] := by
  have hpre := counterexampleTwoLayer_preAct
  ext j
  fin_cases j
  · rw [FeedforwardNet.evalEuclidean_apply, FeedforwardNet.eval_eq_evalLayer_last,
      show Fin.last 2 = (1 : Fin 2).succ from rfl, FeedforwardNet.evalLayer_succ_eq_relu_preAct]
    change Real.relu (counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0) = ![1, 0] 0
    rw [hpre.2.2.1]; norm_num [Real.relu_def]
  · rw [FeedforwardNet.evalEuclidean_apply, FeedforwardNet.eval_eq_evalLayer_last,
      show Fin.last 2 = (1 : Fin 2).succ from rfl, FeedforwardNet.evalLayer_succ_eq_relu_preAct]
    change Real.relu (counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1) = ![1, 0] 1
    rw [hpre.2.2.2]; norm_num [Real.relu_def]

/-- `counterexampleTwoLayerNet` satisfies `IsZeroNeuronHyperplanesGeneralPosition` at
`counterexampleTwoLayerX`. -/
theorem counterexampleTwoLayer_generalPosition :
    IsZeroNeuronHyperplanesGeneralPosition counterexampleTwoLayerNet counterexampleTwoLayerX := by
  classical
  have hpre := counterexampleTwoLayer_preAct
  have hgp_zero : ∀ p : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp,
      p.1 = ⟨0, 0⟩ ∨ p.1 = ⟨1, 1⟩ := by
    rintro ⟨⟨l, i⟩, hp⟩
    rw [mem_zeroNeurons_iff] at hp
    fin_cases l <;> fin_cases i
    · left; rfl
    · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 = 0 at hp
      rw [hpre.2.1] at hp; norm_num at hp
    · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 = 0 at hp
      rw [hpre.2.2.1] at hp; norm_num at hp
    · right; rfl
  let a : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp →
      EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (patternPreActAffine counterexampleTwoLayerNet
      (activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp) p.1.1 p.1.2).1
  let b : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp → ℝ :=
    fun p ↦ (patternPreActAffine counterexampleTwoLayerNet
      (activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp) p.1.1 p.1.2).2
  have hx₀ : ∀ p, counterexampleTwoLayerX ∈ hyperplaneSet (a p) (b p) := fun p ↦
    mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons counterexampleTwoLayerNet
      Subset.rfl Set.subset_union_left p
  have ha_val : ∀ p : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp,
      a p = if p.1 = ⟨0, 0⟩ then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1] := by
    intro p
    rcases hgp_zero p with hp | hp
    · ext r
      simp only [hp, ↓reduceIte]
      fin_cases r <;>
      · simp [a, hp, patternPreActAffine_def, counterexampleTwoLayerNet_weight_zero]
    · ext r
      have hne : p.1 ≠ ⟨0, 0⟩ := by rw [hp]; decide
      simp only [hne, ↓reduceIte]
      have h00_not : (⟨0, 0⟩ : (l : Fin 2) × Fin 2) ∉
          activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp := by
        rw [mem_activeNeurons_iff, hpre.1]; norm_num
      have h01_mem : (⟨0, 1⟩ : (l : Fin 2) × Fin 2) ∈
          activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp := by
        rw [mem_activeNeurons_iff, hpre.2.1]; norm_num
      have hvec : scaledJacobianPrefix counterexampleTwoLayerNet
          (patternMask (activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp))
          (0 : Fin 2).succ *ᵥ (fun k ↦ counterexampleTwoLayerNet.weight 1 k 1) = ![0, 1] := by
        rw [scaledJacobianPrefix_succ, Fin.castSucc_zero, scaledJacobianPrefix_zero]
        ext q
        fin_cases q <;>
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00_not, h01_mem,
            counterexampleTwoLayerNet_weight_zero, counterexampleTwoLayerNet_weight_one]
      fin_cases r
      · change (patternPreActAffine counterexampleTwoLayerNet
            (activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp)
            p.1.1 p.1.2).1.ofLp 0 = ![0, 1] 0
        rw [hp]; dsimp only
        rw [patternPreActAffine_def]
        exact congrFun hvec 0
      · change (patternPreActAffine counterexampleTwoLayerNet
            (activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp)
            p.1.1 p.1.2).1.ofLp 1 = ![0, 1] 1
        rw [hp]; dsimp only
        rw [patternPreActAffine_def]
        exact congrFun hvec 1
  have hli : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h00_mem : (⟨0, 0⟩ : (l : Fin 2) × Fin 2) ∈
        zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp := by
      rw [mem_zeroNeurons_iff]; exact hpre.1
    have h11_mem : (⟨1, 1⟩ : (l : Fin 2) × Fin 2) ∈
        zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp := by
      rw [mem_zeroNeurons_iff]; exact hpre.2.2.2
    let p0 : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp :=
      ⟨⟨0, 0⟩, h00_mem⟩
    let p1 : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp :=
      ⟨⟨1, 1⟩, h11_mem⟩
    have hcoord0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hc
    have hcoord1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
    have hsum_eval :
        ∀ r : Fin 2, (∑ q : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp,
          c q • a q) r = (c p0) * (a p0 r) + (c p1) * (a p1 r) := by
      intro r
      have hp01 : p0 ≠ p1 := fun h ↦ by
        have h1 := congrArg (fun q ↦ q.1.1) h
        simp [p0, p1] at h1
      have huniv : (Finset.univ : Finset (zeroNeurons _ _)) = {p0, p1} := by
        ext q
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases hgp_zero q with hq | hq
        · left; exact Subtype.ext hq
        · right; exact Subtype.ext hq
      have hof : (∑ q : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp,
          c q • a q) r =
          ∑ q : zeroNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp,
            c q * (a q r) := by
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hof, huniv, Finset.sum_pair hp01]
    have hp0_val : a p0 = WithLp.toLp 2 ![1, 0] := by simpa [p0] using ha_val p0
    have hp1_val : a p1 = WithLp.toLp 2 ![0, 1] := by
      simpa [p1] using ha_val p1
    rw [hsum_eval 0, hp0_val, hp1_val] at hcoord0
    rw [hsum_eval 1, hp0_val, hp1_val] at hcoord1
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, zero_add] at hcoord0 hcoord1
    rcases hgp_zero p with hp | hp
    · have : p = p0 := Subtype.ext hp
      rw [this]; exact hcoord0
    · have : p = p1 := Subtype.ext hp
      rw [this]; exact hcoord1
  exact isInGeneralPosition_of_mem_iInter_of_linearIndependent hx₀ hli

/-- Exact matrix entry formula for `scaledJacobian counterexampleTwoLayerNet κ` whenever
`κ 0 1 = 1` and `κ 1 0 = 1`. -/
theorem counterexampleTwoLayer_scaledJacobian_formula
    {κ : (l : Fin 2) → Fin 2 → ℝ} (h01 : κ 0 1 = 1) (h10 : κ 1 0 = 1) :
    scaledJacobian counterexampleTwoLayerNet κ =
      Matrix.of ![ ![κ 0 0, -(κ 0 0 * κ 1 1)], ![0, κ 1 1] ] := by
  ext i j
  rw [scaledJacobian_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
    scaledJacobianPrefix_succ, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
    scaledJacobianPrefix_succ, Fin.castSucc_zero, scaledJacobianPrefix_zero]
  simp only [Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_two, scaledWeight_apply]
  fin_cases i <;> fin_cases j <;>
  · simp [counterexampleTwoLayerNet_weight_zero, counterexampleTwoLayerNet_weight_one, h01, h10]

private lemma counterexampleTwoLayer_mem_activeNeurons_iff (_l i : Fin 2) :
    (⟨_l, i⟩ : Σ _ : Fin 2, Fin 2) ∈
      activeNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp ↔
      (_l = 0 ∧ i = 1) ∨ (_l = 1 ∧ i = 0) := by
  have hpre := counterexampleTwoLayer_preAct
  rw [mem_activeNeurons_iff]
  fin_cases _l <;> fin_cases i
  · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 ↔ _
    rw [hpre.1]; norm_num
  · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 ↔ _
    rw [hpre.2.1]; norm_num
  · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 ↔ _
    rw [hpre.2.2.1]; norm_num
  · change 0 < counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 ↔ _
    rw [hpre.2.2.2]; norm_num

private lemma counterexampleTwoLayer_mem_inactiveNeurons_iff (_l i : Fin 2) :
    (⟨_l, i⟩ : Σ _ : Fin 2, Fin 2) ∈
      inactiveNeurons counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp ↔ False := by
  have hpre := counterexampleTwoLayer_preAct
  rw [mem_inactiveNeurons_iff]
  fin_cases _l <;> fin_cases i
  · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 0 < 0 ↔ False
    rw [hpre.1]; norm_num
  · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 0 1 < 0 ↔ False
    rw [hpre.2.1]; norm_num
  · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 0 < 0 ↔ False
    rw [hpre.2.2.1]; norm_num
  · change counterexampleTwoLayerNet.preAct counterexampleTwoLayerX.ofLp 1 1 < 0 ↔ False
    rw [hpre.2.2.2]; norm_num

/-- Nonconvexity counterexample for depth `L = 2`: there exists a 2-layer ReLU network and input
`x` satisfying `IsZeroNeuronHyperplanesGeneralPosition` (hence every `R(I^+(x) ∪ M)` is nonempty),
yet `admissibleJacobianCLMs net x.ofLp` is strictly smaller than
`clarkeJacobian net.evalEuclidean x`. -/
theorem exists_propConvexHull_counterexample :
    ∃ (width : Fin 3 → ℕ) (net : FeedforwardNet 2 width)
      (x : EuclideanSpace ℝ (Fin (width 0))),
      IsZeroNeuronHyperplanesGeneralPosition net x ∧
      (∀ M ⊆ zeroNeurons net x.ofLp,
        (activationRegion net (activeNeurons net x.ofLp ∪ M)).Nonempty) ∧
      admissibleJacobianCLMs net x.ofLp ⊂ clarkeJacobian net.evalEuclidean x := by
  refine ⟨fun _ ↦ 2, counterexampleTwoLayerNet, counterexampleTwoLayerX,
    counterexampleTwoLayer_generalPosition, ?_, ?_⟩
  · intro M hM
    exact nonempty_activationRegion_of_isInGeneralPosition counterexampleTwoLayerNet
      counterexampleTwoLayerX counterexampleTwoLayer_generalPosition hM
  · have hcj := clarkeJacobian_eq_convexHull_admissibleJacobianCLMs_of_isInGeneralPosition
      counterexampleTwoLayerNet counterexampleTwoLayerX counterexampleTwoLayer_generalPosition
    refine ⟨subset_convexHull ℝ _ |>.trans hcj.symm.subset, ?_⟩
    intro hsup
    let κA : (l : Fin 2) → Fin 2 → ℝ := fun l j ↦ if l = 1 ∧ j = 1 then 0 else 1
    let κB : (l : Fin 2) → Fin 2 → ℝ := fun l j ↦ if l = 0 ∧ j = 0 then 0 else 1
    have hκA : IsAdmissibleScaling counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp κA := by
      refine ⟨fun l i ha ↦ ?_, fun l i _ ↦ ?_, fun l i hi ↦ ?_⟩
      · rw [counterexampleTwoLayer_mem_activeNeurons_iff] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [κA]
      · by_cases h : l = 1 ∧ i = 1 <;> simp [κA, h]
      · exact False.elim ((counterexampleTwoLayer_mem_inactiveNeurons_iff l i).mp hi)
    have hκB : IsAdmissibleScaling counterexampleTwoLayerNet counterexampleTwoLayerX.ofLp κB := by
      refine ⟨fun l i ha ↦ ?_, fun l i _ ↦ ?_, fun l i hi ↦ ?_⟩
      · rw [counterexampleTwoLayer_mem_activeNeurons_iff] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [κB]
      · by_cases h : l = 0 ∧ i = 0 <;> simp [κB, h]
      · exact False.elim ((counterexampleTwoLayer_mem_inactiveNeurons_iff l i).mp hi)
    let Mmid := (1 / 2 : ℝ) • scaledJacobianCLM counterexampleTwoLayerNet κA +
      (1 / 2 : ℝ) • scaledJacobianCLM counterexampleTwoLayerNet κB
    have hMmid_cj : Mmid ∈ clarkeJacobian counterexampleTwoLayerNet.evalEuclidean
        counterexampleTwoLayerX := by
      rw [hcj]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ (admissibleJacobianCLMs counterexampleTwoLayerNet
          counterexampleTwoLayerX.ofLp) ⟨κA, hκA, rfl⟩)
        (subset_convexHull ℝ (admissibleJacobianCLMs counterexampleTwoLayerNet
          counterexampleTwoLayerX.ofLp) ⟨κB, hκB, rfl⟩)
        (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨κ, hκ, hκ_eq⟩ := hsup hMmid_cj
    have h01 : κ 0 1 = 1 :=
      hκ.1 0 1 ((counterexampleTwoLayer_mem_activeNeurons_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    have h10 : κ 1 0 = 1 :=
      hκ.1 1 0 ((counterexampleTwoLayer_mem_activeNeurons_iff 1 0).mpr (Or.inr ⟨rfl, rfl⟩))
    have hmat_eq :
        (euclideanCLMToMatrix 2 2 Mmid)ᵀ = scaledJacobian counterexampleTwoLayerNet κ := by
      rw [hκ_eq]
      exact (congrArg Matrix.transpose
        (euclideanCLMToMatrix_scaledJacobianCLM counterexampleTwoLayerNet κ)).trans
        (Matrix.transpose_transpose _)
    have h00_entry := congrFun (congrFun hmat_eq 0) 0
    have h11_entry := congrFun (congrFun hmat_eq 1) 1
    have h01_entry := congrFun (congrFun hmat_eq 0) 1
    have hm_formula := counterexampleTwoLayer_scaledJacobian_formula h01 h10
    have hmA := counterexampleTwoLayer_scaledJacobian_formula
      (by simp [κA] : κA 0 1 = 1) (by simp [κA] : κA 1 0 = 1)
    have hmB := counterexampleTwoLayer_scaledJacobian_formula
      (by simp [κB] : κB 0 1 = 1) (by simp [κB] : κB 1 0 = 1)
    have hMmid_mat : (euclideanCLMToMatrix 2 2 Mmid)ᵀ =
        (1 / 2 : ℝ) • scaledJacobian counterexampleTwoLayerNet κA +
          (1 / 2 : ℝ) • scaledJacobian counterexampleTwoLayerNet κB := by
      simp only [Mmid, map_add, map_smul, Matrix.transpose_add, Matrix.transpose_smul]
      exact congrArg₂ (fun A B ↦ (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)
        ((congrArg Matrix.transpose
          (euclideanCLMToMatrix_scaledJacobianCLM counterexampleTwoLayerNet κA)).trans
          (Matrix.transpose_transpose _))
        ((congrArg Matrix.transpose
          (euclideanCLMToMatrix_scaledJacobianCLM counterexampleTwoLayerNet κB)).trans
          (Matrix.transpose_transpose _))
    rw [hMmid_mat, hm_formula, hmA, hmB] at h00_entry h11_entry h01_entry
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, κA, κB] at h00_entry h11_entry h01_entry
    norm_num at h00_entry h11_entry h01_entry
    rcases h01_entry with h | h <;> linarith

private abbrev cancelWidth (l : Fin 3) : ℕ := (if l.val = 1 then 1 else 0) + 1

private def cancelWeight : (l : Fin 2) →
    Matrix (Fin (cancelWidth l.castSucc)) (Fin (cancelWidth l.succ)) ℝ
  | ⟨0, _⟩ => Matrix.of ![ ![1, 1] ]
  | ⟨1, _⟩ => Matrix.of ![ ![1], ![-1] ]

private def cancelNet : FeedforwardNet 2 cancelWidth where
  weight := cancelWeight
  bias _ := 0

/-- Two-layer cancellation counterexample without region nonemptiness: for
`DNN(x) = ReLU(x) - ReLU(x) = 0`, `clarkeJacobian net.evalEuclidean 0 = {0}`, while
`admissibleJacobianCLMs net 0` strictly contains nonzero operators (since `R({(0,0), (1,0)}) = ∅`).
-/
theorem exists_twoLayer_cancellation_counterexample :
    ∃ (width : Fin 3 → ℕ) (net : FeedforwardNet 2 width),
      clarkeJacobian net.evalEuclidean 0 = {0} ∧
      ∃ M ∈ admissibleJacobianCLMs net 0, M ∉ clarkeJacobian net.evalEuclidean 0 := by
  have hzero : cancelNet.evalEuclidean = 0 := by
    ext x j
    fin_cases j
    have hw000 : cancelWeight 0 0 0 = 1 := rfl
    have hw001 : cancelWeight 0 0 1 = 1 := rfl
    have hw100 : cancelWeight 1 0 0 = 1 := rfl
    have hw110 : cancelWeight 1 1 0 = -1 := rfl
    have he10 : cancelNet.evalLayer x.ofLp 1 0 = Real.relu (x.ofLp 0) := by
      change Real.relu (cancelNet.preAct x.ofLp 0 0) = Real.relu (x.ofLp 0)
      rw [FeedforwardNet.preAct_apply, dotProduct, Fin.sum_univ_succ]
      simp [cancelNet, hw000]
    have he11 : cancelNet.evalLayer x.ofLp 1 1 = Real.relu (x.ofLp 0) := by
      change Real.relu (cancelNet.preAct x.ofLp 0 1) = Real.relu (x.ofLp 0)
      rw [FeedforwardNet.preAct_apply, dotProduct, Fin.sum_univ_succ]
      simp [cancelNet, hw001]
    have hpre1 : cancelNet.preAct x.ofLp 1 0 = 0 := by
      rw [FeedforwardNet.preAct_apply, dotProduct]
      change cancelWeight 1 0 0 * cancelNet.evalLayer x.ofLp 1 0 +
          (cancelWeight 1 1 0 * cancelNet.evalLayer x.ofLp 1 1 + 0) + 0 = 0
      rw [he10, he11, hw100, hw110]
      ring
    change Real.relu (cancelNet.preAct x.ofLp 1 0) = 0
    rw [hpre1, Real.relu_zero]
  have hcj : clarkeJacobian cancelNet.evalEuclidean 0 = {0} := by
    rw [hzero]
    exact (hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1))
      (0 : EuclideanSpace ℝ (Fin 1))).clarkeJacobian_eq_singleton
  let κ : (l : Fin 2) → Fin (cancelWidth l.succ) → ℝ := fun l i ↦
    if l = 0 ∧ i = 1 then 0 else 1
  have hκ_adm : IsAdmissibleScaling cancelNet 0 κ := by
    have hw000 : cancelWeight 0 0 0 = 1 := rfl
    have hw001 : cancelWeight 0 0 1 = 1 := rfl
    have hw100 : cancelWeight 1 0 0 = 1 := rfl
    have hw110 : cancelWeight 1 1 0 = -1 := rfl
    have hpre0 : ∀ (l : Fin 2) (i : Fin (cancelWidth l.succ)), cancelNet.preAct 0 l i = 0 := by
      intro l i
      fin_cases l <;> fin_cases i
      · rw [FeedforwardNet.preAct_apply, dotProduct, Fin.sum_univ_succ]
        simp [cancelNet, hw000]
      · rw [FeedforwardNet.preAct_apply, dotProduct, Fin.sum_univ_succ]
        simp [cancelNet, hw001]
      · have h10 : cancelNet.evalLayer 0 1 0 = 0 := by
          change Real.relu (cancelNet.preAct 0 0 0) = 0
          rw [FeedforwardNet.preAct_apply, dotProduct, Fin.sum_univ_succ]
          simp [cancelNet, hw000, Real.relu_zero]
        have h11 : cancelNet.evalLayer 0 1 1 = 0 := by
          change Real.relu (cancelNet.preAct 0 0 1) = 0
          rw [FeedforwardNet.preAct_apply, dotProduct, Fin.sum_univ_succ]
          simp [cancelNet, hw001, Real.relu_zero]
        rw [FeedforwardNet.preAct_apply, dotProduct]
        change cancelWeight 1 0 0 * cancelNet.evalLayer 0 1 0 +
            (cancelWeight 1 1 0 * cancelNet.evalLayer 0 1 1 + 0) + 0 = 0
        rw [h10, h11]
        ring
    refine ⟨fun l i ha ↦ ?_, fun l i _ ↦ ?_, fun l i hi ↦ ?_⟩
    · rw [mem_activeNeurons_iff, hpre0] at ha
      exact False.elim (lt_irrefl _ ha)
    · by_cases h : l = 0 ∧ i = 1 <;> simp [κ, h]
    · rw [mem_inactiveNeurons_iff, hpre0] at hi
      exact False.elim (lt_irrefl _ hi)
  have hM_ne : scaledJacobianCLM cancelNet κ ≠ 0 := by
    intro h0
    have hw000 : cancelWeight 0 0 0 = 1 := rfl
    have hw001 : cancelWeight 0 0 1 = 1 := rfl
    have hw100 : cancelWeight 1 0 0 = 1 := rfl
    have hw110 : cancelWeight 1 1 0 = -1 := rfl
    have hmat : scaledJacobian cancelNet κ = 0 := by
      have h1 : (euclideanCLMToMatrix (cancelWidth 0) (cancelWidth (Fin.last 2))
          (scaledJacobianCLM cancelNet κ))ᵀ = 0 := by
        rw [h0, map_zero, Matrix.transpose_zero]
      rwa [euclideanCLMToMatrix_scaledJacobianCLM, Matrix.transpose_transpose] at h1
    have h00 := congrFun (congrFun hmat 0) 0
    rw [scaledJacobian_def, show Fin.last 2 = (1 : Fin 2).succ from rfl,
      scaledJacobianPrefix_succ, Matrix.mul_apply] at h00
    change scaledJacobianPrefix cancelNet κ ((0 : Fin 2).succ) 0 0 *
        scaledWeight cancelNet κ 1 0 0 +
      (scaledJacobianPrefix cancelNet κ ((0 : Fin 2).succ) 0 1 *
        scaledWeight cancelNet κ 1 1 0 + 0) = 0 at h00
    simp only [scaledJacobianPrefix_succ, Fin.castSucc_zero, scaledJacobianPrefix_zero,
      Matrix.one_mul, scaledWeight_apply, cancelNet, hw000, hw001, hw100, hw110] at h00
    simp [κ] at h00
  refine ⟨cancelWidth, cancelNet, hcj, scaledJacobianCLM cancelNet κ, ⟨κ, hκ_adm, rfl⟩, ?_⟩
  rw [hcj, Set.mem_singleton_iff]
  exact hM_ne

private abbrev threeNeuronWidth (l : Fin 2) : ℕ := l.val + 2

private def threeNeuronWeight : (l : Fin 1) →
    Matrix (Fin (threeNeuronWidth l.castSucc)) (Fin (threeNeuronWidth l.succ)) ℝ
  | ⟨0, _⟩ => Matrix.of ![ ![1, 0, 1], ![0, 1, 1] ]

private def threeNeuronNet : FeedforwardNet 1 threeNeuronWidth where
  weight := threeNeuronWeight
  bias _ := 0

private lemma not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ Real.relu 0 := by
  intro hr
  have hpos : HasDerivWithinAt Real.relu 1 (Set.Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ Real.relu_of_nonneg ht)
      Real.relu_zero
  have hneg : HasDerivWithinAt Real.relu 0 (Set.Iic 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ Real.relu_of_nonpos ht)
      Real.relu_zero
  have hr1 : deriv Real.relu 0 = 1 :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv _ hr.hasDerivAt.hasDerivWithinAt hpos
  have hr0 : deriv Real.relu 0 = 0 :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv _ hr.hasDerivAt.hasDerivWithinAt hneg
  linarith

/-- One-layer three-neuron zero-bias counterexample without general position: for
`W = [[1, 0, 1], [0, 1, 1]]` and zero bias at `0`, the activation regions `R({(0,0), (0,1)})` and
`R({(0,2)})` are empty, and the masked Jacobian for `{(0,0), (0,1)}` belongs to
`admissibleJacobianCLMs net 0 \ clarkeJacobian net.evalEuclidean 0`. -/
theorem exists_oneLayer_threeNeuron_counterexample :
    ∃ (width : Fin 2 → ℕ) (net : FeedforwardNet 1 width)
      (h0 : 0 < width (0 : Fin 1).succ) (h1 : 1 < width (0 : Fin 1).succ)
      (h2 : 2 < width (0 : Fin 1).succ),
      activationRegion net {(⟨0, ⟨0, h0⟩⟩ : (l : Fin 1) × Fin (width l.succ)), ⟨0, ⟨1, h1⟩⟩} = ∅ ∧
      activationRegion net {(⟨0, ⟨2, h2⟩⟩ : (l : Fin 1) × Fin (width l.succ))} = ∅ ∧
      ∃ M ∈ admissibleJacobianCLMs net 0, M ∉ clarkeJacobian net.evalEuclidean 0 := by
  have hpre : ∀ z : Fin 2 → ℝ,
      threeNeuronNet.preAct z 0 0 = z 0 ∧ threeNeuronNet.preAct z 0 1 = z 1 ∧
        threeNeuronNet.preAct z 0 2 = z 0 + z 1 := fun z ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
    · change (fun k ↦ threeNeuronNet.weight 0 k _) ⬝ᵥ z + threeNeuronNet.bias 0 _ = _
      rw [dotProduct, Fin.sum_univ_succ]
      simp [threeNeuronNet, threeNeuronWeight]
  have hempty12 :
      activationRegion threeNeuronNet
        {(⟨0, 0⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)), ⟨0, 1⟩} = ∅ := by
    ext z
    simp only [mem_activationRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have h0 : threeNeuronNet.preAct z.ofLp 0 0 > 0 := h1 0 0 (Or.inl rfl)
    have h1' : threeNeuronNet.preAct z.ofLp 0 1 > 0 := h1 0 1 (Or.inr rfl)
    have h2' : threeNeuronNet.preAct z.ofLp 0 2 < 0 := h2 0 2 (by simp)
    rw [(hpre z.ofLp).1] at h0
    rw [(hpre z.ofLp).2.1] at h1'
    rw [(hpre z.ofLp).2.2] at h2'
    linarith
  have hempty3 :
      activationRegion threeNeuronNet
        {(⟨0, 2⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ))} = ∅ := by
    ext z
    simp only [mem_activationRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have h0 : threeNeuronNet.preAct z.ofLp 0 0 < 0 := h2 0 0 (by simp)
    have h1' : threeNeuronNet.preAct z.ofLp 0 1 < 0 := h2 0 1 (by simp)
    have h2' : threeNeuronNet.preAct z.ofLp 0 2 > 0 := h1 0 2 rfl
    rw [(hpre z.ofLp).1] at h0
    rw [(hpre z.ofLp).2.1] at h1'
    rw [(hpre z.ofLp).2.2] at h2'
    linarith
  let Nbad : Set ((l : Fin 1) × Fin (threeNeuronWidth l.succ)) := {⟨0, 0⟩, ⟨0, 1⟩}
  have hzero0 : zeroNeurons threeNeuronNet 0 = Set.univ := by
    ext ⟨l, i⟩
    simp only [Set.mem_univ, iff_true, mem_zeroNeurons_iff]
    fin_cases l; fin_cases i
    · exact (hpre 0).1
    · exact (hpre 0).2.1
    · change threeNeuronNet.preAct 0 0 2 = 0
      rw [(hpre 0).2.2]
      simp
  have hsub0 : activeNeurons threeNeuronNet 0 ⊆ Nbad := by
    rintro ⟨l, i⟩ ha
    have hz : (⟨l, i⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∈
        zeroNeurons threeNeuronNet 0 := by simp [hzero0]
    exact False.elim (Set.disjoint_left.mp
      (disjoint_activeNeurons_zeroNeurons threeNeuronNet 0) ha hz)
  have hsup0 : Nbad ⊆ activeNeurons threeNeuronNet 0 ∪ zeroNeurons threeNeuronNet 0 :=
    fun _ _ ↦ Or.inr (by simp [hzero0])
  have hbad_adm : scaledJacobianCLM threeNeuronNet (patternMask Nbad) ∈
      admissibleJacobianCLMs threeNeuronNet 0 :=
    vertexJacobianCLMs_subset_admissibleJacobianCLMs threeNeuronNet 0 ⟨Nbad, hsub0, hsup0, rfl⟩
  have hbad_not_cj :
      scaledJacobianCLM threeNeuronNet (patternMask Nbad) ∉
        clarkeJacobian threeNeuronNet.evalEuclidean 0 := by
    have hdiff_nonzero : ∀ u : EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ threeNeuronNet.evalEuclidean u →
        u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 0 + u 1 ≠ 0 := by
      intro u hdiff
      have hline_diff (j : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
          DifferentiableAt ℝ (fun t : ℝ ↦ threeNeuronNet.evalEuclidean (u + t • v) j) 0 := by
        have hcomp : DifferentiableAt ℝ
            (fun t : ℝ ↦ threeNeuronNet.evalEuclidean (u + t • v)) 0 :=
          (by simpa only [zero_smul, add_zero] using hdiff :
              DifferentiableAt ℝ threeNeuronNet.evalEuclidean (u + (0 : ℝ) • v)).comp 0
            (DifferentiableAt.add (differentiableAt_const u) (differentiableAt_id.smul_const v))
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).differentiableAt).comp 0 hcomp
      have h0 : u 0 ≠ 0 := fun hu0 ↦ not_differentiableAt_relu_zero <| by
        have heq : (fun t : ℝ ↦
            threeNeuronNet.evalEuclidean (u + t • EuclideanSpace.single 0 1) 0) = Real.relu := by
          ext t
          change Real.relu (threeNeuronNet.preAct (u + t • EuclideanSpace.single 0 1).ofLp 0 0) =
            Real.relu t
          rw [(hpre _).1]
          simp [hu0]
        rw [← heq]
        exact hline_diff 0 (EuclideanSpace.single 0 1)
      have h1 : u 1 ≠ 0 := fun hu1 ↦ not_differentiableAt_relu_zero <| by
        have heq : (fun t : ℝ ↦
            threeNeuronNet.evalEuclidean (u + t • EuclideanSpace.single 1 1) 1) = Real.relu := by
          ext t
          change Real.relu (threeNeuronNet.preAct (u + t • EuclideanSpace.single 1 1).ofLp 0 1) =
            Real.relu t
          rw [(hpre _).2.1]
          simp [hu1]
        rw [← heq]
        exact hline_diff 1 (EuclideanSpace.single 1 1)
      have h2 : u 0 + u 1 ≠ 0 := fun hu2 ↦ not_differentiableAt_relu_zero <| by
        have heq : (fun t : ℝ ↦
            threeNeuronNet.evalEuclidean (u + t • EuclideanSpace.single 0 1) 2) = Real.relu := by
          ext t
          change Real.relu (threeNeuronNet.preAct (u + t • EuclideanSpace.single 0 1).ofLp 0 2) =
            Real.relu t
          rw [(hpre _).2.2]
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
            ↓reduceIte, smul_eq_mul, mul_one, one_ne_zero, mul_zero, add_zero]
          rw [show u 0 + t + u 1 = (u 0 + u 1) + t by ring, hu2, zero_add]
        rw [← heq]
        exact hline_diff 2 (EuclideanSpace.single 0 1)
      exact ⟨h0, h1, h2⟩
    let Φ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ (euclideanCLMToMatrix 2 3 M)ᵀ 0 0 +
          (euclideanCLMToMatrix 2 3 M)ᵀ 1 1 - (euclideanCLMToMatrix 2 3 M)ᵀ 0 2
        map_add' := fun M₁ M₂ ↦ by simp only [map_add, Matrix.transpose_add, Matrix.add_apply]; ring
        map_smul' := fun c M ↦ by
          simp only [map_smul, Matrix.transpose_smul, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring }
    have hΦ_cont : Continuous Φ := by
      have hcoord : ∀ i j, Continuous (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 3) ↦ (euclideanCLMToMatrix 2 3 M)ᵀ i j) := fun i j ↦ by
        simp only [Matrix.transpose_apply, euclideanCLMToMatrix_apply]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace.single i 1)).continuous)
      exact ((hcoord 0 0).add (hcoord 1 1)).sub (hcoord 0 2)
    have hΦ_formula : ∀ κ : (l : Fin 1) → Fin (threeNeuronWidth l.succ) → ℝ,
        Φ (scaledJacobianCLM threeNeuronNet κ) = κ 0 0 + κ 0 1 - κ 0 2 := fun κ ↦ by
      have hw00 : threeNeuronNet.weight 0 0 0 = 1 := rfl
      have hw11 : threeNeuronNet.weight 0 1 1 = 1 := rfl
      have hw02 : threeNeuronNet.weight 0 0 2 = 1 := rfl
      have hmat := euclideanCLMToMatrix_scaledJacobianCLM threeNeuronNet κ
      have h00 : scaledJacobianPrefix threeNeuronNet κ ((0 : Fin 1).succ) 0 0 =
          (euclideanCLMToMatrix (threeNeuronWidth 0) (threeNeuronWidth (Fin.last 1))
            (scaledJacobianCLM threeNeuronNet κ)) 0 0 :=
        (congrFun (congrFun hmat 0) 0).symm
      have h11 : scaledJacobianPrefix threeNeuronNet κ ((0 : Fin 1).succ) 1 1 =
          (euclideanCLMToMatrix (threeNeuronWidth 0) (threeNeuronWidth (Fin.last 1))
            (scaledJacobianCLM threeNeuronNet κ)) 1 1 :=
        (congrFun (congrFun hmat 1) 1).symm
      have h02 : scaledJacobianPrefix threeNeuronNet κ ((0 : Fin 1).succ) 0 2 =
          (euclideanCLMToMatrix (threeNeuronWidth 0) (threeNeuronWidth (Fin.last 1))
            (scaledJacobianCLM threeNeuronNet κ)) 2 0 :=
        (congrFun (congrFun hmat 2) 0).symm
      simp only [scaledJacobianPrefix_succ, Fin.castSucc_zero,
        scaledJacobianPrefix_zero, Matrix.one_mul, scaledWeight_apply,
        hw00, hw11, hw02] at h00 h11 h02
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply]
      change (euclideanCLMToMatrix (threeNeuronWidth 0) (threeNeuronWidth (Fin.last 1))
          (scaledJacobianCLM threeNeuronNet κ)) 0 0 +
        (euclideanCLMToMatrix (threeNeuronWidth 0) (threeNeuronWidth (Fin.last 1))
          (scaledJacobianCLM threeNeuronNet κ)) 1 1 -
        (euclideanCLMToMatrix (threeNeuronWidth 0) (threeNeuronWidth (Fin.last 1))
          (scaledJacobianCLM threeNeuronNet κ)) 2 0 = κ 0 0 + κ 0 1 - κ 0 2
      rw [← h00, ← h11, ← h02]
      ring
    have hΦ_diff : ∀ u, DifferentiableAt ℝ threeNeuronNet.evalEuclidean u →
        Φ (fderiv ℝ threeNeuronNet.evalEuclidean u) ≤ 1 := by
      intro u hu
      obtain ⟨hu0, hu1, hu2⟩ := hdiff_nonzero u hu
      let Nu := activeNeurons threeNeuronNet u.ofLp
      have hu_reg : u ∈ activationRegion threeNeuronNet Nu := by
        refine mem_activationRegion_iff.mpr ⟨fun l i hi ↦ ?_, fun l i hi ↦ ?_⟩
        · fin_cases l; exact mem_activeNeurons_iff.mp hi
        · fin_cases l
          change threeNeuronNet.preAct u.ofLp 0 i < 0
          have hne : threeNeuronNet.preAct u.ofLp 0 i ≠ 0 := by
            fin_cases i
            · have h0eq : (⟨0, by decide⟩ : Fin (threeNeuronWidth (0 : Fin 1).succ)) = 0 := by rfl
              rw [h0eq, (hpre u.ofLp).1]; exact hu0
            · have h1eq : (⟨1, by decide⟩ : Fin (threeNeuronWidth (0 : Fin 1).succ)) = 1 := by rfl
              rw [h1eq, (hpre u.ofLp).2.1]; exact hu1
            · have h2eq : (⟨2, by decide⟩ : Fin (threeNeuronWidth (0 : Fin 1).succ)) = 2 := by rfl
              rw [h2eq, (hpre u.ofLp).2.2]; exact hu2
          refine lt_of_le_of_ne ?_ hne
          by_contra hgt
          exact hi (mem_activeNeurons_iff.mpr (lt_of_not_ge hgt))
      rw [fderiv_evalEuclidean_of_mem_activationRegion threeNeuronNet hu_reg, hΦ_formula]
      have hm0 : patternMask Nu 0 0 = if 0 < u 0 then 1 else 0 := by
        by_cases h : 0 < u 0
        · have hm : (⟨0, 0⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∈ Nu := by
            rw [mem_activeNeurons_iff, (hpre u.ofLp).1]; exact h
          simp [hm, h]
        · have hm : (⟨0, 0⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∉ Nu := by
            rw [mem_activeNeurons_iff, (hpre u.ofLp).1]; exact h
          simp [hm, h]
      have hm1 : patternMask Nu 0 1 = if 0 < u 1 then 1 else 0 := by
        by_cases h : 0 < u 1
        · have hm : (⟨0, 1⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∈ Nu := by
            rw [mem_activeNeurons_iff, (hpre u.ofLp).2.1]; exact h
          simp [hm, h]
        · have hm : (⟨0, 1⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∉ Nu := by
            rw [mem_activeNeurons_iff, (hpre u.ofLp).2.1]; exact h
          simp [hm, h]
      have hm2 : patternMask Nu 0 2 = if 0 < u 0 + u 1 then 1 else 0 := by
        by_cases h : 0 < u 0 + u 1
        · have hm : (⟨0, 2⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∈ Nu := by
            rw [mem_activeNeurons_iff, (hpre u.ofLp).2.2]; exact h
          simp [hm, h]
        · have hm : (⟨0, 2⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∉ Nu := by
            rw [mem_activeNeurons_iff, (hpre u.ofLp).2.2]; exact h
          simp [hm, h]
      rw [hm0, hm1, hm2]
      split_ifs <;> linarith
    have hΦ_cj : ∀ M ∈ clarkeJacobian threeNeuronNet.evalEuclidean 0, Φ M ≤ 1 := by
      have hconv : Convex ℝ {M | Φ M ≤ 1} := (convex_Iic (1 : ℝ)).linear_preimage Φ
      refine fun M hM ↦ convexHull_min ?_ hconv hM
      rintro M ⟨u, _, hud, huf⟩
      exact le_of_tendsto ((hΦ_cont.tendsto M).comp huf) (Filter.Eventually.of_forall fun k ↦
        hΦ_diff (u k) (hud k))
    intro hmem
    have hle := hΦ_cj _ hmem
    have hval : Φ (scaledJacobianCLM threeNeuronNet (patternMask Nbad)) = 2 := by
      rw [hΦ_formula]
      have hm0 : (⟨0, 0⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∈ Nbad := Or.inl rfl
      have hm1 : (⟨0, 1⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∈ Nbad := Or.inr rfl
      have hn2 : (⟨0, 2⟩ : (l : Fin 1) × Fin (threeNeuronWidth l.succ)) ∉ Nbad := by simp [Nbad]
      rw [patternMask_apply_of_mem hm0, patternMask_apply_of_mem hm1,
        patternMask_apply_of_notMem hn2]
      norm_num
    linarith
  exact ⟨threeNeuronWidth, threeNeuronNet, by decide, by decide, by decide, hempty12, hempty3,
    scaledJacobianCLM threeNeuronNet (patternMask Nbad), hbad_adm, hbad_not_cj⟩

end Counterexamples

end Papers.arxiv_2111_10489
