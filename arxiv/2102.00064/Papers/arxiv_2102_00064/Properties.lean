module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_00064.Chains

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selected Properties of the Choquet–Sugeno-Like Operator

This module formalizes the first part of Section 5 of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- the seven canonical kernels `kernelL1`–`kernelL7` ($\mathrm{L}_1$–$\mathrm{L}_7$);
- zero-preservation (`choquetSugenoOp_zero`) and kernel checks for $\mathrm{L}_1$–$\mathrm{L}_7$;
- monotonicity (`choquetSugenoOp_mono`, `choquetSugenoOp_mono_of_finite`) and kernel checks for
  $\mathrm{L}_2$–$\mathrm{L}_4$;
- positive homogeneity (`choquetSugenoOp_smul`, `choquetSugenoOp_smul_of_finite`) and kernel
  checks for $\mathrm{L}_1$–$\mathrm{L}_7$;
- subadditivity with both sharp repairs (`choquetSugenoOp_add_le`,
  `choquetSugenoOp_add_le_of_additive`), a `Fin 3` counterexample (`ex_prop57_not_subadditive`),
  and kernel checks for $\mathrm{L}_1$–$\mathrm{L}_6$;
- convexity with both sharp repairs (`choquetSugenoOp_convexComb_le`,
  `choquetSugenoOp_convexComb_le_of_affine`), a `Fin 3` counterexample (`ex_prop59_not_convex`),
  and kernel checks for $\mathrm{L}_1$–$\mathrm{L}_5$.

Idempotency characterizations, their six kernel specializations, and the joint non-vacuity witness
are formalized in `Papers.«arxiv-2102.00064».Idempotency`.

## Main declarations

- `kernelL1`–`kernelL7`: the seven canonical kernels $\mathrm{L}_1$–$\mathrm{L}_7$.
- `choquetSugenoOp_zero`, `choquetSugenoOp_mono`, `choquetSugenoOp_smul`: zero-preservation,
  monotonicity, and positive homogeneity.
- `choquetSugenoOp_add_le`, `choquetSugenoOp_add_le_of_additive`, `ex_prop57_not_subadditive`:
  repaired subadditivity theorems and counterexample.
- `choquetSugenoOp_convexComb_le`, `choquetSugenoOp_convexComb_le_of_affine`,
  `ex_prop59_not_convex`: repaired convexity theorems and counterexample.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- Section 5 (`lines 1061--1069`): `kernelL1`–`kernelL7`.
- Proposition 5.1 (`\label{pro:5.1}`) and Example 5.2 (`lines 1080--1095`): `choquetSugenoOp_zero`,
  `kernelL1_zero`–`kernelL7_zero`, `kernelL6_zero_of_isDissimilarity`.
- Proposition 5.3 (`\label{pro:5.3}`) and Example 5.4 (`lines 1099--1108`): `choquetSugenoOp_mono`,
  `choquetSugenoOp_mono_of_finite`, `kernelL2_mono`, `kernelL3_mono`, `kernelL4_mono`.
- Proposition 5.5 (`\label{pro:5.7}`) and Example 5.6 (`lines 1115--1129`):
  `choquetSugenoOp_smul`, `choquetSugenoOp_smul_of_finite`, `kernelL1_one_smul`,
  `kernelL2_smul`–`kernelL7_smul`.
- Proposition 5.7 (`\label{P1}`) and Example 5.8 (`lines 1134--1148`):
  `choquetSugenoOp_add_le`, `choquetSugenoOp_add_le_of_finite`,
  `choquetSugenoOp_add_le_of_additive`, `choquetSugenoOp_add_le_of_additive_of_finite`,
  `ex_prop57_not_subadditive`, `kernelL1_one_subadd`, `kernelL2_subadd`–`kernelL6_subadd`.
- Proposition 5.9 (`\label{convexity}`) and Example 5.10 (`lines 1152--1166`):
  `choquetSugenoOp_convexComb_le`, `choquetSugenoOp_convexComb_le_of_finite`,
  `choquetSugenoOp_convexComb_le_of_affine`, `choquetSugenoOp_convexComb_le_of_affine_of_finite`,
  `ex_prop59_not_convex`, `kernelL1_convex`–`kernelL5_convex`.

## Formalization notes

Two statement discrepancies in `arXiv:2102.00064v1` are resolved in this module with sharp repairs
and finite-space counterexamples:

1. Proposition 5.7 (`\label{P1}`, `lines 1134--1138`): subadditivity of the FCAs and kernel does
   not imply subadditivity of the operator without monotonicity of $\mathrm{L}$ or additivity of
   the FCAs (`ex_prop57_not_subadditive`, `choquetSugenoOp_add_le`,
   `choquetSugenoOp_add_le_of_additive`).
2. Proposition 5.9 (`\label{convexity}`, `lines 1152--1155`): convexity of the FCAs and kernel
   does not imply convexity of the operator without monotonicity of $\mathrm{L}$ or affinity of the
   FCAs (`ex_prop59_not_convex`, `choquetSugenoOp_convexComb_le`,
   `choquetSugenoOp_convexComb_le_of_affine`).
-/

public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Kernels $\mathrm{L}_1$–$\mathrm{L}_7$ -/

section Kernels

/-- Kernel $\mathrm{L}_1(x, y, z, w) = |x - y|^p$ parameterized by exponent `p : ℝ`. -/
noncomputable def kernelL1 (p : ℝ) (x y _z _w : ℝ) : ℝ := |x - y| ^ p

/-- Definitional unfolding of `kernelL1`. -/
theorem kernelL1_def (p : ℝ) : kernelL1 p = fun x y _ _ ↦ |x - y| ^ p := by rfl

/-- Evaluation of `kernelL1`. -/
@[simp, grind =]
theorem kernelL1_apply (p x y z w : ℝ) : kernelL1 p x y z w = |x - y| ^ p := by rfl

/-- Kernel $\mathrm{L}_2(x, y, z, w) = x \circ z$ associated with a binary operation `op`. -/
def kernelL2 (op : ℝ → ℝ → ℝ) (x _y z _w : ℝ) : ℝ := op x z

/-- Definitional unfolding of `kernelL2`. -/
theorem kernelL2_def (op : ℝ → ℝ → ℝ) : kernelL2 op = fun x _ z _ ↦ op x z := by rfl

/-- Evaluation of `kernelL2`. -/
@[simp, grind =]
theorem kernelL2_apply (op : ℝ → ℝ → ℝ) (x y z w : ℝ) : kernelL2 op x y z w = op x z := by rfl

/-- Kernel $\mathrm{L}_3(x, y, z, w) = y \circ w$ associated with a binary operation `op`. -/
def kernelL3 (op : ℝ → ℝ → ℝ) (_x y _z w : ℝ) : ℝ := op y w

/-- Definitional unfolding of `kernelL3`. -/
theorem kernelL3_def (op : ℝ → ℝ → ℝ) : kernelL3 op = fun _ y _ w ↦ op y w := by rfl

/-- Evaluation of `kernelL3`. -/
@[simp, grind =]
theorem kernelL3_apply (op : ℝ → ℝ → ℝ) (x y z w : ℝ) : kernelL3 op x y z w = op y w := by rfl

/-- Kernel $\mathrm{L}_4(x, y, z, w) = x \circ (z - w)_+$ associated with `op`. -/
def kernelL4 (op : ℝ → ℝ → ℝ) (x _y z w : ℝ) : ℝ := op x (posPart (z - w))

/-- Definitional unfolding of `kernelL4`. -/
theorem kernelL4_def (op : ℝ → ℝ → ℝ) :
    kernelL4 op = fun x _ z w ↦ op x (posPart (z - w)) := by rfl

/-- Evaluation of `kernelL4`. -/
@[simp, grind =]
theorem kernelL4_apply (op : ℝ → ℝ → ℝ) (x y z w : ℝ) :
    kernelL4 op x y z w = op x (posPart (z - w)) := by rfl

/-- Kernel $\mathrm{L}_5(x, y, z, w) = (x - y)_+ \circ z$ associated with `op`. -/
def kernelL5 (op : ℝ → ℝ → ℝ) (x y z _w : ℝ) : ℝ := op (posPart (x - y)) z

/-- Definitional unfolding of `kernelL5`. -/
theorem kernelL5_def (op : ℝ → ℝ → ℝ) :
    kernelL5 op = fun x y z _ ↦ op (posPart (x - y)) z := by rfl

/-- Evaluation of `kernelL5`. -/
@[simp, grind =]
theorem kernelL5_apply (op : ℝ → ℝ → ℝ) (x y z w : ℝ) :
    kernelL5 op x y z w = op (posPart (x - y)) z := by rfl

/-- Kernel $\mathrm{L}_6(x, y, z, w) = \delta(x, y) \circ z$ associated with `op` and `δ`. -/
def kernelL6 (op δ : ℝ → ℝ → ℝ) (x y z _w : ℝ) : ℝ := op (δ x y) z

/-- Definitional unfolding of `kernelL6`. -/
theorem kernelL6_def (op δ : ℝ → ℝ → ℝ) : kernelL6 op δ = fun x y z _ ↦ op (δ x y) z := by rfl

/-- Evaluation of `kernelL6`. -/
@[simp, grind =]
theorem kernelL6_apply (op δ : ℝ → ℝ → ℝ) (x y z w : ℝ) :
    kernelL6 op δ x y z w = op (δ x y) z := by rfl

/-- Kernel $\mathrm{L}_7(x, y, z, w) = \mathrm{F}_1(x, z) - \mathrm{F}_2(y, z)$. -/
def kernelL7 (F₁ F₂ : ℝ → ℝ → ℝ) (x y z _w : ℝ) : ℝ := F₁ x z - F₂ y z

/-- Definitional unfolding of `kernelL7`. -/
theorem kernelL7_def (F₁ F₂ : ℝ → ℝ → ℝ) :
    kernelL7 F₁ F₂ = fun x y z _ ↦ F₁ x z - F₂ y z := by rfl

/-- Evaluation of `kernelL7`. -/
@[simp, grind =]
theorem kernelL7_apply (F₁ F₂ : ℝ → ℝ → ℝ) (x y z w : ℝ) :
    kernelL7 F₁ F₂ x y z w = F₁ x z - F₂ y z := by rfl

end Kernels

/-! ### Private helper lemmas -/

section Helpers

private lemma fst_nonneg_measure_of_mem_rel {X : Type*} [MeasurableSpace X] {ℋ : DecompSystem X}
    (ℛ : RelationFamily ℋ) (μ : MonotoneMeasure X) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ)
    {p : Set X × Set X} (hp : p ∈ ℛ.rel 𝒟) : 0 ≤ μ p.1 := by
  rcases (ℛ.mem_domain h𝒟 hp).1 with h1 | h1
  · exact μ.nonneg (ℋ.mem_sigma0 h𝒟 h1).1
  · rw [h1, MonotoneMeasure.map_empty]

private lemma image_congr_eq {α β : Type*} {S : Set α} {f g : α → β}
    (h : ∀ x ∈ S, f x = g x) : f '' S = g '' S := by
  ext y
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (h x hx).symm.trans hy⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (h x hx).trans hy⟩⟩

private lemma image_const_eq_singleton {α β : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → β} {c : β} (h : ∀ x ∈ S, f x = c) : f '' S = {c} := by
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ h x hx, fun hy ↦ let ⟨x, hx⟩ := hS; ⟨x, hx, hy ▸ h x hx⟩⟩

end Helpers

/-! ### Zero-preservation -/

section ZeroPreservation

/-- Zero-preservation of the Choquet–Sugeno-like operator: if $\mathrm{L}(0, 0, z, w) = 0$ for all
$z \ge 0$ and $w \in \mathbb{R}$, then $\mathrm{CS}^{\mathrm{L}}(0_X) = 0$. -/
theorem choquetSugenoOp_zero {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hL : ∀ ⦃z w : ℝ⦄, 0 ≤ z → L 0 0 z w = 0) (𝒜 𝒜hat : CondAggFamily X)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat 0 = 0 := by
  rw [choquetSugenoOp_def, image_const_eq_singleton ℋ.nonempty (c := 0), csSup_singleton]
  intro 𝒟 h𝒟
  rw [choquetSugenoTerm_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [CondAggFamily.eval_zero, CondAggFamily.eval_zero]
  exact hL (fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp)

/-- `kernelL1 p` satisfies the zero-preservation hypothesis for every nonzero exponent `p`. -/
theorem kernelL1_zero {p : ℝ} (hp : p ≠ 0) (z w : ℝ) : kernelL1 p 0 0 z w = 0 := by
  simp [Real.zero_rpow hp]

/-- `kernelL2 op` satisfies the zero-preservation hypothesis whenever `0 ∘ b = 0` for $b \ge 0$. -/
theorem kernelL2_zero {op : ℝ → ℝ → ℝ} (hop : ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0)
    {z : ℝ} (hz : 0 ≤ z) (w : ℝ) : kernelL2 op 0 0 z w = 0 := by
  rw [kernelL2_apply]; exact hop hz

/-- `kernelL3 op` satisfies the zero-preservation hypothesis whenever `0 ∘ b = 0` for all $b$. -/
theorem kernelL3_zero {op : ℝ → ℝ → ℝ} (hop : ∀ b : ℝ, op 0 b = 0) (z w : ℝ) :
    kernelL3 op 0 0 z w = 0 := by
  rw [kernelL3_apply]; exact hop w

/-- `kernelL4 op` satisfies the zero-preservation hypothesis whenever `0 ∘ b = 0` for $b \ge 0$. -/
theorem kernelL4_zero {op : ℝ → ℝ → ℝ} (hop : ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0) (z w : ℝ) :
    kernelL4 op 0 0 z w = 0 := by
  rw [kernelL4_apply]; exact hop (posPart_nonneg (z - w))

/-- `kernelL5 op` satisfies the zero-preservation hypothesis whenever `0 ∘ b = 0` for $b \ge 0$. -/
theorem kernelL5_zero {op : ℝ → ℝ → ℝ} (hop : ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0)
    {z : ℝ} (hz : 0 ≤ z) (w : ℝ) : kernelL5 op 0 0 z w = 0 := by
  simp [kernelL5_apply, posPart_apply, hop hz]

/-- `kernelL6 op δ` satisfies the zero-preservation hypothesis whenever `δ 0 0 = 0` and
`0 ∘ b = 0` for $b \ge 0$. -/
theorem kernelL6_zero {op δ : ℝ → ℝ → ℝ} (hδ : δ 0 0 = 0)
    (hop : ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0) {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    kernelL6 op δ 0 0 z w = 0 := by
  simp [kernelL6_apply, hδ, hop hz]

/-- `kernelL6 op δ` satisfies the zero-preservation hypothesis for any dissimilarity `δ` when
`0 ∘ b = 0` for $b \ge 0$. -/
theorem kernelL6_zero_of_isDissimilarity {op δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop : ∀ ⦃b : ℝ⦄, 0 ≤ b → op 0 b = 0) {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    kernelL6 op δ 0 0 z w = 0 :=
  kernelL6_zero (hδ.self le_rfl) hop hz w

/-- `kernelL7 F₁ F₂` satisfies the zero-preservation hypothesis whenever `F₁ 0 b = F₂ 0 b` for
$b \ge 0$. -/
theorem kernelL7_zero {F₁ F₂ : ℝ → ℝ → ℝ} (hF : ∀ ⦃b : ℝ⦄, 0 ≤ b → F₁ 0 b = F₂ 0 b)
    {z : ℝ} (hz : 0 ≤ z) (w : ℝ) : kernelL7 F₁ F₂ 0 0 z w = 0 := by
  simp [kernelL7_apply, hF hz]

end ZeroPreservation

/-! ### Monotonicity -/

section Monotonicity

/-- Monotonicity of `choquetSugenoOp` on a general measurable space, guarded by `BddAbove`. -/
theorem choquetSugenoOp_mono {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hL : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      L x₁ y₁ z w ≤ L x₂ y₂ z w)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    {f g : NonnegBddMeasFun X} (hfg : f ≤ g)
    (hbdd : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g) '' (ℋ : Set (Set (Set X))))) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f ≤ choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g := by
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  have hle : choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 ≤
      choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g 𝒟 := by
    rw [choquetSugenoTerm_def, choquetSugenoTerm_def]
    exact Finset.sum_le_sum fun p hp ↦ hL (𝒜.eval_nonneg p.1 f) (𝒜.eval_mono p.1 hfg)
      (𝒜hat.eval_nonneg p.2 f) (𝒜hat.eval_mono p.2 hfg)
      (fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp)
  exact hle.trans (choquetSugenoTerm_le_choquetSugenoOp hbdd h𝒟)

/-- Monotonicity of `choquetSugenoOp` on any finite measurable space. -/
theorem choquetSugenoOp_mono_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hL : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      L x₁ y₁ z w ≤ L x₂ y₂ z w)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    {f g : NonnegBddMeasFun X} (hfg : f ≤ g) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f ≤ choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g :=
  choquetSugenoOp_mono ℋ ℛ hL 𝒜 𝒜hat μ μhat hfg
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat g)

/-- `kernelL2 op` is nondecreasing in `(x, y)` when `x ↦ op x b` is nondecreasing on $[0, \infty)$
for $b \ge 0$. -/
theorem kernelL2_mono {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃x₁ x₂ b : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ b → op x₁ b ≤ op x₂ b)
    {x₁ x₂ y₁ y₂ z w : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hz : 0 ≤ z) :
    kernelL2 op x₁ y₁ z w ≤ kernelL2 op x₂ y₂ z w := by
  rw [kernelL2_apply, kernelL2_apply]; exact hop hx₁ hx hz

/-- `kernelL3 op` is nondecreasing in `(x, y)` when `x ↦ op x b` is nondecreasing on $[0, \infty)$
for all $b \in \mathbb{R}$. -/
theorem kernelL3_mono {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃x₁ x₂ b : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → op x₁ b ≤ op x₂ b)
    {x₁ x₂ y₁ y₂ z w : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    kernelL3 op x₁ y₁ z w ≤ kernelL3 op x₂ y₂ z w := by
  rw [kernelL3_apply, kernelL3_apply]; exact hop hy₁ hy

/-- `kernelL4 op` is nondecreasing in `(x, y)` when `x ↦ op x b` is nondecreasing on $[0, \infty)$
for $b \ge 0$. -/
theorem kernelL4_mono {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃x₁ x₂ b : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ b → op x₁ b ≤ op x₂ b)
    {x₁ x₂ y₁ y₂ z w : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    kernelL4 op x₁ y₁ z w ≤ kernelL4 op x₂ y₂ z w := by
  rw [kernelL4_apply, kernelL4_apply]; exact hop hx₁ hx (posPart_nonneg (z - w))

end Monotonicity

/-! ### Positive homogeneity -/

section Homogeneity

private lemma sSup_mul_image {ι : Type*} {S : Set ι} (hS : S.Nonempty) (g : ι → ℝ)
    (hbdd : BddAbove (g '' S)) {α : ℝ} (hα : 0 ≤ α) :
    sSup ((fun i ↦ α * g i) '' S) = α * sSup (g '' S) := by
  rcases hα.eq_or_lt with rfl | hαpos
  · rw [image_const_eq_singleton hS (fun _ _ ↦ zero_mul _), csSup_singleton, zero_mul]
  · apply le_antisymm
    · refine csSup_le (hS.image _) ?_
      rintro _ ⟨i, hi, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨i, hi, rfl⟩) hαpos.le
    · refine (le_div_iff₀' hαpos).mp (csSup_le (hS.image g) ?_)
      rintro _ ⟨i, hi, rfl⟩
      rw [le_div_iff₀' hαpos]
      obtain ⟨M, hM⟩ := hbdd
      exact le_csSup ⟨α * M, by rintro _ ⟨j, hj, rfl⟩; exact
        mul_le_mul_of_nonneg_left (hM ⟨j, hj, rfl⟩) hαpos.le⟩ ⟨i, hi, rfl⟩

/-- Positive homogeneity of `choquetSugenoOp` on a general measurable space, guarded by
`BddAbove`. -/
theorem choquetSugenoOp_smul {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ} {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : 𝒜.IsHomogeneous) (h𝒜hat : 𝒜hat.IsHomogeneous)
    (hL : ∀ ⦃α x y z w : ℝ⦄, 0 ≤ α → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      L (α * x) (α * y) z w = α * L x y z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X)
    (hbdd : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X))))) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (f.smul α hα) =
      α * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f := by
  rw [choquetSugenoOp_def, choquetSugenoOp_def, image_congr_eq (g := fun 𝒟 ↦
    α * choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟)]
  · exact sSup_mul_image ℋ.nonempty (choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) hbdd hα
  · intro 𝒟 h𝒟
    rw [choquetSugenoTerm_def, choquetSugenoTerm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [CondAggFamily.eval_smul_of_isHomogeneous h𝒜,
      CondAggFamily.eval_smul_of_isHomogeneous h𝒜hat]
    exact hL hα (𝒜.eval_nonneg p.1 f) (𝒜hat.eval_nonneg p.2 f)
      (fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp)

/-- Positive homogeneity of `choquetSugenoOp` on any finite measurable space. -/
theorem choquetSugenoOp_smul_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsHomogeneous) (h𝒜hat : 𝒜hat.IsHomogeneous)
    (hL : ∀ ⦃α x y z w : ℝ⦄, 0 ≤ α → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      L (α * x) (α * y) z w = α * L x y z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (f.smul α hα) =
      α * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f :=
  choquetSugenoOp_smul ℋ ℛ h𝒜 h𝒜hat hL μ μhat α hα f
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat f)

/-- `kernelL1 1` is positively homogeneous in `(x, y)`. -/
theorem kernelL1_one_smul {α : ℝ} (hα : 0 ≤ α) (x y z w : ℝ) :
    kernelL1 1 (α * x) (α * y) z w = α * kernelL1 1 x y z w := by
  simp only [kernelL1_apply, Real.rpow_one, ← mul_sub, abs_mul, abs_of_nonneg hα]

/-- `kernelL2 op` is positively homogeneous when `op` is positively homogeneous in its first
argument for $b \ge 0$. -/
theorem kernelL2_smul {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃α a b : ℝ⦄, 0 ≤ α → 0 ≤ a → 0 ≤ b → op (α * a) b = α * op a b)
    {α x y z w : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    kernelL2 op (α * x) (α * y) z w = α * kernelL2 op x y z w := by
  rw [kernelL2_apply, kernelL2_apply]; exact hop hα hx hz

/-- `kernelL3 op` is positively homogeneous when `op` is positively homogeneous in its first
argument for all $b \in \mathbb{R}$. -/
theorem kernelL3_smul {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃α a b : ℝ⦄, 0 ≤ α → 0 ≤ a → op (α * a) b = α * op a b)
    {α x y z w : ℝ} (hα : 0 ≤ α) (hy : 0 ≤ y) :
    kernelL3 op (α * x) (α * y) z w = α * kernelL3 op x y z w := by
  rw [kernelL3_apply, kernelL3_apply]; exact hop hα hy

/-- `kernelL4 op` is positively homogeneous when `op` is positively homogeneous in its first
argument for $b \ge 0$. -/
theorem kernelL4_smul {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃α a b : ℝ⦄, 0 ≤ α → 0 ≤ a → 0 ≤ b → op (α * a) b = α * op a b)
    {α x y z w : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) :
    kernelL4 op (α * x) (α * y) z w = α * kernelL4 op x y z w := by
  rw [kernelL4_apply, kernelL4_apply]; exact hop hα hx (posPart_nonneg (z - w))

/-- `kernelL5 op` is positively homogeneous when `op` is positively homogeneous in its first
argument for $b \ge 0$. -/
theorem kernelL5_smul {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃α a b : ℝ⦄, 0 ≤ α → 0 ≤ a → 0 ≤ b → op (α * a) b = α * op a b)
    {α x y z w : ℝ} (hα : 0 ≤ α) (hz : 0 ≤ z) :
    kernelL5 op (α * x) (α * y) z w = α * kernelL5 op x y z w := by
  simp only [kernelL5_apply, ← mul_sub, posPart_mul_of_nonneg hα]
  exact hop hα (posPart_nonneg (x - y)) hz

/-- `kernelL6 op δ` is positively homogeneous when `op (δ (α * x) (α * y)) z = α * op (δ x y) z`
on nonnegative arguments. -/
theorem kernelL6_smul {op δ : ℝ → ℝ → ℝ}
    (h : ∀ ⦃α x y z : ℝ⦄, 0 ≤ α → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      op (δ (α * x) (α * y)) z = α * op (δ x y) z)
    {α x y z w : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    kernelL6 op δ (α * x) (α * y) z w = α * kernelL6 op δ x y z w := by
  rw [kernelL6_apply, kernelL6_apply]; exact h hα hx hy hz

/-- `kernelL7 F₁ F₂` is positively homogeneous when `F₁` and `F₂` are positively homogeneous in
their first argument on $[0, \infty)^2$. -/
theorem kernelL7_smul {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : ∀ ⦃α a b : ℝ⦄, 0 ≤ α → 0 ≤ a → 0 ≤ b → F₁ (α * a) b = α * F₁ a b)
    (hF₂ : ∀ ⦃α a b : ℝ⦄, 0 ≤ α → 0 ≤ a → 0 ≤ b → F₂ (α * a) b = α * F₂ a b)
    {α x y z w : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    kernelL7 F₁ F₂ (α * x) (α * y) z w = α * kernelL7 F₁ F₂ x y z w := by
  simp only [kernelL7_apply, hF₁ hα hx hz, hF₂ hα hy hz, mul_sub]

end Homogeneity

/-! ### Subadditivity (repaired theorems, counterexample, and kernel checks) -/

section Subadditivity

/-- Repaired subadditivity (monotonicity repair): if `𝒜` and `𝒜hat` are subadditive FCAs, and
`L` is nondecreasing and subadditive in `(x, y)` on $[0, \infty)^2$, then `choquetSugenoOp` is
subadditive (guarded by `BddAbove`). -/
theorem choquetSugenoOp_add_le {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ} {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : 𝒜.IsSubadditive) (h𝒜hat : 𝒜hat.IsSubadditive)
    (hL_mono : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      L x₁ y₁ z w ≤ L x₂ y₂ z w)
    (hL_sub : ∀ ⦃x y a b z w : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (x + a) (y + b) z w ≤ L x y z w + L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) (f g : NonnegBddMeasFun X)
    (hbdd_f : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))))
    (hbdd_g : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g) '' (ℋ : Set (Set (Set X))))) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (f + g) ≤
      choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f + choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g := by
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  have hterm : choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat (f + g) 𝒟 ≤
      choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 + choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g 𝒟 := by
    rw [choquetSugenoTerm_def, choquetSugenoTerm_def, choquetSugenoTerm_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hz := fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp
    exact (hL_mono (𝒜.eval_nonneg p.1 (f + g))
        (CondAggFamily.eval_add_le_of_isSubadditive h𝒜 p.1 f g)
        (𝒜hat.eval_nonneg p.2 (f + g))
        (CondAggFamily.eval_add_le_of_isSubadditive h𝒜hat p.2 f g) hz).trans
      (hL_sub (𝒜.eval_nonneg p.1 f) (𝒜hat.eval_nonneg p.2 f)
        (𝒜.eval_nonneg p.1 g) (𝒜hat.eval_nonneg p.2 g) hz)
  exact hterm.trans (add_le_add (choquetSugenoTerm_le_choquetSugenoOp hbdd_f h𝒟)
    (choquetSugenoTerm_le_choquetSugenoOp hbdd_g h𝒟))

/-- Finite-space corollary of `choquetSugenoOp_add_le`. -/
theorem choquetSugenoOp_add_le_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsSubadditive) (h𝒜hat : 𝒜hat.IsSubadditive)
    (hL_mono : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      L x₁ y₁ z w ≤ L x₂ y₂ z w)
    (hL_sub : ∀ ⦃x y a b z w : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (x + a) (y + b) z w ≤ L x y z w + L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) (f g : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (f + g) ≤
      choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f + choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g :=
  choquetSugenoOp_add_le ℋ ℛ h𝒜 h𝒜hat hL_mono hL_sub μ μhat f g
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat f)
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat g)

/-- Repaired subadditivity (additivity repair): if `𝒜` and `𝒜hat` are additive FCAs, then
subadditivity of `L` in `(x, y)` alone implies subadditivity of `choquetSugenoOp`. -/
theorem choquetSugenoOp_add_le_of_additive {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ} {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (f g : NonnegBddMeasFun X),
      𝒜.op D hD (f + g) = 𝒜.op D hD f + 𝒜.op D hD g)
    (h𝒜hat : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (f g : NonnegBddMeasFun X),
      𝒜hat.op D hD (f + g) = 𝒜hat.op D hD f + 𝒜hat.op D hD g)
    (hL_sub : ∀ ⦃x y a b z w : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (x + a) (y + b) z w ≤ L x y z w + L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) (f g : NonnegBddMeasFun X)
    (hbdd_f : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))))
    (hbdd_g : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g) '' (ℋ : Set (Set (Set X))))) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (f + g) ≤
      choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f + choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g := by
  have heval : ∀ (ℬ : CondAggFamily X),
      (∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X),
        ℬ.op D hD (f + g) = ℬ.op D hD f + ℬ.op D hD g) →
      ∀ D : Set X, ℬ.eval D (f + g) = ℬ.eval D f + ℬ.eval D g := by
    intro ℬ hℬ D; classical
    by_cases hD : D ∈ nonemptyMeasurableSets X
    · rw [ℬ.eval_of_mem hD, ℬ.eval_of_mem hD, ℬ.eval_of_mem hD]; exact hℬ D hD
    · simp [CondAggFamily.eval_def, hD]
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  have hterm : choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat (f + g) 𝒟 ≤
      choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 + choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g 𝒟 := by
    rw [choquetSugenoTerm_def, choquetSugenoTerm_def, choquetSugenoTerm_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [heval 𝒜 (fun D hD ↦ h𝒜 D hD f g) p.1, heval 𝒜hat (fun D hD ↦ h𝒜hat D hD f g) p.2]
    exact hL_sub (𝒜.eval_nonneg p.1 f) (𝒜hat.eval_nonneg p.2 f)
      (𝒜.eval_nonneg p.1 g) (𝒜hat.eval_nonneg p.2 g)
      (fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp)
  exact hterm.trans (add_le_add (choquetSugenoTerm_le_choquetSugenoOp hbdd_f h𝒟)
    (choquetSugenoTerm_le_choquetSugenoOp hbdd_g h𝒟))

/-- Finite-space corollary of `choquetSugenoOp_add_le_of_additive`. -/
theorem choquetSugenoOp_add_le_of_additive_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (f g : NonnegBddMeasFun X),
      𝒜.op D hD (f + g) = 𝒜.op D hD f + 𝒜.op D hD g)
    (h𝒜hat : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (f g : NonnegBddMeasFun X),
      𝒜hat.op D hD (f + g) = 𝒜hat.op D hD f + 𝒜hat.op D hD g)
    (hL_sub : ∀ ⦃x y a b z w : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (x + a) (y + b) z w ≤ L x y z w + L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) (f g : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (f + g) ≤
      choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f + choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g :=
  choquetSugenoOp_add_le_of_additive ℋ ℛ h𝒜 h𝒜hat hL_sub μ μhat f g
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat f)
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat g)

/-- `kernelL1 1` is jointly subadditive in `(x, y)`. -/
theorem kernelL1_one_subadd (x y a b z w : ℝ) :
    kernelL1 1 (x + a) (y + b) z w ≤ kernelL1 1 x y z w + kernelL1 1 a b z w := by
  simp only [kernelL1_apply, Real.rpow_one]
  have h : x + a - (y + b) = (x - y) + (a - b) := by ring
  rw [h]
  exact abs_add_le (x - y) (a - b)

/-- `kernelL2 op` is jointly subadditive when `x ↦ op x b` is subadditive on $[0, \infty)$ for
$b \ge 0$. -/
theorem kernelL2_subadd {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃x a b : ℝ⦄, 0 ≤ x → 0 ≤ a → 0 ≤ b → op (x + a) b ≤ op x b + op a b)
    {x y a b z w : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    kernelL2 op (x + a) (y + b) z w ≤ kernelL2 op x y z w + kernelL2 op a b z w := by
  rw [kernelL2_apply, kernelL2_apply, kernelL2_apply]; exact hop hx ha hz

/-- `kernelL3 op` is jointly subadditive when `x ↦ op x b` is subadditive on $[0, \infty)$ for all
$b \in \mathbb{R}$. -/
theorem kernelL3_subadd {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃x a b : ℝ⦄, 0 ≤ x → 0 ≤ a → op (x + a) b ≤ op x b + op a b)
    {x y a b z w : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b) :
    kernelL3 op (x + a) (y + b) z w ≤ kernelL3 op x y z w + kernelL3 op a b z w := by
  rw [kernelL3_apply, kernelL3_apply, kernelL3_apply]; exact hop hy hb

/-- `kernelL4 op` is jointly subadditive when `x ↦ op x b` is subadditive on $[0, \infty)$ for
$b \ge 0$. -/
theorem kernelL4_subadd {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃x a b : ℝ⦄, 0 ≤ x → 0 ≤ a → 0 ≤ b → op (x + a) b ≤ op x b + op a b)
    {x y a b z w : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    kernelL4 op (x + a) (y + b) z w ≤ kernelL4 op x y z w + kernelL4 op a b z w := by
  rw [kernelL4_apply, kernelL4_apply, kernelL4_apply]; exact hop hx ha (posPart_nonneg (z - w))

/-- `kernelL5 op` is jointly subadditive when `x ↦ op x z` is nondecreasing and subadditive on
$[0, \infty)$ for $z \ge 0$. -/
theorem kernelL5_subadd {op : ℝ → ℝ → ℝ}
    (hmono : ∀ ⦃x₁ x₂ z : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z → op x₁ z ≤ op x₂ z)
    (hsub : ∀ ⦃x a z : ℝ⦄, 0 ≤ x → 0 ≤ a → 0 ≤ z → op (x + a) z ≤ op x z + op a z)
    {x y a b z w : ℝ} (hz : 0 ≤ z) :
    kernelL5 op (x + a) (y + b) z w ≤ kernelL5 op x y z w + kernelL5 op a b z w := by
  simp only [kernelL5_apply]
  have h : x + a - (y + b) = (x - y) + (a - b) := by ring
  rw [h]
  exact (hmono (posPart_nonneg _) (posPart_add_le (x - y) (a - b)) hz).trans
    (hsub (posPart_nonneg (x - y)) (posPart_nonneg (a - b)) hz)

/-- `kernelL6 op δ` is jointly subadditive when `op (δ (x + a) (y + b)) z ≤ op (δ x y) z +
op (δ a b) z` on nonnegative arguments. -/
theorem kernelL6_subadd {op δ : ℝ → ℝ → ℝ}
    (h : ∀ ⦃x y a b z : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      op (δ (x + a) (y + b)) z ≤ op (δ x y) z + op (δ a b) z)
    {x y a b z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    kernelL6 op δ (x + a) (y + b) z w ≤ kernelL6 op δ x y z w + kernelL6 op δ a b z w := by
  rw [kernelL6_apply, kernelL6_apply, kernelL6_apply]; exact h hx hy ha hb hz

private def counterexC : Set (Fin 3) := ({0, 1} : Finset (Fin 3))

private def counterexD : Set (Fin 3) := ({2} : Finset (Fin 3))

private def counterexDecomp : DecompSystem (Fin 3) where
  collections := {{counterexC, counterexD}}
  nonempty' := Set.singleton_nonempty _
  subset_sigma0' := by
    rintro _ rfl E (rfl | rfl)
    · exact ⟨MeasurableSet.of_discrete, ⟨0, by simp [counterexC]⟩⟩
    · exact ⟨MeasurableSet.of_discrete, ⟨2, by simp [counterexD]⟩⟩

private def counterexRel : RelationFamily counterexDecomp where
  rel _ := {(counterexC, counterexD)}
  mem_domain' 𝒟 h𝒟 p hp := by
    rw [Finset.mem_singleton] at hp
    have h𝒟' : 𝒟 = {counterexC, counterexD} := h𝒟
    subst hp; rw [h𝒟']
    exact ⟨Or.inl (by simp), Or.inl (by simp)⟩

private def counterexF : NonnegBddMeasFun (Fin 3) :=
  NonnegBddMeasFun.ofFinite ![1, 0, 1] (by intro i; fin_cases i <;> norm_num)

private def counterexG : NonnegBddMeasFun (Fin 3) :=
  NonnegBddMeasFun.ofFinite ![0, 1, 1] (by intro i; fin_cases i <;> norm_num)

private lemma choquetSugenoOp_counterex_eq (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (μ : MonotoneMeasure (Fin 3)) (μhat : SignedSetFun (Fin 3))
    (h : NonnegBddMeasFun (Fin 3)) :
    choquetSugenoOp counterexDecomp counterexRel L (supFamily (Fin 3)) (supFamily (Fin 3))
        μ μhat h =
      L (max (h 0) (h 1)) (h 2) (μ counterexC) (μhat counterexD) := by
  have hC : (supFamily (Fin 3)).eval counterexC h = max (h 0) (h 1) := by
    change (supFamily (Fin 3)).eval (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) h = _
    rw [supFamily_eval_finset ({0, 1} : Finset (Fin 3)) ⟨0, by simp⟩ h]
    simp [Finset.sup'_insert]
  have hD : (supFamily (Fin 3)).eval counterexD h = h 2 := by
    change (supFamily (Fin 3)).eval (({2} : Finset (Fin 3)) : Set (Fin 3)) h = _
    rw [supFamily_eval_finset ({2} : Finset (Fin 3)) ⟨2, by simp⟩ h]
    simp
  rw [choquetSugenoOp_def, image_const_eq_singleton counterexDecomp.nonempty
    (c := L (max (h 0) (h 1)) (h 2) (μ counterexC) (μhat counterexD)), csSup_singleton]
  intro 𝒟 _
  rw [choquetSugenoTerm_def]
  change ∑ p ∈ ({(counterexC, counterexD)} : Finset _), _ = _
  rw [Finset.sum_singleton, hC, hD]

/-- Counterexample showing that subadditivity of the FCAs and kernel `L` alone does not imply
subadditivity of `choquetSugenoOp` without monotonicity of `L` or additivity of the FCAs: on
`Fin 3` with $\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\sup}$ and `kernelL1 1`,
$\mathrm{CS}^{\mathrm{L}_1}(f) = \mathrm{CS}^{\mathrm{L}_1}(g) = 0$ while
$\mathrm{CS}^{\mathrm{L}_1}(f + g) = 1 > 0 + 0$. -/
theorem ex_prop57_not_subadditive :
    ∃ (ℋ : DecompSystem (Fin 3)) (ℛ : RelationFamily ℋ) (𝒜 𝒜hat : CondAggFamily (Fin 3))
      (μ : MonotoneMeasure (Fin 3)) (μhat : SignedSetFun (Fin 3))
      (f g : NonnegBddMeasFun (Fin 3)),
      𝒜.IsSubadditive ∧ 𝒜hat.IsSubadditive ∧
      (∀ x y a b z w : ℝ,
        kernelL1 1 (x + a) (y + b) z w ≤ kernelL1 1 x y z w + kernelL1 1 a b z w) ∧
      choquetSugenoOp ℋ ℛ (kernelL1 1) 𝒜 𝒜hat μ μhat f = 0 ∧
      choquetSugenoOp ℋ ℛ (kernelL1 1) 𝒜 𝒜hat μ μhat g = 0 ∧
      choquetSugenoOp ℋ ℛ (kernelL1 1) 𝒜 𝒜hat μ μhat (f + g) = 1 ∧
      choquetSugenoOp ℋ ℛ (kernelL1 1) 𝒜 𝒜hat μ μhat f +
        choquetSugenoOp ℋ ℛ (kernelL1 1) 𝒜 𝒜hat μ μhat g <
        choquetSugenoOp ℋ ℛ (kernelL1 1) 𝒜 𝒜hat μ μhat (f + g) := by
  let μ := MonotoneMeasure.uniformCapacity (X := Fin 3)
  have hf0 : choquetSugenoOp counterexDecomp counterexRel (kernelL1 1)
      (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun counterexF = 0 := by
    rw [choquetSugenoOp_counterex_eq]; simp [counterexF, kernelL1_apply]
  have hg0 : choquetSugenoOp counterexDecomp counterexRel (kernelL1 1)
      (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun counterexG = 0 := by
    rw [choquetSugenoOp_counterex_eq]; simp [counterexG, kernelL1_apply]
  have hfg1 : choquetSugenoOp counterexDecomp counterexRel (kernelL1 1)
      (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun (counterexF + counterexG) = 1 := by
    rw [choquetSugenoOp_counterex_eq]
    simp [counterexF, counterexG, kernelL1_apply]
  exact ⟨counterexDecomp, counterexRel, supFamily (Fin 3), supFamily (Fin 3), μ,
    μ.toSignedSetFun, counterexF, counterexG, isSubadditive_supFamily (Fin 3),
    isSubadditive_supFamily (Fin 3), kernelL1_one_subadd, hf0, hg0, hfg1,
    by rw [hf0, hg0, hfg1]; norm_num⟩

end Subadditivity

/-! ### Convexity (repaired theorems, counterexample, and kernel checks) -/

section Convexity

/-- Repaired convexity (monotonicity repair): if `𝒜` and `𝒜hat` are convex FCAs, and `L` is
nondecreasing and jointly convex in `(x, y)` on $[0, \infty)^2$, then `choquetSugenoOp` is convex
(guarded by `BddAbove`). -/
theorem choquetSugenoOp_convexComb_le {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ} {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : 𝒜.IsConvex) (h𝒜hat : 𝒜hat.IsConvex)
    (hL_mono : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      L x₁ y₁ z w ≤ L x₂ y₂ z w)
    (hL_conv : ∀ ⦃lam x y a b z w : ℝ⦄, 0 < lam → lam < 1 →
      0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
        lam * L x y z w + (1 - lam) * L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X)
    (hbdd_f : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))))
    (hbdd_g : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g) '' (ℋ : Set (Set (Set X))))) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤
      lam * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f +
        (1 - lam) * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g := by
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  have hterm :
      choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) 𝒟 ≤
        lam * choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 +
          (1 - lam) * choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g 𝒟 := by
    rw [choquetSugenoTerm_def, choquetSugenoTerm_def, choquetSugenoTerm_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hz := fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp
    exact (hL_mono (𝒜.eval_nonneg p.1 _)
        (CondAggFamily.eval_convexComb_le_of_isConvex h𝒜 p.1 lam h0 h1 f g)
        (𝒜hat.eval_nonneg p.2 _)
        (CondAggFamily.eval_convexComb_le_of_isConvex h𝒜hat p.2 lam h0 h1 f g) hz).trans
      (hL_conv h0 h1 (𝒜.eval_nonneg p.1 f) (𝒜hat.eval_nonneg p.2 f)
        (𝒜.eval_nonneg p.1 g) (𝒜hat.eval_nonneg p.2 g) hz)
  exact hterm.trans (add_le_add
    (mul_le_mul_of_nonneg_left (choquetSugenoTerm_le_choquetSugenoOp hbdd_f h𝒟) h0.le)
    (mul_le_mul_of_nonneg_left (choquetSugenoTerm_le_choquetSugenoOp hbdd_g h𝒟)
      (sub_nonneg.mpr h1.le)))

/-- Finite-space corollary of `choquetSugenoOp_convexComb_le`. -/
theorem choquetSugenoOp_convexComb_le_of_finite {X : Type*} [Finite X] [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsConvex) (h𝒜hat : 𝒜hat.IsConvex)
    (hL_mono : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      L x₁ y₁ z w ≤ L x₂ y₂ z w)
    (hL_conv : ∀ ⦃lam x y a b z w : ℝ⦄, 0 < lam → lam < 1 →
      0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
        lam * L x y z w + (1 - lam) * L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤
      lam * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f +
        (1 - lam) * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g :=
  choquetSugenoOp_convexComb_le ℋ ℛ h𝒜 h𝒜hat hL_mono hL_conv μ μhat h0 h1 f g
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat f)
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat g)

/-- Repaired convexity (affinity repair): if `𝒜` and `𝒜hat` are affine on convex combinations,
then joint convexity of `L` in `(x, y)` alone implies convexity of `choquetSugenoOp`. -/
theorem choquetSugenoOp_convexComb_le_of_affine {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (lam : ℝ) (h0 : 0 < lam)
      (h1 : lam < 1) (f g : NonnegBddMeasFun X),
      𝒜.op D hD (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) =
        lam * 𝒜.op D hD f + (1 - lam) * 𝒜.op D hD g)
    (h𝒜hat : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (lam : ℝ) (h0 : 0 < lam)
      (h1 : lam < 1) (f g : NonnegBddMeasFun X),
      𝒜hat.op D hD (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) =
        lam * 𝒜hat.op D hD f + (1 - lam) * 𝒜hat.op D hD g)
    (hL_conv : ∀ ⦃lam x y a b z w : ℝ⦄, 0 < lam → lam < 1 →
      0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
        lam * L x y z w + (1 - lam) * L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X)
    (hbdd_f : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))))
    (hbdd_g : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g) '' (ℋ : Set (Set (Set X))))) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤
      lam * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f +
        (1 - lam) * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g := by
  have heval : ∀ (ℬ : CondAggFamily X),
      (∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X),
        ℬ.op D hD (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) =
          lam * ℬ.op D hD f + (1 - lam) * ℬ.op D hD g) →
      ∀ D : Set X,
        ℬ.eval D (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) =
          lam * ℬ.eval D f + (1 - lam) * ℬ.eval D g := by
    intro ℬ hℬ D; classical
    by_cases hD : D ∈ nonemptyMeasurableSets X
    · rw [ℬ.eval_of_mem hD, ℬ.eval_of_mem hD, ℬ.eval_of_mem hD]; exact hℬ D hD
    · simp [CondAggFamily.eval_def, hD]
  refine choquetSugenoOp_le fun 𝒟 h𝒟 ↦ ?_
  have hterm :
      choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) 𝒟 ≤
        lam * choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 +
          (1 - lam) * choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat g 𝒟 := by
    rw [choquetSugenoTerm_def, choquetSugenoTerm_def, choquetSugenoTerm_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [heval 𝒜 (fun D hD ↦ h𝒜 D hD lam h0 h1 f g) p.1,
      heval 𝒜hat (fun D hD ↦ h𝒜hat D hD lam h0 h1 f g) p.2]
    exact hL_conv h0 h1 (𝒜.eval_nonneg p.1 f) (𝒜hat.eval_nonneg p.2 f)
      (𝒜.eval_nonneg p.1 g) (𝒜hat.eval_nonneg p.2 g)
      (fst_nonneg_measure_of_mem_rel ℛ μ h𝒟 hp)
  exact hterm.trans (add_le_add
    (mul_le_mul_of_nonneg_left (choquetSugenoTerm_le_choquetSugenoOp hbdd_f h𝒟) h0.le)
    (mul_le_mul_of_nonneg_left (choquetSugenoTerm_le_choquetSugenoOp hbdd_g h𝒟)
      (sub_nonneg.mpr h1.le)))

/-- Finite-space corollary of `choquetSugenoOp_convexComb_le_of_affine`. -/
theorem choquetSugenoOp_convexComb_le_of_affine_of_finite {X : Type*} [Finite X]
    [MeasurableSpace X] (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ)
    {L : ℝ → ℝ → ℝ → ℝ → ℝ} {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (lam : ℝ) (h0 : 0 < lam)
      (h1 : lam < 1) (f g : NonnegBddMeasFun X),
      𝒜.op D hD (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) =
        lam * 𝒜.op D hD f + (1 - lam) * 𝒜.op D hD g)
    (h𝒜hat : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (lam : ℝ) (h0 : 0 < lam)
      (h1 : lam < 1) (f g : NonnegBddMeasFun X),
      𝒜hat.op D hD (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) =
        lam * 𝒜hat.op D hD f + (1 - lam) * 𝒜hat.op D hD g)
    (hL_conv : ∀ ⦃lam x y a b z w : ℝ⦄, 0 < lam → lam < 1 →
      0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      L (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
        lam * L x y z w + (1 - lam) * L a b z w)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤
      lam * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f +
        (1 - lam) * choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat g :=
  choquetSugenoOp_convexComb_le_of_affine ℋ ℛ h𝒜 h𝒜hat hL_conv μ μhat h0 h1 f g
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat f)
    (choquetSugenoTerm_bddAbove_of_finite ℛ L 𝒜 𝒜hat μ μhat g)

/-- `kernelL1 p` is jointly convex in `(x, y)` whenever $p \ge 1$. -/
theorem kernelL1_convex {p : ℝ} (hp : 1 ≤ p) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x y a b z w : ℝ) :
    kernelL1 p (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
      lam * kernelL1 p x y z w + (1 - lam) * kernelL1 p a b z w := by
  simp only [kernelL1_apply]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  have htri : |lam * x + (1 - lam) * a - (lam * y + (1 - lam) * b)| ≤
      lam * |x - y| + (1 - lam) * |a - b| := by
    have hrew : lam * x + (1 - lam) * a - (lam * y + (1 - lam) * b) =
        lam * (x - y) + (1 - lam) * (a - b) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1lam])
  have hpow := Real.rpow_le_rpow (abs_nonneg _) htri (le_trans zero_le_one hp)
  have hconv : (lam * |x - y| + (1 - lam) * |a - b|) ^ p ≤
      lam * |x - y| ^ p + (1 - lam) * |a - b| ^ p := by
    simpa [smul_eq_mul] using
      (convexOn_rpow hp).2 (abs_nonneg (x - y)) (abs_nonneg (a - b)) h0 h1lam
        (add_sub_cancel lam 1)
  exact hpow.trans hconv

/-- `kernelL2 op` is jointly convex when `x ↦ op x b` is convex on $[0, \infty)$ for $b \ge 0$. -/
theorem kernelL2_convex {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃lam x a b : ℝ⦄, 0 < lam → lam < 1 → 0 ≤ x → 0 ≤ a → 0 ≤ b →
      op (lam * x + (1 - lam) * a) b ≤ lam * op x b + (1 - lam) * op a b)
    {lam x y a b z w : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hz : 0 ≤ z) :
    kernelL2 op (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
      lam * kernelL2 op x y z w + (1 - lam) * kernelL2 op a b z w := by
  rw [kernelL2_apply, kernelL2_apply, kernelL2_apply]; exact hop h0 h1 hx ha hz

/-- `kernelL3 op` is jointly convex when `x ↦ op x b` is convex on $[0, \infty)$ for all
$b \in \mathbb{R}$. -/
theorem kernelL3_convex {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃lam x a b : ℝ⦄, 0 < lam → lam < 1 → 0 ≤ x → 0 ≤ a →
      op (lam * x + (1 - lam) * a) b ≤ lam * op x b + (1 - lam) * op a b)
    {lam x y a b z w : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    kernelL3 op (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
      lam * kernelL3 op x y z w + (1 - lam) * kernelL3 op a b z w := by
  rw [kernelL3_apply, kernelL3_apply, kernelL3_apply]; exact hop h0 h1 hy hb

/-- `kernelL4 op` is jointly convex when `x ↦ op x b` is convex on $[0, \infty)$ for $b \ge 0$. -/
theorem kernelL4_convex {op : ℝ → ℝ → ℝ}
    (hop : ∀ ⦃lam x a b : ℝ⦄, 0 < lam → lam < 1 → 0 ≤ x → 0 ≤ a → 0 ≤ b →
      op (lam * x + (1 - lam) * a) b ≤ lam * op x b + (1 - lam) * op a b)
    {lam x y a b z w : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    kernelL4 op (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
      lam * kernelL4 op x y z w + (1 - lam) * kernelL4 op a b z w := by
  rw [kernelL4_apply, kernelL4_apply, kernelL4_apply]
  exact hop h0 h1 hx ha (posPart_nonneg (z - w))

/-- `kernelL5 op` is jointly convex when `x ↦ op x z` is nondecreasing and convex on $[0, \infty)$
for $z \ge 0$. -/
theorem kernelL5_convex {op : ℝ → ℝ → ℝ}
    (hmono : ∀ ⦃x₁ x₂ z : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ z → op x₁ z ≤ op x₂ z)
    (hconv : ∀ ⦃lam x a z : ℝ⦄, 0 < lam → lam < 1 → 0 ≤ x → 0 ≤ a → 0 ≤ z →
      op (lam * x + (1 - lam) * a) z ≤ lam * op x z + (1 - lam) * op a z)
    {lam x y a b z w : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hz : 0 ≤ z) :
    kernelL5 op (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
      lam * kernelL5 op x y z w + (1 - lam) * kernelL5 op a b z w := by
  simp only [kernelL5_apply]
  have hrew : lam * x + (1 - lam) * a - (lam * y + (1 - lam) * b) =
      lam * (x - y) + (1 - lam) * (a - b) := by ring
  rw [hrew]
  have hpos : posPart (lam * (x - y) + (1 - lam) * (a - b)) ≤
      lam * posPart (x - y) + (1 - lam) * posPart (a - b) :=
    (posPart_add_le _ _).trans_eq (by
      rw [posPart_mul_of_nonneg h0.le, posPart_mul_of_nonneg (sub_nonneg.mpr h1.le)])
  exact (hmono (posPart_nonneg _) hpos hz).trans
    (hconv h0 h1 (posPart_nonneg (x - y)) (posPart_nonneg (a - b)) hz)

/-- Counterexample showing that convexity of the FCAs and kernel `L` alone does not imply
convexity of `choquetSugenoOp` without monotonicity of `L` or affinity of the FCAs: for any
$p \ge 1$ on `Fin 3` with $\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\sup}$ and
`kernelL1 p`, the midpoint value equals $(1/2)^p > 0$ while both endpoint values are $0$. -/
theorem ex_prop59_not_convex {p : ℝ} (hp : 1 ≤ p) :
    ∃ (ℋ : DecompSystem (Fin 3)) (ℛ : RelationFamily ℋ) (𝒜 𝒜hat : CondAggFamily (Fin 3))
      (μ : MonotoneMeasure (Fin 3)) (μhat : SignedSetFun (Fin 3))
      (f g : NonnegBddMeasFun (Fin 3)),
      𝒜.IsConvex ∧ 𝒜hat.IsConvex ∧
      (∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 → ∀ x y a b z w : ℝ,
        kernelL1 p (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
          lam * kernelL1 p x y z w + (1 - lam) * kernelL1 p a b z w) ∧
      choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat f = 0 ∧
      choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat g = 0 ∧
      choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat
          (NonnegBddMeasFun.convexComb (1 / 2) (by norm_num) (by norm_num) f g) =
        ((1 / 2 : ℝ) ^ p) ∧
      (1 / 2 : ℝ) * choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat f +
          (1 - 1 / 2 : ℝ) * choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat g <
        choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat
          (NonnegBddMeasFun.convexComb (1 / 2) (by norm_num) (by norm_num) f g) := by
  have hp0 : p ≠ 0 := by linarith
  let μ := MonotoneMeasure.uniformCapacity (X := Fin 3)
  have hf0 : choquetSugenoOp counterexDecomp counterexRel (kernelL1 p)
      (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun counterexF = 0 := by
    rw [choquetSugenoOp_counterex_eq]; simp [counterexF, kernelL1_apply, Real.zero_rpow hp0]
  have hg0 : choquetSugenoOp counterexDecomp counterexRel (kernelL1 p)
      (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun counterexG = 0 := by
    rw [choquetSugenoOp_counterex_eq]; simp [counterexG, kernelL1_apply, Real.zero_rpow hp0]
  have hmid : choquetSugenoOp counterexDecomp counterexRel (kernelL1 p)
      (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun
      (NonnegBddMeasFun.convexComb (1 / 2) (by norm_num) (by norm_num) counterexF counterexG) =
      (1 / 2 : ℝ) ^ p := by
    rw [choquetSugenoOp_counterex_eq]
    simp only [NonnegBddMeasFun.convexComb_apply, counterexF, counterexG,
      NonnegBddMeasFun.ofFinite_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, kernelL1_apply]
    norm_num
  refine ⟨counterexDecomp, counterexRel, supFamily (Fin 3), supFamily (Fin 3), μ,
    μ.toSignedSetFun, counterexF, counterexG, isConvex_supFamily (Fin 3),
    isConvex_supFamily (Fin 3), fun _ h0 h1 ↦ kernelL1_convex hp h0.le h1.le,
    hf0, hg0, hmid, ?_⟩
  rw [hf0, hg0, hmid]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  linarith

end Convexity

end Papers.arxiv_2102_00064
