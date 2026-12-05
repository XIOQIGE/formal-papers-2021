module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov and Gautam Prakriya, "Direct
   Sum and Partitionability Testing over General Groups", lipics-icalp-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for Direct Sum and Partitionability Testing

This module introduces the foundational objects for direct sum testing and function
partitionability testing over finite product domains and arbitrary abelian groups:

- Coordinate mixing `mix` (for a subset `S : Finset ι`) and `mixBool` (for an indicator
  `σ : ι → Bool`).
- The four-query difference operator `diffOp` (`D_f(S, T; x, y)`) and its bipartition
  specialization `diffOpBool` (`D_f(σ; x, y)`).
- Direct sums (`IsDirectSum`), Boolean affine functions (`IsBooleanAffine`), `k`-⊕-partitionable
  functions (`IsAddPartitionable`), and `k`-⊗-partitionable functions (`IsProdPartitionable`).
- Product-distribution distances (`probDist`, `directSumDist`) and direct-sum rejection
  probabilities (`directSumRejectProb`, `boolRejectProb`).
- **Fact 4** (dual characterization of direct sums): `f` is a direct sum if and only if
  `D_f(σ; x, y) = 0` for all `x, y, σ` (proved both on general finite product domains and on the
  Boolean hypercube `{0, 1}^n`).
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section Mixing

variable {ι : Type*} {D : ι → Type*}

/-- Coordinatewise mixing `x_S y`: agrees with `x` on `S` and with `y` outside `S`. -/
def mix [DecidableEq ι] (S : Finset ι) (x y : ∀ i, D i) : ∀ i, D i :=
  fun i ↦ if i ∈ S then x i else y i

/-- Coordinatewise mixing by a Boolean indicator `σ : ι → Bool`: agrees with `x` where
`σ i = true` and with `y` where `σ i = false`. -/
def mixBool (σ : ι → Bool) (x y : ∀ i, D i) : ∀ i, D i :=
  fun i ↦ if σ i then x i else y i

@[simp]
theorem mix_apply_of_mem [DecidableEq ι] {S : Finset ι} {x y : ∀ i, D i} {i : ι} (hi : i ∈ S) :
    mix S x y i = x i := by
  simp [mix, hi]

@[simp]
theorem mix_apply_of_notMem [DecidableEq ι] {S : Finset ι} {x y : ∀ i, D i} {i : ι} (hi : i ∉ S) :
    mix S x y i = y i := by
  simp [mix, hi]

@[simp]
theorem mix_empty [DecidableEq ι] (x y : ∀ i, D i) : mix ∅ x y = y := by
  ext i; simp [mix]

@[simp]
theorem mix_univ [Fintype ι] [DecidableEq ι] (x y : ∀ i, D i) : mix univ x y = x := by
  ext i; simp [mix]

@[simp]
theorem mix_self [DecidableEq ι] (S : Finset ι) (x : ∀ i, D i) : mix S x x = x := by
  ext i; simp [mix]

theorem mix_compl [Fintype ι] [DecidableEq ι] (S : Finset ι) (x y : ∀ i, D i) :
    mix Sᶜ x y = mix S y x := by
  ext i
  by_cases hi : i ∈ S <;> simp [mix, hi]

theorem mix_mix_left [DecidableEq ι] (S T : Finset ι) (x y z : ∀ i, D i) :
    mix S (mix T x y) z = mix (S ∩ T) x (mix S y z) := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [mix, hS, hT]

theorem mix_mix_right [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, D i) :
    mix S x (mix T x y) = mix (S ∪ T) x y := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [mix, hS, hT]

theorem mix_disjoint_comm [DecidableEq ι] {S T : Finset ι} (hST : Disjoint S T)
    (x y z : ∀ i, D i) :
    mix S x (mix T y z) = mix T y (mix S x z) := by
  ext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp hST hS
    simp [mix, hS, hT]
  · simp [mix, hS]

theorem mix_apply [DecidableEq ι] (S : Finset ι) (x y : ∀ i, D i) (i : ι) :
    mix S x y i = if i ∈ S then x i else y i := by
  simp [mix]

theorem mixBool_apply (σ : ι → Bool) (x y : ∀ i, D i) (i : ι) :
    mixBool σ x y i = if σ i then x i else y i := by
  simp [mixBool]

@[simp]
theorem mixBool_apply_true {σ : ι → Bool} {x y : ∀ i, D i} {i : ι} (h : σ i = true) :
    mixBool σ x y i = x i := by
  simp [mixBool, h]

@[simp]
theorem mixBool_apply_false {σ : ι → Bool} {x y : ∀ i, D i} {i : ι} (h : σ i = false) :
    mixBool σ x y i = y i := by
  simp [mixBool, h]

@[simp]
theorem mixBool_self (σ : ι → Bool) (x : ∀ i, D i) : mixBool σ x x = x := by
  ext i; simp [mixBool]

theorem mixBool_not (σ : ι → Bool) (x y : ∀ i, D i) :
    mixBool (fun i ↦ !(σ i)) x y = mixBool σ y x := by
  ext i; cases h : σ i <;> simp [mixBool, h]

theorem mixBool_eq_mix [Fintype ι] [DecidableEq ι] (σ : ι → Bool) (x y : ∀ i, D i) :
    mixBool σ x y = mix (univ.filter fun i ↦ σ i = true) x y := by
  ext i; cases h : σ i <;> simp [mixBool, mix, h]

theorem mix_eq_mixBool [DecidableEq ι] (S : Finset ι) (x y : ∀ i, D i) :
    mix S x y = mixBool (fun i ↦ decide (i ∈ S)) x y := by
  ext i; by_cases hi : i ∈ S <;> simp [mix, mixBool, hi]

end Mixing

section DiffOperator

variable {ι : Type*} {D : ι → Type*} {G : Type*} [AddCommGroup G]

/-- Four-query difference operator `D_f(S, T; x, y) = f(x) - f(y_S x) - f(y_T x) + f(y_{S∪T} x)`
for (intended disjoint) coordinate subsets `S, T`. -/
def diffOp [DecidableEq ι] (f : (∀ i, D i) → G) (S T : Finset ι) (x y : ∀ i, D i) : G :=
  f x - f (mix S y x) - f (mix T y x) + f (mix (S ∪ T) y x)

/-- Bipartition difference operator `D_f(σ; x, y) = f(x) + f(y) - f(x_σ y) - f(y_σ x)`. -/
def diffOpBool (f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) : G :=
  f x + f y - f (mixBool σ x y) - f (mixBool σ y x)

theorem diffOp_eq [DecidableEq ι] (f : (∀ i, D i) → G) (S T : Finset ι) (x y : ∀ i, D i) :
    diffOp f S T x y = f x - f (mix S y x) - f (mix T y x) + f (mix (S ∪ T) y x) := by
  simp [diffOp]

theorem diffOpBool_eq (f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpBool f σ x y = f x + f y - f (mixBool σ x y) - f (mixBool σ y x) := by
  simp [diffOpBool]

theorem diffOp_symm [DecidableEq ι] (f : (∀ i, D i) → G) (S T : Finset ι) (x y : ∀ i, D i) :
    diffOp f S T x y = diffOp f T S x y := by
  simp only [diffOp, Finset.union_comm]
  abel

theorem diffOp_compl_eq_diffOpBool [Fintype ι] [DecidableEq ι] (f : (∀ i, D i) → G)
    (σ : ι → Bool) (x y : ∀ i, D i) :
    let S := univ.filter fun i ↦ σ i = true
    diffOp f S Sᶜ x y = diffOpBool f σ x y := by
  intro S
  have h1 : mix S y x = mixBool σ y x := (mixBool_eq_mix σ y x).symm
  have h2 : mix Sᶜ y x = mixBool σ x y := by
    rw [mix_compl]
    exact (mixBool_eq_mix σ x y).symm
  have h3 : S ∪ Sᶜ = univ := Finset.union_compl S
  simp only [diffOp, diffOpBool, h1, h2, h3, mix_univ]
  abel

theorem diffOpBool_symm_xy (f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpBool f σ x y = diffOpBool f σ y x := by
  simp only [diffOpBool]
  abel

theorem diffOpBool_not (f : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpBool f (fun i ↦ !(σ i)) x y = diffOpBool f σ x y := by
  simp only [diffOpBool, mixBool_not]
  abel

theorem diffOpBool_add (f g : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpBool (fun z ↦ f z + g z) σ x y = diffOpBool f σ x y + diffOpBool g σ x y := by
  simp only [diffOpBool]
  abel

theorem diffOpBool_sub (f g : (∀ i, D i) → G) (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpBool (fun z ↦ f z - g z) σ x y = diffOpBool f σ x y - diffOpBool g σ x y := by
  simp only [diffOpBool]
  abel

theorem diffOp_add [DecidableEq ι] (f g : (∀ i, D i) → G) (S T : Finset ι) (x y : ∀ i, D i) :
    diffOp (fun z ↦ f z + g z) S T x y = diffOp f S T x y + diffOp g S T x y := by
  simp only [diffOp]
  abel

end DiffOperator

section DirectSum

variable {ι : Type*} [Fintype ι] {D : ι → Type*} {G : Type*} [AddCommGroup G]

/-- A function `f : (∀ i, D i) → G` is a *direct sum* if it decomposes as
`f x = c + ∑ i, g i (x i)` for a constant `c : G` and univariate functions `g i : D i → G`.
When `ι` is nonempty, `c` can be absorbed into any summand `g i₀`, so this agrees with
`∑ i, g i (x i)` while also handling `ι = ∅` uniformly. -/
def IsDirectSum (f : (∀ i, D i) → G) : Prop :=
  ∃ (c : G) (g : ∀ i, D i → G), ∀ x, f x = c + ∑ i, g i (x i)

/-- On a nonempty index set, a direct sum has a representation with no separate constant term. -/
theorem isDirectSum_iff_sum [Nonempty ι] (f : (∀ i, D i) → G) :
    IsDirectSum f ↔ ∃ g : ∀ i, D i → G, ∀ x, f x = ∑ i, g i (x i) := by
  classical
  constructor
  · rintro ⟨c, g, hf⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun i a ↦ if i = i₀ then c + g i a else g i a, fun x ↦ ?_⟩
    rw [hf x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest :
        ∑ i ∈ univ.erase i₀, (if i = i₀ then c + g i (x i) else g i (x i)) =
          ∑ i ∈ univ.erase i₀, g i (x i) :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [hrest, add_assoc]
  · rintro ⟨g, hf⟩
    exact ⟨0, g, fun x ↦ by simp [hf x]⟩

/-- A Boolean-domain function `f : (ι → Bool) → G` is *affine* if
`f x = g₀ + ∑ i, if x i then g i else 0`. -/
def IsBooleanAffine (f : (ι → Bool) → G) : Prop :=
  ∃ (g₀ : G) (g : ι → G), ∀ x, f x = g₀ + ∑ i, if x i then g i else 0

/-- Direct sums on `{0, 1}^n` coincide with affine functions `g₀ + ∑ i, x_i · g_i`. -/
theorem isDirectSum_iff_isBooleanAffine (f : (ι → Bool) → G) :
    IsDirectSum f ↔ IsBooleanAffine f := by
  constructor
  · rintro ⟨c, g, hf⟩
    refine ⟨c + ∑ i, g i false, fun i ↦ g i true - g i false, fun x ↦ ?_⟩
    rw [hf x, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  · rintro ⟨g₀, g, hf⟩
    exact ⟨g₀, fun i b ↦ if b then g i else 0, hf⟩

/-- Every direct sum annihilates `diffOp` on disjoint subsets `S, T`. -/
theorem diffOp_eq_zero_of_isDirectSum [DecidableEq ι] {f : (∀ i, D i) → G}
    (hf : IsDirectSum f) {S T : Finset ι} (hST : Disjoint S T) (x y : ∀ i, D i) :
    diffOp f S T x y = 0 := by
  rcases hf with ⟨c, g, hf⟩
  simp only [diffOp, hf]
  have hterm :
      (c + ∑ i, g i (x i)) - (c + ∑ i, g i (mix S y x i)) - (c + ∑ i, g i (mix T y x i)) +
        (c + ∑ i, g i (mix (S ∪ T) y x i)) =
      ∑ i, (g i (x i) - g i (mix S y x i) - g i (mix T y x i) + g i (mix (S ∪ T) y x i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [hterm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp hST hS
    simp [mix, hS, hT]
  · by_cases hT : i ∈ T <;> simp [mix, hS, hT]

/-- Every direct sum annihilates `diffOpBool` everywhere. -/
theorem diffOpBool_eq_zero_of_isDirectSum {f : (∀ i, D i) → G} (hf : IsDirectSum f)
    (σ : ι → Bool) (x y : ∀ i, D i) :
    diffOpBool f σ x y = 0 := by
  classical
  rw [← diffOp_compl_eq_diffOpBool]
  exact diffOp_eq_zero_of_isDirectSum hf disjoint_compl_right x y

/-- **Fact 4 (General product domains)**: `f : (∀ i, D i) → G` is a direct sum if and only if
`D_f(σ; x, y) = 0` for every choice of `x, y, σ`. -/
theorem isDirectSum_iff_diffOpBool_eq_zero (f : (∀ i, D i) → G) :
    IsDirectSum f ↔ ∀ σ x y, diffOpBool f σ x y = 0 := by
  classical
  constructor
  · intro hf σ x y
    exact diffOpBool_eq_zero_of_isDirectSum hf σ x y
  · intro hzero
    by_cases hne : Nonempty (∀ i, D i)
    · obtain ⟨y⟩ := hne
      refine ⟨f y, fun i a ↦ f (Function.update y i a) - f y, fun x ↦ ?_⟩
      -- Prove by Finset induction on `S : Finset ι` that
      -- `f (mix S x y) = f y + ∑ i ∈ S, (f (Function.update y i (x i)) - f y)`.
      have hind : ∀ S : Finset ι,
          f (mix S x y) = f y + ∑ i ∈ S, (f (Function.update y i (x i)) - f y) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          have hσ := hzero (fun i ↦ decide (i = a)) (mix (insert a s) x y) y
          have hm1 : mixBool (fun i ↦ decide (i = a)) (mix (insert a s) x y) y =
              Function.update y a (x a) := by
            ext i
            by_cases hi : i = a
            · subst hi; simp [mixBool, mix]
            · simp [mixBool, Function.update, hi]
          have hm2 : mixBool (fun i ↦ decide (i = a)) y (mix (insert a s) x y) =
              mix s x y := by
            ext i
            by_cases hi : i = a
            · subst hi; simp [mixBool, mix, has]
            · simp [mixBool, mix, hi]
          rw [diffOpBool, hm1, hm2] at hσ
          have hstep : f (mix (insert a s) x y) =
              f (Function.update y a (x a)) + f (mix s x y) - f y := by
            have := eq_of_sub_eq_zero hσ
            calc f (mix (insert a s) x y)
                = (f (mix (insert a s) x y) + f y - f (Function.update y a (x a)) - f (mix s x y))
                    + f (Function.update y a (x a)) + f (mix s x y) - f y := by abel
              _ = f (Function.update y a (x a)) + f (mix s x y) - f y := by
                    rw [hσ, zero_add]
          rw [hstep, ih, Finset.sum_insert has]
          abel
      simpa only [mix_univ] using hind univ
    · refine ⟨0, fun i a ↦ 0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- **Fact 4 (Boolean hypercube)**: a function `f : (ι → Bool) → G` is a direct sum (equivalently
affine) if and only if `D_f(σ; x, y) = 0` for every choice of `x, y, σ : ι → Bool`. -/
theorem isDirectSum_bool_iff_diffOpBool_eq_zero (f : (ι → Bool) → G) :
    IsDirectSum f ↔ ∀ σ x y : ι → Bool, diffOpBool f σ x y = 0 :=
  isDirectSum_iff_diffOpBool_eq_zero f

/-- If two Boolean direct sums disagree at some input, they disagree on at least half of all
inputs in `{0, 1}^n`. -/
theorem card_ne_of_isDirectSum_bool_ne [DecidableEq ι] [DecidableEq G] {f g : (ι → Bool) → G}
    (hf : IsDirectSum f) (hg : IsDirectSum g) (hne : f ≠ g) :
    Fintype.card (ι → Bool) ≤ 2 * (univ.filter fun x ↦ f x ≠ g x).card := by
  rw [isDirectSum_iff_isBooleanAffine] at hf hg
  rcases hf with ⟨a₀, a, ha⟩
  rcases hg with ⟨b₀, b, hb⟩
  let d : (ι → Bool) → G := fun x ↦ f x - g x
  have hd : ∀ x, d x = (a₀ - b₀) + ∑ i, if x i then a i - b i else 0 := by
    intro x
    simp only [d, ha x, hb x]
    have hsum : (∑ i, if x i then a i else 0) - (∑ i, if x i then b i else 0) =
        ∑ i, if x i then a i - b i else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    calc (a₀ + ∑ i, if x i then a i else 0) - (b₀ + ∑ i, if x i then b i else 0)
        = (a₀ - b₀) + ((∑ i, if x i then a i else 0) - (∑ i, if x i then b i else 0)) := by abel
      _ = (a₀ - b₀) + ∑ i, if x i then a i - b i else 0 := by rw [hsum]
  by_cases hall : ∀ i, a i - b i = 0
  · have hc : a₀ - b₀ ≠ 0 := by
      intro h0
      apply hne
      ext x
      have hdx : d x = 0 := by
        rw [hd x, h0, zero_add]
        exact Finset.sum_eq_zero fun i _ ↦ by cases x i <;> simp [hall i]
      exact sub_eq_zero.mp hdx
    have hfilt : (univ.filter fun x ↦ f x ≠ g x) = univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_true]
      intro hfg
      have hdx : d x = 0 := sub_eq_zero.mpr hfg
      rw [hd x] at hdx
      have hsum0 : (∑ i, if x i then a i - b i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by cases x i <;> simp [hall i]
      rw [hsum0, add_zero] at hdx
      exact hc hdx
    rw [hfilt, Finset.card_univ]
    omega
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    let flip : (ι → Bool) → (ι → Bool) := fun x ↦ Function.update x i₀ !(x i₀)
    have hflip_inv : Function.Involutive flip := by
      intro x; ext i
      by_cases hi : i = i₀
      · subst hi; simp [flip]
      · simp [flip, hi]
    have hflip_ne : ∀ x, d x ≠ d (flip x) := by
      intro x hEq
      have hdiff : d (flip x) - d x = if x i₀ then -(a i₀ - b i₀) else (a i₀ - b i₀) := by
        rw [hd (flip x), hd x]
        have hsub :
            (∑ i, if flip x i then a i - b i else 0) - (∑ i, if x i then a i - b i else 0) =
            (if !(x i₀) then a i₀ - b i₀ else 0) - (if x i₀ then a i₀ - b i₀ else 0) := by
          rw [← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest :
              ∑ i ∈ univ.erase i₀,
                ((if flip x i then a i - b i else 0) - (if x i then a i - b i else 0)) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hne' : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [flip, hne']
          rw [hrest, add_zero]
          simp [flip]
        calc ((a₀ - b₀) + ∑ i, if flip x i then a i - b i else 0) -
              ((a₀ - b₀) + ∑ i, if x i then a i - b i else 0)
            = (∑ i, if flip x i then a i - b i else 0) -
              (∑ i, if x i then a i - b i else 0) := by abel
          _ = (if !(x i₀) then a i₀ - b i₀ else 0) -
              (if x i₀ then a i₀ - b i₀ else 0) := hsub
          _ = if x i₀ then -(a i₀ - b i₀) else (a i₀ - b i₀) := by
              cases x i₀ <;> simp
      rw [← hEq, sub_self] at hdiff
      cases hx : x i₀
      · simp [hx] at hdiff
        exact hi₀ hdiff.symm
      · simp only [hx, ↓reduceIte] at hdiff
        exact hi₀ (neg_eq_zero.mp hdiff.symm)
    let S := univ.filter fun x ↦ f x ≠ g x
    have hcov : univ ⊆ S ∪ S.image flip := by
      intro x _
      rw [Finset.mem_union]
      by_cases hx : f x ≠ g x
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · right
        rw [Finset.mem_image]
        refine ⟨flip x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv x⟩
        intro hEq
        apply hflip_ne x
        have hdx : d x = 0 := sub_eq_zero.mpr (not_not.mp hx)
        have hdfx : d (flip x) = 0 := sub_eq_zero.mpr hEq
        rw [hdx, hdfx]
    have hcard := Finset.card_le_card hcov
    have hunion := Finset.card_union_le S (S.image flip)
    have himg := Finset.card_image_le (s := S) (f := flip)
    rw [Finset.card_univ] at hcard
    dsimp only [S] at hcard hunion himg
    omega

end DirectSum

section ProbabilityAndDistance

variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- Probability that `f x ≠ g x` under the product distribution `Cslib.Probability.PMF.pi μ`. -/
noncomputable def probDist {β : Type*} (μ : ∀ i, PMF (D i)) (f g : (∀ i, D i) → β) : ℝ := by
  classical
  exact ∑ x : ∀ i, D i, if f x ≠ g x then (Cslib.Probability.PMF.pi μ x).toReal else 0

theorem probDist_eq [DecidableEq ι] {β : Type*} [DecidableEq β] (μ : ∀ i, PMF (D i))
    (f g : (∀ i, D i) → β) :
    probDist μ f g =
      ∑ x : ∀ i, D i, if f x ≠ g x then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
  unfold probDist
  convert rfl

theorem probDist_nonneg {β : Type*} (μ : ∀ i, PMF (D i)) (f g : (∀ i, D i) → β) :
    0 ≤ probDist μ f g := by
  classical
  unfold probDist
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem probDist_le_one {β : Type*} (μ : ∀ i, PMF (D i)) (f g : (∀ i, D i) → β) :
    probDist μ f g ≤ 1 := by
  classical
  unfold probDist
  have hle :
      (∑ x : ∀ i, D i, if f x ≠ g x then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
        ∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hsum : (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal) = 1 := by
    have h1 := ENNReal.toReal_sum (s := Finset.univ)
      (f := fun x ↦ Cslib.Probability.PMF.pi μ x)
      fun x _ ↦ PMF.apply_ne_top _ x
    rw [← h1]
    have htsum : (∑ x : ∀ i, D i, Cslib.Probability.PMF.pi μ x) = 1 := by
      simpa only [tsum_fintype] using (Cslib.Probability.PMF.pi μ).tsum_coe
    rw [htsum, ENNReal.toReal_one]
  linarith

theorem probDist_self {β : Type*} (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → β) :
    probDist μ f f = 0 := by
  classical
  simp [probDist]

theorem probDist_comm {β : Type*} (μ : ∀ i, PMF (D i)) (f g : (∀ i, D i) → β) :
    probDist μ f g = probDist μ g f := by
  classical
  unfold probDist
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : f x = g x
  · simp [h]
  · simp [h, Ne.symm h]

theorem probDist_triangle {β : Type*} (μ : ∀ i, PMF (D i)) (f g h : (∀ i, D i) → β) :
    probDist μ f h ≤ probDist μ f g + probDist μ g h := by
  classical
  unfold probDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h1 : f x = g x <;> by_cases h2 : g x = h x
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h2]
  · by_cases h3 : f x = h x
    · simp only [h2, h3, ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true]
      positivity
    · simp only [h1, h2, h3, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith [ENNReal.toReal_nonneg (a := Cslib.Probability.PMF.pi μ x)]

/-- Distance `δ(f)` of `f : (∀ i, D i) → G` to the set of direct sums under product measure `μ`. -/
noncomputable def directSumDist {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) : ℝ :=
  sInf {d : ℝ | ∃ g : (∀ i, D i) → G, IsDirectSum g ∧ d = probDist μ f g}

theorem directSumDist_le_of_isDirectSum {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f g : (∀ i, D i) → G) (hg : IsDirectSum g) :
    directSumDist μ f ≤ probDist μ f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro d ⟨h, _, rfl⟩
  exact probDist_nonneg μ f h

theorem directSumDist_nonneg {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) :
    0 ≤ directSumDist μ f := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨g, _, rfl⟩
  exact probDist_nonneg μ f g

theorem directSumDist_le_one {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) :
    directSumDist μ f ≤ 1 := by
  have h0 : IsDirectSum (fun _ : ∀ i, D i ↦ (0 : G)) :=
    ⟨0, fun _ _ ↦ 0, fun _ ↦ by simp⟩
  exact (directSumDist_le_of_isDirectSum μ f _ h0).trans (probDist_le_one μ f _)

/-- On any finite product space, the set of distances `probDist μ f g` over all functions `g`
takes only finitely many values (determined by the disagreement subset `{x | f x ≠ g x}`), so
`directSumDist μ f` is always attained by some direct sum `g`. -/
theorem exists_isDirectSum_probDist_eq {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) :
    ∃ g : (∀ i, D i) → G, IsDirectSum g ∧ probDist μ f g = directSumDist μ f := by
  classical
  let φ : Finset (∀ i, D i) → ℝ := fun A ↦ ∑ x ∈ A, (Cslib.Probability.PMF.pi μ x).toReal
  let F : Finset ℝ :=
    (Finset.univ.filter fun A : Finset (∀ i, D i) ↦
      ∃ g : (∀ i, D i) → G, IsDirectSum g ∧ A = univ.filter fun x ↦ f x ≠ g x).image φ
  have hFne : F.Nonempty := by
    refine ⟨φ (univ.filter fun x ↦ f x ≠ 0), Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ 0,
      ⟨0, fun _ _ ↦ 0, fun _ ↦ by simp⟩, rfl⟩
  have hmem_iff : ∀ d : ℝ, d ∈ F ↔ ∃ g : (∀ i, D i) → G, IsDirectSum g ∧ d = probDist μ f g := by
    intro d
    constructor
    · intro hd
      rcases Finset.mem_image.mp hd with ⟨A, hA, rfl⟩
      rcases (Finset.mem_filter.mp hA).2 with ⟨g, hg, rfl⟩
      refine ⟨g, hg, ?_⟩
      simp only [φ, probDist, Finset.sum_filter]
    · rintro ⟨g, hg, rfl⟩
      refine Finset.mem_image.mpr ⟨univ.filter fun x ↦ f x ≠ g x, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, rfl⟩
      · simp only [φ, probDist, Finset.sum_filter]
  let m : ℝ := F.min' hFne
  have hm_mem : m ∈ F := Finset.min'_mem F hFne
  rcases (hmem_iff m).mp hm_mem with ⟨g, hg, hgm⟩
  refine ⟨g, hg, le_antisymm ?_ (directSumDist_le_of_isDirectSum μ f g hg)⟩
  rw [← hgm]
  refine le_csInf ⟨m, g, hg, hgm⟩ ?_
  rintro d hd
  exact Finset.min'_le F d ((hmem_iff d).mpr hd)

/-- Rejection probability `ρ(f) = Pr_{x, y ~ μ, σ ~ Unif}[D_f(σ; x, y) ≠ 0]` of the four-query
direct sum test on a general finite product domain. -/
noncomputable def directSumRejectProb {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) : ℝ := by
  classical
  exact (1 / (Fintype.card (ι → Bool) : ℝ)) *
    ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
      if diffOpBool f σ x y ≠ 0 then
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
      else 0

theorem directSumRejectProb_nonneg {G : Type*} [AddCommGroup G] (μ : ∀ i, PMF (D i))
    (f : (∀ i, D i) → G) :
    0 ≤ directSumRejectProb μ f := by
  classical
  unfold directSumRejectProb
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> positivity

theorem directSumRejectProb_eq_zero_of_isDirectSum {G : Type*} [AddCommGroup G]
    (μ : ∀ i, PMF (D i)) {f : (∀ i, D i) → G} (hf : IsDirectSum f) :
    directSumRejectProb μ f = 0 := by
  classical
  unfold directSumRejectProb
  have hzero : ∀ σ x y, diffOpBool f σ x y = 0 :=
    fun σ x y ↦ diffOpBool_eq_zero_of_isDirectSum hf σ x y
  simp [hzero]

theorem directSumRejectProb_eq [DecidableEq ι] {G : Type*} [AddCommGroup G] [DecidableEq G]
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → G) :
    directSumRejectProb μ f =
      (1 / (Fintype.card (ι → Bool) : ℝ)) *
        ∑ σ : ι → Bool, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if diffOpBool f σ x y ≠ 0 then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
  unfold directSumRejectProb
  convert rfl

/-- Uniform-distribution distance on the Boolean hypercube `{0, 1}^n`. -/
noncomputable def boolDist {β : Type*} (f g : (ι → Bool) → β) : ℝ := by
  classical
  exact ((univ.filter fun x : ι → Bool ↦ f x ≠ g x).card : ℝ) / (Fintype.card (ι → Bool) : ℝ)

theorem boolDist_eq [DecidableEq ι] {β : Type*} [DecidableEq β] (f g : (ι → Bool) → β) :
    boolDist f g =
      ((univ.filter fun x : ι → Bool ↦ f x ≠ g x).card : ℝ) /
        (Fintype.card (ι → Bool) : ℝ) := by
  unfold boolDist
  convert rfl

/-- Uniform-distribution direct-sum distance on `{0, 1}^n`. -/
noncomputable def boolDirectSumDist {G : Type*} [AddCommGroup G] (f : (ι → Bool) → G) : ℝ :=
  sInf {d : ℝ | ∃ g : (ι → Bool) → G, IsDirectSum g ∧ d = boolDist f g}

/-- Uniform-distribution rejection probability of Algorithm 1 on `{0, 1}^n`. -/
noncomputable def boolRejectProb {G : Type*} [AddCommGroup G] (f : (ι → Bool) → G) : ℝ := by
  classical
  exact ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
      diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) /
    ((Fintype.card (ι → Bool) : ℝ) ^ 3)

theorem boolRejectProb_eq [DecidableEq ι] {G : Type*} [AddCommGroup G] [DecidableEq G]
    (f : (ι → Bool) → G) :
    boolRejectProb f =
      ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) /
        ((Fintype.card (ι → Bool) : ℝ) ^ 3) := by
  unfold boolRejectProb
  convert rfl

/-- The uniform distribution on `Bool`. -/
noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ENNReal)⁻¹) (by
    simp only [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

@[simp]
theorem uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = (2 : ENNReal)⁻¹ := by
  simp [uniformBoolPMF]

theorem boolDist_eq_probDist_uniform {β : Type*} (f g : (ι → Bool) → β) :
    boolDist f g = probDist (fun _ : ι ↦ uniformBoolPMF) f g := by
  classical
  have hpi : ∀ x : ι → Bool,
      (Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformBoolPMF) x).toReal =
        (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
    intro x
    simp only [Cslib.Probability.PMF.pi_apply, uniformBoolPMF_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_pow,
      Nat.cast_ofNat, inv_pow]
  unfold boolDist probDist
  simp_rw [hpi]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem boolDirectSumDist_eq_directSumDist_uniform {G : Type*} [AddCommGroup G]
    (f : (ι → Bool) → G) :
    boolDirectSumDist f = directSumDist (fun _ : ι ↦ uniformBoolPMF) f := by
  simp only [boolDirectSumDist, directSumDist, boolDist_eq_probDist_uniform]

theorem boolDirectSumDist_le_of_isDirectSum {G : Type*} [AddCommGroup G]
    (f g : (ι → Bool) → G) (hg : IsDirectSum g) :
    boolDirectSumDist f ≤ boolDist f g := by
  rw [boolDirectSumDist_eq_directSumDist_uniform, boolDist_eq_probDist_uniform]
  exact directSumDist_le_of_isDirectSum _ f g hg

theorem boolRejectProb_eq_directSumRejectProb_uniform {G : Type*} [AddCommGroup G]
    (f : (ι → Bool) → G) :
    boolRejectProb f = directSumRejectProb (fun _ : ι ↦ uniformBoolPMF) f := by
  classical
  have hpi : ∀ x : ι → Bool,
      (Cslib.Probability.PMF.pi (fun _ : ι ↦ uniformBoolPMF) x).toReal =
        (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
    intro x
    simp only [Cslib.Probability.PMF.pi_apply, uniformBoolPMF_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_pow,
      Nat.cast_ofNat, inv_pow]
  unfold boolRejectProb directSumRejectProb
  simp_rw [hpi]
  have hcard :
      ((univ.filter fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) ↦
          diffOpBool f t.1 t.2.1 t.2.2 ≠ 0).card : ℝ) =
        ∑ σ : ι → Bool, ∑ x : ι → Bool, ∑ y : ι → Bool,
          if diffOpBool f σ x y ≠ 0 then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun σ _ ↦ Fintype.sum_prod_type _]
  rw [hcard]
  have hpull :
      (∑ σ : ι → Bool, ∑ x : ι → Bool, ∑ y : ι → Bool,
          if diffOpBool f σ x y ≠ 0 then
            (Fintype.card (ι → Bool) : ℝ)⁻¹ * (Fintype.card (ι → Bool) : ℝ)⁻¹
          else 0) =
        ((Fintype.card (ι → Bool) : ℝ)⁻¹ * (Fintype.card (ι → Bool) : ℝ)⁻¹) *
          ∑ σ : ι → Bool, ∑ x : ι → Bool, ∑ y : ι → Bool,
            if diffOpBool f σ x y ≠ 0 then (1 : ℝ) else 0 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  rw [hpull]
  ring

theorem boolRejectProb_nonneg {G : Type*} [AddCommGroup G] (f : (ι → Bool) → G) :
    0 ≤ boolRejectProb f := by
  rw [boolRejectProb_eq_directSumRejectProb_uniform]
  exact directSumRejectProb_nonneg _ f

theorem boolDirectSumDist_nonneg {G : Type*} [AddCommGroup G] (f : (ι → Bool) → G) :
    0 ≤ boolDirectSumDist f := by
  rw [boolDirectSumDist_eq_directSumDist_uniform]
  exact directSumDist_nonneg _ f

theorem boolDirectSumDist_le_one {G : Type*} [AddCommGroup G] (f : (ι → Bool) → G) :
    boolDirectSumDist f ≤ 1 := by
  rw [boolDirectSumDist_eq_directSumDist_uniform]
  exact directSumDist_le_one _ f

theorem boolRejectProb_eq_zero_iff {G : Type*} [AddCommGroup G] (f : (ι → Bool) → G) :
    boolRejectProb f = 0 ↔ IsDirectSum f := by
  classical
  rw [isDirectSum_bool_iff_diffOpBool_eq_zero]
  unfold boolRejectProb
  have hpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) ^ 3 := by positivity
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hcard | hden
    · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      intro σ x y
      exact not_not.mp (hcard (Finset.mem_univ (σ, x, y)))
    · linarith
  · intro hall
    left
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨σ, x, y⟩ _
    simp [hall σ x y]

end ProbabilityAndDistance

section Partitionability

/-- A `k`-partition of `ι` into `k` pairwise disjoint nonempty subsets covering `ι`. -/
structure FinPartitionK (ι : Type*) [Fintype ι] (k : ℕ) where
  /-- The `k` parts of the partition. -/
  parts : Fin k → Finset ι
  /-- Every part is nonempty. -/
  nonempty : ∀ j, (parts j).Nonempty
  /-- Distinct parts are pairwise disjoint. -/
  disjoint : Pairwise fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)
  /-- The parts cover `ι`. -/
  cover : ∀ i : ι, ∃ j : Fin k, i ∈ parts j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*}

/-- A function `f : (∀ i, D i) → G` is `⊕`-partitionable with respect to a fixed `k`-partition
`P` if `f x = ∑ j : Fin k, f_j (x|_{P.parts j})`. -/
def IsAddPartitionableWith {G : Type*} [AddCommGroup G] {k : ℕ}
    (P : FinPartitionK ι k) (f : (∀ i, D i) → G) : Prop :=
  ∃ g : (j : Fin k) → (∀ i : P.parts j, D i.1) → G,
    ∀ x, f x = ∑ j : Fin k, g j (fun i ↦ x i.1)

/-- A function `f : (∀ i, D i) → G` is `k`-`⊕`-partitionable if it is `⊕`-partitionable with
respect to some `k`-partition of `ι`. -/
def IsAddPartitionable {G : Type*} [AddCommGroup G] (k : ℕ) (f : (∀ i, D i) → G) : Prop :=
  ∃ P : FinPartitionK ι k, IsAddPartitionableWith P f

/-- A function `f : (∀ i, D i) → (Fin k → R)` is `⊗`-partitionable with respect to a coordinate
assignment `assign : ι → Fin k` (defining pairwise disjoint, possibly empty parts
`S_j = {i | assign i = j}`) if each output coordinate `f x j` depends only on `x|_{S_j}`. -/
def IsProdPartitionableWith {R : Type*} {k : ℕ}
    (assign : ι → Fin k) (f : (∀ i, D i) → (Fin k → R)) : Prop :=
  ∃ g : (j : Fin k) → (∀ i : {i : ι // assign i = j}, D i.1) → R,
    ∀ x j, f x j = g j (fun i ↦ x i.1)

/-- A function `f : (∀ i, D i) → (Fin k → R)` is `k`-`⊗`-partitionable if it is `⊗`-partitionable
with respect to some coordinate assignment `assign : ι → Fin k` (allowing empty parts for
constant output coordinates). -/
def IsProdPartitionable {R : Type*} (k : ℕ) (f : (∀ i, D i) → (Fin k → R)) : Prop :=
  ∃ assign : ι → Fin k, IsProdPartitionableWith assign f

/-- Distance of `f` to `⊕`-partitionable functions with respect to a fixed `k`-partition `P`. -/
noncomputable def addPartitionDistWith [∀ i, Fintype (D i)] {G : Type*} [AddCommGroup G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) : ℝ :=
  sInf {d : ℝ | ∃ g : (∀ i, D i) → G, IsAddPartitionableWith P g ∧ d = probDist μ f g}

/-- Distance of `f` to `k`-`⊕`-partitionable functions. -/
noncomputable def addPartitionDist [∀ i, Fintype (D i)] {G : Type*} [AddCommGroup G] (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → G) : ℝ :=
  sInf {d : ℝ | ∃ g : (∀ i, D i) → G, IsAddPartitionable k g ∧ d = probDist μ f g}

/-- Distance of `f` to `k`-`⊗`-partitionable functions. -/
noncomputable def prodPartitionDist [∀ i, Fintype (D i)] {R : Type*} (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → (Fin k → R)) : ℝ :=
  sInf {d : ℝ | ∃ g : (∀ i, D i) → (Fin k → R), IsProdPartitionable k g ∧ d = probDist μ f g}

omit [DecidableEq ι] in
theorem isAddPartitionableWith_iff {G : Type*} [AddCommGroup G] {k : ℕ}
    (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    IsAddPartitionableWith P f ↔
      ∃ g : (j : Fin k) → (∀ i : P.parts j, D i.1) → G,
        ∀ x, f x = ∑ j : Fin k, g j (fun i ↦ x i.1) :=
  Iff.rfl

omit [DecidableEq ι] in
theorem isAddPartitionable_iff {G : Type*} [AddCommGroup G] (k : ℕ) (f : (∀ i, D i) → G) :
    IsAddPartitionable k f ↔ ∃ P : FinPartitionK ι k, IsAddPartitionableWith P f :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem isProdPartitionableWith_iff {R : Type*} {k : ℕ}
    (assign : ι → Fin k) (f : (∀ i, D i) → (Fin k → R)) :
    IsProdPartitionableWith assign f ↔
      ∃ g : (j : Fin k) → (∀ i : {i : ι // assign i = j}, D i.1) → R,
        ∀ x j, f x j = g j (fun i ↦ x i.1) :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem isProdPartitionable_iff {R : Type*} (k : ℕ) (f : (∀ i, D i) → (Fin k → R)) :
    IsProdPartitionable k f ↔ ∃ assign : ι → Fin k, IsProdPartitionableWith assign f :=
  Iff.rfl

omit [DecidableEq ι] in
theorem addPartitionDistWith_le_of_isAddPartitionableWith [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f g : (∀ i, D i) → G)
    (hg : IsAddPartitionableWith P g) :
    addPartitionDistWith μ P f ≤ probDist μ f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro d ⟨g', _, rfl⟩
  exact probDist_nonneg μ f g'

omit [DecidableEq ι] in
theorem addPartitionDist_le_of_isAddPartitionable [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f g : (∀ i, D i) → G)
    (hg : IsAddPartitionable k g) :
    addPartitionDist k μ f ≤ probDist μ f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro d ⟨g', _, rfl⟩
  exact probDist_nonneg μ f g'

omit [DecidableEq ι] in
theorem addPartitionDist_le_addPartitionDistWith [∀ i, Fintype (D i)]
    {G : Type*} [AddCommGroup G] {k : ℕ}
    (μ : ∀ i, PMF (D i)) (P : FinPartitionK ι k) (f : (∀ i, D i) → G) :
    addPartitionDist k μ f ≤ addPartitionDistWith μ P f := by
  have hne : {d : ℝ | ∃ g : (∀ i, D i) → G,
      IsAddPartitionableWith P g ∧ d = probDist μ f g}.Nonempty :=
    ⟨probDist μ f (fun _ ↦ 0), fun _ ↦ 0, ⟨fun _ _ ↦ 0, fun _ ↦ by simp⟩, rfl⟩
  refine le_csInf hne ?_
  rintro d ⟨g, hg, rfl⟩
  exact addPartitionDist_le_of_isAddPartitionable k μ f g ⟨P, hg⟩

omit [DecidableEq ι] in
theorem prodPartitionDist_le_of_isProdPartitionable [∀ i, Fintype (D i)]
    {R : Type*} (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f g : (∀ i, D i) → (Fin k → R))
    (hg : IsProdPartitionable k g) :
    prodPartitionDist k μ f ≤ probDist μ f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro d ⟨g', _, rfl⟩
  exact probDist_nonneg μ f g'

omit [DecidableEq ι] in
theorem prodPartitionDist_nonneg [∀ i, Fintype (D i)] {R : Type*} (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → (Fin k → R)) :
    0 ≤ prodPartitionDist k μ f := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨g, _, rfl⟩
  exact probDist_nonneg μ f g

omit [DecidableEq ι] in
theorem addPartitionDist_nonneg [∀ i, Fintype (D i)] {G : Type*} [AddCommGroup G] (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → G) :
    0 ≤ addPartitionDist k μ f := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨g, _, rfl⟩
  exact probDist_nonneg μ f g

omit [DecidableEq ι] in
theorem le_addPartitionDist [∀ i, Fintype (D i)] {G : Type*} [AddCommGroup G] (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → G) {c : ℝ}
    (hne : ∃ g₀ : (∀ i, D i) → G, IsAddPartitionable k g₀)
    (hle : ∀ g : (∀ i, D i) → G, IsAddPartitionable k g → c ≤ probDist μ f g) :
    c ≤ addPartitionDist k μ f := by
  rcases hne with ⟨g₀, hg₀⟩
  refine le_csInf ⟨probDist μ f g₀, g₀, hg₀, rfl⟩ ?_
  rintro d ⟨g, hg, rfl⟩
  exact hle g hg

omit [DecidableEq ι] in
theorem le_prodPartitionDist [∀ i, Fintype (D i)] {R : Type*} (k : ℕ)
    (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → (Fin k → R)) {c : ℝ}
    (hne : ∃ g₀ : (∀ i, D i) → (Fin k → R), IsProdPartitionable k g₀)
    (hle : ∀ g : (∀ i, D i) → (Fin k → R), IsProdPartitionable k g → c ≤ probDist μ f g) :
    c ≤ prodPartitionDist k μ f := by
  rcases hne with ⟨g₀, hg₀⟩
  refine le_csInf ⟨probDist μ f g₀, g₀, hg₀, rfl⟩ ?_
  rintro d ⟨g, hg, rfl⟩
  exact hle g hg

end Partitionability

end Papers.lipics_icalp_2021_33
