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

public import Papers.lipics_icalp_2021_33.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Product (`⊗`) Partitionability Testing

This module formalizes Section 5 of Bogdanov–Prakriya (ICALP 2021), establishing a non-adaptive
one-sided tester for `k`-`⊗`-partitionability of functions `f : (∀ i, D i) → (Fin k → R)` under
arbitrary product distributions:

- `prodInf`, `coordInf`, `prodNoDepDist`: tuple influence `Inf(S₁, ..., S_k; f)`, single-variable
  influence `Inf(i; f_T)`, and non-dependence distance `Δ_f(S₁, ..., S_k)`.
- `proposition21_ordered`: exact hybrid bound for prefix-monotone tuples `S j = {i | assign i < j}`
  (and symmetrically suffix-monotone tuples `S j = {i | j < assign i}`).
- `proposition21_counterexample`: compiling counterexample showing that the unrestricted form of
  Proposition 21 fails for arbitrary tuples `(S₁, ..., S_k)` even on uniform `{0, 1}³` with `k = 7`
  (`prodInf = 13/32 > 12/32 = ∑ i, coordInf i (J i)`).
- **Claim 22** (`claim22`): `Δ_f(S₁, ..., S_k) ≤ Inf(S₁, ..., S_k; f)`.
- `prodPartitionDist_le_five_mul_sum_coordInf`: unconditional distance bound via two-way prefix /
  suffix hybrids and a stopping-time plurality argument, repairing the Proposition 21 gap in the
  proof of Lemma 24.
- **Claim 23** (`claim23`): for `2 ≤ k` and maximizer `d : Fin k` of `Inf(i; f_j)`, there is a
  bipartition `(P, Pᶜ)` of `Fin k` with both `Inf(i; f_P)` and `Inf(i; f_{Pᶜ})` at least
  `Inf(i; f_{(Fin k) \ {d}}) / 3`.
- **Lemma 24** (`lemma24`): if `2 ≤ k`, there exist bipartitions `(P i, (P i)ᶜ)` of `Fin k` with
  `prodPartitionDist k μ f / 15 ≤ ∑ i, min (Inf(i; f_{P i})) (Inf(i; f_{(P i)ᶜ}))`.
(Algorithm 4 and Theorem 3 are formalized in `ProductPartitionTest.lean`.)
-/

public section

namespace Papers.lipics_icalp_2021_33

open Finset
open scoped BigOperators

section InfluenceAndDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]
variable {R : Type*} {k : ℕ}

/-- Joint tuple influence
`Inf(S₁, ..., S_k; f) = Pr_{x, y ~ μ}[∃ j, f x j ≠ f (mix (S j) y x) j]`. -/
noncomputable def prodInf (μ : ∀ i, PMF (D i)) (S : Fin k → Finset ι)
    (f : (∀ i, D i) → (Fin k → R)) : ℝ := by
  classical
  exact ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
    if ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j then
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
    else 0

/-- Single-coordinate influence
`Inf(i; f_T) = Pr_{x, y ~ μ}[∃ j ∈ T, f x j ≠ f (mix {i} y x) j]`. -/
noncomputable def coordInf (μ : ∀ i, PMF (D i)) (i : ι) (T : Finset (Fin k))
    (f : (∀ i, D i) → (Fin k → R)) : ℝ := by
  classical
  exact ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
    if ∃ j ∈ T, f x j ≠ f (mix {i} y x) j then
      (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
    else 0

theorem sum_pi_toReal (μ : ∀ i, PMF (D i)) :
    (∑ x : ∀ i, D i, (Cslib.Probability.PMF.pi μ x).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x)]
  have htsum : (∑ x : ∀ i, D i, Cslib.Probability.PMF.pi μ x) = 1 := by
    simpa [tsum_fintype] using (Cslib.Probability.PMF.pi μ).tsum_coe
  rw [htsum, ENNReal.toReal_one]

theorem prodInf_nonneg (μ : ∀ i, PMF (D i)) (S : Fin k → Finset ι)
    (f : (∀ i, D i) → (Fin k → R)) : 0 ≤ prodInf μ S f := by
  classical
  unfold prodInf
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> positivity

theorem coordInf_eq [DecidableEq R] (μ : ∀ i, PMF (D i)) (i : ι) (T : Finset (Fin k))
    (f : (∀ i, D i) → (Fin k → R)) :
    coordInf μ i T f = ∑ x : ∀ l, D l, ∑ y : ∀ l, D l,
      if ∃ j ∈ T, f x j ≠ f (mix {i} y x) j then
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
      else 0 := by
  classical
  unfold coordInf
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : ∃ j ∈ T, f x j ≠ f (mix {i} y x) j <;> simp [h]

theorem coordInf_nonneg (μ : ∀ i, PMF (D i)) (i : ι) (T : Finset (Fin k))
    (f : (∀ i, D i) → (Fin k → R)) : 0 ≤ coordInf μ i T f := by
  classical
  unfold coordInf
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> positivity

theorem coordInf_le_one (μ : ∀ i, PMF (D i)) (i : ι) (T : Finset (Fin k))
    (f : (∀ i, D i) → (Fin k → R)) : coordInf μ i T f ≤ 1 := by
  classical
  unfold coordInf
  have hle :
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if ∃ j ∈ T, f x j ≠ f (mix {i} y x) j then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) ≤
      ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal := by
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs
    · exact le_rfl
    · positivity
  refine hle.trans_eq ?_
  simp_rw [← Finset.mul_sum, sum_pi_toReal, mul_one]
  exact sum_pi_toReal μ

theorem coordInf_mono (μ : ∀ i, PMF (D i)) (i : ι) {T₁ T₂ : Finset (Fin k)} (h : T₁ ⊆ T₂)
    (f : (∀ i, D i) → (Fin k → R)) :
    coordInf μ i T₁ f ≤ coordInf μ i T₂ f := by
  classical
  unfold coordInf
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h1 : ∃ j ∈ T₁, f x j ≠ f (mix {i} y x) j
  · rcases h1 with ⟨j, hj, hne⟩
    have h2 : ∃ j ∈ T₂, f x j ≠ f (mix {i} y x) j := ⟨j, h hj, hne⟩
    simp [h2, show ∃ j ∈ T₁, f x j ≠ f (mix {i} y x) j from ⟨j, hj, hne⟩]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

theorem coordInf_union_le (μ : ∀ i, PMF (D i)) (i : ι) (T₁ T₂ : Finset (Fin k))
    (f : (∀ i, D i) → (Fin k → R)) :
    coordInf μ i (T₁ ∪ T₂) f ≤ coordInf μ i T₁ f + coordInf μ i T₂ f := by
  classical
  unfold coordInf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h1 : ∃ j ∈ T₁, f x j ≠ f (mix {i} y x) j
  · by_cases h2 : ∃ j ∈ T₂, f x j ≠ f (mix {i} y x) j
    · have hu : ∃ j ∈ T₁ ∪ T₂, f x j ≠ f (mix {i} y x) j := by
        rcases h1 with ⟨j, hj, hne⟩; exact ⟨j, mem_union_left T₂ hj, hne⟩
      simp only [h1, h2, hu, ↓reduceIte]
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal *
          (Cslib.Probability.PMF.pi μ y).toReal := by positivity
      linarith
    · have hu : ∃ j ∈ T₁ ∪ T₂, f x j ≠ f (mix {i} y x) j := by
        rcases h1 with ⟨j, hj, hne⟩; exact ⟨j, mem_union_left T₂ hj, hne⟩
      simp only [h1, h2, hu, ↓reduceIte]
      linarith
  · by_cases h2 : ∃ j ∈ T₂, f x j ≠ f (mix {i} y x) j
    · have hu : ∃ j ∈ T₁ ∪ T₂, f x j ≠ f (mix {i} y x) j := by
        rcases h2 with ⟨j, hj, hne⟩; exact ⟨j, mem_union_right T₁ hj, hne⟩
      simp only [h1, h2, hu, ↓reduceIte]
      linarith
    · have hu : ¬ ∃ j ∈ T₁ ∪ T₂, f x j ≠ f (mix {i} y x) j := by
        rintro ⟨j, hj, hne⟩
        rcases mem_union.mp hj with hj1 | hj2
        · exact h1 ⟨j, hj1, hne⟩
        · exact h2 ⟨j, hj2, hne⟩
      simp only [h1, h2, hu, ↓reduceIte]
      linarith

theorem coordInf_empty (μ : ∀ i, PMF (D i)) (i : ι) (f : (∀ i, D i) → (Fin k → R)) :
    coordInf μ i ∅ f = 0 := by
  classical
  unfold coordInf
  simp

/-- Predicate stating that `g x j` does not depend on any coordinate in `S j`. -/
def IsNoDep (S : Fin k → Finset ι) (g : (∀ i, D i) → (Fin k → R)) : Prop :=
  ∀ (j : Fin k) (x y : ∀ i, D i), (∀ i, i ∉ S j → x i = y i) → g x j = g y j

/-- Non-dependence distance `Δ_f(S₁, ..., S_k)`: distance from `f` to the closest `g` whose
`j`-th output coordinate does not depend on inputs in `S j`. -/
noncomputable def prodNoDepDist (μ : ∀ i, PMF (D i)) (S : Fin k → Finset ι)
    (f : (∀ i, D i) → (Fin k → R)) : ℝ :=
  sInf {d : ℝ | ∃ g : (∀ i, D i) → (Fin k → R), IsNoDep S g ∧ d = probDist μ f g}

omit [DecidableEq ι] in
theorem prodNoDepDist_le (μ : ∀ i, PMF (D i)) (S : Fin k → Finset ι)
    (f g : (∀ i, D i) → (Fin k → R)) (hg : IsNoDep S g) :
    prodNoDepDist μ S f ≤ probDist μ f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro d ⟨g', _, rfl⟩
  exact probDist_nonneg μ f g'

/-- **Claim 22 (averaging witness)**: there exists a reference point `a : ∀ i, D i` such that
`g x j := f (mix (S j) a x) j` does not depend on `S j` and has `probDist μ f g ≤ prodInf μ S f`. -/
theorem exists_noDep_probDist_le_prodInf (μ : ∀ i, PMF (D i)) (S : Fin k → Finset ι)
    (f : (∀ i, D i) → (Fin k → R)) :
    ∃ a : ∀ i, D i,
      IsNoDep S (fun x j ↦ f (mix (S j) a x) j) ∧
      probDist μ f (fun x j ↦ f (mix (S j) a x) j) ≤ prodInf μ S f := by
  classical
  have hne : (univ : Finset (∀ i, D i)).Nonempty := by
    have hsum := sum_pi_toReal μ
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hsum
    simp at hsum
  let d : (∀ i, D i) → ℝ := fun a ↦ probDist μ f (fun x j ↦ f (mix (S j) a x) j)
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image univ d hne
  have havg : (∑ a : ∀ i, D i, (Cslib.Probability.PMF.pi μ a).toReal * d a) = prodInf μ S f := by
    unfold prodInf
    simp only [d, probDist_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : (f x ≠ fun j ↦ f (mix (S j) a x) j) ↔ ∃ j : Fin k, f x j ≠ f (mix (S j) a x) j := by
      simp [funext_iff]
    by_cases h : ∃ j : Fin k, f x j ≠ f (mix (S j) a x) j
    · have h' : f x ≠ fun j ↦ f (mix (S j) a x) j := hiff.mpr h
      simp [h, h', mul_comm]
    · have h' : ¬ (f x ≠ fun j ↦ f (mix (S j) a x) j) := mt hiff.mp h
      simp [h, h']
  have hmin : d a₀ ≤ prodInf μ S f := by
    rw [← havg]
    calc d a₀ = (∑ a : ∀ i, D i, (Cslib.Probability.PMF.pi μ a).toReal) * d a₀ := by
          rw [sum_pi_toReal, one_mul]
      _ = ∑ a : ∀ i, D i, (Cslib.Probability.PMF.pi μ a).toReal * d a₀ := Finset.sum_mul ..
      _ ≤ ∑ a : ∀ i, D i, (Cslib.Probability.PMF.pi μ a).toReal * d a := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (ha₀ a (mem_univ a)) ENNReal.toReal_nonneg
  refine ⟨a₀, ?_, hmin⟩
  intro j x y hxy
  have hmix : mix (S j) a₀ x = mix (S j) a₀ y := by
    funext i
    by_cases hi : i ∈ S j
    · rw [mix_apply_of_mem hi, mix_apply_of_mem hi]
    · rw [mix_apply_of_notMem hi, mix_apply_of_notMem hi, hxy i hi]
  dsimp only
  rw [hmix]

/-- **Claim 22**: `Δ_f(S₁, ..., S_k) ≤ Inf(S₁, ..., S_k; f)`. -/
theorem claim22 (μ : ∀ i, PMF (D i)) (S : Fin k → Finset ι)
    (f : (∀ i, D i) → (Fin k → R)) :
    prodNoDepDist μ S f ≤ prodInf μ S f := by
  obtain ⟨a, hnd, hle⟩ := exists_noDep_probDist_le_prodInf μ S f
  exact (prodNoDepDist_le μ S f _ hnd).trans hle

/-- Measure-preserving involution swapping coordinates in `U` between `x` and `y`. -/
private theorem sum_mix_swap {β : Type*} [AddCommMonoid β]
    (U : Finset ι) (F : (∀ i, D i) → (∀ i, D i) → β) :
    (∑ x : ∀ i, D i, ∑ y : ∀ i, D i, F (mix U y x) (mix U x y)) =
      ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, F x y := by
  let e : ((∀ i, D i) × (∀ i, D i)) ≃ ((∀ i, D i) × (∀ i, D i)) :=
    { toFun := fun p ↦ (mix U p.2 p.1, mix U p.1 p.2)
      invFun := fun p ↦ (mix U p.2 p.1, mix U p.1 p.2)
      left_inv := fun ⟨x, y⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          by_cases hi : i ∈ U <;> simp [hi]
      right_inv := fun ⟨x, y⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          by_cases hi : i ∈ U <;> simp [hi] }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun p ↦ F p.1 p.2)

/-- **Exact hybrid bound for nested (chain-ordered) sets** (`Proposition 21` for prefix-monotone
tuples `S j = {i | assign i < j}`):
`Inf(S; f) ≤ ∑ i : ι, Inf(i; f_{j | assign i < j})`. -/
theorem proposition21_lt (μ : ∀ i, PMF (D i)) (assign : ι → Fin k)
    (f : (∀ i, D i) → (Fin k → R)) :
    prodInf μ (fun j ↦ univ.filter fun i : ι ↦ assign i < j) f ≤
      ∑ i : ι, coordInf μ i (univ.filter fun j : Fin k ↦ assign i < j) f := by
  classical
  let n := Fintype.card ι
  let e0 : ι ≃ Fin n := Fintype.equivFin ι
  -- Sort `Fin n` by `assign (e0.symm ·)` so `e : ι ≃ Fin n` is monotone in `assign`.
  let perm : Equiv.Perm (Fin n) := Tuple.sort (fun m : Fin n ↦ assign (e0.symm m))
  let e : ι ≃ Fin n := e0.trans perm.symm
  have he_mono : ∀ i₁ i₂ : ι, assign i₁ < assign i₂ → (e i₁).1 < (e i₂).1 := by
    intro i₁ i₂ hlt
    have hsorted : Monotone ((fun m : Fin n ↦ assign (e0.symm m)) ∘ perm) :=
      Tuple.monotone_sort (fun m : Fin n ↦ assign (e0.symm m))
    by_contra hge
    push Not at hge
    have hle : assign (e0.symm (perm (e i₂))) ≤ assign (e0.symm (perm (e i₁))) := hsorted hge
    have he1 : e0.symm (perm (e i₁)) = i₁ := by simp [e]
    have he2 : e0.symm (perm (e i₂)) = i₂ := by simp [e]
    rw [he1, he2] at hle
    exact not_lt_of_ge hle hlt
  let S : Fin k → Finset ι := fun j ↦ univ.filter fun i : ι ↦ assign i < j
  let P : ℕ → Finset ι := fun m ↦ univ.filter fun i : ι ↦ (e i).1 < m
  have hP0 : P 0 = ∅ := by ext i; simp [P]
  have hPn : P n = univ := by ext i; simp [P, n]
  have hPstep : ∀ m : Fin n, P (m.1 + 1) = insert (e.symm m) (P m.1) := by
    intro m
    ext i
    simp only [P, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr h
      · left
        have heq : e i = m := Fin.ext h
        simpa [heq] using (e.symm_apply_apply i).symm
    · rintro (rfl | hlt)
      · simp
      · exact Nat.lt_succ_of_lt hlt
  -- Key nestedness: if `assign (e.symm m) < j`, then `S j ∩ P m = P m` and
  -- `S j ∩ P (m + 1) = P (m + 1)`.
  have hnest : ∀ (m : Fin n) (j : Fin k), assign (e.symm m) < j →
      S j ∩ P m.1 = P m.1 ∧ S j ∩ P (m.1 + 1) = P (m.1 + 1) := by
    intro m j hlt
    have hsub1 : P m.1 ⊆ S j := by
      intro i hi
      simp only [P, S, mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hge
      push Not at hge
      have : assign (e.symm m) < assign i := lt_of_lt_of_le hlt hge
      have hlt' := he_mono (e.symm m) i this
      simp only [Equiv.apply_symm_apply] at hlt'
      omega
    have hsub2 : P (m.1 + 1) ⊆ S j := by
      rw [hPstep m]
      refine Finset.insert_subset ?_ hsub1
      simp [S, hlt]
    exact ⟨Finset.inter_eq_right.mpr hsub1, Finset.inter_eq_right.mpr hsub2⟩
  -- Pointwise hybrid bound on `(x, y)`.
  have hpoint : ∀ x y : ∀ i, D i,
      (if ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j then (1 : ℝ) else 0) ≤
        ∑ m : Fin n,
          if ∃ j : Fin k, assign (e.symm m) < j ∧
              f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
            (1 : ℝ)
          else 0 := by
    intro x y
    by_cases hE : ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j
    · rcases hE with ⟨j, hne⟩
      have hex : ∃ m : Fin n,
          f (mix (S j ∩ P m.1) y x) j ≠ f (mix (S j ∩ P (m.1 + 1)) y x) j := by
        by_contra hall
        push Not at hall
        have hind : ∀ t : ℕ, t ≤ n → f (mix (S j ∩ P t) y x) j = f x j := by
          intro t ht
          induction t with
          | zero => simp [hP0]
          | succ t ih =>
            have hlt : t < n := Nat.lt_of_succ_le ht
            rw [← hall ⟨t, hlt⟩, ih (Nat.le_of_lt hlt)]
        have hn := hind n le_rfl
        rw [hPn, Finset.inter_univ] at hn
        exact hne hn.symm
      rcases hex with ⟨m₀, hm₀⟩
      have hlt_j : assign (e.symm m₀) < j := by
        by_contra hnot
        have hnotmem : e.symm m₀ ∉ S j := by simp [S, hnot]
        have heq_set : S j ∩ P (m₀.1 + 1) = S j ∩ P m₀.1 := by
          rw [hPstep m₀]
          ext i
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hiS, rfl | hiP⟩
            · exact absurd hiS hnotmem
            · exact ⟨hiS, hiP⟩
          · rintro ⟨hiS, hiP⟩
            exact ⟨hiS, Or.inr hiP⟩
        rw [heq_set] at hm₀
        exact hm₀ rfl
      have ⟨h1, h2⟩ := hnest m₀ j hlt_j
      rw [h1, h2] at hm₀
      have hL1 : (if ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j then (1 : ℝ) else 0) = 1 := by
        simp [show ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j from ⟨j, hne⟩]
      have hR1 :
          (if ∃ j : Fin k, assign (e.symm m₀) < j ∧
              f (mix (P m₀.1) y x) j ≠ f (mix (P (m₀.1 + 1)) y x) j then
            (1 : ℝ)
          else 0) = 1 := by
        simp [show ∃ j : Fin k, assign (e.symm m₀) < j ∧
          f (mix (P m₀.1) y x) j ≠ f (mix (P (m₀.1 + 1)) y x) j from ⟨j, hlt_j, hm₀⟩]
      have hsingle := Finset.single_le_sum
        (f := fun m : Fin n ↦
          if ∃ j : Fin k, assign (e.symm m) < j ∧
              f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
            (1 : ℝ)
          else 0)
        (fun m _ ↦ by split_ifs <;> norm_num) (mem_univ m₀)
      linarith
    · simp only [hE, ↓reduceIte]
      exact Finset.sum_nonneg fun m _ ↦ by split_ifs <;> norm_num
  -- Average over `(x, y) ~ μ × μ`.
  have havg :
      prodInf μ S f ≤
        ∑ m : Fin n, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if ∃ j : Fin k, assign (e.symm m) < j ∧
              f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
    unfold prodInf
    have hcomm :
        (∑ m : Fin n, ∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
          if ∃ j : Fin k, assign (e.symm m) < j ∧
              f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0) =
        ∑ x : ∀ i, D i, ∑ y : ∀ i, D i, ∑ m : Fin n,
          if ∃ j : Fin k, assign (e.symm m) < j ∧
              f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
          else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hpoint x y)
      (show 0 ≤ (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal by
        positivity)
    rw [Finset.sum_mul] at hmul
    calc (if ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j then
            (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal else 0)
        = (if ∃ j : Fin k, f x j ≠ f (mix (S j) y x) j then (1 : ℝ) else 0) *
            ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal) := by
          split_ifs <;> ring
      _ ≤ ∑ m : Fin n,
            (if ∃ j : Fin k, assign (e.symm m) < j ∧
                f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then (1 : ℝ) else 0) *
              ((Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal) :=
          hmul
      _ = ∑ m : Fin n,
            if ∃ j : Fin k, assign (e.symm m) < j ∧
                f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
              (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
            else 0 := Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  -- Each step `m` equals `coordInf μ (e.symm m) {j | assign (e.symm m) < j} f`
  -- via swapping `P m.1`.
  have hstep_eq : ∀ m : Fin n,
      (∑ x : ∀ i, D i, ∑ y : ∀ i, D i,
        if ∃ j : Fin k, assign (e.symm m) < j ∧
            f (mix (P m.1) y x) j ≠ f (mix (P (m.1 + 1)) y x) j then
          (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal
        else 0) =
      coordInf μ (e.symm m) (univ.filter fun j : Fin k ↦ assign (e.symm m) < j) f := by
    intro m
    unfold coordInf
    rw [← sum_mix_swap (P m.1)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hnotmem : e.symm m ∉ P m.1 := by simp [P]
    have hm0 : mix (P m.1) (mix (P m.1) x y) (mix (P m.1) y x) = x := by
      funext i
      by_cases hiP : i ∈ P m.1 <;> simp [hiP]
    have hm1 : mix (P (m.1 + 1)) (mix (P m.1) x y) (mix (P m.1) y x) = mix {e.symm m} y x := by
      funext i
      rw [hPstep m]
      by_cases hi : i = e.symm m
      · subst hi; simp [hnotmem]
      · by_cases hiP : i ∈ P m.1 <;> simp [hi, hiP]
    have hpi_swap :
        (Cslib.Probability.PMF.pi μ (mix (P m.1) y x)).toReal *
          (Cslib.Probability.PMF.pi μ (mix (P m.1) x y)).toReal =
        (Cslib.Probability.PMF.pi μ x).toReal * (Cslib.Probability.PMF.pi μ y).toReal := by
      have h1 : Cslib.Probability.PMF.pi μ (mix (P m.1) y x) *
          Cslib.Probability.PMF.pi μ (mix (P m.1) x y) =
          Cslib.Probability.PMF.pi μ x * Cslib.Probability.PMF.pi μ y := by
        simp only [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ P m.1 <;> simp [hi, mul_comm]
      rw [← ENNReal.toReal_mul, h1, ENNReal.toReal_mul]
    rw [hm0, hm1, hpi_swap]
    have hiff :
        (∃ j : Fin k, assign (e.symm m) < j ∧ f x j ≠ f (mix {e.symm m} y x) j) ↔
        (∃ j ∈ univ.filter (fun j : Fin k ↦ assign (e.symm m) < j),
            f x j ≠ f (mix {e.symm m} y x) j) := by
      simp
    simp only [hiff]
  refine havg.trans_eq ?_
  simp_rw [hstep_eq]
  exact Equiv.sum_comp e.symm (fun i ↦ coordInf μ i (univ.filter fun j : Fin k ↦ assign i < j) f)

/-- Symmetric exact hybrid bound for suffix-monotone tuples `S j = {i | j < assign i}`. -/
theorem proposition21_gt (μ : ∀ i, PMF (D i)) (assign : ι → Fin k)
    (f : (∀ i, D i) → (Fin k → R)) :
    prodInf μ (fun j ↦ univ.filter fun i : ι ↦ j < assign i) f ≤
      ∑ i : ι, coordInf μ i (univ.filter fun j : Fin k ↦ j < assign i) f := by
  classical
  let assign' : ι → Fin k := fun i ↦ Fin.rev (assign i)
  let f' : (∀ i, D i) → (Fin k → R) := fun x j ↦ f x (Fin.rev j)
  have hlt := proposition21_lt μ assign' f'
  have hL : prodInf μ (fun j ↦ univ.filter fun i : ι ↦ assign' i < j) f' =
      prodInf μ (fun j ↦ univ.filter fun i : ι ↦ j < assign i) f := by
    unfold prodInf
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff :
        (∃ j : Fin k, f' x j ≠ f' (mix (univ.filter fun i ↦ assign' i < j) y x) j) ↔
        (∃ j : Fin k, f x j ≠ f (mix (univ.filter fun i ↦ j < assign i) y x) j) := by
      constructor
      · rintro ⟨j, hne⟩
        refine ⟨Fin.rev j, ?_⟩
        have hset : (univ.filter fun i : ι ↦ assign' i < j) =
            (univ.filter fun i : ι ↦ Fin.rev j < assign i) := by
          ext i
          simp only [assign', mem_filter, mem_univ, true_and, Fin.rev_lt_iff]
        rw [hset] at hne
        exact hne
      · rintro ⟨j, hne⟩
        refine ⟨Fin.rev j, ?_⟩
        have hset : (univ.filter fun i : ι ↦ assign' i < Fin.rev j) =
            (univ.filter fun i : ι ↦ j < assign i) := by
          ext i
          simp only [assign', mem_filter, mem_univ, true_and, Fin.rev_lt_rev]
        simpa only [f', Fin.rev_rev, hset] using hne
    simp [hiff]
  have hR :
      (∑ i : ι, coordInf μ i (univ.filter fun j : Fin k ↦ assign' i < j) f') =
        ∑ i : ι, coordInf μ i (univ.filter fun j : Fin k ↦ j < assign i) f := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold coordInf
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff :
        (∃ j ∈ univ.filter (fun j : Fin k ↦ assign' i < j), f' x j ≠ f' (mix {i} y x) j) ↔
        (∃ j ∈ univ.filter (fun j : Fin k ↦ j < assign i), f x j ≠ f (mix {i} y x) j) := by
      constructor
      · rintro ⟨j, hj, hne⟩
        simp only [assign', mem_filter, mem_univ, true_and, Fin.rev_lt_iff] at hj
        exact ⟨Fin.rev j, by simp [hj], hne⟩
      · rintro ⟨j, hj, hne⟩
        simp only [mem_filter, mem_univ, true_and] at hj
        refine ⟨Fin.rev j, ?_, ?_⟩
        · simp only [assign', mem_filter, mem_univ, true_and, Fin.rev_lt_rev]; exact hj
        · simpa only [f', Fin.rev_rev] using hne
    simp only [hiff]
  rw [hL, hR] at hlt
  exact hlt

/-- **Counterexample to unrestricted Proposition 21**: on uniform `{0, 1}³` with `k = 7` output
coordinates and `S` enumerating the `7` nonempty subsets of `Fin 3`, the constant-tuple indicator
`f x _ := (x = fun _ ↦ false)` satisfies
`prodInf μ S f = 13 / 32 > 12 / 32 = ∑ i, coordInf μ i (J i) f`.
See `README.md` (`## Formalization Notes`). -/
theorem proposition21_counterexample :
    let S : Fin 7 → Finset (Fin 3) := fun j ↦
      match j.1 with
      | 0 => {0}
      | 1 => {1}
      | 2 => {2}
      | 3 => {0, 1}
      | 4 => {0, 2}
      | 5 => {1, 2}
      | _ => {0, 1, 2}
    let f : (Fin 3 → Bool) → (Fin 7 → Bool) := fun x _ ↦ decide (x = fun _ ↦ false)
    (∑ i : Fin 3, coordInf (fun _ : Fin 3 ↦ uniformBoolPMF) i
        (univ.filter fun j : Fin 7 ↦ i ∈ S j) f) <
      prodInf (fun _ : Fin 3 ↦ uniformBoolPMF) S f := by
  intro S f
  have hpi : ∀ x : Fin 3 → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin 3 ↦ uniformBoolPMF) x).toReal = (1 / 8 : ℝ) := by
    intro x
    simp only [Cslib.Probability.PMF.pi_apply, uniformBoolPMF_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hmix : ∀ (U : Finset (Fin 3)) (a b : Fin 3 → Bool),
      mix U a b = fun i ↦ if i ∈ U then a i else b i :=
    fun U a b ↦ funext fun i ↦ mix_apply U a b i
  have hL :
      prodInf (fun _ : Fin 3 ↦ uniformBoolPMF) S f =
        ((univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
          ∃ j : Fin 7, f p.1 j ≠ f (mix (S j) p.2 p.1) j).card : ℝ) * (1 / 64 : ℝ) := by
    classical
    unfold prodInf
    simp_rw [hpi]
    rw [← Fintype.sum_prod_type']
    have hpull :
        (∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
          if ∃ j : Fin 7, f p.1 j ≠ f (mix (S j) p.2 p.1) j then (1 / 8 : ℝ) * (1 / 8 : ℝ)
          else 0) =
        ∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
          if ∃ j : Fin 7, f p.1 j ≠ f (mix (S j) p.2 p.1) j then (1 / 64 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> norm_num
    rw [hpull, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hR_i : ∀ i : Fin 3,
      coordInf (fun _ : Fin 3 ↦ uniformBoolPMF) i (univ.filter fun j : Fin 7 ↦ i ∈ S j) f =
        ((univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
          ∃ j ∈ univ.filter (fun j : Fin 7 ↦ i ∈ S j),
            f p.1 j ≠ f (mix {i} p.2 p.1) j).card : ℝ) * (1 / 64 : ℝ) := by
    intro i
    classical
    unfold coordInf
    simp_rw [hpi]
    rw [← Fintype.sum_prod_type']
    have hpull :
        (∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
          if ∃ j ∈ univ.filter (fun j : Fin 7 ↦ i ∈ S j), f p.1 j ≠ f (mix {i} p.2 p.1) j then
            (1 / 8 : ℝ) * (1 / 8 : ℝ)
          else 0) =
        ∑ p : (Fin 3 → Bool) × (Fin 3 → Bool),
          if ∃ j ∈ univ.filter (fun j : Fin 7 ↦ i ∈ S j), f p.1 j ≠ f (mix {i} p.2 p.1) j then
            (1 / 64 : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> norm_num
    rw [hpull, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcL :
      (univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
        ∃ j : Fin 7, f p.1 j ≠ f (mix (S j) p.2 p.1) j).card = 26 := by
    simp_rw [hmix]; decide
  have hc0 :
      (univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
        ∃ j ∈ univ.filter (fun j : Fin 7 ↦ (0 : Fin 3) ∈ S j),
          f p.1 j ≠ f (mix {(0 : Fin 3)} p.2 p.1) j).card = 8 := by
    simp_rw [hmix]; decide
  have hc1 :
      (univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
        ∃ j ∈ univ.filter (fun j : Fin 7 ↦ (1 : Fin 3) ∈ S j),
          f p.1 j ≠ f (mix {(1 : Fin 3)} p.2 p.1) j).card = 8 := by
    simp_rw [hmix]; decide
  have hc2 :
      (univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
        ∃ j ∈ univ.filter (fun j : Fin 7 ↦ (2 : Fin 3) ∈ S j),
          f p.1 j ≠ f (mix {(2 : Fin 3)} p.2 p.1) j).card = 8 := by
    simp_rw [hmix]; decide
  rw [hL, hcL, Fin.sum_univ_three, hR_i 0, hR_i 1, hR_i 2, hc0, hc1, hc2]
  norm_num

end InfluenceAndDistance

section StoppingTimeAndLemma24

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ι → Type*} [∀ i, Fintype (D i)]
variable {R : Type*} {k : ℕ}

/-- Splitting a dependent product `∀ i, D i` along a decidable predicate `P : ι → Prop`. -/
private def splitPiEquiv (P : ι → Prop) [DecidablePred P] :
    (∀ i, D i) ≃ (∀ i : {i : ι // P i}, D i.1) × (∀ i : {i : ι // ¬ P i}, D i.1) where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun p i := if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv x := by funext i; by_cases h : P i <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_) <;> simp [hi]

omit [DecidableEq ι] in
/-- **Stopping-time plurality approximation**: if `f̃` depends only on `{i | j ≤ assign i}` and `f̂`
depends only on `{i | assign i ≤ j}`, then there exists a `k`-`⊗`-partitionable function `G` (with
assignment `assign`) such that `probDist μ f̂ G ≤ 2 * probDist μ f̃ f̂`. -/
theorem exists_prodPart_of_prefix_suffix (μ : ∀ i, PMF (D i)) (assign : ι → Fin k)
    (f_suf f_pre : (∀ i, D i) → (Fin k → R))
    (hsuf : ∀ j x y, (∀ i, j ≤ assign i → x i = y i) → f_suf x j = f_suf y j)
    (hpre : ∀ j x y, (∀ i, assign i ≤ j → x i = y i) → f_pre x j = f_pre y j) :
    ∃ G : (∀ i, D i) → (Fin k → R),
      IsProdPartitionableWith assign G ∧
      probDist μ f_pre G ≤ 2 * probDist μ f_suf f_pre := by
  classical
  have hdom_ne : Nonempty (∀ i, D i) := by
    have hsum := sum_pi_toReal μ
    by_contra h
    have hemp : IsEmpty (∀ i, D i) := not_nonempty_iff.mp h
    rw [Finset.sum_eq_zero (fun x _ ↦ (hemp.false x).elim)] at hsum
    norm_num at hsum
  let x0 : ∀ i, D i := Classical.arbitrary _
  -- Conditional weight of value `v : R` for `f_suf · j` over `{i | j < assign i}` given `u` on
  -- `{i | assign i = j}`.
  let wt : (j : Fin k) → (∀ i : {i : ι // assign i = j}, D i.1) → R → ℝ := fun j u v ↦
    ∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
      let x : ∀ i, D i := fun i ↦
        if h1 : assign i = j then u ⟨i, h1⟩
        else if h2 : j < assign i then w ⟨i, h2⟩
        else x0 i
      if f_suf x j = v then
        (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
      else 0
  -- Plurality value `g j u` maximizing `wt j u v` over the finite nonempty image of `f_suf · j`.
  let vals : Fin k → Finset R := fun j ↦ univ.image fun x : ∀ i, D i ↦ f_suf x j
  have hvals_ne : ∀ j : Fin k, (vals j).Nonempty :=
    fun j ↦ ⟨f_suf x0 j, mem_image_of_mem _ (mem_univ x0)⟩
  let g : (j : Fin k) → (∀ i : {i : ι // assign i = j}, D i.1) → R := fun j u ↦
    Classical.choose (Finset.exists_max_image (vals j) (wt j u) (hvals_ne j))
  have hg_max : ∀ (j : Fin k) (u : ∀ i : {i : ι // assign i = j}, D i.1) (v : R),
      v ∈ vals j → wt j u v ≤ wt j u (g j u) := by
    intro j u v hv
    exact (Classical.choose_spec (Finset.exists_max_image (vals j) (wt j u) (hvals_ne j))).2 v hv
  have hg_max_all : ∀ (j : Fin k) (u : ∀ i : {i : ι // assign i = j}, D i.1) (v : R),
      wt j u v ≤ wt j u (g j u) := by
    intro j u v
    by_cases hv : v ∈ vals j
    · exact hg_max j u v hv
    · have hzero : wt j u v = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hne : f_suf (fun i ↦ if h1 : assign i = j then u ⟨i, h1⟩
            else if h2 : j < assign i then w ⟨i, h2⟩ else x0 i) j ≠ v := by
          intro heq
          exact hv (mem_image.mpr ⟨_, mem_univ _, heq⟩)
        simp [hne]
      rw [hzero]
      refine Finset.sum_nonneg fun w _ ↦ ?_
      dsimp only
      split_ifs <;> positivity
  -- For any `v ≠ g j u`, `wt j u v ≤ 1 / 2`.
  have hwt_le_half : ∀ (j : Fin k) (u : ∀ i : {i : ι // assign i = j}, D i.1) (v : R),
      v ≠ g j u → wt j u v ≤ 1 / 2 := by
    intro j u v hne
    have hsum_le : wt j u v + wt j u (g j u) ≤ 1 := by
      dsimp only [wt]
      rw [← Finset.sum_add_distrib]
      have h1 :
          (∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
            ((if f_suf (fun i ↦ if h1 : assign i = j then u ⟨i, h1⟩
                else if h2 : j < assign i then w ⟨i, h2⟩ else x0 i) j = v then
                (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
              else 0) +
            (if f_suf (fun i ↦ if h1 : assign i = j then u ⟨i, h1⟩
                else if h2 : j < assign i then w ⟨i, h2⟩ else x0 i) j = g j u then
                (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
              else 0))) ≤
          ∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
            (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hne
        · linarith
        · linarith
        · rw [add_zero]; exact ENNReal.toReal_nonneg
      exact h1.trans_eq (sum_pi_toReal (fun i : {i : ι // j < assign i} ↦ μ i.1))
    have hle := hg_max_all j u v
    linarith
  let G : (∀ i, D i) → (Fin k → R) := fun x j ↦ g j (fun i ↦ x i.1)
  have hG_part : IsProdPartitionableWith assign G :=
    (isProdPartitionableWith_iff assign G).mpr ⟨g, fun _ _ ↦ rfl⟩
  -- Pairwise-disjoint stopping-time events `A j x`.
  let A : Fin k → (∀ i, D i) → Prop := fun j x ↦
    (∀ r : Fin k, r < j → f_pre x r = G x r) ∧ f_pre x j ≠ G x j
  have hA_disj : ∀ (j₁ j₂ : Fin k) (x : ∀ i, D i), A j₁ x → A j₂ x → j₁ = j₂ := by
    intro j₁ j₂ x h1 h2
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exact absurd (h2.1 j₁ hlt) h1.2
    · exact heq
    · exact absurd (h1.1 j₂ hgt) h2.2
  have hA_cover : ∀ x : ∀ i, D i, f_pre x ≠ G x → ∃ j : Fin k, A j x := by
    intro x hne
    have hex : ∃ j : Fin k, f_pre x j ≠ G x j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let S := univ.filter fun j : Fin k ↦ f_pre x j ≠ G x j
    have hSne : S.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let j₀ := S.min' hSne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hSne
    refine ⟨j₀, ?_, (mem_filter.mp hj₀).2⟩
    intro r hr
    by_contra hrne
    have hrmem : r ∈ S := mem_filter.mpr ⟨mem_univ r, hrne⟩
    exact not_lt_of_ge (Finset.min'_le S r hrmem) hr
  -- Bound `probDist μ f_pre G` by summing over the disjoint events `A j`.
  have hsumA :
      probDist μ f_pre G =
        ∑ j : Fin k, ∑ x : ∀ i, D i,
          if A j x then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
    rw [probDist_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hne
    · obtain ⟨j₀, hj₀⟩ := hA_cover x hne
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hne_j
        have hnot : ¬ A j x := fun hAj ↦ hne_j (hA_disj j j₀ x hAj hj₀)
        simp [hnot]
      · intro h; exact absurd (mem_univ j₀) h
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ A j x := fun hAj ↦ hne (fun heq ↦ hAj.2 (congrFun heq j))
      simp [hnot]
  -- For each `j`, `A j` depends only on `{i | assign i ≤ j}`, so conditioning on
  -- `{i | assign i ≤ j}` gives `(1/2) * Pr[A j] ≤ Pr[A j ∧ f_suf x j ≠ f_pre x j]`.
  have hstep : ∀ j : Fin k,
      (1 / 2 : ℝ) * (∑ x : ∀ i, D i, if A j x then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
        ∑ x : ∀ i, D i,
          if A j x ∧ f_suf x j ≠ f_pre x j then (Cslib.Probability.PMF.pi μ x).toReal else 0 := by
    intro j
    let P : ι → Prop := fun i ↦ assign i ≤ j
    let e := splitPiEquiv (D := D) P
    -- Note `{i // ¬ P i}` is equivalent to `{i // j < assign i}`.
    let eGt : (∀ i : {i : ι // ¬ P i}, D i.1) ≃ (∀ i : {i : ι // j < assign i}, D i.1) :=
      { toFun := fun w i ↦ w ⟨i.1, not_le.mpr i.2⟩
        invFun := fun w i ↦ w ⟨i.1, not_le.mp i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hpi_split : ∀ (u : ∀ i : {i : ι // P i}, D i.1)
        (v : ∀ i : {i : ι // ¬ P i}, D i.1),
        (Cslib.Probability.PMF.pi μ (e.symm (u, v))).toReal =
          (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal *
          (Cslib.Probability.PMF.pi (fun i : {i : ι // ¬ P i} ↦ μ i.1) v).toReal := by
      intro u v
      rw [← ENNReal.toReal_mul]
      congr 1
      simp only [Cslib.Probability.PMF.pi_apply]
      have h1 :
          (∏ i : ι, μ i (e.symm (u, v) i)) =
            (∏ i ∈ univ.filter P, μ i (e.symm (u, v) i)) *
            (∏ i ∈ univ.filter (fun i ↦ ¬ P i), μ i (e.symm (u, v) i)) :=
        (Finset.prod_filter_mul_prod_filter_not univ P _).symm
      rw [h1]
      congr 1
      · refine Finset.prod_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hi⟩ _; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩
        · intro i hi; simp [e, splitPiEquiv, (mem_filter.mp hi).2]
      · refine Finset.prod_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hi⟩ _; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩
        · intro i hi; simp [e, splitPiEquiv, (mem_filter.mp hi).2]
    have hL_split :
        (∑ x : ∀ i, D i, if A j x then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
          ∑ u : ∀ i : {i : ι // P i}, D i.1, ∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
            if A j (e.symm (u, eGt.symm w)) then
              (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal *
              (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
            else 0 := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp eGt.symm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hpi_split u (eGt.symm w)]
      have hpi_eq :
          Cslib.Probability.PMF.pi (fun i : {i : ι // ¬ P i} ↦ μ i.1) (eGt.symm w) =
            Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w := by
        simp only [Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_bij (fun i _ ↦ ⟨i.1, not_le.mp i.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact Subtype.ext (by injection h)
        · intro ⟨i, hi⟩ _; exact ⟨⟨i, not_le.mpr hi⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hpi_eq]
    have hR_split :
        (∑ x : ∀ i, D i,
          if A j x ∧ f_suf x j ≠ f_pre x j then (Cslib.Probability.PMF.pi μ x).toReal else 0) =
          ∑ u : ∀ i : {i : ι // P i}, D i.1, ∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
            if A j (e.symm (u, eGt.symm w)) ∧
                f_suf (e.symm (u, eGt.symm w)) j ≠ f_pre (e.symm (u, eGt.symm w)) j then
              (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal *
              (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
            else 0 := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp eGt.symm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hpi_split u (eGt.symm w)]
      have hpi_eq :
          Cslib.Probability.PMF.pi (fun i : {i : ι // ¬ P i} ↦ μ i.1) (eGt.symm w) =
            Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w := by
        simp only [Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_bij (fun i _ ↦ ⟨i.1, not_le.mp i.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact Subtype.ext (by injection h)
        · intro ⟨i, hi⟩ _; exact ⟨⟨i, not_le.mpr hi⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hpi_eq]
    rw [hL_split, hR_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    -- `A j (e.symm (u, eGt.symm w))` and `f_pre (e.symm (u, eGt.symm w)) j` are independent of `w`!
    let w0 : ∀ i : {i : ι // j < assign i}, D i.1 := fun i ↦ x0 i.1
    have hpre_indep : ∀ (r : Fin k) (hr : r ≤ j) (w : ∀ i : {i : ι // j < assign i}, D i.1),
        f_pre (e.symm (u, eGt.symm w)) r = f_pre (e.symm (u, eGt.symm w0)) r := by
      intro r hr w
      refine hpre r _ _ fun i hi ↦ ?_
      have hiP : P i := le_trans hi hr
      simp [e, splitPiEquiv, hiP]
    have hG_indep : ∀ (r : Fin k) (hr : r ≤ j) (w : ∀ i : {i : ι // j < assign i}, D i.1),
        G (e.symm (u, eGt.symm w)) r = G (e.symm (u, eGt.symm w0)) r := by
      intro r hr w
      have hfun :
          (fun i : {i : ι // assign i = r} ↦ e.symm (u, eGt.symm w) i.1) =
            (fun i : {i : ι // assign i = r} ↦ e.symm (u, eGt.symm w0) i.1) := by
        funext ⟨i, hi⟩
        have hiP : P i := by dsimp only [P]; rw [hi]; exact hr
        simp [e, splitPiEquiv, hiP]
      exact congrArg (g r) hfun
    have hA_indep : ∀ w : ∀ i : {i : ι // j < assign i}, D i.1,
        A j (e.symm (u, eGt.symm w)) ↔ A j (e.symm (u, eGt.symm w0)) := by
      intro w
      dsimp only [A]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · rw [← hpre_indep r (le_of_lt hr) w, ← hG_indep r (le_of_lt hr) w]; exact h1 r hr
        · rw [← hpre_indep j le_rfl w, ← hG_indep j le_rfl w]; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · rw [hpre_indep r (le_of_lt hr) w, hG_indep r (le_of_lt hr) w]; exact h1 r hr
        · rw [hpre_indep j le_rfl w, hG_indep j le_rfl w]; exact h2
    by_cases hAu : A j (e.symm (u, eGt.symm w0))
    · let v := f_pre (e.symm (u, eGt.symm w0)) j
      let uj : ∀ i : {i : ι // assign i = j}, D i.1 := fun i ↦ u ⟨i.1, le_of_eq i.2⟩
      have hGu : G (e.symm (u, eGt.symm w0)) j = g j uj := by
        have hfun :
            (fun i : {i : ι // assign i = j} ↦ e.symm (u, eGt.symm w0) i.1) = uj := by
          funext ⟨i, hi⟩
          have hiP : P i := le_of_eq hi
          simp [e, splitPiEquiv, uj, hiP]
        exact congrArg (g j) hfun
      have hvne : v ≠ g j uj := by rw [← hGu]; exact hAu.2
      have hwt := hwt_le_half j uj v hvne
      have hsuf_eq : ∀ w : ∀ i : {i : ι // j < assign i}, D i.1,
          f_suf (e.symm (u, eGt.symm w)) j =
            f_suf (fun i ↦ if h1 : assign i = j then uj ⟨i, h1⟩
              else if h2 : j < assign i then w ⟨i, h2⟩ else x0 i) j := by
        intro w
        refine hsuf j _ _ fun i hi ↦ ?_
        rcases eq_or_lt_of_le hi with heq | hlt
        · have hiP : P i := le_of_eq heq.symm
          simp [e, splitPiEquiv, uj, heq.symm, hiP]
        · have hiP : ¬ P i := not_le.mpr hlt
          have hne_eq : assign i ≠ j := ne_of_gt hlt
          simp [e, splitPiEquiv, eGt, hiP, hne_eq, hlt]
      have hL_eval :
          (∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
            if A j (e.symm (u, eGt.symm w)) then
              (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal *
              (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
            else 0) =
          (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal := by
        have h1 : ∀ w, A j (e.symm (u, eGt.symm w)) := fun w ↦ (hA_indep w).mpr hAu
        simp only [h1, ↓reduceIte, ← Finset.mul_sum,
          sum_pi_toReal (fun i : {i : ι // j < assign i} ↦ μ i.1), mul_one]
      have hR_eval :
          (∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
            if A j (e.symm (u, eGt.symm w)) ∧
                f_suf (e.symm (u, eGt.symm w)) j ≠ f_pre (e.symm (u, eGt.symm w)) j then
              (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal *
              (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
            else 0) =
          (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal *
            (1 - wt j uj v) := by
        have h1 : ∀ w, A j (e.symm (u, eGt.symm w)) := fun w ↦ (hA_indep w).mpr hAu
        have htot :
            (∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
              (if f_suf (e.symm (u, eGt.symm w)) j ≠ v then
                (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
              else 0)) + wt j uj v = 1 := by
          dsimp only [wt]
          rw [← Finset.sum_add_distrib]
          have hadd :
              (∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
                ((if f_suf (e.symm (u, eGt.symm w)) j ≠ v then
                  (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
                else 0) +
                (if f_suf (fun i ↦ if h1 : assign i = j then uj ⟨i, h1⟩
                    else if h2 : j < assign i then w ⟨i, h2⟩ else x0 i) j = v then
                  (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
                else 0))) =
              ∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
                (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← hsuf_eq w]
            by_cases h : f_suf (e.symm (u, eGt.symm w)) j = v <;> simp [h]
          rw [hadd, sum_pi_toReal]
        have hcomp :
            (∑ w : ∀ i : {i : ι // j < assign i}, D i.1,
              if f_suf (e.symm (u, eGt.symm w)) j ≠ v then
                (Cslib.Probability.PMF.pi (fun i : {i : ι // j < assign i} ↦ μ i.1) w).toReal
              else 0) = 1 - wt j uj v := by linarith
        rw [← hcomp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [h1 w, true_and, hpre_indep j le_rfl w, v]
        split_ifs <;> ring
      rw [hL_eval, hR_eval]
      have hnn : 0 ≤ (Cslib.Probability.PMF.pi (fun i : {i : ι // P i} ↦ μ i.1) u).toReal :=
        ENNReal.toReal_nonneg
      nlinarith
    · have hnot : ∀ w, ¬ A j (e.symm (u, eGt.symm w)) := fun w h ↦ hAu ((hA_indep w).mp h)
      simp [hnot]
  -- Sum over `j : Fin k` and use disjointness of `A j`.
  have hdisj_sum :
      (∑ j : Fin k, ∑ x : ∀ i, D i,
        if A j x ∧ f_suf x j ≠ f_pre x j then (Cslib.Probability.PMF.pi μ x).toReal else 0) ≤
      probDist μ f_suf f_pre := by
    rw [probDist_eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hne
    · by_cases hex : ∃ j : Fin k, A j x
      · rcases hex with ⟨j₀, hj₀⟩
        rw [Finset.sum_eq_single j₀]
        · split_ifs
          · exact le_rfl
          · exact ENNReal.toReal_nonneg
        · intro j _ hnej
          have hnot : ¬ A j x := fun hAj ↦ hnej (hA_disj j j₀ x hAj hj₀)
          simp [hnot]
        · intro h; exact absurd (mem_univ j₀) h
      · push Not at hex
        have hzero : (∑ j : Fin k,
            if A j x ∧ f_suf x j ≠ f_pre x j then
              (Cslib.Probability.PMF.pi μ x).toReal
            else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
        rw [hzero]
        exact ENNReal.toReal_nonneg
    · have heq : f_suf x = f_pre x := not_ne_iff.mp hne
      have hzero : (∑ j : Fin k,
          if A j x ∧ f_suf x j ≠ f_pre x j then
            (Cslib.Probability.PMF.pi μ x).toReal
          else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [congrFun heq j]
      rw [hzero]
  have hmain : (1 / 2 : ℝ) * probDist μ f_pre G ≤ probDist μ f_suf f_pre := by
    rw [hsumA, Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ ↦ hstep j).trans hdisj_sum
  exact ⟨G, hG_part, by linarith⟩

/-- Unconditional product-partitionability distance bound in terms of single-coordinate influences:
for any coordinate assignment `assign : ι → Fin k`,
`prodPartitionDist k μ f ≤ 5 * ∑ i : ι, coordInf μ i (univ.erase (assign i)) f`. -/
theorem prodPartitionDist_le_five_mul_sum_coordInf (μ : ∀ i, PMF (D i)) (assign : ι → Fin k)
    (f : (∀ i, D i) → (Fin k → R)) :
    prodPartitionDist k μ f ≤
      5 * ∑ i : ι, coordInf μ i (univ.erase (assign i)) f := by
  classical
  -- Step 1: Forward prefix hybrid yields `f_suf` depending only on `{i | j ≤ assign i}`.
  obtain ⟨a, hsuf_nd, hsuf_le⟩ :=
    exists_noDep_probDist_le_prodInf μ (fun j ↦ univ.filter fun i : ι ↦ assign i < j) f
  let f_suf : (∀ i, D i) → (Fin k → R) :=
    fun x j ↦ f (mix (univ.filter fun i : ι ↦ assign i < j) a x) j
  have hsuf_dist : probDist μ f f_suf ≤ ∑ i : ι, coordInf μ i (univ.erase (assign i)) f := by
    refine hsuf_le.trans ((proposition21_lt μ assign f).trans ?_)
    refine Finset.sum_le_sum fun i _ ↦ coordInf_mono μ i ?_ f
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_erase] at hj ⊢
    exact ⟨ne_of_gt hj, trivial⟩
  -- Step 2: Backward suffix hybrid yields `f_pre` depending only on `{i | assign i ≤ j}`.
  obtain ⟨b, hpre_nd, hpre_le⟩ :=
    exists_noDep_probDist_le_prodInf μ (fun j ↦ univ.filter fun i : ι ↦ j < assign i) f
  let f_pre : (∀ i, D i) → (Fin k → R) :=
    fun x j ↦ f (mix (univ.filter fun i : ι ↦ j < assign i) b x) j
  have hpre_dist : probDist μ f f_pre ≤ ∑ i : ι, coordInf μ i (univ.erase (assign i)) f := by
    refine hpre_le.trans ((proposition21_gt μ assign f).trans ?_)
    refine Finset.sum_le_sum fun i _ ↦ coordInf_mono μ i ?_ f
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_erase] at hj ⊢
    exact ⟨ne_of_lt hj, trivial⟩
  -- Step 3: Stopping-time plurality produces `k`-`⊗`-partitionable `G`.
  have hsuf' : ∀ j x y, (∀ i, j ≤ assign i → x i = y i) → f_suf x j = f_suf y j := by
    intro j x y hxy
    refine hsuf_nd j x y fun i hi ↦ hxy i ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi
    exact hi
  have hpre' : ∀ j x y, (∀ i, assign i ≤ j → x i = y i) → f_pre x j = f_pre y j := by
    intro j x y hxy
    refine hpre_nd j x y fun i hi ↦ hxy i ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi
    exact hi
  obtain ⟨G, hG_part, hG_dist⟩ := exists_prodPart_of_prefix_suffix μ assign f_suf f_pre hsuf' hpre'
  -- Step 4: Triangle inequality.
  have hdist_le : prodPartitionDist k μ f ≤ probDist μ f G :=
    prodPartitionDist_le_of_isProdPartitionable k μ f G
      ((isProdPartitionable_iff k G).mpr ⟨assign, hG_part⟩)
  have htri1 : probDist μ f G ≤ probDist μ f f_pre + probDist μ f_pre G :=
    probDist_triangle μ f f_pre G
  have htri2 : probDist μ f_suf f_pre ≤ probDist μ f_suf f + probDist μ f f_pre :=
    probDist_triangle μ f_suf f f_pre
  rw [probDist_comm μ f_suf f] at htri2
  linarith

/-- **Claim 23**: for `2 ≤ k`, any input coordinate `i : ι`, and any output coordinate `d : Fin k`
maximizing `Inf(i; f_j)` over `j : Fin k`, there exists a subset `P : Finset (Fin k)` such that
both `Inf(i; f_P)` and `Inf(i; f_{Pᶜ})` are at least `Inf(i; f_{(Fin k) \ {d}}) / 3`. -/
theorem claim23 (_hk : 2 ≤ k) (μ : ∀ i, PMF (D i)) (i : ι) (f : (∀ i, D i) → (Fin k → R))
    (d : Fin k) (hd : ∀ j : Fin k, coordInf μ i {j} f ≤ coordInf μ i {d} f) :
    ∃ P : Finset (Fin k),
      coordInf μ i (univ.erase d) f / 3 ≤ coordInf μ i P f ∧
      coordInf μ i (univ.erase d) f / 3 ≤ coordInf μ i Pᶜ f := by
  classical
  let δ := coordInf μ i (univ.erase d) f
  by_cases hcase : δ / 3 ≤ coordInf μ i {d} f
  · refine ⟨{d}, hcase, ?_⟩
    have hc : ({d} : Finset (Fin k))ᶜ = univ.erase d := by
      ext j; simp [mem_compl, mem_erase]
    rw [hc]
    have hnn : 0 ≤ δ := coordInf_nonneg μ i (univ.erase d) f
    linarith
  · push Not at hcase
    -- Every singleton has influence `< δ / 3`.
    have hall_lt : ∀ j : Fin k, coordInf μ i {j} f < δ / 3 := fun j ↦
      lt_of_le_of_lt (hd j) hcase
    -- Consider prefixes `Q m = {j : Fin k | j.1 < m}` for `m = 0, ..., k`.
    let Q : ℕ → Finset (Fin k) := fun m ↦ univ.filter fun j : Fin k ↦ j.1 < m
    have hQ0 : Q 0 = ∅ := by ext j; simp [Q]
    have hQk : Q k = univ := by ext j; simp [Q]
    have hQstep : ∀ (m : ℕ) (hm : m < k), Q (m + 1) = Q m ∪ {⟨m, hm⟩} := by
      intro m hm
      ext j
      simp only [Q, mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl h
        · exact Or.inr (Fin.ext h)
      · rintro (hlt | rfl)
        · exact Nat.lt_succ_of_lt hlt
        · exact Nat.lt_succ_self m
    have hδ_pos : 0 < δ := by
      have h0 : 0 ≤ coordInf μ i {d} f := coordInf_nonneg μ i {d} f
      linarith
    have hQk_ge : δ / 3 ≤ coordInf μ i (Q k) f := by
      rw [hQk]
      have hmono : δ ≤ coordInf μ i univ f :=
        coordInf_mono μ i (Finset.subset_univ _) f
      linarith
    -- Pick the smallest `m ≤ k` with `δ / 3 ≤ coordInf μ i (Q m) f`.
    let M := (Finset.range (k + 1)).filter fun m ↦ δ / 3 ≤ coordInf μ i (Q m) f
    have hMne : M.Nonempty :=
      ⟨k, mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hQk_ge⟩⟩
    let m₀ := M.min' hMne
    have hm₀_mem : m₀ ∈ M := Finset.min'_mem M hMne
    have hm₀_le_k : m₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hm₀_mem).1)
    have hm₀_ge : δ / 3 ≤ coordInf μ i (Q m₀) f := (mem_filter.mp hm₀_mem).2
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have h0' : m₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', hQ0, coordInf_empty] at hm₀_ge
      linarith
    have hprev_lt : coordInf μ i (Q (m₀ - 1)) f < δ / 3 := by
      by_contra hge
      push Not at hge
      have hmem : m₀ - 1 ∈ M := mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hge⟩
      have hle := Finset.min'_le M (m₀ - 1) hmem
      omega
    have hm1_lt : m₀ - 1 < k := by omega
    have hQ_eq : Q m₀ = Q (m₀ - 1) ∪ {⟨m₀ - 1, hm1_lt⟩} := by
      have hm_eq : m₀ = (m₀ - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      exact hQstep (m₀ - 1) hm1_lt
    have hm₀_upper : coordInf μ i (Q m₀) f ≤ 2 * δ / 3 := by
      rw [hQ_eq]
      have hu := coordInf_union_le μ i (Q (m₀ - 1)) {⟨m₀ - 1, hm1_lt⟩} f
      have hsing := hall_lt ⟨m₀ - 1, hm1_lt⟩
      linarith
    have htot : δ ≤ coordInf μ i (Q m₀) f + coordInf μ i (Q m₀)ᶜ f := by
      have h1 : δ ≤ coordInf μ i univ f := coordInf_mono μ i (Finset.subset_univ _) f
      have h2 : Q m₀ ∪ (Q m₀)ᶜ = univ := Finset.union_compl (Q m₀)
      rw [← h2] at h1
      exact h1.trans (coordInf_union_le μ i (Q m₀) (Q m₀)ᶜ f)
    refine ⟨Q m₀, hm₀_ge, ?_⟩
    linarith

/-- **Lemma 24**: if `2 ≤ k`, then there exist bipartitions `(P i, (P i)ᶜ)` of `Fin k` for each
input coordinate `i : ι` such that
`prodPartitionDist k μ f / 15 ≤ ∑ i : ι, min (Inf(i; f_{P i})) (Inf(i; f_{(P i)ᶜ}))`. -/
theorem lemma24 (hk : 2 ≤ k) (μ : ∀ i, PMF (D i)) (f : (∀ i, D i) → (Fin k → R)) :
    ∃ P : ι → Finset (Fin k),
      prodPartitionDist k μ f / 15 ≤
        ∑ i : ι, min (coordInf μ i (P i) f) (coordInf μ i (P i)ᶜ f) := by
  classical
  have hkpos : 0 < k := by omega
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, mem_univ _⟩
  let assign : ι → Fin k := fun i ↦
    Classical.choose (Finset.exists_max_image univ (fun j : Fin k ↦ coordInf μ i {j} f) hne)
  have hassign_max : ∀ (i : ι) (j : Fin k), coordInf μ i {j} f ≤ coordInf μ i {assign i} f := by
    intro i j
    exact (Classical.choose_spec
      (Finset.exists_max_image univ (fun j : Fin k ↦ coordInf μ i {j} f) hne)).2 j (mem_univ j)
  have hP_ex : ∀ i : ι, ∃ Q : Finset (Fin k),
      coordInf μ i (univ.erase (assign i)) f / 3 ≤
        min (coordInf μ i Q f) (coordInf μ i Qᶜ f) := by
    intro i
    obtain ⟨Q, hQ1, hQ2⟩ := claim23 hk μ i f (assign i) (hassign_max i)
    exact ⟨Q, le_min hQ1 hQ2⟩
  choose P hP using hP_ex
  refine ⟨P, ?_⟩
  have hdist := prodPartitionDist_le_five_mul_sum_coordInf μ assign f
  have hsum :
      (∑ i : ι, coordInf μ i (univ.erase (assign i)) f) / 3 ≤
        ∑ i : ι, min (coordInf μ i (P i) f) (coordInf μ i (P i)ᶜ f) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hP i
  linarith

end StoppingTimeAndLemma24

end Papers.lipics_icalp_2021_33
