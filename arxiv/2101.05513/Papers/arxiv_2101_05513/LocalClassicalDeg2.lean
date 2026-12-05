module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.QAOA2Analysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-$2$ Local Classical Linear Algorithm Outperforming QAOA$_2$ (`arXiv:2101.05513`)

This module formalizes Hastings' $2$-step local linear MAX-CUT algorithm from Section 3
(`main.tex:123`) and Table I row $D = 2$ (`main.tex:166`) of Kunal Marwaha, *"Local classical
MAX-CUT algorithm outperforms $p=2$ QAOA on high-girth regular graphs"* (`arXiv:2101.05513`,
DOI `10.22331/q-2021-04-20-437`), and proves the exact separation theorem showing that this
$2$-local classical algorithm strictly outperforms every parameter setting of $p = 2$ QAOA on
every finite $2$-regular graph of girth $> 5$.

## Main definitions

* `Papers.«arxiv-2101.05513».linearStep`, `linear2Step`: single-step $(I - c A)$ and two-step
  $(I - c_0 A)(I - c_1 A)$ local linear updates on `V → ℝ`.
* `Papers.«arxiv-2101.05513».linear2EdgeCutProb`, `linear2EdgeCutProbSym2`,
  `linear2ExpectedCutFraction`: uniform-random-alphabet expected cut probability and cut fraction.
* `Papers.«arxiv-2101.05513».marwahaDeg2Alphabet`, `marwahaDeg2C0`, `marwahaDeg2C1`:
  the explicit $D = 2$ alphabet $\{-0.49, -0.45, 0.01, 0.03, 0.29, 0.85\}$ and coefficients
  $(c_0, c_1) = (17.96, 0.56)$ from `main.tex:123, 166`.

## Main results

* `Papers.«arxiv-2101.05513».linear2_edgeCutProb_deg2_eq`: exact local $6$-vertex path reduction
  of `linear2EdgeCutProb` on any $2$-regular graph of girth $> 5$.
* `Papers.«arxiv-2101.05513».marwaha_deg2_expectedCutFraction_eq`: exact rational cut fraction
  $19463 / 23328 \approx 0.834319$ (improvement $7799 / 23328 \approx 0.334319 > 1/3$, with zero
  sign ties) on every nonempty-edge $2$-regular graph of girth $> 5$.
* `Papers.«arxiv-2101.05513».local_classical_outperforms_qaoa2_deg2`: on every finite $2$-regular
  graph $G$ of girth $> 5$ with nonempty edge set, the $2$-local classical algorithm strictly
  outperforms QAOA$_2$ for all $(\gamma_1, \beta_1, \gamma_2, \beta_2) \in \mathbb{R}^4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Finset SimpleGraph
open scoped BigOperators

section LinearAlgorithmDefs

variable {V : Type*} [Fintype V]

/-- Single linear update step $\vec{v} \mapsto (I - c A)\vec{v}$ of Hastings' local MAX-CUT
algorithm (`main.tex:123`), where $A$ is the adjacency matrix of `G`. -/
def linearStep (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (v : V → ℝ) : V → ℝ :=
  fun i ↦ v i - c * ∑ j ∈ G.neighborFinset i, v j

/-- Two-step local linear update $\vec{v}_0 \mapsto (I - c_0 A)(I - c_1 A)\vec{v}_0$
(`main.tex:123`). -/
def linear2Step (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ c₁ : ℝ) (v₀ : V → ℝ) : V → ℝ :=
  linearStep G c₀ (linearStep G c₁ v₀)

variable [DecidableEq V]

/-- Expected probability that edge `(u, v)` is cut (strictly opposite signs) when initial vertex
values are drawn i.i.d. uniformly from the finite alphabet `S : Fin m → ℝ`. -/
def linear2EdgeCutProb (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ c₁ : ℝ)
    {m : ℕ} (S : Fin m → ℝ) (u v : V) : ℝ :=
  (∑ a : V → Fin m,
      if linear2Step G c₀ c₁ (S ∘ a) u * linear2Step G c₀ c₁ (S ∘ a) v < 0
      then (1 : ℝ) else 0) /
    (m : ℝ) ^ Fintype.card V

/-- Symmetry of `linear2EdgeCutProb` in the two endpoints. -/
theorem linear2EdgeCutProb_symm {G : SimpleGraph V} [DecidableRel G.Adj] (c₀ c₁ : ℝ)
    {m : ℕ} (S : Fin m → ℝ) (u v : V) :
    linear2EdgeCutProb G c₀ c₁ S u v = linear2EdgeCutProb G c₀ c₁ S v u := by
  unfold linear2EdgeCutProb
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm]

/-- Edge cut probability lifted to unordered edges `Sym2 V`. -/
def linear2EdgeCutProbSym2 (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ c₁ : ℝ)
    {m : ℕ} (S : Fin m → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ linear2EdgeCutProb G c₀ c₁ S u v,
    fun u v ↦ linear2EdgeCutProb_symm c₀ c₁ S u v⟩

/-- Expected MAX-CUT fraction achieved by the $2$-step local linear algorithm over all edges
of `G`. -/
def linear2ExpectedCutFraction (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ c₁ : ℝ)
    {m : ℕ} (S : Fin m → ℝ) : ℝ :=
  (∑ e ∈ G.edgeFinset, linear2EdgeCutProbSym2 G c₀ c₁ S e) / (G.edgeFinset.card : ℝ)

/-- If every edge of a nonempty-edge graph has the same linear cut probability `val`, then the
expected cut fraction equals `val`. -/
theorem linear2ExpectedCutFraction_eq_of_const {G : SimpleGraph V} [DecidableRel G.Adj]
    (c₀ c₁ : ℝ) {m : ℕ} (S : Fin m → ℝ) {val : ℝ}
    (hconst : ∀ {u v : V}, G.Adj u v → linear2EdgeCutProb G c₀ c₁ S u v = val)
    (hE : G.edgeFinset.Nonempty) :
    linear2ExpectedCutFraction G c₀ c₁ S = val := by
  unfold linear2ExpectedCutFraction
  have hsum : ∀ e ∈ G.edgeFinset, linear2EdgeCutProbSym2 G c₀ c₁ S e = val := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
      exact hconst hadj
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  field_simp [hcard]

end LinearAlgorithmDefs

section Deg2PathReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local $5$-vertex linear combination at an edge endpoint on a $2$-regular high-girth graph:
$(1 + 2 c_0 c_1) x_2 - (c_0 + c_1)(x_1 + x_3) + c_0 c_1 (x_0 + x_4)$. -/
def deg2LinearVal (c₀ c₁ x₀ x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  (1 + 2 * c₀ * c₁) * x₂ - (c₀ + c₁) * (x₁ + x₃) + c₀ * c₁ * (x₀ + x₄)

private lemma deg2_neighborFinset_eq_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v)
    (hw : otherNeighbors G u v = {w}) :
    G.neighborFinset u = {v, w} ∧ v ≠ w := by
  have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hwmem : w ∈ otherNeighbors G u v := by rw [hw]; exact Finset.mem_singleton_self w
  have hvw : v ≠ w := (mem_otherNeighbors.mp hwmem).2.symm
  refine ⟨?_, hvw⟩
  ext x
  by_cases hxv : x = v
  · subst hxv; simp [hvmem]
  · have hmem : x ∈ G.neighborFinset u ↔ x ∈ otherNeighbors G u v := by
      simp [mem_otherNeighbors, G.mem_neighborFinset, hxv]
    rw [hmem, hw]
    simp [hxv]

private lemma sum_fin6_cut_eq (c₀ c₁ : ℝ) {m : ℕ} (S : Fin m → ℝ) :
    (∑ x : Fin 6 → Fin m,
        if deg2LinearVal c₀ c₁ (S (x 0)) (S (x 1)) (S (x 2)) (S (x 3)) (S (x 4)) *
            deg2LinearVal c₀ c₁ (S (x 1)) (S (x 2)) (S (x 3)) (S (x 4)) (S (x 5)) < 0
        then (1 : ℝ) else 0) =
      ∑ x₁ : Fin m, ∑ x₂ : Fin m, ∑ x₃ : Fin m, ∑ x₄ : Fin m,
        (((Finset.univ.filter (fun x₀ : Fin m ↦
            0 < deg2LinearVal c₀ c₁ (S x₀) (S x₁) (S x₂) (S x₃) (S x₄))).card : ℝ) *
          ((Finset.univ.filter (fun x₅ : Fin m ↦
            deg2LinearVal c₀ c₁ (S x₁) (S x₂) (S x₃) (S x₄) (S x₅) < 0)).card : ℝ) +
          ((Finset.univ.filter (fun x₀ : Fin m ↦
            deg2LinearVal c₀ c₁ (S x₀) (S x₁) (S x₂) (S x₃) (S x₄) < 0)).card : ℝ) *
          ((Finset.univ.filter (fun x₅ : Fin m ↦
            0 < deg2LinearVal c₀ c₁ (S x₁) (S x₂) (S x₃) (S x₄) (S x₅))).card : ℝ)) := by
  let e6 : (Fin 6 → Fin m) ≃
      (Fin m × Fin m × Fin m × Fin m) × (Fin m × Fin m) :=
    { toFun := fun x ↦ ((x 1, x 2, x 3, x 4), (x 0, x 5))
      invFun := fun ⟨(x₁, x₂, x₃, x₄), (x₀, x₅)⟩ ↦ ![x₀, x₁, x₂, x₃, x₄, x₅]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun ⟨(x₁, x₂, x₃, x₄), (x₀, x₅)⟩ ↦ rfl }
  have hreidx :
      (∑ x : Fin 6 → Fin m,
          if deg2LinearVal c₀ c₁ (S (x 0)) (S (x 1)) (S (x 2)) (S (x 3)) (S (x 4)) *
              deg2LinearVal c₀ c₁ (S (x 1)) (S (x 2)) (S (x 3)) (S (x 4)) (S (x 5)) < 0
          then (1 : ℝ) else 0) =
        ∑ p : (Fin m × Fin m × Fin m × Fin m) × (Fin m × Fin m),
          if deg2LinearVal c₀ c₁ (S p.2.1) (S p.1.1) (S p.1.2.1) (S p.1.2.2.1) (S p.1.2.2.2) *
              deg2LinearVal c₀ c₁ (S p.1.1) (S p.1.2.1) (S p.1.2.2.1) (S p.1.2.2.2) (S p.2.2) < 0
          then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e6 _ _ (fun _ ↦ rfl)
  rw [hreidx]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₄ _ ↦ ?_
  have hmul_neg : ∀ a b : ℝ,
      (if a * b < 0 then (1 : ℝ) else 0) =
        (if 0 < a then (1 : ℝ) else 0) * (if b < 0 then (1 : ℝ) else 0) +
          (if a < 0 then (1 : ℝ) else 0) * (if 0 < b then (1 : ℝ) else 0) := by
    intro a b
    rcases lt_trichotomy a 0 with ha | rfl | ha <;>
      rcases lt_trichotomy b 0 with hb | rfl | hb
    · have : ¬(a * b < 0) := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le)
      simp [this, ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
    · simp
    · have : a * b < 0 := mul_neg_of_neg_of_pos ha hb
      simp [this, ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
    · simp
    · simp
    · simp
    · have : a * b < 0 := mul_neg_of_pos_of_neg ha hb
      simp [this, ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
    · simp
    · have : ¬(a * b < 0) := not_lt.mpr (mul_nonneg ha.le hb.le)
      simp [this, ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le]
  simp_rw [hmul_neg, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_boole]

/-- Exact $6$-vertex local reduction of the $2$-step linear algorithm on any $2$-regular graph of
girth $> 5$: for any edge `u ~ v` and finite alphabet `S : Fin m → ℝ` ($m \ge 1$),
`linear2EdgeCutProb G c₀ c₁ S u v` equals the factored average over `Fin m ^ 4` of the inner
endpoint sign-count products. -/
theorem linear2_edgeCutProb_deg2_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) (hg : (5 : ℕ∞) < G.egirth)
    {u v : V} (huv : G.Adj u v) (c₀ c₁ : ℝ) {m : ℕ} (hm : 0 < m) (S : Fin m → ℝ) :
    linear2EdgeCutProb G c₀ c₁ S u v =
      (∑ x₁ : Fin m, ∑ x₂ : Fin m, ∑ x₃ : Fin m, ∑ x₄ : Fin m,
        (((Finset.univ.filter (fun x₀ : Fin m ↦
            0 < deg2LinearVal c₀ c₁ (S x₀) (S x₁) (S x₂) (S x₃) (S x₄))).card : ℝ) *
          ((Finset.univ.filter (fun x₅ : Fin m ↦
            deg2LinearVal c₀ c₁ (S x₁) (S x₂) (S x₃) (S x₄) (S x₅) < 0)).card : ℝ) +
          ((Finset.univ.filter (fun x₀ : Fin m ↦
            deg2LinearVal c₀ c₁ (S x₀) (S x₁) (S x₂) (S x₃) (S x₄) < 0)).card : ℝ) *
          ((Finset.univ.filter (fun x₅ : Fin m ↦
            0 < deg2LinearVal c₀ c₁ (S x₁) (S x₂) (S x₃) (S x₄) (S x₅))).card : ℝ))) /
        (m : ℝ) ^ 6 := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 5) hg
  have hg4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 5) hg
  -- Extract the unique 6-vertex path u₂ ~ u₁ ~ u ~ v ~ v₁ ~ v₂
  obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp (by simpa using card_otherNeighbors hreg huv)
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp (by simpa using card_otherNeighbors hreg huv.symm)
  have hu₁_mem : u₁ ∈ otherNeighbors G u v := by rw [hu₁_eq]; exact Finset.mem_singleton_self u₁
  have hv₁_mem : v₁ ∈ otherNeighbors G v u := by rw [hv₁_eq]; exact Finset.mem_singleton_self v₁
  have hu₁u : G.Adj u₁ u := (mem_otherNeighbors.mp hu₁_mem).1.symm
  have hv₁v : G.Adj v₁ v := (mem_otherNeighbors.mp hv₁_mem).1.symm
  obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp (by simpa using card_otherNeighbors hreg hu₁u)
  obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp (by simpa using card_otherNeighbors hreg hv₁v)
  have hu₂_mem : u₂ ∈ otherNeighbors G u₁ u := by rw [hu₂_eq]; exact Finset.mem_singleton_self u₂
  have hv₂_mem : v₂ ∈ otherNeighbors G v₁ v := by rw [hv₂_eq]; exact Finset.mem_singleton_self v₂
  -- Pairwise distinctness of the 6 path vertices
  have hne_uv : u ≠ v := huv.ne
  have hne_uu₁ : u ≠ u₁ := hu₁u.ne.symm
  have hne_vu₁ : v ≠ u₁ := (mem_otherNeighbors.mp hu₁_mem).2.symm
  have hne_uv₁ : u ≠ v₁ := (mem_otherNeighbors.mp hv₁_mem).2.symm
  have hne_vv₁ : v ≠ v₁ := hv₁v.ne.symm
  have hne_u₁v₁ : u₁ ≠ v₁ := fun h ↦
    Finset.disjoint_left.mp (disjoint_otherNeighbors hg3 huv) hu₁_mem (h ▸ hv₁_mem)
  have hu₂_out := not_mem_radius1_of_mem_outer hg4 huv hu₁_mem hu₂_mem
  have hv₂_out := not_mem_radius1_of_mem_outer hg4 huv.symm hv₁_mem hv₂_mem
  have hne_u₂u : u₂ ≠ u := hu₂_out.1
  have hne_u₂v : u₂ ≠ v := hu₂_out.2.1
  have hne_u₂u₁ : u₂ ≠ u₁ := fun h ↦ hu₂_out.2.2.1 (h ▸ hu₁_mem)
  have hne_u₂v₁ : u₂ ≠ v₁ := fun h ↦ hu₂_out.2.2.2 (h ▸ hv₁_mem)
  have hne_v₂v : v₂ ≠ v := hv₂_out.1
  have hne_v₂u : v₂ ≠ u := hv₂_out.2.1
  have hne_v₂v₁ : v₂ ≠ v₁ := fun h ↦ hv₂_out.2.2.1 (h ▸ hv₁_mem)
  have hne_v₂u₁ : v₂ ≠ u₁ := fun h ↦ hv₂_out.2.2.2 (h ▸ hu₁_mem)
  have hne_u₂v₂ : u₂ ≠ v₂ := fun h ↦
    Finset.disjoint_left.mp (disjoint_outer_opposite_side hg huv hu₁_mem hv₁_mem)
      hu₂_mem (h ▸ hv₂_mem)
  -- Express neighborFinsets of u, v, u₁, v₁
  have hNu := deg2_neighborFinset_eq_pair huv hu₁_eq
  have hNv := deg2_neighborFinset_eq_pair huv.symm hv₁_eq
  have hNu₁ := deg2_neighborFinset_eq_pair hu₁u hu₂_eq
  have hNv₁ := deg2_neighborFinset_eq_pair hv₁v hv₂_eq
  -- Evaluate linear2Step at u and v on the 6-vertex path
  have hval_u : ∀ v₀ : V → ℝ,
      linear2Step G c₀ c₁ v₀ u = deg2LinearVal c₀ c₁ (v₀ u₂) (v₀ u₁) (v₀ u) (v₀ v) (v₀ v₁) := by
    intro v₀
    unfold linear2Step linearStep deg2LinearVal
    rw [hNu.1, Finset.sum_pair hNu.2, Finset.sum_pair hNu.2, hNv.1, Finset.sum_pair hNv.2,
      hNu₁.1, Finset.sum_pair hNu₁.2]
    ring
  have hval_v : ∀ v₀ : V → ℝ,
      linear2Step G c₀ c₁ v₀ v = deg2LinearVal c₀ c₁ (v₀ u₁) (v₀ u) (v₀ v) (v₀ v₁) (v₀ v₂) := by
    intro v₀
    unfold linear2Step linearStep deg2LinearVal
    rw [hNv.1, Finset.sum_pair hNv.2, Finset.sum_pair hNv.2, hNu.1, Finset.sum_pair hNu.2,
      hNv₁.1, Finset.sum_pair hNv₁.2]
    ring
  -- Define the injective embedding f : Fin 6 → V of the 6-vertex path
  let f : Fin 6 → V := ![u₂, u₁, u, v, v₁, v₂]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne_u₂u₁
    · exact absurd hij hne_u₂u
    · exact absurd hij hne_u₂v
    · exact absurd hij hne_u₂v₁
    · exact absurd hij hne_u₂v₂
    · exact absurd hij.symm hne_u₂u₁
    · rfl
    · exact absurd hij.symm hne_uu₁
    · exact absurd hij.symm hne_vu₁
    · exact absurd hij hne_u₁v₁
    · exact absurd hij.symm hne_v₂u₁
    · exact absurd hij.symm hne_u₂u
    · exact absurd hij hne_uu₁
    · rfl
    · exact absurd hij hne_uv
    · exact absurd hij hne_uv₁
    · exact absurd hij.symm hne_v₂u
    · exact absurd hij.symm hne_u₂v
    · exact absurd hij hne_vu₁
    · exact absurd hij.symm hne_uv
    · rfl
    · exact absurd hij hne_vv₁
    · exact absurd hij.symm hne_v₂v
    · exact absurd hij.symm hne_u₂v₁
    · exact absurd hij.symm hne_u₁v₁
    · exact absurd hij.symm hne_uv₁
    · exact absurd hij.symm hne_vv₁
    · rfl
    · exact absurd hij.symm hne_v₂v₁
    · exact absurd hij.symm hne_u₂v₂
    · exact absurd hij hne_v₂u₁
    · exact absurd hij hne_v₂u
    · exact absurd hij hne_v₂v
    · exact absurd hij hne_v₂v₁
    · rfl
  let P : Finset V := Finset.univ.image f
  have hPcard : P.card = 6 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hf_mem : ∀ i : Fin 6, f i ∈ P := fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)
  let ef : Fin 6 ≃ {w // w ∈ P} :=
    Equiv.ofBijective (fun i ↦ ⟨f i, hf_mem i⟩)
      ⟨fun i j h ↦ hf_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨i, rfl⟩⟩
  let ePi : ({w // w ∈ P} → Fin m) ≃ (Fin 6 → Fin m) :=
    { toFun := fun g i ↦ g ⟨f i, hf_mem i⟩
      invFun := fun x w ↦ x (ef.symm w)
      left_inv := fun g ↦ by
        funext w
        change g ⟨f (ef.symm w), hf_mem (ef.symm w)⟩ = g w
        exact congrArg g (ef.apply_symm_apply w)
      right_inv := fun x ↦ by
        funext i
        change x (ef.symm ⟨f i, hf_mem i⟩) = x i
        exact congrArg x (ef.symm_apply_apply i) }
  let eTotal : (V → Fin m) ≃ (Fin 6 → Fin m) × ({w // w ∉ P} → Fin m) :=
    (Equiv.piEquivPiSubtypeProd (fun w ↦ w ∈ P) (fun _ : V ↦ Fin m)).trans
      (Equiv.prodCongr ePi (Equiv.refl _))
  let cut6 : (Fin 6 → Fin m) → ℝ := fun x ↦
    if deg2LinearVal c₀ c₁ (S (x 0)) (S (x 1)) (S (x 2)) (S (x 3)) (S (x 4)) *
        deg2LinearVal c₀ c₁ (S (x 1)) (S (x 2)) (S (x 3)) (S (x 4)) (S (x 5)) < 0
    then 1 else 0
  unfold linear2EdgeCutProb
  have hsum_split :
      (∑ a : V → Fin m,
          if linear2Step G c₀ c₁ (S ∘ a) u * linear2Step G c₀ c₁ (S ∘ a) v < 0
          then (1 : ℝ) else 0) =
        ∑ p : (Fin 6 → Fin m) × ({w // w ∉ P} → Fin m), cut6 p.1 := by
    refine Fintype.sum_equiv eTotal _ _ fun a ↦ ?_
    rw [hval_u, hval_v]
    rfl
  rw [hsum_split, Fintype.sum_prod_type]
  have hconst_sum : ∀ x : Fin 6 → Fin m,
      (∑ _ : {w // w ∉ P} → Fin m, cut6 x) =
        (m : ℝ) ^ Fintype.card {w // w ∉ P} * cut6 x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
  simp_rw [hconst_sum]
  rw [← Finset.mul_sum]
  have hcardV : Fintype.card V = 6 + Fintype.card {w // w ∉ P} := by
    have h1 := Fintype.card_subtype_compl (fun w : V ↦ w ∈ P)
    have h2 := Fintype.card_subtype_le (fun w : V ↦ w ∈ P)
    have h3 : Fintype.card {w // w ∈ P} = 6 := by rw [Fintype.card_coe, hPcard]
    omega
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hcardV, pow_add, mul_comm ((m : ℝ) ^ Fintype.card {w // w ∉ P}),
    mul_div_mul_right _ _ (pow_ne_zero _ hmne)]
  congr 1
  exact sum_fin6_cut_eq c₀ c₁ S

end Deg2PathReduction

section MarwahaDeg2Certificate

/-- Marwaha's explicit $6$-element initial value alphabet for $D = 2$ (`main.tex:123`):
$[-0.49, -0.45, 0.01, 0.03, 0.29, 0.85]$. -/
def marwahaDeg2Alphabet : Fin 6 → ℝ :=
  ![-49 / 100, -45 / 100, 1 / 100, 3 / 100, 29 / 100, 85 / 100]

/-- Marwaha's first-step coefficient $c_0 = 17.96$ for $D = 2$ (`main.tex:166`). -/
def marwahaDeg2C0 : ℝ := 1796 / 100

/-- Marwaha's second-step coefficient $c_1 = 0.56$ for $D = 2$ (`main.tex:166`). -/
def marwahaDeg2C1 : ℝ := 56 / 100

private def marwahaAlphabetZ : Fin 6 → ℤ := ![-49, -45, 1, 3, 29, 85]

private lemma cast_marwahaAlphabetZ (i : Fin 6) :
    marwahaDeg2Alphabet i = (marwahaAlphabetZ i : ℝ) / 100 := by
  fin_cases i <;> norm_num [marwahaDeg2Alphabet, marwahaAlphabetZ]

/-- Exact integer-scaled endpoint value $10^6 \cdot \mathrm{deg2LinearVal}(17.96, 0.56, \dots)$:
$211152 x_2 - 185200 (x_1 + x_3) + 100576 (x_0 + x_4)$. -/
private def deg2ValZ (x₀ x₁ x₂ x₃ x₄ : Fin 6) : ℤ :=
  211152 * marwahaAlphabetZ x₂ -
    185200 * (marwahaAlphabetZ x₁ + marwahaAlphabetZ x₃) +
    100576 * (marwahaAlphabetZ x₀ + marwahaAlphabetZ x₄)

private lemma deg2LinearVal_eq_deg2ValZ (x₀ x₁ x₂ x₃ x₄ : Fin 6) :
    deg2LinearVal marwahaDeg2C0 marwahaDeg2C1
        (marwahaDeg2Alphabet x₀) (marwahaDeg2Alphabet x₁) (marwahaDeg2Alphabet x₂)
        (marwahaDeg2Alphabet x₃) (marwahaDeg2Alphabet x₄) =
      (deg2ValZ x₀ x₁ x₂ x₃ x₄ : ℝ) / 1000000 := by
  unfold deg2LinearVal marwahaDeg2C0 marwahaDeg2C1 deg2ValZ
  rw [cast_marwahaAlphabetZ, cast_marwahaAlphabetZ, cast_marwahaAlphabetZ,
    cast_marwahaAlphabetZ, cast_marwahaAlphabetZ]
  push_cast
  ring

private def sumFin6 (f : Fin 6 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private lemma sumFin6_eq_sum (f : Fin 6 → ℕ) :
    (sumFin6 f : ℝ) = ∑ i : Fin 6, (f i : ℝ) := by
  rw [Fin.sum_univ_six]
  unfold sumFin6
  push_cast
  ring

private def posUCount (x₁ x₂ x₃ x₄ : Fin 6) : ℕ :=
  sumFin6 fun x₀ ↦ if 0 < deg2ValZ x₀ x₁ x₂ x₃ x₄ then 1 else 0

private def negUCount (x₁ x₂ x₃ x₄ : Fin 6) : ℕ :=
  sumFin6 fun x₀ ↦ if deg2ValZ x₀ x₁ x₂ x₃ x₄ < 0 then 1 else 0

private def posVCount (x₁ x₂ x₃ x₄ : Fin 6) : ℕ :=
  sumFin6 fun x₅ ↦ if 0 < deg2ValZ x₁ x₂ x₃ x₄ x₅ then 1 else 0

private def negVCount (x₁ x₂ x₃ x₄ : Fin 6) : ℕ :=
  sumFin6 fun x₅ ↦ if deg2ValZ x₁ x₂ x₃ x₄ x₅ < 0 then 1 else 0

private def sliceCount (x₁ : Fin 6) : ℕ :=
  sumFin6 fun x₂ ↦ sumFin6 fun x₃ ↦ sumFin6 fun x₄ ↦
    posUCount x₁ x₂ x₃ x₄ * negVCount x₁ x₂ x₃ x₄ +
      negUCount x₁ x₂ x₃ x₄ * posVCount x₁ x₂ x₃ x₄

private lemma sliceCount_0 : sliceCount 0 = 6472 := by decide
private lemma sliceCount_1 : sliceCount 1 = 6496 := by decide
private lemma sliceCount_2 : sliceCount 2 = 6514 := by decide
private lemma sliceCount_3 : sliceCount 3 = 6512 := by decide
private lemma sliceCount_4 : sliceCount 4 = 6474 := by decide
private lemma sliceCount_5 : sliceCount 5 = 6458 := by decide

private lemma deg2ValZ_ne_zero_slice (x₁ : Fin 6) :
    ∀ x₀ x₂ x₃ x₄ : Fin 6, deg2ValZ x₀ x₁ x₂ x₃ x₄ ≠ 0 := by
  fin_cases x₁
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Zero-tie guarantee: on Marwaha's $D = 2$ alphabet and coefficients $(17.96, 0.56)$, no
$5$-tuple in the local causal cone produces a zero linear value, so every sign tie-breaking
convention yields the identical MAX-CUT partition. -/
theorem marwaha_deg2_no_ties (x₀ x₁ x₂ x₃ x₄ : Fin 6) :
    deg2LinearVal marwahaDeg2C0 marwahaDeg2C1
      (marwahaDeg2Alphabet x₀) (marwahaDeg2Alphabet x₁) (marwahaDeg2Alphabet x₂)
      (marwahaDeg2Alphabet x₃) (marwahaDeg2Alphabet x₄) ≠ 0 := by
  rw [deg2LinearVal_eq_deg2ValZ]
  have hne : (deg2ValZ x₀ x₁ x₂ x₃ x₄ : ℝ) ≠ 0 := by
    exact_mod_cast deg2ValZ_ne_zero_slice x₁ x₀ x₂ x₃ x₄
  exact div_ne_zero hne (by norm_num)

private lemma card_posU_eq (x₁ x₂ x₃ x₄ : Fin 6) :
    ((Finset.univ.filter (fun x₀ : Fin 6 ↦
        0 < deg2LinearVal marwahaDeg2C0 marwahaDeg2C1
          (marwahaDeg2Alphabet x₀) (marwahaDeg2Alphabet x₁) (marwahaDeg2Alphabet x₂)
          (marwahaDeg2Alphabet x₃) (marwahaDeg2Alphabet x₄))).card : ℝ) =
      (posUCount x₁ x₂ x₃ x₄ : ℝ) := by
  rw [posUCount, sumFin6_eq_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [deg2LinearVal_eq_deg2ValZ]
  have hiff : 0 < (deg2ValZ x₀ x₁ x₂ x₃ x₄ : ℝ) / 1000000 ↔ 0 < deg2ValZ x₀ x₁ x₂ x₃ x₄ := by
    rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000)]
    exact_mod_cast Iff.rfl
  by_cases h : 0 < deg2ValZ x₀ x₁ x₂ x₃ x₄ <;> simp [h, hiff]

private lemma card_negU_eq (x₁ x₂ x₃ x₄ : Fin 6) :
    ((Finset.univ.filter (fun x₀ : Fin 6 ↦
        deg2LinearVal marwahaDeg2C0 marwahaDeg2C1
          (marwahaDeg2Alphabet x₀) (marwahaDeg2Alphabet x₁) (marwahaDeg2Alphabet x₂)
          (marwahaDeg2Alphabet x₃) (marwahaDeg2Alphabet x₄) < 0)).card : ℝ) =
      (negUCount x₁ x₂ x₃ x₄ : ℝ) := by
  rw [negUCount, sumFin6_eq_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [deg2LinearVal_eq_deg2ValZ]
  have hiff : (deg2ValZ x₀ x₁ x₂ x₃ x₄ : ℝ) / 1000000 < 0 ↔ deg2ValZ x₀ x₁ x₂ x₃ x₄ < 0 := by
    rw [div_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact_mod_cast h1
    · intro h; right; exact ⟨by exact_mod_cast h, by norm_num⟩
  by_cases h : deg2ValZ x₀ x₁ x₂ x₃ x₄ < 0 <;> simp [h, hiff]

private lemma card_posV_eq (x₁ x₂ x₃ x₄ : Fin 6) :
    ((Finset.univ.filter (fun x₅ : Fin 6 ↦
        0 < deg2LinearVal marwahaDeg2C0 marwahaDeg2C1
          (marwahaDeg2Alphabet x₁) (marwahaDeg2Alphabet x₂) (marwahaDeg2Alphabet x₃)
          (marwahaDeg2Alphabet x₄) (marwahaDeg2Alphabet x₅))).card : ℝ) =
      (posVCount x₁ x₂ x₃ x₄ : ℝ) := by
  rw [posVCount, sumFin6_eq_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x₅ _ ↦ ?_
  rw [deg2LinearVal_eq_deg2ValZ]
  have hiff : 0 < (deg2ValZ x₁ x₂ x₃ x₄ x₅ : ℝ) / 1000000 ↔ 0 < deg2ValZ x₁ x₂ x₃ x₄ x₅ := by
    rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000)]
    exact_mod_cast Iff.rfl
  by_cases h : 0 < deg2ValZ x₁ x₂ x₃ x₄ x₅ <;> simp [h, hiff]

private lemma card_negV_eq (x₁ x₂ x₃ x₄ : Fin 6) :
    ((Finset.univ.filter (fun x₅ : Fin 6 ↦
        deg2LinearVal marwahaDeg2C0 marwahaDeg2C1
          (marwahaDeg2Alphabet x₁) (marwahaDeg2Alphabet x₂) (marwahaDeg2Alphabet x₃)
          (marwahaDeg2Alphabet x₄) (marwahaDeg2Alphabet x₅) < 0)).card : ℝ) =
      (negVCount x₁ x₂ x₃ x₄ : ℝ) := by
  rw [negVCount, sumFin6_eq_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x₅ _ ↦ ?_
  rw [deg2LinearVal_eq_deg2ValZ]
  have hiff : (deg2ValZ x₁ x₂ x₃ x₄ x₅ : ℝ) / 1000000 < 0 ↔ deg2ValZ x₁ x₂ x₃ x₄ x₅ < 0 := by
    rw [div_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact_mod_cast h1
    · intro h; right; exact ⟨by exact_mod_cast h, by norm_num⟩
  by_cases h : deg2ValZ x₁ x₂ x₃ x₄ x₅ < 0 <;> simp [h, hiff]

/-- **Exact Cut Probability of Marwaha's $D = 2$ Local Classical Algorithm** (`main.tex:123, 166`):
on any $2$-regular graph of girth $> 5$ and any edge `u ~ v`, Marwaha's $2$-step local linear
algorithm cuts `(u, v)` with exact probability $19463 / 23328 \approx 0.83431927$ (improvement
$7799 / 23328 \approx 0.33431927 > 1/3$). -/
theorem marwaha_deg2_edgeCutProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) (hg : (5 : ℕ∞) < G.egirth)
    {u v : V} (huv : G.Adj u v) :
    linear2EdgeCutProb G marwahaDeg2C0 marwahaDeg2C1 marwahaDeg2Alphabet u v = 19463 / 23328 := by
  rw [linear2_edgeCutProb_deg2_eq hreg hg huv marwahaDeg2C0 marwahaDeg2C1 (by norm_num)
    marwahaDeg2Alphabet]
  simp_rw [card_posU_eq, card_negU_eq, card_posV_eq, card_negV_eq]
  have hsum : (∑ x₁ : Fin 6, ∑ x₂ : Fin 6, ∑ x₃ : Fin 6, ∑ x₄ : Fin 6,
      ((posUCount x₁ x₂ x₃ x₄ : ℝ) * (negVCount x₁ x₂ x₃ x₄ : ℝ) +
        (negUCount x₁ x₂ x₃ x₄ : ℝ) * (posVCount x₁ x₂ x₃ x₄ : ℝ))) = 38926 := by
    have hslice : ∀ x₁ : Fin 6,
        (∑ x₂ : Fin 6, ∑ x₃ : Fin 6, ∑ x₄ : Fin 6,
          ((posUCount x₁ x₂ x₃ x₄ : ℝ) * (negVCount x₁ x₂ x₃ x₄ : ℝ) +
            (negUCount x₁ x₂ x₃ x₄ : ℝ) * (posVCount x₁ x₂ x₃ x₄ : ℝ))) =
          (sliceCount x₁ : ℝ) := by
      intro x₁
      rw [sliceCount, sumFin6_eq_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [sumFin6_eq_sum]
      refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
      rw [sumFin6_eq_sum]
      refine Finset.sum_congr rfl fun x₄ _ ↦ ?_
      push_cast; rfl
    simp_rw [hslice, Fin.sum_univ_six, sliceCount_0, sliceCount_1, sliceCount_2, sliceCount_3,
      sliceCount_4, sliceCount_5]
    norm_num
  rw [hsum]
  norm_num

/-- **Exact Expected Cut Fraction of Marwaha's $D = 2$ Local Classical Algorithm**
(`main.tex:123, 166`): equals $19463 / 23328$ on every nonempty-edge $2$-regular graph of
girth $> 5$. -/
theorem marwaha_deg2_expectedCutFraction_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) (hg : (5 : ℕ∞) < G.egirth)
    (hE : G.edgeFinset.Nonempty) :
    linear2ExpectedCutFraction G marwahaDeg2C0 marwahaDeg2C1 marwahaDeg2Alphabet =
      19463 / 23328 :=
  linear2ExpectedCutFraction_eq_of_const marwahaDeg2C0 marwahaDeg2C1 marwahaDeg2Alphabet
    (fun huv ↦ marwaha_deg2_edgeCutProb_eq hreg hg huv) hE

/-- **Main Separation Theorem for $D = 2$ (`main.tex:123, 166`)**:
on every finite $2$-regular graph $G$ of girth $> 5$ with nonempty edge set, Marwaha's $2$-step
local classical algorithm strictly outperforms $p = 2$ QAOA at **every** parameter tuple
$(\gamma_1, \beta_1, \gamma_2, \beta_2) \in \mathbb{R}^4$. -/
theorem local_classical_outperforms_qaoa2_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) (hg : (5 : ℕ∞) < G.egirth)
    (hE : G.edgeFinset.Nonempty) (γ₁ β₁ γ₂ β₂ : ℝ) :
    (qaoaExpectedCutFraction G (qaoa2Unitary G γ₁ β₁ γ₂ β₂)).re <
      linear2ExpectedCutFraction G marwahaDeg2C0 marwahaDeg2C1 marwahaDeg2Alphabet := by
  rw [marwaha_deg2_expectedCutFraction_eq hreg hg hE]
  have hle := qaoa2_expectedCutFraction_two_le_five_sixths hreg hg hE γ₁ β₁ γ₂ β₂
  linarith

end MarwahaDeg2Certificate

end Papers.arxiv_2101_05513
