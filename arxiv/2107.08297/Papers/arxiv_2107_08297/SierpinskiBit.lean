module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Vu, Sara Migliorini, Ahmed Eldawy,
   Alberto Belussi, "Spatial Data Generators", arXiv:2107.08297,
   https://arxiv.org/abs/2107.08297. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2107_08297.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sierpinski Triangle and Bit Distribution Generators (`arXiv:2107.08297`)

This module formalizes Section 2.4 (Sierpinski triangle IFS generator, `main.tex:404-423`) and
Section 2.5 (Bit distribution, Algorithm 3 `algo:bit`, `main.tex:436-458`) from
Tin Vu, Sara Migliorini, Ahmed Eldawy, and Alberto Belussi, *Spatial Data Generators*
(`arXiv:2107.08297`, `main.tex`).

## Main definitions

* `Papers.arxiv_2107_08297.sierpinskiVertex`, `midpoint2D`, `sierpinskiMap`: triangle
  vertices `(0, 0)`, `(1, 0)`, `(1/2, √3/2)` and the three contraction mappings of the
  Sierpinski iterated function system (`main.tex:408-422`).
* `Papers.arxiv_2107_08297.sierpinskiTriangle`, `sierpinskiGasket`: convex triangle hull and
  exact IFS attractor `⋂ n, sierpinskiApprox n`.
* `Papers.arxiv_2107_08297.dice5`, `genPntSierpinski`, `sierpinskiSeq`: 5-sided die
  `⌊U(0, 5)⌋ + 1` and chaos-game point generator (`main.tex:408-422`).
* `Papers.arxiv_2107_08297.bitEval`, `bitLoop`, `genPntBit`, `bernoulliPMF`, `bitPMF`:
  Algorithm 3 binary expansion and its exact `PMF` via `Cslib.Probability.PMF.iid`
  (`main.tex:436-458`).

## Main results

* `Papers.arxiv_2107_08297.sierpinski_equilateral_sq`, `contractingWith_sierpinskiMap`,
  `sierpinskiGasket_eq_union`, `sierpinskiSeq_mem_gasket`, `sierpinskiSeq_mem_unitSquareSet`:
  equilateral geometry, `1/2`-contraction, exact IFS invariance, and 100% containment in
  `sierpinskiGasket ⊆ [0, 1]^2`.
* `Papers.arxiv_2107_08297.dice5_prob` and `sierpinski_vertex_probs`: uniform `1/5` die law
  and exact vertex selection probabilities `(2/5, 2/5, 1/5)` (`main.tex:422`).
* `Papers.arxiv_2107_08297.bitLoop_eq_bitEval`, `bitEval_mem_Ico`, `bitEval_injective`,
  `bitPMF_apply_bitEval`, `bitPMF_half_apply_bitEval`, `bitPMF_expect`, `bitPMF_variance`:
  Algorithm 3 equivalence, range `[0, 1 - 2^{-d}] ⊂ [0, 1)`, injectivity, exact PMF,
  uniformity at `p = 1/2`, mean `p (1 - 2^{-d})`, and variance `p (1 - p) / 3 * (1 - 4^{-d})`.
-/

public section

namespace Papers.arxiv_2107_08297

open MeasureTheory TauCeti.Probability

/-! ### Section 2.4: Sierpinski Triangle (`GenPNT_sie`) -/

/-- Lower-left vertex `(0, 0)` of the Sierpinski triangle (`main.tex:411`). -/
def sierpinskiV0 : ℝ × ℝ := (0, 0)

/-- Lower-right vertex `(1, 0)` of the Sierpinski triangle (`main.tex:412`). -/
def sierpinskiV1 : ℝ × ℝ := (1, 0)

/-- Top apex `(1/2, √3/2)` of the Sierpinski triangle (`main.tex:413`). -/
noncomputable def sierpinskiV2 : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)

/-- Indexed vertices of the Sierpinski triangle. -/
noncomputable def sierpinskiVertex : Fin 3 → ℝ × ℝ
  | ⟨0, _⟩ => sierpinskiV0
  | ⟨1, _⟩ => sierpinskiV1
  | ⟨2, _⟩ => sierpinskiV2

/-- The three Sierpinski vertices form a unit-side equilateral triangle. -/
theorem sierpinski_equilateral_sq :
    ((sierpinskiV0.1 - sierpinskiV1.1) ^ 2 + (sierpinskiV0.2 - sierpinskiV1.2) ^ 2 = 1) ∧
    ((sierpinskiV1.1 - sierpinskiV2.1) ^ 2 + (sierpinskiV1.2 - sierpinskiV2.2) ^ 2 = 1) ∧
    ((sierpinskiV2.1 - sierpinskiV0.1) ^ 2 + (sierpinskiV2.2 - sierpinskiV0.2) ^ 2 = 1) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num [sierpinskiV0, sierpinskiV1], ?_, ?_⟩
  · dsimp [sierpinskiV1, sierpinskiV2]
    nlinarith [hsq]
  · dsimp [sierpinskiV0, sierpinskiV2]
    nlinarith [hsq]

/-- All three Sierpinski vertices lie inside the reference space `unitSquareSet`. -/
theorem sierpinskiVertex_mem_unitSquareSet (k : Fin 3) :
    sierpinskiVertex k ∈ unitSquareSet := by
  rw [mem_unitSquareSet_iff]
  fin_cases k
  · norm_num [sierpinskiVertex, sierpinskiV0]
  · norm_num [sierpinskiVertex, sierpinskiV1]
  · dsimp [sierpinskiVertex, sierpinskiV2]
    have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have h2 : Real.sqrt 3 ≤ 2 := by
      have h : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩

/-- Midpoint `MiddlePoint(p, q)` between two planar points (`main.tex:414-421`). -/
noncomputable def midpoint2D (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- The `k`-th Sierpinski IFS contraction `f_k(p) = MiddlePoint(p, v_k)` (`main.tex:414-416`). -/
noncomputable def sierpinskiMap (k : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ :=
  midpoint2D p (sierpinskiVertex k)

/-- Inverse affine expansion `g_k(q) = 2 q - v_k` of `sierpinskiMap k`. -/
noncomputable def sierpinskiInvMap (k : Fin 3) (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * q.1 - (sierpinskiVertex k).1, 2 * q.2 - (sierpinskiVertex k).2)

/-- `sierpinskiInvMap k` is a left inverse to `sierpinskiMap k`. -/
theorem sierpinskiInvMap_leftInv (k : Fin 3) (p : ℝ × ℝ) :
    sierpinskiInvMap k (sierpinskiMap k p) = p := by
  ext <;> dsimp [sierpinskiInvMap, sierpinskiMap, midpoint2D] <;> ring

/-- `sierpinskiInvMap k` is a right inverse to `sierpinskiMap k`. -/
theorem sierpinskiInvMap_rightInv (k : Fin 3) (q : ℝ × ℝ) :
    sierpinskiMap k (sierpinskiInvMap k q) = q := by
  ext <;> dsimp [sierpinskiInvMap, sierpinskiMap, midpoint2D] <;> ring

/-- Each vertex `v_k` is the unique fixed point of `sierpinskiMap k`. -/
theorem sierpinskiMap_fixed (k : Fin 3) :
    sierpinskiMap k (sierpinskiVertex k) = sierpinskiVertex k := by
  ext <;> dsimp [sierpinskiMap, midpoint2D] <;> ring

/-- Each `sierpinskiMap k` is a `1/2`-contraction on `ℝ × ℝ`. -/
theorem contractingWith_sierpinskiMap (k : Fin 3) :
    ContractingWith (1 / 2 : NNReal) (sierpinskiMap k) := by
  refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |(sierpinskiMap k p).1 - (sierpinskiMap k q).1| = (1 / 2 : ℝ) * |p.1 - q.1| := by
    have heq : (sierpinskiMap k p).1 - (sierpinskiMap k q).1 = (1 / 2 : ℝ) * (p.1 - q.1) := by
      dsimp [sierpinskiMap, midpoint2D]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2 : |(sierpinskiMap k p).2 - (sierpinskiMap k q).2| = (1 / 2 : ℝ) * |p.2 - q.2| := by
    have heq : (sierpinskiMap k p).2 - (sierpinskiMap k q).2 = (1 / 2 : ℝ) * (p.2 - q.2) := by
      dsimp [sierpinskiMap, midpoint2D]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [h1, h2]
  have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Convex hull of the three Sierpinski vertices. -/
noncomputable def sierpinskiTriangle : Set (ℝ × ℝ) :=
  convexHull ℝ {sierpinskiV0, sierpinskiV1, sierpinskiV2}

/-- The filled Sierpinski triangle is contained in `unitSquareSet`. -/
theorem sierpinskiTriangle_subset_unitSquareSet : sierpinskiTriangle ⊆ unitSquareSet := by
  have hconv : Convex ℝ unitSquareSet := by
    rw [unitSquareSet_eq_prod]
    exact (convex_Icc 0 1).prod (convex_Icc 0 1)
  refine convexHull_min ?_ hconv
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact sierpinskiVertex_mem_unitSquareSet 0
  · exact sierpinskiVertex_mem_unitSquareSet 1
  · exact sierpinskiVertex_mem_unitSquareSet 2

/-- Each `sierpinskiMap k` maps `sierpinskiTriangle` into itself. -/
theorem sierpinskiMap_mem_triangle (k : Fin 3) {p : ℝ × ℝ} (hp : p ∈ sierpinskiTriangle) :
    sierpinskiMap k p ∈ sierpinskiTriangle := by
  have hv : sierpinskiVertex k ∈ sierpinskiTriangle := by
    apply subset_convexHull ℝ _
    fin_cases k <;> simp [sierpinskiVertex]
  have hmid : sierpinskiMap k p = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • sierpinskiVertex k := by
    ext <;> dsimp [sierpinskiMap, midpoint2D] <;> ring
  rw [hmid]
  exact (convex_convexHull ℝ _) hp hv (by norm_num) (by norm_num) (by norm_num)

/-- Level-`n` closed approximation of the Sierpinski gasket obtained by iterating the IFS
`{sierpinskiMap 0, sierpinskiMap 1, sierpinskiMap 2}` starting from `sierpinskiTriangle`. -/
noncomputable def sierpinskiApprox : ℕ → Set (ℝ × ℝ)
  | 0 => sierpinskiTriangle
  | n + 1 =>
      sierpinskiMap 0 '' sierpinskiApprox n ∪
        sierpinskiMap 1 '' sierpinskiApprox n ∪
        sierpinskiMap 2 '' sierpinskiApprox n

/-- The exact Sierpinski gasket attractor `⋂ n, sierpinskiApprox n`. -/
noncomputable def sierpinskiGasket : Set (ℝ × ℝ) :=
  ⋂ n : ℕ, sierpinskiApprox n

/-- `sierpinskiApprox` is a decreasing chain of subsets of `sierpinskiTriangle`. -/
theorem sierpinskiApprox_antitone : Antitone sierpinskiApprox := by
  refine antitone_nat_of_succ_le ?_
  intro n
  induction n with
  | zero =>
      intro p hp
      rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact sierpinskiMap_mem_triangle 0 hq
      · exact sierpinskiMap_mem_triangle 1 hq
      · exact sierpinskiMap_mem_triangle 2 hq
  | succ m ih =>
      intro p hp
      rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact Or.inl (Or.inl ⟨q, ih hq, rfl⟩)
      · exact Or.inl (Or.inr ⟨q, ih hq, rfl⟩)
      · exact Or.inr ⟨q, ih hq, rfl⟩

/-- The Sierpinski gasket lies inside `sierpinskiTriangle` and hence inside `unitSquareSet`. -/
theorem sierpinskiGasket_subset_unitSquareSet : sierpinskiGasket ⊆ unitSquareSet :=
  (Set.iInter_subset sierpinskiApprox 0).trans sierpinskiTriangle_subset_unitSquareSet

/-- All three vertices belong to the Sierpinski gasket. -/
theorem sierpinskiVertex_mem_gasket (k : Fin 3) : sierpinskiVertex k ∈ sierpinskiGasket := by
  rw [sierpinskiGasket, Set.mem_iInter]
  intro n
  induction n with
  | zero =>
      apply subset_convexHull ℝ _
      fin_cases k <;> simp [sierpinskiVertex]
  | succ m ih =>
      fin_cases k
      · exact Or.inl (Or.inl ⟨sierpinskiVertex 0, ih, sierpinskiMap_fixed 0⟩)
      · exact Or.inl (Or.inr ⟨sierpinskiVertex 1, ih, sierpinskiMap_fixed 1⟩)
      · exact Or.inr ⟨sierpinskiVertex 2, ih, sierpinskiMap_fixed 2⟩

/-- The Sierpinski gasket is closed under all three contractions `sierpinskiMap k`. -/
theorem sierpinskiMap_mem_gasket (k : Fin 3) {p : ℝ × ℝ} (hp : p ∈ sierpinskiGasket) :
    sierpinskiMap k p ∈ sierpinskiGasket := by
  rw [sierpinskiGasket, Set.mem_iInter] at hp ⊢
  intro n
  cases n with
  | zero =>
      exact sierpinskiMap_mem_triangle k (hp 0)
  | succ m =>
      fin_cases k
      · exact Or.inl (Or.inl ⟨p, hp m, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, hp m, rfl⟩)
      · exact Or.inr ⟨p, hp m, rfl⟩

/-- Exact self-similarity / IFS invariance of the Sierpinski gasket:
`G = f₀(G) ∪ f₁(G) ∪ f₂(G)`. -/
theorem sierpinskiGasket_eq_union :
    sierpinskiGasket =
      sierpinskiMap 0 '' sierpinskiGasket ∪
        sierpinskiMap 1 '' sierpinskiGasket ∪
        sierpinskiMap 2 '' sierpinskiGasket := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [sierpinskiGasket, Set.mem_iInter] at hx
    have hmem : ∀ n : ℕ,
        sierpinskiInvMap 0 x ∈ sierpinskiApprox n ∨
          sierpinskiInvMap 1 x ∈ sierpinskiApprox n ∨
          sierpinskiInvMap 2 x ∈ sierpinskiApprox n := by
      intro n
      have hxn := hx (n + 1)
      rcases hxn with (⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩) | ⟨q, hq, hEq⟩
      · left; rw [← hEq, sierpinskiInvMap_leftInv]; exact hq
      · right; left; rw [← hEq, sierpinskiInvMap_leftInv]; exact hq
      · right; right; rw [← hEq, sierpinskiInvMap_leftInv]; exact hq
    by_cases h0 : ∀ n, sierpinskiInvMap 0 x ∈ sierpinskiApprox n
    · exact Or.inl (Or.inl ⟨sierpinskiInvMap 0 x, Set.mem_iInter.mpr h0,
        sierpinskiInvMap_rightInv 0 x⟩)
    · by_cases h1 : ∀ n, sierpinskiInvMap 1 x ∈ sierpinskiApprox n
      · exact Or.inl (Or.inr ⟨sierpinskiInvMap 1 x, Set.mem_iInter.mpr h1,
          sierpinskiInvMap_rightInv 1 x⟩)
      · push Not at h0 h1
        rcases h0 with ⟨n0, hn0⟩
        rcases h1 with ⟨n1, hn1⟩
        refine Or.inr ⟨sierpinskiInvMap 2 x, Set.mem_iInter.mpr fun n ↦ ?_,
          sierpinskiInvMap_rightInv 2 x⟩
        set m := max n (max n0 n1)
        have hm := hmem m
        have hm0 : sierpinskiInvMap 0 x ∉ sierpinskiApprox m := fun h ↦
          hn0 (sierpinskiApprox_antitone (le_trans (le_max_left n0 n1) (le_max_right n _)) h)
        have hm1 : sierpinskiInvMap 1 x ∉ sierpinskiApprox m := fun h ↦
          hn1 (sierpinskiApprox_antitone (le_trans (le_max_right n0 n1) (le_max_right n _)) h)
        rcases hm with h | h | h
        · exact absurd h hm0
        · exact absurd h hm1
        · exact sierpinskiApprox_antitone (le_max_left n _) h
  · intro x hx
    rcases hx with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact sierpinskiMap_mem_gasket 0 hq
    · exact sierpinskiMap_mem_gasket 1 hq
    · exact sierpinskiMap_mem_gasket 2 hq

/-- Five-sided die `Dice(5) = ⌊U(0, 5)⌋ + 1` (`main.tex:421`). -/
noncomputable def dice5 (u : ℝ) : ℕ :=
  Int.toNat ⌊uniformSample 0 5 u⌋ + 1

/-- For `u ∈ [0, 1)`, `dice5 u ∈ {1, 2, 3, 4, 5}` (`main.tex:421`). -/
theorem dice5_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 ≤ dice5 u ∧ dice5 u ≤ 5 := by
  have h5u : uniformSample 0 5 u = 5 * u := by rw [uniformSample_apply]; ring
  have h0 : (0 : ℤ) ≤ ⌊5 * u⌋ := Int.floor_nonneg.mpr (by linarith)
  have h4 : ⌊5 * u⌋ < (5 : ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
  dsimp [dice5]
  rw [h5u]
  omega

/-- Characterization of `{u ∈ (0, 1] | dice5 u = k}` for `k ∈ {1, 2, 3, 4, 5}`. -/
private lemma dice5_eq_iff_of_mem_Ioc {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) {u : ℝ}
    (hu0 : 0 < u) :
    dice5 u = k ↔ ((k - 1 : ℕ) : ℝ) / 5 ≤ u ∧ u < (k : ℝ) / 5 := by
  have h5u : uniformSample 0 5 u = 5 * u := by rw [uniformSample_apply]; ring
  have hfl0 : (0 : ℤ) ≤ ⌊5 * u⌋ := Int.floor_nonneg.mpr (by linarith)
  dsimp [dice5]
  rw [h5u]
  constructor
  · intro h
    have hfl : ⌊5 * u⌋ = ((k - 1 : ℕ) : ℤ) := by omega
    have hlo : (((k - 1 : ℕ) : ℤ) : ℝ) ≤ 5 * u := by
      rw [← hfl]
      exact Int.floor_le (5 * u)
    have hhi : 5 * u < (((k - 1 : ℕ) : ℤ) : ℝ) + 1 := by
      rw [← hfl]
      exact Int.lt_floor_add_one (5 * u)
    have hkcast : (((k - 1 : ℕ) : ℤ) : ℝ) + 1 = (k : ℝ) := by
      push_cast
      rw [Nat.cast_sub hk1]
      ring
    push_cast at hlo
    rw [hkcast] at hhi
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    have hfl : ⌊5 * u⌋ = ((k - 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk1]
        ring
      push_cast
      rw [hkcast]
      exact ⟨by linarith, by linarith⟩
    omega

/-- Under `u ~ Uniform(0, 1)`, each face `k ∈ {1, 2, 3, 4, 5}` of `Dice(5)` has exact
probability `1/5` (`main.tex:421-422`). -/
theorem dice5_prob {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    (uniformMeasure 0 1).real {u : ℝ | dice5 u = k} = 1 / 5 := by
  rw [measureReal_def, uniformMeasure_apply]
  have h01 : (ENNReal.ofReal (1 - 0))⁻¹ = 1 := by simp
  rw [h01, one_mul]
  have hset : {u : ℝ | dice5 u = k} ∩ Set.Ioc 0 1 =
      if k = 1 then Set.Ioo (0 : ℝ) (1 / 5)
      else Set.Ico (((k - 1 : ℕ) : ℝ) / 5) ((k : ℝ) / 5) := by
    ext u
    by_cases hk : k = 1
    · subst hk
      simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨hd, hu0, _⟩
        have h := (dice5_eq_iff_of_mem_Ioc (by omega) (by omega) hu0).mp hd
        exact ⟨hu0, by simpa using h.2⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨(dice5_eq_iff_of_mem_Ioc (by omega) (by omega) hu0).mpr ⟨by norm_num; linarith,
          by simpa using hu1⟩, hu0, by linarith⟩
    · simp only [hk, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ico]
      have hk2 : 2 ≤ k := by omega
      have hlo_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / 5 := by
        have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
        linarith
      have hhi_le : (k : ℝ) / 5 ≤ 1 := by
        have : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
        linarith
      constructor
      · rintro ⟨hd, hu0, _⟩
        exact (dice5_eq_iff_of_mem_Ioc hk1 hk5 hu0).mp hd
      · rintro ⟨hlo, hhi⟩
        have hu0 : 0 < u := lt_of_lt_of_le hlo_pos hlo
        exact ⟨(dice5_eq_iff_of_mem_Ioc hk1 hk5 hu0).mpr ⟨hlo, hhi⟩, hu0,
          le_of_lt (lt_of_lt_of_le hhi hhi_le)⟩
  rw [hset]
  split_ifs with hk
  · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · rw [Real.volume_Ico]
    have hdiff : (k : ℝ) / 5 - ((k - 1 : ℕ) : ℝ) / 5 = 1 / 5 := by
      rw [Nat.cast_sub hk1]; ring
    rw [hdiff, ENNReal.toReal_ofReal (by norm_num)]

private lemma dice5_eq_of_ge_two {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    {u : ℝ | dice5 u = k} = Set.Ico (((k - 1 : ℕ) : ℝ) / 5) ((k : ℝ) / 5) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  have hlo_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / 5 := by
    have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    linarith
  constructor
  · intro hd
    have hu0 : 0 < u := by
      by_contra hle
      push Not at hle
      have h5u : uniformSample 0 5 u = 5 * u := by rw [uniformSample_apply]; ring
      have hfl : ⌊5 * u⌋ ≤ (0 : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
      dsimp [dice5] at hd
      rw [h5u] at hd
      omega
    exact (dice5_eq_iff_of_mem_Ioc (by omega) hk5 hu0).mp hd
  · rintro ⟨hlo, hhi⟩
    have hu0 : 0 < u := lt_of_lt_of_le hlo_pos hlo
    exact (dice5_eq_iff_of_mem_Ioc (by omega) hk5 hu0).mpr ⟨hlo, hhi⟩

/-- Exact vertex selection probabilities `(2/5, 2/5, 1/5)` for `GenPNT_sie` (`main.tex:422`). -/
theorem sierpinski_vertex_probs :
    (uniformMeasure 0 1).real {u : ℝ | dice5 u = 1 ∨ dice5 u = 2} = 2 / 5 ∧
    (uniformMeasure 0 1).real {u : ℝ | dice5 u = 3 ∨ dice5 u = 4} = 2 / 5 ∧
    (uniformMeasure 0 1).real {u : ℝ | dice5 u = 5} = 1 / 5 := by
  have hmeas2 : MeasurableSet {u : ℝ | dice5 u = 2} := by
    rw [dice5_eq_of_ge_two (by omega) (by omega)]
    exact measurableSet_Ico
  have hmeas4 : MeasurableSet {u : ℝ | dice5 u = 4} := by
    rw [dice5_eq_of_ge_two (by omega) (by omega)]
    exact measurableSet_Ico
  refine ⟨?_, ?_, dice5_prob (by omega) (by omega)⟩
  · have hunion : {u : ℝ | dice5 u = 1 ∨ dice5 u = 2} =
        {u : ℝ | dice5 u = 1} ∪ {u : ℝ | dice5 u = 2} := rfl
    have hdisj : Disjoint {u : ℝ | dice5 u = 1} {u : ℝ | dice5 u = 2} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    rw [hunion, measureReal_union hdisj hmeas2, dice5_prob (by omega) (by omega),
      dice5_prob (by omega) (by omega)]
    norm_num
  · have hunion : {u : ℝ | dice5 u = 3 ∨ dice5 u = 4} =
        {u : ℝ | dice5 u = 3} ∪ {u : ℝ | dice5 u = 4} := rfl
    have hdisj : Disjoint {u : ℝ | dice5 u = 3} {u : ℝ | dice5 u = 4} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    rw [hunion, measureReal_union hdisj hmeas4, dice5_prob (by omega) (by omega),
      dice5_prob (by omega) (by omega)]
    norm_num

/-- Chaos-game point generator `GenPNT_sie(pnt, i)` (Section 2.4, `main.tex:408-418`). -/
noncomputable def genPntSierpinski (pnt : ℝ × ℝ) (i : ℕ) (u : ℝ) : ℝ × ℝ :=
  match i with
  | 0 => sierpinskiV0
  | 1 => sierpinskiV1
  | 2 => sierpinskiV2
  | _ + 3 =>
      let d := dice5 u
      if d = 1 ∨ d = 2 then sierpinskiMap 0 pnt
      else if d = 3 ∨ d = 4 then sierpinskiMap 1 pnt
      else sierpinskiMap 2 pnt

/-- Iterated Sierpinski point sequence generated by `genPntSierpinski` from uniform draws `us`. -/
noncomputable def sierpinskiSeq (us : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => genPntSierpinski sierpinskiV0 0 (us 0)
  | i + 1 => genPntSierpinski (sierpinskiSeq us i) (i + 1) (us (i + 1))

/-- Every point generated by the Sierpinski chaos game belongs to the exact Sierpinski gasket
attractor `sierpinskiGasket` (`main.tex:405-422`). -/
theorem sierpinskiSeq_mem_gasket (us : ℕ → ℝ) : ∀ i : ℕ, sierpinskiSeq us i ∈ sierpinskiGasket
  | 0 => sierpinskiVertex_mem_gasket 0
  | 1 => sierpinskiVertex_mem_gasket 1
  | 2 => sierpinskiVertex_mem_gasket 2
  | i + 3 => by
      have hprev : sierpinskiSeq us (i + 2) ∈ sierpinskiGasket :=
        sierpinskiSeq_mem_gasket us (i + 2)
      change genPntSierpinski (sierpinskiSeq us (i + 2)) (i + 3) (us (i + 3)) ∈ sierpinskiGasket
      dsimp only [genPntSierpinski]
      split_ifs
      · exact sierpinskiMap_mem_gasket 0 hprev
      · exact sierpinskiMap_mem_gasket 1 hprev
      · exact sierpinskiMap_mem_gasket 2 hprev

/-- Every point generated by the Sierpinski generator lies inside `unitSquareSet` (100%
acceptance in Algorithm 1). -/
theorem sierpinskiSeq_mem_unitSquareSet (us : ℕ → ℝ) (i : ℕ) :
    sierpinskiSeq us i ∈ unitSquareSet :=
  sierpinskiGasket_subset_unitSquareSet (sierpinskiSeq_mem_gasket us i)

/-! ### Section 2.5: Bit Distribution (`algo:bit`) -/

/-- Closed-form binary expansion `∑_{i=0}^{digits-1} c_i / 2^{i+1}` of Algorithm 3 (`algo:bit`,
`main.tex:445-458`). -/
noncomputable def bitEval (digits : ℕ) (c : Fin digits → Bool) : ℝ :=
  ∑ i : Fin digits, (if c i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.val + 1)

/-- Imperative `for i = 1 to digits: n ← n + c_i / 2^i` loop of Algorithm 3 (`main.tex:449-455`). -/
noncomputable def bitLoop : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 0
  | d + 1, c => bitLoop d c + (if c d then (1 : ℝ) else 0) / (2 : ℝ) ^ (d + 1)

/-- The imperative loop of Algorithm 3 computes `bitEval` exactly (`main.tex:449-455`). -/
theorem bitLoop_eq_bitEval (digits : ℕ) (c : ℕ → Bool) :
    bitLoop digits c = bitEval digits (fun i ↦ c i.val) := by
  induction digits with
  | zero => simp [bitLoop, bitEval]
  | succ d ih =>
      rw [bitLoop, ih, bitEval, bitEval, Fin.sum_univ_castSucc]
      rfl

/-- Head-tail recurrence for `bitEval`:
`bitEval (d + 1) c = (if c 0 then 1/2 else 0) + (1/2) * bitEval d (c ∘ Fin.succ)`. -/
theorem bitEval_succ (d : ℕ) (c : Fin (d + 1) → Bool) :
    bitEval (d + 1) c =
      (if c 0 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * bitEval d (fun i ↦ c i.succ) := by
  rw [bitEval, Fin.sum_univ_succ, bitEval, Finset.mul_sum]
  congr 1
  · cases c 0 <;> norm_num
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, pow_succ]
    ring

/-- Every value produced by Algorithm 3 is nonnegative (`main.tex:444`). -/
theorem bitEval_nonneg (digits : ℕ) (c : Fin digits → Bool) : 0 ≤ bitEval digits c := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  apply div_nonneg
  · cases c i <;> norm_num
  · positivity

/-- Sharp upper bound for Algorithm 3: `bitEval digits c ≤ 1 - 2^{-digits}` (`main.tex:444`). -/
theorem bitEval_le (digits : ℕ) (c : Fin digits → Bool) :
    bitEval digits c ≤ 1 - (1 / 2 : ℝ) ^ digits := by
  induction digits with
  | zero => simp [bitEval]
  | succ d ih =>
      rw [bitEval_succ]
      have h1 := ih (fun i ↦ c i.succ)
      have hhead : (if c 0 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
        cases c 0 <;> norm_num
      rw [pow_succ']
      linarith

/-- Every value produced by Algorithm 3 lies strictly inside `[0, 1)` (`main.tex:444`). -/
theorem bitEval_mem_Ico (digits : ℕ) (c : Fin digits → Bool) :
    bitEval digits c ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨bitEval_nonneg digits c, ?_⟩
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ digits := by positivity
  linarith [bitEval_le digits c]

/-- Distinct binary strings of length `digits` map to distinct real numbers under `bitEval`. -/
theorem bitEval_injective (digits : ℕ) : Function.Injective (bitEval digits) := by
  induction digits with
  | zero =>
      intro a b _
      ext i
      exact Fin.elim0 i
  | succ d ih =>
      intro a b hab
      rw [bitEval_succ, bitEval_succ] at hab
      have ha0 := bitEval_mem_Ico d (fun i ↦ a i.succ)
      have hb0 := bitEval_mem_Ico d (fun i ↦ b i.succ)
      have hhead : a 0 = b 0 := by
        cases h1 : a 0 <;> cases h2 : b 0
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, zero_add] at hab
          linarith [ha0.1, ha0.2, hb0.1, hb0.2]
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, zero_add] at hab
          linarith [ha0.1, ha0.2, hb0.1, hb0.2]
        · rfl
      have htail_eq : bitEval d (fun i ↦ a i.succ) = bitEval d (fun i ↦ b i.succ) := by
        rw [hhead] at hab
        linarith
      have htail := ih htail_eq
      ext i
      refine Fin.cases hhead (fun j ↦ congr_fun htail j) i

/-- Two-dimensional Bit point generator `GenPNT_bit(p, digits)` (`main.tex:440-442`). -/
noncomputable def genPntBit (digits : ℕ) (c₁ c₂ : Fin digits → Bool) : ℝ × ℝ :=
  (bitEval digits c₁, bitEval digits c₂)

/-- Every point produced by `genPntBit` lies in `unitSquareSet` (100% acceptance in
Algorithm 1). -/
theorem genPntBit_mem_unitSquareSet (digits : ℕ) (c₁ c₂ : Fin digits → Bool) :
    genPntBit digits c₁ c₂ ∈ unitSquareSet := by
  rw [mem_unitSquareSet_iff]
  have h1 := bitEval_mem_Ico digits c₁
  have h2 := bitEval_mem_Ico digits c₂
  exact ⟨h1.1, le_of_lt h1.2, h2.1, le_of_lt h2.2⟩

/-- Bernoulli `PMF Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
        add_sub_cancel, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem bernoulliPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by rfl

@[simp]
theorem bernoulliPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by rfl

/-- Exact probability mass function of Algorithm 3 (`Bit(p, digits)`) built from
`Cslib.Probability.PMF.iid` (`main.tex:437-458`). -/
noncomputable def bitPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (digits : ℕ) : PMF ℝ :=
  (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) digits).map (bitEval digits)

/-- Exact point mass of `bitPMF` at each binary realization `bitEval digits c`
(`main.tex:437-455`). -/
theorem bitPMF_apply_bitEval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (digits : ℕ)
    (c : Fin digits → Bool) :
    bitPMF p hp0 hp1 digits (bitEval digits c) =
      ∏ i : Fin digits, bernoulliPMF p hp0 hp1 (c i) := by
  rw [bitPMF, PMF.map_apply,
    tsum_eq_single c fun b hb ↦ by
      simp [show bitEval digits c ≠ bitEval digits b from
        fun h ↦ hb (bitEval_injective digits h).symm]]
  simp [Cslib.Probability.PMF.iid_apply]

/-- At `p = 1/2`, `bitPMF` assigns equal probability `2^{-digits}` to every `digits`-bit dyadic
rational (`main.tex:437`). -/
theorem bitPMF_half_apply_bitEval (digits : ℕ) (c : Fin digits → Bool) :
    bitPMF (1 / 2) (by norm_num) (by norm_num) digits (bitEval digits c) =
      ((2 : ENNReal) ^ digits)⁻¹ := by
  rw [bitPMF_apply_bitEval]
  have hconst : ∀ i : Fin digits,
      bernoulliPMF (1 / 2) (by norm_num) (by norm_num) (c i) = (2 : ENNReal)⁻¹ := by
    intro i
    cases c i
    · rw [bernoulliPMF_false, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    · rw [bernoulliPMF_true, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  simp_rw [hconst]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

private def finSuccBoolEquiv (d : ℕ) : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma sum_iid_bernoulli_toReal_eq_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ∑ c : Fin d → Bool,
      (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d c).toReal = 1 := by
  induction d with
  | zero =>
      simp [Cslib.Probability.PMF.iid_apply]
  | succ k ih =>
      rw [← Fintype.sum_equiv (finSuccBoolEquiv k) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      have hterm : ∀ b : Bool, ∀ g : Fin k → Bool,
          (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) (k + 1) (Fin.cons b g)).toReal =
            (bernoulliPMF p hp0 hp1 b).toReal *
              (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) k g).toReal := by
        intro b g
        rw [Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_succ,
          ENNReal.toReal_mul]
        simp
      simp_rw [finSuccBoolEquiv, Equiv.coe_fn_mk, hterm, ← Finset.mul_sum, ih, mul_one,
        Fintype.sum_bool, bernoulliPMF_true, bernoulliPMF_false, ENNReal.toReal_ofReal hp0,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
      ring

/-- Exact expectation of Algorithm 3 (`Bit(p, digits)`): `E[Bit(p, d)] = p (1 - 2^{-d})`. -/
theorem bitPMF_expect {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (digits : ℕ) :
    ∑ c : Fin digits → Bool,
      (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) digits c).toReal * bitEval digits c =
      p * (1 - (1 / 2 : ℝ) ^ digits) := by
  induction digits with
  | zero =>
      simp [bitEval]
  | succ d ih =>
      rw [← Fintype.sum_equiv (finSuccBoolEquiv d) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      have hstep : ∀ b : Bool,
          ∑ g : Fin d → Bool,
            (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) (d + 1) (Fin.cons b g)).toReal *
              bitEval (d + 1) (Fin.cons b g) =
            (bernoulliPMF p hp0 hp1 b).toReal *
              ((if b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (p * (1 - (1 / 2 : ℝ) ^ d))) := by
        intro b
        have hrew : ∀ g : Fin d → Bool,
            (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) (d + 1) (Fin.cons b g)).toReal *
              bitEval (d + 1) (Fin.cons b g) =
              (bernoulliPMF p hp0 hp1 b).toReal *
                ((if b then (1 / 2 : ℝ) else 0) *
                  (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal +
                 (1 / 2 : ℝ) *
                  ((Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal *
                    bitEval d g)) := by
          intro g
          rw [Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_succ,
            ENNReal.toReal_mul, bitEval_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_iid_bernoulli_toReal_eq_one hp0 hp1 d, ih, mul_one]
      simp_rw [finSuccBoolEquiv, Equiv.coe_fn_mk, hstep, Fintype.sum_bool, bernoulliPMF_true,
        bernoulliPMF_false, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
      simp only [↓reduceIte, Bool.false_eq_true, pow_succ']
      ring

/-- Exact variance of Algorithm 3 (`Bit(p, digits)`):
`Var[Bit(p, d)] = p (1 - p) / 3 * (1 - 4^{-d})`. -/
theorem bitPMF_variance {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (digits : ℕ) :
    ∑ c : Fin digits → Bool,
      (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) digits c).toReal *
        (bitEval digits c - p * (1 - (1 / 2 : ℝ) ^ digits)) ^ 2 =
      p * (1 - p) / 3 * (1 - (1 / 4 : ℝ) ^ digits) := by
  induction digits with
  | zero =>
      simp [bitEval]
  | succ d ih =>
      rw [← Fintype.sum_equiv (finSuccBoolEquiv d) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      set μd : ℝ := p * (1 - (1 / 2 : ℝ) ^ d)
      have hmean_zero :
          ∑ g : Fin d → Bool,
            (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal *
              (bitEval d g - μd) = 0 := by
        have hrew : ∀ g : Fin d → Bool,
            (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal * (bitEval d g - μd) =
              (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal * bitEval d g -
                μd * (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal := fun g ↦ by
          ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, bitPMF_expect hp0 hp1 d,
          sum_iid_bernoulli_toReal_eq_one hp0 hp1 d]
        simp [μd]
      have hstep : ∀ b : Bool,
          ∑ g : Fin d → Bool,
            (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) (d + 1) (Fin.cons b g)).toReal *
              (bitEval (d + 1) (Fin.cons b g) - p * (1 - (1 / 2 : ℝ) ^ (d + 1))) ^ 2 =
            (bernoulliPMF p hp0 hp1 b).toReal *
              (((if b then (1 / 2 : ℝ) else 0) - p / 2) ^ 2 +
                (1 / 4 : ℝ) * (p * (1 - p) / 3 * (1 - (1 / 4 : ℝ) ^ d))) := by
        intro b
        set δ : ℝ := (if b then (1 / 2 : ℝ) else 0) - p / 2
        have hrew : ∀ g : Fin d → Bool,
            (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) (d + 1) (Fin.cons b g)).toReal *
              (bitEval (d + 1) (Fin.cons b g) - p * (1 - (1 / 2 : ℝ) ^ (d + 1))) ^ 2 =
              (bernoulliPMF p hp0 hp1 b).toReal *
                (δ ^ 2 * (Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal +
                 δ * ((Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal *
                   (bitEval d g - μd)) +
                 (1 / 4 : ℝ) *
                   ((Cslib.Probability.PMF.iid (bernoulliPMF p hp0 hp1) d g).toReal *
                     (bitEval d g - μd) ^ 2)) := by
          intro g
          rw [Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_succ,
            ENNReal.toReal_mul, bitEval_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hdiff :
              (if b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * bitEval d g -
                p * (1 - (1 / 2 : ℝ) ^ (d + 1)) =
                δ + (1 / 2 : ℝ) * (bitEval d g - μd) := by
            simp only [δ, μd, pow_succ']
            ring
          rw [hdiff]
          ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_iid_bernoulli_toReal_eq_one hp0 hp1 d, hmean_zero, ih, mul_one, mul_zero, add_zero]
      simp_rw [finSuccBoolEquiv, Equiv.coe_fn_mk, hstep, Fintype.sum_bool, bernoulliPMF_true,
        bernoulliPMF_false, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
      simp only [↓reduceIte, Bool.false_eq_true, pow_succ']
      ring

end Papers.arxiv_2107_08297
