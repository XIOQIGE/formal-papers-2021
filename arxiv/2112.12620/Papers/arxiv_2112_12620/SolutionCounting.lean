module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.AffineCopies
public import Papers.arxiv_2112_12620.Supersaturation

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Solution Counting, Supersaturation Transfer, and Five-Point Parabola System

This module formalizes the exact and bounded-affine-rank solution-counting estimates over finite
fields, the general quantitative supersaturation transfer from `IsTemperate`, and an explicit
five-point parabola configuration in `(ZMod 5)^2` together with its `2 × 5` tame row-balanced
annihilator system from Dion Gijswijt, *Excluding affine configurations over a finite field*
(`arXiv:2112.12620`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12620.card_solutionsFinset_univ`,
  `Papers.arxiv_2112_12620.card_solutionsFinset_le`: exact count `|F|^{(k - m) n}` of solutions
  in `F^n` to a full-row-rank `m × k` homogeneous linear system and induced subset upper bound.
- `Papers.arxiv_2112_12620.card_tuples_affineRankTuple_le`,
  `Papers.arxiv_2112_12620.card_solutionsFinset_affineRankTuple_le`: explicit `O(|F|^{r n})`
  upper bounds on `k`-tuples and solutions in `F^n` of affine rank at most `r`.
- `Papers.arxiv_2112_12620.solutionsRankGeFinset_subset_solutionsFinset`,
  `Papers.arxiv_2112_12620.IsTemperate.exists_solutions_supersat`: general quantitative
  supersaturation for generic-rank and total solutions of a temperate row-balanced full-row-rank
  system.
- `Papers.arxiv_2112_12620.parabolaConfigZMod5`,
  `Papers.arxiv_2112_12620.parabolaSystemZMod5`,
  `Papers.arxiv_2112_12620.parabolaConfigZMod5_injective`,
  `Papers.arxiv_2112_12620.affineRankTuple_parabolaConfigZMod5`,
  `Papers.arxiv_2112_12620.isRowBalanced_parabolaSystemZMod5`,
  `Papers.arxiv_2112_12620.isRowBasisOfAnnBal_parabolaSystemZMod5`,
  `Papers.arxiv_2112_12620.rank_parabolaSystemZMod5`,
  `Papers.arxiv_2112_12620.no_single_sub_single_mem_rowSpace_parabolaSystemZMod5`,
  `Papers.arxiv_2112_12620.parabolaConfigZMod5_index_union_affineIndependent`,
  `Papers.arxiv_2112_12620.parabolaConfigZMod5_union_affineIndependent`,
  `Papers.arxiv_2112_12620.isTame_parabolaSystemZMod5`: five-point parabola configuration over
  `ZMod 5` and its `2 × 5` tame row-balanced annihilator basis.

## Source correspondence

- Section 1, solution-counting display (`main.tex`, line 225): `card_solutionsFinset_univ`,
  `card_solutionsFinset_le`, `card_tuples_affineRankTuple_le`,
  `card_solutionsFinset_affineRankTuple_le`.
- Section 1, Corollary D (lines 226–228) and Section 8, Concluding remarks
  corollary (lines 1117–1122): `solutionsRankGeFinset_subset_solutionsFinset`,
  `IsTemperate.exists_solutions_supersat`.
- Section 1, Theorem A / Corollary C / Corollary D intended-domain model over `ZMod 5`
  (`q = 5 ≥ 4`, `m = 2`, `k = 5`): `parabolaConfigZMod5`, `parabolaSystemZMod5`,
  `parabolaConfigZMod5_injective`, `isRowBasisOfAnnBal_parabolaSystemZMod5`,
  `parabolaConfigZMod5_union_affineIndependent`, `isTame_parabolaSystemZMod5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12620

open Function
open scoped Matrix

/-! ### 1. Exact Solution Count and Bounded-Affine-Rank Upper Bounds -/

private lemma isSolution_iff_forall_coord_mem_ker {F : Type*} [CommRing F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (x : Fin k → (Fin n → F)) :
    IsSolution A x ↔ ∀ c : Fin n, (fun j ↦ x j c) ∈ LinearMap.ker A.mulVecLin := by
  rw [isSolution_iff]
  calc
    (∀ i : Fin m, ∑ j : Fin k, A i j • x j = 0)
      ↔ ∀ i : Fin m, ∀ c : Fin n, ∑ j : Fin k, A i j * x j c = 0 :=
        forall_congr' fun i ↦ funext_iff.trans <| forall_congr' fun c ↦ by
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ ↔ ∀ c : Fin n, ∀ i : Fin m, ∑ j : Fin k, A i j * x j c = 0 := forall_comm
    _ ↔ ∀ c : Fin n, (fun j ↦ x j c) ∈ LinearMap.ker A.mulVecLin :=
        forall_congr' fun c ↦ by
          rw [LinearMap.mem_ker, funext_iff]
          exact forall_congr' fun i ↦ by simp [Matrix.mulVec, dotProduct]

/-- Over a finite field `F`, the number of solutions `x : Fin k → (Fin n → F)` in `F^n` to a
homogeneous linear system `A : Matrix (Fin m) (Fin k) F` of full row rank `A.rank = m` equals
`Fintype.card F ^ ((k - m) * n)`. -/
theorem card_solutionsFinset_univ {F : Type*} [Field F] [Fintype F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hrank : A.rank = m) :
    (solutionsFinset A (Finset.univ : Finset (Fin n → F))).card =
      Fintype.card F ^ ((k - m) * n) := by
  classical
  let K := LinearMap.ker A.mulVecLin
  have hker_dim : Module.finrank F K = k - m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    change A.rank + Module.finrank F K = k at hrn
    omega
  let b := Module.finBasis F K
  have hcard_K : Fintype.card K = Fintype.card F ^ (k - m) := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hker_dim]
  let e : {x : Fin k → (Fin n → F) //
      x ∈ solutionsFinset A (Finset.univ : Finset (Fin n → F))} ≃ (Fin n → K) :=
    { toFun := fun x c ↦ ⟨fun j ↦ x.1 j c,
        (isSolution_iff_forall_coord_mem_ker A x.1).mp (mem_solutionsFinset_iff.mp x.2).2 c⟩
      invFun := fun f ↦ ⟨fun j c ↦ (f c).1 j,
        mem_solutionsFinset_iff.mpr ⟨fun _ ↦ Finset.mem_univ _,
          (isSolution_iff_forall_coord_mem_ker A _).mpr fun c ↦ (f c).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun f ↦ funext fun c ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hcard_K, ← pow_mul]

/-- Over a finite field `F`, for any subset `S ⊆ F^n` and any `m × k` matrix `A` of full row rank
`A.rank = m`, `S` contains at most `Fintype.card F ^ ((k - m) * n)` solutions to `A`. -/
theorem card_solutionsFinset_le {F : Type*} [Field F] [Fintype F] {m k n : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hrank : A.rank = m) (S : Finset (Fin n → F)) :
    (solutionsFinset A S).card ≤ Fintype.card F ^ ((k - m) * n) := by
  have hsub : solutionsFinset A S ⊆ solutionsFinset A (Finset.univ : Finset (Fin n → F)) :=
    fun _ hx ↦ mem_solutionsFinset_iff.mpr
      ⟨fun _ ↦ Finset.mem_univ _, (mem_solutionsFinset_iff.mp hx).2⟩
  exact (Finset.card_le_card hsub).trans_eq (card_solutionsFinset_univ hrank)

private lemma finrank_span_sub_le_of_affineRankTuple_le {F : Type*} [Field F] {k d n : ℕ}
    {x : Fin k → (Fin n → F)} (j₀ : Fin k) (hx : affineRankTuple x ≤ d + 1) :
    Module.finrank F (Submodule.span F (Set.range fun j : Fin k ↦ x j - x j₀)) ≤ d := by
  classical
  let y : Fin k → (Fin n → F) := fun j ↦ x j + (-x j₀)
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range fun j : Fin k ↦ x j - x j₀)
  let C : Finset (Fin n → F) := Finset.univ.image y
  let H : Submodule F ((Fin n → F) × F) :=
    Submodule.span F ((fun v : Fin n → F ↦ (v, (1 : F))) '' (C : Set (Fin n → F)))
  have h01 : ((0 : Fin n → F), (1 : F)) ∈ H :=
    Submodule.subset_span ⟨0, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, add_neg_cancel (x j₀)⟩), rfl⟩
  have hW_inl : ∀ w : W, (w.1, (0 : F)) ∈ H := by
    have hle : W.map (LinearMap.inl F (Fin n → F) F) ≤ H := by
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj1 : (y j, (1 : F)) ∈ H := Submodule.subset_span
        ⟨y j, Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ j)), rfl⟩
      simpa [y, sub_eq_add_neg] using H.sub_mem hj1 h01
    exact fun w ↦ hle ⟨w.1, w.2, rfl⟩
  let ψ : W × F →ₗ[F] H :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2), by
        have hp : (p.1.1, p.2) = (p.1.1, (0 : F)) + p.2 • ((0 : Fin n → F), (1 : F)) := by
          ext <;> simp
        rw [hp]
        exact H.add_mem (hW_inl p.1) (H.smul_mem p.2 h01)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  have hψ_inj : Injective ψ := fun p₁ p₂ hp ↦ by
    have hval : (p₁.1.1, p₁.2) = (p₂.1.1, p₂.2) := congr_arg Subtype.val hp
    exact Prod.ext (Subtype.ext (Prod.mk.inj hval).1) (Prod.mk.inj hval).2
  have hfin_le : Module.finrank F W + 1 ≤ Module.finrank F H := by
    simpa [Module.finrank_prod, Module.finrank_self] using
      LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hH_eq : Module.finrank F H = affineRankTuple x := by
    rw [show Module.finrank F H = C.affineRank F from (Finset.affineRank_def F C).symm,
      ← affineRankTuple_eq_affineRank_image y, affineRankTuple_add_const]
  change Module.finrank F W ≤ d
  omega

/-- Over a finite field `F`, the number of `k`-tuples `x : Fin k → (Fin n → F)` in `F^n` of
affine rank at most `r` is at most `Fintype.card F ^ (k * r) * Fintype.card F ^ (r * n)`. -/
theorem card_tuples_affineRankTuple_le {F : Type*} [Field F] [Fintype F] (k r n : ℕ) :
    ((Finset.univ : Finset (Fin k → (Fin n → F))).filter
      fun x ↦ affineRankTuple x ≤ r).card ≤
      Fintype.card F ^ (k * r) * Fintype.card F ^ (r * n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 :
        ((Finset.univ : Finset (Fin 0 → (Fin n → F))).filter
          fun x ↦ affineRankTuple x ≤ r).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact h1.trans (by simpa using Nat.one_le_pow (r * n) (Fintype.card F) Fintype.card_pos)
  · rcases r with _ | d
    · have hnot : ∀ x : Fin k → (Fin n → F), ¬ affineRankTuple x ≤ 0 := fun x ↦ by
        classical
        let j₀ : Fin k := ⟨0, hk⟩
        have hge : affineRankRestrict x {j₀} ≤ affineRankTuple x :=
          affineRankRestrict_le_affineRankTuple x {j₀}
        rw [affineRankRestrict_eq_affineRank_image, Finset.image_singleton,
          Finset.affineRank_singleton] at hge
        omega
      rw [Finset.filter_false_of_mem fun x _ ↦ hnot x, Finset.card_empty]
      exact Nat.zero_le _
    · classical
      let j₀ : Fin k := ⟨0, hk⟩
      let Φ : (Fin n → F) × (Fin d → (Fin n → F)) × (Fin k → (Fin d → F)) →
          (Fin k → (Fin n → F)) :=
        fun p j ↦ p.1 + ∑ t : Fin d, p.2.2 j t • p.2.1 t
      have hsub :
          ((Finset.univ : Finset (Fin k → (Fin n → F))).filter
            fun x ↦ affineRankTuple x ≤ d + 1) ⊆ Finset.univ.image Φ := by
        intro x hx
        rw [Finset.mem_filter] at hx
        let W : Submodule F (Fin n → F) :=
          Submodule.span F (Set.range fun j : Fin k ↦ x j - x j₀)
        let m : ℕ := Module.finrank F W
        have hm : m ≤ d := finrank_span_sub_le_of_affineRankTuple_le j₀ hx.2
        let b := Module.finBasis F W
        let B : Fin d → (Fin n → F) := fun t ↦ if ht : t.1 < m then (b ⟨t.1, ht⟩).1 else 0
        let α : Fin k → (Fin d → F) := fun j t ↦
          if ht : t.1 < m then
            b.repr ⟨x j - x j₀, Submodule.subset_span ⟨j, rfl⟩⟩ ⟨t.1, ht⟩
          else 0
        refine Finset.mem_image.mpr ⟨(x j₀, B, α), Finset.mem_univ _, funext fun j ↦ ?_⟩
        have hsum : (∑ t : Fin d, α j t • B t) = x j - x j₀ := by
          have hsub_img : Finset.univ.image (Fin.castLE hm) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub_img]
          · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hm h]
            let wj : W := ⟨x j - x j₀, Submodule.subset_span ⟨j, rfl⟩⟩
            have hcongr : (∑ s : Fin m, α j (Fin.castLE hm s) • B (Fin.castLE hm s)) =
                ∑ s : Fin m, ((b.repr wj s • b s : W) : Fin n → F) :=
              Finset.sum_congr rfl fun s _ ↦ by simp [α, B, s.2, wj]
            rw [hcongr, ← Submodule.coe_sum, b.sum_repr]
          · intro t _ ht_not
            have hnot_lt : ¬ t.1 < m := fun ht_lt ↦
              ht_not (Finset.mem_image.mpr ⟨⟨t.1, ht_lt⟩, Finset.mem_univ _, rfl⟩)
            simp [α, hnot_lt]
        dsimp only [Φ]
        rw [hsum, add_sub_cancel]
      have hdom_card :
          (Finset.univ :
            Finset ((Fin n → F) × (Fin d → (Fin n → F)) × (Fin k → (Fin d → F)))).card =
            Fintype.card F ^ (k * d) * Fintype.card F ^ ((d + 1) * n) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin]
        rw [← pow_mul, ← pow_mul, mul_comm d k, show Fintype.card F ^ n *
          (Fintype.card F ^ (n * d) * Fintype.card F ^ (k * d)) =
          Fintype.card F ^ (k * d) * (Fintype.card F ^ n * Fintype.card F ^ (d * n)) by
            rw [mul_comm n d]; ring, ← pow_add, show n + d * n = (d + 1) * n by ring]
      calc
        ((Finset.univ : Finset (Fin k → (Fin n → F))).filter
            fun x ↦ affineRankTuple x ≤ d + 1).card
            ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_image_le
        _ = Fintype.card F ^ (k * d) * Fintype.card F ^ ((d + 1) * n) := hdom_card
        _ ≤ Fintype.card F ^ (k * (d + 1)) * Fintype.card F ^ ((d + 1) * n) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos
            (Nat.mul_le_mul_left k (Nat.le_succ d)))

/-- Over a finite field `F`, for any matrix `A : Matrix (Fin m) (Fin k) F`, affine-rank bound `r`,
and subset `S ⊆ F^n`, the number of solutions in `S^k` of affine rank at most `r` is at most
`Fintype.card F ^ (k * r) * Fintype.card F ^ (r * n)`. -/
theorem card_solutionsFinset_affineRankTuple_le {F : Type*} [Field F] [Fintype F]
    {m k : ℕ} (A : Matrix (Fin m) (Fin k) F) (r : ℕ) {n : ℕ} (S : Finset (Fin n → F)) :
    ((solutionsFinset A S).filter fun x ↦ affineRankTuple x ≤ r).card ≤
      Fintype.card F ^ (k * r) * Fintype.card F ^ (r * n) :=
  (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
    (card_tuples_affineRankTuple_le k r n)

/-! ### 2. General Quantitative Supersaturation from Temperateness -/

/-- Every solution in `solutionsRankGeFinset A S r` belongs to `solutionsFinset A S`. -/
theorem solutionsRankGeFinset_subset_solutionsFinset {F : Type*} [Field F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (S : Finset (Fin n → F)) (r : ℕ) :
    solutionsRankGeFinset A S r ⊆ solutionsFinset A S := fun _ hx ↦
  mem_solutionsFinset_iff.mpr
    ⟨(mem_solutionsRankGeFinset_iff.mp hx).1, (mem_solutionsRankGeFinset_iff.mp hx).2.1⟩

private lemma one_add_nat_mul_le_pow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    1 + (n : ℝ) * η ≤ (1 + η) ^ n := by
  induction n with
  | zero => simp
  | succ t ih =>
    have hmul : (1 + (t : ℝ) * η) * (1 + η) ≤ (1 + η) ^ t * (1 + η) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (t : ℝ) * (η * η) := by positivity
    push_cast
    rw [pow_succ]
    linarith [show (1 + (t : ℝ) * η) * (1 + η) =
      1 + ((t : ℝ) + 1) * η + (t : ℝ) * (η * η) by ring]

/-- If a row-balanced homogeneous linear system `A : Matrix (Fin m) (Fin k) F` of full row rank
`A.rank = m` over a finite field `F` is temperate, then there exist `δ > 0` and `C > 0` such that
for every `δ' ∈ (0, δ)`, every sufficiently large `n`, and every `S ⊆ F^n` with
`|S| ≥ |F|^{(1 - δ') n}`, `S` contains `Ω(|F|^{(k - m - C δ') n})` solutions of affine rank at
least `k - m` (and in particular `Ω(|F|^{(k - m - C δ') n})` solutions in total). -/
theorem IsTemperate.exists_solutions_supersat {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hrank : A.rank = m)
    (htemp : IsTemperate A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ' ∈ Set.Ioo 0 δ,
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ S : Finset (Fin n → F),
        (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤ (S.card : ℝ) →
          c₀ * (Fintype.card F : ℝ) ^ (((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ)) ≤
            ((solutionsRankGeFinset A S (k - m)).card : ℝ) ∧
          c₀ * (Fintype.card F : ℝ) ^ (((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ)) ≤
            ((solutionsFinset A S).card : ℝ) := by
  let q_nat : ℕ := Fintype.card F
  let q : ℝ := (q_nat : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hq_gt_one : (1 : ℝ) < q := by linarith
  have hq_pos : 0 < q := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm0 : m = 0 := by have := A.rank_le_width; omega
    subst hm0
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun δ' hδ' ↦ ⟨1, zero_lt_one, 0, fun n _ S _ ↦ ?_⟩⟩
    have hmem : (Fin.elim0 : Fin 0 → (Fin n → F)) ∈ solutionsRankGeFinset A S 0 :=
      mem_solutionsRankGeFinset_iff.mpr ⟨fun j ↦ j.elim0, fun i ↦ i.elim0, Nat.zero_le _⟩
    have hcard_ge : (1 : ℝ) ≤ ((solutionsRankGeFinset A S 0).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨Fin.elim0, hmem⟩
    have hexp_nonpos : (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 1 * δ') * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by simp; linarith [hδ'.1]) (Nat.cast_nonneg n)
    have hlhs_le : 1 * q ^ ((((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 1 * δ') * (n : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_one_of_one_le_of_nonpos hq_gt_one.le hexp_nonpos
    have hfirst := hlhs_le.trans hcard_ge
    exact ⟨hfirst, hfirst.trans (Nat.cast_le.mpr
      (Finset.card_le_card (solutionsRankGeFinset_subset_solutionsFinset A S 0)))⟩
  · have hmk1 : m + 1 ≤ k := rank_add_one_le_of_isRowBalanced hk hbal hrank
    let r : ℕ := k - m
    have hr : 1 ≤ r := by omega
    have hr_cast : (r : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (by omega : m ≤ k)
    obtain ⟨δ₀, hδ₀, C₀, hC₀, hbound⟩ := isTemperate_iff_forall_nat.mp htemp
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀.1
    have hδ_Ioc : δ ∈ Set.Ioc 0 1 := ⟨hδ_pos, by dsimp only [δ]; linarith [hδ₀.2]⟩
    let η : ℝ := q ^ δ - 1
    have hη_pos : 0 < η := sub_pos.mpr (Real.one_lt_rpow hq_gt_one hδ_pos)
    let N₀ : ℕ := Nat.ceil (C₀ / η) + 1
    have hforce : ∀ n ≥ N₀, ∀ S : Finset (Fin n → F),
        q ^ ((1 - δ) * (n : ℝ)) ≤ (S.card : ℝ) → (solutionsRankGeFinset A S r).Nonempty := by
      intro n hn S hS
      have hC₀_lt : C₀ < q ^ (δ * (n : ℝ)) := by
        have hceil_lt : C₀ / η < (n : ℝ) := by
          have h1 : C₀ / η ≤ (Nat.ceil (C₀ / η) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (C₀ / η) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hmul_lt : C₀ < (n : ℝ) * η := (div_lt_iff₀ hη_pos).mp hceil_lt
        have hpow_ge : 1 + (n : ℝ) * η ≤ q ^ (δ * (n : ℝ)) := by
          calc
            1 + (n : ℝ) * η ≤ (1 + η) ^ n := one_add_nat_mul_le_pow hη_pos.le n
            _ = (q ^ δ) ^ n := by simp [η]
            _ = q ^ (δ * (n : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        linarith
      have hstrict : C₀ * q ^ ((1 - δ₀) * (n : ℝ)) < (S.card : ℝ) := by
        calc
          C₀ * q ^ ((1 - δ₀) * (n : ℝ))
              < q ^ (δ * (n : ℝ)) * q ^ ((1 - δ₀) * (n : ℝ)) :=
            mul_lt_mul_of_pos_right hC₀_lt (Real.rpow_pos_of_pos hq_pos _)
          _ = q ^ ((1 - δ) * (n : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; dsimp [δ]; ring
          _ ≤ (S.card : ℝ) := hS
      have hgen : HasGenericSolutionIn A S := by
        by_contra hno
        linarith [hbound n S hno]
      obtain ⟨x, hxS, hxg⟩ := hgen
      have hxr : affineRankTuple x = r :=
        (affineRankTuple_eq_sub_iff_isGenericSolution hbal hrank hxg.1).mpr hxg
      exact ⟨x, mem_solutionsRankGeFinset_iff.mpr ⟨hxS, hxg.1, hxr.symm.le⟩⟩
    let C : ℝ := ((r : ℝ) - 1 + 2 * δ) / δ
    have hC_pos : 0 < C := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      exact div_pos (by linarith) hδ_pos
    refine ⟨δ, hδ_pos, C, hC_pos, fun δ' hδ' ↦
      ⟨supersatConst q_nat r δ, supersatConst_card_pos F r δ, supersatThreshold N₀ δ δ',
        fun n hn S hS ↦ ?_⟩⟩
    have hge := card_solutionsRankGeFinset_ge_of_supersat hbal hr hδ_Ioc hforce hδ' hn hS
    have hexp_eq : (r : ℝ) * (n : ℝ) - supersatEps r δ δ' * (n : ℝ) =
        ((k : ℝ) - (m : ℝ) - C * δ') * (n : ℝ) := by
      dsimp only [C]
      rw [supersatEps_def, hr_cast]
      ring
    rw [hexp_eq] at hge
    exact ⟨hge, hge.trans (Nat.cast_le.mpr
      (Finset.card_le_card (solutionsRankGeFinset_subset_solutionsFinset A S r)))⟩

/-! ### 3. Five-Point Parabola Configuration and `2 × 5` Tame System over `ZMod 5` -/

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The five-point parabola configuration `t ↦ (t, t^2)` in `(ZMod 5)^2`. -/
def parabolaConfigZMod5 : Fin 5 → (Fin 2 → ZMod 5) :=
  fun t c ↦ if c.1 = 0 then (t.1 : ZMod 5) else (t.1 : ZMod 5) ^ 2

/-- Definitional expansion of `parabolaConfigZMod5`. -/
theorem parabolaConfigZMod5_def :
    parabolaConfigZMod5 =
      fun t c ↦ if c.1 = 0 then (t.1 : ZMod 5) else (t.1 : ZMod 5) ^ 2 := by rfl

/-- Coordinate evaluation of `parabolaConfigZMod5`. -/
@[simp, grind =]
theorem parabolaConfigZMod5_apply (t : Fin 5) (c : Fin 2) :
    parabolaConfigZMod5 t c = if c.1 = 0 then (t.1 : ZMod 5) else (t.1 : ZMod 5) ^ 2 := by rfl

/-- The `2 × 5` coefficient matrix over `ZMod 5` with rows `(1, 2, 3, 4, 0)` and
`(0, 1, 2, 3, 4)`, forming a row-balanced basis of `annBal parabolaConfigZMod5`. -/
def parabolaSystemZMod5 : Matrix (Fin 2) (Fin 5) (ZMod 5) :=
  Matrix.of fun i j ↦ if i.1 = 0 then (j.1 : ZMod 5) + 1 else (j.1 : ZMod 5)

/-- Definitional expansion of `parabolaSystemZMod5`. -/
theorem parabolaSystemZMod5_def :
    parabolaSystemZMod5 =
      Matrix.of fun i j ↦ if i.1 = 0 then (j.1 : ZMod 5) + 1 else (j.1 : ZMod 5) := by rfl

/-- Entrywise evaluation of `parabolaSystemZMod5`. -/
@[simp, grind =]
theorem parabolaSystemZMod5_apply (i : Fin 2) (j : Fin 5) :
    parabolaSystemZMod5 i j = if i.1 = 0 then (j.1 : ZMod 5) + 1 else (j.1 : ZMod 5) := by rfl

private lemma cast_fin5_zmod5_injective : Injective (fun x : Fin 5 ↦ (x.1 : ZMod 5)) := by decide

/-- The five points of `parabolaConfigZMod5` in `(ZMod 5)^2` are pairwise distinct. -/
theorem parabolaConfigZMod5_injective : Function.Injective parabolaConfigZMod5 := fun a b h ↦
  cast_fin5_zmod5_injective (by simpa using congr_fun h 0)

private lemma affineIndependent_parabola_comp {f : Fin 3 → Fin 5} (hf : Injective f) :
    AffineIndependent (ZMod 5) (parabolaConfigZMod5 ∘ f) := by
  rw [← linearIndependent_prod_one_iff_affineIndependent, Fintype.linearIndependent_iff]
  intro w hw
  let v : Fin 3 → ZMod 5 := fun t ↦ ((f t).1 : ZMod 5)
  have hv_inj : Injective v := cast_fin5_zmod5_injective.comp hf
  have hsnd : w 0 + w 1 + w 2 = 0 := by
    simpa [Fin.sum_univ_three, Prod.snd_sum] using congr_arg Prod.snd hw
  have hc0 : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    simpa [Fin.sum_univ_three, Prod.fst_sum, v] using congr_fun (congr_arg Prod.fst hw) 0
  have hc1 : w 0 * v 0 ^ 2 + w 1 * v 1 ^ 2 + w 2 * v 2 ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, Prod.fst_sum, v] using congr_fun (congr_arg Prod.fst hw) 1
  have h01 : v 0 - v 1 ≠ 0 := sub_ne_zero.mpr (hv_inj.ne (by decide))
  have h02 : v 0 - v 2 ≠ 0 := sub_ne_zero.mpr (hv_inj.ne (by decide))
  have h10 : v 1 - v 0 ≠ 0 := sub_ne_zero.mpr (hv_inj.ne (by decide))
  have h12 : v 1 - v 2 ≠ 0 := sub_ne_zero.mpr (hv_inj.ne (by decide))
  have h20 : v 2 - v 0 ≠ 0 := sub_ne_zero.mpr (hv_inj.ne (by decide))
  have h21 : v 2 - v 1 ≠ 0 := sub_ne_zero.mpr (hv_inj.ne (by decide))
  have hw0 : w 0 = 0 := by
    have hmul : w 0 * ((v 0 - v 1) * (v 0 - v 2)) = 0 := by
      linear_combination hc1 - (v 1 + v 2) * hc0 + v 1 * v 2 * hsnd
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero h01 h02)
  have hw1 : w 1 = 0 := by
    have hmul : w 1 * ((v 1 - v 0) * (v 1 - v 2)) = 0 := by
      linear_combination hc1 - (v 0 + v 2) * hc0 + v 0 * v 2 * hsnd
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero h10 h12)
  have hw2 : w 2 = 0 := by
    have hmul : w 2 * ((v 2 - v 0) * (v 2 - v 1)) = 0 := by
      linear_combination hc1 - (v 0 + v 1) * hc0 + v 0 * v 1 * hsnd
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero h20 h21)
  intro t
  fin_cases t <;> assumption

/-- The tuple affine rank of `parabolaConfigZMod5` in `(ZMod 5)^2` equals `3`. -/
@[simp]
theorem affineRankTuple_parabolaConfigZMod5 : affineRankTuple parabolaConfigZMod5 = 3 := by
  classical
  refine le_antisymm (affineRankTuple_le_dim_succ parabolaConfigZMod5) ?_
  let f : Fin 3 → Fin 5 := Fin.castLE (by decide)
  have hli : LinearIndependent (ZMod 5)
      (fun t : Fin 3 ↦ (parabolaConfigZMod5 (f t), (1 : ZMod 5))) :=
    (linearIndependent_prod_one_iff_affineIndependent _).mpr
      (affineIndependent_parabola_comp (Fin.castLE_injective _))
  have hspan_le :
      Submodule.span (ZMod 5)
          (Set.range fun t : Fin 3 ↦ (parabolaConfigZMod5 (f t), (1 : ZMod 5))) ≤
        Submodule.span (ZMod 5) ((fun v : Fin 2 → ZMod 5 ↦ (v, (1 : ZMod 5))) ''
          ((Finset.univ.image parabolaConfigZMod5 : Finset (Fin 2 → ZMod 5)) : Set _)) :=
    Submodule.span_le.mpr fun _ ⟨t, ht⟩ ↦ ht ▸ Submodule.subset_span
      ⟨parabolaConfigZMod5 (f t),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (f t))), rfl⟩
  rw [affineRankTuple_eq_affineRank_image, Finset.affineRank_def]
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Fintype.card_fin] at hcard
  exact hcard ▸ Submodule.finrank_mono hspan_le

/-- `parabolaSystemZMod5` is row-balanced over `ZMod 5`. -/
theorem isRowBalanced_parabolaSystemZMod5 : IsRowBalanced parabolaSystemZMod5 := by
  rw [isRowBalanced_iff]
  intro i
  fin_cases i <;> decide

/-- The rows of `parabolaSystemZMod5` form a basis of `annBal parabolaConfigZMod5`. -/
theorem isRowBasisOfAnnBal_parabolaSystemZMod5 :
    IsRowBasisOfAnnBal parabolaSystemZMod5 parabolaConfigZMod5 := by
  have hli : LinearIndependent (ZMod 5) parabolaSystemZMod5 := by
    change LinearIndependent (ZMod 5) parabolaSystemZMod5.row
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hg 0
    have h4 : g 1 * 4 = 0 := by
      have := congr_fun hg 4
      simpa [Fin.sum_univ_two, h0, mul_comm] using this
    have h1 : g 1 = 0 := (mul_eq_zero.mp h4).resolve_right (by decide)
    intro i
    fin_cases i <;> assumption
  have hsol : IsSolution parabolaSystemZMod5 parabolaConfigZMod5 := by
    rw [isSolution_iff]
    intro i
    ext c
    fin_cases i <;> fin_cases c <;> decide
  have hle : rowSpace parabolaSystemZMod5 ≤ annBal parabolaConfigZMod5 :=
    (rowSpace_le_annBal_iff_isSolution isRowBalanced_parabolaSystemZMod5).mpr hsol
  have hdim_row : Module.finrank (ZMod 5) (rowSpace parabolaSystemZMod5) = 2 := by
    rw [rowSpace_def, ← Set.finrank]
    simpa [Fintype.card_fin] using (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  have hdim_ann : Module.finrank (ZMod 5) (annBal parabolaConfigZMod5) = 2 := by
    have hrn := affineRankTuple_add_finrank_annBal parabolaConfigZMod5
    rw [affineRankTuple_parabolaConfigZMod5] at hrn
    omega
  exact isRowBasisOfAnnBal_iff.mpr
    ⟨hli, Submodule.eq_of_le_of_finrank_eq hle (hdim_row.trans hdim_ann.symm)⟩

/-- `parabolaSystemZMod5` has full row rank `2` over `ZMod 5`. -/
@[simp]
theorem rank_parabolaSystemZMod5 : parabolaSystemZMod5.rank = 2 :=
  isRowBasisOfAnnBal_parabolaSystemZMod5.rank_eq

/-- `rowSpace parabolaSystemZMod5` contains no two-variable equality vector `e_{j₁} - e_{j₂}`
for `j₁ ≠ j₂`. -/
theorem no_single_sub_single_mem_rowSpace_parabolaSystemZMod5 (j₁ j₂ : Fin 5) (hne : j₁ ≠ j₂) :
    Pi.single j₁ (1 : ZMod 5) - Pi.single j₂ 1 ∉ rowSpace parabolaSystemZMod5 := by
  rw [(isRowBasisOfAnnBal_iff.mp isRowBasisOfAnnBal_parabolaSystemZMod5).2, mem_annBal_iff]
  rintro ⟨hcomb, -⟩
  have heq : parabolaConfigZMod5 j₁ - parabolaConfigZMod5 j₂ = 0 := by
    simpa [sub_smul, Finset.sum_sub_distrib, Pi.single_apply] using hcomb
  exact hne (parabolaConfigZMod5_injective (sub_eq_zero.mp heq))

/-- For every `i : Fin 5`, the five-point parabola `Set.range parabolaConfigZMod5` is the union of
two affinely independent subsets `P₁, P₂ ⊆ (ZMod 5)^2` both containing `parabolaConfigZMod5 i`. -/
theorem parabolaConfigZMod5_union_affineIndependent (i : Fin 5) :
    ∃ P₁ P₂ : Set (Fin 2 → ZMod 5),
      P₁ ∪ P₂ = Set.range parabolaConfigZMod5 ∧
        parabolaConfigZMod5 i ∈ P₁ ∧ parabolaConfigZMod5 i ∈ P₂ ∧
        AffineIndependent (ZMod 5) ((↑) : P₁ → (Fin 2 → ZMod 5)) ∧
        AffineIndependent (ZMod 5) ((↑) : P₂ → (Fin 2 → ZMod 5)) := by
  let f₁ : Fin 3 → Fin 5 := fun t ↦ if t.1 = 0 then i else if t.1 = 1 then i + 1 else i + 2
  let f₂ : Fin 3 → Fin 5 := fun t ↦ if t.1 = 0 then i else if t.1 = 1 then i + 3 else i + 4
  have hf₁_inj : Injective f₁ := by revert i; decide
  have hf₂_inj : Injective f₂ := by revert i; decide
  have hcov_idx : ∀ j : Fin 5, (∃ t : Fin 3, f₁ t = j) ∨ (∃ t : Fin 3, f₂ t = j) := by
    revert i; decide
  let P₁ : Set (Fin 2 → ZMod 5) := Set.range (parabolaConfigZMod5 ∘ f₁)
  let P₂ : Set (Fin 2 → ZMod 5) := Set.range (parabolaConfigZMod5 ∘ f₂)
  have hunion : P₁ ∪ P₂ = Set.range parabolaConfigZMod5 := by
    ext v
    simp only [P₁, P₂, Set.mem_union, Set.mem_range, comp_apply]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨f₁ t, rfl⟩
      · exact ⟨f₂ t, rfl⟩
    · rcases hcov_idx j with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨t, ht ▸ hj⟩
      · exact Or.inr ⟨t, ht ▸ hj⟩
  let e₁ : Fin 3 ≃ P₁ := Equiv.ofInjective (parabolaConfigZMod5 ∘ f₁)
    (parabolaConfigZMod5_injective.comp hf₁_inj)
  let e₂ : Fin 3 ≃ P₂ := Equiv.ofInjective (parabolaConfigZMod5 ∘ f₂)
    (parabolaConfigZMod5_injective.comp hf₂_inj)
  have haff₁ : AffineIndependent (ZMod 5) ((↑) : P₁ → (Fin 2 → ZMod 5)) := by
    have h := (affineIndependent_parabola_comp hf₁_inj).comp_embedding e₁.symm.toEmbedding
    have hcoe :
        (parabolaConfigZMod5 ∘ f₁) ∘ e₁.symm.toEmbedding = ((↑) : P₁ → (Fin 2 → ZMod 5)) := by
      ext p c; exact congr_fun (congr_arg Subtype.val (e₁.apply_symm_apply p)) c
    rwa [hcoe] at h
  have haff₂ : AffineIndependent (ZMod 5) ((↑) : P₂ → (Fin 2 → ZMod 5)) := by
    have h := (affineIndependent_parabola_comp hf₂_inj).comp_embedding e₂.symm.toEmbedding
    have hcoe :
        (parabolaConfigZMod5 ∘ f₂) ∘ e₂.symm.toEmbedding = ((↑) : P₂ → (Fin 2 → ZMod 5)) := by
      ext p c; exact congr_fun (congr_arg Subtype.val (e₂.apply_symm_apply p)) c
    rwa [hcoe] at h
  exact ⟨P₁, P₂, hunion, ⟨0, rfl⟩, ⟨0, rfl⟩, haff₁, haff₂⟩

/-- Index-finset form of `parabolaConfigZMod5_union_affineIndependent`: for every `i : Fin 5`,
`Finset.univ` is the union of two index subsets `I₁, I₂` containing `i` on which
`parabolaConfigZMod5` is affinely independent. -/
theorem parabolaConfigZMod5_index_union_affineIndependent (i : Fin 5) :
    ∃ I₁ I₂ : Finset (Fin 5),
      i ∈ I₁ ∧ i ∈ I₂ ∧ I₁ ∪ I₂ = Finset.univ ∧
        AffineIndependent (ZMod 5) (fun j : I₁ ↦ parabolaConfigZMod5 j.1) ∧
        AffineIndependent (ZMod 5) (fun j : I₂ ↦ parabolaConfigZMod5 j.1) := by
  classical
  obtain ⟨P₁, P₂, hunion, hzi₁, hzi₂, haff₁, haff₂⟩ :=
    parabolaConfigZMod5_union_affineIndependent i
  let I₁ : Finset (Fin 5) := Finset.univ.filter fun j ↦ parabolaConfigZMod5 j ∈ P₁
  let I₂ : Finset (Fin 5) := Finset.univ.filter fun j ↦ parabolaConfigZMod5 j ∈ P₂
  have huniv : I₁ ∪ I₂ = Finset.univ := by
    ext j
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hj_mem : parabolaConfigZMod5 j ∈ P₁ ∪ P₂ := hunion.symm ▸ ⟨j, rfl⟩
    exact hj_mem
  let emb₁ : I₁ ↪ P₁ :=
    ⟨fun j ↦ ⟨parabolaConfigZMod5 j.1, (Finset.mem_filter.mp j.2).2⟩,
      fun _ _ h ↦ Subtype.ext (parabolaConfigZMod5_injective (congr_arg Subtype.val h))⟩
  let emb₂ : I₂ ↪ P₂ :=
    ⟨fun j ↦ ⟨parabolaConfigZMod5 j.1, (Finset.mem_filter.mp j.2).2⟩,
      fun _ _ h ↦ Subtype.ext (parabolaConfigZMod5_injective (congr_arg Subtype.val h))⟩
  exact ⟨I₁, I₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi₁⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi₂⟩, huniv,
    haff₁.comp_embedding emb₁, haff₂.comp_embedding emb₂⟩

/-- The `2 × 5` parabola annihilator matrix `parabolaSystemZMod5` over `ZMod 5` is tame. -/
theorem isTame_parabolaSystemZMod5 : IsTame parabolaSystemZMod5 :=
  isTame_of_isRowBasisOfAnnBal_of_set_union_affineIndependent
    parabolaConfigZMod5_injective
    isRowBasisOfAnnBal_parabolaSystemZMod5
    parabolaConfigZMod5_union_affineIndependent

end Papers.arxiv_2112_12620
