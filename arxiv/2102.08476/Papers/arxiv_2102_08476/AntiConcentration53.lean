module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.TalagrandCube
import Papers.arxiv_2102_08476.GramSubspace
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-Concentration of Inner Products on Large Boolean Rectangles (Section 5.3)

This module proves the two combinatorial ingredients for the Section 5.3 Gap-Hamming Distance
lower bound of McGregor, Tench, and Vu (arXiv:2102.08476):
* **Rectangle anti-concentration (`anticoncentration_rectangle`)**: for `d ≥ 100000` and any
  `A, B ⊆ {0, 1}^d` of density at least `exp (-d / 5000)`, at least a `1 / 20000` fraction of
  pairs `(x, y) ∈ A × B` satisfy `|⟨x, y⟩_{±1}| ≥ √d / 64`.
* **Central band mass (`bandSet_card_ge`)**: at least a `1 / 1000` fraction of pairs
  `(x, y) ∈ {0, 1}^d × {0, 1}^d` satisfy `|⟨x, y⟩_{±1}| ≤ √d / 128`.

## Main definitions

* `Papers.arxiv_2102_08476.bandSet`: NO-band `{p | |signDot p.1 p.2| ≤ √d / 128}`.
* `Papers.arxiv_2102_08476.farSet`: YES-region `{p | √d / 64 ≤ |signDot p.1 p.2|}`.

## Main results

* `Papers.arxiv_2102_08476.anticoncentration_rectangle`: rectangle anti-concentration bound.
* `Papers.arxiv_2102_08476.bandSet_card_ge`: central band cardinality lower bound.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset
open scoped RealInnerProductSpace

/-! ### Central Band and Far Region Definitions -/

section BandFarDefs

/-- Central NO-band `B_0 = {(x, y) | |⟨x, y⟩_{±1}| ≤ √d / 128}` for two-sided `GHD_d`. -/
@[expose] noncomputable def bandSet (d : ℕ) : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
  let := Classical.decPred fun p : (Fin d → Bool) × (Fin d → Bool) =>
    |(signDot p.1 p.2 : ℝ)| ≤ (1 / 128 : ℝ) * Real.sqrt d
  Finset.univ.filter fun p => |(signDot p.1 p.2 : ℝ)| ≤ (1 / 128 : ℝ) * Real.sqrt d

/-- Far YES-region `B_1 = {(x, y) | √d / 64 ≤ |⟨x, y⟩_{±1}|}` for two-sided `GHD_d`. -/
@[expose] noncomputable def farSet (d : ℕ) : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
  let := Classical.decPred fun p : (Fin d → Bool) × (Fin d → Bool) =>
    (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|
  Finset.univ.filter fun p => (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|

theorem mem_bandSet {d : ℕ} {p : (Fin d → Bool) × (Fin d → Bool)} :
    p ∈ bandSet d ↔ |(signDot p.1 p.2 : ℝ)| ≤ (1 / 128 : ℝ) * Real.sqrt d := by
  simp [bandSet]

theorem mem_farSet {d : ℕ} {p : (Fin d → Bool) × (Fin d → Bool)} :
    p ∈ farSet d ↔ (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)| := by
  simp [farSet]

end BandFarDefs

/-! ### Rectangle Anti-Concentration and Central Band Mass -/

section AntiConcentrationMain

/-- Step 3 helper: the fraction of `(d / 4)`-tuples `ys ∈ B^(d / 4)` failing the Gram–Schmidt
residual lower bound `(2 / 5) * √d` is at most `4 * (d / 4) * exp (-d / 500)`. -/
private theorem badTuple_prob_le {d : ℕ} (hd : 100000 ≤ d)
    (B : Finset (Fin d → Bool)) (hB_pos : 0 < B.card)
    (hB : Real.exp (-(d : ℝ) / 5000) ≤ (B.card : ℝ) / (2 : ℝ) ^ d) :
    let m : ℕ := d / 4
    let Bpow : Finset (Fin m → Fin d → Bool) := Fintype.piFinset fun _ : Fin m => B
    let goodTuple (ys : Fin m → Fin d → Bool) : Prop :=
      ∀ t : Fin m, (2 / 5 : ℝ) * Real.sqrt d ≤
        ‖signVec (ys t) - (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖
    ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ) / (Bpow.card : ℝ) ≤
      4 * (m : ℝ) * Real.exp (-(d : ℝ) / 500) := by
  classical
  intro m Bpow goodTuple
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : 25000 ≤ m := by omega
  have hm_le : 4 * m ≤ d := Nat.mul_div_le d 4
  have hBpow_card : (Bpow.card : ℝ) = (B.card : ℝ) ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hBpow_pos : (0 : ℝ) < (Bpow.card : ℝ) := by rw [hBpow_card]; positivity
  have hsub_u : Bpow.filter (fun ys => ¬goodTuple ys) ⊆
      Finset.univ.biUnion fun t : Fin m =>
        Bpow.filter fun ys =>
          ‖signVec (ys t) -
            (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖ <
            (2 / 5 : ℝ) * Real.sqrt d := by
    intro ys hys
    obtain ⟨hBys, hnot⟩ := mem_filter.mp hys
    simp only [goodTuple, not_forall, not_le] at hnot
    obtain ⟨t, ht⟩ := hnot
    exact mem_biUnion.mpr ⟨t, mem_univ t, mem_filter.mpr ⟨hBys, ht⟩⟩
  have hper_t (t : Fin m) :
      ((Bpow.filter fun ys =>
          ‖signVec (ys t) -
            (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖ <
            (2 / 5 : ℝ) * Real.sqrt d).card : ℝ) ≤
        4 * Real.exp (-(d : ℝ) / 500) * (Bpow.card : ℝ) := by
    let Rest := Fintype.piFinset fun _ : {s : Fin m // s ≠ t} => B
    let unsplit (p : (Fin d → Bool) × ({s : Fin m // s ≠ t} → Fin d → Bool)) :
        Fin m → Fin d → Bool :=
      fun s => if h : s = t then p.1 else p.2 ⟨s, h⟩
    let spanOf (r : {s : Fin m // s ≠ t} → Fin d → Bool) :
        Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ {v | ∃ s : Fin m, ∃ hs : s.val < t.val,
        signVec (r ⟨s, Fin.ne_of_lt hs⟩) = v}
    have hspan_eq (ys : Fin m → Fin d → Bool) :
        prevSpan (fun s => signVec (ys s)) t = spanOf (fun s => ys s.1) := by
      rw [prevSpan_eq_span_range]
      unfold spanOf
      congr 1; ext v; simp [Set.mem_range]
    have hW_bound (r : {s : Fin m // s ≠ t} → Fin d → Bool) :
        ((B.filter fun y =>
            ‖signVec y - (spanOf r).starProjection (signVec y)‖ <
              (2 / 5 : ℝ) * Real.sqrt d).card : ℝ) ≤
          4 * Real.exp (-(d : ℝ) / 500) * (B.card : ℝ) := by
      let W := (spanOf r)ᗮ
      have hV_le : Module.finrank ℝ (spanOf r) ≤ m := by
        let f : {s : Fin m // s.val < t.val} → EuclideanSpace ℝ (Fin d) :=
          fun s => signVec (r ⟨s.1, Fin.ne_of_lt s.2⟩)
        have hfin : spanOf r = LinearMap.range (Fintype.linearCombination ℝ f) := by
          rw [Fintype.range_linearCombination]
          unfold spanOf; congr 1; ext v; simp [f]
        rw [hfin]
        calc Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ f))
            ≤ Module.finrank ℝ ({s : Fin m // s.val < t.val} → ℝ) :=
              LinearMap.finrank_range_le _
          _ = Fintype.card {s : Fin m // s.val < t.val} := Module.finrank_pi ℝ
          _ ≤ m := by
              rw [Fintype.card_subtype]
              exact (Finset.card_filter_le _ _).trans_eq (by simp)
      have hW_add : Module.finrank ℝ (spanOf r) + Module.finrank ℝ W = d := by
        have := Submodule.finrank_add_finrank_orthogonal (spanOf r)
        simpa [finrank_euclideanSpace_fin] using this
      have hW_ge : 3 * d / 4 ≤ Module.finrank ℝ W := by omega
      have hW_5000 : 5000 ≤ Module.finrank ℝ W := by omega
      have htalW := prob_proj_norm_le_half_sqrt_dim W hW_5000
      have hsqrt_le : (2 / 5 : ℝ) * Real.sqrt d ≤ Real.sqrt (Module.finrank ℝ W) / 2 := by
        have hsq : ((2 / 5 : ℝ) * Real.sqrt d) ^ 2 ≤
            (Real.sqrt (Module.finrank ℝ W) / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hd_pos.le, div_pow (Real.sqrt _),
            Real.sq_sqrt (Nat.cast_nonneg _)]
          have hW_R : (3 * (d : ℝ) - 3) / 4 ≤ (Module.finrank ℝ W : ℝ) := by
            have : 3 * d ≤ 4 * (3 * d / 4) + 3 := by omega
            have h1 : (3 * d : ℝ) ≤ 4 * ((3 * d / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
            have h2 : ((3 * d / 4 : ℕ) : ℝ) ≤ (Module.finrank ℝ W : ℝ) := Nat.cast_le.mpr hW_ge
            linarith
          have hdR : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
          linarith
        nlinarith [Real.sqrt_nonneg d, Real.sqrt_nonneg (Module.finrank ℝ W)]
      have hsub : (B.filter fun y =>
            ‖signVec y - (spanOf r).starProjection (signVec y)‖ < (2 / 5 : ℝ) * Real.sqrt d) ⊆
          Finset.univ.filter fun y : Fin d → Bool =>
            ‖W.starProjection (signVec y)‖ ≤ Real.sqrt (Module.finrank ℝ W) / 2 := by
        intro y hy
        have hlt := (mem_filter.mp hy).2
        have horth_eq : signVec y - (spanOf r).starProjection (signVec y) =
            W.starProjection (signVec y) :=
          (Submodule.starProjection_orthogonal_val (K := spanOf r) (signVec y)).symm
        rw [horth_eq] at hlt
        exact mem_filter.mpr ⟨mem_univ _, hlt.le.trans hsqrt_le⟩
      have hcard_le : ((B.filter fun y =>
            ‖signVec y - (spanOf r).starProjection (signVec y)‖ <
              (2 / 5 : ℝ) * Real.sqrt d).card : ℝ) ≤
          4 * Real.exp (-(Module.finrank ℝ W : ℝ) / 256) * (2 : ℝ) ^ d := by
        have h1 := (div_le_iff₀ (by positivity)).mp htalW
        have h2 : ((B.filter fun y =>
              ‖signVec y - (spanOf r).starProjection (signVec y)‖ <
                (2 / 5 : ℝ) * Real.sqrt d).card : ℝ) ≤
            ((Finset.univ.filter fun y : Fin d → Bool =>
              ‖W.starProjection (signVec y)‖ ≤ Real.sqrt (Module.finrank ℝ W) / 2).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        exact h2.trans h1
      have hB_inv : (2 : ℝ) ^ d ≤ Real.exp ((d : ℝ) / 5000) * (B.card : ℝ) := by
        have h1 := (le_div_iff₀ (by positivity)).mp hB
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((d : ℝ) / 5000)).le
        rw [← mul_assoc, ← Real.exp_add, show (d : ℝ) / 5000 + -(d : ℝ) / 5000 = 0 by ring,
          Real.exp_zero, one_mul] at h2
        exact h2
      have hexp_le : Real.exp (-(Module.finrank ℝ W : ℝ) / 256) * Real.exp ((d : ℝ) / 5000) ≤
          Real.exp (-(d : ℝ) / 500) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hW_R : (3 * (d : ℝ) - 3) / 4 ≤ (Module.finrank ℝ W : ℝ) := by
          have : 3 * d ≤ 4 * (3 * d / 4) + 3 := by omega
          have h1 : (3 * d : ℝ) ≤ 4 * ((3 * d / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
          have h2 : ((3 * d / 4 : ℕ) : ℝ) ≤ (Module.finrank ℝ W : ℝ) := Nat.cast_le.mpr hW_ge
          linarith
        have hdR : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
        linarith
      calc ((B.filter fun y =>
              ‖signVec y - (spanOf r).starProjection (signVec y)‖ <
                (2 / 5 : ℝ) * Real.sqrt d).card : ℝ)
          ≤ 4 * Real.exp (-(Module.finrank ℝ W : ℝ) / 256) *
              (Real.exp ((d : ℝ) / 5000) * (B.card : ℝ)) :=
            hcard_le.trans (mul_le_mul_of_nonneg_left hB_inv (by positivity))
        _ = 4 * (Real.exp (-(Module.finrank ℝ W : ℝ) / 256) * Real.exp ((d : ℝ) / 5000)) *
              (B.card : ℝ) := by ring
        _ ≤ 4 * Real.exp (-(d : ℝ) / 500) * (B.card : ℝ) := by gcongr
    have hcard_eq : (Bpow.filter fun ys =>
          ‖signVec (ys t) -
            (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖ <
            (2 / 5 : ℝ) * Real.sqrt d).card =
        ∑ r ∈ Rest, (B.filter fun y =>
          ‖signVec y - (spanOf r).starProjection (signVec y)‖ <
            (2 / 5 : ℝ) * Real.sqrt d).card := by
      have hbij : (Bpow.filter fun ys =>
            ‖signVec (ys t) -
              (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖ <
              (2 / 5 : ℝ) * Real.sqrt d).card =
          ((Rest ×ˢ B).filter fun p =>
            ‖signVec p.2 - (spanOf p.1).starProjection (signVec p.2)‖ <
              (2 / 5 : ℝ) * Real.sqrt d).card := by
        refine Finset.card_bij (fun ys _ => (fun s => ys s.1, ys t)) ?_ ?_ ?_
        · intro ys hys
          obtain ⟨hBys, hlt⟩ := mem_filter.mp hys
          rw [hspan_eq ys] at hlt
          refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, Fintype.mem_piFinset.mp hBys t⟩, hlt⟩
          exact Fintype.mem_piFinset.mpr fun s => Fintype.mem_piFinset.mp hBys s.1
        · intro ys1 _ ys2 _ hEq
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          funext s
          by_cases hst : s = t
          · subst hst; exact h2
          · exact congrFun h1 ⟨s, hst⟩
        · intro ⟨r, y⟩ hp
          obtain ⟨hRB, hlt⟩ := mem_filter.mp hp
          obtain ⟨hr, hy⟩ := mem_product.mp hRB
          refine ⟨unsplit (y, r), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · exact Fintype.mem_piFinset.mpr fun s => by
              dsimp only [unsplit]
              split_ifs with hst
              · exact hy
              · exact Fintype.mem_piFinset.mp hr ⟨s, hst⟩
          · have hr' : (fun s : {s : Fin m // s ≠ t} => unsplit (y, r) s.1) = r := by
              funext s; simp [unsplit, s.2]
            have hy' : unsplit (y, r) t = y := by simp [unsplit]
            rw [hspan_eq, hr', hy']
            exact hlt
          · exact Prod.ext (funext fun s => by simp [unsplit, s.2]) (by simp [unsplit])
      rw [hbij, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
    have hRest_card : (Rest.card : ℝ) * (B.card : ℝ) = (Bpow.card : ℝ) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin, Nat.cast_pow, hBpow_card]
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [hcard_eq, Nat.cast_sum]
    calc ∑ r ∈ Rest, ((B.filter fun y =>
            ‖signVec y - (spanOf r).starProjection (signVec y)‖ <
              (2 / 5 : ℝ) * Real.sqrt d).card : ℝ)
        ≤ ∑ _r ∈ Rest, (4 * Real.exp (-(d : ℝ) / 500) * (B.card : ℝ)) :=
          Finset.sum_le_sum fun r _ => hW_bound r
      _ = 4 * Real.exp (-(d : ℝ) / 500) * ((Rest.card : ℝ) * (B.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 4 * Real.exp (-(d : ℝ) / 500) * (Bpow.card : ℝ) := by rw [hRest_card]
  rw [div_le_iff₀ hBpow_pos]
  calc ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ)
      ≤ ((Finset.univ.biUnion fun t : Fin m =>
          Bpow.filter fun ys =>
            ‖signVec (ys t) -
              (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖ <
              (2 / 5 : ℝ) * Real.sqrt d).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_u)
    _ ≤ ∑ t : Fin m, ((Bpow.filter fun ys =>
          ‖signVec (ys t) -
            (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖ <
            (2 / 5 : ℝ) * Real.sqrt d).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin m, (4 * Real.exp (-(d : ℝ) / 500) * (Bpow.card : ℝ)) :=
        Finset.sum_le_sum fun t _ => hper_t t
    _ = 4 * (m : ℝ) * Real.exp (-(d : ℝ) / 500) * (Bpow.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring

/-- Helper for `anticoncentration_rectangle`: under the contradiction hypothesis, there exists a
well-conditioned `(d / 4)`-tuple `ys ∈ B^(d / 4)` whose jointly small-inner-product set in `A`
still has relative density at least `(1 / 4) * exp (-d / 20000)`. -/
private theorem exists_goodTuple_large_Astar {d : ℕ} (hd : 100000 ≤ d)
    (A B : Finset (Fin d → Bool))
    (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hB : Real.exp (-(d : ℝ) / 5000) ≤ (B.card : ℝ) / (2 : ℝ) ^ d)
    (hlt : (((A ×ˢ B).filter fun p =>
      (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) <
      (1 / 20000 : ℝ) * (A.card : ℝ) * (B.card : ℝ)) :
    ∃ ys : Fin (d / 4) → Fin d → Bool,
      (∀ t : Fin (d / 4),
        (2 / 5 : ℝ) * Real.sqrt d ≤
          ‖signVec (ys t) -
            (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖) ∧
      (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) ≤
        ((A.filter fun x => ∀ t : Fin (d / 4),
          |(signDot x (ys t) : ℝ)| < (1 / 64 : ℝ) * Real.sqrt d).card : ℝ) / (A.card : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℕ := d / 4
  have hm_ge : 25000 ≤ m := by omega
  have hm_le : 4 * m ≤ d := Nat.mul_div_le d 4
  let δ : ℝ := 1 / 20000
  let goodPair (x y : Fin d → Bool) : Prop :=
    |(signDot x y : ℝ)| < (1 / 64 : ℝ) * Real.sqrt d
  -- Step 1: By Markov, at least half of `x ∈ A` have ≥ `(1 - 2 δ)` fraction of `y ∈ B` good.
  let degA (x : Fin d → Bool) : ℝ :=
    ((B.filter fun y => goodPair x y).card : ℝ) / (B.card : ℝ)
  have hdeg_avg : (1 - δ) * (A.card : ℝ) < ∑ x ∈ A, degA x := by
    have hpart : ((A ×ˢ B).filter fun p => goodPair p.1 p.2).card +
        ((A ×ˢ B).filter fun p => (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card =
        A.card * B.card := by
      have hu : ((A ×ˢ B).filter fun p => goodPair p.1 p.2) ∪
          ((A ×ˢ B).filter fun p => (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|) =
          A ×ˢ B := by
        ext p; simp only [mem_union, mem_filter, goodPair]
        exact ⟨fun h => h.elim And.left And.left, fun h => by
          rcases lt_or_ge |(signDot p.1 p.2 : ℝ)| ((1 / 64 : ℝ) * Real.sqrt d) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩⟩
      have hdisj : Disjoint ((A ×ˢ B).filter fun p => goodPair p.1 p.2)
          ((A ×ˢ B).filter fun p => (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (mem_filter.mp h1).2.not_ge (mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_product]
    have hsum_eq : ∑ x ∈ A, degA x =
        (((A ×ˢ B).filter fun p => goodPair p.1 p.2).card : ℝ) / (B.card : ℝ) := by
      simp only [degA, ← Finset.sum_div]
      congr 1
      have hfib : ((A ×ˢ B).filter fun p => goodPair p.1 p.2).card =
          ∑ x ∈ A, (B.filter fun y => goodPair x y).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      exact_mod_cast hfib.symm
    rw [hsum_eq, lt_div_iff₀ (Nat.cast_pos.mpr hB_pos)]
    have hpartR : (((A ×ˢ B).filter fun p => goodPair p.1 p.2).card : ℝ) +
        (((A ×ˢ B).filter fun p => (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card :
          ℝ) = (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hpart
    dsimp only [δ]
    linarith
  let A1 : Finset (Fin d → Bool) := A.filter fun x => 1 - 2 * δ ≤ degA x
  have hA1_card : (A.card : ℝ) / 2 ≤ (A1.card : ℝ) := by
    have h1 : ∑ x ∈ A, (1 - degA x) < δ * (A.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have h2 : 2 * δ * ((A \ A1).card : ℝ) ≤ ∑ x ∈ A, (1 - degA x) := by
      calc 2 * δ * ((A \ A1).card : ℝ)
          = ∑ _x ∈ A \ A1, 2 * δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A \ A1, (1 - degA x) := Finset.sum_le_sum fun x hx => by
            have hnot : x ∉ A1 := (mem_sdiff.mp hx).2
            have hmem : x ∈ A := (mem_sdiff.mp hx).1
            simp only [A1, mem_filter, hmem, true_and, not_le] at hnot
            linarith
        _ ≤ ∑ x ∈ A, (1 - degA x) := Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
            fun x _ _ => by
              have : degA x ≤ 1 := by
                dsimp only [degA]
                rw [div_le_one (Nat.cast_pos.mpr hB_pos)]
                exact_mod_cast Finset.card_filter_le B _
              linarith
    have hcard_sdiff : (A1.card : ℝ) + ((A \ A1).card : ℝ) = (A.card : ℝ) := by
      have hsub : A1 ⊆ A := filter_subset _ _
      have h1 : A1.card + (A \ A1).card = A.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hsub
      exact_mod_cast h1
    dsimp only [δ] at h1 h2
    linarith
  -- Step 2: Average over `m`-tuples `ys ∈ B^m` (`Fintype.piFinset fun _ : Fin m => B`).
  let Bpow : Finset (Fin m → Fin d → Bool) := Fintype.piFinset fun _ : Fin m => B
  have hBpow_card : (Bpow.card : ℝ) = (B.card : ℝ) ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hBpow_pos : (0 : ℝ) < (Bpow.card : ℝ) := by rw [hBpow_card]; positivity
  let Astar (ys : Fin m → Fin d → Bool) : Finset (Fin d → Bool) :=
    A.filter fun x => ∀ t : Fin m, goodPair x (ys t)
  have hExp_Astar : (1 / 2 : ℝ) * (1 - 2 * δ) ^ m ≤
      (∑ ys ∈ Bpow, ((Astar ys).card : ℝ) / (A.card : ℝ)) / (Bpow.card : ℝ) := by
    have hswap : ∑ ys ∈ Bpow, ((Astar ys).card : ℝ) =
        ∑ x ∈ A, ((B.filter fun y => goodPair x y).card : ℝ) ^ m := by
      have hnat : ∑ ys ∈ Bpow, (Astar ys).card =
          ∑ x ∈ A, (B.filter fun y => goodPair x y).card ^ m := by
        conv_lhs => arg 2; ext ys; dsimp only [Astar]; rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hfeq : (Bpow.filter fun ys => ∀ t : Fin m, goodPair x (ys t)) =
            Fintype.piFinset fun _ : Fin m => B.filter fun y => goodPair x y := by
          ext ys
          simp only [Bpow, mem_filter, Fintype.mem_piFinset]
          exact ⟨fun ⟨h1, h2⟩ t => ⟨h1 t, h2 t⟩, fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩
        rw [← Finset.card_filter, hfeq, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    rw [← Finset.sum_div, hswap, div_div, mul_comm (A.card : ℝ), ← div_div, Finset.sum_div]
    have hpt (x : Fin d → Bool) :
        ((B.filter fun y => goodPair x y).card : ℝ) ^ m / (Bpow.card : ℝ) = (degA x) ^ m := by
      dsimp only [degA]
      rw [hBpow_card, div_pow]
    simp_rw [hpt]
    calc (1 / 2 : ℝ) * (1 - 2 * δ) ^ m
        = ((A.card : ℝ) / 2 * (1 - 2 * δ) ^ m) / (A.card : ℝ) := by
          field_simp [(Nat.cast_pos.mpr hA_pos).ne']
      _ ≤ ((A1.card : ℝ) * (1 - 2 * δ) ^ m) / (A.card : ℝ) := by
          gcongr
      _ = (∑ _x ∈ A1, (1 - 2 * δ) ^ m) / (A.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ x ∈ A1, (degA x) ^ m) / (A.card : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (by positivity)
          exact pow_le_pow_left₀ (by dsimp only [δ]; norm_num) (mem_filter.mp hx).2 m
      _ ≤ (∑ x ∈ A, (degA x) ^ m) / (A.card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => pow_nonneg (by dsimp only [degA]; positivity) m) (by positivity)
  -- Step 3: Bound the probability of bad Gram–Schmidt step on `ys ∈ Bpow`
  let goodTuple (ys : Fin m → Fin d → Bool) : Prop :=
    ∀ t : Fin m, (2 / 5 : ℝ) * Real.sqrt d ≤
      ‖signVec (ys t) - (prevSpan (fun s => signVec (ys s)) t).starProjection (signVec (ys t))‖
  have hbad_prob : ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ) / (Bpow.card : ℝ) ≤
      4 * (m : ℝ) * Real.exp (-(d : ℝ) / 500) := badTuple_prob_le hd B hB_pos hB
  -- Step 4: Existence of a good tuple `ys ∈ Bpow` with large `Astar ys`
  have h1m2d : Real.exp (-(d : ℝ) / 20000) ≤ (1 - 2 * δ) ^ m := by
    have hstep : Real.exp (-(1 / 5000 : ℝ)) ≤ 1 - 2 * δ := by
      have h1 : 1 / (1 - 2 * δ) ≤ Real.exp (1 / 5000 : ℝ) := by
        have h2 : (1 : ℝ) / (1 - 2 * δ) ≤ 1 + 1 / 5000 := by dsimp only [δ]; norm_num
        exact h2.trans (by linarith [Real.add_one_le_exp (1 / 5000 : ℝ)])
      have hpos : (0 : ℝ) < 1 / (1 - 2 * δ) := by dsimp only [δ]; norm_num
      calc Real.exp (-(1 / 5000 : ℝ)) = (Real.exp (1 / 5000 : ℝ))⁻¹ := Real.exp_neg _
        _ ≤ (1 / (1 - 2 * δ))⁻¹ := inv_anti₀ hpos h1
        _ = 1 - 2 * δ := by rw [one_div, inv_inv]
    calc Real.exp (-(d : ℝ) / 20000)
        ≤ Real.exp (-(m : ℝ) / 5000) := by
          refine Real.exp_le_exp.mpr ?_
          have : (4 * m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_le
          linarith
      _ = (Real.exp (-(1 / 5000 : ℝ))) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 2 * δ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hstep m
  have hbad_small : 4 * (m : ℝ) * Real.exp (-(d : ℝ) / 500) ≤
      (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) := by
    have hmul : 16 * (m : ℝ) ≤ Real.exp (39 * (d : ℝ) / 20000) := by
      have hm_le_d : (m : ℝ) ≤ (d : ℝ) / 4 := by
        have : (4 * m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm_le
        linarith
      have hcub := cube_div_six_le_exp (x := 39 * (d : ℝ) / 20000) (by positivity)
      have hdR : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      have hlin : (195 : ℝ) ≤ 39 * (d : ℝ) / 20000 := by linarith
      have hsq : (195 : ℝ) ^ 2 ≤ (39 * (d : ℝ) / 20000) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hlin 2
      have h1 : 4 * (d : ℝ) ≤ (39 * (d : ℝ) / 20000) ^ 3 / 6 := by
        have hcube_eq : (39 * (d : ℝ) / 20000) ^ 3 =
            (39 * (d : ℝ) / 20000) * (39 * (d : ℝ) / 20000) ^ 2 := by ring
        rw [hcube_eq]
        nlinarith
      linarith
    have hdiv := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(d : ℝ) / 500)).le
    rw [← Real.exp_add,
      show 39 * (d : ℝ) / 20000 + -(d : ℝ) / 500 = -(d : ℝ) / 20000 by ring] at hdiv
    linarith
  have hex_good : ∃ ys ∈ Bpow, goodTuple ys ∧
      (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) ≤ ((Astar ys).card : ℝ) / (A.card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hsum_lt : ∑ ys ∈ Bpow, ((Astar ys).card : ℝ) / (A.card : ℝ) <
        ((1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000)) * (Bpow.card : ℝ) +
          ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ) := by
      have hpt (ys : Fin m → Fin d → Bool) (hys : ys ∈ Bpow) :
          ((Astar ys).card : ℝ) / (A.card : ℝ) ≤
            (if goodTuple ys then (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) else 0) +
            (if ¬goodTuple ys then (1 : ℝ) else 0) := by
        by_cases hg : goodTuple ys
        · simp only [hg, ite_true, not_true_eq_false, ite_false, add_zero]
          exact (hnone ys hys hg).le
        · simp only [hg, ite_false, not_false_eq_true, ite_true, zero_add]
          rw [div_le_one (Nat.cast_pos.mpr hA_pos)]
          exact_mod_cast Finset.card_filter_le A _
      have h1 : (∑ ys ∈ Bpow, if goodTuple ys then
            (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) else 0) ≤
          ((1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000)) * (Bpow.card : ℝ) := by
        calc ∑ ys ∈ Bpow, (if goodTuple ys then (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) else 0)
            ≤ ∑ _ys ∈ Bpow, (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) :=
              Finset.sum_le_sum fun ys _ => by
                split_ifs
                · exact le_rfl
                · positivity
          _ = ((1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000)) * (Bpow.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 : (∑ ys ∈ Bpow, if ¬goodTuple ys then (1 : ℝ) else 0) =
          ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ) := by
        rw [Finset.sum_boole]
      have hne_good : ∃ ys ∈ Bpow, goodTuple ys := by
        by_contra hall; push Not at hall
        have hf : Bpow.filter (fun ys => ¬goodTuple ys) = Bpow :=
          Finset.filter_true_of_mem hall
        rw [hf, div_self hBpow_pos.ne'] at hbad_prob
        have hexp_le : (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) ≤ 1 / 4 := by
          have : Real.exp (-(d : ℝ) / 20000) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        linarith
      obtain ⟨ys0, hys0, hg0⟩ := hne_good
      have hlt0 : ((Astar ys0).card : ℝ) / (A.card : ℝ) <
          (if goodTuple ys0 then (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) else 0) +
          (if ¬goodTuple ys0 then (1 : ℝ) else 0) := by
        simp only [hg0, ite_true, not_true_eq_false, ite_false, add_zero]
        exact hnone ys0 hys0 hg0
      have hlt_sum : ∑ ys ∈ Bpow, ((Astar ys).card : ℝ) / (A.card : ℝ) <
          ∑ ys ∈ Bpow, ((if goodTuple ys then (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) else 0) +
            (if ¬goodTuple ys then (1 : ℝ) else 0)) :=
        Finset.sum_lt_sum hpt ⟨ys0, hys0, hlt0⟩
      rw [Finset.sum_add_distrib, h2] at hlt_sum
      linarith
    have hdiv := (div_lt_iff₀ hBpow_pos).mpr (by
      calc ∑ ys ∈ Bpow, ((Astar ys).card : ℝ) / (A.card : ℝ)
          < ((1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000)) * (Bpow.card : ℝ) +
              ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ) := hsum_lt
        _ = ((1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000) +
              ((Bpow.filter fun ys => ¬goodTuple ys).card : ℝ) / (Bpow.card : ℝ)) *
              (Bpow.card : ℝ) := by field_simp [hBpow_pos.ne'])
    linarith
  obtain ⟨ys, _, hgood_ys, hAstar_lb⟩ := hex_good
  exact ⟨ys, hgood_ys, hAstar_lb⟩

/-- **Anti-Concentration on Large Boolean Rectangles** (Sherstov 2012): for `d ≥ 100000` and any
`A, B ⊆ {0, 1}^d` with densities `(A.card : ℝ) / 2 ^ d ≥ exp (-d / 5000)` and
`(B.card : ℝ) / 2 ^ d ≥ exp (-d / 5000)`, at least a `1 / 20000` fraction of pairs
`(x, y) ∈ A × B` satisfy `|signDot x y| ≥ √d / 64`. -/
theorem anticoncentration_rectangle {d : ℕ} (hd : 100000 ≤ d)
    (A B : Finset (Fin d → Bool))
    (hA : Real.exp (-(d : ℝ) / 5000) ≤ (A.card : ℝ) / (2 : ℝ) ^ d)
    (hB : Real.exp (-(d : ℝ) / 5000) ≤ (B.card : ℝ) / (2 : ℝ) ^ d) :
    (1 / 20000 : ℝ) * (A.card : ℝ) * (B.card : ℝ) ≤
      (((A ×ˢ B).filter fun p =>
        (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < A.card := by
    by_contra h0; push Not at h0
    have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero h0
    rw [hA0, Nat.cast_zero, zero_div] at hA
    exact (Real.exp_pos _).not_ge hA
  have hB_pos : 0 < B.card := by
    by_contra h0; push Not at h0
    have hB0 : B.card = 0 := Nat.eq_zero_of_le_zero h0
    rw [hB0, Nat.cast_zero, zero_div] at hB
    exact (Real.exp_pos _).not_ge hB
  by_contra hlt; push Not at hlt
  let m : ℕ := d / 4
  have hm_ge : 25000 ≤ m := by omega
  obtain ⟨ys, hgood_ys, hAstar_lb⟩ := exists_goodTuple_large_Astar hd A B hA_pos hB_pos hB hlt
  let Astar : Finset (Fin d → Bool) :=
    A.filter fun x => ∀ t : Fin m, |(signDot x (ys t) : ℝ)| < (1 / 64 : ℝ) * Real.sqrt d
  obtain ⟨V, hV_rank, hV_proj⟩ := exists_large_singular_subspace (by omega : 2 ≤ m)
    (by omega : 1 ≤ d) (fun t => signVec (ys t)) (fun t => norm_sq_signVec (ys t)) hgood_ys
  let r := Module.finrank ℝ V
  have hr_5000 : 5000 ≤ r := by omega
  have htalV := prob_proj_norm_le_half_sqrt_dim V hr_5000
  have hAstar_sub : Astar ⊆ Finset.univ.filter fun x : Fin d → Bool =>
      ‖V.starProjection (signVec x)‖ ≤ Real.sqrt r / 2 := by
    intro x hx
    have hgood_all := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h1 := hV_proj (signVec x)
    have hsum_le : ∑ t : Fin m, ⟪signVec (ys t), signVec x⟫ ^ 2 ≤
        (m : ℝ) * ((1 / 64 : ℝ) * Real.sqrt d) ^ 2 := by
      calc ∑ t : Fin m, ⟪signVec (ys t), signVec x⟫ ^ 2
          ≤ ∑ _t : Fin m, ((1 / 64 : ℝ) * Real.sqrt d) ^ 2 := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [inner_signVec, signDot_comm, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hgood_all t).le 2
        _ = (m : ℝ) * ((1 / 64 : ℝ) * Real.sqrt d) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hm_le_2r : (m : ℝ) ≤ 2 * (r : ℝ) + 1 := by
      have h2 : m / 2 ≤ r := hV_rank
      exact_mod_cast (by omega : m ≤ 2 * r + 1)
    have hsq_le : ‖V.starProjection (signVec x)‖ ^ 2 ≤ (Real.sqrt r / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      have h2 : ((d : ℝ) / 256) * ‖V.starProjection (signVec x)‖ ^ 2 ≤
          (m : ℝ) * ((d : ℝ) / 4096) := by
        have h3 : ((1 / 64 : ℝ) * Real.sqrt d) ^ 2 = (d : ℝ) / 4096 := by
          rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
        rw [h3] at hsum_le
        exact h1.trans hsum_le
      have h4 : ‖V.starProjection (signVec x)‖ ^ 2 ≤ (m : ℝ) / 16 := by
        have hdiv := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 256 / (d : ℝ))
        have hl : (256 / (d : ℝ)) * (((d : ℝ) / 256) * ‖V.starProjection (signVec x)‖ ^ 2) =
            ‖V.starProjection (signVec x)‖ ^ 2 := by field_simp [hd_pos.ne']
        have hr : (256 / (d : ℝ)) * ((m : ℝ) * ((d : ℝ) / 4096)) = (m : ℝ) / 16 := by
          field_simp [hd_pos.ne']; ring
        linarith
      have hrR : (5000 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr_5000
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hAstar_ub : (Astar.card : ℝ) / (2 : ℝ) ^ d ≤ 4 * Real.exp (-(r : ℝ) / 256) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hAstar_sub))
      (by positivity)).trans htalV
  have hAstar_dens : (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 4000) ≤
      (Astar.card : ℝ) / (2 : ℝ) ^ d := by
    have hmul : ((1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 20000)) * Real.exp (-(d : ℝ) / 5000) ≤
        ((Astar.card : ℝ) / (A.card : ℝ)) * ((A.card : ℝ) / (2 : ℝ) ^ d) :=
      mul_le_mul hAstar_lb hA (Real.exp_pos _).le (by positivity)
    rw [div_mul_div_cancel₀ (Nat.cast_pos.mpr hA_pos).ne', mul_assoc, ← Real.exp_add,
      show -(d : ℝ) / 20000 + -(d : ℝ) / 5000 = -(d : ℝ) / 4000 by ring] at hmul
    exact hmul
  have hcontra : 4 * Real.exp (-(r : ℝ) / 256) < (1 / 4 : ℝ) * Real.exp (-(d : ℝ) / 4000) := by
    have hr_ge : (d : ℝ) / 9 ≤ (r : ℝ) := by
      have : d ≤ 9 * r := by omega
      have h1 : (d : ℝ) ≤ 9 * (r : ℝ) := by exact_mod_cast this
      linarith
    have hdiff : (16 : ℝ) < Real.exp ((r : ℝ) / 256 - (d : ℝ) / 4000) := by
      have harg : (16 : ℝ) < (r : ℝ) / 256 - (d : ℝ) / 4000 := by
        have hdR : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
        linarith
      linarith [Real.add_one_le_exp ((r : ℝ) / 256 - (d : ℝ) / 4000)]
    have hmul := mul_lt_mul_of_pos_right hdiff (Real.exp_pos (-(r : ℝ) / 256))
    rw [← Real.exp_add, show (r : ℝ) / 256 - (d : ℝ) / 4000 + -(r : ℝ) / 256 = -(d : ℝ) / 4000
      by ring] at hmul
    linarith
  linarith

/-- **Central Band Mass Lower Bound**: for `d ≥ 100000`, at least a `1 / 1000` fraction of pairs
`(x, y) ∈ {0, 1}^d × {0, 1}^d` lie in `bandSet d` (`|signDot x y| ≤ √d / 128`). -/
theorem bandSet_card_ge {d : ℕ} (hd : 100000 ≤ d) :
    (1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * d) ≤ ((bandSet d).card : ℝ) := by
  classical
  let singleBand : Finset (Fin d → Bool) :=
    Finset.univ.filter fun z =>
      |((2 * (Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) - d : ℝ)| ≤
        (1 / 128 : ℝ) * Real.sqrt d
  have hprod_card : (bandSet d).card = 2 ^ d * singleBand.card := by
    have hbij : (bandSet d).card = ((Finset.univ : Finset (Fin d → Bool)) ×ˢ singleBand).card := by
      refine Finset.card_bij (fun p _ => (p.1, fun i => decide (p.1 i = p.2 i))) ?_ ?_ ?_
      · intro p hp
        refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have hsd := mem_bandSet.mp hp
        have heq : (signDot p.1 p.2 : ℤ) =
            2 * ((Finset.univ.filter fun i : Fin d => decide (p.1 i = p.2 i) = true).card : ℤ) -
              (d : ℤ) := by
          simpa only [decide_eq_true_eq] using signDot_eq_two_mul_card_sub p.1 p.2
        simpa [heq] using hsd
      · intro p1 _ p2 _ hEq
        have h1 : p1.1 = p2.1 := (Prod.mk.inj hEq).1
        have h2 : (fun i => decide (p1.1 i = p1.2 i)) = (fun i => decide (p2.1 i = p2.2 i)) :=
          (Prod.mk.inj hEq).2
        refine Prod.ext h1 (funext fun i => ?_)
        have hi := congrFun h2 i
        have h1i := congrFun h1 i
        rw [h1i] at hi
        cases hb0 : p2.1 i <;> cases hb1 : p1.2 i <;> cases hb2 : p2.2 i <;>
          simp [hb0, hb1, hb2] at hi ⊢
      · intro ⟨x, z⟩ hxz
        have hz := (mem_filter.mp (mem_product.mp hxz).2).2
        let y : Fin d → Bool := fun i => if z i then x i else !x i
        have hxy (i : Fin d) : decide (x i = y i) = z i := by
          cases hx : x i <;> cases hzi : z i <;> simp [y, hx, hzi]
        refine ⟨(x, y), mem_bandSet.mpr ?_, Prod.ext rfl (funext hxy)⟩
        have heq : (signDot x y : ℤ) =
            2 * ((Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) - (d : ℤ) := by
          rw [signDot_eq_two_mul_card_sub]
          have hfilt : (Finset.univ.filter fun i : Fin d => x i = y i) =
              Finset.univ.filter fun i : Fin d => z i = true := by
            ext i
            simp only [mem_filter, mem_univ, true_and, ← hxy i, decide_eq_true_eq]
          rw [hfilt]
        simpa [heq] using hz
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hwt_card (k : ℕ) :
      (Finset.univ.filter fun z : Fin d → Bool =>
        (Finset.univ.filter fun i : Fin d => z i = true).card = k).card = d.choose k := by
    have hbij : (Finset.univ.filter fun z : Fin d → Bool =>
          (Finset.univ.filter fun i : Fin d => z i = true).card = k).card =
        ((Finset.univ : Finset (Fin d)).powersetCard k).card := by
      refine Finset.card_bij (fun z _ => Finset.univ.filter fun i : Fin d => z i = true)
        (fun z hz => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hz).2⟩)
        (fun z1 _ z2 _ hEq => funext fun i => by
          have := Finset.ext_iff.mp hEq i
          simp only [mem_filter, mem_univ, true_and] at this
          cases h1 : z1 i <;> cases h2 : z2 i <;> simp [h1, h2] at this ⊢)
        (fun S hS => ⟨fun i => decide (i ∈ S), mem_filter.mpr ⟨mem_univ _, by
          have : (Finset.univ.filter fun i : Fin d => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [this]; exact (mem_powersetCard.mp hS).2⟩, by ext i; simp⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let h := d / 2
  let A_right : ℕ := Nat.floor (Real.sqrt d / 256)
  let A_len : ℕ := A_right + 1
  let B_len : ℕ := Nat.ceil (Real.sqrt d) + 2
  have hA_ge : 1 ≤ A_len := Nat.succ_le_succ (Nat.zero_le _)
  have hA_le_B : A_len ≤ B_len := by
    have h1 : (A_right : ℝ) ≤ Real.sqrt d / 256 := Nat.floor_le (by positivity)
    have h2 : Real.sqrt d ≤ (Nat.ceil (Real.sqrt d) : ℝ) := Nat.le_ceil _
    have h3 : (A_len : ℝ) ≤ (B_len : ℝ) := by simp only [A_len, B_len]; push_cast; linarith
    exact_mod_cast h3
  have hB_le_h : B_len ≤ h := by
    have h1 : (Nat.ceil (Real.sqrt d) : ℝ) < Real.sqrt d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsqrt_le : Real.sqrt d ≤ (d : ℝ) / 300 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hdR : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      nlinarith
    have hR : (B_len : ℝ) ≤ (h : ℝ) := by
      have hh : (d : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * h + 1)
      have hdR : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      simp only [B_len]; push_cast; linarith
    exact_mod_cast hR
  have hchoose_anti : ∀ r : ℕ, r + 1 ≤ h → d.choose (h - (r + 1)) ≤ d.choose (h - r) := by
    intro r hr
    have hstep := Nat.choose_succ_right_eq d (h - (r + 1))
    have h1 : h - (r + 1) + 1 = h - r := by omega
    rw [h1] at hstep
    have hle : h - r ≤ d - (h - (r + 1)) := by omega
    have hmul : d.choose (h - (r + 1)) * (h - r) ≤ d.choose (h - r) * (h - r) := by
      calc d.choose (h - (r + 1)) * (h - r)
          ≤ d.choose (h - (r + 1)) * (d - (h - (r + 1))) := Nat.mul_le_mul_left _ hle
        _ = d.choose (h - r) * (h - r) := hstep.symm
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hchoose_mono_le : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ ≤ h →
      d.choose (h - r₂) ≤ d.choose (h - r₁) := by
    intro r₁ r₂ h12 h2h
    induction r₂, h12 using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (hchoose_anti j h2h).trans (ih (by omega))
  have havg : B_len * ∑ r ∈ Finset.range A_len, d.choose (h - r) ≥
      A_len * ∑ r ∈ Finset.range B_len, d.choose (h - r) := by
    have hsplit : ∑ r ∈ Finset.range B_len, d.choose (h - r) =
        (∑ r ∈ Finset.range A_len, d.choose (h - r)) +
        (∑ r ∈ Finset.Ico A_len B_len, d.choose (h - r)) :=
      (Finset.sum_range_add_sum_Ico _ hA_le_B).symm
    rw [hsplit, Nat.mul_add]
    have hlo : A_len * d.choose (h - A_len) ≤ ∑ r ∈ Finset.range A_len, d.choose (h - r) := by
      calc A_len * d.choose (h - A_len)
          = ∑ _r ∈ Finset.range A_len, d.choose (h - A_len) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
        _ ≤ ∑ r ∈ Finset.range A_len, d.choose (h - r) :=
            Finset.sum_le_sum fun r hr =>
              hchoose_mono_le r A_len (le_of_lt (mem_range.mp hr)) (hA_le_B.trans hB_le_h)
    have hhi : ∑ r ∈ Finset.Ico A_len B_len, d.choose (h - r) ≤
        (B_len - A_len) * d.choose (h - A_len) := by
      calc ∑ r ∈ Finset.Ico A_len B_len, d.choose (h - r)
          ≤ ∑ _r ∈ Finset.Ico A_len B_len, d.choose (h - A_len) :=
            Finset.sum_le_sum fun r hr =>
              hchoose_mono_le A_len r (mem_Ico.mp hr).1 ((le_of_lt (mem_Ico.mp hr).2).trans hB_le_h)
        _ = (B_len - A_len) * d.choose (h - A_len) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    have hBsplit : B_len = A_len + (B_len - A_len) := (Nat.add_sub_of_le hA_le_B).symm
    have h1 : A_len * ∑ r ∈ Finset.Ico A_len B_len, d.choose (h - r) ≤
        (B_len - A_len) * ∑ r ∈ Finset.range A_len, d.choose (h - r) := by
      calc A_len * ∑ r ∈ Finset.Ico A_len B_len, d.choose (h - r)
          ≤ A_len * ((B_len - A_len) * d.choose (h - A_len)) := Nat.mul_le_mul_left _ hhi
        _ = (B_len - A_len) * (A_len * d.choose (h - A_len)) := by ring
        _ ≤ (B_len - A_len) * ∑ r ∈ Finset.range A_len, d.choose (h - r) :=
            Nat.mul_le_mul_left _ hlo
    calc A_len * ∑ r ∈ Finset.range A_len, d.choose (h - r) +
            A_len * ∑ r ∈ Finset.Ico A_len B_len, d.choose (h - r)
        ≤ A_len * ∑ r ∈ Finset.range A_len, d.choose (h - r) +
            (B_len - A_len) * ∑ r ∈ Finset.range A_len, d.choose (h - r) :=
          Nat.add_le_add_left h1 _
      _ = (A_len + (B_len - A_len)) * ∑ r ∈ Finset.range A_len, d.choose (h - r) :=
          (Nat.add_mul _ _ _).symm
      _ = B_len * ∑ r ∈ Finset.range A_len, d.choose (h - r) := by rw [← hBsplit]
  have hsum_B : (3 / 8 : ℝ) * (2 : ℝ) ^ d ≤
      ((∑ r ∈ Finset.range B_len, d.choose (h - r) : ℕ) : ℝ) := by
    let wideBand : Finset (Fin d → Bool) :=
      Finset.univ.filter fun z =>
        |((2 * (Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) - d : ℝ)| ≤
          2 * Real.sqrt d
    have hwide_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ d ≤ (wideBand.card : ℝ) := by
      have hsec : ∑ z : Fin d → Bool,
            (((2 * (Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) - d : ℝ)) ^ 2 =
          (d : ℝ) * (2 : ℝ) ^ d := by
        have hpt (z : Fin d → Bool) :
            ((2 * (Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) - d : ℝ) =
              ∑ i : Fin d, if z i then (1 : ℝ) else -1 := by
          have hd_eq : (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
          have hcard : ((Finset.univ.filter fun i : Fin d => z i = true).card : ℝ) =
              ∑ i : Fin d, if z i then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]
          push_cast
          rw [hcard, hd_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by cases z i <;> norm_num
        simp_rw [hpt]
        have h1 : ∑ z : Fin d → Bool, (∑ i : Fin d, if z i then (1 : ℝ) else -1) ^ 2 =
            ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ z : Fin d → Bool,
              (if z i₁ then (1 : ℝ) else -1) * (if z i₂ then (1 : ℝ) else -1) := by
          simp_rw [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
        rw [h1]
        have horth (i₁ i₂ : Fin d) :
            ∑ z : Fin d → Bool,
                (if z i₁ then (1 : ℝ) else -1) * (if z i₂ then (1 : ℝ) else -1) =
              if i₁ = i₂ then (2 : ℝ) ^ d else 0 := by
          by_cases h12 : i₁ = i₂
          · subst h12
            have hsq (z : Fin d → Bool) :
                (if z i₁ then (1 : ℝ) else -1) * (if z i₁ then (1 : ℝ) else -1) = 1 := by
              cases z i₁ <;> norm_num
            simp_rw [hsq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ite_true]
            norm_cast
          · rw [ite_eq_right h12]
            let flip (z : Fin d → Bool) : Fin d → Bool := Function.update z i₁ (!z i₁)
            have hinv : Function.Involutive flip := fun z => by
              funext i
              by_cases hi : i = i₁
              · subst hi; simp [flip]
              · simp [flip, hi]
            have hsum := Fintype.sum_equiv hinv.toPerm
              (fun z => (if z i₁ then (1 : ℝ) else -1) * (if z i₂ then (1 : ℝ) else -1))
              (fun z => -((if z i₁ then (1 : ℝ) else -1) * (if z i₂ then (1 : ℝ) else -1)))
              (fun z => by
                simp only [Function.Involutive.coe_toPerm, flip, Function.update_self,
                  Function.update_of_ne (Ne.symm h12)]
                cases z i₁ <;> cases z i₂ <;> norm_num)
            rw [Finset.sum_neg_distrib] at hsum
            linarith
        simp_rw [horth]
        simp
      have hbad : 4 * (d : ℝ) * (((Finset.univ \ wideBand).card : ℝ)) ≤
          (d : ℝ) * (2 : ℝ) ^ d := by
        rw [← hsec]
        calc 4 * (d : ℝ) * (((Finset.univ \ wideBand).card : ℝ))
            = ∑ _z ∈ Finset.univ \ wideBand, 4 * (d : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ z ∈ Finset.univ \ wideBand,
                (((2 * (Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) -
                  d : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun z hz => ?_
              have hnot : z ∉ wideBand := (mem_sdiff.mp hz).2
              simp only [wideBand, mem_filter, mem_univ, true_and, not_le] at hnot
              have hsq : (2 * Real.sqrt d) ^ 2 ≤
                  |((2 * (Finset.univ.filter fun i : Fin d => z i = true).card : ℤ) - d : ℝ)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hnot.le 2
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs] at hsq
              linarith
          _ ≤ ∑ z : Fin d → Bool, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      have htot : (wideBand.card : ℝ) + ((Finset.univ \ wideBand).card : ℝ) = (2 : ℝ) ^ d := by
        have h1 : wideBand.card + (Finset.univ \ wideBand).card = 2 ^ d := by
          rw [add_comm, Finset.card_sdiff_add_card_eq_card (subset_univ _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact_mod_cast h1
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbad_le : ((Finset.univ \ wideBand).card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ d := by
        nlinarith
      linarith
    have hwide_le : wideBand.card ≤ 2 * ∑ r ∈ Finset.range B_len, d.choose (h - r) := by
      have hsub : wideBand ⊆
          (Finset.Ico (h + 1 - B_len) (h + B_len + 1)).biUnion fun k =>
            Finset.univ.filter fun z : Fin d → Bool =>
              (Finset.univ.filter fun i : Fin d => z i = true).card = k := by
        intro z hz
        have hbd := (mem_filter.mp hz).2
        let k := (Finset.univ.filter fun i : Fin d => z i = true).card
        refine mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        · have h1 := (abs_le.mp hbd).1
          have h2 : Real.sqrt d ≤ (Nat.ceil (Real.sqrt d) : ℝ) := Nat.le_ceil _
          have hlt : (d : ℝ) - 2 * Real.sqrt d ≤ 2 * (k : ℝ) := by push_cast at h1; linarith
          have hh : (2 * h : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 * h ≤ d)
          have hB : (B_len : ℝ) = (Nat.ceil (Real.sqrt d) : ℝ) + 2 := by simp [B_len]
          have : h + 1 ≤ k + B_len := by
            have : ((h + 1 : ℕ) : ℝ) ≤ ((k + B_len : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · have h1 := (abs_le.mp hbd).2
          have h2 : Real.sqrt d ≤ (Nat.ceil (Real.sqrt d) : ℝ) := Nat.le_ceil _
          have hhi : 2 * (k : ℝ) ≤ (d : ℝ) + 2 * Real.sqrt d := by push_cast at h1; linarith
          have hh : (d : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * h + 1)
          have hB : (B_len : ℝ) = (Nat.ceil (Real.sqrt d) : ℝ) + 2 := by simp [B_len]
          have : (k : ℝ) < ((h + B_len + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      calc wideBand.card
          ≤ ∑ k ∈ Finset.Ico (h + 1 - B_len) (h + B_len + 1), d.choose k := by
            refine (Finset.card_le_card hsub).trans ?_
            refine Finset.card_biUnion_le.trans_eq ?_
            exact Finset.sum_congr rfl fun k _ => hwt_card k
        _ = (∑ k ∈ Finset.Ico (h + 1 - B_len) (h + 1), d.choose k) +
            (∑ k ∈ Finset.Ico (h + 1) (h + B_len + 1), d.choose k) :=
            (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        _ ≤ (∑ r ∈ Finset.range B_len, d.choose (h - r)) +
            (∑ r ∈ Finset.range B_len, d.choose (h - r)) := by
            refine Nat.add_le_add ?_ ?_
            · have heq : ∑ k ∈ Finset.Ico (h + 1 - B_len) (h + 1), d.choose k =
                  ∑ r ∈ Finset.range B_len, d.choose (h - r) := by
                refine Finset.sum_bij (fun k _ => h - k)
                  (fun k hk => mem_range.mpr (by simp only [mem_Ico] at hk; omega))
                  (fun k1 hk1 k2 hk2 hEq => by simp only [mem_Ico] at hk1 hk2; omega)
                  (fun r hr => ⟨h - r, mem_Ico.mpr (by simp only [mem_range] at hr; omega),
                    by simp only [mem_range] at hr; omega⟩)
                  (fun k hk => by simp only [mem_Ico] at hk; congr 1; omega)
              exact le_of_eq heq
            · have heq : ∑ k ∈ Finset.Ico (h + 1) (h + B_len + 1), d.choose k =
                  ∑ r ∈ Finset.range B_len, d.choose (h + 1 + r) := by
                refine Finset.sum_bij (fun k _ => k - (h + 1))
                  (fun k hk => mem_range.mpr (by simp only [mem_Ico] at hk; omega))
                  (fun k1 hk1 k2 hk2 hEq => by simp only [mem_Ico] at hk1 hk2; omega)
                  (fun r hr => ⟨h + 1 + r, mem_Ico.mpr (by simp only [mem_range] at hr; omega),
                    by omega⟩)
                  (fun k hk => by simp only [mem_Ico] at hk; congr 1; omega)
              rw [heq]
              refine Finset.sum_le_sum fun r hr => ?_
              have hrB : r < B_len := mem_range.mp hr
              rw [← Nat.choose_symm (by omega : h + 1 + r ≤ d)]
              have hsub_eq : d - (h + 1 + r) = h - (h - (d - (h + 1 + r))) := by omega
              rw [hsub_eq]
              exact hchoose_mono_le r (h - (d - (h + 1 + r))) (by omega) (by omega)
        _ = 2 * ∑ r ∈ Finset.range B_len, d.choose (h - r) := (two_mul _).symm
    have hwide_leR : (wideBand.card : ℝ) ≤
        2 * ((∑ r ∈ Finset.range B_len, d.choose (h - r) : ℕ) : ℝ) := by exact_mod_cast hwide_le
    linarith
  have hsingle_ge : ∑ r ∈ Finset.range A_len, d.choose (h - r) ≤ singleBand.card := by
    have hdisj : (Finset.range A_len : Set ℕ).PairwiseDisjoint fun r =>
        Finset.univ.filter fun z : Fin d → Bool =>
          (Finset.univ.filter fun i : Fin d => z i = true).card = h + r := by
      intro r1 hr1 r2 hr2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (mem_filter.mp hz1).2
      have h2 := (mem_filter.mp hz2).2
      omega
    have hsub : (Finset.range A_len).biUnion (fun r =>
          Finset.univ.filter fun z : Fin d → Bool =>
            (Finset.univ.filter fun i : Fin d => z i = true).card = h + r) ⊆ singleBand := by
      intro z hz
      obtain ⟨r, hr, hzr⟩ := mem_biUnion.mp hz
      have hwt := (mem_filter.mp hzr).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hwt]
      have hrA : (r : ℝ) ≤ Real.sqrt d / 256 := by
        have h1 : r ≤ A_right := by
          have : r < A_right + 1 := mem_range.mp hr
          omega
        have h2 : (A_right : ℝ) ≤ Real.sqrt d / 256 := Nat.floor_le (by positivity)
        have h3 : (r : ℝ) ≤ (A_right : ℝ) := Nat.cast_le.mpr h1
        linarith
      have h2h_le : 2 * h ≤ d := by omega
      have hrem : ((d - 2 * h : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : d - 2 * h ≤ 1)
      have hcast_rem : ((d - 2 * h : ℕ) : ℝ) = (d : ℝ) - 2 * (h : ℝ) := by
        simpa using Nat.cast_sub (R := ℝ) h2h_le
      have hsqrt_big : (300 : ℝ) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by
        have : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith)
      rw [abs_le]
      push_cast
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) (d - 2 * h)]
    have hchoose_ge : ∀ r ∈ Finset.range A_len, d.choose (h - r) ≤ d.choose (h + r) := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; exact le_rfl
      · have hr_lt : r < A_len := mem_range.mp hr
        have hle_d : h + r ≤ d := by omega
        rw [← Nat.choose_symm hle_d]
        have hsub_eq : d - (h + r) = h - (h - (d - (h + r))) := by omega
        rw [hsub_eq]
        exact hchoose_mono_le (h - (d - (h + r))) r (by omega) (by omega)
    calc ∑ r ∈ Finset.range A_len, d.choose (h - r)
        ≤ ∑ r ∈ Finset.range A_len, d.choose (h + r) := Finset.sum_le_sum hchoose_ge
      _ = ∑ r ∈ Finset.range A_len, (Finset.univ.filter fun z : Fin d → Bool =>
            (Finset.univ.filter fun i : Fin d => z i = true).card = h + r).card :=
          Finset.sum_congr rfl fun r _ => (hwt_card (h + r)).symm
      _ = ((Finset.range A_len).biUnion fun r =>
            Finset.univ.filter fun z : Fin d → Bool =>
              (Finset.univ.filter fun i : Fin d => z i = true).card = h + r).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ singleBand.card := Finset.card_le_card hsub
  have hsingle_lb : (1 / 1000 : ℝ) * (2 : ℝ) ^ d ≤ (singleBand.card : ℝ) := by
    have havgR : (A_len : ℝ) * ((∑ r ∈ Finset.range B_len, d.choose (h - r) : ℕ) : ℝ) ≤
        (B_len : ℝ) * ((∑ r ∈ Finset.range A_len, d.choose (h - r) : ℕ) : ℝ) := by
      exact_mod_cast havg
    have hsqrt_big : (316 : ℝ) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by
      have : (100000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith)
    have hA_lb : Real.sqrt d / 256 ≤ (A_len : ℝ) := by
      simp only [A_len, A_right]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have hB_ub : (B_len : ℝ) ≤ Real.sqrt d + 3 := by
      have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg d)).le
      simp only [B_len]; push_cast; linarith
    have hratio : (1 / 1000 : ℝ) * (B_len : ℝ) ≤ (3 / 8 : ℝ) * (A_len : ℝ) := by linarith
    have hBpos : (0 : ℝ) < (B_len : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (1 / 1000 : ℝ) * (B_len : ℝ) * (2 : ℝ) ^ d ≤
        (B_len : ℝ) * (singleBand.card : ℝ) := by
      calc (1 / 1000 : ℝ) * (B_len : ℝ) * (2 : ℝ) ^ d
          ≤ ((3 / 8 : ℝ) * (A_len : ℝ)) * (2 : ℝ) ^ d := by gcongr
        _ = (A_len : ℝ) * ((3 / 8 : ℝ) * (2 : ℝ) ^ d) := by ring
        _ ≤ (A_len : ℝ) * ((∑ r ∈ Finset.range B_len, d.choose (h - r) : ℕ) : ℝ) := by gcongr
        _ ≤ (B_len : ℝ) * ((∑ r ∈ Finset.range A_len, d.choose (h - r) : ℕ) : ℝ) := havgR
        _ ≤ (B_len : ℝ) * (singleBand.card : ℝ) := by gcongr
    nlinarith
  rw [hprod_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * d)
      = (2 : ℝ) ^ d * ((1 / 1000 : ℝ) * (2 : ℝ) ^ d) := by
        rw [two_mul, pow_add]; ring
    _ ≤ (2 : ℝ) ^ d * (singleBand.card : ℝ) := by gcongr

end AntiConcentrationMain

end Papers.arxiv_2102_08476

end
