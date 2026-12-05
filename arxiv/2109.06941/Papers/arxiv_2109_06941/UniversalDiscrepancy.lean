module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Rajit Datta, Utsab
   Ghosal, Partha Mukhopadhyay, "Monotone Complexity of Spanning Tree Polynomial Re-visited",
   arXiv:2109.06941, https://arxiv.org/abs/2109.06941. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06941.Defs
public import Papers.arxiv_2109_06941.GadgetReduction

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06941.MonotoneStructure

/-!
# Universal Low-Discrepancy Bound for the Spanning Tree Communication Problem

This module formalizes Section 5.3 (`low-discrepancy`), Lemma 5.3 (`bad-prob`), Lemma 5.2
(`lem:variable-dist`), and Lemma 1.4 (`lem:variable-dist-intro`) of `arXiv:2109.06941`:

- **Lemma 5.3 (`bad-prob`)**: For any nearly-balanced partition `(A, Aᶜ)` of `Fin (n' - 1)` with
  `48 * n + 1 ≤ n'`, the probability that a uniformly random permutation `π` honours fewer than
  `n / 65536` sub-gadgets is at most `2 ^ (-n / 300)` (`prob_bad_perm_le`).
- **Lemma 5.2 (`lem:variable-dist`)**: Under `universalDist`, the best-partition discrepancy of
  `completeSpanningTreePoly` over all nearly-balanced partitions is at most
  `2 ^ (-n / 300) + 2 ^ (-n / 131072)` (`universal_dist_discrepancy_le`).
- **Lemma 1.4 (`lem:variable-dist-intro`)**: Existence of a universal distribution `Δ` with
  best-partition discrepancy `≤ 2 ^ (-c * n')` (`exists_universal_dist_spanning_tree`).

## Main results

- `Papers.arxiv_2109_06941.prob_bad_perm_le`
- `Papers.arxiv_2109_06941.universal_dist_discrepancy_le`
- `Papers.arxiv_2109_06941.exists_universal_dist_spanning_tree`
-/

public section

namespace Papers.arxiv_2109_06941

open Finset Cslib.Communication

section UniversalDistribution

/-! #### Lemma 5.3: Probability That a Random Permutation Is Bad -/

/-- Helper: every injection `f : Fin k ↪ Fin N` (`k ≤ N`) has `(N - k)!` extensions to a
permutation `π : Equiv.Perm (Fin N)`. -/
private theorem card_perm_extending_emb {k N : ℕ} (hk : k ≤ N) (f : Fin k ↪ Fin N) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
      ∀ j : Fin k, π ⟨j.val, by omega⟩ = f j).card = Nat.factorial (N - k) := by
  classical
  let domRest : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ k ≤ i.val
  let codRest : Finset (Fin N) := Finset.univ \ (Finset.univ.image f)
  have hdom_card : domRest.card = N - k := by
    let e : Fin (N - k) → Fin N := fun t ↦ ⟨k + t.val, by omega⟩
    have he_inj : Function.Injective e := fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [e] at this; omega)
    have himg : domRest = Finset.univ.image e := by
      ext i
      simp only [domRest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val - k, by omega⟩, Fin.ext (by dsimp [e]; omega)⟩
      · rintro ⟨t, rfl⟩; dsimp [e]; omega
    rw [himg, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  have hcod_card : codRest.card = N - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  let eDom : Fin (N - k) ≃ {i : Fin N // i ∈ domRest} :=
    (Fintype.equivOfCardEq (by simp [hdom_card])).symm
  let eCod : Fin (N - k) ≃ {i : Fin N // i ∈ codRest} :=
    (Fintype.equivOfCardEq (by simp [hcod_card])).symm
  -- Bijection between `Equiv.Perm (Fin (N - k))` and extending permutations `π`.
  rw [← Fintype.card_fin (N - k), ← Fintype.card_perm]
  refine (Finset.card_bij (s := Finset.univ)
    (fun (τ : Equiv.Perm (Fin (N - k))) _ ↦
      ({ toFun := fun i ↦ if h : i.val < k then f ⟨i.val, h⟩
           else (eCod (τ (eDom.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))).1
         invFun := fun y ↦
           if h : y ∈ Finset.univ.image f then
             ⟨(Finset.mem_image.mp h).choose.val, by omega⟩
           else
             (eDom (τ.symm (eCod.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))).1
         left_inv := fun i ↦ by
           by_cases hi : i.val < k
           · have hmem : f ⟨i.val, hi⟩ ∈ Finset.univ.image f :=
               Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
             simp only [dite_eq_left hi, dite_eq_left hmem]
             have hch := (Finset.mem_image.mp hmem).choose_spec.2
             have hval := congrArg Fin.val (f.injective hch)
             exact Fin.ext hval
           · dsimp only
             rw [dite_eq_right hi]
             split_ifs with hmem
             · exact absurd hmem (Finset.mem_sdiff.mp (eCod _).2).2
             · have hsub : (⟨(eCod (τ (eDom.symm
                   ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))).1,
                   Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩⟩ :
                   {z : Fin N // z ∈ codRest}) =
                   eCod (τ (eDom.symm
                     ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)) :=
                 Subtype.ext rfl
               rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
         right_inv := fun y ↦ by
           by_cases hy : y ∈ Finset.univ.image f
           · simp only [dite_eq_left hy]
             have hlt : (Finset.mem_image.mp hy).choose.val < k :=
               (Finset.mem_image.mp hy).choose.isLt
             simp only [dite_eq_left hlt]
             exact (Finset.mem_image.mp hy).choose_spec.2
           · dsimp only
             rw [dite_eq_right hy]
             split_ifs with hlt
             · have hge := (Finset.mem_filter.mp
                 (eDom (τ.symm (eCod.symm
                   ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩))).2).2
               omega
             · have hsub : (⟨(eDom (τ.symm (eCod.symm
                   ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩))).1,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩ :
                   {z : Fin N // z ∈ domRest}) =
                   eDom (τ.symm (eCod.symm
                     ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩)) :=
                 Subtype.ext rfl
               rw [hsub, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] } :
      Equiv.Perm (Fin N)))
    ?_ ?_ ?_).symm.trans (by simp)
  · intro τ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    simp [j.isLt]
  · intro τ₁ _ τ₂ _ h
    ext t
    have hi : (eDom t).1.val ≥ k := (Finset.mem_filter.mp (eDom t).2).2
    have hnot : ¬ (eDom t).1.val < k := by omega
    have hval := congrArg (fun π : Equiv.Perm (Fin N) ↦ π (eDom t).1) h
    simp only [Equiv.coe_fn_mk, dite_eq_right hnot] at hval
    have hsub : (⟨(eDom t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩ :
        {z : Fin N // z ∈ domRest}) = eDom t := Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply] at hval
    exact congrArg Fin.val (eCod.injective (Subtype.ext hval))
  · intro π hπ
    have hπf : ∀ j : Fin k, π ⟨j.val, by omega⟩ = f j := (Finset.mem_filter.mp hπ).2
    have hmap_cod : ∀ x : {i : Fin N // i ∈ domRest}, π x.1 ∈ codRest := fun x ↦ by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun himg ↦ ?_⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
      have hxe : x.1 = ⟨j.val, by omega⟩ := π.injective (hj.symm.trans (hπf j).symm)
      have hge := (Finset.mem_filter.mp x.2).2
      have hval := congrArg Fin.val hxe
      dsimp at hval
      omega
    have hmap_dom : ∀ y : {i : Fin N // i ∈ codRest}, π.symm y.1 ∈ domRest := fun y ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : y.1 ∈ Finset.univ.image f := by
        refine Finset.mem_image.mpr ⟨⟨(π.symm y.1).val, hlt⟩, Finset.mem_univ _, ?_⟩
        rw [← hπf ⟨(π.symm y.1).val, hlt⟩]
        exact π.apply_symm_apply y.1
      exact (Finset.mem_sdiff.mp y.2).2 hmem
    let τ : Equiv.Perm (Fin (N - k)) :=
      { toFun := fun t ↦ eCod.symm ⟨π (eDom t).1, hmap_cod (eDom t)⟩
        invFun := fun t ↦ eDom.symm ⟨π.symm (eCod t).1, hmap_dom (eCod t)⟩
        left_inv := fun t ↦ by
          dsimp only
          exact (Equiv.symm_apply_eq eDom).mpr (Subtype.ext (by simp))
        right_inv := fun t ↦ by
          dsimp only
          exact (Equiv.symm_apply_eq eCod).mpr (Subtype.ext (by simp)) }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i.val < k
    · simp only [Equiv.coe_fn_mk, dite_eq_left hi]
      exact congrArg Fin.val (hπf ⟨i.val, hi⟩).symm
    · simp only [Equiv.coe_fn_mk, dite_eq_right hi, τ]
      simp

/-- Key inductive counting lemma for Lemma 5.3: the number of injections `Fin (4 * s) ↪ Fin N`
dishonouring all `s` blocks `{0, …, s - 1}` times `(N - 4 * s)!` is at most
`(1 - 1 / 256) ^ s * N!`, provided `48 * s ≤ N` and `IsNearlyBalanced N A`. -/
private theorem card_bad_emb_mul_factorial_le {N : ℕ} {A : Finset (Fin N)}
    (hbal : IsNearlyBalanced N A) :
    ∀ s : ℕ, 48 * s ≤ N →
      ((Finset.univ.filter fun f : Fin (4 * s) ↪ Fin N ↦
        ∀ j : Fin s, ¬ (f ⟨4 * j.val, by omega⟩ ∈ A ∧
          f ⟨4 * j.val + 1, by omega⟩ ∈ A ∧
          f ⟨4 * j.val + 2, by omega⟩ ∉ A ∧
          f ⟨4 * j.val + 3, by omega⟩ ∉ A)).card : ℝ) *
        (Nat.factorial (N - 4 * s) : ℝ) ≤
      (1 - (1 : ℝ) / 256) ^ s * (Nat.factorial N : ℝ) := by
  classical
  intro s
  induction s with
  | zero =>
    intro _
    simp
  | succ s ih =>
    intro h48
    have h48_s : 48 * s ≤ N := by omega
    let BadPrev : Finset (Fin (4 * s) ↪ Fin N) :=
      Finset.univ.filter fun f ↦
        ∀ j : Fin s, ¬ (f ⟨4 * j.val, by omega⟩ ∈ A ∧
          f ⟨4 * j.val + 1, by omega⟩ ∈ A ∧
          f ⟨4 * j.val + 2, by omega⟩ ∉ A ∧
          f ⟨4 * j.val + 3, by omega⟩ ∉ A)
    let BadNext : Finset (Fin (4 * (s + 1)) ↪ Fin N) :=
      Finset.univ.filter fun f ↦
        ∀ j : Fin (s + 1), ¬ (f ⟨4 * j.val, by omega⟩ ∈ A ∧
          f ⟨4 * j.val + 1, by omega⟩ ∈ A ∧
          f ⟨4 * j.val + 2, by omega⟩ ∉ A ∧
          f ⟨4 * j.val + 3, by omega⟩ ∉ A)
    let restrict : (Fin (4 * (s + 1)) ↪ Fin N) → (Fin (4 * s) ↪ Fin N) :=
      fun g ↦ ⟨fun i ↦ g ⟨i.val, by omega⟩, fun a b h ↦ by
        have := congrArg Fin.val (g.injective h); exact Fin.ext this⟩
    -- Partition `BadNext` by `restrict g ∈ BadPrev`.
    have hmaps : ∀ g ∈ BadNext, restrict g ∈ BadPrev := by
      intro g hg
      have h := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
      exact h ⟨j.val, by omega⟩
    let M : ℕ := N - 4 * s
    have hM_ge : 48 ≤ M := by omega
    -- Bound the fiber size over each fixed `f ∈ BadPrev`.
    have hfiber : ∀ f ∈ BadPrev,
        ((BadNext.filter fun g ↦ restrict g = f).card : ℝ) ≤
          (1 - (1 : ℝ) / 256) * ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) := by
      intro f _
      let R : Finset (Fin N) := Finset.univ \ (Finset.univ.image f)
      have hR_card : R.card = M := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      let AllExt : Finset (Fin (4 * (s + 1)) ↪ Fin N) :=
        Finset.univ.filter fun g ↦ restrict g = f
      let GoodExt : Finset (Fin (4 * (s + 1)) ↪ Fin N) :=
        AllExt.filter fun g ↦
          g ⟨4 * s, by omega⟩ ∈ A ∧ g ⟨4 * s + 1, by omega⟩ ∈ A ∧
          g ⟨4 * s + 2, by omega⟩ ∉ A ∧ g ⟨4 * s + 3, by omega⟩ ∉ A
      have hbad_sub : BadNext.filter (fun g ↦ restrict g = f) ⊆ AllExt \ GoodExt := by
        intro g hg
        have hg1 := Finset.mem_filter.mp hg
        have hg_bad := (Finset.mem_filter.mp hg1.1).2 ⟨s, Nat.lt_succ_self s⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1.2⟩, fun hgd ↦ ?_⟩
        exact hg_bad (Finset.mem_filter.mp hgd).2
      -- Count `AllExt` = `M * (M - 1) * (M - 2) * (M - 3)` via `Fin 4 ↪ R`.
      let Emb4 := Fin 4 ↪ {v : Fin N // v ∈ R}
      have hall_card : AllExt.card = M * (M - 1) * (M - 2) * (M - 3) := by
        have hbij : AllExt.card = Fintype.card Emb4 := by
          refine Finset.card_bij
            (fun g hg ↦
              ⟨fun r : Fin 4 ↦ ⟨g ⟨4 * s + r.val, by omega⟩, by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun himg ↦ ?_⟩
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
                have hres := (Finset.mem_filter.mp hg).2
                have hfi : g ⟨i.val, by omega⟩ = f i :=
                  congrArg (fun h : Fin (4 * s) ↪ Fin N ↦ h i) hres
                have heq := g.injective (hi.symm.trans hfi.symm)
                have hval := congrArg Fin.val heq
                dsimp at hval
                omega⟩,
               fun r₁ r₂ h ↦ by
                 have hval := congrArg Fin.val (g.injective (congrArg Subtype.val h))
                 dsimp at hval; exact Fin.ext (by omega)⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun g₁ hg₁ g₂ hg₂ h ↦ by
              ext i
              by_cases hi : i.val < 4 * s
              · have h1 := congrArg (fun k : Fin (4 * s) ↪ Fin N ↦ k ⟨i.val, hi⟩)
                  (Finset.mem_filter.mp hg₁).2
                have h2 := congrArg (fun k : Fin (4 * s) ↪ Fin N ↦ k ⟨i.val, hi⟩)
                  (Finset.mem_filter.mp hg₂).2
                exact congrArg Fin.val (h1.trans h2.symm)
              · have hr : i.val - 4 * s < 4 := by omega
                have h1 : g₁ ⟨4 * s + (i.val - 4 * s), by omega⟩ =
                    g₂ ⟨4 * s + (i.val - 4 * s), by omega⟩ :=
                  congrArg (fun (e : Emb4) ↦ (e ⟨i.val - 4 * s, hr⟩).1) h
                have hi_eq : (⟨4 * s + (i.val - 4 * s), by omega⟩ : Fin (4 * (s + 1))) = i :=
                  Fin.ext (by dsimp; omega)
                exact congrArg Fin.val (by simpa [hi_eq] using h1))
            (fun e _ ↦ by
              let g : Fin (4 * (s + 1)) ↪ Fin N :=
                ⟨fun i ↦ if h : i.val < 4 * s then f ⟨i.val, h⟩
                    else (e ⟨i.val - 4 * s, by omega⟩).1,
                 fun a b hab ↦ by
                   dsimp at hab
                   split_ifs at hab with ha hb hb
                   · have hval := congrArg Fin.val (f.injective hab)
                     exact Fin.ext hval
                   · exfalso
                     have hmem : (e ⟨b.val - 4 * s, by omega⟩).1 ∈ Finset.univ.image f :=
                       Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩
                     exact (Finset.mem_sdiff.mp (e ⟨b.val - 4 * s, by omega⟩).2).2 hmem
                   · exfalso
                     have hmem : (e ⟨a.val - 4 * s, by omega⟩).1 ∈ Finset.univ.image f :=
                       Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩
                     exact (Finset.mem_sdiff.mp (e ⟨a.val - 4 * s, by omega⟩).2).2 hmem
                   · have hsub := congrArg Fin.val (e.injective (Subtype.ext hab))
                     dsimp at hsub; exact Fin.ext (by omega)⟩
              have hg_apply : ∀ i : Fin (4 * (s + 1)),
                  g i = if h : i.val < 4 * s then f ⟨i.val, h⟩
                    else (e ⟨i.val - 4 * s, by omega⟩).1 := fun _ ↦ rfl
              refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · ext i
                change (g ⟨i.val, by omega⟩).val = (f i).val
                rw [hg_apply, dite_eq_left i.isLt]
              · ext r
                have hnot : ¬ 4 * s + r.val < 4 * s := by omega
                change (g ⟨4 * s + r.val, by omega⟩).val = (e r).1.val
                rw [hg_apply, dite_eq_right hnot]
                simp)
        rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hR_card,
          Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_one]
        ring
      -- Count `GoodExt` = `k * (k - 1) * t * (t - 1)` where `R_A = R ∩ A`, `R_B = R ∩ Aᶜ`.
      let RA : Finset (Fin N) := R ∩ A
      let RB : Finset (Fin N) := R ∩ Aᶜ
      have hgood_card : GoodExt.card = RA.card * (RA.card - 1) * (RB.card * (RB.card - 1)) := by
        let PairA := Fin 2 ↪ {v : Fin N // v ∈ RA}
        let PairB := Fin 2 ↪ {v : Fin N // v ∈ RB}
        have hbij : GoodExt.card = Fintype.card (PairA × PairB) := by
          refine Finset.card_bij
            (fun g hg ↦
              have hgA := Finset.mem_filter.mp hg
              have hres := (Finset.mem_filter.mp hgA.1).2
              have hmemR : ∀ r : Fin 4, g ⟨4 * s + r.val, by omega⟩ ∈ R := fun r ↦ by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun himg ↦ ?_⟩
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
                have hfi : g ⟨i.val, by omega⟩ = f i :=
                  congrArg (fun h : Fin (4 * s) ↪ Fin N ↦ h i) hres
                have hval := congrArg Fin.val (g.injective (hi.symm.trans hfi.symm))
                dsimp at hval; omega
              have hmemR2 : ∀ r : Fin 2, g ⟨4 * s + 2 + r.val, by omega⟩ ∈ R := fun r ↦ by
                convert hmemR ⟨2 + r.val, by omega⟩ using 2
                exact Fin.ext (by dsimp; omega)
              (⟨fun r : Fin 2 ↦ ⟨g ⟨4 * s + r.val, by omega⟩, Finset.mem_inter.mpr
                  ⟨hmemR ⟨r.val, by omega⟩, by
                    rcases r with ⟨_ | _ | _, hr⟩
                    · exact hgA.2.1
                    · exact hgA.2.2.1
                    · omega⟩⟩,
                fun r₁ r₂ h ↦ by
                  have hval := congrArg Fin.val (g.injective (congrArg Subtype.val h))
                  dsimp at hval; exact Fin.ext (by omega)⟩,
               ⟨fun r : Fin 2 ↦ ⟨g ⟨4 * s + 2 + r.val, by omega⟩, Finset.mem_inter.mpr
                  ⟨hmemR2 r, Finset.mem_compl.mpr (by
                    rcases r with ⟨_ | _ | _, hr⟩
                    · exact hgA.2.2.2.1
                    · exact hgA.2.2.2.2
                    · omega)⟩⟩,
                fun r₁ r₂ h ↦ by
                  have hval := congrArg Fin.val (g.injective (congrArg Subtype.val h))
                  dsimp at hval; exact Fin.ext (by omega)⟩))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun g₁ hg₁ g₂ hg₂ h ↦ by
              have hg₁' := Finset.mem_filter.mp hg₁
              have hg₂' := Finset.mem_filter.mp hg₂
              ext i
              by_cases hi : i.val < 4 * s
              · have h1 := congrArg (fun k : Fin (4 * s) ↪ Fin N ↦ k ⟨i.val, hi⟩)
                  (Finset.mem_filter.mp hg₁'.1).2
                have h2 := congrArg (fun k : Fin (4 * s) ↪ Fin N ↦ k ⟨i.val, hi⟩)
                  (Finset.mem_filter.mp hg₂'.1).2
                exact congrArg Fin.val (h1.trans h2.symm)
              · by_cases hi2 : i.val < 4 * s + 2
                · have hr : i.val - 4 * s < 2 := by omega
                  have h1 : g₁ ⟨4 * s + (i.val - 4 * s), by omega⟩ =
                      g₂ ⟨4 * s + (i.val - 4 * s), by omega⟩ :=
                    congrArg (fun p : PairA × PairB ↦ (p.1 ⟨i.val - 4 * s, hr⟩).1) h
                  have hi_eq : (⟨4 * s + (i.val - 4 * s), by omega⟩ : Fin (4 * (s + 1))) = i :=
                    Fin.ext (by dsimp; omega)
                  exact congrArg Fin.val (by simpa [hi_eq] using h1)
                · have hr : i.val - (4 * s + 2) < 2 := by omega
                  have h1 : g₁ ⟨4 * s + 2 + (i.val - (4 * s + 2)), by omega⟩ =
                      g₂ ⟨4 * s + 2 + (i.val - (4 * s + 2)), by omega⟩ :=
                    congrArg (fun p : PairA × PairB ↦ (p.2 ⟨i.val - (4 * s + 2), hr⟩).1) h
                  have hi_eq :
                      (⟨4 * s + 2 + (i.val - (4 * s + 2)), by omega⟩ : Fin (4 * (s + 1))) = i :=
                    Fin.ext (by dsimp; omega)
                  exact congrArg Fin.val (by simpa [hi_eq] using h1))
            (fun ⟨eA, eB⟩ _ ↦ by
              let g : Fin (4 * (s + 1)) ↪ Fin N :=
                ⟨fun i ↦
                  if h1 : i.val < 4 * s then f ⟨i.val, h1⟩
                  else if h2 : i.val < 4 * s + 2 then (eA ⟨i.val - 4 * s, by omega⟩).1
                  else (eB ⟨i.val - (4 * s + 2), by omega⟩).1,
                 fun a b hab ↦ by
                   dsimp at hab
                   have hA_not : ∀ r : Fin 2, (eA r).1 ∉ Finset.univ.image f := fun r ↦
                     (Finset.mem_sdiff.mp (Finset.mem_inter.mp (eA r).2).1).2
                   have hB_not : ∀ r : Fin 2, (eB r).1 ∉ Finset.univ.image f := fun r ↦
                     (Finset.mem_sdiff.mp (Finset.mem_inter.mp (eB r).2).1).2
                   have hA_in : ∀ r : Fin 2, (eA r).1 ∈ A := fun r ↦
                     (Finset.mem_inter.mp (eA r).2).2
                   have hB_out : ∀ r : Fin 2, (eB r).1 ∉ A := fun r ↦
                     Finset.mem_compl.mp (Finset.mem_inter.mp (eB r).2).2
                   split_ifs at hab with ha1 ha2 hb1 hb2 hb1 hb2 hb1 hb2
                   · have hval := congrArg Fin.val (f.injective hab)
                     exact Fin.ext hval
                   · exfalso; exact hA_not _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)
                   · exfalso; exact hB_not _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)
                   · exfalso; exact hA_not _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)
                   · have := congrArg Fin.val (eA.injective (Subtype.ext hab))
                     dsimp at this; exact Fin.ext (by omega)
                   · exfalso; exact hB_out _ (hab ▸ hA_in _)
                   · exfalso; exact hB_not _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)
                   · exfalso; exact hB_out _ (hab.symm ▸ hA_in _)
                   · have := congrArg Fin.val (eB.injective (Subtype.ext hab))
                     dsimp at this; exact Fin.ext (by omega)⟩
              have hg_apply : ∀ i : Fin (4 * (s + 1)),
                  g i = if h1 : i.val < 4 * s then f ⟨i.val, h1⟩
                    else if h2 : i.val < 4 * s + 2 then (eA ⟨i.val - 4 * s, by omega⟩).1
                    else (eB ⟨i.val - (4 * s + 2), by omega⟩).1 := fun _ ↦ rfl
              refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                ?_, ?_, ?_, ?_⟩, ?_⟩
              · ext i
                change (g ⟨i.val, by omega⟩).val = (f i).val
                rw [hg_apply, dite_eq_left i.isLt]
              · have h1 : ¬ 4 * s < 4 * s := by omega
                have h2 : 4 * s < 4 * s + 2 := by omega
                rw [hg_apply, dite_eq_right h1, dite_eq_left h2]
                simpa using (Finset.mem_inter.mp (eA ⟨0, by omega⟩).2).2
              · have h1 : ¬ 4 * s + 1 < 4 * s := by omega
                have h2 : 4 * s + 1 < 4 * s + 2 := by omega
                rw [hg_apply, dite_eq_right h1, dite_eq_left h2]
                simpa using (Finset.mem_inter.mp (eA ⟨1, by omega⟩).2).2
              · have h1 : ¬ 4 * s + 2 < 4 * s := by omega
                have h2 : ¬ 4 * s + 2 < 4 * s + 2 := by omega
                rw [hg_apply, dite_eq_right h1, dite_eq_right h2]
                simpa using Finset.mem_compl.mp (Finset.mem_inter.mp (eB ⟨0, by omega⟩).2).2
              · have h1 : ¬ 4 * s + 3 < 4 * s := by omega
                have h2 : ¬ 4 * s + 3 < 4 * s + 2 := by omega
                rw [hg_apply, dite_eq_right h1, dite_eq_right h2]
                simpa using Finset.mem_compl.mp (Finset.mem_inter.mp (eB ⟨1, by omega⟩).2).2
              · ext r
                · have h1 : ¬ 4 * s + r.val < 4 * s := by omega
                  have h2 : 4 * s + r.val < 4 * s + 2 := by omega
                  change (g ⟨4 * s + r.val, by omega⟩).val = (eA r).1.val
                  rw [hg_apply, dite_eq_right h1, dite_eq_left h2]
                  simp
                · have h1 : ¬ 4 * s + 2 + r.val < 4 * s := by omega
                  have h2 : ¬ 4 * s + 2 + r.val < 4 * s + 2 := by omega
                  change (g ⟨4 * s + 2 + r.val, by omega⟩).val = (eB r).1.val
                  rw [hg_apply, dite_eq_right h1, dite_eq_right h2]
                  simp)
        rw [hbij, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
          Nat.descFactorial_succ, Nat.descFactorial_one,
          Nat.descFactorial_succ, Nat.descFactorial_one]
        ring
      -- Verify `4 * (RA.card - 1) ≥ M` and `4 * (RB.card - 1) ≥ M`.
      have hbal' := isNearlyBalanced_iff.mp hbal
      have hRA_lo : M ≤ 4 * (RA.card - 1) := by
        have h1 : A.card ≤ RA.card + (Finset.univ.image f).card := by
          have hsub : A ⊆ RA ∪ Finset.univ.image f := by
            intro v hv
            by_cases hm : v ∈ Finset.univ.image f
            · exact Finset.mem_union_right _ hm
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, hv⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have himg_card : (Finset.univ.image f).card = 4 * s := by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
        omega
      have hRB_lo : M ≤ 4 * (RB.card - 1) := by
        have hAc_bal := isNearlyBalanced_iff.mp hbal.compl
        have h1 : Aᶜ.card ≤ RB.card + (Finset.univ.image f).card := by
          have hsub : Aᶜ ⊆ RB ∪ Finset.univ.image f := by
            intro v hv
            by_cases hm : v ∈ Finset.univ.image f
            · exact Finset.mem_union_right _ hm
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, hv⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have himg_card : (Finset.univ.image f).card = 4 * s := by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
        omega
      have hratio : M * (M - 1) * (M - 2) * (M - 3) ≤ 256 * GoodExt.card := by
        rw [hgood_card]
        have hRA0 : M ≤ 4 * RA.card := by omega
        have hRB0 : M ≤ 4 * RB.card := by omega
        have hm1 : M - 1 ≤ M := Nat.sub_le M 1
        have hm2 : M - 2 ≤ M := Nat.sub_le M 2
        have hm3 : M - 3 ≤ M := Nat.sub_le M 3
        calc M * (M - 1) * (M - 2) * (M - 3)
            ≤ M * M * M * M := by gcongr
          _ ≤ (4 * RA.card) * (4 * (RA.card - 1)) * (4 * RB.card) * (4 * (RB.card - 1)) := by
              gcongr
          _ = 256 * (RA.card * (RA.card - 1) * (RB.card * (RB.card - 1))) := by ring
      have hsub_card : (BadNext.filter fun g ↦ restrict g = f).card ≤
          AllExt.card - GoodExt.card := by
        calc (BadNext.filter fun g ↦ restrict g = f).card
            ≤ (AllExt \ GoodExt).card := Finset.card_le_card hbad_sub
          _ = AllExt.card - GoodExt.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have hgood_le_all : GoodExt.card ≤ AllExt.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h1 : ((BadNext.filter fun g ↦ restrict g = f).card : ℝ) ≤
          (AllExt.card : ℝ) - (GoodExt.card : ℝ) := by
        have hnat : (BadNext.filter fun g ↦ restrict g = f).card + GoodExt.card ≤ AllExt.card := by
          omega
        have hr : ((BadNext.filter fun g ↦ restrict g = f).card : ℝ) + (GoodExt.card : ℝ) ≤
            (AllExt.card : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) ≤ 256 * (GoodExt.card : ℝ) := by
        exact_mod_cast hratio
      rw [hall_card] at h1
      linarith
    -- Sum fibers over `BadPrev` and multiply by `(N - 4(s+1))!`.
    have hsum_card : (BadNext.card : ℝ) ≤
        (1 - (1 : ℝ) / 256) * ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) * (BadPrev.card : ℝ) := by
      have hfib_sum := Finset.card_eq_sum_card_fiberwise hmaps
      have hr : (BadNext.card : ℝ) =
          ∑ f ∈ BadPrev, ((BadNext.filter fun g ↦ restrict g = f).card : ℝ) := by
        exact_mod_cast hfib_sum
      rw [hr]
      calc ∑ f ∈ BadPrev, ((BadNext.filter fun g ↦ restrict g = f).card : ℝ)
          ≤ ∑ _f ∈ BadPrev,
              (1 - (1 : ℝ) / 256) * ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) :=
            Finset.sum_le_sum hfiber
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hfac_id : M * (M - 1) * (M - 2) * (M - 3) * Nat.factorial (N - 4 * (s + 1)) =
        Nat.factorial (N - 4 * s) := by
      have h0 : M = (N - 4 * (s + 1)) + 4 := by omega
      have h1 : M - 1 = (N - 4 * (s + 1)) + 3 := by omega
      have h2 : M - 2 = (N - 4 * (s + 1)) + 2 := by omega
      have h3 : M - 3 = (N - 4 * (s + 1)) + 1 := by omega
      have h4 : N - 4 * s = (N - 4 * (s + 1)) + 4 := by omega
      rw [h4, h1, h2, h3, h0]
      simp only [Nat.factorial_succ]
      ring
    have hfac_r : ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) *
        (Nat.factorial (N - 4 * (s + 1)) : ℝ) = (Nat.factorial (N - 4 * s) : ℝ) := by
      exact_mod_cast hfac_id
    calc (BadNext.card : ℝ) * (Nat.factorial (N - 4 * (s + 1)) : ℝ)
        ≤ ((1 - (1 : ℝ) / 256) * ((M * (M - 1) * (M - 2) * (M - 3) : ℕ) : ℝ) * (BadPrev.card : ℝ)) *
            (Nat.factorial (N - 4 * (s + 1)) : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_card (Nat.cast_nonneg _)
      _ = (1 - (1 : ℝ) / 256) * ((BadPrev.card : ℝ) * (Nat.factorial (N - 4 * s) : ℝ)) := by
          rw [← hfac_r]; ring
      _ ≤ (1 - (1 : ℝ) / 256) * ((1 - (1 : ℝ) / 256) ^ s * (Nat.factorial N : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih h48_s) (by norm_num)
      _ = (1 - (1 : ℝ) / 256) ^ (s + 1) * (Nat.factorial N : ℝ) := by rw [pow_succ]; ring

/-- Subset dishonouring bound for permutations: for any `S ⊆ Fin n`, at most
`(1 - 1 / 256) ^ |S| * (n' - 1)!` permutations dishonour every sub-gadget in `S`. -/
private theorem card_perm_dishonouring_subset_le {n n' : ℕ} (hn : 0 < n) (h48 : 48 * n + 1 ≤ n')
    (A : Finset (Fin (n' - 1))) (hbal : IsNearlyBalanced (n' - 1) A) (S : Finset (Fin n)) :
    (Nat.card {π : Equiv.Perm (Fin (n' - 1)) //
      ∀ i ∈ S, ¬ HonoursSubgadget (by omega : 4 * n + 3 ≤ n') A π i} : ℝ) ≤
      (1 - (1 : ℝ) / 256) ^ S.card * (Nat.factorial (n' - 1) : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let N := n' - 1
  set s := S.card
  have hs_le_n : s ≤ n := S.card_le_univ.trans (by simp)
  -- Build a block-preserving permutation `ρ` of `Fin N` mapping `{0, …, s - 1}` to `S`.
  let eS : Fin s ≃ {i : Fin n // i ∈ S} :=
    (Fintype.equivOfCardEq (by simp [s])).symm
  let blkSet : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ ∃ i ∈ S, 4 * i.val ≤ k.val ∧ k.val < 4 * i.val + 4
  let initSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ k.val < 4 * s
  let fBlk : Fin (4 * s) → Fin N := fun t ↦
    ⟨4 * (eS ⟨t.val / 4, by omega⟩).1.val + t.val % 4, by
      have hi := (eS ⟨t.val / 4, by omega⟩).1.isLt; omega⟩
  have hfBlk_inj : Function.Injective fBlk := by
    intro a b h
    have hval := congrArg Fin.val h
    dsimp [fBlk] at hval
    have hdiv : (eS ⟨a.val / 4, by omega⟩).1.val = (eS ⟨b.val / 4, by omega⟩).1.val := by omega
    have hq : a.val / 4 = b.val / 4 :=
      congrArg Fin.val (eS.injective (Subtype.ext (Fin.ext hdiv)))
    have hr : a.val % 4 = b.val % 4 := by omega
    exact Fin.ext (by omega)
  have hblk_eq : blkSet = Finset.univ.image fBlk := by
    ext k
    simp only [blkSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hiS, hlo, hhi⟩
      let q := eS.symm ⟨i, hiS⟩
      refine ⟨⟨4 * q.val + (k.val - 4 * i.val), by omega⟩, ?_⟩
      apply Fin.ext
      dsimp [fBlk]
      have hq_div : (4 * q.val + (k.val - 4 * i.val)) / 4 = q.val := by omega
      have hq_mod : (4 * q.val + (k.val - 4 * i.val)) % 4 = k.val - 4 * i.val := by omega
      have hq_eq : (⟨(4 * q.val + (k.val - 4 * i.val)) / 4, by omega⟩ : Fin s) = q :=
        Fin.ext hq_div
      rw [hq_eq, hq_mod]
      simp [q]; omega
    · rintro ⟨t, rfl⟩
      refine ⟨(eS ⟨t.val / 4, by omega⟩).1, (eS ⟨t.val / 4, by omega⟩).2, ?_, ?_⟩ <;>
        dsimp [fBlk] <;> omega
  have hblk_card : blkSet.card = 4 * s := by
    rw [hblk_eq, Finset.card_image_of_injective _ hfBlk_inj, Finset.card_univ, Fintype.card_fin]
  have hinit_card : initSet.card = 4 * s := by
    let e0 : Fin (4 * s) → Fin N := fun t ↦ ⟨t.val, by omega⟩
    have himg : initSet = Finset.univ.image e0 := by
      ext k
      simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩
    rw [himg, Finset.card_image_of_injective Finset.univ (f := e0)
      (fun a b h ↦ Fin.ext (by have hval := congrArg Fin.val h; exact hval)),
      Finset.card_univ, Fintype.card_fin]
  have hrest_card : Fintype.card {k : Fin N // k ∉ initSet} =
      Fintype.card {k : Fin N // k ∉ blkSet} := by
    simp [Fintype.card_subtype_compl, hinit_card, hblk_card]
  let eRest : {k : Fin N // k ∉ initSet} ≃ {k : Fin N // k ∉ blkSet} :=
    Fintype.equivOfCardEq hrest_card
  have hblk_mem : ∀ k : Fin N, k ∈ blkSet → k ∈ Finset.univ.image fBlk := fun k hk ↦ by
    rwa [← hblk_eq]
  let eBlk : {k : Fin N // k ∈ initSet} ≃ {k : Fin N // k ∈ blkSet} :=
    { toFun := fun k ↦ ⟨fBlk ⟨k.1.val, (Finset.mem_filter.mp k.2).2⟩, by
        rw [hblk_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      invFun := fun k ↦
        let t : Fin (4 * s) := (Finset.mem_image.mp (hblk_mem k.1 k.2)).choose
        ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩⟩
      left_inv := fun k ↦ by
        apply Subtype.ext; apply Fin.ext
        have hch := (Finset.mem_image.mp (hblk_mem (fBlk ⟨k.1.val, (Finset.mem_filter.mp k.2).2⟩)
          (by rw [hblk_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))).choose_spec.2
        dsimp only
        have hval := congrArg Fin.val (hfBlk_inj hch)
        exact hval
      right_inv := fun k ↦ by
        apply Subtype.ext
        exact (Finset.mem_image.mp (hblk_mem k.1 k.2)).choose_spec.2 }
  let ρ : Equiv.Perm (Fin N) :=
    { toFun := fun k ↦ if h : k ∈ initSet then (eBlk ⟨k, h⟩).1 else (eRest ⟨k, h⟩).1
      invFun := fun k ↦ if h : k ∈ blkSet then (eBlk.symm ⟨k, h⟩).1 else (eRest.symm ⟨k, h⟩).1
      left_inv := fun k ↦ by
        by_cases h : k ∈ initSet
        · simp [h, (eBlk ⟨k, h⟩).2]
        · simp [h, (eRest ⟨k, h⟩).2]
      right_inv := fun k ↦ by
        by_cases h : k ∈ blkSet
        · simp [h, (eBlk.symm ⟨k, h⟩).2]
        · simp [h, (eRest.symm ⟨k, h⟩).2] }
  have hρ_blk : ∀ (j : Fin s) (r : ℕ) (hr : r < 4),
      ρ ⟨4 * j.val + r, by omega⟩ = ⟨4 * (eS j).1.val + r, by
        have := (eS j).1.isLt; omega⟩ := by
    intro j r hr
    have hmem : (⟨4 * j.val + r, by omega⟩ : Fin N) ∈ initSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    dsimp only [ρ, Equiv.coe_fn_mk]
    rw [dite_eq_left hmem]
    dsimp only [eBlk, fBlk]
    apply Fin.ext
    have hdiv : (4 * j.val + r) / 4 = j.val := by omega
    have hmod : (4 * j.val + r) % 4 = r := by omega
    have hj : (⟨(4 * j.val + r) / 4, by omega⟩ : Fin s) = j := Fin.ext hdiv
    simp [hj, hmod]
  -- Precompose by `ρ`: bijection with permutations dishonouring the first `s` blocks.
  let BadInitPerm : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun π ↦
      ∀ j : Fin s, ¬ (π ⟨4 * j.val, by omega⟩ ∈ A ∧
        π ⟨4 * j.val + 1, by omega⟩ ∈ A ∧
        π ⟨4 * j.val + 2, by omega⟩ ∉ A ∧
        π ⟨4 * j.val + 3, by omega⟩ ∉ A)
  have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
      ∀ i ∈ S, ¬ HonoursSubgadget (by omega : 4 * n + 3 ≤ n') A π i).card =
      BadInitPerm.card := by
    refine Finset.card_bij (fun π _ ↦ ρ.trans π) ?_ ?_ ?_
    · intro π hπ
      have h := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hhon ↦ ?_⟩
      apply h (eS j).1 (eS j).2
      have h0 : ρ ⟨4 * j.val, by omega⟩ = ⟨4 * (eS j).1.val, by have := (eS j).1.isLt; omega⟩ := by
        simpa using hρ_blk j 0 (by omega)
      have h1 := hρ_blk j 1 (by omega)
      have h2 := hρ_blk j 2 (by omega)
      have h3 := hρ_blk j 3 (by omega)
      simp only [Equiv.trans_apply] at hhon
      exact honoursSubgadget_iff.mpr ⟨by simpa [h0] using hhon.1, by simpa [h1] using hhon.2.1,
        by simpa [h2] using hhon.2.2.1, by simpa [h3] using hhon.2.2.2⟩
    · intro π₁ _ π₂ _ h
      ext k
      have hk := congrArg (fun τ : Equiv.Perm (Fin N) ↦ τ (ρ.symm k)) h
      exact congrArg Fin.val (by simpa using hk)
    · intro τ hτ
      have h := (Finset.mem_filter.mp hτ).2
      refine ⟨ρ.symm.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiS hhon ↦ ?_⟩, ?_⟩
      · let j := eS.symm ⟨i, hiS⟩
        apply h j
        have hej : (eS j).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hiS⟩)
        have h0 : ρ.symm ⟨4 * i.val, by omega⟩ = ⟨4 * j.val, by omega⟩ :=
          (Equiv.symm_apply_eq ρ).mpr (by simpa [hej] using (hρ_blk j 0 (by omega)).symm)
        have h1 : ρ.symm ⟨4 * i.val + 1, by omega⟩ = ⟨4 * j.val + 1, by omega⟩ :=
          (Equiv.symm_apply_eq ρ).mpr (by simpa [hej] using (hρ_blk j 1 (by omega)).symm)
        have h2 : ρ.symm ⟨4 * i.val + 2, by omega⟩ = ⟨4 * j.val + 2, by omega⟩ :=
          (Equiv.symm_apply_eq ρ).mpr (by simpa [hej] using (hρ_blk j 2 (by omega)).symm)
        have h3 : ρ.symm ⟨4 * i.val + 3, by omega⟩ = ⟨4 * j.val + 3, by omega⟩ :=
          (Equiv.symm_apply_eq ρ).mpr (by simpa [hej] using (hρ_blk j 3 (by omega)).symm)
        rw [honoursSubgadget_iff] at hhon
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [Equiv.trans_apply, h0] using hhon.1
        · simpa [Equiv.trans_apply, h1] using hhon.2.1
        · simpa [Equiv.trans_apply, h2] using hhon.2.2.1
        · simpa [Equiv.trans_apply, h3] using hhon.2.2.2
      · ext k; simp
  -- Count `BadInitPerm` via fibers over `BadEmb`.
  let BadEmb : Finset (Fin (4 * s) ↪ Fin N) :=
    Finset.univ.filter fun f ↦
      ∀ j : Fin s, ¬ (f ⟨4 * j.val, by omega⟩ ∈ A ∧
        f ⟨4 * j.val + 1, by omega⟩ ∈ A ∧
        f ⟨4 * j.val + 2, by omega⟩ ∉ A ∧
        f ⟨4 * j.val + 3, by omega⟩ ∉ A)
  let restr : Equiv.Perm (Fin N) → (Fin (4 * s) ↪ Fin N) := fun π ↦
    ⟨fun t ↦ π ⟨t.val, by omega⟩, fun a b h ↦
      Fin.ext (by have hval := congrArg Fin.val (π.injective h); exact hval)⟩
  have hmaps : ∀ π ∈ BadInitPerm, restr π ∈ BadEmb := fun π hπ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  have hfib_eq : ∀ f ∈ BadEmb,
      (BadInitPerm.filter fun π ↦ restr π = f).card = Nat.factorial (N - 4 * s) := by
    intro f hf
    have hset : BadInitPerm.filter (fun π ↦ restr π = f) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦
          ∀ t : Fin (4 * s), π ⟨t.val, by omega⟩ = f t) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadInitPerm, restr,
        Function.Embedding.ext_iff]
      constructor
      · exact fun h ↦ h.2
      · intro h
        refine ⟨fun j hhon ↦ (Finset.mem_filter.mp hf).2 j ?_, h⟩
        exact ⟨h ⟨4 * j.val, by omega⟩ ▸ hhon.1, h ⟨4 * j.val + 1, by omega⟩ ▸ hhon.2.1,
          h ⟨4 * j.val + 2, by omega⟩ ▸ hhon.2.2.1, h ⟨4 * j.val + 3, by omega⟩ ▸ hhon.2.2.2⟩
    rw [hset]
    exact card_perm_extending_emb (by omega) f
  have hBadInit : BadInitPerm.card = BadEmb.card * Nat.factorial (N - 4 * s) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib_eq, Finset.sum_const,
      smul_eq_mul]
  rw [hcard_eq, hBadInit, Nat.cast_mul]
  have hs_le : 48 * s ≤ N := by omega
  exact card_bad_emb_mul_factorial_le hbal s hs_le

/-- **Lemma 5.3 (`bad-prob`)**: For any nearly-balanced partition `(A, Aᶜ)` of `Fin (n' - 1)`
with `n ≥ 1` and `48 * n + 1 ≤ n'`, the fraction of permutations `π` honouring fewer than
`n / 65536` sub-gadgets is at most `2 ^ (-(n : ℝ) / 300)`. -/
theorem prob_bad_perm_le {n n' : ℕ} (hn : 0 < n) (h48 : 48 * n + 1 ≤ n')
    (A : Finset (Fin (n' - 1))) (hbal : IsNearlyBalanced (n' - 1) A) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (n' - 1)) ↦
        65536 * (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π).card < n).card : ℝ) /
      (Nat.factorial (n' - 1) : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 300) := by
  classical
  let N := n' - 1
  have hfac_pos : (0 : ℝ) < Nat.factorial N := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [div_le_iff₀ hfac_pos]
  let r : ℕ := n / 65536
  let m : ℕ := n - r
  -- Every bad permutation dishonours some subset `S ⊆ Fin n` of cardinality `m`.
  let BadPerms := Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
    65536 * (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π).card < n
  have hsub_union : BadPerms ⊆ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion
      fun S ↦ Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
        ∀ i ∈ S, ¬ HonoursSubgadget (by omega : 4 * n + 3 ≤ n') A π i := by
    intro π hπ
    have hlt : 65536 * (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π).card < n :=
      (Finset.mem_filter.mp hπ).2
    have hgle : (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π).card ≤ r := by omega
    let BadIdx := (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π)ᶜ
    have hbad_ge : m ≤ BadIdx.card := by
      have hsum : (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π).card + BadIdx.card = n := by
        have h := Finset.card_add_card_compl (goodSubgadgets (by omega : 4 * n + 3 ≤ n') A π)
        simp only [Fintype.card_fin] at h
        exact h
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hbad_ge
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiS hhon ↦ ?_⟩⟩
    exact (Finset.mem_compl.mp (hSsub hiS)) (mem_goodSubgadgets_iff.mpr hhon)
  have hunion_bound : (BadPerms.card : ℝ) ≤
      (n.choose r : ℝ) * (1 - (1 : ℝ) / 256) ^ m * (Nat.factorial N : ℝ) := by
    have h1 : BadPerms.card ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
          ∀ i ∈ S, ¬ HonoursSubgadget (by omega : 4 * n + 3 ≤ n') A π i).card :=
      (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    have h1r : (BadPerms.card : ℝ) ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
          ∀ i ∈ S, ¬ HonoursSubgadget (by omega : 4 * n + 3 ≤ n') A π i).card : ℝ) := by
      exact_mod_cast h1
    refine h1r.trans ?_
    calc ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
            ∀ i ∈ S, ¬ HonoursSubgadget (by omega : 4 * n + 3 ≤ n') A π i).card : ℝ)
        ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            (1 - (1 : ℝ) / 256) ^ S.card * (Nat.factorial N : ℝ) := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          have hsub := card_perm_dishonouring_subset_le hn h48 A hbal S
          rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hsub
      _ = ∑ _S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            (1 - (1 : ℝ) / 256) ^ m * (Nat.factorial N : ℝ) :=
          Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
      _ = (n.choose m : ℝ) * ((1 - (1 : ℝ) / 256) ^ m * (Nat.factorial N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (n.choose r : ℝ) * (1 - (1 : ℝ) / 256) ^ m * (Nat.factorial N : ℝ) := by
          rw [Nat.choose_symm (by omega : r ≤ n), mul_assoc]
  -- Bound `n.choose r * (1 - 1 / 256) ^ m ≤ 2 ^ (-n / 300)` via binary entropy.
  have hchoose_le : (n.choose r : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy (1 / 65536)) := by
    have hr_le : (r : ℝ) ≤ (1 : ℝ) / 65536 * (n : ℝ) := by
      have : 65536 * r ≤ n := Nat.mul_div_le n 65536
      have h' : (65536 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hsum := Cslib.sum_choose_le_exp_mul_binEntropy (n := n) (r := r) (α := (1 : ℝ) / 65536)
      (by norm_num) (by norm_num) hr_le
    have hsingle : (n.choose r : ℝ) ≤ ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (n.choose j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self r))
    exact hsingle.trans hsum
  have hent_le : Real.binEntropy (1 / 65536) ≤ (17 : ℝ) / 65536 := by
    have h1 := Cslib.binEntropy_le_mul_log_exp_one_div (y := (1 : ℝ) / 65536) (by norm_num)
      (by norm_num)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_eq : Real.log (Real.exp 1 / ((1 : ℝ) / 65536)) = 1 + 16 * Real.log 2 := by
      rw [show Real.exp 1 / ((1 : ℝ) / 65536) = Real.exp 1 * 65536 by ring,
        Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp,
        show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [hlog_eq] at h1
    linarith
  have hpow_le : (1 - (1 : ℝ) / 256) ^ m ≤ Real.exp (-(1 : ℝ) / 256 * (m : ℝ)) := by
    have hbase : 1 - (1 : ℝ) / 256 ≤ Real.exp (-(1 : ℝ) / 256) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 256)
      linarith
    calc (1 - (1 : ℝ) / 256) ^ m
        ≤ (Real.exp (-(1 : ℝ) / 256)) ^ m := pow_le_pow_left₀ (by norm_num) hbase m
      _ = Real.exp ((m : ℝ) * (-(1 : ℝ) / 256)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(1 : ℝ) / 256 * (m : ℝ)) := by ring_nf
  have hm_ge : (65535 : ℝ) / 65536 * (n : ℝ) ≤ (m : ℝ) := by
    have hr_le : (r : ℝ) ≤ (1 : ℝ) / 65536 * (n : ℝ) := by
      have : 65536 * r ≤ n := Nat.mul_div_le n 65536
      have h' : (65536 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hm_eq : (m : ℝ) = (n : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ n)]
    linarith
  have hexp_le : (n.choose r : ℝ) * (1 - (1 : ℝ) / 256) ^ m ≤ (2 : ℝ) ^ (-(n : ℝ) / 300) := by
    have h1 : (n.choose r : ℝ) * (1 - (1 : ℝ) / 256) ^ m ≤
        Real.exp ((n : ℝ) * ((17 : ℝ) / 65536) + (-(1 : ℝ) / 256) * (m : ℝ)) := by
      calc (n.choose r : ℝ) * (1 - (1 : ℝ) / 256) ^ m
          ≤ Real.exp ((n : ℝ) * Real.binEntropy (1 / 65536)) *
              Real.exp (-(1 : ℝ) / 256 * (m : ℝ)) :=
            mul_le_mul hchoose_le hpow_le (pow_nonneg (by norm_num) m) (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * Real.binEntropy (1 / 65536) + (-(1 : ℝ) / 256) * (m : ℝ)) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp ((n : ℝ) * ((17 : ℝ) / 65536) + (-(1 : ℝ) / 256) * (m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (n : ℝ) * ((17 : ℝ) / 65536) + (-(1 : ℝ) / 256) * (m : ℝ) ≤ -(n : ℝ) / 300 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : Real.exp (-(n : ℝ) / 300) ≤ (2 : ℝ) ^ (-(n : ℝ) / 300) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact (h1.trans (Real.exp_le_exp.mpr h2)).trans h3
  exact hunion_bound.trans (mul_le_mul_of_nonneg_right hexp_le hfac_pos.le)

/-! ### 4. Lemmas 5.2 and 1.4: Universal Low-Discrepancy Distribution -/

/-- Fixed-permutation discrepancy bound: for any permutation `π`, the discrepancy of
`commSpanningTree _ A` conditioned on `π` is at most `2 ^ (-|(goodSubgadgets hle A π)| / 2)`. -/
private theorem fixed_perm_discrepancy_le {n n' : ℕ} (hle : 4 * n + 3 ≤ n')
    (A : Finset (Fin (n' - 1))) (π : Equiv.Perm (Fin (n' - 1)))
    (RA : Finset ({i : Fin (n' - 1) // i ∈ A} → Fin n'))
    (RB : Finset ({i : Fin (n' - 1) // i ∉ A} → Fin n')) :
    |∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n,
      (if (fun i : {i : Fin (n' - 1) // i ∈ A} ↦ embedGadget hle π x y i.1) ∈ RA ∧
          (fun i : {i : Fin (n' - 1) // i ∉ A} ↦ embedGadget hle π x y i.1) ∈ RB then
        Cslib.BitString.signVal (x ⬝ᵥ y) else (0 : ℝ))| ≤
      (4 : ℝ) ^ n * (2 : ℝ) ^ (-((goodSubgadgets hle A π).card : ℝ) / 2) := by
  classical
  let G := goodSubgadgets hle A π
  let g := G.card
  let b := Gᶜ.card
  have hgb : g + b = n := by
    have h := Finset.card_add_card_compl G
    simp only [Fintype.card_fin] at h
    exact h
  let eG : Fin g ≃ {i : Fin n // i ∈ G} := (Fintype.equivOfCardEq (by simp [g])).symm
  let eB : Fin b ≃ {i : Fin n // i ∉ G} :=
    (Fintype.equivOfCardEq (by
      have hb_eq : n - G.card = b := by omega
      simp [Fintype.card_subtype_compl, hb_eq])).symm
  let splitBits : Cslib.BitString n ≃ Cslib.BitString b × Cslib.BitString g :=
    { toFun := fun x ↦ (fun j ↦ x (eB j).1, fun j ↦ x (eG j).1)
      invFun := fun p i ↦ if hi : i ∈ G then p.2 (eG.symm ⟨i, hi⟩) else p.1 (eB.symm ⟨i, hi⟩)
      left_inv := fun x ↦ by
        funext i
        by_cases hi : i ∈ G <;> simp [hi]
      right_inv := fun ⟨u1, u2⟩ ↦ by
        ext j
        · simp [(eB j).2]
        · simp [(eG j).2] }
  have hdot_split : ∀ (u1 v1 : Cslib.BitString b) (u2 v2 : Cslib.BitString g),
      splitBits.symm (u1, u2) ⬝ᵥ splitBits.symm (v1, v2) = (u1 ⬝ᵥ v1) + (u2 ⬝ᵥ v2) := by
    intro u1 v1 u2 v2
    change ∑ i : Fin n, splitBits.symm (u1, u2) i * splitBits.symm (v1, v2) i = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G)]
    have hG_sum : ∑ i ∈ Finset.univ.filter (· ∈ G),
        splitBits.symm (u1, u2) i * splitBits.symm (v1, v2) i = u2 ⬝ᵥ v2 := by
      refine Finset.sum_bij (fun i hi ↦ eG.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (eG.symm.injective h))
        (fun j _ ↦ ⟨(eG j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eG j).2⟩, by simp⟩)
        (fun i hi ↦ by
          have hmem : i ∈ G := (Finset.mem_filter.mp hi).2
          simp [splitBits, hmem])
    have hB_sum : ∑ i ∈ Finset.univ.filter (· ∉ G),
        splitBits.symm (u1, u2) i * splitBits.symm (v1, v2) i = u1 ⬝ᵥ v1 := by
      refine Finset.sum_bij (fun i hi ↦ eB.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (eB.symm.injective h))
        (fun j _ ↦ ⟨(eB j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eB j).2⟩, by simp⟩)
        (fun i hi ↦ by
          have hnot : i ∉ G := (Finset.mem_filter.mp hi).2
          simp [splitBits, hnot])
    rw [hG_sum, hB_sum, add_comm]
  -- Reindex outer sums by `splitBits.symm`.
  have hreidx : ∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n,
        (if (fun i : {i : Fin (n' - 1) // i ∈ A} ↦ embedGadget hle π x y i.1) ∈ RA ∧
            (fun i : {i : Fin (n' - 1) // i ∉ A} ↦ embedGadget hle π x y i.1) ∈ RB then
          Cslib.BitString.signVal (x ⬝ᵥ y) else (0 : ℝ)) =
      ∑ u1 : Cslib.BitString b, ∑ v1 : Cslib.BitString b,
        ∑ u2 : Cslib.BitString g, ∑ v2 : Cslib.BitString g,
          (if (fun i : {i : Fin (n' - 1) // i ∈ A} ↦
                embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RA ∧
              (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
                embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RB then
            Cslib.BitString.signVal ((u1 ⬝ᵥ v1) + (u2 ⬝ᵥ v2)) else (0 : ℝ)) := by
    rw [← Equiv.sum_comp splitBits.symm, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext u1; arg 2; ext u2
      rw [← Equiv.sum_comp splitBits.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u1 _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v1 _ ↦ Finset.sum_congr rfl fun u2 _ ↦
      Finset.sum_congr rfl fun v2 _ ↦ by rw [hdot_split]
  -- Bound each fixed `(u1, v1)` inner sum by `4 ^ g * 2 ^ (-g / 2)`.
  have hinner : ∀ (u1 v1 : Cslib.BitString b),
      |∑ u2 : Cslib.BitString g, ∑ v2 : Cslib.BitString g,
        (if (fun i : {i : Fin (n' - 1) // i ∈ A} ↦
              embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RA ∧
            (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
              embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RB then
          Cslib.BitString.signVal ((u1 ⬝ᵥ v1) + (u2 ⬝ᵥ v2)) else (0 : ℝ))| ≤
        (4 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 2) := by
    intro u1 v1
    let zero_g : Cslib.BitString g := fun _ ↦ false
    let RA' : Finset (Cslib.BitString g) := Finset.univ.filter fun u2 ↦
      (fun i : {i : Fin (n' - 1) // i ∈ A} ↦
        embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, zero_g)) i.1) ∈ RA
    let RB' : Finset (Cslib.BitString g) := Finset.univ.filter fun v2 ↦
      (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
        embedGadget hle π (splitBits.symm (u1, zero_g)) (splitBits.symm (v1, v2)) i.1) ∈ RB
    have hfactor : ∀ (u2 v2 : Cslib.BitString g),
        ((fun i : {i : Fin (n' - 1) // i ∈ A} ↦
            embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RA ∧
         (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
            embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RB) ↔
        (u2 ∈ RA' ∧ v2 ∈ RB') := by
      intro u2 v2
      have hA_eq : (fun i : {i : Fin (n' - 1) // i ∈ A} ↦
            embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) =
          (fun i : {i : Fin (n' - 1) // i ∈ A} ↦
            embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, zero_g)) i.1) := by
        funext ⟨v, hv⟩
        exact (good_perm_factorizes hle A π (splitBits.symm (u1, u2)) (splitBits.symm (u1, u2))
          (splitBits.symm (v1, v2)) (splitBits.symm (v1, zero_g))
          (fun _ _ ↦ rfl) (fun i hi ↦ by have hi' : i ∉ G := hi; simp [splitBits, hi'])).1 v hv
      have hB_eq : (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
            embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) =
          (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
            embedGadget hle π (splitBits.symm (u1, zero_g)) (splitBits.symm (v1, v2)) i.1) := by
        funext ⟨v, hv⟩
        exact (good_perm_factorizes hle A π (splitBits.symm (u1, u2)) (splitBits.symm (u1, zero_g))
          (splitBits.symm (v1, v2)) (splitBits.symm (v1, v2))
          (fun i hi ↦ by have hi' : i ∉ G := hi; simp [splitBits, hi']) (fun _ _ ↦ rfl)).2 v hv
      simp only [RA', RB', Finset.mem_filter, Finset.mem_univ, true_and, hA_eq, hB_eq]
    have hsign_mul : ∀ a' b' : Bool,
        Cslib.BitString.signVal (a' + b') =
          Cslib.BitString.signVal a' * Cslib.BitString.signVal b' := fun a' b' ↦ by
      have hadd : ∀ x y : Bool, x + y = xor x y := by decide
      rw [hadd]
      cases a' <;> cases b' <;> norm_num [Cslib.BitString.signVal]
    have hrect_eq : ∑ u2 : Cslib.BitString g, ∑ v2 : Cslib.BitString g,
          (if (fun i : {i : Fin (n' - 1) // i ∈ A} ↦
                embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RA ∧
              (fun i : {i : Fin (n' - 1) // i ∉ A} ↦
                embedGadget hle π (splitBits.symm (u1, u2)) (splitBits.symm (v1, v2)) i.1) ∈ RB then
            Cslib.BitString.signVal ((u1 ⬝ᵥ v1) + (u2 ⬝ᵥ v2)) else (0 : ℝ)) =
        Cslib.BitString.signVal (u1 ⬝ᵥ v1) *
          ∑ u2 ∈ RA', ∑ v2 ∈ RB', Cslib.BitString.signVal (u2 ⬝ᵥ v2) := by
      simp_rw [hfactor, hsign_mul]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u2 _ ↦ ?_
      by_cases hu2 : u2 ∈ RA'
      · have hRA_mem := (Finset.mem_filter.mp hu2).2
        rw [ite_eq_left hRA_mem, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v2 _ ↦ ?_
        by_cases hv2 : v2 ∈ RB'
        · have hRB_mem := (Finset.mem_filter.mp hv2).2
          rw [ite_eq_left ⟨hu2, hv2⟩, ite_eq_left hRB_mem]
        · have hRB_not : ¬ ((fun i : {i : Fin (n' - 1) // i ∉ A} ↦
              embedGadget hle π (splitBits.symm (u1, zero_g))
                (splitBits.symm (v1, v2)) i.1) ∈ RB) :=
            fun h ↦ hv2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [ite_eq_right (fun h ↦ hv2 h.2), ite_eq_right hRB_not]
      · have hRA_not : ¬ ((fun i : {i : Fin (n' - 1) // i ∈ A} ↦
            embedGadget hle π (splitBits.symm (u1, u2))
              (splitBits.symm (v1, zero_g)) i.1) ∈ RA) :=
          fun h ↦ hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hRA_not]
        refine Finset.sum_eq_zero fun v2 _ ↦ ?_
        simp [hu2]
    rw [hrect_eq, abs_mul, Cslib.BitString.abs_signVal, one_mul]
    have hdisc := abs_sum_le_discrepancy
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString g × Cslib.BitString g))
      (fun u2 v2 ↦ u2 ⬝ᵥ v2) RA' RB'
    have hcard_prod : (Fintype.card (Cslib.BitString g × Cslib.BitString g) : ℝ) = (4 : ℝ) ^ g := by
      rw [Fintype.card_prod, Cslib.BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_pow]
      norm_num
    have hmass : ∀ u2 v2,
        ((Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString g × Cslib.BitString g))
          (u2, v2)).toReal = ((4 : ℝ) ^ g)⁻¹ := fun u2 v2 ↦ by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        hcard_prod]
    simp_rw [hmass, ← Finset.mul_sum] at hdisc
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((4 : ℝ) ^ g)⁻¹)] at hdisc
    have h1 := hdisc.trans (ip_discrepancy_le g)
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ g := by positivity
    calc |∑ u2 ∈ RA', ∑ v2 ∈ RB', Cslib.BitString.signVal (u2 ⬝ᵥ v2)|
        = (4 : ℝ) ^ g * (((4 : ℝ) ^ g)⁻¹ *
            |∑ u2 ∈ RA', ∑ v2 ∈ RB', Cslib.BitString.signVal (u2 ⬝ᵥ v2)|) := by
          field_simp
      _ ≤ (4 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 2) := mul_le_mul_of_nonneg_left h1 hpos4.le
  rw [hreidx]
  calc |∑ u1 : Cslib.BitString b, ∑ v1 : Cslib.BitString b,
          ∑ u2 : Cslib.BitString g, ∑ v2 : Cslib.BitString g, _|
      ≤ ∑ u1 : Cslib.BitString b, ∑ v1 : Cslib.BitString b,
          |∑ u2 : Cslib.BitString g, ∑ v2 : Cslib.BitString g, _| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _u1 : Cslib.BitString b, ∑ _v1 : Cslib.BitString b,
          (4 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 2) :=
        Finset.sum_le_sum fun u1 _ ↦ Finset.sum_le_sum fun v1 _ ↦ hinner u1 v1
    _ = ((2 : ℝ) ^ b) * ((2 : ℝ) ^ b) * ((4 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ) / 2)) := by
        simp [mul_assoc]
    _ = (4 : ℝ) ^ n * (2 : ℝ) ^ (-(g : ℝ) / 2) := by
        have h4b : (2 : ℝ) ^ b * (2 : ℝ) ^ b = (4 : ℝ) ^ b := by rw [← mul_pow]; norm_num
        rw [h4b, ← mul_assoc, ← pow_add, add_comm b g, hgb]

/-- **Lemma 5.2 (`lem:variable-dist`)**: Under the universal distribution `universalDist hle`
with `n ≥ 1` and `48 * n + 1 ≤ n'`, the best-partition discrepancy of `completeSpanningTreePoly`
over all nearly-balanced partitions is at most `2 ^ (-n / 300) + 2 ^ (-n / 131072)`. -/
theorem universal_dist_discrepancy_le {n n' : ℕ} (hn : 0 < n) (h48 : 48 * n + 1 ≤ n') :
    bestPartitionDiscrepancy (universalDist (by omega : 4 * n + 3 ≤ n'))
        (completeSpanningTreePoly (by omega : 0 < n')) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 300) + (2 : ℝ) ^ (-(n : ℝ) / 131072) := by
  classical
  have hle : 4 * n + 3 ≤ n' := by omega
  have hn' : 0 < n' := by omega
  set Δ := universalDist hle
  refine bestPartitionDiscrepancy_le_of_forall (by omega) Δ _ fun A hA ↦ ?_
  obtain ⟨RA, RB, hRA⟩ := exists_abs_sum_eq_discrepancy (splitPMF A Δ)
    (commFunc (completeSpanningTreePoly hn') A)
  rw [← hRA]
  let N := n' - 1
  set Ω := Equiv.Perm (Fin N) × Cslib.BitString n × Cslib.BitString n
  have hcardΩ : (Fintype.card Ω : ℝ) = (Nat.factorial N : ℝ) * (4 : ℝ) ^ n := by
    simp only [Ω, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Cslib.BitString.card]
    push_cast
    rw [← mul_pow]
    norm_num
  have hcardΩ_pos : (0 : ℝ) < Fintype.card Ω := by
    rw [hcardΩ]; exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (by positivity)
  -- Express the rectangle sum directly as an average over `(π, x, y) ∈ Ω`.
  have hsum_Ω : ∑ τ ∈ RA, ∑ θ ∈ RB,
        (splitPMF A Δ (τ, θ)).toReal *
          Cslib.BitString.signVal (commFunc (completeSpanningTreePoly hn') A τ θ) =
      ((Nat.factorial N : ℝ) * (4 : ℝ) ^ n)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), ∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n,
          (if (fun i : {i : Fin N // i ∈ A} ↦ embedGadget hle π x y i.1) ∈ RA ∧
              (fun i : {i : Fin N // i ∉ A} ↦ embedGadget hle π x y i.1) ∈ RB then
            Cslib.BitString.signVal (x ⬝ᵥ y) else (0 : ℝ)) := by
    let embPair : Ω → ({i : Fin N // i ∈ A} → Fin n') × ({i : Fin N // i ∉ A} → Fin n') :=
      fun t ↦ splitFunEquiv A (embedGadget hle t.1 t.2.1 t.2.2)
    have hsplit_map : splitPMF A Δ = (Cslib.Probability.PMF.uniformOfFintype Ω).map embPair := by
      rw [splitPMF_eq_map]
      dsimp only [Δ]
      rw [universalDist_eq_map, PMF.map_comp]
      rfl
    have hmass : ∀ τ θ, (splitPMF A Δ (τ, θ)).toReal =
        ((Fintype.card Ω : ℝ))⁻¹ *
          ((Finset.univ.filter fun t : Ω ↦ embPair t = (τ, θ)).card : ℝ) := by
      intro τ θ
      rw [hsplit_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ ↦ by
        split_ifs
        · exact (Cslib.Probability.PMF.uniformOfFintype Ω).apply_ne_top t
        · exact ENNReal.zero_ne_top)]
      simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
      trans ∑ t ∈ Finset.univ.filter (fun t : Ω ↦ embPair t = (τ, θ)),
          ((Cslib.Probability.PMF.uniformOfFintype Ω) t).toReal
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h : embPair t = (τ, θ)
        · rw [ite_eq_left h.symm, ite_eq_left h]
        · rw [ite_eq_right (fun h' ↦ h h'.symm), ite_eq_right h]
      · have hpt : ∀ t : Ω, ((Cslib.Probability.PMF.uniformOfFintype Ω) t).toReal =
            ((Fintype.card Ω : ℝ))⁻¹ := fun t ↦ by
          rw [Cslib.Probability.PMF.uniformOfFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hmass]
    rw [← hcardΩ, ← Finset.sum_product']
    have hpull : ∑ p ∈ RA ×ˢ RB,
          ((Fintype.card Ω : ℝ))⁻¹ *
            ((Finset.univ.filter fun t : Ω ↦ embPair t = p).card : ℝ) *
            Cslib.BitString.signVal (commFunc (completeSpanningTreePoly hn') A p.1 p.2) =
        ((Fintype.card Ω : ℝ))⁻¹ *
          ∑ t ∈ Finset.univ.filter (fun t : Ω ↦ embPair t ∈ RA ×ˢ RB),
            Cslib.BitString.signVal (commFunc (completeSpanningTreePoly hn') A
              (embPair t).1 (embPair t).2) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun t : Ω ↦ embPair t ∈ RA ×ˢ RB))
        (t := RA ×ˢ RB) (g := embPair)
        (f := fun t : Ω ↦ Cslib.BitString.signVal
          (commFunc (completeSpanningTreePoly hn') A (embPair t).1 (embPair t).2))
        (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mul_assoc]
      congr 1
      have hfilt : (Finset.univ.filter (fun t : Ω ↦ embPair t ∈ RA ×ˢ RB)).filter
            (fun t : Ω ↦ embPair t = p) =
          Finset.univ.filter (fun t : Ω ↦ embPair t = p) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hp, h⟩⟩
      rw [hfilt]
      have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Ω ↦ embPair t = p),
            Cslib.BitString.signVal (commFunc (completeSpanningTreePoly hn') A
              (embPair t).1 (embPair t).2) =
          ∑ _t ∈ Finset.univ.filter (fun t : Ω ↦ embPair t = p),
            Cslib.BitString.signVal (commFunc (completeSpanningTreePoly hn') A p.1 p.2) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hpull]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hval : commFunc (completeSpanningTreePoly hn') A
        (embPair (π, x, y)).1 (embPair (π, x, y)).2 = x ⬝ᵥ y := by
      rw [← commSpanningTree_eq_commFunc]
      apply Bool.eq_iff_iff.mpr
      rw [commSpanningTree_eq_true_iff]
      have hcomb : combineMaps A (embPair (π, x, y)).1 (embPair (π, x, y)).2 =
          embedGadget hle π x y := by
        rw [← splitFunEquiv_symm_apply]
        exact (splitFunEquiv A).symm_apply_apply (embedGadget hle π x y)
      rw [hcomb]
      exact isSpanningTreeMap_embedGadget_iff hn hle π x y
    rw [hval]
    simp only [embPair, splitFunEquiv_apply, Finset.mem_product]
    split_ifs <;> rfl
  have hinv_pos : (0 : ℝ) < ((Nat.factorial N : ℝ) * (4 : ℝ) ^ n)⁻¹ := by positivity
  rw [hsum_Ω, abs_mul, abs_of_pos hinv_pos]
  -- Split the sum over `π` into bad permutations and good permutations.
  let BadP := Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
    65536 * (goodSubgadgets hle A π).card < n
  let GoodP := Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦
    ¬ 65536 * (goodSubgadgets hle A π).card < n
  have htri : |∑ π : Equiv.Perm (Fin N), ∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n,
        (if (fun i : {i : Fin N // i ∈ A} ↦ embedGadget hle π x y i.1) ∈ RA ∧
            (fun i : {i : Fin N // i ∉ A} ↦ embedGadget hle π x y i.1) ∈ RB then
          Cslib.BitString.signVal (x ⬝ᵥ y) else (0 : ℝ))| ≤
      (BadP.card : ℝ) * (4 : ℝ) ^ n +
      (GoodP.card : ℝ) * ((4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 131072)) := by
    have h1 := Finset.abs_sum_le_sum_abs
      (fun π : Equiv.Perm (Fin N) ↦ ∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n,
        (if (fun i : {i : Fin N // i ∈ A} ↦ embedGadget hle π x y i.1) ∈ RA ∧
            (fun i : {i : Fin N // i ∉ A} ↦ embedGadget hle π x y i.1) ∈ RB then
          Cslib.BitString.signVal (x ⬝ᵥ y) else (0 : ℝ))) Finset.univ
    refine h1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Equiv.Perm (Fin N) ↦ 65536 * (goodSubgadgets hle A π).card < n)]
    refine add_le_add ?_ ?_
    · calc ∑ π ∈ BadP, |∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n, _|
          ≤ ∑ _π ∈ BadP, (4 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun π _ ↦ ?_
            calc |∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n, _|
                ≤ ∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n, (1 : ℝ) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_))
                  split_ifs
                  · rw [Cslib.BitString.abs_signVal]
                  · simp
              _ = (4 : ℝ) ^ n := by
                  simp only [Finset.sum_const, Finset.card_univ, Cslib.BitString.card,
                    nsmul_eq_mul, mul_one]
                  push_cast
                  rw [← mul_pow]
                  norm_num
        _ = (BadP.card : ℝ) * (4 : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ π ∈ GoodP, |∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n, _|
          ≤ ∑ _π ∈ GoodP, (4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 131072) := by
            refine Finset.sum_le_sum fun π hπ ↦ ?_
            have hge : n ≤ 65536 * (goodSubgadgets hle A π).card := by
              have := (Finset.mem_filter.mp hπ).2; omega
            have hge_r : (n : ℝ) ≤ 65536 * ((goodSubgadgets hle A π).card : ℝ) := by
              exact_mod_cast hge
            have hexp : -((goodSubgadgets hle A π).card : ℝ) / 2 ≤ -(n : ℝ) / 131072 := by
              linarith
            exact (fixed_perm_discrepancy_le hle A π RA RB).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity))
        _ = (GoodP.card : ℝ) * ((4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 131072)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hgood_le : (GoodP.card : ℝ) ≤ (Nat.factorial N : ℝ) := by
    have : GoodP.card ≤ Fintype.card (Equiv.Perm (Fin N)) := Finset.card_le_univ _
    rw [Fintype.card_perm, Fintype.card_fin] at this
    exact_mod_cast this
  have hbad_prob := prob_bad_perm_le hn h48 A hA
  have hfac_pos : (0 : ℝ) < Nat.factorial N := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  calc ((Nat.factorial N : ℝ) * (4 : ℝ) ^ n)⁻¹ * |∑ π : Equiv.Perm (Fin N), _|
      ≤ ((Nat.factorial N : ℝ) * (4 : ℝ) ^ n)⁻¹ *
          ((BadP.card : ℝ) * (4 : ℝ) ^ n +
            (GoodP.card : ℝ) * ((4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 131072))) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (BadP.card : ℝ) / (Nat.factorial N : ℝ) +
          ((GoodP.card : ℝ) / (Nat.factorial N : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) / 131072) := by
        field_simp
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 300) + 1 * (2 : ℝ) ^ (-(n : ℝ) / 131072) := by
        refine add_le_add hbad_prob ?_
        exact mul_le_mul_of_nonneg_right ((div_le_one hfac_pos).mpr hgood_le) (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ) / 300) + (2 : ℝ) ^ (-(n : ℝ) / 131072) := by rw [one_mul]

/-- **Lemma 1.4 (`lem:variable-dist-intro`)**: There exist universal constants `c > 0` and `N₀`
such that for all `n' ≥ N₀`, there is a universal distribution `Δ` on `Fin (n' - 1) → Fin n'`
under which the best-partition discrepancy of `completeSpanningTreePoly` is at most
`2 ^ (-c * n')`. -/
theorem exists_universal_dist_spanning_tree :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (n' : ℕ) (hn' : 0 < n'), N₀ ≤ n' →
        ∃ Δ : PMF (Fin (n' - 1) → Fin n'),
          bestPartitionDiscrepancy Δ (completeSpanningTreePoly hn') ≤
            (2 : ℝ) ^ (-c * (n' : ℝ)) := by
  refine ⟨(1 : ℝ) / 20000000, 10000000, by norm_num, ?_⟩
  intro n' hn' hN
  let n : ℕ := (n' - 1) / 48
  have hn_pos : 0 < n := by omega
  have h48 : 48 * n + 1 ≤ n' := by omega
  refine ⟨universalDist (by omega : 4 * n + 3 ≤ n'), ?_⟩
  have hdisc := universal_dist_discrepancy_le hn_pos h48
  have h1 : (2 : ℝ) ^ (-(n : ℝ) / 300) ≤ (2 : ℝ) ^ (-(n : ℝ) / 131072) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 131072) ≤
      (2 : ℝ) ^ (-((1 : ℝ) / 20000000) * (n' : ℝ)) := by
    have hmul : (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 131072) = (2 : ℝ) ^ (1 + -(n : ℝ) / 131072) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hmul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn_lo : (n' : ℝ) - 48 ≤ 48 * (n : ℝ) := by
      have : n' - 48 ≤ 48 * n := by omega
      have h' : ((n' - 48 : ℕ) : ℝ) ≤ 48 * (n : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'
      simpa using h'
    have hN_r : (10000000 : ℝ) ≤ n' := by exact_mod_cast hN
    linarith
  linarith

end UniversalDistribution

end Papers.arxiv_2109_06941
