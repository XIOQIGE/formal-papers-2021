module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPBoundaryPatch

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity and Binomial Grid Mean Bounds for 2D Euclidean TSP

This module proves continuity, measurability, and integrability of the finite-sample Euclidean TSP
cost `tspCostFin n`, defines the expected TSP cost `tspMean n` of `n` i.i.d. uniform points in
`[0, 1]²`, and proves exact binomial `m × m` grid subadditivity and boundary-patching
superadditivity for `tspMean n`.

## Main definitions

- `tspCostFin`: optimal TSP cost of the point set `{x 0, ..., x (n - 1)}`.
- `tspMean`: expected TSP cost of `n` i.i.d. uniform points in `[0, 1]²`.
- `binomAvg`: average of a sequence `f : ℕ → ℝ` against `Binomial(n, 1 / m²)`.

## Main results

- `continuous_tspCostFin` and `measurable_tspCostFin`: continuity and measurability of `tspCostFin`.
- `tspMean_mono`, `tspMean_sub_le`, `abs_tspMean_sub_le`: monotonicity and square-root stability of
  `tspMean`.
- `tspMean_grid_subadd` and `tspMean_grid_superadd`: exact binomial grid sub- and superadditivity.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat Pointwise

public section

namespace Papers.arxiv_2109_06958

section ContinuityAndMean

/-- Optimal TSP tour cost of the finite point set `{x 0, ..., x (n - 1)}` in `ℝ²`. -/
noncomputable def tspCostFin (n : ℕ) (x : Fin n → Plane) : ℝ :=
  tspCost (Finset.univ.image x)

theorem tspCostFin_eq (n : ℕ) (x : Fin n → Plane) :
    tspCostFin n x = tspCost (Finset.univ.image x) := by rw [tspCostFin]

theorem tspCostFin_nonneg (n : ℕ) (x : Fin n → Plane) : 0 ≤ tspCostFin n x :=
  tspCost_nonneg _

theorem tspCostFin_le_of_mem_unitSquare {n : ℕ} {x : Fin n → Plane}
    (hx : ∀ i, x i ∈ unitSquare) :
    tspCostFin n x ≤ 3 * Real.sqrt (n : ℝ) + 6 := by
  rw [tspCostFin_eq]
  have h1 := tspCost_unitSquare_le (S := Finset.univ.image x) (fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hx i)
  have hcard : ((Finset.univ.image x).card : ℝ) ≤ (n : ℝ) := by
    have : (Finset.univ.image x).card ≤ n := by
      calc (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_image_le
        _ = n := Finset.card_fin n
    exact_mod_cast this
  have hsq : Real.sqrt ((Finset.univ.image x).card : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt hcard
  linarith

private def squashAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then squashAdj (b :: rest) else a :: squashAdj (b :: rest)

private theorem squashAdj_ne_nil {α : Type*} [DecidableEq α] :
    ∀ (b : α) (bs : List α), squashAdj (b :: bs) ≠ [] := by
  intro b bs
  induction bs generalizing b with
  | nil => simp [squashAdj]
  | cons c cs ih =>
    unfold squashAdj
    split_ifs
    · exact ih c
    · simp

private theorem head_squashAdj {α : Type*} [DecidableEq α] :
    ∀ (b : α) (bs : List α), (squashAdj (b :: bs)).head (squashAdj_ne_nil b bs) = b := by
  intro b bs
  induction bs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    unfold squashAdj
    split_ifs with hbc
    · subst hbc; exact ih b
    · rfl

private theorem getLast_squashAdj {α : Type*} [DecidableEq α] :
    ∀ (b : α) (bs : List α),
      (squashAdj (b :: bs)).getLast (squashAdj_ne_nil b bs) =
        (b :: bs).getLast (List.cons_ne_nil _ _) := by
  intro b bs
  induction bs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    unfold squashAdj
    split_ifs with hbc
    · exact ih c
    · rw [List.getLast_cons (squashAdj_ne_nil c cs), ih c]; rfl

private theorem pathCost_squashAdj {X : Type*} [PseudoMetricSpace X] [DecidableEq X] :
    ∀ l : List X, pathCost (squashAdj l) = pathCost l := by
  intro l
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      unfold squashAdj
      split_ifs with hab
      · subst hab; rw [ih, pathCost_cons_cons, dist_self, zero_add]
      · obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (squashAdj_ne_nil b bs)
        have hu_eq : u = b := by
          have := head_squashAdj b bs; simpa [hu] using this
        rw [hu, hu_eq] at ih ⊢
        rw [pathCost_cons_cons, pathCost_cons_cons, ih]

private theorem cycleCost_squashAdj {X : Type*} [PseudoMetricSpace X] [DecidableEq X] :
    ∀ l : List X, cycleCost (squashAdj l) = cycleCost l := by
  intro l
  cases l with
  | nil => rfl
  | cons a as =>
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (squashAdj_ne_nil a as)
    have hu_eq : u = a := by
      have := head_squashAdj a as; simpa [hu] using this
    have hlast : (u :: us).getLast (List.cons_ne_nil _ _) =
        (a :: as).getLast (List.cons_ne_nil _ _) := by
      simpa [hu] using getLast_squashAdj a as
    have hpath : pathCost (u :: us) = pathCost (a :: as) := by
      rw [← hu]; exact pathCost_squashAdj (a :: as)
    rw [hu, cycleCost_eq_pathCost_append_head, cycleCost_eq_pathCost_append_head,
      pathCost_cons_append_singleton, pathCost_cons_append_singleton, hpath, hlast, hu_eq]

private theorem mem_squashAdj_iff {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ squashAdj l ↔ a ∈ l := by
  intro l
  induction l with
  | nil => simp [squashAdj]
  | cons x xs ih =>
    cases xs with
    | nil => simp [squashAdj]
    | cons y ys =>
      unfold squashAdj
      split_ifs with hxy
      · subst hxy; rw [ih]; simp
      · simp [ih]

private theorem pairwise_lt_squashAdj :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (squashAdj l).Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; simp [squashAdj]
  | cons x xs ih =>
    cases xs with
    | nil => intro _; simp [squashAdj]
    | cons y ys =>
      intro hpw
      have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
      have htail : (y :: ys).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      unfold squashAdj
      split_ifs with heq
      · exact ih htail
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih htail⟩
        rw [mem_squashAdj_iff] at hz
        have hxz : x ≤ z := (List.pairwise_cons.mp hpw).1 z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · omega
        · have hyz : y ≤ z := (List.pairwise_cons.mp htail).1 z hzs
          omega

private theorem list_eq_range_of_pairwise_lt :
    ∀ (m : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ r, r ∈ l ↔ r < m) → l = List.range m := by
  intro m l hpw hmem
  have h1 : ∀ k : ℕ, (hk : k ≤ m) → ∀ (u : List ℕ), u.Pairwise (· < ·) →
      (∀ r, r ∈ u ↔ m - k ≤ r ∧ r < m) → u = (List.range k).map (· + (m - k)) := by
    intro k
    induction k with
    | zero =>
      intro _ u _ hu
      cases u with
      | nil => simp
      | cons a _ => exfalso; have := (hu a).mp List.mem_cons_self; omega
    | succ k ih =>
      intro hk u hu_pw hu_mem
      cases u with
      | nil =>
        exfalso
        have : m - (k + 1) ∈ ([] : List ℕ) := (hu_mem _).mpr ⟨le_rfl, by omega⟩
        simp at this
      | cons a as =>
        have ha_mem := (hu_mem a).mp List.mem_cons_self
        have ha_eq : a = m - (k + 1) := by
          by_contra hne
          have hmem_min : m - (k + 1) ∈ a :: as := (hu_mem _).mpr ⟨le_rfl, by omega⟩
          rcases List.mem_cons.mp hmem_min with h0 | htail
          · exact hne h0.symm
          · have hlt := (List.pairwise_cons.mp hu_pw).1 _ htail; omega
        subst ha_eq
        have has_mem : ∀ r, r ∈ as ↔ m - k ≤ r ∧ r < m := by
          intro r
          constructor
          · intro hr
            have h1 := (hu_mem r).mp (List.mem_cons_of_mem _ hr)
            have hlt := (List.pairwise_cons.mp hu_pw).1 r hr
            omega
          · intro ⟨hlo, hhi⟩
            have h1 := (hu_mem r).mpr ⟨by omega, hhi⟩
            rcases List.mem_cons.mp h1 with rfl | hr
            · omega
            · exact hr
        have has_eq := ih (by omega) as (List.pairwise_cons.mp hu_pw).2 has_mem
        rw [has_eq]
        have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            cases idx with
            | zero => simp
            | succ j => simp
        rw [hrange, List.map_cons, zero_add, List.map_map]
        congr 1
        refine List.map_congr_left fun x _ ↦ ?_
        dsimp; omega
  have hfull := h1 m le_rfl l hpw (fun r ↦ by simpa [Nat.sub_self] using hmem r)
  simpa [Nat.sub_self] using hfull

/-- `tspCostFin n` is continuous on `Fin n → Plane`. -/
theorem continuous_tspCostFin (n : ℕ) : Continuous (tspCostFin n) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : tspCostFin 0 = fun _ ↦ 0 := by
      ext x; rw [tspCostFin_eq]; simp
    rw [h0]; exact continuous_const
  · have hformula : ∀ x : Fin n → Plane,
        tspCostFin n x = (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
          (fun σ ↦ cycleCost ((List.finRange n).map fun i ↦ x (σ i))) := by
      intro x
      apply le_antisymm
      · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ ?_
        rw [tspCostFin_eq]
        refine tspCost_le_cycleCost_of_subset fun p hp ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        exact List.mem_map.mpr ⟨σ.symm j, List.mem_finRange _, by simp⟩
      · obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (Finset.univ.image x)
        have ht' := isTSPTour_iff.mp ht
        have ht_ne : t ≠ [] := by
          intro h0
          have hmem : x ⟨0, Nat.pos_of_ne_zero hn⟩ ∈ t :=
            (ht'.2 _).2 (Finset.mem_image_of_mem x (Finset.mem_univ _))
          rw [h0] at hmem; exact List.not_mem_nil hmem
        let idx : Fin n → ℕ := fun i ↦ t.idxOf (x i)
        let σ : Equiv.Perm (Fin n) := Tuple.sort idx
        have hmono : Monotone (idx ∘ σ) := Tuple.monotone_sort idx
        let idxs : List ℕ := (List.finRange n).map (idx ∘ σ)
        have hidxs_pw : idxs.Pairwise (· ≤ ·) :=
          (List.pairwise_lt_finRange n).map (idx ∘ σ) (fun _ _ h ↦ hmono (le_of_lt h))
        have hidxs_mem : ∀ r, r ∈ idxs ↔ r < t.length := by
          intro r
          constructor
          · intro hr
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
            exact List.idxOf_lt_length_iff.mpr
              ((ht'.2 _).2 (Finset.mem_image_of_mem x (Finset.mem_univ _)))
          · intro hrt
            have hp_in : t[r] ∈ Finset.univ.image x := (ht'.2 _).1 (List.getElem_mem hrt)
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp_in
            refine List.mem_map.mpr ⟨σ.symm j, List.mem_finRange _, ?_⟩
            simp only [Function.comp_apply, Equiv.apply_symm_apply, idx, hj]
            have hlt_idx : t.idxOf t[r] < t.length :=
              List.idxOf_lt_length_iff.mpr (List.getElem_mem hrt)
            have hget : t[t.idxOf t[r]] = t[r] := List.getElem_idxOf hlt_idx
            exact (List.Nodup.getElem_inj_iff ht'.1).mp hget
        have hsq_eq : squashAdj idxs = List.range t.length :=
          list_eq_range_of_pairwise_lt t.length (squashAdj idxs)
            (pairwise_lt_squashAdj idxs hidxs_pw)
            (fun r ↦ by rw [mem_squashAdj_iff]; exact hidxs_mem r)
        have hdefault : Plane := 0
        have hgetD_eq : ∀ (r : ℕ) (hr : r < t.length), t.getD r hdefault = t[r] := fun r hr ↦ by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        have hmap_eq : (List.finRange n).map (fun i ↦ x (σ i)) =
            idxs.map (fun r ↦ t.getD r hdefault) := by
          simp only [idxs, List.map_map]
          refine List.map_congr_left fun i _ ↦ ?_
          dsimp only [Function.comp_apply, idx]
          have hlt : t.idxOf (x (σ i)) < t.length := List.idxOf_lt_length_iff.mpr
            ((ht'.2 _).2 (Finset.mem_image_of_mem x (Finset.mem_univ _)))
          rw [hgetD_eq _ hlt, List.getElem_idxOf]
        have hsquash_map : ∀ (l : List ℕ), (∀ r ∈ l, r < t.length) →
            squashAdj (l.map fun r ↦ t.getD r hdefault) =
              (squashAdj l).map (fun r ↦ t.getD r hdefault) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as ih =>
            cases as with
            | nil => intro _; rfl
            | cons b bs =>
              intro hlt
              have ha : a < t.length := hlt a List.mem_cons_self
              have hb : b < t.length := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
              have htail : ∀ r ∈ b :: bs, r < t.length := fun r hr ↦
                hlt r (List.mem_cons_of_mem _ hr)
              have hinj : t.getD a hdefault = t.getD b hdefault ↔ a = b := by
                rw [hgetD_eq a ha, hgetD_eq b hb, List.Nodup.getElem_inj_iff ht'.1]
              by_cases hab : a = b
              · simp only [List.map_cons, squashAdj, hab, ↓reduceIte]
                simpa only [List.map_cons] using ih htail
              · have hval : t.getD a hdefault ≠ t.getD b hdefault := mt hinj.mp hab
                simp only [List.map_cons, squashAdj, hval, hab, ↓reduceIte]
                congr 1
                simpa only [List.map_cons] using ih htail
        have hcyc_eq : cycleCost ((List.finRange n).map fun i ↦ x (σ i)) = cycleCost t := by
          rw [hmap_eq, ← cycleCost_squashAdj,
            hsquash_map idxs (fun r hr ↦ (hidxs_mem r).mp hr), hsq_eq]
          have ht_eq : (List.range t.length).map (fun r ↦ t.getD r hdefault) = t := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              simp only [List.getElem_map, List.getElem_range]
              exact hgetD_eq i h2
          rw [ht_eq]
        calc (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
              (fun τ ↦ cycleCost ((List.finRange n).map fun i ↦ x (τ i)))
            ≤ cycleCost ((List.finRange n).map fun i ↦ x (σ i)) :=
              Finset.inf'_le _ (Finset.mem_univ σ)
          _ = cycleCost t := hcyc_eq
          _ = tspCostFin n x := by rw [tspCostFin_eq, hct]
    have hcont_path : ∀ l : List (Fin n),
        Continuous (fun x : Fin n → Plane ↦ pathCost (l.map x)) := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, pathCost_nil]; exact continuous_const
      | cons a as ih =>
        cases as with
        | nil => simp only [List.map_cons, List.map_nil, pathCost_singleton]; exact continuous_const
        | cons b bs =>
          simp only [List.map_cons, pathCost_cons_cons] at ih ⊢
          exact ((continuous_apply a).dist (continuous_apply b)).add ih
    have hcont_cyc : ∀ σ : Equiv.Perm (Fin n),
        Continuous (fun x : Fin n → Plane ↦ cycleCost ((List.finRange n).map fun i ↦ x (σ i))) := by
      intro σ
      have hne : List.finRange n ≠ [] := by simp [hn]
      obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hne
      have heq : (fun x : Fin n → Plane ↦ cycleCost ((List.finRange n).map fun i ↦ x (σ i))) =
          fun x ↦ pathCost (((a :: as) ++ [a]).map (fun i ↦ x (σ i))) := by
        ext x
        rw [ha, List.map_cons, cycleCost_eq_pathCost_append_head]
        simp [List.map_append]
      rw [heq]
      have hcomp : (fun x : Fin n → Plane ↦ pathCost (((a :: as) ++ [a]).map (fun i ↦ x (σ i)))) =
          (fun y : Fin n → Plane ↦ pathCost (((a :: as) ++ [a]).map y)) ∘
            (fun x i ↦ x (σ i)) := rfl
      rw [hcomp]
      exact (hcont_path _).comp (continuous_pi fun i ↦ continuous_apply (σ i))
    have hcont_inf : ∀ (s : Finset (Equiv.Perm (Fin n))) (hs : s.Nonempty),
        Continuous (fun x : Fin n → Plane ↦
          s.inf' hs (fun σ ↦ cycleCost ((List.finRange n).map fun i ↦ x (σ i)))) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton σ => simpa using hcont_cyc σ
      | cons σ t hσ ht ih =>
        have heq : (fun x : Fin n → Plane ↦
            (Finset.cons σ t hσ).inf' ⟨σ, Finset.mem_cons_self _ _⟩
              (fun τ ↦ cycleCost ((List.finRange n).map fun i ↦ x (τ i)))) =
            fun x ↦ min (cycleCost ((List.finRange n).map fun i ↦ x (σ i)))
              (t.inf' ht (fun τ ↦ cycleCost ((List.finRange n).map fun i ↦ x (τ i)))) := by
          ext x; exact Finset.inf'_cons (f :=
            fun τ ↦ cycleCost ((List.finRange n).map fun i ↦ x (τ i))) ht
        rw [heq]
        exact (hcont_cyc σ).min ih
    have heq_fn : tspCostFin n = fun x ↦
        (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
          (fun σ ↦ cycleCost ((List.finRange n).map fun i ↦ x (σ i))) := funext hformula
    rw [heq_fn]
    exact hcont_inf Finset.univ Finset.univ_nonempty

theorem measurable_tspCostFin (n : ℕ) : Measurable (tspCostFin n) :=
  (continuous_tspCostFin n).measurable

/-- Almost surely under the product uniform measure on `[0, 1]²`, every coordinate lies in
`[0, 1]²`. -/
theorem ae_mem_unitSquare_pi (n : ℕ) :
    ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare),
      ∀ i : Fin n, x i ∈ unitSquare := by
  have hprob : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  have hone : ∀ i : Fin n,
      ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare),
        x i ∈ unitSquare := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ uniformMeasure unitSquare) i
    have hae : ∀ᵐ p : Plane ∂uniformMeasure unitSquare, p ∈ unitSquare := by
      rw [ae_iff, uniformMeasure_unitSquare]
      change (volume.restrict unitSquare) unitSquareᶜ = 0
      rw [Measure.restrict_apply measurableSet_unitSquare.compl]
      simp
    exact hmp.quasiMeasurePreserving.ae hae
  exact ae_all_iff.mpr hone

theorem integrable_tspCostFin (n : ℕ) :
    Integrable (tspCostFin n) (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) := by
  have hprob : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  refine Integrable.of_bound (measurable_tspCostFin n).aestronglyMeasurable
    (3 * Real.sqrt (n : ℝ) + 6) ?_
  filter_upwards [ae_mem_unitSquare_pi n] with x hx
  rw [Real.norm_of_nonneg (tspCostFin_nonneg n x)]
  exact tspCostFin_le_of_mem_unitSquare hx

/-- Expected optimal TSP tour length for `n` i.i.d. uniform points in `[0, 1]²`. -/
noncomputable def tspMean (n : ℕ) : ℝ :=
  ∫ x : Fin n → Plane, tspCostFin n x ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)

theorem tspMean_eq (n : ℕ) :
    tspMean n =
      ∫ x : Fin n → Plane, tspCostFin n x ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) :=
  by rw [tspMean]

theorem tspMean_nonneg (n : ℕ) : 0 ≤ tspMean n :=
  integral_nonneg (tspCostFin_nonneg n)

theorem tspMean_le (n : ℕ) : tspMean n ≤ 3 * Real.sqrt (n : ℝ) + 6 := by
  have hprob : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  rw [tspMean_eq]
  calc ∫ x : Fin n → Plane, tspCostFin n x ∂Measure.pi (fun _ ↦ uniformMeasure unitSquare)
      ≤ ∫ _x : Fin n → Plane, (3 * Real.sqrt (n : ℝ) + 6)
          ∂Measure.pi (fun _ ↦ uniformMeasure unitSquare) := by
        refine integral_mono_ae (integrable_tspCostFin n) (integrable_const _) ?_
        filter_upwards [ae_mem_unitSquare_pi n] with x hx
        exact tspCostFin_le_of_mem_unitSquare hx
    _ = 3 * Real.sqrt (n : ℝ) + 6 := by rw [integral_const, probReal_univ, one_smul]

theorem tspMean_mono {m n : ℕ} (hmn : m ≤ n) : tspMean m ≤ tspMean n := by
  have hprob : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  set ν := uniformMeasure unitSquare
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_of_le hmn).symm⟩
  let e : (Fin (m + d) → Plane) ≃ᵐ (Fin m → Plane) × (Fin d → Plane) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + d) ↦ Plane) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ Plane))
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + d) ↦ ν)
      ((Measure.pi fun _ : Fin m ↦ ν).prod (Measure.pi fun _ : Fin d ↦ ν)) := by
    have mp1 := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + d) ↦ ν)
      finSumFinEquiv).symm _
    have mp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin d ↦ ν)
    exact mp1.trans mp2
  have hfst : MeasurePreserving (Prod.fst ∘ e) (Measure.pi fun _ : Fin (m + d) ↦ ν)
      (Measure.pi fun _ : Fin m ↦ ν) :=
    (MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin m ↦ ν)
      (ν := Measure.pi fun _ : Fin d ↦ ν)).comp hmp
  rw [tspMean_eq, tspMean_eq]
  have hint_m : ∫ x, tspCostFin m x ∂Measure.pi (fun _ : Fin m ↦ ν) =
      ∫ x, tspCostFin m (Prod.fst (e x)) ∂Measure.pi (fun _ : Fin (m + d) ↦ ν) := by
    rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable
      (measurable_tspCostFin m).aestronglyMeasurable]
    rfl
  rw [hint_m]
  refine integral_mono
    ((hfst.integrable_comp (measurable_tspCostFin m).aestronglyMeasurable).mpr
      (integrable_tspCostFin m))
    (integrable_tspCostFin (m + d)) fun x ↦ ?_
  rw [tspCostFin_eq, tspCostFin_eq]
  refine tspCost_mono fun p hp ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_image.mpr ⟨finSumFinEquiv (Sum.inl i), Finset.mem_univ _, rfl⟩

theorem tspMean_sub_le {m n : ℕ} (hmn : m ≤ n) :
    tspMean n - tspMean m ≤ 3 * Real.sqrt ((n - m : ℕ) : ℝ) + 10 := by
  have hprob : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  set ν := uniformMeasure unitSquare
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, (Nat.add_sub_of_le hmn).symm⟩
  rw [Nat.add_sub_cancel_left]
  let e : (Fin (m + d) → Plane) ≃ᵐ (Fin m → Plane) × (Fin d → Plane) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + d) ↦ Plane) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ Plane))
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + d) ↦ ν)
      ((Measure.pi fun _ : Fin m ↦ ν).prod (Measure.pi fun _ : Fin d ↦ ν)) :=
    ((MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + d) ↦ ν)
      finSumFinEquiv).symm _).trans
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ ν))
  have hfst : MeasurePreserving (Prod.fst ∘ e) (Measure.pi fun _ : Fin (m + d) ↦ ν)
      (Measure.pi fun _ : Fin m ↦ ν) :=
    (MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin m ↦ ν)
      (ν := Measure.pi fun _ : Fin d ↦ ν)).comp hmp
  have hsnd : MeasurePreserving (Prod.snd ∘ e) (Measure.pi fun _ : Fin (m + d) ↦ ν)
      (Measure.pi fun _ : Fin d ↦ ν) :=
    (MeasureTheory.measurePreserving_snd (μ := Measure.pi fun _ : Fin m ↦ ν)
      (ν := Measure.pi fun _ : Fin d ↦ ν)).comp hmp
  have hle : tspMean (m + d) ≤ tspMean m + tspMean d + 4 := by
    rw [tspMean_eq, tspMean_eq, tspMean_eq]
    have hint_m : ∫ x, tspCostFin m x ∂Measure.pi (fun _ : Fin m ↦ ν) =
        ∫ x, tspCostFin m ((e x).1) ∂Measure.pi (fun _ : Fin (m + d) ↦ ν) := by
      rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable
        (measurable_tspCostFin m).aestronglyMeasurable]
      rfl
    have hint_d : ∫ x, tspCostFin d x ∂Measure.pi (fun _ : Fin d ↦ ν) =
        ∫ x, tspCostFin d ((e x).2) ∂Measure.pi (fun _ : Fin (m + d) ↦ ν) := by
      rw [← hsnd.map_eq, integral_map hsnd.measurable.aemeasurable
        (measurable_tspCostFin d).aestronglyMeasurable]
      rfl
    rw [hint_m, hint_d]
    have hi1 : Integrable (fun x ↦ tspCostFin m (e x).1) (Measure.pi fun _ : Fin (m + d) ↦ ν) :=
      (hfst.integrable_comp (measurable_tspCostFin m).aestronglyMeasurable).mpr
        (integrable_tspCostFin m)
    have hi2 : Integrable (fun x ↦ tspCostFin d (e x).2) (Measure.pi fun _ : Fin (m + d) ↦ ν) :=
      (hsnd.integrable_comp (measurable_tspCostFin d).aestronglyMeasurable).mpr
        (integrable_tspCostFin d)
    have hi12 : Integrable (fun x ↦ tspCostFin m (e x).1 + tspCostFin d (e x).2)
        (Measure.pi fun _ : Fin (m + d) ↦ ν) := hi1.add hi2
    have hconst4 : ∫ _x : Fin (m + d) → Plane, (4 : ℝ) ∂Measure.pi (fun _ ↦ ν) = 4 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst4, ← integral_add hi1 hi2, ← integral_add hi12 (integrable_const (4 : ℝ))]
    refine integral_mono_ae (integrable_tspCostFin (m + d))
      (hi12.add (integrable_const 4)) ?_
    filter_upwards [ae_mem_unitSquare_pi (m + d)] with x hx
    simp only [tspCostFin_eq]
    have hunion : Finset.univ.image x =
        Finset.univ.image (e x).1 ∪ Finset.univ.image (e x).2 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        rcases finSumFinEquiv.surjective k with ⟨i | j, hk⟩
        · left; exact ⟨i, by rw [← hk]; rfl⟩
        · right; exact ⟨j, by rw [← hk]; rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨finSumFinEquiv (Sum.inl i), rfl⟩
        · exact ⟨finSumFinEquiv (Sum.inr j), rfl⟩
    rw [hunion]
    let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
    have hu_toSet : uRect.toSet = unitSquare := by
      ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
    have h1 : ∀ p ∈ Finset.univ.image (e x).1, p ∈ uRect.toSet := fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      rw [hu_toSet]; exact hx (finSumFinEquiv (Sum.inl i))
    have h2 : ∀ p ∈ Finset.univ.image (e x).2, p ∈ uRect.toSet := fun p hp ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      rw [hu_toSet]; exact hx (finSumFinEquiv (Sum.inr j))
    have hu := tspCost_union_le_rect h1 h2
    simp only [uRect] at hu
    linarith
  linarith [tspMean_le d]

theorem abs_tspMean_sub_le (k n : ℕ) :
    |tspMean k - tspMean n| ≤ 3 * Real.sqrt |(k : ℝ) - (n : ℝ)| + 10 := by
  rcases le_total k n with hkn | hnk
  · rw [abs_sub_comm (tspMean k), abs_of_nonneg (sub_nonneg.mpr (tspMean_mono hkn)),
      abs_sub_comm (k : ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn)),
      ← Nat.cast_sub hkn]
    exact tspMean_sub_le hkn
  · rw [abs_of_nonneg (sub_nonneg.mpr (tspMean_mono hnk)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnk)), ← Nat.cast_sub hnk]
    exact tspMean_sub_le hnk

end ContinuityAndMean

section GridBinomialBounds

/-- Average of `f` against `Binomial(n, 1 / m²)`. -/
noncomputable def binomAvg (m n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * f r

/-- Definitional formula for `binomAvg`. -/
theorem binomAvg_eq (m n : ℕ) (f : ℕ → ℝ) :
    binomAvg m n f =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * f r := by
  rw [binomAvg]

private theorem measure_finsetSum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem measurePreserving_pi_subindex {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ t, IsProbabilityMeasure (μ t)] (A : Finset (Fin n)) :
    let eA : Fin A.card ≃ { t : Fin n // t ∈ A } := A.equivFin.symm
    MeasurePreserving (fun (x : Fin n → α) (k : Fin A.card) ↦ x (eA k).1)
      (Measure.pi μ) (Measure.pi fun k : Fin A.card ↦ μ (eA k).1) := by
  intro eA
  have hmeas : Measurable (fun (x : Fin n → α) (k : Fin A.card) ↦ x (eA k).1) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (eA k).1
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin n → α) (k : Fin A.card) ↦ x (eA k).1) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun t : Fin n ↦ if ht : t ∈ A then s (eA.symm ⟨t, ht⟩) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h t
      split_ifs with ht
      · have h1 := h (eA.symm ⟨t, ht⟩)
        simpa using h1
      · trivial
    · intro h k
      have h1 := h (eA k).1
      simp only [(eA k).2, ↓reduceDIte] at h1
      simpa using h1
  rw [hpre, Measure.pi_pi]
  have hprod_split : ∏ t : Fin n, μ t (if ht : t ∈ A then s (eA.symm ⟨t, ht⟩) else Set.univ) =
      ∏ t ∈ A, μ t (if ht : t ∈ A then s (eA.symm ⟨t, ht⟩) else Set.univ) := by
    rw [← Finset.prod_subset (Finset.subset_univ A)]
    intro t _ htA
    simp only [htA, ↓reduceDIte, measure_univ]
  rw [hprod_split]
  refine Finset.prod_bij (fun (t : Fin n) (ht : t ∈ A) ↦ eA.symm ⟨t, ht⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ h
    exact congrArg Subtype.val (eA.symm.injective h)
  · intro k _
    exact ⟨(eA k).1, (eA k).2, Equiv.symm_apply_apply eA k⟩
  · intro t ht
    simp only [ht, ↓reduceDIte]
    have hval : (eA (eA.symm ⟨t, ht⟩)).1 = t := congrArg Subtype.val (Equiv.apply_symm_apply eA _)
    rw [hval]

/-- Half-open `m × m` grid cells partition `[0, 1)²` pairwise disjointly. -/
private theorem gridRect_halfOpen_pairwise_disjoint (m : ℕ) :
    ∀ i₁ j₁ i₂ j₂ : Fin m, (i₁, j₁) ≠ (i₂, j₂) →
      Disjoint (gridRect m i₁ j₁).halfOpen (gridRect m i₂ j₂).halfOpen := by
  intro i₁ j₁ i₂ j₂ hne
  rw [Set.disjoint_left]
  intro p h1 h2
  rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at h1 h2
  have hcoord : ∀ (a b : Fin m) (x : ℝ),
      x ∈ Set.Ico ((a.val : ℝ) / (m : ℝ)) ((a.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) →
      x ∈ Set.Ico ((b.val : ℝ) / (m : ℝ)) ((b.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) → a = b := by
    intro a b x ha hb
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact a.elim0
      exact Nat.cast_pos.mpr this
    have h1 : (a.val : ℝ) < (b.val : ℝ) + 1 := by
      have := lt_of_le_of_lt ha.1 hb.2
      rw [← add_div, div_lt_div_iff_of_pos_right hm_pos] at this; exact this
    have h2 : (b.val : ℝ) < (a.val : ℝ) + 1 := by
      have := lt_of_le_of_lt hb.1 ha.2
      rw [← add_div, div_lt_div_iff_of_pos_right hm_pos] at this; exact this
    have ha1 : a.val < b.val + 1 := by exact_mod_cast h1
    have hb1 : b.val < a.val + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  have hi : i₁ = i₂ := hcoord i₁ i₂ (p 0) h1.1 h2.1
  have hj : j₁ = j₂ := hcoord j₁ j₂ (p 1) h1.2 h2.2
  exact hne (Prod.ext hi hj)

/-- Uniform measure on `[0, 1]²` equals the average of the `m²` uniform measures on the
`m × m` half-open grid cells. -/
private theorem uniformMeasure_unitSquare_eq_gridAvg {m : ℕ} (hm : 1 ≤ m) :
    uniformMeasure unitSquare =
      ENNReal.ofReal (1 / (m : ℝ) ^ 2) •
        ∑ c : Fin m × Fin m, uniformMeasure (gridRect m c.1 c.2).halfOpen := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcell_vol : ∀ c : Fin m × Fin m,
      volume (gridRect m c.1 c.2).halfOpen = ENNReal.ofReal (1 / (m : ℝ) ^ 2) := fun c ↦ by
    rw [Rect.volume_halfOpen, Rect.area_eq, gridRect_w, gridRect_h]
    congr 1; ring
  have hcell_u : ∀ c : Fin m × Fin m,
      ENNReal.ofReal (1 / (m : ℝ) ^ 2) • uniformMeasure (gridRect m c.1 c.2).halfOpen =
        volume.restrict (gridRect m c.1 c.2).halfOpen := fun c ↦ by
    rw [uniformMeasure_eq, hcell_vol, smul_smul, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have hmul : 1 / (m : ℝ) ^ 2 * (1 / (m : ℝ) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    rw [hmul, ENNReal.ofReal_one, one_smul]
  rw [Finset.smul_sum]
  simp_rw [hcell_u]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin m × Fin m))
      (fun c ↦ (gridRect m c.1 c.2).halfOpen) := fun c₁ _ c₂ _ hne ↦
    gridRect_halfOpen_pairwise_disjoint m c₁.1 c₁.2 c₂.1 c₂.2 hne
  have hunion_eq : ∑ c : Fin m × Fin m, volume.restrict (gridRect m c.1 c.2).halfOpen =
      volume.restrict (⋃ c ∈ (Finset.univ : Finset (Fin m × Fin m)),
        (gridRect m c.1 c.2).halfOpen) := by
    ext s hs
    rw [measure_finsetSum_apply, Measure.restrict_apply hs,
      Set.inter_iUnion₂, measure_biUnion_finset]
    · simp_rw [Measure.restrict_apply hs]
    · intro c₁ _ c₂ _ hne
      exact (hdisj (Set.mem_univ c₁) (Set.mem_univ c₂) hne).mono
        Set.inter_subset_right Set.inter_subset_right
    · intro c _
      exact hs.inter (gridRect m c.1 c.2).measurableSet_halfOpen
  rw [hunion_eq, uniformMeasure_unitSquare]
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_toSet : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  have hset_eq : (⋃ c ∈ (Finset.univ : Finset (Fin m × Fin m)),
      (gridRect m c.1 c.2).halfOpen) = uRect.halfOpen := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Rect.mem_halfOpen_iff,
      gridRect_x0, gridRect_w, gridRect_y0, gridRect_h, uRect, zero_add]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
      have hi : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
      have hj : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
      have h0hi : (i.val : ℝ) / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hm_pos]; exact hi
      have h1hi : (j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hm_pos]; exact hj
      exact ⟨⟨le_trans (by positivity) h0l, lt_of_lt_of_le h0r h0hi⟩,
        ⟨le_trans (by positivity) h1l, lt_of_lt_of_le h1r h1hi⟩⟩
    · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
      have hfl0 : ⌊p 0 * (m : ℝ)⌋₊ < m := by
        rw [Nat.floor_lt (mul_nonneg h0l (le_of_lt hm_pos))]; nlinarith
      have hfl1 : ⌊p 1 * (m : ℝ)⌋₊ < m := by
        rw [Nat.floor_lt (mul_nonneg h1l (le_of_lt hm_pos))]; nlinarith
      refine ⟨(⟨⌊p 0 * (m : ℝ)⌋₊, hfl0⟩, ⟨⌊p 1 * (m : ℝ)⌋₊, hfl1⟩), ?_, ?_⟩
      · exact ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (by positivity)), by
          rw [← add_div, lt_div_iff₀ hm_pos]; exact Nat.lt_floor_add_one _⟩
      · exact ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (by positivity)), by
          rw [← add_div, lt_div_iff₀ hm_pos]; exact Nat.lt_floor_add_one _⟩
  rw [hset_eq]
  have hae : (uRect.halfOpen : Set Plane) =ᵐ[volume] unitSquare := by
    rw [← hu_toSet, MeasureTheory.ae_eq_set]
    have hsub : uRect.halfOpen ⊆ uRect.toSet := uRect.halfOpen_subset_toSet
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
    have hdiff : volume (uRect.toSet \ uRect.halfOpen) =
        volume uRect.toSet - volume uRect.halfOpen :=
      measure_sdiff hsub uRect.measurableSet_halfOpen.nullMeasurableSet
        (by rw [uRect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
    rw [hdiff, uRect.volume_toSet, uRect.volume_halfOpen, tsub_self]
  exact (Measure.restrict_congr_set hae).symm

/-- Expanding an integral against a product of uniform finite mixtures over `Fin n`. -/
private theorem integral_pi_finset_avg {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (hι : 0 < Fintype.card ι) (μ : ι → Measure α) [∀ c, IsProbabilityMeasure (μ c)] :
    ∀ (n : ℕ) {f : (Fin n → α) → ℝ}, Measurable f → ∀ {B : ℝ}, (∀ x, |f x| ≤ B) →
      ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦
          ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) • ∑ c : ι, μ c) =
        (1 / (Fintype.card ι : ℝ)) ^ n *
          ∑ c : Fin n → ι, ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) := by
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hι
  set ν : Measure α := ENNReal.ofReal (1 / M) • ∑ c : ι, μ c
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [smul_apply, measure_finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have : 1 / M * M = 1 := one_div_mul_cancel hM_pos.ne'
    rw [this, ENNReal.ofReal_one]
  intro n
  induction n with
  | zero =>
    intro f _ _ _
    have hu : (Finset.univ : Finset (Fin 0 → ι)) = {Fin.elim0} := by
      ext c
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun i ↦ i.elim0), fun _ ↦ Finset.mem_univ _⟩
    rw [hu, Finset.sum_singleton, pow_zero, one_mul]
    have hpi : (Measure.pi fun _ : Fin 0 ↦ ν) = Measure.pi (fun t : Fin 0 ↦ μ (Fin.elim0 t)) := by
      congr 1; funext t; exact t.elim0
    rw [hpi]
  | succ n ih =>
    intro f hf B hB
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hF_meas : Measurable (fun q : α × (Fin n → α) ↦ f (e.symm q)) := hf.comp e.symm.measurable
    have hF_int : Integrable (fun q ↦ f (e.symm q)) (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
    rw [← (hmp.symm e).integral_comp' (g := f), integral_prod _ hF_int]
    have hinner_eq : ∀ a : α,
        ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun _ : Fin n ↦ ν) =
          (1 / M) ^ n * ∑ c' : Fin n → ι,
            ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t)) := fun a ↦
      ih (hF_meas.comp (measurable_const.prodMk measurable_id)) fun y ↦ hB _
    simp_rw [hinner_eq, integral_const_mul]
    have hsum_int : ∀ c' : Fin n → ι,
        Integrable (fun a ↦ ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ν := by
      intro c'
      have hFc' : Integrable (fun q ↦ f (e.symm q)) (ν.prod (Measure.pi fun t ↦ μ (c' t))) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
      exact hFc'.integral_prod_left
    rw [integral_finsetSum _ fun c' _ ↦ hsum_int c']
    have houter : ∀ c' : Fin n → ι,
        ∫ a, (∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ∂ν =
          (1 / M) * ∑ c₀ : ι,
            ∫ a, (∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ∂μ c₀ := by
      intro c'
      have hInt_c₀ : ∀ c₀ : ι,
          Integrable (fun a ↦ ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) (μ c₀) :=
        fun c₀ ↦ (Integrable.of_bound hF_meas.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs]; exact hB _)).integral_prod_left
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_finsetSum_measure fun c₀ _ ↦ hInt_c₀ c₀]
    simp_rw [houter, ← Finset.mul_sum]
    have hback : ∀ (c₀ : ι) (c' : Fin n → ι),
        ∫ a, (∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ∂μ c₀ =
          ∫ x, f x ∂Measure.pi (fun t : Fin (n + 1) ↦ μ (Fin.cons (α := fun _ ↦ ι) c₀ c' t)) := by
      intro c₀ c'
      have hFc : Integrable (fun q ↦ f (e.symm q))
          ((μ c₀).prod (Measure.pi fun t ↦ μ (c' t))) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
      rw [← integral_prod _ hFc]
      have hmp_c := (measurePreserving_piFinSuccAbove
        (fun t : Fin (n + 1) ↦ μ (Fin.cons (α := fun _ ↦ ι) c₀ c' t)) 0).symm e
      have hpi_eq : ((μ c₀).prod (Measure.pi fun t ↦ μ (c' t))) =
          (μ (Fin.cons (α := fun _ ↦ ι) c₀ c' 0)).prod
            (Measure.pi fun j : Fin n ↦
              μ (Fin.cons (α := fun _ ↦ ι) c₀ c' ((0 : Fin (n + 1)).succAbove j))) := by
        congr 2
      rw [hpi_eq]
      exact hmp_c.integral_comp' (g := f)
    simp_rw [hback]
    let eqv : (Fin n → ι) × ι ≃ (Fin (n + 1) → ι) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ι) p.2 p.1
        invFun := fun c ↦ (fun j ↦ c j.succ, c 0)
        left_inv := fun ⟨c', c₀⟩ ↦ by ext <;> simp
        right_inv := fun c ↦ by
          ext t; refine Fin.cases ?_ ?_ t <;> simp }
    have hsum_eq : ∑ c' : Fin n → ι, ∑ c₀ : ι,
        ∫ x, f x ∂Measure.pi (fun t : Fin (n + 1) ↦ μ (Fin.cons (α := fun _ ↦ ι) c₀ c' t)) =
        ∑ c : Fin (n + 1) → ι, ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eqv _ _ fun ⟨c', c₀⟩ ↦ rfl
    rw [hsum_eq]
    ring

/-- Scaling the uniform measure on `[0, 1]²` into cell `(i, j)` of the `m × m` grid scales
`tspMean r` by `1 / m`. -/
private theorem integral_tspCostFin_gridCell {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) (r : ℕ) :
    ∫ x : Fin r → Plane, tspCostFin r x
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure (gridRect m i j).halfOpen) =
      (1 / (m : ℝ)) * tspMean r := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let shift : Plane := !₂[(i.val : ℝ) / (m : ℝ), (j.val : ℝ) / (m : ℝ)]
  let T : Plane → Plane := fun p ↦ (1 / (m : ℝ)) • p + shift
  have hT_meas : Measurable T := by fun_prop
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_toSet : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  have hmp1 : MeasurePreserving T (uniformMeasure unitSquare)
      (uniformMeasure (gridRect m i j).halfOpen) := by
    refine ⟨hT_meas, ?_⟩
    have hvol_cell : volume (gridRect m i j).halfOpen = ENNReal.ofReal (1 / (m : ℝ) ^ 2) := by
      rw [Rect.volume_halfOpen, Rect.area_eq, gridRect_w, gridRect_h]; congr 1; ring
    have hvol_unit : volume uRect.halfOpen = 1 := by
      rw [Rect.volume_halfOpen, Rect.area_eq]; simp [uRect]
    have hmap_vol : Measure.map T volume = ENNReal.ofReal ((m : ℝ) ^ 2) • volume := by
      have hscale : Measure.map (fun p : Plane ↦ (1 / (m : ℝ)) • p) volume =
          ENNReal.ofReal ((m : ℝ) ^ 2) • volume := by
        ext s hs
        rw [Measure.map_apply (by fun_prop) hs, smul_apply, smul_eq_mul]
        have hpre : (fun p : Plane ↦ (1 / (m : ℝ)) • p) ⁻¹' s = (m : ℝ) • s := by
          ext p
          simp only [Set.mem_preimage, Set.mem_smul_set]
          constructor
          · intro hp
            refine ⟨(1 / (m : ℝ)) • p, hp, ?_⟩
            rw [smul_smul, mul_one_div_cancel hm_pos.ne', one_smul]
          · rintro ⟨q, hq, rfl⟩
            rwa [smul_smul, one_div_mul_cancel hm_pos.ne', one_smul]
        rw [hpre, Measure.addHaar_smul_of_nonneg volume (le_of_lt hm_pos)]
        have hfr : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace.trans (Fintype.card_fin 2)
        rw [hfr]
      have hadd : Measure.map (fun p : Plane ↦ p + shift) volume = volume := by
        ext s hs
        rw [Measure.map_apply (by fun_prop) hs]
        exact measure_preimage_add_right volume shift s
      have hcomp : T = (fun p ↦ p + shift) ∘ (fun p ↦ (1 / (m : ℝ)) • p) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hscale,
        Measure.map_smul, hadd]
      exact (by fun_prop : Measurable (fun p : Plane ↦ p + shift)).aemeasurable
    have himg : T ⁻¹' (gridRect m i j).halfOpen = uRect.halfOpen := by
      ext p
      simp only [Set.mem_preimage, Rect.mem_halfOpen_iff, T, shift, gridRect_x0, gridRect_w,
        gridRect_y0, gridRect_h, uRect, zero_add]
      change (1 / (m : ℝ)) * p 0 + (i.val : ℝ) / (m : ℝ) ∈
          Set.Ico ((i.val : ℝ) / (m : ℝ)) ((i.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) ∧
        (1 / (m : ℝ)) * p 1 + (j.val : ℝ) / (m : ℝ) ∈
          Set.Ico ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) ↔ _
      constructor <;> rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
      · exact ⟨⟨by nlinarith [one_div_pos.mpr hm_pos], by nlinarith [one_div_pos.mpr hm_pos]⟩,
          ⟨by nlinarith [one_div_pos.mpr hm_pos], by nlinarith [one_div_pos.mpr hm_pos]⟩⟩
      · exact ⟨⟨by nlinarith [one_div_pos.mpr hm_pos], by nlinarith [one_div_pos.mpr hm_pos]⟩,
          ⟨by nlinarith [one_div_pos.mpr hm_pos], by nlinarith [one_div_pos.mpr hm_pos]⟩⟩
    have hae_u : (uRect.halfOpen : Set Plane) =ᵐ[volume] unitSquare := by
      rw [← hu_toSet, MeasureTheory.ae_eq_set]
      have hsub := uRect.halfOpen_subset_toSet
      refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
      rw [measure_sdiff hsub uRect.measurableSet_halfOpen.nullMeasurableSet
          (by rw [hvol_unit]; exact ENNReal.one_ne_top),
        uRect.volume_toSet, uRect.volume_halfOpen, tsub_self]
    ext s hs
    rw [Measure.map_apply hT_meas hs, uniformMeasure_unitSquare,
      ← Measure.restrict_congr_set hae_u, Measure.restrict_apply (hT_meas hs),
      ← himg, ← Set.preimage_inter,
      ← Measure.map_apply hT_meas (hs.inter (gridRect m i j).measurableSet_halfOpen),
      hmap_vol, smul_apply, uniformMeasure_eq, hvol_cell, smul_apply,
      Measure.restrict_apply hs, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    simp [one_div, inv_inv]
  have hmp : MeasurePreserving (fun (x : Fin r → Plane) (t : Fin r) ↦ T (x t))
      (Measure.pi fun _ : Fin r ↦ uniformMeasure unitSquare)
      (Measure.pi fun _ : Fin r ↦ uniformMeasure (gridRect m i j).halfOpen) := by
    have hprob1 : IsProbabilityMeasure (uniformMeasure unitSquare) :=
      isProbabilityMeasure_uniformMeasure_unitSquare
    have hprob2 : IsProbabilityMeasure (uniformMeasure (gridRect m i j).halfOpen) :=
      isProbabilityMeasure_uniformMeasure
        (by rw [Rect.volume_halfOpen, Rect.area_eq, gridRect_w, gridRect_h]; positivity)
        (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
    exact MeasureTheory.measurePreserving_pi _ _ (fun _ ↦ hmp1)
  have hint_map : ∫ x : Fin r → Plane, tspCostFin r x
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure (gridRect m i j).halfOpen) =
      ∫ x : Fin r → Plane, tspCostFin r (fun t ↦ T (x t))
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure unitSquare) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_tspCostFin r).aestronglyMeasurable]
  rw [hint_map, tspMean_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [tspCostFin_eq]
  have himg_eq : Finset.univ.image (fun t : Fin r ↦ T (x t)) =
      ((Finset.univ.image x).image (fun p ↦ (1 / (m : ℝ)) • p)).image (fun p ↦ p + shift) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, T]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨(1 / (m : ℝ)) • x t, ⟨x t, ⟨t, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  rw [himg_eq, tspCost_image_add, tspCost_image_smul (by positivity)]

/-- Sum over all assignments `c : Fin n → ι` of `g (#{t | c t = c₀})` equals
`|ι|^n * binomAvg` for `|ι| = m²`. -/
private theorem sum_assign_count_eq_binom {m n : ℕ} (hm : 1 ≤ m) (c₀ : Fin m × Fin m)
    (g : ℕ → ℝ) :
    (1 / (m : ℝ) ^ 2) ^ n *
      ∑ c : Fin n → Fin m × Fin m, g (Finset.univ.filter fun t ↦ c t = c₀).card =
      binomAvg m n g := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard_pair : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  have hgroup : ∑ c : Fin n → Fin m × Fin m, g (Finset.univ.filter fun t ↦ c t = c₀).card =
      ∑ A : Finset (Fin n),
        ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin m × Fin m ↦
          Finset.univ.filter (fun t ↦ c t = c₀) = A), g A.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : Fin n → Fin m × Fin m ↦
        Finset.univ.filter fun t ↦ c t = c₀) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    rw [(Finset.mem_filter.mp hc).2]
  have hfiber_card : ∀ A : Finset (Fin n),
      (Finset.univ.filter (fun c : Fin n → Fin m × Fin m ↦
        Finset.univ.filter (fun t ↦ c t = c₀) = A)).card = (m ^ 2 - 1) ^ (n - A.card) := by
    intro A
    let B := (Finset.univ : Finset (Fin n)) \ A
    let Other := (Finset.univ : Finset (Fin m × Fin m)).erase c₀
    have hOther_card : Other.card = m ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, hcard_pair]
    have hB_card : B.card = n - A.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      dsimp only [B]; omega
    let e : { c : Fin n → Fin m × Fin m // Finset.univ.filter (fun t ↦ c t = c₀) = A } ≃
        (B → Other) :=
      { toFun := fun ⟨c, hc⟩ ⟨t, ht⟩ ↦ ⟨c t, Finset.mem_erase.mpr ⟨by
          intro heq
          have htA : t ∈ A := by rw [← hc]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩
          exact (Finset.mem_sdiff.mp ht).2 htA, Finset.mem_univ _⟩⟩
        invFun := fun f ↦ ⟨fun t ↦ if h : t ∈ B then (f ⟨t, h⟩).1 else c₀, by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ht : t ∈ A
          · have hnot : t ∉ B := fun hb ↦ (Finset.mem_sdiff.mp hb).2 ht
            simp [hnot, ht]
          · have hmem : t ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
            have hne : (f ⟨t, hmem⟩).1 ≠ c₀ := (Finset.mem_erase.mp (f ⟨t, hmem⟩).2).1
            simp [hmem, hne, ht]⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          apply Subtype.ext; funext t
          by_cases ht : t ∈ B
          · simp [ht]
          · have htA : t ∈ A := by
              by_contra hnot; exact ht (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnot⟩)
            have hct : c t = c₀ := by
              rw [← hc] at htA; exact (Finset.mem_filter.mp htA).2
            simp [ht, hct]
        right_inv := fun f ↦ by
          funext ⟨t, ht⟩; apply Subtype.ext; simp [ht] }
    have h1 : (Finset.univ.filter (fun c : Fin n → Fin m × Fin m ↦
        Finset.univ.filter (fun t ↦ c t = c₀) = A)).card =
        Fintype.card { c : Fin n → Fin m × Fin m // Finset.univ.filter (fun t ↦ c t = c₀) = A } :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      hOther_card, hB_card]
  rw [hgroup]
  simp_rw [Finset.sum_const, hfiber_card, nsmul_eq_mul, Nat.cast_pow]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun A : Finset (Fin n) ↦ A.card)
    (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))]
  have hfib_r : ∀ r ∈ Finset.range (n + 1),
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = r),
        ((m ^ 2 - 1 : ℕ) : ℝ) ^ (n - A.card) * g A.card =
        (n.choose r : ℝ) * ((m ^ 2 - 1 : ℕ) : ℝ) ^ (n - r) * g r := by
    intro r _
    have hcongr : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = r),
        ((m ^ 2 - 1 : ℕ) : ℝ) ^ (n - A.card) * g A.card =
        ∑ _A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          ((m ^ 2 - 1 : ℕ) : ℝ) ^ (n - r) * g r := by
      have hset : Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = r) =
          Finset.powersetCard r (Finset.univ : Finset (Fin n)) := by
        ext A; simp [Finset.mem_powersetCard]
      rw [hset]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hfib_r, Finset.mul_sum]
  rw [binomAvg_eq]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub_cast : ((m ^ 2 - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ m ^ 2 := by nlinarith
    rw [Nat.cast_sub h1]; push_cast; rfl
  rw [hsub_cast]
  have hpow_split : (1 / (m : ℝ) ^ 2) ^ n =
      (1 / (m : ℝ) ^ 2) ^ r * (1 / (m : ℝ) ^ 2) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrn]
  have h1sub : (1 / (m : ℝ) ^ 2) * ((m : ℝ) ^ 2 - 1) = 1 - 1 / (m : ℝ) ^ 2 := by
    field_simp [hm_pos.ne']
  rw [hpow_split]
  calc (1 / (m : ℝ) ^ 2) ^ r * (1 / (m : ℝ) ^ 2) ^ (n - r) *
        ((n.choose r : ℝ) * ((m : ℝ) ^ 2 - 1) ^ (n - r) * g r)
      = (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r *
          ((1 / (m : ℝ) ^ 2) * ((m : ℝ) ^ 2 - 1)) ^ (n - r) * g r := by
        rw [mul_pow]; ring
    _ = (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * g r := by
        rw [h1sub]

/-- Exact binomial `m × m` grid subadditivity for `tspMean n`. -/
theorem tspMean_grid_subadd {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    tspMean n ≤ (m : ℝ) * binomAvg m n tspMean + 6 * (m : ℝ) + 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let μ : Fin m × Fin m → Measure Plane := fun c ↦ uniformMeasure (gridRect m c.1 c.2).halfOpen
  have hμ_prob : ∀ c, IsProbabilityMeasure (μ c) := fun c ↦
    isProbabilityMeasure_uniformMeasure
      (by rw [Rect.volume_halfOpen, Rect.area_eq, gridRect_w, gridRect_h]; positivity)
      (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
  have hν_eq : uniformMeasure unitSquare =
      ENNReal.ofReal (1 / (Fintype.card (Fin m × Fin m) : ℝ)) • ∑ c : Fin m × Fin m, μ c := by
    simpa [Fintype.card_prod, sq] using uniformMeasure_unitSquare_eq_gridAvg hm
  have hcard_pos : 0 < Fintype.card (Fin m × Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hm hm
  -- Truncate `tspCostFin n` on `[0, 1]²` by `min _ (3 √n + 6)` so `|f x| ≤ B` holds everywhere.
  set B := 3 * Real.sqrt (n : ℝ) + 6
  let f : (Fin n → Plane) → ℝ := fun x ↦ min (tspCostFin n x) B
  have hf_meas : Measurable f := (measurable_tspCostFin n).min measurable_const
  have hf_bd : ∀ x, |f x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (le_min (tspCostFin_nonneg n x) (by positivity))]
    exact min_le_right _ _
  have hmean_eq : tspMean n = ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
    rw [tspMean_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare_pi n] with x hx
    exact (min_eq_left (tspCostFin_le_of_mem_unitSquare hx)).symm
  rw [hmean_eq, hν_eq, integral_pi_finset_avg hcard_pos μ n hf_meas hf_bd]
  simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
  -- For each assignment `c : Fin n → Fin m × Fin m`, bound `∫ f ∂Measure.pi (μ ∘ c)`.
  have hcell_bound : ∀ c : Fin n → Fin m × Fin m,
      ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) ≤
        (∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
          tspMean (Finset.univ.filter fun t ↦ c t = c₀).card) + 6 * (m : ℝ) + 2 := by
    intro c
    have hae_c : ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun t ↦ μ (c t)),
        ∀ t : Fin n, x t ∈ (gridRect m (c t).1 (c t).2).halfOpen := by
      refine ae_all_iff.mpr fun t ↦ ?_
      have hmp := MeasureTheory.measurePreserving_eval (fun s : Fin n ↦ μ (c s)) t
      have h1 : ∀ᵐ p : Plane ∂μ (c t), p ∈ (gridRect m (c t).1 (c t).2).halfOpen := by
        rw [ae_iff]; dsimp only [μ]; rw [uniformMeasure_eq, smul_apply]
        change (volume (gridRect m (c t).1 (c t).2).halfOpen)⁻¹ •
          (volume.restrict (gridRect m (c t).1 (c t).2).halfOpen)
            (gridRect m (c t).1 (c t).2).halfOpenᶜ = 0
        rw [Measure.restrict_apply (gridRect m (c t).1 (c t).2).measurableSet_halfOpen.compl]
        simp
      exact hmp.quasiMeasurePreserving.ae h1
    have hidx_eq : ∀ (c₀ : Fin m × Fin m) {p : Plane},
        p ∈ (gridRect m c₀.1 c₀.2).halfOpen →
        gridCellIdx m hm (p 0) = c₀.1 ∧ gridCellIdx m hm (p 1) = c₀.2 := by
      intro c₀ p hp
      rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hp
      have h1d : ∀ (a : Fin m) {x : ℝ},
          x ∈ Set.Ico ((a.val : ℝ) / (m : ℝ)) ((a.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) →
          gridCellIdx m hm x = a := by
        intro a x hx
        have hlo : (a.val : ℝ) ≤ x * (m : ℝ) := (div_le_iff₀ hm_pos).mp hx.1
        have hhi : x * (m : ℝ) < (a.val : ℝ) + 1 := by
          have := hx.2; rw [← add_div, lt_div_iff₀ hm_pos] at this; exact this
        have hfl : ⌊x * (m : ℝ)⌋₊ = a.val := by
          rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)]
          exact ⟨hlo, hhi⟩
        apply Fin.ext
        rw [gridCellIdx_val, hfl, Nat.min_eq_right (by have := a.isLt; omega)]
      exact ⟨h1d c₀.1 hp.1, h1d c₀.2 hp.2⟩
    have hcell_sub : ∀ c₀ : Fin m × Fin m, (gridRect m c₀.1 c₀.2).halfOpen ⊆ unitSquare := by
      intro c₀ p hp
      have hmem := (gridRect m c₀.1 c₀.2).halfOpen_subset_toSet hp
      rw [Rect.mem_toSet_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hmem
      rw [mem_unitSquare_iff]
      have hi : (c₀.1.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast c₀.1.isLt
      have hj : (c₀.2.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast c₀.2.isLt
      exact ⟨⟨le_trans (by positivity) hmem.1.1,
        le_trans hmem.1.2 (by rw [← add_div, div_le_one hm_pos]; exact hi)⟩,
        ⟨le_trans (by positivity) hmem.2.1,
        le_trans hmem.2.2 (by rw [← add_div, div_le_one hm_pos]; exact hj)⟩⟩
    have hpt_le : ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun t ↦ μ (c t)),
        f x ≤ (∑ c₀ : Fin m × Fin m,
          tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)) + 6 * (m : ℝ) + 2 := by
      filter_upwards [hae_c] with x hx
      have hx_unit : ∀ t : Fin n, x t ∈ unitSquare := fun t ↦ hcell_sub (c t) (hx t)
      have hsub := tspCost_grid_subadd hm (F := Finset.univ.image x) (fun p hp ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp; exact hx_unit t)
      have hcell_eq : ∀ c₀ : Fin m × Fin m,
          (Finset.univ.image x).filter
            (fun p ↦ gridCellIdx m hm (p 0) = c₀.1 ∧ gridCellIdx m hm (p 1) = c₀.2) =
          (Finset.univ.filter fun t ↦ c t = c₀).image x := by
        intro c₀; ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨t, rfl⟩, h0, h1⟩
          have hid := hidx_eq (c t) (hx t)
          exact ⟨t, Prod.ext (hid.1.symm.trans h0) (hid.2.symm.trans h1), rfl⟩
        · rintro ⟨t, hct, rfl⟩
          have hxt := hx t
          rw [hct] at hxt
          exact ⟨⟨t, rfl⟩, hidx_eq c₀ hxt⟩
      calc f x ≤ tspCostFin n x := min_le_left _ _
        _ = tspCost (Finset.univ.image x) := tspCostFin_eq n x
        _ ≤ (∑ i : Fin m, ∑ j : Fin m,
              tspCost ((Finset.univ.image x).filter
                (fun p ↦ gridCellIdx m hm (p 0) = i ∧ gridCellIdx m hm (p 1) = j))) +
              6 * (m : ℝ) + 2 := hsub
        _ = (∑ c₀ : Fin m × Fin m,
              tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)) + 6 * (m : ℝ) + 2 := by
            rw [Fintype.sum_prod_type]
            congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcell_eq (i, j)]
    have hterm_eq : ∀ c₀ : Fin m × Fin m,
        Integrable (fun x : Fin n → Plane ↦
            tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x))
          (Measure.pi fun t ↦ μ (c t)) ∧
        ∫ x, tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)
            ∂Measure.pi (fun t ↦ μ (c t)) =
          (1 / (m : ℝ)) * tspMean (Finset.univ.filter fun t ↦ c t = c₀).card := by
      intro c₀
      set A := Finset.univ.filter fun t : Fin n ↦ c t = c₀
      let eA : Fin A.card ≃ { t : Fin n // t ∈ A } := A.equivFin.symm
      let proj : (Fin n → Plane) → (Fin A.card → Plane) := fun x k ↦ x (eA k).1
      have hmp_proj : MeasurePreserving proj (Measure.pi fun t ↦ μ (c t))
          (Measure.pi fun _ : Fin A.card ↦ μ c₀) := by
        have hmp0 := measurePreserving_pi_subindex (fun t : Fin n ↦ μ (c t)) A
        have hμ_eq : (fun k : Fin A.card ↦ μ (c (eA k).1)) = fun _ : Fin A.card ↦ μ c₀ := by
          funext k; rw [(Finset.mem_filter.mp (eA k).2).2]
        simpa only [proj, eA, hμ_eq] using hmp0
      have hfun_eq : (fun x : Fin n → Plane ↦ tspCost (A.image x)) =
          fun x ↦ tspCostFin A.card (proj x) := by
        ext x; rw [tspCostFin_eq]; congr 1; ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and, proj]
        constructor
        · rintro ⟨t, htA, rfl⟩; exact ⟨eA.symm ⟨t, htA⟩, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨(eA k).1, (eA k).2, rfl⟩
      have hint_base : Integrable (tspCostFin A.card) (Measure.pi fun _ : Fin A.card ↦ μ c₀) := by
        refine Integrable.of_bound (measurable_tspCostFin A.card).aestronglyMeasurable
          (3 * Real.sqrt (A.card : ℝ) + 6) ?_
        have h1 : ∀ᵐ y : Fin A.card → Plane ∂Measure.pi (fun _ : Fin A.card ↦ μ c₀),
            ∀ k, y k ∈ unitSquare := by
          refine ae_all_iff.mpr fun k ↦ ?_
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin A.card ↦ μ c₀) k
          have h2 : ∀ᵐ p : Plane ∂μ c₀, p ∈ unitSquare := by
            rw [ae_iff]; dsimp only [μ]
            rw [uniformMeasure_eq, smul_apply]
            change (volume (gridRect m c₀.1 c₀.2).halfOpen)⁻¹ •
              (volume.restrict (gridRect m c₀.1 c₀.2).halfOpen) unitSquareᶜ = 0
            rw [Measure.restrict_apply measurableSet_unitSquare.compl]
            have hemp : unitSquareᶜ ∩ (gridRect m c₀.1 c₀.2).halfOpen = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun p ⟨h1, h2⟩ ↦ h1 (hcell_sub c₀ h2)
            rw [hemp, measure_empty, smul_zero]
          exact hmp.quasiMeasurePreserving.ae h2
        filter_upwards [h1] with y hy
        rw [Real.norm_of_nonneg (tspCostFin_nonneg _ _)]
        exact tspCostFin_le_of_mem_unitSquare hy
      rw [hfun_eq]
      refine ⟨(hmp_proj.integrable_comp (measurable_tspCostFin A.card).aestronglyMeasurable).mpr
          hint_base, ?_⟩
      have hint_map : ∫ x, tspCostFin A.card (proj x) ∂Measure.pi (fun t ↦ μ (c t)) =
          ∫ y, tspCostFin A.card y ∂Measure.pi (fun _ : Fin A.card ↦ μ c₀) := by
        rw [← hmp_proj.map_eq, integral_map hmp_proj.measurable.aemeasurable
          (measurable_tspCostFin A.card).aestronglyMeasurable]
      exact hint_map.trans (integral_tspCostFin_gridCell hm c₀.1 c₀.2 A.card)
    have hf_int : Integrable f (Measure.pi fun t ↦ μ (c t)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)
    have hsum_int : Integrable (fun x ↦
        ∑ c₀ : Fin m × Fin m, tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x))
        (Measure.pi fun t ↦ μ (c t)) :=
      integrable_finsetSum _ fun c₀ _ ↦ (hterm_eq c₀).1
    have hsum_add : Integrable (fun x ↦
        (∑ c₀ : Fin m × Fin m, tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)) +
          6 * (m : ℝ)) (Measure.pi fun t ↦ μ (c t)) :=
      hsum_int.add (integrable_const _)
    have hrhs_int : Integrable (fun x ↦
        (∑ c₀ : Fin m × Fin m, tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)) +
          6 * (m : ℝ) + 2) (Measure.pi fun t ↦ μ (c t)) :=
      hsum_add.add (integrable_const _)
    calc ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t))
        ≤ ∫ x, ((∑ c₀ : Fin m × Fin m,
            tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)) +
            6 * (m : ℝ) + 2) ∂Measure.pi (fun t ↦ μ (c t)) :=
          integral_mono_ae hf_int hrhs_int hpt_le
      _ = (∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
            tspMean (Finset.univ.filter fun t ↦ c t = c₀).card) + 6 * (m : ℝ) + 2 := by
          rw [integral_add hsum_add (integrable_const _),
            integral_add hsum_int (integrable_const _),
            integral_finsetSum _ fun c₀ _ ↦ (hterm_eq c₀).1,
            integral_const, integral_const, probReal_univ, one_smul, one_smul]
          simp_rw [(hterm_eq _).2]
  have hsum_le : (1 / (m : ℝ) ^ 2) ^ n *
      ∑ c : Fin n → Fin m × Fin m, ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) ≤
      (1 / (m : ℝ) ^ 2) ^ n * ∑ c : Fin n → Fin m × Fin m,
        ((∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
          tspMean (Finset.univ.filter fun t ↦ c t = c₀).card) + 6 * (m : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hcell_bound c) (by positivity)
  have hconst_avg : (1 / (m : ℝ) ^ 2) ^ n *
      ∑ _c : Fin n → Fin m × Fin m, (6 * (m : ℝ) + 2) = 6 * (m : ℝ) + 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hpow : (1 / (m : ℝ) ^ 2) ^ n * (((m * m) ^ n : ℕ) : ℝ) = 1 := by
      push_cast; rw [← sq, ← mul_pow, one_div_mul_cancel (by positivity), one_pow]
    rw [hpow, one_mul]
  have hmain_avg : (1 / (m : ℝ) ^ 2) ^ n *
      ∑ c : Fin n → Fin m × Fin m, ∑ c₀ : Fin m × Fin m,
        (1 / (m : ℝ)) * tspMean (Finset.univ.filter fun t ↦ c t = c₀).card =
      (m : ℝ) * binomAvg m n tspMean := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ c₀ : Fin m × Fin m,
        (1 / (m : ℝ) ^ 2) ^ n * ∑ c : Fin n → Fin m × Fin m,
          (1 / (m : ℝ)) * tspMean (Finset.univ.filter fun t ↦ c t = c₀).card =
        (1 / (m : ℝ)) * binomAvg m n tspMean := fun c₀ ↦ by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 / (m : ℝ) ^ 2) ^ n), mul_assoc,
        sum_assign_count_eq_binom hm c₀ tspMean]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp [hm_pos.ne']
  calc _ ≤ (1 / (m : ℝ) ^ 2) ^ n * ∑ c : Fin n → Fin m × Fin m,
          ((∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
            tspMean (Finset.univ.filter fun t ↦ c t = c₀).card) + (6 * (m : ℝ) + 2)) := by
        simpa [add_assoc] using hsum_le
    _ = (m : ℝ) * binomAvg m n tspMean + 6 * (m : ℝ) + 2 := by
        rw [Finset.sum_add_distrib, mul_add, hmain_avg, hconst_avg]; ring

/-- Exact binomial `m × m` grid superadditivity for `tspMean n` via boundary patching. -/
theorem tspMean_grid_superadd {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (m : ℝ) * binomAvg m n tspMean ≤ tspMean n + 12 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let μ : Fin m × Fin m → Measure Plane := fun c ↦ uniformMeasure (gridRect m c.1 c.2).halfOpen
  have hμ_prob : ∀ c, IsProbabilityMeasure (μ c) := fun c ↦
    isProbabilityMeasure_uniformMeasure
      (by rw [Rect.volume_halfOpen, Rect.area_eq, gridRect_w, gridRect_h]; positivity)
      (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
  have hν_eq : uniformMeasure unitSquare =
      ENNReal.ofReal (1 / (Fintype.card (Fin m × Fin m) : ℝ)) • ∑ c : Fin m × Fin m, μ c := by
    simpa [Fintype.card_prod, sq] using uniformMeasure_unitSquare_eq_gridAvg hm
  have hcard_pos : 0 < Fintype.card (Fin m × Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hm hm
  set B := 3 * Real.sqrt (n : ℝ) + 6
  let f : (Fin n → Plane) → ℝ := fun x ↦ min (tspCostFin n x) B
  have hf_meas : Measurable f := (measurable_tspCostFin n).min measurable_const
  have hf_bd : ∀ x, |f x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (le_min (tspCostFin_nonneg n x) (by positivity))]
    exact min_le_right _ _
  have hmean_eq : tspMean n = ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
    rw [tspMean_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare_pi n] with x hx
    exact (min_eq_left (tspCostFin_le_of_mem_unitSquare hx)).symm
  rw [hmean_eq, hν_eq, integral_pi_finset_avg hcard_pos μ n hf_meas hf_bd]
  simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
  have hcell_sub : ∀ c₀ : Fin m × Fin m, (gridRect m c₀.1 c₀.2).halfOpen ⊆ unitSquare := by
    intro c₀ p hp
    have hmem := (gridRect m c₀.1 c₀.2).halfOpen_subset_toSet hp
    rw [Rect.mem_toSet_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hmem
    rw [mem_unitSquare_iff]
    have hi : (c₀.1.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast c₀.1.isLt
    have hj : (c₀.2.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast c₀.2.isLt
    exact ⟨⟨le_trans (by positivity) hmem.1.1,
      le_trans hmem.1.2 (by rw [← add_div, div_le_one hm_pos]; exact hi)⟩,
      ⟨le_trans (by positivity) hmem.2.1,
      le_trans hmem.2.2 (by rw [← add_div, div_le_one hm_pos]; exact hj)⟩⟩
  have hcell_bound : ∀ c : Fin n → Fin m × Fin m,
      (∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
        tspMean (Finset.univ.filter fun t ↦ c t = c₀).card) ≤
        (∫ x, f x ∂Measure.pi (fun t ↦ μ (c t))) + 12 * (m : ℝ) := by
    intro c
    have hae_c : ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun t ↦ μ (c t)),
        ∀ t : Fin n, x t ∈ (gridRect m (c t).1 (c t).2).halfOpen := by
      refine ae_all_iff.mpr fun t ↦ ?_
      have hmp := MeasureTheory.measurePreserving_eval (fun s : Fin n ↦ μ (c s)) t
      have h1 : ∀ᵐ p : Plane ∂μ (c t), p ∈ (gridRect m (c t).1 (c t).2).halfOpen := by
        rw [ae_iff]; dsimp only [μ]; rw [uniformMeasure_eq, smul_apply]
        change (volume (gridRect m (c t).1 (c t).2).halfOpen)⁻¹ •
          (volume.restrict (gridRect m (c t).1 (c t).2).halfOpen)
            (gridRect m (c t).1 (c t).2).halfOpenᶜ = 0
        rw [Measure.restrict_apply (gridRect m (c t).1 (c t).2).measurableSet_halfOpen.compl]
        simp
      exact hmp.quasiMeasurePreserving.ae h1
    have hpt_le : ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun t ↦ μ (c t)),
        (∑ c₀ : Fin m × Fin m, tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)) ≤
          f x + 12 * (m : ℝ) := by
      filter_upwards [hae_c] with x hx
      have hx_unit : ∀ t : Fin n, x t ∈ unitSquare := fun t ↦ hcell_sub (c t) (hx t)
      have hsup := tspCost_disjoint_rects_superadd (Finset.univ : Finset (Fin m × Fin m))
        (fun c₀ ↦ gridRect m c₀.1 c₀.2)
        (fun c₁ _ c₂ _ hne ↦ gridRect_halfOpen_pairwise_disjoint m c₁.1 c₁.2 c₂.1 c₂.2 hne)
        (Finset.univ.image x)
        (fun c₀ ↦ (Finset.univ.filter fun t ↦ c t = c₀).image x)
        (fun _ _ ↦ Finset.image_subset_image (Finset.filter_subset _ _))
        (fun c₀ _ p hp ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
          rw [← (Finset.mem_filter.mp ht).2]; exact hx t)
      have hperim : 3 * ∑ c₀ : Fin m × Fin m, (gridRect m c₀.1 c₀.2).perim = 12 * (m : ℝ) := by
        have hp1 : ∀ c₀ : Fin m × Fin m, (gridRect m c₀.1 c₀.2).perim = 4 / (m : ℝ) := fun c₀ ↦ by
          rw [Rect.perim_eq, gridRect_w, gridRect_h]; ring
        simp_rw [hp1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; field_simp [hm_pos.ne']; ring
      have hfx : f x = tspCost (Finset.univ.image x) := by
        dsimp only [f]; rw [min_eq_left (tspCostFin_le_of_mem_unitSquare hx_unit), tspCostFin_eq]
      rw [hperim, ← hfx] at hsup
      exact hsup
    have hterm_eq : ∀ c₀ : Fin m × Fin m,
        Integrable (fun x : Fin n → Plane ↦
            tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x))
          (Measure.pi fun t ↦ μ (c t)) ∧
        ∫ x, tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x)
            ∂Measure.pi (fun t ↦ μ (c t)) =
          (1 / (m : ℝ)) * tspMean (Finset.univ.filter fun t ↦ c t = c₀).card := by
      intro c₀
      set A := Finset.univ.filter fun t : Fin n ↦ c t = c₀
      let eA : Fin A.card ≃ { t : Fin n // t ∈ A } := A.equivFin.symm
      let proj : (Fin n → Plane) → (Fin A.card → Plane) := fun x k ↦ x (eA k).1
      have hmp_proj : MeasurePreserving proj (Measure.pi fun t ↦ μ (c t))
          (Measure.pi fun _ : Fin A.card ↦ μ c₀) := by
        have hmp0 := measurePreserving_pi_subindex (fun t : Fin n ↦ μ (c t)) A
        have hμ_eq : (fun k : Fin A.card ↦ μ (c (eA k).1)) = fun _ : Fin A.card ↦ μ c₀ := by
          funext k; rw [(Finset.mem_filter.mp (eA k).2).2]
        simpa only [proj, eA, hμ_eq] using hmp0
      have hfun_eq : (fun x : Fin n → Plane ↦ tspCost (A.image x)) =
          fun x ↦ tspCostFin A.card (proj x) := by
        ext x; rw [tspCostFin_eq]; congr 1; ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and, proj]
        constructor
        · rintro ⟨t, htA, rfl⟩; exact ⟨eA.symm ⟨t, htA⟩, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨(eA k).1, (eA k).2, rfl⟩
      have hint_base : Integrable (tspCostFin A.card) (Measure.pi fun _ : Fin A.card ↦ μ c₀) := by
        refine Integrable.of_bound (measurable_tspCostFin A.card).aestronglyMeasurable
          (3 * Real.sqrt (A.card : ℝ) + 6) ?_
        have h1 : ∀ᵐ y : Fin A.card → Plane ∂Measure.pi (fun _ : Fin A.card ↦ μ c₀),
            ∀ k, y k ∈ unitSquare := by
          refine ae_all_iff.mpr fun k ↦ ?_
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin A.card ↦ μ c₀) k
          have h2 : ∀ᵐ p : Plane ∂μ c₀, p ∈ unitSquare := by
            rw [ae_iff]; dsimp only [μ]
            rw [uniformMeasure_eq, smul_apply]
            change (volume (gridRect m c₀.1 c₀.2).halfOpen)⁻¹ •
              (volume.restrict (gridRect m c₀.1 c₀.2).halfOpen) unitSquareᶜ = 0
            rw [Measure.restrict_apply measurableSet_unitSquare.compl]
            have hemp : unitSquareᶜ ∩ (gridRect m c₀.1 c₀.2).halfOpen = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun p ⟨h1, h2⟩ ↦ h1 (hcell_sub c₀ h2)
            rw [hemp, measure_empty, smul_zero]
          exact hmp.quasiMeasurePreserving.ae h2
        filter_upwards [h1] with y hy
        rw [Real.norm_of_nonneg (tspCostFin_nonneg _ _)]
        exact tspCostFin_le_of_mem_unitSquare hy
      rw [hfun_eq]
      refine ⟨(hmp_proj.integrable_comp (measurable_tspCostFin A.card).aestronglyMeasurable).mpr
          hint_base, ?_⟩
      have hint_map : ∫ x, tspCostFin A.card (proj x) ∂Measure.pi (fun t ↦ μ (c t)) =
          ∫ y, tspCostFin A.card y ∂Measure.pi (fun _ : Fin A.card ↦ μ c₀) := by
        rw [← hmp_proj.map_eq, integral_map hmp_proj.measurable.aemeasurable
          (measurable_tspCostFin A.card).aestronglyMeasurable]
      exact hint_map.trans (integral_tspCostFin_gridCell hm c₀.1 c₀.2 A.card)
    have hf_int : Integrable f (Measure.pi fun t ↦ μ (c t)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)
    calc (∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
            tspMean (Finset.univ.filter fun t ↦ c t = c₀).card)
        = ∫ x, (∑ c₀ : Fin m × Fin m,
            tspCost ((Finset.univ.filter fun t ↦ c t = c₀).image x))
            ∂Measure.pi (fun t ↦ μ (c t)) := by
          rw [integral_finsetSum _ fun c₀ _ ↦ (hterm_eq c₀).1]
          simp_rw [(hterm_eq _).2]
      _ ≤ ∫ x, (f x + 12 * (m : ℝ)) ∂Measure.pi (fun t ↦ μ (c t)) :=
          integral_mono_ae (integrable_finsetSum _ fun c₀ _ ↦ (hterm_eq c₀).1)
            (hf_int.add (integrable_const _)) hpt_le
      _ = (∫ x, f x ∂Measure.pi (fun t ↦ μ (c t))) + 12 * (m : ℝ) := by
          rw [integral_add hf_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsum_le : (1 / (m : ℝ) ^ 2) ^ n * ∑ c : Fin n → Fin m × Fin m,
        (∑ c₀ : Fin m × Fin m, (1 / (m : ℝ)) *
          tspMean (Finset.univ.filter fun t ↦ c t = c₀).card) ≤
      (1 / (m : ℝ) ^ 2) ^ n * ∑ c : Fin n → Fin m × Fin m,
        ((∫ x, f x ∂Measure.pi (fun t ↦ μ (c t))) + 12 * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hcell_bound c) (by positivity)
  have hconst_avg : (1 / (m : ℝ) ^ 2) ^ n *
      ∑ _c : Fin n → Fin m × Fin m, (12 * (m : ℝ)) = 12 * (m : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hpow : (1 / (m : ℝ) ^ 2) ^ n * (((m * m) ^ n : ℕ) : ℝ) = 1 := by
      push_cast; rw [← sq, ← mul_pow, one_div_mul_cancel (by positivity), one_pow]
    rw [hpow, one_mul]
  have hmain_avg : (1 / (m : ℝ) ^ 2) ^ n *
      ∑ c : Fin n → Fin m × Fin m, ∑ c₀ : Fin m × Fin m,
        (1 / (m : ℝ)) * tspMean (Finset.univ.filter fun t ↦ c t = c₀).card =
      (m : ℝ) * binomAvg m n tspMean := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ c₀ : Fin m × Fin m,
        (1 / (m : ℝ) ^ 2) ^ n * ∑ c : Fin n → Fin m × Fin m,
          (1 / (m : ℝ)) * tspMean (Finset.univ.filter fun t ↦ c t = c₀).card =
        (1 / (m : ℝ)) * binomAvg m n tspMean := fun c₀ ↦ by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 / (m : ℝ) ^ 2) ^ n), mul_assoc,
        sum_assign_count_eq_binom hm c₀ tspMean]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; field_simp [hm_pos.ne']
  rw [hmain_avg, Finset.sum_add_distrib, mul_add, hconst_avg] at hsum_le
  push_cast at hsum_le ⊢
  exact hsum_le

end GridBinomialBounds

end Papers.arxiv_2109_06958
