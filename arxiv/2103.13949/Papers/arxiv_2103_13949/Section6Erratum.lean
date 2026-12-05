module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leili Rafiee Sevyeri, Robert M. Corless,
   "Approximate GCD in Lagrange bases", arXiv:2103.13949, https://arxiv.org/abs/2103.13949.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13949.ApproximateGcd

import Mathlib.FieldTheory.Separable

/-!
# Section 6 Shift-Compounding Analysis and Ball-Collapse Bound

This module formalizes the closed-disk collapse theorem `clusterRootsDC_ball_collapse` for the
divide-and-conquer root clustering algorithm and proves a concrete family of real polynomials
(`erratumSec6PolyP σ`, monic and squarefree of degree $5$, and `erratumSec6PolyQ σ`, monic of
degree $95$, for every $\sigma > 0$) showing that while Section 6 (``, lines
1310–1311) of Leili Rafiee Sevyeri and Robert M. Corless, *Approximate GCD in Lagrange bases*
(`arXiv:2103.13949`), satisfies $\mathbf{d}_n(P_{\mathrm{clust}}, \tilde{P}) \le \sigma$,
sequential pre-clustering and edge-merging shifts with respect to the *input* polynomial $P$ can
compound to $\mathbf{d}_5(P_\sigma, \tilde{P}_\sigma) = \frac{25053}{25000}\sigma > \sigma$.

## Main declarations

- `Papers.arxiv_2103_13949.clusterRootsDC_ball_collapse`: every nonempty cluster list inside a
  closed disk of radius $\sigma / 2$ collapses to a single cluster in that disk.
- `Papers.arxiv_2103_13949.erratumSec6RootsP`,
  `Papers.arxiv_2103_13949.erratumSec6PolyP`,
  `Papers.arxiv_2103_13949.erratumSec6PolyQ`,
  `Papers.arxiv_2103_13949.erratumSec6PerturbedP`: squarefree degree-$5$ and degree-$95$ real
  counterexample polynomials and Section 6 perturbed output.
- `Papers.arxiv_2103_13949.erratum_section6_rootPseudometric_eq`,
  `Papers.arxiv_2103_13949.erratum_section6_rootPseudometric_gt_sigma`: exact $\ell_1$
  root-pseudometric distance $\frac{25053}{25000}\sigma > \sigma$ for all $\sigma > 0$.

## Source correspondence

- Section 6 (``, lines 1296–1312): `clusterRootsDC_ball_collapse`,
  `erratumSec6PolyP_monic_and_squarefree`, `erratumSec6PolyP_lagrange_pencil`,
  `erratum_section6_rootPseudometric_eq`, `erratum_section6_rootPseudometric_gt_sigma`.

## Formalization notes

- In Section 6 (``, lines 1310–1311), $\mathbf{d}_n(P, \tilde{P}) \le \sigma$
  and $\mathbf{d}_m(Q, \tilde{Q}) \le \sigma$ hold when $P$ and $Q$ denote the *clustered*
  polynomials, whereas with respect to the unclustered input polynomials $(P, Q)$ the triangle
  bound $\tau_P + \sigma$ is sharp up to $O(\sigma)$ and can exceed $\sigma$:
  `erratum_section6_rootPseudometric_gt_sigma` proves
  $\mathbf{d}_5(P_\sigma, \tilde{P}_\sigma) = \frac{25053}{25000}\sigma > \sigma$ for every
  $\sigma > 0$.
-/

public section

namespace Papers.arxiv_2103_13949

open Polynomial
open scoped BigOperators ENNReal

section Section6Erratum

private lemma mergeClusters_dist_le {u v : RootCluster} {z₀ : ℂ} {r : ℝ}
    (hm : 0 < u.mult + v.mult) (hu : ‖u.center - z₀‖ ≤ r) (hv : ‖v.center - z₀‖ ≤ r) :
    ‖(mergeClusters u v).center - z₀‖ ≤ r := by
  have hden_pos : (0 : ℝ) < (u.mult + v.mult : ℕ) := Nat.cast_pos.mpr hm
  have hden_ne : ((u.mult + v.mult : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsub : (mergeClusters u v).center - z₀ =
      ((u.mult : ℂ) * (u.center - z₀) + (v.mult : ℂ) * (v.center - z₀)) /
        ((u.mult + v.mult : ℕ) : ℂ) := by
    rw [mergeClusters_center]; field_simp [hden_ne]; push_cast; ring
  rw [hsub, norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) hden_pos.le).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hnum : (u.mult : ℝ) * ‖u.center - z₀‖ + (v.mult : ℝ) * ‖v.center - z₀‖ ≤
      ((u.mult + v.mult : ℕ) : ℝ) * r := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) u.mult, Nat.cast_nonneg (α := ℝ) v.mult]
  exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq (mul_div_cancel_left₀ r hden_pos.ne')

private lemma foldl_mergeIntoStrip_ball (σ : ℝ) (z₀ : ℂ) {r : ℝ} (hr : 2 * r ≤ σ)
    (R : List RootCluster) (acc : RootCluster) (hacc_m : 0 < acc.mult)
    (hacc_d : ‖acc.center - z₀‖ ≤ r) (hR_m : ∀ c ∈ R, 0 < c.mult)
    (hR_d : ∀ c ∈ R, ‖c.center - z₀‖ ≤ r) :
    ∃ w : RootCluster, R.foldl (mergeIntoStrip σ) [acc] = [w] ∧
      0 < w.mult ∧ ‖w.center - z₀‖ ≤ r := by
  induction R generalizing acc with
  | nil => exact ⟨acc, rfl, hacc_m, hacc_d⟩
  | cons c rest ih =>
    have hcd : ‖acc.center - c.center‖ ≤ σ :=
      (norm_sub_le_norm_sub_add_norm_sub acc.center z₀ c.center).trans
        (by rw [norm_sub_rev z₀]; linarith [hR_d c List.mem_cons_self])
    rw [List.foldl_cons, mergeIntoStrip_cons_of_le [] hcd]
    exact ih (mergeClusters acc c) (by rw [mergeClusters_mult]; omega)
      (mergeClusters_dist_le (by omega) hacc_d (hR_d c List.mem_cons_self))
      (fun x hx ↦ hR_m x (List.mem_cons_of_mem c hx))
      (fun x hx ↦ hR_d x (List.mem_cons_of_mem c hx))

private lemma clusterSortedDC_ball_collapse_radius (n : ℕ) :
    ∀ (σ : ℝ) (z₀ : ℂ) (r : ℝ), 2 * r ≤ σ → ∀ (L : List RootCluster),
      L.length = n → L ≠ [] → (∀ c ∈ L, 0 < c.mult) → (∀ c ∈ L, ‖c.center - z₀‖ ≤ r) →
      ∃ w : RootCluster, clusterSortedDC σ L = [w] ∧ 0 < w.mult ∧ ‖w.center - z₀‖ ≤ r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ z₀ r hr L hlen hne hpos hball
    by_cases h1 : L.length ≤ 1
    · rcases L with _ | ⟨c, _ | _⟩
      · exact absurd rfl hne
      · exact ⟨c, clusterSortedDC_of_length_le_one σ h1, hpos c List.mem_cons_self,
          hball c List.mem_cons_self⟩
      · simp at h1
    · classical
      have hgt : 1 < L.length := Nat.lt_of_not_ge h1
      have hmid_pos : 0 < (L.length + 1) / 2 := Nat.div_pos (by omega) (by decide)
      have hmid_lt : (L.length + 1) / 2 < L.length :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
      let mid := (L.length + 1) / 2
      have htake_lt : (L.take mid).length < n :=
        by rw [← hlen, List.length_take]; exact (min_le_left _ _).trans_lt hmid_lt
      have hdrop_lt : (L.drop mid).length < n :=
        by rw [← hlen, List.length_drop]; exact Nat.sub_lt (by omega) hmid_pos
      have htake_ne : L.take mid ≠ [] :=
        by rw [← List.length_pos_iff_ne_nil, List.length_take]; exact lt_min hmid_pos (by omega)
      have hdrop_ne : L.drop mid ≠ [] :=
        by rw [← List.length_pos_iff_ne_nil, List.length_drop]; exact Nat.sub_pos_of_lt hmid_lt
      obtain ⟨wL, hwL_eq, hwL_m, hwL_d⟩ := ih _ htake_lt σ z₀ r hr (L.take mid) rfl htake_ne
        (fun c hc ↦ hpos c (List.mem_of_mem_take hc)) (fun c hc ↦ hball c (List.mem_of_mem_take hc))
      obtain ⟨wR, hwR_eq, hwR_m, hwR_d⟩ := ih _ hdrop_lt σ z₀ r hr (L.drop mid) rfl hdrop_ne
        (fun c hc ↦ hpos c (List.mem_of_mem_drop hc)) (fun c hc ↦ hball c (List.mem_of_mem_drop hc))
      let xMid : ℝ := (L[mid - 1]'(by omega)).center.re
      have hxMid : ‖(L[mid - 1]'(by omega)).center - z₀‖ ≤ r := hball _ (List.getElem_mem _)
      have hinStrip : ∀ w : RootCluster, ‖w.center - z₀‖ ≤ r → |w.center.re - xMid| ≤ σ :=
        fun w hw ↦ by
          have hre : |w.center.re - xMid| = |(w.center - (L[mid - 1]'(by omega)).center).re| := by
            simp [xMid, Complex.sub_re]
          rw [hre]
          exact (Complex.abs_re_le_norm _).trans
            ((norm_sub_le_norm_sub_add_norm_sub w.center z₀ _).trans
              (by rw [norm_sub_rev z₀]; linarith))
      have hsL : decide (|wL.center.re - xMid| ≤ σ) = true := decide_eq_true (hinStrip wL hwL_d)
      have hsR : decide (|wR.center.re - xMid| ≤ σ) = true := decide_eq_true (hinStrip wR hwR_d)
      have hperm := perm_sortClustersByIm [wL, wR]
      rcases hS : sortClustersByIm [wL, wR] with _ | ⟨c₀, rest⟩
      · have := hperm.length_eq; simp [hS] at this
      · have hmem : ∀ c ∈ c₀ :: rest, 0 < c.mult ∧ ‖c.center - z₀‖ ≤ r := fun c hc ↦ by
          have hc' := hperm.mem_iff.mp (hS ▸ hc)
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact ⟨hwL_m, hwL_d⟩
          · rw [List.mem_singleton.mp hc']; exact ⟨hwR_m, hwR_d⟩
        obtain ⟨w, hw_fold, hw_m, hw_d⟩ := foldl_mergeIntoStrip_ball σ z₀ hr rest c₀
          (hmem c₀ List.mem_cons_self).1 (hmem c₀ List.mem_cons_self).2
          (fun c hc ↦ (hmem c (List.mem_cons_of_mem c₀ hc)).1)
          (fun c hc ↦ (hmem c (List.mem_cons_of_mem c₀ hc)).2)
        refine ⟨w, ?_, hw_m, hw_d⟩
        rw [clusterSortedDC_of_one_lt_length σ hgt]; dsimp only
        rw [hwL_eq, hwR_eq]
        have hpL : ([wL].partition fun c ↦ decide (|c.center.re - xMid| ≤ σ)) = ([wL], []) := by
          simp [List.partition_eq_filter_filter, hsL]
        have hpR : ([wR].partition fun c ↦ decide (|c.center.re - xMid| ≤ σ)) = ([wR], []) := by
          simp [List.partition_eq_filter_filter, hsR]
        rw [hpL, hpR]
        simp only [List.nil_append, List.append_nil, List.cons_append, hS,
          checkStrip_def, List.foldl_cons, mergeIntoStrip_nil]
        exact hw_fold

private lemma clusterRootsDC_ball_collapse_radius (σ : ℝ) (z₀ : ℂ) {r : ℝ} (hr : 2 * r ≤ σ)
    {L : List RootCluster} (hne : L ≠ []) (hpos : ∀ c ∈ L, 0 < c.mult)
    (hball : ∀ c ∈ L, ‖c.center - z₀‖ ≤ r) :
    ∃ w : RootCluster, clusterRootsDC σ L = [w] ∧ 0 < w.mult ∧ ‖w.center - z₀‖ ≤ r ∧
      w.mult = (L.map RootCluster.mult).sum := by
  have hperm := perm_sortClustersByRe L
  have hne' : sortClustersByRe L ≠ [] := fun he ↦ hne ((he ▸ hperm.symm).eq_nil)
  obtain ⟨w, hw_eq, hw_m, hw_d⟩ := clusterSortedDC_ball_collapse_radius (sortClustersByRe L).length
    σ z₀ r hr (sortClustersByRe L) rfl hne'
    (fun c hc ↦ hpos c (hperm.mem_iff.mp hc)) (fun c hc ↦ hball c (hperm.mem_iff.mp hc))
  have hsum := sum_mult_clusterRootsDC σ L
  rw [clusterRootsDC_def, hw_eq, List.map_singleton, List.sum_singleton] at hsum
  exact ⟨w, hw_eq, hw_m, hw_d, hsum⟩

/-- Ball-collapse property of `clusterRootsDC`: if `L ≠ []` has strictly positive multiplicities
and all centers lie in the closed disk `‖c.center - z₀‖ ≤ σ / 2`, then `clusterRootsDC σ L`
returns a single cluster `[w]` inside the same disk with `w.mult = (L.map RootCluster.mult).sum`.
-/
theorem clusterRootsDC_ball_collapse (σ : ℝ) (z₀ : ℂ) {L : List RootCluster} (hne : L ≠ [])
    (hpos : ∀ c ∈ L, 0 < c.mult) (hball : ∀ c ∈ L, ‖c.center - z₀‖ ≤ σ / 2) :
    ∃ w : RootCluster, clusterRootsDC σ L = [w] ∧ 0 < w.mult ∧ ‖w.center - z₀‖ ≤ σ / 2 ∧
      w.mult = (L.map RootCluster.mult).sum :=
  clusterRootsDC_ball_collapse_radius σ z₀ (by linarith) hne hpos hball

/-- Five distinct real roots `erratumSec6RootsP σ` for the Section 6 closeness counterexample. -/
noncomputable def erratumSec6RootsP (σ : ℝ) : Fin 5 → ℝ :=
  ![-1 / 50 * σ, 0, 1 / 50 * σ, 49 / 100 * σ, 37 / 25 * σ]

/-- Monic degree-`5` real polynomial `erratumSec6PolyP σ` with roots `erratumSec6RootsP σ`. -/
noncomputable def erratumSec6PolyP (σ : ℝ) : DegreeNPoly ℝ 5 :=
  DegreeNPoly.ofProdLinear (erratumSec6RootsP σ)

/-- Monic degree-`95` real polynomial `erratumSec6PolyQ σ = (X - 139/100 * σ)^95`. -/
noncomputable def erratumSec6PolyQ (σ : ℝ) : DegreeNPoly ℝ 95 :=
  DegreeNPoly.ofProdLinear (fun _ : Fin 95 ↦ 139 / 100 * σ)

private lemma squarefree_prod_X_sub_C {ι : Type*} (S : Finset ι) (r : ι → ℝ)
    (hinj : Set.InjOn r S) : Squarefree (∏ i ∈ S, (Polynomial.X - Polynomial.C (r i))) := by
  classical
  have hsep : (∏ i ∈ S, (Polynomial.X - Polynomial.C (r i))).Separable := by
    induction S using Finset.induction_on with
    | empty => simp [Polynomial.separable_one]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi]
      refine (Polynomial.separable_X_sub_C).mul
        (ih (hinj.mono (Finset.subset_insert i S))) (IsCoprime.prod_right fun j hj ↦ ?_)
      have hne : r j - r i ≠ 0 := sub_ne_zero.mpr fun h ↦
        hi (hinj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i S) h ▸ hj)
      refine ⟨Polynomial.C (r j - r i)⁻¹, -Polynomial.C (r j - r i)⁻¹, ?_⟩
      calc Polynomial.C (r j - r i)⁻¹ * (Polynomial.X - Polynomial.C (r i)) +
              (-Polynomial.C (r j - r i)⁻¹) * (Polynomial.X - Polynomial.C (r j))
          = Polynomial.C (r j - r i)⁻¹ * Polynomial.C (r j - r i) := by rw [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  exact hsep.squarefree

/-- `erratumSec6PolyP σ` is monic and squarefree for every `σ > 0`. -/
theorem erratumSec6PolyP_monic_and_squarefree {σ : ℝ} (hσ : 0 < σ) :
    (erratumSec6PolyP σ).1.Monic ∧ Squarefree (erratumSec6PolyP σ).1 := by
  rw [erratumSec6PolyP, DegreeNPoly.coe_ofProdLinear]
  refine ⟨Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
    squarefree_prod_X_sub_C Finset.univ (erratumSec6RootsP σ) fun i _ j _ hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [erratumSec6RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
    linarith

/-- Lagrange companion pencil determinant representation for `erratumSec6PolyP σ` on integer
nodes `0, 1, 2, 3, 4, 5`. -/
theorem erratumSec6PolyP_lagrange_pencil (σ z : ℝ) :
    Matrix.det (z • lagrangeCompanionC1 ℝ 5 -
      lagrangeCompanionC0 (fun k : Fin 6 ↦ (k : ℝ))
        (fun k ↦ (erratumSec6PolyP σ).1.eval (k : ℝ))) =
      (erratumSec6PolyP σ).1.eval z := by
  have hx : Function.Injective (fun k : Fin 6 ↦ (k : ℝ)) :=
    fun i j h ↦ Fin.ext (Nat.cast_injective h)
  have hdeg : (erratumSec6PolyP σ).1.natDegree ≤ 5 :=
    Polynomial.natDegree_le_of_degree_le (by rw [(erratumSec6PolyP σ).2])
  exact det_lagrangeCompanionPencil_eq_eval_of_natDegree_le hx hdeg z

/-- Output of `clusterRootsDC σ` on the five unit-multiplicity roots `erratumSec6RootsP σ`. -/
noncomputable def erratumSec6ClusterListP (σ : ℝ) : List RootCluster :=
  clusterRootsDC σ
    [⟨((-1 / 50 * σ : ℝ) : ℂ), 1⟩, ⟨0, 1⟩, ⟨((1 / 50 * σ : ℝ) : ℂ), 1⟩,
     ⟨((49 / 100 * σ : ℝ) : ℂ), 1⟩, ⟨((37 / 25 * σ : ℝ) : ℂ), 1⟩]

/-- For every `σ > 0`, `erratumSec6ClusterListP σ` collapses to `[⟨(197 / 500 * σ : ℝ), 5⟩]`. -/
theorem erratumSec6ClusterListP_eq {σ : ℝ} (hσ : 0 < σ) :
    erratumSec6ClusterListP σ = [⟨((197 / 500 * σ : ℝ) : ℂ), 5⟩] :=
  clusterRootsDC_five_point_real hσ

/-- For every `σ > 0`, `clusterRootsDC σ` collapses the `95`-fold root list of
`erratumSec6PolyQ σ` to the single cluster `[⟨(139 / 100 * σ : ℝ), 95⟩]`. -/
theorem erratumSec6ClusterListQ_eq {σ : ℝ} (hσ : 0 < σ) :
    clusterRootsDC σ (List.replicate 95 ⟨((139 / 100 * σ : ℝ) : ℂ), 1⟩) =
      [⟨((139 / 100 * σ : ℝ) : ℂ), 95⟩] := by
  let L : List RootCluster := List.replicate 95 ⟨((139 / 100 * σ : ℝ) : ℂ), 1⟩
  obtain ⟨w, hw_eq, _, hw_d, hw_m⟩ := clusterRootsDC_ball_collapse_radius σ
    ((139 / 100 * σ : ℝ) : ℂ) (r := 0) (by linarith) (L := L) (by simp [L])
    (fun c hc ↦ by rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; simp)
    (fun c hc ↦ by rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; simp)
  have hcenter : w.center = ((139 / 100 * σ : ℝ) : ℂ) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hw_d)
  have hmult : w.mult = 95 := by simpa [L] using hw_m
  rw [hw_eq]; congr 1; cases w; simp only [RootCluster.mk.injEq]; exact ⟨hcenter, hmult⟩

/-- Left cluster family `erratumSec6VP σ : Fin 1 → RootCluster` from `erratumSec6ClusterListP`. -/
noncomputable def erratumSec6VP (σ : ℝ) : Fin 1 → RootCluster :=
  fun _ ↦ ⟨((197 / 500 * σ : ℝ) : ℂ), 5⟩

/-- Right cluster family `erratumSec6VQ σ : Fin 1 → RootCluster` from `erratumSec6PolyQ σ`. -/
noncomputable def erratumSec6VQ (σ : ℝ) : Fin 1 → RootCluster :=
  fun _ ↦ ⟨((139 / 100 * σ : ℝ) : ℂ), 95⟩

/-- Single-edge matching `erratumSec6Matching` pairing cluster `0` of `P` with cluster `0` of `Q`.
-/
def erratumSec6Matching : Finset (Sym2 (Fin 1 ⊕ Fin 1)) := {s(.inl 0, .inr 0)}

/-- For every `σ > 0`, `erratumSec6Matching` is the unique maximum weight matching of
`rootMarriageGraph (erratumSec6VP σ) (erratumSec6VQ σ) σ`. -/
theorem erratumSec6Matching_unique_isMaxWeightMatching (σ : ℝ) (hσ : 0 < σ) :
    IsMaxWeightMatching (rootMarriageGraph (erratumSec6VP σ) (erratumSec6VQ σ) σ)
      (rootMarriageWeight (erratumSec6VP σ) (erratumSec6VQ σ)) erratumSec6Matching ∧
    ∀ M, IsMaxWeightMatching (rootMarriageGraph (erratumSec6VP σ) (erratumSec6VQ σ) σ)
      (rootMarriageWeight (erratumSec6VP σ) (erratumSec6VQ σ)) M → M = erratumSec6Matching := by
  let G := rootMarriageGraph (erratumSec6VP σ) (erratumSec6VQ σ) σ
  let W := rootMarriageWeight (erratumSec6VP σ) (erratumSec6VQ σ)
  have hadj : G.Adj (.inl 0) (.inr 0) := by
    rw [rootMarriageGraph_adj_inl_inr]; simp only [erratumSec6VP, erratumSec6VQ]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 197 / 500 * σ - 139 / 100 * σ = -(249 / 250 * σ) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith
  have hsub : ∀ M, G.IsMatchingFinset M → M = ∅ ∨ M = erratumSec6Matching := fun M hM ↦ by
    have hs : M ⊆ erratumSec6Matching := fun e he ↦ by
      have heG := isMatchingFinset_subset_edgeSet hM he
      rcases e with ⟨u, v⟩
      rw [SimpleGraph.mem_edgeSet] at heG
      rcases u with a | b <;> rcases v with a' | b'
      · exact absurd heG (rootMarriageGraph_not_adj_inl_inl _ _ _ a a')
      · simp [erratumSec6Matching, Fin.eq_zero a, Fin.eq_zero b']
      · simp [erratumSec6Matching, Sym2.eq_swap, Fin.eq_zero a', Fin.eq_zero b]
      · exact absurd heG (rootMarriageGraph_not_adj_inr_inr _ _ _ b b')
    exact Finset.subset_singleton_iff.mp hs
  have hM_edge : G.IsMatchingFinset erratumSec6Matching := by
    simpa [erratumSec6Matching] using
      isMatchingFinset_insert (G := G) G.isMatchingFinset_empty
        (e := s(.inl 0, .inr 0)) (by rw [SimpleGraph.mem_edgeSet]; exact hadj) (by simp)
  have hw_sing : edgeMatchingWeight W erratumSec6Matching = 5 := by
    rw [edgeMatchingWeight_def, erratumSec6Matching, Finset.sum_singleton]
    norm_num [W, rootMarriageWeight_def, erratumSec6VP, erratumSec6VQ]
  have hw_empty : edgeMatchingWeight W ∅ = 0 := by simp [edgeMatchingWeight_def]
  have hmax : IsMaxWeightMatching G W erratumSec6Matching := by
    rw [isMaxWeightMatching_def]
    refine ⟨hM_edge, fun M' hM' ↦ ?_⟩
    rcases hsub M' hM' with rfl | rfl <;> linarith
  refine ⟨hmax, fun M hM ↦ ?_⟩
  rcases hsub M ((isMaxWeightMatching_def G W M).mp hM).1 with hM0 | rfl
  · have hge := ((isMaxWeightMatching_def G W M).mp hM).2 erratumSec6Matching hM_edge
    rw [hM0, hw_empty] at hge; linarith
  · rfl

/-- Perturbed real degree-`5` polynomial `erratumSec6PerturbedP σ hσ` produced by Section 6 from
`erratumSec6Matching`. -/
@[irreducible] noncomputable def erratumSec6PerturbedP (σ : ℝ) (hσ : 0 < σ) : DegreeNPoly ℝ 5 :=
  realPerturbedDegreeNPolyLeft (erratumSec6VP σ) (erratumSec6VQ σ)
    ((isMaxWeightMatching_def _ _ _).mp
      (erratumSec6Matching_unique_isMaxWeightMatching σ hσ).1).1

/-- Explicit power formula `(X - C (6701 / 5000 * σ)) ^ 5` for `erratumSec6PerturbedP σ hσ`. -/
theorem coe_erratumSec6PerturbedP (σ : ℝ) (hσ : 0 < σ) :
    (erratumSec6PerturbedP σ hσ).1 = (Polynomial.X - Polynomial.C (6701 / 5000 * σ)) ^ 5 := by
  unfold erratumSec6PerturbedP
  have hM := ((isMaxWeightMatching_def _ _ _).mp
    (erratumSec6Matching_unique_isMaxWeightMatching σ hσ).1).1
  have hpairs : pairsOfEdges hM = {(0, 0)} := by
    ext p; simp only [mem_pairsOfEdges, erratumSec6Matching, Finset.mem_singleton]
    exact ⟨fun _ ↦ Prod.ext (Fin.eq_zero _) (Fin.eq_zero _), fun h ↦ by rw [h]⟩
  have hmc : (mergeClusters (erratumSec6VP σ 0) (erratumSec6VQ σ 0)).center.re =
      6701 / 5000 * σ := by
    rw [mergeClusters_center]; simp only [erratumSec6VP, erratumSec6VQ]
    rw [show (((5 : ℕ) : ℂ) * ((197 / 500 * σ : ℝ) : ℂ) +
        ((95 : ℕ) : ℂ) * ((139 / 100 * σ : ℝ) : ℂ)) / ((5 + 95 : ℕ) : ℂ) =
      ((6701 / 5000 * σ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hw0 : matchedWeightLeft (erratumSec6VP σ) (erratumSec6VQ σ) hM 0 = 5 := by
    rw [matchedWeightLeft_eq_min_of_mem_pairsOfEdges _ _ hM
      (by rw [hpairs]; exact Finset.mem_singleton_self _)]
    simp [erratumSec6VP, erratumSec6VQ]
  rw [coe_realPerturbedDegreeNPolyLeft, realPerturbedPolyLeft_def,
    realApproxGcdPoly_def, hpairs, Finset.prod_singleton, hmc, Fin.prod_univ_one, hw0]
  simp [erratumSec6VP, erratumSec6VQ]

/-- Exact `ℓ_1` root-pseudometric value `d_5(erratumSec6PolyP σ, erratumSec6PerturbedP σ hσ) =
(25053 / 25000) * σ`. -/
theorem erratum_section6_rootPseudometric_eq (σ : ℝ) (hσ : 0 < σ) :
    rootPseudometric (piLpComplexMetric 5 1) (erratumSec6PolyP σ) (erratumSec6PerturbedP σ hσ) =
      (25053 / 25000 : ℝ) * σ := by
  let c : ℂ := ((6701 / 5000 * σ : ℝ) : ℂ)
  let R_P : Fin 5 → ℂ := fun i ↦ ((erratumSec6RootsP σ i : ℝ) : ℂ)
  let R_pert : Fin 5 → ℂ := fun _ ↦ c
  have hRP : IsRealPolyRootTuple (erratumSec6PolyP σ).1 R_P := by
    rw [isRealPolyRootTuple_def, erratumSec6PolyP, DegreeNPoly.coe_ofProdLinear,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact isComplexRootTuple_prod_X_sub_C R_P
  have hRpert : IsRealPolyRootTuple (erratumSec6PerturbedP σ hσ).1 R_pert := by
    rw [isRealPolyRootTuple_def, coe_erratumSec6PerturbedP σ hσ, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hprod :
        (Polynomial.X - Polynomial.C ((algebraMap ℝ ℂ) (6701 / 5000 * σ))) ^ 5
          = ∏ _ : Fin 5, (Polynomial.X - Polynomial.C c) := by simp [c]
    rw [hprod]
    exact isComplexRootTuple_prod_X_sub_C R_pert
  rw [rootPseudometric_eq_tupleRootDist_of_isRealPolyRootTuple
      (isPermInvariantMetric_piLpComplexMetric 5 1) hRP hRpert]
  obtain ⟨τ, hτ⟩ := exists_perm_tupleRootDist_eq (piLpComplexMetric 5 1) R_P R_pert
  rw [hτ, metricDist_piLpComplexMetric_one]
  have hsum_eq : (∑ i : Fin 5, ‖permAct τ R_P i - R_pert i‖) = ∑ i : Fin 5, ‖R_P i - c‖ :=
    Equiv.sum_comp τ (fun j ↦ ‖R_P j - c‖)
  have hterm : ∀ x : ℝ, ‖((x : ℂ) - c)‖ = |x - 6701 / 5000 * σ| := fun x ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum_eq, Fin.sum_univ_five]
  simp only [R_P, erratumSec6RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hterm]
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith),
    abs_of_neg (by linarith), abs_of_pos (by linarith)]
  ring

/-- Counterexample conclusion for Section 6: for every `σ > 0`, the input polynomial
`erratumSec6PolyP σ` and its Section 6 perturbed polynomial `erratumSec6PerturbedP σ hσ` violate
`rootPseudometric (piLpComplexMetric 5 1) (erratumSec6PolyP σ) (erratumSec6PerturbedP σ hσ) ≤ σ`.
-/
theorem erratum_section6_rootPseudometric_gt_sigma (σ : ℝ) (hσ : 0 < σ) :
    ¬ rootPseudometric (piLpComplexMetric 5 1) (erratumSec6PolyP σ)
        (erratumSec6PerturbedP σ hσ) ≤ σ := by
  rw [erratum_section6_rootPseudometric_eq σ hσ]; linarith

end Section6Erratum

end Papers.arxiv_2103_13949
