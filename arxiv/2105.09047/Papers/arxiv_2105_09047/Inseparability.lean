module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09047.Defs

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix B: Projectionable Overlaps and Single Local Maximum (`arXiv:2105.09047`)

This module formalizes Lemma 6 (`lem:projectionable`), Theorem 5 (`thm:one_local_max`), and its
subspace generalization (Appendix B, Remark following Theorem 5) from *Obstructing Classification
via Projection* (`arXiv:2105.09047`):

## Main results

- `intervalOverlap_projectionable`, `svmOverlap_projectionable`, `svmOverlap_projectionMonotone`:
  the Interval and soft-margin SVM overlap functions are projectionable, and soft-margin SVM is
  projection-monotone for `lam ≥ 0`.
- `lem_projectionable_perp`: **Lemma 6** (`lem:projectionable`) over orthogonal search vectors
  `v ∈ V ∩ wᗮ`, unconditionally for every projectionable overlap function (including Interval).
- `lem_projectionable_counterexample`: counterexample showing that over unconstrained `v ∈ ℝ^d`,
  Lemma 6 fails for general projectionable functions without projection-monotonicity.
- `lem_projectionable`, `lem_projectionable_sup`, `lem_projectionable_svm`: sharp **Lemma 6** over
  unconstrained `v ∈ ℝ^d` under `IsProjectionMonotone`, specialized to soft-margin SVM.
- `thm_one_local_max`: **Theorem 5** (`thm:one_local_max`) and its subspace remark (`U ∩ S^{d-1}`
  for any linear subspace `U ⊆ ℝ^d`): if `g` has a single local minimum up to sign on `V`, then
  `w ↦ inf_{v ∈ V, v ⊥ w} g(v)` cannot have two mountain-pass-separated local maxima on
  `U ∩ S^{d-1}`.
- `convexOn_hasSingleLocalMinUpToSign`, `svmOverlap_convexOn`, `thm_one_local_max_svm`: every
  convex overlap function (in particular `svmOverlap` for `lam ≥ 0`) satisfies the hypothesis and
  conclusion of Theorem 5.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section Projectionable

/-- The Interval overlap function `intervalOverlap` is projectionable (Appendix B). -/
theorem intervalOverlap_projectionable {n d : ℕ} (a : Fin n → Bool) :
    IsProjectionable (fun (p : Fin n → EuclideanSpace ℝ (Fin d)) v ↦ intervalOverlap p a v) := by
  rw [isProjectionable_iff]
  refine ⟨fun s _ ↦
    if (∃ i, a i = false) ∧ (∃ i, a i = true) then
      max 0 (min (sSup (s '' {i : Fin n | a i = false})) (sSup (s '' {i : Fin n | a i = true})) -
        max (sInf (s '' {i : Fin n | a i = false})) (sInf (s '' {i : Fin n | a i = true})))
    else 0, fun p v ↦ ?_⟩
  rw [intervalOverlap_eq]

/-- Soft-margin SVM loss is always nonnegative when `0 ≤ lam`. -/
theorem svmLoss_nonneg {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool)
    (v : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    0 ≤ svmLoss lam p a v b := by
  rw [svmLoss_eq]
  have h1 : 0 ≤ lam * ‖v‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have h2 : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
      max 0 (1 - labelSign (a i) * (inner ℝ v (p i) - b)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ le_max_left 0 _)
  linarith

/-- Soft-margin SVM overlap is always nonnegative when `0 ≤ lam`. -/
theorem svmOverlap_nonneg {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ svmOverlap lam p a v := by
  rw [svmOverlap_eq]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨b, rfl⟩
  exact svmLoss_nonneg hlam p a v b

/-- Soft-margin SVM overlap is bounded above by any bias evaluation `svmLoss lam p a v b`. -/
theorem svmOverlap_le_svmLoss {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool)
    (v : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    svmOverlap lam p a v ≤ svmLoss lam p a v b := by
  rw [svmOverlap_eq]
  refine csInf_le ⟨0, ?_⟩ ⟨b, rfl⟩
  rintro _ ⟨b', rfl⟩
  exact svmLoss_nonneg hlam p a v b'

/-- The soft-margin SVM overlap function `svmOverlap` is projectionable (Appendix B). -/
theorem svmOverlap_projectionable {n d : ℕ} (lam : ℝ) (a : Fin n → Bool) :
    IsProjectionable (fun (p : Fin n → EuclideanSpace ℝ (Fin d)) v ↦ svmOverlap lam p a v) := by
  rw [isProjectionable_iff]
  refine ⟨fun s v ↦ sInf (range fun b : ℝ ↦
      lam * ‖v‖ ^ 2 + (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (s i - b))),
    fun p v ↦ ?_⟩
  rw [svmOverlap_eq]
  congr 1; ext y
  simp only [Set.mem_range, svmLoss_eq]

/-- For `0 ≤ lam`, soft-margin SVM overlap `svmOverlap` is projection-monotone (Appendix B). -/
theorem svmOverlap_projectionMonotone {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin n → Bool) :
    IsProjectionMonotone (fun (p : Fin n → EuclideanSpace ℝ (Fin d)) v ↦ svmOverlap lam p a v) := by
  rw [isProjectionMonotone_iff]
  let h : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun s v ↦
    sInf (range fun b : ℝ ↦
      lam * ‖v‖ ^ 2 + (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (s i - b)))
  refine ⟨h, fun p v ↦ ?_, fun s v w hw1 ↦ ?_⟩
  · rw [svmOverlap_eq]
    dsimp [h]
    congr 1; ext y
    simp only [Set.mem_range, svmLoss_eq]
  · dsimp [h]
    have hbdd : BddBelow (range fun b : ℝ ↦
        lam * ‖projAlong w v‖ ^ 2 +
          (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (s i - b))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨b, rfl⟩
      have h1 : 0 ≤ lam * ‖projAlong w v‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
      have h2 : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (s i - b)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ le_max_left 0 _)
      linarith
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨b, rfl⟩
    refine le_trans (csInf_le hbdd ⟨b, rfl⟩) ?_
    have hnorm : ‖projAlong w v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_projAlong_le hw1 v) 2
    have hmul : lam * ‖projAlong w v‖ ^ 2 ≤ lam * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm hlam
    linarith

/-- **Lemma 6 (orthogonal search domain, `lem:projectionable`)**: for any projectionable overlap
function `g`, any point configuration `p`, any search set `V`, and any vector `w`,
`inf_{v ∈ V, v ⊥ w} g(π_w(p), v) = inf_{v ∈ V, v ⊥ w} g(p, v)`. -/
theorem lem_projectionable_perp {n d : ℕ}
    {g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsProjectionable g) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) :
    insepValue (g (projAlong w ∘ p)) V w = insepValue (g p) V w := by
  rw [isProjectionable_iff] at hg
  obtain ⟨h, hh⟩ := hg
  rw [insepValue_eq, insepValue_eq]
  congr 1
  refine Set.image_congr fun v hv ↦ ?_
  rw [hh, hh]
  congr 1
  funext i
  exact inner_projAlong_of_inner_eq_zero hv.2 (p i)

/-- **Counterexample to unguarded Lemma 6 (`lem:projectionable`, `main.tex:398-401`)**:
without projection-monotonicity, a projectionable overlap function `g(p, v) = ‖v - e_0‖^2` in
`ℝ^2` violates both `inf_v g(π_w(p), v) = inf_{v ⊥ w} g(p, v)` and
`sup_{‖w‖=1} inf_v g(π_w(p), v) = sup_{‖w‖=1} inf_{v ⊥ w} g(p, v)` (`0 ≠ 1`). -/
theorem lem_projectionable_counterexample :
    ∃ (g : (Fin 1 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (p : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsProjectionable g ∧
      sSup ((fun w ↦ sInf (range (g (projAlong w ∘ p)))) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 ∧
      sSup ((fun w ↦ insepValue (g p) Set.univ w) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  let g : (Fin 1 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ v ↦ ‖v - e0‖ ^ 2
  let p : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hg_proj : IsProjectionable g := by
    rw [isProjectionable_iff]
    exact ⟨fun _ v ↦ ‖v - e0‖ ^ 2, fun _ _ ↦ rfl⟩
  have hlhs_w : ∀ w : EuclideanSpace ℝ (Fin 2), sInf (range (g (projAlong w ∘ p))) = 0 := by
    intro w
    refine le_antisymm ?_ (Real.sInf_nonneg (by rintro _ ⟨v, rfl⟩; exact sq_nonneg _))
    refine csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact sq_nonneg _⟩ ⟨e0, by simp [g]⟩
  have hlhs : sSup ((fun w ↦ sInf (range (g (projAlong w ∘ p)))) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      ⟨e0, by simpa [Metric.mem_sphere] using he0_norm⟩
    have himg : (fun w ↦ sInf (range (g (projAlong w ∘ p)))) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff, hlhs_w]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
        fun h ↦ ⟨e0, by simpa [Metric.mem_sphere] using he0_norm, h.symm⟩⟩
    rw [himg, csSup_singleton]
  have hrhs_le : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      insepValue (g p) Set.univ w ≤ 1 := by
    intro w _
    rw [insepValue_eq]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {v ∈ Set.univ | inner ℝ v w = 0} :=
      ⟨trivial, inner_zero_left w⟩
    have hbdd : BddBelow (g p '' {v ∈ Set.univ | inner ℝ v w = 0}) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact sq_nonneg _⟩
    calc sInf (g p '' {v ∈ Set.univ | inner ℝ v w = 0})
        ≤ g p 0 := csInf_le hbdd ⟨0, h0_mem, rfl⟩
      _ = 1 := by simp [g, he0_norm]
  have hrhs_e0 : insepValue (g p) Set.univ e0 = 1 := by
    refine le_antisymm (hrhs_le e0 (by simpa [Metric.mem_sphere] using he0_norm)) ?_
    rw [insepValue_eq]
    refine le_csInf ⟨g p 0, ⟨0, ⟨trivial, inner_zero_left e0⟩, rfl⟩⟩ ?_
    rintro _ ⟨v, ⟨_, hve0⟩, rfl⟩
    dsimp [g]
    rw [norm_sub_sq_real, hve0, he0_norm]
    nlinarith [sq_nonneg ‖v‖]
  have hrhs : sSup ((fun w ↦ insepValue (g p) Set.univ w) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, ⟨e0, by simpa [Metric.mem_sphere] using he0_norm, hrhs_e0⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hrhs_le w hw
    · refine le_csSup ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hrhs_le w hw⟩ ?_
      exact ⟨e0, by simpa [Metric.mem_sphere] using he0_norm, hrhs_e0⟩
  exact ⟨g, p, hg_proj, hlhs, hrhs⟩

/-- **Lemma 6 (full unconstrained search domain, `lem:projectionable`)**: if `g` is
projection-monotone and bounded below on `ℝ^d`, then for every point configuration `p` and unit
vector `w`, `inf_{v ∈ ℝ^d} g(π_w(p), v) = inf_{v ⊥ w} g(p, v)`. -/
theorem lem_projectionable {n d : ℕ}
    {g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsProjectionMonotone g) (p : Fin n → EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} (hw1 : ‖w‖ = 1)
    (hbdd : BddBelow (range (g p))) :
    sInf (range (g (projAlong w ∘ p))) = insepValue (g p) Set.univ w := by
  rw [isProjectionMonotone_iff] at hg
  obtain ⟨h, hh, hmono⟩ := hg
  have hbdd_orth : BddBelow (g p '' {v ∈ Set.univ | inner ℝ v w = 0}) :=
    hbdd.mono (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have hne_orth : (g p '' {v ∈ Set.univ | inner ℝ v w = 0}).Nonempty :=
    ⟨g p 0, 0, ⟨trivial, inner_zero_left w⟩, rfl⟩
  have hbdd_proj : BddBelow (range (g (projAlong w ∘ p))) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hv'_orth : inner ℝ (projAlong w v) w = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (projAlong_mem_orth hw1 v)
    have hdots : (fun i ↦ inner ℝ (projAlong w v) (p i)) =
        (fun i ↦ inner ℝ v (projAlong w (p i))) := by
      funext i
      exact inner_projAlong_left w v (p i)
    have hle : g p (projAlong w v) ≤ g (projAlong w ∘ p) v := by
      rw [hh p (projAlong w v), hdots, hh (projAlong w ∘ p) v]
      exact hmono _ v w hw1
    exact le_trans (hB ⟨projAlong w v, rfl⟩) hle
  rw [insepValue_eq]
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_orth ?_
    rintro _ ⟨v, ⟨_, hvw⟩, rfl⟩
    have heq : g (projAlong w ∘ p) v = g p v := by
      rw [hh, hh]
      congr 1; funext i
      exact inner_projAlong_of_inner_eq_zero hvw (p i)
    rw [← heq]
    exact csInf_le hbdd_proj ⟨v, rfl⟩
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨v, rfl⟩
    let v' : EuclideanSpace ℝ (Fin d) := projAlong w v
    have hv'_orth : inner ℝ v' w = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (projAlong_mem_orth hw1 v)
    have hdots : (fun i ↦ inner ℝ v' (p i)) = (fun i ↦ inner ℝ v (projAlong w (p i))) := by
      funext i
      exact inner_projAlong_left w v (p i)
    have hle : g p v' ≤ g (projAlong w ∘ p) v := by
      rw [hh p v', hdots, hh (projAlong w ∘ p) v]
      exact hmono _ v w hw1
    exact le_trans (csInf_le hbdd_orth ⟨v', ⟨trivial, hv'_orth⟩, rfl⟩) hle

/-- Supremum form of **Lemma 6** (`lem:projectionable`): over any domain `W ⊆ S^{d-1}`,
`sup_{w ∈ W} inf_{v ∈ ℝ^d} g(π_w(p), v) = sup_{w ∈ W} inf_{v ⊥ w} g(p, v)`. -/
theorem lem_projectionable_sup {n d : ℕ}
    {g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsProjectionMonotone g) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (hbdd : BddBelow (range (g p)))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : W ⊆ Metric.sphere 0 1) :
    sSup ((fun w ↦ sInf (range (g (projAlong w ∘ p)))) '' W) =
      sSup ((fun w ↦ insepValue (g p) Set.univ w) '' W) := by
  congr 1
  refine Set.image_congr fun w hw ↦ ?_
  have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hW hw
  exact lem_projectionable hg p hw1 hbdd

/-- Specialization of **Lemma 6** (`lem:projectionable`) to soft-margin SVM overlap (`lam ≥ 0`). -/
theorem lem_projectionable_svm {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool)
    {w : EuclideanSpace ℝ (Fin d)} (hw1 : ‖w‖ = 1) :
    sInf (range (svmOverlap lam (projAlong w ∘ p) a)) =
      insepValue (svmOverlap lam p a) Set.univ w :=
  lem_projectionable (svmOverlap_projectionMonotone hlam a) p hw1
    ⟨0, by rintro _ ⟨v, rfl⟩; exact svmOverlap_nonneg hlam p a v⟩

end Projectionable

section OneLocalMax

/-- **Theorem 5** (`thm:one_local_max`, including the subspace remark at `main.tex:431`):
let `U ⊆ ℝ^d` be any linear subspace (take `U = ⊤` for a single property `a_1`, or
`U = (span {v_2, ..., v_k})ᗮ` for separation-preserving projections on `k` properties). If
`g : ℝ^d → ℝ` has at most one local minimum up to sign on `V` (in the sublevel-set connectedness
sense), then `f(w) = inf_{v ∈ V, v ⊥ w} g(v)` cannot have two distinct mountain-pass-separated
local maxima on `U ∩ S^{d-1}`. -/
theorem thm_one_local_max {d : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (V : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_bdd : ∀ w ∈ (U : Set _) ∩ Metric.sphere 0 1, BddBelow (g '' {v ∈ V | inner ℝ v w = 0}))
    (hg_ne : ∀ w ∈ (U : Set _) ∩ Metric.sphere 0 1, {v ∈ V | inner ℝ v w = 0}.Nonempty)
    (hg_single : HasSingleLocalMinUpToSign g V) :
    ¬ HasTwoMountainPassLocalMax (insepValue g V)
        ((U : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere 0 1) := by
  let D : Set (EuclideanSpace ℝ (Fin d)) :=
    (U : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere 0 1
  rw [hasTwoMountainPassLocalMax_iff]
  rintro ⟨w₁, hw₁, w₂, hw₂, hw_ne, hw_neg, hmp⟩
  have hw₁_norm : ‖w₁‖ = 1 := by simpa [Metric.mem_sphere] using hw₁.2
  have hw₂_norm : ‖w₂‖ = 1 := by simpa [Metric.mem_sphere] using hw₂.2
  -- Normalized spherical interpolation paths γ_+ (w₁ → w₂) and γ_- (w₁ → -w₂) inside D
  have hseg_ne : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∀ t : Icc (0 : ℝ) 1, (1 - t.1) • w₁ + (t.1 * sgn) • w₂ ≠ 0 := by
    intro sgn hsgn ⟨t, ht0, ht1⟩ hzero
    by_cases h0 : t = 0
    · subst h0
      simp only [sub_zero, one_smul, zero_mul, zero_smul, add_zero] at hzero
      rw [hzero, norm_zero] at hw₁_norm; norm_num at hw₁_norm
    · by_cases h1 : t = 1
      · subst h1
        simp only [sub_self, zero_smul, one_mul, zero_add] at hzero
        rcases hsgn with rfl | rfl
        · rw [one_smul] at hzero; rw [hzero, norm_zero] at hw₂_norm; norm_num at hw₂_norm
        · rw [neg_one_smul, neg_eq_zero] at hzero
          rw [hzero, norm_zero] at hw₂_norm; norm_num at hw₂_norm
      · have hnorm_eq : (1 - t) = t := by
          have heq : (1 - t) • w₁ = (-(t * sgn)) • w₂ := by
            have := eq_neg_of_add_eq_zero_left hzero
            simpa [neg_smul] using this
          have hnorm := congr_arg norm heq
          simp only [norm_smul, Real.norm_eq_abs, hw₁_norm, hw₂_norm, mul_one, abs_neg,
            abs_mul] at hnorm
          have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          rw [hsgn_abs, mul_one, abs_of_nonneg (by linarith), abs_of_nonneg ht0] at hnorm
          exact hnorm
        have ht_half : t = 1 / 2 := by linarith
        dsimp only at hzero
        rw [ht_half] at hzero
        rcases hsgn with rfl | rfl
        · have : w₁ + w₂ = 0 := by
            have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x) hzero
            simp only [smul_add, smul_smul, smul_zero] at h2
            norm_num at h2
            exact h2
          exact hw_neg (eq_neg_of_add_eq_zero_left this)
        · have : w₁ - w₂ = 0 := by
            have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x) hzero
            simp only [smul_add, smul_smul, smul_zero] at h2
            norm_num at h2
            simpa [sub_eq_add_neg] using h2
          exact hw_ne (sub_eq_zero.mp this)
  let mkPath : ℝ → Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) := fun sgn t ↦
    let v := (1 - t.1) • w₁ + (t.1 * sgn) • w₂
    ‖v‖⁻¹ • v
  have hmkPath_props : ∀ sgn : ℝ, (hsgn : sgn = 1 ∨ sgn = -1) →
      Continuous (mkPath sgn) ∧ (∀ t, mkPath sgn t ∈ D) ∧
      mkPath sgn ⟨0, left_mem_Icc.mpr zero_le_one⟩ = w₁ ∧
      mkPath sgn ⟨1, right_mem_Icc.mpr zero_le_one⟩ = sgn • w₂ := by
    intro sgn hsgn
    have hraw_cont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (1 - t.1) • w₁ + (t.1 * sgn) • w₂) := by
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub continuous_subtype_val).smul continuous_const
      · exact (continuous_subtype_val.mul continuous_const).smul continuous_const
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Continuous (fun t : Icc (0 : ℝ) 1 ↦
          ‖(1 - t.1) • w₁ + (t.1 * sgn) • w₂‖⁻¹ • ((1 - t.1) • w₁ + (t.1 * sgn) • w₂))
      exact Continuous.smul
        ((hraw_cont.norm).inv₀ fun t ↦ norm_ne_zero_iff.mpr (hseg_ne sgn hsgn t)) hraw_cont
    · intro t
      refine ⟨?_, ?_⟩
      · exact Submodule.smul_mem U _
          (Submodule.add_mem U (Submodule.smul_mem U _ hw₁.1) (Submodule.smul_mem U _ hw₂.1))
      · rw [Metric.mem_sphere, dist_zero_right]
        dsimp [mkPath]
        rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne sgn hsgn t))]
    · simp [mkPath, hw₁_norm]
    · simp only [mkPath, sub_self, zero_smul, one_mul, zero_add]
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, hsgn_abs, hw₂_norm, mul_one, inv_one, one_smul]
  have hP := hmkPath_props 1 (Or.inl rfl)
  have hM := hmkPath_props (-1) (Or.inr rfl)
  let c : ℝ := min (insepValue g V w₁) (insepValue g V w₂)
  obtain ⟨tP, htP_lt⟩ := hmp (mkPath 1) hP.1 hP.2.1 hP.2.2.1 (Or.inl (by simpa using hP.2.2.2))
  obtain ⟨tM, htM_lt⟩ := hmp (mkPath (-1)) hM.1 hM.2.1 hM.2.2.1 (Or.inr (by simpa using hM.2.2.2))
  have hinsep_neg : insepValue g V (-w₂) = insepValue g V w₂ := by
    rw [insepValue_eq, insepValue_eq]
    congr 2; ext v; simp [inner_neg_right]
  have htP_pos : 0 < tP.1 := by
    rcases eq_or_lt_of_le tP.2.1 with h0 | hpos
    · exfalso
      have heq : tP = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h0.symm
      rw [heq, hP.2.2.1] at htP_lt
      exact absurd htP_lt (not_lt.mpr (min_le_left _ _))
    · exact hpos
  have htP_lt1 : tP.1 < 1 := by
    rcases eq_or_lt_of_le tP.2.2 with h1 | hlt
    · exfalso
      have heq : tP = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h1
      have hmk1 : mkPath 1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w₂ := by simpa using hP.2.2.2
      rw [heq, hmk1] at htP_lt
      exact absurd htP_lt (not_lt.mpr (min_le_right _ _))
    · exact hlt
  have htM_pos : 0 < tM.1 := by
    rcases eq_or_lt_of_le tM.2.1 with h0 | hpos
    · exfalso
      have heq : tM = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h0.symm
      rw [heq, hM.2.2.1] at htM_lt
      exact absurd htM_lt (not_lt.mpr (min_le_left _ _))
    · exact hpos
  have htM_lt1 : tM.1 < 1 := by
    rcases eq_or_lt_of_le tM.2.2 with h1 | hlt
    · exfalso
      have heq : tM = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h1
      rw [heq, show mkPath (-1) ⟨1, right_mem_Icc.mpr zero_le_one⟩ = -w₂ by simpa using hM.2.2.2,
        hinsep_neg] at htM_lt
      exact absurd htM_lt (not_lt.mpr (min_le_right _ _))
    · exact hlt
  -- Extract vP, vM in strict sublevel set S = {v ∈ V | g v < c}
  let S : Set (EuclideanSpace ℝ (Fin d)) := {v ∈ V | g v < c}
  have hex_P : ∃ v ∈ V, inner ℝ v (mkPath 1 tP) = 0 ∧ g v < c := by
    rw [insepValue_eq] at htP_lt
    obtain ⟨_, ⟨v, ⟨hvV, hv_orth⟩, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (hg_bdd _ (hP.2.1 tP)) ((hg_ne _ (hP.2.1 tP)).image g)).mp htP_lt
    exact ⟨v, hvV, hv_orth, hlt⟩
  have hex_M : ∃ v ∈ V, inner ℝ v (mkPath (-1) tM) = 0 ∧ g v < c := by
    rw [insepValue_eq] at htM_lt
    obtain ⟨_, ⟨v, ⟨hvV, hv_orth⟩, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (hg_bdd _ (hM.2.1 tM)) ((hg_ne _ (hM.2.1 tM)).image g)).mp htM_lt
    exact ⟨v, hvV, hv_orth, hlt⟩
  obtain ⟨vP, hvP_V, hvP_orth, hvP_lt⟩ := hex_P
  obtain ⟨vM, hvM_V, hvM_orth, hvM_lt⟩ := hex_M
  -- Even continuous functional φ(v) = ⟪v, w₁⟫ * ⟪v, w₂⟫ is nonzero on S
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ inner ℝ v w₁ * inner ℝ v w₂
  have hφ_cont : Continuous φ :=
    (Continuous.inner continuous_id continuous_const).mul
      (Continuous.inner continuous_id continuous_const)
  have hφ_ne : ∀ v ∈ S, φ v ≠ 0 := by
    intro v ⟨hvV, hgv⟩
    have h1 : inner ℝ v w₁ ≠ 0 := by
      intro h0
      have hle : insepValue g V w₁ ≤ g v := by
        rw [insepValue_eq]
        exact csInf_le (hg_bdd w₁ hw₁) ⟨v, ⟨hvV, h0⟩, rfl⟩
      have : c ≤ g v := le_trans (min_le_left _ _) hle
      linarith
    have h2 : inner ℝ v w₂ ≠ 0 := by
      intro h0
      have hle : insepValue g V w₂ ≤ g v := by
        rw [insepValue_eq]
        exact csInf_le (hg_bdd w₂ hw₂) ⟨v, ⟨hvV, h0⟩, rfl⟩
      have : c ≤ g v := le_trans (min_le_right _ _) hle
      linarith
    exact mul_ne_zero h1 h2
  have hφ_vP_neg : φ vP < 0 := by
    dsimp [mkPath] at hvP_orth
    rw [real_inner_smul_right] at hvP_orth
    have hinv_ne : ‖(1 - tP.1) • w₁ + (tP.1 * 1) • w₂‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (hseg_ne 1 (Or.inl rfl) tP))
    have hlin : (1 - tP.1) * inner ℝ vP w₁ + tP.1 * inner ℝ vP w₂ = 0 := by
      have h0 := (mul_eq_zero.mp hvP_orth).resolve_left hinv_ne
      simpa [inner_add_right, real_inner_smul_right] using h0
    have h1_ne : inner ℝ vP w₁ ≠ 0 := by
      intro h0; exact hφ_ne vP ⟨hvP_V, hvP_lt⟩ (by simp [φ, h0])
    have hw2_eq : inner ℝ vP w₂ = -((1 - tP.1) / tP.1) * inner ℝ vP w₁ := by
      have : tP.1 * inner ℝ vP w₂ = -(1 - tP.1) * inner ℝ vP w₁ := by linarith
      field_simp [htP_pos.ne']
      linarith
    dsimp [φ]
    rw [hw2_eq]
    have hratio : 0 < (1 - tP.1) / tP.1 := div_pos (by linarith) htP_pos
    have hsq : 0 < inner ℝ vP w₁ ^ 2 := sq_pos_of_ne_zero h1_ne
    nlinarith
  have hφ_vM_pos : 0 < φ vM := by
    dsimp [mkPath] at hvM_orth
    rw [real_inner_smul_right] at hvM_orth
    have hinv_ne : ‖(1 - tM.1) • w₁ + (tM.1 * -1) • w₂‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (hseg_ne (-1) (Or.inr rfl) tM))
    have hlin : (1 - tM.1) * inner ℝ vM w₁ - tM.1 * inner ℝ vM w₂ = 0 := by
      have h0 := (mul_eq_zero.mp hvM_orth).resolve_left hinv_ne
      have h1 : (1 - tM.1) * inner ℝ vM w₁ + (tM.1 * -1) * inner ℝ vM w₂ = 0 := by
        simpa [inner_add_right, real_inner_smul_right] using h0
      linarith
    have h1_ne : inner ℝ vM w₁ ≠ 0 := by
      intro h0; exact hφ_ne vM ⟨hvM_V, hvM_lt⟩ (by simp [φ, h0])
    have hw2_eq : inner ℝ vM w₂ = ((1 - tM.1) / tM.1) * inner ℝ vM w₁ := by
      field_simp [htM_pos.ne']
      linarith
    dsimp [φ]
    rw [hw2_eq]
    have hratio : 0 < (1 - tM.1) / tM.1 := div_pos (by linarith) htM_pos
    have hsq : 0 < inner ℝ vM w₁ ^ 2 := sq_pos_of_ne_zero h1_ne
    nlinarith
  have hφ_neg_vM_pos : 0 < φ (-vM) := by
    have : φ (-vM) = φ vM := by simp [φ, inner_neg_left]
    rwa [this]
  -- Apply HasSingleLocalMinUpToSign to vP and vM inside S
  rw [hasSingleLocalMinUpToSign_iff] at hg_single
  have hconn := hg_single c vP ⟨hvP_V, hvP_lt⟩ vM ⟨hvM_V, hvM_lt⟩
  have hC_pre : IsPreconnected (connectedComponentIn S vP) :=
    isPreconnected_connectedComponentIn
  have hC_sub : connectedComponentIn S vP ⊆ S := connectedComponentIn_subset S vP
  have hvP_C : vP ∈ connectedComponentIn S vP := mem_connectedComponentIn ⟨hvP_V, hvP_lt⟩
  have hex_pos_C : ∃ y ∈ connectedComponentIn S vP, 0 < φ y := by
    rcases hconn with hEq | hEq
    · exact ⟨vM, hEq ▸ mem_connectedComponentIn ⟨hvM_V, hvM_lt⟩, hφ_vM_pos⟩
    · refine ⟨-vM, ?_, hφ_neg_vM_pos⟩
      by_cases hneg_mem : -vM ∈ S
      · exact hEq ▸ mem_connectedComponentIn hneg_mem
      · exfalso
        have hemp : connectedComponentIn S (-vM) = ∅ :=
          connectedComponentIn_eq_empty hneg_mem
        rw [hemp] at hEq
        rw [hEq] at hvP_C
        exact hvP_C
  obtain ⟨y, hy_C, hφy_pos⟩ := hex_pos_C
  have himg_pre : IsPreconnected (φ '' connectedComponentIn S vP) :=
    hC_pre.image φ hφ_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ φ '' connectedComponentIn S vP :=
    himg_pre.Icc_subset ⟨vP, hvP_C, rfl⟩ ⟨y, hy_C, rfl⟩ ⟨hφ_vP_neg.le, hφy_pos.le⟩
  obtain ⟨z, hz_C, hφz⟩ := h0_mem
  exact hφ_ne z (hC_sub hz_C) hφz

/-- Every convex function on a convex domain `V` has at most one local minimum up to sign
(every strict sublevel set is convex, hence connected). -/
theorem convexOn_hasSingleLocalMinUpToSign {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ V g) :
    HasSingleLocalMinUpToSign g V := by
  rw [hasSingleLocalMinUpToSign_iff]
  intro c v₁ hv₁ v₂ hv₂
  left
  have hconv : Convex ℝ {v ∈ V | g v < c} := by
    intro x hx y hy a b ha hb hab
    refine ⟨hg.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hle := hg.2 hx.1 hy.1 ha hb hab
    have hlt : a * g x + b * g y < c := by
      have h1 : a * g x ≤ a * c := mul_le_mul_of_nonneg_left hx.2.le ha
      have h2 : b * g y ≤ b * c := mul_le_mul_of_nonneg_left hy.2.le hb
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy.2
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1' : a * g x < a * c := mul_lt_mul_of_pos_left hx.2 hapos
        have hsumc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    exact lt_of_le_of_lt hle hlt
  have hpre : IsPreconnected {v ∈ V | g v < c} := hconv.isPreconnected
  have hsub1 : {v ∈ V | g v < c} ⊆ connectedComponentIn {v ∈ V | g v < c} v₁ :=
    hpre.subset_connectedComponentIn hv₁ (Subset.refl _)
  have hsub2 : {v ∈ V | g v < c} ⊆ connectedComponentIn {v ∈ V | g v < c} v₂ :=
    hpre.subset_connectedComponentIn hv₂ (Subset.refl _)
  exact le_antisymm
    ((connectedComponentIn_subset _ _).trans hsub2)
    ((connectedComponentIn_subset _ _).trans hsub1)

/-- For `0 ≤ lam`, soft-margin SVM overlap `v ↦ svmOverlap lam p a v` is convex on `ℝ^d`. -/
theorem svmOverlap_convexOn {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool) :
    ConvexOn ℝ Set.univ (svmOverlap lam p a) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ α β hα hβ hαβ ↦ ?_⟩
  -- Joint convexity of svmLoss in (v, b)
  have hloss_conv : ∀ b₁ b₂ : ℝ,
      svmLoss lam p a (α • v₁ + β • v₂) (α * b₁ + β * b₂) ≤
        α * svmLoss lam p a v₁ b₁ + β * svmLoss lam p a v₂ b₂ := by
    intro b₁ b₂
    rw [svmLoss_eq, svmLoss_eq, svmLoss_eq]
    have hnorm_conv : ‖α • v₁ + β • v₂‖ ^ 2 ≤ α * ‖v₁‖ ^ 2 + β * ‖v₂‖ ^ 2 := by
      have htri : ‖α • v₁ + β • v₂‖ ≤ α * ‖v₁‖ + β * ‖v₂‖ := by
        calc ‖α • v₁ + β • v₂‖ ≤ ‖α • v₁‖ + ‖β • v₂‖ := norm_add_le _ _
          _ = α * ‖v₁‖ + β * ‖v₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hα, abs_of_nonneg hβ]
      have hsq1 : ‖α • v₁ + β • v₂‖ ^ 2 ≤ (α * ‖v₁‖ + β * ‖v₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (α * ‖v₁‖ + β * ‖v₂‖) ^ 2 ≤ α * ‖v₁‖ ^ 2 + β * ‖v₂‖ ^ 2 := by
        have hid : α * ‖v₁‖ ^ 2 + β * ‖v₂‖ ^ 2 - (α * ‖v₁‖ + β * ‖v₂‖) ^ 2 =
            α * β * (‖v₁‖ - ‖v₂‖) ^ 2 := by
          have hβ_eq : β = 1 - α := by linarith
          subst hβ_eq
          ring
        nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (‖v₁‖ - ‖v₂‖))]
      exact hsq1.trans hsq2
    have hlam_conv : lam * ‖α • v₁ + β • v₂‖ ^ 2 ≤
        α * (lam * ‖v₁‖ ^ 2) + β * (lam * ‖v₂‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hnorm_conv hlam
      linarith
    have hhinge_conv : ∀ i : Fin n,
        max 0 (1 - labelSign (a i) * (inner ℝ (α • v₁ + β • v₂) (p i) - (α * b₁ + β * b₂))) ≤
          α * max 0 (1 - labelSign (a i) * (inner ℝ v₁ (p i) - b₁)) +
          β * max 0 (1 - labelSign (a i) * (inner ℝ v₂ (p i) - b₂)) := by
      intro i
      refine max_le ?_ ?_
      · exact add_nonneg (mul_nonneg hα (le_max_left 0 _)) (mul_nonneg hβ (le_max_left 0 _))
      · have haff : 1 - labelSign (a i) * (inner ℝ (α • v₁ + β • v₂) (p i) - (α * b₁ + β * b₂)) =
            α * (1 - labelSign (a i) * (inner ℝ v₁ (p i) - b₁)) +
            β * (1 - labelSign (a i) * (inner ℝ v₂ (p i) - b₂)) := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          nlinarith [hαβ]
        rw [haff]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) hα)
          (mul_le_mul_of_nonneg_left (le_max_right 0 _) hβ)
    have hsum_conv :
        ∑ i : Fin n, max 0 (1 - labelSign (a i) *
          (inner ℝ (α • v₁ + β • v₂) (p i) - (α * b₁ + β * b₂))) ≤
        α * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (inner ℝ v₁ (p i) - b₁)) +
        β * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (inner ℝ v₂ (p i) - b₂)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hhinge_conv i
    have hmul_sum :
        (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) *
          (inner ℝ (α • v₁ + β • v₂) (p i) - (α * b₁ + β * b₂))) ≤
        α * ((1 / (n : ℝ)) *
          ∑ i : Fin n, max 0 (1 - labelSign (a i) * (inner ℝ v₁ (p i) - b₁))) +
        β * ((1 / (n : ℝ)) *
          ∑ i : Fin n, max 0 (1 - labelSign (a i) * (inner ℝ v₂ (p i) - b₂))) := by
      have := mul_le_mul_of_nonneg_left hsum_conv (show 0 ≤ 1 / (n : ℝ) by positivity)
      linarith
    linarith
  -- Take infimum over b₁, b₂ via ε-argument
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hbdd1 : BddBelow (range (svmLoss lam p a v₁)) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact svmLoss_nonneg hlam p a v₁ b⟩
  have hbdd2 : BddBelow (range (svmLoss lam p a v₂)) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact svmLoss_nonneg hlam p a v₂ b⟩
  have hlt1 : sInf (range (svmLoss lam p a v₁)) < svmOverlap lam p a v₁ + ε := by
    rw [← svmOverlap_eq]; linarith
  have hlt2 : sInf (range (svmLoss lam p a v₂)) < svmOverlap lam p a v₂ + ε := by
    rw [← svmOverlap_eq]; linarith
  obtain ⟨_, ⟨b₁, rfl⟩, hb₁⟩ := (csInf_lt_iff hbdd1 ⟨_, ⟨0, rfl⟩⟩).mp hlt1
  obtain ⟨_, ⟨b₂, rfl⟩, hb₂⟩ := (csInf_lt_iff hbdd2 ⟨_, ⟨0, rfl⟩⟩).mp hlt2
  have hle1 : α * svmLoss lam p a v₁ b₁ ≤ α * (svmOverlap lam p a v₁ + ε) :=
    mul_le_mul_of_nonneg_left hb₁.le hα
  have hle2 : β * svmLoss lam p a v₂ b₂ ≤ β * (svmOverlap lam p a v₂ + ε) :=
    mul_le_mul_of_nonneg_left hb₂.le hβ
  have hcomb : svmOverlap lam p a (α • v₁ + β • v₂) ≤
      svmLoss lam p a (α • v₁ + β • v₂) (α * b₁ + β * b₂) :=
    svmOverlap_le_svmLoss hlam p a _ _
  have hsmul : α • svmOverlap lam p a v₁ + β • svmOverlap lam p a v₂ =
      α * svmOverlap lam p a v₁ + β * svmOverlap lam p a v₂ := rfl
  have hαβε : α * ε + β * ε = ε := by rw [← add_mul, hαβ, one_mul]
  rw [hsmul]
  linarith [hloss_conv b₁ b₂]

/-- Specialization of **Theorem 5** (`thm:one_local_max`) to soft-margin SVM overlap (`lam ≥ 0`)
on any linear subspace `U ⊆ ℝ^d` (covering both `U = ⊤` and the `k`-property separation-preserving
subspace `U = (span {v_2, ..., v_k})ᗮ`). -/
theorem thm_one_local_max_svm {n d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ¬ HasTwoMountainPassLocalMax (insepValue (svmOverlap lam p a) Set.univ)
        ((U : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere 0 1) :=
  thm_one_local_max U Set.univ (svmOverlap lam p a)
    (fun _ _ ↦ ⟨0, by rintro _ ⟨v, _, rfl⟩; exact svmOverlap_nonneg hlam p a v⟩)
    (fun w _ ↦ ⟨0, trivial, inner_zero_left w⟩)
    (convexOn_hasSingleLocalMinUpToSign (svmOverlap_convexOn hlam p a))

end OneLocalMax

end Papers.arxiv_2105_09047

end
