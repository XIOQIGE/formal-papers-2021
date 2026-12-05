module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ApproximateGrunbaum
public import PaperLib.Geometry.Convex.CurvatureCentroid
public import PaperLib.Geometry.Convex.CurvaturePathDiscretization
public import Papers.arxiv_2106_04819.Defs
public import Papers.arxiv_2106_04819.JohnEllipsoidRegret
public import Papers.arxiv_2106_04819.Reduction
public import Papers.arxiv_2106_04819.ShiftedCentroidRegret

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# List Contextual Recommendation via Curvature-Path Discretization (`thm:low-regret-list`)

This module formalizes the curvature-path discretization list contextual recommendation algorithm
and its `O(d^2)` (and `O(d^2 log d)`) regret bound (`thm:low-regret-list`,
`list-contextual-selection.tex:114-174`) from Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias,
Pasin Manurangsi, Renato Paes Leme, and Jon Schneider, *Contextual Recommendations and Low-Regret
Cutting-Plane Algorithms* (`arXiv:2106.04819v1`), on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2106_04819.listCurvatureCandidates`: `(200 * d ^ 4 + 1)`-point curvature-path
  discretization of a compact convex knowledge set `K` (`1 ≤ d`).
- `Papers.arxiv_2106_04819.listCurvatureOffer`,
  `Papers.arxiv_2106_04819.listCurvatureKnowledge`,
  `Papers.arxiv_2106_04819.listCurvatureList`: online list contextual recommendation algorithm
  offering `bestResponseChoice (X t) p` for `p ∈ listCurvatureCandidates d K_t` and updating `K_t`.
- `Papers.arxiv_2106_04819.list_contextual_rec_regret_sq`: sharp `O(d^2)` list regret bound
  `(600 * Real.log 2 / Real.log (10 / 9) + 1) * d ^ 2`.
- `Papers.arxiv_2106_04819.list_contextual_rec_regret`,
  `Papers.arxiv_2106_04819.list_contextual_rec_regret_log`: `O(d^2 log (d + 1))` (`1 ≤ d`) and
  `O(d^2 log d)` (`2 ≤ d`) regret bounds (`thm:low-regret-list`).

## Source correspondence

- `list-contextual-selection.tex:114-174`:
  - Candidate discretization (`list-contextual-selection.tex:120`): `listCurvatureCandidates`,
    `card_listCurvatureCandidates_le`, `listCurvatureCandidates_subset`,
    `listCurvatureCandidates_nonempty`, `exists_mem_listCurvatureCandidates_approx`.
  - List algorithm and knowledge trajectory (`list-contextual-selection.tex:120-135`):
    `listCurvatureOffer`, `listCurvatureKnowledge`, `listCurvatureList`.
  - Regret bound (`thm:low-regret-list`, `list-contextual-selection.tex:127-174`):
    `list_contextual_rec_regret_sq`, `list_contextual_rec_regret`, `list_contextual_rec_regret_log`.

## Formalization Notes

- In `list-contextual-selection.tex:157, 170`, the proof defines
  the dyadic scale index as `j = -⌈width(K, v_i) / (100 d)⌉` (omitting a logarithm); see
  `ErrataCounterexamples.lean` (`list_curvature_index_literal_false`). The formalization below
  selects `j` via `(1 / 2) ^ (j + 1) ≤ width(K_t, v_i) / (50 d) < (1 / 2) ^ j`.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

/-! ### 1. Curvature-path candidate discretization -/

section CurvatureDiscretization

private lemma exists_listCurvatureCandidates_aux {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin d)),
      D.card ≤ 200 * d ^ 4 + 1 ∧ (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      ∀ r : ℝ, 0 < r → ∃ p ∈ D, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤
          (4 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) ^ 3 / ((200 * d ^ 4 : ℕ) : ℝ)) *
            (sSup ((fun x ↦ ⟪u, x⟫_ℝ) '' K) - sInf ((fun x ↦ ⟪u, x⟫_ℝ) '' K)) :=
  Convex.exists_curvaturePath_discretization_of_compact_convex hKc hKcp hKne (k := 200 * d ^ 4)
    (by have hd4 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d hd; omega)

/-- Finite curvature-path discretization `D ⊆ K` of cardinality at most `200 * d ^ 4 + 1` for a
nonempty compact convex set `K ⊆ EuclideanSpace ℝ (Fin d)` when `1 ≤ d` (and `{0}` otherwise). -/
noncomputable def listCurvatureCandidates (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : 1 ≤ d ∧ Convex ℝ K ∧ IsCompact K ∧ K.Nonempty then
    Classical.choose (exists_listCurvatureCandidates_aux h.1 h.2.1 h.2.2.1 h.2.2.2)
  else {(0 : EuclideanSpace ℝ (Fin d))}

/-- Size of `listCurvatureCandidates d K` is at most `200 * d ^ 4 + 1`. -/
theorem card_listCurvatureCandidates_le (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    (listCurvatureCandidates d K).card ≤ 200 * d ^ 4 + 1 := by
  classical
  dsimp [listCurvatureCandidates]; split_ifs with h
  · exact (Classical.choose_spec (exists_listCurvatureCandidates_aux h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · simp

/-- Every point of `listCurvatureCandidates d K` lies in compact convex `K`. -/
theorem listCurvatureCandidates_subset {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty) :
    (listCurvatureCandidates d K : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := by
  classical
  dsimp [listCurvatureCandidates]; split_ifs with h
  · exact (Classical.choose_spec (exists_listCurvatureCandidates_aux h.1 h.2.1 h.2.2.1 h.2.2.2)).2.1
  · have hd0 : d = 0 := by_contra fun hdne ↦ h ⟨Nat.pos_of_ne_zero hdne, hKc, hKcp, hKne⟩
    subst hd0; intro x hx; simp only [Finset.coe_singleton, mem_singleton_iff] at hx
    obtain ⟨y, hy⟩ := hKne; rwa [hx, Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) y]

/-- `listCurvatureCandidates d K` is always nonempty. -/
theorem listCurvatureCandidates_nonempty (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    (listCurvatureCandidates d K).Nonempty := by
  classical
  dsimp [listCurvatureCandidates]; split_ifs with h
  · obtain ⟨p, hp, _⟩ := (Classical.choose_spec
      (exists_listCurvatureCandidates_aux h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2 1 one_pos
    exact ⟨p, hp⟩
  · exact Finset.singleton_nonempty 0

/-- Directional approximation guarantee for `listCurvatureCandidates d K`: when `1 ≤ d` and `K` is
nonempty, compact, and convex, every `Convex.curvaturePath K r` (`0 < r`) is approximated within
`Convex.width K u / (50 * d)` along all unit directions `u ∈ unitSphere d`. -/
theorem exists_mem_listCurvatureCandidates_approx {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ listCurvatureCandidates d K,
      ∀ u ∈ unitSphere d,
        |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤ Convex.width K u / (50 * (d : ℝ)) := by
  classical
  dsimp [listCurvatureCandidates]; split_ifs with h
  · obtain ⟨p, hp, happrox⟩ := (Classical.choose_spec
      (exists_listCurvatureCandidates_aux h.1 h.2.1 h.2.2.1 h.2.2.2)).2.2 r hr
    refine ⟨p, hp, fun u hu ↦ ?_⟩
    have h1 := happrox u (mem_unitSphere_iff.mp hu)
    rw [finrank_euclideanSpace_fin, ← Convex.width_def] at h1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine h1.trans_eq ?_; push_cast; field_simp [hd_ne]; ring
  · exact absurd ⟨hd, hKc, hKcp, hKne⟩ h

end CurvatureDiscretization

/-! ### 2. Online list contextual recommendation algorithm -/

section ListAlgorithm

/-- Action list offered on context `X` from knowledge set `K`, consisting of one best-response
action `bestResponseChoice X p` per candidate `p ∈ listCurvatureCandidates d K`. -/
noncomputable def listCurvatureOffer (d : ℕ)
    (K X : Set (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (listCurvatureCandidates d K).image (bestResponseChoice X)

@[simp, grind =] theorem mem_listCurvatureOffer_iff {d : ℕ}
    {K X : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ listCurvatureOffer d K X ↔
      ∃ p ∈ listCurvatureCandidates d K, bestResponseChoice X p = x := by
  classical
  dsimp [listCurvatureOffer]; exact Finset.mem_image

/-- Characterization of `listCurvatureOffer` under `[DecidableEq _]`. -/
theorem listCurvatureOffer_def (d : ℕ) [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (K X : Set (EuclideanSpace ℝ (Fin d))) :
    listCurvatureOffer d K X = (listCurvatureCandidates d K).image (bestResponseChoice X) := by
  ext x; simp [mem_listCurvatureOffer_iff]

/-- Set coercion of `listCurvatureOffer` as the image of `listCurvatureCandidates`. -/
theorem coe_listCurvatureOffer (d : ℕ) (K X : Set (EuclideanSpace ℝ (Fin d))) :
    (listCurvatureOffer d K X : Set (EuclideanSpace ℝ (Fin d))) =
      bestResponseChoice X '' (listCurvatureCandidates d K : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x; simp

/-- `listCurvatureOffer d K X` is always nonempty. -/
theorem listCurvatureOffer_nonempty (d : ℕ) (K X : Set (EuclideanSpace ℝ (Fin d))) :
    (listCurvatureOffer d K X).Nonempty := by
  obtain ⟨p, hp⟩ := listCurvatureCandidates_nonempty d K
  exact ⟨bestResponseChoice X p, mem_listCurvatureOffer_iff.mpr ⟨p, hp, rfl⟩⟩

/-- Cardinality of `listCurvatureOffer d K X` is at most `200 * d ^ 4 + 1`. -/
theorem card_listCurvatureOffer_le (d : ℕ) (K X : Set (EuclideanSpace ℝ (Fin d))) :
    (listCurvatureOffer d K X).card ≤ 200 * d ^ 4 + 1 := by
  classical
  dsimp [listCurvatureOffer]
  exact Finset.card_image_le.trans (card_listCurvatureCandidates_le d K)

/-- Every action in `listCurvatureOffer d K X` lies in compact nonempty `X`. -/
theorem listCurvatureOffer_subset {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXc : IsCompact X) (hXne : X.Nonempty) :
    (listCurvatureOffer d K X : Set (EuclideanSpace ℝ (Fin d))) ⊆ X := by
  intro x hx; obtain ⟨p, _, rfl⟩ := mem_listCurvatureOffer_iff.mp (Finset.mem_coe.mp hx)
  exact (mem_bestResponseSet_iff.mp (bestResponseChoice_mem hXc hXne p)).1

/-- Knowledge set `K_t` maintained by the curvature-path list contextual recommendation
algorithm, starting at `K_0 = unitBall d` and intersecting with `{w | 0 ≤ ⟪xStar t - x, w⟫_ℝ}`
over all offered actions `x ∈ listCurvatureOffer d K_t (X t)`. -/
noncomputable def listCurvatureKnowledge (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Set (EuclideanSpace ℝ (Fin d))
  | 0 => unitBall d
  | t + 1 =>
    listCurvatureKnowledge d X xStar t ∩
      ⋂ x ∈ listCurvatureOffer d (listCurvatureKnowledge d X xStar t) (X t),
        {w | 0 ≤ ⟪xStar t - x, w⟫_ℝ}

@[simp] theorem listCurvatureKnowledge_zero (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    listCurvatureKnowledge d X xStar 0 = unitBall d := by rfl

@[simp] theorem listCurvatureKnowledge_succ (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    listCurvatureKnowledge d X xStar (t + 1) =
      listCurvatureKnowledge d X xStar t ∩
        ⋂ x ∈ listCurvatureOffer d (listCurvatureKnowledge d X xStar t) (X t),
          {w | 0 ≤ ⟪xStar t - x, w⟫_ℝ} := by rfl

/-- Action list `L_t = listCurvatureOffer d (K_t) (X t)` offered at round `t`. -/
noncomputable def listCurvatureList (d : ℕ) (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  listCurvatureOffer d (listCurvatureKnowledge d X xStar t) (X t)

theorem listCurvatureList_def (d : ℕ) (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    listCurvatureList d X xStar t =
      listCurvatureOffer d (listCurvatureKnowledge d X xStar t) (X t) := by rfl

@[simp, grind =] theorem mem_listCurvatureList_iff {d : ℕ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ listCurvatureList d X xStar t ↔
      ∃ p ∈ listCurvatureCandidates d (listCurvatureKnowledge d X xStar t),
        bestResponseChoice (X t) p = x := mem_listCurvatureOffer_iff

/-- The offered action list `listCurvatureList d X xStar t` is always nonempty. -/
theorem listCurvatureList_nonempty (d : ℕ) (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : (listCurvatureList d X xStar t).Nonempty :=
  listCurvatureOffer_nonempty d _ _

/-- At every round `t`, `listCurvatureList d X xStar t` has size at most `200 * d ^ 4 + 1`. -/
theorem card_listCurvatureList_le (d : ℕ) (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (listCurvatureList d X xStar t).card ≤ 200 * d ^ 4 + 1 := card_listCurvatureOffer_le d _ _

/-- Every action in `listCurvatureList d X xStar t` belongs to compact nonempty `X t`. -/
theorem listCurvatureList_subset {d : ℕ} {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hXc : IsCompact (X t)) (hXne : (X t).Nonempty) :
    (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))) ⊆ X t :=
  listCurvatureOffer_subset _ hXc hXne

/-- The knowledge sets `listCurvatureKnowledge d X xStar` form an antitone sequence. -/
theorem listCurvatureKnowledge_antitone (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    Antitone (listCurvatureKnowledge d X xStar) := antitone_nat_of_succ_le fun _ ↦ inter_subset_left

/-- Every knowledge set `listCurvatureKnowledge d X xStar t` is contained in `unitBall d`. -/
theorem listCurvatureKnowledge_subset_unitBall (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    listCurvatureKnowledge d X xStar t ⊆ unitBall d := by
  induction t with | zero => simp | succ _ ih => exact inter_subset_left.trans ih

private lemma set_nonneg_inner_eq_halfspaceCut {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    {w : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪a, w⟫_ℝ} = halfspaceCut 0 a := by
  ext w; simp [halfspaceCut_def, real_inner_comm]

/-- Every knowledge set `listCurvatureKnowledge d X xStar t` is convex. -/
theorem listCurvatureKnowledge_convex (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Convex ℝ (listCurvatureKnowledge d X xStar t) := by
  induction t with
  | zero => simpa using convex_unitBall d
  | succ t ih =>
    rw [listCurvatureKnowledge_succ]
    refine ih.inter (convex_iInter fun x ↦ convex_iInter fun _ ↦ ?_)
    rw [set_nonneg_inner_eq_halfspaceCut]; exact convex_halfspaceCut 0 (xStar t - x)

/-- Every knowledge set `listCurvatureKnowledge d X xStar t` is topologically closed. -/
theorem isClosed_listCurvatureKnowledge (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IsClosed (listCurvatureKnowledge d X xStar t) := by
  induction t with
  | zero => simpa using isClosed_unitBall d
  | succ t ih =>
    rw [listCurvatureKnowledge_succ]
    refine ih.inter (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_)
    rw [set_nonneg_inner_eq_halfspaceCut]; exact isClosed_halfspaceCut 0 (xStar t - x)

/-- Every knowledge set `listCurvatureKnowledge d X xStar t` is compact. -/
theorem listCurvatureKnowledge_compact (d : ℕ)
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d))) (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IsCompact (listCurvatureKnowledge d X xStar t) :=
  (isCompact_unitBall d).of_isClosed_subset (isClosed_listCurvatureKnowledge d X xStar t)
    (listCurvatureKnowledge_subset_unitBall d X xStar t)

/-- Consistency invariant: whenever `wStar ∈ unitBall d` and `xStar s ∈ bestResponseSet (X s) wStar`
on compact nonempty `X s` for `s < T`, `wStar` remains in `listCurvatureKnowledge d X xStar t` for
every `t ≤ T`. -/
theorem mem_listCurvatureKnowledge {d T : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    {t : ℕ} (ht : t ≤ T) : wStar ∈ listCurvatureKnowledge d X xStar t := by
  induction t with
  | zero => exact hwStar
  | succ t ih =>
    have htT : t < T := by omega
    rw [listCurvatureKnowledge_succ, mem_inter_iff]
    refine ⟨ih htT.le, mem_iInter₂.mpr fun x hx ↦ ?_⟩
    have hxX := listCurvatureOffer_subset _ (hXc t htT) (hXne t htT) (Finset.mem_coe.mpr hx)
    change 0 ≤ ⟪xStar t - x, wStar⟫_ℝ; rw [inner_sub_left, sub_nonneg]
    exact (mem_bestResponseSet_iff.mp (hxStar t htT)).2 x hxX

end ListAlgorithm

/-! ### 3. `O(d^2 log d)` list contextual recommendation regret (`thm:low-regret-list`) -/

section ListContextualRegret

private lemma sum_nat_add_two_mul_half_pow_le (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j ≤ 6 := by
  have hexact : ∀ J : ℕ, ∑ j ∈ Finset.range (J + 1), ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j =
      6 - ((J : ℝ) + 4) * (1 / 2 : ℝ) ^ J := fun J ↦ by
    induction J with
    | zero => simp; norm_num
    | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  cases M with
  | zero => simp
  | succ J => rw [hexact J]; linarith [show 0 ≤ ((J : ℝ) + 4) * (1 / 2 : ℝ) ^ J by positivity]

private lemma width_le_two_of_subset_unitBall {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKsub : K ⊆ unitBall d) (hKne : K.Nonempty) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitSphere d) : Convex.width K u ≤ 2 := by
  have hu_norm : ‖u‖ = 1 := mem_unitSphere_iff.mp hu
  have habs : ∀ z ∈ K, |⟪u, z⟫_ℝ| ≤ 1 := fun z hz ↦ calc
    |⟪u, z⟫_ℝ| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
    _ = ‖z‖ := by rw [hu_norm, one_mul]
    _ ≤ 1 := mem_unitBall_iff.mp (hKsub hz)
  have hinf : (-1 : ℝ) ≤ sInf ((fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ) '' K) :=
    le_csInf (hKne.image _) fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ (abs_le.mp (habs z hz)).1
  have hsup : sSup ((fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ) '' K) ≤ 1 :=
    csSup_le (hKne.image _) fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ (abs_le.mp (habs z hz)).2
  rw [Convex.width_def]; linarith

private lemma listRoundLoss_le_inner_of_mem {d : ℕ}
    {wStar xStar x : EuclideanSpace ℝ (Fin d)} {L : Finset (EuclideanSpace ℝ (Fin d))}
    (hx : x ∈ L) :
    listRoundLoss wStar xStar (L : Set (EuclideanSpace ℝ (Fin d))) ≤ ⟪xStar - x, wStar⟫_ℝ := by
  have hle : ⟪wStar, x⟫_ℝ ≤
      sSup ((fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪wStar, y⟫_ℝ) '' (L : Set _)) :=
    le_csSup (L.finite_toSet.image _).bddAbove (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hx))
  rw [listRoundLoss_def, inner_sub_left, real_inner_comm xStar wStar, real_inner_comm wStar x]
  linarith

private lemma active_round_sep_props {d T : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    {t : ℕ} (ht : t < T)
    (hloss : 0 < listRoundLoss wStar (xStar t)
      (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))))
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ listCurvatureCandidates d (listCurvatureKnowledge d X xStar t)) :
    let x := bestResponseChoice (X t) p
    let v := ‖xStar t - x‖⁻¹ • (xStar t - x)
    v ∈ unitSphere d ∧
      listRoundLoss wStar (xStar t)
        (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 * Convex.width (listCurvatureKnowledge d X xStar t) v ∧
      0 < Convex.width (listCurvatureKnowledge d X xStar t) v ∧
      Convex.width (listCurvatureKnowledge d X xStar t) v ≤ 2 ∧
      ⟪v, p⟫_ℝ ≤ 0 ∧
      ∀ w ∈ listCurvatureKnowledge d X xStar (t + 1), 0 ≤ ⟪v, w⟫_ℝ := by
  intro x v
  have hxL : x ∈ listCurvatureList d X xStar t := mem_listCurvatureList_iff.mpr ⟨p, hp, rfl⟩
  have hne : xStar t ≠ x := fun heq ↦ by
    have h1 := listRoundLoss_le_inner_of_mem (wStar := wStar) (xStar := xStar t) hxL
    rw [heq, sub_self, inner_zero_left] at h1; rw [heq] at hloss; linarith
  have hx_br := bestResponseChoice_mem (hXc t ht) (hXne t ht) p
  have hcase := reduction_round_case_two (hXsub t ht) (hxStar t ht) hx_br hne
  have hwK := mem_listCurvatureKnowledge hwStar hXc hXne hxStar ht.le
  have hpK : p ∈ listCurvatureKnowledge d X xStar t :=
    listCurvatureCandidates_subset (listCurvatureKnowledge_convex d X xStar t)
      (listCurvatureKnowledge_compact d X xStar t) ⟨wStar, hwK⟩ (Finset.mem_coe.mpr hp)
  have hinner_w : ⟪wStar - p, v⟫_ℝ ≤ Convex.width (listCurvatureKnowledge d X xStar t) v := by
    rw [inner_sub_left, real_inner_comm v wStar, real_inner_comm v p]
    exact Convex.inner_sub_inner_le_width
      (listCurvatureKnowledge_compact d X xStar t).isBounded hwK hpK v
  have hloss_le : listRoundLoss wStar (xStar t)
      (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))) ≤
      2 * Convex.width (listCurvatureKnowledge d X xStar t) v := by
    linarith [listRoundLoss_le_inner_of_mem (wStar := wStar) (xStar := xStar t) hxL, hcase.2.2]
  have hnorm_pos : 0 < ‖xStar t - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hvp_nonpos : ⟪v, p⟫_ℝ ≤ 0 := by
    dsimp [v]; rw [real_inner_smul_left, inner_sub_left]
    have hmax := (mem_bestResponseSet_iff.mp hx_br).2 (xStar t)
      (mem_bestResponseSet_iff.mp (hxStar t ht)).1
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) (by linarith)
  have hw_nonneg : ∀ w ∈ listCurvatureKnowledge d X xStar (t + 1), 0 ≤ ⟪v, w⟫_ℝ := fun w hw ↦ by
    rw [listCurvatureKnowledge_succ, mem_inter_iff] at hw
    dsimp [v]; rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (mem_iInter₂.mp hw.2 x hxL)
  exact ⟨hcase.1, hloss_le, by linarith,
    width_le_two_of_subset_unitBall (listCurvatureKnowledge_subset_unitBall d X xStar t)
      ⟨wStar, hwK⟩ hcase.1, hvp_nonpos, hw_nonneg⟩

private noncomputable def dyadicBucket (M : ℕ) (x : ℝ) : ℕ := by
  classical
  let S : Finset ℕ := (Finset.range M).filter (fun j ↦ (1 / 2 : ℝ) ^ (j + 1) ≤ x)
  exact if h : S.Nonempty then S.min' h else 0

private lemma dyadicBucket_spec {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx_lo : (1 / 2 : ℝ) ^ M ≤ x) (hx_hi : x < 1) :
    dyadicBucket M x < M ∧ (1 / 2 : ℝ) ^ (dyadicBucket M x + 1) ≤ x ∧
      x < (1 / 2 : ℝ) ^ dyadicBucket M x := by
  classical
  let S : Finset ℕ := (Finset.range M).filter (fun j ↦ (1 / 2 : ℝ) ^ (j + 1) ≤ x)
  have hSne : S.Nonempty := ⟨M - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hM]⟩⟩
  have hEq : dyadicBucket M x = S.min' hSne := by
    dsimp [dyadicBucket]; split_ifs with h; exacts [rfl, absurd hSne h]
  set j : ℕ := dyadicBucket M x
  have hj_mem : j ∈ S := hEq ▸ Finset.min'_mem S hSne
  have hj_lt : j < M := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  refine ⟨hj_lt, (Finset.mem_filter.mp hj_mem).2, ?_⟩
  cases hj : j with
  | zero => simpa using hx_hi
  | succ k =>
    have hk_not : k ∉ S := fun hm ↦ by have hle : j ≤ k := hEq ▸ Finset.min'_le S k hm; omega
    simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hk_not
    exact hk_not (by omega)

private lemma bucket_round_contraction {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    {t : ℕ} (ht : t < T)
    (hloss : 0 < listRoundLoss wStar (xStar t)
      (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))))
    {wMin : ℝ}
    (hwMin : ∀ p ∈ listCurvatureCandidates d (listCurvatureKnowledge d X xStar t),
      wMin ≤ Convex.width (listCurvatureKnowledge d X xStar t)
        (‖xStar t - bestResponseChoice (X t) p‖⁻¹ • (xStar t - bestResponseChoice (X t) p)))
    {j : ℕ} (hr_le : (1 / 2 : ℝ) ^ (j + 1) ≤ wMin / (50 * (d : ℝ))) :
    volume.real (listCurvatureKnowledge d X xStar (t + 1) +
        (1 / 2 : ℝ) ^ (j + 1) • unitBall d) ≤
      (9 / 10 : ℝ) * volume.real (listCurvatureKnowledge d X xStar t +
        (1 / 2 : ℝ) ^ (j + 1) • unitBall d) := by
  let K_t := listCurvatureKnowledge d X xStar t
  let r : ℝ := (1 / 2 : ℝ) ^ (j + 1)
  have hr_pos : 0 < r := by positivity
  have hwK := mem_listCurvatureKnowledge hwStar hXc hXne hxStar ht.le
  have hKc := listCurvatureKnowledge_convex d X xStar t
  have hKcp := listCurvatureKnowledge_compact d X xStar t
  obtain ⟨p_l, hp_l, happrox⟩ :=
    exists_mem_listCurvatureCandidates_approx hd hKc hKcp ⟨wStar, hwK⟩ hr_pos
  let v_l := ‖xStar t - bestResponseChoice (X t) p_l‖⁻¹ • (xStar t - bestResponseChoice (X t) p_l)
  have hsep := active_round_sep_props hwStar hXc hXne hXsub hxStar ht hloss hp_l
  have hv_norm : ‖v_l‖ = 1 := mem_unitSphere_iff.mp hsep.1
  have hw_pos : 0 < Convex.width K_t v_l := hsep.2.2.1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_lt : 16 * Real.exp 1 * (d : ℝ) < 50 * (d : ℝ) := by
    nlinarith [Real.exp_one_lt_three]
  have hden_pos : 0 < 16 * Real.exp 1 * (d : ℝ) := by have := Real.exp_pos 1; positivity
  let b : ℝ := Convex.width K_t v_l / (50 * (d : ℝ))
  have hr_le_w : r ≤ Convex.width K_t v_l / (16 * Real.exp 1 * (d : ℝ)) := calc
    r ≤ wMin / (50 * (d : ℝ)) := hr_le
    _ ≤ b := div_le_div_of_nonneg_right (hwMin p_l hp_l) (by positivity)
    _ ≤ Convex.width K_t v_l / (16 * Real.exp 1 * (d : ℝ)) :=
        div_le_div_of_nonneg_left hw_pos.le hden_pos hden_lt.le
  have hb_lt : |b| < Convex.width K_t v_l / (16 * Real.exp 1 * (d : ℝ)) := by
    rw [abs_of_pos (div_pos hw_pos (by positivity))]
    exact div_lt_div_of_pos_left hw_pos hden_pos hden_lt
  let c : EuclideanSpace ℝ (Fin d) := Convex.curvaturePath K_t r
  have hsub : listCurvatureKnowledge d X xStar (t + 1) ⊆ K_t ∩ {w | -b ≤ ⟪v_l, w - c⟫_ℝ} := by
    intro w hw
    refine ⟨listCurvatureKnowledge_antitone d X xStar (Nat.le_succ t) hw, ?_⟩
    have hdiff_eq : ⟪v_l, w - c⟫_ℝ = ⟪v_l, w⟫_ℝ - ⟪v_l, p_l⟫_ℝ - ⟪c - p_l, v_l⟫_ℝ := by
      rw [real_inner_comm v_l (c - p_l), ← inner_sub_right, ← inner_sub_right]; congr 1; abel
    change -b ≤ ⟪v_l, w - c⟫_ℝ
    linarith [hsep.2.2.2.2.2 w hw, hsep.2.2.2.2.1, (abs_le.mp (happrox v_l hsep.1)).2]
  have hmono : volume.real (listCurvatureKnowledge d X xStar (t + 1) + r • unitBall d) ≤
      volume.real ((K_t ∩ {w | -b ≤ ⟪v_l, w - c⟫_ℝ}) + r • unitBall d) :=
    ENNReal.toReal_mono (((hKcp.inter_right (isClosed_le continuous_const
      (continuous_const.inner (continuous_id.sub continuous_const)))).add
      ((isCompact_unitBall d).smul r)).measure_lt_top (μ := volume)).ne
      (measure_mono (add_subset_add_right hsub))
  have hred := volumeReal_inter_halfspace_add_closedBall_le_of_compact_convex hd hKc hKcp
    ⟨wStar, hwK⟩ hv_norm b hr_pos hr_le_w (Or.inr hb_lt)
  dsimp only at hred; rw [← Convex.curvaturePath_def, ← unitBall_def] at hred
  exact hmono.trans hred

private lemma bucket_card_le {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (B : Finset ℕ) (hBT : ∀ t ∈ B, t < T) (j : ℕ)
    (hcontract : ∀ t ∈ B,
      volume.real (listCurvatureKnowledge d X xStar (t + 1) +
        (1 / 2 : ℝ) ^ (j + 1) • unitBall d) ≤
      (9 / 10 : ℝ) * volume.real (listCurvatureKnowledge d X xStar t +
        (1 / 2 : ℝ) ^ (j + 1) • unitBall d)) :
    (B.card : ℝ) ≤ (d : ℝ) * ((j : ℝ) + 2) * (Real.log 2 / Real.log (10 / 9)) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  let r : ℝ := (1 / 2 : ℝ) ^ (j + 1)
  have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  let Φ : ℕ → ℝ := fun t ↦ volume.real (listCurvatureKnowledge d X xStar t + r • unitBall d)
  have hKr_comp : ∀ t, IsCompact (listCurvatureKnowledge d X xStar t + r • unitBall d) := fun t ↦
    (listCurvatureKnowledge_compact d X xStar t).add ((isCompact_unitBall d).smul r)
  have hΦ_mono : ∀ t, Φ (t + 1) ≤ Φ t := fun t ↦
    ENNReal.toReal_mono ((hKr_comp t).measure_lt_top (μ := volume)).ne
      (measure_mono (add_subset_add_right
        (listCurvatureKnowledge_antitone d X xStar (Nat.le_succ t))))
  have hΦ_iter : ∀ k ≤ T, Φ k ≤ (9 / 10 : ℝ) ^ ((B.filter (· < k)).card) * Φ 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hkB : k ∈ B
      · have hfilter : B.filter (· < k + 1) = insert k (B.filter (· < k)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
          exact ⟨fun ⟨hxB, h⟩ ↦ h.elim (fun hlt ↦ Or.inr ⟨hxB, hlt⟩) Or.inl,
            by rintro (rfl | ⟨hxB, hlt⟩); exacts [⟨hkB, Or.inr rfl⟩, ⟨hxB, Or.inl hlt⟩]⟩
        rw [hfilter, Finset.card_insert_of_notMem (by simp), pow_succ']
        have := hcontract k hkB; have := ih (by omega); nlinarith
      · have hfilter : B.filter (· < k + 1) = B.filter (· < k) := by
          ext x; simp only [Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
          exact ⟨fun ⟨hxB, h⟩ ↦ ⟨hxB, h.resolve_right fun heq ↦ hkB (heq ▸ hxB)⟩,
            fun ⟨hxB, hlt⟩ ↦ ⟨hxB, Or.inl hlt⟩⟩
        rw [hfilter]; exact (hΦ_mono k).trans (ih (by omega))
  have hΦ_T := hΦ_iter T le_rfl
  rw [Finset.filter_true_of_mem fun t ht ↦ hBT t ht] at hΦ_T
  have hΦ_low : r ^ d * volume.real (unitBall d) ≤ Φ T := by
    have hsub : wStar +ᵥ (r • unitBall d) ⊆ listCurvatureKnowledge d X xStar T + r • unitBall d :=
      fun _ ⟨z, hz, hz_eq⟩ ↦
        hz_eq ▸ ⟨wStar, mem_listCurvatureKnowledge hwStar hXc hXne hxStar le_rfl, z, hz, rfl⟩
    have hle := ENNReal.toReal_mono ((hKr_comp T).measure_lt_top (μ := volume)).ne
      (measure_mono hsub)
    rwa [← measureReal_def, ← measureReal_def, measureReal_def, measure_vadd, ← measureReal_def,
      Convex.volumeReal_smul_nonneg hr_pos.le, finrank_euclideanSpace_fin] at hle
  have hΦ_high : Φ 0 ≤ (2 : ℝ) ^ d * volume.real (unitBall d) := by
    have hsub : listCurvatureKnowledge d X xStar 0 + r • unitBall d ⊆ (2 : ℝ) • unitBall d := by
      rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := mem_unitBall_iff.mp (by simpa using hx)
      have hz1 : ‖z‖ ≤ 1 := mem_unitBall_iff.mp hz
      have hnorm : ‖x + r • z‖ ≤ 2 := (norm_add_le x (r • z)).trans
        (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith)
      refine ⟨(2 : ℝ)⁻¹ • (x + r • z), mem_unitBall_iff.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
    have hle := ENNReal.toReal_mono
      (((isCompact_unitBall d).smul (2 : ℝ)).measure_lt_top (μ := volume)).ne (measure_mono hsub)
    rwa [← measureReal_def, ← measureReal_def,
      Convex.volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 2), finrank_euclideanSpace_fin] at hle
  have hpow_le : r ^ d ≤ (9 / 10 : ℝ) ^ B.card * (2 : ℝ) ^ d :=
    le_of_mul_le_mul_right (hΦ_low.trans (hΦ_T.trans ((mul_le_mul_of_nonneg_left hΦ_high
      (pow_nonneg (by norm_num) _)).trans_eq (by ring)))) (isConvexBody_unitBall d).volumeReal_pos
  have h1 : 1 ≤ (9 / 10 : ℝ) ^ B.card * (2 : ℝ) ^ (d * (j + 2)) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * (j + 1)))
    have hlhs : r ^ d * (2 : ℝ) ^ (d * (j + 1)) = 1 := by
      dsimp [r]; rw [← pow_mul, mul_comm (j + 1) d, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      norm_num
    have hrhs : (9 / 10 : ℝ) ^ B.card * (2 : ℝ) ^ d * (2 : ℝ) ^ (d * (j + 1)) =
        (9 / 10 : ℝ) ^ B.card * (2 : ℝ) ^ (d * (j + 2)) := by rw [mul_assoc, ← pow_add]; ring_nf
    linarith
  have hlog := Real.log_le_log zero_lt_one h1
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv,
    show ((d * (j + 2) : ℕ) : ℝ) = (d : ℝ) * ((j : ℝ) + 2) by push_cast; ring] at hlog
  have hlog109 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  calc (B.card : ℝ) ≤ ((d : ℝ) * ((j : ℝ) + 2) * Real.log 2) / Real.log (10 / 9) :=
        (le_div_iff₀ hlog109).mpr (by linarith)
    _ = (d : ℝ) * ((j : ℝ) + 2) * (Real.log 2 / Real.log (10 / 9)) := by ring

private lemma list_mid_buckets_sum_le {d T M : ℕ} (hd : 1 ≤ d) (hM_pos : 1 ≤ M)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    {wMin : ℕ → ℝ}
    (hwMin_le : ∀ t, ∀ p ∈ listCurvatureCandidates d (listCurvatureKnowledge d X xStar t),
      wMin t ≤ Convex.width (listCurvatureKnowledge d X xStar t)
        (‖xStar t - bestResponseChoice (X t) p‖⁻¹ • (xStar t - bestResponseChoice (X t) p)))
    {S_mid : Finset ℕ}
    (hS_mid : ∀ t ∈ S_mid, t < T ∧
      0 < listRoundLoss wStar (xStar t)
        (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))) ∧
      listRoundLoss wStar (xStar t)
        (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 * wMin t ∧
      wMin t ≤ 2 ∧ (1 / 2 : ℝ) ^ M ≤ wMin t / (50 * (d : ℝ))) :
    ∑ t ∈ S_mid, listRoundLoss wStar (xStar t)
        (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d))) ≤
      (600 * Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2 := by
  classical
  let loss : ℕ → ℝ := fun t ↦
    listRoundLoss wStar (xStar t) (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d)))
  let bucket : ℕ → ℕ := fun t ↦ dyadicBucket M (wMin t / (50 * (d : ℝ)))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog109 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hbucket_mid : ∀ t ∈ S_mid, bucket t < M ∧
      (1 / 2 : ℝ) ^ (bucket t + 1) ≤ wMin t / (50 * (d : ℝ)) ∧
      wMin t / (50 * (d : ℝ)) < (1 / 2 : ℝ) ^ bucket t := fun t ht ↦ by
    obtain ⟨_, _, _, hw2, hlo⟩ := hS_mid t ht
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact dyadicBucket_spec hM_pos hlo ((div_lt_one (by positivity)).mpr (by linarith))
  have hmid_part : ∑ t ∈ S_mid, loss t =
      ∑ j ∈ Finset.range M, ∑ t ∈ S_mid.filter (fun t ↦ bucket t = j), loss t := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ht ↦ ⟨bucket t, (hbucket_mid t ht).1, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t hti htj; simp only [Finset.mem_filter] at hti htj; exact hij (hti.2.symm.trans htj.2)
  have hbucket_sum : ∀ j ∈ Finset.range M,
      ∑ t ∈ S_mid.filter (fun t ↦ bucket t = j), loss t ≤
        (100 * (Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2) *
          (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := fun j _ ↦ by
    let B_j := S_mid.filter (fun t ↦ bucket t = j)
    have hcard := bucket_card_le hd hwStar hXc hXne hxStar B_j
      (fun t ht ↦ (hS_mid t (Finset.mem_filter.mp ht).1).1) j fun t ht ↦ by
        rcases Finset.mem_filter.mp ht with ⟨htM, rfl⟩
        exact bucket_round_contraction hd hwStar hXc hXne hXsub hxStar
          (hS_mid t htM).1 (hS_mid t htM).2.1 (hwMin_le t) (hbucket_mid t htM).2.1
    have hloss_each : ∀ t ∈ B_j, loss t ≤ 100 * (d : ℝ) * (1 / 2 : ℝ) ^ j := fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨htM, rfl⟩
      have h1 : wMin t < 50 * (d : ℝ) * (1 / 2 : ℝ) ^ bucket t :=
        ((div_lt_iff₀ (by positivity)).mp (hbucket_mid t htM).2.2).trans_eq (mul_comm _ _)
      linarith [(hS_mid t htM).2.2.1]
    calc ∑ t ∈ B_j, loss t ≤ ∑ _t ∈ B_j, (100 * (d : ℝ) * (1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum hloss_each
      _ = (B_j.card : ℝ) * (100 * (d : ℝ) * (1 / 2 : ℝ) ^ j) := by simp
      _ ≤ ((d : ℝ) * ((j : ℝ) + 2) * (Real.log 2 / Real.log (10 / 9))) *
            (100 * (d : ℝ) * (1 / 2 : ℝ) ^ j) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (100 * (Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2) *
            (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := by ring
  calc ∑ t ∈ S_mid, loss t
      = ∑ j ∈ Finset.range M, ∑ t ∈ S_mid.filter (fun t ↦ bucket t = j), loss t := hmid_part
    _ ≤ ∑ j ∈ Finset.range M, (100 * (Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2) *
          (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := Finset.sum_le_sum hbucket_sum
    _ = (100 * (Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2) *
          ∑ j ∈ Finset.range M, ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j := by rw [← Finset.mul_sum]
    _ ≤ (100 * (Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2) * 6 :=
        mul_le_mul_of_nonneg_left (sum_nat_add_two_mul_half_pow_le M) (by positivity)
    _ = (600 * Real.log 2 / Real.log (10 / 9)) * (d : ℝ) ^ 2 := by ring

/-- `O(d^2)` regret bound for the curvature-path discretization list contextual recommendation
algorithm (`thm:low-regret-list`, `list-contextual-selection.tex:127-174`). -/
theorem list_contextual_rec_regret_sq {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar) :
    listRecRegret wStar xStar
        (fun t ↦ (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d)))) T ≤
      (600 * Real.log 2 / Real.log (10 / 9) + 1) * (d : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [listRecRegret_def, Finset.range_zero, Finset.sum_empty]
    have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num); positivity
  let loss : ℕ → ℝ := fun t ↦
    listRoundLoss wStar (xStar t) (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d)))
  let v : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t p ↦
    ‖xStar t - bestResponseChoice (X t) p‖⁻¹ • (xStar t - bestResponseChoice (X t) p)
  let wMin : ℕ → ℝ := fun t ↦
    ((listCurvatureCandidates d (listCurvatureKnowledge d X xStar t)).image
      (fun p ↦ Convex.width (listCurvatureKnowledge d X xStar t) (v t p))).min'
      ((listCurvatureCandidates_nonempty d _).image _)
  have hwMin_mem : ∀ t, ∃ p ∈ listCurvatureCandidates d (listCurvatureKnowledge d X xStar t),
      Convex.width (listCurvatureKnowledge d X xStar t) (v t p) = wMin t := fun t ↦ by
    simpa [wMin] using Finset.min'_mem _ ((listCurvatureCandidates_nonempty d _).image _)
  have hwMin_le : ∀ t, ∀ p ∈ listCurvatureCandidates d (listCurvatureKnowledge d X xStar t),
      wMin t ≤ Convex.width (listCurvatureKnowledge d X xStar t) (v t p) := fun t p hp ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  let S_act : Finset ℕ := (Finset.range T).filter (fun t ↦ 0 < loss t)
  have hreg_act : listRecRegret wStar xStar
      (fun t ↦ (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d)))) T ≤
      ∑ t ∈ S_act, loss t := by
    rw [listRecRegret_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range T) (fun t ↦ 0 < loss t)]
    have hnonpos : ∑ t ∈ (Finset.range T).filter (fun t ↦ ¬ 0 < loss t), loss t ≤ 0 :=
      Finset.sum_nonpos fun t ht ↦ not_lt.mp (Finset.mem_filter.mp ht).2
    linarith
  have hact_prop : ∀ t ∈ S_act, loss t ≤ 2 * wMin t ∧ 0 < wMin t ∧ wMin t ≤ 2 := fun t ht ↦ by
    obtain ⟨htT, hloss⟩ := Finset.mem_filter.mp ht; obtain ⟨p_i, hp_i, hw_eq⟩ := hwMin_mem t
    have hsep := active_round_sep_props hwStar hXc hXne hXsub hxStar
      (Finset.mem_range.mp htT) hloss hp_i
    rw [← hw_eq]; exact ⟨hsep.2.1, hsep.2.2.1, hsep.2.2.2.1⟩
  let M : ℕ := Nat.clog 2 (200 * d * T)
  have hM_pos : 1 ≤ M := by
    have : 2 ≤ 200 * d * T := by nlinarith
    exact Nat.succ_le_of_lt (Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < 200 * d * T))
  have hM_inv : (1 / 2 : ℝ) ^ M ≤ 1 / (200 * (d : ℝ) * (T : ℝ)) := by
    have hpowR : (200 * (d : ℝ) * (T : ℝ)) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (200 * d * T)
    rw [one_div, inv_pow, one_div]; exact inv_anti₀ (by positivity) hpowR
  let S_small : Finset ℕ := S_act.filter (fun t ↦ wMin t / (50 * (d : ℝ)) < (1 / 2 : ℝ) ^ M)
  let S_mid : Finset ℕ := S_act.filter (fun t ↦ ¬ wMin t / (50 * (d : ℝ)) < (1 / 2 : ℝ) ^ M)
  have hsplit_act : ∑ t ∈ S_act, loss t = (∑ t ∈ S_small, loss t) + ∑ t ∈ S_mid, loss t :=
    (Finset.sum_filter_add_sum_filter_not S_act _ loss).symm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hT_posR : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hsmall_each : ∀ t ∈ S_small, loss t ≤ 1 / (T : ℝ) := fun t ht ↦ by
    obtain ⟨htA, hlt⟩ := Finset.mem_filter.mp ht
    have h1 : wMin t < 50 * (d : ℝ) * (1 / 2 : ℝ) ^ M :=
      ((div_lt_iff₀ (by positivity)).mp hlt).trans_eq (mul_comm _ _)
    calc loss t ≤ 2 * wMin t := (hact_prop t htA).1
      _ ≤ 100 * (d : ℝ) * (1 / 2 : ℝ) ^ M := by linarith
      _ ≤ 100 * (d : ℝ) * (1 / (200 * (d : ℝ) * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hM_inv (by positivity)
      _ = 1 / (2 * (T : ℝ)) := by field_simp [hd_pos.ne', hT_posR.ne']; norm_num
      _ ≤ 1 / (T : ℝ) := div_le_div_of_nonneg_left zero_le_one hT_posR (by linarith)
  have hsmall_sum : ∑ t ∈ S_small, loss t ≤ (d : ℝ) ^ 2 := by
    have hcard_le : (S_small.card : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans
        ((Finset.card_filter_le _ _).trans (by simp)))
    have h1 : ∑ t ∈ S_small, loss t ≤ 1 := calc
      ∑ t ∈ S_small, loss t ≤ ∑ _t ∈ S_small, (1 / (T : ℝ)) := Finset.sum_le_sum hsmall_each
      _ = (S_small.card : ℝ) * (1 / (T : ℝ)) := by simp
      _ ≤ (T : ℝ) * (1 / (T : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1 := by field_simp [hT_posR.ne']
    linarith [one_le_pow₀ (by exact_mod_cast hd : (1 : ℝ) ≤ d) (n := 2)]
  have hmid_sum := list_mid_buckets_sum_le hd hM_pos hwStar hXc hXne hXsub hxStar hwMin_le
    (S_mid := S_mid) fun t ht ↦ by
      obtain ⟨htA, hge⟩ := Finset.mem_filter.mp ht; obtain ⟨htR, hloss⟩ := Finset.mem_filter.mp htA
      exact ⟨Finset.mem_range.mp htR, hloss, (hact_prop t htA).1, (hact_prop t htA).2.2,
        not_lt.mp hge⟩
  linarith [hreg_act, hsplit_act, hsmall_sum, hmid_sum]

private lemma sq_bound_le_mul_log (d : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (600 * Real.log 2 / Real.log (10 / 9) + 1) * (d : ℝ) ^ 2 ≤
      (900 * Real.log 2 / Real.log (10 / 9) + 2) * (d : ℝ) ^ 2 * Real.log y := by
  have hlog2_gt : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog109 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hc_nonneg : 0 ≤ Real.log 2 / Real.log (10 / 9) := div_nonneg (by linarith) hlog109.le
  have hsum : 600 * Real.log 2 / Real.log (10 / 9) + 1 ≤
      (900 * Real.log 2 / Real.log (10 / 9) + 2) * Real.log 2 := by
    simp only [mul_div_assoc]; nlinarith
  have hlog_pos : 0 ≤ 900 * Real.log 2 / Real.log (10 / 9) + 2 := by positivity
  exact ((mul_le_mul_of_nonneg_right hsum (sq_nonneg (d : ℝ))).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hy) (by positivity))

/-- `O(d^2 log (d + 1))` regret bound for `listCurvatureList` valid for every `1 ≤ d`
(`thm:low-regret-list`, `list-contextual-selection.tex:127-174`). -/
theorem list_contextual_rec_regret {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar) :
    listRecRegret wStar xStar
        (fun t ↦ (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d)))) T ≤
      (900 * Real.log 2 / Real.log (10 / 9) + 2) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) + 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact (list_contextual_rec_regret_sq hd hwStar hXc hXne hXsub hxStar).trans
    (sq_bound_le_mul_log d (by linarith))

/-- `O(d^2 log d)` regret bound for `listCurvatureList` for `2 ≤ d` (`thm:low-regret-list`,
`list-contextual-selection.tex:127-174`). -/
theorem list_contextual_rec_regret_log {d T : ℕ} (hd : 2 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar) :
    listRecRegret wStar xStar
        (fun t ↦ (listCurvatureList d X xStar t : Set (EuclideanSpace ℝ (Fin d)))) T ≤
      (900 * Real.log 2 / Real.log (10 / 9) + 2) * (d : ℝ) ^ 2 * Real.log (d : ℝ) :=
  (list_contextual_rec_regret_sq (by omega) hwStar hXc hXne hXsub hxStar).trans
    (sq_bound_le_mul_log d (by exact_mod_cast hd))

end ListContextualRegret

end Papers.arxiv_2106_04819
