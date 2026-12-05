module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Amal Nathan, "$\pi$ and Arc-Length",
   arXiv:2104.09788 (v1), https://arxiv.org/abs/2104.09788. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Cavex Segments, Secant-Measure, and Tangent-Measure

Formalizes Definitions 1–6, the Taxicab-metric perimeter remark, the tangent-intersection
triangle inequalities (`Fig-3.pdf`), and the first part of Lemma 2 of Section 4 of
Joseph Amal Nathan, *"$\pi$ and Arc-Length"* (`arXiv:2104.09788v1`).

## Main declarations

- `graphCurve`, `taxicabGraphCurve`: planar graph embeddings into `EuclideanSpace ℝ (Fin 2)` and
  `WithLp 1 (ℝ × ℝ)` corresponding to Definitions 5 and 6.
- `IsSmoothGraphCurve`, `IntervalPartition`, `polygonalLength`, `IsRectifiableGraph`,
  `graphArcLength`: Definitions 1–4.
- `taxicabPolygonalLength_eq_of_monotoneOn`: Taxicab perimeter invariance (`Fig-2.pdf`).
- `IsCavexOn`, `IsStrictCavexOn`: convex-or-concave ("cavex") and strictly cavex graph segments.
- `tangentMeet`, `secantMeasure`, `tangentMeasure`: secant-measure $S(\Omega)$ and
  tangent-measure $T(\Omega)$ (Equation `\eqref{stm}`).
- `secantMeasure_le_tangentMeasure`, `secantMeasure_lt_tangentMeasure`: Lemma 2 (`\label{L2}`,
  first assertion).

## Source correspondence

- Definitions 1–6 (`pi-rnl-rev_3.tex:93-101`).
- Taxicab metric invariance (`pi-rnl-rev_3.tex:109`, `Fig-2.pdf`).
- Cavex segment, secant-measure $S(\Omega_k)$, tangent-measure $T(\Omega_k)$, Equation `\eqref{stm}`
  (`pi-rnl-rev_3.tex:116-120`, `Fig-3.pdf`).
- Lemma 2 (`\label{L2}`, `pi-rnl-rev_3.tex:122-126`).

## Formalization Notes

- In Lemma 2, the paper defines a cavex segment as either convex or concave and
  states strict inequality $S(\Omega) < T(\Omega)$, whereas in Theorem 2 it notes
  $S(\Omega_n) = T(\Omega_n)$ on straight lines. We prove $S(\Omega) \le T(\Omega)$ for general
  `IsCavexOn` and $S(\Omega) < T(\Omega)$ under `IsStrictCavexOn`.
-/

public section

namespace Papers.arxiv_2104_09788

open Real Filter Topology Set

/-! ### Planar Metrics, Graph Curves, and Partitions (Definitions 1–6) -/

/-- Graph point $(x, f(x))$ in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` (Definition 5). -/
@[expose] noncomputable def graphCurve (f : ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, f x]

/-- Graph point $(x, f(x))$ in the Taxicab plane `WithLp 1 (ℝ × ℝ)` (Definition 6). -/
@[expose] def taxicabGraphCurve (f : ℝ → ℝ) (x : ℝ) : WithLp 1 (ℝ × ℝ) :=
  WithLp.toLp 1 (x, f x)

lemma graphCurve_def (f : ℝ → ℝ) (x : ℝ) :
    graphCurve f x = (!₂[x, f x] : EuclideanSpace ℝ (Fin 2)) := rfl

lemma taxicabGraphCurve_def (f : ℝ → ℝ) (x : ℝ) :
    taxicabGraphCurve f x = WithLp.toLp 1 (x, f x) := rfl

/-- Definition 5: Euclidean distance between $(x_1, f(x_1))$ and $(x_2, f(x_2))$ equals
$\sqrt{(x_1 - x_2)^2 + (f(x_1) - f(x_2))^2}$. -/
theorem dist_graphCurve (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    dist (graphCurve f x₁) (graphCurve f x₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (f x₁ - f x₂) ^ 2) := by
  rw [graphCurve_def, graphCurve_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Definition 6: Taxicab distance between $(x_1, f(x_1))$ and $(x_2, f(x_2))$ equals
$|x_1 - x_2| + |f(x_1) - f(x_2)|$. -/
theorem dist_taxicabGraphCurve (f : ℝ → ℝ) (x₁ x₂ : ℝ) :
    dist (taxicabGraphCurve f x₁) (taxicabGraphCurve f x₂) =
      |x₁ - x₂| + |f x₁ - f x₂| := by
  rw [taxicabGraphCurve_def, taxicabGraphCurve_def, WithLp.prod_dist_eq_add (by norm_num)]
  simp [Real.dist_eq]

/-- Definition 1: A smooth graph curve on $[a, b]$ ($a < b$) is continuous on $[a, b]$ and
differentiable (possessing tangent slopes) throughout $[a, b]$. -/
@[expose] def IsSmoothGraphCurve (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn f (Set.Icc a b) ∧ DifferentiableOn ℝ f (Set.Icc a b)

/-- A finite partition $\Omega = \{c = x_0 < x_1 < \dots < x_k = d\}$ ($k \ge 1$) of $[c, d]$. -/
structure IntervalPartition (c d : ℝ) where
  /-- Number of subintervals $k \ge 1$. -/
  steps : ℕ
  /-- Positivity of the number of subintervals. -/
  steps_pos : 0 < steps
  /-- Strictly increasing grid points $x_0 < x_1 < \dots < x_k$. -/
  pts : Fin (steps + 1) → ℝ
  /-- Strict monotonicity of the grid points. -/
  strictMono : StrictMono pts
  /-- Left endpoint $x_0 = c$. -/
  left_eq : pts 0 = c
  /-- Right endpoint $x_k = d$. -/
  right_eq : pts (Fin.last steps) = d

/-- Euclidean polygonal length $\Gamma(\Omega) = \sum_{j=1}^k \sqrt{(x_j - x_{j-1})^2 +
(f(x_j) - f(x_{j-1}))^2}$. -/
@[expose] noncomputable def polygonalLength (f : ℝ → ℝ) {c d : ℝ}
    (Ω : IntervalPartition c d) : ℝ :=
  ∑ j : Fin Ω.steps, dist (graphCurve f (Ω.pts j.castSucc)) (graphCurve f (Ω.pts j.succ))

/-- Taxicab polygonal length $\sum_{j=1}^k (|x_j - x_{j-1}| + |f(x_j) - f(x_{j-1})|)$. -/
@[expose] noncomputable def taxicabPolygonalLength (f : ℝ → ℝ) {c d : ℝ}
    (Ω : IntervalPartition c d) : ℝ :=
  ∑ j : Fin Ω.steps,
    dist (taxicabGraphCurve f (Ω.pts j.castSucc)) (taxicabGraphCurve f (Ω.pts j.succ))

/-- Mesh $\max_{1 \le j \le k} (x_j - x_{j-1})$ of a partition $\Omega$. -/
@[expose] noncomputable def partitionMesh {c d : ℝ} (Ω : IntervalPartition c d) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, Ω.steps_pos⟩, Finset.mem_univ _⟩
    (fun j : Fin Ω.steps ↦ Ω.pts j.succ - Ω.pts j.castSucc)

/-- Definition 3: Rectifiability of the graph of $f$ on $[c, d]$, formulated via canonical
bounded variation `BoundedVariationOn (graphCurve f) (Set.Icc c d)`. -/
@[expose] def IsRectifiableGraph (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  BoundedVariationOn (graphCurve f) (Set.Icc c d)

/-- Definitions 2 & 4: Arc-length $\mathcal{L}(f, c, d)$ of the graph of $f$ on $[c, d]$ as the
total Euclidean variation `(eVariationOn (graphCurve f) (Set.Icc c d)).toReal`. -/
@[expose] noncomputable def graphArcLength (f : ℝ → ℝ) (c d : ℝ) : ℝ :=
  (eVariationOn (graphCurve f) (Set.Icc c d)).toReal

lemma polygonalLength_def (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) :
    polygonalLength f Ω =
      ∑ j : Fin Ω.steps,
        dist (graphCurve f (Ω.pts j.castSucc)) (graphCurve f (Ω.pts j.succ)) := rfl

lemma graphArcLength_def (f : ℝ → ℝ) (c d : ℝ) :
    graphArcLength f c d = (eVariationOn (graphCurve f) (Set.Icc c d)).toReal := rfl

lemma partitionMesh_def {c d : ℝ} (Ω : IntervalPartition c d) :
    partitionMesh Ω =
      Finset.sup' Finset.univ ⟨⟨0, Ω.steps_pos⟩, Finset.mem_univ _⟩
        (fun j : Fin Ω.steps ↦ Ω.pts j.succ - Ω.pts j.castSucc) := rfl

/-- Every grid point of `Ω : IntervalPartition c d` lies in `[c, d]`. -/
lemma IntervalPartition.pts_mem_Icc {c d : ℝ} (Ω : IntervalPartition c d)
    (i : Fin (Ω.steps + 1)) : Ω.pts i ∈ Set.Icc c d := by
  refine ⟨?_, ?_⟩
  · calc c = Ω.pts 0 := Ω.left_eq.symm
      _ ≤ Ω.pts i := Ω.strictMono.monotone (Fin.zero_le i)
  · calc Ω.pts i ≤ Ω.pts (Fin.last Ω.steps) := Ω.strictMono.monotone (Fin.le_last i)
      _ = d := Ω.right_eq

/-- Every `IntervalPartition c d` forces `c < d`. -/
lemma IntervalPartition.left_lt_right {c d : ℝ} (Ω : IntervalPartition c d) : c < d := by
  calc c = Ω.pts 0 := Ω.left_eq.symm
    _ < Ω.pts (Fin.last Ω.steps) := Ω.strictMono (Fin.mk_lt_mk.mpr Ω.steps_pos)
    _ = d := Ω.right_eq

/-- Telescoping sum of increments along an `IntervalPartition`. -/
lemma IntervalPartition.sum_sub_eq {c d : ℝ} (Ω : IntervalPartition c d) (h : ℝ → ℝ) :
    (∑ j : Fin Ω.steps, (h (Ω.pts j.succ) - h (Ω.pts j.castSucc))) = h d - h c := by
  let u : ℕ → ℝ := fun i ↦ if hi : i < Ω.steps + 1 then Ω.pts ⟨i, hi⟩ else d
  have hcongr : (∑ j : Fin Ω.steps, (h (Ω.pts j.succ) - h (Ω.pts j.castSucc))) =
      ∑ i ∈ Finset.range Ω.steps, (h (u (i + 1)) - h (u i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : (j : ℕ) < Ω.steps + 1 := Nat.lt_succ_of_lt j.2
    have hj1 : (j : ℕ) + 1 < Ω.steps + 1 := Nat.succ_lt_succ j.2
    simp only [u, dite_eq_left hj0, dite_eq_left hj1]
    rfl
  rw [hcongr, Finset.sum_range_sub (fun i ↦ h (u i))]
  simp only [u, dite_eq_left (Nat.lt_succ_self Ω.steps), dite_eq_left (Nat.succ_pos Ω.steps)]
  change h (Ω.pts (Fin.last Ω.steps)) - h (Ω.pts 0) = h d - h c
  rw [Ω.right_eq, Ω.left_eq]

/-- Taxicab metric remark (`pi-rnl-rev_3.tex:109`, `Fig-2.pdf`): for any monotone function $g$ on
$[c, d]$ and every partition $\Omega$, the Taxicab polygonal perimeter equals
$|d - c| + |g(d) - g(c)|$, independent of $\Omega$. -/
theorem taxicabPolygonalLength_eq_of_monotoneOn {g : ℝ → ℝ} {c d : ℝ}
    (hg : MonotoneOn g (Set.Icc c d)) (Ω : IntervalPartition c d) :
    taxicabPolygonalLength g Ω = |d - c| + |g d - g c| := by
  have hcd : c ≤ d := Ω.left_lt_right.le
  have hgd : g c ≤ g d := hg ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  rw [taxicabPolygonalLength, abs_of_nonneg (sub_nonneg.mpr hcd),
    abs_of_nonneg (sub_nonneg.mpr hgd)]
  have hterm : ∀ j : Fin Ω.steps,
      dist (taxicabGraphCurve g (Ω.pts j.castSucc)) (taxicabGraphCurve g (Ω.pts j.succ)) =
        (Ω.pts j.succ - Ω.pts j.castSucc) + (g (Ω.pts j.succ) - g (Ω.pts j.castSucc)) := by
    intro j
    rw [dist_taxicabGraphCurve]
    have hle : Ω.pts j.castSucc ≤ Ω.pts j.succ :=
      Ω.strictMono.monotone (Fin.castSucc_le_succ j)
    have hgle : g (Ω.pts j.castSucc) ≤ g (Ω.pts j.succ) :=
      hg (Ω.pts_mem_Icc j.castSucc) (Ω.pts_mem_Icc j.succ) hle
    rw [abs_sub_comm (Ω.pts j.castSucc), abs_sub_comm (g (Ω.pts j.castSucc)),
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hgle)]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Ω.sum_sub_eq (fun x ↦ x), Ω.sum_sub_eq g]

/-- Every polygonal sum $\Gamma(\Omega)$ is bounded above by `eVariationOn` on $[c, d]$. -/
theorem polygonalLength_ofReal_le_eVariationOn (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) :
    ENNReal.ofReal (polygonalLength f Ω) ≤ eVariationOn (graphCurve f) (Set.Icc c d) := by
  rw [polygonalLength_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
  simp_rw [← edist_dist]
  let u : ℕ → ℝ := fun n ↦ if hn : n ≤ Ω.steps then Ω.pts ⟨n, Nat.lt_succ_of_le hn⟩ else d
  have hu : MonotoneOn u (Set.Iic Ω.steps) := by
    intro i hi j hj hij
    simp only [Set.mem_Iic] at hi hj
    simp only [u, dite_eq_left hi, dite_eq_left hj]
    exact Ω.strictMono.monotone (Fin.mk_le_mk.mpr hij)
  have hus : ∀ i ≤ Ω.steps, u i ∈ Set.Icc c d := by
    intro i hi
    simp only [u, dite_eq_left hi]
    exact Ω.pts_mem_Icc _
  have hsum : (∑ j : Fin Ω.steps, edist (graphCurve f (Ω.pts j.castSucc))
      (graphCurve f (Ω.pts j.succ))) =
      ∑ i ∈ Finset.range Ω.steps, edist (graphCurve f (u (i + 1))) (graphCurve f (u i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [u, dite_eq_left j.2.le, dite_eq_left (Nat.succ_le_of_lt j.2)]
    exact edist_comm _ _
  rw [hsum]
  exact eVariationOn.sum_le_of_monotoneOn_Iic hu hus

/-- When `IsRectifiableGraph f c d` holds, every polygonal sum satisfies
`polygonalLength f Ω ≤ graphArcLength f c d`. -/
theorem polygonalLength_le_graphArcLength {f : ℝ → ℝ} {c d : ℝ}
    (hf : IsRectifiableGraph f c d) (Ω : IntervalPartition c d) :
    polygonalLength f Ω ≤ graphArcLength f c d :=
  ENNReal.ofReal_le_iff_le_toReal hf |>.mp (polygonalLength_ofReal_le_eVariationOn f Ω)

/-- Equivalence with Definition 3: `IsRectifiableGraph f c d` holds if and only if there exists
$M > 0$ such that $\Gamma(\Omega) < M$ for every partition $\Omega$ of $[c, d]$. -/
theorem isRectifiableGraph_iff_exists_bound {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d) :
    IsRectifiableGraph f c d ↔
      ∃ M : ℝ, 0 < M ∧ ∀ Ω : IntervalPartition c d, polygonalLength f Ω < M := by
  constructor
  · intro hf
    have hnn : 0 ≤ graphArcLength f c d := ENNReal.toReal_nonneg
    refine ⟨graphArcLength f c d + 1, by linarith, fun Ω ↦ ?_⟩
    linarith [polygonalLength_le_graphArcLength hf Ω]
  · rintro ⟨M, _, hbound⟩
    rw [IsRectifiableGraph, BoundedVariationOn]
    suffices eVariationOn (graphCurve f) (Set.Icc c d) ≤ ENNReal.ofReal M from
      ne_of_lt (this.trans_lt ENNReal.ofReal_lt_top)
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    apply iSup_le
    rintro ⟨n, u, hu_mono, hu_mem⟩
    simp only
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let S : Finset ℝ :=
        insert c (insert d (Finset.image (fun i : Fin (n + 1) ↦ u i) Finset.univ))
      have hS_sub : (S : Set ℝ) ⊆ Set.Icc c d := by
        intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range] at hx
        rcases hx with rfl | rfl | ⟨i, rfl⟩
        · exact ⟨le_rfl, hcd.le⟩
        · exact ⟨hcd.le, le_rfl⟩
        · exact hu_mem i (Nat.lt_succ_iff.mp i.2)
      have hS_card : 2 ≤ S.card := by
        have hsub : ({c, d} : Finset ℝ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [S]
        linarith [Finset.card_le_card hsub, Finset.card_pair hcd.ne]
      let m := S.card - 1
      have hm_pos : 0 < m := by omega
      have hm_eq : S.card = m + 1 := by omega
      let emb := S.orderEmbOfFin hm_eq
      have hemb0 : emb 0 = c := by
        apply le_antisymm
        · have hcS : c ∈ S := by simp [S]
          let qc := (S.orderIsoOfFin hm_eq).symm ⟨c, hcS⟩
          have h0 : emb 0 ≤ emb ⟨qc.1, qc.2⟩ := emb.monotone (Fin.zero_le _)
          have hqc : emb ⟨qc.1, qc.2⟩ = c :=
            congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨c, hcS⟩)
          exact h0.trans_eq hqc
        · exact (hS_sub (Finset.orderEmbOfFin_mem S hm_eq 0)).1
      have hemb_last : emb (Fin.last m) = d := by
        apply le_antisymm
        · exact (hS_sub (Finset.orderEmbOfFin_mem S hm_eq (Fin.last m))).2
        · have hdS : d ∈ S := by simp [S]
          let qd := (S.orderIsoOfFin hm_eq).symm ⟨d, hdS⟩
          have h1 : emb ⟨qd.1, qd.2⟩ ≤ emb (Fin.last m) := emb.monotone (Fin.le_last _)
          have hqd : emb ⟨qd.1, qd.2⟩ = d :=
            congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨d, hdS⟩)
          exact hqd.symm.trans_le h1
      let Ω : IntervalPartition c d := {
        steps := m, steps_pos := hm_pos, pts := emb, strictMono := emb.strictMono,
        left_eq := hemb0, right_eq := hemb_last
      }
      have hidx : ∀ i : Fin (n + 1), ∃ k : Fin (m + 1), emb k = u i := by
        intro i
        have hui : u i ∈ S := by
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
          right; right; exact ⟨i, rfl⟩
        let q := (S.orderIsoOfFin hm_eq).symm ⟨u i, hui⟩
        refine ⟨⟨q.1, q.2⟩, ?_⟩
        exact congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨u i, hui⟩)
      choose idx hidx_eq using hidx
      have hidx_mono : StrictMono idx := fun a b hab ↦
        emb.lt_iff_lt.mp (by
          rw [hidx_eq a, hidx_eq b]
          exact hu_mono (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) hab)
      let ptsNat : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then emb ⟨k, hk⟩ else d
      have hseg : ∀ i : Fin n,
          dist (graphCurve f (u (i + 1))) (graphCurve f (u i)) ≤
            ∑ k ∈ Finset.Ico (idx i.castSucc).1 (idx i.succ).1,
              dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) := by
        intro i
        have hlt : (idx i.castSucc).1 < (idx i.succ).1 := hidx_mono (@Fin.castSucc_lt_succ _ i)
        have htri := dist_le_Ico_sum_dist (fun k ↦ graphCurve f (ptsNat k)) hlt.le
        have h0 : ptsNat (idx i.castSucc).1 = u i := by
          simp only [ptsNat, dite_eq_left (idx i.castSucc).2]
          exact hidx_eq i.castSucc
        have h1 : ptsNat (idx i.succ).1 = u (i + 1) := by
          simp only [ptsNat, dite_eq_left (idx i.succ).2]
          exact hidx_eq i.succ
        rw [dist_comm, h0, h1] at htri
        refine htri.trans_eq (Finset.sum_congr rfl fun k _ ↦ dist_comm _ _)
      have hdisj : (Finset.univ : Finset (Fin n)).biUnion
          (fun i ↦ Finset.Ico (idx i.castSucc).1 (idx i.succ).1) ⊆ Finset.range m := by
        intro k hk
        rw [Finset.mem_biUnion] at hk; rcases hk with ⟨i, _, hk⟩; rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]; have hsucc_lt : (idx i.succ).1 < m + 1 := (idx i.succ).2; omega
      have hpw : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
          (fun i ↦ Finset.Ico (idx i.castSucc).1 (idx i.succ).1) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro k hka hkb; rw [Finset.mem_Ico] at hka hkb
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hle := hidx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          have hle' : (idx a.succ).1 ≤ (idx b.castSucc).1 := hle
          omega
        · have hle := hidx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          have hle' : (idx b.succ).1 ≤ (idx a.castSucc).1 := hle
          omega
      have htot : (∑ i ∈ Finset.range n, edist (graphCurve f (u (i + 1))) (graphCurve f (u i))) ≤
          ENNReal.ofReal (polygonalLength f Ω) := by
        simp_rw [edist_dist]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg), ← Fin.sum_univ_eq_sum_range]
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          ∑ i : Fin n, dist (graphCurve f (u (i + 1))) (graphCurve f (u i))
              ≤ ∑ i : Fin n, ∑ k ∈ Finset.Ico (idx i.castSucc).1 (idx i.succ).1,
                  dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) :=
                Finset.sum_le_sum fun i _ ↦ hseg i
          _ = ∑ k ∈ (Finset.univ : Finset (Fin n)).biUnion
                (fun i ↦ Finset.Ico (idx i.castSucc).1 (idx i.succ).1),
                dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) :=
              (Finset.sum_biUnion hpw).symm
          _ ≤ ∑ k ∈ Finset.range m,
                dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hdisj (fun _ _ _ ↦ dist_nonneg)
          _ = polygonalLength f Ω := by
              rw [polygonalLength_def, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk0 : (k : ℕ) < m + 1 := Nat.lt_succ_of_lt k.2
              have hk1 : (k : ℕ) + 1 < m + 1 := Nat.succ_lt_succ k.2
              simp only [ptsNat, dite_eq_left hk0, dite_eq_left hk1]
              exact dist_comm _ _
      exact htot.trans (ENNReal.ofReal_le_ofReal (hbound Ω).le)

/-! ### Cavex Segments, Secant-Measure, and Tangent-Measure (Section 4) -/

/-- A *cavex segment* on $[c, d]$ ($c < d$): a function $f : \mathbb{R} \to \mathbb{R}$ that is
either convex or concave on $[c, d]$ and differentiable throughout $[c, d]$. -/
@[expose] def IsCavexOn (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  c < d ∧ (ConvexOn ℝ (Set.Icc c d) f ∨ ConcaveOn ℝ (Set.Icc c d) f) ∧
    DifferentiableOn ℝ f (Set.Icc c d)

/-- A *strictly cavex segment* on $[c, d]$ ($c < d$): strictly convex or strictly concave
on $[c, d]$ and differentiable throughout $[c, d]$. -/
@[expose] def IsStrictCavexOn (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  c < d ∧ (StrictConvexOn ℝ (Set.Icc c d) f ∨ StrictConcaveOn ℝ (Set.Icc c d) f) ∧
    DifferentiableOn ℝ f (Set.Icc c d)

/-- Every strictly cavex segment is a cavex segment. -/
theorem IsStrictCavexOn.isCavexOn {f : ℝ → ℝ} {c d : ℝ} (hf : IsStrictCavexOn f c d) :
    IsCavexOn f c d :=
  ⟨hf.1, hf.2.1.imp StrictConvexOn.convexOn StrictConcaveOn.concaveOn, hf.2.2⟩

/-- Every cavex segment is a smooth graph curve (Definition 1). -/
theorem IsCavexOn.isSmoothGraphCurve {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    IsSmoothGraphCurve f c d :=
  ⟨hf.1, hf.2.2.continuousOn, hf.2.2⟩

/-- Tangent slope $f'(x)$ of $f$ within $[c, d]$. -/
@[expose] noncomputable def slopeAt (f : ℝ → ℝ) (c d x : ℝ) : ℝ :=
  derivWithin f (Set.Icc c d) x

/-- Intersection point $(X, Y)$ of the tangents to $f$ at $(u, f(u))$ and $(v, f(v))$
(chosen as the midpoint of the secant segment when the two tangents coincide). -/
@[expose] noncomputable def tangentMeet (f : ℝ → ℝ) (c d u v : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let m₁ := slopeAt f c d u
  let m₂ := slopeAt f c d v
  if m₁ = m₂ then
    !₂[(u + v) / 2, (f u + f v) / 2]
  else
    let X := u + ((f v - f u) - m₂ * (v - u)) / (m₁ - m₂)
    !₂[X, f u + m₁ * (X - u)]

/-- Euclidean secant-chord length $s(u, v) = \sqrt{(v - u)^2 + (f(v) - f(u))^2}$. -/
@[expose] noncomputable def secantChordLen (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  dist (graphCurve f u) (graphCurve f v)

/-- Euclidean tangent-chord sum $t(u, v) = |P V| + |V Q|$ where $V = \mathrm{tangentMeet}(u, v)$. -/
@[expose] noncomputable def tangentChordLen (f : ℝ → ℝ) (c d u v : ℝ) : ℝ :=
  dist (graphCurve f u) (tangentMeet f c d u v) +
    dist (tangentMeet f c d u v) (graphCurve f v)

/-- Equation `\eqref{stm}`: secant-measure $S(\Omega) = \sum_{j=1}^k s_j(\Omega)$ on $[c, d]$. -/
@[expose] noncomputable def secantMeasure (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) : ℝ :=
  polygonalLength f Ω

/-- Equation `\eqref{stm}`: tangent-measure $T(\Omega) = \sum_{j=1}^k t_j(\Omega)$ on $[c, d]$. -/
@[expose] noncomputable def tangentMeasure (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) : ℝ :=
  ∑ j : Fin Ω.steps, tangentChordLen f c d (Ω.pts j.castSucc) (Ω.pts j.succ)

/-- Partition refinement relation $\Omega_1 \subseteq \Omega_2$. -/
@[expose] def refines {c d : ℝ} (Ω₁ Ω₂ : IntervalPartition c d) : Prop :=
  Set.range Ω₁.pts ⊆ Set.range Ω₂.pts

/-- Proper partition refinement $\Omega_1 \subsetneq \Omega_2$. -/
@[expose] def strictRefines {c d : ℝ} (Ω₁ Ω₂ : IntervalPartition c d) : Prop :=
  refines Ω₁ Ω₂ ∧ Ω₁.steps < Ω₂.steps

lemma slopeAt_def (f : ℝ → ℝ) (c d x : ℝ) :
    slopeAt f c d x = derivWithin f (Set.Icc c d) x := rfl

lemma secantChordLen_def (f : ℝ → ℝ) (u v : ℝ) :
    secantChordLen f u v = dist (graphCurve f u) (graphCurve f v) := rfl

lemma secantMeasure_def (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) :
    secantMeasure f Ω = polygonalLength f Ω := rfl

lemma tangentMeasure_def (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) :
    tangentMeasure f Ω =
      ∑ j : Fin Ω.steps, tangentChordLen f c d (Ω.pts j.castSucc) (Ω.pts j.succ) := rfl

lemma refines_def {c d : ℝ} (Ω₁ Ω₂ : IntervalPartition c d) :
    refines Ω₁ Ω₂ ↔ Set.range Ω₁.pts ⊆ Set.range Ω₂.pts := Iff.rfl

lemma strictRefines_def {c d : ℝ} (Ω₁ Ω₂ : IntervalPartition c d) :
    strictRefines Ω₁ Ω₂ ↔ refines Ω₁ Ω₂ ∧ Ω₁.steps < Ω₂.steps := Iff.rfl

/-- Slope sandwich for a convex differentiable function on $[c, d]$:
$f'(u) \le \frac{f(v) - f(u)}{v - u} \le f'(v)$ whenever $c \le u < v \le d$. -/
lemma convex_slope_bounds {f : ℝ → ℝ} {c d : ℝ} (hconv : ConvexOn ℝ (Set.Icc c d) f)
    (hdiff : DifferentiableOn ℝ f (Set.Icc c d)) {u v : ℝ} (hu : u ∈ Set.Icc c d)
    (hv : v ∈ Set.Icc c d) (huv : u < v) :
    slopeAt f c d u ≤ (f v - f u) / (v - u) ∧ (f v - f u) / (v - u) ≤ slopeAt f c d v := by
  have hdu : HasDerivWithinAt f (slopeAt f c d u) (Set.Icc c d) u :=
    (hdiff u hu).hasDerivWithinAt
  have hdv : HasDerivWithinAt f (slopeAt f c d v) (Set.Icc c d) v :=
    (hdiff v hv).hasDerivWithinAt
  have h1 : slopeAt f c d u ≤ (f v - f u) / (v - u) := by
    have htend : Tendsto (fun t ↦ (f t - f u) / (t - u)) (𝓝[Set.Ioo u v] u)
        (𝓝 (slopeAt f c d u)) := by
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdu
      convert hdu.mono_left (nhdsWithin_mono u fun t ht ↦ ?_) using 1
      · ext t; simp [slope_def_field]
      · simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff] at ht ⊢
        exact ⟨⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩, ht.1.ne'⟩
    have : (𝓝[Set.Ioo u v] u).NeBot := nhdsWithin_neBot.mpr fun s hs ↦ by
      rw [Metric.mem_nhds_iff] at hs
      rcases hs with ⟨ε, hε, hs⟩
      let δ := min (ε / 2) ((v - u) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr huv))
      refine ⟨u + δ, hs ?_, by linarith, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · have : δ ≤ (v - u) / 2 := min_le_right _ _
        linarith
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsl := hconv.slope_mono_adjacent (y := t) hu hv ht.1 ht.2
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)] at hsl
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr huv)]
    linarith
  have h2 : (f v - f u) / (v - u) ≤ slopeAt f c d v := by
    have htend : Tendsto (fun t ↦ (f t - f v) / (t - v)) (𝓝[Set.Ioo u v] v)
        (𝓝 (slopeAt f c d v)) := by
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdv
      convert hdv.mono_left (nhdsWithin_mono v fun t ht ↦ ?_) using 1
      · ext t; simp [slope_def_field]
      · simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff] at ht ⊢
        exact ⟨⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩, ht.2.ne⟩
    have : (𝓝[Set.Ioo u v] v).NeBot := nhdsWithin_neBot.mpr fun s hs ↦ by
      rw [Metric.mem_nhds_iff] at hs
      rcases hs with ⟨ε, hε, hs⟩
      let δ := min (ε / 2) ((v - u) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr huv))
      refine ⟨v - δ, hs ?_, ?_, by linarith⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · have : δ ≤ (v - u) / 2 := min_le_right _ _
        linarith
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsl := hconv.slope_mono_adjacent (y := t) hu hv ht.1 ht.2
    rw [div_le_div_iff₀ (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)] at hsl
    have heq : (f v - f t) / (v - t) = (f t - f v) / (t - v) := by
      rw [← neg_sub (f t) (f v), ← neg_sub t v, neg_div_neg_eq]
    rw [← heq, div_le_div_iff₀ (sub_pos.mpr huv) (sub_pos.mpr ht.2)]
    linarith
  exact ⟨h1, h2⟩

/-- Strict slope sandwich for a strictly convex differentiable function on $[c, d]$:
$f'(u) < \frac{f(v) - f(u)}{v - u} < f'(v)$ whenever $c \le u < v \le d$. -/
lemma strictConvex_slope_bounds {f : ℝ → ℝ} {c d : ℝ}
    (hconv : StrictConvexOn ℝ (Set.Icc c d) f)
    (hdiff : DifferentiableOn ℝ f (Set.Icc c d)) {u v : ℝ} (hu : u ∈ Set.Icc c d)
    (hv : v ∈ Set.Icc c d) (huv : u < v) :
    slopeAt f c d u < (f v - f u) / (v - u) ∧ (f v - f u) / (v - u) < slopeAt f c d v := by
  let m := (u + v) / 2
  have hum : u < m := by dsimp only [m]; linarith
  have hmv : m < v := by dsimp only [m]; linarith
  have hm : m ∈ Set.Icc c d := ⟨hu.1.trans hum.le, hmv.le.trans hv.2⟩
  have h1 := (convex_slope_bounds hconv.convexOn hdiff hu hm hum).1
  have h2 := (convex_slope_bounds hconv.convexOn hdiff hm hv hmv).2
  have hs := hconv.slope_strict_mono_adjacent (y := m) hu hv hum hmv
  have havg : (f v - f u) / (v - u) = ((f m - f u) / (m - u) + (f v - f m) / (v - m)) / 2 := by
    have hvu : v - u ≠ 0 := (sub_pos.mpr huv).ne'
    have hmu : m - u = (v - u) / 2 := by dsimp only [m]; ring
    have hvm : v - m = (v - u) / 2 := by dsimp only [m]; ring
    rw [hmu, hvm]
    field_simp [hvu]
    ring
  exact ⟨by linarith, by linarith⟩

/-- Slope sandwich for a concave differentiable function on $[c, d]$:
$f'(v) \le \frac{f(v) - f(u)}{v - u} \le f'(u)$ whenever $c \le u < v \le d$. -/
lemma concave_slope_bounds {f : ℝ → ℝ} {c d : ℝ} (hconc : ConcaveOn ℝ (Set.Icc c d) f)
    (hdiff : DifferentiableOn ℝ f (Set.Icc c d)) {u v : ℝ} (hu : u ∈ Set.Icc c d)
    (hv : v ∈ Set.Icc c d) (huv : u < v) :
    slopeAt f c d v ≤ (f v - f u) / (v - u) ∧ (f v - f u) / (v - u) ≤ slopeAt f c d u := by
  have hcd : c < d := lt_of_le_of_lt hu.1 (lt_of_lt_of_le huv hv.2)
  obtain ⟨h1, h2⟩ := convex_slope_bounds hconc.neg hdiff.neg hu hv huv
  have hsl : ∀ x ∈ Set.Icc c d, slopeAt (-f) c d x = -slopeAt f c d x := fun x hx ↦
    ((hdiff x hx).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Icc hcd x hx)
  rw [hsl u hu] at h1
  rw [hsl v hv] at h2
  simp only [Pi.neg_apply] at h1 h2
  have heq : (-f v - -f u) / (v - u) = -((f v - f u) / (v - u)) := by ring
  rw [heq] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Strict slope sandwich for a strictly concave differentiable function on $[c, d]$:
$f'(v) < \frac{f(v) - f(u)}{v - u} < f'(u)$ whenever $c \le u < v \le d$. -/
lemma strictConcave_slope_bounds {f : ℝ → ℝ} {c d : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Icc c d) f)
    (hdiff : DifferentiableOn ℝ f (Set.Icc c d)) {u v : ℝ} (hu : u ∈ Set.Icc c d)
    (hv : v ∈ Set.Icc c d) (huv : u < v) :
    slopeAt f c d v < (f v - f u) / (v - u) ∧ (f v - f u) / (v - u) < slopeAt f c d u := by
  have hcd : c < d := lt_of_le_of_lt hu.1 (lt_of_lt_of_le huv hv.2)
  obtain ⟨h1, h2⟩ := strictConvex_slope_bounds hconc.neg hdiff.neg hu hv huv
  have hsl : ∀ x ∈ Set.Icc c d, slopeAt (-f) c d x = -slopeAt f c d x := fun x hx ↦
    ((hdiff x hx).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Icc hcd x hx)
  rw [hsl u hu] at h1
  rw [hsl v hv] at h2
  simp only [Pi.neg_apply] at h1 h2
  have heq : (-f v - -f u) / (v - u) = -((f v - f u) / (v - u)) := by ring
  rw [heq] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Geometric properties of the tangent intersection $(X, Y) = \mathrm{tangentMeet}(u, v)$ on a
cavex segment: $u \le X \le v$, $Y - f(u) = m_1 (X - u)$, $Y - f(v) = m_2 (X - v)$, and
$t(u, v) = (X - u) \sqrt{1 + m_1^2} + (v - X) \sqrt{1 + m_2^2}$. -/
theorem tangentMeet_properties {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) {u v : ℝ}
    (hu : u ∈ Set.Icc c d) (hv : v ∈ Set.Icc c d) (huv : u < v) :
    let V := tangentMeet f c d u v
    let m₁ := slopeAt f c d u
    let m₂ := slopeAt f c d v
    u ≤ V 0 ∧ V 0 ≤ v ∧
      V 1 - f u = m₁ * (V 0 - u) ∧
      V 1 - f v = m₂ * (V 0 - v) ∧
      tangentChordLen f c d u v =
        (V 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (v - V 0) * Real.sqrt (1 + m₂ ^ 2) := by
  dsimp only
  set m₁ := slopeAt f c d u with hm₁
  set m₂ := slopeAt f c d v with hm₂
  have hdx : 0 < v - u := sub_pos.mpr huv
  have hsl : (m₁ ≤ (f v - f u) / (v - u) ∧ (f v - f u) / (v - u) ≤ m₂) ∨
      (m₂ ≤ (f v - f u) / (v - u) ∧ (f v - f u) / (v - u) ≤ m₁) := by
    rcases hf.2.1 with hconv | hconc
    · exact Or.inl (convex_slope_bounds hconv hf.2.2 hu hv huv)
    · exact Or.inr (concave_slope_bounds hconc hf.2.2 hu hv huv)
  by_cases hm : m₁ = m₂
  · have hV_eq : tangentMeet f c d u v = !₂[(u + v) / 2, (f u + f v) / 2] := by
      dsimp only [tangentMeet]
      rw [← hm₁, ← hm₂]
      split_ifs
      rfl
    have hsl_eq : f v - f u = m₂ * (v - u) := by
      rcases hsl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact (div_eq_iff hdx.ne').mp (le_antisymm (by linarith) (by linarith))
    have hV0u : (u + v) / 2 - u = (v - u) / 2 := by ring
    have hvV0 : v - (u + v) / 2 = (v - u) / 2 := by ring
    have hY1 : (f u + f v) / 2 - f u = m₁ * ((u + v) / 2 - u) := by
      rw [hm]; linear_combination (1 / 2 : ℝ) * hsl_eq
    have hY2 : (f u + f v) / 2 - f v = m₂ * ((u + v) / 2 - v) := by
      linear_combination -(1 / 2 : ℝ) * hsl_eq
    rw [hV_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by linarith, by linarith, hY1, hY2, ?_⟩
    rw [tangentChordLen, hV_eq]
    simp only [graphCurve_def, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    have hs1 : ((u - (u + v) / 2) ^ 2 + (f u - (f u + f v) / 2) ^ 2) =
        ((v - u) / 2) ^ 2 * (1 + m₁ ^ 2) := by
      have : f u - (f u + f v) / 2 = -(f v - f u) / 2 := by ring
      rw [this, hsl_eq, hm]; ring
    have hs2 : (((u + v) / 2 - v) ^ 2 + ((f u + f v) / 2 - f v) ^ 2) =
        ((v - u) / 2) ^ 2 * (1 + m₂ ^ 2) := by
      have : (f u + f v) / 2 - f v = -(f v - f u) / 2 := by ring
      rw [this, hsl_eq]; ring
    rw [hs1, hs2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), hV0u, hvV0]
  · set X := u + ((f v - f u) - m₂ * (v - u)) / (m₁ - m₂)
    have hV_eq : tangentMeet f c d u v = !₂[X, f u + m₁ * (X - u)] := by
      dsimp only [tangentMeet]
      rw [← hm₁, ← hm₂]
      split_ifs
      rfl
    have hdiff_ne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
    have hvX : v - X = (m₁ * (v - u) - (f v - f u)) / (m₁ - m₂) := by
      dsimp [X]; field_simp [hdiff_ne]; ring
    have hXu : X - u = ((f v - f u) - m₂ * (v - u)) / (m₁ - m₂) := by
      dsimp [X]; ring
    have hXu_nn : 0 ≤ X - u ∧ 0 ≤ v - X := by
      rw [hXu, hvX]
      rcases hsl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : m₁ - m₂ < 0 := sub_neg.mpr (lt_of_le_of_ne (h1.trans h2) hm)
        have ha : (f v - f u) - m₂ * (v - u) ≤ 0 := by have := (div_le_iff₀ hdx).mp h2; linarith
        have hb : m₁ * (v - u) - (f v - f u) ≤ 0 := by have := (le_div_iff₀ hdx).mp h1; linarith
        exact ⟨div_nonneg_of_nonpos ha hlt.le, div_nonneg_of_nonpos hb hlt.le⟩
      · have hgt : 0 < m₁ - m₂ := sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) (Ne.symm hm))
        have ha : 0 ≤ (f v - f u) - m₂ * (v - u) := by have := (le_div_iff₀ hdx).mp h1; linarith
        have hb : 0 ≤ m₁ * (v - u) - (f v - f u) := by have := (div_le_iff₀ hdx).mp h2; linarith
        exact ⟨div_nonneg ha hgt.le, div_nonneg hb hgt.le⟩
    have hY1 : f u + m₁ * (X - u) - f u = m₁ * (X - u) := by ring
    have hY2 : f u + m₁ * (X - u) - f v = m₂ * (X - v) := by
      dsimp [X]; field_simp [hdiff_ne]; ring
    rw [hV_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by linarith [hXu_nn.1], by linarith [hXu_nn.2], hY1, hY2, ?_⟩
    rw [tangentChordLen, hV_eq]
    simp only [graphCurve_def, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    have hs1 : (u - X) ^ 2 + (f u - (f u + m₁ * (X - u))) ^ 2 = (X - u) ^ 2 * (1 + m₁ ^ 2) := by
      ring
    have hs2 : (X - v) ^ 2 + (f u + m₁ * (X - u) - f v) ^ 2 = (v - X) ^ 2 * (1 + m₂ ^ 2) := by
      rw [hY2]; ring
    rw [hs1, hs2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hXu_nn.1,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hXu_nn.2]

/-- Single-point secant triangle inequality on $[u, v]$: for any $p \in (u, v)$,
$s(u, v) \le s(u, p) + s(p, v)$. -/
theorem secantChordLen_le_add {f : ℝ → ℝ} (u p v : ℝ) :
    secantChordLen f u v ≤ secantChordLen f u p + secantChordLen f p v :=
  dist_triangle (graphCurve f u) (graphCurve f p) (graphCurve f v)

/-- Strict Euclidean triangle inequality in $\mathbb{R}^2$ for non-collinear vectors. -/
private lemma sqrt_add_sq_lt_of_det_ne {a₁ b₁ a₂ b₂ : ℝ} (hdet : a₁ * b₂ ≠ a₂ * b₁) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) <
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have h1_pos : 0 < a₁ ^ 2 + b₁ ^ 2 := by
    by_contra h0
    have hle : a₁ ^ 2 + b₁ ^ 2 ≤ 0 := not_lt.mp h0
    have ha : a₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a₁, sq_nonneg b₁])
    have hb : b₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a₁, sq_nonneg b₁])
    apply hdet; simp [ha, hb]
  have h2_pos : 0 < a₂ ^ 2 + b₂ ^ 2 := by
    by_contra h0
    have hle : a₂ ^ 2 + b₂ ^ 2 ≤ 0 := not_lt.mp h0
    have ha : a₂ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a₂, sq_nonneg b₂])
    have hb : b₂ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a₂, sq_nonneg b₂])
    apply hdet; simp [ha, hb]
  have hs1 : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr h1_pos
  have hs2 : 0 < Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := Real.sqrt_pos.mpr h2_pos
  have hcs : a₁ * a₂ + b₁ * b₂ < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 < (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      have : 0 < (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdet)
      linarith [show (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) - (a₁ * a₂ + b₁ * b₂) ^ 2 =
        (a₁ * b₂ - a₂ * b₁) ^ 2 by ring]
    have hprod_sq : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 =
        (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt h1_pos.le, Real.sq_sqrt h2_pos.le]
    nlinarith [mul_pos hs1 hs2]
  have hsq_lt : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 <
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
    have hq1 : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt h1_pos.le
    have hq2 : Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt h2_pos.le
    nlinarith
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Real.sq_sqrt (by positivity)]
  exact hsq_lt

/-- Strict single-point secant inequality when $p \in (u, v)$ on a strictly cavex segment. -/
theorem secantChordLen_lt_add_of_strictCavex {f : ℝ → ℝ} {c d : ℝ}
    (hf : IsStrictCavexOn f c d) {u p v : ℝ} (hu : u ∈ Set.Icc c d) (hv : v ∈ Set.Icc c d)
    (hup : u < p) (hpv : p < v) :
    secantChordLen f u v < secantChordLen f u p + secantChordLen f p v := by
  have hneq : (f p - f u) / (p - u) ≠ (f v - f p) / (v - p) := by
    rcases hf.2.1 with hconv | hconc
    · exact (hconv.slope_strict_mono_adjacent (y := p) hu hv hup hpv).ne
    · have hsl := hconc.neg.slope_strict_mono_adjacent (y := p) hu hv hup hpv
      simp only [Pi.neg_apply] at hsl
      intro heq; apply hsl.ne; linear_combination -heq
  have hpu : 0 < p - u := sub_pos.mpr hup
  have hvp : 0 < v - p := sub_pos.mpr hpv
  have hdet : (p - u) * (f v - f p) ≠ (v - p) * (f p - f u) := by
    intro heq; apply hneq; rw [div_eq_div_iff hpu.ne' hvp.ne']; linarith
  rw [secantChordLen, secantChordLen, secantChordLen,
    dist_graphCurve, dist_graphCurve, dist_graphCurve]
  have huv_x : (u - v) ^ 2 = ((p - u) + (v - p)) ^ 2 := by ring
  have huv_y : (f u - f v) ^ 2 = ((f p - f u) + (f v - f p)) ^ 2 := by ring
  have hup_x : (u - p) ^ 2 = (p - u) ^ 2 := by ring
  have hup_y : (f u - f p) ^ 2 = (f p - f u) ^ 2 := by ring
  have hpv_x : (p - v) ^ 2 = (v - p) ^ 2 := by ring
  have hpv_y : (f p - f v) ^ 2 = (f v - f p) ^ 2 := by ring
  rw [huv_x, huv_y, hup_x, hup_y, hpv_x, hpv_y]
  exact sqrt_add_sq_lt_of_det_ne hdet

/-- Pure algebraic abscissa ordering for tangent intersections on a convex segment when
$m_1 < m_3$: $x_R \le x_V \le x_S$. -/
private lemma convex_tangent_abscissa_order_of_lt
    {u p v fu fp fv xR yR xS yS xV yV m₁ m₂ m₃ : ℝ}
    (hup : u < p) (hpv : p < v) (hRp : xR ≤ p) (hpS : p ≤ xS)
    (hR1 : yR - fu = m₁ * (xR - u)) (hR2 : yR - fp = m₂ * (xR - p))
    (hS1 : yS - fp = m₂ * (xS - p)) (hS2 : yS - fv = m₃ * (xS - v))
    (hV1 : yV - fu = m₁ * (xV - u)) (hV2 : yV - fv = m₃ * (xV - v))
    (hs1 : m₁ * (p - u) ≤ fp - fu ∧ fp - fu ≤ m₂ * (p - u))
    (hs2 : m₂ * (v - p) ≤ fv - fp ∧ fv - fp ≤ m₃ * (v - p))
    (h13_lt : m₁ < m₃) :
    xR ≤ xV ∧ xV ≤ xS := by
  have h12 : m₁ ≤ m₂ := by nlinarith [sub_pos.mpr hup]
  have h23 : m₂ ≤ m₃ := by nlinarith [sub_pos.mpr hpv]
  have h13_pos : 0 < m₃ - m₁ := sub_pos.mpr h13_lt
  refine ⟨?_, ?_⟩
  · have heq : (m₃ - m₁) * (xV - xR) =
        (m₃ * (v - p) - (fv - fp)) + (m₂ - m₃) * (xR - p) := by
      have hv : xR - v = (xR - p) - (v - p) := by ring
      linear_combination hV1 - hV2 + hR2 - hR1 + m₃ * hv
    have hrhs : 0 ≤ (m₃ - m₁) * (xV - xR) := by
      rw [heq]; nlinarith [sub_nonpos.mpr h23, sub_nonpos.mpr hRp]
    nlinarith
  · have heq : (m₃ - m₁) * (xS - xV) =
        ((fp - fu) - m₁ * (p - u)) + (m₂ - m₁) * (xS - p) := by
      have hu : xS - u = (xS - p) + (p - u) := by ring
      linear_combination hV2 - hV1 + hS1 - hS2 - m₁ * hu
    have hrhs : 0 ≤ (m₃ - m₁) * (xS - xV) := by
      rw [heq]; nlinarith [sub_nonneg.mpr h12, sub_nonneg.mpr hpS]
    nlinarith

/-- Strict abscissa ordering $x_R < x_V < x_S$ when the slopes satisfy strict inequalities. -/
private lemma strictConvex_tangent_abscissa_order
    {u p v fu fp fv xR yR xS yS xV yV m₁ m₂ m₃ : ℝ}
    (hup : u < p) (hpv : p < v) (hRp : xR ≤ p) (hpS : p ≤ xS)
    (hR1 : yR - fu = m₁ * (xR - u)) (hR2 : yR - fp = m₂ * (xR - p))
    (hS1 : yS - fp = m₂ * (xS - p)) (hS2 : yS - fv = m₃ * (xS - v))
    (hV1 : yV - fu = m₁ * (xV - u)) (hV2 : yV - fv = m₃ * (xV - v))
    (hs1 : m₁ * (p - u) < fp - fu ∧ fp - fu < m₂ * (p - u))
    (hs2 : m₂ * (v - p) < fv - fp ∧ fv - fp < m₃ * (v - p)) :
    xR < xV ∧ xV < xS := by
  have h12 : m₁ < m₂ := by nlinarith [sub_pos.mpr hup]
  have h23 : m₂ < m₃ := by nlinarith [sub_pos.mpr hpv]
  have h13_pos : 0 < m₃ - m₁ := by linarith
  refine ⟨?_, ?_⟩
  · have heq : (m₃ - m₁) * (xV - xR) =
        (m₃ * (v - p) - (fv - fp)) + (m₂ - m₃) * (xR - p) := by
      have hv : xR - v = (xR - p) - (v - p) := by ring
      linear_combination hV1 - hV2 + hR2 - hR1 + m₃ * hv
    have hrhs : 0 < (m₃ - m₁) * (xV - xR) := by
      rw [heq]; nlinarith [sub_neg.mpr h23, sub_nonpos.mpr hRp]
    nlinarith
  · have heq : (m₃ - m₁) * (xS - xV) =
        ((fp - fu) - m₁ * (p - u)) + (m₂ - m₁) * (xS - p) := by
      have hu : xS - u = (xS - p) + (p - u) := by ring
      linear_combination hV2 - hV1 + hS1 - hS2 - m₁ * hu
    have hrhs : 0 < (m₃ - m₁) * (xS - xV) := by
      rw [heq]; nlinarith [sub_pos.mpr h12, sub_nonneg.mpr hpS]
    nlinarith

/-- Single-point tangent-chord refinement inequality (`Fig-3.pdf`): for $p \in (u, v)$ on a cavex
segment, $t(u, p) + t(p, v) \le t(u, v)$. -/
theorem tangentChordLen_add_le_of_cavex {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    {u p v : ℝ} (hu : u ∈ Set.Icc c d) (hv : v ∈ Set.Icc c d) (hup : u < p) (hpv : p < v) :
    tangentChordLen f c d u p + tangentChordLen f c d p v ≤ tangentChordLen f c d u v := by
  have hp : p ∈ Set.Icc c d := ⟨hu.1.trans hup.le, hpv.le.trans hv.2⟩
  have huv : u < v := hup.trans hpv
  obtain ⟨huR, hRp, hR1, hR2, htR⟩ := tangentMeet_properties hf hu hp hup
  obtain ⟨hpS, hSv, hS1, hS2, htS⟩ := tangentMeet_properties hf hp hv hpv
  obtain ⟨huV, hVv, hV1, hV2, htV⟩ := tangentMeet_properties hf hu hv huv
  rw [htR, htS, htV]
  have hord : (tangentMeet f c d u p) 0 ≤ (tangentMeet f c d u v) 0 ∧
      (tangentMeet f c d u v) 0 ≤ (tangentMeet f c d p v) 0 := by
    rcases hf.2.1 with hconv | hconc
    · obtain ⟨a1, a2⟩ := convex_slope_bounds hconv hf.2.2 hu hp hup
      obtain ⟨b1, b2⟩ := convex_slope_bounds hconv hf.2.2 hp hv hpv
      have h12 : slopeAt f c d u ≤ slopeAt f c d p := a1.trans a2
      have h23 : slopeAt f c d p ≤ slopeAt f c d v := b1.trans b2
      by_cases h13_eq : slopeAt f c d u = slopeAt f c d v
      · have hm12 : slopeAt f c d u = slopeAt f c d p := le_antisymm h12 (h13_eq ▸ h23)
        have hm23 : slopeAt f c d p = slopeAt f c d v := le_antisymm h23 (h13_eq ▸ h12)
        simp only [tangentMeet, hm12, hm23, ↓reduceIte, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · exact convex_tangent_abscissa_order_of_lt hup hpv hRp hpS hR1 hR2 hS1 hS2 hV1 hV2
          ⟨(le_div_iff₀ (sub_pos.mpr hup)).mp a1, (div_le_iff₀ (sub_pos.mpr hup)).mp a2⟩
          ⟨(le_div_iff₀ (sub_pos.mpr hpv)).mp b1, (div_le_iff₀ (sub_pos.mpr hpv)).mp b2⟩
          (lt_of_le_of_ne (h12.trans h23) h13_eq)
    · obtain ⟨a1, a2⟩ := concave_slope_bounds hconc hf.2.2 hu hp hup
      obtain ⟨b1, b2⟩ := concave_slope_bounds hconc hf.2.2 hp hv hpv
      have h12 : slopeAt f c d p ≤ slopeAt f c d u := a1.trans a2
      have h23 : slopeAt f c d v ≤ slopeAt f c d p := b1.trans b2
      by_cases h13_eq : slopeAt f c d u = slopeAt f c d v
      · have hm12 : slopeAt f c d u = slopeAt f c d p := le_antisymm (h13_eq ▸ h23) h12
        have hm23 : slopeAt f c d p = slopeAt f c d v := le_antisymm (h13_eq ▸ h12) h23
        simp only [tangentMeet, hm12, hm23, ↓reduceIte, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · have h1 : -(slopeAt f c d u) * (p - u) ≤ (-f p) - (-f u) ∧
            (-f p) - (-f u) ≤ -(slopeAt f c d p) * (p - u) := by
          have := (le_div_iff₀ (sub_pos.mpr hup)).mp a1
          have := (div_le_iff₀ (sub_pos.mpr hup)).mp a2
          constructor <;> linarith
        have h2 : -(slopeAt f c d p) * (v - p) ≤ (-f v) - (-f p) ∧
            (-f v) - (-f p) ≤ -(slopeAt f c d v) * (v - p) := by
          have := (le_div_iff₀ (sub_pos.mpr hpv)).mp b1
          have := (div_le_iff₀ (sub_pos.mpr hpv)).mp b2
          constructor <;> linarith
        have hR1' : -(tangentMeet f c d u p) 1 - (-f u) =
            -(slopeAt f c d u) * ((tangentMeet f c d u p) 0 - u) := by linarith
        have hR2' : -(tangentMeet f c d u p) 1 - (-f p) =
            -(slopeAt f c d p) * ((tangentMeet f c d u p) 0 - p) := by linarith
        have hS1' : -(tangentMeet f c d p v) 1 - (-f p) =
            -(slopeAt f c d p) * ((tangentMeet f c d p v) 0 - p) := by linarith
        have hS2' : -(tangentMeet f c d p v) 1 - (-f v) =
            -(slopeAt f c d v) * ((tangentMeet f c d p v) 0 - v) := by linarith
        have hV1' : -(tangentMeet f c d u v) 1 - (-f u) =
            -(slopeAt f c d u) * ((tangentMeet f c d u v) 0 - u) := by linarith
        have hV2' : -(tangentMeet f c d u v) 1 - (-f v) =
            -(slopeAt f c d v) * ((tangentMeet f c d u v) 0 - v) := by linarith
        exact convex_tangent_abscissa_order_of_lt hup hpv hRp hpS hR1' hR2' hS1' hS2' hV1' hV2'
          h1 h2 (by linarith [lt_of_le_of_ne (h23.trans h12) (Ne.symm h13_eq)])
  generalize hV : tangentMeet f c d u v = V at *
  generalize hR : tangentMeet f c d u p = R at *
  generalize hS : tangentMeet f c d p v = S at *
  generalize hm₁ : slopeAt f c d u = m₁ at *
  generalize hm₂ : slopeAt f c d p = m₂ at *
  generalize hm₃ : slopeAt f c d v = m₃ at *
  have htri : dist R S ≤ dist R V + dist V S := dist_triangle R V S
  have hdRS : dist R S = (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have hY : R 1 - S 1 = m₂ * (R 0 - S 0) := by linarith
    rw [hY, show (R 0 - S 0) ^ 2 + (m₂ * (R 0 - S 0)) ^ 2 = (S 0 - R 0) ^ 2 * (1 + m₂ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hord.1, hord.2])]
  have hdRV : dist R V = (V 0 - R 0) * Real.sqrt (1 + m₁ ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have hY : R 1 - V 1 = m₁ * (R 0 - V 0) := by linarith
    rw [hY, show (R 0 - V 0) ^ 2 + (m₁ * (R 0 - V 0)) ^ 2 = (V 0 - R 0) ^ 2 * (1 + m₁ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hord.1])]
  have hdVS : dist V S = (S 0 - V 0) * Real.sqrt (1 + m₃ ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have hY : V 1 - S 1 = m₃ * (V 0 - S 0) := by linarith
    rw [hY, show (V 0 - S 0) ^ 2 + (m₃ * (V 0 - S 0)) ^ 2 = (S 0 - V 0) ^ 2 * (1 + m₃ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hord.2])]
  rw [hdRS, hdRV, hdVS] at htri
  have hsplit : (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) =
      (p - R 0) * Real.sqrt (1 + m₂ ^ 2) + (S 0 - p) * Real.sqrt (1 + m₂ ^ 2) := by ring
  linarith

/-- Strict single-point tangent-chord refinement inequality when $f$ is strictly cavex. -/
theorem tangentChordLen_add_lt_of_strictCavex {f : ℝ → ℝ} {c d : ℝ}
    (hf : IsStrictCavexOn f c d) {u p v : ℝ} (hu : u ∈ Set.Icc c d) (hv : v ∈ Set.Icc c d)
    (hup : u < p) (hpv : p < v) :
    tangentChordLen f c d u p + tangentChordLen f c d p v < tangentChordLen f c d u v := by
  have hp : p ∈ Set.Icc c d := ⟨hu.1.trans hup.le, hpv.le.trans hv.2⟩
  have huv : u < v := hup.trans hpv
  have hcav := hf.isCavexOn
  obtain ⟨huR, hRp, hR1, hR2, htR⟩ := tangentMeet_properties hcav hu hp hup
  obtain ⟨hpS, hSv, hS1, hS2, htS⟩ := tangentMeet_properties hcav hp hv hpv
  obtain ⟨huV, hVv, hV1, hV2, htV⟩ := tangentMeet_properties hcav hu hv huv
  rw [htR, htS, htV]
  have h13 : slopeAt f c d u ≠ slopeAt f c d v := by
    rcases hf.2.1 with hconv | hconc
    · exact ((strictConvex_slope_bounds hconv hf.2.2 hu hv huv).1.trans
        (strictConvex_slope_bounds hconv hf.2.2 hu hv huv).2).ne
    · exact ((strictConcave_slope_bounds hconc hf.2.2 hu hv huv).1.trans
        (strictConcave_slope_bounds hconc hf.2.2 hu hv huv).2).ne'
  rcases hf.2.1 with hconv | hconc
  · obtain ⟨a1, a2⟩ := strictConvex_slope_bounds hconv hf.2.2 hu hp hup
    obtain ⟨b1, b2⟩ := strictConvex_slope_bounds hconv hf.2.2 hp hv hpv
    generalize hV : tangentMeet f c d u v = V at *
    generalize hR : tangentMeet f c d u p = R at *
    generalize hS : tangentMeet f c d p v = S at *
    generalize hm₁ : slopeAt f c d u = m₁ at *
    generalize hm₂ : slopeAt f c d p = m₂ at *
    generalize hm₃ : slopeAt f c d v = m₃ at *
    have hord := strictConvex_tangent_abscissa_order hup hpv hRp hpS hR1 hR2 hS1 hS2 hV1 hV2
      ⟨(lt_div_iff₀ (sub_pos.mpr hup)).mp a1, (div_lt_iff₀ (sub_pos.mpr hup)).mp a2⟩
      ⟨(lt_div_iff₀ (sub_pos.mpr hpv)).mp b1, (div_lt_iff₀ (sub_pos.mpr hpv)).mp b2⟩
    have htri_lt : dist R S < dist R V + dist V S := by
      have ha1 := sub_pos.mpr hord.1
      have ha2 := sub_pos.mpr hord.2
      have hdet : (V 0 - R 0) * (S 1 - V 1) ≠ (S 0 - V 0) * (V 1 - R 1) := by
        have hY1 : V 1 - R 1 = m₁ * (V 0 - R 0) := by linear_combination hV1 - hR1
        have hY2 : S 1 - V 1 = m₃ * (S 0 - V 0) := by linear_combination hS2 - hV2
        rw [hY1, hY2]
        intro heq
        apply h13
        have hmul : (V 0 - R 0) * (S 0 - V 0) * (m₃ - m₁) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 (mul_pos ha1 ha2).ne'
        · exact sub_eq_zero.mp h0 |>.symm
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      have hrw : (R 0 - S 0) ^ 2 + (R 1 - S 1) ^ 2 =
          ((V 0 - R 0) + (S 0 - V 0)) ^ 2 + ((V 1 - R 1) + (S 1 - V 1)) ^ 2 := by ring
      have hr1 : (R 0 - V 0) ^ 2 + (R 1 - V 1) ^ 2 = (V 0 - R 0) ^ 2 + (V 1 - R 1) ^ 2 := by ring
      have hr2 : (V 0 - S 0) ^ 2 + (V 1 - S 1) ^ 2 = (S 0 - V 0) ^ 2 + (S 1 - V 1) ^ 2 := by ring
      rw [hrw, hr1, hr2]
      exact sqrt_add_sq_lt_of_det_ne hdet
    have hdRS : dist R S = (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hY : R 1 - S 1 = m₂ * (R 0 - S 0) := by linear_combination hR2 - hS1
      have hsq : (R 0 - S 0) ^ 2 + (m₂ * (R 0 - S 0)) ^ 2 = (S 0 - R 0) ^ 2 * (1 + m₂ ^ 2) := by
        ring
      rw [hY, hsq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (sub_nonneg.mpr (hord.1.le.trans hord.2.le))]
    have hdRV : dist R V = (V 0 - R 0) * Real.sqrt (1 + m₁ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hY : R 1 - V 1 = m₁ * (R 0 - V 0) := by linear_combination hR1 - hV1
      have hsq : (R 0 - V 0) ^ 2 + (m₁ * (R 0 - V 0)) ^ 2 = (V 0 - R 0) ^ 2 * (1 + m₁ ^ 2) := by
        ring
      rw [hY, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hord.1.le)]
    have hdVS : dist V S = (S 0 - V 0) * Real.sqrt (1 + m₃ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hY : V 1 - S 1 = m₃ * (V 0 - S 0) := by linear_combination hV2 - hS2
      have hsq : (V 0 - S 0) ^ 2 + (m₃ * (V 0 - S 0)) ^ 2 = (S 0 - V 0) ^ 2 * (1 + m₃ ^ 2) := by
        ring
      rw [hY, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hord.2.le)]
    rw [hdRS, hdRV, hdVS] at htri_lt
    have hsplit : (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) =
        (p - R 0) * Real.sqrt (1 + m₂ ^ 2) + (S 0 - p) * Real.sqrt (1 + m₂ ^ 2) := by ring
    calc
      (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (p - R 0) * Real.sqrt (1 + m₂ ^ 2) +
          ((S 0 - p) * Real.sqrt (1 + m₂ ^ 2) + (v - S 0) * Real.sqrt (1 + m₃ ^ 2))
          = (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) +
              ((p - R 0) * Real.sqrt (1 + m₂ ^ 2) + (S 0 - p) * Real.sqrt (1 + m₂ ^ 2)) +
              (v - S 0) * Real.sqrt (1 + m₃ ^ 2) := by ring
      _ = (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) +
            (v - S 0) * Real.sqrt (1 + m₃ ^ 2) := by rw [← hsplit]
      _ < (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) +
            ((V 0 - R 0) * Real.sqrt (1 + m₁ ^ 2) + (S 0 - V 0) * Real.sqrt (1 + m₃ ^ 2)) +
            (v - S 0) * Real.sqrt (1 + m₃ ^ 2) := by linarith [htri_lt]
      _ = (V 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (v - V 0) * Real.sqrt (1 + m₃ ^ 2) := by ring
  · obtain ⟨a1, a2⟩ := strictConcave_slope_bounds hconc hf.2.2 hu hp hup
    obtain ⟨b1, b2⟩ := strictConcave_slope_bounds hconc hf.2.2 hp hv hpv
    generalize hV : tangentMeet f c d u v = V at *
    generalize hR : tangentMeet f c d u p = R at *
    generalize hS : tangentMeet f c d p v = S at *
    generalize hm₁ : slopeAt f c d u = m₁ at *
    generalize hm₂ : slopeAt f c d p = m₂ at *
    generalize hm₃ : slopeAt f c d v = m₃ at *
    have h1a : -m₁ * (p - u) < (-f p) - (-f u) := by
      have h := (div_lt_iff₀ (sub_pos.mpr hup)).mp a2
      calc -m₁ * (p - u) = -(m₁ * (p - u)) := by ring
        _ < -(f p - f u) := neg_lt_neg h
        _ = (-f p) - (-f u) := by ring
    have h1b : (-f p) - (-f u) < -m₂ * (p - u) := by
      have h := (lt_div_iff₀ (sub_pos.mpr hup)).mp a1
      calc (-f p) - (-f u) = -(f p - f u) := by ring
        _ < -(m₂ * (p - u)) := neg_lt_neg h
        _ = -m₂ * (p - u) := by ring
    have h2a : -m₂ * (v - p) < (-f v) - (-f p) := by
      have h := (div_lt_iff₀ (sub_pos.mpr hpv)).mp b2
      calc -m₂ * (v - p) = -(m₂ * (v - p)) := by ring
        _ < -(f v - f p) := neg_lt_neg h
        _ = (-f v) - (-f p) := by ring
    have h2b : (-f v) - (-f p) < -m₃ * (v - p) := by
      have h := (lt_div_iff₀ (sub_pos.mpr hpv)).mp b1
      calc (-f v) - (-f p) = -(f v - f p) := by ring
        _ < -(m₃ * (v - p)) := neg_lt_neg h
        _ = -m₃ * (v - p) := by ring
    have hord := strictConvex_tangent_abscissa_order (fu := -f u) (fp := -f p) (fv := -f v)
      (xR := R 0) (xS := S 0) (xV := V 0) (yR := -R 1) (yS := -S 1) (yV := -V 1) hup hpv hRp hpS
      (by linear_combination -hR1) (by linear_combination -hR2)
      (by linear_combination -hS1) (by linear_combination -hS2)
      (by linear_combination -hV1) (by linear_combination -hV2) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    have htri_lt : dist R S < dist R V + dist V S := by
      have ha1 := sub_pos.mpr hord.1
      have ha2 := sub_pos.mpr hord.2
      have hdet : (V 0 - R 0) * (S 1 - V 1) ≠ (S 0 - V 0) * (V 1 - R 1) := by
        have hY1 : V 1 - R 1 = m₁ * (V 0 - R 0) := by linear_combination hV1 - hR1
        have hY2 : S 1 - V 1 = m₃ * (S 0 - V 0) := by linear_combination hS2 - hV2
        rw [hY1, hY2]
        intro heq
        apply h13
        have hmul : (V 0 - R 0) * (S 0 - V 0) * (m₃ - m₁) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 (mul_pos ha1 ha2).ne'
        · exact sub_eq_zero.mp h0 |>.symm
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      have hrw : (R 0 - S 0) ^ 2 + (R 1 - S 1) ^ 2 =
          ((V 0 - R 0) + (S 0 - V 0)) ^ 2 + ((V 1 - R 1) + (S 1 - V 1)) ^ 2 := by ring
      have hr1 : (R 0 - V 0) ^ 2 + (R 1 - V 1) ^ 2 = (V 0 - R 0) ^ 2 + (V 1 - R 1) ^ 2 := by ring
      have hr2 : (V 0 - S 0) ^ 2 + (V 1 - S 1) ^ 2 = (S 0 - V 0) ^ 2 + (S 1 - V 1) ^ 2 := by ring
      rw [hrw, hr1, hr2]
      exact sqrt_add_sq_lt_of_det_ne hdet
    have hdRS : dist R S = (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hY : R 1 - S 1 = m₂ * (R 0 - S 0) := by linear_combination hR2 - hS1
      have hsq : (R 0 - S 0) ^ 2 + (m₂ * (R 0 - S 0)) ^ 2 = (S 0 - R 0) ^ 2 * (1 + m₂ ^ 2) := by
        ring
      rw [hY, hsq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (sub_nonneg.mpr (hord.1.le.trans hord.2.le))]
    have hdRV : dist R V = (V 0 - R 0) * Real.sqrt (1 + m₁ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hY : R 1 - V 1 = m₁ * (R 0 - V 0) := by linear_combination hR1 - hV1
      have hsq : (R 0 - V 0) ^ 2 + (m₁ * (R 0 - V 0)) ^ 2 = (V 0 - R 0) ^ 2 * (1 + m₁ ^ 2) := by
        ring
      rw [hY, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hord.1.le)]
    have hdVS : dist V S = (S 0 - V 0) * Real.sqrt (1 + m₃ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hY : V 1 - S 1 = m₃ * (V 0 - S 0) := by linear_combination hV2 - hS2
      have hsq : (V 0 - S 0) ^ 2 + (m₃ * (V 0 - S 0)) ^ 2 = (S 0 - V 0) ^ 2 * (1 + m₃ ^ 2) := by
        ring
      rw [hY, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hord.2.le)]
    rw [hdRS, hdRV, hdVS] at htri_lt
    have hsplit : (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) =
        (p - R 0) * Real.sqrt (1 + m₂ ^ 2) + (S 0 - p) * Real.sqrt (1 + m₂ ^ 2) := by ring
    calc
      (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (p - R 0) * Real.sqrt (1 + m₂ ^ 2) +
          ((S 0 - p) * Real.sqrt (1 + m₂ ^ 2) + (v - S 0) * Real.sqrt (1 + m₃ ^ 2))
          = (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) +
              ((p - R 0) * Real.sqrt (1 + m₂ ^ 2) + (S 0 - p) * Real.sqrt (1 + m₂ ^ 2)) +
              (v - S 0) * Real.sqrt (1 + m₃ ^ 2) := by ring
      _ = (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (S 0 - R 0) * Real.sqrt (1 + m₂ ^ 2) +
            (v - S 0) * Real.sqrt (1 + m₃ ^ 2) := by rw [← hsplit]
      _ < (R 0 - u) * Real.sqrt (1 + m₁ ^ 2) +
            ((V 0 - R 0) * Real.sqrt (1 + m₁ ^ 2) + (S 0 - V 0) * Real.sqrt (1 + m₃ ^ 2)) +
            (v - S 0) * Real.sqrt (1 + m₃ ^ 2) := by linarith [htri_lt]
      _ = (V 0 - u) * Real.sqrt (1 + m₁ ^ 2) + (v - V 0) * Real.sqrt (1 + m₃ ^ 2) := by ring

/-- Lemma 2 (first assertion, non-strict): for any partition $\Omega$ of a cavex segment,
$S(\Omega) \le T(\Omega)$. -/
theorem secantMeasure_le_tangentMeasure (f : ℝ → ℝ) {c d : ℝ} (Ω : IntervalPartition c d) :
    secantMeasure f Ω ≤ tangentMeasure f Ω := by
  rw [secantMeasure, polygonalLength_def, tangentMeasure]
  exact Finset.sum_le_sum fun j _ ↦ dist_triangle _ _ _

/-- Lemma 2 (first assertion, strict): for any partition $\Omega$ of a strictly cavex segment,
$S(\Omega) < T(\Omega)$. -/
theorem secantMeasure_lt_tangentMeasure {f : ℝ → ℝ} {c d : ℝ} (hf : IsStrictCavexOn f c d)
    (Ω : IntervalPartition c d) :
    secantMeasure f Ω < tangentMeasure f Ω := by
  rw [secantMeasure, polygonalLength_def, tangentMeasure]
  refine Finset.sum_lt_sum (fun j _ ↦ dist_triangle _ _ _) ?_
  let j₀ : Fin Ω.steps := ⟨0, Ω.steps_pos⟩
  refine ⟨j₀, Finset.mem_univ _, ?_⟩
  set u := Ω.pts j₀.castSucc
  set v := Ω.pts j₀.succ
  have huv : u < v := Ω.strictMono (@Fin.castSucc_lt_succ _ j₀)
  let p := (u + v) / 2
  have hu := Ω.pts_mem_Icc j₀.castSucc
  have hv := Ω.pts_mem_Icc j₀.succ
  have hup : u < p := by dsimp only [p]; linarith
  have hpv : p < v := by dsimp only [p]; linarith
  have h1 : dist (graphCurve f u) (graphCurve f v) <
      dist (graphCurve f u) (graphCurve f p) + dist (graphCurve f p) (graphCurve f v) :=
    secantChordLen_lt_add_of_strictCavex hf hu hv hup hpv
  have h2 : dist (graphCurve f u) (graphCurve f p) ≤ tangentChordLen f c d u p :=
    dist_triangle _ _ _
  have h3 : dist (graphCurve f p) (graphCurve f v) ≤ tangentChordLen f c d p v :=
    dist_triangle _ _ _
  have h4 : tangentChordLen f c d u p + tangentChordLen f c d p v ≤ tangentChordLen f c d u v :=
    tangentChordLen_add_le_of_cavex hf.isCavexOn hu hv hup hpv
  linarith

end Papers.arxiv_2104_09788
