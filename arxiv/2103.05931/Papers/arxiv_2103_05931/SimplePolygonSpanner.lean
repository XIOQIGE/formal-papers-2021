module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.Defs
public import Papers.arxiv_2103_05931.PolygonCutting
public import Papers.arxiv_2103_05931.BoseCutting
public import Papers.arxiv_2103_05931.SSPD

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple

/-!
# Vertex Fault-Tolerant Weighted Spanners in Simple Polygons (Lemma 2 & Theorem 1)

This module formalizes Section 2 of Inkulu–Singh (`arXiv:2103.05931`, `main.tex` lines 236–430)
unconditionally under standard Lean axioms:

1. **Chord SSPD stretch (`TrapTreeRegion.chord_sspd_stretch`, Lemma 2 / `lem5` core)**:
   combining the paper's literal 1D `(4 / ε)`-SSPD on vertical-chord projections (`SSPD.lean`),
   Algorithm 2 (`includeEdgesUsingSSPD`), the 1-Lipschitz chord projection bound
   (`TrapTreeRegion.chord_proj_dist_le`), and the funnel right-triangle inequality
   (`TrapTreeRegion.funnel_right_triangle_bound`) yields a surviving `≤ 2`-hop weighted path of
   length at most `(√10 + ε) · d_w(p, q)` for every chord-separated pair `(p, q)`.
2. **Recursive Algorithm 1 on any `TrapTreeRegion` (`TrapTreeRegion.exists_vftswp`)**:
   strong induction on `|S|` using Bose–Carmichael–Couto–Maheshwari–Smid–Zeh balanced chord cuts
   (`BoseCutting.exists_balancedChordCut`) constructs a geodesic `(k, √10 + ε, w)`-VFTSWP with
   explicit edge bound `≤ 1800 * (1 / ε) * (k + 1) * n * (Real.log n + 1) ^ 2`.
3. **Theorem 1 (`simplePolygon_vftswp`, `thm:simppoly`)**:
   transferring via a generic rotation (`PolygonalDomain.exists_generic_rotation`) and exact
   isometry invariance (`geodesicDist_mapIso`), every simple polygon `Q`, finite weighted point set
   `(S, w)` in `Q.region`, `k : ℕ`, and `0 < ε ≤ 1` admit a geodesic `(k, √10 + ε, w)`-VFTSWP with
   at most `1800 * (1 / ε) * (k + 1) * S.card * (Real.log S.card + 1) ^ 2` edges (and
   `3600 * (1 / ε) * k * S.card * (Real.log S.card + 1) ^ 2` when `1 ≤ k`), together with a
   concrete non-degenerate witness on a right triangle (`simplePolygon_vftswp_triangle_witness`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Graph Embedding and Real Depth-Bound Arithmetic Helpers -/

section Helpers

/-- Push a simple graph along an injection `f : α ↪ β`. -/
def mapGraph {α β : Type*} (f : α ↪ β) (G : SimpleGraph α) : SimpleGraph β where
  Adj u v := ∃ a b : α, G.Adj a b ∧ f a = u ∧ f b = v
  symm := ⟨fun _ _ ⟨a, b, hab, ha, hb⟩ ↦ ⟨b, a, hab.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨_, _, hab, ha, hb⟩ ↦ hab.ne (f.injective (ha.trans hb.symm))⟩

theorem mapGraph_adj_iff {α β : Type*} (f : α ↪ β) (G : SimpleGraph α) (u v : β) :
    (mapGraph f G).Adj u v ↔ ∃ a b : α, G.Adj a b ∧ f a = u ∧ f b = v := by rfl

/-- Pushing a graph along an injection preserves edge count (`|E(mapGraph f G)| ≤ |E(G)|`). -/
theorem card_edgeFinset_mapGraph_le {α β : Type*}
    (f : α ↪ β) (G : SimpleGraph α)
    [Fintype G.edgeSet] [Fintype (mapGraph f G).edgeSet] :
    (mapGraph f G).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  have hsub : (mapGraph f G).edgeFinset ⊆ G.edgeFinset.image (Sym2.map f) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := he
      rw [Finset.mem_image]
      exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Pulling back a `(k, t, w)`-VFTSWP along a bijection `e : α ≃ β` preserving distances and weights
yields a `(k, t, w)`-VFTSWP on `α` with the same edge count. -/
theorem exists_vftswp_of_equiv {α β : Type*}
    (e : α ≃ β) {dα : α → α → ℝ} {wα : α → ℝ} {dβ : β → β → ℝ} {wβ : β → ℝ}
    {k : ℕ} {t : ℝ}
    (hdα0 : ∀ x, dα x x = 0) (hdα : ∀ x y, 0 ≤ dα x y)
    (hdα_tri : ∀ x y z, dα x z ≤ dα x y + dα y z) (hwα : ∀ x, 0 ≤ wα x)
    (hd_eq : ∀ x y, dβ (e x) (e y) = dα x y) (hw_eq : ∀ x, wβ (e x) = wα x)
    {Gβ : SimpleGraph β} (hGβ : IsVFTSWP Gβ dβ wβ k t)
    [Fintype Gβ.edgeSet] :
    ∃ Gα : SimpleGraph α, IsVFTSWP Gα dα wα k t ∧
      ∀ [Fintype Gα.edgeSet], Gα.edgeFinset.card ≤ Gβ.edgeFinset.card := by
  classical
  let Gα : SimpleGraph α := mapGraph e.symm.toEmbedding Gβ
  have hadj_iff : ∀ u v : α, Gα.Adj u v ↔ Gβ.Adj (e u) (e v) := by
    intro u v
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have ha' : a = e u := by simpa using congrArg e ha
      have hb' : b = e v := by simpa using congrArg e hb
      rwa [← ha', ← hb']
    · intro hab
      exact ⟨e u, e v, hab, e.symm_apply_apply u, e.symm_apply_apply v⟩
  refine ⟨Gα, ?_, ?_⟩
  · rw [isVFTSWP_iff]
    intro F hF
    refine isWeightedTSpanner_of_upper (fun x ↦ hdα0 x.1) (fun x y ↦ hdα x.1 y.1)
      (fun x y z ↦ hdα_tri x.1 y.1 z.1) (fun x ↦ hwα x.1) fun p q hpq ↦ ?_
    let Fβ : Finset β := F.image e
    have hFβ : Fβ.card ≤ k := Finset.card_image_le.trans hF
    have hpβ : e p.1 ∉ (Fβ : Set β) := by
      simp only [Fβ, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and]
      intro x hx hxe
      exact p.2 (e.injective hxe ▸ hx)
    have hqβ : e q.1 ∉ (Fβ : Set β) := by
      simp only [Fβ, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and]
      intro x hx hxe
      exact q.2 (e.injective hxe ▸ hx)
    let pβ : ↥(Fβ : Set β)ᶜ := ⟨e p.1, hpβ⟩
    let qβ : ↥(Fβ : Set β)ᶜ := ⟨e q.1, hqβ⟩
    obtain ⟨hreachβ, _, hdistβ⟩ :=
      isWeightedTSpanner_iff.mp (isVFTSWP_iff.mp hGβ Fβ hFβ) pβ qβ
    have hback_mem : ∀ x : ↥(Fβ : Set β)ᶜ, e.symm x.1 ∉ (F : Set α) := by
      intro x hx
      exact x.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e.symm x.1, hx, e.apply_symm_apply x.1⟩))
    let hom : (Gβ.induce (Fβ : Set β)ᶜ) →g (Gα.induce (F : Set α)ᶜ) :=
      { toFun := fun x ↦ ⟨e.symm x.1, hback_mem x⟩
        map_rel' := fun {a b} hab ↦ by
          change Gα.Adj (e.symm a.1) (e.symm b.1)
          rw [hadj_iff, e.apply_symm_apply, e.apply_symm_apply]
          exact hab }
    have hhom_p : hom pβ = p := Subtype.ext (e.symm_apply_apply p.1)
    have hhom_q : hom qβ = q := Subtype.ext (e.symm_apply_apply q.1)
    have hew_eq : ∀ x y : ↥(Fβ : Set β)ᶜ,
        weightedPointDist (fun a b : ↥(F : Set α)ᶜ ↦ dα a.1 b.1) (fun a ↦ wα a.1) (hom x) (hom y) =
        weightedPointDist (fun a b : ↥(Fβ : Set β)ᶜ ↦ dβ a.1 b.1) (fun a ↦ wβ a.1) x y := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : hom x ≠ hom y := fun h ↦
          hxy (Subtype.ext (e.symm.injective (congrArg Subtype.val h)))
        rw [weightedPointDist_of_ne hne, weightedPointDist_of_ne hxy]
        have h1 := hd_eq (e.symm x.1) (e.symm y.1)
        have h2 := hw_eq (e.symm x.1)
        have h3 := hw_eq (e.symm y.1)
        simp only [e.apply_symm_apply] at h1 h2 h3
        change wα (e.symm x.1) + dα (e.symm x.1) (e.symm y.1) + wα (e.symm y.1) =
          wβ x.1 + dβ x.1 y.1 + wβ y.1
        linarith
    have hwalk_wt : ∀ {u v : ↥(Fβ : Set β)ᶜ} (γ : (Gβ.induce (Fβ : Set β)ᶜ).Walk u v),
        walkWeight (weightedPointDist (fun a b : ↥(F : Set α)ᶜ ↦ dα a.1 b.1) (fun a ↦ wα a.1))
          (γ.map hom) =
        walkWeight (weightedPointDist (fun a b : ↥(Fβ : Set β)ᶜ ↦ dβ a.1 b.1)
          (fun a ↦ wβ a.1)) γ := by
      intro u v γ
      induction γ with
      | nil => simp [SimpleGraph.Walk.map_nil]
      | @cons x y z hxy rest ih =>
        simp only [SimpleGraph.Walk.map_cons, walkWeight_cons, hew_eq, ih]
    obtain ⟨γ₀⟩ := hreachβ
    have hreachα : (Gα.induce (F : Set α)ᶜ).Reachable p q := by
      rw [← hhom_p, ← hhom_q]; exact ⟨γ₀.map hom⟩
    refine ⟨hreachα, ?_⟩
    have hdist_le :
        graphWeightedDist (Gα.induce (F : Set α)ᶜ)
          (weightedPointDist (fun a b : ↥(F : Set α)ᶜ ↦ dα a.1 b.1) (fun a ↦ wα a.1)) p q ≤
        graphWeightedDist (Gβ.induce (Fβ : Set β)ᶜ)
          (weightedPointDist (fun a b : ↥(Fβ : Set β)ᶜ ↦ dβ a.1 b.1) (fun a ↦ wβ a.1)) pβ qβ := by
      refine le_graphWeightedDist ⟨γ₀⟩ fun γ ↦ ?_
      rw [← hwalk_wt γ, ← hhom_p, ← hhom_q]
      exact graphWeightedDist_le_walkWeight
        (fun _ _ _ ↦ weightedPointDist_nonneg (fun (a b : ↥(F : Set α)ᶜ) ↦ hdα a.1 b.1)
          (fun (a : ↥(F : Set α)ᶜ) ↦ hwα a.1) _ _)
        (γ.map hom)
    have hdw_eq :
        weightedPointDist (fun a b : ↥(Fβ : Set β)ᶜ ↦ dβ a.1 b.1) (fun a ↦ wβ a.1) pβ qβ =
        weightedPointDist (fun a b : ↥(F : Set α)ᶜ ↦ dα a.1 b.1) (fun a ↦ wα a.1) p q := by
      rw [← hew_eq pβ qβ, hhom_p, hhom_q]
    exact hdist_le.trans (hdw_eq ▸ hdistβ)
  · intro _
    exact card_edgeFinset_mapGraph_le e.symm.toEmbedding Gβ

/-- Cardinality of a finite `Finset.sup` of simple graphs is bounded by the sum of edge counts. -/
theorem card_edgeFinset_finsetSup_le {α ι : Type*}
    (I : Finset ι) (G : ι → SimpleGraph α)
    [Fintype (I.sup G).edgeSet] [∀ i, Fintype (G i).edgeSet] :
    (I.sup G).edgeFinset.card ≤ ∑ i ∈ I, (G i).edgeFinset.card := by
  classical
  have hgen : ∀ (J : Finset ι) [Fintype (J.sup G).edgeSet],
      (J.sup G).edgeFinset.card ≤ ∑ i ∈ J, (G i).edgeFinset.card := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      have h0 : ((∅ : Finset ι).sup G).edgeFinset = ∅ := by
        ext e; simp [SimpleGraph.mem_edgeFinset]
      rw [h0, Finset.card_empty, Finset.sum_empty]
    | @insert a J ha ih =>
      intro _
      rw [Finset.sum_insert ha]
      have hfinJ : (J.sup G).edgeSet.Finite := by
        have hsub : (J.sup G).edgeSet ⊆ ⋃ i ∈ J, (G i).edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeSet] at he
            have : ∃ i ∈ J, (G i).Adj u v := by
              have hle : J.sup G ≤ SimpleGraph.fromRel (fun x y ↦ ∃ i ∈ J, (G i).Adj x y) := by
                refine Finset.sup_le fun i hi ↦ ?_
                intro x y hxy
                exact ⟨(G i).ne_of_adj hxy, Or.inl ⟨i, hi, hxy⟩⟩
              rcases (hle he).2 with h | ⟨i, hi, h⟩
              · exact h
              · exact ⟨i, hi, h.symm⟩
            obtain ⟨i, hi, hxy⟩ := this
            exact Set.mem_iUnion₂.mpr ⟨i, hi, hxy⟩
        exact (J.finite_toSet.biUnion fun i _ ↦ Set.toFinite (G i).edgeSet).subset hsub
      let _ : Fintype (J.sup G).edgeSet := hfinJ.fintype
      have hsub : ((insert a J).sup G).edgeFinset ⊆ (G a).edgeFinset ∪ (J.sup G).edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset, Finset.sup_insert, SimpleGraph.edgeSet_sup,
          Set.mem_union] at he
        rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
        exact he
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left ih _)
  exact hgen I

/-- Cardinality of the union of two simple graphs is bounded by the sum of their edge counts. -/
theorem card_edgeFinset_sup_le {α : Type*} (G₁ G₂ : SimpleGraph α)
    [Fintype (G₁ ⊔ G₂).edgeSet] [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] :
    (G₁ ⊔ G₂).edgeFinset.card ≤ G₁.edgeFinset.card + G₂.edgeFinset.card := by
  classical
  have hsub : (G₁ ⊔ G₂).edgeFinset ⊆ G₁.edgeFinset ∪ G₂.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union] at he
    rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    exact he
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Real recursion-depth potential `D(n) = log(n) / log(3/2) + 1` for `n ≥ 1`, `0` for `n = 0`. -/
private noncomputable def depthBound (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) + 1

private lemma log_three_halves_pos : (0 : ℝ) < Real.log (3 / 2 : ℝ) :=
  Real.log_pos (by norm_num)

private lemma depthBound_nonneg (n : ℕ) : 0 ≤ depthBound n := by
  unfold depthBound
  split_ifs with h
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
    have hpos : 0 < Real.log (3 / 2 : ℝ) := log_three_halves_pos
    positivity

private lemma one_le_depthBound {n : ℕ} (hn : 1 ≤ n) : 1 ≤ depthBound n := by
  unfold depthBound
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
  have hpos : 0 < Real.log (3 / 2 : ℝ) := log_three_halves_pos
  linarith [div_nonneg hlog hpos.le]

private lemma depthBound_add_one_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 2 * n / 3) :
    depthBound m + 1 ≤ depthBound n := by
  have hn_pos : 1 ≤ n := by omega
  have hm_ne : m ≠ 0 := by omega
  have hn_ne : n ≠ 0 := by omega
  unfold depthBound
  simp only [hm_ne, hn_ne, ↓reduceIte]
  have hmul : 3 * m ≤ 2 * n := by omega
  have hreal : (3 / 2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : (3 : ℝ) * (m : ℝ) ≤ (2 : ℝ) * (n : ℝ) := by exact_mod_cast hmul
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hprod_pos : (0 : ℝ) < (3 / 2 : ℝ) * (m : ℝ) := by positivity
  have hlog_le : Real.log ((3 / 2 : ℝ) * (m : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hprod_pos hreal
  rw [Real.log_mul (by norm_num) hm_pos.ne'] at hlog_le
  have hpos : 0 < Real.log (3 / 2 : ℝ) := log_three_halves_pos
  have hdiv : (Real.log (3 / 2 : ℝ) + Real.log (m : ℝ)) / Real.log (3 / 2 : ℝ) ≤
      Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hpos.le
  rw [add_div, div_self hpos.ne'] at hdiv
  linarith

private lemma natLog2_mul_two_add_one_le (n : ℕ) (hn : 1 ≤ n) :
    (2 * (Nat.log 2 n : ℝ) + 1) ≤ 3 * (Real.log (n : ℝ) + 1) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log h2pow_pos hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hnat_nn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma depthBound_le_three_mul_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    depthBound n ≤ 3 * (Real.log (n : ℝ) + 1) := by
  have hne : n ≠ 0 := by omega
  unfold depthBound
  simp only [hne, ↓reduceIte]
  have hexp : Real.exp 1 < (3 / 2 : ℝ) ^ (3 : ℕ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog32 : (1 / 3 : ℝ) < Real.log (3 / 2 : ℝ) := by
    have h1 : (1 : ℝ) < Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hdiv : Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ log_three_halves_pos]
    nlinarith
  linarith

private lemma sspdConst_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 * ((Nat.ceil (12 * max (4 / ε) 1) : ℝ) + 2) ≤ 200 / ε := by
  have h4 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε]; linarith
  rw [max_eq_left h4]
  have hceil : (Nat.ceil (12 * (4 / ε)) : ℝ) < 12 * (4 / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul : 12 * (4 / ε) = 48 / ε := by ring
  rw [hmul] at hceil ⊢
  have hdiff : 200 / ε - 2 * (48 / ε + 3) = (104 - 6 * ε) / ε := by
    field_simp; ring
  have hnn : 0 ≤ (104 - 6 * ε) / ε := div_nonneg (by linarith) hε.le
  linarith

end Helpers

/-! ### 2. Lemma 2 (`lem5`) Core: Chord SSPD Stretch on Any `TrapTreeRegion` -/

section ChordSSPD

/-- Every vertical chord `(R.trap τ).chord xℓ` (`xℓ ∈ [xL, xR]`) is closed, compact, and nonempty
inside `↥R.region`, hence every `p : ↥R.region` admits a geodesic projection onto it. -/
theorem TrapTreeRegion.exists_chord_geodesicProjection (R : TrapTreeRegion) (τ : R.V)
    {xℓ : ℝ} (hxℓ : xℓ ∈ Set.Icc (R.trap τ).xL (R.trap τ).xR) (p : ↥R.region) :
    ∃ pℓ : ↥R.region,
      IsGeodesicProjection R.region {z : ↥R.region | z.1 ∈ (R.trap τ).chord xℓ} p pℓ := by
  let L : Set ↥R.region := {z : ↥R.region | z.1 ∈ (R.trap τ).chord xℓ}
  have hL_closed : IsClosed L := by
    have hch_closed : IsClosed ((R.trap τ).chord xℓ) := by
      have heq : (R.trap τ).chord xℓ =
          {z : ℂ | z.re = xℓ} ∩ {z : ℂ | (R.trap τ).yBot xℓ ≤ z.im} ∩
          {z : ℂ | z.im ≤ (R.trap τ).yTop xℓ} := by
        ext z; simp only [ClosedVertTrap.mem_chord_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto
      rw [heq]
      exact ((isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im)).inter
        (isClosed_le Complex.continuous_im continuous_const)
    exact hch_closed.preimage continuous_subtype_val
  have hL_comp : IsCompact L :=
    (isCompact_iff_compactSpace.mp R.isCompact_region).isCompact_univ.of_isClosed_subset
      hL_closed (Set.subset_univ _)
  obtain ⟨z0, hz0⟩ := (R.trap τ).nonempty_chord hxℓ
  have hL_ne : L.Nonempty :=
    ⟨⟨z0, R.trap_subset_region τ ((R.trap τ).chord_subset_toSet hxℓ hz0)⟩, hz0⟩
  exact R.exists_isGeodesicProjection hL_comp hL_ne p

/-- Two points on the same vertical chord `(R.trap τ).chord xℓ` have geodesic distance bounded by
their vertical Euclidean distance `|a.im - b.im|`. -/
private lemma geodesicDist_le_abs_im_on_chord (R : TrapTreeRegion) (τ : R.V)
    {xℓ : ℝ} (hxℓ : xℓ ∈ Set.Icc (R.trap τ).xL (R.trap τ).xR)
    {a b : ↥R.region} (ha : a.1 ∈ (R.trap τ).chord xℓ) (hb : b.1 ∈ (R.trap τ).chord xℓ) :
    geodesicDist R.region a b ≤ |a.1.im - b.1.im| := by
  have hconv : Convex ℝ ((R.trap τ).chord xℓ) := by
    intro x hx y hy s₁ s₂ hs₁ hs₂ hs12
    have hx' := (ClosedVertTrap.mem_chord_iff _ _ _).mp hx
    have hy' := (ClosedVertTrap.mem_chord_iff _ _ _).mp hy
    have hre : (s₁ • x + s₂ • y).re = xℓ := by
      simp [Complex.real_smul, hx'.1, hy'.1, ← add_mul, hs12]
    have him : (s₁ • x + s₂ • y).im = s₁ * x.im + s₂ * y.im := by simp [Complex.real_smul]
    refine (ClosedVertTrap.mem_chord_iff _ _ _).mpr ⟨hre, ?_, ?_⟩
    · rw [him]
      have h1 := mul_le_mul_of_nonneg_left hx'.2.1 hs₁
      have h2 := mul_le_mul_of_nonneg_left hy'.2.1 hs₂
      have h3 : s₁ * (R.trap τ).yBot xℓ + s₂ * (R.trap τ).yBot xℓ = (R.trap τ).yBot xℓ := by
        rw [← add_mul, hs12, one_mul]
      linarith
    · rw [him]
      have h1 := mul_le_mul_of_nonneg_left hx'.2.2 hs₁
      have h2 := mul_le_mul_of_nonneg_left hy'.2.2 hs₂
      have h3 : s₁ * (R.trap τ).yTop xℓ + s₂ * (R.trap τ).yTop xℓ = (R.trap τ).yTop xℓ := by
        rw [← add_mul, hs12, one_mul]
      linarith
  have hsub : (R.trap τ).chord xℓ ⊆ R.region :=
    ((R.trap τ).chord_subset_toSet hxℓ).trans (R.trap_subset_region τ)
  have hed := intrinsicEDist_le_of_convex_sub hconv hsub a b ha hb
  have hd : geodesicDist R.region a b ≤ dist a.1 b.1 := by
    rw [geodesicDist_eq_toReal]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rwa [ENNReal.toReal_ofReal dist_nonneg] at hto
  have hdist_eq : dist a.1 b.1 = |a.1.im - b.1.im| := by
    have ha' := (ClosedVertTrap.mem_chord_iff _ _ _).mp ha
    have hb' := (ClosedVertTrap.mem_chord_iff _ _ _).mp hb
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : (a.1 - b.1).re = 0 := by simp [ha'.1, hb'.1]
    have him : (a.1 - b.1).im = a.1.im - b.1.im := rfl
    rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]
  rwa [hdist_eq] at hd

/-- **Lemma 2 (`lem5`) core on a single vertical chord**: given a `TrapTreeRegion` `R`, a vertical
chord `ℓ = (R.trap τ).chord xℓ`, a finite set `S ⊆ R.region`, nonnegative weights `w`, projections
`proj` of `S` onto `ℓ`, and a `(4 / ε)`-SSPD `𝒮` of the projected `y`-coordinates on `↥S`, the
Algorithm 2 graph `G_ℓ = includeEdgesUsingSSPD k w' 𝒮` guarantees that for every fault set
`F` (`|F| ≤ k`) and every surviving pair `p ≠ q` whose geodesic meets `ℓ` at a point `r ∈ ℓ`,
`G_ℓ \ F` connects `p` and `q` with weighted distance at most `(√10 + ε) * d_w(p, q)`. -/
theorem TrapTreeRegion.chord_sspd_stretch (R : TrapTreeRegion) (τ : R.V)
    {xℓ : ℝ} (hxℓ : xℓ ∈ Set.Icc (R.trap τ).xL (R.trap τ).xR)
    (S : Finset ↥R.region) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (proj : ↥S → ↥R.region)
    (hproj : ∀ x : ↥S,
      IsGeodesicProjection R.region {z : ↥R.region | z.1 ∈ (R.trap τ).chord xℓ} x.1 (proj x))
    {𝒮 : List (Finset ↥S × Finset ↥S)}
    (hSSPD : IsSSPD (fun x : ↥S ↦ (proj x).1.im) Finset.univ (4 / ε) 𝒮)
    {F : Finset ↥S} (hF : F.card ≤ k)
    (p q : ↥(F : Set ↥S)ᶜ) (hpq : p ≠ q)
    {r : ↥R.region} (hr : r.1 ∈ (R.trap τ).chord xℓ)
    (hr_geo : geodesicDist R.region p.1.1 r + geodesicDist R.region r q.1.1 =
      geodesicDist R.region p.1.1 q.1.1) :
    let dS : ↥S → ↥S → ℝ := fun a b ↦ geodesicDist R.region a.1 b.1
    let w' : ↥S → ℝ := fun x ↦ w x + geodesicDist R.region x.1 (proj x)
    let G := includeEdgesUsingSSPD k w' 𝒮
    (G.induce (F : Set ↥S)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ dS a.1 b.1) (fun a ↦ w a.1)) p q ≤
      (Real.sqrt 10 + ε) * weightedPointDist dS w p.1 q.1 := by
  intro dS w' G
  have hd_nn : ∀ a b : ↥S, 0 ≤ dS a b := fun a b ↦ geodesicDist_nonneg _ _ _
  have hsqrt10_ge3 : (3 : ℝ) ≤ Real.sqrt 10 := by
    have h9 : (3 : ℝ) ^ 2 ≤ 10 := by norm_num
    calc (3 : ℝ) = Real.sqrt ((3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 10 := Real.sqrt_le_sqrt h9
  have h1le : (1 : ℝ) ≤ Real.sqrt 10 + ε := by linarith
  -- Asymmetric helper: `a ∈ pair.1`, `b ∈ pair.2`, `pair ∈ 𝒮`.
  have horiented : ∀ (a b : ↥(F : Set ↥S)ᶜ) (hab : a ≠ b)
      (pair : Finset ↥S × Finset ↥S) (hpair : pair ∈ 𝒮)
      (haA : a.1 ∈ pair.1) (hbB : b.1 ∈ pair.2)
      (hr_ab : geodesicDist R.region a.1.1 r + geodesicDist R.region r b.1.1 =
        geodesicDist R.region a.1.1 b.1.1),
      (G.induce (F : Set ↥S)ᶜ).Reachable a b ∧
        graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
          (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1)) a b ≤
        (Real.sqrt 10 + ε) * weightedPointDist dS w a.1 b.1 := by
    intro a b hab pair hpair haA hbB hr_ab
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    rcases includeEdgesUsingSSPD_exists_surviving_hop hpair haA hbB hab' hF with
      hadj | ⟨c, hcA, hcF, hca, hcb, hwc, hac, hcb_adj⟩
    · obtain ⟨hreach, hle⟩ :=
        weightedDist_induce_le_one_hop hd_nn hw (F := F) (p := a) (q := b) hadj
      refine ⟨hreach, hle.trans ?_⟩
      have hdw_nn : 0 ≤ weightedPointDist dS w a.1 b.1 := weightedPointDist_nonneg hd_nn hw a.1 b.1
      nlinarith
    · let c' : ↥(F : Set ↥S)ᶜ := ⟨c, hcF⟩
      obtain ⟨hreach, hle⟩ :=
        weightedDist_induce_le_two_hop hd_nn hw (F := F) (p := a) (c := c') (q := b) hac hcb_adj
      refine ⟨hreach, hle.trans ?_⟩
      have hca' : a.1 ≠ c := hca.symm
      rw [weightedPointDist_of_ne hca', weightedPointDist_of_ne hcb, weightedPointDist_of_ne hab']
      set aℓ := proj a.1
      set cℓ := proj c
      set bℓ := proj b.1
      have haℓ_ch : aℓ.1 ∈ (R.trap τ).chord xℓ := (isGeodesicProjection_iff.mp (hproj a.1)).1
      have hcℓ_ch : cℓ.1 ∈ (R.trap τ).chord xℓ := (isGeodesicProjection_iff.mp (hproj c)).1
      have hbℓ_ch : bℓ.1 ∈ (R.trap τ).chord xℓ := (isGeodesicProjection_iff.mp (hproj b.1)).1
      have hdist_acℓ : geodesicDist R.region aℓ cℓ ≤ |aℓ.1.im - cℓ.1.im| :=
        geodesicDist_le_abs_im_on_chord R τ hxℓ haℓ_ch hcℓ_ch
      have hdist_cbℓ : geodesicDist R.region cℓ bℓ ≤ |cℓ.1.im - bℓ.1.im| :=
        geodesicDist_le_abs_im_on_chord R τ hxℓ hcℓ_ch hbℓ_ch
      have htri_ac : dS a.1 c ≤ geodesicDist R.region a.1.1 aℓ + |aℓ.1.im - cℓ.1.im| +
          geodesicDist R.region c.1 cℓ := by
        have h1 := geodesicDist_triangle (R.intrinsicEDist_ne_top a.1.1 aℓ)
          (R.intrinsicEDist_ne_top aℓ c.1)
        have h2 := geodesicDist_triangle (R.intrinsicEDist_ne_top aℓ cℓ)
          (R.intrinsicEDist_ne_top cℓ c.1)
        rw [geodesicDist_comm R.region cℓ c.1] at h2
        change geodesicDist R.region a.1.1 c.1 ≤ _
        linarith
      have htri_cb : dS c b.1 ≤ geodesicDist R.region c.1 cℓ + |cℓ.1.im - bℓ.1.im| +
          geodesicDist R.region b.1.1 bℓ := by
        have h1 := geodesicDist_triangle (R.intrinsicEDist_ne_top c.1 cℓ)
          (R.intrinsicEDist_ne_top cℓ b.1.1)
        have h2 := geodesicDist_triangle (R.intrinsicEDist_ne_top cℓ bℓ)
          (R.intrinsicEDist_ne_top bℓ b.1.1)
        rw [geodesicDist_comm R.region bℓ b.1.1] at h2
        change geodesicDist R.region c.1 b.1.1 ≤ _
        linarith
      have habs_cb : |cℓ.1.im - bℓ.1.im| ≤
          |aℓ.1.im - cℓ.1.im| + |aℓ.1.im - r.1.im| + |bℓ.1.im - r.1.im| := by
        have h1 : |cℓ.1.im - bℓ.1.im| ≤ |cℓ.1.im - aℓ.1.im| + |aℓ.1.im - bℓ.1.im| :=
          abs_sub_le _ _ _
        have h2 : |aℓ.1.im - bℓ.1.im| ≤ |aℓ.1.im - r.1.im| + |r.1.im - bℓ.1.im| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm cℓ.1.im aℓ.1.im] at h1
        rw [abs_sub_comm r.1.im bℓ.1.im] at h2
        linarith
      -- Apply the funnel right-triangle inequality on `a` and `b`.
      have hfun_a : 3 * geodesicDist R.region a.1.1 aℓ + |aℓ.1.im - r.1.im| ≤
          Real.sqrt 10 * geodesicDist R.region a.1.1 r := by
        have h := R.funnel_right_triangle_bound τ hxℓ a.1.1 aℓ r (hproj a.1) hr
        have hdeq : dist aℓ.1 r.1 = |aℓ.1.im - r.1.im| := by
          have h1 := (ClosedVertTrap.mem_chord_iff _ _ _).mp haℓ_ch
          have h2 := (ClosedVertTrap.mem_chord_iff _ _ _).mp hr
          rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          have hre : (aℓ.1 - r.1).re = 0 := by simp [h1.1, h2.1]
          have him : (aℓ.1 - r.1).im = aℓ.1.im - r.1.im := rfl
          rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]
        rwa [hdeq] at h
      have hfun_b : geodesicDist R.region b.1.1 bℓ + |bℓ.1.im - r.1.im| ≤
          Real.sqrt 10 * geodesicDist R.region b.1.1 r := by
        have h := R.funnel_right_triangle_bound τ hxℓ b.1.1 bℓ r (hproj b.1) hr
        have hdeq : dist bℓ.1 r.1 = |bℓ.1.im - r.1.im| := by
          have h1 := (ClosedVertTrap.mem_chord_iff _ _ _).mp hbℓ_ch
          have h2 := (ClosedVertTrap.mem_chord_iff _ _ _).mp hr
          rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          have hre : (bℓ.1 - r.1).re = 0 := by simp [h1.1, h2.1]
          have him : (bℓ.1 - r.1).im = bℓ.1.im - r.1.im := rfl
          rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]
        rw [hdeq] at h
        linarith [geodesicDist_nonneg R.region b.1.1 bℓ]
      -- Bound `2 * |aℓ.im - cℓ.im| ≤ ε * d(a, b)` via `(4 / ε)`-SSPD and 1-Lipschitz projection.
      have hsspd_ac : |aℓ.1.im - cℓ.1.im| ≤ (ε / 2) * |aℓ.1.im - bℓ.1.im| := by
        have hs_pos : (0 : ℝ) < 4 / ε := by positivity
        have h := hSSPD.diam_le_two_div_s hs_pos hpair haA hcA hbB
        have hfrac : 2 / (4 / ε) = ε / 2 := by field_simp; ring
        rwa [hfrac] at h
      have habℓ_le : |aℓ.1.im - bℓ.1.im| ≤ geodesicDist R.region a.1.1 b.1.1 := by
        have hdeq : dist aℓ.1 bℓ.1 = |aℓ.1.im - bℓ.1.im| := by
          have h1 := (ClosedVertTrap.mem_chord_iff _ _ _).mp haℓ_ch
          have h2 := (ClosedVertTrap.mem_chord_iff _ _ _).mp hbℓ_ch
          rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          have hre : (aℓ.1 - bℓ.1).re = 0 := by simp [h1.1, h2.1]
          have him : (aℓ.1 - bℓ.1).im = aℓ.1.im - bℓ.1.im := rfl
          rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]
        have htri := dist_triangle aℓ.1 r.1 bℓ.1
        have hp_a := R.chord_proj_dist_le τ hxℓ a.1.1 aℓ r (hproj a.1) hr
        have hp_b := R.chord_proj_dist_le τ hxℓ b.1.1 bℓ r (hproj b.1) hr
        rw [dist_comm] at hp_b
        rw [geodesicDist_comm R.region b.1.1 r] at hp_b
        linarith
      have h2ac : 2 * |aℓ.1.im - cℓ.1.im| ≤ ε * geodesicDist R.region a.1.1 b.1.1 := by
        have h1 : 2 * |aℓ.1.im - cℓ.1.im| ≤ ε * |aℓ.1.im - bℓ.1.im| := by linarith
        nlinarith
      have hwc' : w c + geodesicDist R.region c.1 cℓ ≤
          w a.1 + geodesicDist R.region a.1.1 aℓ := hwc
      have hr_sym : geodesicDist R.region b.1.1 r = geodesicDist R.region r b.1.1 :=
        geodesicDist_comm _ _ _
      rw [hr_sym] at hfun_b
      have hwa := hw a.1
      have hwb := hw b.1
      change w a.1 + dS a.1 c + w c + (w c + dS c b.1 + w b.1) ≤
        (Real.sqrt 10 + ε) * (w a.1 + geodesicDist R.region a.1.1 b.1.1 + w b.1)
      nlinarith
  have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  obtain ⟨pair, hpair, hcov⟩ := hSSPD.covers p.1 (Finset.mem_univ _) q.1 (Finset.mem_univ _) hpq'
  rcases hcov with ⟨hpA, hqB⟩ | ⟨hqA, hpB⟩
  · exact horiented p q hpq pair hpair hpA hqB hr_geo
  · have hr_qp : geodesicDist R.region q.1.1 r + geodesicDist R.region r p.1.1 =
        geodesicDist R.region q.1.1 p.1.1 := by
      rw [geodesicDist_comm R.region q.1.1 r, geodesicDist_comm R.region r p.1.1,
        geodesicDist_comm R.region q.1.1 p.1.1, add_comm]
      exact hr_geo
    obtain ⟨hreach, hle⟩ := horiented q p hpq.symm pair hpair hqA hpB hr_qp
    have hew_sym : ∀ a b : ↥(F : Set ↥S)ᶜ,
        weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) a b =
        weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) b a :=
      fun a b ↦ weightedPointDist_symm (fun x y ↦ geodesicDist_comm _ _ _) (fun x ↦ w x.1) a b
    refine ⟨hreach.symm, ?_⟩
    rw [graphWeightedDist_comm hew_sym p q,
      weightedPointDist_symm (fun x y ↦ geodesicDist_comm _ _ _) w p.1 q.1]
    exact hle

end ChordSSPD

/-! ### 3. Recursive Algorithm 1 on `TrapTreeRegion` -/

section RecursiveSpanner

/-- **Algorithm 1 on any `TrapTreeRegion`**: for any `R : TrapTreeRegion`, finite point set
`S ⊆ R.region`, nonnegative weights `w`, fault parameter `k : ℕ`, and `0 < ε ≤ 1`, constructs a
geodesic `(k, √10 + ε, w)`-VFTSWP on `↥S` with at most
`1800 * (1 / ε) * (k + 1) * S.card * (Real.log S.card + 1) ^ 2` edges. -/
theorem TrapTreeRegion.exists_vftswp (R : TrapTreeRegion) (S : Finset ↥R.region)
    (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ geodesicDist R.region a.1 b.1) w k (Real.sqrt 10 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  classical
  let M : ℝ := 2 * ((Nat.ceil (12 * max (4 / ε) 1) : ℝ) + 2)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  -- Strong induction on `n = S.card` proving the exact telescopic recurrence bound.
  have hind : ∀ (n : ℕ) (R : TrapTreeRegion) (S : Finset ↥R.region)
      (w : ↥S → ℝ), (∀ x : ↥S, 0 ≤ w x) → S.card = n →
      ∃ G : SimpleGraph ↥S,
        IsVFTSWP G (fun a b ↦ geodesicDist R.region a.1 b.1) w k (Real.sqrt 10 + ε) ∧
        ∀ [Fintype G.edgeSet],
          (G.edgeFinset.card : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) *
              (2 * (Nat.log 2 S.card : ℝ) + 1) * depthBound S.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R S w hw hcard
      by_cases hn : S.card ≤ 1
      · refine ⟨⊥, ?_, ?_⟩
        · rw [isVFTSWP_iff]
          intro F _
          refine isWeightedTSpanner_of_upper
            (fun x ↦ geodesicDist_self R.region x.1.1)
            (fun x y ↦ geodesicDist_nonneg R.region x.1.1 y.1.1)
            (fun x y z ↦ geodesicDist_triangle
              (R.intrinsicEDist_ne_top _ _) (R.intrinsicEDist_ne_top _ _))
            (fun x ↦ hw x.1) fun p q hpq ↦ ?_
          exfalso
          have hne : p.1.1 ≠ q.1.1 := fun h ↦ hpq (Subtype.ext (Subtype.ext h))
          have h2 : 2 ≤ S.card := by
            have hsub : ({p.1.1, q.1.1} : Finset ↥R.region) ⊆ S := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact p.1.2
              · exact q.1.2
            have hcard2 : ({p.1.1, q.1.1} : Finset ↥R.region).card = 2 :=
              Finset.card_pair hne
            exact hcard2 ▸ Finset.card_le_card hsub
          omega
        · intro _
          have h0 : (⊥ : SimpleGraph ↥S).edgeFinset = ∅ := by ext e; simp
          rw [h0, Finset.card_empty, Nat.cast_zero]
          have hdb := depthBound_nonneg S.card
          positivity
      · have hn2 : 2 ≤ S.card := by omega
        -- Obtain a balanced vertical chord cut of `(R, S)`.
        obtain ⟨C⟩ := R.exists_balancedChordCut S hn2
        let ℓ : Set ℂ := (R.trap C.τ).chord C.xℓ
        -- Build geodesic projections of `S` onto `ℓ` and the `(4 / ε)`-SSPD graph `G_chord`.
        have hproj_ex : ∀ x : ↥S, ∃ pℓ : ↥R.region,
            IsGeodesicProjection R.region {z : ↥R.region | z.1 ∈ ℓ} x.1 pℓ := fun x ↦
          R.exists_chord_geodesicProjection C.τ C.hxℓ x.1
        choose proj hproj using hproj_ex
        obtain ⟨𝒮, hSSPD, h𝒮_wt⟩ :=
          exists_oneDim_sspd (fun x : ↥S ↦ (proj x).1.im) (Finset.univ : Finset ↥S)
            (by positivity : (0 : ℝ) < 4 / ε)
        let w' : ↥S → ℝ := fun x ↦ w x + geodesicDist R.region x.1 (proj x)
        let G_chord : SimpleGraph ↥S := includeEdgesUsingSSPD k w' 𝒮
        have hG_chord_card : ∀ [Fintype G_chord.edgeSet],
            (G_chord.edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) * (2 * (Nat.log 2 S.card : ℝ) + 1) := by
          intro _
          have h1 : G_chord.edgeFinset.card ≤ (k + 1) * sspdWeight 𝒮 :=
            card_edgeFinset_includeEdgesUsingSSPD_le k w' 𝒮
          have hcard_univ : (Finset.univ : Finset ↥S).card = S.card := by simp
          rw [hcard_univ] at h𝒮_wt
          have h2 : (G_chord.edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * (2 * (Nat.ceil (12 * max (4 / ε) 1) + 2) *
                S.card * (2 * Nat.log 2 S.card + 1) : ℕ) := by
            exact_mod_cast h1.trans (Nat.mul_le_mul_left (k + 1) h𝒮_wt)
          push_cast at h2 ⊢
          have hM_eq : (2 : ℝ) * ((Nat.ceil (12 * max (4 / ε) 1) : ℝ) + 2) = M := rfl
          linarith [show ((k : ℝ) + 1) *
              (2 * ((Nat.ceil (12 * max (4 / ε) 1) : ℝ) + 2) * (S.card : ℝ) *
                (2 * (Nat.log 2 S.card : ℝ) + 1)) =
              ((k : ℝ) + 1) * M * (S.card : ℝ) * (2 * (Nat.log 2 S.card : ℝ) + 1) by
                dsimp only [M]; ring]
        -- Partition strict points across the `C.t` child `TrapTreeRegion`s and recurse!
        let T_child : Fin C.t → Finset ↥R.region := fun i ↦
          S.filter fun p ↦ p.1 ∈ (C.child i).region \ ℓ
        let S_child : ∀ i : Fin C.t, Finset ↥(C.child i).region := fun i ↦
          (T_child i).attach.image fun p ↦ ⟨p.1.1, (Finset.mem_filter.mp p.2).2.1⟩
        have hS_card_eq : ∀ i, (S_child i).card = (T_child i).card := fun i ↦ by
          dsimp only [S_child]
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro a b hab
            exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(C.child i).region → ℂ) hab))
        have hS_card_le : ∀ i, (S_child i).card ≤ 2 * S.card / 3 := fun i ↦ by
          rw [hS_card_eq i]
          exact C.strict_card_le i (T_child i) fun p hp ↦ Finset.mem_filter.mp hp
        have hS_card_lt : ∀ i, (S_child i).card < n := fun i ↦ by
          have := hS_card_le i; omega
        have hT_disj : Pairwise fun i j ↦ Disjoint (T_child i) (T_child j) := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro p hi hj
          exact Set.disjoint_left.mp (C.strict_disjoint hij)
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        have hsum_card : ∑ i : Fin C.t, (S_child i).card ≤ S.card := by
          have h1 : ∑ i : Fin C.t, (S_child i).card = ∑ i : Fin C.t, (T_child i).card :=
            Finset.sum_congr rfl fun i _ ↦ hS_card_eq i
          rw [h1, ← Finset.card_biUnion (fun i _ j _ hij ↦ hT_disj hij)]
          exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ Finset.filter_subset _ S)
        -- Canonical injection `ι i : ↥(S_child i) ↪ ↥S`.
        have hmem_S_of_child : ∀ (i : Fin C.t) (x : ↥(S_child i)),
            (⟨x.1.1, C.child_subset i x.1.2⟩ : ↥R.region) ∈ S := by
          intro i x
          obtain ⟨⟨p, hpT⟩, _, hp_eq⟩ := Finset.mem_image.mp x.2
          have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
          have hval : (⟨x.1.1, C.child_subset i x.1.2⟩ : ↥R.region) = p :=
            Subtype.ext (congrArg (Subtype.val : ↥(C.child i).region → ℂ) hp_eq.symm)
          exact hval ▸ hpS
        let emb : ∀ i : Fin C.t, ↥(S_child i) ↪ ↥S := fun i ↦
          { toFun := fun x ↦ ⟨⟨x.1.1, C.child_subset i x.1.2⟩, hmem_S_of_child i x⟩
            inj' := fun a b hab ↦
              Subtype.ext (Subtype.ext (congrArg (fun u : ↥S ↦ u.1.1) hab)) }
        let w_child : ∀ i : Fin C.t, ↥(S_child i) → ℝ := fun i x ↦ w (emb i x)
        have hrec_ex : ∀ i : Fin C.t, ∃ G_i : SimpleGraph ↥(S_child i),
            IsVFTSWP G_i (fun a b ↦ geodesicDist (C.child i).region a.1 b.1)
              (w_child i) k (Real.sqrt 10 + ε) ∧
            ∀ [Fintype G_i.edgeSet],
              (G_i.edgeFinset.card : ℝ) ≤
                ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) *
                  (2 * (Nat.log 2 (S_child i).card : ℝ) + 1) * depthBound (S_child i).card :=
          fun i ↦ ih (S_child i).card (hS_card_lt i) (C.child i) (S_child i)
            (w_child i) (fun x ↦ hw (emb i x)) rfl
        choose G_child hG_child_vft hG_child_card using hrec_ex
        let G : SimpleGraph ↥S :=
          G_chord ⊔ Finset.univ.sup (fun i : Fin C.t ↦ mapGraph (emb i) (G_child i))
        refine ⟨G, ?_, ?_⟩
        · -- Verify `(k, √10 + ε, w)`-VFTSWP for `G`.
          rw [isVFTSWP_iff]
          intro F hF
          refine isWeightedTSpanner_of_upper
            (fun x ↦ geodesicDist_self R.region x.1.1)
            (fun x y ↦ geodesicDist_nonneg R.region x.1.1 y.1.1)
            (fun x y z ↦ geodesicDist_triangle
              (R.intrinsicEDist_ne_top _ _) (R.intrinsicEDist_ne_top _ _))
            (fun x ↦ hw x.1) fun p q hpq ↦ ?_
          rcases C.separates p.1.1 q.1.1 with ⟨i, hp_i, hq_i⟩ | hsep
          · -- Both `p` and `q` lie strictly inside child `C.child i`: lift the child spanner walk!
            have hpT : p.1.1 ∈ T_child i := Finset.mem_filter.mpr ⟨p.1.2, hp_i⟩
            have hqT : q.1.1 ∈ T_child i := Finset.mem_filter.mpr ⟨q.1.2, hq_i⟩
            have hpS_i : (⟨p.1.1.1, hp_i.1⟩ : ↥(C.child i).region) ∈ S_child i :=
              Finset.mem_image.mpr ⟨⟨p.1.1, hpT⟩, Finset.mem_attach _ _, rfl⟩
            have hqS_i : (⟨q.1.1.1, hq_i.1⟩ : ↥(C.child i).region) ∈ S_child i :=
              Finset.mem_image.mpr ⟨⟨q.1.1, hqT⟩, Finset.mem_attach _ _, rfl⟩
            let pi : ↥(S_child i) := ⟨⟨p.1.1.1, hp_i.1⟩, hpS_i⟩
            let qi : ↥(S_child i) := ⟨⟨q.1.1.1, hq_i.1⟩, hqS_i⟩
            have hpi_emb : emb i pi = p.1 := Subtype.ext (Subtype.ext rfl)
            have hqi_emb : emb i qi = q.1 := Subtype.ext (Subtype.ext rfl)
            let Fi : Finset ↥(S_child i) := Finset.univ.filter fun x ↦ emb i x ∈ F
            have hFi_card : Fi.card ≤ k := by
              have hsub : Fi.image (emb i) ⊆ F := by
                intro y hy
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
                exact (Finset.mem_filter.mp hx).2
              calc Fi.card = (Fi.image (emb i)).card :=
                    (Finset.card_image_of_injective Fi (emb i).injective).symm
                _ ≤ F.card := Finset.card_le_card hsub
                _ ≤ k := hF
            have hpi_notF : pi ∉ (Fi : Set ↥(S_child i)) := by
              simp only [Fi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hpi_emb]
              exact p.2
            have hqi_notF : qi ∉ (Fi : Set ↥(S_child i)) := by
              simp only [Fi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hqi_emb]
              exact q.2
            let pi' : ↥(Fi : Set ↥(S_child i))ᶜ := ⟨pi, hpi_notF⟩
            let qi' : ↥(Fi : Set ↥(S_child i))ᶜ := ⟨qi, hqi_notF⟩
            obtain ⟨hreach_i, _, hdist_i⟩ :=
              isWeightedTSpanner_iff.mp (isVFTSWP_iff.mp (hG_child_vft i) Fi hFi_card) pi' qi'
            have hemb_notF : ∀ x : ↥(Fi : Set ↥(S_child i))ᶜ, emb i x.1 ∉ (F : Set ↥S) := by
              intro x hx
              exact x.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
            let hom : ((G_child i).induce (Fi : Set ↥(S_child i))ᶜ) →g
                (G.induce (F : Set ↥S)ᶜ) :=
              { toFun := fun x ↦ ⟨emb i x.1, hemb_notF x⟩
                map_rel' := fun {a b} hab ↦ by
                  have hle : mapGraph (emb i) (G_child i) ≤ G :=
                    (Finset.le_sup (f := fun j ↦ mapGraph (emb j) (G_child j))
                      (Finset.mem_univ i)).trans le_sup_right
                  exact hle ⟨a.1, b.1, hab, rfl, rfl⟩ }
            have hhom_p : hom pi' = p := Subtype.ext hpi_emb
            have hhom_q : hom qi' = q := Subtype.ext hqi_emb
            have hew_eq : ∀ x y : ↥(Fi : Set ↥(S_child i))ᶜ,
                weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                  (fun a ↦ w a.1) (hom x) (hom y) =
                weightedPointDist
                  (fun a b : ↥(Fi : Set ↥(S_child i))ᶜ ↦
                    geodesicDist (C.child i).region a.1.1 b.1.1)
                  (fun a ↦ w_child i a.1) x y := by
              intro x y
              by_cases hxy : x = y
              · subst hxy; simp
              · have hne : hom x ≠ hom y := fun h ↦
                  hxy (Subtype.ext ((emb i).injective (congrArg Subtype.val h)))
                rw [weightedPointDist_of_ne hne, weightedPointDist_of_ne hxy]
                have hd := C.child_geodesicDist i x.1.1 y.1.1
                change w (emb i x.1) + geodesicDist R.region (emb i x.1).1 (emb i y.1).1 +
                  w (emb i y.1) =
                  w (emb i x.1) + geodesicDist (C.child i).region x.1.1 y.1.1 + w (emb i y.1)
                rw [hd]; rfl
            have hwalk_wt : ∀ {u v : ↥(Fi : Set ↥(S_child i))ᶜ}
                (γ : ((G_child i).induce (Fi : Set ↥(S_child i))ᶜ).Walk u v),
                walkWeight
                  (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                    (fun a ↦ w a.1)) (γ.map hom) =
                walkWeight
                  (weightedPointDist
                    (fun a b : ↥(Fi : Set ↥(S_child i))ᶜ ↦
                      geodesicDist (C.child i).region a.1.1 b.1.1)
                    (fun a ↦ w_child i a.1)) γ := by
              intro u v γ
              induction γ with
              | nil => simp [SimpleGraph.Walk.map_nil]
              | @cons x y z hxy rest ih' =>
                simp only [SimpleGraph.Walk.map_cons, walkWeight_cons, hew_eq, ih']
            obtain ⟨γ₀⟩ := hreach_i
            refine ⟨by rw [← hhom_p, ← hhom_q]; exact ⟨γ₀.map hom⟩, ?_⟩
            have hle_dist :
                graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
                  (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                    (fun a ↦ w a.1)) p q ≤
                graphWeightedDist ((G_child i).induce (Fi : Set ↥(S_child i))ᶜ)
                  (weightedPointDist
                    (fun a b : ↥(Fi : Set ↥(S_child i))ᶜ ↦
                      geodesicDist (C.child i).region a.1.1 b.1.1)
                    (fun a ↦ w_child i a.1)) pi' qi' := by
              refine le_graphWeightedDist ⟨γ₀⟩ fun γ ↦ ?_
              rw [← hwalk_wt γ, ← hhom_p, ← hhom_q]
              exact graphWeightedDist_le_walkWeight
                (fun _ _ _ ↦ weightedPointDist_nonneg
                  (fun (a b : ↥(F : Set ↥S)ᶜ) ↦ geodesicDist_nonneg _ a.1.1 b.1.1)
                  (fun (a : ↥(F : Set ↥S)ᶜ) ↦ hw a.1) _ _)
                (γ.map hom)
            have hdw_eq :
                weightedPointDist
                  (fun a b : ↥(Fi : Set ↥(S_child i))ᶜ ↦
                    geodesicDist (C.child i).region a.1.1 b.1.1)
                  (fun a ↦ w_child i a.1) pi' qi' =
                weightedPointDist
                  (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                  (fun a ↦ w a.1) p q := by
              rw [← hew_eq pi' qi', hhom_p, hhom_q]
            exact hle_dist.trans (hdw_eq ▸ hdist_i)
          · -- Every curve from `p` to `q` in `R.region` hits `ℓ`: apply `chord_sspd_stretch`!
            obtain ⟨γ, hγ0, hγ1, hγ_cont, hγ_spd, _⟩ := R.exists_geodesicCurve p.1.1 q.1.1
            obtain ⟨s, hs, hγs⟩ := hsep γ hγ_cont hγ0 hγ1
            have hr_geo : geodesicDist R.region p.1.1 (γ s) +
                geodesicDist R.region (γ s) q.1.1 = geodesicDist R.region p.1.1 q.1.1 := by
              have h1 := hγ_spd 0 (Set.left_mem_Icc.mpr zero_le_one) s hs
              have h2 := hγ_spd s hs 1 (Set.right_mem_Icc.mpr zero_le_one)
              rw [hγ0, sub_zero, abs_of_nonneg hs.1] at h1
              rw [hγ1, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h2
              linarith
            obtain ⟨hreach_c, hdist_c⟩ :=
              R.chord_sspd_stretch C.τ C.hxℓ S w hw k hε proj hproj hSSPD hF p q hpq hγs hr_geo
            have hle_G : G_chord.induce (F : Set ↥S)ᶜ ≤ G.induce (F : Set ↥S)ᶜ :=
              fun _ _ h ↦ (le_sup_left : G_chord ≤ G) h
            obtain ⟨γc⟩ := hreach_c
            refine ⟨⟨γc.mapLe hle_G⟩, ?_⟩
            have hanti :
                graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
                  (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                    (fun a ↦ w a.1)) p q ≤
                graphWeightedDist (G_chord.induce (F : Set ↥S)ᶜ)
                  (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                    (fun a ↦ w a.1)) p q := by
              refine le_graphWeightedDist ⟨γc⟩ fun γ' ↦ ?_
              rw [← walkWeight_mapLe hle_G]
              exact graphWeightedDist_le_walkWeight
                (fun _ _ _ ↦ weightedPointDist_nonneg
                  (fun (a b : ↥(F : Set ↥S)ᶜ) ↦ geodesicDist_nonneg _ a.1.1 b.1.1)
                  (fun (a : ↥(F : Set ↥S)ᶜ) ↦ hw a.1) _ _)
                (γ'.mapLe hle_G)
            have hdw_eq :
                weightedPointDist (fun a b : ↥S ↦ geodesicDist R.region a.1 b.1) w p.1 q.1 =
                weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ geodesicDist R.region a.1.1 b.1.1)
                  (fun a ↦ w a.1) p q := by
              have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
              rw [weightedPointDist_of_ne hpq', weightedPointDist_of_ne hpq]
            exact (hanti.trans hdist_c).trans_eq (by rw [hdw_eq])
        · -- Verify telescopic edge count bound!
          intro _
          let _ : Fintype G_chord.edgeSet := Fintype.ofFinite _
          let _ : Fintype
              (Finset.univ.sup (fun i : Fin C.t ↦ mapGraph (emb i) (G_child i))).edgeSet :=
            Fintype.ofFinite _
          let _ : ∀ i : Fin C.t, Fintype (mapGraph (emb i) (G_child i)).edgeSet :=
            fun _ ↦ Fintype.ofFinite _
          let _ : ∀ i : Fin C.t, Fintype (G_child i).edgeSet := fun _ ↦ Fintype.ofFinite _
          have hcard1 : G.edgeFinset.card ≤ G_chord.edgeFinset.card +
              ∑ i : Fin C.t, (G_child i).edgeFinset.card := by
            have h1 := card_edgeFinset_sup_le G_chord
              (Finset.univ.sup (fun i : Fin C.t ↦ mapGraph (emb i) (G_child i)))
            have h2 := card_edgeFinset_finsetSup_le Finset.univ
              (fun i : Fin C.t ↦ mapGraph (emb i) (G_child i))
            have h3 : ∑ i : Fin C.t, (mapGraph (emb i) (G_child i)).edgeFinset.card ≤
                ∑ i : Fin C.t, (G_child i).edgeFinset.card :=
              Finset.sum_le_sum fun i _ ↦ card_edgeFinset_mapGraph_le (emb i) (G_child i)
            exact h1.trans (Nat.add_le_add_left (h2.trans h3) _)
          have hcard1_r : (G.edgeFinset.card : ℝ) ≤ (G_chord.edgeFinset.card : ℝ) +
              ∑ i : Fin C.t, ((G_child i).edgeFinset.card : ℝ) := by
            exact_mod_cast hcard1
          have hchild_each : ∀ i : Fin C.t, ((G_child i).edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) *
                (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := by
            intro i
            have hi := hG_child_card i
            by_cases h0 : (S_child i).card = 0
            · rw [h0, Nat.cast_zero] at hi ⊢
              simp only [mul_zero, zero_mul] at hi ⊢
              exact hi
            · have hm1 : 1 ≤ (S_child i).card := Nat.one_le_iff_ne_zero.mpr h0
              have hlog_le : (Nat.log 2 (S_child i).card : ℝ) ≤ (Nat.log 2 S.card : ℝ) := by
                exact_mod_cast Nat.log_mono_right ((hS_card_le i).trans (by omega))
              have hdb_le : depthBound (S_child i).card ≤ depthBound S.card - 1 := by
                linarith [depthBound_add_one_le hm1 (hS_card_le i)]
              have hdb_i_nn : 0 ≤ depthBound (S_child i).card := depthBound_nonneg _
              have hdb_sub_nn : 0 ≤ depthBound S.card - 1 := by
                linarith [one_le_depthBound (by omega : 1 ≤ S.card)]
              have hW_nn : 0 ≤ 2 * (Nat.log 2 (S_child i).card : ℝ) + 1 := by positivity
              have hW_le : 2 * (Nat.log 2 (S_child i).card : ℝ) + 1 ≤
                  2 * (Nat.log 2 S.card : ℝ) + 1 := by linarith
              have hbase_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) := by positivity
              calc ((G_child i).edgeFinset.card : ℝ)
                  ≤ ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) *
                      (2 * (Nat.log 2 (S_child i).card : ℝ) + 1) * depthBound (S_child i).card := hi
                _ ≤ ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) *
                      (2 * (Nat.log 2 S.card : ℝ) + 1) * depthBound (S_child i).card := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hW_le hbase_nn) hdb_i_nn
                _ ≤ ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) *
                      (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := by
                    exact mul_le_mul_of_nonneg_left hdb_le (by positivity)
          have hsum_child : ∑ i : Fin C.t, ((G_child i).edgeFinset.card : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) *
                (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := by
            have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hchild_each i
            have hfactor :
                ∑ i : Fin C.t, ((k + 1 : ℕ) : ℝ) * M * ((S_child i).card : ℝ) *
                  (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) =
                ((k + 1 : ℕ) : ℝ) * M * (∑ i : Fin C.t, ((S_child i).card : ℝ)) *
                  (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            have hsum_r : ∑ i : Fin C.t, ((S_child i).card : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast hsum_card
            have hdb_sub_nn : 0 ≤ depthBound S.card - 1 := by
              linarith [one_le_depthBound (by omega : 1 ≤ S.card)]
            calc ∑ i : Fin C.t, ((G_child i).edgeFinset.card : ℝ)
                ≤ ((k + 1 : ℕ) : ℝ) * M * (∑ i : Fin C.t, ((S_child i).card : ℝ)) *
                    (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := hfactor ▸ h1
              _ ≤ ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) *
                    (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := by
                  have hkm : 0 ≤ ((k + 1 : ℕ) : ℝ) * M := by positivity
                  have htail : 0 ≤ (2 * (Nat.log 2 S.card : ℝ) + 1) * (depthBound S.card - 1) := by
                    positivity
                  have hmul1 : ((k + 1 : ℕ) : ℝ) * M * (∑ i : Fin C.t, ((S_child i).card : ℝ)) ≤
                      ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) := mul_le_mul_of_nonneg_left hsum_r hkm
                  nlinarith
          have hch := hG_chord_card
          linarith
  obtain ⟨G, hGvft, hGcard⟩ := hind S.card R S w hw rfl
  refine ⟨G, hGvft, ?_⟩
  intro _
  have h1 := hGcard
  by_cases h0 : S.card = 0
  · rw [h0, Nat.cast_zero] at h1 ⊢
    simp only [mul_zero, zero_mul] at h1 ⊢
    exact h1
  · have hn1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hM_le : M ≤ 200 / ε := sspdConst_le hε hε1
    have hW_le := natLog2_mul_two_add_one_le S.card hn1
    have hD_le := depthBound_le_three_mul_log_add_one S.card hn1
    have hlog_nn : 0 ≤ Real.log (S.card : ℝ) + 1 := by
      have : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      linarith
    have hW_nn : 0 ≤ 2 * (Nat.log 2 S.card : ℝ) + 1 := by positivity
    have hD_nn : 0 ≤ depthBound S.card := depthBound_nonneg S.card
    have hstep1 :
        ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) * (2 * (Nat.log 2 S.card : ℝ) + 1) *
          depthBound S.card ≤
        ((k + 1 : ℕ) : ℝ) * (200 / ε) * (S.card : ℝ) *
          (3 * (Real.log (S.card : ℝ) + 1)) * (3 * (Real.log (S.card : ℝ) + 1)) := by
      have ha : ((k + 1 : ℕ) : ℝ) * M * (S.card : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (200 / ε) * (S.card : ℝ) := by
        have hkn : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
        have hsn : 0 ≤ (S.card : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hkn) hsn
      have hb : (2 * (Nat.log 2 S.card : ℝ) + 1) * depthBound S.card ≤
          (3 * (Real.log (S.card : ℝ) + 1)) * (3 * (Real.log (S.card : ℝ) + 1)) :=
        mul_le_mul hW_le hD_le hD_nn (by positivity)
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      linarith
    have hEq :
        ((k + 1 : ℕ) : ℝ) * (200 / ε) * (S.card : ℝ) *
          (3 * (Real.log (S.card : ℝ) + 1)) * (3 * (Real.log (S.card : ℝ) + 1)) =
        1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
      ring
    exact h1.trans (hstep1.trans_eq hEq)

end RecursiveSpanner

/-! ### 4. Theorem 1 (`thm:simppoly`): Simple Polygon VFTSWP & Concrete Witness -/

section Theorem1

private lemma toPolygonalDomain_mapIso_eq (Q : SimplePolygonDomain)
    (e : ℂ ≃ᵃ[ℝ] ℂ) (he : Isometry e) :
    (Q.mapIso e he).toPolygonalDomain = Q.toPolygonalDomain.mapIso e he := by
  have hout : (Q.mapIso e he).toPolygonalDomain.outer =
      (Q.toPolygonalDomain.mapIso e he).outer := by
    rw [SimplePolygonDomain.toPolygonalDomain_outer, PolygonalDomain.mapIso_outer,
      SimplePolygonDomain.toPolygonalDomain_outer]
  have hnum : (Q.mapIso e he).toPolygonalDomain.numHoles =
      (Q.toPolygonalDomain.mapIso e he).numHoles := by
    rw [SimplePolygonDomain.toPolygonalDomain_numHoles, PolygonalDomain.mapIso_numHoles,
      SimplePolygonDomain.toPolygonalDomain_numHoles]
  generalize h1 : (Q.mapIso e he).toPolygonalDomain = P₁ at hout hnum
  generalize h2 : Q.toPolygonalDomain.mapIso e he = P₂ at hout hnum
  cases P₁ with
  | mk outer₁ n₁ holes₁ _ _ =>
    cases P₂ with
    | mk outer₂ n₂ holes₂ _ _ =>
      dsimp only at hout hnum
      subst hout hnum
      have h0 : n₁ = 0 := by
        have := congrArg PolygonalDomain.numHoles h1
        simpa [SimplePolygonDomain.toPolygonalDomain_numHoles] using this.symm
      subst h0
      have hh : holes₁ = holes₂ := funext fun i ↦ Fin.elim0 i
      subst hh
      rfl

/-- **Theorem 1 (`thm:simppoly`, `main.tex` lines 419–430)**: for any simple polygon `Q`, finite
point set `S ⊆ Q.region`, nonnegative weight function `w : ↥S → ℝ`, fault tolerance `k : ℕ`, and
`0 < ε ≤ 1`, there exists a geodesic `(k, √10 + ε, w)`-VFTSWP on `↥S` with at most
`1800 * (1 / ε) * (k + 1) * S.card * (Real.log S.card + 1) ^ 2` edges. -/
theorem simplePolygon_vftswp (Q : SimplePolygonDomain) (S : Finset ↥Q.region)
    (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ Q.geodesicDist a.1 b.1) w k (Real.sqrt 10 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          1800 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨u, hu, hgen⟩ := Q.toPolygonalDomain.exists_generic_rotation
  let e := rotAffEquiv u hu
  let he := isometry_rotAffEquiv u hu
  let Q' := Q.mapIso e he
  have hP'_eq : Q'.toPolygonalDomain = Q.toPolygonalDomain.mapIso e he :=
    toPolygonalDomain_mapIso_eq Q e he
  have hgen' : Q'.toPolygonalDomain.HasGenericVertices := hP'_eq.symm ▸ hgen
  let R : TrapTreeRegion := (Q'.isCleanTreeSubregion_univ hgen').toTrapTreeRegion
  have hR_reg : R.region = Q'.region := Q'.toTrapTreeRegion_region hgen'
  have himg : e '' Q.region = R.region := by
    rw [hR_reg]; exact (Q.mapIso_region e he).symm
  let φ : ↥Q.region ↪ ↥R.region :=
    { toFun := fun p ↦ ⟨e p.1, himg ▸ Set.mem_image_of_mem e p.2⟩
      inj' := fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)) }
  let S' : Finset ↥R.region := S.map φ
  have hS'_card : S'.card = S.card := Finset.card_map φ
  let eS : ↥S ≃ ↥S' :=
    { toFun := fun x ↦ ⟨φ x.1, Finset.mem_map_of_mem φ x.2⟩
      invFun := fun y ↦
        ⟨⟨e.symm y.1.1, by
          have hy := Finset.mem_map.mp y.2
          obtain ⟨a, _, ha⟩ := hy
          have ha' : e a.1 = y.1.1 := congrArg Subtype.val ha
          rw [← ha', e.symm_apply_apply]; exact a.2⟩, by
          obtain ⟨a, haS, ha⟩ := Finset.mem_map.mp y.2
          have ha' : e a.1 = y.1.1 := congrArg Subtype.val ha
          have hval : e.symm y.1.1 = a.1 := by rw [← ha', e.symm_apply_apply]
          have hsub_eq : (⟨e.symm y.1.1, by
            obtain ⟨a', _, ha'2⟩ := Finset.mem_map.mp y.2
            have ha'3 : e a'.1 = y.1.1 := congrArg Subtype.val ha'2
            rw [← ha'3, e.symm_apply_apply]; exact a'.2⟩ : ↥Q.region) = a := Subtype.ext hval
          rwa [hsub_eq]⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (e.symm_apply_apply x.1.1))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (e.apply_symm_apply y.1.1)) }
  let w' : ↥S' → ℝ := fun y ↦ w (eS.symm y)
  have hw' : ∀ y : ↥S', 0 ≤ w' y := fun y ↦ hw (eS.symm y)
  obtain ⟨G', hG'_vft, hG'_card⟩ := R.exists_vftswp S' w' hw' k hε hε1
  have hd_eq : ∀ x y : ↥S, geodesicDist R.region (eS x).1 (eS y).1 = Q.geodesicDist x.1 y.1 :=
    fun x y ↦ by
      rw [SimplePolygonDomain.geodesicDist_eq]
      exact geodesicDist_mapIso e he himg x.1 y.1
  have hw_eq : ∀ x : ↥S, w' (eS x) = w x := fun x ↦ by
    dsimp only [w']; rw [eS.symm_apply_apply]
  have hd_tri : ∀ x y z : ↥S,
      Q.geodesicDist x.1 z.1 ≤ Q.geodesicDist x.1 y.1 + Q.geodesicDist y.1 z.1 := by
    intro x y z
    rw [← hd_eq x z, ← hd_eq x y, ← hd_eq y z]
    exact geodesicDist_triangle (R.intrinsicEDist_ne_top _ _) (R.intrinsicEDist_ne_top _ _)
  obtain ⟨G, hG_vft, hG_le⟩ := exists_vftswp_of_equiv eS
    (fun x ↦ by rw [SimplePolygonDomain.geodesicDist_eq]; exact geodesicDist_self Q.region x.1)
    (fun x y ↦ by
      rw [SimplePolygonDomain.geodesicDist_eq]; exact geodesicDist_nonneg Q.region x.1 y.1)
    hd_tri hw hd_eq hw_eq hG'_vft
  refine ⟨G, hG_vft, ?_⟩
  intro _
  have h1 : (G.edgeFinset.card : ℝ) ≤ (G'.edgeFinset.card : ℝ) := by exact_mod_cast hG_le
  have h2 := hG'_card
  rw [hS'_card] at h2
  exact h1.trans h2

/-- Positive-`k` form of **Theorem 1 (`thm:simppoly`)**: matching `main.tex` line 421 (`k ≥ 1`),
the edge count is at most `3600 * (1 / ε) * k * S.card * (Real.log S.card + 1) ^ 2`. -/
theorem simplePolygon_vftswp_of_pos (Q : SimplePolygonDomain) (S : Finset ↥Q.region)
    (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ Q.geodesicDist a.1 b.1) w k (Real.sqrt 10 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          3600 * (1 / ε) * (k : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  obtain ⟨G, hGvft, hGcard⟩ := simplePolygon_vftswp Q S w hw k hε hε1
  refine ⟨G, hGvft, ?_⟩
  intro _
  refine hGcard.trans ?_
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : k + 1 ≤ 2 * k := by omega
    exact_mod_cast this
  have hnn : 0 ≤ (1 / ε) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by positivity
  nlinarith

/-- Concrete non-degenerate joint witness for Theorem 1 (`simplePolygon_vftswp`): the right
triangle with vertices `0, 1, I` in `ℂ`, four distinct weighted points (`0, 1, I, 1/2`), `k = 1`,
and `ε = 1 / 2`. -/
theorem simplePolygon_vftswp_triangle_witness :
    ∃ (Q : SimplePolygonDomain) (S : Finset ↥Q.region) (w : ↥S → ℝ) (G : SimpleGraph ↥S),
      S.card = 4 ∧
      (∀ x : ↥S, 0 ≤ w x) ∧
      IsVFTSWP G (fun a b ↦ Q.geodesicDist a.1 b.1) w 1 (Real.sqrt 10 + 1 / 2) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          1800 * (1 / (1 / 2 : ℝ)) * ((1 + 1 : ℕ) : ℝ) * (4 : ℝ) * (Real.log 4 + 1) ^ 2 := by
  classical
  let pts : Fin 3 → ℂ := ![0, 1, Complex.I]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let j1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let j2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have hsum : g j1 • (1 : ℂ) + g j2 • Complex.I = 0 := by
      have h0 : ∑ j : {x : Fin 3 // x ≠ 0}, g j • (pts j.1 -ᵥ pts 0) =
          g j1 • (pts 1 -ᵥ pts 0) + g j2 • (pts 2 -ᵥ pts 0) := by
        rw [Finset.sum_eq_add j1 j2 (by decide)]
        · intro x _ hx
          exfalso; rcases x with ⟨⟨v, hv⟩, hne⟩; interval_cases v
          · exact hne rfl
          · exact hx.1 (Subtype.ext rfl)
          · exact hx.2 (Subtype.ext rfl)
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0] at hg
      simpa [pts, vsub_eq_sub] using hg
    have hre : g j1 = 0 := by simpa [Complex.real_smul] using congrArg Complex.re hsum
    have him : g j2 = 0 := by simpa [Complex.real_smul] using congrArg Complex.im hsum
    rcases i with ⟨⟨v, hv⟩, hne⟩
    interval_cases v
    · exact absurd rfl hne
    · exact hre
    · exact him
  let tri : Affine.Triangle ℝ ℂ := ⟨pts, hind⟩
  let Q : SimplePolygonDomain := ⟨tri.toSimplePolygon⟩
  have hmem_bd : ∀ k : Fin 3, pts k ∈ Q.region := fun k ↦ by
    rw [SimplePolygonDomain.region_eq_filledHull]
    apply TauCeti.subset_filledHull
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
    have hto : Q.poly.toPolygon = tri.toPolygon := Affine.Triangle.toSimplePolygon_toPolygon tri
    have hnum : Q.poly.numVertices = 3 := Affine.Triangle.toSimplePolygon_numVertices tri
    have hk' : pts k = Q.poly.toPolygon (k.cast hnum.symm) := by
      rw [hto]; rfl
    rw [hk']
    exact Polygon.apply_mem_boundary ℝ Q.poly.toPolygon _
  have hmid_mem : ((1 / 2 : ℝ) : ℂ) ∈ Q.region := by
    rw [SimplePolygonDomain.region_eq_filledHull]
    apply TauCeti.subset_filledHull
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
    have hto : Q.poly.toPolygon = tri.toPolygon := Affine.Triangle.toSimplePolygon_toPolygon tri
    rw [hto]
    have hseg : ((1 / 2 : ℝ) : ℂ) ∈ Polygon.edgeSet ℝ tri.toPolygon 0 := by
      change ((1 / 2 : ℝ) : ℂ) ∈ affineSegment ℝ (tri.toPolygon 0) (tri.toPolygon (0 + 1))
      rw [affineSegment_eq_segment]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      change (1 / 2 : ℝ) • (0 : ℂ) + (1 / 2 : ℝ) • (1 : ℂ) = ((1 / 2 : ℝ) : ℂ)
      simp [Complex.real_smul]
    exact Set.mem_iUnion.mpr ⟨0, hseg⟩
  let p0 : ↥Q.region := ⟨0, hmem_bd 0⟩
  let p1 : ↥Q.region := ⟨1, hmem_bd 1⟩
  let p2 : ↥Q.region := ⟨Complex.I, hmem_bd 2⟩
  let p3 : ↥Q.region := ⟨((1 / 2 : ℝ) : ℂ), hmid_mem⟩
  let S : Finset ↥Q.region := {p0, p1, p2, p3}
  have hS_card : S.card = 4 := by
    have h01 : p0 ≠ p1 := fun h ↦ by
      have := congrArg (fun z : ↥Q.region ↦ z.1.re) h; norm_num [p0, p1] at this
    have h02 : p0 ≠ p2 := fun h ↦ by
      have := congrArg (fun z : ↥Q.region ↦ z.1.im) h; norm_num [p0, p2] at this
    have h03 : p0 ≠ p3 := fun h ↦ by
      have := congrArg (fun z : ↥Q.region ↦ z.1.re) h; norm_num [p0, p3] at this
    have h12 : p1 ≠ p2 := fun h ↦ by
      have := congrArg (fun z : ↥Q.region ↦ z.1.re) h; norm_num [p1, p2] at this
    have h13 : p1 ≠ p3 := fun h ↦ by
      have := congrArg (fun z : ↥Q.region ↦ z.1.re) h; norm_num [p1, p3] at this
    have h23 : p2 ≠ p3 := fun h ↦ by
      have := congrArg (fun z : ↥Q.region ↦ z.1.re) h; norm_num [p2, p3] at this
    simp [S, h01, h02, h03, h12, h13, h23]
  let w : ↥S → ℝ := fun x ↦ x.1.1.re + x.1.1.im + 1
  have hw : ∀ x : ↥S, 0 ≤ w x := by
    intro x
    have hx := x.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    dsimp only [w]
    rcases hx with h | h | h | h <;> rw [h] <;> norm_num [p0, p1, p2, p3]
  obtain ⟨G, hGvft, hGcard⟩ :=
    simplePolygon_vftswp Q S w hw 1 (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨Q, S, w, G, hS_card, hw, hGvft, ?_⟩
  intro _
  have h1 := hGcard
  rw [hS_card] at h1
  simpa using h1

end Theorem1

end Papers.arxiv_2103_05931
