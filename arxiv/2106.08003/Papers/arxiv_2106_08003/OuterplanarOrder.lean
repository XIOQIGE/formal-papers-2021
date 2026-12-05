module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08003.OuterplanarDrawing

import Mathlib.Tactic.Linarith

/-!
# Outerplanar Two-Queue Layout, Triple-Monotone Triangle Order, and Cyclic Separation

This module builds on `Papers.arxiv_2106_08003.OuterplanarDrawing` to construct the `2`-queue
layout of Section 3.1 (`main.tex:218-223`), the simultaneous triple-monotone triangle order `triLt`
of Alam et al. (2020) used for binding queues `Q_2, Q_3, Q_4` in Section 4.2 (`main.tex:381-397`),
and the cyclic top-vs-side triangle separation used in Section 4.3 (`main.tex:580-587`).

## Main definitions

* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.outerVertexLt`, `outerVertexOrder`:
  strict vertex order (`y` descending, then `x` ascending) and its `ℕ`-valued rank.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.spanGraph`: subgraph of edges of exact
  `y`-span `s`.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.triLt`: strict total order on interior
  triangular faces (middle-vertex `y` descending, then interior horizontal midpoint `x` ascending).
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.triCyclicKey`: counterclockwise cyclic fan
  key of an interior triangle around one of its corners `u`.

## Main results

* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.hasQueueNumberLe_two`: `2`-queue layout
  from span-`1` and span-`2` edges.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.triLt_mono_top_mid_bot`: simultaneous weak
  monotonicity of `topVertex`, `midVertex`, and `botVertex` along `triLt`.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.side_triLt_top`: every side (middle)
  triangle at `u` strictly precedes every top triangle at `u` in `triLt`.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.cyclic_top_side_separation`: in
  `triCyclicKey u` order, all top triangles at `u` form a contiguous linear interval disjoint from
  all side triangles at `u`.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 1. Two-Queue Layout, Triple-Monotone Triangle Ordering, and Cyclic Separation -/

section QueueAndTriangleOrder

namespace OuterplanarEnvelopeDrawing

/-- Vertex strict linear order of §3.1 (`main.tex:221`): `u ≺ v` iff `y u > y v`, or
`y u = y v ∧ x u < x v`. -/
def outerVertexLt {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (u v : Fin n) : Prop :=
  D.y v < D.y u ∨ (D.y u = D.y v ∧ D.x u < D.x v)

/-- `outerVertexLt` is irreflexive. -/
theorem outerVertexLt_irrefl {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (u : Fin n) : ¬ D.outerVertexLt u u := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `outerVertexLt` is transitive. -/
theorem outerVertexLt_trans {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    {u v w : Fin n} (huv : D.outerVertexLt u v) (hvw : D.outerVertexLt v w) :
    D.outerVertexLt u w := by
  rcases huv with h1 | ⟨e1, h1⟩ <;> rcases hvw with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

/-- `outerVertexLt` is trichotomous. -/
theorem outerVertexLt_trichotomy {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (u v : Fin n) :
    D.outerVertexLt u v ∨ u = v ∨ D.outerVertexLt v u := by
  rcases lt_trichotomy (D.y v) (D.y u) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (D.x u) (D.x v) with hx | hx | hx
    · exact Or.inl (Or.inr ⟨h.symm, hx⟩)
    · exact Or.inr (Or.inl (D.strictMono_x.injective hx))
    · exact Or.inr (Or.inr (Or.inr ⟨h, hx⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- `ℕ`-valued vertex placement realizing `outerVertexLt` by counting predecessors. -/
noncomputable def outerVertexOrder {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (v : Fin n) : ℕ :=
  let _ := Classical.decPred (fun u : Fin n ↦ D.outerVertexLt u v)
  (Finset.univ.filter fun u : Fin n ↦ D.outerVertexLt u v).card

/-- `outerVertexOrder` strictly reflects `outerVertexLt`. -/
theorem outerVertexOrder_lt_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (u v : Fin n) :
    D.outerVertexOrder u < D.outerVertexOrder v ↔ D.outerVertexLt u v := by
  classical
  have hlt_imp : ∀ a b : Fin n, D.outerVertexLt a b →
      D.outerVertexOrder a < D.outerVertexOrder b := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact D.outerVertexLt_trans hw hab
    · have ha_mem : a ∈ Finset.univ.filter (fun w : Fin n ↦ D.outerVertexLt w b) := by
        simp [hab]
      rw [← heq] at ha_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
      exact D.outerVertexLt_irrefl a ha_mem
  constructor
  · intro h
    rcases D.outerVertexLt_trichotomy u v with hlt | rfl | hgt
    · exact hlt
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (hlt_imp v u hgt)).elim
  · exact hlt_imp u v

/-- `outerVertexOrder` is injective. -/
theorem outerVertexOrder_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) : Function.Injective D.outerVertexOrder := by
  intro u v huv
  rcases D.outerVertexLt_trichotomy u v with h | rfl | h
  · exact absurd ((D.outerVertexOrder_lt_iff u v).mpr h) (by omega)
  · rfl
  · exact absurd ((D.outerVertexOrder_lt_iff v u).mpr h) (by omega)

/-- Subgraph of edges of exact `y`-span `s` (`s = 1` or `s = 2`). -/
@[expose] def spanGraph {n : ℕ} (G : SimpleGraph (Fin n)) (D : OuterplanarEnvelopeDrawing G)
    (s : ℤ) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ |D.y u - D.y v| = s
  symm := ⟨fun _ _ ⟨hadj, hs⟩ ↦ ⟨hadj.symm, by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- For `s > 0`, the subgraph of edges of exact `y`-span `s` is a single queue page under
`outerVertexOrder` (nested same-span edges would cross horizontally, contradicting planarity). -/
theorem spanGraph_isQueuePage {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) {s : ℤ} (hs : 0 < s) :
    (spanGraph G D s).IsQueuePage D.outerVertexOrder := by
  intro a b c d hab hcd hac hcd' hdb
  rw [D.outerVertexOrder_lt_iff] at hac hcd' hdb
  have hab' := D.outerVertexLt_trans hac (D.outerVertexLt_trans hcd' hdb)
  have hya_b : D.y a = D.y b + s := by
    have h1 := hab.2
    rcases hab' with h | ⟨heq, _⟩
    · rw [abs_of_pos (sub_pos.mpr h)] at h1; omega
    · rw [heq] at h1; simp at h1; omega
  have hyc_d : D.y c = D.y d + s := by
    have h1 := hcd.2
    rcases hcd' with h | ⟨heq, _⟩
    · rw [abs_of_pos (sub_pos.mpr h)] at h1; omega
    · rw [heq] at h1; simp at h1; omega
  have hya_ge_c : D.y c ≤ D.y a := by rcases hac with h | ⟨h, _⟩ <;> omega
  have hyd_ge_b : D.y b ≤ D.y d := by rcases hdb with h | ⟨h, _⟩ <;> omega
  have hy_ac : D.y a = D.y c := by omega
  have hy_bd : D.y b = D.y d := by omega
  have hx_ac : D.x a < D.x c := by
    rcases hac with h | ⟨_, h⟩
    · omega
    · exact h
  have hx_db : D.x d < D.x b := by
    rcases hdb with h | ⟨_, h⟩
    · omega
    · exact h
  have hplan := D.isPlanarDrawing T
  have hne_edges : s(a, b) ≠ s(c, d) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact lt_irrefl _ hx_ac
    · omega
  have hdisj := hplan.disjoint_image_Ioo hab.1 hcd.1 hne_edges
  let denom : ℝ := (D.x c - D.x a) + (D.x b - D.x d)
  have hdenom : 0 < denom := by dsimp [denom]; linarith
  let tVal : ℝ := (D.x c - D.x a) / denom
  have ht0 : 0 < tVal := div_pos (by linarith) hdenom
  have ht1 : tVal < 1 := (div_lt_one hdenom).mpr (by dsimp [denom]; linarith)
  let t : unitInterval := ⟨tVal, ⟨le_of_lt ht0, le_of_lt ht1⟩⟩
  have hmem₁ : _root_.Path.segment ((D.x a : ℂ) + (D.y a : ℂ) * Complex.I)
      ((D.x b : ℂ) + (D.y b : ℂ) * Complex.I) t ∈
      (_root_.Path.segment ((D.x a : ℂ) + (D.y a : ℂ) * Complex.I)
        ((D.x b : ℂ) + (D.y b : ℂ) * Complex.I)) '' Set.Ioo (0 : unitInterval) 1 :=
    ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hseg_eval : ∀ (u v : Fin n),
      ((_root_.Path.segment ((D.x u : ℂ) + (D.y u : ℂ) * Complex.I)
          ((D.x v : ℂ) + (D.y v : ℂ) * Complex.I) t).re =
          (1 - tVal) * D.x u + tVal * D.x v) ∧
      ((_root_.Path.segment ((D.x u : ℂ) + (D.y u : ℂ) * Complex.I)
          ((D.x v : ℂ) + (D.y v : ℂ) * Complex.I) t).im =
          (1 - tVal) * D.y u + tVal * D.y v) := by
    intro u v
    have h1 := _root_.Path.eqOn_extend_segment
      ((D.x u : ℂ) + (D.y u : ℂ) * Complex.I) ((D.x v : ℂ) + (D.y v : ℂ) * Complex.I) t.2
    simp only [_root_.Path.extend_apply, t.2, AffineMap.lineMap_apply_module] at h1
    rw [h1]
    simp [t]
  have heq_seg : _root_.Path.segment ((D.x a : ℂ) + (D.y a : ℂ) * Complex.I)
      ((D.x b : ℂ) + (D.y b : ℂ) * Complex.I) t =
      _root_.Path.segment ((D.x c : ℂ) + (D.y c : ℂ) * Complex.I)
        ((D.x d : ℂ) + (D.y d : ℂ) * Complex.I) t := by
    apply Complex.ext
    · rw [(hseg_eval a b).1, (hseg_eval c d).1]
      dsimp only [tVal, denom]
      field_simp [ne_of_gt hdenom]; ring
    · rw [(hseg_eval a b).2, (hseg_eval c d).2, hy_ac, hy_bd]
  exact Set.disjoint_left.mp hdisj hmem₁ ⟨t, ⟨ht0, ht1⟩, heq_seg.symm⟩

/-- Every `TriangulatedPolygon n G` with an `OuterplanarEnvelopeDrawing D` admits a `2`-queue
layout using `outerVertexOrder D` and the span-`1` / span-`2` edge partition. -/
theorem hasQueueNumberLe_two {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) :
    G.HasQueueNumberLe 2 := by
  refine ⟨D.outerVertexOrder, D.outerVertexOrder_injective,
    ![spanGraph G D 1, spanGraph G D 2], ?_, ?_⟩
  · intro i; fin_cases i
    · exact D.spanGraph_isQueuePage T (by norm_num)
    · exact D.spanGraph_isQueuePage T (by norm_num)
  · intro u v huv
    rcases D.edge_span huv with h1 | h2
    · exact iSup_adj.mpr ⟨0, huv, h1⟩
    · exact iSup_adj.mpr ⟨1, huv, h2⟩

/-- Middle height `Y(t) = y(midVertex t)` of an interior triangle `t`. -/
def triMidY {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : ℤ :=
  D.y (D.midVertex t)

/-- Interior horizontal reference `x`-coordinate `(x(midVertex t) + span2MidX t) / 2` of `t` on
the horizontal line `y = triMidY t`. -/
noncomputable def triMidX {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : ℝ :=
  (D.x (D.midVertex t) + D.span2MidX t) / 2

/-- The reference point `(triMidX t, triMidY t)` lies strictly inside `openTri D t`. -/
theorem triMidPt_mem_openTri {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (t : InnerTriangle G) :
    (D.triMidX t, (D.triMidY t : ℝ)) ∈ D.openTri t := by
  have h := (D.horizontal_slice_mem_openTri t).2 (1 / 2) (by norm_num) (by norm_num)
  convert h using 1
  apply Prod.ext
  · dsimp [triMidX]; ring
  · rfl

/-- Canonical Alam et al. (2020) strict total order on interior triangles: decreasing `triMidY`,
then increasing `triMidX`. -/
def triLt {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t₁ t₂ : InnerTriangle G) : Prop :=
  D.triMidY t₂ < D.triMidY t₁ ∨ (D.triMidY t₁ = D.triMidY t₂ ∧ D.triMidX t₁ < D.triMidX t₂)

/-- `triLt` is irreflexive. -/
theorem triLt_irrefl {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : ¬ D.triLt t t := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `triLt` is transitive. -/
theorem triLt_trans {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    {t₁ t₂ t₃ : InnerTriangle G} (h12 : D.triLt t₁ t₂) (h23 : D.triLt t₂ t₃) :
    D.triLt t₁ t₃ := by
  rcases h12 with h1 | ⟨e1, h1⟩ <;> rcases h23 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

/-- `triLt` is trichotomous on interior triangles. -/
theorem triLt_trichotomy {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) (t₁ t₂ : InnerTriangle G) :
    D.triLt t₁ t₂ ∨ t₁ = t₂ ∨ D.triLt t₂ t₁ := by
  rcases lt_trichotomy (D.triMidY t₂) (D.triMidY t₁) with hy | hy | hy
  · exact Or.inl (Or.inl hy)
  · rcases lt_trichotomy (D.triMidX t₁) (D.triMidX t₂) with hx | hx | hx
    · exact Or.inl (Or.inr ⟨hy.symm, hx⟩)
    · right; left
      by_contra hne
      have hp1 := D.triMidPt_mem_openTri t₁
      have hp2 := D.triMidPt_mem_openTri t₂
      rw [hx, ← hy] at hp1
      exact Set.disjoint_left.mp (D.disjoint_openTri T hne) hp1 hp2
    · exact Or.inr (Or.inr (Or.inr ⟨hy, hx⟩))
  · exact Or.inr (Or.inr (Or.inl hy))

/-- **Simultaneous triple-monotonicity of `triLt`**: whenever `D.triLt t₁ t₂`, all three corner
maps `topVertex`, `midVertex`, and `botVertex` are weakly monotone in `outerVertexOrder D`. -/
theorem triLt_mono_top_mid_bot {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) {t₁ t₂ : InnerTriangle G} (hlt : D.triLt t₁ t₂) :
    D.outerVertexOrder (D.topVertex t₁) ≤ D.outerVertexOrder (D.topVertex t₂) ∧
      D.outerVertexOrder (D.midVertex t₁) ≤ D.outerVertexOrder (D.midVertex t₂) ∧
      D.outerVertexOrder (D.botVertex t₁) ≤ D.outerVertexOrder (D.botVertex t₂) := by
  have hle_of_not_gt : ∀ u v : Fin n, ¬ D.outerVertexLt v u →
      D.outerVertexOrder u ≤ D.outerVertexOrder v := fun u v hnot ↦ by
    by_contra hgt
    exact hnot ((D.outerVertexOrder_lt_iff v u).mp (not_le.mp hgt))
  have ⟨hs₁, htm₁, hmb₁⟩ := D.top_mid_bot_spec t₁
  have ⟨hs₂, htm₂, hmb₂⟩ := D.top_mid_bot_spec t₂
  rcases hlt with hy | ⟨hy, hx⟩
  · refine ⟨hle_of_not_gt _ _ fun h ↦ ?_, hle_of_not_gt _ _ fun h ↦ ?_,
      hle_of_not_gt _ _ fun h ↦ ?_⟩
    · rcases h with h' | ⟨h', _⟩ <;> dsimp [triMidY] at hy <;> omega
    · rcases h with h' | ⟨h', _⟩ <;> dsimp [triMidY] at hy <;> omega
    · rcases h with h' | ⟨h', _⟩ <;> dsimp [triMidY] at hy <;> omega
  · have hne : t₁ ≠ t₂ := fun h ↦ by subst h; exact lt_irrefl _ hx
    have hdisj := D.disjoint_openTri T hne
    have hseg_in : ∀ (t : InnerTriangle G) (c : Fin n),
        c = D.topVertex t ∨ c = D.midVertex t ∨ c = D.botVertex t →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
          ((1 - lam) * D.triMidX t + lam * D.x c,
            (1 - lam) * (D.triMidY t : ℝ) + lam * (D.y c : ℝ)) ∈ D.openTri t := by
      intro t c hc lam hlam0 hlam1
      have ⟨hs, htm, hmb⟩ := D.top_mid_bot_spec t
      have hne_tm : D.topVertex t ≠ D.midVertex t := fun h ↦ by rw [h] at htm; omega
      have hne_mb : D.midVertex t ≠ D.botVertex t := fun h ↦ by rw [h] at hmb; omega
      have hne_tb : D.topVertex t ≠ D.botVertex t := fun h ↦ by rw [h] at htm; omega
      have h1 : (D.y (D.topVertex t) : ℝ) = (D.y (D.midVertex t) : ℝ) + 1 := by exact_mod_cast htm
      have h2 : (D.y (D.botVertex t) : ℝ) = (D.y (D.midVertex t) : ℝ) - 1 := by
        have : D.y (D.botVertex t) = D.y (D.midVertex t) - 1 := by omega
        exact_mod_cast this
      rcases hc with rfl | rfl | rfl
      · have hpt := D.mem_openTri_of_triple t hs hne_tm hne_mb hne_tb
          (s₁ := (1 - lam) / 4 + lam) (s₂ := (1 - lam) / 2) (s₃ := (1 - lam) / 4)
          (by linarith) (by linarith) (by linarith) (by linarith)
        convert hpt using 1; apply Prod.ext
        · dsimp [triMidX]; rw [D.span2MidX_eq]; ring
        · dsimp [triMidY]; rw [h1, h2]; ring
      · have hpt := D.mem_openTri_of_triple t hs hne_tm hne_mb hne_tb
          (s₁ := (1 - lam) / 4) (s₂ := (1 - lam) / 2 + lam) (s₃ := (1 - lam) / 4)
          (by linarith) (by linarith) (by linarith) (by linarith)
        convert hpt using 1; apply Prod.ext
        · dsimp [triMidX]; rw [D.span2MidX_eq]; ring
        · dsimp [triMidY]; rw [h1, h2]; ring
      · have hpt := D.mem_openTri_of_triple t hs hne_tm hne_mb hne_tb
          (s₁ := (1 - lam) / 4) (s₂ := (1 - lam) / 2) (s₃ := (1 - lam) / 4 + lam)
          (by linarith) (by linarith) (by linarith) (by linarith)
        convert hpt using 1; apply Prod.ext
        · dsimp [triMidX]; rw [D.span2MidX_eq]; ring
        · dsimp [triMidY]; rw [h1, h2]; ring
    have hno_cross : ∀ (c₁ c₂ : Fin n),
        (c₁ = D.topVertex t₁ ∨ c₁ = D.midVertex t₁ ∨ c₁ = D.botVertex t₁) →
        (c₂ = D.topVertex t₂ ∨ c₂ = D.midVertex t₂ ∨ c₂ = D.botVertex t₂) →
        D.y c₁ = D.y c₂ → D.x c₂ < D.x c₁ → False := by
      intro c₁ c₂ hc₁ hc₂ hyc hxc
      let denom : ℝ := (D.triMidX t₂ - D.triMidX t₁) + (D.x c₁ - D.x c₂)
      have hdenom : 0 < denom := by dsimp [denom]; linarith
      let lam : ℝ := (D.triMidX t₂ - D.triMidX t₁) / denom
      have hlam0 : 0 < lam := div_pos (by linarith) hdenom
      have hlam1 : lam < 1 := (div_lt_one hdenom).mpr (by dsimp [denom]; linarith)
      have hp1 := hseg_in t₁ c₁ hc₁ lam hlam0 hlam1
      have hp2 := hseg_in t₂ c₂ hc₂ lam hlam0 hlam1
      have heq_p :
          ((1 - lam) * D.triMidX t₁ + lam * D.x c₁,
            (1 - lam) * (D.triMidY t₁ : ℝ) + lam * (D.y c₁ : ℝ)) =
          ((1 - lam) * D.triMidX t₂ + lam * D.x c₂,
            (1 - lam) * (D.triMidY t₂ : ℝ) + lam * (D.y c₂ : ℝ)) := by
        apply Prod.ext
        · dsimp only [lam, denom]; field_simp [ne_of_gt hdenom]; ring
        · rw [hy, hyc]
      exact Set.disjoint_left.mp hdisj hp1 (heq_p ▸ hp2)
    refine ⟨hle_of_not_gt _ _ fun h ↦ ?_, hle_of_not_gt _ _ fun h ↦ ?_,
      hle_of_not_gt _ _ fun h ↦ ?_⟩
    · have hy_eq : D.y (D.topVertex t₁) = D.y (D.topVertex t₂) := by dsimp [triMidY] at hy; omega
      rcases h with hlt' | ⟨_, hxc⟩
      · omega
      · exact hno_cross _ _ (Or.inl rfl) (Or.inl rfl) hy_eq hxc
    · have hy_eq : D.y (D.midVertex t₁) = D.y (D.midVertex t₂) := hy
      rcases h with hlt' | ⟨_, hxc⟩
      · omega
      · exact hno_cross _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hy_eq hxc
    · have hy_eq : D.y (D.botVertex t₁) = D.y (D.botVertex t₂) := by dsimp [triMidY] at hy; omega
      rcases h with hlt' | ⟨_, hxc⟩
      · omega
      · exact hno_cross _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) hy_eq hxc

/-- Every side (middle-vertex) triangle at `u` strictly precedes every top-vertex triangle at `u`
in `triLt` (since `triMidY t_s = y u > y u - 1 = triMidY t_t`). -/
theorem side_triLt_top {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    {u : Fin n} {t_s t_t : InnerTriangle G}
    (hs : D.midVertex t_s = u) (ht : D.topVertex t_t = u) :
    D.triLt t_s t_t := by
  left
  have ⟨_, htm, _⟩ := D.top_mid_bot_spec t_t
  dsimp [triMidY]
  rw [hs, ← ht]
  omega

/-- The **fan key** of an interior triangle `t` incident to `u`: the counterclockwise cyclic
distance from `u` to the first of the other two vertices of `t` in the outer cycle `0, …, n - 1`. -/
@[expose]
def triCyclicKey {n : ℕ} {G : SimpleGraph (Fin n)} (u : Fin n) (t : InnerTriangle G) : ℕ :=
  if t.a = u then t.b.val - u.val
  else if t.b = u then t.c.val - u.val
  else n + t.a.val - u.val

/-- Cyclic key when `u = t.a`. -/
theorem triCyclicKey_of_a {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} {t : InnerTriangle G}
    (h : t.a = u) : triCyclicKey u t = t.b.val - u.val := by
  simp [triCyclicKey, h]

/-- Cyclic key when `u = t.b`. -/
theorem triCyclicKey_of_b {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} {t : InnerTriangle G}
    (ha : t.a ≠ u) (hb : t.b = u) : triCyclicKey u t = t.c.val - u.val := by
  simp [triCyclicKey, ha, hb]

/-- Cyclic key when `u = t.c` (distinct from `t.a` and `t.b`). -/
theorem triCyclicKey_of_c {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} {t : InnerTriangle G}
    (ha : t.a ≠ u) (hb : t.b ≠ u) : triCyclicKey u t = n + t.a.val - u.val := by
  simp [triCyclicKey, ha, hb]

/-- **Two-interval cyclic separation around `u` in `OuterplanarEnvelopeDrawing`**:
in the combinatorial outerplanar cyclic order around `u` (`triCyclicKey u`), all top triangles at
`u` lie in a contiguous linear interval disjoint from all side triangles at `u`. -/
theorem cyclic_top_side_separation {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) (u : Fin n) :
    ∃ (isLower : InnerTriangle G → Prop),
      (∀ t : InnerTriangle G, D.topVertex t = u → isLower t) ∧
      (∀ t : InnerTriangle G, D.midVertex t = u → ¬ isLower t) ∧
      (∀ t₁ t₂ t₃ : InnerTriangle G,
        (t₁.a = u ∨ t₁.b = u ∨ t₁.c = u) →
        (t₂.a = u ∨ t₂.b = u ∨ t₂.c = u) →
        (t₃.a = u ∨ t₃.b = u ∨ t₃.c = u) →
        triCyclicKey u t₁ < triCyclicKey u t₂ →
        triCyclicKey u t₂ < triCyclicKey u t₃ →
        isLower t₁ → isLower t₃ → isLower t₂) := by
  refine ⟨fun t ↦ D.topVertex t = u, fun _ h ↦ h, fun t hm ht ↦ ?_, ?_⟩
  · have ⟨_, h1, _⟩ := D.top_mid_bot_spec t; rw [ht, hm] at h1; omega
  · intro t₁ t₂ t₃ hu₁ hu₂ hu₃ h12 h23 htop₁ htop₃
    let w := D.botVertex t₁
    have hadj₁ : G.Adj u w := htop₁ ▸ (D.top_mid_bot_adj t₁).2.2
    have hy₁ : D.y w = D.y u - 2 := by
      have ⟨_, h1, h2⟩ := D.top_mid_bot_spec t₁
      rw [htop₁] at h1
      dsimp only [w]; omega
    have hw₃ : D.botVertex t₃ = w := by
      have hadj₃ : G.Adj u (D.botVertex t₃) := htop₃ ▸ (D.top_mid_bot_adj t₃).2.2
      have hy₃ : D.y (D.botVertex t₃) = D.y u - 2 := by
        have ⟨_, h1, h2⟩ := D.top_mid_bot_spec t₃; rw [htop₃] at h1; omega
      exact D.down_span2_unique T u hadj₃ hy₃ hadj₁ hy₁
    have hkey_mem : ∀ t : InnerTriangle G, (t.a = u ∨ t.b = u ∨ t.c = u) →
        ∃ p q : Fin n, p ≠ u ∧ q ≠ u ∧ p ≠ q ∧ G.Adj p q ∧ G.Adj u p ∧ G.Adj u q ∧
          ({t.a, t.b, t.c} : Set (Fin n)) = {u, p, q} ∧
          ((t.a = u ∧ p = t.b ∧ q = t.c ∧ triCyclicKey u t = p.val - u.val) ∨
           (t.b = u ∧ p = t.c ∧ q = t.a ∧ triCyclicKey u t = p.val - u.val) ∨
           (t.c = u ∧ p = t.a ∧ q = t.b ∧ triCyclicKey u t = n + p.val - u.val)) := by
      intro t hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨t.b, t.c, ne_of_gt t.hab, ne_of_gt (lt_trans t.hab t.hbc), ne_of_lt t.hbc,
          t.adj_bc, t.adj_ab, t.adj_ac, rfl, Or.inl ⟨rfl, rfl, rfl, by simp [triCyclicKey]⟩⟩
      · have hne_ab : t.a ≠ t.b := ne_of_lt t.hab
        exact ⟨t.c, t.a, ne_of_gt t.hbc, hne_ab, ne_of_gt (lt_trans t.hab t.hbc),
          t.adj_ac.symm, t.adj_bc, t.adj_ab.symm, by ext z; simp; tauto,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp [triCyclicKey, hne_ab]⟩)⟩
      · have hne_ac : t.a ≠ t.c := ne_of_lt (lt_trans t.hab t.hbc)
        have hne_bc : t.b ≠ t.c := ne_of_lt t.hbc
        exact ⟨t.a, t.b, hne_ac, hne_bc, ne_of_lt t.hab, t.adj_ab, t.adj_ac.symm, t.adj_bc.symm,
          by ext z; simp; tauto,
          Or.inr (Or.inr ⟨rfl, rfl, rfl, by simp [triCyclicKey, hne_ac, hne_bc]⟩)⟩
    exfalso
    let cycDist : Fin n → ℕ := fun z ↦ if u ≤ z then z.val - u.val else n + z.val - u.val
    have hkey_eq : ∀ t : InnerTriangle G, (t.a = u ∨ t.b = u ∨ t.c = u) →
        ∃ p q : Fin n, ({t.a, t.b, t.c} : Set (Fin n)) = {u, p, q} ∧
          G.Adj u p ∧ G.Adj u q ∧ G.Adj p q ∧
          triCyclicKey u t = cycDist p ∧ cycDist p < cycDist q ∧
          ∀ z : Fin n, G.Adj u z → ¬ (cycDist p < cycDist z ∧ cycDist z < cycDist q) := by
      intro t hu
      obtain ⟨p, q, hpu, hqu, hpq, hadj_pq, hadj_up, hadj_uq, hset, hcase⟩ := hkey_mem t hu
      refine ⟨p, q, hset, hadj_up, hadj_uq, hadj_pq, ?_, ?_, ?_⟩
      · rcases hcase with ⟨rfl, rfl, rfl, hk⟩ | ⟨rfl, rfl, rfl, hk⟩ | ⟨rfl, rfl, rfl, hk⟩
        · simp [cycDist, hk, le_of_lt t.hab]
        · simp [cycDist, hk, le_of_lt t.hbc]
        · simp [cycDist, hk, not_le_of_gt (lt_trans t.hab t.hbc)]
      · rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
        · have h1 := t.hab; have h2 := t.hbc
          simp only [cycDist, le_of_lt h1, le_of_lt (lt_trans h1 h2), ↓reduceIte]
          omega
        · have h1 := t.hab; have h2 := t.hbc
          simp only [cycDist, le_of_lt h2, not_le_of_gt h1, ↓reduceIte]
          have : t.c.val < n := t.c.isLt; omega
        · have h1 := t.hab; have h2 := t.hbc
          simp only [cycDist, not_le_of_gt (lt_trans h1 h2), not_le_of_gt h2, ↓reduceIte]
          omega
      · intro z huz ⟨hl, hr⟩
        rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
        · have h1 := t.hab; have h2 := t.hbc
          simp only [cycDist, le_of_lt h1, le_of_lt (lt_trans h1 h2), ↓reduceIte] at hl hr
          split_ifs at hl hr with hzu
          · have : t.a.val ≤ z.val := hzu
            exact T.hasNoncrossing.not_adj_of_lt h1 (Fin.lt_def.mpr (by omega))
              (Fin.lt_def.mpr (by omega)) huz hadj_pq
          · have : t.c.val < n := t.c.isLt; omega
        · have h1 := t.hab; have h2 := t.hbc
          simp only [cycDist, le_of_lt h2, not_le_of_gt h1, ↓reduceIte] at hl hr
          split_ifs at hl hr with hzu
          · have : t.b.val ≤ z.val := hzu
            exact T.hasNoncrossing.not_adj_of_lt h1 h2 (Fin.lt_def.mpr (by omega))
              hadj_pq.symm huz
          · have : z.val < t.b.val := not_le.mp hzu
            exact T.hasNoncrossing.not_adj_of_lt (Fin.lt_def.mpr (by omega)) h1 h2
              huz.symm hadj_pq.symm
        · have h1 := t.hab; have h2 := t.hbc
          simp only [cycDist, not_le_of_gt (lt_trans h1 h2), not_le_of_gt h2, ↓reduceIte] at hl hr
          split_ifs at hl hr with hzu
          · have : t.a.val < t.c.val := lt_trans h1 h2; have : z.val < n := z.isLt; omega
          · have : z.val < t.c.val := not_le.mp hzu
            exact T.hasNoncrossing.not_adj_of_lt (Fin.lt_def.mpr (by omega))
              (Fin.lt_def.mpr (by omega)) h2 hadj_pq huz.symm
    obtain ⟨p₁, q₁, hset₁, _, _, _, hkey₁, hpq₁, hno₁⟩ := hkey_eq t₁ hu₁
    obtain ⟨p₂, _, _, hadj_up₂, _, _, hkey₂, _, _⟩ := hkey_eq t₂ hu₂
    obtain ⟨p₃, q₃, hset₃, _, _, _, hkey₃, hpq₃, hno₃⟩ := hkey_eq t₃ hu₃
    have hw_mem₁ : w ∈ ({u, p₁, q₁} : Set (Fin n)) := by
      have ⟨hs, _, _⟩ := D.top_mid_bot_spec t₁
      rw [← hset₁, ← hs]; simp [w]
    have hw_mem₃ : w ∈ ({u, p₃, q₃} : Set (Fin n)) := by
      have ⟨hs, _, _⟩ := D.top_mid_bot_spec t₃
      rw [← hset₃, ← hs, ← hw₃]; simp
    have hwu : w ≠ u := hadj₁.ne.symm
    have hw1 : w = p₁ ∨ w = q₁ := by simpa [hwu] using hw_mem₁
    have hw3 : w = p₃ ∨ w = q₃ := by simpa [hwu] using hw_mem₃
    rw [hkey₁] at h12; rw [hkey₂] at h12 h23; rw [hkey₃] at h23
    rcases hw1 with hw1 | hw1 <;> rcases hw3 with hw3 | hw3
    · have : p₁ = p₃ := hw1.symm.trans hw3
      rw [this] at h12; omega
    · have : p₁ = q₃ := hw1.symm.trans hw3
      rw [this] at h12; omega
    · have : q₁ = p₃ := hw1.symm.trans hw3
      rw [← this] at h23
      exact hno₁ p₂ hadj_up₂ ⟨h12, h23⟩
    · have : q₁ = q₃ := hw1.symm.trans hw3
      rw [← this] at hpq₃
      exact hno₁ p₂ hadj_up₂ ⟨h12, lt_trans h23 hpq₃⟩

end OuterplanarEnvelopeDrawing

end QueueAndTriangleOrder

end Papers.arxiv_2106_08003
