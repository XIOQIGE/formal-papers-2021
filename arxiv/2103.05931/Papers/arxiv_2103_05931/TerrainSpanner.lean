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

public import Papers.arxiv_2103_05931.TerrainSeparator
public import Papers.arxiv_2103_05931.OneDimVFTSWP
public import Papers.arxiv_2103_05931.DomainSpannerBase
public import Papers.arxiv_2103_05931.SimplePolygonSpanner

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Polygon.Simple

/-!
# Geodesic VFTSWP on Polyhedral Terrains (Algorithms 4–5, Lemmas 4–5, Theorems 5–6)

This module formalizes the terrain spanner algorithms and theorems of Section 4 of Inkulu–Singh
(`arXiv:2103.05931`, `main.tex` lines 682–926) unconditionally under standard Lean axioms (zero
megatheorems):

1. **Lemma 4 (`lem20`, `terrain_geodesic_projection_stretch` & `terrain_algo4_of_oneDim_oracle`)**:
   Algorithm 4 (`VFTSWPTerrain1`) turns any 1D `(k, t)`-VFTSWP oracle on bounding shortest paths
   into a geodesic `(k, 3 * t, w)`-VFTSWP on `T.surface` via recursive balanced sp-separators
   (`terrain_balanced_sp_separator`, Theorem 4).
2. **Theorem 5 (`thm:terr1`, `terrain_vftswp_algo4` & `terrain_vftswp_algo4_of_pos`)**:
   instantiating Lemma 4 with `exists_oneDim_vftswp` at `ε / 3` yields a geodesic
   `(k, 12 + ε, w)`-VFTSWP with at most `2790 * (1 / ε) * (k + 1) * n * (Real.log n + 1)` edges
   (and hence `5580 * (1 / ε^2) * k * n * (Real.log n + 1)` edges for `1 ≤ k`, `0 < ε ≤ 1`).
3. **Lemma 5 & Theorem 6 (`thm:terr2`, `terrain_vftswp_algo5_six`, `terrain_vftswp_algo5`,
   `terrain_vftswp_algo5_of_pos`)**:
   using Algorithm 2 (`includeEdgesUsingSSPD`) with constant separation `s = 8` achieves exact
   stretch `5 + 8/8 = 6 ≤ 6 + ε` and an `ε`-free edge bound
   `8820 * (k + 1) * n * (Real.log n + 1)^2` (`17640 * k * n * (Real.log n + 1)^2` for `1 ≤ k`),
   reconciling Algorithm 5's `8/ε`-SSPD statement (`main.tex:873`) with Theorem 6's `ε`-free
   `O(k n (lg n)^2)` edge bound (`main.tex:833, 922`).
4. **Concrete non-degenerate joint witness (`terrain_vftswp_roof_witness`)**:
   a genuinely non-planar 2-face roof `PolyhedralTerrain` over `Δ(0, 2, 2I)` with `5` distinct
   weighted points, `k = 1`, `ε = 1 / 2`, simultaneously witnessing Theorems 4, 5, and 6.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Recursion Depth, Geodesic Projections, and Unified Separator Recursion -/

section DepthAndRecursion

/-- Real recursion-depth potential `D_T(n) = log(n) / log(9/7) + 1` for `n ≥ 1`, `0` for `n = 0`. -/
private noncomputable def terrainDepthBound (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.log (n : ℝ) / Real.log (9 / 7 : ℝ) + 1

private lemma log_nine_sevenths_ge : (2 / 9 : ℝ) ≤ Real.log (9 / 7 : ℝ) := by
  have h1 : Real.log (7 / 9 : ℝ) ≤ (7 / 9 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (9 / 7 : ℝ) = -Real.log (7 / 9 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  linarith

private lemma log_nine_sevenths_pos : (0 : ℝ) < Real.log (9 / 7 : ℝ) := by
  linarith [log_nine_sevenths_ge]

private lemma terrainDepthBound_nonneg (n : ℕ) : 0 ≤ terrainDepthBound n := by
  unfold terrainDepthBound
  split_ifs with h
  · exact le_rfl
  · have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn
    have hpos := log_nine_sevenths_pos
    positivity

private lemma terrainDepthBound_seven_ninths_le {m n : ℕ} (hm : 1 ≤ m) (hmn : 9 * m ≤ 7 * n) :
    terrainDepthBound m + 1 ≤ terrainDepthBound n := by
  have hn_pos : 1 ≤ n := by omega
  have hm_ne : m ≠ 0 := by omega
  have hn_ne : n ≠ 0 := by omega
  unfold terrainDepthBound
  simp only [hm_ne, hn_ne, ↓reduceIte]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hreal : (9 / 7 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hnat : (9 : ℝ) * (m : ℝ) ≤ (7 : ℝ) * (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hlog_le : Real.log ((9 / 7 : ℝ) * (m : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by norm_num) hm_pos.ne'] at hlog_le
  have hpos := log_nine_sevenths_pos
  have hdiv : (Real.log (9 / 7 : ℝ) + Real.log (m : ℝ)) / Real.log (9 / 7 : ℝ) ≤
      Real.log (n : ℝ) / Real.log (9 / 7 : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hpos.le
  rw [add_div, div_self hpos.ne'] at hdiv
  linarith

private lemma terrainDepthBound_le_five_mul_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    terrainDepthBound n ≤ 5 * (Real.log (n : ℝ) + 1) := by
  unfold terrainDepthBound
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hge := log_nine_sevenths_ge
  have hpos := log_nine_sevenths_pos
  have hdiv : Real.log (n : ℝ) / Real.log (9 / 7 : ℝ) ≤ 5 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Given a constant-speed terrain geodesic `γ` and a finite point set `S : Finset ↥T.surface`,
every `x : ↥S` admits a geodesic projection `proj x ∈ γ.trace` and a 1D isometric coordinate
`coord x : ℝ` satisfying `T.geodesicDist (proj x) (proj y) = |coord x - coord y|`. -/
private lemma exists_geodesic_proj_coord {T : PolyhedralTerrain} (γ : TerrainGeodesic T)
    (S : Finset ↥T.surface) :
    ∃ (proj : ↥S → ↥T.surface) (coord : ↥S → ℝ),
      (∀ x : ↥S, IsGeodesicProjection T.surface γ.trace x.1 (proj x)) ∧
      (∀ x y : ↥S, T.geodesicDist (proj x) (proj y) = |coord x - coord y|) := by
  classical
  let proj : ↥S → ↥T.surface := fun x ↦
    (T.exists_isGeodesicProjection γ.isCompact_trace γ.trace_nonempty x.1).choose
  have hproj : ∀ x : ↥S, IsGeodesicProjection T.surface γ.trace x.1 (proj x) := fun x ↦
    (T.exists_isGeodesicProjection γ.isCompact_trace γ.trace_nonempty x.1).choose_spec
  have hmem : ∀ x : ↥S, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ.curve t = proj x := fun x ↦ by
    have h := (isGeodesicProjection_iff.mp (hproj x)).1
    rwa [γ.trace_eq] at h
  let param : ↥S → ℝ := fun x ↦ (hmem x).choose
  have hparam_icc : ∀ x : ↥S, param x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ (hmem x).choose_spec.1
  have hparam_eq : ∀ x : ↥S, γ.curve (param x) = proj x := fun x ↦ (hmem x).choose_spec.2
  let L : ℝ := T.geodesicDist (γ.curve 0) (γ.curve 1)
  have hL_nn : 0 ≤ L := T.geodesicDist_nonneg _ _
  let coord : ↥S → ℝ := fun x ↦ param x * L
  refine ⟨proj, coord, hproj, fun x y ↦ ?_⟩
  rw [← hparam_eq x, ← hparam_eq y, γ.isGeo (param x) (hparam_icc x) (param y) (hparam_icc y)]
  change |param y - param x| * L = |param x * L - param y * L|
  rw [← sub_mul, abs_mul, abs_of_nonneg hL_nn, abs_sub_comm]

/-- Pushing an induced-subgraph upper bound through `mapGraph emb G_sub ≤ G`. -/
private lemma reachable_and_weightedDist_of_mapGraph_le {T : PolyhedralTerrain}
    {S S_sub : Finset ↥T.surface} {w : ↥S → ℝ} (hw : ∀ x : ↥S, 0 ≤ w x)
    {k : ℕ} {t : ℝ} {G_sub : SimpleGraph ↥S_sub} {G : SimpleGraph ↥S}
    (emb : ↥S_sub ↪ ↥S) (hemb : ∀ x : ↥S_sub, (emb x).1 = x.1)
    (hle : mapGraph emb G_sub ≤ G)
    (hG_sub : IsVFTSWP G_sub (fun a b ↦ T.geodesicDist a.1 b.1) (fun x ↦ w (emb x)) k t)
    {F : Finset ↥S} (hF : F.card ≤ k) {p q : ↥(F : Set ↥S)ᶜ}
    (hp : p.1.1 ∈ S_sub) (hq : q.1.1 ∈ S_sub) :
    (G.induce (F : Set ↥S)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
          (fun a ↦ w a.1)) p q ≤
      t * weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
        (fun a ↦ w a.1) p q := by
  classical
  let pS : ↥S_sub := ⟨p.1.1, hp⟩
  let qS : ↥S_sub := ⟨q.1.1, hq⟩
  have hp_emb : emb pS = p.1 := Subtype.ext (hemb pS)
  have hq_emb : emb qS = q.1 := Subtype.ext (hemb qS)
  let F_sub : Finset ↥S_sub := Finset.univ.filter fun y ↦ emb y ∈ F
  have hF_sub : F_sub.card ≤ k := by
    have hsubF : F_sub.image emb ⊆ F := fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hy).2
    calc F_sub.card = (F_sub.image emb).card :=
          (Finset.card_image_of_injective F_sub emb.injective).symm
      _ ≤ F.card := Finset.card_le_card hsubF
      _ ≤ k := hF
  have hpS_notF : pS ∉ F_sub := fun h ↦ p.2 (hp_emb ▸ (Finset.mem_filter.mp h).2)
  have hqS_notF : qS ∉ F_sub := fun h ↦ q.2 (hq_emb ▸ (Finset.mem_filter.mp h).2)
  obtain ⟨hreach_s, _, hdist_s⟩ :=
    isWeightedTSpanner_iff.mp (isVFTSWP_iff.mp hG_sub F_sub hF_sub) ⟨pS, hpS_notF⟩ ⟨qS, hqS_notF⟩
  let liftV : ↥(F_sub : Set ↥S_sub)ᶜ → ↥(F : Set ↥S)ᶜ :=
    fun y ↦ ⟨emb y.1, fun h ↦ y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  let hom : G_sub.induce (F_sub : Set ↥S_sub)ᶜ →g G.induce (F : Set ↥S)ᶜ :=
    { toFun := liftV
      map_rel' := fun {a b} hab ↦ hle ((mapGraph_adj_iff emb G_sub _ _).mpr
        ⟨a.1, b.1, hab, rfl, rfl⟩) }
  have hlift_p : liftV ⟨pS, hpS_notF⟩ = p := Subtype.ext hp_emb
  have hlift_q : liftV ⟨qS, hqS_notF⟩ = q := Subtype.ext hq_emb
  have hew_eq : ∀ a b : ↥(F_sub : Set ↥S_sub)ᶜ,
      weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w x.1) (liftV a) (liftV b) =
      weightedPointDist (fun x y : ↥(F_sub : Set ↥S_sub)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w (emb x.1)) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · have hne : liftV a ≠ liftV b := fun h ↦
        hab (Subtype.ext (emb.injective (congrArg Subtype.val h)))
      rw [weightedPointDist_of_ne hne, weightedPointDist_of_ne hab]
      change w (emb a.1) + T.geodesicDist (emb a.1).1 (emb b.1).1 + w (emb b.1) =
        w (emb a.1) + T.geodesicDist a.1.1 b.1.1 + w (emb b.1)
      rw [hemb a.1, hemb b.1]
  have hwalk_eq : ∀ {u v : ↥(F_sub : Set ↥S_sub)ᶜ}
      (walk : (G_sub.induce (F_sub : Set ↥S_sub)ᶜ).Walk u v),
      walkWeight (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w x.1)) (walk.map hom) =
      walkWeight (weightedPointDist
        (fun x y : ↥(F_sub : Set ↥S_sub)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w (emb x.1))) walk := by
    intro u v walk
    induction walk with
    | nil => simp
    | @cons x y z hxy rest ih =>
      simp only [SimpleGraph.Walk.map_cons, walkWeight_cons, ih]
      exact congrArg (· + _) (hew_eq x y)
  obtain ⟨walk0⟩ := hreach_s
  have hreach : (G.induce (F : Set ↥S)ᶜ).Reachable p q := by
    rw [← hlift_p, ← hlift_q]; exact ⟨walk0.map hom⟩
  refine ⟨hreach, ?_⟩
  have hdist_le :
      graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
          (fun x ↦ w x.1)) p q ≤
      graphWeightedDist (G_sub.induce (F_sub : Set ↥S_sub)ᶜ)
        (weightedPointDist (fun x y : ↥(F_sub : Set ↥S_sub)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
          (fun x ↦ w (emb x.1))) ⟨pS, hpS_notF⟩ ⟨qS, hqS_notF⟩ := by
    refine le_graphWeightedDist ⟨walk0⟩ fun walk ↦ ?_
    rw [← hwalk_eq walk, ← hlift_p, ← hlift_q]
    exact graphWeightedDist_le_walkWeight
      (fun _ _ _ ↦ weightedPointDist_nonneg
        (fun (a b : ↥(F : Set ↥S)ᶜ) ↦ T.geodesicDist_nonneg a.1.1 b.1.1)
        (fun (a : ↥(F : Set ↥S)ᶜ) ↦ hw a.1) _ _)
      (walk.map hom)
  have hdw_eq := hew_eq ⟨pS, hpS_notF⟩ ⟨qS, hqS_notF⟩
  rw [hlift_p, hlift_q] at hdw_eq
  exact hdist_le.trans (hdw_eq ▸ hdist_s)

/-- Lifting an induced-subgraph upper bound from a subgraph `G_sub ≤ G` on the same vertex set. -/
private lemma reachable_and_weightedDist_of_le {T : PolyhedralTerrain}
    {S : Finset ↥T.surface} {w : ↥S → ℝ} (hw : ∀ x : ↥S, 0 ≤ w x)
    {G_sub G : SimpleGraph ↥S} (hle : G_sub ≤ G) {F : Finset ↥S}
    {p q : ↥(F : Set ↥S)ᶜ}
    (hreach : (G_sub.induce (F : Set ↥S)ᶜ).Reachable p q) :
    (G.induce (F : Set ↥S)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
          (fun a ↦ w a.1)) p q ≤
      graphWeightedDist (G_sub.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
          (fun a ↦ w a.1)) p q := by
  have hind : G_sub.induce (F : Set ↥S)ᶜ ≤ G.induce (F : Set ↥S)ᶜ := fun _ _ h ↦ hle h
  obtain ⟨walk0⟩ := hreach
  refine ⟨⟨walk0.mapLe hind⟩, le_graphWeightedDist ⟨walk0⟩ fun walk ↦ ?_⟩
  rw [← walkWeight_mapLe hind _ walk]
  exact graphWeightedDist_le_walkWeight
    (fun _ _ _ ↦ weightedPointDist_nonneg
      (fun (a b : ↥(F : Set ↥S)ᶜ) ↦ T.geodesicDist_nonneg a.1.1 b.1.1)
      (fun (a : ↥(F : Set ↥S)ᶜ) ↦ hw a.1) _ _)
    (walk.mapLe hind)

/-- **Unified recursive balanced sp-separator spanner construction** (shared by Algorithm 4 and
Algorithm 5): given any single-geodesic separator spanner oracle with stretch `t` and monotone
per-point edge factor `f : ℕ → ℝ` (`0 ≤ f n`), recursive decomposition via Theorem 4
(`terrain_balanced_sp_separator`) constructs a geodesic `(k, t, w)`-VFTSWP on `T.surface` with
at most `15 * f S.card * S.card * (Real.log S.card + 1)` edges. -/
private lemma terrain_recursive_separator_spanner (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    (k : ℕ) {t : ℝ} {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf_mono : Monotone f)
    (hstep : ∀ (S₀ : Finset ↥T.surface) (w₀ : ↥S₀ → ℝ), (∀ x : ↥S₀, 0 ≤ w₀ x) →
      ∀ γ : TerrainGeodesic T,
        ∃ G_γ : SimpleGraph ↥S₀,
          (∀ (F : Finset ↥S₀), F.card ≤ k → ∀ (p q : ↥(F : Set ↥S₀)ᶜ), p ≠ q →
            ∀ r ∈ γ.trace,
              T.geodesicDist p.1.1 r + T.geodesicDist r q.1.1 = T.geodesicDist p.1.1 q.1.1 →
              (G_γ.induce (F : Set ↥S₀)ᶜ).Reachable p q ∧
                graphWeightedDist (G_γ.induce (F : Set ↥S₀)ᶜ)
                  (weightedPointDist (fun a b : ↥(F : Set ↥S₀)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
                    (fun a ↦ w₀ a.1)) p q ≤
                t * weightedPointDist (fun a b : ↥(F : Set ↥S₀)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
                  (fun a ↦ w₀ a.1) p q) ∧
          ∀ [Fintype G_γ.edgeSet], (G_γ.edgeFinset.card : ℝ) ≤ f S₀.card * (S₀.card : ℝ)) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k t ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          15 * f S.card * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by
  classical
  have hind : ∀ (n : ℕ) (S₀ : Finset ↥T.surface) (w₀ : ↥S₀ → ℝ) (_hw₀ : ∀ x : ↥S₀, 0 ≤ w₀ x)
      (_hcard : S₀.card = n),
      ∃ G₀ : SimpleGraph ↥S₀,
        IsVFTSWP G₀ (fun a b ↦ T.geodesicDist a.1 b.1) w₀ k t ∧
        ∀ [Fintype G₀.edgeSet],
          (G₀.edgeFinset.card : ℝ) ≤ 3 * f S₀.card * (S₀.card : ℝ) * terrainDepthBound S₀.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S₀ w₀ hw₀ hcard
      by_cases hn1 : S₀.card ≤ 1
      · refine ⟨⊥, ?_, ?_⟩
        · rw [isVFTSWP_iff]
          intro F _
          refine isWeightedTSpanner_of_upper (fun x ↦ T.geodesicDist_self x.1.1)
            (fun x y ↦ T.geodesicDist_nonneg x.1.1 y.1.1)
            (fun x y z ↦ T.geodesicDist_triangle x.1.1 y.1.1 z.1.1)
            (fun x ↦ hw₀ x.1) fun p q hpq ↦ ?_
          exfalso
          have hsub : ({p.1, q.1} : Finset ↥S₀).card ≤ S₀.card :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_coe S₀)
          rw [Finset.card_pair (fun h ↦ hpq (Subtype.ext h))] at hsub
          omega
        · intro _
          have hemp : (⊥ : SimpleGraph ↥S₀).edgeFinset = ∅ := by
            ext e; simp [SimpleGraph.mem_edgeFinset]
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          have hdb := terrainDepthBound_nonneg S₀.card
          have hfn := hf_nn S₀.card
          positivity
      · have hn2 : 2 ≤ S₀.card := by omega
        obtain ⟨sep⟩ := terrain_balanced_sp_separator T S₀ hn2
        let S_in : Finset ↥T.surface := sep.pointsIn
        let S_out : Finset ↥T.surface := S₀ \ sep.pointsIn
        have hSin_sub : S_in ⊆ S₀ := fun p hp ↦ (sep.mem_pointsIn_iff p).mp hp |>.1
        have hSout_sub : S_out ⊆ S₀ := Finset.sdiff_subset
        have hsum_card : S_in.card + S_out.card = S₀.card := by
          have hdisj : Disjoint S_in S_out := Finset.disjoint_sdiff
          rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hSin_sub]
        have hSin_ge29 : 2 * S₀.card ≤ 9 * S_in.card := by
          have h : (2 * (S₀.card : ℝ)) / 9 ≤ (S_in.card : ℝ) := sep.card_in_ge
          have h' : (2 * (S₀.card : ℝ)) ≤ (9 * (S_in.card : ℝ)) := by linarith
          exact_mod_cast h'
        have hSin_le23 : 3 * S_in.card ≤ 2 * S₀.card := by
          have h : (S_in.card : ℝ) ≤ (2 * (S₀.card : ℝ)) / 3 := sep.card_in_le
          have h' : (3 * (S_in.card : ℝ)) ≤ (2 * (S₀.card : ℝ)) := by linarith
          exact_mod_cast h'
        have hSin_lt : S_in.card < n := by omega
        have hSout_lt : S_out.card < n := by omega
        have hSin_79 : 9 * S_in.card ≤ 7 * S₀.card := by omega
        have hSout_79 : 9 * S_out.card ≤ 7 * S₀.card := by omega
        let m : ℕ := sep.boundary.paths.length
        have hm_le3 : m ≤ 3 := sep.boundary.paths_length_le_three
        let G_path : Fin m → SimpleGraph ↥S₀ :=
          fun i ↦ (hstep S₀ w₀ hw₀ (sep.boundary.paths.get i)).choose
        have hGp_str : ∀ (i : Fin m) (F : Finset ↥S₀), F.card ≤ k →
            ∀ (p q : ↥(F : Set ↥S₀)ᶜ), p ≠ q →
              ∀ r ∈ (sep.boundary.paths.get i).trace,
                T.geodesicDist p.1.1 r + T.geodesicDist r q.1.1 = T.geodesicDist p.1.1 q.1.1 →
                ((G_path i).induce (F : Set ↥S₀)ᶜ).Reachable p q ∧
                  graphWeightedDist ((G_path i).induce (F : Set ↥S₀)ᶜ)
                    (weightedPointDist (fun a b : ↥(F : Set ↥S₀)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
                      (fun a ↦ w₀ a.1)) p q ≤
                  t * weightedPointDist (fun a b : ↥(F : Set ↥S₀)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
                    (fun a ↦ w₀ a.1) p q :=
          fun i ↦ (hstep S₀ w₀ hw₀ (sep.boundary.paths.get i)).choose_spec.1
        have hGp_card : ∀ (i : Fin m) [Fintype (G_path i).edgeSet],
            ((G_path i).edgeFinset.card : ℝ) ≤ f S₀.card * (S₀.card : ℝ) :=
          fun i _ ↦ (hstep S₀ w₀ hw₀ (sep.boundary.paths.get i)).choose_spec.2
        let embIn : ↥S_in ↪ ↥S₀ :=
          ⟨fun x ↦ ⟨x.1, hSin_sub x.2⟩,
            fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥S₀ ↦ z.1) h)⟩
        let embOut : ↥S_out ↪ ↥S₀ :=
          ⟨fun x ↦ ⟨x.1, hSout_sub x.2⟩,
            fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥S₀ ↦ z.1) h)⟩
        obtain ⟨G_in, hGin_vft, hGin_card⟩ :=
          ih S_in.card hSin_lt S_in (fun x ↦ w₀ (embIn x)) (fun x ↦ hw₀ _) rfl
        obtain ⟨G_out, hGout_vft, hGout_card⟩ :=
          ih S_out.card hSout_lt S_out (fun x ↦ w₀ (embOut x)) (fun x ↦ hw₀ _) rfl
        let G_sep : SimpleGraph ↥S₀ := Finset.univ.sup G_path
        let G₀ : SimpleGraph ↥S₀ := G_sep ⊔ (mapGraph embIn G_in ⊔ mapGraph embOut G_out)
        refine ⟨G₀, ?_, ?_⟩
        · rw [isVFTSWP_iff]
          intro F hF
          refine isWeightedTSpanner_of_upper (fun x ↦ T.geodesicDist_self x.1.1)
            (fun x y ↦ T.geodesicDist_nonneg x.1.1 y.1.1)
            (fun x y z ↦ T.geodesicDist_triangle x.1.1 y.1.1 z.1.1)
            (fun x ↦ hw₀ x.1) fun p q hpq ↦ ?_
          by_cases hpIn : p.1.1 ∈ S_in <;> by_cases hqIn : q.1.1 ∈ S_in
          · exact reachable_and_weightedDist_of_mapGraph_le hw₀ embIn (fun _ ↦ rfl)
              (le_sup_left.trans le_sup_right) hGin_vft hF hpIn hqIn
          · have hp_reg : p.1.1 ∈ sep.regionIn := ((sep.mem_pointsIn_iff p.1.1).mp hpIn).2
            have hq_notIn : q.1.1 ∉ sep.regionIn := fun h ↦
              hqIn ((sep.mem_pointsIn_iff q.1.1).mpr ⟨q.1.2, h⟩)
            have hq_out : q.1.1 ∈ sep.regionOut :=
              (show q.1.1 ∈ sep.regionIn ∪ sep.regionOut by rw [sep.cover]; trivial).resolve_left
                hq_notIn
            obtain ⟨γ, hγ_mem, r, hr_tr, hr_geo⟩ := sep.exists_geodesic_inter hp_reg hq_out
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hγ_mem
            obtain ⟨hreach_i, hdist_i⟩ := hGp_str i F hF p q hpq r hr_tr hr_geo
            have hle_G : G_path i ≤ G₀ :=
              (Finset.le_sup (f := G_path) (Finset.mem_univ i)).trans le_sup_left
            obtain ⟨hreach_G, hdist_le⟩ := reachable_and_weightedDist_of_le hw₀ hle_G hreach_i
            exact ⟨hreach_G, hdist_le.trans hdist_i⟩
          · have hq_reg : q.1.1 ∈ sep.regionIn := ((sep.mem_pointsIn_iff q.1.1).mp hqIn).2
            have hp_notIn : p.1.1 ∉ sep.regionIn := fun h ↦
              hpIn ((sep.mem_pointsIn_iff p.1.1).mpr ⟨p.1.2, h⟩)
            have hp_out : p.1.1 ∈ sep.regionOut :=
              (show p.1.1 ∈ sep.regionIn ∪ sep.regionOut by rw [sep.cover]; trivial).resolve_left
                hp_notIn
            obtain ⟨γ, hγ_mem, r, hr_tr, hr_geo⟩ := sep.exists_geodesic_inter hq_reg hp_out
            have hr_geo' : T.geodesicDist p.1.1 r + T.geodesicDist r q.1.1 =
                T.geodesicDist p.1.1 q.1.1 := by
              rw [T.geodesicDist_comm p.1.1 r, T.geodesicDist_comm r q.1.1,
                T.geodesicDist_comm p.1.1 q.1.1, add_comm]
              exact hr_geo
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hγ_mem
            obtain ⟨hreach_i, hdist_i⟩ := hGp_str i F hF p q hpq r hr_tr hr_geo'
            have hle_G : G_path i ≤ G₀ :=
              (Finset.le_sup (f := G_path) (Finset.mem_univ i)).trans le_sup_left
            obtain ⟨hreach_G, hdist_le⟩ := reachable_and_weightedDist_of_le hw₀ hle_G hreach_i
            exact ⟨hreach_G, hdist_le.trans hdist_i⟩
          · have hpOut : p.1.1 ∈ S_out := Finset.mem_sdiff.mpr ⟨p.1.2, hpIn⟩
            have hqOut : q.1.1 ∈ S_out := Finset.mem_sdiff.mpr ⟨q.1.2, hqIn⟩
            exact reachable_and_weightedDist_of_mapGraph_le hw₀ embOut (fun _ ↦ rfl)
              (le_sup_right.trans le_sup_right) hGout_vft hF hpOut hqOut
        · intro _
          let _ : Fintype G_sep.edgeSet := Fintype.ofFinite _
          let _ : Fintype (mapGraph embIn G_in ⊔ mapGraph embOut G_out).edgeSet :=
            Fintype.ofFinite _
          let _ : Fintype (mapGraph embIn G_in).edgeSet := Fintype.ofFinite _
          let _ : Fintype (mapGraph embOut G_out).edgeSet := Fintype.ofFinite _
          let _ : Fintype G_in.edgeSet := Fintype.ofFinite _
          let _ : Fintype G_out.edgeSet := Fintype.ofFinite _
          let _ : ∀ i : Fin m, Fintype (G_path i).edgeSet := fun _ ↦ Fintype.ofFinite _
          have hcard_nat : G₀.edgeFinset.card ≤
              (∑ i : Fin m, (G_path i).edgeFinset.card) + G_in.edgeFinset.card +
                G_out.edgeFinset.card := by
            have h1 : G₀.edgeFinset.card ≤ G_sep.edgeFinset.card +
                (mapGraph embIn G_in ⊔ mapGraph embOut G_out).edgeFinset.card :=
              card_edgeFinset_sup_le G_sep (mapGraph embIn G_in ⊔ mapGraph embOut G_out)
            have h2 : G_sep.edgeFinset.card ≤ ∑ i : Fin m, (G_path i).edgeFinset.card :=
              card_edgeFinset_finsetSup_le Finset.univ G_path
            have h3 := card_edgeFinset_sup_le (mapGraph embIn G_in) (mapGraph embOut G_out)
            have h4 := card_edgeFinset_mapGraph_le embIn G_in
            have h5 := card_edgeFinset_mapGraph_le embOut G_out
            omega
          have hcard_r : (G₀.edgeFinset.card : ℝ) ≤
              (∑ i : Fin m, ((G_path i).edgeFinset.card : ℝ)) +
                (G_in.edgeFinset.card : ℝ) + (G_out.edgeFinset.card : ℝ) := by
            exact_mod_cast hcard_nat
          have hsep_sum : ∑ i : Fin m, ((G_path i).edgeFinset.card : ℝ) ≤
              3 * f S₀.card * (S₀.card : ℝ) := by
            calc ∑ i : Fin m, ((G_path i).edgeFinset.card : ℝ)
                ≤ ∑ _i : Fin m, f S₀.card * (S₀.card : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ hGp_card i
              _ = (m : ℝ) * (f S₀.card * (S₀.card : ℝ)) := by simp
              _ ≤ 3 * (f S₀.card * (S₀.card : ℝ)) := by
                  have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm_le3
                  nlinarith [mul_nonneg (hf_nn S₀.card) (Nat.cast_nonneg S₀.card)]
              _ = 3 * f S₀.card * (S₀.card : ℝ) := by ring
          have hchild_bound : ∀ {S_c : Finset ↥T.surface} {G_c : SimpleGraph ↥S_c}
              [Fintype G_c.edgeSet],
              9 * S_c.card ≤ 7 * S₀.card →
              (G_c.edgeFinset.card : ℝ) ≤
                3 * f S_c.card * (S_c.card : ℝ) * terrainDepthBound S_c.card →
              (G_c.edgeFinset.card : ℝ) ≤
                3 * f S₀.card * (S_c.card : ℝ) * (terrainDepthBound S₀.card - 1) := by
            intro S_c G_c _ h79 hGc
            by_cases h0 : S_c.card = 0
            · rw [h0, Nat.cast_zero] at hGc ⊢
              simp only [mul_zero, zero_mul] at hGc ⊢
              exact hGc
            · have hpos : 1 ≤ S_c.card := Nat.one_le_iff_ne_zero.mpr h0
              have hle_n : S_c.card ≤ S₀.card := by omega
              have hf_le : f S_c.card ≤ f S₀.card := hf_mono hle_n
              have hdb := terrainDepthBound_seven_ninths_le hpos h79
              have hdb_c_nn := terrainDepthBound_nonneg S_c.card
              have hf0_nn := hf_nn S₀.card
              calc (G_c.edgeFinset.card : ℝ)
                  ≤ 3 * f S_c.card * (S_c.card : ℝ) * terrainDepthBound S_c.card := hGc
                _ ≤ 3 * f S₀.card * (S_c.card : ℝ) * terrainDepthBound S_c.card := by
                    have h1 : 3 * f S_c.card * (S_c.card : ℝ) ≤
                        3 * f S₀.card * (S_c.card : ℝ) := by
                      have : 0 ≤ (S_c.card : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    exact mul_le_mul_of_nonneg_right h1 hdb_c_nn
                _ ≤ 3 * f S₀.card * (S_c.card : ℝ) * (terrainDepthBound S₀.card - 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hIn_b := hchild_bound hSin_79 hGin_card
          have hOut_b := hchild_bound hSout_79 hGout_card
          have hsum_r : (S_in.card : ℝ) + (S_out.card : ℝ) = (S₀.card : ℝ) := by
            exact_mod_cast hsum_card
          have hcomb :
              3 * f S₀.card * (S_in.card : ℝ) * (terrainDepthBound S₀.card - 1) +
              3 * f S₀.card * (S_out.card : ℝ) * (terrainDepthBound S₀.card - 1) =
              3 * f S₀.card * (S₀.card : ℝ) * (terrainDepthBound S₀.card - 1) := by
            rw [← hsum_r]; ring
          have htot :
              3 * f S₀.card * (S₀.card : ℝ) +
              3 * f S₀.card * (S₀.card : ℝ) * (terrainDepthBound S₀.card - 1) =
              3 * f S₀.card * (S₀.card : ℝ) * terrainDepthBound S₀.card := by ring
          linarith
  obtain ⟨G, hGvft, hGcard⟩ := hind S.card S w hw rfl
  refine ⟨G, hGvft, ?_⟩
  intro _
  by_cases h0 : S.card = 0
  · have h1 := hGcard
    rw [h0, Nat.cast_zero] at h1 ⊢
    simp only [mul_zero, zero_mul] at h1 ⊢
    exact h1
  · have hn1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hdb := terrainDepthBound_le_five_mul_log_add_one S.card hn1
    have hfS := hf_nn S.card
    have hnn : 0 ≤ 3 * f S.card * (S.card : ℝ) := by positivity
    calc (G.edgeFinset.card : ℝ)
        ≤ 3 * f S.card * (S.card : ℝ) * terrainDepthBound S.card := hGcard
      _ ≤ 3 * f S.card * (S.card : ℝ) * (5 * (Real.log (S.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdb hnn
      _ = 15 * f S.card * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by ring

end DepthAndRecursion

/-! ### 2. Algorithm 4, Lemma 4 (`lem20`), and Theorem 5 (`thm:terr1`) -/

section Algorithm4

/-- **Single-geodesic stretch bound for Lemma 4 (`lem20`, `main.tex` lines 773–822)**:
let `γ` be a bounding shortest path, `proj x ∈ γ.trace` a geodesic projection with 1D isometric
coordinate `coord x`, `w' x = w x + T.geodesicDist x (proj x)`, and `G_γ` any `(k, t, w')`-VFTSWP
(`0 ≤ t`) on `(↥S, fun x y ↦ |coord x - coord y|, w')`. Then for every fault set `F` (`F.card ≤ k`),
distinct surviving vertices `p, q ∈ Fᶜ`, and `r ∈ γ.trace` on a shortest path between `p` and `q`,
`p` and `q` are connected in `G_γ.induce Fᶜ` with terrain-weighted distance at most
`3 * t * d_w(p, q)`. -/
theorem terrain_geodesic_projection_stretch {T : PolyhedralTerrain}
    {γ : TerrainGeodesic T} {S : Finset ↥T.surface} {w : ↥S → ℝ} (hw : ∀ x : ↥S, 0 ≤ w x)
    {proj : ↥S → ↥T.surface} {coord : ↥S → ℝ}
    (hproj : ∀ x : ↥S, IsGeodesicProjection T.surface γ.trace x.1 (proj x))
    (hiso : ∀ x y : ↥S, T.geodesicDist (proj x) (proj y) = |coord x - coord y|)
    {k : ℕ} {t : ℝ} (ht : 0 ≤ t) {G_γ : SimpleGraph ↥S}
    (hG : IsVFTSWP G_γ (fun x y ↦ |coord x - coord y|)
      (fun x ↦ w x + T.geodesicDist x.1 (proj x)) k t)
    {F : Finset ↥S} (hF : F.card ≤ k) {p q : ↥(F : Set ↥S)ᶜ} (hpq : p ≠ q)
    {r : ↥T.surface} (hr_mem : r ∈ γ.trace)
    (hr_geo : T.geodesicDist p.1.1 r + T.geodesicDist r q.1.1 = T.geodesicDist p.1.1 q.1.1) :
    (G_γ.induce (F : Set ↥S)ᶜ).Reachable p q ∧
      graphWeightedDist (G_γ.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
          (fun a ↦ w a.1)) p q ≤
      (3 * t) * weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1)
        (fun a ↦ w a.1) p q := by
  let w' : ↥S → ℝ := fun x ↦ w x + T.geodesicDist x.1 (proj x)
  obtain ⟨hreach, _, hdist1D⟩ :=
    isWeightedTSpanner_iff.mp (isVFTSWP_iff.mp hG F hF) p q
  refine ⟨hreach, ?_⟩
  have hedge_le : ∀ a b : ↥(F : Set ↥S)ᶜ,
      weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w x.1) a b ≤
      weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ |coord x.1 - coord y.1|)
        (fun x ↦ w' x.1) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [weightedPointDist_of_ne hab, weightedPointDist_of_ne hab]
      have htri1 := T.geodesicDist_triangle a.1.1 (proj a.1) b.1.1
      have htri2 := T.geodesicDist_triangle (proj a.1) (proj b.1) b.1.1
      rw [hiso a.1 b.1, T.geodesicDist_comm (proj b.1) b.1.1] at htri2
      dsimp only [w']
      linarith
  have hwalk_le : ∀ {u v : ↥(F : Set ↥S)ᶜ} (walk : (G_γ.induce (F : Set ↥S)ᶜ).Walk u v),
      walkWeight (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w x.1)) walk ≤
      walkWeight (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ |coord x.1 - coord y.1|)
        (fun x ↦ w' x.1)) walk := by
    intro u v walk
    induction walk with
    | nil => simp
    | @cons x y z hxy rest ih =>
      simp only [walkWeight_cons]
      linarith [hedge_le x y]
  have hdist_le :
      graphWeightedDist (G_γ.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
          (fun x ↦ w x.1)) p q ≤
      graphWeightedDist (G_γ.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ |coord x.1 - coord y.1|)
          (fun x ↦ w' x.1)) p q := by
    refine le_graphWeightedDist hreach fun walk ↦ ?_
    exact (graphWeightedDist_le_walkWeight
      (fun _ _ _ ↦ weightedPointDist_nonneg
        (fun (a b : ↥(F : Set ↥S)ᶜ) ↦ T.geodesicDist_nonneg a.1.1 b.1.1)
        (fun (a : ↥(F : Set ↥S)ᶜ) ↦ hw a.1) _ _) walk).trans (hwalk_le walk)
  have hproj_p : T.geodesicDist p.1.1 (proj p.1) ≤ T.geodesicDist p.1.1 r := by
    rw [T.geodesicDist_eq, T.geodesicDist_eq]
    exact (isGeodesicProjection_iff.mp (hproj p.1)).2 r hr_mem
  have hproj_q : T.geodesicDist q.1.1 (proj q.1) ≤ T.geodesicDist r q.1.1 := by
    rw [T.geodesicDist_comm r q.1.1, T.geodesicDist_eq, T.geodesicDist_eq]
    exact (isGeodesicProjection_iff.mp (hproj q.1)).2 r hr_mem
  have hcoord_pq : |coord p.1 - coord q.1| ≤ 2 * T.geodesicDist p.1.1 q.1.1 := by
    rw [← hiso p.1 q.1]
    have h1 := T.geodesicDist_triangle (proj p.1) p.1.1 (proj q.1)
    have h2 := T.geodesicDist_triangle p.1.1 q.1.1 (proj q.1)
    rw [T.geodesicDist_comm (proj p.1) p.1.1] at h1
    linarith
  have hdw'_le :
      weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ |coord x.1 - coord y.1|)
        (fun x ↦ w' x.1) p q ≤
      3 * weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
        (fun x ↦ w x.1) p q := by
    rw [weightedPointDist_of_ne hpq, weightedPointDist_of_ne hpq]
    dsimp only [w']
    linarith [hw p.1, hw q.1]
  calc graphWeightedDist (G_γ.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
          (fun x ↦ w x.1)) p q
      ≤ graphWeightedDist (G_γ.induce (F : Set ↥S)ᶜ)
          (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ |coord x.1 - coord y.1|)
            (fun x ↦ w' x.1)) p q := hdist_le
    _ ≤ t * weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ |coord x.1 - coord y.1|)
          (fun x ↦ w' x.1) p q := hdist1D
    _ ≤ t * (3 * weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
          (fun x ↦ w x.1) p q) := mul_le_mul_of_nonneg_left hdw'_le ht
    _ = (3 * t) * weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist x.1.1 y.1.1)
          (fun x ↦ w x.1) p q := by ring

/-- **Lemma 4 (`\label{lem20}`, `main.tex` lines 763–822)** (recursive Algorithm 4 /
`VFTSWPTerrain1`): given any 1D `(k, t)`-VFTSWP oracle (`0 ≤ t`) with linear edge factor
`c ≥ 0` (`|E| ≤ c · |S|`), recursive balanced sp-separator decomposition
(`terrain_balanced_sp_separator`) produces a geodesic `(k, 3 * t, w)`-VFTSWP on `T.surface` with
at most `15 * c * |S| * (Real.log |S| + 1)` edges. -/
theorem terrain_algo4_of_oneDim_oracle (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    (k : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (horacle : ∀ (S₀ : Finset ↥T.surface) (x w₀ : ↥S₀ → ℝ), (∀ p, 0 ≤ w₀ p) →
      ∃ G₀ : SimpleGraph ↥S₀,
        IsVFTSWP G₀ (fun a b ↦ |x a - x b|) w₀ k t ∧
        ∀ [Fintype G₀.edgeSet], (G₀.edgeFinset.card : ℝ) ≤ c * (S₀.card : ℝ)) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k (3 * t) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤ 15 * c * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by
  refine terrain_recursive_separator_spanner T S w hw k (t := 3 * t) (f := fun _ ↦ c)
    (fun _ ↦ hc) monotone_const fun S₀ w₀ hw₀ γ ↦ ?_
  obtain ⟨proj, coord, hproj, hiso⟩ := exists_geodesic_proj_coord γ S₀
  let w' : ↥S₀ → ℝ := fun x ↦ w₀ x + T.geodesicDist x.1 (proj x)
  have hw' : ∀ x : ↥S₀, 0 ≤ w' x := fun x ↦ add_nonneg (hw₀ x) (T.geodesicDist_nonneg _ _)
  obtain ⟨G_γ, hGγ_vft, hGγ_card⟩ := horacle S₀ coord w' hw'
  exact ⟨G_γ, fun F hF p q hpq r hr hgeo ↦
    terrain_geodesic_projection_stretch hw₀ hproj hiso ht hGγ_vft hF hpq hr hgeo,
    hGγ_card⟩

/-- **Theorem 5 (`\label{thm:terr1}`, `main.tex` lines 827–830)**:
for every polyhedral terrain `T`, finite weighted point set `(S, w)` on `T.surface`, `k : ℕ`,
and `0 < ε ≤ 1`, Algorithm 4 (`VFTSWPTerrain1`) instantiated with `exists_oneDim_vftswp` at `ε / 3`
constructs a geodesic `(k, 12 + ε, w)`-VFTSWP with at most
`2790 * (1 / ε) * (k + 1) * |S| * (Real.log |S| + 1)` edges (hence `O((k + 1) n lg n / ε)` and
`O((k + 1) n lg n / ε²)`). -/
theorem terrain_vftswp_algo4 (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k (12 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          2790 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by
  have h1D_const : (2 * (Nat.ceil (3 / min ((ε / 3) / 10) (1 / 2)) : ℝ) + 4) ≤ 186 * (1 / ε) := by
    have hmin : min ((ε / 3) / 10) (1 / 2 : ℝ) = ε / 30 := by
      rw [show (ε / 3) / 10 = ε / 30 by ring, min_eq_left (by linarith)]
    rw [hmin]
    have hdiv : 3 / (ε / 30) = 90 / ε := by field_simp; ring
    rw [hdiv]
    have hceil : (Nat.ceil (90 / ε) : ℝ) < 90 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h90 : 90 / ε = 90 * (1 / ε) := by ring
    linarith
  have h3t : 3 * (4 + ε / 3) = 12 + ε := by ring
  obtain ⟨G, hGvft, hGcard⟩ :=
    terrain_algo4_of_oneDim_oracle T S w hw k (t := 4 + ε / 3)
      (c := 186 * (1 / ε) * ((k + 1 : ℕ) : ℝ)) (by linarith) (by positivity)
      (fun S₀ x w₀ hw₀ ↦ by
        obtain ⟨G₀, hG₀v, hG₀c⟩ := exists_oneDim_vftswp x w₀ hw₀ k (ε := ε / 3) (by positivity)
        refine ⟨G₀, hG₀v, ?_⟩
        intro _
        have hnat : (G₀.edgeFinset.card : ℝ) ≤
            (2 * (Nat.ceil (3 / min ((ε / 3) / 10) (1 / 2)) : ℝ) + 4) *
              ((k + 1 : ℕ) : ℝ) * (S₀.card : ℝ) := by
          have h1 : (G₀.edgeFinset.card : ℝ) ≤
              ((2 * Nat.ceil (3 / min ((ε / 3) / 10) (1 / 2)) + 4) * (k + 1) * S₀.card : ℕ) := by
            have := hG₀c; rw [Fintype.card_coe] at this; exact_mod_cast this
          push_cast at h1 ⊢; linarith
        have hkn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (S₀.card : ℝ) := by positivity
        calc (G₀.edgeFinset.card : ℝ)
            ≤ (2 * (Nat.ceil (3 / min ((ε / 3) / 10) (1 / 2)) : ℝ) + 4) *
                (((k + 1 : ℕ) : ℝ) * (S₀.card : ℝ)) := by linarith
          _ ≤ (186 * (1 / ε)) * (((k + 1 : ℕ) : ℝ) * (S₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h1D_const hkn
          _ = 186 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S₀.card : ℝ) := by ring)
  rw [h3t] at hGvft
  refine ⟨G, hGvft, ?_⟩
  intro _
  have h1 := hGcard
  have hEq : 15 * (186 * (1 / ε) * ((k + 1 : ℕ) : ℝ)) * (S.card : ℝ) *
        (Real.log (S.card : ℝ) + 1) =
      2790 * (1 / ε) * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by ring
  linarith

/-- **Theorem 5 (`\label{thm:terr1}`, `main.tex` line 829)** with `1 ≤ k` and explicit `1 / ε^2`
edge form `O((k n / ε²) lg n)`. -/
theorem terrain_vftswp_algo4_of_pos (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k (12 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          5580 * (1 / ε ^ 2) * (k : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by
  obtain ⟨G, hGvft, hGcard⟩ := terrain_vftswp_algo4 T S w hw k hε hε1
  refine ⟨G, hGvft, ?_⟩
  intro _
  by_cases h0 : S.card = 0
  · have h1 := hGcard
    rw [h0, Nat.cast_zero] at h1 ⊢
    simp only [mul_zero, zero_mul] at h1 ⊢
    exact h1
  · have hn1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hlog_nn : 0 ≤ Real.log (S.card : ℝ) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hn1)]
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : k + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    have heps : 1 / ε ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε (sq_pos_of_pos hε)]
      nlinarith
    have htail_nn : 0 ≤ (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by positivity
    have h1 := hGcard
    have hmul : (1 / ε) * ((k + 1 : ℕ) : ℝ) ≤ (1 / ε ^ 2) * (2 * (k : ℝ)) :=
      mul_le_mul heps hk2 (by positivity) (by positivity)
    nlinarith

end Algorithm4

/-! ### 3. Algorithm 5, Lemma 5, and Theorem 6 (`thm:terr2`) -/

section Algorithm5

/-- **Exact stretch-`6` metric SSPD stretch lemma**: using constant separation factor `s = 8` in
Algorithm 2 (`includeEdgesUsingSSPD`) achieves multiplicative stretch `5 + 8/8 = 6` (`≤ 6 + ε`
for every `ε > 0`) with zero dependence on `ε` in the SSPD weight. -/
theorem metric_geodesic_sspd_stretch_six {α : Type*} {d : α → α → ℝ}
    (hd_nn : ∀ x y, 0 ≤ d x y)
    (hd_sym : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {S : Finset α} {w : ↥S → ℝ} (hw : ∀ x : ↥S, 0 ≤ w x)
    {proj : ↥S → α} {coord : ↥S → ℝ}
    (hiso : ∀ x y : ↥S, d (proj x) (proj y) = |coord x - coord y|)
    {k : ℕ} {𝒮 : List (Finset ↥S × Finset ↥S)}
    (hSSPD : IsSSPD coord Finset.univ 8 𝒮)
    {F : Finset ↥S} (hF : F.card ≤ k)
    {p q : ↥(F : Set ↥S)ᶜ} (hpq : p ≠ q)
    {r : α} (hr_geo : d p.1.1 r + d r q.1.1 = d p.1.1 q.1.1)
    (hproj_p : d p.1.1 (proj p.1) ≤ d p.1.1 r)
    (hproj_q : d q.1.1 (proj q.1) ≤ d q.1.1 r) :
    let dS : ↥S → ↥S → ℝ := fun a b ↦ d a.1 b.1
    let w' : ↥S → ℝ := fun x ↦ w x + d x.1 (proj x)
    let G := includeEdgesUsingSSPD k w' 𝒮
    (G.induce (F : Set ↥S)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ dS a.1 b.1) (fun a ↦ w a.1)) p q ≤
      6 * weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ dS a.1 b.1) (fun a ↦ w a.1) p q := by
  classical
  intro dS w' G
  have hdS_nn : ∀ a b : ↥S, 0 ≤ dS a b := fun a b ↦ hd_nn a.1 b.1
  have horiented : ∀ (a b : ↥(F : Set ↥S)ᶜ) (hab : a ≠ b) (pair : Finset ↥S × Finset ↥S),
      pair ∈ 𝒮 → a.1 ∈ pair.1 → b.1 ∈ pair.2 →
      d a.1.1 r + d r b.1.1 = d a.1.1 b.1.1 →
      d a.1.1 (proj a.1) ≤ d a.1.1 r →
      d b.1.1 (proj b.1) ≤ d b.1.1 r →
      (G.induce (F : Set ↥S)ᶜ).Reachable a b ∧
        graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
          (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1)) a b ≤
        6 * weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) a b := by
    intro a b hab pair hpair haA hbB hr_ab hpa hpb
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    rcases includeEdgesUsingSSPD_exists_surviving_hop (k := k) (w' := w') hpair haA hbB hab' hF
      with hadj | ⟨c, hcA, hcF, hca, hcb, hwc, hac, hcb_adj⟩
    · obtain ⟨hreach, hle⟩ :=
        weightedDist_induce_le_one_hop hdS_nn hw (F := F) (p := a) (q := b) hadj
      refine ⟨hreach, hle.trans ?_⟩
      have hdw_eq : weightedPointDist dS w a.1 b.1 =
          weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) a b := by
        rw [weightedPointDist_of_ne hab', weightedPointDist_of_ne hab]
      rw [hdw_eq]
      have hdw_nn : 0 ≤ weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1)
          (fun x ↦ w x.1) a b :=
        weightedPointDist_nonneg (fun x y ↦ hdS_nn x.1 y.1) (fun x ↦ hw x.1) a b
      nlinarith
    · let c' : ↥(F : Set ↥S)ᶜ := ⟨c, hcF⟩
      obtain ⟨hreach, hle⟩ :=
        weightedDist_induce_le_two_hop hdS_nn hw (F := F) (p := a) (c := c') (q := b) hac hcb_adj
      refine ⟨hreach, hle.trans ?_⟩
      have hca' : a.1 ≠ c := hca.symm
      rw [weightedPointDist_of_ne hca', weightedPointDist_of_ne hcb, weightedPointDist_of_ne hab]
      have htri_ac : d a.1.1 c.1 ≤
          d a.1.1 (proj a.1) + |coord a.1 - coord c| + d c.1 (proj c) := by
        have h1 := hd_tri a.1.1 (proj a.1) c.1
        have h2 := hd_tri (proj a.1) (proj c) c.1
        rw [hiso a.1 c, hd_sym (proj c) c.1] at h2
        linarith
      have htri_cb : d c.1 b.1.1 ≤
          d c.1 (proj c) + |coord c - coord b.1| + d b.1.1 (proj b.1) := by
        have h1 := hd_tri c.1 (proj c) b.1.1
        have h2 := hd_tri (proj c) (proj b.1) b.1.1
        rw [hiso c b.1, hd_sym (proj b.1) b.1.1] at h2
        linarith
      have hsum_proj : d a.1.1 (proj a.1) + d b.1.1 (proj b.1) ≤ d a.1.1 b.1.1 := by
        rw [hd_sym b.1.1 r] at hpb; linarith
      have hcoord_ab : |coord a.1 - coord b.1| ≤ 2 * d a.1.1 b.1.1 := by
        rw [← hiso a.1 b.1]
        have h1 := hd_tri (proj a.1) a.1.1 (proj b.1)
        have h2 := hd_tri a.1.1 b.1.1 (proj b.1)
        rw [hd_sym (proj a.1) a.1.1] at h1
        linarith
      have hsspd_ac : |coord a.1 - coord c| ≤ (1 / 4 : ℝ) * |coord a.1 - coord b.1| := by
        have h := hSSPD.diam_le_two_div_s (by norm_num) hpair haA hcA hbB
        norm_num at h ⊢; linarith
      have hcoord_ac : |coord a.1 - coord c| ≤ (1 / 2 : ℝ) * d a.1.1 b.1.1 := by
        linarith [abs_nonneg (coord a.1 - coord b.1)]
      have hcoord_cb : |coord c - coord b.1| ≤ (5 / 2 : ℝ) * d a.1.1 b.1.1 := by
        have h1 : |coord c - coord b.1| ≤ |coord c - coord a.1| + |coord a.1 - coord b.1| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (coord c) (coord a.1)] at h1
        linarith
      have hwc' : w c + d c.1 (proj c) ≤ w a.1 + d a.1.1 (proj a.1) := hwc
      have hda_le : d a.1.1 (proj a.1) ≤ d a.1.1 b.1.1 := by
        linarith [hd_nn b.1.1 (proj b.1)]
      have hwa := hw a.1
      have hwb := hw b.1
      have hdab_nn := hd_nn a.1.1 b.1.1
      change w a.1 + d a.1.1 c.1 + w c + (w c + d c.1 b.1.1 + w b.1) ≤
        6 * (w a.1 + d a.1.1 b.1.1 + w b.1)
      linarith
  have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  obtain ⟨pair, hpair, hcov⟩ := hSSPD.covers p.1 (Finset.mem_univ _) q.1 (Finset.mem_univ _) hpq'
  rcases hcov with ⟨hpA, hqB⟩ | ⟨hqA, hpB⟩
  · exact horiented p q hpq pair hpair hpA hqB hr_geo hproj_p hproj_q
  · have hr_qp : d q.1.1 r + d r p.1.1 = d q.1.1 p.1.1 := by
      rw [hd_sym q.1.1 r, hd_sym r p.1.1, hd_sym q.1.1 p.1.1, add_comm]
      exact hr_geo
    obtain ⟨hreach, hle⟩ := horiented q p hpq.symm pair hpair hqA hpB hr_qp hproj_q hproj_p
    have hew_sym : ∀ a b : ↥(F : Set ↥S)ᶜ,
        weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) a b =
        weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) b a :=
      fun a b ↦ weightedPointDist_symm (fun x y ↦ hd_sym x.1.1 y.1.1) (fun x ↦ w x.1) a b
    refine ⟨hreach.symm, ?_⟩
    rw [graphWeightedDist_comm hew_sym p q, hew_sym p q]
    exact hle

/-- **Lemma 5 & Algorithm 5 (`VFTSWPTerrain2`) sharpened to exact stretch `6`**:
using constant `s = 8` SSPD on each of the `≤ 3` bounding shortest paths of
`terrain_balanced_sp_separator`, every finite weighted point set `(S, w)` on `T.surface` admits a
geodesic `(k, 6, w)`-VFTSWP with at most `8820 * (k + 1) * |S| * (Real.log |S| + 1)^2` edges
(independent of `ε`). -/
theorem terrain_vftswp_algo5_six (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x) (k : ℕ) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k 6 ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          8820 * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  classical
  let f : ℕ → ℝ := fun n ↦ 196 * ((k + 1 : ℕ) : ℝ) * (2 * (Nat.log 2 n : ℝ) + 1)
  have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ by dsimp only [f]; positivity
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    have hlog : (Nat.log 2 a : ℝ) ≤ (Nat.log 2 b : ℝ) := by
      exact_mod_cast Nat.log_mono_right hab
    have hbase : 0 ≤ 196 * ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  obtain ⟨G, hGvft, hGcard⟩ :=
    terrain_recursive_separator_spanner T S w hw k (t := 6) (f := f) hf_nn hf_mono
      (fun S₀ w₀ hw₀ γ ↦ by
        obtain ⟨proj, coord, hproj, hiso⟩ := exists_geodesic_proj_coord γ S₀
        obtain ⟨𝒮, hSSPD, hweight⟩ :=
          exists_oneDim_sspd coord (Finset.univ : Finset ↥S₀) (s := 8) (by norm_num)
        let w' : ↥S₀ → ℝ := fun x ↦ w₀ x + T.geodesicDist x.1 (proj x)
        let G_γ := includeEdgesUsingSSPD k w' 𝒮
        refine ⟨G_γ, fun F hF p q hpq r hr hgeo ↦ ?_, ?_⟩
        · exact metric_geodesic_sspd_stretch_six
            T.geodesicDist_nonneg T.geodesicDist_comm T.geodesicDist_triangle
            hw₀ hiso hSSPD hF hpq hgeo
            (by rw [T.geodesicDist_eq, T.geodesicDist_eq]; exact (isGeodesicProjection_iff.mp
              (hproj p.1)).2 r hr)
            (by rw [T.geodesicDist_eq, T.geodesicDist_eq]; exact (isGeodesicProjection_iff.mp
              (hproj q.1)).2 r hr)
        · intro _
          have hcard_e := card_edgeFinset_includeEdgesUsingSSPD_le k w' 𝒮
          have hcard_u : (Finset.univ : Finset ↥S₀).card = S₀.card := Fintype.card_coe S₀
          rw [hcard_u] at hweight
          have hceil96 : Nat.ceil (12 * max (8 : ℝ) 1) = 96 := by
            rw [max_eq_left (by norm_num : (1 : ℝ) ≤ 8)]
            have hEq : (12 : ℝ) * 8 = ((96 : ℕ) : ℝ) := by norm_num
            rw [hEq, Nat.ceil_natCast]
          rw [hceil96] at hweight
          have hnat : G_γ.edgeFinset.card ≤
              196 * (k + 1) * S₀.card * (2 * Nat.log 2 S₀.card + 1) := by
            have hmul : (k + 1) * sspdWeight 𝒮 ≤
                (k + 1) * (2 * (96 + 2) * S₀.card * (2 * Nat.log 2 S₀.card + 1)) :=
              Nat.mul_le_mul_left (k + 1) hweight
            have hEq : (k + 1) * (2 * (96 + 2) * S₀.card * (2 * Nat.log 2 S₀.card + 1)) =
                196 * (k + 1) * S₀.card * (2 * Nat.log 2 S₀.card + 1) := by ring
            exact hcard_e.trans (hmul.trans_eq hEq)
          have hr : (G_γ.edgeFinset.card : ℝ) ≤
              ((196 * (k + 1) * S₀.card * (2 * Nat.log 2 S₀.card + 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          dsimp only [f]
          push_cast at hr ⊢
          linarith)
  refine ⟨G, hGvft, ?_⟩
  intro _
  by_cases h0 : S.card = 0
  · have h1 := hGcard
    rw [h0, Nat.cast_zero] at h1 ⊢
    simp only [mul_zero, zero_mul] at h1 ⊢
    exact h1
  · have hn1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hW_le := natLog2_mul_two_add_one_le S.card hn1
    have hlog_nn : 0 ≤ Real.log (S.card : ℝ) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hn1)]
    have h1 := hGcard
    dsimp only [f] at h1
    have hbase_nn : 0 ≤ 15 * (196 * ((k + 1 : ℕ) : ℝ)) * (S.card : ℝ) *
        (Real.log (S.card : ℝ) + 1) := by positivity
    have hstep1 : 15 * (196 * ((k + 1 : ℕ) : ℝ) * (2 * (Nat.log 2 S.card : ℝ) + 1)) *
          (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ≤
        15 * (196 * ((k + 1 : ℕ) : ℝ) * (3 * (Real.log (S.card : ℝ) + 1))) *
          (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hW_le hbase_nn
      linarith
    have hEq : 15 * (196 * ((k + 1 : ℕ) : ℝ) * (3 * (Real.log (S.card : ℝ) + 1))) *
          (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) =
        8820 * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by ring
    linarith

/-- **Theorem 6 (`\label{thm:terr2}`, `main.tex` lines 920–926)**:
for every polyhedral terrain `T`, finite weighted point set `(S, w)` on `T.surface`, `k : ℕ`,
and `0 < ε`, there exists a geodesic `(k, 6 + ε, w)`-VFTSWP with at most
`8820 * (k + 1) * |S| * (Real.log |S| + 1)^2` edges (independent of `ε`). -/
theorem terrain_vftswp_algo5 (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k (6 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          8820 * ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  obtain ⟨G, hG6, hGcard⟩ := terrain_vftswp_algo5_six T S w hw k
  refine ⟨G, ?_, hGcard⟩
  rw [isVFTSWP_iff] at hG6 ⊢
  intro F hF
  refine isWeightedTSpanner_of_upper (fun x ↦ T.geodesicDist_self x.1.1)
    (fun x y ↦ T.geodesicDist_nonneg x.1.1 y.1.1)
    (fun x y z ↦ T.geodesicDist_triangle x.1.1 y.1.1 z.1.1)
    (fun x ↦ hw x.1) fun p q _ ↦ ?_
  obtain ⟨hr, _, hd⟩ := isWeightedTSpanner_iff.mp (hG6 F hF) p q
  have hdw_nn : 0 ≤ weightedPointDist
      (fun a b : ↥(F : Set ↥S)ᶜ ↦ T.geodesicDist a.1.1 b.1.1) (fun a ↦ w a.1) p q :=
    weightedPointDist_nonneg (fun a b ↦ T.geodesicDist_nonneg a.1.1 b.1.1) (fun a ↦ hw a.1) p q
  exact ⟨hr, hd.trans (by nlinarith)⟩

/-- **Theorem 6 (`\label{thm:terr2}`, `main.tex` line 922)** for `1 ≤ k` and `0 < ε ≤ 1` with
explicit `17640 * k * n * (Real.log n + 1)^2` edge bound (`O(k n (lg n)^2)`). -/
theorem terrain_vftswp_algo5_of_pos (T : PolyhedralTerrain)
    (S : Finset ↥T.surface) (w : ↥S → ℝ) (hw : ∀ x : ↥S, 0 ≤ w x)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    ∃ G : SimpleGraph ↥S,
      IsVFTSWP G (fun a b ↦ T.geodesicDist a.1 b.1) w k (6 + ε) ∧
      ∀ [Fintype G.edgeSet],
        (G.edgeFinset.card : ℝ) ≤
          17640 * (k : ℝ) * (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by
  obtain ⟨G, hGvft, hGcard⟩ := terrain_vftswp_algo5 T S w hw k hε
  refine ⟨G, hGvft, ?_⟩
  intro _
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : k + 1 ≤ 2 * k := by omega
    exact_mod_cast this
  have hnn : 0 ≤ (S.card : ℝ) * (Real.log (S.card : ℝ) + 1) ^ 2 := by positivity
  have h1 := hGcard
  nlinarith

end Algorithm5

/-! ### 4. Concrete Non-Degenerate Joint Witness on a 2-Face Roof Terrain -/

section ConcreteWitness

/-- Affine independence helper for any non-collinear triple `(a, b, c)` in `ℂ`. -/
private lemma affineIndependent_of_orient2D_ne_zero {a b c : ℂ} (h : orient2D a b c ≠ 0) :
    AffineIndependent ℝ (![a, b, c] : Fin 3 → ℂ) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0, Fintype.linearIndependent_iff]
  intro g hg i
  let j1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let j2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hsum : g j1 • (b - a) + g j2 • (c - a) = 0 := by
    have h0 : ∑ j : {x : Fin 3 // x ≠ 0}, g j • ((![a, b, c] : Fin 3 → ℂ) j.1 -ᵥ a) =
        g j1 • (b - a) + g j2 • (c - a) := by
      rw [Finset.sum_eq_add j1 j2 (by decide)]
      · rfl
      · intro x _ hx
        exfalso; rcases x with ⟨⟨v, hv⟩, hne⟩; interval_cases v
        · exact hne rfl
        · exact hx.1 (Subtype.ext rfl)
        · exact hx.2 (Subtype.ext rfl)
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← h0]; exact hg
  have hre : g j1 * (b - a).re + g j2 * (c - a).re = 0 := by
    simpa [Complex.real_smul] using congrArg Complex.re hsum
  have him : g j1 * (b - a).im + g j2 * (c - a).im = 0 := by
    simpa [Complex.real_smul] using congrArg Complex.im hsum
  have hdet : orient2D a b c = (b - a).re * (c - a).im - (b - a).im * (c - a).re :=
    orient2D_def a b c
  have hg1 : g j1 = 0 := by
    have hmul : g j1 * orient2D a b c = 0 := by
      rw [hdet]; linear_combination (c - a).im * hre - (c - a).re * him
    exact (mul_eq_zero.mp hmul).resolve_right h
  have hg2 : g j2 = 0 := by
    have hmul : g j2 * orient2D a b c = 0 := by
      rw [hdet]; linear_combination (b - a).re * him - (b - a).im * hre
    exact (mul_eq_zero.mp hmul).resolve_right h
  rcases i with ⟨⟨v, hv⟩, hne⟩
  interval_cases v
  · exact absurd rfl hne
  · exact hg1
  · exact hg2

/-- Concrete non-planar 2-face roof `PolyhedralTerrain` over the right triangle `Δ(0, 2, 2I)`
split along the ridge `[0, 1 + I]` into faces `Δ(0, 2, 1 + I)` and `Δ(0, 1 + I, 2I)` with
piecewise-affine height `height z = min z.re z.im`. -/
theorem exists_twoFaceRoof_terrain :
    ∃ T : PolyhedralTerrain,
      T.base.numFaces = 2 ∧
      T.base.outer.region = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 2} ∧
      T.height 0 = 0 ∧ T.height 2 = 0 ∧ T.height (2 * Complex.I) = 0 ∧
      T.height (1 + Complex.I) = 1 := by
  let ptsOut : Fin 3 → ℂ := ![0, (2 : ℂ), (2 : ℂ) * Complex.I]
  let pts0 : Fin 3 → ℂ := ![0, (2 : ℂ), 1 + Complex.I]
  let pts1 : Fin 3 → ℂ := ![0, 1 + Complex.I, (2 : ℂ) * Complex.I]
  have horiOut : 0 < orient2D (0 : ℂ) 2 (2 * Complex.I) := by rw [orient2D_def]; norm_num
  have hori0 : 0 < orient2D (0 : ℂ) 2 (1 + Complex.I) := by rw [orient2D_def]; norm_num
  have hori1 : 0 < orient2D (0 : ℂ) (1 + Complex.I) (2 * Complex.I) := by
    rw [orient2D_def]; norm_num
  let triOut : Affine.Triangle ℝ ℂ := ⟨ptsOut, affineIndependent_of_orient2D_ne_zero horiOut.ne'⟩
  let tri0 : Affine.Triangle ℝ ℂ := ⟨pts0, affineIndependent_of_orient2D_ne_zero hori0.ne'⟩
  let tri1 : Affine.Triangle ℝ ℂ := ⟨pts1, affineIndependent_of_orient2D_ne_zero hori1.ne'⟩
  let Q : SimplePolygonDomain := ⟨triOut.toSimplePolygon⟩
  have hQ_bd : ∀ z ∈ Q.boundary,
      0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 2 ∧ (z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 2) := by
    intro z hz
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary] at hz
    have hto : Q.poly.toPolygon = triOut.toPolygon :=
      Affine.Triangle.toSimplePolygon_toPolygon triOut
    rw [hto] at hz
    change z ∈ ⋃ j : Fin 3, triOut.toPolygon.edgeSet ℝ j at hz
    obtain ⟨idx, hk'⟩ := Set.mem_iUnion.mp hz
    have hre_s : ∀ (a b : ℝ) (u v : ℂ), (a • u + b • v).re = a * u.re + b * v.re :=
      fun _ _ _ _ ↦ by simp [Complex.real_smul]
    have him_s : ∀ (a b : ℝ) (u v : ℂ), (a • u + b • v).im = a * u.im + b * v.im :=
      fun _ _ _ _ ↦ by simp [Complex.real_smul]
    fin_cases idx
    · change z ∈ affineSegment ℝ (ptsOut 0) (ptsOut 1) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_, Or.inr (Or.inl ?_)⟩ <;> simp [ptsOut] <;> linarith
    · change z ∈ affineSegment ℝ (ptsOut 1) (ptsOut 2) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_, Or.inr (Or.inr ?_)⟩ <;> simp [ptsOut] <;> linarith
    · change z ∈ affineSegment ℝ (ptsOut 2) (ptsOut 0) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> simp [ptsOut] <;> linarith
  have hQ_bd_rev : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → z.re + z.im ≤ 2 →
      (z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 2) → z ∈ Q.boundary := by
    intro z hre him hsum htight
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
    have hto : Q.poly.toPolygon = triOut.toPolygon :=
      Affine.Triangle.toSimplePolygon_toPolygon triOut
    rw [hto]
    rcases htight with h0 | h0 | h2
    · refine Set.mem_iUnion.mpr ⟨(2 : Fin 3), ?_⟩
      change z ∈ affineSegment ℝ (ptsOut 2) (ptsOut 0)
      rw [affineSegment_eq_segment]
      refine ⟨z.im / 2, 1 - z.im / 2, by linarith, by linarith, by ring, ?_⟩
      apply Complex.ext <;> simp [ptsOut, Complex.real_smul, h0]
    · refine Set.mem_iUnion.mpr ⟨(0 : Fin 3), ?_⟩
      change z ∈ affineSegment ℝ (ptsOut 0) (ptsOut 1)
      rw [affineSegment_eq_segment]
      refine ⟨1 - z.re / 2, z.re / 2, by linarith, by linarith, by ring, ?_⟩
      apply Complex.ext <;> simp [ptsOut, Complex.real_smul, h0]
    · refine Set.mem_iUnion.mpr ⟨(1 : Fin 3), ?_⟩
      change z ∈ affineSegment ℝ (ptsOut 1) (ptsOut 2)
      rw [affineSegment_eq_segment]
      refine ⟨1 - z.im / 2, z.im / 2, by linarith, by linarith, by ring, ?_⟩
      apply Complex.ext
      · simp [ptsOut, Complex.real_smul]; linarith
      · simp [ptsOut, Complex.real_smul]
  let U_in : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 2}
  let E_out : Set ℂ := {z : ℂ | z.re < 0 ∨ z.im < 0 ∨ 2 < z.re + z.im}
  have hstrict_comb : ∀ {a b x y c : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      x < c → y < c → a * x + b * y < c := by
    intro a b x y c ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha'
      have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  have hU_disj : Disjoint U_in Q.boundary := by
    rw [Set.disjoint_left]; intro z hzU hzbd
    rcases (hQ_bd z hzbd).2.2.2 with h | h | h <;> linarith [hzU.1, hzU.2.1, hzU.2.2]
  have hE_disj : Disjoint E_out Q.boundary := by
    rw [Set.disjoint_left]; intro z hzE hzbd
    have hp := hQ_bd z hzbd
    rcases hzE with h | h | h <;> linarith [hp.1, hp.2.1, hp.2.2.1]
  have hU_conv : Convex ℝ U_in := by
    intro x hx y hy a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; linarith [hstrict_comb ha hb hab (neg_lt_zero.mpr hx.1) (neg_lt_zero.mpr hy.1)]
    · rw [him]; linarith [hstrict_comb ha hb hab (neg_lt_zero.mpr hx.2.1) (neg_lt_zero.mpr hy.2.1)]
    · rw [hre, him]; linarith [hstrict_comb ha hb hab hx.2.2 hy.2.2]
  have hE_preconn : IsPreconnected E_out := by
    let E1 : Set ℂ := {z : ℂ | z.re < 0}
    let E2 : Set ℂ := {z : ℂ | z.im < 0}
    let E3 : Set ℂ := {z : ℂ | 2 < z.re + z.im}
    have hE_eq : E_out = (E1 ∪ E2) ∪ E3 := by ext z; simp [E_out, E1, E2, E3, or_assoc]
    have h1 : IsPreconnected E1 := (show Convex ℝ E1 from fun x hx y hy a b ha hb hab ↦ by
      change (a • x + b • y).re < 0
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
      rw [hre]; exact hstrict_comb ha hb hab hx hy).isPreconnected
    have h2 : IsPreconnected E2 := (show Convex ℝ E2 from fun x hx y hy a b ha hb hab ↦ by
      change (a • x + b • y).im < 0
      have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
      rw [him]; exact hstrict_comb ha hb hab hx hy).isPreconnected
    have h3 : IsPreconnected E3 := (show Convex ℝ E3 from fun x hx y hy a b ha hb hab ↦ by
      change 2 < (a • x + b • y).re + (a • x + b • y).im
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
      have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
      have hlt := hstrict_comb ha hb hab
        (show -(x.re + x.im) < -2 by linarith [show 2 < x.re + x.im from hx])
        (show -(y.re + y.im) < -2 by linarith [show 2 < y.re + y.im from hy])
      rw [hre, him]; linarith).isPreconnected
    have h12 : IsPreconnected (E1 ∪ E2) :=
      h1.union' ⟨(-1 - Complex.I : ℂ), by simp [E1], by simp [E2]⟩ h2
    rw [hE_eq]
    exact h12.union' ⟨(10 - Complex.I : ℂ), Or.inr (by simp [E2]),
      by change 2 < (10 - Complex.I : ℂ).re + (10 - Complex.I : ℂ).im; simp; norm_num⟩ h3
  have hE_out : E_out ⊆ TauCeti.jordanOutside Q.boundary := by
    rcases Q.isJordanCurve_boundary.subset_jordanInside_or_jordanOutside
      hE_preconn hE_disj with hin | hout
    · exfalso
      obtain ⟨R, hR⟩ := Q.isJordanCurve_boundary.isBounded_jordanInside.subset_closedBall 0
      let w : ℂ := -((max R 0 + 1 : ℝ) : ℂ)
      have hw_ball : dist w 0 ≤ R := hR (hin (Or.inl (by simp [w])))
      have hdist : dist w 0 = max R 0 + 1 := by
        rw [Complex.dist_eq, sub_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [le_max_right R 0])]
      linarith [le_max_left R 0]
    · exact hout
  have hU_in : U_in ⊆ TauCeti.jordanInside Q.boundary := by
    rcases Q.isJordanCurve_boundary.subset_jordanInside_or_jordanOutside
      hU_conv.isPreconnected hU_disj with hin | hout
    · exact hin
    · exfalso
      obtain ⟨z₀, hz₀⟩ := Q.isJordanCurve_boundary.jordanInside_nonempty
      have hz_not_bd : z₀ ∉ Q.boundary :=
        Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz₀
      have hz_not_out : z₀ ∉ TauCeti.jordanOutside Q.boundary :=
        fun ho ↦ TauCeti.mem_jordanOutside_iff.mp ho (TauCeti.jordanInside_subset_filledHull _ hz₀)
      have hz_not_U : z₀ ∉ U_in := fun hU ↦ hz_not_out (hout hU)
      have hz_not_E : z₀ ∉ E_out := fun hE ↦ hz_not_out (hE_out hE)
      have hge0 : 0 ≤ z₀.re ∧ 0 ≤ z₀.im ∧ z₀.re + z₀.im ≤ 2 := by
        simp only [E_out, Set.mem_ofPred_eq, not_or, not_lt] at hz_not_E; exact hz_not_E
      have htight : z₀.re = 0 ∨ z₀.im = 0 ∨ z₀.re + z₀.im = 2 := by
        simp only [U_in, Set.mem_ofPred_eq, not_and, not_lt] at hz_not_U
        by_cases h1 : z₀.re = 0
        · exact Or.inl h1
        · by_cases h2 : z₀.im = 0
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (le_antisymm hge0.2.2
              (hz_not_U (lt_of_le_of_ne hge0.1 (Ne.symm h1))
                (lt_of_le_of_ne hge0.2.1 (Ne.symm h2)))))
      exact hz_not_bd (hQ_bd_rev z₀ hge0.1 hge0.2.1 hge0.2.2 htight)
  have hQ_reg : Q.region = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 2} := by
    ext z; rw [SimplePolygonDomain.region_eq_filledHull]
    constructor
    · intro hz
      by_contra hnot
      have hzE : z ∈ E_out := by
        simp only [E_out, Set.mem_ofPred_eq]
        simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
        by_cases h1 : z.re < 0
        · exact Or.inl h1
        · by_cases h2 : z.im < 0
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hnot (not_lt.mp h1) (not_lt.mp h2)))
      exact TauCeti.mem_jordanOutside_iff.mp (hE_out hzE) hz
    · rintro ⟨hre, him, hsum⟩
      by_cases hU : z ∈ U_in
      · exact TauCeti.jordanInside_subset_filledHull _ (hU_in hU)
      · have htight : z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 2 := by
          simp only [U_in, Set.mem_ofPred_eq, not_and, not_lt] at hU
          by_cases h1 : z.re = 0
          · exact Or.inl h1
          · by_cases h2 : z.im = 0
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (le_antisymm hsum
                (hU (lt_of_le_of_ne hre (Ne.symm h1)) (lt_of_le_of_ne him (Ne.symm h2)))))
        exact TauCeti.subset_filledHull (hQ_bd_rev z hre him hsum htight)
  have hrange0 : Set.range tri0.points = ({0, (2 : ℂ), 1 + Complex.I} : Set ℂ) := by
    ext z; simp only [tri0, pts0, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hrange1 : Set.range tri1.points = ({0, 1 + Complex.I, (2 : ℂ) * Complex.I} : Set ℂ) := by
    ext z; simp only [tri1, pts1, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hface0_eq : convexHull ℝ (Set.range tri0.points) =
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ z.re ∧ z.re + z.im ≤ 2} := by
    rw [hrange0, ← closedTri_eq_convexHull hori0]
    ext z
    simp only [mem_closedTri_iff, orient2D_def, Set.mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, sub_zero]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
  have hface1_eq : convexHull ℝ (Set.range tri1.points) =
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ z.im ∧ z.re + z.im ≤ 2} := by
    rw [hrange1, ← closedTri_eq_convexHull hori1]
    ext z
    simp only [mem_closedTri_iff, orient2D_def, Set.mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.mul_im, sub_zero]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
  have hinter01 : convexHull ℝ (Set.range tri0.points) ∩ convexHull ℝ (Set.range tri1.points) =
      convexHull ℝ (Set.range tri0.points ∩ Set.range tri1.points) := by
    have hinter_v : Set.range tri0.points ∩ Set.range tri1.points =
        ({0, 1 + Complex.I} : Set ℂ) := by
      rw [hrange0, hrange1]
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · exact Or.inl rfl
        · exfalso; rcases h with h | h | h <;> (have := congrArg Complex.re h; norm_num at this)
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> simp
    rw [hface0_eq, hface1_eq, hinter_v, convexHull_pair, segment_eq_image]
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨⟨him, hle1, hsum⟩, ⟨hre, hle2, _⟩⟩
      have heq : z.re = z.im := le_antisymm hle2 hle1
      refine ⟨z.re, ⟨hre, by linarith⟩, ?_⟩
      apply Complex.ext <;> simp [Complex.real_smul, heq]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [smul_zero, zero_add, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  have hrange_ne : Set.range tri0.points ≠ Set.range tri1.points := by
    intro hEq
    have hmem : (2 : ℂ) ∈ Set.range tri1.points := by rw [← hEq, hrange0]; simp
    rw [hrange1] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> (have := congrArg Complex.re h; norm_num at this)
  let facesFun : Fin 2 → Affine.Triangle ℝ ℂ := ![tri0, tri1]
  let base : TriangulatedConvexPolygon :=
    { outer := Q
      convex_domain := by
        rw [hQ_reg]
        intro x hx y hy a b ha hb hab
        have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
        have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
        refine ⟨by rw [hre]; nlinarith [hx.1, hy.1], by rw [him]; nlinarith [hx.2.1, hy.2.1],
          by rw [hre, him]; nlinarith [hx.2.2, hy.2.2]⟩
      numFaces := 2
      numFaces_pos := by decide
      faces := facesFun
      faces_injective := by
        intro i j hEq
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hEq hrange_ne
        · exact absurd hEq.symm hrange_ne
        · rfl
      cover := by
        rw [hQ_reg]
        ext z
        simp only [Set.mem_iUnion, Fin.exists_fin_two, facesFun, Matrix.cons_val_zero,
          Matrix.cons_val_one, hface0_eq, hface1_eq, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hre, him, hsum⟩
          rcases le_total z.im z.re with h | h
          · exact Or.inl ⟨him, h, hsum⟩
          · exact Or.inr ⟨hre, h, hsum⟩
        · rintro (⟨him, hle, hsum⟩ | ⟨hre, hle, hsum⟩)
          · exact ⟨him.trans hle, him, hsum⟩
          · exact ⟨hre, hre.trans hle, hsum⟩
      inter_eq := by
        intro i j
        fin_cases i <;> fin_cases j
        · simp
        · exact hinter01
        · change convexHull ℝ (Set.range tri1.points) ∩ convexHull ℝ (Set.range tri0.points) =
            convexHull ℝ (Set.range tri1.points ∩ Set.range tri0.points)
          rw [Set.inter_comm, Set.inter_comm (Set.range tri1.points)]
          exact hinter01
        · simp }
  let T : PolyhedralTerrain :=
    { base := base
      height := fun z ↦ min z.re z.im
      affineOn_faces := by
        intro i
        fin_cases i
        · refine ⟨Complex.imCLM.toLinearMap, 0, fun z hz ↦ ?_⟩
          rw [base.faceSet_eq_convexHull] at hz
          change z ∈ convexHull ℝ (Set.range tri0.points) at hz
          rw [hface0_eq] at hz
          simp only [ContinuousLinearMap.coe_coe, Complex.imCLM_apply, add_zero]
          exact min_eq_right hz.2.1
        · refine ⟨Complex.reCLM.toLinearMap, 0, fun z hz ↦ ?_⟩
          rw [base.faceSet_eq_convexHull] at hz
          change z ∈ convexHull ℝ (Set.range tri1.points) at hz
          rw [hface1_eq] at hz
          simp only [ContinuousLinearMap.coe_coe, Complex.reCLM_apply, add_zero]
          exact min_eq_left hz.2.1 }
  refine ⟨T, rfl, hQ_reg, ?_, ?_, ?_, ?_⟩ <;> simp [T]

/-- **Concrete non-degenerate joint witness for Theorems 4, 5, and 6**:
on the non-planar 2-face roof terrain `T` over `Δ(0, 2, 2I)`, with `5` distinct weighted points
(`0, 2, 2I, 1 + I, 1`), `k = 1`, and `ε = 1 / 2`, simultaneously produces a balanced sp-separator
(Theorem 4), a `(1, 12 + 1/2, w)`-VFTSWP (Theorem 5), and a `(1, 6 + 1/2, w)`-VFTSWP (Theorem 6). -/
theorem terrain_vftswp_roof_witness :
    ∃ (T : PolyhedralTerrain) (S : Finset ↥T.surface) (w : ↥S → ℝ)
      (_sep : TerrainBalancedSpSeparator T S) (G₁ G₂ : SimpleGraph ↥S),
      T.base.numFaces = 2 ∧
      S.card = 5 ∧
      (∀ x : ↥S, 0 ≤ w x) ∧
      IsVFTSWP G₁ (fun a b ↦ T.geodesicDist a.1 b.1) w 1 (12 + 1 / 2) ∧
      IsVFTSWP G₂ (fun a b ↦ T.geodesicDist a.1 b.1) w 1 (6 + 1 / 2) ∧
      (∀ [Fintype G₁.edgeSet],
        (G₁.edgeFinset.card : ℝ) ≤
          5580 * (1 / (1 / 2 : ℝ) ^ 2) * (1 : ℝ) * (5 : ℝ) * (Real.log 5 + 1)) ∧
      (∀ [Fintype G₂.edgeSet],
        (G₂.edgeFinset.card : ℝ) ≤
          17640 * (1 : ℝ) * (5 : ℝ) * (Real.log 5 + 1) ^ 2) := by
  classical
  obtain ⟨T, hnum, hreg, _, _, _, _⟩ := exists_twoFaceRoof_terrain
  have hmem : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → z.re + z.im ≤ 2 → z ∈ T.base.outer.region :=
    fun z h1 h2 h3 ↦ hreg.symm ▸ ⟨h1, h2, h3⟩
  let p0 : ↥T.surface := T.homeomorphBase ⟨0, hmem 0 (by norm_num) (by norm_num) (by norm_num)⟩
  let p1 : ↥T.surface := T.homeomorphBase ⟨2, hmem 2 (by norm_num) (by norm_num) (by norm_num)⟩
  let p2 : ↥T.surface := T.homeomorphBase ⟨2 * Complex.I,
    hmem (2 * Complex.I) (by norm_num) (by norm_num) (by norm_num)⟩
  let p3 : ↥T.surface := T.homeomorphBase ⟨1 + Complex.I,
    hmem (1 + Complex.I) (by norm_num) (by norm_num) (by norm_num)⟩
  let p4 : ↥T.surface := T.homeomorphBase ⟨1, hmem 1 (by norm_num) (by norm_num) (by norm_num)⟩
  let S : Finset ↥T.surface := {p0, p1, p2, p3, p4}
  have hne : ∀ {z₁ z₂ : ℂ} (h₁ : z₁ ∈ T.base.outer.region) (h₂ : z₂ ∈ T.base.outer.region),
      z₁ ≠ z₂ → T.homeomorphBase ⟨z₁, h₁⟩ ≠ T.homeomorphBase ⟨z₂, h₂⟩ := fun _ _ hne hEq ↦
    hne (congrArg Subtype.val (T.homeomorphBase.injective hEq))
  have h01 : p0 ≠ p1 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h02 : p0 ≠ p2 := hne _ _ (by intro h; have := congrArg Complex.im h; norm_num at this)
  have h03 : p0 ≠ p3 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h04 : p0 ≠ p4 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h12 : p1 ≠ p2 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h13 : p1 ≠ p3 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h14 : p1 ≠ p4 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h23 : p2 ≠ p3 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h24 : p2 ≠ p4 := hne _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)
  have h34 : p3 ≠ p4 := hne _ _ (by intro h; have := congrArg Complex.im h; norm_num at this)
  have hS_card : S.card = 5 := by
    simp [S, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  let w : ↥S → ℝ := fun x ↦ (projFromR3 x.1.1).re + (projFromR3 x.1.1).im + 1
  have hw : ∀ x : ↥S, 0 ≤ w x := by
    intro x
    have hx := (T.proj_mem_base x.1).1
    rw [hreg] at hx
    dsimp only [w]
    linarith [hx.1, hx.2.1]
  obtain ⟨sep⟩ := terrain_balanced_sp_separator T S (by omega)
  obtain ⟨G₁, hG₁v, hG₁c⟩ :=
    terrain_vftswp_algo4_of_pos T S w hw (k := 1) le_rfl (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨G₂, hG₂v, hG₂c⟩ :=
    terrain_vftswp_algo5_of_pos T S w hw (k := 1) le_rfl (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨T, S, w, sep, G₁, G₂, hnum, hS_card, hw, hG₁v, hG₂v, ?_, ?_⟩
  · intro _; have h := hG₁c; rw [hS_card] at h; simpa using h
  · intro _; have h := hG₂c; rw [hS_card] at h; simpa using h

end ConcreteWitness

end Papers.arxiv_2103_05931
