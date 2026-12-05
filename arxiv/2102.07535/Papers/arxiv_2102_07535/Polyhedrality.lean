module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Papers.arxiv_2102_07535.Symmetry
public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedrality and Representation Theory of the Holographic Entropy Cone

Formalization of Sections 2.1–2.2 of Avis and Hernández-Cuenca (2021),
*On the foundations and extremal structure of the holographic entropy cone* (`arXiv:2102.07535`),
under standard Lean axioms:
- Minimal min-cuts `IsMinCut`, `IsMinimalMinCut`, `minimalMinCut`, and Theorem 1 (`basic`):
  uniqueness (`existsUnique_isMinimalMinCut`), nesting (`minimalMinCut_subset_iff`),
  disjointness (`minimalMinCut_disjoint_iff`), and compression to $K_{m+1}$
  (`exists_compression_minimalMinCutUnion`).
- Pairwise intersecting antichains and upper sets (`intersectingAntichains`,
  `intersectingAntichainCount` $M(n)$, `intersectingUpperSets`), exact values for $n = 1, 2, 3$,
  combinatorial bounds on $M(n)$, and Corollary 1 (`cor:bound`): uniform realizability in $K_{M(n)}$
  (`isRealizableIn_intersectingAntichainCount`) and the minimal graph size `minRealizationNum`
  $m(n) \le M(n) \le 2^{2^n - 1}$.
- Polyhedrality of $H_{N,n}$ (`hecBoundCone_fg`) via min-cut chambers and Minkowski–Weyl duality,
  and Corollary 2 (`cor:convex`): $H_n = H_{m(n), n}$ is finitely generated (`hecCone_fg`) and
  dually finitely generated (`hecCone_dualFG`).
- Proposition 2 (`H-V`): extremal-ray transfer (`isExtremalRayGen_of_le_of_mem`), the sharp
  equal-span repair of facet transfer (`isFacetOf_of_le_of_linearSpan_eq`), an explicit
  3-dimensional counterexample without equal span (`prop_H_counterexample_without_equal_span`),
  and the inner/outer $H$-$V$ matching characterization (`eq_of_extremalRayGen_subset_rays_iff`).
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators PointedCone

/-! ### 1. Minimal min-cuts and Theorem 1 -/

/-- A vertex subset $W \subseteq [N]$ is a minimum cut for terminal set $I$ under weights $w$
if it is a cut for $I$ whose weight attains `minCutWeight h w I`. -/
def IsMinCut {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n) (W : Finset (Fin N)) : Prop :=
  IsCutFor h I W ∧ cutWeight w W = minCutWeight h w I

/-- Definitional unfolding of `IsMinCut`. -/
theorem isMinCut_def {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n) (W : Finset (Fin N)) :
    IsMinCut h w I W = (IsCutFor h I W ∧ cutWeight w W = minCutWeight h w I) := by rfl

/-- Characterization of `IsMinCut`. -/
theorem isMinCut_iff {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n)
    (W : Finset (Fin N)) :
    IsMinCut h w I W ↔ IsCutFor h I W ∧ cutWeight w W = minCutWeight h w I := by rfl

/-- A vertex subset $W \subseteq [N]$ is an inclusion-minimal minimum cut for $I$ under $w$. -/
def IsMinimalMinCut {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n)
    (W : Finset (Fin N)) : Prop :=
  IsMinCut h w I W ∧ ∀ W', IsMinCut h w I W' → W' ⊆ W → W' = W

/-- Definitional unfolding of `IsMinimalMinCut`. -/
theorem isMinimalMinCut_def {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n)
    (W : Finset (Fin N)) :
    IsMinimalMinCut h w I W =
      (IsMinCut h w I W ∧ ∀ W', IsMinCut h w I W' → W' ⊆ W → W' = W) := by rfl

/-- Characterization of `IsMinimalMinCut`. -/
theorem isMinimalMinCut_iff {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n)
    (W : Finset (Fin N)) :
    IsMinimalMinCut h w I W ↔
      IsMinCut h w I W ∧ ∀ W', IsMinCut h w I W' → W' ⊆ W → W' = W := by rfl

private lemma isCutFor_inter_of_subset {n N : ℕ} {h : n < N} {I J : TermSet n}
    {W₁ W₂ : Finset (Fin N)} (hIJ : I.1 ⊆ J.1) (hW₁ : IsCutFor h I W₁) (hW₂ : IsCutFor h J W₂) :
    IsCutFor h I (W₁ ∩ W₂) := by
  refine ⟨by simp [hW₁.1], fun i ↦ ?_⟩
  simp only [Finset.mem_inter, hW₁.2 i, hW₂.2 i]
  exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, hIJ hi⟩⟩

private lemma isCutFor_union_of_subset {n N : ℕ} {h : n < N} {I J : TermSet n}
    {W₁ W₂ : Finset (Fin N)} (hIJ : I.1 ⊆ J.1) (hW₁ : IsCutFor h I W₁) (hW₂ : IsCutFor h J W₂) :
    IsCutFor h J (W₁ ∪ W₂) := by
  refine ⟨by simp [hW₁.1, hW₂.1], fun i ↦ ?_⟩
  simp only [Finset.mem_union, hW₁.2 i, hW₂.2 i]
  exact ⟨fun hi ↦ hi.elim (fun h1 ↦ hIJ h1) id, fun hi ↦ Or.inr hi⟩

private lemma isMinCut_inter_of_subset {n N : ℕ} {h : n < N} {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) {I J : TermSet n} {W₁ W₂ : Finset (Fin N)} (hIJ : I.1 ⊆ J.1)
    (hW₁ : IsMinCut h w I W₁) (hW₂ : IsMinCut h w J W₂) :
    IsMinCut h w I (W₁ ∩ W₂) := by
  have hI : IsCutFor h I (W₁ ∩ W₂) := isCutFor_inter_of_subset hIJ hW₁.1 hW₂.1
  have hU : IsCutFor h J (W₁ ∪ W₂) := isCutFor_union_of_subset hIJ hW₁.1 hW₂.1
  have hle1 : minCutWeight h w I ≤ cutWeight w (W₁ ∩ W₂) := minCutWeight_le h w hI
  have hle2 : minCutWeight h w J ≤ cutWeight w (W₁ ∪ W₂) := minCutWeight_le h w hU
  have hsub := cutWeight_submodular hw W₁ W₂
  refine ⟨hI, ?_⟩
  linarith [hW₁.2, hW₂.2]

/-- **Theorem 1(a) (`thm:unique`)**: Every non-empty terminal subset $I \subseteq [n]$ has a unique
inclusion-minimal minimum cut $W_I$ under nonnegative edge weights. -/
theorem existsUnique_isMinimalMinCut {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I : TermSet n) :
    ∃! W : Finset (Fin N), IsMinimalMinCut h w I W := by
  classical
  let S : Finset (Finset (Fin N)) := Finset.univ.filter fun W ↦ IsMinCut h w I W
  have hSne : S.Nonempty := by
    obtain ⟨W, hW, hEq⟩ := exists_cut_eq_minCutWeight h w I
    exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW, hEq⟩⟩
  obtain ⟨W₀, hW₀S, hW₀min⟩ := Finset.exists_min_image S Finset.card hSne
  have hW₀mc : IsMinCut h w I W₀ := (Finset.mem_filter.mp hW₀S).2
  have hW₀ : IsMinimalMinCut h w I W₀ := by
    refine ⟨hW₀mc, fun W' hW' hsub ↦ ?_⟩
    have hle : W₀.card ≤ W'.card :=
      hW₀min W' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'⟩)
    exact Finset.eq_of_subset_of_card_le hsub hle
  refine ⟨W₀, hW₀, fun W hW ↦ ?_⟩
  have hinter : IsMinCut h w I (W ∩ W₀) :=
    isMinCut_inter_of_subset hw (Finset.Subset.refl I.1) hW.1 hW₀.1
  have h1 : W ∩ W₀ = W := hW.2 (W ∩ W₀) hinter Finset.inter_subset_left
  have h2 : W ∩ W₀ = W₀ := hW₀.2 (W ∩ W₀) hinter Finset.inter_subset_right
  exact h1.symm.trans h2

/-- The unique minimal min-cut $W_I$ of terminal subset $I$ in $(K_N, w)$. -/
noncomputable def minimalMinCut {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I : TermSet n) : Finset (Fin N) :=
  (existsUnique_isMinimalMinCut h hw I).choose

/-- `minimalMinCut h hw I` is a minimal min-cut for $I$. -/
theorem minimalMinCut_isMinimalMinCut {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I : TermSet n) :
    IsMinimalMinCut h w I (minimalMinCut h hw I) :=
  (existsUnique_isMinimalMinCut h hw I).choose_spec.1

/-- `minimalMinCut h hw I` is a min-cut for $I$. -/
theorem minimalMinCut_isMinCut {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I : TermSet n) :
    IsMinCut h w I (minimalMinCut h hw I) :=
  (minimalMinCut_isMinimalMinCut h hw I).1

/-- `minimalMinCut h hw I` is a cut for $I$. -/
theorem minimalMinCut_isCutFor {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I : TermSet n) :
    IsCutFor h I (minimalMinCut h hw I) :=
  (minimalMinCut_isMinCut h hw I).1

/-- The cut weight of `minimalMinCut h hw I` equals `minCutWeight h w I`. -/
@[simp] theorem cutWeight_minimalMinCut {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I : TermSet n) :
    cutWeight w (minimalMinCut h hw I) = minCutWeight h w I :=
  (minimalMinCut_isMinCut h hw I).2

/-- Uniqueness characterization: any minimal min-cut equals `minimalMinCut`. -/
theorem eq_minimalMinCut_of_isMinimalMinCut {n N : ℕ} {h : n < N} {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) {I : TermSet n} {W : Finset (Fin N)}
    (hW : IsMinimalMinCut h w I W) : W = minimalMinCut h hw I :=
  (existsUnique_isMinimalMinCut h hw I).choose_spec.2 W hW

/-- The minimal min-cut $W_I$ is contained in every min-cut $W$ for $I$. -/
theorem minimalMinCut_subset_of_isMinCut {n N : ℕ} {h : n < N} {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) {I : TermSet n} {W : Finset (Fin N)}
    (hW : IsMinCut h w I W) : minimalMinCut h hw I ⊆ W := by
  have hinter : IsMinCut h w I (minimalMinCut h hw I ∩ W) :=
    isMinCut_inter_of_subset hw (Finset.Subset.refl I.1) (minimalMinCut_isMinCut h hw I) hW
  have heq := (minimalMinCut_isMinimalMinCut h hw I).2 _ hinter Finset.inter_subset_left
  exact heq ▸ Finset.inter_subset_right

/-- **Theorem 1(b) (`thm:nest`)**: Minimal min-cuts preserve and reflect inclusion:
$I \subseteq J \iff W_I \subseteq W_J$. -/
theorem minimalMinCut_subset_iff {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I J : TermSet n) :
    I.1 ⊆ J.1 ↔ minimalMinCut h hw I ⊆ minimalMinCut h hw J := by
  constructor
  · intro hIJ
    have hinter : IsMinCut h w I (minimalMinCut h hw I ∩ minimalMinCut h hw J) :=
      isMinCut_inter_of_subset hw hIJ (minimalMinCut_isMinCut h hw I)
        (minimalMinCut_isMinCut h hw J)
    have heq := (minimalMinCut_isMinimalMinCut h hw I).2 _ hinter Finset.inter_subset_left
    exact heq ▸ Finset.inter_subset_right
  · intro hsub i hi
    have hmem : termVert h i ∈ minimalMinCut h hw I :=
      ((minimalMinCut_isCutFor h hw I).2 i).mpr hi
    exact ((minimalMinCut_isCutFor h hw J).2 i).mp (hsub hmem)

/-- **Theorem 1(c) (`thm:dist`)**: Minimal min-cuts preserve and reflect disjointness:
$I \cap J = \varnothing \iff W_I \cap W_J = \varnothing$. -/
theorem minimalMinCut_disjoint_iff {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (I J : TermSet n) :
    Disjoint I.1 J.1 ↔ Disjoint (minimalMinCut h hw I) (minimalMinCut h hw J) := by
  constructor
  · intro hdisj
    set W₁ := minimalMinCut h hw I
    set W₂ := minimalMinCut h hw J
    have hW₁ : IsCutFor h I W₁ := minimalMinCut_isCutFor h hw I
    have hW₂ : IsCutFor h J W₂ := minimalMinCut_isCutFor h hw J
    have hD₁ : IsCutFor h I (W₁ \ W₂) := by
      refine ⟨by simp [hW₁.1], fun i ↦ ?_⟩
      simp only [Finset.mem_sdiff, hW₁.2 i, hW₂.2 i]
      exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, Finset.disjoint_left.mp hdisj hi⟩⟩
    have hD₂ : IsCutFor h J (W₂ \ W₁) := by
      refine ⟨by simp [hW₂.1], fun i ↦ ?_⟩
      simp only [Finset.mem_sdiff, hW₂.2 i, hW₁.2 i]
      exact ⟨fun hj ↦ hj.1, fun hj ↦ ⟨hj, Finset.disjoint_right.mp hdisj hj⟩⟩
    have hle1 : minCutWeight h w I ≤ cutWeight w (W₁ \ W₂) := minCutWeight_le h w hD₁
    have hle2 : minCutWeight h w J ≤ cutWeight w (W₂ \ W₁) := minCutWeight_le h w hD₂
    have hsub := cutWeight_symm_submodular hw W₁ W₂
    have hmc : IsMinCut h w I (W₁ \ W₂) :=
      ⟨hD₁, by linarith [cutWeight_minimalMinCut h hw I, cutWeight_minimalMinCut h hw J]⟩
    have heq : W₁ \ W₂ = W₁ :=
      (minimalMinCut_isMinimalMinCut h hw I).2 (W₁ \ W₂) hmc Finset.sdiff_subset
    exact Finset.sdiff_eq_self_iff_disjoint.mp heq
  · intro hdisj
    refine Finset.disjoint_left.mpr fun i hiI hiJ ↦ ?_
    have h1 : termVert h i ∈ minimalMinCut h hw I :=
      ((minimalMinCut_isCutFor h hw I).2 i).mpr hiI
    have h2 : termVert h i ∈ minimalMinCut h hw J :=
      ((minimalMinCut_isCutFor h hw J).2 i).mpr hiJ
    exact Finset.disjoint_left.mp hdisj h1 h2

/-- Contraction lemma: any vertex map `g : Fin N → Fin M` preserving terminals and the sink
such that every minimal min-cut $W_I$ is saturated by `g` preserves both the $S$-vector and
all minimal min-cuts under `contractWeight g w`. -/
private lemma contractWeight_preserves_sVec_and_minimalMinCuts
    {n N M : ℕ} (hN : n < N) (hM : n < M) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (g : Fin N → Fin M)
    (hsink : g (sinkVert (by omega)) = sinkVert (by omega))
    (hterm : ∀ i : Fin n, g (termVert hN i) = termVert hM i)
    (hsat : ∀ (I : TermSet n) (u v : Fin N),
      g u = g v → (u ∈ minimalMinCut hN hw I ↔ v ∈ minimalMinCut hN hw I)) :
    sVecOfWeight hM (contractWeight g w) = sVecOfWeight hN w ∧
      ∀ I : TermSet n,
        minimalMinCut hM (contractWeight_nonneg g hw) I =
          (minimalMinCut hN hw I).image g := by
  classical
  have hpre : ∀ (I : TermSet n),
      (Finset.univ.filter fun v : Fin N ↦ g v ∈ (minimalMinCut hN hw I).image g) =
        minimalMinCut hN hw I := by
    intro I
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ (hsat I u v heq).mp hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
  have hcut_pre : ∀ (I : TermSet n) (W' : Finset (Fin M)), IsCutFor hM I W' →
      IsCutFor hN I (Finset.univ.filter fun v : Fin N ↦ g v ∈ W') := by
    intro I W' hW'
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsink]
      exact hW'.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hterm i]
      exact hW'.2 i
  have hcut_img : ∀ I : TermSet n, IsCutFor hM I ((minimalMinCut hN hw I).image g) := by
    intro I
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Finset.mem_image, not_exists, not_and]
      intro u hu heq
      have h1 : sinkVert (by omega) ∈ minimalMinCut hN hw I :=
        (hsat I u (sinkVert (by omega)) (heq.trans hsink.symm)).mp hu
      exact (minimalMinCut_isCutFor hN hw I).1 h1
    · constructor
      · intro hmem
        have hv : termVert hN i ∈
            Finset.univ.filter (fun v : Fin N ↦ g v ∈ (minimalMinCut hN hw I).image g) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hterm i).symm ▸ hmem⟩
        rw [hpre I] at hv
        exact ((minimalMinCut_isCutFor hN hw I).2 i).mp hv
      · intro hi
        exact Finset.mem_image.mpr
          ⟨termVert hN i, ((minimalMinCut_isCutFor hN hw I).2 i).mpr hi, hterm i⟩
  have hmc_eq : ∀ I : TermSet n,
      minCutWeight hM (contractWeight g w) I = minCutWeight hN w I := by
    intro I
    apply le_antisymm
    · calc minCutWeight hM (contractWeight g w) I
          ≤ cutWeight (contractWeight g w) ((minimalMinCut hN hw I).image g) :=
            minCutWeight_le hM _ (hcut_img I)
        _ = cutWeight w (minimalMinCut hN hw I) := by
            rw [cutWeight_contractWeight g w, hpre I]
        _ = minCutWeight hN w I := cutWeight_minimalMinCut hN hw I
    · rw [le_minCutWeight_iff]
      intro W' hW'
      rw [cutWeight_contractWeight g w W']
      exact minCutWeight_le hN w (hcut_pre I W' hW')
  refine ⟨by ext I; simp only [sVecOfWeight_apply]; exact hmc_eq I, fun I ↦ ?_⟩
  symm
  refine eq_minimalMinCut_of_isMinimalMinCut (contractWeight_nonneg g hw) ⟨⟨hcut_img I, ?_⟩, ?_⟩
  · rw [cutWeight_contractWeight g w, hpre I, cutWeight_minimalMinCut hN hw I, hmc_eq I]
  · intro W' hW' hsub
    have hpre_mc : IsMinCut hN w I (Finset.univ.filter fun v : Fin N ↦ g v ∈ W') := by
      refine ⟨hcut_pre I W' hW'.1, ?_⟩
      rw [← cutWeight_contractWeight g w W', hW'.2, hmc_eq I]
    have hsubN : minimalMinCut hN hw I ⊆ Finset.univ.filter (fun v : Fin N ↦ g v ∈ W') :=
      minimalMinCut_subset_of_isMinCut hw hpre_mc
    refine Finset.Subset.antisymm hsub ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hsubN hu)).2

/-- The union $U = \bigcup_{\varnothing \ne I \subseteq [n]} W_I$ of all minimal min-cuts. -/
noncomputable def minimalMinCutUnion {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) : Finset (Fin N) :=
  Finset.univ.biUnion fun I : TermSet n ↦ minimalMinCut h hw I

/-- Every terminal belongs to the union of minimal min-cuts. -/
theorem termVert_mem_minimalMinCutUnion {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (i : Fin n) :
    termVert h i ∈ minimalMinCutUnion h hw := by
  refine Finset.mem_biUnion.mpr ⟨⟨{i}, Finset.singleton_nonempty i⟩, Finset.mem_univ _, ?_⟩
  exact ((minimalMinCut_isCutFor h hw ⟨{i}, Finset.singleton_nonempty i⟩).2 i).mpr
    (Finset.mem_singleton_self i)

/-- The sink never belongs to the union of minimal min-cuts. -/
theorem sinkVert_notMem_minimalMinCutUnion {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) :
    sinkVert (by omega) ∉ minimalMinCutUnion h hw := by
  simp only [minimalMinCutUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
  intro I
  exact (minimalMinCut_isCutFor h hw I).1

/-- The union of minimal min-cuts has cardinality at least $n$. -/
theorem le_card_minimalMinCutUnion {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) :
    n ≤ (minimalMinCutUnion h hw).card := by
  have hsub : (Finset.univ : Finset (Fin n)).image (termVert h) ⊆ minimalMinCutUnion h hw := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact termVert_mem_minimalMinCutUnion h hw i
  have hcard : ((Finset.univ : Finset (Fin n)).image (termVert h)).card = n := by
    rw [Finset.card_image_of_injective _ (termVert_injective h), Finset.card_univ, Fintype.card_fin]
  calc n = ((Finset.univ : Finset (Fin n)).image (termVert h)).card := hcard.symm
    _ ≤ (minimalMinCutUnion h hw).card := Finset.card_le_card hsub

/-- **Theorem 1(d) (`thm:bound`)**: Setting $m = |\bigcup_I W_I|$, there exist nonnegative edge
weights $w'$ on $K_{m+1}$ and a vertex contraction map $g : [N] \to [m+1]$ realizing the exact
same $S$-vector and representing every minimal min-cut $W_I$ as $g(W_I)$. -/
theorem exists_compression_minimalMinCutUnion {n N : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) :
    let m := (minimalMinCutUnion h hw).card
    have hm : n < m + 1 := Nat.lt_succ_of_le (le_card_minimalMinCutUnion h hw)
    ∃ (g : Fin N → Fin (m + 1)) (w' : Weight (m + 1)) (hw' : ∀ e, 0 ≤ w' e),
      sVecOfWeight hm w' = sVecOfWeight h w ∧
        ∀ I : TermSet n, minimalMinCut hm hw' I = (minimalMinCut h hw I).image g := by
  classical
  intro m hm
  let U := minimalMinCutUnion h hw
  let T : Finset (Fin N) := Finset.univ.image (termVert h)
  have hTU : T ⊆ U := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact termVert_mem_minimalMinCutUnion h hw i
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injective _ (termVert_injective h), Finset.card_univ, Fintype.card_fin]
  let B := U \ T
  have hBcard : B.card = m - n := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTU, hTcard]
  have hnm : n ≤ m := le_card_minimalMinCutUnion h hw
  let eB : B ≃ Fin B.card := B.equivFin
  let g : Fin N → Fin (m + 1) := fun v ↦
    if hv : v.1 < n then ⟨v.1, by omega⟩
    else if hvB : v ∈ B then ⟨n + (eB ⟨v, hvB⟩).1, by omega⟩
    else sinkVert (by omega)
  have hsink : g (sinkVert (by omega)) = sinkVert (by omega) := by
    have h1 : ¬ ((sinkVert (by omega : 0 < N)).1 < n) := by simp; omega
    have h2 : sinkVert (by omega) ∉ B := fun hB ↦
      sinkVert_notMem_minimalMinCutUnion h hw (Finset.mem_sdiff.mp hB).1
    simp only [g, h1, h2, ↓reduceDIte]
  have hterm : ∀ i : Fin n, g (termVert h i) = termVert hm i := by
    intro i
    apply Fin.ext
    simp [g, i.2]
  have hg_lt_m : ∀ v ∈ U, (g v).1 < m := by
    intro v hvU
    by_cases hv : v.1 < n
    · simp only [g, hv, ↓reduceDIte]; omega
    · have hvB : v ∈ B := by
        refine Finset.mem_sdiff.mpr ⟨hvU, ?_⟩
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        have := congrArg Fin.val hi
        simp only [termVert_val] at this
        omega
      simp only [g, hv, hvB, ↓reduceDIte]
      have := (eB ⟨v, hvB⟩).2
      omega
  have hg_notU : ∀ v, v ∉ U → g v = sinkVert (by omega) := by
    intro v hvU
    have h1 : ¬ v.1 < n := by
      intro hlt
      have htv : termVert h ⟨v.1, hlt⟩ = v := Fin.ext (by simp)
      exact hvU (htv ▸ termVert_mem_minimalMinCutUnion h hw ⟨v.1, hlt⟩)
    have h2 : v ∉ B := fun hB ↦ hvU (Finset.mem_sdiff.mp hB).1
    simp only [g, h1, h2, ↓reduceDIte]
  have hg_inj_U : ∀ u ∈ U, ∀ v ∈ U, g u = g v → u = v := by
    intro u hu v hv heq
    have hval := congrArg Fin.val heq
    by_cases hu1 : u.1 < n <;> by_cases hv1 : v.1 < n
    · simp only [g, hu1, hv1, ↓reduceDIte] at hval
      exact Fin.ext hval
    · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hv, by
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; have := congrArg Fin.val hi; simp only [termVert_val] at this; omega⟩
      simp only [g, hu1, hv1, hvB, ↓reduceDIte] at hval
      omega
    · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨hu, by
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; have := congrArg Fin.val hi; simp only [termVert_val] at this; omega⟩
      simp only [g, hu1, hv1, huB, ↓reduceDIte] at hval
      omega
    · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨hu, by
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; have := congrArg Fin.val hi; simp only [termVert_val] at this; omega⟩
      have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hv, by
        simp only [T, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; have := congrArg Fin.val hi; simp only [termVert_val] at this; omega⟩
      simp only [g, hu1, hv1, huB, hvB, ↓reduceDIte] at hval
      have heB : eB ⟨u, huB⟩ = eB ⟨v, hvB⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eB.injective heB)
  have hsat : ∀ (I : TermSet n) (u v : Fin N),
      g u = g v → (u ∈ minimalMinCut h hw I ↔ v ∈ minimalMinCut h hw I) := by
    intro I u v heq
    have hsubU : ∀ x, x ∈ minimalMinCut h hw I → x ∈ U := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ _, hx⟩
    constructor
    · intro hu
      have huU : u ∈ U := hsubU u hu
      have hvU : v ∈ U := by
        by_contra hnv
        have h1 := hg_lt_m u huU
        rw [heq, hg_notU v hnv, sinkVert_val] at h1
        omega
      rwa [← hg_inj_U u huU v hvU heq]
    · intro hv
      have hvU : v ∈ U := hsubU v hv
      have huU : u ∈ U := by
        by_contra hnu
        have h1 := hg_lt_m v hvU
        rw [← heq, hg_notU u hnu, sinkVert_val] at h1
        omega
      rwa [hg_inj_U u huU v hvU heq]
  exact ⟨g, contractWeight g w, contractWeight_nonneg g hw,
    contractWeight_preserves_sVec_and_minimalMinCuts h hm hw g hsink hterm hsat⟩

/-! ### 2. Pairwise intersecting antichains and Corollary 1 -/

/-- A family of non-empty terminal subsets is pairwise intersecting if every two members share
a terminal. -/
def IsPairwiseIntersecting {n : ℕ} (F : Finset (TermSet n)) : Prop :=
  ∀ I ∈ F, ∀ J ∈ F, (I.1 ∩ J.1).Nonempty

/-- Definitional unfolding of `IsPairwiseIntersecting`. -/
theorem isPairwiseIntersecting_def {n : ℕ} (F : Finset (TermSet n)) :
    IsPairwiseIntersecting F = (∀ I ∈ F, ∀ J ∈ F, (I.1 ∩ J.1).Nonempty) := by rfl

/-- Characterization of `IsPairwiseIntersecting`. -/
theorem isPairwiseIntersecting_iff {n : ℕ} (F : Finset (TermSet n)) :
    IsPairwiseIntersecting F ↔ ∀ I ∈ F, ∀ J ∈ F, (I.1 ∩ J.1).Nonempty := by rfl

/-- A family of non-empty terminal subsets is an antichain if no member properly contains
another. -/
def IsAntichainFamily {n : ℕ} (F : Finset (TermSet n)) : Prop :=
  ∀ I ∈ F, ∀ J ∈ F, I.1 ⊆ J.1 → I = J

/-- Definitional unfolding of `IsAntichainFamily`. -/
theorem isAntichainFamily_def {n : ℕ} (F : Finset (TermSet n)) :
    IsAntichainFamily F = (∀ I ∈ F, ∀ J ∈ F, I.1 ⊆ J.1 → I = J) := by rfl

/-- Characterization of `IsAntichainFamily`. -/
theorem isAntichainFamily_iff {n : ℕ} (F : Finset (TermSet n)) :
    IsAntichainFamily F ↔ ∀ I ∈ F, ∀ J ∈ F, I.1 ⊆ J.1 → I = J := by rfl

/-- A family of non-empty terminal subsets is upward-closed (an upper set in $\mathrm{Bool}_n$). -/
def IsUpperSetFamily {n : ℕ} (F : Finset (TermSet n)) : Prop :=
  ∀ I ∈ F, ∀ J : TermSet n, I.1 ⊆ J.1 → J ∈ F

/-- Definitional unfolding of `IsUpperSetFamily`. -/
theorem isUpperSetFamily_def {n : ℕ} (F : Finset (TermSet n)) :
    IsUpperSetFamily F = (∀ I ∈ F, ∀ J : TermSet n, I.1 ⊆ J.1 → J ∈ F) := by rfl

/-- Characterization of `IsUpperSetFamily`. -/
theorem isUpperSetFamily_iff {n : ℕ} (F : Finset (TermSet n)) :
    IsUpperSetFamily F ↔ ∀ I ∈ F, ∀ J : TermSet n, I.1 ⊆ J.1 → J ∈ F := by rfl

/-- Decidability of `IsPairwiseIntersecting`. -/
instance instDecidablePredIsPairwiseIntersecting {n : ℕ} :
    DecidablePred (IsPairwiseIntersecting (n := n)) := fun F ↦
  decidable_of_iff (∀ I ∈ F, ∀ J ∈ F, (I.1 ∩ J.1).Nonempty)
    (isPairwiseIntersecting_iff F).symm

/-- Decidability of `IsAntichainFamily`. -/
instance instDecidablePredIsAntichainFamily {n : ℕ} :
    DecidablePred (IsAntichainFamily (n := n)) := fun F ↦
  decidable_of_iff (∀ I ∈ F, ∀ J ∈ F, I.1 ⊆ J.1 → I = J)
    (isAntichainFamily_iff F).symm

/-- Decidability of `IsUpperSetFamily`. -/
instance instDecidablePredIsUpperSetFamily {n : ℕ} :
    DecidablePred (IsUpperSetFamily (n := n)) := fun F ↦
  decidable_of_iff (∀ I ∈ F, ∀ J : TermSet n, I.1 ⊆ J.1 → J ∈ F)
    (isUpperSetFamily_iff F).symm

/-- The finset of all pairwise intersecting antichains in $\mathrm{Bool}_n$. -/
def intersectingAntichains (n : ℕ) : Finset (Finset (TermSet n)) :=
  Finset.univ.filter fun F ↦ IsPairwiseIntersecting F ∧ IsAntichainFamily F

/-- Membership in `intersectingAntichains n`. -/
@[simp] theorem mem_intersectingAntichains {n : ℕ} (F : Finset (TermSet n)) :
    F ∈ intersectingAntichains n ↔ IsPairwiseIntersecting F ∧ IsAntichainFamily F := by
  simp [intersectingAntichains]

/-- The number $M(n)$ of pairwise intersecting antichains in $\mathrm{Bool}_n$. -/
def intersectingAntichainCount (n : ℕ) : ℕ :=
  (intersectingAntichains n).card

/-- Definitional unfolding of `intersectingAntichainCount`. -/
theorem intersectingAntichainCount_def (n : ℕ) :
    intersectingAntichainCount n = (intersectingAntichains n).card := by rfl

/-- The finset of all pairwise intersecting upper sets in $\mathrm{Bool}_n$ (including
$\varnothing$). -/
def intersectingUpperSets (n : ℕ) : Finset (Finset (TermSet n)) :=
  Finset.univ.filter fun F ↦ IsPairwiseIntersecting F ∧ IsUpperSetFamily F

/-- Membership in `intersectingUpperSets n`. -/
@[simp] theorem mem_intersectingUpperSets {n : ℕ} (F : Finset (TermSet n)) :
    F ∈ intersectingUpperSets n ↔ IsPairwiseIntersecting F ∧ IsUpperSetFamily F := by
  simp [intersectingUpperSets]

private def minElts {n : ℕ} (F : Finset (TermSet n)) : Finset (TermSet n) :=
  F.filter fun I ↦ ∀ J ∈ F, J.1 ⊆ I.1 → J = I

private def upperClosure {n : ℕ} (A : Finset (TermSet n)) : Finset (TermSet n) :=
  Finset.univ.filter fun J ↦ ∃ I ∈ A, I.1 ⊆ J.1

private lemma minElts_mem_intersectingAntichains {n : ℕ} {F : Finset (TermSet n)}
    (hF : F ∈ intersectingUpperSets n) : minElts F ∈ intersectingAntichains n := by
  obtain ⟨hPI, _⟩ := (mem_intersectingUpperSets F).mp hF
  rw [mem_intersectingAntichains]
  refine ⟨fun I hI J hJ ↦ hPI I (Finset.mem_filter.mp hI).1 J (Finset.mem_filter.mp hJ).1,
    fun I hI J hJ hsub ↦ ?_⟩
  exact (Finset.mem_filter.mp hJ).2 I (Finset.mem_filter.mp hI).1 hsub

private lemma upperClosure_minElts {n : ℕ} {F : Finset (TermSet n)}
    (hU : IsUpperSetFamily F) : upperClosure (minElts F) = F := by
  ext J
  constructor
  · intro hmem
    obtain ⟨I, hI, hsub⟩ := (Finset.mem_filter.mp hmem).2
    exact hU I (Finset.mem_filter.mp hI).1 J hsub
  · intro hJF
    let S := F.filter fun K ↦ K.1 ⊆ J.1
    have hSne : S.Nonempty := ⟨J, Finset.mem_filter.mpr ⟨hJF, Finset.Subset.refl _⟩⟩
    obtain ⟨I, hIS, hImin⟩ := Finset.exists_min_image S (fun K ↦ K.1.card) hSne
    obtain ⟨hIF, hIJ⟩ := Finset.mem_filter.mp hIS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, ?_, hIJ⟩
    refine Finset.mem_filter.mpr ⟨hIF, fun K hKF hKI ↦ ?_⟩
    have hKS : K ∈ S := Finset.mem_filter.mpr ⟨hKF, hKI.trans hIJ⟩
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hKI (hImin K hKS))

private lemma upperClosure_mem_intersectingUpperSets {n : ℕ} {A : Finset (TermSet n)}
    (hA : A ∈ intersectingAntichains n) : upperClosure A ∈ intersectingUpperSets n := by
  obtain ⟨hPI, _⟩ := (mem_intersectingAntichains A).mp hA
  rw [mem_intersectingUpperSets]
  refine ⟨fun I hI J hJ ↦ ?_, fun I hI J hsub ↦ ?_⟩
  · obtain ⟨I₀, hI₀, hI₀I⟩ := (Finset.mem_filter.mp hI).2
    obtain ⟨J₀, hJ₀, hJ₀J⟩ := (Finset.mem_filter.mp hJ).2
    exact (hPI I₀ hI₀ J₀ hJ₀).mono (Finset.inter_subset_inter hI₀I hJ₀J)
  · obtain ⟨I₀, hI₀, hI₀I⟩ := (Finset.mem_filter.mp hI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I₀, hI₀, hI₀I.trans hsub⟩

private lemma minElts_upperClosure {n : ℕ} {A : Finset (TermSet n)}
    (hAC : IsAntichainFamily A) : minElts (upperClosure A) = A := by
  ext I
  constructor
  · intro hmem
    obtain ⟨hIU, hmin⟩ := Finset.mem_filter.mp hmem
    obtain ⟨I₀, hI₀, hI₀I⟩ := (Finset.mem_filter.mp hIU).2
    have hI₀U : I₀ ∈ upperClosure A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, I₀, hI₀, Finset.Subset.refl _⟩
    have heq := hmin I₀ hI₀U hI₀I
    rwa [← heq]
  · intro hIA
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hIA, Finset.Subset.refl _⟩, fun J hJU hJI ↦ ?_⟩
    obtain ⟨J₀, hJ₀, hJ₀J⟩ := (Finset.mem_filter.mp hJU).2
    have heq : J₀ = I := hAC J₀ hJ₀ I hIA (hJ₀J.trans hJI)
    exact Subtype.ext (Finset.Subset.antisymm hJI (heq ▸ hJ₀J))

/-- Bijection between pairwise intersecting upper sets and pairwise intersecting antichains:
`#(intersectingUpperSets n) = M(n)`. -/
theorem card_intersectingUpperSets_eq (n : ℕ) :
    (intersectingUpperSets n).card = intersectingAntichainCount n := by
  rw [intersectingAntichainCount_def]
  refine Finset.card_bij (fun F _ ↦ minElts F)
    (fun F hF ↦ minElts_mem_intersectingAntichains hF)
    (fun F₁ hF₁ F₂ hF₂ heq ↦ ?_)
    (fun A hA ↦ ⟨upperClosure A, upperClosure_mem_intersectingUpperSets hA,
      minElts_upperClosure ((mem_intersectingAntichains A).mp hA).2⟩)
  have h1 := upperClosure_minElts ((mem_intersectingUpperSets F₁).mp hF₁).2
  have h2 := upperClosure_minElts ((mem_intersectingUpperSets F₂).mp hF₂).2
  rw [← h1, ← h2, heq]

/-- Exact value $M(1) = 2$. -/
theorem intersectingAntichainCount_one : intersectingAntichainCount 1 = 2 := by
  decide

/-- Exact value $M(2) = 4$. -/
theorem intersectingAntichainCount_two : intersectingAntichainCount 2 = 4 := by
  decide

/-- Exact value $M(3) = 12$. -/
theorem intersectingAntichainCount_three : intersectingAntichainCount 3 = 12 := by
  decide

/-- The principal upper set $\{I \in \mathrm{TermSet}\, n \mid i \in I\}$. -/
private def principalUpper {n : ℕ} (i : Fin n) : Finset (TermSet n) :=
  Finset.univ.filter fun I : TermSet n ↦ i ∈ I.1

private lemma principalUpper_mem_intersectingUpperSets {n : ℕ} (i : Fin n) :
    principalUpper i ∈ intersectingUpperSets n := by
  rw [mem_intersectingUpperSets]
  refine ⟨fun I hI J hJ ↦ ⟨i, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hI).2, (Finset.mem_filter.mp hJ).2⟩⟩,
    fun I hI J hsub ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hI).2⟩⟩

private lemma principalUpper_ne_empty {n : ℕ} (i : Fin n) : principalUpper i ≠ ∅ := by
  intro hemp
  have hmem : (⟨{i}, Finset.singleton_nonempty i⟩ : TermSet n) ∈ principalUpper i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty _ hmem

private lemma principalUpper_injective {n : ℕ} : Function.Injective (principalUpper (n := n)) := by
  intro i j hij
  have hmem : (⟨{i}, Finset.singleton_nonempty i⟩ : TermSet n) ∈ principalUpper i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
  rw [hij] at hmem
  exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).2).symm

/-- For every $n$, $n < M(n)$ (the $n$ principal upper sets and $\varnothing$ are $n + 1$
distinct pairwise intersecting upper sets). -/
theorem lt_intersectingAntichainCount (n : ℕ) :
    n < intersectingAntichainCount n := by
  rw [← card_intersectingUpperSets_eq]
  let P : Finset (Finset (TermSet n)) := insert ∅ (Finset.univ.image (principalUpper (n := n)))
  have hPsub : P ⊆ intersectingUpperSets n := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF'
    · rw [mem_intersectingUpperSets]
      exact ⟨fun I hI ↦ False.elim (Finset.notMem_empty I hI),
        fun I hI ↦ False.elim (Finset.notMem_empty I hI)⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF'
      exact principalUpper_mem_intersectingUpperSets i
  have hnotmem : (∅ : Finset (TermSet n)) ∉ Finset.univ.image (principalUpper (n := n)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ principalUpper_ne_empty i
  have hPcard : P.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ principalUpper_injective,
      Finset.card_univ, Fintype.card_fin]
  have hle : P.card ≤ (intersectingUpperSets n).card := Finset.card_le_card hPsub
  omega

/-- Upper bound $M(n) \le 2^{2^n - 1}$. -/
theorem intersectingAntichainCount_le_two_pow (n : ℕ) :
    intersectingAntichainCount n ≤ 2 ^ (2 ^ n - 1) := by
  classical
  rw [intersectingAntichainCount_def]
  calc (intersectingAntichains n).card
      ≤ Fintype.card (Finset (TermSet n)) := Finset.card_le_univ _
    _ = 2 ^ Fintype.card (TermSet n) := Fintype.card_finset
    _ = 2 ^ (2 ^ n - 1) := by rw [card_termSet]

/-- Combinatorial lower bound $2^{\binom{n}{\lfloor n/2 \rfloor + 1}} < M(n)$ for $n \ge 2$
(equation `eq:mnbo` before taking $\log_2$). -/
theorem two_pow_choose_lt_intersectingAntichainCount {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n.choose (n / 2 + 1) < intersectingAntichainCount n := by
  classical
  let k := n / 2 + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  let level : Finset (TermSet n) := Finset.univ.filter fun I : TermSet n ↦ I.1.card = k
  have hlevel_card : level.card = n.choose k := by
    have hbij : level.card = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun I _ ↦ I.1)
        (fun I hI ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hI).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun A hA ↦ ?_)
      obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hAne : A.Nonempty := Finset.card_pos.mp (hAcard ▸ hk_pos)
      exact ⟨⟨A, hAne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAcard⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpow_sub : level.powerset ⊆ intersectingAntichains n := by
    intro F hF
    have hFsub : F ⊆ level := Finset.mem_powerset.mp hF
    rw [mem_intersectingAntichains]
    refine ⟨fun I hI J hJ ↦ ?_, fun I hI J hJ hsub ↦ ?_⟩
    · have hIc : I.1.card = k := (Finset.mem_filter.mp (hFsub hI)).2
      have hJc : J.1.card = k := (Finset.mem_filter.mp (hFsub hJ)).2
      have hU : (I.1 ∪ J.1).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (I.1 ∪ J.1)
      have hUI := Finset.card_union_add_card_inter I.1 J.1
      have hpos : 0 < (I.1 ∩ J.1).card := by omega
      exact Finset.card_pos.mp hpos
    · have hIc : I.1.card = k := (Finset.mem_filter.mp (hFsub hI)).2
      have hJc : J.1.card = k := (Finset.mem_filter.mp (hFsub hJ)).2
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))
  let sing : TermSet n := ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _⟩
  let F₀ : Finset (TermSet n) := {sing}
  have hF₀_mem : F₀ ∈ intersectingAntichains n := by
    rw [mem_intersectingAntichains]
    refine ⟨fun I hI J hJ ↦ ?_, fun I hI J hJ _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hJ, Finset.inter_self]
      exact sing.2
    · rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hJ]
  have hF₀_not : F₀ ∉ level.powerset := by
    intro hmem
    have hsing : sing ∈ level := Finset.mem_powerset.mp hmem (Finset.mem_singleton_self sing)
    have hcard : sing.1.card = k := (Finset.mem_filter.mp hsing).2
    simp only [sing, Finset.card_singleton] at hcard
    omega
  have hlt : level.powerset.card < (intersectingAntichains n).card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hpow_sub, fun heq ↦ hF₀_not (heq ▸ hF₀_mem)⟩)
  rw [Finset.card_powerset, hlevel_card] at hlt
  exact hlt

/-- Logarithmic lower bound $\binom{n}{\lfloor n/2 \rfloor + 1} < \log_2 M(n)$ for $n \ge 2$
(equation `eq:mnbo`). -/
theorem choose_lt_logb_intersectingAntichainCount {n : ℕ} (hn : 2 ≤ n) :
    (n.choose (n / 2 + 1) : ℝ) < Real.logb 2 (intersectingAntichainCount n : ℝ) := by
  have hlt : (2 : ℝ) ^ n.choose (n / 2 + 1) < (intersectingAntichainCount n : ℝ) := by
    exact_mod_cast two_pow_choose_lt_intersectingAntichainCount hn
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.choose (n / 2 + 1) := by positivity
  calc (n.choose (n / 2 + 1) : ℝ)
      = Real.logb 2 ((2 : ℝ) ^ n.choose (n / 2 + 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h2, mul_one]
    _ < Real.logb 2 (intersectingAntichainCount n : ℝ) :=
        Real.logb_lt_logb h2 hpos hlt

/-- **Corollary 1 (`cor:bound`)**: Every $S$-vector in $H_n$ is realizable in $K_{M(n)}$, where
$M(n)$ is the number of pairwise intersecting antichains in $\mathrm{Bool}_n$. -/
theorem isRealizableIn_intersectingAntichainCount {n : ℕ} {S : SVec n}
    (hS : S ∈ hecCone n) :
    IsRealizableIn (lt_intersectingAntichainCount n) S := by
  classical
  obtain ⟨N, hN, hR⟩ := mem_hecCone_iff.mp hS
  obtain ⟨w, hwp⟩ := (isRealizableIn_iff hN S).mp hR
  obtain ⟨hw, rfl⟩ := (isValidPair_iff hN S w).mp hwp
  let M := intersectingAntichainCount n
  have hM : n < M := lt_intersectingAntichainCount n
  let Uset := intersectingUpperSets n
  have hUcard : Uset.card = M := card_intersectingUpperSets_eq n
  let P : Finset (Finset (TermSet n)) := insert ∅ (Finset.univ.image (principalUpper (n := n)))
  have hPsub : P ⊆ Uset := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF'
    · rw [mem_intersectingUpperSets]
      exact ⟨fun I hI ↦ False.elim (Finset.notMem_empty I hI),
        fun I hI ↦ False.elim (Finset.notMem_empty I hI)⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF'
      exact principalUpper_mem_intersectingUpperSets i
  have hnotmem : (∅ : Finset (TermSet n)) ∉ Finset.univ.image (principalUpper (n := n)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ principalUpper_ne_empty i
  have hPcard : P.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ principalUpper_injective,
      Finset.card_univ, Fintype.card_fin]
  let R := Uset \ P
  have hRcard : R.card = M - (n + 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hUcard, hPcard]
  let eR : R ≃ Fin R.card := R.equivFin
  let idx : Finset (TermSet n) → Fin M := fun F ↦
    if h : ∃ i : Fin n, F = principalUpper i then termVert hM h.choose
    else if hR : F ∈ R then ⟨n + (eR ⟨F, hR⟩).1, by omega⟩
    else sinkVert (by omega)
  have hidx_princ : ∀ i : Fin n, idx (principalUpper i) = termVert hM i := by
    intro i
    have hex : ∃ j : Fin n, principalUpper i = principalUpper j := ⟨i, rfl⟩
    simp only [idx, hex, ↓reduceDIte]
    exact congrArg (termVert hM) (principalUpper_injective hex.choose_spec).symm
  have hidx_empty : idx ∅ = sinkVert (by omega) := by
    have h1 : ¬ ∃ i : Fin n, (∅ : Finset (TermSet n)) = principalUpper i := by
      rintro ⟨i, hi⟩; exact principalUpper_ne_empty i hi.symm
    have h2 : (∅ : Finset (TermSet n)) ∉ R := fun hR ↦
      (Finset.mem_sdiff.mp hR).2 (Finset.mem_insert_self _ _)
    simp [idx, h1, h2]
  have hidx_inj : ∀ F₁ ∈ Uset, ∀ F₂ ∈ Uset, idx F₁ = idx F₂ → F₁ = F₂ := by
    intro F₁ hF₁ F₂ hF₂ heq
    have hval := congrArg Fin.val heq
    by_cases h1 : ∃ i : Fin n, F₁ = principalUpper i <;>
      by_cases h2 : ∃ i : Fin n, F₂ = principalUpper i
    · rcases h1 with ⟨i, rfl⟩; rcases h2 with ⟨j, rfl⟩
      rw [hidx_princ i, hidx_princ j] at heq
      rw [termVert_injective hM heq]
    · by_cases h2R : F₂ ∈ R
      · simp only [idx, h1, h2, h2R, ↓reduceDIte, termVert_val] at hval
        have := h1.choose.2; omega
      · simp only [idx, h1, h2, h2R, ↓reduceDIte, termVert_val, sinkVert_val] at hval
        have := h1.choose.2; omega
    · by_cases h1R : F₁ ∈ R
      · simp only [idx, h1, h2, h1R, ↓reduceDIte, termVert_val] at hval
        have := h2.choose.2; omega
      · simp only [idx, h1, h2, h1R, ↓reduceDIte, termVert_val, sinkVert_val] at hval
        have := h2.choose.2; omega
    · by_cases h1R : F₁ ∈ R <;> by_cases h2R : F₂ ∈ R
      · simp only [idx, h1, h2, h1R, h2R, ↓reduceDIte] at hval
        have heR : eR ⟨F₁, h1R⟩ = eR ⟨F₂, h2R⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (eR.injective heR)
      · simp only [idx, h1, h2, h1R, h2R, ↓reduceDIte, sinkVert_val] at hval
        have := (eR ⟨F₁, h1R⟩).2; omega
      · simp only [idx, h1, h2, h1R, h2R, ↓reduceDIte, sinkVert_val] at hval
        have := (eR ⟨F₂, h2R⟩).2; omega
      · have h1P : F₁ ∈ P := by
          by_contra hnot; exact h1R (Finset.mem_sdiff.mpr ⟨hF₁, hnot⟩)
        have h2P : F₂ ∈ P := by
          by_contra hnot; exact h2R (Finset.mem_sdiff.mpr ⟨hF₂, hnot⟩)
        have hF₁e : F₁ = ∅ := by
          rcases Finset.mem_insert.mp h1P with rfl | hm
          · rfl
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact False.elim (h1 ⟨i, hi.symm⟩)
        have hF₂e : F₂ = ∅ := by
          rcases Finset.mem_insert.mp h2P with rfl | hm
          · rfl
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact False.elim (h2 ⟨i, hi.symm⟩)
        exact hF₁e.trans hF₂e.symm
  let atomOf : Fin N → Finset (TermSet n) := fun v ↦
    Finset.univ.filter fun I : TermSet n ↦ v ∈ minimalMinCut hN hw I
  have hatom_mem : ∀ v : Fin N, atomOf v ∈ Uset := by
    intro v
    rw [mem_intersectingUpperSets]
    refine ⟨fun I hI J hJ ↦ ?_, fun I hI J hsub ↦ ?_⟩
    · have hvI : v ∈ minimalMinCut hN hw I := (Finset.mem_filter.mp hI).2
      have hvJ : v ∈ minimalMinCut hN hw J := (Finset.mem_filter.mp hJ).2
      have hndisj : ¬ Disjoint (minimalMinCut hN hw I) (minimalMinCut hN hw J) :=
        fun hd ↦ Finset.disjoint_left.mp hd hvI hvJ
      have hndisjIJ : ¬ Disjoint I.1 J.1 :=
        fun hd ↦ hndisj ((minimalMinCut_disjoint_iff hN hw I J).mp hd)
      rw [Finset.not_disjoint_iff] at hndisjIJ
      obtain ⟨i, hiI, hiJ⟩ := hndisjIJ
      exact ⟨i, Finset.mem_inter.mpr ⟨hiI, hiJ⟩⟩
    · have hvI : v ∈ minimalMinCut hN hw I := (Finset.mem_filter.mp hI).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (minimalMinCut_subset_iff hN hw I J).mp hsub hvI⟩
  have hatom_sink : atomOf (sinkVert (by omega)) = ∅ := by
    ext I
    simp only [atomOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    exact (minimalMinCut_isCutFor hN hw I).1
  have hatom_term : ∀ i : Fin n, atomOf (termVert hN i) = principalUpper i := by
    intro i
    ext I
    simp only [atomOf, principalUpper, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (minimalMinCut_isCutFor hN hw I).2 i
  let g : Fin N → Fin M := fun v ↦ idx (atomOf v)
  have hsink : g (sinkVert (by omega)) = sinkVert (by omega) := by
    simp only [g, hatom_sink, hidx_empty]
  have hterm : ∀ i : Fin n, g (termVert hN i) = termVert hM i := by
    intro i
    simp only [g, hatom_term i, hidx_princ i]
  have hsat : ∀ (I : TermSet n) (u v : Fin N),
      g u = g v → (u ∈ minimalMinCut hN hw I ↔ v ∈ minimalMinCut hN hw I) := by
    intro I u v heq
    have hat : atomOf u = atomOf v := hidx_inj _ (hatom_mem u) _ (hatom_mem v) heq
    have hiff : I ∈ atomOf u ↔ I ∈ atomOf v := by rw [hat]
    simpa [atomOf] using hiff
  have hpres :=
    (contractWeight_preserves_sVec_and_minimalMinCuts hN hM hw g hsink hterm hsat).1
  exact (isRealizableIn_iff _ _).mpr
    ⟨contractWeight g w, (isValidPair_iff _ _ _).mpr ⟨contractWeight_nonneg g hw, hpres.symm⟩⟩

/-- Existence of a uniform graph size $N > n$ realizing every vector in $H_n$. -/
theorem exists_uniform_realization (n : ℕ) :
    ∃ N : ℕ, ∃ h : n < N, ∀ S ∈ hecCone n, IsRealizableIn h S :=
  ⟨intersectingAntichainCount n, lt_intersectingAntichainCount n,
    fun _ hS ↦ isRealizableIn_intersectingAntichainCount hS⟩

/-- The smallest integer $m(n) > n$ such that every $S \in H_n$ is realizable in $K_{m(n)}$. -/
noncomputable def minRealizationNum (n : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_uniform_realization n)

/-- $n < m(n)$ for all $n$. -/
theorem minRealizationNum_gt (n : ℕ) : n < minRealizationNum n :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_uniform_realization n)).1

/-- Every $S \in H_n$ is realizable in $K_{m(n)}$. -/
theorem isRealizableIn_minRealizationNum {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n) :
    IsRealizableIn (minRealizationNum_gt n) S :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_uniform_realization n)).2 S hS

/-- Minimality of $m(n)$: if every $S \in H_n$ is realizable in $K_N$ ($N > n$), then
$m(n) \le N$. -/
theorem minRealizationNum_le {n N : ℕ} (h : n < N)
    (hR : ∀ S ∈ hecCone n, IsRealizableIn h S) :
    minRealizationNum n ≤ N :=
  @Nat.find_min' _ (Classical.decPred _) (exists_uniform_realization n) N ⟨h, hR⟩

/-- **Corollary 1 bound**: $m(n) \le M(n)$ for all $n$. -/
theorem minRealizationNum_le_M (n : ℕ) :
    minRealizationNum n ≤ intersectingAntichainCount n :=
  minRealizationNum_le (lt_intersectingAntichainCount n)
    (fun _ hS ↦ isRealizableIn_intersectingAntichainCount hS)

/-- Bao et al. upper bound: $m(n) \le 2^{2^n - 1}$ for all $n$. -/
theorem minRealizationNum_le_two_pow (n : ℕ) :
    minRealizationNum n ≤ 2 ^ (2 ^ n - 1) :=
  (minRealizationNum_le_M n).trans (intersectingAntichainCount_le_two_pow n)

/-! ### 3. Polyhedrality of $H_{N,n}$ and $H_n$ (Corollary 2) -/

/-- A choice of one valid cut $W_I$ for each non-empty terminal subset $I$. -/
private abbrev CutAssign {n N : ℕ} (h : n < N) :=
  ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W }

private def cutChamber {n N : ℕ} (h : n < N) (σ : CutAssign h) : PointedCone ℝ (Weight N) where
  carrier := { w : Weight N | (∀ e : Edge N, 0 ≤ w e) ∧
    ∀ (I : TermSet n) (W : Finset (Fin N)), IsCutFor h I W →
      cutWeight w (σ I).1 ≤ cutWeight w W }
  zero_mem' := ⟨fun _ ↦ le_refl 0, fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    refine ⟨fun e ↦ add_nonneg (h1a e) (h2a e), fun I W hW ↦ ?_⟩
    simp only [cutWeight_add]
    exact add_le_add (h1b I W hW) (h2b I W hW)
  smul_mem' := by
    rintro ⟨c, hc⟩ w ⟨ha, hb⟩
    refine ⟨fun e ↦ mul_nonneg hc (ha e), fun I W hW ↦ ?_⟩
    change cutWeight (c • w) (σ I).1 ≤ cutWeight (c • w) W
    simp only [cutWeight_smul]
    exact mul_le_mul_of_nonneg_left (hb I W hW) hc

private def cutAssignMap {n N : ℕ} (h : n < N) (σ : CutAssign h) :
    Weight N →ₗ[ℝ] SVec n where
  toFun w I := cutWeight w (σ I).1
  map_add' w₁ w₂ := by ext I; exact cutWeight_add w₁ w₂ (σ I).1
  map_smul' c w := by ext I; exact cutWeight_smul c w (σ I).1

private lemma cutChamber_fg {n N : ℕ} (h : n < N) (σ : CutAssign h) :
    (cutChamber h σ).FG := by
  classical
  let s₁ : Finset (Module.Dual ℝ (Weight N)) :=
    Finset.univ.image fun e : Edge N ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Edge N ↦ ℝ) e
  let s₂ : Finset (Module.Dual ℝ (Weight N)) :=
    ((Finset.univ : Finset (TermSet n × Finset (Fin N))).filter
        fun p ↦ IsCutFor h p.1 p.2).image
      fun p ↦ cutWeightLM p.2 - cutWeightLM (σ p.1).1
  have hdual : cutChamber h σ =
      PointedCone.dual (LinearMap.id : Module.Dual ℝ (Weight N) →ₗ[ℝ] Module.Dual ℝ (Weight N))
        ((s₁ ∪ s₂ : Finset (Module.Dual ℝ (Weight N))) : Set (Module.Dual ℝ (Weight N))) := by
    ext w
    rw [PointedCone.mem_dual]
    change ((∀ e : Edge N, 0 ≤ w e) ∧
        ∀ (I : TermSet n) (W : Finset (Fin N)), IsCutFor h I W →
          cutWeight w (σ I).1 ≤ cutWeight w W) ↔
      ∀ ⦃φ : Module.Dual ℝ (Weight N)⦄, φ ∈ (s₁ ∪ s₂ : Finset _) → 0 ≤ φ w
    constructor
    · rintro ⟨hw, hmin⟩ φ hφ
      rcases Finset.mem_union.mp hφ with hφ1 | hφ2
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hφ1
        exact hw e
      · obtain ⟨⟨I, W⟩, hp, rfl⟩ := Finset.mem_image.mp hφ2
        have hW : IsCutFor h I W := (Finset.mem_filter.mp hp).2
        simp only [LinearMap.sub_apply, cutWeightLM_apply, sub_nonneg]
        exact hmin I W hW
    · intro hAll
      refine ⟨fun e ↦ ?_, fun I W hW ↦ ?_⟩
      · have hmem : LinearMap.proj (R := ℝ) (φ := fun _ : Edge N ↦ ℝ) e ∈ s₁ ∪ s₂ :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
        exact hAll hmem
      · have hmem : cutWeightLM W - cutWeightLM (σ I).1 ∈ s₁ ∪ s₂ :=
          Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(I, W), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, rfl⟩)
        have h0 := hAll hmem
        simp only [LinearMap.sub_apply, cutWeightLM_apply, sub_nonneg] at h0
        exact h0
  rw [PointedCone.fg_iff_dualFG, hdual]
  exact PointedCone.DualFG.dual_of_finset
    (LinearMap.id : Module.Dual ℝ (Weight N) →ₗ[ℝ] Module.Dual ℝ (Weight N)) (s₁ ∪ s₂)

/-- Every bounded realizability cone $H_{N, n}$ ($n < N$) is a finitely generated (polyhedral)
pointed cone. -/
theorem hecBoundCone_fg {n N : ℕ} (h : n < N) : (hecBoundCone h).FG := by
  classical
  have heq : hecBoundCone h =
      Finset.univ.sup fun σ : CutAssign h ↦ (cutChamber h σ).map (cutAssignMap h σ) := by
    apply le_antisymm
    · rw [hecBoundCone_def, Submodule.span_le]
      intro S hS
      obtain ⟨w, hwp⟩ := (isRealizableIn_iff h S).mp hS
      obtain ⟨hw, rfl⟩ := (isValidPair_iff h S w).mp hwp
      have hch : ∀ I : TermSet n, ∃ W : Finset (Fin N),
          IsCutFor h I W ∧ cutWeight w W = minCutWeight h w I :=
        fun I ↦ exists_cut_eq_minCutWeight h w I
      let σ : CutAssign h := fun I ↦ ⟨(hch I).choose, (hch I).choose_spec.1⟩
      have hw_mem : w ∈ cutChamber h σ := by
        refine ⟨hw, fun I W hW ↦ ?_⟩
        rw [(hch I).choose_spec.2]
        exact minCutWeight_le h w hW
      have hmap_eq : cutAssignMap h σ w = sVecOfWeight h w := by
        ext I
        rw [sVecOfWeight_apply]
        exact (hch I).choose_spec.2
      have hmem_map : sVecOfWeight h w ∈ (cutChamber h σ).map (cutAssignMap h σ) :=
        ⟨w, hw_mem, hmap_eq⟩
      exact Finset.le_sup (f := fun τ : CutAssign h ↦ (cutChamber h τ).map (cutAssignMap h τ))
        (Finset.mem_univ σ) hmem_map
    · refine Finset.sup_le fun σ _ ↦ ?_
      rintro S ⟨w, ⟨hw, hmin⟩, rfl⟩
      refine mem_hecBoundCone_of_isRealizableIn ((isRealizableIn_iff h _).mpr
        ⟨w, (isValidPair_iff h _ w).mpr ⟨hw, ?_⟩⟩)
      ext I
      simp only [sVecOfWeight_apply]
      change cutWeight w (σ I).1 = minCutWeight h w I
      exact le_antisymm ((le_minCutWeight_iff h w I _).mpr fun W hW ↦ hmin I W hW)
        (minCutWeight_le h w (σ I).2)
  rw [heq]
  refine Finset.sup_induction Submodule.fg_bot (fun _ ha _ hb ↦ ha.sup hb) fun σ _ ↦ ?_
  exact (cutChamber_fg h σ).map ((cutAssignMap h σ).restrictScalars (Nonneg ℝ))

/-- **Corollary 2 (`cor:convex`)**: For every $n$, $H_n = H_{m(n), n}$. -/
theorem hecCone_eq_hecBoundCone_minRealizationNum (n : ℕ) :
    hecCone n = hecBoundCone (minRealizationNum_gt n) := by
  refine le_antisymm ?_ (hecBoundCone_le_hecCone (minRealizationNum_gt n))
  intro S hS
  exact mem_hecBoundCone_of_isRealizableIn (isRealizableIn_minRealizationNum hS)

/-- **Corollary 2 (`cor:convex`)**: For every $n$, the holographic entropy cone $H_n$ is
finitely generated (polyhedral). -/
theorem hecCone_fg (n : ℕ) : (hecCone n).FG := by
  rw [hecCone_eq_hecBoundCone_minRealizationNum n]
  exact hecBoundCone_fg (minRealizationNum_gt n)

/-- **Corollary 2 (`cor:convex`, $H$-representation)**: For every $n$, $H_n$ is dually finitely
generated (an intersection of finitely many closed linear half-spaces). -/
theorem hecCone_dualFG (n : ℕ) :
    (hecCone n).DualFG (LinearMap.id : Module.Dual ℝ (SVec n) →ₗ[ℝ] Module.Dual ℝ (SVec n)) :=
  PointedCone.fg_iff_dualFG.mp (hecCone_fg n)

/-! ### 4. Proposition 2 (`H-V`) and Case-1 Erratum Counterexample & Repair -/

section Prop2

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Proposition 2(a) (`prop:V`)**: An extreme ray of an outer approximation $C_{\mathrm{out}}$
of $C$ ($C \le C_{\mathrm{out}}$) that lies in $C$ is an extreme ray of $C$. -/
theorem isExtremalRayGen_of_le_of_mem {C C_out : PointedCone ℝ V} (hC : C ≤ C_out)
    {v : V} (hv_ext : C_out.IsExtremalRayGen v) (hv_mem : v ∈ C) :
    C.IsExtremalRayGen v := by
  rw [PointedCone.isExtremalRayGen_iff_forall_add_mem hv_mem hv_ext.ne_zero]
  intro x y hx hy hxy
  exact (PointedCone.isExtremalRayGen_iff_forall_add_mem hv_ext.mem hv_ext.ne_zero).mp
    hv_ext (hC hx) (hC hy) hxy

/-- **Proposition 2(b) (`prop:H`, sharp repair)**: If $C_{\mathrm{in}} \le C$ are finitely
generated pointed cones with equal linear span $C_{\mathrm{in}}^{\mathrm{lin}} =
C^{\mathrm{lin}}$, and $\varphi \in V^*$ is valid on $C$ and defines a facet of $C_{\mathrm{in}}$,
then $\varphi$ defines a facet of $C$. -/
theorem isFacetOf_of_le_of_linearSpan_eq [Module.Finite ℝ V]
    {C_in C : PointedCone ℝ V} (hC_in_fg : C_in.FG) (hC_fg : C.FG)
    (hle : C_in ≤ C) (hspan : C_in.linearSpan = C.linearSpan)
    {φ : Module.Dual ℝ V} (hvalid : ∀ x ∈ C, 0 ≤ φ x)
    (hfacet : C_in.IsFacetOf (C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ))) :
    C.IsFacetOf (C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)) := by
  let τ_in : PointedCone ℝ V := C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)
  let τ : PointedCone ℝ V := C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)
  have hτ_face : τ.IsFaceOf C := PointedCone.isFaceOf_inf_ker hvalid
  have hτ_ne : τ ≠ C := by
    intro heq
    apply hfacet.ne
    refine le_antisymm hfacet.isFaceOf.le fun x hx ↦ ⟨hx, ?_⟩
    have hxτ : x ∈ τ := heq.symm ▸ hle hx
    exact hxτ.2
  refine ⟨hτ_face, hτ_ne, fun F hF hτF ↦ ?_⟩
  by_cases hFC : F = C
  · exact Or.inr hFC
  · left
    obtain ⟨ψ, hψ_nn, hψ_eq⟩ := hF.exists_nonneg_linear_inf_ker hC_fg
    have hFspan_lt : F.linearSpan < C.linearSpan := by
      refine lt_of_le_of_ne (PointedCone.linearSpan_mono hF.le) fun heq ↦ hFC ?_
      refine le_antisymm hF.le fun x hxC ↦ ?_
      rw [← hψ_eq]
      refine ⟨hxC, ?_⟩
      have hFker : F.linearSpan ≤ LinearMap.ker ψ := Submodule.span_le.mpr fun y hy ↦ by
        have hy' : y ∈ C ⊓ PointedCone.ofSubmodule (LinearMap.ker ψ) := hψ_eq.symm ▸ hy
        exact hy'.2
      exact hFker (heq ▸ PointedCone.mem_linearSpan_of_mem hxC)
    have hfin_lt : Module.finrank ℝ F.linearSpan < Module.finrank ℝ C.linearSpan :=
      Submodule.finrank_lt_finrank_of_lt hFspan_lt
    have hfin_τin : Module.finrank ℝ τ_in.linearSpan + 1 = Module.finrank ℝ C.linearSpan := by
      rw [← hspan]
      exact hfacet.finrank_linearSpan_add_one_eq hC_in_fg
    have hτin_le_F : τ_in ≤ F := (inf_le_inf_right _ hle).trans hτF
    have hspan_le : τ_in.linearSpan ≤ F.linearSpan := PointedCone.linearSpan_mono hτin_le_F
    have hspan_eq : τ_in.linearSpan = F.linearSpan :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
    have hFker : F.linearSpan ≤ LinearMap.ker φ := by
      rw [← hspan_eq]
      exact Submodule.span_le.mpr fun y hy ↦ hy.2
    refine le_antisymm (fun x hxF ↦ ⟨hF.le hxF, hFker (PointedCone.mem_linearSpan_of_mem hxF)⟩) hτF

/-- **Proposition 2(b) Erratum Counterexample (without equal linear spans)**:
In $\mathbb{R}^3$, let $C = \mathbb{R}_{\ge 0}^3$, $C_{\mathrm{in}} = \mathrm{cone}\{e_0, e_1\}$,
and $\varphi(x) = x_0 + x_2$. Then $C_{\mathrm{in}} \le C$, $\varphi$ is valid on $C$, and
$C_{\mathrm{in}} \cap \ker\varphi$ is a facet of $C_{\mathrm{in}}$, yet $C \cap \ker\varphi$ is
not a facet of $C$ (it is only the 1-dimensional ray $\mathbb{R}_{\ge 0} e_1$). -/
theorem prop_H_counterexample_without_equal_span :
    let C : PointedCone ℝ (Fin 3 → ℝ) := PointedCone.positive ℝ (Fin 3 → ℝ)
    let C_in : PointedCone ℝ (Fin 3 → ℝ) :=
      PointedCone.hull ℝ ({Pi.single 0 (1 : ℝ), Pi.single 1 (1 : ℝ)} : Set (Fin 3 → ℝ))
    let φ : Module.Dual ℝ (Fin 3 → ℝ) :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
    C_in.FG ∧ C.FG ∧ C_in ≤ C ∧ (∀ x ∈ C, 0 ≤ φ x) ∧
      C_in.IsFacetOf (C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)) ∧
      ¬ C.IsFacetOf (C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)) := by
  let e0 : Fin 3 → ℝ := Pi.single 0 1
  let e1 : Fin 3 → ℝ := Pi.single 1 1
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  let C : PointedCone ℝ (Fin 3 → ℝ) := PointedCone.positive ℝ (Fin 3 → ℝ)
  let C_in : PointedCone ℝ (Fin 3 → ℝ) := PointedCone.hull ℝ ({e0, e1} : Set (Fin 3 → ℝ))
  let φ : Module.Dual ℝ (Fin 3 → ℝ) :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  have hC_in_fg : C_in.FG := Submodule.fg_span (Set.toFinite _)
  have hC_eq : C = PointedCone.hull ℝ ({e0, e1, e2} : Set (Fin 3 → ℝ)) := by
    apply le_antisymm
    · intro x hx
      have hx0 : 0 ≤ x 0 := hx 0
      have hx1 : 0 ≤ x 1 := hx 1
      have hx2 : 0 ≤ x 2 := hx 2
      have hdecomp : x = x 0 • e0 + (x 1 • e1 + x 2 • e2) := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [hdecomp]
      exact add_mem
        (PointedCone.smul_mem _ hx0 (PointedCone.subset_hull (by simp)))
        (add_mem
          (PointedCone.smul_mem _ hx1 (PointedCone.subset_hull (by simp)))
          (PointedCone.smul_mem _ hx2 (PointedCone.subset_hull (by simp))))
    · refine Submodule.span_le.mpr ?_
      rintro _ (rfl | rfl | rfl) i <;> fin_cases i <;> simp [e0, e1, e2]
  have hC_fg : C.FG := hC_eq ▸ Submodule.fg_span (Set.toFinite _)
  have hle : C_in ≤ C := by
    rw [hC_eq]
    exact Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hvalid : ∀ x ∈ C, 0 ≤ φ x := fun x hx ↦ add_nonneg (hx 0) (hx 2)
  have hmem_Cin : ∀ x ∈ C_in, 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | rfl <;> simp [e0, e1]
    | zero => simp
    | add a b _ _ ha hb =>
      exact ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, by simp [ha.2.2, hb.2.2]⟩
    | smul c a _ ha =>
      exact ⟨mul_nonneg c.2 ha.1, mul_nonneg c.2 ha.2.1, by
        change c.1 * a 2 = 0; rw [ha.2.2, mul_zero]⟩
  have hCin_decomp : ∀ x ∈ C_in, x = x 0 • e0 + x 1 • e1 := by
    intro x hx
    have h := hmem_Cin x hx
    ext i; fin_cases i <;> simp [e0, e1, h.2.2]
  have hCin_face : C_in.IsFacetOf (C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)) := by
    refine ⟨PointedCone.isFaceOf_inf_ker fun x hx ↦ hvalid x (hle hx), ?_, fun F hF hτF ↦ ?_⟩
    · intro heq
      have he0 : e0 ∈ C_in := PointedCone.subset_hull (by simp)
      have he0τ : e0 ∈ C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := heq.symm ▸ he0
      have h0 : φ e0 = 0 := he0τ.2
      simp [φ, e0] at h0
    · by_cases hFτ : F = C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)
      · exact Or.inl hFτ
      · right
        have hnotle : ¬ F ≤ C_in ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) :=
          fun h ↦ hFτ (le_antisymm h hτF)
        obtain ⟨x, hxF, hx_notτ⟩ := Set.not_subset.mp hnotle
        have hxCin : x ∈ C_in := hF.le hxF
        have hxm := hmem_Cin x hxCin
        have hx0_pos : 0 < x 0 := by
          refine lt_of_le_of_ne hxm.1 fun h0 ↦ hx_notτ ⟨hxCin, ?_⟩
          change x 0 + x 2 = 0
          rw [← h0, hxm.2.2, add_zero]
        have he0F : e0 ∈ F := by
          have hsum : x 0 • e0 + x 1 • e1 ∈ F := (hCin_decomp x hxCin) ▸ hxF
          exact hF.mem_of_smul_add_mem (PointedCone.subset_hull (by simp))
            (PointedCone.smul_mem _ hxm.2.1 (PointedCone.subset_hull (by simp))) hx0_pos hsum
        have he1F : e1 ∈ F := hτF ⟨PointedCone.subset_hull (by simp), by simp [φ, e1]⟩
        refine le_antisymm hF.le (Submodule.span_le.mpr ?_)
        rintro _ (rfl | rfl)
        · exact he0F
        · exact he1F
  have hnot_facet : ¬ C.IsFacetOf (C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)) := by
    intro hfac
    let F : PointedCone ℝ (Fin 3 → ℝ) :=
      C ⊓ PointedCone.ofSubmodule (LinearMap.ker (LinearMap.proj (R := ℝ) (0 : Fin 3)))
    have hF_face : F.IsFaceOf C := PointedCone.isFaceOf_inf_ker fun x hx ↦ hx 0
    have hτ_le_F : C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) ≤ F := by
      rintro x ⟨hxC, hxφ⟩
      refine ⟨hxC, ?_⟩
      change x 0 = 0
      change x 0 + x 2 = 0 at hxφ
      have hx0 : 0 ≤ x 0 := hxC 0
      have hx2 : 0 ≤ x 2 := hxC 2
      linarith
    rcases hfac.eq_or_eq_of_le hF_face hτ_le_F with hFτ | hFC
    · have he2F : e2 ∈ F := ⟨fun i ↦ by fin_cases i <;> simp [e2], by simp [e2]⟩
      have he2τ : e2 ∈ C ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := hFτ ▸ he2F
      have h0 : φ e2 = 0 := he2τ.2
      simp [φ, e2] at h0
    · have he0C : e0 ∈ C := fun i ↦ by fin_cases i <;> simp [e0]
      have he0F : e0 ∈ F := hFC.symm ▸ he0C
      have h0 : e0 0 = 0 := he0F.2
      simp [e0] at h0
  exact ⟨hC_in_fg, hC_fg, hle, hvalid, hCin_face, hnot_facet⟩

/-- **Proposition 2(c) (`prop:HV`)**: For $C_{\mathrm{in}} \le C \le C_{\mathrm{out}}$ with
$C_{\mathrm{out}}$ finitely generated and salient and $C_{\mathrm{in}} = \mathrm{cone}(E)$,
every extreme ray of $C_{\mathrm{out}}$ is generated by an element of $E$ if and only if
$C_{\mathrm{in}} = C$ and $C_{\mathrm{out}} = C$. -/
theorem eq_of_extremalRayGen_subset_rays_iff {C_in C C_out : PointedCone ℝ V} {E : Set V}
    (hC_in : C_in = PointedCone.hull ℝ E) (h1 : C_in ≤ C) (h2 : C ≤ C_out)
    (hC_out_fg : C_out.FG) (hC_out_sal : (C_out : ConvexCone ℝ V).Salient) :
    (∀ v, C_out.IsExtremalRayGen v → ∃ u ∈ E, (ℝ ∙₊ v) = (ℝ ∙₊ u)) ↔
      C_in = C ∧ C_out = C := by
  classical
  constructor
  · intro hall
    obtain ⟨s, hs_ext, hC_out_hull⟩ := PointedCone.FG.eq_hull_extremalRayGens hC_out_fg hC_out_sal
    have hle : C_out ≤ C_in := by
      rw [hC_out_hull, Submodule.span_le]
      intro v hv
      obtain ⟨u, huE, hray⟩ := hall v (hs_ext v hv)
      have hv_ray : v ∈ ℝ ∙₊ u := hray ▸ PointedCone.subset_hull (Set.mem_singleton v)
      have hray_le : (ℝ ∙₊ u) ≤ C_in := by
        rw [hC_in]
        exact Submodule.span_mono (Set.singleton_subset_iff.mpr huE)
      exact hray_le hv_ray
    exact ⟨le_antisymm h1 (h2.trans hle), le_antisymm (hle.trans h1) h2⟩
  · rintro ⟨hEq1, hEq2⟩ v hv_ext
    have hEq : C_out = PointedCone.hull ℝ E := hEq2.trans (hEq1.symm.trans hC_in)
    have hv_mem : v ∈ PointedCone.hull ℝ E := hEq ▸ hv_ext.mem
    obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp hv_mem
    have hex : ∃ u ∈ c.support, c u • u ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hv_ext.ne_zero
      rw [← hc_sum, Finsupp.sum]
      exact Finset.sum_eq_zero hno
    obtain ⟨u, hu_supp, hu_ne⟩ := hex
    have huE : u ∈ E := hc_supp hu_supp
    have hcu_pos : 0 < c u :=
      lt_of_le_of_ne (hc_nn u) fun h0 ↦ hu_ne (by rw [← h0, zero_smul])
    have hu0 : u ≠ 0 := fun h0 ↦ hu_ne (by rw [h0, smul_zero])
    let r : V := ∑ y ∈ c.support.erase u, c y • y
    have hv_decomp : c u • u + r = v := by
      rw [← hc_sum, Finsupp.sum, ← Finset.add_sum_erase _ _ hu_supp]
    have huC : u ∈ C_out := hEq.symm ▸ PointedCone.subset_hull huE
    have hrC : r ∈ C_out := C_out.sum_mem fun y hy ↦
      C_out.smul_mem (hc_nn y)
        (hEq.symm ▸ PointedCone.subset_hull (hc_supp (Finset.mem_of_mem_erase hy)))
    have hu_ray : u ∈ ℝ ∙₊ v :=
      hv_ext.isFaceOf.mem_of_smul_add_mem huC hrC hcu_pos
        (by rw [hv_decomp]; exact PointedCone.subset_hull (Set.mem_singleton v))
    obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hu_ray
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nn fun h0 ↦ hu0 (by rw [← htv, ← h0, zero_smul])
    exact ⟨u, huE, by rw [← htv, PointedCone.hull_singleton_smul_of_pos ht_pos]⟩

/-- **Proposition 2(c) (`prop:HV`, irredundant ray-set form)**: If $E$ is an irredundant set of
nonzero feasible rays generating $C_{\mathrm{in}} \le C \le C_{\mathrm{out}}$ with
$C_{\mathrm{out}}$ finitely generated and salient, then the extreme rays of $C_{\mathrm{out}}$ are
precisely the rays $\{ \mathbb{R}_{\ge 0} u \mid u \in E \}$ if and only if
$C_{\mathrm{in}} = C$ and $C_{\mathrm{out}} = C$. -/
theorem extremalRays_eq_of_irredundant_iff {C_in C C_out : PointedCone ℝ V} {E : Set V}
    (hC_in : C_in = PointedCone.hull ℝ E) (h1 : C_in ≤ C) (h2 : C ≤ C_out)
    (hC_out_fg : C_out.FG) (hC_out_sal : (C_out : ConvexCone ℝ V).Salient)
    (hE_nz : ∀ u ∈ E, u ≠ 0) (hE_irred : ∀ u ∈ E, u ∉ PointedCone.hull ℝ (E \ {u})) :
    (∀ F : PointedCone ℝ V, C_out.IsExtremalRay F ↔ ∃ u ∈ E, F = (ℝ ∙₊ u)) ↔
      C_in = C ∧ C_out = C := by
  constructor
  · intro hiff
    refine (eq_of_extremalRayGen_subset_rays_iff hC_in h1 h2 hC_out_fg hC_out_sal).mp ?_
    intro v hv
    exact (hiff (ℝ ∙₊ v)).mp hv.isExtremalRay
  · intro hEq
    have hforward :=
      (eq_of_extremalRayGen_subset_rays_iff hC_in h1 h2 hC_out_fg hC_out_sal).mpr hEq
    have hC_out_eq : C_out = PointedCone.hull ℝ E := hEq.2.trans (hEq.1.symm.trans hC_in)
    intro F
    constructor
    · rintro ⟨v, rfl, hv⟩
      exact hforward v hv
    · rintro ⟨u, huE, rfl⟩
      refine ⟨u, rfl, hE_nz u huE, ?_⟩
      exact PointedCone.hull_singleton_isFaceOf_of_notMem_hull hC_out_sal hC_out_eq.symm
        huE (hE_irred u huE)

end Prop2

end Papers.arxiv_2102_07535
