module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Nonexpansive fixed point
   theorems for primitive uniform spaces", arXiv:2104.03687 (v1),
   https://arxiv.org/abs/2104.03687. Dedicated to the public domain (2021) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/
public import Mathlib.Analysis.Normed.Module.Convex
public import Papers.arxiv_2104_03687.Defs
public import Papers.arxiv_2104_03687.PrimitiveUniformity

/-!
# Regularity, Invariance, and Convexity of Set and Mapping Centers

Formalizes Lemma 13 (``, lines 232–247) of Lech Pasicki, *Nonexpansive fixed point
theorems for primitive uniform spaces* (`arXiv:2104.03687v1`,
`main.tex`), establishing invariance of restriction centers,
closedness of metric mapping centers, and repaired convexity theorems for set and mapping centers
(in ambient spaces, convex subsets, and convex subtypes), together with a joint non-vacuity
witness on `ℝ`.

## Main declarations

- `mapsTo_resCenter`: invariance of $c_{\mathcal{B}}(f|_Y)$ under $f$ (``, first claim).
- `iterRadiusAt_le_add_edist`, `isClosed_metricMapCenter`: $1$-Lipschitz bound for `iterRadiusAt`
  and closedness of `metricMapCenter` (``, second claim).
- `inter_pointMapCoveringEntourages_subset_combo`, `convex_setCenter_inter`, `convex_setCenter`,
  `convex_mapCenter_inter_of_subset_total`, `convex_mapCenter_of_subset_total`,
  `convex_mapCenter_inter_of_pointMapCoveringEntourages_eq`,
  `convex_mapCenter_of_pointMapCoveringEntourages_eq`, `convex_mapCenter_naturalPrimitiveBase`,
  `convex_metricMapCenter`: repaired convexity theorems for set and mapping centers (``,
  third claim).
- `convex_setCenter_subtype`, `convex_mapCenter_subtype_of_subset_total`,
  `convex_mapCenter_subtype_of_pointMapCoveringEntourages_eq`: convexity of
  `Subtype.val '' setCenter ℬ A` and `Subtype.val '' mapCenter ℬ F` on convex subtypes.
- `intendedDomainWitness_lemma13_real`: joint non-vacuity witness on `ℝ`.
-/

public section

namespace Papers.arxiv_2104_03687

open UniformSpace Metric
open scoped ENNReal

/-! ### Invariance of Restriction Centers -/

section CenterInvariance

/-- If $f : X \to X$ maps $Y \subseteq X$ into $Y$ and satisfies
$f(Y \cap B(x)) \subseteq B(f(x))$ for all $x \in c_{\mathcal{B}}(f|_Y)$ and $B \in \mathcal{B}$,
then $f$ maps the restriction center $c_{\mathcal{B}}(f|_Y)$ into itself. -/
theorem mapsTo_resCenter {X : Type*} {ℬ : Set (Set (X × X))} {Y : Set X} {f : X → X}
    (hf : Set.MapsTo f Y Y)
    (hB : ∀ x ∈ resCenter ℬ hf, ∀ B ∈ ℬ,
      f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x)) :
    Set.MapsTo f (resCenter ℬ hf) (resCenter ℬ hf) := by
  intro x hx
  rw [mem_resCenter_iff]
  refine mem_mapCenter_of_pointMapCoveringEntourages_subset (mem_resCenter_iff.mp hx) ?_
  intro B hBx
  obtain ⟨hB_mem, n, hn⟩ := mem_pointMapCoveringEntourages.mp hBx
  refine mem_pointMapCoveringEntourages.mpr ⟨hB_mem, n + 1, ?_⟩
  have hYn : iterSubspaceSet (restrictSingletonMap hf) n ⊆ Y :=
    iterSubspaceSet_subset (restrictSingletonMap hf) n
  have hsucc : iterSubspaceSet (restrictSingletonMap hf) (n + 1) =
      f '' iterSubspaceSet (restrictSingletonMap hf) n := by
    rw [iterSubspaceSet_restrictSingletonMap, iterSubspaceSet_restrictSingletonMap,
      Function.iterate_succ', Set.image_comp]
  rw [hsucc]
  exact (Set.image_mono (Set.subset_inter hYn hn)).trans (hB x hx B hB_mem)

/-- Restriction $f|_Z : Z \to Z$ of an invariant self-map $f : X \to X$ to
$Z = c_{\mathcal{B}}(f|_Y)$ under the hypotheses of Lemma 13 (``). -/
def resCenterMap {X : Type*} {ℬ : Set (Set (X × X))} {Y : Set X} {f : X → X}
    (hf : Set.MapsTo f Y Y)
    (hB : ∀ x ∈ resCenter ℬ hf, ∀ B ∈ ℬ,
      f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x)) :
    resCenter ℬ hf → resCenter ℬ hf :=
  (mapsTo_resCenter hf hB).restrict f _ _

/-- Definitional characterization of `resCenterMap`. -/
lemma resCenterMap_def {X : Type*} {ℬ : Set (Set (X × X))} {Y : Set X} {f : X → X}
    (hf : Set.MapsTo f Y Y)
    (hB : ∀ x ∈ resCenter ℬ hf, ∀ B ∈ ℬ,
      f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x)) :
    (resCenterMap hf hB : resCenter ℬ hf → resCenter ℬ hf) =
      (mapsTo_resCenter hf hB).restrict f _ _ := by
  rw [resCenterMap]

/-- Ambient coercion of `resCenterMap hf hB x` equals $f(x)$. -/
@[simp]
lemma resCenterMap_apply {X : Type*} {ℬ : Set (Set (X × X))} {Y : Set X} {f : X → X}
    (hf : Set.MapsTo f Y Y)
    (hB : ∀ x ∈ resCenter ℬ hf, ∀ B ∈ ℬ,
      f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x))
    (x : resCenter ℬ hf) :
    (resCenterMap hf hB x : X) = f x := by
  simp [resCenterMap]

end CenterInvariance

/-! ### Closedness of Metric Mapping Centers -/

section ClosedMetricMapCenter

variable {X : Type*} [PseudoMetricSpace X] {Y : Set X}

/-- The pointwise asymptotic covering radius `iterRadiusAt F` is $1$-Lipschitz with respect to
extended distance `edist`: $\mathrm{iterRadiusAt}(F, x) \le \mathrm{iterRadiusAt}(F, z) +
\mathrm{edist}(x, z)$ for all $x, z \in X$. -/
theorem iterRadiusAt_le_add_edist (F : Y → Set Y) (x z : X) :
    iterRadiusAt F x ≤ iterRadiusAt F z + edist x z := by
  by_contra! hlt
  obtain ⟨c, hbc, hcx⟩ := exists_between hlt
  have hed_ne_top : edist x z ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hbc
    exact not_top_lt hbc
  have hed_lt : edist x z < c := lt_of_le_of_lt le_add_self hbc
  have hrad_lt : iterRadiusAt F z < c - edist x z := by
    by_contra! hle
    have hc_le : c ≤ iterRadiusAt F z + edist x z := by
      calc c = (c - edist x z) + edist x z := (tsub_add_cancel_of_le hed_lt.le).symm
        _ ≤ iterRadiusAt F z + edist x z := by gcongr
    exact not_lt_of_ge hc_le hbc
  obtain ⟨n, hn⟩ := exists_iterSubspaceSet_subset_eball_of_iterRadiusAt_lt hrad_lt
  have hsub : iterSubspaceSet F n ⊆ Metric.eball x c := by
    intro y hy
    have hyz : edist y z < c - edist x z := Metric.mem_eball.mp (hn hy)
    refine Metric.mem_eball.mpr ?_
    calc edist y x ≤ edist y z + edist z x := edist_triangle y z x
      _ = edist y z + edist x z := by rw [edist_comm z x]
      _ < (c - edist x z) + edist x z := ENNReal.add_lt_add_right hed_ne_top hyz
      _ ≤ c := (tsub_add_cancel_of_le hed_lt.le).le
  have hc_pos : 0 < c := zero_le.trans_lt hbc
  exact not_le_of_gt hcx (iterRadiusAt_le_of_iterSubspaceSet_subset_eball hc_pos hsub)

/-- In any pseudometric space $X$, the metric mapping center `metricMapCenter F` is closed (for
both finite and infinite values of `iterRadius F`). -/
theorem isClosed_metricMapCenter (F : Y → Set Y) : IsClosed (metricMapCenter F) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [mem_metricMapCenter_iff_le]
  by_contra! hlt
  obtain ⟨c, hrc, hcx⟩ := exists_between hlt
  obtain ⟨c', hrc', hc'c⟩ := exists_between hrc
  have hc'_ne_top : c' ≠ ⊤ := ne_top_of_lt hc'c
  set δ : ℝ≥0∞ := c' - iterRadius F
  have hδ_pos : 0 < δ := tsub_pos_iff_lt.mpr hrc'
  have hδ_ne_top : δ ≠ ⊤ := ne_top_of_le_ne_top hc'_ne_top tsub_le_self
  have hε_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hx δ.toReal hε_pos
  have hdist_xz : dist x z ≤ δ.toReal := by linarith [dist_comm x z]
  have hed_le : edist x z ≤ δ := by
    rw [edist_dist, ← ENNReal.ofReal_toReal hδ_ne_top]
    exact ENNReal.ofReal_le_ofReal hdist_xz
  have hle_c' : iterRadiusAt F x ≤ c' := by
    calc iterRadiusAt F x ≤ iterRadiusAt F z + edist x z := iterRadiusAt_le_add_edist F x z
      _ = iterRadius F + edist x z := by rw [mem_metricMapCenter.mp hz]
      _ ≤ iterRadius F + δ := by gcongr
      _ = c' := add_tsub_cancel_of_le hrc'.le
  exact not_le_of_gt (hc'c.trans hcx) hle_c'

/-- Any two entourages in `naturalPrimitiveBase X` are comparable under subset inclusion. -/
theorem subset_or_subset_of_mem_naturalPrimitiveBase {B₁ B₂ : Set (X × X)}
    (hB₁ : B₁ ∈ naturalPrimitiveBase X) (hB₂ : B₂ ∈ naturalPrimitiveBase X) :
    B₁ ⊆ B₂ ∨ B₂ ⊆ B₁ := by
  rcases mem_naturalPrimitiveBase_iff.mp hB₁ with ⟨r₁, _, rfl⟩ | rfl
  · rcases mem_naturalPrimitiveBase_iff.mp hB₂ with ⟨r₂, _, rfl⟩ | rfl
    · rcases le_total r₁ r₂ with hr | hr
      · exact Or.inl fun _ hp ↦ lt_of_lt_of_le hp hr
      · exact Or.inr fun _ hp ↦ lt_of_lt_of_le hp hr
    · exact Or.inl (Set.subset_univ _)
  · exact Or.inr (Set.subset_univ _)

end ClosedMetricMapCenter

/-! ### Convexity of Set and Mapping Centers in Ambient Vector Spaces -/

private lemma mem_pointMapCoveringEntourages_of_subset {X : Type*} {ℬ : Set (Set (X × X))}
    {Y : Set X} {F : Y → Set Y} {x : X} {B₁ B₂ : Set (X × X)}
    (hB₁ : B₁ ∈ pointMapCoveringEntourages ℬ F x) (hB₂ : B₂ ∈ ℬ) (hsub : B₁ ⊆ B₂) :
    B₂ ∈ pointMapCoveringEntourages ℬ F x := by
  obtain ⟨_, n, hn⟩ := mem_pointMapCoveringEntourages.mp hB₁
  exact mem_pointMapCoveringEntourages.mpr ⟨hB₂, n, hn.trans (entouragePointBall_mono hsub x)⟩

section AmbientCenterConvexity

variable {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]

/-- If $Y \subseteq S$, every $B \in \mathcal{B}$ is symmetric, and $B(y) \cap S$ is convex for
every $B \in \mathcal{B}$ and $y \in S$, then any relation in $\mathcal{B}$ covering iterates of
$F$ around both $x \in S$ and $z \in S$ also covers an iterate of $F$ around every convex
combination $a \cdot x + b \cdot z$. -/
theorem inter_pointMapCoveringEntourages_subset_combo {ℬ : Set (Set (Z × Z))} {S Y : Set Z}
    {F : Y → Set Y} {x z : Z} {a b : ℝ} (hYS : Y ⊆ S)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y ∈ S, Convex ℝ (entouragePointBall B y ∩ S))
    (hxS : x ∈ S) (hzS : z ∈ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    pointMapCoveringEntourages ℬ F x ∩ pointMapCoveringEntourages ℬ F z ⊆
      pointMapCoveringEntourages ℬ F (a • x + b • z) := by
  rintro B ⟨hBx, hBz⟩
  obtain ⟨hB_mem, n₁, hn₁⟩ := mem_pointMapCoveringEntourages.mp hBx
  obtain ⟨_, n₂, hn₂⟩ := mem_pointMapCoveringEntourages.mp hBz
  refine mem_pointMapCoveringEntourages.mpr ⟨hB_mem, max n₁ n₂, fun y hy ↦ ?_⟩
  have hyS : y ∈ S := hYS (iterSubspaceSet_subset F (max n₁ n₂) hy)
  have hyx : y ∈ entouragePointBall B x :=
    hn₁ (iterSubspaceSet_antitone F (le_max_left n₁ n₂) hy)
  have hyz : y ∈ entouragePointBall B z :=
    hn₂ (iterSubspaceSet_antitone F (le_max_right n₁ n₂) hy)
  have hxy : x ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hyx
  have hzy : z ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hyz
  have hw : a • x + b • z ∈ entouragePointBall B y ∩ S :=
    hConv B hB_mem y hyS ⟨hxy, hxS⟩ ⟨hzy, hzS⟩ ha hb hab
  rw [← hSymm B hB_mem, mem_entouragePointBall_entourageSymm]
  exact hw.1

/-- If $S \subseteq Z$ is convex, $A \subseteq S$, every $B \in \mathcal{B}$ is symmetric, and
$B(y) \cap S$ is convex for every $B \in \mathcal{B}$ and $y \in S$, then the intersected set
center $c_{\mathcal{B}}(A) \cap S$ is convex. -/
theorem convex_setCenter_inter {ℬ : Set (Set (Z × Z))} {S A : Set Z} (hS : Convex ℝ S)
    (hAS : A ⊆ S) (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y ∈ S, Convex ℝ (entouragePointBall B y ∩ S)) :
    Convex ℝ (setCenter ℬ A ∩ S) := by
  intro x ⟨hxC, hxS⟩ z ⟨hzC, hzS⟩ a b ha hb hab
  refine ⟨?_, hS hxS hzS ha hb hab⟩
  rw [mem_setCenter_iff_pointCoveringEntourages_eq]
  refine Set.Subset.antisymm (pointCoveringEntourages_subset_coveringEntourages ℬ A _) ?_
  intro B hB
  have hBx : B ∈ pointCoveringEntourages ℬ A x := by
    rwa [pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter hxC]
  have hBz : B ∈ pointCoveringEntourages ℬ A z := by
    rwa [pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter hzC]
  obtain ⟨hB_mem, hAx⟩ := mem_pointCoveringEntourages.mp hBx
  obtain ⟨_, hAz⟩ := mem_pointCoveringEntourages.mp hBz
  refine mem_pointCoveringEntourages.mpr ⟨hB_mem, fun y hy ↦ ?_⟩
  have hxy : x ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hAx hy
  have hzy : z ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hAz hy
  have hw : a • x + b • z ∈ entouragePointBall B y ∩ S :=
    hConv B hB_mem y (hAS hy) ⟨hxy, hxS⟩ ⟨hzy, hzS⟩ ha hb hab
  rw [← hSymm B hB_mem, mem_entouragePointBall_entourageSymm]
  exact hw.1

/-- Whole-space specialization of `convex_setCenter_inter`: if every $B \in \mathcal{B}$ is
symmetric and has convex point balls on $Z$, then $c_{\mathcal{B}}(A)$ is convex for every
$A \subseteq Z$. -/
theorem convex_setCenter {ℬ : Set (Set (Z × Z))} {A : Set Z}
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : Z, Convex ℝ (entouragePointBall B y)) :
    Convex ℝ (setCenter ℬ A) := by
  simpa only [Set.inter_univ] using
    convex_setCenter_inter convex_univ (Set.subset_univ A) hSymm
      (fun B hB y _ ↦ by simpa only [Set.inter_univ] using hConv B hB y)

/-- If $S \subseteq Z$ is convex, $Y \subseteq S$, $\mathcal{B}$ is totally ordered by inclusion,
every $B \in \mathcal{B}$ is symmetric, and $B(y) \cap S$ is convex for every $B \in \mathcal{B}$
and $y \in S$, then the intersected mapping center $c_{\mathcal{B}}(F) \cap S$ is convex. -/
theorem convex_mapCenter_inter_of_subset_total {ℬ : Set (Set (Z × Z))} {S Y : Set Z}
    {F : Y → Set Y} (hS : Convex ℝ S) (hYS : Y ⊆ S)
    (hTot : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ⊆ B₂ ∨ B₂ ⊆ B₁)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y ∈ S, Convex ℝ (entouragePointBall B y ∩ S)) :
    Convex ℝ (mapCenter ℬ F ∩ S) := by
  intro x ⟨hxC, hxS⟩ z ⟨hzC, hzS⟩ a b ha hb hab
  refine ⟨?_, hS hxS hzS ha hb hab⟩
  have hcombo :=
    inter_pointMapCoveringEntourages_subset_combo (F := F) hYS hSymm hConv hxS hzS ha hb hab
  by_cases hxz : pointMapCoveringEntourages ℬ F x ⊆ pointMapCoveringEntourages ℬ F z
  · exact mem_mapCenter_of_pointMapCoveringEntourages_subset hxC
      ((Set.subset_inter Set.Subset.rfl hxz).trans hcombo)
  · obtain ⟨B₁, hB₁x, hB₁z⟩ := Set.not_subset.mp hxz
    have hzx : pointMapCoveringEntourages ℬ F z ⊆ pointMapCoveringEntourages ℬ F x := by
      intro B₂ hB₂z
      have hB₁_mem : B₁ ∈ ℬ := (mem_pointMapCoveringEntourages.mp hB₁x).1
      have hB₂_mem : B₂ ∈ ℬ := (mem_pointMapCoveringEntourages.mp hB₂z).1
      rcases hTot B₁ hB₁_mem B₂ hB₂_mem with h12 | h21
      · exact mem_pointMapCoveringEntourages_of_subset hB₁x hB₂_mem h12
      · exact False.elim (hB₁z (mem_pointMapCoveringEntourages_of_subset hB₂z hB₁_mem h21))
    exact mem_mapCenter_of_pointMapCoveringEntourages_subset hzC
      ((Set.subset_inter hzx Set.Subset.rfl).trans hcombo)

/-- Whole-space specialization of `convex_mapCenter_inter_of_subset_total`: when $\mathcal{B}$ is
totally ordered by inclusion and every $B \in \mathcal{B}$ is symmetric with convex point balls on
$Z$, the mapping center $c_{\mathcal{B}}(F)$ is convex. -/
theorem convex_mapCenter_of_subset_total {ℬ : Set (Set (Z × Z))} {Y : Set Z} {F : Y → Set Y}
    (hTot : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ⊆ B₂ ∨ B₂ ⊆ B₁)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : Z, Convex ℝ (entouragePointBall B y)) :
    Convex ℝ (mapCenter ℬ F) := by
  simpa only [Set.inter_univ] using
    convex_mapCenter_inter_of_subset_total (F := F) convex_univ (Set.subset_univ Y) hTot hSymm
      (fun B hB y _ ↦ by simpa only [Set.inter_univ] using hConv B hB y)

/-- If $S \subseteq Z$ is convex, $Y \subseteq S$, every central point in $c_{\mathcal{B}}(F) \cap
S$ has `pointMapCoveringEntourages ℬ F x = mapCoveringEntourages ℬ F`, every $B \in \mathcal{B}$ is
symmetric, and $B(y) \cap S$ is convex for all $B \in \mathcal{B}$ and $y \in S$, then
$c_{\mathcal{B}}(F) \cap S$ is convex. -/
theorem convex_mapCenter_inter_of_pointMapCoveringEntourages_eq {ℬ : Set (Set (Z × Z))}
    {S Y : Set Z} {F : Y → Set Y} (hS : Convex ℝ S) (hYS : Y ⊆ S)
    (hExact : ∀ x ∈ mapCenter ℬ F ∩ S,
      pointMapCoveringEntourages ℬ F x = mapCoveringEntourages ℬ F)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y ∈ S, Convex ℝ (entouragePointBall B y ∩ S)) :
    Convex ℝ (mapCenter ℬ F ∩ S) := by
  intro x hx z hz a b ha hb hab
  refine ⟨?_, hS hx.2 hz.2 ha hb hab⟩
  have hcombo :=
    inter_pointMapCoveringEntourages_subset_combo (F := F) hYS hSymm hConv hx.2 hz.2 ha hb hab
  have hxz : pointMapCoveringEntourages ℬ F x ⊆ pointMapCoveringEntourages ℬ F z := by
    rw [hExact x hx, hExact z hz]
  exact mem_mapCenter_of_pointMapCoveringEntourages_subset hx.1
    ((Set.subset_inter Set.Subset.rfl hxz).trans hcombo)

/-- Whole-space specialization of `convex_mapCenter_inter_of_pointMapCoveringEntourages_eq`. -/
theorem convex_mapCenter_of_pointMapCoveringEntourages_eq {ℬ : Set (Set (Z × Z))} {Y : Set Z}
    {F : Y → Set Y}
    (hExact : ∀ x ∈ mapCenter ℬ F, pointMapCoveringEntourages ℬ F x = mapCoveringEntourages ℬ F)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : Z, Convex ℝ (entouragePointBall B y)) :
    Convex ℝ (mapCenter ℬ F) := by
  simpa only [Set.inter_univ] using
    convex_mapCenter_inter_of_pointMapCoveringEntourages_eq (F := F) convex_univ
      (Set.subset_univ Y) (fun x hx ↦ hExact x hx.1) hSymm
      (fun B hB y _ ↦ by simpa only [Set.inter_univ] using hConv B hB y)

end AmbientCenterConvexity

/-! ### Convexity of Set and Mapping Centers on Convex Subtypes -/

section SubtypeCenterConvexity

variable {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]

private lemma inter_pointMapCoveringEntourages_subtype_subset_combo {X : Set Z} (hX : Convex ℝ X)
    {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y} {x z : X} {a b : ℝ}
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : X, Convex ℝ (Subtype.val '' entouragePointBall B y))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    pointMapCoveringEntourages ℬ F x ∩ pointMapCoveringEntourages ℬ F z ⊆
      pointMapCoveringEntourages ℬ F ⟨a • x.1 + b • z.1, hX x.2 z.2 ha hb hab⟩ := by
  rintro B ⟨hBx, hBz⟩
  obtain ⟨hB_mem, n₁, hn₁⟩ := mem_pointMapCoveringEntourages.mp hBx
  obtain ⟨_, n₂, hn₂⟩ := mem_pointMapCoveringEntourages.mp hBz
  refine mem_pointMapCoveringEntourages.mpr ⟨hB_mem, max n₁ n₂, fun y hy ↦ ?_⟩
  have hyx : y ∈ entouragePointBall B x :=
    hn₁ (iterSubspaceSet_antitone F (le_max_left n₁ n₂) hy)
  have hyz : y ∈ entouragePointBall B z :=
    hn₂ (iterSubspaceSet_antitone F (le_max_right n₁ n₂) hy)
  have hxy : x ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hyx
  have hzy : z ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hyz
  obtain ⟨w, hwB, hw_eq⟩ :=
    hConv B hB_mem y ⟨x, hxy, rfl⟩ ⟨z, hzy, rfl⟩ ha hb hab
  have hw_sub : (⟨a • x.1 + b • z.1, hX x.2 z.2 ha hb hab⟩ : X) = w :=
    Subtype.ext hw_eq.symm
  rw [← hSymm B hB_mem, mem_entouragePointBall_entourageSymm, hw_sub]
  exact hwB

/-- Subtype-carrier convexity of the set center: if $X \subseteq Z$ is convex, every
$B \in \mathcal{B} \subseteq \mathcal{P}(X \times X)$ is symmetric, and the ambient image of
every point ball $B(y)$ is convex in $Z$, then `Subtype.val '' setCenter ℬ A` is convex. -/
theorem convex_setCenter_subtype {X : Set Z} (hX : Convex ℝ X)
    {ℬ : Set (Set (X × X))} {A : Set X}
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : X, Convex ℝ (Subtype.val '' entouragePointBall B y)) :
    Convex ℝ (Subtype.val '' setCenter ℬ A) := by
  rintro _ ⟨x, hxC, rfl⟩ _ ⟨z, hzC, rfl⟩ a b ha hb hab
  let w : X := ⟨a • x.1 + b • z.1, hX x.2 z.2 ha hb hab⟩
  refine ⟨w, ?_, rfl⟩
  rw [mem_setCenter_iff_pointCoveringEntourages_eq]
  refine Set.Subset.antisymm (pointCoveringEntourages_subset_coveringEntourages ℬ A w) ?_
  intro B hB
  have hBx : B ∈ pointCoveringEntourages ℬ A x := by
    rwa [pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter hxC]
  have hBz : B ∈ pointCoveringEntourages ℬ A z := by
    rwa [pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter hzC]
  obtain ⟨hB_mem, hAx⟩ := mem_pointCoveringEntourages.mp hBx
  obtain ⟨_, hAz⟩ := mem_pointCoveringEntourages.mp hBz
  refine mem_pointCoveringEntourages.mpr ⟨hB_mem, fun y hy ↦ ?_⟩
  have hxy : x ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hAx hy
  have hzy : z ∈ entouragePointBall B y := by
    rw [← mem_entouragePointBall_entourageSymm, hSymm B hB_mem]
    exact hAz hy
  obtain ⟨w', hw'B, hw'_eq⟩ :=
    hConv B hB_mem y ⟨x, hxy, rfl⟩ ⟨z, hzy, rfl⟩ ha hb hab
  have hw_eq : w = w' := Subtype.ext hw'_eq.symm
  rw [← hSymm B hB_mem, mem_entouragePointBall_entourageSymm, hw_eq]
  exact hw'B

/-- Subtype-carrier convexity of the mapping center when $\mathcal{B} \subseteq
\mathcal{P}(X \times X)$ is totally ordered by inclusion on a convex subset $X \subseteq Z$. -/
theorem convex_mapCenter_subtype_of_subset_total {X : Set Z} (hX : Convex ℝ X)
    {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y}
    (hTot : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ⊆ B₂ ∨ B₂ ⊆ B₁)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : X, Convex ℝ (Subtype.val '' entouragePointBall B y)) :
    Convex ℝ (Subtype.val '' mapCenter ℬ F) := by
  rintro _ ⟨x, hxC, rfl⟩ _ ⟨z, hzC, rfl⟩ a b ha hb hab
  let w : X := ⟨a • x.1 + b • z.1, hX x.2 z.2 ha hb hab⟩
  refine ⟨w, ?_, rfl⟩
  have hcombo :=
    inter_pointMapCoveringEntourages_subtype_subset_combo (F := F) (x := x) (z := z)
      hX hSymm hConv ha hb hab
  by_cases hxz : pointMapCoveringEntourages ℬ F x ⊆ pointMapCoveringEntourages ℬ F z
  · exact mem_mapCenter_of_pointMapCoveringEntourages_subset hxC
      ((Set.subset_inter Set.Subset.rfl hxz).trans hcombo)
  · obtain ⟨B₁, hB₁x, hB₁z⟩ := Set.not_subset.mp hxz
    have hzx : pointMapCoveringEntourages ℬ F z ⊆ pointMapCoveringEntourages ℬ F x := by
      intro B₂ hB₂z
      have hB₁_mem : B₁ ∈ ℬ := (mem_pointMapCoveringEntourages.mp hB₁x).1
      have hB₂_mem : B₂ ∈ ℬ := (mem_pointMapCoveringEntourages.mp hB₂z).1
      rcases hTot B₁ hB₁_mem B₂ hB₂_mem with h12 | h21
      · exact mem_pointMapCoveringEntourages_of_subset hB₁x hB₂_mem h12
      · exact False.elim (hB₁z (mem_pointMapCoveringEntourages_of_subset hB₂z hB₁_mem h21))
    exact mem_mapCenter_of_pointMapCoveringEntourages_subset hzC
      ((Set.subset_inter hzx Set.Subset.rfl).trans hcombo)

/-- Subtype-carrier convexity of the mapping center when every central point $x \in
c_{\mathcal{B}}(F)$ satisfies `pointMapCoveringEntourages ℬ F x = mapCoveringEntourages ℬ F`. -/
theorem convex_mapCenter_subtype_of_pointMapCoveringEntourages_eq {X : Set Z} (hX : Convex ℝ X)
    {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y}
    (hExact : ∀ x ∈ mapCenter ℬ F, pointMapCoveringEntourages ℬ F x = mapCoveringEntourages ℬ F)
    (hSymm : ∀ B ∈ ℬ, entourageSymm B = B)
    (hConv : ∀ B ∈ ℬ, ∀ y : X, Convex ℝ (Subtype.val '' entouragePointBall B y)) :
    Convex ℝ (Subtype.val '' mapCenter ℬ F) := by
  rintro _ ⟨x, hxC, rfl⟩ _ ⟨z, hzC, rfl⟩ a b ha hb hab
  let w : X := ⟨a • x.1 + b • z.1, hX x.2 z.2 ha hb hab⟩
  refine ⟨w, ?_, rfl⟩
  have hcombo :=
    inter_pointMapCoveringEntourages_subtype_subset_combo (F := F) (x := x) (z := z)
      hX hSymm hConv ha hb hab
  have hxz : pointMapCoveringEntourages ℬ F x ⊆ pointMapCoveringEntourages ℬ F z := by
    rw [hExact x hxC, hExact z hzC]
  exact mem_mapCenter_of_pointMapCoveringEntourages_subset hxC
    ((Set.subset_inter Set.Subset.rfl hxz).trans hcombo)

end SubtypeCenterConvexity

/-! ### Normed-Space Mapping Center Convexity and Joint Non-Vacuity Witness -/

section NormedConvexAndWitness

variable {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {Y : Set Z}

/-- On any real seminormed space $Z$, the mapping center `mapCenter` with respect to
`naturalPrimitiveBase Z` is convex for every subspace correspondence $F : Y \to \mathcal{P}(Y)$. -/
theorem convex_mapCenter_naturalPrimitiveBase (F : Y → Set Y) :
    Convex ℝ (mapCenter (naturalPrimitiveBase Z) F) := by
  refine convex_mapCenter_of_subset_total
    (fun _ hB₁ _ hB₂ ↦ subset_or_subset_of_mem_naturalPrimitiveBase hB₁ hB₂)
    (fun _ ↦ entourageSymm_eq_of_mem_naturalPrimitiveBase) ?_
  intro B hB y
  rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, _, rfl⟩ | rfl
  · rw [entouragePointBall_dist_lt]
    exact convex_ball y r
  · rw [entouragePointBall_univ]
    exact convex_univ

/-- On any real seminormed space $Z$, the metric mapping center `metricMapCenter F` is convex for
every subspace correspondence $F : Y \to \mathcal{P}(Y)$. -/
theorem convex_metricMapCenter (F : Y → Set Y) : Convex ℝ (metricMapCenter F) := by
  intro x hx z hz a b ha hb hab
  rw [mem_metricMapCenter_iff_le]
  by_contra! hlt
  obtain ⟨t, hrt, htw⟩ := exists_between hlt
  have htx : iterRadiusAt F x < t := (mem_metricMapCenter.mp hx).trans_lt hrt
  have htz : iterRadiusAt F z < t := (mem_metricMapCenter.mp hz).trans_lt hrt
  obtain ⟨n₁, hn₁⟩ := exists_iterSubspaceSet_subset_eball_of_iterRadiusAt_lt htx
  obtain ⟨n₂, hn₂⟩ := exists_iterSubspaceSet_subset_eball_of_iterRadiusAt_lt htz
  have hsub : iterSubspaceSet F (max n₁ n₂) ⊆ Metric.eball (a • x + b • z) t := by
    intro y hy
    have hxy : x ∈ Metric.eball y t := by
      rw [Metric.mem_eball, edist_comm]
      exact Metric.mem_eball.mp
        (hn₁ (iterSubspaceSet_antitone F (le_max_left _ _) hy))
    have hzy : z ∈ Metric.eball y t := by
      rw [Metric.mem_eball, edist_comm]
      exact Metric.mem_eball.mp
        (hn₂ (iterSubspaceSet_antitone F (le_max_right _ _) hy))
    have hwy : a • x + b • z ∈ Metric.eball y t := convex_eball y t hxy hzy ha hb hab
    rwa [Metric.mem_eball, edist_comm] at hwy
  have ht_pos : 0 < t := zero_le.trans_lt hrt
  exact not_le_of_gt htw (iterRadiusAt_le_of_iterSubspaceSet_subset_eball ht_pos hsub)

/-- Joint non-vacuity witness on `ℝ` inhabiting all three claims of Lemma 13 (``):
restriction-center invariance for $f(y) = y / 2 + 1$, closedness and convexity of
`metricMapCenter`, convexity of `mapCenter (naturalPrimitiveBase ℝ)`, and nonemptiness of both
centers. -/
theorem intendedDomainWitness_lemma13_real :
    ∃ (Y : Set ℝ) (F : Y → Set Y),
      IsClosed (metricMapCenter F) ∧
      Convex ℝ (metricMapCenter F) ∧
      Convex ℝ (mapCenter (naturalPrimitiveBase ℝ) F) ∧
      (metricMapCenter F).Nonempty ∧
      (∃ f : ℝ → ℝ, ∃ hf : Set.MapsTo f Y Y,
        (∀ x ∈ resCenter (naturalPrimitiveBase ℝ) hf, ∀ B ∈ naturalPrimitiveBase ℝ,
          f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x)) ∧
        Set.MapsTo f (resCenter (naturalPrimitiveBase ℝ) hf)
          (resCenter (naturalPrimitiveBase ℝ) hf) ∧
        (resCenter (naturalPrimitiveBase ℝ) hf).Nonempty) := by
  let Y : Set ℝ := Set.Icc (0 : ℝ) 4
  let F : Y → Set Y := fun y ↦
    {⟨y.1 / 2 + 1, by constructor <;> linarith [y.2.1, y.2.2]⟩}
  have hbound : ∀ (n : ℕ) (u : ℝ), u ∈ iterSubspaceSet F n → |u - 2| ≤ 2 / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rw [iterSubspaceSet_zero] at hu
      rw [pow_zero, div_one, abs_le]
      constructor <;> linarith [hu.1, hu.2]
    | succ k ih =>
      intro u hu
      rcases hu with ⟨w, hw, rfl⟩
      rcases mem_multivaluedImage.mp hw with ⟨y, hy, hyw⟩
      have hwy : w.1 = y.1 / 2 + 1 := by
        have hsing : w = ⟨y.1 / 2 + 1, by constructor <;> linarith [y.2.1, y.2.2]⟩ := by
          simpa [F] using hyw
        exact congrArg Subtype.val hsing
      have hy_bound : |y.1 - 2| ≤ 2 / (2 : ℝ) ^ k := ih y.1 ⟨y, hy, rfl⟩
      rw [hwy]
      have habs : |y.1 / 2 + 1 - 2| = |y.1 - 2| / 2 := by
        have hlin : y.1 / 2 + 1 - 2 = (y.1 - 2) / 2 := by ring
        rw [hlin, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs, pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right hy_bound (by norm_num)
  have h_iter_ball :
      ∀ {r : ℝ}, 0 < r → ∃ n : ℕ, iterSubspaceSet F n ⊆ Metric.ball (2 : ℝ) r := by
    intro r hr_pos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / r) one_lt_two
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv_lt : 2 / (2 : ℝ) ^ n < r := by
      rw [div_lt_iff₀ hpow_pos]
      have hmul : 2 / r * r < (2 : ℝ) ^ n * r := mul_lt_mul_of_pos_right hn hr_pos
      rw [div_mul_cancel₀ _ hr_pos.ne', mul_comm] at hmul
      exact hmul
    refine ⟨n, fun u hu ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (hbound n u hu) hdiv_lt
  have hrad_zero : iterRadiusAt F 2 = 0 := by
    by_contra! hne
    have hpos : 0 < iterRadiusAt F 2 := pos_iff_ne_zero.mpr hne
    obtain ⟨t, ht_pos, ht_lt⟩ := exists_between (lt_min hpos (zero_lt_one : (0 : ℝ≥0∞) < 1))
    have ht_lt_rad : t < iterRadiusAt F 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have ht_lt_one : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
    have ht_ne_top : t ≠ ⊤ := ne_top_of_lt ht_lt_one
    have hr_pos : 0 < t.toReal := ENNReal.toReal_pos ht_pos.ne' ht_ne_top
    obtain ⟨n, hn⟩ := h_iter_ball hr_pos
    have hsub : iterSubspaceSet F n ⊆ Metric.eball (2 : ℝ) t := by
      rwa [← ENNReal.ofReal_toReal ht_ne_top, eball_ofReal]
    exact not_le_of_gt ht_lt_rad (iterRadiusAt_le_of_iterSubspaceSet_subset_eball ht_pos hsub)
  have hmem2 : (2 : ℝ) ∈ metricMapCenter F := by
    rw [mem_metricMapCenter_iff_le, hrad_zero]
    exact zero_le
  let f : ℝ → ℝ := fun y ↦ y / 2 + 1
  have hf : Set.MapsTo f Y Y :=
    fun y hy ↦ ⟨by dsimp [f]; linarith [hy.1], by dsimp [f]; linarith [hy.2]⟩
  have hf_contr : ∀ x ∈ resCenter (naturalPrimitiveBase ℝ) hf, ∀ B ∈ naturalPrimitiveBase ℝ,
      f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x) := by
    intro x _ B hB
    rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, hr, rfl⟩ | rfl
    · rw [entouragePointBall_dist_lt, entouragePointBall_dist_lt]
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      have habs : |f y - f x| = |y - x| / 2 := by
        have hlin : f y - f x = (y - x) / 2 := by simp only [f]; ring
        rw [hlin, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [entouragePointBall_univ]
      exact Set.subset_univ _
  have h2_cov : ∀ B ∈ naturalPrimitiveBase ℝ,
      B ∈ pointMapCoveringEntourages (naturalPrimitiveBase ℝ) (restrictSingletonMap hf) 2 := by
    intro B hB
    rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, hr, rfl⟩ | rfl
    · obtain ⟨n, hn⟩ := h_iter_ball hr
      refine mem_pointMapCoveringEntourages.mpr ⟨dist_lt_mem_naturalPrimitiveBase hr, n, ?_⟩
      rwa [entouragePointBall_dist_lt]
    · refine mem_pointMapCoveringEntourages.mpr ⟨univ_mem_naturalPrimitiveBase ℝ, 0, ?_⟩
      rw [entouragePointBall_univ]
      exact Set.subset_univ _
  have hcov_eq : mapCoveringEntourages (naturalPrimitiveBase ℝ) (restrictSingletonMap hf) =
      pointMapCoveringEntourages (naturalPrimitiveBase ℝ) (restrictSingletonMap hf) 2 :=
    Set.Subset.antisymm (fun B hB ↦ h2_cov B (mem_mapCoveringEntourages.mp hB).1)
      (pointMapCoveringEntourages_subset_mapCoveringEntourages _ _ _)
  have hmem2_res : (2 : ℝ) ∈ resCenter (naturalPrimitiveBase ℝ) hf := by
    rw [mem_resCenter_iff, mem_mapCenter, isMapCentralPoint_iff, hcov_eq]
  exact ⟨Y, F, isClosed_metricMapCenter F, convex_metricMapCenter F,
    convex_mapCenter_naturalPrimitiveBase F, ⟨2, hmem2⟩,
    ⟨f, hf, hf_contr, mapsTo_resCenter hf hf_contr, ⟨2, hmem2_res⟩⟩⟩

end NormedConvexAndWitness

end Papers.arxiv_2104_03687
