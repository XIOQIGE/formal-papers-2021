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
public import Papers.arxiv_2104_03687.Defs
public import Papers.arxiv_2104_03687.PrimitiveUniformity

/-!
# Fixed Point Theorems for Primitive Uniform Spaces (`arXiv:2104.03687v1`)

Formalizes Theorems ``, ``, ``, `` and Corollary
`` (`\eqref{co4}`, `\eqref{co6}`) from Lech Pasicki, *Nonexpansive fixed point theorems
for primitive uniform spaces* (`arXiv:2104.03687v1`, `main.tex`),
together with Hausdorff characterizations (`hausdorffEDist`, `hausdorffDist`, and
`Metric.ClosedBoundeds`) and a non-degenerate Chebyshev-center witness on $\mathbb{R}$, strictly
inside `namespace Papers.arxiv_2104_03687`.
-/

public section

namespace Papers.arxiv_2104_03687

open UniformSpace Metric
open scoped ENNReal NNReal

/-! ### Single-Valued Fixed Point Theorems under Restricted Center Preservation -/

section SingleValuedFixedPoint

variable {X : Type*} {ℬ : Set (Set (X × X))} {f : X → X} {Y : Set X} {x : X}

/-- Center invariance under local point-ball contraction (``, `\eqref{co4}`): if
$f(Y) \subseteq Y$, $x \in c_{\mathcal{B}}(f|_Y)$, and $f(Y \cap B(x)) \subseteq B(f(x))$ for all
$B \in \mathcal{B}$, then $f(x) \in c_{\mathcal{B}}(f|_Y)$. -/
theorem mem_resCenter_apply_of_image_inter_subset (hf : Set.MapsTo f Y Y)
    (hx : x ∈ resCenter ℬ hf)
    (hB : ∀ B ∈ ℬ, f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x)) :
    f x ∈ resCenter ℬ hf := by
  rw [mem_resCenter_iff] at hx ⊢
  refine mem_mapCenter_of_pointMapCoveringEntourages_subset hx fun B hBx ↦ ?_
  rcases mem_pointMapCoveringEntourages.mp hBx with ⟨hB_mem, n, hn⟩
  have hn_sub_Y : (f^[n]) '' Y ⊆ Y := by
    rw [← iterSubspaceSet_restrictSingletonMap hf n]
    exact iterSubspaceSet_subset (restrictSingletonMap hf) n
  rw [iterSubspaceSet_restrictSingletonMap hf n] at hn
  refine mem_pointMapCoveringEntourages.mpr ⟨hB_mem, n + 1, ?_⟩
  rw [iterSubspaceSet_restrictSingletonMap hf (n + 1), Function.iterate_succ', Set.image_comp]
  exact (Set.image_mono (Set.subset_inter hn_sub_Y hn)).trans (hB B hB_mem)

/-- If $f(Y) \subseteq Y$, $x \in c_{\mathcal{B}}(f|_Y)$, $f(Y \cap B(x)) \subseteq B(f(x))$ for
all $B \in \mathcal{B}$, and $c_{\mathcal{B}}(f|_Y)$ is a subsingleton, then $f(x) = x$
(``, `\eqref{co4}`). -/
theorem isFixedPt_of_subsingleton_resCenter_of_image_inter_subset (hf : Set.MapsTo f Y Y)
    (hx : x ∈ resCenter ℬ hf)
    (hB : ∀ B ∈ ℬ, f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x))
    (hSing : (resCenter ℬ hf).Subsingleton) : Function.IsFixedPt f x :=
  hSing (mem_resCenter_apply_of_image_inter_subset hf hx hB) hx

/-- If $f(Y) \subseteq Y$, $x \in c_{\mathcal{B}}(f|_Y)$, $f(Y \cap B(x)) \subseteq B(f(x))$ for
all $B \in \mathcal{B}$, and $c_{\mathcal{B}}(f|_Y)$ is a singleton, then $f(x) = x$
(``, `\eqref{co4}`). -/
theorem isFixedPt_of_resCenter_eq_singleton_of_image_inter_subset (hf : Set.MapsTo f Y Y)
    (hx : x ∈ resCenter ℬ hf)
    (hB : ∀ B ∈ ℬ, f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x))
    (hSing : ∃ w : X, resCenter ℬ hf = {w}) : Function.IsFixedPt f x := by
  obtain ⟨w, hw⟩ := hSing
  exact isFixedPt_of_subsingleton_resCenter_of_image_inter_subset hf hx hB
    (hw ▸ Set.subsingleton_singleton)

/-- Combined center-preservation and fixed-point theorem under local point-ball contraction
(``, `\eqref{co4}`). -/
theorem mem_resCenter_and_isFixedPt_of_image_inter_subset (hf : Set.MapsTo f Y Y)
    (hx : x ∈ resCenter ℬ hf)
    (hB : ∀ B ∈ ℬ, f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x)) :
    f x ∈ resCenter ℬ hf ∧ ((∃ w : X, resCenter ℬ hf = {w}) → Function.IsFixedPt f x) :=
  ⟨mem_resCenter_apply_of_image_inter_subset hf hx hB,
    isFixedPt_of_resCenter_eq_singleton_of_image_inter_subset hf hx hB⟩

/-- Every single-valued primitive nonexpansive map $f : X \to X$ satisfies
$f(Y \cap B(x)) \subseteq B(f(x))$ for any $Y \subseteq X$, $x \in X$, and $B \in \mathcal{B}$. -/
theorem IsPrimitiveNonexpansiveMap.image_inter_subset (hfne : IsPrimitiveNonexpansiveMap ℬ f)
    {B : Set (X × X)} (hB : B ∈ ℬ) :
    f '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (f x) :=
  (Set.image_mono Set.inter_subset_right).trans ((isPrimitiveNonexpansiveMap_iff.mp hfne) x B hB)

/-- Every single-valued primitive nonexpansive map leaving $Y$ invariant maps
$c_{\mathcal{B}}(f|_Y)$ into itself (``). -/
theorem IsPrimitiveNonexpansiveMap.mem_resCenter_apply (hfne : IsPrimitiveNonexpansiveMap ℬ f)
    (hf : Set.MapsTo f Y Y) (hx : x ∈ resCenter ℬ hf) : f x ∈ resCenter ℬ hf :=
  mem_resCenter_apply_of_image_inter_subset hf hx fun _ hB ↦ hfne.image_inter_subset hB

/-- If $f$ is primitive nonexpansive, $f(Y) \subseteq Y$, $x \in c_{\mathcal{B}}(f|_Y)$, and
$c_{\mathcal{B}}(f|_Y)$ is a subsingleton, then $f(x) = x$ (``). -/
theorem IsPrimitiveNonexpansiveMap.isFixedPt_of_subsingleton_resCenter
    (hfne : IsPrimitiveNonexpansiveMap ℬ f) (hf : Set.MapsTo f Y Y) (hx : x ∈ resCenter ℬ hf)
    (hSing : (resCenter ℬ hf).Subsingleton) : Function.IsFixedPt f x :=
  isFixedPt_of_subsingleton_resCenter_of_image_inter_subset hf hx
    (fun _ hB ↦ hfne.image_inter_subset hB) hSing

/-- If $f$ is primitive nonexpansive, $f(Y) \subseteq Y$, $x \in c_{\mathcal{B}}(f|_Y)$, and
$c_{\mathcal{B}}(f|_Y)$ is a singleton, then $f(x) = x$ (``). -/
theorem IsPrimitiveNonexpansiveMap.isFixedPt_of_resCenter_eq_singleton
    (hfne : IsPrimitiveNonexpansiveMap ℬ f) (hf : Set.MapsTo f Y Y) (hx : x ∈ resCenter ℬ hf)
    (hSing : ∃ w : X, resCenter ℬ hf = {w}) : Function.IsFixedPt f x :=
  isFixedPt_of_resCenter_eq_singleton_of_image_inter_subset hf hx
    (fun _ hB ↦ hfne.image_inter_subset hB) hSing

/-- Combined center-preservation and fixed-point theorem for a single-valued primitive nonexpansive
map leaving $Y$ invariant (``). -/
theorem IsPrimitiveNonexpansiveMap.mem_resCenter_and_isFixedPt
    (hfne : IsPrimitiveNonexpansiveMap ℬ f) (hf : Set.MapsTo f Y Y) (hx : x ∈ resCenter ℬ hf) :
    f x ∈ resCenter ℬ hf ∧ ((∃ w : X, resCenter ℬ hf = {w}) → Function.IsFixedPt f x) :=
  ⟨hfne.mem_resCenter_apply hf hx, hfne.isFixedPt_of_resCenter_eq_singleton hf hx⟩

end SingleValuedFixedPoint

/-! ### Multivalued Fixed Point Theorems via Singleton Set Centers -/

section MultivaluedFixedPoint

variable {X : Type*} {ℬ : Set (Set (X × X))} {F : X → Set X} {Y : Set X} {x : X}

/-- Multivalued fixed-point theorem via singleton set centers $c_{\mathcal{B}}(F(z)) \subseteq F(z)$
and local point-ball contraction of $f = c_{\mathcal{B}} \circ F$ (``). -/
theorem isMultivaluedFixedPt_of_resCenter_centerComp_eq_singleton
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z)
    (hf : Set.MapsTo (centerComp ℬ F) Y Y) (hx : x ∈ resCenter ℬ hf)
    (hB : ∀ B ∈ ℬ,
      centerComp ℬ F '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (centerComp ℬ F x))
    (hSing : ∃ w : X, resCenter ℬ hf = {w}) : Function.IsMultivaluedFixedPt F x :=
  isMultivaluedFixedPt_of_isFixedPt_centerComp (hSingF x) (hSubF x)
    (isFixedPt_of_resCenter_eq_singleton_of_image_inter_subset hf hx hB hSing)

/-- Combined center-preservation and multivalued fixed-point theorem via
$f = c_{\mathcal{B}} \circ F$ under local point-ball contraction (``). -/
theorem mem_resCenter_centerComp_and_isMultivaluedFixedPt_of_image_inter_subset
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z)
    (hf : Set.MapsTo (centerComp ℬ F) Y Y) (hx : x ∈ resCenter ℬ hf)
    (hB : ∀ B ∈ ℬ,
      centerComp ℬ F '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (centerComp ℬ F x)) :
    centerComp ℬ F x ∈ resCenter ℬ hf ∧
      ((∃ w : X, resCenter ℬ hf = {w}) → Function.IsMultivaluedFixedPt F x) :=
  ⟨mem_resCenter_apply_of_image_inter_subset hf hx hB,
    isMultivaluedFixedPt_of_resCenter_centerComp_eq_singleton hSingF hSubF hf hx hB⟩

/-- Specialization of `isMultivaluedFixedPt_of_resCenter_centerComp_eq_singleton` under
$F(Y) \subseteq Y$ (``). -/
theorem isMultivaluedFixedPt_of_multivaluedImage_subset_of_image_inter_subset
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z) (hFY : multivaluedImage F Y ⊆ Y)
    (hx : x ∈ resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY))
    (hB : ∀ B ∈ ℬ,
      centerComp ℬ F '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (centerComp ℬ F x))
    (hSing : ∃ w : X, resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) =
      {w}) : Function.IsMultivaluedFixedPt F x :=
  isMultivaluedFixedPt_of_resCenter_centerComp_eq_singleton hSingF hSubF
    (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY)
    hx hB hSing

/-- Combined center-preservation and multivalued fixed-point theorem under $F(Y) \subseteq Y$ and
local point-ball contraction of $c_{\mathcal{B}} \circ F$ (``). -/
theorem mem_resCenter_centerComp_and_isMultivaluedFixedPt_of_multivaluedImage_subset
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z) (hFY : multivaluedImage F Y ⊆ Y)
    (hx : x ∈ resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY))
    (hB : ∀ B ∈ ℬ,
      centerComp ℬ F '' (Y ∩ entouragePointBall B x) ⊆ entouragePointBall B (centerComp ℬ F x)) :
    centerComp ℬ F x ∈ resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) ∧
      ((∃ w : X, resCenter ℬ (mapsTo_centerComp_of_multivaluedImage_subset
          (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) = {w}) →
        Function.IsMultivaluedFixedPt F x) :=
  mem_resCenter_centerComp_and_isMultivaluedFixedPt_of_image_inter_subset hSingF hSubF
    (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY)
    hx hB

/-- Multivalued fixed-point theorem when $f = c_{\mathcal{B}} \circ F$ is primitive nonexpansive
and $c_{\mathcal{B}}(f|_Y)$ is a singleton (``). -/
theorem isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap_centerComp
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z)
    (hfne : IsPrimitiveNonexpansiveMap ℬ (centerComp ℬ F))
    (hf : Set.MapsTo (centerComp ℬ F) Y Y) (hx : x ∈ resCenter ℬ hf)
    (hSing : ∃ w : X, resCenter ℬ hf = {w}) : Function.IsMultivaluedFixedPt F x :=
  isMultivaluedFixedPt_of_resCenter_centerComp_eq_singleton hSingF hSubF hf hx
    (fun _ hB ↦ hfne.image_inter_subset hB) hSing

/-- Combined center-preservation and multivalued fixed-point theorem when
$f = c_{\mathcal{B}} \circ F$ is primitive nonexpansive (``). -/
theorem mem_resCenter_centerComp_and_isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z)
    (hfne : IsPrimitiveNonexpansiveMap ℬ (centerComp ℬ F))
    (hf : Set.MapsTo (centerComp ℬ F) Y Y) (hx : x ∈ resCenter ℬ hf) :
    centerComp ℬ F x ∈ resCenter ℬ hf ∧
      ((∃ w : X, resCenter ℬ hf = {w}) → Function.IsMultivaluedFixedPt F x) :=
  mem_resCenter_centerComp_and_isMultivaluedFixedPt_of_image_inter_subset hSingF hSubF hf hx
    fun _ hB ↦ hfne.image_inter_subset hB

/-- Specialization of `isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap_centerComp` under
$F(Y) \subseteq Y$ (``). -/
theorem isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap_of_multivaluedImage_subset
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z)
    (hfne : IsPrimitiveNonexpansiveMap ℬ (centerComp ℬ F)) (hFY : multivaluedImage F Y ⊆ Y)
    (hx : x ∈ resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY))
    (hSing : ∃ w : X, resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) =
      {w}) : Function.IsMultivaluedFixedPt F x :=
  isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap_centerComp hSingF hSubF hfne
    (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY)
    hx hSing

/-- Combined center-preservation and multivalued fixed-point theorem when
$c_{\mathcal{B}} \circ F$ is primitive nonexpansive and $F(Y) \subseteq Y$ (``). -/
theorem mem_resCenter_and_isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap_of_subset
    (hSingF : ∀ z : X, ∃ u : X, setCenter ℬ (F z) = {u})
    (hSubF : ∀ z : X, setCenter ℬ (F z) ⊆ F z)
    (hfne : IsPrimitiveNonexpansiveMap ℬ (centerComp ℬ F)) (hFY : multivaluedImage F Y ⊆ Y)
    (hx : x ∈ resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY)) :
    centerComp ℬ F x ∈ resCenter ℬ
      (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) ∧
      ((∃ w : X, resCenter ℬ (mapsTo_centerComp_of_multivaluedImage_subset
          (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) = {w}) →
        Function.IsMultivaluedFixedPt F x) :=
  mem_resCenter_centerComp_and_isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap hSingF hSubF hfne
    (mapsTo_centerComp_of_multivaluedImage_subset (fun y _ ↦ hSingF y) (fun y _ ↦ hSubF y) hFY) hx

end MultivaluedFixedPoint

/-! ### Hausdorff Characterization for the Natural Metric Base -/

section HausdorffCharacterization

variable {X : Type*} [PseudoMetricSpace X]

private lemma infEDist_le_edist_of_isPrimitiveNonexpansive {F : X → Set X}
    (h : IsPrimitiveNonexpansive (naturalPrimitiveBase X) F) {x y u : X} (hu : u ∈ F x) :
    infEDist u (F y) ≤ edist x y := by
  have hsub := isPrimitiveNonexpansive_iff_forall_subset.mp h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set r : ℝ := dist x y + (ε : ℝ)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hr : 0 < r := add_pos_of_nonneg_of_pos dist_nonneg hε_pos
  have hx_mem : x ∈ entouragePointBall {p : X × X | dist p.1 p.2 < r} y := by
    rw [entouragePointBall_dist_lt, mem_ball]; exact lt_add_of_pos_right (dist x y) hε_pos
  have hu_ball : u ∈ entourageSetBall {p : X × X | dist p.1 p.2 < r} (F y) :=
    hsub y _ (dist_lt_mem_naturalPrimitiveBase hr) x hx_mem hu
  rw [entourageSetBall_dist_lt, Set.mem_iUnion₂] at hu_ball
  rcases hu_ball with ⟨v, hv, huv⟩
  rw [mem_ball] at huv
  calc infEDist u (F y) ≤ edist u v := infEDist_le_edist_of_mem hv
    _ = ENNReal.ofReal (dist u v) := edist_dist u v
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal huv.le
    _ = ENNReal.ofReal (dist x y) + ENNReal.ofReal (ε : ℝ) :=
      ENNReal.ofReal_add dist_nonneg ε.coe_nonneg
    _ = edist x y + ↑ε := by rw [← edist_dist x y, ENNReal.ofReal_coe_nnreal]

/-- Point-ball characterization of primitive nonexpansiveness for `naturalPrimitiveBase X`:
$F(B(x, r)) \subseteq B(F(x), r)$ for all $x \in X$ and $r > 0$ iff $F(y) \subseteq
\bigcup_{a \in F(x)} B(a, r)$ for all $x \in X$, $r > 0$, and $y \in B(x, r)$
(`main.tex`, lines 170–176). -/
theorem isPrimitiveNonexpansive_naturalPrimitiveBase_iff_ball {F : X → Set X} :
    IsPrimitiveNonexpansive (naturalPrimitiveBase X) F ↔
      ∀ (x : X) (r : ℝ), 0 < r → ∀ y ∈ ball x r, F y ⊆ ⋃ a ∈ F x, ball a r := by
  rw [isPrimitiveNonexpansive_iff_forall_subset]
  constructor
  · intro h x r hr y hy
    have hB := h x _ (dist_lt_mem_naturalPrimitiveBase hr) y
      (by rwa [entouragePointBall_dist_lt])
    rwa [entourageSetBall_dist_lt] at hB
  · intro h x B hB y hy
    rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, hr, rfl⟩ | rfl
    · rw [entouragePointBall_dist_lt] at hy
      rw [entourageSetBall_dist_lt]
      exact h x r hr y hy
    · rw [entouragePointBall_univ] at hy
      intro v hv
      have hr : 0 < dist x y + 1 := by positivity
      have hy_ball : y ∈ Metric.ball x (dist x y + 1) := by
        rw [mem_ball, dist_comm]
        linarith
      obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.mp (h x (dist x y + 1) hr y hy_ball hv)
      rw [entourageSetBall_univ_of_nonempty ⟨a, ha⟩]
      exact Set.mem_univ v

/-- $F : X \to \mathcal{P}(X)$ is primitive nonexpansive for `naturalPrimitiveBase X` iff
$\mathrm{hausdorffEDist}(F(x), F(y)) \le \mathrm{edist}(x, y)$ for all $x, y \in X$
(``, `\eqref{co6}`). -/
theorem isPrimitiveNonexpansive_naturalPrimitiveBase_iff {F : X → Set X} :
    IsPrimitiveNonexpansive (naturalPrimitiveBase X) F ↔
      ∀ x y : X, hausdorffEDist (F x) (F y) ≤ edist x y := by
  constructor
  · intro h x y
    refine hausdorffEDist_le_of_infEDist
      (fun u hu ↦ infEDist_le_edist_of_isPrimitiveNonexpansive h hu) (fun v hv ↦ ?_)
    rw [edist_comm]; exact infEDist_le_edist_of_isPrimitiveNonexpansive h hv
  · intro h
    rw [isPrimitiveNonexpansive_iff_forall_subset]
    intro x B hB y hy v hv
    rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, hr, rfl⟩ | rfl
    · rw [entouragePointBall_dist_lt, mem_ball] at hy
      have hlt : hausdorffEDist (F y) (F x) < ENNReal.ofReal r :=
        (h y x).trans_lt (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hy)
      obtain ⟨u, hu, hvu⟩ := exists_edist_lt_of_hausdorffEDist_lt hv hlt
      rw [edist_dist] at hvu; rw [entourageSetBall_dist_lt, Set.mem_iUnion₂]
      exact ⟨u, hu, mem_ball.mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp hvu)⟩
    · have hne_top : hausdorffEDist (F y) (F x) ≠ ⊤ :=
        ne_top_of_le_ne_top (edist_ne_top y x) (h y x)
      rw [entourageSetBall_univ_of_nonempty (nonempty_of_hausdorffEDist_ne_top ⟨v, hv⟩ hne_top)]
      exact Set.mem_univ v

/-- A bounded-valued multivalued map $F : X \to \mathcal{P}(X)$ is primitive nonexpansive for
`naturalPrimitiveBase X` iff $D(F(x), F(y)) \le d(x, y)$ for all $x, y \in X$
(``, `\eqref{co6}`). -/
theorem isPrimitiveNonexpansive_naturalPrimitiveBase_iff_hausdorffDist {F : X → Set X}
    (hF : IsMultivaluedMap F) (hBdd : ∀ x : X, Bornology.IsBounded (F x)) :
    IsPrimitiveNonexpansive (naturalPrimitiveBase X) F ↔
      ∀ x y : X, hausdorffDist (F x) (F y) ≤ dist x y := by
  rw [isPrimitiveNonexpansive_naturalPrimitiveBase_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hfin : hausdorffEDist (F x) (F y) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hF.nonempty x) (hF.nonempty y) (hBdd x) (hBdd y)
  rw [hausdorffDist, edist_dist, ENNReal.le_ofReal_iff_toReal_le hfin dist_nonneg]

/-- A mapping $F : X \to \mathrm{ClosedBoundeds}(X)$ has primitive nonexpansive carrier
correspondence for `naturalPrimitiveBase X` iff $d(F(x), F(y)) \le d(x, y)$ for all $x, y \in X$
(``, `\eqref{co6}`). -/
theorem isPrimitiveNonexpansive_naturalPrimitiveBase_iff_closedBoundeds
    {F : X → ClosedBoundeds X} :
    IsPrimitiveNonexpansive (naturalPrimitiveBase X) (fun x ↦ (F x : Set X)) ↔
      ∀ x y : X, dist (F x) (F y) ≤ dist x y := by
  rw [isPrimitiveNonexpansive_naturalPrimitiveBase_iff_hausdorffDist
    (fun x ↦ (F x).nonempty) (fun x ↦ (F x).isBounded)]
  simp only [ClosedBoundeds.dist_eq]

end HausdorffCharacterization

/-! ### Chebyshev Centers on $\mathbb{R}$ and Joint Intended-Domain Non-Vacuity Witness -/

section RealWitness

private lemma Icc_subset_ball_iff {a b x r : ℝ} (hab : a ≤ b) :
    Set.Icc a b ⊆ ball x r ↔ |x - (a + b) / 2| + (b - a) / 2 < r := by
  constructor
  · intro h
    have ha : dist a x < r := mem_ball.mp (h ⟨le_rfl, hab⟩)
    have hb : dist b x < r := mem_ball.mp (h ⟨hab, le_rfl⟩)
    rw [Real.dist_eq, abs_lt] at ha hb
    rcases le_total ((a + b) / 2) x with hmx | hxm
    · rw [abs_of_nonneg (sub_nonneg.mpr hmx)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hxm)]; linarith
  · intro hr t ht
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hpos : x - (a + b) / 2 ≤ |x - (a + b) / 2| := le_abs_self _
    have hneg : (a + b) / 2 - x ≤ |x - (a + b) / 2| := by
      simpa [neg_sub] using neg_le_abs (x - (a + b) / 2)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- For every nonempty compact interval $[a, b] \subseteq \mathbb{R}$ ($a \le b$), the set center
with respect to `naturalPrimitiveBase ℝ` is the singleton midpoint $\{(a + b) / 2\}$. -/
theorem setCenter_naturalPrimitiveBase_Icc {a b : ℝ} (hab : a ≤ b) :
    setCenter (naturalPrimitiveBase ℝ) (Set.Icc a b) = {(a + b) / 2} := by
  set m : ℝ := (a + b) / 2 with hm
  ext x; rw [Set.mem_singleton_iff]
  constructor
  · intro hx; by_contra hne
    have hxm_pos : 0 < |x - m| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set r : ℝ := (b - a) / 2 + |x - m| / 2 with hr_def
    have hr : 0 < r := by positivity
    have hm_sub : Set.Icc a b ⊆ entouragePointBall {p : ℝ × ℝ | dist p.1 p.2 < r} m := by
      rw [entouragePointBall_dist_lt, Icc_subset_ball_iff hab, ← hm, sub_self, abs_zero, zero_add,
        hr_def]
      linarith
    have hB_cov : {p : ℝ × ℝ | dist p.1 p.2 < r} ∈
        coveringEntourages (naturalPrimitiveBase ℝ) (Set.Icc a b) :=
      mem_coveringEntourages.mpr ⟨dist_lt_mem_naturalPrimitiveBase hr, m, hm_sub⟩
    have hx_sub := subset_entouragePointBall_of_mem_setCenter hx hB_cov
    rw [entouragePointBall_dist_lt, Icc_subset_ball_iff hab, ← hm, hr_def] at hx_sub
    linarith
  · rintro rfl
    rw [mem_setCenter_iff_pointCoveringEntourages_eq]
    refine Set.Subset.antisymm (pointCoveringEntourages_subset_coveringEntourages _ _ _)
      fun B hB ↦ ?_
    rcases mem_coveringEntourages.mp hB with ⟨hB_base, z, hz⟩
    rcases mem_naturalPrimitiveBase_iff.mp hB_base with ⟨r, hr, rfl⟩ | rfl
    · rw [entouragePointBall_dist_lt, Icc_subset_ball_iff hab, ← hm] at hz
      refine mem_pointCoveringEntourages.mpr ⟨dist_lt_mem_naturalPrimitiveBase hr, ?_⟩
      rw [entouragePointBall_dist_lt, Icc_subset_ball_iff hab, ← hm, sub_self, abs_zero, zero_add]
      linarith [abs_nonneg (z - m)]
    · exact univ_mem_pointCoveringEntourages
        (isPrimitiveUniformity_naturalPrimitiveBase ℝ) (Set.Icc a b) m

/-- Concrete non-singleton multivalued mapping $F(x) = [x / 2 - 1, x / 2 + 1]$ on $\mathbb{R}$. -/
@[expose] noncomputable def halfIntervalMap (x : ℝ) : Set ℝ := Set.Icc (x / 2 - 1) (x / 2 + 1)

/-- Definitional unfolding of `halfIntervalMap`. -/
lemma halfIntervalMap_def : halfIntervalMap = fun x : ℝ ↦ Set.Icc (x / 2 - 1) (x / 2 + 1) := rfl

/-- Pointwise evaluation of `halfIntervalMap`. -/
@[simp, grind =]
lemma halfIntervalMap_apply (x : ℝ) : halfIntervalMap x = Set.Icc (x / 2 - 1) (x / 2 + 1) := rfl

/-- Concrete nonempty bounded invariant interval $Y = [-2, 2] \subseteq \mathbb{R}$ for
`halfIntervalMap`. -/
@[expose] def invariantBallReal : Set ℝ := Set.Icc (-2 : ℝ) 2

/-- Definitional unfolding of `invariantBallReal`. -/
lemma invariantBallReal_def : invariantBallReal = Set.Icc (-2 : ℝ) 2 := rfl

/-- Membership characterization for `invariantBallReal`. -/
@[simp, grind =]
lemma mem_invariantBallReal_iff {x : ℝ} : x ∈ invariantBallReal ↔ -2 ≤ x ∧ x ≤ 2 := Iff.rfl

/-- The interval `invariantBallReal` is nonempty. -/
theorem nonempty_invariantBallReal : invariantBallReal.Nonempty := ⟨0, by simp⟩

/-- `halfIntervalMap` is a nonempty-valued multivalued mapping on $\mathbb{R}$. -/
theorem isMultivaluedMap_halfIntervalMap : IsMultivaluedMap halfIntervalMap :=
  isMultivaluedMap_iff.mpr fun x ↦ Set.nonempty_Icc.mpr (by linarith)

/-- For every $x \in \mathbb{R}$, the set center of `halfIntervalMap x` with respect to
`naturalPrimitiveBase ℝ` is the singleton $\{x / 2\}$. -/
theorem setCenter_halfIntervalMap (x : ℝ) :
    setCenter (naturalPrimitiveBase ℝ) (halfIntervalMap x) = {x / 2} := by
  rw [halfIntervalMap_apply, setCenter_naturalPrimitiveBase_Icc (by linarith)]
  congr 1; ring

/-- For every $x \in \mathbb{R}$, the set center of `halfIntervalMap x` lies in
`halfIntervalMap x`. -/
theorem setCenter_halfIntervalMap_subset (x : ℝ) :
    setCenter (naturalPrimitiveBase ℝ) (halfIntervalMap x) ⊆ halfIntervalMap x := by
  rw [setCenter_halfIntervalMap, halfIntervalMap_apply, Set.singleton_subset_iff, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- The center composition $(c_{\mathcal{B}} \circ F)$ of `halfIntervalMap` with respect to
`naturalPrimitiveBase ℝ` equals $x \mapsto x / 2$. -/
theorem centerComp_halfIntervalMap :
    centerComp (naturalPrimitiveBase ℝ) halfIntervalMap = fun x : ℝ ↦ x / 2 :=
  funext fun x ↦ centerComp_eq_of_setCenter_eq_singleton (setCenter_halfIntervalMap x)

/-- `halfIntervalMap` is primitive nonexpansive on $\mathbb{R}$ with respect to
`naturalPrimitiveBase ℝ`. -/
theorem isPrimitiveNonexpansive_halfIntervalMap :
    IsPrimitiveNonexpansive (naturalPrimitiveBase ℝ) halfIntervalMap := by
  rw [isPrimitiveNonexpansive_naturalPrimitiveBase_iff_hausdorffDist
    isMultivaluedMap_halfIntervalMap (fun x ↦ by
      rw [halfIntervalMap_apply]; exact (isClosedBounded_Icc_real (by linarith)).isBounded)]
  intro x y
  refine hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · intro u hu
    rw [halfIntervalMap_apply, Set.mem_Icc] at hu
    refine ⟨u + (y - x) / 2, ?_, ?_⟩
    · rw [halfIntervalMap_apply, Set.mem_Icc]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [Real.dist_eq, Real.dist_eq, show u - (u + (y - x) / 2) = (x - y) / 2 by ring,
        abs_div, abs_two]
      linarith [abs_nonneg (x - y)]
  · intro v hv
    rw [halfIntervalMap_apply, Set.mem_Icc] at hv
    refine ⟨v + (x - y) / 2, ?_, ?_⟩
    · rw [halfIntervalMap_apply, Set.mem_Icc]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · rw [Real.dist_eq, Real.dist_eq, show v - (v + (x - y) / 2) = -((x - y) / 2) by ring,
        abs_neg, abs_div, abs_two]
      linarith [abs_nonneg (x - y)]

/-- The center composition of `halfIntervalMap` is a single-valued primitive nonexpansive map
with respect to `naturalPrimitiveBase ℝ`. -/
theorem isPrimitiveNonexpansiveMap_centerComp_halfIntervalMap :
    IsPrimitiveNonexpansiveMap (naturalPrimitiveBase ℝ)
      (centerComp (naturalPrimitiveBase ℝ) halfIntervalMap) := by
  rw [← isPrimitiveNonexpansive_singleton_iff, centerComp_halfIntervalMap,
    isPrimitiveNonexpansive_naturalPrimitiveBase_iff]
  intro x y
  rw [hausdorffEDist_singleton, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div, abs_two]
  linarith [abs_nonneg (x - y)]

/-- `halfIntervalMap` maps `invariantBallReal` into itself in the multivalued sense. -/
theorem multivaluedImage_halfIntervalMap_subset :
    multivaluedImage halfIntervalMap invariantBallReal ⊆ invariantBallReal := by
  intro y hy
  rcases mem_multivaluedImage.mp hy with ⟨x, hx, hyx⟩
  rw [mem_invariantBallReal_iff] at hx ⊢
  rw [halfIntervalMap_apply, Set.mem_Icc] at hyx
  exact ⟨by linarith [hx.1, hyx.1], by linarith [hx.2, hyx.2]⟩

/-- The center composition of `halfIntervalMap` maps `invariantBallReal` into itself. -/
theorem mapsTo_centerComp_halfIntervalMap :
    Set.MapsTo (centerComp (naturalPrimitiveBase ℝ) halfIntervalMap)
      invariantBallReal invariantBallReal :=
  mapsTo_centerComp_of_multivaluedImage_subset
    (fun y _ ↦ ⟨y / 2, setCenter_halfIntervalMap y⟩)
    (fun y _ ↦ setCenter_halfIntervalMap_subset y) multivaluedImage_halfIntervalMap_subset

private lemma iterate_half_apply (n : ℕ) (x : ℝ) :
    ((fun t : ℝ ↦ t / 2)^[n]) x = x / (2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, div_div, ← pow_succ']

private lemma exists_iterate_image_subset_ball_zero {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ((centerComp (naturalPrimitiveBase ℝ) halfIntervalMap)^[n]) ''
      invariantBallReal ⊆ ball (0 : ℝ) r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
  have hlt : 2 / (2 : ℝ) ^ n < r := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    nlinarith [(div_lt_iff₀ hr).mp hn]
  refine ⟨n, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [centerComp_halfIntervalMap, iterate_half_apply, mem_ball, Real.dist_eq, sub_zero, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  exact (div_le_div_of_nonneg_right (abs_le.mpr (mem_invariantBallReal_iff.mp hu))
    (by positivity)).trans_lt hlt

/-- The restricted mapping center of `centerComp (naturalPrimitiveBase ℝ) halfIntervalMap` on
`invariantBallReal` is the singleton $\{0\}$. -/
theorem resCenter_centerComp_halfIntervalMap
    (hf : Set.MapsTo (centerComp (naturalPrimitiveBase ℝ) halfIntervalMap)
      invariantBallReal invariantBallReal) :
    resCenter (naturalPrimitiveBase ℝ) hf = {(0 : ℝ)} := by
  have h0_pt : ∀ B ∈ naturalPrimitiveBase ℝ,
      B ∈ pointMapCoveringEntourages (naturalPrimitiveBase ℝ) (restrictSingletonMap hf) 0 := by
    intro B hB
    rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, hr, rfl⟩ | rfl
    · obtain ⟨n, hn⟩ := exists_iterate_image_subset_ball_zero hr
      refine mem_pointMapCoveringEntourages.mpr ⟨dist_lt_mem_naturalPrimitiveBase hr, n, ?_⟩
      rwa [iterSubspaceSet_restrictSingletonMap, entouragePointBall_dist_lt]
    · exact univ_mem_pointMapCoveringEntourages
        (isPrimitiveUniformity_naturalPrimitiveBase ℝ) _ 0
  ext x; rw [Set.mem_singleton_iff]
  constructor
  · intro hx; by_contra hx0
    have hB_cov : {p : ℝ × ℝ | dist p.1 p.2 < dist x 0} ∈
        mapCoveringEntourages (naturalPrimitiveBase ℝ) (restrictSingletonMap hf) :=
      pointMapCoveringEntourages_subset_mapCoveringEntourages _ _ 0
        (h0_pt _ (dist_lt_mem_naturalPrimitiveBase (dist_pos.mpr hx0)))
    have hx0_mem_pt : (x, (0 : ℝ)) ∈
        ⋂₀ pointMapCoveringEntourages (naturalPrimitiveBase ℝ) (restrictSingletonMap hf) x := by
      refine Set.mem_sInter.mpr fun B' hB' ↦ ?_
      rcases mem_pointMapCoveringEntourages.mp hB' with ⟨_, n, hn⟩
      rw [iterSubspaceSet_restrictSingletonMap] at hn
      have h0_iter : (0 : ℝ) ∈
          ((centerComp (naturalPrimitiveBase ℝ) halfIntervalMap)^[n]) '' invariantBallReal :=
        ⟨0, by simp, by rw [centerComp_halfIntervalMap, iterate_half_apply, zero_div]⟩
      exact mem_entouragePointBall.mp (hn h0_iter)
    have hx0_mem_cov := (mem_mapCenter_iff_sInter_subset.mp (mem_resCenter_iff.mp hx)) hx0_mem_pt
    exact lt_irrefl (dist x 0) (Set.mem_sInter.mp hx0_mem_cov _ hB_cov)
  · rintro rfl
    rw [mem_resCenter_iff, mem_mapCenter_iff_sInter_subset]
    exact Set.sInter_subset_sInter fun B hB ↦ h0_pt B (mem_mapCoveringEntourages.mp hB).1

/-- Zero is a multivalued fixed point of `halfIntervalMap`. -/
theorem isMultivaluedFixedPt_halfIntervalMap_zero :
    Function.IsMultivaluedFixedPt halfIntervalMap 0 := by
  have hx0 : (0 : ℝ) ∈ resCenter (naturalPrimitiveBase ℝ) mapsTo_centerComp_halfIntervalMap := by
    rw [resCenter_centerComp_halfIntervalMap]; exact Set.mem_singleton 0
  exact isMultivaluedFixedPt_of_isPrimitiveNonexpansiveMap_centerComp
    (fun z ↦ ⟨z / 2, setCenter_halfIntervalMap z⟩) setCenter_halfIntervalMap_subset
    isPrimitiveNonexpansiveMap_centerComp_halfIntervalMap mapsTo_centerComp_halfIntervalMap hx0
    ⟨0, resCenter_centerComp_halfIntervalMap mapsTo_centerComp_halfIntervalMap⟩

/-- Joint intended-domain non-vacuity witness on
$(\mathbb{R}, \mathrm{naturalPrimitiveBase}(\mathbb{R}))$ simultaneously inhabiting all
hypotheses and conclusions of the single-valued and multivalued primitive nonexpansive
fixed-point theorems on `halfIntervalMap` and `invariantBallReal`. -/
theorem intendedDomainWitness_halfIntervalMap :
    IsPrimitiveUniformity (naturalPrimitiveBase ℝ) ∧
      IsMultivaluedMap halfIntervalMap ∧
      (∀ x : ℝ,
        setCenter (naturalPrimitiveBase ℝ) (halfIntervalMap x) = {x / 2} ∧
          {x / 2} ⊆ halfIntervalMap x) ∧
      centerComp (naturalPrimitiveBase ℝ) halfIntervalMap = (fun x : ℝ ↦ x / 2) ∧
      IsPrimitiveNonexpansive (naturalPrimitiveBase ℝ) halfIntervalMap ∧
      IsPrimitiveNonexpansiveMap (naturalPrimitiveBase ℝ)
        (centerComp (naturalPrimitiveBase ℝ) halfIntervalMap) ∧
      multivaluedImage halfIntervalMap invariantBallReal ⊆ invariantBallReal ∧
      (∃ hf : Set.MapsTo (centerComp (naturalPrimitiveBase ℝ) halfIntervalMap)
          invariantBallReal invariantBallReal,
        resCenter (naturalPrimitiveBase ℝ) hf = {(0 : ℝ)}) ∧
      Function.IsMultivaluedFixedPt halfIntervalMap 0 ∧
      invariantBallReal.Nonempty ∧
      (∀ x y : ℝ, hausdorffDist (halfIntervalMap x) (halfIntervalMap y) ≤ dist x y) :=
  ⟨isPrimitiveUniformity_naturalPrimitiveBase ℝ, isMultivaluedMap_halfIntervalMap,
    fun x ↦ ⟨setCenter_halfIntervalMap x,
      setCenter_halfIntervalMap x ▸ setCenter_halfIntervalMap_subset x⟩,
    centerComp_halfIntervalMap, isPrimitiveNonexpansive_halfIntervalMap,
    isPrimitiveNonexpansiveMap_centerComp_halfIntervalMap, multivaluedImage_halfIntervalMap_subset,
    ⟨mapsTo_centerComp_halfIntervalMap,
      resCenter_centerComp_halfIntervalMap mapsTo_centerComp_halfIntervalMap⟩,
    isMultivaluedFixedPt_halfIntervalMap_zero, nonempty_invariantBallReal,
    (isPrimitiveNonexpansive_naturalPrimitiveBase_iff_hausdorffDist
      isMultivaluedMap_halfIntervalMap (fun x ↦ by
        rw [halfIntervalMap_apply]
        exact (isClosedBounded_Icc_real (by linarith)).isBounded)).mp
      isPrimitiveNonexpansive_halfIntervalMap⟩

end RealWitness

end Papers.arxiv_2104_03687
