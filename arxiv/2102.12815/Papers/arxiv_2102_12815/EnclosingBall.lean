module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Jung
public import Papers.arxiv_2102_12815.Subsets

/-!
# Enclosing Balls, Minimal Enclosing Balls, and Extended Enclosing Radius

This module formalizes the minimal enclosing ball and radius foundations in Section 2.2 of Remie
Janssen and Leonie van Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed Convex
Sets" (`arXiv:2102.12815`):

1. **Enclosing balls and minimal enclosing balls**: `IsEnclosingBall` and
   `IsMinimalEnclosingBall`, linked to `Metric.circumradius`, `Metric.IsCircumcenter`, and
   `Metric.circumcenter`, proving existence and joint center-radius uniqueness on nonempty bounded
   subsets of complete real inner product spaces (`existsUnique_isMinimalEnclosingBall`), closure
   and convex-hull invariance, and closed-convex-hull containment of centers
   (`IsMinimalEnclosingBall.mem_closure_convexHull`,
   `IsMinimalEnclosingBall.mem_of_isClosed_of_convex`).
2. **Extended enclosing radius (`enclosingERadius`)**: `ℝ≥0∞`-valued enclosing radius avoiding
   junk values on unbounded sets, characterizing `enclosingERadius = ⊤` (unbounded sets) and
   `enclosingERadius = 0` (subsingleton sets), and establishing monotonicity, isometric invariance,
   and positive-scaling homogeneity (`enclosingERadius_smul`).

## Main declarations

- `Papers.«arxiv-2102.12815».IsEnclosingBall`,
  `Papers.«arxiv-2102.12815».IsMinimalEnclosingBall`,
  `Papers.«arxiv-2102.12815».isEnclosingBall_iff_circumradius_le`,
  `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_iff_isCircumcenter`,
  `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_circumcenter`,
  `Papers.«arxiv-2102.12815».existsUnique_isMinimalEnclosingBall`,
  `Papers.«arxiv-2102.12815».IsMinimalEnclosingBall.mem_closure_convexHull`,
  `Papers.«arxiv-2102.12815».IsMinimalEnclosingBall.mem_of_isClosed_of_convex`
- `Papers.«arxiv-2102.12815».enclosingERadius`,
  `Papers.«arxiv-2102.12815».enclosingERadius_image_isometryEquiv`,
  `Papers.«arxiv-2102.12815».enclosingERadius_smul`,
  `Papers.«arxiv-2102.12815».enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall`,
  `Papers.«arxiv-2102.12815».exists_isMinimalEnclosingBall_of_enclosingERadius_lt_top`,
  `Papers.«arxiv-2102.12815».enclosingERadius_eq_top_iff_not_isBounded`,
  `Papers.«arxiv-2102.12815».enclosingERadius_eq_zero_iff_subsingleton`

## Source correspondence

- Section 2.2 (Enclosing balls): `IsEnclosingBall`, `IsMinimalEnclosingBall`,
  `enclosingERadius`, `existsUnique_isMinimalEnclosingBall`,
  `IsMinimalEnclosingBall.mem_of_isClosed_of_convex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Enclosing balls and minimal enclosing balls -/

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- A closed ball `closedBall v r` (`0 ≤ r`) is an enclosing ball of `X ⊆ E` if it contains `X`. -/
def IsEnclosingBall (X : Set E) (v : E) (r : ℝ) : Prop :=
  0 ≤ r ∧ X ⊆ closedBall v r

/-- Definitional expansion of `IsEnclosingBall`. -/
theorem isEnclosingBall_def (X : Set E) (v : E) (r : ℝ) :
    IsEnclosingBall X v r = (0 ≤ r ∧ X ⊆ closedBall v r) :=
  rfl

@[simp, grind =]
theorem isEnclosingBall_iff {X : Set E} {v : E} {r : ℝ} :
    IsEnclosingBall X v r ↔ 0 ≤ r ∧ X ⊆ closedBall v r :=
  Iff.rfl

/-- Nonnegativity of the radius of an enclosing ball. -/
theorem IsEnclosingBall.nonneg {X : Set E} {v : E} {r : ℝ} (h : IsEnclosingBall X v r) :
    0 ≤ r :=
  h.1

/-- Inclusion `X ⊆ closedBall v r` for an enclosing ball. -/
theorem IsEnclosingBall.subset_closedBall {X : Set E} {v : E} {r : ℝ}
    (h : IsEnclosingBall X v r) : X ⊆ closedBall v r :=
  h.2

/-- Every point of `X` lies within distance `r` of the center `v` of an enclosing ball. -/
theorem IsEnclosingBall.dist_le {X : Set E} {v : E} {r : ℝ} (h : IsEnclosingBall X v r)
    {x : E} (hx : x ∈ X) : dist v x ≤ r :=
  mem_closedBall'.1 (h.2 hx)

/-- Any set admitting an enclosing ball is bounded. -/
theorem IsEnclosingBall.isBounded {X : Set E} {v : E} {r : ℝ} (h : IsEnclosingBall X v r) :
    Bornology.IsBounded X :=
  isBounded_closedBall.subset h.2

/-- `closedBall v r` encloses `closure X` if and only if it encloses `X`. -/
theorem isEnclosingBall_closure_iff {X : Set E} {v : E} {r : ℝ} :
    IsEnclosingBall (closure X) v r ↔ IsEnclosingBall X v r :=
  ⟨fun ⟨hr, hsub⟩ ↦ ⟨hr, subset_closure.trans hsub⟩,
    fun ⟨hr, hsub⟩ ↦ ⟨hr, closure_minimal hsub isClosed_closedBall⟩⟩

/-- A closed ball `closedBall v r` is a minimal enclosing ball of `X ⊆ E` if it encloses `X` and
has minimum radius among all enclosing balls of `X`. -/
def IsMinimalEnclosingBall (X : Set E) (v : E) (r : ℝ) : Prop :=
  IsEnclosingBall X v r ∧ ∀ w s, IsEnclosingBall X w s → r ≤ s

/-- Definitional expansion of `IsMinimalEnclosingBall`. -/
theorem isMinimalEnclosingBall_def (X : Set E) (v : E) (r : ℝ) :
    IsMinimalEnclosingBall X v r =
      (IsEnclosingBall X v r ∧ ∀ w s, IsEnclosingBall X w s → r ≤ s) :=
  rfl

@[grind =]
theorem isMinimalEnclosingBall_iff {X : Set E} {v : E} {r : ℝ} :
    IsMinimalEnclosingBall X v r ↔
      IsEnclosingBall X v r ∧ ∀ w s, IsEnclosingBall X w s → r ≤ s :=
  Iff.rfl

/-- Every minimal enclosing ball of `X` is an enclosing ball of `X`. -/
theorem IsMinimalEnclosingBall.isEnclosingBall {X : Set E} {v : E} {r : ℝ}
    (h : IsMinimalEnclosingBall X v r) : IsEnclosingBall X v r :=
  h.1

/-- Radius minimality of a minimal enclosing ball against any enclosing ball. -/
theorem IsMinimalEnclosingBall.le_of_isEnclosingBall {X : Set E} {v w : E} {r s : ℝ}
    (h : IsMinimalEnclosingBall X v r) (hw : IsEnclosingBall X w s) : r ≤ s :=
  h.2 w s hw

/-- Any set admitting a minimal enclosing ball is bounded. -/
theorem IsMinimalEnclosingBall.isBounded {X : Set E} {v : E} {r : ℝ}
    (h : IsMinimalEnclosingBall X v r) : Bornology.IsBounded X :=
  h.1.isBounded

/-- Any two minimal enclosing balls of `X` have equal radii. -/
theorem IsMinimalEnclosingBall.radius_unique {X : Set E} {v₁ v₂ : E} {r₁ r₂ : ℝ}
    (h₁ : IsMinimalEnclosingBall X v₁ r₁) (h₂ : IsMinimalEnclosingBall X v₂ r₂) :
    r₁ = r₂ :=
  le_antisymm (h₁.2 v₂ r₂ h₂.1) (h₂.2 v₁ r₁ h₁.1)

/-- Minimal enclosing balls are invariant under topological closure. -/
theorem isMinimalEnclosingBall_closure_iff {X : Set E} {v : E} {r : ℝ} :
    IsMinimalEnclosingBall (closure X) v r ↔ IsMinimalEnclosingBall X v r := by
  simp_rw [isMinimalEnclosingBall_def, isEnclosingBall_closure_iff]

/-- For a nonempty bounded subset `X ⊆ E`, `closedBall v r` encloses `X` if and only if
`circumradius X v ≤ r`. -/
theorem isEnclosingBall_iff_circumradius_le {X : Set E} (hX : X.Nonempty)
    (hbdd : Bornology.IsBounded X) {v : E} {r : ℝ} :
    IsEnclosingBall X v r ↔ circumradius X v ≤ r := by
  rw [isEnclosingBall_iff, circumradius_le_iff hX hbdd]
  refine ⟨fun ⟨_, hsub⟩ x hx ↦ mem_closedBall'.1 (hsub hx), fun hle ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hX
  exact ⟨dist_nonneg.trans (hle x₀ hx₀), fun x hx ↦ mem_closedBall'.2 (hle x hx)⟩

/-- For a nonempty bounded subset `X ⊆ E`, `(v, r)` is a minimal enclosing ball of `X` if and only
if `v` is a circumcenter of `X` and `r = circumradius X v`. -/
theorem isMinimalEnclosingBall_iff_isCircumcenter {X : Set E} (hX : X.Nonempty)
    (hbdd : Bornology.IsBounded X) {v : E} {r : ℝ} :
    IsMinimalEnclosingBall X v r ↔ IsCircumcenter X v ∧ r = circumradius X v := by
  rw [isMinimalEnclosingBall_def, isCircumcenter_iff]
  refine ⟨fun ⟨henc, hmin⟩ ↦ ?_, fun ⟨hcirc, hr⟩ ↦ ?_⟩
  · have hrv : circumradius X v ≤ r := (isEnclosingBall_iff_circumradius_le hX hbdd).1 henc
    have hle_rad : ∀ w : E, r ≤ circumradius X w := fun w ↦
      hmin w (circumradius X w) ((isEnclosingBall_iff_circumradius_le hX hbdd).2 le_rfl)
    have hreq : r = circumradius X v := le_antisymm (hle_rad v) hrv
    exact ⟨fun w ↦ hreq ▸ hle_rad w, hreq⟩
  · subst hr
    exact ⟨(isEnclosingBall_iff_circumradius_le hX hbdd).2 le_rfl,
      fun w s hws ↦ (hcirc w).trans ((isEnclosingBall_iff_circumradius_le hX hbdd).1 hws)⟩

end PseudoMetricSpace

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `closedBall v r` encloses `convexHull ℝ X` if and only if it encloses `X`. -/
theorem isEnclosingBall_convexHull_iff {X : Set E} {v : E} {r : ℝ} :
    IsEnclosingBall (convexHull ℝ X) v r ↔ IsEnclosingBall X v r :=
  ⟨fun ⟨hr, hsub⟩ ↦ ⟨hr, (subset_convexHull ℝ X).trans hsub⟩,
    fun ⟨hr, hsub⟩ ↦ ⟨hr, convexHull_min hsub (convex_closedBall v r)⟩⟩

/-- Minimal enclosing balls are invariant under `convexHull ℝ`. -/
theorem isMinimalEnclosingBall_convexHull_iff {X : Set E} {v : E} {r : ℝ} :
    IsMinimalEnclosingBall (convexHull ℝ X) v r ↔ IsMinimalEnclosingBall X v r := by
  simp_rw [isMinimalEnclosingBall_def, isEnclosingBall_convexHull_iff]

end SeminormedSpace

section CompleteInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a complete real inner product space, the Bruhat–Tits circumcenter and its circumradius form
a minimal enclosing ball of any nonempty bounded set `X`. -/
theorem isMinimalEnclosingBall_circumcenter {X : Set E} (hX : X.Nonempty)
    (hbdd : Bornology.IsBounded X) :
    IsMinimalEnclosingBall X (circumcenter hX hbdd) (circumradius X (circumcenter hX hbdd)) :=
  (isMinimalEnclosingBall_iff_isCircumcenter hX hbdd).2
    ⟨isCircumcenter_circumcenter hX hbdd, rfl⟩

/-- Any minimal enclosing ball `(v, r)` of a nonempty bounded set `X` in a complete real inner
product space has `v = circumcenter hX hbdd` and `r = circumradius X (circumcenter hX hbdd)`. -/
theorem IsMinimalEnclosingBall.eq_circumcenter {X : Set E} (hX : X.Nonempty)
    (hbdd : Bornology.IsBounded X) {v : E} {r : ℝ} (h : IsMinimalEnclosingBall X v r) :
    v = circumcenter hX hbdd ∧ r = circumradius X (circumcenter hX hbdd) := by
  obtain ⟨hc, rfl⟩ := (isMinimalEnclosingBall_iff_isCircumcenter hX hbdd).1 h
  have hv : v = circumcenter hX hbdd := eq_circumcenter_of_isCircumcenter hX hbdd hc
  exact ⟨hv, hv ▸ rfl⟩

/-- Uniqueness of both center and radius of a minimal enclosing ball for any nonempty subset `X` of
a complete real inner product space. -/
theorem IsMinimalEnclosingBall.unique {X : Set E} (hX : X.Nonempty) {v₁ v₂ : E} {r₁ r₂ : ℝ}
    (h₁ : IsMinimalEnclosingBall X v₁ r₁) (h₂ : IsMinimalEnclosingBall X v₂ r₂) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  have ⟨hv₁, hr₁⟩ := h₁.eq_circumcenter hX h₁.isBounded
  have ⟨hv₂, hr₂⟩ := h₂.eq_circumcenter hX h₁.isBounded
  exact ⟨hv₁.trans hv₂.symm, hr₁.trans hr₂.symm⟩

/-- Every nonempty bounded subset `X` of a complete real inner product space admits a unique
minimal enclosing ball `(v, r) : E × ℝ`. -/
theorem existsUnique_isMinimalEnclosingBall {X : Set E} (hX : X.Nonempty)
    (hbdd : Bornology.IsBounded X) :
    ∃! p : E × ℝ, IsMinimalEnclosingBall X p.1 p.2 := by
  refine ⟨(circumcenter hX hbdd, circumradius X (circumcenter hX hbdd)),
    isMinimalEnclosingBall_circumcenter hX hbdd, fun ⟨v, r⟩ h ↦ ?_⟩
  obtain ⟨hv, hr⟩ := h.eq_circumcenter hX hbdd
  exact Prod.ext hv hr

/-- In a complete real inner product space, the center of a minimal enclosing ball of a nonempty
set `X` lies in `closure (convexHull ℝ X)`. -/
theorem IsMinimalEnclosingBall.mem_closure_convexHull {X : Set E} (hX : X.Nonempty) {v : E}
    {r : ℝ} (h : IsMinimalEnclosingBall X v r) :
    v ∈ closure (convexHull ℝ X) := by
  have ⟨hv, _⟩ := h.eq_circumcenter hX h.isBounded
  rw [hv]
  exact circumcenter_mem_closure_convexHull hX h.isBounded

/-- In a complete real inner product space, the center of the minimal enclosing ball of a nonempty
closed convex set `X` belongs to `X`. -/
theorem IsMinimalEnclosingBall.mem_of_isClosed_of_convex {X : Set E} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (hX : X.Nonempty) {v : E} {r : ℝ}
    (h : IsMinimalEnclosingBall X v r) : v ∈ X := by
  have hmem := h.mem_closure_convexHull hX
  rwa [hconv.convexHull_eq, hclosed.closure_eq] at hmem

end CompleteInnerProductSpace

/-! ### Extended enclosing radius `enclosingERadius` -/

/-- The extended enclosing radius `⨅ v : E, ⨆ x ∈ X, edist v x ∈ ℝ≥0∞` of a subset `X` of a
pseudo-extended-metric space `E`. -/
noncomputable def enclosingERadius {E : Type*} [PseudoEMetricSpace E] (X : Set E) : ℝ≥0∞ :=
  ⨅ v : E, ⨆ x ∈ X, edist v x

/-- Definitional expansion of `enclosingERadius`. -/
theorem enclosingERadius_def {E : Type*} [PseudoEMetricSpace E] (X : Set E) :
    enclosingERadius X = ⨅ v : E, ⨆ x ∈ X, edist v x :=
  rfl

@[simp]
theorem enclosingERadius_empty {E : Type*} [PseudoEMetricSpace E] [Nonempty E] :
    enclosingERadius (∅ : Set E) = 0 := by
  simp [enclosingERadius]

@[simp]
theorem enclosingERadius_singleton {E : Type*} [PseudoEMetricSpace E] (a : E) :
    enclosingERadius ({a} : Set E) = 0 :=
  nonpos_iff_eq_zero.1 (iInf_le_of_le a (by simp))

/-- `enclosingERadius` is monotone with respect to set inclusion. -/
theorem enclosingERadius_mono {E : Type*} [PseudoEMetricSpace E] {X Y : Set E} (hXY : X ⊆ Y) :
    enclosingERadius X ≤ enclosingERadius Y :=
  iInf_mono fun _ ↦ biSup_mono hXY

/-- `enclosingERadius` is preserved under ambient isometric equivalences. -/
theorem enclosingERadius_image_isometryEquiv {E₁ E₂ : Type*} [PseudoEMetricSpace E₁]
    [PseudoEMetricSpace E₂] (e : E₁ ≃ᵢ E₂) (X : Set E₁) :
    enclosingERadius (e '' X) = enclosingERadius X := by
  rw [enclosingERadius_def, enclosingERadius_def, ← e.toEquiv.iInf_comp]
  refine iInf_congr fun v ↦ ?_
  rw [iSup_image]
  exact iSup_congr fun x ↦ iSup_congr fun _ ↦ e.edist_eq v x

/-- `enclosingERadius` is invariant under isometric `vadd` translations. -/
theorem enclosingERadius_vadd {G E : Type*} [PseudoEMetricSpace E] [AddGroup G] [AddAction G E]
    [IsIsometricVAdd G E] (a : G) (X : Set E) :
    enclosingERadius (a +ᵥ X) = enclosingERadius X :=
  enclosingERadius_image_isometryEquiv (IsometryEquiv.constVAdd a) X

/-- Positive scalar multiplication scales `enclosingERadius` by `ENNReal.ofReal c`. -/
theorem enclosingERadius_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (X : Set E) :
    enclosingERadius (c • X) = ENNReal.ofReal c * enclosingERadius X := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  let e : E ≃ E :=
    { toFun := fun v ↦ c • v
      invFun := fun v ↦ c⁻¹ • v
      left_inv := fun v ↦ inv_smul_smul₀ hc.ne' v
      right_inv := fun v ↦ smul_inv_smul₀ hc.ne' v }
  have hedist (v x : E) : edist (c • v) (c • x) = ENNReal.ofReal c * edist v x := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]
  rw [enclosingERadius_def, enclosingERadius_def, ← e.iInf_comp,
    ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun v ↦ ?_
  change (⨆ y ∈ (c • ·) '' X, edist (e v) y) = ENNReal.ofReal c * ⨆ x ∈ X, edist v x
  rw [iSup_image, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ hedist v x

/-- Every enclosing ball `(v, r)` bounds `enclosingERadius X` above by `ENNReal.ofReal r`. -/
theorem IsEnclosingBall.enclosingERadius_le {E : Type*} [PseudoMetricSpace E] {X : Set E} {v : E}
    {r : ℝ} (h : IsEnclosingBall X v r) :
    enclosingERadius X ≤ ENNReal.ofReal r := by
  refine iInf_le_of_le v (iSup₂_le fun x hx ↦ ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h.dist_le hx)

/-- If `(v, r)` is a minimal enclosing ball of `X`, then `enclosingERadius X = ENNReal.ofReal r`. -/
theorem enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {v : E} {r : ℝ} (h : IsMinimalEnclosingBall X v r) :
    enclosingERadius X = ENNReal.ofReal r := by
  refine le_antisymm h.1.enclosingERadius_le (le_iInf fun w ↦ ?_)
  set S : ℝ≥0∞ := ⨆ x ∈ X, edist w x
  rcases eq_or_ne S ⊤ with hStop | hSne
  · rw [hStop]
    exact le_top
  · have henc : IsEnclosingBall X w S.toReal := by
      refine ⟨ENNReal.toReal_nonneg, fun x hx ↦ mem_closedBall'.2 ?_⟩
      have hle : edist w x ≤ S := le_biSup (fun y ↦ edist w y) hx
      rw [edist_dist] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hSne).1 hle
    exact (ENNReal.ofReal_le_ofReal (h.2 w S.toReal henc)).trans_eq (ENNReal.ofReal_toReal hSne)

/-- Any subset `X` with `enclosingERadius X < ⊤` is bounded. -/
theorem isBounded_of_enclosingERadius_lt_top {E : Type*} [PseudoMetricSpace E] {X : Set E}
    (hlt : enclosingERadius X < ⊤) : Bornology.IsBounded X := by
  rw [enclosingERadius_def, iInf_lt_top] at hlt
  obtain ⟨v, hv⟩ := hlt
  set S : ℝ≥0∞ := ⨆ x ∈ X, edist v x
  refine (isBounded_closedBall (x := v) (r := S.toReal)).subset fun x hx ↦ mem_closedBall'.2 ?_
  have hle : edist v x ≤ S := le_biSup (fun y ↦ edist v y) hx
  rw [edist_dist] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 hle

/-- In a complete real inner product space, every nonempty subset `X` with
`enclosingERadius X < ⊤` admits a minimal enclosing ball `(v, r)` with
`enclosingERadius X = ENNReal.ofReal r`. -/
theorem exists_isMinimalEnclosingBall_of_enclosingERadius_lt_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    (hX : X.Nonempty) (hlt : enclosingERadius X < ⊤) :
    ∃ v r, IsMinimalEnclosingBall X v r ∧ enclosingERadius X = ENNReal.ofReal r := by
  have hbdd := isBounded_of_enclosingERadius_lt_top hlt
  have hmeb := isMinimalEnclosingBall_circumcenter hX hbdd
  exact ⟨_, _, hmeb, enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall hmeb⟩

/-- In a normed additive commutative group, `enclosingERadius X < ⊤` holds if and only if `X` is
bounded. -/
theorem enclosingERadius_lt_top_iff_isBounded {E : Type*} [NormedAddCommGroup E] {X : Set E} :
    enclosingERadius X < ⊤ ↔ Bornology.IsBounded X := by
  refine ⟨isBounded_of_enclosingERadius_lt_top, fun hbdd ↦ ?_⟩
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : E)
  have henc : IsEnclosingBall X 0 (max r 0) :=
    ⟨le_max_right r 0, hr.trans (closedBall_subset_closedBall (le_max_left r 0))⟩
  exact henc.enclosingERadius_le.trans_lt ENNReal.ofReal_lt_top

/-- In a normed additive commutative group, `enclosingERadius X = ⊤` holds if and only if `X` is
not bounded. -/
theorem enclosingERadius_eq_top_iff_not_isBounded {E : Type*} [NormedAddCommGroup E]
    {X : Set E} :
    enclosingERadius X = ⊤ ↔ ¬Bornology.IsBounded X := by
  rw [← enclosingERadius_lt_top_iff_isBounded, lt_top_iff_ne_top, not_not]

/-- In a nonempty metric space, `enclosingERadius X = 0` holds if and only if `X` is a
subsingleton. -/
theorem enclosingERadius_eq_zero_iff_subsingleton {E : Type*} [MetricSpace E] [Nonempty E]
    {X : Set E} :
    enclosingERadius X = 0 ↔ X.Subsingleton := by
  refine ⟨fun h0 x hx y hy ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hxy
    have hpos : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
    have hlt : enclosingERadius X < ENNReal.ofReal (dist x y / 2) := by
      rw [h0]
      exact ENNReal.ofReal_pos.2 hpos
    rw [enclosingERadius_def, iInf_lt_iff] at hlt
    obtain ⟨v, hv⟩ := hlt
    have hvx : edist v x < ENNReal.ofReal (dist x y / 2) :=
      (le_biSup (fun z ↦ edist v z) hx).trans_lt hv
    have hvy : edist v y < ENNReal.ofReal (dist x y / 2) :=
      (le_biSup (fun z ↦ edist v z) hy).trans_lt hv
    rw [edist_dist] at hvx hvy
    have hvx' : dist v x < dist x y / 2 := (ENNReal.ofReal_lt_ofReal_iff hpos).1 hvx
    have hvy' : dist v y < dist x y / 2 := (ENNReal.ofReal_lt_ofReal_iff hpos).1 hvy
    have htri : dist x y ≤ dist v x + dist v y := by
      rw [dist_comm v x]
      exact dist_triangle x v y
    linarith
  · rcases hsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
    · exact enclosingERadius_empty
    · exact enclosingERadius_singleton a

end Papers.arxiv_2102_12815
