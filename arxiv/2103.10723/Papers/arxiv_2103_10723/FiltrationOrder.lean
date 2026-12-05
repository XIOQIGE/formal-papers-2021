module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Primoz Skraba, Katharine Turner, "Notes on
   an Elementary Proof for the Stability of Persistence Diagrams", arXiv:2103.10723,
   https://arxiv.org/abs/2103.10723. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.Data.Finset.Sort

/-!
# Filtration Setup, Linear Interpolation, and Simplex Orderings

This module formalizes the setup of Section 1 and the linear interpolation and simplex ordering
definitions of Section 2 from Skraba and Turner, *Notes on an Elementary Proof for the Stability
of Persistence Diagrams* (`arXiv:2103.10723`, `v1`).

## Main declarations

- `Papers.arxiv_2103_10723.sublevel_downwardClosed_iff_isFaceMonotone`: equivalence between
  sublevel sets $\{ \sigma \in K \mid f(\sigma) \le \alpha \}$ being downward-closed simplicial
  complexes and `PreAbstractSimplicialComplex.IsFaceMonotone`.
- `Papers.arxiv_2103_10723.supNormDiff`: the supremum norm
  $\|f_0 - f_1\|_\infty = \max_{\sigma \in K} |f_0(\sigma) - f_1(\sigma)|$ on a finite
  simplicial complex $K$.
- `Papers.arxiv_2103_10723.lerp`, `Papers.arxiv_2103_10723.isFaceMonotone_lerp`,
  `Papers.arxiv_2103_10723.supNormDiff_lerp`: linear interpolation
  $f_t = (1 - t) f_0 + t f_1$, face-monotonicity of every interpolant for $t \in [0, 1]$, and the
  scaling law $\|f_\alpha - f_\beta\|_\infty = |\beta - \alpha| \|f_0 - f_1\|_\infty$.
- `Papers.arxiv_2103_10723.SimplexOrdering`,
  `Papers.arxiv_2103_10723.SimplexOrdering.CompatibleWith`,
  `Papers.arxiv_2103_10723.canonicalOrdering`: face-respecting total orderings of a finite
  simplicial complex $K$ and canonical tie-broken total orderings for arbitrary face-monotone
  functions.
- `Papers.arxiv_2103_10723.HasUniqueValues`,
  `Papers.arxiv_2103_10723.eq_of_compatibleWith_of_hasUniqueValues`: uniqueness of filtration
  values on $K$ and uniqueness of the induced simplex ordering.

## Source correspondence

- `notes.tex` Section 1 (setup conditions (1)–(3)):
  `Papers.arxiv_2103_10723.sublevel_downwardClosed_iff_isFaceMonotone`.
- `notes.tex` Section 1 (sup-norm definition):
  `Papers.arxiv_2103_10723.supNormDiff`, `Papers.arxiv_2103_10723.abs_sub_le_supNormDiff`,
  `Papers.arxiv_2103_10723.supNormDiff_le_iff`.
- `notes.tex` Section 2 (linear interpolation & Exercise 2.1):
  `Papers.arxiv_2103_10723.lerp`, `Papers.arxiv_2103_10723.isFaceMonotone_lerp`,
  `Papers.arxiv_2103_10723.supNormDiff_lerp`,
  `Papers.arxiv_2103_10723.supNormDiff_lerp_of_le`.
- `notes.tex` Section 1 & Assumption 2.1 (``):
  `Papers.arxiv_2103_10723.SimplexOrdering`,
  `Papers.arxiv_2103_10723.SimplexOrdering.CompatibleWith`,
  `Papers.arxiv_2103_10723.canonicalOrdering`,
  `Papers.arxiv_2103_10723.HasUniqueValues`,
  `Papers.arxiv_2103_10723.eq_of_compatibleWith_of_hasUniqueValues`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10723

/-! ### Sublevel simplicial complex condition and supremum norm -/

section Setup

variable {V : Type*}

/-- Sublevel sets `{σ ∈ K | f σ ≤ α}` being downward-closed simplicial complexes for every
`α : ℝ` is equivalent to `K.IsFaceMonotone f`. -/
theorem sublevel_downwardClosed_iff_isFaceMonotone
    (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    (∀ (α : ℝ) ⦃σ τ : Finset V⦄, σ ∈ K → f σ ≤ α → τ.Nonempty → τ ⊆ σ →
      τ ∈ K ∧ f τ ≤ α) ↔ K.IsFaceMonotone f :=
  (K.isFaceMonotone_iff_sublevel_downwardClosed f).symm

/-- The supremum norm `‖f₀ - f₁‖_∞ = max_{σ ∈ K} |f₀ σ - f₁ σ|` on a finite simplicial complex `K`
(taking value `0` when `K` has no simplices). -/
noncomputable def supNormDiff (K : PreAbstractSimplicialComplex V)
    (f₀ f₁ : Finset V → ℝ) : ℝ :=
  sSup (insert 0 ((fun σ ↦ |f₀ σ - f₁ σ|) '' K.faces))

/-- Definitional unfolding of `supNormDiff`. -/
lemma supNormDiff_def (K : PreAbstractSimplicialComplex V) (f₀ f₁ : Finset V → ℝ) :
    supNormDiff K f₀ f₁ = sSup (insert 0 ((fun σ ↦ |f₀ σ - f₁ σ|) '' K.faces)) := rfl

private lemma bddAbove_supNormDiff_set {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f₀ f₁ : Finset V → ℝ) :
    BddAbove (insert (0 : ℝ) ((fun σ ↦ |f₀ σ - f₁ σ|) '' K.faces)) :=
  (Set.Finite.insert 0 (hK.image _)).bddAbove

/-- `supNormDiff K f₀ f₁` is always nonnegative. -/
lemma supNormDiff_nonneg {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (f₀ f₁ : Finset V → ℝ) : 0 ≤ supNormDiff K f₀ f₁ :=
  le_csSup (bddAbove_supNormDiff_set hK f₀ f₁) (Set.mem_insert 0 _)

/-- For every simplex `σ ∈ K`, `|f₀ σ - f₁ σ| ≤ supNormDiff K f₀ f₁`. -/
lemma abs_sub_le_supNormDiff {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (f₀ f₁ : Finset V → ℝ) {σ : Finset V} (hσ : σ ∈ K) :
    |f₀ σ - f₁ σ| ≤ supNormDiff K f₀ f₁ :=
  le_csSup (bddAbove_supNormDiff_set hK f₀ f₁)
    (Set.mem_insert_of_mem 0 ⟨σ, hσ, rfl⟩)

/-- Upper-bound characterization of `supNormDiff K f₀ f₁ ≤ c`. -/
lemma supNormDiff_le_iff {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (f₀ f₁ : Finset V → ℝ) {c : ℝ} :
    supNormDiff K f₀ f₁ ≤ c ↔ 0 ≤ c ∧ ∀ σ ∈ K, |f₀ σ - f₁ σ| ≤ c := by
  rw [supNormDiff_def, csSup_le_iff (bddAbove_supNormDiff_set hK f₀ f₁)
    (Set.insert_nonempty 0 _)]
  simp only [Set.mem_insert_iff, Set.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rfl

/-- `supNormDiff K f f = 0`. -/
@[simp]
lemma supNormDiff_self (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    supNormDiff K f f = 0 := by
  have himg : insert (0 : ℝ) ((fun σ ↦ |f σ - f σ|) '' K.faces) ⊆ {0} := by
    rintro x (rfl | ⟨σ, _, rfl⟩) <;> simp
  have h0 : (0 : ℝ) ∈ insert (0 : ℝ) ((fun σ ↦ |f σ - f σ|) '' K.faces) := Set.mem_insert 0 _
  have heq : insert (0 : ℝ) ((fun σ ↦ |f σ - f σ|) '' K.faces) = {0} :=
    Set.Subset.antisymm himg (Set.singleton_subset_iff.mpr h0)
  rw [supNormDiff_def, heq, csSup_singleton]

/-- Symmetry of `supNormDiff`. -/
lemma supNormDiff_comm (K : PreAbstractSimplicialComplex V) (f₀ f₁ : Finset V → ℝ) :
    supNormDiff K f₀ f₁ = supNormDiff K f₁ f₀ := by
  simp only [supNormDiff_def, abs_sub_comm]

/-- Triangle inequality for `supNormDiff`. -/
lemma supNormDiff_triangle {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (f₀ f₁ f₂ : Finset V → ℝ) :
    supNormDiff K f₀ f₂ ≤ supNormDiff K f₀ f₁ + supNormDiff K f₁ f₂ := by
  rw [supNormDiff_le_iff hK]
  refine ⟨add_nonneg (supNormDiff_nonneg hK f₀ f₁) (supNormDiff_nonneg hK f₁ f₂), fun σ hσ ↦ ?_⟩
  calc |f₀ σ - f₂ σ|
      ≤ |f₀ σ - f₁ σ| + |f₁ σ - f₂ σ| := abs_sub_le (f₀ σ) (f₁ σ) (f₂ σ)
    _ ≤ supNormDiff K f₀ f₁ + supNormDiff K f₁ f₂ :=
        add_le_add (abs_sub_le_supNormDiff hK f₀ f₁ hσ) (abs_sub_le_supNormDiff hK f₁ f₂ hσ)

end Setup

/-! ### Linear interpolation of filtration functions -/

section Interpolation

variable {V : Type*}

/-- Linear interpolation `f_t(σ) = (1 - t) * f₀(σ) + t * f₁(σ)` between two simplex functions. -/
def lerp (f₀ f₁ : Finset V → ℝ) (t : ℝ) (σ : Finset V) : ℝ :=
  (1 - t) * f₀ σ + t * f₁ σ

/-- Definitional unfolding of `lerp`. -/
lemma lerp_def (f₀ f₁ : Finset V → ℝ) (t : ℝ) (σ : Finset V) :
    lerp f₀ f₁ t σ = (1 - t) * f₀ σ + t * f₁ σ := rfl

/-- At `t = 0`, `lerp f₀ f₁ 0` equals `f₀`. -/
@[simp]
lemma lerp_zero (f₀ f₁ : Finset V → ℝ) : lerp f₀ f₁ 0 = f₀ := by
  ext σ
  simp [lerp_def]

/-- At `t = 1`, `lerp f₀ f₁ 1` equals `f₁`. -/
@[simp]
lemma lerp_one (f₀ f₁ : Finset V → ℝ) : lerp f₀ f₁ 1 = f₁ := by
  ext σ
  simp [lerp_def]

/-- Difference between two interpolants `lerp f₀ f₁ α` and `lerp f₀ f₁ β`. -/
lemma lerp_sub_lerp (f₀ f₁ : Finset V → ℝ) (α β : ℝ) (σ : Finset V) :
    lerp f₀ f₁ α σ - lerp f₀ f₁ β σ = (β - α) * (f₀ σ - f₁ σ) := by
  simp only [lerp_def]
  ring

/-- Exercise 2.1: for every `t ∈ [0, 1]`, the convex combination `lerp f₀ f₁ t` of two
face-monotone functions is face-monotone, so its sublevel sets are simplicial complexes. -/
theorem isFaceMonotone_lerp {K : PreAbstractSimplicialComplex V}
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    K.IsFaceMonotone (lerp f₀ f₁ t) := by
  intro σ τ hσ hτ hτσ
  simp only [lerp_def]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hf₀ hσ hτ hτσ) h1t)
    (mul_le_mul_of_nonneg_left (hf₁ hσ hτ hτσ) ht0)

/-- Scaling identity `‖f_α - f_β‖_∞ = |β - α| * ‖f₀ - f₁‖_∞` for linear interpolations. -/
theorem supNormDiff_lerp {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (f₀ f₁ : Finset V → ℝ) (α β : ℝ) :
    supNormDiff K (lerp f₀ f₁ α) (lerp f₀ f₁ β) = |β - α| * supNormDiff K f₀ f₁ := by
  apply le_antisymm
  · rw [supNormDiff_le_iff hK]
    refine ⟨mul_nonneg (abs_nonneg _) (supNormDiff_nonneg hK f₀ f₁), fun σ hσ ↦ ?_⟩
    rw [lerp_sub_lerp, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_supNormDiff hK f₀ f₁ hσ) (abs_nonneg _)
  · by_cases hβα : β = α
    · subst hβα
      simp
    · have hpos : 0 < |β - α| := abs_pos.mpr (sub_ne_zero.mpr hβα)
      rw [← le_div_iff₀' hpos, supNormDiff_le_iff hK]
      refine ⟨div_nonneg (supNormDiff_nonneg hK _ _) (le_of_lt hpos), fun σ hσ ↦ ?_⟩
      rw [le_div_iff₀' hpos, ← abs_mul, ← lerp_sub_lerp]
      exact abs_sub_le_supNormDiff hK (lerp f₀ f₁ α) (lerp f₀ f₁ β) hσ

/-- When `α ≤ β`, `‖f_α - f_β‖_∞ = (β - α) * ‖f₀ - f₁‖_∞`. -/
theorem supNormDiff_lerp_of_le {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (f₀ f₁ : Finset V → ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    supNormDiff K (lerp f₀ f₁ α) (lerp f₀ f₁ β) = (β - α) * supNormDiff K f₀ f₁ := by
  rw [supNormDiff_lerp hK, abs_of_nonneg (sub_nonneg.mpr hαβ)]

end Interpolation

/-! ### Filtration-compatible total orderings of a finite simplicial complex -/

section Orderings

variable {V : Type*}

/-- A filtration-compatible total ordering of the simplices of a finite simplicial complex `K`:
an enumeration `toEquiv : Fin (Nat.card K.faces) ≃ K.faces` such that every proper face precedes
its cofaces (`τ ⊂ σ → i < j`). -/
@[ext]
structure SimplexOrdering (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) where
  /-- Bijection indexing the simplices of `K` by `Fin (Nat.card K.faces)`. -/
  toEquiv : Fin (Nat.card K.faces) ≃ K.faces
  /-- Every proper face appears strictly earlier in the ordering than any coface. -/
  face_lt : ∀ {i j : Fin (Nat.card K.faces)}, (toEquiv i).1 ⊂ (toEquiv j).1 → i < j

/-- A `SimplexOrdering` is compatible with a simplex function `f : Finset V → ℝ` when strictly
smaller function values precede strictly larger ones. -/
def SimplexOrdering.CompatibleWith {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) (f : Finset V → ℝ) : Prop :=
  ∀ {i j : Fin (Nat.card K.faces)}, f (ord.toEquiv i).1 < f (ord.toEquiv j).1 → i < j

/-- If `ord` is compatible with `f`, then `i ≤ j` implies
`f (ord.toEquiv i).1 ≤ f (ord.toEquiv j).1`. -/
lemma SimplexOrdering.CompatibleWith.monotone {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hcomp : ord.CompatibleWith f) {i j : Fin (Nat.card K.faces)} (hij : i ≤ j) :
    f (ord.toEquiv i).1 ≤ f (ord.toEquiv j).1 := by
  by_contra hlt
  exact not_lt_of_ge hij (hcomp (lt_of_not_ge hlt))

/-- Total order on simplices breaking ties in `f` by increasing simplex dimension (`σ.card`)
and then lexicographically on sorted vertex lists. -/
def faceTieOrder (V : Type*) [LinearOrder V] (f : Finset V → ℝ)
    (σ τ : Finset V) : Prop :=
  f σ < f τ ∨
    (f σ = f τ ∧ (σ.card < τ.card ∨ (σ.card = τ.card ∧ σ.sort (· ≤ ·) ≤ τ.sort (· ≤ ·))))

lemma faceTieOrder_refl {V : Type*} [LinearOrder V] (f : Finset V → ℝ)
    (σ : Finset V) : faceTieOrder V f σ σ :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

lemma faceTieOrder_trans {V : Type*} [LinearOrder V] (f : Finset V → ℝ)
    {σ τ υ : Finset V} (h1 : faceTieOrder V f σ τ) (h2 : faceTieOrder V f τ υ) :
    faceTieOrder V f σ υ := by
  rcases h1 with hf1 | ⟨hf1, hc1 | ⟨hc1, hl1⟩⟩ <;>
    rcases h2 with hf2 | ⟨hf2, hc2 | ⟨hc2, hl2⟩⟩
  · exact Or.inl (lt_trans hf1 hf2)
  · exact Or.inl (hf2 ▸ hf1)
  · exact Or.inl (hf2 ▸ hf1)
  · exact Or.inl (hf1.symm ▸ hf2)
  · exact Or.inr ⟨hf1.trans hf2, Or.inl (lt_trans hc1 hc2)⟩
  · exact Or.inr ⟨hf1.trans hf2, Or.inl (hc2 ▸ hc1)⟩
  · exact Or.inl (hf1.symm ▸ hf2)
  · exact Or.inr ⟨hf1.trans hf2, Or.inl (hc1.symm ▸ hc2)⟩
  · exact Or.inr ⟨hf1.trans hf2, Or.inr ⟨hc1.trans hc2, le_trans hl1 hl2⟩⟩

lemma faceTieOrder_antisymm {V : Type*} [LinearOrder V] (f : Finset V → ℝ)
    {σ τ : Finset V} (h1 : faceTieOrder V f σ τ) (h2 : faceTieOrder V f τ σ) :
    σ = τ := by
  rcases h1 with hf1 | ⟨_, hc1 | ⟨_, hl1⟩⟩ <;>
    rcases h2 with hf2 | ⟨_, hc2 | ⟨_, hl2⟩⟩
  · exact False.elim (lt_asymm hf1 hf2)
  · exact False.elim (ne_of_lt hf1 ‹f τ = f σ›.symm)
  · exact False.elim (ne_of_lt hf1 ‹f τ = f σ›.symm)
  · exact False.elim (ne_of_lt hf2 ‹f σ = f τ›.symm)
  · exact False.elim (lt_asymm hc1 hc2)
  · exact False.elim (ne_of_lt hc1 ‹τ.card = σ.card›.symm)
  · exact False.elim (ne_of_lt hf2 ‹f σ = f τ›.symm)
  · exact False.elim (ne_of_lt hc2 ‹σ.card = τ.card›.symm)
  · have hsort : σ.sort (· ≤ ·) = τ.sort (· ≤ ·) := le_antisymm hl1 hl2
    simpa [Finset.sort_toFinset] using congrArg List.toFinset hsort

lemma faceTieOrder_total {V : Type*} [LinearOrder V] (f : Finset V → ℝ)
    (σ τ : Finset V) : faceTieOrder V f σ τ ∨ faceTieOrder V f τ σ := by
  rcases lt_trichotomy (f σ) (f τ) with hf | hf | hf
  · exact Or.inl (Or.inl hf)
  · rcases lt_trichotomy σ.card τ.card with hc | hc | hc
    · exact Or.inl (Or.inr ⟨hf, Or.inl hc⟩)
    · rcases le_total (σ.sort (· ≤ ·)) (τ.sort (· ≤ ·)) with hl | hl
      · exact Or.inl (Or.inr ⟨hf, Or.inr ⟨hc, hl⟩⟩)
      · exact Or.inr (Or.inr ⟨hf.symm, Or.inr ⟨hc.symm, hl⟩⟩)
    · exact Or.inr (Or.inr ⟨hf.symm, Or.inl hc⟩)
  · exact Or.inr (Or.inl hf)

lemma faceTieOrder_le_of_lt {V : Type*} [LinearOrder V] {f : Finset V → ℝ}
    {σ τ : Finset V} (h : faceTieOrder V f σ τ) : f σ ≤ f τ := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Sorted list of faces of `K` under `faceTieOrder V f`. -/
noncomputable def canonicalOrderingList {V : Type*} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (f : Finset V → ℝ) :
    List (Finset V) :=
  let _ : DecidableRel (faceTieOrder V f) := Classical.decRel _
  let _ : IsTrans (Finset V) (faceTieOrder V f) := ⟨fun _ _ _ ↦ faceTieOrder_trans f⟩
  let _ : Std.Antisymm (faceTieOrder V f) := ⟨fun _ _ ↦ faceTieOrder_antisymm f⟩
  let _ : Std.Total (faceTieOrder V f) := ⟨faceTieOrder_total f⟩
  hK.toFinset.sort (faceTieOrder V f)

lemma canonicalOrderingList_length {V : Type*} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (f : Finset V → ℝ) :
    (canonicalOrderingList K hK f).length = Nat.card K.faces := by
  let _ : DecidableRel (faceTieOrder V f) := Classical.decRel _
  let _ : IsTrans (Finset V) (faceTieOrder V f) := ⟨fun _ _ _ ↦ faceTieOrder_trans f⟩
  let _ : Std.Antisymm (faceTieOrder V f) := ⟨fun _ _ ↦ faceTieOrder_antisymm f⟩
  let _ : Std.Total (faceTieOrder V f) := ⟨faceTieOrder_total f⟩
  change (hK.toFinset.sort (faceTieOrder V f)).length = Nat.card K.faces
  rw [Finset.length_sort, Nat.card_coe_set_eq, @Set.ncard_eq_toFinset_card' _ K.faces hK.fintype]
  congr 1

lemma canonicalOrderingList_pairwise {V : Type*} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (f : Finset V → ℝ) :
    (canonicalOrderingList K hK f).Pairwise (faceTieOrder V f) := by
  let _ : DecidableRel (faceTieOrder V f) := Classical.decRel _
  let _ : IsTrans (Finset V) (faceTieOrder V f) := ⟨fun _ _ _ ↦ faceTieOrder_trans f⟩
  let _ : Std.Antisymm (faceTieOrder V f) := ⟨fun _ _ ↦ faceTieOrder_antisymm f⟩
  let _ : Std.Total (faceTieOrder V f) := ⟨faceTieOrder_total f⟩
  exact Finset.pairwise_sort hK.toFinset (faceTieOrder V f)

lemma canonicalOrderingList_nodup {V : Type*} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (f : Finset V → ℝ) :
    (canonicalOrderingList K hK f).Nodup := by
  let _ : DecidableRel (faceTieOrder V f) := Classical.decRel _
  let _ : IsTrans (Finset V) (faceTieOrder V f) := ⟨fun _ _ _ ↦ faceTieOrder_trans f⟩
  let _ : Std.Antisymm (faceTieOrder V f) := ⟨fun _ _ ↦ faceTieOrder_antisymm f⟩
  let _ : Std.Total (faceTieOrder V f) := ⟨faceTieOrder_total f⟩
  exact Finset.sort_nodup hK.toFinset (faceTieOrder V f)

lemma mem_canonicalOrderingList_iff {V : Type*} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (f : Finset V → ℝ)
    (σ : Finset V) :
    σ ∈ canonicalOrderingList K hK f ↔ σ ∈ K.faces := by
  let _ : DecidableRel (faceTieOrder V f) := Classical.decRel _
  let _ : IsTrans (Finset V) (faceTieOrder V f) := ⟨fun _ _ _ ↦ faceTieOrder_trans f⟩
  let _ : Std.Antisymm (faceTieOrder V f) := ⟨fun _ _ ↦ faceTieOrder_antisymm f⟩
  let _ : Std.Total (faceTieOrder V f) := ⟨faceTieOrder_total f⟩
  change σ ∈ hK.toFinset.sort (faceTieOrder V f) ↔ σ ∈ K.faces
  rw [Finset.mem_sort, Set.Finite.mem_toFinset]

/-- Equivalence `Fin (Nat.card K.faces) ≃ K.faces` indexing the sorted face list
`canonicalOrderingList`. -/
noncomputable def canonicalOrderingEquiv (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (f : Finset V → ℝ) : Fin (Nat.card K.faces) ≃ K.faces := by
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  let L := canonicalOrderingList K hK f
  have hlen : L.length = Nat.card K.faces := canonicalOrderingList_length K hK f
  have hnodup : L.Nodup := canonicalOrderingList_nodup K hK f
  refine Equiv.ofBijective
    (fun i : Fin (Nat.card K.faces) ↦
      ⟨L.get (finCongr hlen.symm i),
        (mem_canonicalOrderingList_iff K hK f _).mp (List.get_mem _ _)⟩)
    ⟨?_, ?_⟩
  · intro i j hij
    have hget : L.get (finCongr hlen.symm i) = L.get (finCongr hlen.symm j) :=
      congrArg Subtype.val hij
    exact (finCongr hlen.symm).injective (hnodup.get_inj_iff.mp hget)
  · rintro ⟨σ, hσ⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ((mem_canonicalOrderingList_iff K hK f σ).mpr hσ)
    refine ⟨finCongr hlen k, Subtype.ext ?_⟩
    exact congrArg L.get (Fin.ext rfl)

/-- Canonical tie-broken `SimplexOrdering` for a face-monotone function `f` on `(K, hK)`:
simplices are ordered first by increasing `f σ`, then by increasing cardinality `σ.card`
(dimension), and finally by a fixed linear order on `V`. -/
noncomputable def canonicalOrdering (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (f : Finset V → ℝ) (_hf : K.IsFaceMonotone f) : SimplexOrdering K hK where
  toEquiv := canonicalOrderingEquiv K hK f
  face_lt := by
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    let L := canonicalOrderingList K hK f
    have hlen : L.length = Nat.card K.faces := canonicalOrderingList_length K hK f
    have hpw : L.Pairwise (faceTieOrder V f) := canonicalOrderingList_pairwise K hK f
    intro i j hsub
    by_contra hji
    rcases eq_or_lt_of_le (le_of_not_gt hji) with rfl | hlt
    · exact lt_irrefl _ hsub
    · have hlt' : finCongr hlen.symm j < finCongr hlen.symm i := hlt
      have htie : faceTieOrder V f (L.get (finCongr hlen.symm j))
          (L.get (finCongr hlen.symm i)) :=
        hpw.rel_get_of_lt hlt'
      have hge_f : f ((canonicalOrderingEquiv K hK f i).1) ≤
          f ((canonicalOrderingEquiv K hK f j).1) :=
        _hf (canonicalOrderingEquiv K hK f j).2
          (K.isRelLowerSet_faces (canonicalOrderingEquiv K hK f i).2).1 hsub.1
      rcases htie with hlt_f | ⟨_, hc | ⟨heq_c, _⟩⟩
      · exact not_lt_of_ge hge_f hlt_f
      · exact lt_asymm hc (Finset.card_lt_card hsub)
      · exact ne_of_lt (Finset.card_lt_card hsub) heq_c.symm

/-- `canonicalOrdering K hK f hf` is compatible with `f`. -/
theorem canonicalOrdering_compatibleWith (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f) :
    (canonicalOrdering K hK f hf).CompatibleWith f := by
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  let L := canonicalOrderingList K hK f
  have hlen : L.length = Nat.card K.faces := canonicalOrderingList_length K hK f
  have hpw : L.Pairwise (faceTieOrder V f) := canonicalOrderingList_pairwise K hK f
  intro i j hfij
  by_contra hji
  rcases eq_or_lt_of_le (le_of_not_gt hji) with rfl | hlt
  · exact lt_irrefl _ hfij
  · have hlt' : finCongr hlen.symm j < finCongr hlen.symm i := hlt
    have htie : faceTieOrder V f (L.get (finCongr hlen.symm j))
        (L.get (finCongr hlen.symm i)) :=
      hpw.rel_get_of_lt hlt'
    have hle_f : f ((canonicalOrdering K hK f hf).toEquiv j).1 ≤
        f ((canonicalOrdering K hK f hf).toEquiv i).1 :=
      faceTieOrder_le_of_lt htie
    exact not_lt_of_ge hle_f hfij

/-- Assumption 2.1 (`as:one`): `f` assigns a unique real value to every simplex of `K`. -/
def HasUniqueValues (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) : Prop :=
  Set.InjOn f K.faces

/-- Characterization of `HasUniqueValues K f`. -/
@[simp, grind =]
lemma hasUniqueValues_iff (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    HasUniqueValues K f ↔ ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ ∈ K → f σ = f τ → σ = τ :=
  ⟨fun h _ _ hσ hτ heq ↦ h hσ hτ heq, fun h _ hσ _ hτ heq ↦ h hσ hτ heq⟩

/-- Under `HasUniqueValues K f`, `ord.CompatibleWith f` characterizes `<` by `f`-values. -/
lemma SimplexOrdering.CompatibleWith.lt_iff_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hcomp : ord.CompatibleWith f) (huniq : HasUniqueValues K f)
    {i j : Fin (Nat.card K.faces)} :
    i < j ↔ f (ord.toEquiv i).1 < f (ord.toEquiv j).1 := by
  refine ⟨fun hij ↦ ?_, fun hfij ↦ hcomp hfij⟩
  have hle : f (ord.toEquiv i).1 ≤ f (ord.toEquiv j).1 := hcomp.monotone (le_of_lt hij)
  refine lt_of_le_of_ne hle fun heq ↦ ne_of_lt hij ?_
  exact ord.toEquiv.injective (Subtype.ext (huniq (ord.toEquiv i).2 (ord.toEquiv j).2 heq))

/-- When `HasUniqueValues K f` holds, any two `SimplexOrdering`s compatible with `f` are equal. -/
theorem eq_of_compatibleWith_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f)
    (huniq : HasUniqueValues K f) : ord₁ = ord₂ := by
  ext i x
  let e : Fin (Nat.card K.faces) ≃o Fin (Nat.card K.faces) :=
    { toEquiv := ord₁.toEquiv.trans ord₂.toEquiv.symm
      map_rel_iff' := by
        intro a b
        change ord₂.toEquiv.symm (ord₁.toEquiv a) ≤ ord₂.toEquiv.symm (ord₁.toEquiv b) ↔ a ≤ b
        rw [← not_lt, ← not_lt,
          hc₂.lt_iff_of_hasUniqueValues huniq, hc₁.lt_iff_of_hasUniqueValues huniq,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have he_id : e = OrderIso.refl _ := Subsingleton.elim e (OrderIso.refl _)
  have hi : ord₂.toEquiv.symm (ord₁.toEquiv i) = i := congrArg (fun φ ↦ φ i) he_id
  have hord : ord₁.toEquiv i = ord₂.toEquiv i := by
    simpa only [Equiv.apply_symm_apply] using congrArg ord₂.toEquiv hi
  exact iff_of_eq (congrArg (fun s : K.faces ↦ x ∈ s.1) hord)

end Orderings

end Papers.arxiv_2103_10723

end
