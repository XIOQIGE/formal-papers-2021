module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Probability.Independence.DependencyGraph
public import Papers.arxiv_2104_10654.CoarseSelectors
public import Mathlib.Data.Nat.Dist

/-!
# Coarse Structures on Connected Graphs, Canonical Line Graphs, and Easy Directions

Coarse-geometric foundations for connected simple graphs, canonical ray and line graphs on `ℕ` and
`ℤ` (`SimpleGraph.natLineGraph`, `SimpleGraph.intLineGraph` from
`PaperLib.Probability.Independence.DependencyGraph`), and the `(i) ⇒ (ii)` and `(iii) ⇒ (i)`
implications of Theorem 1 from Igor Protasov, *Coarse selectors of graphs* (`arXiv:2104.10654`),
formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.isCoarseEmbedding_of_isQuasiIsometricEmbedding`,
  `Papers.arxiv_2104_10654.isCoarseEquiv_of_isQuasiIsometry`,
  `Papers.arxiv_2104_10654.isCoarselyEquivalent_of_isQuasiIsometric`,
  `Papers.arxiv_2104_10654.exists_dist_le_mul_add_of_isRoughlyGeodesic`,
  `Papers.arxiv_2104_10654.exists_isQuasiIsometry_of_isRoughlyGeodesic`,
  `Papers.arxiv_2104_10654.isCoarselyEquivalent_iff_isQuasiIsometric`,
  `Papers.arxiv_2104_10654.isCoarselyEquivalent_withGraphDist_iff_isQuasiIsometric`:
  quasi-isometry and coarse equivalence bridges on roughly geodesic spaces and connected graphs.
- `Papers.arxiv_2104_10654.instNonemptyWithGraphDist`,
  `Papers.arxiv_2104_10654.instCoarseSpaceWithGraphDist`,
  `Papers.arxiv_2104_10654.instIsConnectedWithGraphDist`,
  `Papers.arxiv_2104_10654.isControlled_withGraphDist_iff`,
  `Papers.arxiv_2104_10654.boundedSpace_withGraphDist_iff`: metric coarse structure on
  `Γ.WithGraphDist`.
- `connected_natLineGraph`, `natLineGraph_dist`, `connected_intLineGraph`, `intLineGraph_dist`,
  `Papers.arxiv_2104_10654.natLineGraphWithGraphDistIso`,
  `Papers.arxiv_2104_10654.intLineGraphWithGraphDistIso`,
  `Papers.arxiv_2104_10654.hasBornologousSelector_natLineGraph`,
  `Papers.arxiv_2104_10654.hasBornologousSelector_intLineGraph`,
  `Papers.arxiv_2104_10654.not_hasGlobalSelector_intLineGraph`,
  `Papers.arxiv_2104_10654.not_isCoarselyEquivalent_natLineGraph_intLineGraph`,
  `Papers.arxiv_2104_10654.not_isCoarselyEquivalent_both_nat_and_int`: coarse metric and
  selector properties of `SimpleGraph.natLineGraph` and `SimpleGraph.intLineGraph`.
- `Papers.arxiv_2104_10654.hasTwoSelector_of_hasBornologousSelector`,
  `Papers.arxiv_2104_10654.hasBornologousSelector_of_bounded_or_coarselyEquivalent`: Theorem 1
  `(i) → (ii)` and `(iii) → (i)`.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 1 (`main.tex:121-188`): `instCoarseSpaceWithGraphDist`,
  `isCoarselyEquivalent_withGraphDist_iff_isQuasiIsometric`, `SimpleGraph.natLineGraph`,
  `SimpleGraph.intLineGraph`.
- Section 2 (`main.tex:260-266`): `hasTwoSelector_of_hasBornologousSelector`,
  `hasBornologousSelector_of_bounded_or_coarselyEquivalent`.

## Formalization notes

1. **Disjunction wording in Theorem 1(iii) (`main.tex:206-208`) and Theorem 2(i)--(ii)
   (`main.tex:246-252`)**: Section 1 states "coarsely equivalent to $\mathbb{N}$ and $\mathbb{Z}$",
   whereas the abstract (`main.tex:50`) and Section 3 (`main.tex:485-486`) state "coarsely
   equivalent to $\mathbb{N}$ or $\mathbb{Z}$". Because no coarse space is coarsely equivalent to
   both `ℕ` and `ℤ` (`not_isCoarselyEquivalent_both_nat_and_int`,
   `not_boundedSpace_and_coarselyEquivalent_both_natLineGraph_and_intLineGraph`), the equivalence
   holds for the disjunction (`hasBornologousSelector_of_bounded_or_coarselyEquivalent`).
-/

public section

namespace Papers.arxiv_2104_10654

open Filter Function Set CoarseSpace SimpleGraph
open scoped NNReal ENNReal

section CoarseBridge

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Every `(L, C)`-quasi-isometric embedding is a coarse embedding under `ofPseudoMetricSpace`. -/
theorem isCoarseEmbedding_of_isQuasiIsometricEmbedding {L C : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f := by
  have hL : 0 < L := hf.pos
  refine isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr ⟨fun t ↦ L⁻¹ * t - C,
    fun t ↦ L * t + C,
    fun _ _ h ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hL.le)) C,
    fun _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left h hL.le) le_rfl,
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨L * (M + C), fun t ht ↦ ?_⟩,
    fun x x' ↦ ⟨hf.le_dist x x', hf.dist_le x x'⟩⟩
  have hmul := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hL.le)
  rw [inv_mul_cancel_left₀ hL.ne'] at hmul
  linarith

/-- Every `(L, C)`-quasi-isometry is a coarse equivalence under `ofPseudoMetricSpace`. -/
theorem isCoarseEquiv_of_isQuasiIsometry {L C : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometry L C f) :
    @IsCoarseEquiv X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  isCoarseEquiv_ofPseudoMetricSpace_iff_isCoarseEmbedding.mpr
    ⟨isCoarseEmbedding_of_isQuasiIsometricEmbedding hf.isQuasiIsometricEmbedding, C,
      hf.isQuasiIsometricEmbedding.nonneg, hf.exists_dist_le⟩

/-- Quasi-isometric pseudometric spaces are coarsely equivalent under `ofPseudoMetricSpace`. -/
theorem isCoarselyEquivalent_of_isQuasiIsometric (h : Metric.IsQuasiIsometric X Y) :
    @IsCoarselyEquivalent X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) :=
  let ⟨_, _, f, hf⟩ := h
  ⟨f, isCoarseEquiv_of_isQuasiIsometry hf⟩

/-- Every isometric equivalence is an asymorphism under `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isAsymorphism_of_isometryEquiv (e : X ≃ᵢ Y) :
    @IsAsymorphism X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) e :=
  isAsymorphism_ofPseudoMetricSpace_equiv_iff.mpr
    ⟨fun R hR ↦ ⟨R, hR, fun x x' h ↦ (e.dist_eq x x').le.trans h⟩,
      fun R hR ↦ ⟨R, hR, fun y y' h ↦ (e.symm.dist_eq y y').le.trans h⟩⟩

/-- On a roughly geodesic domain `X`, every bornologous map between metric coarse spaces satisfies
`dist (f x) (f x') ≤ A * dist x x' + B` for some `A ≥ 0` and `B ≥ 0`. -/
theorem exists_dist_le_mul_add_of_isRoughlyGeodesic [Metric.IsRoughlyGeodesic X] {f : X → Y}
    (hf : @IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ x x' : X, dist (f x) (f x') ≤ A * dist x x' + B := by
  obtain ⟨c, hc, hgeo⟩ := Metric.IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  obtain ⟨S, hS₀, hS⟩ := isBornologous_ofPseudoMetricSpace_iff.mp hf (1 + c) (by linarith)
  refine ⟨S, hS₀, S * c, mul_nonneg hS₀ hc, fun x x' ↦ ?_⟩
  obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hgeo x x'
  have hchain : ∀ k ≤ N, dist (f (γ 0)) (f (γ k)) ≤ (k : ℝ) * S := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkN
      have ihk := ih (Nat.le_of_succ_le hkN)
      have hstep : dist (γ k) (γ (k + 1)) ≤ 1 + c := by
        have h := (abs_sub_le_iff.mp (hγ (Nat.le_succ k) hkN)).2
        push_cast at h
        linarith
      push_cast
      linarith [dist_triangle (f (γ 0)) (f (γ k)) (f (γ (k + 1))), hS _ _ hstep]
  have hN_le : (N : ℝ) ≤ dist x x' + c := by
    have h := (abs_sub_le_iff.mp (hγ (Nat.zero_le N) le_rfl)).1
    rw [hγ0, hγN, Nat.cast_zero, sub_zero] at h
    linarith
  have hfN : dist (f x) (f x') ≤ (N : ℝ) * S := by simpa only [hγ0, hγN] using hchain N le_rfl
  nlinarith [mul_le_mul_of_nonneg_right hN_le hS₀]

/-- Every coarse equivalence between roughly geodesic pseudometric spaces is a quasi-isometry. -/
theorem exists_isQuasiIsometry_of_isRoughlyGeodesic [Metric.IsRoughlyGeodesic X]
    [Metric.IsRoughlyGeodesic Y] {f : X → Y}
    (hf : @IsCoarseEquiv X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C f := by
  rcases (@isCoarseEquiv_def X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f).mp hf with
    ⟨hfb, g, hgb, hgf, hfg⟩
  obtain ⟨A₁, _, B₁, hB₁, hf_hi⟩ := exists_dist_le_mul_add_of_isRoughlyGeodesic hfb
  obtain ⟨A₂, _, B₂, _, hg_hi⟩ := exists_dist_le_mul_add_of_isRoughlyGeodesic hgb
  obtain ⟨D₁, _, hgf_bd⟩ := isCoarselyClose_ofPseudoMetricSpace_iff.mp hgf
  obtain ⟨D₂, _, hfg_bd⟩ := isCoarselyClose_ofPseudoMetricSpace_iff.mp hfg
  let L : ℝ := max 1 (max A₁ A₂)
  let C : ℝ := max B₁ (max D₂ (B₂ + 2 * D₁))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hA₁L : A₁ ≤ L := (le_max_left A₁ A₂).trans (le_max_right _ _)
  have hA₂L : A₂ ≤ L := (le_max_right A₁ A₂).trans (le_max_right _ _)
  have hB₁C : B₁ ≤ C := le_max_left _ _
  have hD₂C : D₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBDC : B₂ + 2 * D₁ ≤ C := (le_max_right D₂ _).trans (le_max_right _ _)
  refine ⟨L, C, Metric.isQuasiIsometry_iff.mpr ⟨Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨hL1, hB₁.trans hB₁C, fun x x' ↦ ⟨?_, ?_⟩⟩, fun y ↦ ⟨g y, (hfg_bd y).trans hD₂C⟩⟩⟩
  · have hx : dist x (g (f x)) ≤ D₁ := dist_comm x (g (f x)) ▸ hgf_bd x
    have hx' : dist (g (f x')) x' ≤ D₁ := hgf_bd x'
    have htri : dist x x' ≤ L * dist (f x) (f x') + (B₂ + 2 * D₁) := by
      linarith [dist_triangle4 x (g (f x)) (g (f x')) x', hg_hi (f x) (f x'),
        mul_le_mul_of_nonneg_right hA₂L (dist_nonneg (x := f x) (y := f x'))]
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hLpos.le)
    rw [mul_add, inv_mul_cancel_left₀ hLpos.ne'] at hmul
    nlinarith [inv_le_one_of_one_le₀ hL1]
  · exact (hf_hi x x').trans (add_le_add (mul_le_mul_of_nonneg_right hA₁L dist_nonneg) hB₁C)

/-- Roughly geodesic pseudometric spaces are coarsely equivalent iff they are quasi-isometric. -/
theorem isCoarselyEquivalent_iff_isQuasiIsometric [Metric.IsRoughlyGeodesic X]
    [Metric.IsRoughlyGeodesic Y] :
    @IsCoarselyEquivalent X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) ↔
      Metric.IsQuasiIsometric X Y :=
  ⟨fun ⟨f, hf⟩ ↦
    let ⟨L, C, hqi⟩ := exists_isQuasiIsometry_of_isRoughlyGeodesic hf
    ⟨L, C, f, hqi⟩,
    isCoarselyEquivalent_of_isQuasiIsometric⟩

end CoarseBridge

/-- No coarse space is coarsely equivalent to both `(ℕ, ofPseudoMetricSpace ℕ)` and
`(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem not_isCoarselyEquivalent_both_nat_and_int (X : Type*) [CoarseSpace X] :
    ¬ (@IsCoarselyEquivalent X ℕ ‹_› (ofPseudoMetricSpace ℕ) ∧
      @IsCoarselyEquivalent X ℤ ‹_› (ofPseudoMetricSpace ℤ)) := fun ⟨hN, hZ⟩ ↦
  let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  not_isCoarselyEquivalent_nat_int (hN.symm.trans hZ)

section GraphCoarseStructure

variable {V : Type*} {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]

/-- Every connected simple graph has a nonempty `WithGraphDist` vertex carrier. -/
scoped instance instNonemptyWithGraphDist : Nonempty Γ.WithGraphDist :=
  ⟨.ofVert hconn.out.nonempty.some⟩

/-- Canonical bounded-metric coarse structure `ℰ_d` on `Γ.WithGraphDist`. -/
noncomputable scoped instance instCoarseSpaceWithGraphDist : CoarseSpace Γ.WithGraphDist :=
  ofPseudoMetricSpace Γ.WithGraphDist

/-- Every connected simple graph is coarsely connected in `instCoarseSpaceWithGraphDist`. -/
scoped instance instIsConnectedWithGraphDist : IsConnected Γ.WithGraphDist :=
  isConnected_ofPseudoMetricSpace Γ.WithGraphDist

/-- `E` is controlled on `Γ.WithGraphDist` iff edge-path distances on `E` are bounded in `ℕ`. -/
theorem isControlled_withGraphDist_iff {E : SetRel Γ.WithGraphDist Γ.WithGraphDist} :
    IsControlled E ↔ ∃ m : ℕ, ∀ p ∈ E, Γ.dist p.1.toVert p.2.toVert ≤ m := by
  change @IsControlled Γ.WithGraphDist (ofPseudoMetricSpace Γ.WithGraphDist) E ↔ _
  rw [isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun ⟨R, _, hR⟩ ↦ ⟨⌈R⌉₊, fun p hp ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, m.cast_nonneg, fun p hp ↦ ?_⟩⟩
  · exact_mod_cast (show (Γ.dist p.1.toVert p.2.toVert : ℝ) ≤ ⌈R⌉₊ by
      simpa only [dist_withGraphDist, realDist_def] using (hR p hp).trans (Nat.le_ceil R))
  · simpa only [dist_withGraphDist, realDist_def] using (Nat.cast_le (α := ℝ)).mpr (hm p hp)

/-- Coarsely bounded subsets of `Γ.WithGraphDist` coincide with metric-bounded subsets. -/
theorem isBounded_withGraphDist_iff {B : Set Γ.WithGraphDist} :
    IsBounded B ↔ Bornology.IsBounded B :=
  isBounded_ofPseudoMetricSpace_iff

/-- `Set.univ : Set Γ.WithGraphDist` is coarsely bounded iff `BoundedSpace Γ.WithGraphDist`. -/
theorem isBounded_univ_withGraphDist_iff :
    IsBounded (Set.univ : Set Γ.WithGraphDist) ↔ BoundedSpace Γ.WithGraphDist :=
  isBounded_ofPseudoMetricSpace_iff.trans Bornology.isBounded_univ

/-- Uniform graph-diameter characterization of `BoundedSpace Γ.WithGraphDist`. -/
theorem boundedSpace_withGraphDist_iff_forall :
    BoundedSpace Γ.WithGraphDist ↔ ∃ m : ℕ, ∀ u v : V, Γ.dist u v ≤ m := by
  rw [Metric.boundedSpace_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨⌈R⌉₊, fun u v ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun _ _ ↦ ?_⟩⟩
  · exact_mod_cast (show (Γ.dist u v : ℝ) ≤ ⌈R⌉₊ by
      simpa only [dist_withGraphDist, realDist_def] using
        (hR (.ofVert u) (.ofVert v)).trans (Nat.le_ceil R))
  · simpa only [dist_withGraphDist, realDist_def] using (Nat.cast_le (α := ℝ)).mpr (hm _ _)

/-- Basepoint-radius characterization of `BoundedSpace Γ.WithGraphDist` on a connected graph. -/
theorem boundedSpace_withGraphDist_iff :
    BoundedSpace Γ.WithGraphDist ↔ ∃ (v₀ : V) (m : ℕ), ∀ u : V, Γ.dist v₀ u ≤ m := by
  rw [boundedSpace_withGraphDist_iff_forall]
  refine ⟨fun ⟨m, hm⟩ ↦ let ⟨v₀⟩ := hconn.out.nonempty; ⟨v₀, m, fun u ↦ hm v₀ u⟩,
    fun ⟨v₀, m, hm⟩ ↦ ⟨2 * m, fun u v ↦ ?_⟩⟩
  have htri := hconn.out.dist_triangle (u := u) (v := v₀) (w := v)
  have hu : Γ.dist u v₀ ≤ m := Γ.dist_comm (u := v₀) (v := u) ▸ hm u
  have hv := hm v
  omega

/-- Two connected simple graphs are coarsely equivalent iff they are quasi-isometric. -/
theorem isCoarselyEquivalent_withGraphDist_iff_isQuasiIsometric {V₁ V₂ : Type*}
    (Γ₁ : SimpleGraph V₁) (Γ₂ : SimpleGraph V₂) [Fact Γ₁.Connected] [Fact Γ₂.Connected] :
    IsCoarselyEquivalent Γ₁.WithGraphDist Γ₂.WithGraphDist ↔
      Metric.IsQuasiIsometric Γ₁.WithGraphDist Γ₂.WithGraphDist :=
  isCoarselyEquivalent_iff_isQuasiIsometric

end GraphCoarseStructure

section CanonicalLineGraphs

/-- `SimpleGraph.intLineGraph` is connected. -/
theorem connected_intLineGraph : intLineGraph.Connected :=
  Connected.mk fun u v ↦ reachable_of_edist_ne_top <| by
    rw [edist_intLineGraph]; exact ENat.natCast_ne_top _

/-- `Fact` instance witnessing connectivity of `SimpleGraph.intLineGraph`. -/
scoped instance instFactConnectedIntLineGraph : Fact intLineGraph.Connected :=
  ⟨connected_intLineGraph⟩

/-- Edge-path distance in `SimpleGraph.intLineGraph` equals `(a - b).natAbs`. -/
theorem intLineGraph_dist (a b : ℤ) : intLineGraph.dist a b = (a - b).natAbs := by
  simp [SimpleGraph.dist, edist_intLineGraph]

private lemma natDist_eq_natAbs_sub (a b : ℕ) : Nat.dist a b = ((a : ℤ) - (b : ℤ)).natAbs := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]; omega
  · rw [Nat.dist_eq_sub_of_le_right hba]; omega

/-- `SimpleGraph.natLineGraph` is connected. -/
theorem connected_natLineGraph : natLineGraph.Connected :=
  Connected.mk fun u v ↦ reachable_of_edist_ne_top <| by
    rw [edist_natLineGraph]; exact ENat.natCast_ne_top _

/-- `Fact` instance witnessing connectivity of `SimpleGraph.natLineGraph`. -/
scoped instance instFactConnectedNatLineGraph : Fact natLineGraph.Connected :=
  ⟨connected_natLineGraph⟩

/-- Edge-path distance in `SimpleGraph.natLineGraph` equals `Nat.dist`. -/
theorem natLineGraph_dist (a b : ℕ) : natLineGraph.dist a b = Nat.dist a b := by
  rw [SimpleGraph.dist, edist_natLineGraph, ENat.toNat_natCast, natDist_eq_natAbs_sub]

/-- Canonical isometric equivalence `natLineGraph.WithGraphDist ≃ᵢ ℕ`. -/
@[expose] noncomputable def natLineGraphWithGraphDistIso : natLineGraph.WithGraphDist ≃ᵢ ℕ where
  toEquiv := ⟨WithGraphDist.toVert, WithGraphDist.ofVert, fun _ ↦ rfl, fun _ ↦ rfl⟩
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_withGraphDist, realDist_def, natLineGraph_dist, Nat.dist_eq,
      natDist_eq_natAbs_sub]
    rw [← Int.cast_natCast ((x.toVert : ℤ) - y.toVert).natAbs, Int.natCast_natAbs, Int.cast_abs,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- Definitional unfolding of `natLineGraphWithGraphDistIso`. -/
theorem natLineGraphWithGraphDistIso_def :
    (natLineGraphWithGraphDistIso : natLineGraph.WithGraphDist → ℕ) = WithGraphDist.toVert := rfl

@[simp, grind =] theorem natLineGraphWithGraphDistIso_apply (x : natLineGraph.WithGraphDist) :
    natLineGraphWithGraphDistIso x = x.toVert := rfl

@[simp, grind =] theorem natLineGraphWithGraphDistIso_symm_apply (n : ℕ) :
    natLineGraphWithGraphDistIso.symm n = .ofVert n := rfl

/-- `natLineGraphWithGraphDistIso` is an asymorphism onto `(ℕ, ofPseudoMetricSpace ℕ)`. -/
theorem isAsymorphism_natLineGraphWithGraphDistIso : @IsAsymorphism natLineGraph.WithGraphDist ℕ
    instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℕ) natLineGraphWithGraphDistIso :=
  isAsymorphism_of_isometryEquiv natLineGraphWithGraphDistIso

/-- `natLineGraph.WithGraphDist` is coarsely equivalent to `(ℕ, ofPseudoMetricSpace ℕ)`. -/
theorem isCoarselyEquivalent_natLineGraph_nat : @IsCoarselyEquivalent natLineGraph.WithGraphDist ℕ
    instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℕ) :=
  let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
  isAsymorphism_natLineGraphWithGraphDistIso.isCoarseEquiv.isCoarselyEquivalent

/-- Canonical isometric equivalence `intLineGraph.WithGraphDist ≃ᵢ ℤ`. -/
@[expose] noncomputable def intLineGraphWithGraphDistIso : intLineGraph.WithGraphDist ≃ᵢ ℤ where
  toEquiv := ⟨WithGraphDist.toVert, WithGraphDist.ofVert, fun _ ↦ rfl, fun _ ↦ rfl⟩
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_withGraphDist, realDist_def, intLineGraph_dist, Int.dist_eq]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]

/-- Definitional unfolding of `intLineGraphWithGraphDistIso`. -/
theorem intLineGraphWithGraphDistIso_def :
    (intLineGraphWithGraphDistIso : intLineGraph.WithGraphDist → ℤ) = WithGraphDist.toVert := rfl

@[simp, grind =] theorem intLineGraphWithGraphDistIso_apply (x : intLineGraph.WithGraphDist) :
    intLineGraphWithGraphDistIso x = x.toVert := rfl

@[simp, grind =] theorem intLineGraphWithGraphDistIso_symm_apply (z : ℤ) :
    intLineGraphWithGraphDistIso.symm z = .ofVert z := rfl

/-- `intLineGraphWithGraphDistIso` is an asymorphism onto `(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem isAsymorphism_intLineGraphWithGraphDistIso : @IsAsymorphism intLineGraph.WithGraphDist ℤ
    instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℤ) intLineGraphWithGraphDistIso :=
  isAsymorphism_of_isometryEquiv intLineGraphWithGraphDistIso

/-- `intLineGraph.WithGraphDist` is coarsely equivalent to `(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem isCoarselyEquivalent_intLineGraph_int : @IsCoarselyEquivalent intLineGraph.WithGraphDist ℤ
    instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℤ) :=
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  isAsymorphism_intLineGraphWithGraphDistIso.isCoarseEquiv.isCoarselyEquivalent

/-- `natLineGraph` admits a global coarse selector. -/
theorem hasGlobalSelector_natLineGraph : HasGlobalSelector natLineGraph.WithGraphDist :=
  let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
  (hasGlobalSelector_iff_of_isCoarselyEquivalent isCoarselyEquivalent_natLineGraph_nat).mpr
    hasGlobalSelector_ofPseudoMetricSpace_nat

/-- `natLineGraph` admits a bornologous coarse selector. -/
theorem hasBornologousSelector_natLineGraph : HasBornologousSelector natLineGraph.WithGraphDist :=
  hasGlobalSelector_natLineGraph.hasBornologousSelector

/-- `natLineGraph` admits a coarse `2`-selector. -/
theorem hasTwoSelector_natLineGraph : HasTwoSelector natLineGraph.WithGraphDist :=
  hasBornologousSelector_natLineGraph.hasTwoSelector

/-- `intLineGraph` admits a bornologous coarse selector. -/
theorem hasBornologousSelector_intLineGraph : HasBornologousSelector intLineGraph.WithGraphDist :=
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  (hasBornologousSelector_iff_of_isCoarselyEquivalent isCoarselyEquivalent_intLineGraph_int).mpr
    hasBornologousSelector_ofPseudoMetricSpace_int

/-- `intLineGraph` admits a coarse `2`-selector. -/
theorem hasTwoSelector_intLineGraph : HasTwoSelector intLineGraph.WithGraphDist :=
  hasBornologousSelector_intLineGraph.hasTwoSelector

/-- `intLineGraph` does not admit a global coarse selector. -/
theorem not_hasGlobalSelector_intLineGraph : ¬ HasGlobalSelector intLineGraph.WithGraphDist :=
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  fun h ↦ not_hasGlobalSelector_ofPseudoMetricSpace_int
    ((hasGlobalSelector_iff_of_isCoarselyEquivalent isCoarselyEquivalent_intLineGraph_int).mp h)

/-- `natLineGraph` and `intLineGraph` are not coarsely equivalent. -/
theorem not_isCoarselyEquivalent_natLineGraph_intLineGraph :
    ¬ IsCoarselyEquivalent natLineGraph.WithGraphDist intLineGraph.WithGraphDist := fun h ↦
  not_hasGlobalSelector_intLineGraph
    ((hasGlobalSelector_iff_of_isCoarselyEquivalent h).mp hasGlobalSelector_natLineGraph)

/-- No connected simple graph is coarsely equivalent to both `natLineGraph` and `intLineGraph`. -/
theorem not_isCoarselyEquivalent_both_natLineGraph_and_intLineGraph {V : Type*}
    (Γ : SimpleGraph V) [Fact Γ.Connected] :
    ¬ (IsCoarselyEquivalent Γ.WithGraphDist natLineGraph.WithGraphDist ∧
      IsCoarselyEquivalent Γ.WithGraphDist intLineGraph.WithGraphDist) :=
  fun ⟨hN, hZ⟩ ↦ not_isCoarselyEquivalent_natLineGraph_intLineGraph (hN.symm.trans hZ)

/-- Counterexample refuting the literal conjunction in `main.tex:207-208` ("bounded or coarsely
equivalent to `ℕ` and `ℤ`") on `natLineGraph`. -/
theorem not_boundedSpace_and_coarselyEquivalent_both_natLineGraph_and_intLineGraph :
    ¬ (BoundedSpace natLineGraph.WithGraphDist ∨
      (IsCoarselyEquivalent natLineGraph.WithGraphDist natLineGraph.WithGraphDist ∧
        IsCoarselyEquivalent natLineGraph.WithGraphDist intLineGraph.WithGraphDist)) := by
  rintro (hbd | ⟨-, hZ⟩)
  · rw [boundedSpace_withGraphDist_iff_forall] at hbd
    rcases hbd with ⟨m, hm⟩
    have h := hm 0 (m + 1)
    rw [natLineGraph_dist, Nat.dist_zero_left] at h
    omega
  · exact not_isCoarselyEquivalent_natLineGraph_intLineGraph hZ

/-- `natLineGraph.WithGraphDist` is unbounded. -/
theorem not_boundedSpace_natLineGraph : ¬ BoundedSpace natLineGraph.WithGraphDist := by
  rw [boundedSpace_withGraphDist_iff_forall]
  rintro ⟨m, hm⟩
  have h := hm 0 (m + 1)
  rw [natLineGraph_dist, Nat.dist_zero_left] at h
  omega

/-- `intLineGraph.WithGraphDist` is unbounded. -/
theorem not_boundedSpace_intLineGraph : ¬ BoundedSpace intLineGraph.WithGraphDist := by
  rw [boundedSpace_withGraphDist_iff_forall]
  rintro ⟨m, hm⟩
  have h := hm 0 ((m : ℤ) + 1)
  rw [intLineGraph_dist] at h
  omega

end CanonicalLineGraphs

section EasyDirections

variable {V : Type*} {Γ : SimpleGraph V} [Fact Γ.Connected]

/-- Theorem 1 `(i) ⇒ (ii)`: every connected graph admitting a bornologous coarse selector admits
a coarse `2`-selector. -/
theorem hasTwoSelector_of_hasBornologousSelector (h : HasBornologousSelector Γ.WithGraphDist) :
    HasTwoSelector Γ.WithGraphDist :=
  h.hasTwoSelector

/-- Theorem 1 `(iii) ⇒ (i)`: every connected graph bounded or coarsely equivalent to `natLineGraph`
or `intLineGraph` admits a bornologous coarse selector. -/
theorem hasBornologousSelector_of_bounded_or_coarselyEquivalent (h : BoundedSpace Γ.WithGraphDist ∨
    IsCoarselyEquivalent Γ.WithGraphDist natLineGraph.WithGraphDist ∨
    IsCoarselyEquivalent Γ.WithGraphDist intLineGraph.WithGraphDist) :
    HasBornologousSelector Γ.WithGraphDist :=
  h.elim (hasBornologousSelector_of_isBounded_univ ∘ isBounded_univ_withGraphDist_iff.mpr)
    (Or.elim ·
      (fun hN ↦ (hasBornologousSelector_iff_of_isCoarselyEquivalent hN).mpr
        hasBornologousSelector_natLineGraph)
      (fun hZ ↦ (hasBornologousSelector_iff_of_isCoarselyEquivalent hZ).mpr
        hasBornologousSelector_intLineGraph))

/-- Metric-carrier variant of Theorem 1 `(iii) ⇒ (i)` using `IsBounded Set.univ` and `(ℕ, ...)` /
`(ℤ, ...)`. -/
theorem hasBornologousSelector_of_isBounded_or_coarselyEquivalent_nat_or_int
    (h : IsBounded (Set.univ : Set Γ.WithGraphDist) ∨
      @IsCoarselyEquivalent Γ.WithGraphDist ℕ
        instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℕ) ∨
      @IsCoarselyEquivalent Γ.WithGraphDist ℤ
        instCoarseSpaceWithGraphDist (ofPseudoMetricSpace ℤ)) :
    HasBornologousSelector Γ.WithGraphDist := by
  refine hasBornologousSelector_of_bounded_or_coarselyEquivalent
    (h.imp isBounded_univ_withGraphDist_iff.mp fun h' ↦ ?_)
  rcases h' with hN | hZ
  · let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
    exact Or.inl (hN.trans isCoarselyEquivalent_natLineGraph_nat.symm)
  · let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
    exact Or.inr (hZ.trans isCoarselyEquivalent_intLineGraph_int.symm)

end EasyDirections

end Papers.arxiv_2104_10654
