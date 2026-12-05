module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2102_06543.Volumes
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Canonical Path-Set Volumes, Volume Operations, and Proposition 1

This module establishes the decomposition-independent canonical volume `pathSetVolume` on finite
disjoint unions of sliding sets, verifies Definitions 2, 3, and 4 (`def:plusvol`, `def:timesvol`,
`def:divvol`), proves the counterexample to the unrestricted `|S'| = |S|` case of Definition 4,
and proves Proposition 1 (`main.tex:193-200`) of Frédéric Simard, Clémence Magnien, and Matthieu
Latapy, *"Computing Betweenness Centrality in Link Streams"* (`arXiv:2102.06543`).

## Main definitions

* `coordMeasure`, `pathSetDim`, `pathSetVolume`: canonical `d`-dimensional coordinate-slice
  Lebesgue measure and decomposition-independent volume of a path set.
* `IsFiniteDisjointUnionSliding`: predicate asserting a path set is a finite disjoint union of
  sliding sets.
* `LinkStream.elemIntervals`: elementary partition of `[i, j]` into event-time singletons and
  inter-event open intervals.

## Main results

* `pathSetVolume_biUnion_sliding`: `|⋃_{S ∈ F} S| = ⊞_{S ∈ F} |S|` independently of `F`.
* `pathSetVolume_union`, `pathSetVolume_finset_biUnion` (Definition 2, `def:plusvol`).
* `pathSetVolume_concat` (Definition 3, `def:timesvol`).
* `pathSetVolume_dim_le_of_subset`, `pathSetVolume_sdiff_of_ne`, and
  `volume_sdiff_eq_vol_counterexample` (Definition 4, `def:divvol`).
* `LinkStream.sp_isFiniteDisjointUnion_slidingSet` (Proposition 1): `SP((i, u), (j, w))` is a
  finite disjoint union of sliding sets.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2102_06543

/-! ### Canonical coordinate-slice measure -/

/-- Reconstruct a `TemporalSeq V` from starting vertex `v₀`, vertex list `vs`, strictly increasing
free-coordinate index map `e : Fin d → Fin vs.length`, fixed values `c : Fin vs.length → ℝ`, and
free coordinate vector `x : Fin d → ℝ`. -/
public noncomputable def buildSeq {V : Type*} {d : ℕ} (v₀ : V) (vs : List V)
    (e : Fin d → Fin vs.length) (c : Fin vs.length → ℝ) (x : Fin d → ℝ) : TemporalSeq V :=
  let _ : DecidablePred (fun r : Fin vs.length ↦ ∃ i : Fin d, e i = r) := Classical.decPred _
  ⟨v₀, List.ofFn fun r : Fin vs.length ↦
    (if h : ∃ i : Fin d, e i = r then x h.choose else c r, vs[r])⟩

/-- The `d`-dimensional coordinate slice of a path set `U` at `(v₀, vs, e, c)`. -/
public def coordSlice {V : Type*} {d : ℕ} (U : Set (TemporalSeq V)) (v₀ : V) (vs : List V)
    (e : Fin d → Fin vs.length) (c : Fin vs.length → ℝ) : Set (Fin d → ℝ) :=
  {x | buildSeq v₀ vs e c x ∈ U}

/-- Canonical `d`-dimensional coordinate-slice measure `μ_d(U) ∈ ℝ≥0∞` of a set of temporal
sequences `U`. -/
public noncomputable def coordMeasure {V : Type*} (d : ℕ) (U : Set (TemporalSeq V)) : ℝ≥0∞ :=
  ∑' (v₀ : V) (vs : List V) (e : {f : Fin d → Fin vs.length // StrictMono f})
    (c : {g : Fin vs.length → ℝ // ∀ i, g (e.1 i) = 0}),
    MeasureTheory.volume (coordSlice U v₀ vs e.1 c.1)

/-- Monotonicity of `coordMeasure`. -/
public theorem coordMeasure_mono {V : Type*} {d : ℕ} {U₁ U₂ : Set (TemporalSeq V)} (h : U₁ ⊆ U₂) :
    coordMeasure d U₁ ≤ coordMeasure d U₂ := by
  refine tsum_le_tsum (fun v₀ ↦ tsum_le_tsum (fun vs ↦ tsum_le_tsum (fun e ↦
    tsum_le_tsum (fun c ↦ measure_mono fun _ hx ↦ h hx))))

/-- `coordMeasure` of the empty set is `0`. -/
@[simp]
public theorem coordMeasure_empty {V : Type*} (d : ℕ) :
    coordMeasure d (∅ : Set (TemporalSeq V)) = 0 := by
  simp [coordMeasure, coordSlice]

/-- `coordMeasure` is additive on disjoint path sets when the second set has measurable slices. -/
public theorem coordMeasure_union {V : Type*} {d : ℕ} {U₁ U₂ : Set (TemporalSeq V)}
    (hdisj : Disjoint U₁ U₂)
    (hmeas : ∀ v₀ vs (e : Fin d → Fin vs.length) c,
      MeasurableSet (coordSlice U₂ v₀ vs e c)) :
    coordMeasure d (U₁ ∪ U₂) = coordMeasure d U₁ + coordMeasure d U₂ := by
  unfold coordMeasure
  have hstep : ∀ v₀ vs (e : {f : Fin d → Fin vs.length // StrictMono f})
      (c : {g : Fin vs.length → ℝ // ∀ i, g (e.1 i) = 0}),
      MeasureTheory.volume (coordSlice (U₁ ∪ U₂) v₀ vs e.1 c.1) =
        MeasureTheory.volume (coordSlice U₁ v₀ vs e.1 c.1) +
        MeasureTheory.volume (coordSlice U₂ v₀ vs e.1 c.1) := by
    intro v₀ vs e c
    have hunion : coordSlice (U₁ ∪ U₂) v₀ vs e.1 c.1 =
        coordSlice U₁ v₀ vs e.1 c.1 ∪ coordSlice U₂ v₀ vs e.1 c.1 := rfl
    have hdj : Disjoint (coordSlice U₁ v₀ vs e.1 c.1) (coordSlice U₂ v₀ vs e.1 c.1) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ Set.disjoint_left.mp hdisj h1 h2
    rw [hunion, measure_union hdj (hmeas v₀ vs e.1 c.1)]
  simp_rw [hstep, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]

/-- Every coordinate hyperplane `{x : Fin d → ℝ | x i = a}` has Lebesgue measure `0`. -/
private theorem volume_coordHyperplane {d : ℕ} (i : Fin d) (a : ℝ) :
    MeasureTheory.volume {x : Fin d → ℝ | x i = a} = 0 := by
  classical
  have heq : {x : Fin d → ℝ | x i = a} =
      Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) i {a}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji; simp [hx]
      · simp [hji]
    · intro h
      simpa using h i
  rw [heq, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every coordinate slice of a `SlidingSet` is measurable. -/
public theorem measurableSet_coordSlice_slidingSet {V : Type*} {d : ℕ} (S : SlidingSet V)
    (v₀ : V) (vs : List V) (e : Fin d → Fin vs.length) (c : Fin vs.length → ℝ) :
    MeasurableSet (coordSlice S.toSet v₀ vs e c) := by
  classical
  by_cases hhv : v₀ = S.head ∧ vs = S.items.map Prod.snd
  · rcases hhv with ⟨rfl, hvs⟩
    have hlen : vs.length = S.items.length := by rw [hvs, List.length_map]
    let tcoord (r : Fin vs.length) (x : Fin d → ℝ) : ℝ :=
      if h : ∃ i : Fin d, e i = r then x h.choose else c r
    have hmeas_t : ∀ r, Measurable (tcoord r) := by
      intro r
      by_cases h : ∃ i : Fin d, e i = r
      · have : tcoord r = fun x ↦ x h.choose := funext fun x ↦ by simp [tcoord, h]
        rw [this]; exact measurable_pi_apply _
      · have : tcoord r = fun _ ↦ c r := funext fun x ↦ by simp [tcoord, h]
        rw [this]; exact measurable_const
    have hstep_val : ∀ (x : Fin d → ℝ) (r : ℕ) (hr : r < vs.length),
        ((buildSeq S.head vs e c x).steps[r]'(by simp [buildSeq, hr])).1 =
          tcoord ⟨r, hr⟩ x := by
      intro x r hr
      by_cases h : ∃ i, e i = ⟨r, hr⟩ <;> simp [buildSeq, tcoord, h]
    have hstep_snd : ∀ (x : Fin d → ℝ) (r : ℕ) (hr : r < vs.length),
        ((buildSeq S.head vs e c x).steps[r]'(by simp [buildSeq, hr])).2 =
          (S.items[r]'(hlen ▸ hr)).2 := by
      intro x r hr
      have hitem : vs[r]'hr = (S.items[r]'(hlen ▸ hr)).2 := by
        have := congrArg (fun l ↦ l[r]?) hvs
        simp only [List.getElem?_eq_getElem hr, List.getElem?_map,
          List.getElem?_eq_getElem (hlen ▸ hr), Option.map_some, Option.some.injEq] at this
        exact this
      simpa [buildSeq] using hitem
    have heq : coordSlice S.toSet S.head vs e c =
        (⋂ r : Fin vs.length, (tcoord r) ⁻¹' (S.items[r.val]'(hlen ▸ r.isLt)).1.toSet) ∩
        (⋂ r₁ : Fin vs.length, ⋂ r₂ : Fin vs.length,
          if r₁ ≤ r₂ then {x | tcoord r₁ x ≤ tcoord r₂ x} else Set.univ) := by
      ext x
      simp only [coordSlice, SlidingSet.mem_toSet_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨_, hblen, hsteps, hmono⟩
        refine ⟨fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
        · have h := (hsteps r.val (by simp [buildSeq])).2
          rwa [hstep_val x r.val r.isLt] at h
        · split_ifs with hle
          · have h := hmono r₁.val r₂.val (by simp [buildSeq]) (by simp [buildSeq]) hle
            rwa [hstep_val x r₁.val r₁.isLt, hstep_val x r₂.val r₂.isLt] at h
          · trivial
      · rintro ⟨hin, hmono⟩
        have hblen : (buildSeq S.head vs e c x).steps.length = S.items.length := by
          simp [buildSeq, hlen]
        refine ⟨rfl, hblen, fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ hle ↦ ?_⟩
        · have hr' : r < vs.length := by simpa [buildSeq] using hr
          refine ⟨hstep_snd x r hr', ?_⟩
          rw [hstep_val x r hr']
          exact hin ⟨r, hr'⟩
        · have hr₁ : r₁ < vs.length := by simpa [buildSeq] using h₁
          have hr₂ : r₂ < vs.length := by simpa [buildSeq] using h₂
          rw [hstep_val x r₁ hr₁, hstep_val x r₂ hr₂]
          have hm := hmono ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
          simp only [Fin.mk_le_mk, hle, ↓reduceIte, Set.mem_ofPred_eq] at hm
          exact hm
    rw [heq]
    refine (MeasurableSet.iInter fun r ↦ (S.items[r.val]'(hlen ▸ r.isLt)).1.measurableSet.preimage
      (hmeas_t r)).inter (MeasurableSet.iInter fun r₁ ↦ MeasurableSet.iInter fun r₂ ↦ ?_)
    split_ifs
    · exact measurableSet_le (hmeas_t r₁) (hmeas_t r₂)
    · exact MeasurableSet.univ
  · have hemp : coordSlice S.toSet v₀ vs e c = ∅ := by
      ext x
      simp only [coordSlice, SlidingSet.mem_toSet_iff, buildSeq, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hhead, hlen, hsteps, _⟩
      apply hhv
      refine ⟨hhead, ?_⟩
      have hlen' : vs.length = S.items.length := by simpa using hlen
      refine List.ext_getElem (by simp [hlen']) fun r hr₁ hr₂ ↦ ?_
      have h := (hsteps r (by simpa using hr₁)).1
      simpa using h
    rw [hemp]; exact MeasurableSet.empty

/-- Helper: finite set of non-singleton item indices of `S`. -/
private noncomputable def nonSingletonFinset {V : Type*} (S : SlidingSet V) :
    Finset (Fin S.items.length) :=
  let _ : DecidablePred TimeInterval.IsSingleton := Classical.decPred _
  Finset.univ.filter fun r : Fin S.items.length ↦ ¬ (S.items[r]).1.IsSingleton

/-- Cardinality of `nonSingletonFinset S` equals `S.dim`. -/
private theorem card_nonSingletonFinset {V : Type*} (S : SlidingSet V) :
    (nonSingletonFinset S).card = S.dim := by
  let _ : DecidablePred TimeInterval.IsSingleton := Classical.decPred _
  exact S.dim_eq_card_filter_nonSingleton.symm

/-- Canonical strictly increasing enumeration of the non-singleton indices of `S`. -/
private noncomputable def nonSingletonIndex {V : Type*} (S : SlidingSet V) :
    Fin S.dim ↪o Fin S.items.length :=
  (nonSingletonFinset S).orderEmbOfFin (card_nonSingletonFinset S)

/-- Helper: if `e` hits a singleton index of `S`, then `coordSlice S.toSet` has measure `0`. -/
private theorem volume_coordSlice_eq_zero_of_hits_singleton {V : Type*} {d : ℕ}
    (S : SlidingSet V) (v₀ : V) (vs : List V) (e : Fin d → Fin vs.length)
    (he : StrictMono e) (c : Fin vs.length → ℝ) (i : Fin d)
    (hlen : vs.length = S.items.length)
    (hsing : (S.items[(e i).val]'(hlen ▸ (e i).isLt)).1.IsSingleton) :
    MeasureTheory.volume (coordSlice S.toSet v₀ vs e c) = 0 := by
  classical
  have hsub : coordSlice S.toSet v₀ vs e c ⊆
      {x : Fin d → ℝ | x i = (S.items[(e i).val]'(hlen ▸ (e i).isLt)).1.lo} := by
    intro x hx
    rw [coordSlice, Set.mem_ofPred_eq, SlidingSet.mem_toSet_iff] at hx
    rcases hx with ⟨_, hblen, hsteps, _⟩
    have hmem := (hsteps (e i).val (by simp [buildSeq])).2
    have hex : ∃ j, e j = ⟨(e i).val, (e i).isLt⟩ := ⟨i, rfl⟩
    have hval : ((buildSeq v₀ vs e c x).steps[(e i).val]'(by simp [buildSeq])).1 = x i := by
      simp only [buildSeq, List.getElem_ofFn, hex, ↓reduceDIte]
      exact congrArg x (he.injective hex.choose_spec)
    rw [hval, TimeInterval.toSet_eq_singleton hsing, Set.mem_singleton_iff] at hmem
    exact hmem
  exact measure_mono_null hsub (volume_coordHyperplane i _)

/-- For `d > S.dim`, the `d`-dimensional coordinate measure of `S` vanishes. -/
public theorem coordMeasure_slidingSet_of_gt {V : Type*} {d : ℕ} (S : SlidingSet V)
    (hd : S.dim < d) : coordMeasure d S.toSet = 0 := by
  classical
  unfold coordMeasure
  refine tsum_eq_zero_iff.mpr fun v₀ ↦ tsum_eq_zero_iff.mpr fun vs ↦
    tsum_eq_zero_iff.mpr fun e ↦ tsum_eq_zero_iff.mpr fun c ↦ ?_
  by_cases hlen : vs.length = S.items.length
  · let eqv : Fin vs.length ≃ Fin S.items.length := (Fin.castOrderIso hlen).toEquiv
    let ns : Finset (Fin vs.length) := (nonSingletonFinset S).map eqv.symm.toEmbedding
    have hns_card : ns.card = S.dim := by rw [Finset.card_map, card_nonSingletonFinset]
    have hnot : ¬ (Finset.univ.image e.1 ⊆ ns) := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ e.2.injective, Finset.card_univ, Fintype.card_fin,
        hns_card] at hcard
      omega
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨r, hr_img, hr_not⟩
    rcases Finset.mem_image.mp hr_img with ⟨i, _, rfl⟩
    have hsing : (S.items[(e.1 i).val]'(hlen ▸ (e.1 i).isLt)).1.IsSingleton := by
      by_contra hns
      apply hr_not
      refine Finset.mem_map.mpr ⟨eqv (e.1 i), ?_, eqv.symm_apply_apply _⟩
      simpa [nonSingletonFinset, eqv] using hns
    exact volume_coordSlice_eq_zero_of_hits_singleton S v₀ vs e.1 e.2 c.1 i hlen hsing
  · have hemp : coordSlice S.toSet v₀ vs e.1 c.1 = ∅ := by
      ext x
      simp only [coordSlice, SlidingSet.mem_toSet_iff, buildSeq, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hl, _, _⟩
      exact hlen (by simpa using hl)
    rw [hemp, measure_empty]

/-- For `d = S.dim`, the `d`-dimensional coordinate measure of `S` equals `ofReal S.size`. -/
public theorem coordMeasure_slidingSet_eq_size {V : Type*} (S : SlidingSet V) :
    coordMeasure S.dim S.toSet = ENNReal.ofReal S.size := by
  classical
  let vs₀ : List V := S.items.map Prod.snd
  have hlen₀ : vs₀.length = S.items.length := List.length_map _
  let castFin : Fin S.items.length ≃o Fin vs₀.length := Fin.castOrderIso hlen₀.symm
  let e₀ : {f : Fin S.dim → Fin vs₀.length // StrictMono f} :=
    ⟨fun i ↦ castFin (nonSingletonIndex S i),
      fun _ _ h ↦ castFin.strictMono ((nonSingletonIndex S).strictMono h)⟩
  let c₀ : {g : Fin vs₀.length → ℝ // ∀ i, g (e₀.1 i) = 0} :=
    ⟨fun r ↦ if ∃ i, e₀.1 i = r then 0 else (S.items[r.val]'(hlen₀ ▸ r.isLt)).1.lo,
      fun i ↦ by simp⟩
  have hmem_e₀ : ∀ r : Fin vs₀.length,
      (∃ i, e₀.1 i = r) ↔ ¬ (S.items[r.val]'(hlen₀ ▸ r.isLt)).1.IsSingleton := by
    intro r
    constructor
    · rintro ⟨i, rfl⟩
      have hmem := Finset.orderEmbOfFin_mem (nonSingletonFinset S) (card_nonSingletonFinset S) i
      exact (Finset.mem_filter.mp hmem).2
    · intro hns
      have hmem : castFin.symm r ∈ nonSingletonFinset S := by
        simpa [nonSingletonFinset, castFin] using hns
      have hrange := Finset.range_orderEmbOfFin (nonSingletonFinset S) (card_nonSingletonFinset S)
      have hin : castFin.symm r ∈ Set.range (nonSingletonIndex S) := by
        rw [nonSingletonIndex, hrange]; exact hmem
      rcases hin with ⟨i, hi⟩
      exact ⟨i, by dsimp [e₀]; rw [hi]; exact castFin.apply_symm_apply r⟩
  have hzero : ∀ (v₀ : V) (vs : List V)
      (e : {f : Fin S.dim → Fin vs.length // StrictMono f})
      (c : {g : Fin vs.length → ℝ // ∀ i, g (e.1 i) = 0}),
      (v₀ ≠ S.head ∨ vs ≠ vs₀ ∨
        ∃ hvs : vs = vs₀,
          (cast (by rw [hvs]) e ≠ e₀) ∨
          (∃ he : cast (by rw [hvs]) e = e₀,
            (cast (by rw [hvs]) c.1 : Fin vs₀.length → ℝ) ≠ c₀.1)) →
      MeasureTheory.volume (coordSlice S.toSet v₀ vs e.1 c.1) = 0 := by
    intro v₀ vs e c hne
    rcases hne with hv₀ | hvs | ⟨rfl, he_ne | ⟨he_eq, hc_ne⟩⟩
    · have hemp : coordSlice S.toSet v₀ vs e.1 c.1 = ∅ := by
        ext x; simp [coordSlice, SlidingSet.mem_toSet_iff, buildSeq, hv₀]
      rw [hemp, measure_empty]
    · have hemp : coordSlice S.toSet v₀ vs e.1 c.1 = ∅ := by
        ext x
        simp only [coordSlice, SlidingSet.mem_toSet_iff, buildSeq, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hl, hst, _⟩
        apply hvs
        have hl' : vs.length = S.items.length := by simpa using hl
        refine List.ext_getElem (by simp [vs₀, hl']) fun r hr₁ hr₂ ↦ ?_
        have h := (hst r (by simpa using hr₁)).1
        simpa [vs₀] using h
      rw [hemp, measure_empty]
    · by_cases hall : ∀ i : Fin S.dim, ¬ (S.items[(e.1 i).val]'(hlen₀ ▸ (e.1 i).isLt)).1.IsSingleton
      · have huniq := Finset.orderEmbOfFin_unique (card_nonSingletonFinset S)
          (f := fun i ↦ castFin.symm (e.1 i))
          (fun i ↦ by simpa [nonSingletonFinset, castFin] using hall i)
          (fun _ _ h ↦ castFin.symm.strictMono (e.2 h))
        have heq_fn : e.1 = e₀.1 := by
          funext i
          have hi := congrFun huniq i
          dsimp [e₀, nonSingletonIndex]
          rw [← hi, castFin.apply_symm_apply]
        exact absurd (Subtype.ext heq_fn) (by simpa using he_ne)
      · push Not at hall
        rcases hall with ⟨i, hi⟩
        exact volume_coordSlice_eq_zero_of_hits_singleton S v₀ vs₀ e.1 e.2 c.1 i hlen₀ hi
    · have he_eq' : e = e₀ := by simpa using he_eq
      subst he_eq'
      have hemp : coordSlice S.toSet v₀ vs₀ e₀.1 c.1 = ∅ := by
        ext x
        simp only [coordSlice, SlidingSet.mem_toSet_iff, buildSeq, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hst, _⟩
        apply hc_ne
        funext r
        by_cases hr : ∃ i, e₀.1 i = r
        · rcases hr with ⟨i, rfl⟩
          simp [c.2 i, c₀]
        · have hmem := (hst r.val (by simp)).2
          have hnr : ¬ ∃ i, e₀.1 i = ⟨r.val, r.isLt⟩ := hr
          simp only [List.getElem_ofFn, hnr, ↓reduceDIte] at hmem
          have hsing : (S.items[r.val]'(hlen₀ ▸ r.isLt)).1.IsSingleton :=
            not_not.mp ((hmem_e₀ r).not.mp hr)
          rw [TimeInterval.toSet_eq_singleton hsing, Set.mem_singleton_iff] at hmem
          simp [c₀, hr, hmem]
      rw [hemp, measure_empty]
  unfold coordMeasure
  rw [tsum_eq_single S.head (fun v₀ hv ↦ tsum_eq_zero_iff.mpr fun vs ↦
    tsum_eq_zero_iff.mpr fun e ↦ tsum_eq_zero_iff.mpr fun c ↦
      hzero v₀ vs e c (Or.inl hv))]
  rw [tsum_eq_single vs₀ (fun vs hvs ↦ tsum_eq_zero_iff.mpr fun e ↦
    tsum_eq_zero_iff.mpr fun c ↦ hzero S.head vs e c (Or.inr (Or.inl hvs)))]
  rw [tsum_eq_single e₀ (fun e he ↦ tsum_eq_zero_iff.mpr fun c ↦
    hzero S.head vs₀ e c (Or.inr (Or.inr ⟨rfl, Or.inl (by simpa using he)⟩)))]
  rw [tsum_eq_single c₀ (fun c hc ↦
    hzero S.head vs₀ e₀ c (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, by
      intro h; exact hc (Subtype.ext (by simpa using h))⟩⟩)))]
  rw [S.size_eq_volume_orderedPolytope]
  have hbound_eq : ∀ i : Fin S.dim,
      (S.nonSingletonBounds[i.val]'(S.dim_eq_length_nonSingletonBounds ▸ i.isLt)) =
        ((S.items[(e₀.1 i).val]'(hlen₀ ▸ (e₀.1 i).isLt)).1.lo,
         (S.items[(e₀.1 i).val]'(hlen₀ ▸ (e₀.1 i).isLt)).1.hi) := by
    intro i
    have hperm : ((nonSingletonFinset S).sort (· ≤ ·)).Perm
        ((List.finRange S.items.length).filter fun r ↦ ¬ (S.items[r]).1.IsSingleton) := by
      refine List.Perm.symm ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
        ((nonSingletonFinset S).sort_nodup (· ≤ ·))).mpr fun r ↦ ?_)
      simp [nonSingletonFinset]
    have hsort : (nonSingletonFinset S).sort (· ≤ ·) =
        (List.finRange S.items.length).filter fun r ↦ ¬ (S.items[r]).1.IsSingleton :=
      hperm.eq_of_pairwise' ((nonSingletonFinset S).pairwise_sort (· ≤ ·))
        (((List.pairwise_lt_finRange S.items.length).imp fun h ↦ le_of_lt h).filter _)
    have hns_list : S.nonSingletonBounds =
        ((nonSingletonFinset S).sort (· ≤ ·)).map
          fun r ↦ ((S.items[r]).1.lo, (S.items[r]).1.hi) := by
      rw [hsort, S.nonSingletonBounds_eq]
      have h3 : S.items = (List.finRange S.items.length).map fun r ↦ S.items[r] :=
        List.ext_getElem (by simp) fun k _ _ ↦ by simp
      conv_lhs => rw [h3, List.map_map, List.filter_map, List.map_map]
      congr 1
    have hget := Finset.orderEmbOfFin_apply (nonSingletonFinset S) (card_nonSingletonFinset S) i
    have hget' : ((nonSingletonFinset S).sort (· ≤ ·))[i.val]'(by
        rw [Finset.length_sort, card_nonSingletonFinset]; exact i.isLt) = nonSingletonIndex S i :=
      hget.symm
    simp_rw [hns_list, List.getElem_map]
    rw [hget']
    rfl
  have hsub_upper : coordSlice S.toSet S.head vs₀ e₀.1 c₀.1 ⊆
      SlidingSet.orderedPolytope S.nonSingletonBounds none := by
    intro x hx
    rw [coordSlice, Set.mem_ofPred_eq, SlidingSet.mem_toSet_iff] at hx
    rcases hx with ⟨_, _, hsteps, hmono⟩
    refine (SlidingSet.mem_orderedPolytope_iff (t := x)).mpr ⟨fun i ↦ ?_, fun i₁ i₂ hle ↦ ?_⟩
    · have hmem := (hsteps (e₀.1 i).val (by simp [buildSeq])).2
      have hex : ∃ j, e₀.1 j = ⟨(e₀.1 i).val, (e₀.1 i).isLt⟩ := ⟨i, rfl⟩
      have hval : ((buildSeq S.head vs₀ e₀.1 c₀.1 x).steps[(e₀.1 i).val]'(by
          simp [buildSeq])).1 = x i := by
        simp only [buildSeq, List.getElem_ofFn, hex, ↓reduceDIte]
        exact congrArg x (e₀.2.injective hex.choose_spec)
      rw [hval] at hmem
      have hcc := TimeInterval.subset_Icc _ hmem
      simpa [hbound_eq i] using hcc
    · have hm := hmono (e₀.1 i₁).val (e₀.1 i₂).val (by simp [buildSeq])
        (by simp [buildSeq]) (e₀.2.monotone hle)
      have hex₁ : ∃ j, e₀.1 j = ⟨(e₀.1 i₁).val, (e₀.1 i₁).isLt⟩ := ⟨i₁, rfl⟩
      have hex₂ : ∃ j, e₀.1 j = ⟨(e₀.1 i₂).val, (e₀.1 i₂).isLt⟩ := ⟨i₂, rfl⟩
      simp only [buildSeq, List.getElem_ofFn, hex₁, hex₂, ↓reduceDIte] at hm
      rw [e₀.2.injective hex₁.choose_spec, e₀.2.injective hex₂.choose_spec] at hm
      exact hm
  have hsub_lower : SlidingSet.orderedPolytope S.nonSingletonBounds none \
      (⋃ i : Fin S.dim, {x | x i = (S.nonSingletonBounds[i]).1} ∪
        {x | x i = (S.nonSingletonBounds[i]).2}) ⊆
      coordSlice S.toSet S.head vs₀ e₀.1 c₀.1 := by
    intro x ⟨hx, hnotbd⟩
    rw [SlidingSet.mem_orderedPolytope_iff] at hx
    change buildSeq S.head vs₀ e₀.1 c₀.1 x ∈ S.toSet
    rw [SlidingSet.mem_toSet_iff]
    have hstrict : ∀ i : Fin S.dim,
        (S.items[(e₀.1 i).val]'(hlen₀ ▸ (e₀.1 i).isLt)).1.lo < x i ∧
        x i < (S.items[(e₀.1 i).val]'(hlen₀ ▸ (e₀.1 i).isLt)).1.hi := by
      intro i
      have hxi := hx.1 i
      have hnb : x i ≠ (S.nonSingletonBounds[i]).1 ∧ x i ≠ (S.nonSingletonBounds[i]).2 := by
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hnotbd
        exact hnotbd i
      change (S.nonSingletonBounds[i.val]'_).1 ≤ x i ∧
        x i ≤ (S.nonSingletonBounds[i.val]'_).2 at hxi
      change x i ≠ (S.nonSingletonBounds[i.val]'_).1 ∧
        x i ≠ (S.nonSingletonBounds[i.val]'_).2 at hnb
      rw [hbound_eq i] at hxi hnb
      exact ⟨lt_of_le_of_ne hxi.1 (Ne.symm hnb.1), lt_of_le_of_ne hxi.2 hnb.2⟩
    have hpw_lo : (S.items.map Prod.fst).Pairwise (fun I J ↦ I.lo ≤ J.lo) :=
      List.isChain_iff_pairwise.mp (S.sliding.imp fun _ _ h ↦ (IsSlidingPair.bounds_le h).1)
    have hpw_hi : (S.items.map Prod.fst).Pairwise (fun I J ↦ I.hi ≤ J.hi) :=
      List.isChain_iff_pairwise.mp (S.sliding.imp fun _ _ h ↦ (IsSlidingPair.bounds_le h).2)
    have hmono_bounds : ∀ (r₁ r₂ : ℕ) (h₁ : r₁ < S.items.length) (h₂ : r₂ < S.items.length),
        r₁ ≤ r₂ →
        (S.items[r₁]'h₁).1.lo ≤ (S.items[r₂]'h₂).1.lo ∧
        (S.items[r₁]'h₁).1.hi ≤ (S.items[r₂]'h₂).1.hi := by
      intro r₁ r₂ h₁ h₂ hle
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact ⟨le_rfl, le_rfl⟩
      · have hlo := (List.pairwise_iff_getElem.mp hpw_lo) r₁ r₂ (by simp [h₁]) (by simp [h₂]) hlt'
        have hhi := (List.pairwise_iff_getElem.mp hpw_hi) r₁ r₂ (by simp [h₁]) (by simp [h₂]) hlt'
        exact ⟨by simpa using hlo, by simpa using hhi⟩
    refine ⟨rfl, by simp [buildSeq, hlen₀], fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ hle ↦ ?_⟩
    · have hr' : r < vs₀.length := by simpa [buildSeq] using hr
      have hr'' : r < S.items.length := hlen₀ ▸ hr'
      refine ⟨by simp [buildSeq, vs₀], ?_⟩
      simp only [buildSeq, List.getElem_ofFn]
      by_cases hex : ∃ i, e₀.1 i = ⟨r, hr'⟩
      · simp only [hex, ↓reduceDIte]
        have hval : (e₀.1 hex.choose).val = r := congrArg Fin.val hex.choose_spec
        exact TimeInterval.Ioo_subset _ (by simpa [hval] using hstrict hex.choose)
      · simp only [hex, ↓reduceDIte, c₀, ↓reduceIte]
        have hsing : (S.items[r]'hr'').1.IsSingleton :=
          not_not.mp ((hmem_e₀ ⟨r, hr'⟩).not.mp hex)
        rw [TimeInterval.toSet_eq_singleton hsing, Set.mem_singleton_iff]
    · have hr₁ : r₁ < vs₀.length := by simpa [buildSeq] using h₁
      have hr₂ : r₂ < vs₀.length := by simpa [buildSeq] using h₂
      have hr₁' : r₁ < S.items.length := hlen₀ ▸ hr₁
      have hr₂' : r₂ < S.items.length := hlen₀ ▸ hr₂
      simp only [buildSeq, List.getElem_ofFn]
      by_cases hex₁ : ∃ i, e₀.1 i = ⟨r₁, hr₁⟩ <;> by_cases hex₂ : ∃ i, e₀.1 i = ⟨r₂, hr₂⟩
      · simp only [hex₁, hex₂, ↓reduceDIte]
        have hle_i : hex₁.choose ≤ hex₂.choose := by
          by_contra hgt; push Not at hgt
          have := e₀.2 hgt
          rw [hex₁.choose_spec, hex₂.choose_spec] at this
          exact not_le_of_gt this hle
        exact hx.2 hle_i
      · simp only [hex₁, hex₂, ↓reduceDIte, c₀, ↓reduceIte]
        have hsing₂ : (S.items[r₂]'hr₂').1.IsSingleton :=
          not_not.mp ((hmem_e₀ ⟨r₂, hr₂⟩).not.mp hex₂)
        have hval₁ : (e₀.1 hex₁.choose).val = r₁ := congrArg Fin.val hex₁.choose_spec
        have hle_hi := (hmono_bounds r₁ r₂ hr₁' hr₂' hle).2
        have hlt_x := (hstrict hex₁.choose).2
        simp only [hval₁] at hlt_x
        have hlo_eq : (S.items[r₂]'hr₂').1.lo = (S.items[r₂]'hr₂').1.hi :=
          (TimeInterval.isSingleton_iff _).mp hsing₂
        rw [hlo_eq]
        exact (le_of_lt hlt_x).trans hle_hi
      · simp only [hex₁, hex₂, ↓reduceDIte, c₀, ↓reduceIte]
        have hval₂ : (e₀.1 hex₂.choose).val = r₂ := congrArg Fin.val hex₂.choose_spec
        have hle_lo := (hmono_bounds r₁ r₂ hr₁' hr₂' hle).1
        have hlt_x := (hstrict hex₂.choose).1
        simp only [hval₂] at hlt_x
        exact hle_lo.trans (le_of_lt hlt_x)
      · simp only [hex₁, hex₂, ↓reduceDIte, c₀, ↓reduceIte]
        exact (hmono_bounds r₁ r₂ hr₁' hr₂' hle).1
  have hbd_zero : MeasureTheory.volume
      (⋃ i : Fin S.dim, {x : Fin S.dim → ℝ | x i = (S.nonSingletonBounds[i]).1} ∪
        {x : Fin S.dim → ℝ | x i = (S.nonSingletonBounds[i]).2}) = 0 :=
    measure_iUnion_null fun i ↦ measure_union_null (volume_coordHyperplane i _)
      (volume_coordHyperplane i _)
  have hle1 : MeasureTheory.volume (coordSlice S.toSet S.head vs₀ e₀.1 c₀.1) ≤
      MeasureTheory.volume (SlidingSet.orderedPolytope S.nonSingletonBounds none) :=
    measure_mono hsub_upper
  have hle2 : MeasureTheory.volume (SlidingSet.orderedPolytope S.nonSingletonBounds none) ≤
      MeasureTheory.volume (coordSlice S.toSet S.head vs₀ e₀.1 c₀.1) := by
    calc MeasureTheory.volume (SlidingSet.orderedPolytope S.nonSingletonBounds none)
        = MeasureTheory.volume (SlidingSet.orderedPolytope S.nonSingletonBounds none \
            (⋃ i : Fin S.dim, {x | x i = (S.nonSingletonBounds[i]).1} ∪
              {x | x i = (S.nonSingletonBounds[i]).2})) :=
          (measure_sdiff_null hbd_zero).symm
      _ ≤ MeasureTheory.volume (coordSlice S.toSet S.head vs₀ e₀.1 c₀.1) :=
          measure_mono hsub_lower
  exact le_antisymm hle1 hle2

/-! ### Canonical volume on finite disjoint unions of sliding sets -/

/-- Canonical dimension of a path set `U`: max `d` with `coordMeasure d U ≠ 0` (`0` if empty). -/
public noncomputable def pathSetDim {V : Type*} (U : Set (TemporalSeq V)) : ℕ :=
  sSup {d : ℕ | coordMeasure d U ≠ 0}

/-- Canonical volume `|U|` of a path set `U` (independent of any sliding-set decomposition). -/
public noncomputable def pathSetVolume {V : Type*} (U : Set (TemporalSeq V)) : Volume :=
  ⟨(coordMeasure (pathSetDim U) U).toReal, pathSetDim U⟩

/-- A path set `U` is a finite disjoint union of sliding sets (Proposition 1 & Definitions 2–4). -/
@[expose]
public def IsFiniteDisjointUnionSliding {V : Type*} (U : Set (TemporalSeq V)) : Prop :=
  ∃ (F : Finset (SlidingSet V)),
    (F : Set (SlidingSet V)).PairwiseDisjoint SlidingSet.toSet ∧
    U = ⋃ S ∈ F, S.toSet

/-- `∅` is a finite disjoint union of sliding sets. -/
public theorem isFiniteDisjointUnionSliding_empty {V : Type*} :
    IsFiniteDisjointUnionSliding (∅ : Set (TemporalSeq V)) :=
  ⟨∅, by simp, by simp⟩

/-- A single sliding set is a finite disjoint union of sliding sets. -/
public theorem isFiniteDisjointUnionSliding_singleton {V : Type*} (S : SlidingSet V) :
    IsFiniteDisjointUnionSliding S.toSet :=
  ⟨{S}, by simp, by simp⟩

/-- `coordMeasure d` of a finite disjoint union of sliding sets equals the sum of their
`coordMeasure d` values. -/
public theorem coordMeasure_biUnion_sliding {V : Type*} (d : ℕ) (F : Finset (SlidingSet V))
    (hdisj : (F : Set (SlidingSet V)).PairwiseDisjoint SlidingSet.toSet) :
    coordMeasure d (⋃ S ∈ F, S.toSet) = ∑ S ∈ F, coordMeasure d S.toSet := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert S F hSF ih =>
    have hdisj' : (F : Set (SlidingSet V)).PairwiseDisjoint SlidingSet.toSet :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert S F))
    have hdj : Disjoint S.toSet (⋃ T ∈ F, T.toSet) := by
      rw [Set.disjoint_iUnion_right]
      intro T; rw [Set.disjoint_iUnion_right]; intro hTF
      exact hdisj (Finset.mem_insert_self S F) (Finset.mem_insert_of_mem hTF)
        (fun h ↦ hSF (h ▸ hTF))
    have hmeas : ∀ v₀ vs (e : Fin d → Fin vs.length) c,
        MeasurableSet (coordSlice (⋃ T ∈ F, T.toSet) v₀ vs e c) := by
      intro v₀ vs e c
      have heq : coordSlice (⋃ T ∈ F, T.toSet) v₀ vs e c =
          ⋃ T ∈ F, coordSlice T.toSet v₀ vs e c := by
        ext x; simp [coordSlice]
      rw [heq]
      exact Finset.measurableSet_biUnion F fun T _ ↦ measurableSet_coordSlice_slidingSet T _ _ _ _
    rw [Finset.set_biUnion_insert, coordMeasure_union hdj hmeas, Finset.sum_insert hSF, ih hdisj']

/-- Canonical volume of `∅` is `(0, 0)`. -/
@[simp]
public theorem pathSetVolume_empty {V : Type*} :
    pathSetVolume (∅ : Set (TemporalSeq V)) = Volume.zero := by
  have hd : pathSetDim (∅ : Set (TemporalSeq V)) = 0 := by simp [pathSetDim]
  ext <;> simp [pathSetVolume, hd]

/-- Key theorem: for ANY finite disjoint union `U = ⋃ S ∈ F, S.toSet` of sliding sets,
`pathSetVolume U = Volume.finsetSum F SlidingSet.volume`. -/
public theorem pathSetVolume_biUnion_sliding {V : Type*} (F : Finset (SlidingSet V))
    (hdisj : (F : Set (SlidingSet V)).PairwiseDisjoint SlidingSet.toSet) :
    pathSetVolume (⋃ S ∈ F, S.toSet) = Volume.finsetSum F SlidingSet.volume := by
  classical
  by_cases hF : F = ∅
  · subst hF; simp
  · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
    let D := (F.image SlidingSet.dim).max' (hne.image SlidingSet.dim)
    have hD_le : ∀ S ∈ F, S.dim ≤ D := fun S hS ↦
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hS)
    have hD_mem : ∃ S ∈ F, S.dim = D := by
      obtain ⟨S, hS, hSD⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image SlidingSet.dim))
      exact ⟨S, hS, hSD⟩
    have hgt : ∀ d, D < d → coordMeasure d (⋃ S ∈ F, S.toSet) = 0 := by
      intro d hd
      rw [coordMeasure_biUnion_sliding d F hdisj]
      refine Finset.sum_eq_zero fun S hS ↦
        coordMeasure_slidingSet_of_gt S (lt_of_le_of_lt (hD_le S hS) hd)
    have hD_val : coordMeasure D (⋃ S ∈ F, S.toSet) =
        ENNReal.ofReal (∑ S ∈ F.filter (fun S ↦ S.dim = D), S.size) := by
      rw [coordMeasure_biUnion_sliding D F hdisj]
      have hsplit : ∑ S ∈ F, coordMeasure D S.toSet =
          ∑ S ∈ F.filter (fun S ↦ S.dim = D), ENNReal.ofReal S.size := by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun S ↦ S.dim = D)]
        have hrest : ∑ S ∈ F.filter (fun S ↦ ¬ S.dim = D), coordMeasure D S.toSet = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          have hS' := Finset.mem_filter.mp hS
          exact coordMeasure_slidingSet_of_gt S (lt_of_le_of_ne (hD_le S hS'.1) hS'.2)
        rw [hrest, add_zero]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSD := (Finset.mem_filter.mp hS).2
        rw [← hSD, coordMeasure_slidingSet_eq_size]
      rw [hsplit, ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ le_of_lt S.size_pos)]
    have hsum_pos : 0 < ∑ S ∈ F.filter (fun S ↦ S.dim = D), S.size := by
      obtain ⟨S₀, hS₀, hS₀D⟩ := hD_mem
      exact Finset.sum_pos (fun S _ ↦ S.size_pos) ⟨S₀, Finset.mem_filter.mpr ⟨hS₀, hS₀D⟩⟩
    have hD_ne : coordMeasure D (⋃ S ∈ F, S.toSet) ≠ 0 := by
      rw [hD_val]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hsum_pos)
    have hdim : pathSetDim (⋃ S ∈ F, S.toSet) = D := by
      unfold pathSetDim
      refine le_antisymm ?_ (le_csSup ⟨D, fun d hd ↦ not_lt.mp fun hlt ↦ hd (hgt d hlt)⟩ hD_ne)
      exact csSup_le ⟨D, hD_ne⟩ fun d hd ↦ not_lt.mp fun hlt ↦ hd (hgt d hlt)
    have hlhs : pathSetVolume (⋃ S ∈ F, S.toSet) =
        ⟨∑ S ∈ F.filter (fun S ↦ S.dim = D), S.size, D⟩ := by
      unfold pathSetVolume
      rw [hdim, hD_val, ENNReal.toReal_ofReal (le_of_lt hsum_pos)]
    rw [hlhs]
    clear hdisj hgt hD_val hD_ne hdim hlhs hsum_pos
    induction F using Finset.induction_on with
    | empty => exact absurd rfl hF
    | insert A G hAG ih =>
      by_cases hG : G = ∅
      · subst hG
        have hDA : A.dim = D := by simp [D]
        rw [show insert A (∅ : Finset (SlidingSet V)) = {A} from rfl, Volume.finsetSum_singleton]
        ext
        · simp [Finset.filter_singleton, hDA, SlidingSet.volume_size]
        · exact hDA.symm
      · have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hG
        let DG := (G.image SlidingSet.dim).max' (hGne.image SlidingSet.dim)
        have hDG_le : ∀ S ∈ G, S.dim ≤ DG := fun S hS ↦
          Finset.le_max' _ _ (Finset.mem_image_of_mem _ hS)
        have hDG_mem : ∃ S ∈ G, S.dim = DG := by
          obtain ⟨S, hS, hSD⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hGne.image SlidingSet.dim))
          exact ⟨S, hS, hSD⟩
        have hih : Volume.finsetSum G SlidingSet.volume =
            ⟨∑ S ∈ G.filter (fun S ↦ S.dim = DG), S.size, DG⟩ :=
          (ih hG hGne hDG_le hDG_mem).symm
        rw [Volume.finsetSum_insert hAG, hih]
        have hD_eq : D = max A.dim DG := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun d hd ↦ ?_
            rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
            rcases Finset.mem_insert.mp hS with rfl | hSG
            · exact le_max_left _ _
            · exact (hDG_le S hSG).trans (le_max_right _ _)
          · refine max_le (hD_le A (Finset.mem_insert_self _ _)) ?_
            obtain ⟨S, hS, hSD⟩ := hDG_mem
            exact hSD ▸ hD_le S (Finset.mem_insert_of_mem hS)
        rcases lt_trichotomy A.dim DG with hlt | heq | hgt'
        · have hDDG : D = DG := by rw [hD_eq, max_eq_right (le_of_lt hlt)]
          rw [Volume.add_of_lt_dim (by simpa using hlt)]
          simp only [Finset.filter_insert, hDDG, ne_of_lt hlt, ↓reduceIte]
        · have hDDG : D = A.dim := by rw [hD_eq, heq, max_self]
          rw [Volume.add_of_eq_dim (by simpa using heq)]
          simp only [Finset.filter_insert, hDDG, ↓reduceIte,
            Finset.sum_insert (fun h ↦ hAG (Finset.mem_filter.mp h).1), SlidingSet.volume_size,
            SlidingSet.volume_dim, heq]
        · have hDA : D = A.dim := by rw [hD_eq, max_eq_left (le_of_lt hgt')]
          have hfiltG : G.filter (fun S ↦ S.dim = A.dim) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro S hS; have := hDG_le S hS; omega
          rw [Volume.add_of_gt_dim (by simpa using hgt')]
          ext <;> simp [Finset.filter_insert, hDA, hfiltG, SlidingSet.volume_size,
            SlidingSet.volume_dim]

/-- Volume of a single sliding set equals `S.volume` (Definition 1). -/
public theorem pathSetVolume_slidingSet {V : Type*} (S : SlidingSet V) :
    pathSetVolume S.toSet = S.volume := by
  have h := pathSetVolume_biUnion_sliding ({S} : Finset (SlidingSet V)) (by simp)
  simpa using h

/-- Every sliding set is nonempty. -/
public theorem SlidingSet.toSet_nonempty {V : Type*} (S : SlidingSet V) : S.toSet.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 := pathSetVolume_slidingSet S
  rw [hemp, pathSetVolume_empty] at h0
  exact ne_of_gt S.size_pos (congrArg Volume.size h0).symm

/-- Every finite disjoint union of sliding sets has a valid volume. -/
public theorem pathSetVolume_valid_of_sliding {V : Type*} {U : Set (TemporalSeq V)}
    (hU : IsFiniteDisjointUnionSliding U) : (pathSetVolume U).Valid := by
  rcases hU with ⟨F, hdisj, rfl⟩
  rw [pathSetVolume_biUnion_sliding F hdisj]
  exact Volume.valid_finsetSum F _ fun S _ ↦ S.volume_valid

/-- Every nonempty finite disjoint union of sliding sets has strictly positive volume size. -/
public theorem pathSetVolume_size_pos_of_nonempty {V : Type*} {U : Set (TemporalSeq V)}
    (hU : IsFiniteDisjointUnionSliding U) (hne : U.Nonempty) : 0 < (pathSetVolume U).size := by
  classical
  rcases hU with ⟨F, hdisj, rfl⟩
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hne
  rw [pathSetVolume_biUnion_sliding F hdisj]
  induction F using Finset.induction_on with
  | empty => simp at hFne
  | insert A G hAG ih =>
    by_cases hG : G = ∅
    · subst hG
      rw [show insert A (∅ : Finset (SlidingSet V)) = {A} from rfl, Volume.finsetSum_singleton]
      exact A.size_pos
    · rw [Volume.finsetSum_insert hAG]
      have hGpos := ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert A G)))
        (by
          obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hG
          obtain ⟨p, hp⟩ := B.toSet_nonempty
          exact ⟨p, Set.mem_biUnion hB hp⟩)
        (Finset.nonempty_iff_ne_empty.mpr hG)
      exact Volume.add_size_pos A.size_pos hGpos

/-! ### Definitions 2, 3, and 4 (`def:plusvol`, `def:timesvol`, `def:divvol`) -/

/-- Definition 2 (`def:plusvol`, line 264): disjoint union of finite unions of sliding sets has
volume `|U₁ ⊔ U₂| = |U₁| ⊞ |U₂|`. -/
public theorem pathSetVolume_union {V : Type*} {U₁ U₂ : Set (TemporalSeq V)}
    (h₁ : IsFiniteDisjointUnionSliding U₁) (h₂ : IsFiniteDisjointUnionSliding U₂)
    (hdisj : Disjoint U₁ U₂) :
    IsFiniteDisjointUnionSliding (U₁ ∪ U₂) ∧
    pathSetVolume (U₁ ∪ U₂) = (pathSetVolume U₁).add (pathSetVolume U₂) := by
  classical
  rcases h₁ with ⟨F₁, hd₁, rfl⟩
  rcases h₂ with ⟨F₂, hd₂, rfl⟩
  have hFdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨p, hp⟩ := S.toSet_nonempty
    exact Set.disjoint_left.mp hdisj (Set.mem_biUnion hS₁ hp) (Set.mem_biUnion hS₂ hp)
  have hd12 : ((F₁ ∪ F₂ : Finset (SlidingSet V)) : Set (SlidingSet V)).PairwiseDisjoint
      SlidingSet.toSet := by
    intro S hS T hT hne
    rcases Finset.mem_union.mp hS with hS₁ | hS₂ <;> rcases Finset.mem_union.mp hT with hT₁ | hT₂
    · exact hd₁ hS₁ hT₁ hne
    · exact Disjoint.mono (Set.subset_biUnion_of_mem hS₁) (Set.subset_biUnion_of_mem hT₂) hdisj
    · exact Disjoint.symm
        (Disjoint.mono (Set.subset_biUnion_of_mem hT₁) (Set.subset_biUnion_of_mem hS₂) hdisj)
    · exact hd₂ hS₂ hT₂ hne
  have hunion : (⋃ S ∈ F₁, S.toSet) ∪ (⋃ S ∈ F₂, S.toSet) = ⋃ S ∈ F₁ ∪ F₂, S.toSet := by
    ext p; simp [or_and_right, exists_or]
  refine ⟨⟨F₁ ∪ F₂, hd12, hunion⟩, ?_⟩
  rw [hunion, pathSetVolume_biUnion_sliding (F₁ ∪ F₂) hd12,
    pathSetVolume_biUnion_sliding F₁ hd₁, pathSetVolume_biUnion_sliding F₂ hd₂,
    Volume.finsetSum_union hFdisj]

/-- Definition 2 (`def:plusvol`, finite extension): finite pairwise-disjoint union of finite unions
of sliding sets has volume equal to `⊞_{i ∈ s} |U i|`. -/
public theorem pathSetVolume_finset_biUnion {V ι : Type*} (s : Finset ι)
    (U : ι → Set (TemporalSeq V))
    (hU : ∀ i ∈ s, IsFiniteDisjointUnionSliding (U i))
    (hdisj : (s : Set ι).PairwiseDisjoint U) :
    IsFiniteDisjointUnionSliding (⋃ i ∈ s, U i) ∧
    pathSetVolume (⋃ i ∈ s, U i) = Volume.finsetSum s (fun i ↦ pathSetVolume (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isFiniteDisjointUnionSliding_empty]
  | insert a s ha ih =>
    have hdisj' : (s : Set ι).PairwiseDisjoint U :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdj : Disjoint (U a) (⋃ i ∈ s, U i) := by
      rw [Set.disjoint_iUnion_right]; intro i
      rw [Set.disjoint_iUnion_right]; intro hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    obtain ⟨hs_sl, hs_vol⟩ := ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)) hdisj'
    obtain ⟨hu_sl, hu_vol⟩ := pathSetVolume_union (hU a (Finset.mem_insert_self a s)) hs_sl hdj
    rw [Finset.set_biUnion_insert, Volume.finsetSum_insert ha, ← hs_vol]
    exact ⟨hu_sl, hu_vol⟩

/-- Helper: if every sequence in a sliding set `S` has all timestamps `≤ t₀`, then every interval
of `S` has `hi ≤ t₀`. -/
public theorem SlidingSet.hi_le_of_forall_time_le {V : Type*} (S : SlidingSet V) (t₀ : ℝ)
    (htime : ∀ p ∈ S.toSet, ∀ (r : ℕ) (hr : r < p.steps.length), (p.steps[r]'hr).1 ≤ t₀) :
    ∀ I ∈ S.items.map Prod.fst, I.hi ≤ t₀ := by
  intro I hI
  rcases List.mem_map.mp hI with ⟨⟨I', w⟩, hmem, rfl⟩
  by_contra hgt; push Not at hgt
  obtain ⟨p, hp⟩ := S.toSet_nonempty
  rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
  have hp' := (S.mem_toSet_iff p).mp hp
  have hplen : p.steps.length = S.items.length := hp'.2.1
  rcases eq_or_lt_of_le I'.lo_le_hi with heq | hlt
  · have hmem_p := (hp'.2.2.1 idx (hplen.symm ▸ hidx)).2
    have hIeq : (S.items[idx]'hidx).1 = I' := by simp [hget]
    rw [hIeq, TimeInterval.toSet_eq_singleton ((TimeInterval.isSingleton_iff _).mpr heq),
      Set.mem_singleton_iff] at hmem_p
    have hle := htime p hp idx (hplen.symm ▸ hidx)
    linarith
  · let y := (max I'.lo t₀ + I'.hi) / 2
    have hy_t0 : t₀ < y := by dsimp [y]; linarith [le_max_right I'.lo t₀, max_lt hlt hgt]
    have hy_hi : y < I'.hi := by dsimp [y]; linarith [max_lt hlt hgt]
    have hhi_pw : (S.items.map Prod.fst).Pairwise (fun A B ↦ A.hi ≤ B.hi) :=
      List.isChain_iff_pairwise.mp (S.sliding.imp fun _ _ h ↦ (IsSlidingPair.bounds_le h).2)
    let p' : TemporalSeq V :=
      ⟨p.head, List.ofFn fun r : Fin p.steps.length ↦
        (if idx ≤ r.val then max (p.steps[r]).1 y else (p.steps[r]).1, (p.steps[r]).2)⟩
    have hp'_mem : p' ∈ S.toSet := by
      rw [S.mem_toSet_iff]
      refine ⟨hp'.1, by simp [p', hplen], fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ hle ↦ ?_⟩
      · have hr' : r < p.steps.length := by simpa [p'] using hr
        have hr_s : r < S.items.length := hplen ▸ hr'
        have hpr := hp'.2.2.1 r hr'
        refine ⟨by simpa [p'] using hpr.1, ?_⟩
        simp only [p', List.getElem_ofFn]
        split_ifs with hge
        · change max (p.steps[r]'hr').1 y ∈ _
          by_cases hmax : y ≤ (p.steps[r]'hr').1
          · rw [max_eq_left hmax]; exact hpr.2
          · push Not at hmax
            rw [max_eq_right (le_of_lt hmax)]
            have hlo_lt : (S.items[r]'hr_s).1.lo < y :=
              lt_of_le_of_lt (TimeInterval.subset_Icc _ hpr.2).1 hmax
            have hhi_le : I'.hi ≤ (S.items[r]'hr_s).1.hi := by
              rcases eq_or_lt_of_le hge with rfl | hlt'
              · simp [hget]
              · have h := (List.pairwise_iff_getElem.mp hhi_pw) idx r
                  (by simp [hidx]) (by simp [hr_s]) hlt'
                simpa [hget] using h
            exact TimeInterval.Ioo_subset _ ⟨hlo_lt, lt_of_lt_of_le hy_hi hhi_le⟩
        · exact hpr.2
      · have hr₁ : r₁ < p.steps.length := by simpa [p'] using h₁
        have hr₂ : r₂ < p.steps.length := by simpa [p'] using h₂
        have hm := hp'.2.2.2 r₁ r₂ hr₁ hr₂ hle
        simp only [p', List.getElem_ofFn]
        split_ifs with g1 g2 g2
        · exact max_le_max_right y hm
        · omega
        · exact hm.trans (le_max_left _ _)
        · exact hm
    have hle := htime p' hp'_mem idx (by simp [p', hplen, hidx])
    simp only [p', List.getElem_ofFn, le_refl, ↓reduceIte] at hle
    exact not_le_of_gt hy_t0 ((le_max_right _ _).trans hle)

/-- Helper: if every sequence in a sliding set `S` has all timestamps `≥ t₀`, then every interval
of `S` has `t₀ ≤ lo`. -/
public theorem SlidingSet.le_lo_of_forall_le_time {V : Type*} (S : SlidingSet V) (t₀ : ℝ)
    (htime : ∀ p ∈ S.toSet, ∀ (r : ℕ) (hr : r < p.steps.length), t₀ ≤ (p.steps[r]'hr).1) :
    ∀ J ∈ S.items.map Prod.fst, t₀ ≤ J.lo := by
  intro J hJ
  rcases List.mem_map.mp hJ with ⟨⟨J', w⟩, hmem, rfl⟩
  by_contra hlt_t0; push Not at hlt_t0
  obtain ⟨p, hp⟩ := S.toSet_nonempty
  rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
  have hp' := (S.mem_toSet_iff p).mp hp
  have hplen : p.steps.length = S.items.length := hp'.2.1
  rcases eq_or_lt_of_le J'.lo_le_hi with heq | hlt
  · have hmem_p := (hp'.2.2.1 idx (hplen.symm ▸ hidx)).2
    have hJeq : (S.items[idx]'hidx).1 = J' := by simp [hget]
    rw [hJeq, TimeInterval.toSet_eq_singleton ((TimeInterval.isSingleton_iff _).mpr heq),
      Set.mem_singleton_iff] at hmem_p
    have hle := htime p hp idx (hplen.symm ▸ hidx)
    linarith
  · let y := (J'.lo + min J'.hi t₀) / 2
    have hy_t0 : y < t₀ := by dsimp [y]; linarith [min_le_right J'.hi t₀, lt_min hlt hlt_t0]
    have hy_lo : J'.lo < y := by dsimp [y]; linarith [lt_min hlt hlt_t0]
    have hlo_pw : (S.items.map Prod.fst).Pairwise (fun A B ↦ A.lo ≤ B.lo) :=
      List.isChain_iff_pairwise.mp (S.sliding.imp fun _ _ h ↦ (IsSlidingPair.bounds_le h).1)
    let p' : TemporalSeq V :=
      ⟨p.head, List.ofFn fun r : Fin p.steps.length ↦
        (if r.val ≤ idx then min (p.steps[r]).1 y else (p.steps[r]).1, (p.steps[r]).2)⟩
    have hp'_mem : p' ∈ S.toSet := by
      rw [S.mem_toSet_iff]
      refine ⟨hp'.1, by simp [p', hplen], fun r hr ↦ ?_, fun r₁ r₂ h₁ h₂ hle ↦ ?_⟩
      · have hr' : r < p.steps.length := by simpa [p'] using hr
        have hr_s : r < S.items.length := hplen ▸ hr'
        have hpr := hp'.2.2.1 r hr'
        refine ⟨by simpa [p'] using hpr.1, ?_⟩
        simp only [p', List.getElem_ofFn]
        split_ifs with hle_idx
        · change min (p.steps[r]'hr').1 y ∈ _
          by_cases hmin : (p.steps[r]'hr').1 ≤ y
          · rw [min_eq_left hmin]; exact hpr.2
          · push Not at hmin
            rw [min_eq_right (le_of_lt hmin)]
            have hhi_gt : y < (S.items[r]'hr_s).1.hi :=
              lt_of_lt_of_le hmin (TimeInterval.subset_Icc _ hpr.2).2
            have hlo_le : (S.items[r]'hr_s).1.lo ≤ J'.lo := by
              rcases eq_or_lt_of_le hle_idx with rfl | hlt'
              · simp [hget]
              · have h := (List.pairwise_iff_getElem.mp hlo_pw) r idx
                  (by simp [hr_s]) (by simp [hidx]) hlt'
                simpa [hget] using h
            exact TimeInterval.Ioo_subset _ ⟨lt_of_le_of_lt hlo_le hy_lo, hhi_gt⟩
        · exact hpr.2
      · have hr₁ : r₁ < p.steps.length := by simpa [p'] using h₁
        have hr₂ : r₂ < p.steps.length := by simpa [p'] using h₂
        have hm := hp'.2.2.2 r₁ r₂ hr₁ hr₂ hle
        simp only [p', List.getElem_ofFn]
        split_ifs with g1 g2 g2
        · exact min_le_min_right y hm
        · exact (min_le_left _ _).trans hm
        · omega
        · exact hm
    have hle := htime p' hp'_mem idx (by simp [p', hplen, hidx])
    simp only [p', List.getElem_ofFn, le_refl, ↓reduceIte] at hle
    exact not_le_of_gt hy_t0 (hle.trans (min_le_right _ _))

/-- Definition 3 (`def:timesvol`, line 269): concatenation of two finite disjoint unions of sliding
sets (of fixed prefix length `k₁`, ending/starting at `v`, separated at time `t₀`) is a finite
disjoint union of sliding sets with volume `|U₁ · U₂| = |U₁| ⊠ |U₂|`. -/
public theorem pathSetVolume_concat {V : Type*} {U₁ U₂ : Set (TemporalSeq V)}
    (h₁ : IsFiniteDisjointUnionSliding U₁) (h₂ : IsFiniteDisjointUnionSliding U₂)
    (k₁ : ℕ) (v : V) (t₀ : ℝ)
    (hlen₁ : ∀ p ∈ U₁, p.steps.length = k₁)
    (hlast₁ : ∀ p ∈ U₁, p.last = v)
    (hhead₂ : ∀ q ∈ U₂, q.head = v)
    (htime₁ : ∀ p ∈ U₁, ∀ (r : ℕ) (hr : r < p.steps.length), (p.steps[r]'hr).1 ≤ t₀)
    (htime₂ : ∀ q ∈ U₂, ∀ (r : ℕ) (hr : r < q.steps.length), t₀ ≤ (q.steps[r]'hr).1) :
    IsFiniteDisjointUnionSliding (pathConcat U₁ U₂) ∧
    pathSetVolume (pathConcat U₁ U₂) = (pathSetVolume U₁).mul (pathSetVolume U₂) := by
  classical
  rcases h₁ with ⟨F₁, hd₁, rfl⟩
  rcases h₂ with ⟨F₂, hd₂, rfl⟩
  have hS₁_hi : ∀ S₁ ∈ F₁, ∀ I ∈ S₁.items.map Prod.fst, I.hi ≤ t₀ := fun S₁ hS₁ ↦
    S₁.hi_le_of_forall_time_le t₀ fun p hp ↦ htime₁ p (Set.mem_biUnion hS₁ hp)
  have hS₂_lo : ∀ S₂ ∈ F₂, ∀ J ∈ S₂.items.map Prod.fst, t₀ ≤ J.lo := fun S₂ hS₂ ↦
    S₂.le_lo_of_forall_le_time t₀ fun q hq ↦ htime₂ q (Set.mem_biUnion hS₂ hq)
  have hS_match : ∀ S₁ ∈ F₁, ∀ S₂ ∈ F₂, S₁.last = S₂.head := by
    intro S₁ hS₁ S₂ hS₂
    obtain ⟨p, hp⟩ := S₁.toSet_nonempty
    obtain ⟨q, hq⟩ := S₂.toSet_nonempty
    have h1 : S₁.last = v := (S₁.last_eq_of_mem hp).symm.trans (hlast₁ p (Set.mem_biUnion hS₁ hp))
    have h2 : S₂.head = v := ((S₂.mem_toSet_iff q).mp hq).1.symm.trans
      (hhead₂ q (Set.mem_biUnion hS₂ hq))
    exact h1.trans h2.symm
  have hS₁_len : ∀ S₁ ∈ F₁, S₁.items.length = k₁ := by
    intro S₁ hS₁
    obtain ⟨p, hp⟩ := S₁.toSet_nonempty
    exact ((S₁.mem_toSet_iff p).mp hp).2.1.symm.trans (hlen₁ p (Set.mem_biUnion hS₁ hp))
  let pairSet : Finset (F₁ × F₂) := Finset.univ
  let mkSlide (x : F₁ × F₂) : SlidingSet V :=
    x.1.1.concat x.2.1 (fun I hI J hJ ↦ (hS₁_hi x.1.1 x.1.2 I hI).trans (hS₂_lo x.2.1 x.2.2 J hJ))
  have hmk_spec : ∀ x : F₁ × F₂,
      (mkSlide x).toSet = pathConcat x.1.1.toSet x.2.1.toSet ∧
      (mkSlide x).volume = x.1.1.volume.mul x.2.1.volume := fun x ↦
    SlidingSet.volume_concat x.1.1 x.2.1 (hS_match x.1.1 x.1.2 x.2.1 x.2.2) _
  have hmk_disj : (pairSet : Set (F₁ × F₂)).PairwiseDisjoint (fun x ↦ (mkSlide x).toSet) := by
    intro x _ y _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro r hrx hry
    dsimp only at hrx hry
    rw [(hmk_spec x).1, mem_pathConcat_iff] at hrx
    rw [(hmk_spec y).1, mem_pathConcat_iff] at hry
    rcases hrx with ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩
    rcases hry with ⟨p₂, hp₂, q₂, hq₂, _, heq⟩
    have hlp : p₁.steps.length = p₂.steps.length :=
      (((x.1.1.mem_toSet_iff p₁).mp hp₁).2.1.trans (hS₁_len x.1.1 x.1.2)).trans
        (((y.1.1.mem_toSet_iff p₂).mp hp₂).2.1.trans (hS₁_len y.1.1 y.1.2)).symm
    have hsteps_eq : p₁.steps ++ q₁.steps = p₂.steps ++ q₂.steps := by
      have := congrArg TemporalSeq.steps heq; simpa using this
    have ⟨hp_steps, hq_steps⟩ := List.append_inj hsteps_eq hlp
    have hp_eq : p₁ = p₂ :=
      TemporalSeq.ext (by have := congrArg TemporalSeq.head heq; simpa using this) hp_steps
    have hq_eq : q₁ = q₂ := TemporalSeq.ext
      ((hhead₂ q₁ (Set.mem_biUnion x.2.2 hq₁)).trans (hhead₂ q₂ (Set.mem_biUnion y.2.2 hq₂)).symm)
      hq_steps
    have hx1 : x.1 = y.1 := by
      apply Subtype.ext
      by_contra h1
      exact Set.disjoint_left.mp (hd₁ x.1.2 y.1.2 h1) hp₁ (hp_eq ▸ hp₂)
    have hx2 : x.2 = y.2 := by
      apply Subtype.ext
      by_contra h2
      exact Set.disjoint_left.mp (hd₂ x.2.2 y.2.2 h2) hq₁ (hq_eq ▸ hq₂)
    exact hne (Prod.ext hx1 hx2)
  have hunion : pathConcat (⋃ S₁ ∈ F₁, S₁.toSet) (⋃ S₂ ∈ F₂, S₂.toSet) =
      ⋃ x ∈ pairSet, (mkSlide x).toSet := by
    ext r
    simp only [mem_pathConcat_iff, Set.mem_iUnion, pairSet, Finset.mem_univ, exists_prop,
      true_and]
    constructor
    · rintro ⟨p, ⟨S₁, hS₁, hp⟩, q, ⟨S₂, hS₂, hq⟩, hlink, rfl⟩
      refine ⟨(⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩), ?_⟩
      rw [(hmk_spec (⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩)).1, mem_pathConcat_iff]
      exact ⟨p, hp, q, hq, hlink, rfl⟩
    · rintro ⟨⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩, hr⟩
      rw [(hmk_spec (⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩)).1, mem_pathConcat_iff] at hr
      rcases hr with ⟨p, hp, q, hq, hlink, rfl⟩
      exact ⟨p, ⟨S₁, hS₁, hp⟩, q, ⟨S₂, hS₂, hq⟩, hlink, rfl⟩
  have ⟨hres_sl, hres_vol⟩ := pathSetVolume_finset_biUnion pairSet (fun x ↦ (mkSlide x).toSet)
    (fun x _ ↦ isFiniteDisjointUnionSliding_singleton (mkSlide x)) hmk_disj
  refine ⟨hunion ▸ hres_sl, ?_⟩
  rw [hunion, hres_vol, pathSetVolume_biUnion_sliding F₁ hd₁, pathSetVolume_biUnion_sliding F₂ hd₂]
  have hstep1 : Volume.finsetSum pairSet (fun x ↦ pathSetVolume (mkSlide x).toSet) =
      Volume.finsetSum (F₁.attach ×ˢ F₂.attach) (fun x ↦ x.1.1.volume.mul x.2.1.volume) := by
    refine Volume.finsetSum_congr (by ext ⟨a, b⟩; simp [pairSet]) fun x _ ↦ ?_
    rw [pathSetVolume_slidingSet, (hmk_spec x).2]
  rw [hstep1, Volume.finsetSum_product]
  have hinner : ∀ a : F₁, Volume.finsetSum F₂.attach (fun b ↦ a.1.volume.mul b.1.volume) =
      a.1.volume.mul (Volume.finsetSum F₂ SlidingSet.volume) := by
    intro a
    rw [← Volume.mul_finsetSum a.1.volume F₂.attach (fun b ↦ b.1.volume) a.1.volume_valid
      (fun b _ ↦ b.1.volume_valid)]
    congr 1
    have hmap : F₂ = F₂.attach.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext S; simp
    conv_rhs => rw [hmap]
    exact (Volume.finsetSum_map F₂.attach ⟨Subtype.val, Subtype.val_injective⟩
      SlidingSet.volume).symm
  rw [Volume.finsetSum_congr rfl fun a _ ↦ hinner a]
  rw [← Volume.finsetSum_mul F₁.attach (fun a ↦ a.1.volume) (Volume.finsetSum F₂ SlidingSet.volume)
    (fun a _ ↦ a.1.volume_valid) (Volume.valid_finsetSum F₂ _ fun S _ ↦ S.volume_valid)]
  congr 1
  have hmap : F₁ = F₁.attach.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext S; simp
  conv_rhs => rw [hmap]
  exact (Volume.finsetSum_map F₁.attach ⟨Subtype.val, Subtype.val_injective⟩
    SlidingSet.volume).symm

/-- Definition 4 (`def:divvol`, line 274): if `U' ⊆ U` are finite disjoint unions of sliding sets,
then `dim(U') ≤ dim(U)`. -/
public theorem pathSetVolume_dim_le_of_subset {V : Type*} {U' U : Set (TemporalSeq V)}
    (hU' : IsFiniteDisjointUnionSliding U') (hU : IsFiniteDisjointUnionSliding U) (hsub : U' ⊆ U) :
    (pathSetVolume U').dim ≤ (pathSetVolume U).dim := by
  classical
  rcases hU with ⟨F, hdisjF, rfl⟩
  by_cases hU'e : U' = ∅
  · subst hU'e; simp
  · rcases hU' with ⟨F', hdisjF', rfl⟩
    have hF'ne : F'.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hU'e
    have hFne : F.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at hsub
      exact hU'e hsub
    have hdim_eq : ∀ (G : Finset (SlidingSet V)),
        (G : Set (SlidingSet V)).PairwiseDisjoint SlidingSet.toSet →
        (hG : G.Nonempty) →
        (pathSetVolume (⋃ S ∈ G, S.toSet)).dim =
          (G.image SlidingSet.dim).max' (hG.image SlidingSet.dim) := by
      intro G hGdisj hG
      let D := (G.image SlidingSet.dim).max' (hG.image SlidingSet.dim)
      have hgtD : ∀ d, D < d → coordMeasure d (⋃ T ∈ G, T.toSet) = 0 := by
        intro d hd; rw [coordMeasure_biUnion_sliding d G hGdisj]
        exact Finset.sum_eq_zero fun T hT ↦ coordMeasure_slidingSet_of_gt T
          (lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hT)) hd)
      have hDne : coordMeasure D (⋃ T ∈ G, T.toSet) ≠ 0 := by
        obtain ⟨T₀, hT₀, hT₀D⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hG.image SlidingSet.dim))
        rw [coordMeasure_biUnion_sliding D G hGdisj]
        intro h0
        have hT0 := Finset.sum_eq_zero_iff.mp h0 T₀ hT₀
        have hT0' : T₀.dim = D := hT₀D
        rw [← hT0', coordMeasure_slidingSet_eq_size] at hT0
        exact ne_of_gt (ENNReal.ofReal_pos.mpr T₀.size_pos) hT0
      unfold pathSetVolume pathSetDim
      exact le_antisymm
        (csSup_le ⟨D, hDne⟩ fun d hd ↦ not_lt.mp fun hlt ↦ hd (hgtD d hlt))
        (le_csSup ⟨D, fun d hd ↦ not_lt.mp fun hlt ↦ hd (hgtD d hlt)⟩ hDne)
    rw [hdim_eq F' hdisjF' hF'ne, hdim_eq F hdisjF hFne]
    by_contra hgt; push Not at hgt
    let D' := (F'.image SlidingSet.dim).max' (hF'ne.image SlidingSet.dim)
    have hzero : coordMeasure D' (⋃ S ∈ F, S.toSet) = 0 := by
      rw [coordMeasure_biUnion_sliding D' F hdisjF]
      refine Finset.sum_eq_zero fun S hS ↦ coordMeasure_slidingSet_of_gt S
        (lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hS)) hgt)
    have hpos : coordMeasure D' (⋃ S ∈ F', S.toSet) ≠ 0 := by
      obtain ⟨S₀, hS₀, hS₀D⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hF'ne.image SlidingSet.dim))
      rw [coordMeasure_biUnion_sliding D' F' hdisjF']
      intro h0
      have hT0 := Finset.sum_eq_zero_iff.mp h0 S₀ hS₀
      have hS0' : S₀.dim = D' := hS₀D
      rw [← hS0', coordMeasure_slidingSet_eq_size] at hT0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr S₀.size_pos) hT0
    exact hpos (le_antisymm (le_trans (coordMeasure_mono hsub) hzero.le) bot_le)

/-- Definition 4 (`def:divvol`, line 274) — sharp repair for volume difference
`|U \ U'| = |U| ⊟ |U'|` when `U' ⊆ U`, `U \ U'` is a finite disjoint union of sliding sets, and
`|U'| ≠ |U|`. -/
public theorem pathSetVolume_sdiff_of_ne {V : Type*} {U' U : Set (TemporalSeq V)}
    (hU' : IsFiniteDisjointUnionSliding U') (hDiff : IsFiniteDisjointUnionSliding (U \ U'))
    (hsub : U' ⊆ U) (hne : pathSetVolume U' ≠ pathSetVolume U) :
    pathSetVolume (U \ U') = (pathSetVolume U).sub (pathSetVolume U') := by
  have hunion : U' ∪ (U \ U') = U := Set.union_sdiff_cancel hsub
  have hdj : Disjoint U' (U \ U') := disjoint_sdiff_self_right
  have hadd := (pathSetVolume_union hU' hDiff hdj).2
  rw [hunion] at hadd
  rcases lt_trichotomy (pathSetVolume U').dim (pathSetVolume (U \ U')).dim with hlt | heq | hgt
  · have hU_eq : pathSetVolume U = pathSetVolume (U \ U') := by
      rw [hadd, Volume.add_of_lt_dim hlt]
    rw [hU_eq, Volume.sub_eq_add, Volume.add_of_gt_dim (by simpa using hlt)]
  · have hU_eq : pathSetVolume U =
        ⟨(pathSetVolume U').size + (pathSetVolume (U \ U')).size,
          (pathSetVolume (U \ U')).dim⟩ := by
      rw [hadd, Volume.add_of_eq_dim heq, heq]
    rw [hU_eq, Volume.sub_eq_add, Volume.add_of_eq_dim (by simpa using heq.symm)]
    ext <;> simp
  · have hU_eq : pathSetVolume U = pathSetVolume U' := by
      rw [hadd, Volume.add_of_gt_dim hgt]
    exact absurd hU_eq.symm hne

/-- Counterexample to the unrestricted volume-difference formula `|S \ S'| = (s, d) ⊟ (s', d')`
in Definition 4 (`def:divvol`, `main.tex:272-275`) when `|S'| = |S|`: taking
`S₁ = (0, [0, 1], 1)` of volume `(1, 1)` and `S₂ = (0, {2}, 1)` of volume `(1, 0)`,
`S = S₁ ⊔ S₂` and `S' = S₁` satisfy `S' ⊆ S`, `|S| = |S'| = (1, 1)`, yet
`|S \ S'| = |S₂| = (1, 0) ≠ (0, 1) = (1, 1) ⊟ (1, 1)`. -/
public theorem volume_sdiff_eq_vol_counterexample :
    ∃ (S S' : Set (TemporalSeq (Fin 2))),
      IsFiniteDisjointUnionSliding S ∧
      IsFiniteDisjointUnionSliding S' ∧
      IsFiniteDisjointUnionSliding (S \ S') ∧
      S' ⊆ S ∧
      pathSetVolume (S \ S') ≠ (pathSetVolume S).sub (pathSetVolume S') := by
  let S₁ : SlidingSet (Fin 2) :=
    ⟨0, [(TimeInterval.icc 0 1 zero_le_one, 1)], by simp⟩
  let S₂ : SlidingSet (Fin 2) :=
    ⟨0, [(TimeInterval.singleton 2, 1)], by simp⟩
  have hdj : Disjoint S₁.toSet S₂.toSet := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hp₁' := (S₁.mem_toSet_iff p).mp hp₁
    have hp₂' := (S₂.mem_toSet_iff p).mp hp₂
    have h1 := (hp₁'.2.2.1 0 (by simp [hp₁'.2.1, S₁])).2
    have h2 := (hp₂'.2.2.1 0 (by simp [hp₂'.2.1, S₂])).2
    simp only [S₁, List.getElem_cons_zero, TimeInterval.toSet_icc, Set.mem_Icc] at h1
    simp only [S₂, List.getElem_cons_zero, TimeInterval.toSet_singleton,
      Set.mem_singleton_iff] at h2
    linarith
  have hdiff : (S₁.toSet ∪ S₂.toSet) \ S₁.toSet = S₂.toSet := by
    rw [Set.union_sdiff_left, Disjoint.sdiff_eq_left hdj.symm]
  refine ⟨S₁.toSet ∪ S₂.toSet, S₁.toSet,
    (pathSetVolume_union (isFiniteDisjointUnionSliding_singleton S₁)
      (isFiniteDisjointUnionSliding_singleton S₂) hdj).1,
    isFiniteDisjointUnionSliding_singleton S₁,
    by rw [hdiff]; exact isFiniteDisjointUnionSliding_singleton S₂,
    Set.subset_union_left, ?_⟩
  rw [hdiff, (pathSetVolume_union (isFiniteDisjointUnionSliding_singleton S₁)
    (isFiniteDisjointUnionSliding_singleton S₂) hdj).2,
    pathSetVolume_slidingSet S₁, pathSetVolume_slidingSet S₂]
  have hdim₁ : S₁.dim = 1 := by
    rw [S₁.dim_eq_length_nonSingletonBounds, S₁.nonSingletonBounds_eq]
    have hns : ¬ (TimeInterval.icc 0 1 zero_le_one).IsSingleton :=
      TimeInterval.not_isSingleton_icc zero_lt_one
    simp [S₁, hns]
  have hdim₂ : S₂.dim = 0 := by
    rw [S₂.dim_eq_length_nonSingletonBounds, S₂.nonSingletonBounds_eq]
    have hs : (TimeInterval.singleton 2).IsSingleton := TimeInterval.isSingleton_singleton 2
    simp [S₂, hs]
  intro heq
  have hd := congrArg Volume.dim heq
  have hlt : S₂.volume.dim < S₁.volume.dim := by simp [hdim₁, hdim₂]
  rw [Volume.add_of_gt_dim hlt, Volume.sub_eq_add, Volume.add_of_eq_dim (by rfl)] at hd
  simp [hdim₁, hdim₂] at hd

end Papers.arxiv_2102_06543
