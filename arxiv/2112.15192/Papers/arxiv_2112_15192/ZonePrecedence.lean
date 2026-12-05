module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15192.ZoneOrder
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
import Mathlib.Data.List.Destutter

/-!
# Zone Precedence Graphs and Reference-Route Constraint Extraction

Formalizes Section 4.5 of William Cook, Stephan Held, and Keld
Helsgaun, *Constrained Local Search for Last-Mile Routing* (`arXiv:2112.15192`), in Lean with
standard axioms:

1. **Zone-transition digraph and condensation component path**:
   - Zone-transition digraph `zoneTransitionDigraph` on customer zones of a tour `T`, placing a
     directed arc `(a, b)` whenever `compressedZones zoneOf T` visits `a` immediately before `b`.
   - Component path via SCC condensation (`zoneComponentPath`), forming a duplicate-free simple
     directed path (`Digraph.IsDirectedPath`) in `(zoneTransitionDigraph zoneOf T).condensation`
     ordered strictly by `<` (`zoneComponentPath_pairwise_lt`) and covering all visited zones of `T`
     (`zoneComponentPath_isDirectedPath`, `zoneComponentPath_covers_visited`).
2. **Reference-route selection, pruned component paths, and precedence constraints**:
   - Quality-weighted overlap reference-route scoring (`routeQualityMultiplier` with High `2`,
     Medium `3 / 2`, Low `1`; `referenceOverlapScore`, `IsSelectedReferenceRoute`).
   - Pruned component path (`pruneComponentPath`) deleting components disjoint from the target route
     `R` and bridging consecutive surviving segments in `TransGen`, direct precedence constraints
     (`componentPathPrecedencePairs`), transitive-closure precedence constraints
     (`transitivePrecedencePairs`), zero-penalty feasibility equivalence between direct and
     transitive precedence (`forall_componentPathPrecedence_iff_forall_transitivePrecedence`), and
     `zonePrecedencePenalty` charging per violated `visit(a) < visit(b)` pair.
3. **Constructive walkthrough of the benchmark tour**:
   - Exact verification on `a → b → c → a → d → e → f → e` with target zones `{a, b, e, g}`,
     proving the SCCs `{a, b, c}`, `{d}`, `{f, e}`, component path `{a, b, c} → {d} → {f, e}`,
     pruned path `{a, b, c} → {f, e}`, and extracted precedence constraints `(a, e)` and `(b, e)`
     with no order between `a, b` and no constraints on `g`
     (`exampleRefTour_componentPath_and_precedence`).

## Main declarations

- `Papers.arxiv_2112_15192.zoneTransitionDigraph`,
  `Papers.arxiv_2112_15192.zoneComponentPath`,
  `Papers.arxiv_2112_15192.zoneComponentPath_covers_visited`,
  `Papers.arxiv_2112_15192.zoneComponentPath_pairwise_lt`,
  `Papers.arxiv_2112_15192.zoneComponentPath_isDirectedPath`
- `Papers.arxiv_2112_15192.RouteQuality`,
  `Papers.arxiv_2112_15192.routeQualityMultiplier`,
  `Papers.arxiv_2112_15192.referenceOverlapScore`,
  `Papers.arxiv_2112_15192.IsSelectedReferenceRoute`
- `Papers.arxiv_2112_15192.pruneComponentPath`,
  `Papers.arxiv_2112_15192.componentPathPrecedencePairs`,
  `Papers.arxiv_2112_15192.transitivePrecedencePairs`,
  `Papers.arxiv_2112_15192.SatisfiesPrecedenceConstraint`,
  `Papers.arxiv_2112_15192.forall_componentPathPrecedence_iff_forall_transitivePrecedence`,
  `Papers.arxiv_2112_15192.zonePrecedencePenalty`
- `Papers.arxiv_2112_15192.exampleRefTour_componentPath_and_precedence`

## Source correspondence

- `jpt.tex`:  (lines 577–624).

## Formalization Notes

None.
-/

@[expose] public section

open Relation

namespace Papers.arxiv_2112_15192

/-! ### Zone Precedence Constraints from Training Data -/

section ZonePrecedence

/-- Zone-transition directed graph of a tour `T`: has a directed arc `(a, b)` iff zone `a`
immediately precedes zone `b` in `compressedZones zoneOf T`. -/
def zoneTransitionDigraph {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    Digraph Z where
  Adj a b := ∃ (i : ℕ) (hi : i + 1 < (compressedZones zoneOf T).length),
    (compressedZones zoneOf T)[i] = a ∧ (compressedZones zoneOf T)[i + 1] = b

lemma zoneTransitionDigraph_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) :
    (zoneTransitionDigraph zoneOf T).Adj a b =
      ∃ (i : ℕ) (hi : i + 1 < (compressedZones zoneOf T).length),
        (compressedZones zoneOf T)[i] = a ∧ (compressedZones zoneOf T)[i + 1] = b := rfl

@[simp, grind =]
theorem zoneTransitionDigraph_adj {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) :
    (zoneTransitionDigraph zoneOf T).Adj a b ↔
      ∃ (i : ℕ) (hi : i + 1 < (compressedZones zoneOf T).length),
        (compressedZones zoneOf T)[i] = a ∧ (compressedZones zoneOf T)[i + 1] = b := Iff.rfl

instance decidableZoneTransitionDigraphAdj {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : DecidableRel (zoneTransitionDigraph zoneOf T).Adj := fun a b ↦
  decidable_of_iff
    ((a, b) ∈ (compressedZones zoneOf T).zip (compressedZones zoneOf T).tail) (by
      rw [List.mem_iff_getElem]
      refine ⟨fun ⟨i, hi, hget⟩ ↦ ?_, fun ⟨i, hi, h1, h2⟩ ↦ ?_⟩
      · simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
        refine ⟨i, by omega, ?_, ?_⟩ <;>
          [have := congrArg Prod.fst hget; have := congrArg Prod.snd hget] <;>
          simpa [List.getElem_zip, List.getElem_tail] using this
      · refine ⟨i, ?_, ?_⟩
        · simp only [List.length_zip, List.length_tail, lt_min_iff]; omega
        · simp [List.getElem_zip, List.getElem_tail, h1, h2])

theorem zoneTransitionDigraph_isLoopless {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : (zoneTransitionDigraph zoneOf T).IsLoopless := by
  rintro a ⟨i, hi, h1, h2⟩
  have hch := List.isChain_iff_getElem.mp (isChain_ne_compressedZones zoneOf T) i hi
  exact hch (h1.trans h2.symm)

theorem reflTransGen_zoneTransitionDigraph_of_le {N Z : Type*} [DecidableEq Z]
    (zoneOf : N → Z) (T : List N) {i j : ℕ} (hij : i ≤ j)
    (hj : j < (compressedZones zoneOf T).length) :
    ReflTransGen (zoneTransitionDigraph zoneOf T).Adj
      (compressedZones zoneOf T)[i] (compressedZones zoneOf T)[j] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact .refl
  | succ m ih =>
    exact (ih (by omega) (by omega)).tail ⟨i + m, hj, rfl, rfl⟩

/-- Consecutive SCCs along `(compressedZones zoneOf T).map toSCC` are comparable (`≤`). -/
theorem toSCC_zoneTransitionDigraph_mono {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) {i j : ℕ} (hij : i ≤ j) (hj : j < (compressedZones zoneOf T).length) :
    (zoneTransitionDigraph zoneOf T).toSCC (compressedZones zoneOf T)[i] ≤
      (zoneTransitionDigraph zoneOf T).toSCC (compressedZones zoneOf T)[j] :=
  Digraph.toSCC_le_iff.mpr (reflTransGen_zoneTransitionDigraph_of_le zoneOf T hij hj)

private lemma mem_compressedZones_of_toSCC_eq {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) {u v : Z} (_hu : u ∈ compressedZones zoneOf T)
    (huv : (zoneTransitionDigraph zoneOf T).toSCC u = (zoneTransitionDigraph zoneOf T).toSCC v)
    (hne : u ≠ v) : v ∈ compressedZones zoneOf T := by
  have htr : TransGen (zoneTransitionDigraph zoneOf T).Adj u v :=
    (reflTransGen_iff_eq_or_transGen.mp (Digraph.toSCC_eq_iff.mp huv).1).resolve_left hne.symm
  obtain ⟨w, _, i, hi, _, hwv⟩ := TransGen.tail'_iff.mp htr
  exact hwv ▸ List.getElem_mem hi

/-- **Component path** of a tour `T`: the destuttered list of SCCs of `zoneTransitionDigraph`
traversed along `compressedZones zoneOf T`. -/
noncomputable def zoneComponentPath {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : List (zoneTransitionDigraph zoneOf T).SCC := by
  classical
  exact ((compressedZones zoneOf T).map (zoneTransitionDigraph zoneOf T).toSCC).destutter (· ≠ ·)

lemma zoneComponentPath_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    zoneComponentPath zoneOf T = by
      classical
      exact ((compressedZones zoneOf T).map (zoneTransitionDigraph zoneOf T).toSCC).destutter
        (· ≠ ·) :=
  rfl

@[simp, grind =]
theorem zoneComponentPath_nil {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) :
    zoneComponentPath zoneOf ([] : List N) = [] := by
  classical simp [zoneComponentPath_def]

private lemma destutter_ne_cons_same_loc {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (x :: x :: xs).destutter (· ≠ ·) = (x :: xs).destutter (· ≠ ·) := by simp [List.destutter_cons']

private lemma destutter_ne_cons_ne_loc {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (xs : List α) : (x :: y :: xs).destutter (· ≠ ·) = x :: (y :: xs).destutter (· ≠ ·) := by
  simp [List.destutter_cons', hxy]

private lemma mem_destutter_ne_list {α : Type*} [DecidableEq α] {x : α} {l : List α} :
    x ∈ l.destutter (· ≠ ·) ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      by_cases hab : a = b
      · subst hab; rw [destutter_ne_cons_same_loc, ih]; simp
      · rw [destutter_ne_cons_ne_loc hab]; simp [ih]

@[simp, grind =]
theorem mem_zoneComponentPath_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z} {T : List N}
    {C : (zoneTransitionDigraph zoneOf T).SCC} :
    C ∈ zoneComponentPath zoneOf T ↔
      ∃ z ∈ T.map zoneOf, (zoneTransitionDigraph zoneOf T).toSCC z = C := by
  classical
  rw [zoneComponentPath_def, mem_destutter_ne_list, List.mem_map]
  simp only [mem_compressedZones_iff]

/-- Every visited zone `z ∈ T.map zoneOf` belongs to a component in `zoneComponentPath zoneOf T`. -/
theorem zoneComponentPath_covers_visited {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) {z : Z} (hz : z ∈ T.map zoneOf) :
    (zoneTransitionDigraph zoneOf T).toSCC z ∈ zoneComponentPath zoneOf T :=
  mem_zoneComponentPath_iff.mpr ⟨z, hz, rfl⟩

/-- `zoneComponentPath` is strictly increasing in the condensation reachability order `<`. -/
theorem zoneComponentPath_pairwise_lt {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : (zoneComponentPath zoneOf T).Pairwise (· < ·) := by
  classical
  have hmono : ((compressedZones zoneOf T).map (zoneTransitionDigraph zoneOf T).toSCC).Pairwise
      (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    exact toSCC_zoneTransitionDigraph_mono zoneOf T hij.le hj
  have hsub : (zoneComponentPath zoneOf T).Sublist
      ((compressedZones zoneOf T).map (zoneTransitionDigraph zoneOf T).toSCC) := by
    rw [zoneComponentPath_def]; exact List.destutter_sublist _ _
  have hle : (zoneComponentPath zoneOf T).Pairwise (· ≤ ·) := hmono.sublist hsub
  have hch : (zoneComponentPath zoneOf T).IsChain (· ≠ ·) := by
    rw [zoneComponentPath_def]; exact List.isChain_destutter _ _
  clear hmono hsub
  generalize zoneComponentPath zoneOf T = p at hle hch ⊢
  induction p with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      obtain ⟨hab, htail_ch⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨ha_le, htail_le⟩ := List.pairwise_cons.mp hle
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ih htail_le htail_ch⟩
      have hax : a ≤ x := ha_le x hx
      have hbx : b ≤ x := (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl)
        (fun h ↦ ((List.pairwise_cons.mp htail_le).1 x h))
      have hab_lt : a < b := lt_of_le_of_ne (ha_le b (List.mem_cons_self ..)) hab
      exact lt_of_lt_of_le hab_lt hbx

/-- `zoneComponentPath` is duplicate-free (`Nodup`). -/
theorem zoneComponentPath_nodup {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    (zoneComponentPath zoneOf T).Nodup :=
  (zoneComponentPath_pairwise_lt zoneOf T).nodup

private lemma destutter_ne_head_eq {α : Type*} [DecidableEq α] (y : α) (l : List α) :
    ∃ tl : List α, (y :: l).destutter (· ≠ ·) = y :: tl := by
  induction l generalizing y with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    by_cases hay : y = a
    · subst hay; rw [destutter_ne_cons_same_loc]; exact ih y
    · rw [destutter_ne_cons_ne_loc hay]; exact ⟨_, rfl⟩

/-- Every consecutive pair `(C₁, C₂)` in `zoneComponentPath` is an arc in
`(zoneTransitionDigraph zoneOf T).condensation`. -/
theorem zoneComponentPath_isChain_condensation {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) :
    (zoneComponentPath zoneOf T).IsChain (zoneTransitionDigraph zoneOf T).condensation.Adj := by
  classical
  let D := zoneTransitionDigraph zoneOf T
  have haux : ∀ (cs : List Z), cs.IsChain D.Adj →
      ((cs.map D.toSCC).destutter (· ≠ ·)).IsChain D.condensation.Adj := by
    intro cs hch
    induction cs with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hxy : D.Adj x y := (List.isChain_cons_cons.mp hch).1
        have htail_adj := (List.isChain_cons_cons.mp hch).2
        by_cases hEq : D.toSCC x = D.toSCC y
        · simp only [List.map_cons, hEq]
          rw [destutter_ne_cons_same_loc]
          exact ih htail_adj
        · simp only [List.map_cons]
          rw [destutter_ne_cons_ne_loc hEq]
          obtain ⟨tl, htl⟩ := destutter_ne_head_eq (D.toSCC y) (ys.map D.toSCC)
          rw [htl, List.isChain_cons_cons]
          refine ⟨⟨hEq, x, y, rfl, rfl, hxy⟩, ?_⟩
          rw [← htl]
          exact ih htail_adj
  rw [zoneComponentPath_def]
  apply haux (compressedZones zoneOf T)
  rw [List.isChain_iff_getElem]
  intro i hi
  exact ⟨i, hi, rfl, rfl⟩

/-- For any nonempty tour `T`, `zoneComponentPath zoneOf T` is a simple directed path in
`(zoneTransitionDigraph zoneOf T).condensation`. -/
theorem zoneComponentPath_isDirectedPath {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T : List N} (hT : T ≠ []) :
    (zoneTransitionDigraph zoneOf T).condensation.IsDirectedPath (zoneComponentPath zoneOf T) := by
  refine ⟨?_, zoneComponentPath_nodup zoneOf T, zoneComponentPath_isChain_condensation zoneOf T⟩
  intro hnil
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil T hT
  have hmem := zoneComponentPath_covers_visited zoneOf T (List.mem_map_of_mem hz)
  rw [hnil] at hmem
  cases hmem

/-- Component precedence characterization: along `zoneComponentPath`, `C₁` strictly precedes `C₂`
iff `C₁ < C₂` in the condensation reachability order. -/
theorem idxOf_lt_zoneComponentPath_iff {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) {C₁ C₂ : (zoneTransitionDigraph zoneOf T).SCC}
    [BEq (zoneTransitionDigraph zoneOf T).SCC] [LawfulBEq (zoneTransitionDigraph zoneOf T).SCC]
    (h₁ : C₁ ∈ zoneComponentPath zoneOf T) (h₂ : C₂ ∈ zoneComponentPath zoneOf T) :
    (zoneComponentPath zoneOf T).idxOf C₁ < (zoneComponentPath zoneOf T).idxOf C₂ ↔ C₁ < C₂ := by
  have hp := zoneComponentPath_pairwise_lt zoneOf T
  have hlt1 := List.idxOf_lt_length_of_mem h₁
  have hlt2 := List.idxOf_lt_length_of_mem h₂
  refine ⟨fun hidx ↦ ?_, fun hlt ↦ ?_⟩
  · simpa [List.getElem_idxOf hlt1, List.getElem_idxOf hlt2] using
      List.pairwise_iff_getElem.mp hp _ _ hlt1 hlt2 hidx
  · by_contra hle
    rcases (by omega : (zoneComponentPath zoneOf T).idxOf C₂ =
        (zoneComponentPath zoneOf T).idxOf C₁ ∨
      (zoneComponentPath zoneOf T).idxOf C₂ < (zoneComponentPath zoneOf T).idxOf C₁) with hEq | hrev
    · have hC : C₂ = C₁ := by
        have := congrArg (fun k ↦ (zoneComponentPath zoneOf T)[k]?) hEq
        simpa [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] using this
      subst hC; exact lt_irrefl _ hlt
    · have hrev_lt : C₂ < C₁ := by
        simpa [List.getElem_idxOf hlt1, List.getElem_idxOf hlt2] using
          List.pairwise_iff_getElem.mp hp _ _ hlt2 hlt1 hrev
      exact lt_asymm hlt hrev_lt

/-- **Pruned component path** for target route zones `R_zones : Finset Z` relative to reference
tour `Q`: filters `zoneComponentPath zoneOf Q` to those SCCs containing at least one zone in
`R_zones`. -/
noncomputable def pruneComponentPath {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (Q : List N)
    (R_zones : Finset Z) : List (zoneTransitionDigraph zoneOf Q).SCC :=
  (zoneComponentPath zoneOf Q).filter fun C ↦ by
    classical exact decide (∃ z ∈ R_zones, (zoneTransitionDigraph zoneOf Q).toSCC z = C)

lemma pruneComponentPath_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (Q : List N)
    (R_zones : Finset Z) :
    pruneComponentPath zoneOf Q R_zones =
      (zoneComponentPath zoneOf Q).filter (fun C ↦ by
        classical exact decide (∃ z ∈ R_zones, (zoneTransitionDigraph zoneOf Q).toSCC z = C)) :=
  rfl

theorem mem_pruneComponentPath_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z} {Q : List N}
    {R_zones : Finset Z} {C : (zoneTransitionDigraph zoneOf Q).SCC} :
    C ∈ pruneComponentPath zoneOf Q R_zones ↔
      C ∈ zoneComponentPath zoneOf Q ∧
        ∃ z ∈ R_zones, (zoneTransitionDigraph zoneOf Q).toSCC z = C := by
  classical simp [pruneComponentPath_def]

theorem pruneComponentPath_nodup {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (Q : List N)
    (R_zones : Finset Z) : (pruneComponentPath zoneOf Q R_zones).Nodup :=
  (zoneComponentPath_nodup zoneOf Q).sublist (List.filter_sublist)

theorem pruneComponentPath_pairwise_lt {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (Q : List N) (R_zones : Finset Z) : (pruneComponentPath zoneOf Q R_zones).Pairwise (· < ·) :=
  (zoneComponentPath_pairwise_lt zoneOf Q).sublist (List.filter_sublist)

/-- Bridging property: every consecutive pair `(A, B)` in `pruneComponentPath zoneOf Q R_zones`
lies in the transitive closure `TransGen` of `(zoneTransitionDigraph zoneOf Q).condensation.Adj`. -/
theorem pruneComponentPath_isChain_transGen_condensation {N Z : Type*} [DecidableEq Z]
    (zoneOf : N → Z) (Q : List N) (R_zones : Finset Z) :
    (pruneComponentPath zoneOf Q R_zones).IsChain
      (TransGen (zoneTransitionDigraph zoneOf Q).condensation.Adj) := by
  have hp := pruneComponentPath_pairwise_lt zoneOf Q R_zones
  rw [List.isChain_iff_getElem]
  intro i hi
  exact Digraph.transGen_condensation_iff_lt.mpr
    (List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) hi (by omega))

/-- Quality rating assigned to a training route (`High`, `Medium`, or `Low`). -/
inductive RouteQuality
  | high
  | medium
  | low
  deriving DecidableEq, Repr

/-- Quality multiplier (`2` for High, `3 / 2` for Medium, `1` for Low). -/
noncomputable def routeQualityMultiplier : RouteQuality → ℝ
  | .high => 2
  | .medium => 3 / 2
  | .low => 1

lemma routeQualityMultiplier_def (q : RouteQuality) :
    routeQualityMultiplier q = match q with | .high => 2 | .medium => 3 / 2 | .low => 1 := by
  cases q <;> rfl

@[simp, grind =] theorem routeQualityMultiplier_high : routeQualityMultiplier .high = 2 := rfl
@[simp, grind =] theorem routeQualityMultiplier_medium :
    routeQualityMultiplier .medium = 3 / 2 := rfl
@[simp, grind =] theorem routeQualityMultiplier_low : routeQualityMultiplier .low = 1 := rfl

theorem routeQualityMultiplier_pos (q : RouteQuality) : 0 < routeQualityMultiplier q := by
  cases q <;> norm_num

/-- Reference-route similarity score: quality multiplier times the number of customer zones shared
with the target route `R_zones`. -/
noncomputable def referenceOverlapScore {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (R_zones : Finset Z) (q : RouteQuality) (Q : List N) : ℝ :=
  routeQualityMultiplier q * (((Q.map zoneOf).toFinset ∩ R_zones).card : ℝ)

lemma referenceOverlapScore_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (R_zones : Finset Z) (q : RouteQuality) (Q : List N) :
    referenceOverlapScore zoneOf R_zones q Q =
      routeQualityMultiplier q * (((Q.map zoneOf).toFinset ∩ R_zones).card : ℝ) := rfl

theorem referenceOverlapScore_nonneg {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (R_zones : Finset Z) (q : RouteQuality) (Q : List N) :
    0 ≤ referenceOverlapScore zoneOf R_zones q Q := by
  rw [referenceOverlapScore_def]
  exact mul_nonneg (routeQualityMultiplier_pos q).le (Nat.cast_nonneg _)

/-- Predicate specifying a valid single reference route selected from eligible same-depot training
routes (excluding `R` itself) maximizing `referenceOverlapScore`. -/
def IsSelectedReferenceRoute {RId N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (R_id : RId) (R_zones : Finset Z) (depotOf : RId → ℕ)
    (qualOf : RId → RouteQuality) (tourOf : RId → List N)
    (trainIds : Finset RId) (Q_id : RId) : Prop :=
  Q_id ∈ trainIds ∧ Q_id ≠ R_id ∧ depotOf Q_id = depotOf R_id ∧
    ∀ Q' ∈ trainIds, Q' ≠ R_id → depotOf Q' = depotOf R_id →
      referenceOverlapScore zoneOf R_zones (qualOf Q') (tourOf Q') ≤
        referenceOverlapScore zoneOf R_zones (qualOf Q_id) (tourOf Q_id)

/-- Direct precedence pairs extracted from consecutive components `(A, B)` in the pruned component
path `pruneComponentPath zoneOf Q R_zones`: `(a, b)` for `a, b ∈ R_zones ∩ Q_zones` with
`toSCC a = A` and `toSCC b = B`. -/
def componentPathPrecedencePairs {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (Q : List N)
    (R_zones : Finset Z) (a b : Z) : Prop :=
  a ∈ R_zones ∧ b ∈ R_zones ∧ a ∈ Q.map zoneOf ∧ b ∈ Q.map zoneOf ∧
    ∃ (i : ℕ) (hi : i + 1 < (pruneComponentPath zoneOf Q R_zones).length),
      (zoneTransitionDigraph zoneOf Q).toSCC a = (pruneComponentPath zoneOf Q R_zones)[i] ∧
      (zoneTransitionDigraph zoneOf Q).toSCC b = (pruneComponentPath zoneOf Q R_zones)[i + 1]

lemma componentPathPrecedencePairs_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (Q : List N) (R_zones : Finset Z) (a b : Z) :
    componentPathPrecedencePairs zoneOf Q R_zones a b =
      (a ∈ R_zones ∧ b ∈ R_zones ∧ a ∈ Q.map zoneOf ∧ b ∈ Q.map zoneOf ∧
        ∃ (i : ℕ) (hi : i + 1 < (pruneComponentPath zoneOf Q R_zones).length),
          (zoneTransitionDigraph zoneOf Q).toSCC a = (pruneComponentPath zoneOf Q R_zones)[i] ∧
          (zoneTransitionDigraph zoneOf Q).toSCC b =
            (pruneComponentPath zoneOf Q R_zones)[i + 1]) := rfl

/-- Transitive-closure precedence pairs extracted from the pruned component path: `(a, b)` with
`a, b ∈ R_zones ∩ Q_zones` and `toSCC a < toSCC b` (equivalently appearing strictly earlier in
`pruneComponentPath`). -/
def transitivePrecedencePairs {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (Q : List N)
    (R_zones : Finset Z) (a b : Z) : Prop :=
  a ∈ R_zones ∧ b ∈ R_zones ∧ a ∈ Q.map zoneOf ∧ b ∈ Q.map zoneOf ∧
    ∃ (i j : ℕ) (_ : i < j) (hj : j < (pruneComponentPath zoneOf Q R_zones).length),
      (zoneTransitionDigraph zoneOf Q).toSCC a = (pruneComponentPath zoneOf Q R_zones)[i] ∧
      (zoneTransitionDigraph zoneOf Q).toSCC b = (pruneComponentPath zoneOf Q R_zones)[j]

lemma transitivePrecedencePairs_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (Q : List N) (R_zones : Finset Z) (a b : Z) :
    transitivePrecedencePairs zoneOf Q R_zones a b =
      (a ∈ R_zones ∧ b ∈ R_zones ∧ a ∈ Q.map zoneOf ∧ b ∈ Q.map zoneOf ∧
        ∃ (i j : ℕ) (_ : i < j) (hj : j < (pruneComponentPath zoneOf Q R_zones).length),
          (zoneTransitionDigraph zoneOf Q).toSCC a = (pruneComponentPath zoneOf Q R_zones)[i] ∧
          (zoneTransitionDigraph zoneOf Q).toSCC b =
            (pruneComponentPath zoneOf Q R_zones)[j]) := rfl

theorem componentPathPrecedencePairs.transitive {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {Q : List N} {R_zones : Finset Z} {a b : Z}
    (h : componentPathPrecedencePairs zoneOf Q R_zones a b) :
    transitivePrecedencePairs zoneOf Q R_zones a b := by
  rcases h with ⟨haR, hbR, haQ, hbQ, i, hi, h1, h2⟩
  exact ⟨haR, hbR, haQ, hbQ, i, i + 1, Nat.lt_succ_self i, hi, h1, h2⟩

/-- Exact reachability equivalence for `transitivePrecedencePairs`: holds iff `a, b ∈ R_zones ∩ Q`
and `toSCC a < toSCC b`. -/
theorem transitivePrecedencePairs_iff_toSCC_lt {N Z : Type*} [DecidableEq Z]
    (zoneOf : N → Z) (Q : List N) (R_zones : Finset Z) (a b : Z) :
    transitivePrecedencePairs zoneOf Q R_zones a b ↔
      a ∈ R_zones ∧ b ∈ R_zones ∧ a ∈ Q.map zoneOf ∧ b ∈ Q.map zoneOf ∧
        (zoneTransitionDigraph zoneOf Q).toSCC a < (zoneTransitionDigraph zoneOf Q).toSCC b := by
  refine ⟨fun ⟨haR, hbR, haQ, hbQ, i, j, hij, hj, h1, h2⟩ ↦ ?_,
    fun ⟨haR, hbR, haQ, hbQ, hlt⟩ ↦ ?_⟩
  · refine ⟨haR, hbR, haQ, hbQ, ?_⟩
    rw [h1, h2]
    exact List.pairwise_iff_getElem.mp (pruneComponentPath_pairwise_lt zoneOf Q R_zones)
      i j (by omega) hj hij
  · have haP : (zoneTransitionDigraph zoneOf Q).toSCC a ∈ pruneComponentPath zoneOf Q R_zones :=
      mem_pruneComponentPath_iff.mpr ⟨zoneComponentPath_covers_visited zoneOf Q haQ, a, haR, rfl⟩
    have hbP : (zoneTransitionDigraph zoneOf Q).toSCC b ∈ pruneComponentPath zoneOf Q R_zones :=
      mem_pruneComponentPath_iff.mpr ⟨zoneComponentPath_covers_visited zoneOf Q hbQ, b, hbR, rfl⟩
    obtain ⟨i, hi, ha_eq⟩ := List.getElem_of_mem haP
    obtain ⟨j, hj, hb_eq⟩ := List.getElem_of_mem hbP
    have hij : i < j := by
      by_contra hle
      rcases (by omega : j = i ∨ j < i) with rfl | hji
      · rw [← ha_eq, ← hb_eq] at hlt; exact lt_irrefl _ hlt
      · have hgt : (pruneComponentPath zoneOf Q R_zones)[j] <
            (pruneComponentPath zoneOf Q R_zones)[i] :=
          List.pairwise_iff_getElem.mp (pruneComponentPath_pairwise_lt zoneOf Q R_zones) j i
            (by omega) hi hji
        rw [hb_eq, ha_eq] at hgt; exact lt_asymm hlt hgt
    exact ⟨haR, hbR, haQ, hbQ, i, j, hij, hj, ha_eq.symm, hb_eq.symm⟩

/-- Transitive closure property of `transitivePrecedencePairs`. -/
theorem transitivePrecedencePairs.trans {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {Q : List N} {R_zones : Finset Z} {a b c : Z}
    (hab : transitivePrecedencePairs zoneOf Q R_zones a b)
    (hbc : transitivePrecedencePairs zoneOf Q R_zones b c) :
    transitivePrecedencePairs zoneOf Q R_zones a c := by
  rw [transitivePrecedencePairs_iff_toSCC_lt] at hab hbc ⊢
  exact ⟨hab.1, hbc.2.1, hab.2.2.1, hbc.2.2.2.1, hab.2.2.2.2.trans hbc.2.2.2.2⟩

/-- Precedence constraint on customer zones `(a, b)`: `visit(a) < visit(b)` in tour `T`. -/
def SatisfiesPrecedenceConstraint {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) : Prop := zoneVisit zoneOf T a < zoneVisit zoneOf T b

lemma satisfiesPrecedenceConstraint_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (a b : Z) :
    SatisfiesPrecedenceConstraint zoneOf T a b = (zoneVisit zoneOf T a < zoneVisit zoneOf T b) :=
  rfl

@[simp, grind =]
lemma satisfiesPrecedenceConstraint_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} {a b : Z} :
    SatisfiesPrecedenceConstraint zoneOf T a b ↔ zoneVisit zoneOf T a < zoneVisit zoneOf T b :=
  Iff.rfl

instance decidableSatisfiesPrecedenceConstraint {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (a b : Z) : Decidable (SatisfiesPrecedenceConstraint zoneOf T a b) :=
  inferInstanceAs (Decidable (zoneVisit zoneOf T a < zoneVisit zoneOf T b))

theorem SatisfiesPathConstraint.satisfiesPrecedenceConstraint {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} {a b : Z} (h : SatisfiesPathConstraint zoneOf T a b) :
    SatisfiesPrecedenceConstraint zoneOf T a b := by
  rw [satisfiesPathConstraint_iff_add_one] at h
  rw [satisfiesPrecedenceConstraint_iff]; omega

/-- Single-pass zone-precedence penalty charging `ρ_prec` per violated precedence pair `(a, b)`. -/
def zonePrecedencePenalty {N Z : Type*} [DecidableEq Z] (ρ_prec : ℝ) (precList : List (Z × Z))
    (zoneOf : N → Z) (T : List N) : ℝ :=
  ρ_prec *
    ((precList.countP (fun p ↦ !decide (SatisfiesPrecedenceConstraint zoneOf T p.1 p.2)) : ℕ) : ℝ)

lemma zonePrecedencePenalty_def {N Z : Type*} [DecidableEq Z] (ρ_prec : ℝ)
    (precList : List (Z × Z)) (zoneOf : N → Z) (T : List N) :
    zonePrecedencePenalty ρ_prec precList zoneOf T =
      ρ_prec *
        ((precList.countP
          (fun p ↦ !decide (SatisfiesPrecedenceConstraint zoneOf T p.1 p.2)) : ℕ) : ℝ) := rfl

theorem zonePrecedencePenalty_nonneg {N Z : Type*} [DecidableEq Z] {ρ_prec : ℝ}
    (hρ : 0 ≤ ρ_prec) (precList : List (Z × Z)) (zoneOf : N → Z) (T : List N) :
    0 ≤ zonePrecedencePenalty ρ_prec precList zoneOf T := by
  rw [zonePrecedencePenalty_def]; positivity

theorem zonePrecedencePenalty_eq_zero_iff {N Z : Type*} [DecidableEq Z] {ρ_prec : ℝ}
    (hρ : 0 < ρ_prec) (precList : List (Z × Z)) (zoneOf : N → Z) (T : List N) :
    zonePrecedencePenalty ρ_prec precList zoneOf T = 0 ↔
      ∀ p ∈ precList, SatisfiesPrecedenceConstraint zoneOf T p.1 p.2 := by
  rw [zonePrecedencePenalty_def, mul_eq_zero, or_iff_right hρ.ne', Nat.cast_eq_zero]
  simp [List.countP_eq_zero]

theorem mem_map_zoneOf_of_mem_zoneComponentPath {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {Q : List N} {C : (zoneTransitionDigraph zoneOf Q).SCC}
    (hC : C ∈ zoneComponentPath zoneOf Q) {z : Z}
    (hz : (zoneTransitionDigraph zoneOf Q).toSCC z = C) : z ∈ Q.map zoneOf := by
  obtain ⟨w, hw, hwC⟩ := mem_zoneComponentPath_iff.mp hC
  by_cases hwz : w = z
  · exact hwz ▸ hw
  · exact mem_compressedZones_iff.mp (mem_compressedZones_of_toSCC_eq zoneOf Q
      (mem_compressedZones_iff.mpr hw) (hwC.trans hz.symm) hwz)

/-- Zero-penalty feasibility equivalence: a tour `T` satisfies all direct precedence constraints
from consecutive arcs of `pruneComponentPath zoneOf Q R_zones` iff it satisfies all precedence
constraints from the transitive closure of the pruned component path. -/
theorem forall_componentPathPrecedence_iff_forall_transitivePrecedence
    {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (Q : List N) (R_zones : Finset Z)
    (T : List N) :
    (∀ a b, componentPathPrecedencePairs zoneOf Q R_zones a b →
      SatisfiesPrecedenceConstraint zoneOf T a b) ↔
    (∀ a b, transitivePrecedencePairs zoneOf Q R_zones a b →
      SatisfiesPrecedenceConstraint zoneOf T a b) := by
  refine ⟨fun hdir a b htr ↦ ?_, fun htrans a b hcp ↦ htrans a b hcp.transitive⟩
  rcases htr with ⟨haR, hbR, haQ, hbQ, i, j, hij, hj, ha_eq, hb_eq⟩
  have hchain : ∀ (d : ℕ) {c : Z}, 1 ≤ d → c ∈ R_zones → c ∈ Q.map zoneOf →
      (hcj : i + d < (pruneComponentPath zoneOf Q R_zones).length) →
      (zoneTransitionDigraph zoneOf Q).toSCC c = (pruneComponentPath zoneOf Q R_zones)[i + d] →
      SatisfiesPrecedenceConstraint zoneOf T a c := by
    intro d
    induction d with
    | zero => intro _ hd; omega
    | succ m ih =>
      intro c _ hcR hcQ hcj hc_eq
      rcases m with _ | m
      · exact hdir a c ⟨haR, hcR, haQ, hcQ, i, hcj, ha_eq, hc_eq⟩
      · set P := pruneComponentPath zoneOf Q R_zones
        have hk : i + (m + 1) < P.length := by omega
        obtain ⟨hcomp, z, hzR, hz_eq⟩ := mem_pruneComponentPath_iff.mp (List.getElem_mem hk)
        have hzQ : z ∈ Q.map zoneOf := mem_map_zoneOf_of_mem_zoneComponentPath hcomp hz_eq
        have haz := ih (by omega) hzR hzQ hk hz_eq
        have hzc := hdir z c ⟨hzR, hcR, hzQ, hcQ, i + (m + 1), hcj, hz_eq, hc_eq⟩
        exact satisfiesPrecedenceConstraint_iff.mpr
          ((satisfiesPrecedenceConstraint_iff.mp haz).trans
            (satisfiesPrecedenceConstraint_iff.mp hzc))
  have hij_eq : i + (j - i) = j := by omega
  exact hchain (j - i) (by omega) hbR hbQ (by simpa [hij_eq] using hj)
    (by simpa [hij_eq] using hb_eq)

/-- Concrete verification of the paper's zone-precedence example:
reference route `Q = [0, 1, 2, 0, 3, 4, 5, 4]` (representing `a → b → c → a → d → e → f → e`)
with target zones `R = {0, 1, 4, 6}` (`{a, b, e, g}`) yields component path
`{0, 1, 2} → {3} → {4, 5}`, pruned path `{0, 1, 2} → {4, 5}`, precedence constraints
`(0, 4)` (`a < e`) and `(1, 4)` (`b < e`), and no precedence order between `0` and `1` or on `6`. -/
theorem exampleRefTour_componentPath_and_precedence :
    let Q : List (Fin 7) := [0, 1, 2, 0, 3, 4, 5, 4]
    let R : Finset (Fin 7) := {0, 1, 4, 6}
    let D := zoneTransitionDigraph id Q
    D.toSCC 0 = D.toSCC 1 ∧ D.toSCC 1 = D.toSCC 2 ∧ D.toSCC 4 = D.toSCC 5 ∧
    D.toSCC 0 ≠ D.toSCC 3 ∧ D.toSCC 3 ≠ D.toSCC 4 ∧ D.toSCC 0 ≠ D.toSCC 4 ∧
    zoneComponentPath id Q = [D.toSCC 0, D.toSCC 3, D.toSCC 4] ∧
    pruneComponentPath id Q R = [D.toSCC 0, D.toSCC 4] ∧
    componentPathPrecedencePairs id Q R 0 4 ∧ componentPathPrecedencePairs id Q R 1 4 ∧
    ¬ componentPathPrecedencePairs id Q R 0 1 ∧ ¬ componentPathPrecedencePairs id Q R 1 0 ∧
    ¬ transitivePrecedencePairs id Q R 0 1 ∧ ¬ transitivePrecedencePairs id Q R 1 0 ∧
    ¬ transitivePrecedencePairs id Q R 0 6 ∧ ¬ transitivePrecedencePairs id Q R 6 4 := by
  intro Q R D
  have h01 : D.Adj 0 1 := ⟨0, by decide, rfl, rfl⟩
  have h12 : D.Adj 1 2 := ⟨1, by decide, rfl, rfl⟩
  have h20 : D.Adj 2 0 := ⟨2, by decide, rfl, rfl⟩
  have h45 : D.Adj 4 5 := ⟨5, by decide, rfl, rfl⟩
  have h54 : D.Adj 5 4 := ⟨6, by decide, rfl, rfl⟩
  have hs01 : D.toSCC 0 = D.toSCC 1 :=
    Digraph.toSCC_eq_iff.mpr ⟨.single h01, (ReflTransGen.single h12).tail h20⟩
  have hs12 : D.toSCC 1 = D.toSCC 2 :=
    Digraph.toSCC_eq_iff.mpr ⟨.single h12, (ReflTransGen.single h20).tail h01⟩
  have hs02 : D.toSCC 0 = D.toSCC 2 := hs01.trans hs12
  have hs45 : D.toSCC 4 = D.toSCC 5 := Digraph.toSCC_eq_iff.mpr ⟨.single h45, .single h54⟩
  have hq : compressedZones id Q = ([0, 1, 2, 0, 3, 4, 5, 4] : List (Fin 7)) := by
    simp [Q, compressedZones_def]
  have hadj_mem : ∀ {u v : Fin 7}, D.Adj u v →
      (u, v) ∈ ([(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 4)] :
        List (Fin 7 × Fin 7)) := by
    rintro u v ⟨i, hi, hu, hv⟩
    have hzip : ((compressedZones id Q).zip (compressedZones id Q).tail) =
        [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 4)] := by simp [hq]
    have hmem : ((compressedZones id Q)[i], (compressedZones id Q)[i + 1]) ∈
        (compressedZones id Q).zip (compressedZones id Q).tail :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hq] at hi ⊢; omega, by simp [List.getElem_zip]⟩
    simpa [hzip, hu, hv] using hmem
  have hrank : ∀ u v : Fin 7, D.Adj u v →
      (if u.1 < 3 then 2 else if u.1 = 3 then 1 else 0) ≥
        (if v.1 < 3 then 2 else if v.1 = 3 then 1 else 0) := by
    intro u v huv; have hm := hadj_mem huv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> decide
  have hreach_ge : ∀ {u v : Fin 7}, ReflTransGen D.Adj u v →
      (if v.1 < 3 then 2 else if v.1 = 3 then 1 else 0) ≤
        (if u.1 < 3 then 2 else if u.1 = 3 then 1 else 0) := by
    intro u v huv; induction huv with
    | refl => exact le_rfl
    | tail _ hxy ih => exact (hrank _ _ hxy).trans ih
  have hne03 : D.toSCC 0 ≠ D.toSCC 3 := fun h ↦ by
    have := hreach_ge (Digraph.toSCC_eq_iff.mp h).2; norm_num at this
  have hne34 : D.toSCC 3 ≠ D.toSCC 4 := fun h ↦ by
    have := hreach_ge (Digraph.toSCC_eq_iff.mp h).2; norm_num at this
  have hne04 : D.toSCC 0 ≠ D.toSCC 4 := fun h ↦ by
    have := hreach_ge (Digraph.toSCC_eq_iff.mp h).2; norm_num at this
  have hcomp : zoneComponentPath id Q = [D.toSCC 0, D.toSCC 3, D.toSCC 4] := by
    classical
    rw [zoneComponentPath_def, hq]; simp only [List.map_cons, List.map_nil]
    rw [← hs01, ← hs02, ← hs45, destutter_ne_cons_same_loc, destutter_ne_cons_same_loc,
      destutter_ne_cons_same_loc, destutter_ne_cons_ne_loc hne03, destutter_ne_cons_ne_loc hne34,
      destutter_ne_cons_same_loc, destutter_ne_cons_same_loc, List.destutter_singleton]
  have hnot3 : ¬ ∃ z ∈ R, D.toSCC z = D.toSCC 3 := by
    rintro ⟨z, hz, hzEq⟩
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hne03 hzEq
    · exact hne03 (hs01.trans hzEq)
    · exact hne34 hzEq.symm
    · cases (Digraph.toSCC_eq_iff.mp hzEq).2 with
      | tail _ h => have hm := hadj_mem h; simp at hm
  have hprune : pruneComponentPath id Q R = [D.toSCC 0, D.toSCC 4] := by
    classical
    rw [pruneComponentPath_def, hcomp]; simp only [List.filter_cons, List.filter_nil]
    have h0R : ∃ z ∈ R, (zoneTransitionDigraph id Q).toSCC z = D.toSCC 0 := ⟨0, by simp [R], rfl⟩
    have h4R : ∃ z ∈ R, (zoneTransitionDigraph id Q).toSCC z = D.toSCC 4 := ⟨4, by simp [R], rfl⟩
    simp [h0R, h4R, show ¬ ∃ z ∈ R, (zoneTransitionDigraph id Q).toSCC z = D.toSCC 3 from hnot3]
  refine ⟨hs01, hs12, hs45, hne03, hne34, hne04, hcomp, hprune, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [R], by simp [R], by decide, by decide, 0, by simp [hprune],
      by simp [D, hprune], by simp [D, hprune]⟩
  · exact ⟨by simp [R], by simp [R], by decide, by decide, 0, by simp [hprune],
      by simp [D, hprune, hs01], by simp [D, hprune]⟩
  · rintro ⟨_, _, _, _, i, hi, _, h2⟩
    have hi0 : i = 0 := by simp [hprune] at hi; omega
    subst hi0; exact hne04 (hs01.trans (by simpa [D, hprune] using h2))
  · rintro ⟨_, _, _, _, i, hi, _, h2⟩
    have hi0 : i = 0 := by simp [hprune] at hi; omega
    subst hi0; exact hne04 (by simpa [D, hprune] using h2)
  · rw [transitivePrecedencePairs_iff_toSCC_lt]; rintro ⟨_, _, _, _, hlt⟩
    rw [hs01] at hlt; exact lt_irrefl _ hlt
  · rw [transitivePrecedencePairs_iff_toSCC_lt]; rintro ⟨_, _, _, _, hlt⟩
    rw [hs01] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨_, _, _, h6Q, _⟩; simp [Q] at h6Q
  · rintro ⟨_, _, h6Q, _, _⟩; simp [Q] at h6Q

end ZonePrecedence

end Papers.arxiv_2112_15192
