module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterArcBridge
public import Papers.arxiv_2101_03061.PerimeterStructure

/-!
# Dynamic-Programming Algorithm for Minimum-Perimeter Inscribed Polygons

Formalizes the remaining results of Subsection 3.1 (``, lines
311–346) of Ködmön and Lángi (*Extremal convex polygons inscribed in a given convex polygon*,
`arXiv:2101.03061`):

1. **Dynamic-programming recurrence and attainment for $\Pi_{i, i+k}$** (lines 322–335):
   explicit $O(n^3)$ recursive table `perimDP o C k i` computing `minArcLength C i k` for all
   `1 ≤ k ≤ n`, together with attainment of `minArcLength C i k` by an admissible boundary arc
   and the exact Type `(0)` / Type `(u)` recurrence `minArcLength_recurrence`.
2. **$p_1(C)$, attainment of $p(C)$, and full algorithm correctness** (lines 336–338):
   defines `minUsedPerimeter C` ($p_1(C) = \min_i \Pi_{i, i+n}$) and the all-`N` candidate
   `allUnusedMinLength C`, proves `exists_isMinPerimeterInscribed`, and establishes the exact
   characterization `minInscribedPerimeter_eq_dp_and_allUnused`.
3. **Even-`n` formula** (lines 340–341): proves `minInscribedPerimeter_eq_minUsedPerimeter_of_even`,
   showing $p(C) = p_1(C)$ whenever `Even n` and `5 ≤ n`.
4. **Decision tree for all minimum-perimeter inscribed polygons** (Remark 6,
   ``, lines 344–346): defines `PerimArcDecisionTree n`,
   `optimalPerimArcDecisionTree o C k i`, and `optimalUsedPerimDecisionTree o C`, proving exact
   soundness and completeness for all optimal boundary-arc used-vertex sets and all cyclic
   sequences `s ≠ allUnusedSeq n` realized by minimum-perimeter inscribed polygons.

All results are proved under standard Lean axioms.

## Main declarations

* `perimDP`, `perimDP_eq_minArcLength`, `exists_isBoundaryArc_eq_minArcLength`,
  `minArcLength_recurrence`
* `minUsedPerimeter`, `minUsedPerimeter_eq_perimDP`, `IsAllUnusedMinParam`, `allUnusedMinLength`
* `exists_isMinPerimeterInscribed`, `minInscribedPerimeter_eq_of_isAllUnusedMinParam`,
  `minInscribedPerimeter_eq_minUsedPerimeter_of_not_exists_allUnused`,
  `minInscribedPerimeter_eq_dp_and_allUnused`, `minInscribedPerimeter_eq_perimDP_and_allUnused`
* `minInscribedPerimeter_eq_minUsedPerimeter_of_even`
* `arcUsedVertices`, `usedFinsetOfSeq`, `PerimArcDecisionTree`, `optimalPerimArcDecisionTree`,
  `optimalUsedPerimDecisionTree`, `mem_usedSets_optimalPerimArcDecisionTree`,
  `exists_minPerimeter_cyclicSeq_iff_mem_optimalUsedPerimDecisionTree`

## Source correspondence

* `arxiv_re_revised.tex` (``):
  - lines 322–335: `perimDP`, `perimDP_eq_minArcLength`, `exists_isBoundaryArc_eq_minArcLength`,
    `minArcLength_recurrence`
  - lines 336–338: `minUsedPerimeter`, `allUnusedMinLength`, `exists_isMinPerimeterInscribed`,
    `minInscribedPerimeter_eq_dp_and_allUnused`
  - lines 340–341: `minInscribedPerimeter_eq_minUsedPerimeter_of_even`
  - Remark 6 (``, lines 344–346): `PerimArcDecisionTree`,
    `optimalPerimArcDecisionTree`, `optimalUsedPerimDecisionTree`,
    `mem_usedSets_optimalPerimArcDecisionTree`,
    `exists_minPerimeter_cyclicSeq_iff_mem_optimalUsedPerimDecisionTree`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Dynamic-Programming Recurrence and Attainment for $\Pi_{i, i+k}$ -/

section PerimDPRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

/-- Explicit $O(n^3)$ dynamic-programming table computing $\Pi_{i, i+k}$ (`minArcLength C i k`)
for `1 ≤ k ≤ n` (lines 322–335): base chords for `k = 1, 2`, and the minimum over all Type `(u)`
splits (`1 ≤ u < k`) and the Type `(0)` unfolded length `type0ArcLength o C i k` for `3 ≤ k`. -/
noncomputable def perimDP (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) :
    ℕ → Fin n → ℝ
  | 0, _ => 0
  | 1, i => dist (C i) (C (finRotate n i))
  | 2, i => dist (C i) (C ((finRotate n)^[2] i))
  | k + 3, i =>
      let splitMin := Finset.univ.inf' Finset.univ_nonempty fun r : Fin (k + 2) ↦
        perimDP o C (r.val + 1) i +
          perimDP o C (k + 2 - r.val) ((finRotate n)^[r.val + 1] i)
      match type0ArcLength o C i (k + 3) with
      | some L => min splitMin L
      | none => splitMin

@[simp] theorem perimDP_zero (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) :
    perimDP o C 0 i = 0 := by rw [perimDP]

@[simp] theorem perimDP_one (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) :
    perimDP o C 1 i = dist (C i) (C (finRotate n i)) := by rw [perimDP]

@[simp] theorem perimDP_two (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) :
    perimDP o C 2 i = dist (C i) (C ((finRotate n)^[2] i)) := by rw [perimDP]

/-- Definitional recurrence of `perimDP` for spans `k + 3`. -/
theorem perimDP_add_three (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (k : ℕ)
    (i : Fin n) :
    perimDP o C (k + 3) i =
      let splitMin := Finset.univ.inf' Finset.univ_nonempty fun r : Fin (k + 2) ↦
        perimDP o C (r.val + 1) i +
          perimDP o C (k + 2 - r.val) ((finRotate n)^[r.val + 1] i)
      match type0ArcLength o C i (k + 3) with
      | some L => min splitMin L
      | none => splitMin := by
  rw [perimDP]
  rfl

private lemma inf'_univ_fin_eq_Ico {k : ℕ} (f : ℕ → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun r : Fin (k + 2) ↦ f (r.val + 1)) =
      (Finset.Ico 1 (k + 3)).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ f := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun u hu ↦ ?_
    obtain ⟨hu1, huk⟩ := Finset.mem_Ico.mp hu
    have hle := Finset.inf'_le (s := Finset.univ)
      (f := fun r : Fin (k + 2) ↦ f (r.val + 1)) (Finset.mem_univ (⟨u - 1, by omega⟩ : Fin (k + 2)))
    dsimp only at hle
    rwa [Nat.sub_add_cancel hu1] at hle
  · refine Finset.le_inf' _ _ fun r _ ↦ ?_
    exact Finset.inf'_le f (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private lemma perimDP_eq_and_exists_arc {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ i : Fin n,
      perimDP o C k i = minArcLength C i k ∧
      ∃ (m : ℕ) (pts : Fin (m + 1) → E),
        IsBoundaryArc C i k pts ∧ chainLength pts = minArcLength C i k := by
  intro k hk1 hkn
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i
    match k with
    | 0 => omega
    | 1 =>
      have h1 : perimDP o C 1 i = minArcLength C i 1 := by
        rw [perimDP_one, minArcLength_one]
      refine ⟨h1, 1, fun t : Fin 2 ↦ C ((finRotate n)^[t.val] i),
        isBoundaryArc_boundary_polyline C i 1, ?_⟩
      simp [chainLength_def, minArcLength_one]
    | 2 =>
      have h2 : perimDP o C 2 i = minArcLength C i 2 := by
        rw [perimDP_two, minArcLength_two]
      refine ⟨h2, 1, fun t : Fin 2 ↦ if t.val = 0 then C i else C ((finRotate n)^[2] i),
        isBoundaryArc_two C i, ?_⟩
      simp [chainLength_def, minArcLength_two]
    | k' + 3 =>
      let g : Fin (k' + 2) → ℝ := fun r ↦
        perimDP o C (r.val + 1) i +
          perimDP o C (k' + 2 - r.val) ((finRotate n)^[r.val + 1] i)
      let splitMin : ℝ := Finset.univ.inf' Finset.univ_nonempty g
      have hV_eq : perimDP o C (k' + 3) i =
          match type0ArcLength o C i (k' + 3) with
          | some L => min splitMin L
          | none => splitMin := perimDP_add_three o C k' i
      have hV_le_split : perimDP o C (k' + 3) i ≤ splitMin := by
        rw [hV_eq]
        cases type0ArcLength o C i (k' + 3) with
        | none => exact le_rfl
        | some L => exact min_le_left _ _
      have hex_split_arc : ∃ (m : ℕ) (pts : Fin (m + 1) → E),
          IsBoundaryArc C i (k' + 3) pts ∧ chainLength pts = splitMin := by
        obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
        obtain ⟨hdp1, m₁, pts₁, harc₁, hlen₁⟩ :=
          ih (r₀.val + 1) (by omega) (by omega) (by omega) i
        obtain ⟨hdp2, m₂, pts₂, harc₂, hlen₂⟩ :=
          ih (k' + 2 - r₀.val) (by omega) (by omega) (by omega) ((finRotate n)^[r₀.val + 1] i)
        have hsum_k : (r₀.val + 1) + (k' + 2 - r₀.val) = k' + 3 := by omega
        obtain ⟨pts, harc, hlen, -⟩ :=
          isBoundaryArc_concat hC (by omega) (by omega) (hsum_k.le.trans hkn) harc₁ harc₂
        rw [hsum_k] at harc
        refine ⟨m₁ + m₂, pts, harc, ?_⟩
        rw [hlen, hlen₁, hlen₂, ← hdp1, ← hdp2]
        exact hr₀.symm
      have hex_V_arc : ∃ (m : ℕ) (pts : Fin (m + 1) → E),
          IsBoundaryArc C i (k' + 3) pts ∧ chainLength pts = perimDP o C (k' + 3) i := by
        rw [hV_eq]
        cases ht0 : type0ArcLength o C i (k' + 3) with
        | none => exact hex_split_arc
        | some L =>
          dsimp only
          rcases le_total splitMin L with hle | hle
          · rw [min_eq_left hle]; exact hex_split_arc
          · rw [min_eq_right hle]
            obtain ⟨hval, hL⟩ := type0ArcLength_eq_some_iff.mp ht0
            obtain ⟨harc, hlen, -⟩ := isBoundaryArc_arcType0Point hC hkn hval
            exact ⟨k' + 2, _, harc, hlen.trans hL.symm⟩
      have hmin_le_V : minArcLength C i (k' + 3) ≤ perimDP o C (k' + 3) i := by
        obtain ⟨m, pts, harc, hlen⟩ := hex_V_arc
        exact hlen ▸ minArcLength_le harc
      have hsplit_le_of_hit : ∀ {m : ℕ} {pts : Fin (m + 1) → E} {u : ℕ},
          1 ≤ u → u < k' + 3 → IsBoundaryArc C i (k' + 3) pts →
          C ((finRotate n)^[u] i) ∈ Set.range pts → splitMin ≤ chainLength pts := by
        intro m pts u hu1 huk hpts ⟨t₀, ht₀⟩
        obtain ⟨m₁, m₂, pts₁, pts₂, harc₁, harc₂, hlen, -⟩ :=
          isBoundaryArc_split hC hkn hu1 huk hpts ht₀
        obtain ⟨hdp1, -⟩ := ih u (by omega) hu1 (by omega) i
        obtain ⟨hdp2, -⟩ := ih (k' + 3 - u) (by omega) (by omega) (by omega) ((finRotate n)^[u] i)
        have hle1 : perimDP o C u i ≤ chainLength pts₁ := hdp1.symm ▸ minArcLength_le harc₁
        have hle2 : perimDP o C (k' + 3 - u) ((finRotate n)^[u] i) ≤ chainLength pts₂ :=
          hdp2.symm ▸ minArcLength_le harc₂
        let r : Fin (k' + 2) := ⟨u - 1, by omega⟩
        have hr1 : r.val + 1 = u := by dsimp only [r]; omega
        have hr2 : k' + 2 - r.val = k' + 3 - u := by dsimp only [r]; omega
        have hinf : splitMin ≤ g r := Finset.inf'_le g (Finset.mem_univ r)
        have hgr : g r = perimDP o C u i + perimDP o C (k' + 3 - u) ((finRotate n)^[u] i) := by
          dsimp only [g]; rw [hr1, hr2]
        linarith
      have hV_le_min : perimDP o C (k' + 3) i ≤ minArcLength C i (k' + 3) := by
        rw [minArcLength_def]
        refine le_csInf ⟨_, k' + 3, _, isBoundaryArc_boundary_polyline C i (k' + 3), rfl⟩ ?_
        rintro _ ⟨m, pts, hpts, rfl⟩
        by_cases hno : intermediateUsedVertices C i (k' + 3) pts = ∅
        · rcases type0_arc_reduction hC (by omega) hkn hpts hno with
            ⟨u, m', pts', hu1, huk, hpts', hhit, hle⟩ | ⟨L, ht0, hL⟩
          · exact hV_le_split.trans ((hsplit_le_of_hit hu1 huk hpts' hhit).trans hle)
          · rw [hV_eq, ht0]; exact (min_le_right splitMin L).trans hL
        · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hno
          obtain ⟨⟨u, hu1, huk, rfl⟩, hhit⟩ := mem_intermediateUsedVertices_iff.mp hv
          exact hV_le_split.trans (hsplit_le_of_hit hu1 huk hpts hhit)
      have heq : perimDP o C (k' + 3) i = minArcLength C i (k' + 3) :=
        le_antisymm hV_le_min hmin_le_V
      obtain ⟨m, pts, harc, hlen⟩ := hex_V_arc
      exact ⟨heq, m, pts, harc, hlen.trans heq⟩

/-- **DP correctness for $\Pi_{i, i+k}$** (lines 322–335): for every strictly positively convex
polygon `C` and `1 ≤ k ≤ n`, `perimDP o C k i = minArcLength C i k`. -/
theorem perimDP_eq_minArcLength {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    perimDP o C k i = minArcLength C i k :=
  (perimDP_eq_and_exists_arc hC k hk1 hkn i).1

/-- **Attainment of $\Pi_{i, i+k}$** (lines 314–335): for every `1 ≤ k ≤ n` and `i : Fin n`,
there exists an admissible boundary arc attaining `minArcLength C i k`. -/
theorem exists_isBoundaryArc_eq_minArcLength {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    ∃ (m : ℕ) (pts : Fin (m + 1) → E),
      IsBoundaryArc C i k pts ∧ chainLength pts = minArcLength C i k :=
  (perimDP_eq_and_exists_arc hC k hk1 hkn i).2

/-- **Explicit DP recurrence for $\Pi_{i, i+k}$** (lines 323–333): for `3 ≤ k ≤ n`,
$\Pi_{i, i+k}$ is the minimum of the Type `(u)` split sums $\Pi_{i, i+u} + \Pi_{i+u, i+k}$
(`1 ≤ u < k`) and (when valid) the Type `(0)` unfolded length `type0ArcLength o C i k`. -/
theorem minArcLength_recurrence {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    minArcLength C i k =
      let splitMin := (Finset.Ico 1 k).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ fun u ↦
        minArcLength C i u + minArcLength C ((finRotate n)^[u] i) (k - u)
      match type0ArcLength o C i k with
      | some L => min splitMin L
      | none => splitMin := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  rw [← perimDP_eq_minArcLength hC (by omega) hkn i, perimDP_add_three]
  have hsplit :
      (Finset.univ.inf' Finset.univ_nonempty fun r : Fin (k' + 2) ↦
        perimDP o C (r.val + 1) i +
          perimDP o C (k' + 2 - r.val) ((finRotate n)^[r.val + 1] i)) =
      (Finset.Ico 1 (k' + 3)).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ fun u ↦
        minArcLength C i u + minArcLength C ((finRotate n)^[u] i) (k' + 3 - u) := by
    have hfun : (fun r : Fin (k' + 2) ↦
          perimDP o C (r.val + 1) i +
            perimDP o C (k' + 2 - r.val) ((finRotate n)^[r.val + 1] i)) =
        fun r : Fin (k' + 2) ↦
          minArcLength C i (r.val + 1) +
            minArcLength C ((finRotate n)^[r.val + 1] i) (k' + 3 - (r.val + 1)) := by
      funext r
      rw [perimDP_eq_minArcLength hC (by omega) (by omega),
        show k' + 3 - (r.val + 1) = k' + 2 - r.val by omega,
        perimDP_eq_minArcLength hC (by omega) (by omega)]
    rw [hfun]
    exact inf'_univ_fin_eq_Ico fun u ↦
      minArcLength C i u + minArcLength C ((finRotate n)^[u] i) (k' + 3 - u)
  dsimp only
  rw [hsplit]

end PerimDPRecurrence

/-! ### Section 2: $p_1(C)$, Attainment of $p(C)$, and Full $O(n^3)$ Algorithm Correctness -/

section AlgorithmDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The minimum closed boundary-arc perimeter $p_1(C) = \min_{i} \Pi_{i, i+n}$ over inscribed
polygons using at least one vertex of `C` (line 336). -/
noncomputable def minUsedPerimeter {n : ℕ} [NeZero n] (C : Polygon E n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ minArcLength C i n

theorem minUsedPerimeter_def {n : ℕ} [NeZero n] (C : Polygon E n) :
    minUsedPerimeter C =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ minArcLength C i n := by rfl

theorem minUsedPerimeter_le {n : ℕ} [NeZero n] (C : Polygon E n) (i : Fin n) :
    minUsedPerimeter C ≤ minArcLength C i n :=
  Finset.inf'_le (fun j : Fin n ↦ minArcLength C j n) (Finset.mem_univ i)

/-- Predicate asserting that `τ₀ ∈ validUnfoldedParams C` minimizes `unfoldedLength C` over all
valid unfolded billiard orbit parameters (Remark 4, ``). -/
def IsAllUnusedMinParam {n : ℕ} [NeZero n] (C : Polygon E n) (τ₀ : ℝ) : Prop :=
  τ₀ ∈ validUnfoldedParams C ∧
    ∀ τ ∈ validUnfoldedParams C, unfoldedLength C τ₀ ≤ unfoldedLength C τ

theorem isAllUnusedMinParam_def {n : ℕ} [NeZero n] (C : Polygon E n) (τ₀ : ℝ) :
    IsAllUnusedMinParam C τ₀ ↔
      τ₀ ∈ validUnfoldedParams C ∧
        ∀ τ ∈ validUnfoldedParams C, unfoldedLength C τ₀ ≤ unfoldedLength C τ := by rfl

/-- All-`N` candidate minimum perimeter computed from unfolded orbits (Remark 4 and line 337):
`some (unfoldedLength C τ₀)` when a valid minimizing parameter `τ₀` exists, and `none` otherwise. -/
noncomputable def allUnusedMinLength {n : ℕ} [NeZero n] (C : Polygon E n) : Option ℝ := by
  classical
  exact if h : ∃ τ₀ : ℝ, IsAllUnusedMinParam C τ₀ then
    some (unfoldedLength C h.choose)
  else none

theorem allUnusedMinLength_eq_some_iff {n : ℕ} [NeZero n] {C : Polygon E n} {L : ℝ} :
    allUnusedMinLength C = some L ↔
      ∃ τ₀ : ℝ, IsAllUnusedMinParam C τ₀ ∧ L = unfoldedLength C τ₀ := by
  classical
  simp only [allUnusedMinLength]
  split_ifs with h
  · constructor
    · intro hEq
      have hL : unfoldedLength C h.choose = L := Option.some.inj hEq
      exact ⟨h.choose, h.choose_spec, hL.symm⟩
    · rintro ⟨τ₀, hτ₀, rfl⟩
      have hle1 : unfoldedLength C h.choose ≤ unfoldedLength C τ₀ :=
        h.choose_spec.2 τ₀ hτ₀.1
      have hle2 : unfoldedLength C τ₀ ≤ unfoldedLength C h.choose :=
        hτ₀.2 h.choose h.choose_spec.1
      exact congrArg some (le_antisymm hle1 hle2)
  · constructor
    · intro hEq; cases hEq
    · rintro ⟨τ₀, hτ₀, -⟩; exact (h ⟨τ₀, hτ₀⟩).elim

theorem allUnusedMinLength_eq_none_iff {n : ℕ} [NeZero n] {C : Polygon E n} :
    allUnusedMinLength C = none ↔ ¬ ∃ τ₀ : ℝ, IsAllUnusedMinParam C τ₀ := by
  classical
  simp only [allUnusedMinLength]
  split_ifs with h <;> simp [h]

end AlgorithmDefs

section AlgorithmCorrectness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

/-- Expression of $p_1(C)$ directly from the DP table `perimDP o C n` (lines 334–336). -/
theorem minUsedPerimeter_eq_perimDP {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) :
    minUsedPerimeter C =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ perimDP o C n i := by
  have hn1 : 1 ≤ n := by have := hC.three_le; omega
  rw [minUsedPerimeter_def]
  congr 1
  funext i
  exact (perimDP_eq_minArcLength hC hn1 le_rfl i).symm

/-- There exists an inscribed polygon using at least one vertex of `C` with perimeter
`≤ minUsedPerimeter C`. -/
theorem exists_inscribed_used_le_minUsedPerimeter {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∃ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C ∧ Q.perimeter ≤ minUsedPerimeter C ∧
      cyclicSeq C Q ≠ allUnusedSeq n := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin n ↦ minArcLength C i n)
  obtain ⟨m₀, pts, harc, hlen⟩ :=
    exists_isBoundaryArc_eq_minArcLength hC (by omega) le_rfl i₀
  obtain ⟨m, Q, hQ, hQp, hQv⟩ := exists_inscribed_of_isBoundaryArc hC hn harc
  refine ⟨m, Q, hQ, hQp.trans (by rw [hlen, ← hi₀]; rfl), fun hseq ↦ ?_⟩
  have hmem : C i₀ ∈ Set.range pts := ⟨0, harc.start_eq⟩
  have hused : cyclicSeq C Q i₀ = .used := (hQv i₀).mpr hmem
  have hun : cyclicSeq C Q i₀ = .unused := by
    simpa [allUnusedSeq_apply] using congrFun hseq i₀
  rw [hused] at hun; cases hun

/-- The infimum inscribed perimeter satisfies $p(C) \le p_1(C)$. -/
theorem minInscribedPerimeter_le_minUsedPerimeter {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    minInscribedPerimeter o C ≤ minUsedPerimeter C := by
  obtain ⟨_, Q, hQ, hle, -⟩ := exists_inscribed_used_le_minUsedPerimeter hC hn
  exact (minInscribedPerimeter_le hQ).trans hle

/-- Every inscribed polygon using at least one vertex of `C` has perimeter at least $p_1(C)$. -/
theorem minUsedPerimeter_le_perimeter_of_ne_allUnused {n m : ℕ} [NeZero n] {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C)
    (hne : cyclicSeq C Q ≠ allUnusedSeq n) :
    minUsedPerimeter C ≤ Q.perimeter := by
  have hex : ∃ i : Fin n, cyclicSeq C Q i = .used := by
    by_contra hnot
    push Not at hnot
    apply hne
    funext i
    rw [allUnusedSeq_apply]
    exact VertexStatus.ne_used_iff.mp (hnot i)
  obtain ⟨i, hi⟩ := hex
  have hmem : C i ∈ Q.vertexSet := cyclicSeq_apply_eq_used_iff.mp hi
  obtain ⟨⟨m', pts, harc, hlen⟩, -⟩ := exists_isBoundaryArc_of_inscribed_used hC hn hQ hmem
  exact (minUsedPerimeter_le C i).trans ((minArcLength_le harc).trans hlen)

/-- **All-`N` case** (Remark 4 and line 337): whenever `τ₀` minimizes `unfoldedLength C` over
`validUnfoldedParams C`, we have $p(C) = |q(\tau_0) q^*(\tau_0)| \le p_1(C)$. -/
theorem minInscribedPerimeter_eq_of_isAllUnusedMinParam {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) {τ₀ : ℝ} (hτ₀ : IsAllUnusedMinParam C τ₀) :
    minInscribedPerimeter o C = unfoldedLength C τ₀ ∧
      unfoldedLength C τ₀ ≤ minUsedPerimeter C ∧
      minInscribedPerimeter o C = min (minUsedPerimeter C) (unfoldedLength C τ₀) := by
  have hmem : τ₀ ∈ {τ : ℝ | ∃ Q : Polygon E n, IsUnfoldedOrbit C τ Q} := by
    rw [← validUnfoldedParams_def C]; exact hτ₀.1
  obtain ⟨Q₀, hOrb₀⟩ := hmem
  obtain ⟨hQ₀_min, -⟩ := rem_alln_converse hC hn hOrb₀ hτ₀.2
  have hp : minInscribedPerimeter o C = unfoldedLength C τ₀ := by
    rw [← (isMinPerimeterInscribed_iff.mp hQ₀_min).2, hOrb₀.perimeter_eq (by omega)]
  have hle : unfoldedLength C τ₀ ≤ minUsedPerimeter C :=
    hp ▸ minInscribedPerimeter_le_minUsedPerimeter hC hn
  exact ⟨hp, hle, by rw [min_eq_right hle, hp]⟩

/-- **Attainment of $p(C)$** (lines 336–338): every strictly positively convex `n`-gon (`5 ≤ n`)
admits a minimum-perimeter inscribed convex polygon `Q`. -/
theorem exists_isMinPerimeterInscribed {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∃ (m : ℕ) (Q : Polygon E m), IsMinPerimeterInscribed o C Q := by
  have : NeZero n := ⟨by omega⟩
  rcases exists_allUnused_minPerimeter_or_minArcLength_le hC hn with
    ⟨-, Q, -, hQ_min, -, -⟩ | ⟨i₀, hi₀⟩
  · exact ⟨n, Q, hQ_min⟩
  · obtain ⟨m, Q, hQ, hQp, -⟩ := exists_inscribed_used_le_minUsedPerimeter hC hn
    refine ⟨m, Q, isMinPerimeterInscribed_iff_forall_le.mpr ⟨hQ, fun k Q' hQ' ↦ ?_⟩⟩
    by_cases hall : cyclicSeq C Q' = allUnusedSeq n
    · exact hQp.trans ((minUsedPerimeter_le C i₀).trans (hi₀ k Q' hQ' hall))
    · exact hQp.trans (minUsedPerimeter_le_perimeter_of_ne_allUnused hC hn hQ' hall)

/-- **Non-all-`N` case** (lines 336–338): if no minimum-perimeter inscribed polygon has cyclic
sequence `NN...N`, then $p(C) = p_1(C)$ and there exists a minimum-perimeter inscribed polygon
using at least one vertex of `C`. -/
theorem minInscribedPerimeter_eq_minUsedPerimeter_of_not_exists_allUnused {n : ℕ} [NeZero n]
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    (hno : ¬ ∃ (m : ℕ) (Q : Polygon E m),
      IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n) :
    minInscribedPerimeter o C = minUsedPerimeter C ∧
      ∃ (m : ℕ) (Q : Polygon E m),
        IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q ≠ allUnusedSeq n := by
  obtain ⟨m, Q, hQ_min⟩ := exists_isMinPerimeterInscribed hC hn
  have hne : cyclicSeq C Q ≠ allUnusedSeq n := fun hseq ↦ hno ⟨m, Q, hQ_min, hseq⟩
  have hge : minUsedPerimeter C ≤ minInscribedPerimeter o C :=
    (isMinPerimeterInscribed_iff.mp hQ_min).2 ▸
      minUsedPerimeter_le_perimeter_of_ne_allUnused hC hn hQ_min.isInscribedIn hne
  exact ⟨le_antisymm (minInscribedPerimeter_le_minUsedPerimeter hC hn) hge, m, Q, hQ_min, hne⟩

/-- **Full $O(n^3)$ algorithm correctness** (lines 336–338): the minimum inscribed perimeter
$p(C)$ equals the minimum of $p_1(C)$ and (when present) the all-`N` unfolded orbit length. -/
theorem minInscribedPerimeter_eq_dp_and_allUnused {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    minInscribedPerimeter o C =
      match allUnusedMinLength C with
      | some L => min (minUsedPerimeter C) L
      | none => minUsedPerimeter C := by
  cases hall : allUnusedMinLength C with
  | some L =>
    obtain ⟨τ₀, hτ₀, rfl⟩ := allUnusedMinLength_eq_some_iff.mp hall
    exact (minInscribedPerimeter_eq_of_isAllUnusedMinParam hC hn hτ₀).2.2
  | none =>
    have hno_param := allUnusedMinLength_eq_none_iff.mp hall
    have hno : ¬ ∃ (m : ℕ) (Q : Polygon E m),
        IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = allUnusedSeq n := by
      rintro ⟨m, Q, hQ_min, hseq⟩
      have hmn : m = n := hQ_min.card_vertices_eq_of_cyclicSeq_eq_allUnused hC hn hseq
      subst hmn
      obtain ⟨τ₀, r, hOrb, hmin⟩ := rem_alln_forward hC hn hQ_min hseq
      have hmem : τ₀ ∈ validUnfoldedParams C := by
        rw [validUnfoldedParams_def]; exact ⟨Polygon.rotate^[r] Q, hOrb⟩
      exact hno_param ⟨τ₀, hmem, hmin⟩
    exact (minInscribedPerimeter_eq_minUsedPerimeter_of_not_exists_allUnused hC hn hno).1

/-- Corollary expressing $p(C)$ directly via `perimDP o C n` and `allUnusedMinLength C`. -/
theorem minInscribedPerimeter_eq_perimDP_and_allUnused {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    minInscribedPerimeter o C =
      let p1 := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ perimDP o C n i
      match allUnusedMinLength C with
      | some L => min p1 L
      | none => p1 := by
  dsimp only
  rw [← minUsedPerimeter_eq_perimDP hC]
  exact minInscribedPerimeter_eq_dp_and_allUnused hC hn

/-! ### Section 3: Even-`n` Formula -/

/-- **Even-`n` perimeter formula** (lines 340–341): if `Even n` and `5 ≤ n`, then
$p(C) = p_1(C)$, so computing $p(C)$ does not require the all-`N` step. -/
theorem minInscribedPerimeter_eq_minUsedPerimeter_of_even {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (heven : Even n) :
    minInscribedPerimeter o C = minUsedPerimeter C := by
  obtain ⟨m, Q, hQ_min⟩ := exists_isMinPerimeterInscribed hC hn
  have hex_ne : ∃ (m' : ℕ) (Q' : Polygon E m'),
      IsMinPerimeterInscribed o C Q' ∧ cyclicSeq C Q' ≠ allUnusedSeq n := by
    by_cases hseq : cyclicSeq C Q = allUnusedSeq n
    · exact exists_minPerimeter_ne_allUnused_of_even hC hn heven ⟨m, Q, hQ_min, hseq⟩
    · exact ⟨m, Q, hQ_min, hseq⟩
  obtain ⟨_, Q', hQ'_min, hne⟩ := hex_ne
  have hge : minUsedPerimeter C ≤ minInscribedPerimeter o C :=
    (isMinPerimeterInscribed_iff.mp hQ'_min).2 ▸
      minUsedPerimeter_le_perimeter_of_ne_allUnused hC hn hQ'_min.isInscribedIn hne
  exact le_antisymm (minInscribedPerimeter_le_minUsedPerimeter hC hn) hge

end AlgorithmCorrectness

/-! ### Section 4: Decision Tree for All Minimum-Perimeter Polygons (Remark 6) -/

section DecisionTree

private lemma finRotate_val_eq_dp {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_dp {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq_dp, ih, Nat.mod_add_mod, add_assoc]

/-- The finite set of vertex indices of `C` visited by a polygonal chain `pts`. -/
noncomputable def arcUsedVertices {P : Type*} {n m : ℕ} (C : Polygon P n)
    (pts : Fin (m + 1) → P) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n ↦ C v ∈ Set.range pts

@[simp, grind =] theorem mem_arcUsedVertices_iff {P : Type*} {n m : ℕ} {C : Polygon P n}
    {pts : Fin (m + 1) → P} {v : Fin n} :
    v ∈ arcUsedVertices C pts ↔ C v ∈ Set.range pts := by
  classical simp [arcUsedVertices]

/-- The finite set of vertex indices marked `.used` in a cyclic status sequence `s`. -/
def usedFinsetOfSeq {n : ℕ} (s : Fin n → VertexStatus) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ s v = .used

@[simp, grind =] theorem mem_usedFinsetOfSeq_iff {n : ℕ} {s : Fin n → VertexStatus} {v : Fin n} :
    v ∈ usedFinsetOfSeq s ↔ s v = .used := by
  simp [usedFinsetOfSeq]

/-- Decision tree compactly representing all optimal boundary-arc decompositions and their
used-vertex sets in the perimeter DP algorithm (Remark 6, ``). -/
inductive PerimArcDecisionTree (n : ℕ) : Type
  /-- Base span-1 or span-2 chord leaf from `i` to `j` using only its endpoints. -/
  | baseLeaf (i j : Fin n) : PerimArcDecisionTree n
  /-- Type `(0)` unfolded optimal arc leaf from `i` to `j` using only its endpoints. -/
  | type0Leaf (i j : Fin n) : PerimArcDecisionTree n
  /-- Type `(u)` split node at intermediate vertex `v` combining optimal left and right arcs. -/
  | split (v : Fin n) (left right : PerimArcDecisionTree n) : PerimArcDecisionTree n
  /-- Branching choice node taking the union of two tied optimal decompositions. -/
  | branch (left right : PerimArcDecisionTree n) : PerimArcDecisionTree n

/-- Exact family of `Finset (Fin n)` used-vertex sets represented by a `PerimArcDecisionTree n`. -/
def PerimArcDecisionTree.usedSets {n : ℕ} : PerimArcDecisionTree n → Finset (Finset (Fin n))
  | .baseLeaf i j => {{i, j}}
  | .type0Leaf i j => {{i, j}}
  | .split v left right =>
      (left.usedSets ×ˢ right.usedSets).image fun p ↦ insert v (p.1 ∪ p.2)
  | .branch left right => left.usedSets ∪ right.usedSets

theorem PerimArcDecisionTree.usedSets_def {n : ℕ} (t : PerimArcDecisionTree n) :
    t.usedSets = match t with
      | .baseLeaf i j => {{i, j}}
      | .type0Leaf i j => {{i, j}}
      | .split v left right =>
          (left.usedSets ×ˢ right.usedSets).image fun p ↦ insert v (p.1 ∪ p.2)
      | .branch left right => left.usedSets ∪ right.usedSets := by
  cases t <;> rfl

@[simp, grind =] theorem PerimArcDecisionTree.usedSets_baseLeaf {n : ℕ} (i j : Fin n) :
    (PerimArcDecisionTree.baseLeaf i j).usedSets = {{i, j}} := by rfl

@[simp, grind =] theorem PerimArcDecisionTree.usedSets_type0Leaf {n : ℕ} (i j : Fin n) :
    (PerimArcDecisionTree.type0Leaf i j).usedSets = {{i, j}} := by rfl

@[simp, grind =] theorem PerimArcDecisionTree.usedSets_split {n : ℕ} (v : Fin n)
    (l r : PerimArcDecisionTree n) :
    (PerimArcDecisionTree.split v l r).usedSets =
      (l.usedSets ×ˢ r.usedSets).image fun p ↦ insert v (p.1 ∪ p.2) := by rfl

@[simp, grind =] theorem PerimArcDecisionTree.usedSets_branch {n : ℕ}
    (l r : PerimArcDecisionTree n) :
    (PerimArcDecisionTree.branch l r).usedSets = l.usedSets ∪ r.usedSets := by rfl

/-- Leftmost optimal used-vertex set extracted from a `PerimArcDecisionTree n`. -/
def PerimArcDecisionTree.firstUsedSet {n : ℕ} : PerimArcDecisionTree n → Finset (Fin n)
  | .baseLeaf i j => {i, j}
  | .type0Leaf i j => {i, j}
  | .split v left right => insert v (left.firstUsedSet ∪ right.firstUsedSet)
  | .branch left _ => left.firstUsedSet

theorem PerimArcDecisionTree.firstUsedSet_mem_usedSets {n : ℕ} (t : PerimArcDecisionTree n) :
    t.firstUsedSet ∈ t.usedSets := by
  induction t with
  | baseLeaf i j => simp [firstUsedSet]
  | type0Leaf i j => simp [firstUsedSet]
  | split v l r ihl ihr =>
    exact Finset.mem_image.mpr
      ⟨(l.firstUsedSet, r.firstUsedSet), Finset.mk_mem_product ihl ihr, rfl⟩
  | branch l r ihl _ => exact Finset.mem_union_left _ ihl

/-- Tie-preserving minimization step combining two decision subtrees of values `v₁`, `v₂`. -/
noncomputable def chooseMinTree {n : ℕ} (v₁ v₂ : ℝ) (t₁ t₂ : PerimArcDecisionTree n) :
    PerimArcDecisionTree n :=
  if v₁ < v₂ then t₁ else if v₂ < v₁ then t₂ else .branch t₁ t₂

theorem chooseMinTree_def {n : ℕ} (v₁ v₂ : ℝ) (t₁ t₂ : PerimArcDecisionTree n) :
    chooseMinTree v₁ v₂ t₁ t₂ = if v₁ < v₂ then t₁ else if v₂ < v₁ then t₂ else .branch t₁ t₂ := by
  rfl

private lemma mem_usedSets_chooseMinTree_iff {n : ℕ} {v₁ v₂ : ℝ}
    {t₁ t₂ : PerimArcDecisionTree n} {S : Finset (Fin n)} :
    S ∈ (chooseMinTree v₁ v₂ t₁ t₂).usedSets ↔
      (v₁ = min v₁ v₂ ∧ S ∈ t₁.usedSets) ∨ (v₂ = min v₁ v₂ ∧ S ∈ t₂.usedSets) := by
  rw [chooseMinTree_def]
  split_ifs with h12 h21
  · rw [min_eq_left h12.le]
    exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim And.right fun ⟨heq, _⟩ ↦ by linarith⟩
  · rw [min_eq_right h21.le]
    exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, fun h ↦ h.elim (fun ⟨heq, _⟩ ↦ by linarith) And.right⟩
  · have heq : v₁ = v₂ := by linarith
    rw [heq, min_self, PerimArcDecisionTree.usedSets_branch, Finset.mem_union]
    simp

/-- Fold a nonempty indexed family `(vals, trees)` over `Fin (m + 1)` into its minimum value
and tie-preserving decision tree. -/
noncomputable def foldMinPerimTree {n : ℕ} :
    ∀ m : ℕ, (Fin (m + 1) → ℝ) → (Fin (m + 1) → PerimArcDecisionTree n) →
      ℝ × PerimArcDecisionTree n
  | 0, vals, trees => (vals 0, trees 0)
  | m + 1, vals, trees =>
      let prev := foldMinPerimTree m (fun r ↦ vals r.castSucc) (fun r ↦ trees r.castSucc)
      let vLast := vals (Fin.last (m + 1))
      let tLast := trees (Fin.last (m + 1))
      (min prev.1 vLast, chooseMinTree prev.1 vLast prev.2 tLast)

private lemma foldMinPerimTree_fst {n : ℕ} :
    ∀ (m : ℕ) (vals : Fin (m + 1) → ℝ) (trees : Fin (m + 1) → PerimArcDecisionTree n),
      (foldMinPerimTree m vals trees).1 = Finset.univ.inf' Finset.univ_nonempty vals
  | 0, vals, _ => by
    simp [foldMinPerimTree]
  | m + 1, vals, trees => by
    dsimp only [foldMinPerimTree]
    rw [foldMinPerimTree_fst m]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun r _ ↦ ?_
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans
          (Finset.inf'_le (fun s : Fin (m + 1) ↦ vals s.castSucc) (Finset.mem_univ r'))
    · refine le_min ?_ (Finset.inf'_le vals (Finset.mem_univ (Fin.last (m + 1))))
      refine Finset.le_inf' _ _ fun r' _ ↦ Finset.inf'_le vals (Finset.mem_univ r'.castSucc)

private lemma mem_usedSets_foldMinPerimTree_iff {n : ℕ} :
    ∀ (m : ℕ) (vals : Fin (m + 1) → ℝ) (trees : Fin (m + 1) → PerimArcDecisionTree n)
      (S : Finset (Fin n)),
      S ∈ (foldMinPerimTree m vals trees).2.usedSets ↔
        ∃ r : Fin (m + 1),
          vals r = (foldMinPerimTree m vals trees).1 ∧ S ∈ (trees r).usedSets
  | 0, vals, trees, S => by
    simp only [foldMinPerimTree]
    constructor
    · intro h; exact ⟨0, rfl, h⟩
    · rintro ⟨r, -, h⟩; fin_cases r; exact h
  | m + 1, vals, trees, S => by
    dsimp only [foldMinPerimTree]
    rw [mem_usedSets_chooseMinTree_iff, mem_usedSets_foldMinPerimTree_iff m]
    constructor
    · rintro (⟨hmin, r', hr', hS⟩ | ⟨hmin, hS⟩)
      · exact ⟨r'.castSucc, hr'.trans hmin, hS⟩
      · exact ⟨Fin.last (m + 1), hmin, hS⟩
    · rintro ⟨r, hr, hS⟩
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r hr hS
      · intro hlast hS'; exact Or.inr ⟨hlast, hS'⟩
      · intro hcast hS'
        have hle : (foldMinPerimTree m (fun s ↦ vals s.castSucc)
            (fun s ↦ trees s.castSucc)).1 ≤ vals r'.castSucc := by
          rw [foldMinPerimTree_fst]
          exact Finset.inf'_le (fun s : Fin (m + 1) ↦ vals s.castSucc) (Finset.mem_univ r')
        have hmin_le : min (foldMinPerimTree m (fun s ↦ vals s.castSucc)
            (fun s ↦ trees s.castSucc)).1 (vals (Fin.last (m + 1))) ≤
            (foldMinPerimTree m (fun s ↦ vals s.castSucc) (fun s ↦ trees s.castSucc)).1 :=
          min_le_left _ _
        have hprev_eq : (foldMinPerimTree m (fun s ↦ vals s.castSucc)
            (fun s ↦ trees s.castSucc)).1 =
            min (foldMinPerimTree m (fun s ↦ vals s.castSucc)
              (fun s ↦ trees s.castSucc)).1 (vals (Fin.last (m + 1))) :=
          le_antisymm (hcast ▸ hle) hmin_le
        exact Or.inl ⟨hprev_eq, r', hcast.trans hprev_eq.symm, hS'⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

/-- Recursive DP decision-tree builder for all optimal boundary-arc decompositions of span `k`
starting at `i` (Remark 6, ``). -/
noncomputable def optimalPerimArcDecisionTree (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) : ℕ → Fin n → PerimArcDecisionTree n
  | 0, i => .baseLeaf i i
  | 1, i => .baseLeaf i (finRotate n i)
  | 2, i => .baseLeaf i ((finRotate n)^[2] i)
  | k + 3, i =>
      let splitRes := foldMinPerimTree (k + 1)
        (fun r : Fin (k + 2) ↦
          perimDP o C (r.val + 1) i +
            perimDP o C (k + 2 - r.val) ((finRotate n)^[r.val + 1] i))
        (fun r : Fin (k + 2) ↦
          .split ((finRotate n)^[r.val + 1] i)
            (optimalPerimArcDecisionTree o C (r.val + 1) i)
            (optimalPerimArcDecisionTree o C (k + 2 - r.val) ((finRotate n)^[r.val + 1] i)))
      match type0ArcLength o C i (k + 3) with
      | some L =>
          chooseMinTree splitRes.1 L splitRes.2 (.type0Leaf i ((finRotate n)^[k + 3] i))
      | none => splitRes.2

@[simp] theorem optimalPerimArcDecisionTree_one (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) (i : Fin n) :
    optimalPerimArcDecisionTree o C 1 i = .baseLeaf i (finRotate n i) := by
  rw [optimalPerimArcDecisionTree]

@[simp] theorem optimalPerimArcDecisionTree_two (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) (i : Fin n) :
    optimalPerimArcDecisionTree o C 2 i = .baseLeaf i ((finRotate n)^[2] i) := by
  rw [optimalPerimArcDecisionTree]

theorem optimalPerimArcDecisionTree_add_three (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) (k : ℕ) (i : Fin n) :
    optimalPerimArcDecisionTree o C (k + 3) i =
      let splitRes := foldMinPerimTree (k + 1)
        (fun r : Fin (k + 2) ↦
          perimDP o C (r.val + 1) i +
            perimDP o C (k + 2 - r.val) ((finRotate n)^[r.val + 1] i))
        (fun r : Fin (k + 2) ↦
          .split ((finRotate n)^[r.val + 1] i)
            (optimalPerimArcDecisionTree o C (r.val + 1) i)
            (optimalPerimArcDecisionTree o C (k + 2 - r.val) ((finRotate n)^[r.val + 1] i)))
      match type0ArcLength o C i (k + 3) with
      | some L =>
          chooseMinTree splitRes.1 L splitRes.2 (.type0Leaf i ((finRotate n)^[k + 3] i))
      | none => splitRes.2 := by
  rw [optimalPerimArcDecisionTree]
  rfl

/-- Combined DP decision tree over all starting vertices `i : Fin n` achieving `minUsedPerimeter C`
(Remark 6, ``). -/
noncomputable def optimalUsedPerimDecisionTree (o : Orientation ℝ E (Fin 2)) {n : ℕ} [NeZero n]
    (C : Polygon E n) : PerimArcDecisionTree n :=
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  (foldMinPerimTree (n - 1) (fun r ↦ perimDP o C n (e r))
    (fun r ↦ optimalPerimArcDecisionTree o C n (e r))).2

theorem optimalUsedPerimDecisionTree_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} [NeZero n]
    (C : Polygon E n) :
    optimalUsedPerimDecisionTree o C =
      let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
      (foldMinPerimTree (n - 1) (fun r ↦ perimDP o C n (e r))
        (fun r ↦ optimalPerimArcDecisionTree o C n (e r))).2 := by rfl

private lemma arcUsedVertices_eq_endpoints_union_inter {n m : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {i : Fin n} {k : ℕ} (hkn : k ≤ n) {pts : Fin (m + 1) → E}
    (hpts : IsBoundaryArc C i k pts) :
    arcUsedVertices C pts =
      {i, (finRotate n)^[k] i} ∪ intermediateUsedVertices C i k pts := by
  ext v
  simp only [mem_arcUsedVertices_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_intermediateUsedVertices_iff]
  constructor
  · rintro ⟨t, ht⟩
    by_cases hvi : v = i
    · exact Or.inl (Or.inl hvi)
    · by_cases hvk : v = (finRotate n)^[k] i
      · exact Or.inl (Or.inr hvk)
      · right
        refine ⟨?_, t, ht⟩
        let u := (v.val + (n - i.val)) % n
        have hu_lt : u < n := Nat.mod_lt _ (NeZero.pos n)
        have hvu : v = (finRotate n)^[u] i := Fin.ext (by
          rw [val_iterate_finRotate_dp]
          dsimp only [u]
          rw [Nat.add_mod_mod, add_comm i.val, add_assoc, Nat.sub_add_cancel i.isLt.le,
            Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt])
        have hu1 : 1 ≤ u := by
          by_contra h0
          have hu0 : u = 0 := by omega
          rw [hu0, Function.iterate_zero_apply] at hvu
          exact hvi hvu
        obtain ⟨τ, hτ0, hτk, hτm, hτpt⟩ := hpts.exists_param
        have hτ_mem : τ t ∈ Icc (0 : ℝ) (n : ℝ) :=
          ⟨hτ0 ▸ hτm (Fin.zero_le t),
            (hτk ▸ hτm (Fin.le_last t)).trans (Nat.cast_le.mpr hkn)⟩
        have hτ_eq : τ t = (u : ℝ) :=
          shifted_param_eq_of_apply_eq hC le_rfl hu1 hu_lt hτ_mem
            ((hτpt t).symm.trans (ht.trans (congrArg C hvu)))
        have hu_le_k : u ≤ k := by
          have : (u : ℝ) ≤ (k : ℝ) := hτ_eq ▸ (hτk ▸ hτm (Fin.le_last t))
          exact_mod_cast this
        have hu_ne_k : u ≠ k := fun heq ↦ hvk (heq ▸ hvu)
        exact ⟨u, hu1, by omega, hvu⟩
  · rintro ((rfl | rfl) | ⟨-, hhit⟩)
    · exact ⟨0, hpts.start_eq⟩
    · exact ⟨Fin.last m, hpts.end_eq⟩
    · exact hhit

private lemma usedSets_optimalPerimArcDecisionTree_spec {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ (i : Fin n) (S : Finset (Fin n)),
      S ∈ (optimalPerimArcDecisionTree o C k i).usedSets ↔
        ∃ (m : ℕ) (pts : Fin (m + 1) → E),
          IsBoundaryArc C i k pts ∧ chainLength pts = minArcLength C i k ∧
          arcUsedVertices C pts = S := by
  intro k hk1 hkn
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i S
    match k with
    | 0 => omega
    | 1 =>
      rw [optimalPerimArcDecisionTree_one, PerimArcDecisionTree.usedSets_baseLeaf,
        Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨1, fun t : Fin 2 ↦ C ((finRotate n)^[t.val] i),
          isBoundaryArc_boundary_polyline C i 1, by simp [chainLength_def, minArcLength_one], ?_⟩
        rw [arcUsedVertices_eq_endpoints_union_inter hC hkn (isBoundaryArc_boundary_polyline C i 1),
          intermediateUsedVertices_one, Finset.union_empty, Function.iterate_one]
      · rintro ⟨m, pts, hpts, -, rfl⟩
        rw [arcUsedVertices_eq_endpoints_union_inter hC hkn hpts, intermediateUsedVertices_one,
          Finset.union_empty, Function.iterate_one]
    | 2 =>
      rw [optimalPerimArcDecisionTree_two, PerimArcDecisionTree.usedSets_baseLeaf,
        Finset.mem_singleton]
      constructor
      · rintro rfl
        let pts : Fin 2 → E := fun t ↦ if t.val = 0 then C i else C ((finRotate n)^[2] i)
        have hpts := isBoundaryArc_two C i
        have hlen : chainLength pts = minArcLength C i 2 := by
          simp [pts, chainLength_def, minArcLength_two]
        have hinter : intermediateUsedVertices C i 2 pts = ∅ :=
          intermediateUsedVertices_two_eq_empty_of_optimal hC i hpts
            (by rw [hlen, minArcLength_two])
        refine ⟨1, pts, hpts, hlen, ?_⟩
        rw [arcUsedVertices_eq_endpoints_union_inter hC hkn hpts, hinter, Finset.union_empty]
      · rintro ⟨m, pts, hpts, hopt, rfl⟩
        have hinter : intermediateUsedVertices C i 2 pts = ∅ :=
          intermediateUsedVertices_two_eq_empty_of_optimal hC i hpts
            (by rw [hopt, minArcLength_two])
        rw [arcUsedVertices_eq_endpoints_union_inter hC hkn hpts, hinter, Finset.union_empty]
    | k' + 3 =>
      let vals : Fin (k' + 2) → ℝ := fun r ↦
        perimDP o C (r.val + 1) i +
          perimDP o C (k' + 2 - r.val) ((finRotate n)^[r.val + 1] i)
      let trees : Fin (k' + 2) → PerimArcDecisionTree n := fun r ↦
        .split ((finRotate n)^[r.val + 1] i)
          (optimalPerimArcDecisionTree o C (r.val + 1) i)
          (optimalPerimArcDecisionTree o C (k' + 2 - r.val) ((finRotate n)^[r.val + 1] i))
      let splitRes := foldMinPerimTree (k' + 1) vals trees
      have hsplit_fst : splitRes.1 = Finset.univ.inf' Finset.univ_nonempty vals :=
        foldMinPerimTree_fst (k' + 1) vals trees
      have hV_eq : minArcLength C i (k' + 3) =
          match type0ArcLength o C i (k' + 3) with
          | some L => min splitRes.1 L
          | none => splitRes.1 := by
        rw [← perimDP_eq_minArcLength hC (by omega) hkn i, perimDP_add_three, hsplit_fst]
        rfl
      have hmem_tree :
          S ∈ (optimalPerimArcDecisionTree o C (k' + 3) i).usedSets ↔
            (∃ r : Fin (k' + 2),
              vals r = minArcLength C i (k' + 3) ∧ S ∈ (trees r).usedSets) ∨
            (type0ArcLength o C i (k' + 3) = some (minArcLength C i (k' + 3)) ∧
              S = {i, (finRotate n)^[k' + 3] i}) := by
        rw [optimalPerimArcDecisionTree_add_three]
        dsimp only
        change S ∈ (match type0ArcLength o C i (k' + 3) with
          | some L =>
              chooseMinTree splitRes.1 L splitRes.2 (.type0Leaf i ((finRotate n)^[k' + 3] i))
          | none => splitRes.2).usedSets ↔ _
        cases ht0 : type0ArcLength o C i (k' + 3) with
        | none =>
          rw [hV_eq, ht0]
          simp only [reduceCtorEq, false_and, or_false]
          exact mem_usedSets_foldMinPerimTree_iff (k' + 1) vals trees S
        | some L =>
          rw [hV_eq, ht0]
          dsimp only
          rw [mem_usedSets_chooseMinTree_iff, PerimArcDecisionTree.usedSets_type0Leaf,
            Finset.mem_singleton, mem_usedSets_foldMinPerimTree_iff (k' + 1) vals trees S]
          constructor
          · rintro (⟨hmin, r, hr, hS⟩ | ⟨hmin, rfl⟩)
            · exact Or.inl ⟨r, hr.trans hmin, hS⟩
            · exact Or.inr ⟨congrArg some hmin, rfl⟩
          · rintro (⟨r, hr, hS⟩ | ⟨hEq, rfl⟩)
            · have hle : splitRes.1 ≤ vals r := by
                rw [hsplit_fst]; exact Finset.inf'_le vals (Finset.mem_univ r)
              have hmin_eq : splitRes.1 = min splitRes.1 L :=
                le_antisymm (hr ▸ hle) (min_le_left _ _)
              exact Or.inl ⟨hmin_eq, r, hr.trans hmin_eq.symm, hS⟩
            · exact Or.inr ⟨Option.some.inj hEq, rfl⟩
      rw [hmem_tree]
      constructor
      · rintro (⟨r, hr_val, hS_r⟩ | ⟨ht0, rfl⟩)
        · simp only [trees, PerimArcDecisionTree.usedSets_split, Finset.mem_image,
            Finset.mem_product] at hS_r
          obtain ⟨⟨S₁, S₂⟩, ⟨hS₁, hS₂⟩, rfl⟩ := hS_r
          obtain ⟨m₁, pts₁, harc₁, hlen₁, hu₁⟩ :=
            (ih (r.val + 1) (by omega) (by omega) (by omega) i S₁).mp hS₁
          obtain ⟨m₂, pts₂, harc₂, hlen₂, hu₂⟩ :=
            (ih (k' + 2 - r.val) (by omega) (by omega) (by omega)
              ((finRotate n)^[r.val + 1] i) S₂).mp hS₂
          have hsum_k : (r.val + 1) + (k' + 2 - r.val) = k' + 3 := by omega
          obtain ⟨pts, harc, hlen, hinter⟩ :=
            isBoundaryArc_concat hC (by omega) (by omega) (hsum_k.le.trans hkn) harc₁ harc₂
          rw [hsum_k] at harc hinter
          have hlen_opt : chainLength pts = minArcLength C i (k' + 3) := by
            rw [hlen, hlen₁, hlen₂,
              ← perimDP_eq_minArcLength hC (by omega) (by omega) i,
              ← perimDP_eq_minArcLength hC (by omega) (by omega) ((finRotate n)^[r.val + 1] i)]
            exact hr_val
          refine ⟨m₁ + m₂, pts, harc, hlen_opt, ?_⟩
          rw [arcUsedVertices_eq_endpoints_union_inter hC hkn harc, hinter, ← hu₁, ← hu₂,
            arcUsedVertices_eq_endpoints_union_inter hC (by omega) harc₁,
            arcUsedVertices_eq_endpoints_union_inter hC (by omega) harc₂]
          have hrot : (finRotate n)^[k' + 2 - r.val] ((finRotate n)^[r.val + 1] i) =
              (finRotate n)^[k' + 3] i := by
            rw [← Function.iterate_add_apply, add_comm, hsum_k]
          rw [hrot]
          ext v; simp [or_comm, or_left_comm]
        · obtain ⟨hval, hL⟩ := type0ArcLength_eq_some_iff.mp ht0
          obtain ⟨harc, hlen, hinter⟩ := isBoundaryArc_arcType0Point hC hkn hval
          refine ⟨k' + 2, _, harc, hlen.trans hL.symm, ?_⟩
          rw [arcUsedVertices_eq_endpoints_union_inter hC hkn harc, hinter, Finset.union_empty]
      · rintro ⟨m, pts, hpts, hopt, rfl⟩
        by_cases hno : intermediateUsedVertices C i (k' + 3) pts = ∅
        · right
          refine ⟨?_, ?_⟩
          · rw [← hopt]
            exact type0ArcLength_eq_some_of_optimal_no_inter hC (by omega) hkn hpts hopt hno
          · rw [arcUsedVertices_eq_endpoints_union_inter hC hkn hpts, hno, Finset.union_empty]
        · left
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hno
          obtain ⟨⟨u, hu1, huk, rfl⟩, ⟨t₀, ht₀⟩⟩ := mem_intermediateUsedVertices_iff.mp hv
          obtain ⟨m₁, m₂, pts₁, pts₂, harc₁, harc₂, hlen, hinter⟩ :=
            isBoundaryArc_split hC hkn hu1 huk hpts ht₀
          let r : Fin (k' + 2) := ⟨u - 1, by omega⟩
          have hr1 : r.val + 1 = u := by dsimp only [r]; omega
          have hr2 : k' + 2 - r.val = k' + 3 - u := by dsimp only [r]; omega
          have hdp1 : perimDP o C u i = minArcLength C i u :=
            perimDP_eq_minArcLength hC hu1 (by omega) i
          have hdp2 : perimDP o C (k' + 3 - u) ((finRotate n)^[u] i) =
              minArcLength C ((finRotate n)^[u] i) (k' + 3 - u) :=
            perimDP_eq_minArcLength hC (by omega) (by omega) ((finRotate n)^[u] i)
          have hle1 : minArcLength C i u ≤ chainLength pts₁ := minArcLength_le harc₁
          have hle2 : minArcLength C ((finRotate n)^[u] i) (k' + 3 - u) ≤ chainLength pts₂ :=
            minArcLength_le harc₂
          have hV_le_split : minArcLength C i (k' + 3) ≤ splitRes.1 := by
            rw [hV_eq]
            cases type0ArcLength o C i (k' + 3) with
            | none => exact le_rfl
            | some L => exact min_le_left _ _
          have hsplit_le_r : splitRes.1 ≤ vals r := by
            rw [hsplit_fst]; exact Finset.inf'_le vals (Finset.mem_univ r)
          have hval_r : vals r =
              minArcLength C i u + minArcLength C ((finRotate n)^[u] i) (k' + 3 - u) := by
            dsimp only [vals]; rw [hr1, hr2, hdp1, hdp2]
          have hopt1 : chainLength pts₁ = minArcLength C i u := by linarith
          have hopt2 : chainLength pts₂ = minArcLength C ((finRotate n)^[u] i) (k' + 3 - u) := by
            linarith
          have hval_eq : vals r = minArcLength C i (k' + 3) := by linarith
          have hS₁ : arcUsedVertices C pts₁ ∈ (optimalPerimArcDecisionTree o C u i).usedSets :=
            (ih u (by omega) hu1 (by omega) i (arcUsedVertices C pts₁)).mpr
              ⟨m₁, pts₁, harc₁, hopt1, rfl⟩
          have hS₂ : arcUsedVertices C pts₂ ∈
              (optimalPerimArcDecisionTree o C (k' + 3 - u) ((finRotate n)^[u] i)).usedSets :=
            (ih (k' + 3 - u) (by omega) (by omega) (by omega) ((finRotate n)^[u] i)
              (arcUsedVertices C pts₂)).mpr ⟨m₂, pts₂, harc₂, hopt2, rfl⟩
          refine ⟨r, hval_eq, ?_⟩
          simp only [trees, PerimArcDecisionTree.usedSets_split, Finset.mem_image,
            Finset.mem_product]
          rw [hr1, hr2]
          refine ⟨(arcUsedVertices C pts₁, arcUsedVertices C pts₂), ⟨hS₁, hS₂⟩, ?_⟩
          rw [arcUsedVertices_eq_endpoints_union_inter hC hkn hpts, hinter,
            arcUsedVertices_eq_endpoints_union_inter hC (by omega) harc₁,
            arcUsedVertices_eq_endpoints_union_inter hC (by omega) harc₂]
          have hrot : (finRotate n)^[k' + 3 - u] ((finRotate n)^[u] i) =
              (finRotate n)^[k' + 3] i := by
            rw [← Function.iterate_add_apply, add_comm, Nat.add_sub_of_le (by omega)]
          rw [hrot]
          ext w; simp [or_comm, or_left_comm]

/-- **Remark 6 — Decision-tree soundness and completeness for `(i, k)`**
(``, lines 344–346): for every `1 ≤ k ≤ n` and `i : Fin n`, a vertex set
`S : Finset (Fin n)` belongs to `(optimalPerimArcDecisionTree o C k i).usedSets` iff it is the
used-vertex set `arcUsedVertices C pts` of an optimal admissible boundary arc for `(i, k)`
achieving `minArcLength C i k`. -/
theorem mem_usedSets_optimalPerimArcDecisionTree_of_span {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (S : Finset (Fin n)) :
    S ∈ (optimalPerimArcDecisionTree o C k i).usedSets ↔
      ∃ (m : ℕ) (pts : Fin (m + 1) → E),
        IsBoundaryArc C i k pts ∧ chainLength pts = minArcLength C i k ∧
        arcUsedVertices C pts = S :=
  usedSets_optimalPerimArcDecisionTree_spec hC k hk1 hkn i S

/-- **Remark 6 — Closed-arc specialization (`k = n`)**: for `5 ≤ n` and `i : Fin n`, a vertex set
`S : Finset (Fin n)` belongs to `(optimalPerimArcDecisionTree o C n i).usedSets` iff it is
realized as `arcUsedVertices C pts` by an optimal closed boundary arc for `(i, n)` achieving
`minArcLength C i n`. -/
theorem mem_usedSets_optimalPerimArcDecisionTree {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (i : Fin n) (S : Finset (Fin n)) :
    S ∈ (optimalPerimArcDecisionTree o C n i).usedSets ↔
      ∃ (m : ℕ) (pts : Fin (m + 1) → E),
        IsBoundaryArc C i n pts ∧ chainLength pts = minArcLength C i n ∧
        arcUsedVertices C pts = S :=
  mem_usedSets_optimalPerimArcDecisionTree_of_span hC (by omega) le_rfl i S

/-- Exact membership characterization for the combined decision tree
`optimalUsedPerimDecisionTree o C`. -/
theorem mem_usedSets_optimalUsedPerimDecisionTree {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (S : Finset (Fin n)) :
    S ∈ (optimalUsedPerimDecisionTree o C).usedSets ↔
      ∃ i : Fin n, minArcLength C i n = minUsedPerimeter C ∧
        S ∈ (optimalPerimArcDecisionTree o C n i).usedSets := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  rw [optimalUsedPerimDecisionTree_def]
  dsimp only
  rw [mem_usedSets_foldMinPerimTree_iff, foldMinPerimTree_fst]
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun r : Fin ((n - 1) + 1) ↦
      perimDP o C n (e r)) = minUsedPerimeter C := by
    rw [minUsedPerimeter_eq_perimDP hC]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hle := Finset.inf'_le (fun r : Fin ((n - 1) + 1) ↦ perimDP o C n (e r))
        (Finset.mem_univ (e.symm i))
      rwa [Equiv.apply_symm_apply] at hle
    · refine Finset.le_inf' _ _ fun r _ ↦ Finset.inf'_le (fun i : Fin n ↦ perimDP o C n i)
        (Finset.mem_univ (e r))
  rw [hinf]
  constructor
  · rintro ⟨r, hr, hS⟩
    refine ⟨e r, ?_, hS⟩
    rwa [← perimDP_eq_minArcLength hC (by omega) le_rfl (e r)]
  · rintro ⟨i, hi, hS⟩
    refine ⟨e.symm i, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply, perimDP_eq_minArcLength hC (by omega) le_rfl i]
      exact hi
    · rw [Equiv.apply_symm_apply]; exact hS

/-- **Remark 6 — Full cyclic-sequence characterization** (``,
lines 344–346): for every cyclic sequence `s ≠ allUnusedSeq n`, there exists a minimum-perimeter
inscribed polygon `Q ∈ F(C)` with `cyclicSeq C Q = s` iff $p_1(C) = p(C)$ and the used-vertex set
`usedFinsetOfSeq s` belongs to `(optimalUsedPerimDecisionTree o C).usedSets`. -/
theorem exists_minPerimeter_cyclicSeq_iff_mem_optimalUsedPerimDecisionTree {n : ℕ} [NeZero n]
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hne : s ≠ allUnusedSeq n) :
    (∃ (m : ℕ) (Q : Polygon E m), IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s) ↔
      minUsedPerimeter C = minInscribedPerimeter o C ∧
        usedFinsetOfSeq s ∈ (optimalUsedPerimDecisionTree o C).usedSets := by
  rw [mem_usedSets_optimalUsedPerimDecisionTree hC hn]
  constructor
  · rintro ⟨m, Q, hQ_min, rfl⟩
    have hQp_eq : Q.perimeter = minInscribedPerimeter o C :=
      (isMinPerimeterInscribed_iff.mp hQ_min).2
    have hex_i : ∃ i : Fin n, cyclicSeq C Q i = .used := by
      by_contra hnot; push Not at hnot
      apply hne; funext i; rw [allUnusedSeq_apply]
      exact VertexStatus.ne_used_iff.mp (hnot i)
    obtain ⟨i, hi⟩ := hex_i
    have hmem : C i ∈ Q.vertexSet := cyclicSeq_apply_eq_used_iff.mp hi
    have hbd : Q.vertexSet ⊆ C.boundary ℝ := hQ_min.vertexSet_subset_boundary hC hn
    obtain ⟨-, hbuild⟩ := exists_isBoundaryArc_of_inscribed_used hC hn hQ_min.isInscribedIn hmem
    obtain ⟨m', pts, harc, hlen, hrng⟩ := hbuild hbd
    have hp1 : minUsedPerimeter C = minInscribedPerimeter o C :=
      le_antisymm
        (hQp_eq ▸ minUsedPerimeter_le_perimeter_of_ne_allUnused hC hn hQ_min.isInscribedIn hne)
        (minInscribedPerimeter_le_minUsedPerimeter hC hn)
    have harc_eq : minArcLength C i n = minUsedPerimeter C := by
      have h1 : minUsedPerimeter C ≤ minArcLength C i n := minUsedPerimeter_le C i
      have h2 : minArcLength C i n ≤ chainLength pts := minArcLength_le harc
      have h3 : chainLength pts = minUsedPerimeter C := by rw [hlen, hQp_eq, hp1]
      linarith
    have hused_eq : arcUsedVertices C pts = usedFinsetOfSeq (cyclicSeq C Q) := by
      ext v
      simp only [mem_arcUsedVertices_iff, mem_usedFinsetOfSeq_iff, cyclicSeq_apply_eq_used_iff,
        hrng]
    refine ⟨hp1, i, harc_eq, (mem_usedSets_optimalPerimArcDecisionTree hC hn i _).mpr ?_⟩
    exact ⟨m', pts, harc, by rw [hlen, hQp_eq, ← hp1, ← harc_eq], hused_eq⟩
  · rintro ⟨hp1, i, harc_eq, hmem⟩
    obtain ⟨m', pts, harc, hlen, hused⟩ :=
      (mem_usedSets_optimalPerimArcDecisionTree hC hn i _).mp hmem
    obtain ⟨m, Q, hQ, hQp, hQv⟩ := exists_inscribed_of_isBoundaryArc hC hn harc
    have hQ_min : IsMinPerimeterInscribed o C Q := by
      rw [isMinPerimeterInscribed_iff]
      refine ⟨hQ, le_antisymm ?_ (minInscribedPerimeter_le hQ)⟩
      calc Q.perimeter ≤ chainLength pts := hQp
        _ = minArcLength C i n := hlen
        _ = minUsedPerimeter C := harc_eq
        _ = minInscribedPerimeter o C := hp1
    have hseq : cyclicSeq C Q = s := by
      funext v
      have hiff : cyclicSeq C Q v = .used ↔ s v = .used := by
        rw [hQv v, ← mem_arcUsedVertices_iff, hused, mem_usedFinsetOfSeq_iff]
      cases hq : cyclicSeq C Q v <;> cases hs : s v
      · rfl
      · exact absurd (hiff.mp hq) (by rw [hs]; decide)
      · exact absurd (hiff.mpr hs) (by rw [hq]; decide)
      · rfl
    exact ⟨m, Q, hQ_min, hseq⟩

/-- Even-`n` specialization of Remark 6: when `Even n` (`5 ≤ n`), a cyclic sequence
`s ≠ allUnusedSeq n` is realized by some `Q ∈ F(C)` iff
`usedFinsetOfSeq s ∈ (optimalUsedPerimDecisionTree o C).usedSets`. -/
theorem exists_minPerimeter_cyclicSeq_iff_of_even {n : ℕ} [NeZero n] {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (heven : Even n)
    {s : Fin n → VertexStatus} (hne : s ≠ allUnusedSeq n) :
    (∃ (m : ℕ) (Q : Polygon E m), IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s) ↔
      usedFinsetOfSeq s ∈ (optimalUsedPerimDecisionTree o C).usedSets := by
  rw [exists_minPerimeter_cyclicSeq_iff_mem_optimalUsedPerimDecisionTree hC hn hne,
    minInscribedPerimeter_eq_minUsedPerimeter_of_even hC hn heven, eq_self_iff_true, true_and]

end DecisionTree

end Papers.arxiv_2101_03061
