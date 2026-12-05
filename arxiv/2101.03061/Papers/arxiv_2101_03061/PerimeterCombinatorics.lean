module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterStructure

import Papers.arxiv_2101_03061.PerimeterCalibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Characterization of Minimum-Perimeter Inscribed Convex Polygons

Complete combinatorial characterization of the cyclic vertex-status sequences
$s \in \{U, N\}^n$ ($n \ge 5$) realized by a minimum-perimeter convex polygon inscribed in some
strictly positively convex $n$-gon $C$, formalizing Subsection 3.2
(``, Theorem 4 / ``) of Ködmön and Lángi
(`arXiv:2101.03061`).

The reverse direction is proved uniformly for all $n \ge 5$ and every `NoThreeConsecUsed` sequence
(including $s = NN\dots N$, $k \ge 3$, and $k = 2$) by a regular-$m$-gon Cauchy-Schwarz normal
calibration argument applied to the perturbed circumscribed polygon constructed in
`Papers.arxiv_2101_03061.PerimeterCalibration`, which simultaneously yields strict uniqueness of
the minimizer up to convex hull whenever $s \ne NN\dots N$.

## Main declarations

* `IsPerimRealizable`: predicate stating that a cyclic sequence `s : Fin n → VertexStatus` is
  realized by some minimum-perimeter convex polygon inscribed in a strictly positively convex
  `n`-gon `C`.
* `isPerimRealizable_def`, `isPerimRealizable_iff`: definitional unfolding API for
  `IsPerimRealizable`.
* `IsPerimRealizable.noThreeConsecUsed`: necessity of `NoThreeConsecUsed s` for `5 ≤ n`.
* `exists_minPerimeterInscribed_of_noThreeConsecUsed`: uniform calibration construction realizing
  any `NoThreeConsecUsed` sequence (`5 ≤ n`), with uniqueness whenever `s ≠ allUnusedSeq n`.
* `exists_unique_minPerimeterInscribed_of_noThreeConsecUsed_ne_allUnused`: specialization of the
  uniqueness realization for `s ≠ allUnusedSeq n`.
* `thm_perim_comb`: full equivalence `IsPerimRealizable o s ↔ NoThreeConsecUsed s` for `5 ≤ n`.

## Source correspondence

* `arxiv_re_revised.tex`, Subsection 3.2
  (``, Theorem 4 (``), lines 349–387):
  - Necessity: `IsPerimRealizable.noThreeConsecUsed`.
  - Theorem 4 (``): `thm_perim_comb`,
    `exists_minPerimeterInscribed_of_noThreeConsecUsed`.
  - Uniqueness for `s ≠ allUnusedSeq n`:
    `exists_unique_minPerimeterInscribed_of_noThreeConsecUsed_ne_allUnused`.

## Formalization notes

* Line 249 of Section 3.1 asserts that if `s(Q)` contains `k` `U`s then `Q` has `n - k` vertices;
  `line249_vertex_count_counterexample` constructs an `n = 5` minimum-perimeter inscribed polygon
  with `k = 3` and `m = 3 ≠ 5 - 3`.
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Realizability Predicate and Forward Direction -/

section RealizableDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- A cyclic sequence `s : Fin n → VertexStatus` is **perimeter-realizable** (relative to `o`) if
there exist a strictly positively convex `n`-gon `C` and a minimum-perimeter convex polygon `Q`
inscribed in `C` with `cyclicSeq C Q = s`. -/
def IsPerimRealizable (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (s : Fin n → VertexStatus) : Prop :=
  ∃ (C : Polygon E n) (m : ℕ) (Q : Polygon E m),
    C.IsStrictlyPosConvex o ∧ IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s

/-- Definitional unfolding of `IsPerimRealizable`. -/
theorem isPerimRealizable_def (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (s : Fin n → VertexStatus) :
    IsPerimRealizable o s ↔
      ∃ (C : Polygon E n) (m : ℕ) (Q : Polygon E m),
        C.IsStrictlyPosConvex o ∧ IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s :=
  Iff.rfl

/-- Characterization equivalence for `IsPerimRealizable`. -/
@[grind =] theorem isPerimRealizable_iff {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {s : Fin n → VertexStatus} :
    IsPerimRealizable o s ↔
      ∃ (C : Polygon E n) (m : ℕ) (Q : Polygon E m),
        C.IsStrictlyPosConvex o ∧ IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s :=
  Iff.rfl

/-- Necessity direction of Theorem 4 (``): every perimeter-realizable cyclic
sequence for `5 ≤ n` contains no three consecutive `.used` entries. -/
theorem IsPerimRealizable.noThreeConsecUsed {o : Orientation ℝ E (Fin 2)} {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hs : IsPerimRealizable o s) : NoThreeConsecUsed s := by
  obtain ⟨C, _, Q, hC, hQ, rfl⟩ := hs
  exact hQ.noThreeConsecUsed hC hn

end RealizableDef

/-! ### Section 2: Polygonal Triangle Inequality and Cauchy-Schwarz Normal Calibration -/

section NormalCalibration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma iterate_rotate_apply_pc {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) (k : Fin m) :
    (Polygon.rotate^[r] Q) k = Q ((finRotate m)^[r] k) := by
  induction r generalizing Q with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, ih, rotate_apply, Function.iterate_succ_apply']

private lemma perimeter_iterate_rotate_pc {F : Type*} [PseudoMetricSpace F] {m : ℕ}
    (Q : Polygon F m) (r : ℕ) : (Polygon.rotate^[r] Q).perimeter = Q.perimeter := by
  induction r generalizing Q <;> simp [Function.iterate_succ_apply, perimeter_rotate, *]

private lemma vertexSet_iterate_rotate_pc {P : Type*} {m : ℕ} (Q : Polygon P m) (r : ℕ) :
    (Polygon.rotate^[r] Q).vertexSet = Q.vertexSet := by
  induction r generalizing Q <;> simp [Function.iterate_succ_apply, vertexSet_rotate, *]

private lemma isStrictlyPosConvex_iterate_rotate_pc [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {m : ℕ} (r : ℕ) (Q : Polygon E m) :
    (Polygon.rotate^[r] Q).IsStrictlyPosConvex o ↔ Q.IsStrictlyPosConvex o := by
  induction r generalizing Q <;> simp [Function.iterate_succ_apply, *]

private lemma exists_strictMono_boundaryCoord_on_bd [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {n m : ℕ} {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hQ : Q.IsStrictlyPosConvex o)
    (hne : ∃ j : Fin m, Q j ∈ C.boundary ℝ) :
    ∃ r : ℕ, ∀ ⦃a b : Fin m⦄, (Polygon.rotate^[r] Q) a ∈ C.boundary ℝ →
      (Polygon.rotate^[r] Q) b ∈ C.boundary ℝ → a < b →
      boundaryCoord C ((Polygon.rotate^[r] Q) a) < boundaryCoord C ((Polygon.rotate^[r] Q) b) := by
  classical
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  have hm3 := hQ.three_le; have : NeZero m := ⟨by omega⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun j ↦ Q j ∈ C.boundary ℝ)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image S
    (fun j : Fin m ↦ boundaryCoord C (Q j)) hSne
  refine ⟨j₀.val, fun a b ha_bd hb_bd hab ↦ ?_⟩
  let Q₀ := Polygon.rotate^[j₀.val] Q
  have hQ₀ : Q₀.IsStrictlyPosConvex o := (isStrictlyPosConvex_iterate_rotate_pc j₀.val Q).mpr hQ
  have h0_bd : Q₀ 0 ∈ C.boundary ℝ := by
    rw [iterate_rotate_apply_pc, show (finRotate m)^[j₀.val] (0 : Fin m) = j₀ from Fin.ext (by
      rw [val_iterate_finRotate_cal, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j₀.isLt])]
    exact (Finset.mem_filter.mp hj₀_mem).2
  have h0_min : ∀ k : Fin m, Q₀ k ∈ C.boundary ℝ →
      boundaryCoord C (Q₀ 0) ≤ boundaryCoord C (Q₀ k) := fun k hk ↦ by
    rw [iterate_rotate_apply_pc, iterate_rotate_apply_pc,
      show (finRotate m)^[j₀.val] (0 : Fin m) = j₀ from Fin.ext (by
        rw [val_iterate_finRotate_cal, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j₀.isLt])]
    exact hj₀_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [iterate_rotate_apply_pc] at hk⟩)
  have hne_bc : ∀ {x y : Fin m}, Q₀ x ∈ C.boundary ℝ → Q₀ y ∈ C.boundary ℝ → x ≠ y →
      boundaryCoord C (Q₀ x) ≠ boundaryCoord C (Q₀ y) := fun hx hy hxy heq ↦ by
    have hp := congrArg C.boundaryParam heq
    rw [boundaryParam_boundaryCoord C hx, boundaryParam_boundaryCoord C hy] at hp
    exact hxy (hQ₀.injective hp)
  rcases eq_or_lt_of_le (Nat.zero_le a.val) with ha0 | ha_pos
  · have ha_eq : a = 0 := Fin.ext (by simpa using ha0.symm)
    rw [ha_eq]
    exact lt_of_le_of_ne (h0_min b hb_bd) (hne_bc h0_bd hb_bd (ha_eq ▸ hab.ne))
  · by_contra hle; push Not at hle
    have hlt : boundaryCoord C (Q₀ b) < boundaryCoord C (Q₀ a) :=
      lt_of_le_of_ne hle (hne_bc hb_bd ha_bd hab.ne')
    have h0b : boundaryCoord C (Q₀ 0) < boundaryCoord C (Q₀ b) :=
      lt_of_le_of_ne (h0_min b hb_bd) (hne_bc h0_bd hb_bd (by
        intro h; have := congrArg Fin.val h; rw [Fin.val_zero] at this
        have := Fin.lt_def.mp hab; omega))
    have hnn := IsStrictlyPosConvex.areaForm_boundaryParam_sub_nonneg hC h0b.le hlt.le (by
      linarith [(boundaryCoord_mem_Ico C ha_bd).2, (boundaryCoord_mem_Ico C h0_bd).1])
    rw [boundaryParam_boundaryCoord C h0_bd, boundaryParam_boundaryCoord C hb_bd,
      boundaryParam_boundaryCoord C ha_bd, o.areaForm_swap] at hnn
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, (Nat.sub_add_cancel hm3).symm⟩
    linarith [hQ₀.areaForm_vsub_zero_pos ha_pos hab]

omit [InnerProductSpace ℝ E] in
private lemma sum_dist_monotone_le_perimeter {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (P : Polygon E m) {f : Fin L → Fin m} (hf : Monotone f) :
    ∑ l : Fin L, dist (P (f l)) (P (f (finRotate L l))) ≤ P.perimeter := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  let step : ℕ → ℝ := fun k ↦ dist (P (Fin.ofNat m k)) (P (Fin.ofNat m (k + 1)))
  let D : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, step i
  have hstep_rot : ∀ i : Fin m, step i.val = P.edgeLength i := fun i ↦ by
    rw [edgeLength_def]; dsimp only [step]
    have h1 : Fin.ofNat m i.val = i := Fin.ext (by simp)
    have h2 : Fin.ofNat m (i.val + 1) = finRotate m i := Fin.ext (by
      rw [finRotate_val_eq_cal]; simp)
    rw [h1, h2]
  have hDm : D m = P.perimeter := by
    rw [perimeter_def]; dsimp only [D]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ hstep_rot i
  have hstep_per : ∀ k : ℕ, step (k + m) = step k := fun k ↦ by
    dsimp only [step]
    have h1 : Fin.ofNat m (k + m) = Fin.ofNat m k := Fin.ext (by simp [Nat.add_mod_right])
    have h2 : Fin.ofNat m (k + m + 1) = Fin.ofNat m (k + 1) := Fin.ext (by
      simp [show k + m + 1 = (k + 1) + m by omega, Nat.add_mod_right])
    rw [h1, h2]
  have hD_per : ∀ k : ℕ, D (k + m) = D k + P.perimeter := fun k ↦ by
    induction k with
    | zero => simpa [D] using hDm
    | succ k ih =>
      dsimp only [D] at ih ⊢
      rw [show k + 1 + m = (k + m) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, hstep_per]; ring
  have hdist_le : ∀ a b : ℕ, a ≤ b →
      dist (P (Fin.ofNat m a)) (P (Fin.ofNat m b)) ≤ D b - D a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      have htri := dist_triangle (P (Fin.ofNat m a)) (P (Fin.ofNat m (a + d)))
        (P (Fin.ofNat m (a + d + 1)))
      have hDsucc : D (a + (d + 1)) = D (a + d) + step (a + d) := by
        dsimp only [D]; rw [← add_assoc, Finset.sum_range_succ]
      rw [hDsucc]; dsimp only [step] at *; rw [← add_assoc]; linarith
  have hterm : ∀ l : Fin L, dist (P (f l)) (P (f (finRotate L l))) ≤
      D (f (finRotate L l)).val - D (f l).val +
        if l.val + 1 = L then P.perimeter else 0 := fun l ↦ by
    have hfl : Fin.ofNat m (f l).val = f l := Fin.ext (by simp)
    by_cases hlast : l.val + 1 = L
    · have hrot0 : finRotate L l = 0 := Fin.ext (by
        rw [finRotate_val_eq_cal, hlast, Nat.mod_self, Fin.val_zero])
      have hfl0 : Fin.ofNat m ((f 0).val + m) = f 0 := Fin.ext (by
        simp [Nat.add_mod_right, Nat.mod_eq_of_lt (f 0).isLt])
      have hle : (f l).val ≤ (f 0).val + m := by have := (f l).isLt; omega
      have h1 := hdist_le (f l).val ((f 0).val + m) hle
      rw [hfl, hfl0, hD_per] at h1
      simp only [hlast, ↓reduceIte, hrot0]; linarith
    · have hlt : l.val + 1 < L := by have := l.isLt; omega
      have hle : l ≤ finRotate L l := Fin.le_def.mpr (by
        rw [finRotate_val_eq_cal, Nat.mod_eq_of_lt hlt]; omega)
      have hf_le : (f l).val ≤ (f (finRotate L l)).val := Fin.le_def.mp (hf hle)
      have h1 := hdist_le (f l).val (f (finRotate L l)).val hf_le
      have hfr : Fin.ofNat m (f (finRotate L l)).val = f (finRotate L l) :=
        Fin.ext (by simp)
      rw [hfl, hfr] at h1
      simp only [hlast, ↓reduceIte, add_zero]; exact h1
  calc ∑ l : Fin L, dist (P (f l)) (P (f (finRotate L l)))
      ≤ ∑ l : Fin L, (D (f (finRotate L l)).val - D (f l).val +
          if l.val + 1 = L then P.perimeter else 0) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = (∑ l : Fin L, D (f (finRotate L l)).val - ∑ l : Fin L, D (f l).val) +
          ∑ l : Fin L, (if l.val + 1 = L then P.perimeter else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = P.perimeter := by
        rw [Equiv.sum_comp (finRotate L) (fun l ↦ D (f l).val), sub_self, zero_add]
        have huniq : Finset.univ.filter (fun l : Fin L ↦ l.val + 1 = L) =
            {⟨L - 1, by omega⟩} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [← Finset.sum_filter, huniq, Finset.sum_singleton]

private lemma calUnit_symm_eq (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hU : NoThreeConsecUsed s) (l : Fin (calEdgeSet s).card) :
    calUnit b hn s ((finRotate _).symm l) =
      if calIsRightU1 s ((calEdgeSet s).orderEmbOfFin rfl l) then
        calT b (calSlotSet s).card (calEdgeSlot hn s l)
      else calW b (calSlotSet s).card ((finRotate _).symm (calEdgeSlot hn s l)) := by
  classical
  rw [calUnit_def]
  have hiff := calIsLeftU1_symm_iff_isRightU1 hn hU l
  split_ifs with h1 h2 h2
  · obtain ⟨-, hslot⟩ := calEdgeSlot_finRotate_of_isLeftU1 hn hU ((finRotate _).symm l) h1
    rw [(finRotate _).apply_symm_apply] at hslot; rw [hslot]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · have hslot := calEdgeSlot_finRotate_of_not_isLeftU1 hn hU ((finRotate _).symm l) h1
    rw [(finRotate _).apply_symm_apply] at hslot
    rw [show calEdgeSlot hn s ((finRotate _).symm l) = (finRotate _).symm (calEdgeSlot hn s l) from
      (finRotate _).eq_symm_apply.mpr hslot.symm]

private lemma cal_pointwise_bound (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hU : NoThreeConsecUsed s) (l : Fin (calEdgeSet s).card)
    {y : E} (hy : y ∈ (calPoly b hn s).edgeSet ℝ ((calEdgeSet s).orderEmbOfFin rfl l)) :
    0 ≤ ⟪y - calQ b (calSlotSet s).card (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate _).symm l) - calUnit b hn s l⟫ ∧
    (s ((calSlotSet s).orderEmbOfFin rfl (calEdgeSlot hn s l)) = .used →
      ⟪y - calQ b (calSlotSet s).card (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate _).symm l) - calUnit b hn s l⟫ = 0 →
      y = calQ b (calSlotSet s).card (calEdgeSlot hn s l)) := by
  classical
  set m := (calSlotSet s).card
  set eS := (calSlotSet s).orderEmbOfFin rfl
  set eC := (calEdgeSet s).orderEmbOfFin rfl
  set j := eC l
  set r := calEdgeSlot hn s l
  have hm : 3 ≤ m := three_le_card_calSlotSet hn s
  obtain ⟨_, _, hsin0, hsin1, _, _, _, _, _, h1mcos⟩ := calDelta_bounds hm
  obtain ⟨hε0, -, hε_le⟩ := calEps_bounds hm
  have hj : j ∈ calEdgeSet s := Finset.orderEmbOfFin_mem (calEdgeSet s) rfl l
  rw [mem_calEdgeSet_iff] at hj
  rw [edgeSet_eq_image_edgePath] at hy
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
  have hline : (calPoly b hn s).edgePath ℝ j t =
      (1 - t) • calPoly b hn s j + t • calPoly b hn s (finRotate n j) := by
    change AffineMap.lineMap _ _ t = _; rw [AffineMap.lineMap_apply_module]
  rw [hline, calUnit_symm_eq b hn hU l, calUnit_def]
  have hseg_nn : ∀ (a c d : E), 0 ≤ ⟪a - calQ b m r, d⟫ → 0 ≤ ⟪c - calQ b m r, d⟫ →
      0 ≤ ⟪(1 - t) • a + t • c - calQ b m r, d⟫ := fun a c d ha hc ↦ by
    have hsub : (1 - t) • a + t • c - calQ b m r =
        (1 - t) • (a - calQ b m r) + t • (c - calQ b m r) := by module
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  have hj0_or : s j = .used ∨ s j = .unused := by cases s j <;> simp
  have hj1_or : s (finRotate n j) = .used ∨ s (finRotate n j) = .unused := by
    cases s (finRotate n j) <;> simp
  rcases hj0_or with hj0 | hj0 <;> rcases hj1_or with hj1 | hj1
  · exact (hj ⟨hj0, hj1⟩).elim
  · -- Case (U, N): edge q_r → v_r, U1-Right or UR
    have hr_eq : r = calSlotIdx hn s j := by
      dsimp only [r]; rw [calEdgeSlot_def, calEdgeSlotOf_def]
      change (if s j = .unused ∧ s (finRotate n j) = .used then _ else _) = _
      simp [hj0]; rfl
    have hri : eS r = j :=
      hr_eq ▸ calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s j).mpr (Or.inl hj0))
    have hCj : calPoly b hn s j = calQ b m r := by
      rw [calPoly_apply_used b hn hj0, hr_eq]
    have hCj1 : calPoly b hn s (finRotate n j) = calVert b s r := by
      rw [calPoly_apply_unused b hn hj1, (finRotate n).symm_apply_apply, hr_eq]
    have hnot_lu : ¬calIsLeftU1 s j := fun ⟨h0, _, _⟩ ↦ by rw [hj0] at h0; cases h0
    rw [hCj, hCj1, ite_eq_right_iff.mpr fun h ↦ (hnot_lu h).elim]
    have hlin : (1 - t) • calQ b m r + t • calVert b s r - calQ b m r =
        t • (calVert b s r - calQ b m r) := by module
    rw [hlin, real_inner_smul_left]
    by_cases hru : calIsRightU1 s j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hru).elim, calT_sub_calW b hm r]
      have hsign : calSlotSign s r = -1 := by
        rw [calSlotSign_def]; dsimp only
        rw [hri, hj0, hj1, hru.1]; simp
      have hpos : 0 < ⟪calVert b s r - calQ b m r,
          Real.sin (calDelta m) • calQ b m r + (1 - Real.cos (calDelta m)) • calT b m r⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_sub_left, inner_sub_left, inner_calVert_q b hn s r, hsign,
          calQ_def, calT_def, inner_calRegVec, inner_calRegVec, sub_self, Real.cos_zero,
          show calAngle m r + Real.pi / 2 - calAngle m r = Real.pi / 2 by ring,
          Real.cos_pi_div_two, sub_zero]
        have hα2 := (calVert_t_pos_bounds b hn s r).1
        rw [calT_def] at hα2
        have h1 : Real.sin (calDelta m) ^ 3 / 4 ≤
            (1 - Real.cos (calDelta m)) * ⟪calVert b s r,
              calRegVec b (calAngle m r + Real.pi / 2)⟫ := by nlinarith
        have h2 : calEps m * Real.sin (calDelta m) ≤ Real.sin (calDelta m) ^ 3 / 8 := by nlinarith
        nlinarith [pow_pos hsin0 3]
      refine ⟨mul_nonneg ht0 hpos.le, fun _ hzero ↦ ?_⟩
      have ht_eq : t = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
      subst ht_eq; simp; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (hru h).elim, calW_prev_sub_calW b hm r]
      have hsign : calSlotSign s r = 1 := by
        rw [calSlotSign_def]; dsimp only
        rw [hri, hj0, hj1]; simp only [reduceCtorEq, ↓reduceIte, and_true]
        split_ifs with hp
        · exfalso; exact hru ⟨hp, hj0, hj1⟩
        · rfl
      have hpos : 0 < ⟪calVert b s r - calQ b m r, (2 * Real.sin (calDelta m)) • calQ b m r⟫ := by
        rw [real_inner_smul_right, inner_sub_left, inner_calVert_q b hn s r, hsign,
          calQ_def, inner_calRegVec, sub_self, Real.cos_zero]; nlinarith
      refine ⟨mul_nonneg ht0 hpos.le, fun _ hzero ↦ ?_⟩
      have ht_eq : t = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
      subst ht_eq; simp; rfl
  · -- Case (N, U): edge v_{r-1} → q_r, U1-Left or UL
    have hr_eq : r = calSlotIdx hn s (finRotate n j) := by
      dsimp only [r]; rw [calEdgeSlot_def, calEdgeSlotOf_def]
      change (if s j = .unused ∧ s (finRotate n j) = .used then _ else _) = _
      simp only [hj0, hj1, and_self, ↓reduceIte]; rfl
    have hri : eS r = finRotate n j :=
      hr_eq ▸ calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s _).mpr (Or.inl hj1))
    have hp := (calSlotIdx_prev_of_unused hn s hj0).2 hj1
    have hCj : calPoly b hn s j = calVert b s ((finRotate m).symm r) := by
      rw [calPoly_apply_unused b hn hj0, hp, hr_eq]
    have hCj1 : calPoly b hn s (finRotate n j) = calQ b m r := by
      rw [calPoly_apply_used b hn hj1, hr_eq]
    have hnot_ru : ¬calIsRightU1 s j := fun ⟨_, h1, _⟩ ↦ by rw [hj0] at h1; cases h1
    rw [hCj, hCj1, ite_eq_right_iff.mpr fun h ↦ (hnot_ru h).elim]
    have hlin : (1 - t) • calVert b s ((finRotate m).symm r) + t • calQ b m r - calQ b m r =
        (1 - t) • (calVert b s ((finRotate m).symm r) - calQ b m r) := by module
    rw [hlin, real_inner_smul_left]
    by_cases hlu : calIsLeftU1 s j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hlu).elim, calW_prev_sub_calT b hm r]
      have hsign : calSlotSign s r = -1 := by
        rw [calSlotSign_def]; dsimp only
        rw [hri, hj1, (finRotate n).symm_apply_apply, hj0, hlu.2.2]; simp
      have hpos : 0 < ⟪calVert b s ((finRotate m).symm r) - calQ b m r,
          Real.sin (calDelta m) • calQ b m r - (1 - Real.cos (calDelta m)) • calT b m r⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          inner_sub_left, inner_sub_left, inner_calVert_prev_q b hn s r, hsign,
          calQ_def, calT_def, inner_calRegVec, inner_calRegVec, sub_self, Real.cos_zero,
          show calAngle m r + Real.pi / 2 - calAngle m r = Real.pi / 2 by ring,
          Real.cos_pi_div_two, sub_zero]
        have hα1 := (calVert_t_pos_bounds b hn s r).2
        rw [calT_def] at hα1
        have h1 : Real.sin (calDelta m) ^ 3 / 4 ≤
            (1 - Real.cos (calDelta m)) *
              (-⟪calVert b s ((finRotate m).symm r),
                calRegVec b (calAngle m r + Real.pi / 2)⟫) := by nlinarith
        have h2 : calEps m * Real.sin (calDelta m) ≤ Real.sin (calDelta m) ^ 3 / 8 := by nlinarith
        nlinarith [pow_pos hsin0 3]
      refine ⟨mul_nonneg (sub_nonneg.mpr ht1) hpos.le, fun _ hzero ↦ ?_⟩
      have ht_eq : t = 1 := by
        have := (mul_eq_zero.mp hzero).resolve_right hpos.ne'; linarith
      subst ht_eq; simp; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (hlu h).elim, calW_prev_sub_calW b hm r]
      have hsign : calSlotSign s r = 1 := by
        rw [calSlotSign_def]; dsimp only
        rw [hri, hj1, (finRotate n).symm_apply_apply, hj0]
        simp only [reduceCtorEq, ↓reduceIte, true_and]
        split_ifs with h2
        · exfalso; exact hlu ⟨hj0, hj1, h2⟩
        · rfl
      have hpos : 0 < ⟪calVert b s ((finRotate m).symm r) - calQ b m r,
          (2 * Real.sin (calDelta m)) • calQ b m r⟫ := by
        rw [real_inner_smul_right, inner_sub_left, inner_calVert_prev_q b hn s r, hsign,
          calQ_def, inner_calRegVec, sub_self, Real.cos_zero]
        nlinarith
      refine ⟨mul_nonneg (sub_nonneg.mpr ht1) hpos.le, fun _ hzero ↦ ?_⟩
      have ht_eq : t = 1 := by
        have := (mul_eq_zero.mp hzero).resolve_right hpos.ne'; linarith
      subst ht_eq; simp; rfl
  · -- Case (N, N): edge v_{r-1} → v_r, O slot (σ r = 0)
    have hr_eq : r = calSlotIdx hn s j := by
      dsimp only [r]; rw [calEdgeSlot_def, calEdgeSlotOf_def]
      change (if s j = .unused ∧ s (finRotate n j) = .used then _ else _) = _
      simp only [hj0, hj1, reduceCtorEq, and_false, ↓reduceIte]; rfl
    have hri : eS r = j :=
      hr_eq ▸ calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s j).mpr (Or.inr hj1))
    have hp := (calSlotIdx_prev_of_unused hn s hj0).1 hj1
    have hsign : calSlotSign s r = 0 := by
      rw [calSlotSign_def]; dsimp only
      change (if s (eS r) = .unused then _ else _) = _
      simp only [hri, hj0, ↓reduceIte]
    have hCj : calPoly b hn s j = calVert b s ((finRotate m).symm r) := by
      rw [calPoly_apply_unused b hn hj0, hp, hr_eq]
    have hCj1 : calPoly b hn s (finRotate n j) = calVert b s r := by
      rw [calPoly_apply_unused b hn hj1, (finRotate n).symm_apply_apply, hr_eq]
    have hnot_lu : ¬calIsLeftU1 s j := fun ⟨_, h1, _⟩ ↦ by rw [hj1] at h1; cases h1
    have hnot_ru : ¬calIsRightU1 s j := fun ⟨_, h1, _⟩ ↦ by rw [hj0] at h1; cases h1
    rw [hCj, hCj1, ite_eq_right_iff.mpr fun h ↦ (hnot_ru h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnot_lu h).elim, calW_prev_sub_calW b hm r]
    refine ⟨hseg_nn _ _ _ ?_ ?_, fun hu _ ↦ by rw [hri, hj0] at hu; cases hu⟩
    · rw [real_inner_smul_right, inner_sub_left, inner_calVert_prev_q b hn s r, hsign,
        calQ_def, inner_calRegVec, sub_self, Real.cos_zero]
      linarith
    · rw [real_inner_smul_right, inner_sub_left, inner_calVert_q b hn s r, hsign,
        calQ_def, inner_calRegVec, sub_self, Real.cos_zero]
      linarith

private lemma cal_baseline_sum_eq_perimeter (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → VertexStatus} (hU : NoThreeConsecUsed s) :
    ∑ l : Fin (calEdgeSet s).card,
      ⟪calQ b (calSlotSet s).card (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate _).symm l) - calUnit b hn s l⟫ = (calInner b s).perimeter := by
  classical
  set m := (calSlotSet s).card
  set L := (calEdgeSet s).card
  set eC := (calEdgeSet s).orderEmbOfFin rfl
  have hm : 3 ≤ m := three_le_card_calSlotSet hn s
  have hparts : ∑ l : Fin L, ⟪calQ b m (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ =
      ∑ l : Fin L, ⟪calQ b m (calEdgeSlot hn s (finRotate L l)) - calQ b m (calEdgeSlot hn s l),
        calUnit b hn s l⟫ := by
    simp_rw [inner_sub_right, inner_sub_left, Finset.sum_sub_distrib]
    congr 1
    rw [← Equiv.sum_comp (finRotate L) (fun l ↦
      ⟪calQ b m (calEdgeSlot hn s l), calUnit b hn s ((finRotate L).symm l)⟫)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [(finRotate L).symm_apply_apply]
  rw [hparts]
  have hterm : ∀ l : Fin L,
      ⟪calQ b m (calEdgeSlot hn s (finRotate L l)) - calQ b m (calEdgeSlot hn s l),
        calUnit b hn s l⟫ =
      if calIsLeftU1 s (eC l) then 0 else (calInner b s).edgeLength (calEdgeSlot hn s l) := by
    intro l
    rw [calUnit_def]
    split_ifs with hlu
    · rw [(calEdgeSlot_finRotate_of_isLeftU1 hn hU l hlu).2, sub_self, inner_zero_left]
    · rw [calEdgeSlot_finRotate_of_not_isLeftU1 hn hU l hlu, edgeLength_def, calInner_apply,
        calInner_apply, dist_eq_norm, norm_sub_rev]
      set r := calEdgeSlot hn s l
      have hsin0 : 0 < Real.sin (calDelta m) := (calDelta_bounds hm).2.2.1
      rw [calQ_next_sub_calQ b hm r, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith), calW_def, norm_calRegVec]; ring
  simp_rw [hterm]
  rw [perimeter_def]
  let T : Finset (Fin L) := Finset.univ.filter (fun l ↦ ¬calIsLeftU1 s (eC l))
  have hsumT : ∑ l : Fin L, (if calIsLeftU1 s (eC l) then (0 : ℝ) else
        (calInner b s).edgeLength (calEdgeSlot hn s l)) =
      ∑ l ∈ T, (calInner b s).edgeLength (calEdgeSlot hn s l) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> rfl
  rw [hsumT]
  refine Finset.sum_bij (fun l _ ↦ calEdgeSlot hn s l) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro l₁ hl₁ l₂ hl₂ hslot
    have h1 := (Finset.mem_filter.mp hl₁).2
    have h2 := (Finset.mem_filter.mp hl₂).2
    have he1 := calOutEdge_calEdgeSlotOf hn (Finset.orderEmbOfFin_mem (calEdgeSet s) rfl l₁) h1
    have he2 := calOutEdge_calEdgeSlotOf hn (Finset.orderEmbOfFin_mem (calEdgeSet s) rfl l₂) h2
    rw [← calEdgeSlot_def] at he1 he2
    exact eC.injective (he1.symm.trans ((congrArg (calOutEdge s) hslot).trans he2))
  · intro r _
    refine ⟨calEdgeIdx hn hU (calOutEdge s r), ?_, ?_⟩
    · have hmem := calOutEdge_mem_calEdgeSet hU r
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [calEdgeIdx_def, orderEmbOfFin_calInvEmb _ (calEdgeSet s) rfl hmem]
      exact not_calIsLeftU1_calOutEdge s r
    · rw [calEdgeSlot_def, calEdgeIdx_def,
        orderEmbOfFin_calInvEmb _ (calEdgeSet s) rfl (calOutEdge_mem_calEdgeSet hU r)]
      exact calEdgeSlotOf_calOutEdge hn hU r

private lemma calInner_isMinPerimeter_and_unique [Fact (finrank ℝ E = 2)]
    {o : Orientation ℝ E (Fin 2)} {b : OrthonormalBasis (Fin 2) ℝ E}
    (hb : b.toBasis.orientation = o) {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) :
    IsMinPerimeterInscribed o (calPoly b hn s) (calInner b s) ∧
    (s ≠ allUnusedSeq n → ∀ (m' : ℕ) (Q' : Polygon E m'),
      IsMinPerimeterInscribed o (calPoly b hn s) Q' →
      cyclicSeq (calPoly b hn s) Q' = s ∧ Q'.hull ℝ = (calInner b s).hull ℝ) := by
  classical
  set m := (calSlotSet s).card
  set L := (calEdgeSet s).card
  set eS := (calSlotSet s).orderEmbOfFin rfl
  set eC := (calEdgeSet s).orderEmbOfFin rfl
  set C := calPoly b hn s
  set Q := calInner b s
  have hm : 3 ≤ m := three_le_card_calSlotSet hn s
  have hL : 3 ≤ L := three_le_card_calEdgeSet hn hU
  have hC : C.IsStrictlyPosConvex o := calPoly_isStrictlyPosConvex hb hn
  have hQ_ins : IsInscribedIn o Q C := calInner_isInscribedIn hb hn s
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  -- Calibration inequality + equality data for any inscribed polygon Q'
  have hcal : ∀ (m' : ℕ) (Q' : Polygon E m'), IsInscribedIn o Q' C →
      Q.perimeter ≤ Q'.perimeter ∧
      (Q'.perimeter = Q.perimeter →
        ∃ y : Fin L → E,
          (∀ l : Fin L, y l ∈ Q'.vertexSet) ∧
          (∀ l : Fin L, y l ∈ C.edgeSet ℝ (eC l)) ∧
          (∀ l : Fin L, ⟪y l - calQ b m (calEdgeSlot hn s l),
            calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ = 0) ∧
          (∀ l : Fin L, ⟪y (finRotate L l) - y l, calUnit b hn s l⟫ =
            dist (y l) (y (finRotate L l)))) := by
    intro m' Q' hQ'
    have hm' : 3 ≤ m' := hQ'.three_le
    obtain ⟨j_init, hj_init⟩ := hQ'.side_contains_vertex 0
    obtain ⟨rot, hrot_sm⟩ := exists_strictMono_boundaryCoord_on_bd hC hQ'.isStrictlyPosConvex
      ⟨j_init, mem_iUnion.mpr ⟨0, hj_init⟩⟩
    set Q₀ := Polygon.rotate^[rot] Q'
    have hQ₀_per : Q₀.perimeter = Q'.perimeter := perimeter_iterate_rotate_pc Q' rot
    have hQ₀_vs : Q₀.vertexSet = Q'.vertexSet := vertexSet_iterate_rotate_pc Q' rot
    have hQ₀_side : ∀ i : Fin n, ∃ k : Fin m', Q₀ k ∈ C.edgeSet ℝ i := fun i ↦ by
      obtain ⟨j, hj⟩ := hQ'.side_contains_vertex i
      have hmem : Q' j ∈ Q₀.vertexSet := hQ₀_vs ▸ Q'.apply_mem_vertexSet j
      obtain ⟨k, hk⟩ := hmem; exact ⟨k, hk.symm ▸ hj⟩
    let g : Fin n → Fin m' := fun i ↦ (hQ₀_side i).choose
    have hg_edge : ∀ i : Fin n, Q₀ (g i) ∈ C.edgeSet ℝ i := fun i ↦ (hQ₀_side i).choose_spec
    have hg_bd : ∀ i : Fin n, Q₀ (g i) ∈ C.boundary ℝ := fun i ↦ mem_iUnion.mpr ⟨i, hg_edge i⟩
    have hbc_le : ∀ {i₁ i₂ : Fin n}, i₁ < i₂ →
        boundaryCoord C (Q₀ (g i₁)) ≤ boundaryCoord C (Q₀ (g i₂)) → g i₁ ≤ g i₂ :=
      fun _ hle ↦ by
        by_contra hgt; push Not at hgt
        linarith [hrot_sm (hg_bd _) (hg_bd _) hgt]
    let y : Fin L → E := fun l ↦ Q₀ (g (eC l))
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let lLast : Fin L := ⟨L - 1, by omega⟩
    have hiLast : iLast.val = n - 1 := rfl
    have hlLast : lLast.val = L - 1 := rfl
    have hsum_le : ∑ l : Fin L, dist (y l) (y (finRotate L l)) ≤ Q'.perimeter := by
      rw [← hQ₀_per]
      by_cases hwrap : iLast ∈ calEdgeSet s ∧ Q₀ (g iLast) = C 0
      · have hlast_eq : eC lLast = iLast := by
          set lmax := calEdgeIdx hn hU iLast
          have hlmax : eC lmax = iLast := by
            dsimp only [lmax]; rw [calEdgeIdx_def]
            exact orderEmbOfFin_calInvEmb _ (calEdgeSet s) rfl hwrap.1
          have h_eq : lmax = lLast := by
            by_contra hne
            have hlt : lmax < lLast := Fin.lt_def.mpr (by have := lmax.isLt; omega)
            have hlt_e := Fin.lt_def.mp (eC.strictMono hlt)
            rw [hlmax] at hlt_e; have := (eC lLast).isLt; omega
          rwa [h_eq] at hlmax
        let f : Fin L → Fin m' := fun l ↦ g (eC ((finRotate L).symm l))
        have hf_mono : Monotone f := by
          intro a b hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · by_cases ha0 : a.val = 0
            · have ha_eq : a = 0 := Fin.ext ha0
              have hs0 : (finRotate L).symm 0 = lLast := Fin.ext (by
                rw [finRotate_symm_val_eq_cal]; simp [lLast])
              have hbc0 : boundaryCoord C (Q₀ (f 0)) = 0 := by
                dsimp only [f]; rw [hs0, hlast_eq, hwrap.2,
                  IsStrictlyPosConvex.boundaryCoord_apply hC 0, Fin.val_zero, Nat.cast_zero]
              have hbc_ge : 0 ≤ boundaryCoord C (Q₀ (f b)) :=
                (boundaryCoord_mem_Ico C (hg_bd _)).1
              rw [ha_eq]
              by_contra hgt; push Not at hgt
              linarith [hrot_sm (hg_bd _) (hg_bd _) hgt]
            · have hsa : ((finRotate L).symm a).val = a.val - 1 := by
                rw [finRotate_symm_val_eq_cal]; simp [ha0]
              have hsb : ((finRotate L).symm b).val = b.val - 1 := by
                rw [finRotate_symm_val_eq_cal]
                have hb0 : b.val ≠ 0 := by have := Fin.lt_def.mp hlt; omega
                simp [hb0]
              have hs_lt : (finRotate L).symm a < (finRotate L).symm b :=
                Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; omega)
              have he_lt : eC ((finRotate L).symm a) < eC ((finRotate L).symm b) :=
                eC.strictMono hs_lt
              have hb_lt_last : (finRotate L).symm b < lLast :=
                Fin.lt_def.mpr (by have := b.isLt; omega)
              have heb_lt : (eC ((finRotate L).symm b)).val + 1 < n := by
                have hlt_e := Fin.lt_def.mp (eC.strictMono hb_lt_last)
                rw [hlast_eq] at hlt_e; omega
              have hea_lt : (eC ((finRotate L).symm a)).val + 1 < n := by
                have := Fin.lt_def.mp he_lt; omega
              have h1 := (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC hea_lt
                (hg_bd _)).mp (hg_edge _)
              have h2 := (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC heb_lt
                (hg_bd _)).mp (hg_edge _)
              have hval : ((eC ((finRotate L).symm a)).val : ℝ) + 1 ≤
                  (eC ((finRotate L).symm b)).val := by
                exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp he_lt)
              exact hbc_le he_lt (by linarith [h1.2, h2.1])
        have hrot_sum : ∑ l : Fin L, dist (y l) (y (finRotate L l)) =
            ∑ l : Fin L, dist (Q₀ (f l)) (Q₀ (f (finRotate L l))) := by
          rw [← Equiv.sum_comp (finRotate L).symm (fun l ↦ dist (y l) (y (finRotate L l)))]
          exact Finset.sum_congr rfl fun l _ ↦ by
            dsimp only [y, f]; rw [(finRotate L).apply_symm_apply, (finRotate L).symm_apply_apply]
        rw [hrot_sum]
        exact sum_dist_monotone_le_perimeter (by omega) (by omega) Q₀ hf_mono
      · have hbc_in : ∀ i ∈ calEdgeSet s,
            boundaryCoord C (Q₀ (g i)) ∈ Icc (i.val : ℝ) ((i.val : ℝ) + 1) := by
          intro i hi
          by_cases hilt : i.val + 1 < n
          · exact (IsStrictlyPosConvex.mem_edgeSet_iff_boundaryCoord_of_lt hC hilt
              (hg_bd i)).mp (hg_edge i)
          · have hi_last : i = iLast := Fin.ext (by have := i.isLt; omega)
            have hne0 : Q₀ (g i) ≠ C 0 := fun h ↦ hwrap ⟨hi_last ▸ hi, hi_last ▸ h⟩
            have hedge := hg_edge i
            rw [edgeSet_eq_image_edgePath] at hedge
            obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hedge
            have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ by
              subst h1
              have hrot0 : finRotate n i = 0 := Fin.ext (by
                rw [finRotate_val_eq_cal, show i.val + 1 = n by have := i.isLt; omega,
                  Nat.mod_self, Fin.val_zero])
              apply hne0; rw [← hteq]
              change AffineMap.lineMap (C i) (C (finRotate n i)) 1 = C 0
              rw [AffineMap.lineMap_apply_one, hrot0]
            rw [← hteq, IsStrictlyPosConvex.boundaryCoord_edgePath hC i ⟨ht0, ht_lt⟩]
            exact ⟨by linarith, by linarith⟩
        have hf_mono : Monotone (fun l : Fin L ↦ g (eC l)) := by
          intro a b hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have he_lt : eC a < eC b := eC.strictMono hlt
            have h1 := hbc_in (eC a) (Finset.orderEmbOfFin_mem _ rfl a)
            have h2 := hbc_in (eC b) (Finset.orderEmbOfFin_mem _ rfl b)
            have hval : ((eC a).val : ℝ) + 1 ≤ (eC b).val := by
              exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp he_lt)
            exact hbc_le he_lt (by linarith [h1.2, h2.1])
        exact sum_dist_monotone_le_perimeter (by omega) (by omega) Q₀ hf_mono
    have hcs_term : ∀ l : Fin L,
        ⟪y (finRotate L l) - y l, calUnit b hn s l⟫ ≤ dist (y l) (y (finRotate L l)) := fun l ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      calc ⟪y (finRotate L l) - y l, calUnit b hn s l⟫
          ≤ ‖y (finRotate L l) - y l‖ * ‖calUnit b hn s l‖ := real_inner_le_norm _ _
        _ = ‖y (finRotate L l) - y l‖ := by rw [norm_calUnit, mul_one]
    have hcs_sum : ∑ l : Fin L, ⟪y (finRotate L l) - y l, calUnit b hn s l⟫ ≤
        ∑ l : Fin L, dist (y l) (y (finRotate L l)) := Finset.sum_le_sum fun l _ ↦ hcs_term l
    have hparts_y : ∑ l : Fin L, ⟪y (finRotate L l) - y l, calUnit b hn s l⟫ =
        ∑ l : Fin L, ⟪y l, calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ := by
      simp_rw [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
      congr 1
      rw [← Equiv.sum_comp (finRotate L) (fun l ↦
        ⟪y l, calUnit b hn s ((finRotate L).symm l)⟫)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [(finRotate L).symm_apply_apply]
    have hsplit : ∑ l : Fin L, ⟪y l, calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ =
        Q.perimeter + ∑ l : Fin L, ⟪y l - calQ b m (calEdgeSlot hn s l),
          calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ := by
      rw [← cal_baseline_sum_eq_perimeter b hn hU, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [inner_sub_left]; ring
    have hpw_nn : ∀ l : Fin L,
        0 ≤ ⟪y l - calQ b m (calEdgeSlot hn s l),
          calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ := fun l ↦
      (cal_pointwise_bound b hn hU l (hg_edge (eC l))).1
    have hpw_sum_nn : 0 ≤ ∑ l : Fin L, ⟪y l - calQ b m (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ :=
      Finset.sum_nonneg fun l _ ↦ hpw_nn l
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hpw_sum0 : ∑ l : Fin L, ⟪y l - calQ b m (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ = 0 := by linarith
    have hpw0 : ∀ l : Fin L, ⟪y l - calQ b m (calEdgeSlot hn s l),
        calUnit b hn s ((finRotate L).symm l) - calUnit b hn s l⟫ = 0 := fun l ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hpw_nn i).mp hpw_sum0 l (Finset.mem_univ l)
    have hcs_diff0 : ∑ l : Fin L,
        (dist (y l) (y (finRotate L l)) - ⟪y (finRotate L l) - y l, calUnit b hn s l⟫) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hcs_eq : ∀ l : Fin L,
        ⟪y (finRotate L l) - y l, calUnit b hn s l⟫ = dist (y l) (y (finRotate L l)) := fun l ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hcs_term i)).mp
        hcs_diff0 l (Finset.mem_univ l)
      linarith
    exact ⟨y, fun l ↦ hQ₀_vs ▸ Q₀.apply_mem_vertexSet _, fun l ↦ hg_edge (eC l), hpw0, hcs_eq⟩
  -- Part 1: Q is minimum-perimeter inscribed in C
  have hQ_min : IsMinPerimeterInscribed o C Q :=
    isMinPerimeterInscribed_iff_forall_le.mpr ⟨hQ_ins, fun m' Q' hQ' ↦ (hcal m' Q' hQ').1⟩
  refine ⟨hQ_min, fun hne m' Q' hQ'_min ↦ ?_⟩
  -- Part 2: Strict uniqueness when s ≠ allUnusedSeq n
  obtain ⟨hQ'_ins, hQ'_per⟩ := (isMinPerimeterInscribed_def o C Q').mp hQ'_min
  have hQ_per : Q.perimeter = minInscribedPerimeter o C :=
    ((isMinPerimeterInscribed_def o C Q).mp hQ_min).2
  have hper_eq : Q'.perimeter = Q.perimeter := hQ'_per.trans hQ_per.symm
  obtain ⟨y, hy_vs, hy_edge, hpw0, hcs_eq⟩ := (hcal m' Q' hQ'_ins).2 hper_eq
  have hvec_dir : ∀ l : Fin L,
      y (finRotate L l) - y l = ‖y (finRotate L l) - y l‖ • calUnit b hn s l := fun l ↦ by
    set v := y (finRotate L l) - y l
    set u := calUnit b hn s l
    have hvu : ⟪v, u⟫ = ‖v‖ := by
      rw [hcs_eq l, dist_eq_norm, norm_sub_rev]
    have hu : ‖u‖ = 1 := norm_calUnit b hn s l
    have hsq : ‖v - ‖v‖ • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg v), hvu, hu]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  -- Canonical outgoing index l_out r for each slot r : Fin m
  let lOut : Fin m → Fin L := fun r ↦ calEdgeIdx hn hU (calOutEdge s r)
  have hlOut_e : ∀ r : Fin m, eC (lOut r) = calOutEdge s r := fun r ↦ by
    dsimp only [lOut]; rw [calEdgeIdx_def]
    exact orderEmbOfFin_calInvEmb _ (calEdgeSet s) rfl (calOutEdge_mem_calEdgeSet hU r)
  have hlOut_slot : ∀ r : Fin m, calEdgeSlot hn s (lOut r) = r := fun r ↦ by
    rw [calEdgeSlot_def, hlOut_e, calEdgeSlotOf_calOutEdge hn hU]
  have hlOut_notlu : ∀ r : Fin m, ¬calIsLeftU1 s (eC (lOut r)) := fun r ↦ by
    rw [hlOut_e]; exact not_calIsLeftU1_calOutEdge s r
  have hy_used : ∀ l : Fin L, s (eS (calEdgeSlot hn s l)) = .used →
      y l = calQ b m (calEdgeSlot hn s l) := fun l hu ↦
    (cal_pointwise_bound b hn hU l (hy_edge l)).2 hu (hpw0 l)
  -- For every r, y (lOut r) lies on the line ⟪x, calQ r⟫ = 1
  have hy_q : ∀ r : Fin m, ⟪y (lOut r), calQ b m r⟫ = 1 := fun r ↦ by
    cases hsr : s (eS r)
    · have hyeq := hy_used (lOut r) (by rw [hlOut_slot]; exact hsr)
      rw [hyeq, hlOut_slot, calQ_def, inner_calRegVec, sub_self, Real.cos_zero]
    · have hsr1 : s (finRotate n (eS r)) = .unused :=
        ((mem_calSlotSet_iff s _).mp (Finset.orderEmbOfFin_mem (calSlotSet s) rfl r)).resolve_left
          (by change s (eS r) ≠ .used; rw [hsr]; decide)
      have hedge_r : eC (lOut r) = eS r := by
        rw [hlOut_e, calOutEdge_def]; dsimp only
        change (if s (eS r) = .used ∧ s (finRotate n (eS r)) = .used then _ else _) = _
        simp [hsr]; rfl
      have hmem := hy_edge (lOut r)
      rw [hedge_r, edgeSet_eq_image_edgePath] at hmem
      obtain ⟨t, -, hteq⟩ := hmem
      have hsign : calSlotSign s r = 0 := by
        rw [calSlotSign_def]; dsimp only
        change (if s (eS r) = .unused then _ else _) = _; simp [hsr]
      have hp := (calSlotIdx_prev_of_unused hn s hsr).1 hsr1
      rw [calSlotIdx_calSlotEmb] at hp
      have hCi : C (eS r) = calVert b s ((finRotate m).symm r) := by
        dsimp only [C]; rw [calPoly_apply_unused b hn hsr, hp]
      have hCi1 : C (finRotate n (eS r)) = calVert b s r := by
        dsimp only [C]
        rw [calPoly_apply_unused b hn hsr1, (finRotate n).symm_apply_apply, calSlotIdx_calSlotEmb]
      rw [← hteq]
      change ⟪AffineMap.lineMap (C (eS r)) (C (finRotate n (eS r))) t, calQ b m r⟫ = 1
      rw [AffineMap.lineMap_apply_module, hCi, hCi1, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, inner_calVert_prev_q b hn s r, inner_calVert_q b hn s r, hsign]
      ring
  -- Step direction: y (lOut (r + 1)) - y (lOut r) is parallel to calW r
  have hstep_par : ∀ r : Fin m, ∃ c : ℝ,
      y (lOut (finRotate m r)) - y (lOut r) = c • calW b m r := fun r ↦ by
    set l' := finRotate L (lOut r)
    have hslot' : calEdgeSlot hn s l' = finRotate m r := by
      rw [calEdgeSlot_finRotate_of_not_isLeftU1 hn hU (lOut r) (hlOut_notlu r), hlOut_slot]
    have hunit : calUnit b hn s (lOut r) = calW b m r := by
      rw [calUnit_def, ite_eq_right_iff.mpr fun h ↦ (hlOut_notlu r h).elim, hlOut_slot]
    have hyl' : y l' = y (lOut (finRotate m r)) := by
      by_cases hlu : calIsLeftU1 s (eC l')
      · have hsr' : s (eS (finRotate m r)) = .used := by
          have : calEdgeSlot hn s l' = calSlotIdx hn s (finRotate n (eC l')) := by
            rw [calEdgeSlot_def, calEdgeSlotOf_def]
            change (if s (eC l') = .unused ∧ s (finRotate n (eC l')) = .used then _ else _) = _
            simp only [hlu.1, hlu.2.1, and_self, ↓reduceIte]; rfl
          rw [hslot'] at this
          rw [this, calSlotEmb_calSlotIdx hn s ((mem_calSlotSet_iff s _).mpr (Or.inl hlu.2.1))]
          exact hlu.2.1
        rw [hy_used l' (by rw [hslot']; exact hsr'), hslot',
          hy_used (lOut (finRotate m r)) (by rw [hlOut_slot]; exact hsr'), hlOut_slot]
      · have heq := calOutEdge_calEdgeSlotOf hn (Finset.orderEmbOfFin_mem (calEdgeSet s) rfl l') hlu
        rw [← calEdgeSlot_def, hslot', ← hlOut_e (finRotate m r)] at heq
        rw [eC.injective heq]
    have hd := hvec_dir (lOut r)
    rw [hunit] at hd
    exact ⟨‖y l' - y (lOut r)‖, by rwa [← hyl']⟩
  -- Tangential displacement φ r := ⟪y (lOut r), calT r⟫ satisfies φ (r + 1) = -φ r
  let φ : Fin m → ℝ := fun r ↦ ⟪y (lOut r), calT b m r⟫
  have hφ_neg : ∀ r : Fin m, φ (finRotate m r) = -φ r := fun r ↦ by
    obtain ⟨c, hc⟩ := hstep_par r
    have hdecomp : ∀ k : Fin m, y (lOut k) = calQ b m k + φ k • calT b m k := fun k ↦ by
      nth_rw 1 [calRegVec_decomp b (calAngle m k) (y (lOut k))]
      rw [← calQ_def, ← calT_def, hy_q k, one_smul]
    have horth : ⟪y (lOut (finRotate m r)) - y (lOut r), calN b m r⟫ = 0 := by
      rw [hc, real_inner_smul_left, calW_def, calN_def, inner_calRegVec,
        show calAngle m r + calDelta m - (calAngle m r + calDelta m + Real.pi / 2) =
          -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    rw [hdecomp (finRotate m r), hdecomp r] at horth
    have hqn1 : ⟪calQ b m (finRotate m r), calN b m r⟫ = Real.cos (calDelta m) := by
      rw [calQ_def, calN_def,
        show calAngle m (finRotate m r) = calAngle m (finRotate m r) + 0 by ring,
        calRegVec_next b hm r 0, add_zero, inner_calRegVec,
        show calAngle m r + calDelta m - (calAngle m r + 2 * calDelta m) = -calDelta m by ring,
        Real.cos_neg]
    have hqn0 : ⟪calQ b m r, calN b m r⟫ = Real.cos (calDelta m) := by
      rw [calQ_def, calN_def, inner_calRegVec, add_sub_cancel_left]
    have htn1 : ⟪calT b m (finRotate m r), calN b m r⟫ = -Real.sin (calDelta m) := by
      rw [calT_def, calN_def, calRegVec_next b hm r (Real.pi / 2), inner_calRegVec,
        show calAngle m r + calDelta m - (calAngle m r + 2 * calDelta m + Real.pi / 2) =
          -(calDelta m + Real.pi / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
    have htn0 : ⟪calT b m r, calN b m r⟫ = Real.sin (calDelta m) := by
      rw [calT_def, calN_def, inner_calRegVec,
        show calAngle m r + calDelta m - (calAngle m r + Real.pi / 2) =
          calDelta m - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hqn1, hqn0, htn1, htn0] at horth
    have hsin0 : 0 < Real.sin (calDelta m) := (calDelta_bounds hm).2.2.1
    nlinarith
  -- Find a .used slot r₀ where φ r₀ = 0, propagate φ ≡ 0
  have hex_u : ∃ r₀ : Fin m, s (eS r₀) = .used := by
    by_contra hall; push Not at hall
    apply hne; ext j
    by_contra hj
    rw [allUnusedSeq_def] at hj
    have hju : s j = .used := VertexStatus.ne_unused_iff.mp hj
    have hmem : j ∈ calSlotSet s := (mem_calSlotSet_iff s j).mpr (Or.inl hju)
    exact hall (calSlotIdx hn s j) (by rw [calSlotEmb_calSlotIdx hn s hmem]; exact hju)
  obtain ⟨r₀, hr₀⟩ := hex_u
  have hφ0 : φ r₀ = 0 := by
    dsimp only [φ]
    rw [hy_used (lOut r₀) (by rw [hlOut_slot]; exact hr₀), hlOut_slot, calQ_def, calT_def,
      inner_calRegVec, show calAngle m r₀ + Real.pi / 2 - calAngle m r₀ = Real.pi / 2 by ring,
      Real.cos_pi_div_two]
  have hφ_iter : ∀ t : ℕ, φ ((finRotate m)^[t] r₀) = 0 := fun t ↦ by
    induction t with
    | zero => simpa using hφ0
    | succ t ih => rw [Function.iterate_succ_apply', hφ_neg, ih, neg_zero]
  have hφ_all : ∀ r : Fin m, φ r = 0 := fun r ↦ by
    let t := (r.val + m - r₀.val) % m
    have hrt : (finRotate m)^[t] r₀ = r := Fin.ext (by
      rw [val_iterate_finRotate_cal]; dsimp only [t]
      rw [Nat.add_mod_mod, show r₀.val + (r.val + m - r₀.val) = r.val + m by
        have := r₀.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])
    rw [← hrt]; exact hφ_iter t
  -- Hence Q.vertexSet ⊆ Q'.vertexSet
  have hsub_vs : Q.vertexSet ⊆ Q'.vertexSet := by
    rintro _ ⟨r, rfl⟩
    have hyeq : y (lOut r) = Q r := by
      rw [calInner_apply]
      nth_rw 1 [calRegVec_decomp b (calAngle m r) (y (lOut r))]
      rw [← calQ_def, ← calT_def, hy_q r]
      change (1 : ℝ) • calQ b m r + φ r • calT b m r = calQ b m r
      rw [hφ_all r, one_smul, zero_smul, add_zero]
    exact hyeq ▸ hy_vs (lOut r)
  -- And no extra vertex in Q'.vertexSet (else redundant → strictly smaller perimeter!)
  have hvs_eq : Q'.vertexSet = Q.vertexSet := by
    refine Subset.antisymm ?_ hsub_vs
    rintro _ ⟨k, rfl⟩
    by_contra hk_not
    have hred : ∀ i : Fin n, ∃ k' : Fin m', k' ≠ k ∧ Q' k' ∈ C.edgeSet ℝ i := fun i ↦ by
      obtain ⟨r, hr⟩ := hQ_ins.side_contains_vertex i
      obtain ⟨k', hk'⟩ := hsub_vs (Q.apply_mem_vertexSet r)
      refine ⟨k', fun h ↦ hk_not (h ▸ hk' ▸ Q.apply_mem_vertexSet r), hk'.symm ▸ hr⟩
    obtain ⟨_, _, hQ'', -, hlt⟩ :=
      hQ'_ins.exists_lt_area_and_lt_perimeter_of_redundant hC hn k hred
    linarith [minInscribedPerimeter_le hQ'', hQ'_per]
  refine ⟨?_, by rw [hull_def, hull_def, hvs_eq]⟩
  rw [← cyclicSeq_calPoly_calInner b hn s]
  ext j; simp only [cyclicSeq_def, hvs_eq]; rfl

end NormalCalibration

/-! ### Section 3: Main Combinatorial Characterization (``) -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Uniform reverse direction of Theorem 4 (``): for `5 ≤ n`, every cyclic
sequence `s : Fin n → VertexStatus` with `NoThreeConsecUsed s` is realized by a minimum-perimeter
inscribed polygon `Q` in a strictly positively convex `n`-gon `C`; moreover, whenever
`s ≠ allUnusedSeq n`, `Q` is the unique minimum-perimeter inscribed polygon in `C` up to convex
hull and every minimum-perimeter inscribed polygon in `C` has cyclic sequence `s`. -/
theorem exists_minPerimeterInscribed_of_noThreeConsecUsed
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) :
    ∃ (C : Polygon E n) (m : ℕ) (Q : Polygon E m),
      C.IsStrictlyPosConvex o ∧ IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s ∧
      (s ≠ allUnusedSeq n →
        ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinPerimeterInscribed o C Q' →
          cyclicSeq C Q' = s ∧ Q'.hull ℝ = Q.hull ℝ) := by
  let b := o.finOrthonormalBasis two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation two_pos Fact.out
  obtain ⟨hmin, huniq⟩ := calInner_isMinPerimeter_and_unique hb hn hU
  exact ⟨calPoly b hn s, (calSlotSet s).card, calInner b s,
    calPoly_isStrictlyPosConvex hb hn, hmin, cyclicSeq_calPoly_calInner b hn s, huniq⟩

/-- Uniqueness specialization of Theorem 4 (``): for `5 ≤ n`, every
`NoThreeConsecUsed` sequence `s ≠ allUnusedSeq n` is realized by a strictly positively convex
`n`-gon `C` whose minimum-perimeter inscribed polygon `Q` is unique up to convex hull and has
`cyclicSeq C Q = s`. -/
theorem exists_unique_minPerimeterInscribed_of_noThreeConsecUsed_ne_allUnused
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 5 ≤ n) {s : Fin n → VertexStatus}
    (hU : NoThreeConsecUsed s) (hne : s ≠ allUnusedSeq n) :
    ∃ (C : Polygon E n) (m : ℕ) (Q : Polygon E m),
      C.IsStrictlyPosConvex o ∧ IsMinPerimeterInscribed o C Q ∧ cyclicSeq C Q = s ∧
      ∀ (m' : ℕ) (Q' : Polygon E m'), IsMinPerimeterInscribed o C Q' →
        cyclicSeq C Q' = s ∧ Q'.hull ℝ = Q.hull ℝ := by
  obtain ⟨C, m, Q, hC, hQ, hseq, huniq⟩ :=
    exists_minPerimeterInscribed_of_noThreeConsecUsed o hn hU
  exact ⟨C, m, Q, hC, hQ, hseq, huniq hne⟩

/-- **Theorem 4** (``, Ködmön–Lángi, Subsection 3.2): for `5 ≤ n`, a cyclic
sequence `s : Fin n → VertexStatus` is perimeter-realizable if and only if `s` contains no three
consecutive `.used` entries. -/
theorem thm_perim_comb (o : Orientation ℝ E (Fin 2)) {n : ℕ} (hn : 5 ≤ n)
    (s : Fin n → VertexStatus) :
    IsPerimRealizable o s ↔ NoThreeConsecUsed s :=
  ⟨fun hs ↦ hs.noThreeConsecUsed hn, fun hU ↦ by
    obtain ⟨C, m, Q, hC, hQ, hseq, -⟩ :=
      exists_minPerimeterInscribed_of_noThreeConsecUsed o hn hU
    exact ⟨C, m, Q, hC, hQ, hseq⟩⟩

/-- **Formalized counterexample for Section 3.1 (line 249)**: the paper asserts that if
`s(Q)` contains `k` `U`s then `Q` has `n - k` vertices. Applying Theorem 4
(``) to `s = ![.unused, .used, .used, .unused, .used]` (`n = 5`, `k = 3`,
one `UU` pair) produces a strictly positively convex pentagon `C` and a minimum-perimeter
inscribed polygon `Q` with `m = 3 ≠ 2 = 5 - 3` vertices. -/
theorem line249_vertex_count_counterexample (o : Orientation ℝ E (Fin 2)) :
    ∃ (C : Polygon E 5) (m : ℕ) (Q : Polygon E m),
      C.IsStrictlyPosConvex o ∧
      IsMinPerimeterInscribed o C Q ∧
      (Finset.univ.filter fun i : Fin 5 ↦ cyclicSeq C Q i = .used).card = 3 ∧
      m = 3 ∧
      m ≠ 5 - (Finset.univ.filter fun i : Fin 5 ↦ cyclicSeq C Q i = .used).card := by
  let s : Fin 5 → VertexStatus := ![.unused, .used, .used, .unused, .used]
  have hU : NoThreeConsecUsed s := by
    rw [noThreeConsecUsed_iff]
    intro i; fin_cases i <;> decide
  obtain ⟨C, m, Q, hC, hQ, hseq, -⟩ :=
    exists_minPerimeterInscribed_of_noThreeConsecUsed o (by omega) hU
  have hcnt := hQ.card_vertices_add_used_eq_add_consecUsed hC (by omega)
  have hk : (Finset.univ.filter fun i : Fin 5 ↦ cyclicSeq C Q i = .used).card = 3 := by
    rw [hseq]; decide
  have ha : (Finset.univ.filter fun i : Fin 5 ↦
      cyclicSeq C Q i = .used ∧ cyclicSeq C Q (finRotate 5 i) = .used).card = 1 := by
    rw [hseq]; decide
  exact ⟨C, m, Q, hC, hQ, hk, by omega, by omega⟩

end MainTheorem

end Papers.arxiv_2101_03061
