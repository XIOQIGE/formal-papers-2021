module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Allamigeon, Ricardo D. Katz,
   Pierre-Yves Strub, "Formalizing the Face Lattice of Polyhedra", arXiv:2104.15021,
   https://arxiv.org/abs/2104.15021, DOI: https://doi.org/10.46298/lmcs-18(2:10)2022. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_15021.Balinski
public import Papers.arxiv_2104_15021.FaceLattice
public import Papers.arxiv_2104_15021.Intervals

/-!
# Minkowski Biconditional, Hypercube Non-Vacuity Witnesses, and Sharpness Counterexample

This module provides:
1. The biconditional form of Minkowski's Theorem (`isBoundedPoly_iff_exists_conv`,
   `journalR.tex:754`), characterizing bounded polyhedra as finite convex hulls `conv V`.
2. General vertex membership theorems for the `n`-dimensional unit hypercube `unitCube R n`
   (`zero_mem_vertexSet_unitCube` and `single_one_mem_vertexSet_unitCube`).
3. Concrete non-degenerate joint-hypothesis witnesses on the `2`-dimensional unit square
   `unitCube ℝ 2` for the diamond property (`unitCube_fin2_diamond_witness`), gradedness,
   atomicity, coatomicity, and intermediate facets (`unitCube_fin2_graded_and_facet_witness`), and
   Balinski's `2`-connectivity theorem (`unitCube_fin2_balinski_witness`).
4. The pointed-unbounded `1`-dimensional half-line `halfLine1` (`[0, ∞)` in `ℝ¹`), demonstrating
   that boundedness cannot be relaxed to pointedness in `isAtomistic_faceLattice` or
   `isCoatomistic_faceLattice` (`not_isAtomistic_faceLattice_halfLine1`,
   `not_isCoatomistic_faceLattice_halfLine1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Minkowski's Theorem Biconditional -/

section MinkowskiBiconditional

/-- **Minkowski's Theorem (biconditional)** (`journalR.tex:754`): a polyhedron `P` is bounded if
and only if `P = conv V` for some finite point set `V`. -/
theorem isBoundedPoly_iff_exists_conv
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {P : Polyhedron R n} :
    IsBoundedPoly P ↔ ∃ V : Finset (Fin n → R), P = conv V :=
  ⟨fun hP ↦ ⟨vertexSet P, conv_vertex_set hP⟩, fun ⟨V, hV⟩ ↦ hV ▸ compact_conv V⟩

end MinkowskiBiconditional

/-! ### Unit Hypercube Vertices -/

section UnitCubeVertices

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma pt_zero_eq_argmin_unitCube (n : ℕ) :
    pt (0 : Fin n → R) = argmin (unitCube R n) (fun _ ↦ 1) := by
  ext x
  rw [mem_pt_iff, mem_argmin_iff, mem_unitCube_iff]
  constructor
  · rintro rfl
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun y hy ↦ ?_⟩
    simp only [dotProduct, one_mul, Pi.zero_apply, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ (mem_unitCube_iff.mp hy i).1
  · rintro ⟨hx, hmin⟩
    have h0 := hmin 0 (mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    simp only [dotProduct, one_mul, Pi.zero_apply, Finset.sum_const_zero] at h0
    have hsum0 : ∑ i : Fin n, x i = 0 :=
      le_antisymm h0 (Finset.sum_nonneg fun i _ ↦ (hx i).1)
    have hxi0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hx i).1).mp hsum0
    ext i
    exact hxi0 i (Finset.mem_univ i)

/-- The origin `0` is a vertex of the unit hypercube `unitCube R n` for every `n : ℕ`. -/
theorem zero_mem_vertexSet_unitCube (n : ℕ) :
    (0 : Fin n → R) ∈ vertexSet (unitCube R n) := by
  rw [in_vertex_setP, pt_zero_eq_argmin_unitCube n]
  exact argmin_mem_faceSet _ _

private lemma single_one_mem_unitCube {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : R) : Fin n → R) ∈ unitCube R n :=
  mem_unitCube_iff.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp [zero_le_one]
    · simp [Pi.single_eq_of_ne hji, zero_le_one]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma dotProduct_single_one_obj {n : ℕ} (i : Fin n) (x : Fin n → R) :
    (fun j : Fin n ↦ if j = i then (-1 : R) else 1) ⬝ᵥ x =
      -x i + ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, x j := by
  rw [dotProduct, ← Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ (if j = i then (-1 : R) else 1) * x j) (Finset.mem_univ i)]
  simp only [↓reduceIte, neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [(Finset.mem_erase.mp hj).1]

private lemma pt_single_one_eq_argmin_unitCube {n : ℕ} (i : Fin n) :
    pt (Pi.single i (1 : R) : Fin n → R) =
      argmin (unitCube R n) (fun j ↦ if j = i then -1 else 1) := by
  let c : Fin n → R := fun j ↦ if j = i then -1 else 1
  have hc_single : c ⬝ᵥ (Pi.single i (1 : R) : Fin n → R) = -1 := by
    rw [dotProduct_single_one_obj, Pi.single_eq_same]
    have hsum0 : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (Pi.single i (1 : R) : Fin n → R) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1 _
    rw [hsum0, add_zero]
  ext x
  rw [mem_pt_iff, mem_argmin_iff]
  constructor
  · rintro rfl
    refine ⟨single_one_mem_unitCube i, fun y hy ↦ ?_⟩
    rw [hc_single, dotProduct_single_one_obj]
    have hyi : y i ≤ 1 := (mem_unitCube_iff.mp hy i).2
    have hsum : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, y j :=
      Finset.sum_nonneg fun j _ ↦ (mem_unitCube_iff.mp hy j).1
    linarith
  · rintro ⟨hx, hmin⟩
    have hle := hmin (Pi.single i 1) (single_one_mem_unitCube i)
    rw [hc_single, dotProduct_single_one_obj] at hle
    have hxi_nonneg : 0 ≤ 1 - x i := sub_nonneg.mpr (mem_unitCube_iff.mp hx i).2
    have hsum_nonneg : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, x j :=
      Finset.sum_nonneg fun j _ ↦ (mem_unitCube_iff.mp hx j).1
    have hsum_eq0 : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, x j = 0 := by linarith
    have hxi_eq1 : x i = 1 := by linarith
    have hxj_eq0 : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i, x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (mem_unitCube_iff.mp hx j).1).mp hsum_eq0
    ext j
    by_cases hji : j = i
    · subst hji
      rw [hxi_eq1, Pi.single_eq_same]
    · rw [hxj_eq0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), Pi.single_eq_of_ne hji]

/-- Every standard basis vector `Pi.single i 1` is a vertex of `unitCube R n`. -/
theorem single_one_mem_vertexSet_unitCube {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : R) : Fin n → R) ∈ vertexSet (unitCube R n) := by
  rw [in_vertex_setP, pt_single_one_eq_argmin_unitCube i]
  exact argmin_mem_faceSet _ _

end UnitCubeVertices

/-! ### Non-Degenerate Joint-Hypothesis Witnesses on `unitCube ℝ 2` -/

section UnitCubeFin2Witnesses

/-- Non-degenerate `2`-dimensional unit-square witness for `diamond` and `diamond_card`:
between `Q = pt 0` and `Q' = ⊤` in `FaceLattice (unitCube ℝ 2)`, `Q ≤ Q'`,
`pdim Q'.1 = pdim Q.1 + 2`, `Fintype.card (Set.Icc Q Q') = 4`, and there exist two distinct
intermediate faces `F₁ ≠ F₂` exhausting `{F | Q < F ∧ F < Q'}`. -/
theorem unitCube_fin2_diamond_witness :
    let P : CompactPoly ℝ 2 := ⟨unitCube ℝ 2, isBoundedPoly_unitCube 2⟩
    let Q : FaceLattice P.1 :=
      ⟨pt 0, (in_vertex_setP (unitCube ℝ 2) 0).mp (zero_mem_vertexSet_unitCube 2)⟩
    let Q' : FaceLattice P.1 := ⊤
    Q ≤ Q' ∧ pdim Q'.1 = pdim Q.1 + 2 ∧ Fintype.card (Set.Icc Q Q') = 4 ∧
      ∃ F₁ F₂ : FaceLattice P.1, F₁ ≠ F₂ ∧
        ∀ F : FaceLattice P.1, (Q < F ∧ F < Q') ↔ F = F₁ ∨ F = F₂ := by
  intro P Q Q'
  have hQQ' : Q ≤ Q' := le_top
  have hdim : pdim Q'.1 = pdim Q.1 + 2 := by
    change pdim (unitCube ℝ 2) = pdim (pt (0 : Fin 2 → ℝ)) + 2
    rw [pdim_unitCube 2, dim_pt 0]
  exact ⟨hQQ', hdim, diamond_card P hQQ' hdim, diamond P hQQ' hdim⟩

/-- Non-degenerate `2`-dimensional unit-square witness for `IsPointed`, `isAtomistic_faceLattice`,
`isCoatomistic_faceLattice`, and `exists_facet_between_of_ne_bot`: `unitCube ℝ 2` is pointed with
atomistic and coatomistic face lattice, and admits a facet strictly between `pt 0` and
`unitCube ℝ 2`. -/
theorem unitCube_fin2_graded_and_facet_witness :
    IsPointed (unitCube ℝ 2) ∧
      IsAtomistic (FaceLattice (unitCube ℝ 2)) ∧
      IsCoatomistic (FaceLattice (unitCube ℝ 2)) ∧
      ∃ F : Polyhedron ℝ 2,
        IsFacet (unitCube ℝ 2) F ∧ pt (0 : Fin 2 → ℝ) < F ∧ F < unitCube ℝ 2 := by
  have hbd : IsBoundedPoly (unitCube ℝ 2) := isBoundedPoly_unitCube 2
  have hpt_face : pt (0 : Fin 2 → ℝ) ∈ faceSet (unitCube ℝ 2) :=
    (in_vertex_setP (unitCube ℝ 2) 0).mp (zero_mem_vertexSet_unitCube 2)
  have hdim : pdim (pt (0 : Fin 2 → ℝ)) + 1 < pdim (unitCube ℝ 2) := by
    rw [dim_pt 0, pdim_unitCube 2]
    omega
  exact ⟨hbd.isPointed, isAtomistic_faceLattice hbd, isCoatomistic_faceLattice hbd,
    exists_facet_between_of_ne_bot hpt_face (pt_ne_bot 0) hdim⟩

/-- Non-degenerate `2`-dimensional unit-square witness for `balinski`: removing `V = {0}` of
cardinality `2 - 1 = 1` leaves distinct vertices `v = Pi.single 0 1` and `w = Pi.single 1 1`
connected by an `adj`-chain in `unitCube ℝ 2` avoiding `V`. -/
theorem unitCube_fin2_balinski_witness :
    let P : Polyhedron ℝ 2 := unitCube ℝ 2
    let V : Finset (Fin 2 → ℝ) := {0}
    let v : Fin 2 → ℝ := Pi.single 0 1
    let w : Fin 2 → ℝ := Pi.single 1 1
    IsBoundedPoly P ∧ pdim P = 2 + 1 ∧ V ⊆ vertexSet P ∧ V.card = 2 - 1 ∧
      v ∈ vertexSet P \ V ∧ w ∈ vertexSet P \ V ∧ v ≠ w ∧
      ∃ p : List (Fin 2 → ℝ),
        (v :: p).IsChain (adj P) ∧
          w = (v :: p).getLast (List.cons_ne_nil v p) ∧ ∀ u ∈ p, u ∉ V := by
  intro P V v w
  have hbd : IsBoundedPoly P := isBoundedPoly_unitCube 2
  have hdim : pdim P = 2 + 1 := pdim_unitCube 2
  have hV : V ⊆ vertexSet P :=
    Finset.singleton_subset_iff.mpr (zero_mem_vertexSet_unitCube 2)
  have hcard : V.card = 2 - 1 := rfl
  have hv_notV : v ∉ V := by
    rw [Finset.mem_singleton]
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [v] using congrFun h0 0
    exact one_ne_zero h1
  have hw_notV : w ∉ V := by
    rw [Finset.mem_singleton]
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [w] using congrFun h0 1
    exact one_ne_zero h1
  have hv : v ∈ vertexSet P \ V :=
    Finset.mem_sdiff.mpr ⟨single_one_mem_vertexSet_unitCube 0, hv_notV⟩
  have hw : w ∈ vertexSet P \ V :=
    Finset.mem_sdiff.mpr ⟨single_one_mem_vertexSet_unitCube 1, hw_notV⟩
  have hvw : v ≠ w := by
    intro heq
    have h1 : (1 : ℝ) = 0 := by simpa [v, w] using congrFun heq 0
    exact one_ne_zero h1
  exact ⟨hbd, hdim, hV, hcard, hv, hw, hvw, balinski hbd hdim hV hcard hv hw⟩

end UnitCubeFin2Witnesses

/-! ### Pointed-Unbounded Sharpness Counterexample `halfLine1` -/

section HalfLineCounterexample

/-- The `1`-dimensional closed half-line `{x : Fin 1 → ℝ | 0 ≤ x 0}`. -/
def halfLine1 : Polyhedron ℝ 1 := hs (Pi.single 0 1, 0)

/-- Defining formula for `halfLine1`. -/
theorem halfLine1_def : halfLine1 = hs (Pi.single 0 1, 0) := by rfl

private lemma dotProduct_fin1 (a b : Fin 1 → ℝ) : a ⬝ᵥ b = a 0 * b 0 := by
  simp [dotProduct]

private lemma single_zero_dotProduct_fin1 (x : Fin 1 → ℝ) :
    (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) ⬝ᵥ x = x 0 := by
  rw [dotProduct_fin1, Pi.single_eq_same, one_mul]

/-- Membership characterization for `halfLine1`. -/
@[simp, grind =]
theorem mem_halfLine1_iff {x : Fin 1 → ℝ} : x ∈ halfLine1 ↔ 0 ≤ x 0 := by
  rw [halfLine1_def, in_hs, single_zero_dotProduct_fin1]

private lemma zero_mem_halfLine1 : (0 : Fin 1 → ℝ) ∈ halfLine1 :=
  mem_halfLine1_iff.mpr le_rfl

private lemma halfLine1_ne_bot : halfLine1 ≠ ⊥ :=
  Polyhedron.ne_bot_iff_nonempty.mpr ⟨0, zero_mem_halfLine1⟩

/-- The `1`-dimensional half-line `halfLine1` is pointed (`linealitySpace halfLine1 = ⊥`). -/
theorem isPointed_halfLine1 : IsPointed halfLine1 := by
  rw [isPointed_iff, Submodule.eq_bot_iff]
  intro d hd
  have hd_line := (mem_linealitySpace_iff_of_ne_bot halfLine1_ne_bot).mp hd
  have hpos : 0 ≤ d 0 := by
    simpa [mem_halfLine1_iff] using hd_line 0 zero_mem_halfLine1 1
  have hneg : 0 ≤ -d 0 := by
    simpa [mem_halfLine1_iff] using hd_line 0 zero_mem_halfLine1 (-1)
  have hd0 : d 0 = 0 := le_antisymm (neg_nonneg.mp hneg) hpos
  ext i
  fin_cases i
  exact hd0

/-- The `1`-dimensional half-line `halfLine1` is not bounded. -/
theorem not_isBoundedPoly_halfLine1 : ¬ IsBoundedPoly halfLine1 := by
  intro hbd
  obtain ⟨M, hM⟩ := isBoundedPoly_iff.mp hbd
  let x : Fin 1 → ℝ := fun _ ↦ |M| + 1
  have hx_nonneg : 0 ≤ x 0 := by dsimp [x]; positivity
  have hx_mem : x ∈ halfLine1 := mem_halfLine1_iff.mpr hx_nonneg
  have hx_bd : |x 0| ≤ M := hM x hx_mem 0
  rw [abs_of_nonneg hx_nonneg] at hx_bd
  have hM_abs : M ≤ |M| := le_abs_self M
  dsimp [x] at hx_bd
  linarith

private lemma pt_zero_eq_argmin_halfLine1 :
    pt (0 : Fin 1 → ℝ) = argmin halfLine1 (Pi.single 0 1) := by
  ext x
  rw [mem_pt_iff, mem_argmin_iff, mem_halfLine1_iff]
  constructor
  · rintro rfl
    refine ⟨le_rfl, fun y hy ↦ ?_⟩
    rw [single_zero_dotProduct_fin1, single_zero_dotProduct_fin1, Pi.zero_apply]
    exact mem_halfLine1_iff.mp hy
  · rintro ⟨hx0, hmin⟩
    have h0 := hmin 0 zero_mem_halfLine1
    rw [single_zero_dotProduct_fin1, single_zero_dotProduct_fin1, Pi.zero_apply] at h0
    have hx_eq : x 0 = 0 := le_antisymm h0 hx0
    ext i
    fin_cases i
    exact hx_eq

/-- The face set of `halfLine1` consists of exactly three faces: `⊥`, `pt 0`, and `halfLine1`. -/
theorem faceSet_halfLine1 : faceSet halfLine1 = {⊥, pt 0, halfLine1} := by
  ext F
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hF
    by_cases hbot : F = ⊥
    · exact Or.inl hbot
    · obtain ⟨c, rfl⟩ := face_argmin hF hbot
      rcases lt_trichotomy (c 0) 0 with hc_neg | hc_zero | hc_pos
      · exfalso
        apply hbot
        rw [Polyhedron.eq_bot_iff, Set.eq_empty_iff_forall_notMem]
        intro x hx
        rw [SetLike.mem_coe, mem_argmin_iff, mem_halfLine1_iff] at hx
        let y : Fin 1 → ℝ := fun _ ↦ x 0 + 1
        have hy_mem : y ∈ halfLine1 := mem_halfLine1_iff.mpr (by dsimp [y]; linarith [hx.1])
        have hle := hx.2 y hy_mem
        rw [dotProduct_fin1, dotProduct_fin1] at hle
        dsimp [y] at hle
        linarith
      · right
        right
        have hc0 : c = 0 := by
          ext i
          fin_cases i
          exact hc_zero
        rw [hc0, argmin_zero]
      · right
        left
        apply SetLike.coe_injective
        ext x
        rw [SetLike.mem_coe, mem_argmin_iff, mem_halfLine1_iff, coe_pt, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hx0, hmin⟩
          have h0 := hmin 0 zero_mem_halfLine1
          rw [dotProduct_fin1, dotProduct_fin1, Pi.zero_apply, mul_zero] at h0
          have hx_le : x 0 ≤ 0 := nonpos_of_mul_nonpos_right h0 hc_pos
          have hx_eq : x 0 = 0 := le_antisymm hx_le hx0
          ext i
          fin_cases i
          exact hx_eq
        · rintro rfl
          refine ⟨le_rfl, fun y hy ↦ ?_⟩
          rw [dotProduct_fin1, dotProduct_fin1, Pi.zero_apply, mul_zero]
          exact mul_nonneg hc_pos.le (mem_halfLine1_iff.mp hy)
  · rintro (rfl | rfl | rfl)
    · exact bot_mem_faceSet halfLine1
    · rw [pt_zero_eq_argmin_halfLine1]
      exact argmin_mem_faceSet halfLine1 (Pi.single 0 1)
    · exact self_mem_faceSet halfLine1

private lemma pt_zero_lt_halfLine1 : pt (0 : Fin 1 → ℝ) < halfLine1 := by
  refine lt_of_le_of_ne (fun x hx ↦ (mem_pt_iff.mp hx).symm ▸ zero_mem_halfLine1) fun heq ↦ ?_
  have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ halfLine1 := mem_halfLine1_iff.mpr zero_le_one
  rw [← heq, mem_pt_iff] at h1
  have h10 : (1 : ℝ) = 0 := congrFun h1 0
  exact one_ne_zero h10

private lemma faceLattice_halfLine1_cases (F : FaceLattice halfLine1) :
    F = ⊥ ∨ F = ⟨pt 0, by rw [faceSet_halfLine1]; simp⟩ ∨ F = ⊤ := by
  have hmem : F.1 ∈ ({⊥, pt 0, halfLine1} : Finset (Polyhedron ℝ 1)) := faceSet_halfLine1 ▸ F.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- The face lattice of the pointed unbounded half-line `halfLine1` is not atomistic: its unique
atom is `pt 0`, so `⊤ = halfLine1` is not a join of atoms. -/
theorem not_isAtomistic_faceLattice_halfLine1 : ¬ IsAtomistic (FaceLattice halfLine1) := by
  intro hAtom
  let A₀ : FaceLattice halfLine1 := ⟨pt 0, by rw [faceSet_halfLine1]; simp⟩
  have hA₀_ne_bot : A₀ ≠ ⊥ := fun hbot ↦ pt_ne_bot (0 : Fin 1 → ℝ) (congrArg Subtype.val hbot)
  have hA₀_lt_top : A₀ < ⊤ := lt_faceLattice_iff.mpr pt_zero_lt_halfLine1
  obtain ⟨s, htop, hs⟩ := hAtom.isLUB_atoms (⊤ : FaceLattice halfLine1)
  have hs_le : ∀ a ∈ s, a ≤ A₀ := fun a ha ↦ by
    have ha_atom : IsAtom a := hs a ha
    rcases faceLattice_halfLine1_cases a with rfl | rfl | rfl
    · exact False.elim (ha_atom.1 rfl)
    · exact le_rfl
    · exact False.elim (hA₀_ne_bot (ha_atom.2 A₀ hA₀_lt_top))
  have htop_le : (⊤ : FaceLattice halfLine1) ≤ A₀ := htop.2 hs_le
  exact hA₀_lt_top.not_ge htop_le

/-- The face lattice of the pointed unbounded half-line `halfLine1` is not coatomistic: its
unique coatom is `pt 0`, so `⊥` is not a meet of coatoms. -/
theorem not_isCoatomistic_faceLattice_halfLine1 : ¬ IsCoatomistic (FaceLattice halfLine1) := by
  intro hCoatom
  let A₀ : FaceLattice halfLine1 := ⟨pt 0, by rw [faceSet_halfLine1]; simp⟩
  have hA₀_ne_top : A₀ ≠ ⊤ := (lt_faceLattice_iff.mpr pt_zero_lt_halfLine1).ne
  have hbot_lt_A₀ : ⊥ < A₀ :=
    lt_faceLattice_iff.mpr (bot_lt_iff_ne_bot.mpr (pt_ne_bot (0 : Fin 1 → ℝ)))
  obtain ⟨s, hbot, hs⟩ := hCoatom.isGLB_coatoms (⊥ : FaceLattice halfLine1)
  have hs_ge : ∀ a ∈ s, A₀ ≤ a := fun a ha ↦ by
    have ha_coatom : IsCoatom a := hs a ha
    rcases faceLattice_halfLine1_cases a with rfl | rfl | rfl
    · exact False.elim (hA₀_ne_top (ha_coatom.2 A₀ hbot_lt_A₀))
    · exact le_rfl
    · exact False.elim (ha_coatom.1 rfl)
  have hle_bot : A₀ ≤ (⊥ : FaceLattice halfLine1) := hbot.2 hs_ge
  exact hbot_lt_A₀.not_ge hle_bot

end HalfLineCounterexample

end Papers.arxiv_2104_15021
