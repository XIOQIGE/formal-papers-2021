module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikramaditya Sahu, "A characterization of
   the planes meeting a hyperbolic quadric of $\PG(3,q)$ in a conic", arXiv:2102.03813,
   https://arxiv.org/abs/2102.03813. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03813.BlackLines
public import Papers.arxiv_2102_03813.HyperbolicSecantPlanes

/-!
# Generalized Quadrangle Structure and Main Characterization Theorem in $\mathrm{PG}(3, q)$

Complete formalization of Section 4 (`Proof of Theorem \ref{main}`, `main.tex` L241–275) and
Theorem 1.1 (``, `main.tex` L44–51) of `arXiv:2102.03813v1` (*A characterization of
the planes meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic*, Bikramaditya Sahu),
together with the quadratic-form formulation, full bidirectional characterization, and uniqueness of
the hyperbolic quadric, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_03813.isProjectiveGQ_blackPoints_blackLines`:
  the black points and black lines form a projective generalized quadrangle of order
  `(Nat.card F, 1)`.
- `Papers.arxiv_2102_03813.isHyperbolicQuadric_blackPoints`:
  `blackPoints 𝒮` is a hyperbolic quadric in `ℙ F V` whose generator lines are `blackLines 𝒮`.
- `Papers.arxiv_2102_03813.eq_secantPlanes_blackPoints`:
  `𝒮` coincides with `secantPlanes (blackPoints 𝒮)`, the planes meeting `blackPoints 𝒮` in an
  irreducible conic.
- `Papers.arxiv_2102_03813.planes_meeting_hyperbolicQuadric_in_conic`:
  main characterization theorem matching Theorem 1.1 (``): any nonempty family `𝒮` of
  planes in $\mathrm{PG}(3, q)$ satisfying `(P1)` and `(P2)` is the set of all planes meeting some
  hyperbolic quadric `𝒬` in an irreducible conic.
- `Papers.arxiv_2102_03813.exists_quadraticForm_conic_sections_of_incidences`:
  equivalent quadratic-form formulation via nondegenerate quaternary quadratic forms of Witt
  index `2`.
- `Papers.arxiv_2102_03813.nonempty_and_incidences_iff_exists_hyperbolicQuadric`,
  `Papers.arxiv_2102_03813.existsUnique_hyperbolicQuadric_eq_secantPlanes`:
  full bidirectional equivalence and uniqueness of the associated hyperbolic quadric.

## Source correspondence

- `main.tex` (`arXiv:2102.03813v1`):
  - Section 4, Lemma 4.1 (``, L254–266):
    `isProjectiveGQ_blackPoints_blackLines`, `isHyperbolicQuadric_blackPoints`.
  - Section 4, Lemma 4.2 (L268–274): `eq_secantPlanes_blackPoints`.
  - Section 1, Theorem 1.1 (``, L44–51):
    `planes_meeting_hyperbolicQuadric_in_conic`,
    `exists_quadraticForm_conic_sections_of_incidences`,
    `nonempty_and_incidences_iff_exists_hyperbolicQuadric`,
    `existsUnique_hyperbolicQuadric_eq_secantPlanes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03813

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective generalized quadrangle structure and hyperbolic quadric -/

section GeneralizedQuadrangle

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- The black points `blackPoints 𝒮` together with the black lines `blackLines 𝒮` form a
projective generalized quadrangle of order `(Nat.card F, 1)` in `ℙ F V`. -/
theorem isProjectiveGQ_blackPoints_blackLines (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮) :
    IsProjectiveGQ (blackPoints 𝒮) (blackLines 𝒮) (Nat.card F) 1 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hq : 2 ≤ Nat.card F := two_le_card_field
  have hB_card : (blackPoints 𝒮).ncard = (Nat.card F + 1) ^ 2 :=
    ncard_blackPoints_eq_sq hV h𝒮_planes h𝒮_ne hP1
  have hB_ne : (blackPoints 𝒮).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [hB_card]; positivity)
  have hcov : blackPoints 𝒮 = ⋃ l ∈ blackLines 𝒮, (l : Set (ℙ F V)) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨l, hl, hxl⟩ ↦ (mem_blackLines_iff.mp hl).2 hxl⟩
    obtain ⟨l, hl, hxl⟩ :=
      exists_blackLine_containing_blackPoint hV h𝒮_planes h𝒮_ne hP1 hP2 hx
    exact ⟨l, hl, hxl⟩
  have hQ1_lines : ∀ l ∈ blackLines 𝒮,
      (l : Set (ℙ F V)).Finite ∧ (l : Set (ℙ F V)).ncard = Nat.card F + 1 :=
    fun l hl ↦ ⟨Set.toFinite _, ncard_line_points hV (mem_blackLines_iff.mp hl).1⟩
  have hQ1_pts : ∀ x ∈ blackPoints 𝒮,
      {l ∈ blackLines 𝒮 | x ∈ l}.Finite ∧ {l ∈ blackLines 𝒮 | x ∈ l}.ncard = 1 + 1 :=
    fun x hx ↦ ⟨Set.toFinite _,
      ncard_blackLines_through_blackPoint_eq_two hV h𝒮_planes h𝒮_ne hP1 hP2 hx⟩
  have hQ2 : ∀ l₁ ∈ blackLines 𝒮, ∀ l₂ ∈ blackLines 𝒮, l₁ ≠ l₂ →
      ((l₁ : Set (ℙ F V)) ∩ l₂).Subsingleton := fun _ hl₁ _ hl₂ hne ↦
    subsingleton_inter_of_lines_ne (mem_blackLines_iff.mp hl₁).1
      (mem_blackLines_iff.mp hl₂).1 hne
  refine ⟨⟨by omega, Nat.zero_lt_one⟩, hB_ne, fun _ hl ↦ (mem_blackLines_iff.mp hl).1,
    hcov, ⟨hQ1_lines, hQ1_pts⟩, hQ2, fun x hxB l hlB hxl ↦ ?_⟩
  have hl2 : Module.finrank F l.submodule = 2 := (mem_blackLines_iff.mp hlB).1
  classical
  have hex_second : ∀ y : ℙ F V, y ∈ l → ∃ m : Projectivization.Subspace F V,
      m ∈ blackLines 𝒮 ∧ m ≠ l ∧ y ∈ m ∧ {k ∈ blackLines 𝒮 | y ∈ k} = {l, m} := by
    intro y hy
    obtain ⟨m, hm_ne, heq⟩ :=
      exists_second_blackLine_through_blackPoint hV h𝒮_planes h𝒮_ne hP1 hP2 hlB hy
    have hmem : m ∈ {k ∈ blackLines 𝒮 | y ∈ k} := by
      rw [heq]
      exact Set.mem_insert_of_mem l (Set.mem_singleton m)
    exact ⟨m, hmem.1, hm_ne, hmem.2, heq⟩
  let secLine : ℙ F V → Projectivization.Subspace F V := fun y ↦
    if hy : y ∈ l then (hex_second y hy).choose else l
  have hsec_black : ∀ {y : ℙ F V} (hy : y ∈ l), secLine y ∈ blackLines 𝒮 := fun hy ↦ by
    dsimp only [secLine]; split_ifs
    exact (hex_second _ hy).choose_spec.1
  have hsec_ne : ∀ {y : ℙ F V} (hy : y ∈ l), secLine y ≠ l := fun hy ↦ by
    dsimp only [secLine]; split_ifs
    exact (hex_second _ hy).choose_spec.2.1
  have hsec_mem : ∀ {y : ℙ F V} (hy : y ∈ l), y ∈ secLine y := fun hy ↦ by
    dsimp only [secLine]; split_ifs
    exact (hex_second _ hy).choose_spec.2.2.1
  have hsec_pair : ∀ {y : ℙ F V} (hy : y ∈ l), {k ∈ blackLines 𝒮 | y ∈ k} = {l, secLine y} :=
    fun hy ↦ by
      dsimp only [secLine]; split_ifs
      exact (hex_second _ hy).choose_spec.2.2.2
  have hdisj : (l : Set (ℙ F V)).PairwiseDisjoint (fun y : ℙ F V ↦ (secLine y : Set (ℙ F V))) := by
    intro y₁ hy₁ y₂ hy₂ hy_ne
    change Disjoint (secLine y₁ : Set (ℙ F V)) (secLine y₂ : Set (ℙ F V))
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h12 : secLine y₁ ≠ secLine y₂ := by
      intro heq
      have hy₁₂ : y₁ = y₂ := subsingleton_inter_of_lines_ne hl2
        (mem_blackLines_iff.mp (hsec_black hy₁)).1 (hsec_ne hy₁).symm
        ⟨hy₁, hsec_mem hy₁⟩ ⟨hy₂, heq ▸ hsec_mem hy₂⟩
      exact hy_ne hy₁₂
    have hm₁2 : Module.finrank F (secLine y₁).submodule = 2 :=
      (mem_blackLines_iff.mp (hsec_black hy₁)).1
    have hm₂2 : Module.finrank F (secLine y₂).submodule = 2 :=
      (mem_blackLines_iff.mp (hsec_black hy₂)).1
    have hsup3 : Module.finrank F (secLine y₁ ⊔ secLine y₂).submodule = 3 :=
      finrank_sup_of_lines_ne_inter_nonempty hm₁2 hm₂2 h12 ⟨z, hz₁, hz₂⟩
    let π : Projectivization.Subspace F V := secLine y₁ ⊔ secLine y₂
    have hπ_tan : π ∈ tangentPlanes 𝒮 :=
      mem_tangentPlanes_of_mem_blackLines_le hV h𝒮_planes h𝒮_ne hP1
        (hsec_black hy₁) (mem_planes_iff.mpr hsup3) le_sup_left
    have hl_le : l ≤ π := by
      rw [eq_joinLine_of_mem_linePencil ⟨hy₁, hl2⟩ hy₂ hy_ne.symm, joinLine_le_iff]
      exact ⟨(IsConcreteLE.le_iff.mp (le_sup_left : secLine y₁ ≤ π)) (hsec_mem hy₁),
        (IsConcreteLE.le_iff.mp (le_sup_right : secLine y₂ ≤ π)) (hsec_mem hy₂)⟩
    have h_eq := three_blackLines_le_tangentPlane_eq hV h𝒮_planes h𝒮_ne hP1 hP2 hπ_tan
      hlB (hsec_black hy₁) (hsec_black hy₂) hl_le le_sup_left le_sup_right
    rcases h_eq with h | h | h
    · exact hsec_ne hy₁ h.symm
    · exact hsec_ne hy₂ h.symm
    · exact h12 h
  have hunion_sub : (⋃ y ∈ (l : Set (ℙ F V)), (secLine y : Set (ℙ F V))) ⊆ blackPoints 𝒮 :=
    Set.iUnion₂_subset fun _ hy ↦ (mem_blackLines_iff.mp (hsec_black hy)).2
  have hunion_card : (⋃ y ∈ (l : Set (ℙ F V)), (secLine y : Set (ℙ F V))).ncard =
      (Nat.card F + 1) ^ 2 := by
    let _ := Fintype.ofFinite (ℙ F V)
    let lf : Finset (ℙ F V) := (Set.toFinite (l : Set (ℙ F V))).toFinset
    let g : ℙ F V → Finset (ℙ F V) := fun y ↦
      (Set.toFinite (secLine y : Set (ℙ F V))).toFinset
    have hfin_disj : (lf : Set (ℙ F V)).PairwiseDisjoint g := by
      intro y₁ hy₁ y₂ hy₂ hne
      have hy₁l : y₁ ∈ l := (Set.Finite.mem_toFinset _).mp hy₁
      have hy₂l : y₂ ∈ l := (Set.Finite.mem_toFinset _).mp hy₂
      change Disjoint (g y₁) (g y₂)
      rw [← Finset.disjoint_coe]
      simpa [g] using hdisj hy₁l hy₂l hne
    have heq_bi : (⋃ y ∈ (l : Set (ℙ F V)), (secLine y : Set (ℙ F V))) =
        (lf.biUnion g : Set (ℙ F V)) := by
      ext p
      simp only [Set.mem_iUnion, Finset.coe_biUnion, Set.Finite.mem_toFinset, SetLike.mem_coe,
        lf, g]
    have hcard_each : ∀ y ∈ lf, (g y).card = Nat.card F + 1 := by
      intro y hy
      have hyl : y ∈ l := (Set.Finite.mem_toFinset _).mp hy
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact ncard_line_points hV (mem_blackLines_iff.mp (hsec_black hyl)).1
    rw [heq_bi, Set.ncard_coe_finset, Finset.card_biUnion hfin_disj,
      Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_line_points hV hl2, sq]
  have hunion_eq : (⋃ y ∈ (l : Set (ℙ F V)), (secLine y : Set (ℙ F V))) = blackPoints 𝒮 :=
    Set.eq_of_subset_of_ncard_le hunion_sub (by rw [hunion_card, hB_card]) (Set.toFinite _)
  have hx_mem : x ∈ ⋃ y ∈ (l : Set (ℙ F V)), (secLine y : Set (ℙ F V)) := by
    rw [hunion_eq]
    exact hxB
  obtain ⟨y, hy, hx_sec⟩ := Set.mem_iUnion₂.mp hx_mem
  refine ⟨secLine y, ⟨hsec_black hy, hx_sec, y, hsec_mem hy, hy⟩, ?_⟩
  rintro m ⟨hmB, hxm, z, hzm, hzl⟩
  have hzm_in : m ∈ {k ∈ blackLines 𝒮 | z ∈ k} := ⟨hmB, hzm⟩
  rw [hsec_pair hzl, Set.mem_insert_iff, Set.mem_singleton_iff] at hzm_in
  have hm_ne_l : m ≠ l := fun h ↦ hxl (h ▸ hxm)
  have hm_eq : m = secLine z := hzm_in.resolve_left hm_ne_l
  have hyz : y = z := by
    by_contra hne
    have hxz : x ∈ secLine z := hm_eq ▸ hxm
    exact Set.disjoint_left.mp (hdisj hy hzl hne) hx_sec hxz
  subst hyz
  exact hm_eq

/-- The points `blackPoints 𝒮` and the lines `blackLines 𝒮` form a hyperbolic quadric in
$\mathrm{PG}(3, q)$ whose complete family of ruling lines is `blackLines 𝒮`. -/
theorem isHyperbolicQuadric_blackPoints (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮) :
    IsHyperbolicQuadric (blackPoints 𝒮) ∧
      blackLines 𝒮 =
        {l : Projectivization.Subspace F V |
          Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F V)) ⊆ blackPoints 𝒮} :=
  isHyperbolicQuadric_of_isProjectiveGQ hV
    (isProjectiveGQ_blackPoints_blackLines hV h𝒮_planes h𝒮_ne hP1 hP2)

end GeneralizedQuadrangle

/-! ### 2. Conic intersection characterization and main theorem -/

section MainCharacterization

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Every plane family `𝒮` in $\mathrm{PG}(3, q)$ satisfying `(P1)` and `(P2)` equals the set
`secantPlanes (blackPoints 𝒮)` of planes meeting the hyperbolic quadric `blackPoints 𝒮` in an
irreducible conic. -/
theorem eq_secantPlanes_blackPoints (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮) :
    𝒮 = secantPlanes (blackPoints 𝒮) := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hhyp : IsHyperbolicQuadric (blackPoints 𝒮) :=
    (isHyperbolicQuadric_blackPoints hV h𝒮_planes h𝒮_ne hP1 hP2).1
  obtain ⟨_, Q, _, _, hBQ⟩ := hhyp
  have hq : 2 ≤ Nat.card F := two_le_card_field
  ext π
  refine ⟨fun hπ ↦ ?_, fun hπ ↦ ?_⟩
  · have hπ3 : Module.finrank F π.submodule = 3 := mem_planes_iff.mp (h𝒮_planes hπ)
    have hcard : ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1 :=
      ncard_inter_blackPoints_eq_card_add_one hV h𝒮_planes hP1 hπ
    have harc : IsPlanarArc ((π : Set (ℙ F V)) ∩ blackPoints 𝒮) := by
      rw [isPlanarArc_iff_forall_line_three_eq]
      intro l hl2 p₁ p₂ p₃ hp₁ hp₂ hp₃
      by_contra! hne
      rcases hne with ⟨h₁₂, h₁₃, h₂₃⟩
      have hl_le : l ≤ π := by
        rw [eq_joinLine_of_mem_linePencil ⟨hp₁.1, hl2⟩ hp₂.1 h₁₂.symm]
        exact joinLine_le_iff.mpr ⟨hp₁.2.1, hp₂.2.1⟩
      have hsub : ({p₁, p₂, p₃} : Set (ℙ F V)) ⊆ (l : Set (ℙ F V)) ∩ blackPoints 𝒮 := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨hp₁.1, hp₁.2.2⟩
        · exact ⟨hp₂.1, hp₂.2.2⟩
        · exact ⟨hp₃.1, hp₃.2.2⟩
      have hcard3 : ({p₁, p₂, p₃} : Set (ℙ F V)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]),
          Set.ncard_insert_of_notMem (by simp [h₂₃]), Set.ncard_singleton]
      have hl_black : l ∈ blackLines 𝒮 :=
        mem_blackLines_of_three_le_ncard_inter hV h𝒮_planes h𝒮_ne hP1 hP2 hl2
          (hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
      have htan : π ∈ tangentPlanes 𝒮 :=
        mem_tangentPlanes_of_mem_blackLines_le hV h𝒮_planes h𝒮_ne hP1 hl_black
          (mem_planes_iff.mpr hπ3) hl_le
      exact (mem_tangentPlanes_iff.mp htan).2 hπ
    have hoval : IsPlanarOval π ((π : Set (ℙ F V)) ∩ blackPoints 𝒮) :=
      ⟨‹Finite F›, hπ3, Set.inter_subset_left, harc, hcard⟩
    rw [hBQ] at hoval
    have hconic :=
      (isIrreducibleConicInPlane_inter_projectiveQuadric_iff_isPlanarOval Q π).mpr hoval
    rw [← hBQ] at hconic
    exact mem_secantPlanes_iff_isIrreducibleConicInPlane.mpr hconic
  · by_contra hnot
    have hπT : π ∈ tangentPlanes 𝒮 :=
      mem_tangentPlanes_iff.mpr ⟨(mem_secantPlanes_iff.mp hπ).1, hnot⟩
    have h1 := ncard_inter_blackPoints_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hπT
    have h2 : ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1 :=
      (isPlanarOval_iff.mp
        ((mem_secantPlanes_iff_isIrreducibleConicInPlane.mp hπ).isPlanarOval)).2.2.2.2
    omega

/-- **Main Characterization Theorem** (Theorem 1.1): if `𝒮` is a nonempty family of planes in
$\mathrm{PG}(3, q)$ (`Module.finrank F V = 4`) satisfying `(P1)` (every point lies on `q^2 - q`
or `q^2` planes of `𝒮`) and `(P2)` (every line lies on `0`, `q - 1`, `q`, or `q + 1` planes of
`𝒮`), then there exists a hyperbolic quadric `𝒬 ⊆ ℙ F V` such that `𝒮` is precisely the set of
planes meeting `𝒬` in an irreducible conic. -/
theorem planes_meeting_hyperbolicQuadric_in_conic (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)}
    (h𝒮_planes : ∀ π ∈ 𝒮, Module.finrank F π.submodule = 3)
    (h𝒮_ne : 𝒮.Nonempty)
    (hP1 : ∀ x : ℙ F V,
      {π ∈ 𝒮 | x ∈ π}.ncard = Nat.card F ^ 2 - Nat.card F ∨
        {π ∈ 𝒮 | x ∈ π}.ncard = Nat.card F ^ 2)
    (hP2 : ∀ l : Projectivization.Subspace F V, Module.finrank F l.submodule = 2 →
      {π ∈ 𝒮 | l ≤ π}.ncard ∈
        ({0, Nat.card F - 1, Nat.card F, Nat.card F + 1} : Set ℕ)) :
    ∃ 𝒬 : Set (ℙ F V),
      IsHyperbolicQuadric 𝒬 ∧
        𝒮 = {π : Projectivization.Subspace F V |
          Module.finrank F π.submodule = 3 ∧
            IsIrreducibleConicInPlane π ((π : Set (ℙ F V)) ∩ 𝒬)} := by
  have h𝒮_sub : 𝒮 ⊆ planes F V := fun π hπ ↦ mem_planes_iff.mpr (h𝒮_planes π hπ)
  have hP1' : PointPlaneProperty 𝒮 := pointPlaneProperty_iff.mpr fun x ↦ by
    simpa only [planesThroughPoint_def] using hP1 x
  have hP2' : LinePlaneProperty 𝒮 := linePlaneProperty_iff.mpr fun l hl ↦ by
    simpa only [planesThroughLine_def] using hP2 l hl
  refine ⟨blackPoints 𝒮,
    (isHyperbolicQuadric_blackPoints hV h𝒮_sub h𝒮_ne hP1' hP2').1, ?_⟩
  simpa only [secantPlanes_def] using
    eq_secantPlanes_blackPoints hV h𝒮_sub h𝒮_ne hP1' hP2'

/-- **Quadratic-Form Characterization**: under the same hypotheses as
`planes_meeting_hyperbolicQuadric_in_conic`, there exists a nondegenerate quadratic form
`Q : QuadraticForm F V` of characteristic-free Witt index `2` such that `𝒮` is precisely the set
of planes cutting `projectiveQuadric Q` in an irreducible conic section. -/
theorem exists_quadraticForm_conic_sections_of_incidences (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)}
    (h𝒮_planes : ∀ π ∈ 𝒮, Module.finrank F π.submodule = 3)
    (h𝒮_ne : 𝒮.Nonempty)
    (hP1 : ∀ x : ℙ F V,
      {π ∈ 𝒮 | x ∈ π}.ncard = Nat.card F ^ 2 - Nat.card F ∨
        {π ∈ 𝒮 | x ∈ π}.ncard = Nat.card F ^ 2)
    (hP2 : ∀ l : Projectivization.Subspace F V, Module.finrank F l.submodule = 2 →
      {π ∈ 𝒮 | l ≤ π}.ncard ∈
        ({0, Nat.card F - 1, Nat.card F, Nat.card F + 1} : Set ℕ)) :
    ∃ Q : QuadraticForm F V,
      Q.Nondegenerate ∧ HasWittIndex Q 2 ∧
        𝒮 = {π : Projectivization.Subspace F V | IsQuadricIrreducibleConicSection Q π} := by
  obtain ⟨𝒬, h𝒬, h𝒮_eq⟩ :=
    planes_meeting_hyperbolicQuadric_in_conic hV h𝒮_planes h𝒮_ne hP1 hP2
  obtain ⟨_, Q, hQ, hw, rfl⟩ := h𝒬
  refine ⟨Q, hQ, hw, ?_⟩
  rw [h𝒮_eq]
  ext π
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hconic⟩ ↦
      (isQuadricIrreducibleConicSection_iff_isIrreducibleConicInPlane Q π).mpr hconic,
    fun hsec ↦ ⟨hsec.1, hsec.isIrreducibleConicInPlane⟩⟩

/-- **Full Bidirectional Characterization**: a family `𝒮` of projective planes in
$\mathrm{PG}(3, q)$ (`Module.finrank F V = 4`) is nonempty and satisfies `(P1)` and `(P2)` if and
only if there exists a hyperbolic quadric `𝒬 ⊆ ℙ F V` such that `𝒮 = secantPlanes 𝒬`. -/
theorem nonempty_and_incidences_iff_exists_hyperbolicQuadric (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V) :
    (𝒮.Nonempty ∧ PointPlaneProperty 𝒮 ∧ LinePlaneProperty 𝒮) ↔
      ∃ 𝒬 : Set (ℙ F V), IsHyperbolicQuadric 𝒬 ∧ 𝒮 = secantPlanes 𝒬 := by
  refine ⟨fun ⟨h𝒮_ne, hP1, hP2⟩ ↦ ?_, fun ⟨𝒬, h𝒬, h𝒮_eq⟩ ↦ ?_⟩
  · exact ⟨blackPoints 𝒮,
      (isHyperbolicQuadric_blackPoints hV h𝒮_planes h𝒮_ne hP1 hP2).1,
      eq_secantPlanes_blackPoints hV h𝒮_planes h𝒮_ne hP1 hP2⟩
  · subst h𝒮_eq
    have h := secantPlanes_satisfies_characterization h𝒬
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Existence and Uniqueness**: under the hypotheses of Theorem 1.1, there exists a unique
hyperbolic quadric `𝒬 ⊆ ℙ F V` whose secant planes equal `𝒮` (namely `𝒬 = blackPoints 𝒮`). -/
theorem existsUnique_hyperbolicQuadric_eq_secantPlanes (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮) :
    ∃! 𝒬 : Set (ℙ F V), IsHyperbolicQuadric 𝒬 ∧ 𝒮 = secantPlanes 𝒬 := by
  refine ⟨blackPoints 𝒮,
    ⟨(isHyperbolicQuadric_blackPoints hV h𝒮_planes h𝒮_ne hP1 hP2).1,
      eq_secantPlanes_blackPoints hV h𝒮_planes h𝒮_ne hP1 hP2⟩,
    fun 𝒬' ⟨h𝒬', h𝒮_eq'⟩ ↦ ?_⟩
  rw [← blackPoints_secantPlanes h𝒬', ← h𝒮_eq']

end MainCharacterization

end Papers.arxiv_2102_03813
