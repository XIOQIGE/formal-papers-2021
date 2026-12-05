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

public import Papers.arxiv_2102_03813.Defs

/-!
# Secant and Tangent Planes of a Hyperbolic Quadric in $\mathrm{PG}(3, q)$

Formalizes all introductory incidence and intersection properties of a hyperbolic quadric `𝒬` in
$\mathrm{PG}(3, q)$ from Section 1 of `arXiv:2102.03813v1` (*A characterization of the planes
meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic*, Bikramaditya Sahu), establishing
the forward direction of the main characterization theorem together with concrete witnesses over
`ZMod 2` ($q = 2$, even characteristic) and `ZMod 3` ($q = 3$, odd characteristic), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_03813.ncard_lines_in_hyperbolicQuadric`:
  a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$ contains `2 * (Nat.card F + 1)` projective lines.
- `Papers.arxiv_2102_03813.plane_inter_hyperbolicQuadric_dichotomy`,
  `Papers.arxiv_2102_03813.mem_tangentPlanes_secantPlanes_iff`:
  every plane of $\mathrm{PG}(3, q)$ either belongs to `secantPlanes 𝒬` (meeting `𝒬` in an
  irreducible conic) or belongs to `tangentPlanes (secantPlanes 𝒬)` and meets `𝒬` in the union of
  two distinct intersecting generator lines of `𝒬`.
- `Papers.arxiv_2102_03813.ncard_inter_secantPlane`,
  `Papers.arxiv_2102_03813.ncard_inter_tangentPlane`:
  secant and tangent plane intersection sizes `q + 1` and `2 * q + 1`.
- `Papers.arxiv_2102_03813.ncard_secantPlanes`,
  `Papers.arxiv_2102_03813.secantPlanes_nonempty`,
  `Papers.arxiv_2102_03813.ncard_tangentPlanes_secantPlanes`,
  `Papers.arxiv_2102_03813.planeBlackMultiplicity_secantPlanes`:
  secant plane count `q^3 - q`, nonemptiness, tangent plane count `(q + 1)^2`, and multiplicity `1`.
- `Papers.arxiv_2102_03813.ncard_planesThroughPoint_secantPlanes_of_mem`,
  `Papers.arxiv_2102_03813.ncard_planesThroughPoint_secantPlanes_of_notMem`,
  `Papers.arxiv_2102_03813.pointPlaneProperty_secantPlanes`,
  `Papers.arxiv_2102_03813.blackPoints_secantPlanes`,
  `Papers.arxiv_2102_03813.whitePoints_secantPlanes`,
  `Papers.arxiv_2102_03813.blackLines_secantPlanes`:
  point-plane incidence counts `q^2 - q` and `q^2`, `PointPlaneProperty`, and identification of
  black points, white points, and black lines with `𝒬`, `𝒬ᶜ`, and the generator lines of `𝒬`.
- `Papers.arxiv_2102_03813.ncard_inter_line_hyperbolicQuadric_mem`,
  `Papers.arxiv_2102_03813.linePlaneProperty_secantPlanes`,
  `Papers.arxiv_2102_03813.secantPlanes_satisfies_characterization`:
  line-quadric intersection counts `{0, 1, 2, q + 1}`, `LinePlaneProperty`, and the forward
  characterization bundle.
- `Papers.arxiv_2102_03813.exists_klein_secantPlanes_zmod_two`,
  `Papers.arxiv_2102_03813.exists_klein_secantPlanes_zmod_three`:
  concrete intended-domain witnesses in $\mathrm{PG}(3, 2)$ and $\mathrm{PG}(3, 3)$.

## Source correspondence

- `main.tex` (`arXiv:2102.03813v1`):
  - Section 1 (`main.tex` L40): point and line counts of $\mathcal{Q}$, plane intersection
    dichotomy (irreducible conic vs. two intersecting generators), counts $q^3 - q$ and $(q + 1)^2$
    of secant and tangent planes, point-secant-plane counts $q^2$ and $q^2 - q$, and
    line-secant-plane counts $0$, $q - 1$, $q$, $q + 1$.
  - Section 1 (`main.tex` `` L44–51, forward implication) and Section 2 (`main.tex`
    L55, L108–111, L180) / Section 3 (`main.tex` L209): realization of `(P1)`, `(P2)`,
    `blackPoints`, `whitePoints`, `tangentPlanes`, `planeBlackMultiplicity`, and `blackLines` on
    `secantPlanes 𝒬`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03813

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Characteristic-free polar duality for nondegenerate quaternary quadratic forms -/

section PolarDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def polarSubmodule (Q : QuadraticForm K V) (U : Submodule K V) : Submodule K V :=
  U.dualAnnihilator.comap Q.polarBilin

private lemma mem_polarSubmodule_iff {Q : QuadraticForm K V} {U : Submodule K V} {v : V} :
    v ∈ polarSubmodule Q U ↔ ∀ u ∈ U, QuadraticMap.polar Q v u = 0 := by
  simp [polarSubmodule, Submodule.mem_dualAnnihilator]

private lemma le_polarSubmodule_iff {Q : QuadraticForm K V} {U W : Submodule K V} :
    U ≤ polarSubmodule Q W ↔ W ≤ polarSubmodule Q U := by
  have aux : ∀ {A B : Submodule K V}, A ≤ polarSubmodule Q B → B ≤ polarSubmodule Q A :=
    fun h x hx ↦ mem_polarSubmodule_iff.mpr fun y hy ↦ by
      rw [QuadraticMap.polar_comm]; exact (mem_polarSubmodule_iff.mp (h hy)) x hx
  exact ⟨aux, aux⟩

private noncomputable def polarOrtho (Q : QuadraticForm K V)
    (L : Projectivization.Subspace K V) : Projectivization.Subspace K V :=
  (polarSubmodule Q L.submodule).projectivization

private lemma submodule_polarOrtho (Q : QuadraticForm K V) (L : Projectivization.Subspace K V) :
    (polarOrtho Q L).submodule = polarSubmodule Q L.submodule :=
  Projectivization.Subspace.submodule.apply_symm_apply _

private lemma le_polarOrtho_iff {Q : QuadraticForm K V} {L M : Projectivization.Subspace K V} :
    L ≤ polarOrtho Q M ↔ M ≤ polarOrtho Q L := by
  rw [← Projectivization.Subspace.submodule.map_rel_iff,
    ← Projectivization.Subspace.submodule.map_rel_iff,
    submodule_polarOrtho, submodule_polarOrtho, le_polarSubmodule_iff]

private noncomputable def polarPlane (Q : QuadraticForm K V) (p : ℙ K V) :
    Projectivization.Subspace K V :=
  polarOrtho Q (Projectivization.Subspace.span {p})

private lemma mem_polarOrtho_iff_le_polarPlane {Q : QuadraticForm K V}
    {L : Projectivization.Subspace K V} {p : ℙ K V} :
    p ∈ polarOrtho Q L ↔ L ≤ polarPlane Q p := by
  rw [← SetLike.mem_coe, ← Set.singleton_subset_iff,
    ← Projectivization.Subspace.span_le_subspace_iff, le_polarOrtho_iff, polarPlane]

private lemma mem_polarPlane_iff_arePolarOrthogonal {Q : QuadraticForm K V} {p r : ℙ K V} :
    r ∈ polarPlane Q p ↔ ArePolarOrthogonal Q p r := by
  rw [polarPlane, polarOrtho, Submodule.mem_projectivization_iff_submodule_le,
    Projectivization.Subspace.submodule_span_singleton, le_polarSubmodule_iff,
    arePolarOrthogonal_iff]
  exact ⟨fun h u hu v hv ↦ (mem_polarSubmodule_iff.mp (h hu)) v hv,
    fun h u hu ↦ mem_polarSubmodule_iff.mpr (h u hu)⟩

private lemma mem_polarPlane_comm {Q : QuadraticForm K V} {p r : ℙ K V} :
    r ∈ polarPlane Q p ↔ p ∈ polarPlane Q r := by
  rw [mem_polarPlane_iff_arePolarOrthogonal, mem_polarPlane_iff_arePolarOrthogonal,
    arePolarOrthogonal_comm]

private lemma finrank_add_finrank_polarOrtho (hV : Module.finrank K V = 4)
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) (L : Projectivization.Subspace K V) :
    Module.finrank K L.submodule + Module.finrank K (polarOrtho Q L).submodule = 4 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  have hinj : Function.Injective Q.polarBilin :=
    LinearMap.ker_eq_bot.mp (ker_polarBilin_eq_bot_of_nondegenerate_of_finrank_eq_four hV hQ)
  have hsurj : Function.Surjective Q.polarBilin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      _root_.Subspace.dual_finrank_eq.symm).mp hinj
  let e : V ≃ₗ[K] Module.Dual K V := LinearEquiv.ofBijective Q.polarBilin ⟨hinj, hsurj⟩
  have heq : polarSubmodule Q L.submodule = L.submodule.dualAnnihilator.map e.symm.toLinearMap := by
    ext v; simp only [polarSubmodule, Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, fun ⟨φ, hφ, hv⟩ ↦ ?_⟩
    subst hv; change e (e.symm φ) ∈ L.submodule.dualAnnihilator; rwa [e.apply_symm_apply]
  rw [submodule_polarOrtho, heq, LinearEquiv.finrank_map_eq,
    _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq, hV]

private lemma polarOrtho_polarOrtho (hV : Module.finrank K V = 4) {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (L : Projectivization.Subspace K V) :
    polarOrtho Q (polarOrtho Q L) = L := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  have hle : L ≤ polarOrtho Q (polarOrtho Q L) := le_polarOrtho_iff.mp le_rfl
  have h1 := finrank_add_finrank_polarOrtho hV hQ L
  have h2 := finrank_add_finrank_polarOrtho hV hQ (polarOrtho Q L)
  exact Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle) (by omega)).symm

private lemma finrank_polarPlane (hV : Module.finrank K V = 4) {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) (p : ℙ K V) :
    Module.finrank K (polarPlane Q p).submodule = 3 := by
  have h := finrank_add_finrank_polarOrtho hV hQ (Projectivization.Subspace.span {p})
  rw [Projectivization.Subspace.submodule_span_singleton, p.finrank_submodule] at h
  rw [polarPlane]; omega

private lemma polarPlane_injective (hV : Module.finrank K V = 4) {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) : Function.Injective (polarPlane Q) := by
  intro p q hpq
  have hspan : Projectivization.Subspace.span ({p} : Set (ℙ K V)) =
      Projectivization.Subspace.span {q} := by
    rw [← polarOrtho_polarOrtho hV hQ (Projectivization.Subspace.span {p}),
      ← polarOrtho_polarOrtho hV hQ (Projectivization.Subspace.span {q})]
    exact congrArg (polarOrtho Q) hpq
  exact Projectivization.submodule_injective (by
    simpa [Projectivization.Subspace.submodule_span_singleton] using
      congrArg Projectivization.Subspace.submodule hspan)

private lemma range_polarPlane_eq_planes (hV : Module.finrank K V = 4) {Q : QuadraticForm K V}
    (hQ : Q.Nondegenerate) : Set.range (polarPlane Q) = planes K V := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  ext π; simp only [Set.mem_range, mem_planes_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ finrank_polarPlane hV hQ p, fun hπ ↦ ?_⟩
  have hdim1 : Module.finrank K (polarOrtho Q π).submodule = 1 := by
    have h := finrank_add_finrank_polarOrtho hV hQ π; omega
  have hne_bot : (polarOrtho Q π).submodule ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim1; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let p : ℙ K V := mk K v hv0
  have hp_mem : p ∈ polarOrtho Q π :=
    (Projectivization.Subspace.mem_submodule_iff (polarOrtho Q π) hv0).mp hv_mem
  have hle : Projectivization.Subspace.span {p} ≤ polarOrtho Q π :=
    Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hp_mem)
  have hspan_eq : Projectivization.Subspace.span {p} = polarOrtho Q π :=
    Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
        (by rw [Projectivization.Subspace.submodule_span_singleton, p.finrank_submodule, hdim1]))
  exact ⟨p, by rw [polarPlane, hspan_eq, polarOrtho_polarOrtho hV hQ]⟩

private lemma nondegenerate_restrict_polarPlane_of_notMem (hV : Module.finrank K V = 4)
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {p : ℙ K V} (hp : p ∉ projectiveQuadric Q) :
    (Q.restrict (polarPlane Q p).submodule).Nondegenerate := by
  have hQp : Q p.rep ≠ 0 := mt mem_projectiveQuadric_iff_rep.mpr hp
  let U := (polarPlane Q p).submodule
  have hker_sub : ∀ x : (Q.restrict U).polarBilin.ker, x.1.1 ∈ p.submodule := fun x ↦ by
    have hx_orth : x.1.1 ∈ polarSubmodule Q U := mem_polarSubmodule_iff.mpr fun w hw ↦ by
      have hx0 := LinearMap.congr_fun (LinearMap.mem_ker.mp x.2) ⟨w, hw⟩
      simpa [LinearMap.domRestrict₁₂_apply, QuadraticMap.polarBilin_apply_apply] using hx0
    have hpol_eq : polarSubmodule Q U = p.submodule := by
      rw [← submodule_polarOrtho Q, polarPlane, polarOrtho_polarOrtho hV hQ,
        Projectivization.Subspace.submodule_span_singleton]
    rwa [hpol_eq] at hx_orth
  have hspan_rep : p.submodule = K ∙ p.rep := by
    rw [← Projectivization.Subspace.submodule_span_singleton,
      Projectivization.Subspace.submodule_span_eq_span_rep, Set.image_singleton]
  have hrad : (Q.restrict U).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hup : u.1 ∈ p.submodule := hker_sub ⟨u, LinearMap.mem_ker.mpr hu.2⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_rep ▸ hup)
    have hQu : Q u.1 = 0 := hu.1
    rw [← hc, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero, mul_self_eq_zero] at hQu
    rcases hQu with rfl | habs
    · exact Subtype.ext (by simp [← hc])
    · exact (hQp habs).elim
  let φ : (Q.restrict U).polarBilin.ker →ₗ[K] p.submodule :=
    { toFun := fun x ↦ ⟨x.1.1, hker_sub x⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥p.submodule → V) hxy))
  refine ⟨hrad, (LinearMap.rank_le_of_injective φ hφ_inj).trans_eq ?_⟩
  rw [← Module.finrank_eq_rank, p.finrank_submodule, Nat.cast_one]

private lemma generator_lines_inter_polarPlane_of_mem {Q : QuadraticForm K V}
    (h𝒬 : IsHyperbolicQuadric (projectiveQuadric Q)) {p : ℙ K V} (hp : p ∈ projectiveQuadric Q) :
    ∃ l₁ l₂ : Projectivization.Subspace K V,
      l₁ ∈ lines K V ∧ l₂ ∈ lines K V ∧ l₁ ≠ l₂ ∧
      (l₁ : Set (ℙ K V)) ⊆ projectiveQuadric Q ∧ (l₂ : Set (ℙ K V)) ⊆ projectiveQuadric Q ∧
      p ∈ (l₁ : Set (ℙ K V)) ∩ l₂ ∧
      (polarPlane Q p : Set (ℙ K V)) ∩ projectiveQuadric Q = (l₁ : Set (ℙ K V)) ∪ l₂ := by
  let G : Set (Projectivization.Subspace K V) :=
    {l : Projectivization.Subspace K V |
      Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ projectiveQuadric Q ∧ p ∈ l}
  have hG2 : G.ncard = 2 := (h𝒬.ncard_lines_through_eq hp).2
  obtain ⟨l₁, l₂, hne, hG_eq⟩ := Set.ncard_eq_two.mp hG2
  have hl₁G : l₁ ∈ G := hG_eq ▸ Set.mem_insert _ _
  have hl₂G : l₂ ∈ G := hG_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hgen_le : ∀ {l : Projectivization.Subspace K V}, l ∈ G →
      (l : Set (ℙ K V)) ⊆ (polarPlane Q p : Set (ℙ K V)) ∩ projectiveQuadric Q := by
    intro l ⟨_, hl_sub, hpl⟩ z hzl
    refine ⟨?_, hl_sub hzl⟩
    rw [SetLike.mem_coe, mem_polarPlane_iff_arePolarOrthogonal]
    by_cases hpz : p = z
    · exact hpz ▸ arePolarOrthogonal_self_of_mem_projectiveQuadric hp
    · rw [← joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hp (hl_sub hzl)]
      exact Set.Subset.trans (joinLine_le_iff.mpr ⟨hpl, SetLike.mem_coe.mp hzl⟩) hl_sub
  refine ⟨l₁, l₂, mem_lines_iff.mpr hl₁G.1, mem_lines_iff.mpr hl₂G.1, hne,
    hl₁G.2.1, hl₂G.2.1, ⟨hl₁G.2.2, hl₂G.2.2⟩, Set.Subset.antisymm ?_
    (Set.union_subset (hgen_le hl₁G) (hgen_le hl₂G))⟩
  rintro z ⟨hz_pol, hz_Q⟩
  by_cases hpz : z = p
  · exact Or.inl (hpz ▸ hl₁G.2.2)
  · have horth := mem_polarPlane_iff_arePolarOrthogonal.mp (SetLike.mem_coe.mp hz_pol)
    have hjoin_G : joinLine p z ∈ G :=
      ⟨finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hpz),
        (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hp hz_Q).mpr horth,
        mem_joinLine_left p z⟩
    rw [hG_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hjoin_G
    exact hjoin_G.elim (fun h1 ↦ Or.inl (h1 ▸ mem_joinLine_right p z))
      (fun h2 ↦ Or.inr (h2 ▸ mem_joinLine_right p z))

end PolarDuality

/-! ### 2. Plane intersections, counts, and incidences in $\mathrm{PG}(3, q)$ -/

section FiniteSecantPlanes

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma card_lt_card_cubed : Nat.card F < Nat.card F ^ 3 := by
  have hq := two_le_card_field (F := F)
  have hq2 : 4 ≤ Nat.card F ^ 2 := by nlinarith
  have hp : Nat.card F ^ 3 = Nat.card F * Nat.card F ^ 2 := by ring
  nlinarith

private lemma polarPlane_mem_secantPlanes_iff (hV : Module.finrank F V = 4)
    {Q : QuadraticForm F V} (hQ : Q.Nondegenerate) (hw : HasWittIndex Q 2) {p : ℙ F V} :
    polarPlane Q p ∈ secantPlanes (projectiveQuadric Q) ↔ p ∉ projectiveQuadric Q := by
  refine ⟨fun hsec hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨l₁, l₂, hl₁, hl₂, hne, _, _, hp12, heq⟩ :=
      generator_lines_inter_polarPlane_of_mem ⟨hV, Q, hQ, hw, rfl⟩ hp
    have hcard_union :
        ((polarPlane Q p : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = 2 * Nat.card F + 1 :=
      heq ▸ ncard_union_lines_of_ne_inter_nonempty hV (mem_lines_iff.mp hl₁)
        (mem_lines_iff.mp hl₂) hne ⟨p, hp12⟩
    have hcard_oval :
        ((polarPlane Q p : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = Nat.card F + 1 :=
      (isPlanarOval_iff.mp (mem_secantPlanes_iff_isIrreducibleConicInPlane.mp hsec).isPlanarOval)
        |>.2.2.2.2
    have hq := two_le_card_field (F := F); omega
  · exact mem_secantPlanes_iff_isIrreducibleConicInPlane.mpr
      (IsQuadricIrreducibleConicSection.isIrreducibleConicInPlane
        ⟨finrank_polarPlane hV hQ p, nondegenerate_restrict_polarPlane_of_notMem hV hQ hp⟩)

private lemma secantPlanes_eq_image_polarPlane (hV : Module.finrank F V = 4)
    {Q : QuadraticForm F V} (hQ : Q.Nondegenerate) (hw : HasWittIndex Q 2) :
    secantPlanes (projectiveQuadric Q) = polarPlane Q '' (Set.univ \ projectiveQuadric Q) := by
  ext π; refine ⟨fun hπ ↦ ?_, fun ⟨p, ⟨_, hp⟩, hπ⟩ ↦
    hπ ▸ (polarPlane_mem_secantPlanes_iff hV hQ hw).mpr hp⟩
  obtain ⟨p, rfl⟩ : π ∈ Set.range (polarPlane Q) :=
    (range_polarPlane_eq_planes hV hQ).symm ▸ secantPlanes_subset_planes _ hπ
  exact ⟨p, ⟨Set.mem_univ p, (polarPlane_mem_secantPlanes_iff hV hQ hw).mp hπ⟩, rfl⟩

private lemma tangentPlanes_secantPlanes_eq_image_polarPlane (hV : Module.finrank F V = 4)
    {Q : QuadraticForm F V} (hQ : Q.Nondegenerate) (hw : HasWittIndex Q 2) :
    tangentPlanes (secantPlanes (projectiveQuadric Q)) = polarPlane Q '' projectiveQuadric Q := by
  ext π; refine ⟨fun hπ ↦ ?_, fun ⟨p, hp, hπ⟩ ↦ hπ ▸ mem_tangentPlanes_iff.mpr
    ⟨finrank_polarPlane hV hQ p, fun hs ↦ (polarPlane_mem_secantPlanes_iff hV hQ hw).mp hs hp⟩⟩
  rw [mem_tangentPlanes_iff] at hπ
  obtain ⟨p, rfl⟩ : π ∈ Set.range (polarPlane Q) :=
    (range_polarPlane_eq_planes hV hQ).symm ▸ mem_planes_iff.mpr hπ.1
  refine ⟨p, ?_, rfl⟩
  by_contra hnp; exact hπ.2 ((polarPlane_mem_secantPlanes_iff hV hQ hw).mpr hnp)

private lemma planesThroughPoint_secantPlanes_eq_image (hV : Module.finrank F V = 4)
    {Q : QuadraticForm F V} (hQ : Q.Nondegenerate) (hw : HasWittIndex Q 2) (x : ℙ F V) :
    planesThroughPoint (secantPlanes (projectiveQuadric Q)) x =
      polarPlane Q '' ((polarPlane Q x : Set (ℙ F V)) \ projectiveQuadric Q) := by
  ext π; rw [mem_planesThroughPoint_iff, secantPlanes_eq_image_polarPlane hV hQ hw]
  exact ⟨fun ⟨⟨p, ⟨_, hp⟩, hπ⟩, hx⟩ ↦ ⟨p, ⟨mem_polarPlane_comm.mp (hπ ▸ hx), hp⟩, hπ⟩,
    fun ⟨p, ⟨hpx, hp⟩, hπ⟩ ↦ ⟨⟨p, ⟨Set.mem_univ p, hp⟩, hπ⟩, hπ ▸ mem_polarPlane_comm.mp hpx⟩⟩

private lemma planesThroughLine_secantPlanes_eq_image (hV : Module.finrank F V = 4)
    {Q : QuadraticForm F V} (hQ : Q.Nondegenerate) (hw : HasWittIndex Q 2)
    (l : Projectivization.Subspace F V) :
    planesThroughLine (secantPlanes (projectiveQuadric Q)) l =
      polarPlane Q '' ((polarOrtho Q l : Set (ℙ F V)) \ projectiveQuadric Q) := by
  ext π; rw [mem_planesThroughLine_iff, secantPlanes_eq_image_polarPlane hV hQ hw]
  exact ⟨fun ⟨⟨p, ⟨_, hp⟩, hπ⟩, hl⟩ ↦
      ⟨p, ⟨mem_polarOrtho_iff_le_polarPlane.mpr (hπ ▸ hl), hp⟩, hπ⟩,
    fun ⟨p, ⟨hpl, hp⟩, hπ⟩ ↦
      ⟨⟨p, ⟨Set.mem_univ p, hp⟩, hπ⟩, hπ ▸ mem_polarOrtho_iff_le_polarPlane.mp hpl⟩⟩

/-- A hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$ contains `2 * (Nat.card F + 1)` projective
lines. -/
theorem ncard_lines_in_hyperbolicQuadric {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    {l ∈ lines F V | (l : Set (ℙ F V)) ⊆ 𝒬}.ncard = 2 * (Nat.card F + 1) := by
  have heq : {l ∈ lines F V | (l : Set (ℙ F V)) ⊆ 𝒬} =
      {l : Projectivization.Subspace F V |
        Module.finrank F l.submodule = 2 ∧ (l : Set (ℙ F V)) ⊆ 𝒬} := by
    ext l; simp [mem_lines_iff]
  rw [heq]; exact h𝒬.ncard_lines_eq.2

/-- Every plane of $\mathrm{PG}(3, q)$ either belongs to `secantPlanes 𝒬` (meeting `𝒬` in an
irreducible conic) or belongs to `tangentPlanes (secantPlanes 𝒬)` and meets `𝒬` in the union of
two distinct intersecting generator lines of `𝒬`. -/
theorem plane_inter_hyperbolicQuadric_dichotomy {𝒬 : Set (ℙ F V)}
    (h𝒬 : IsHyperbolicQuadric 𝒬) {π : Projectivization.Subspace F V} (hπ : π ∈ planes F V) :
    π ∈ secantPlanes 𝒬 ∨
      (π ∈ tangentPlanes (secantPlanes 𝒬) ∧
        ∃ l₁ l₂ : Projectivization.Subspace F V,
          l₁ ∈ lines F V ∧ l₂ ∈ lines F V ∧ l₁ ≠ l₂ ∧
          (l₁ : Set (ℙ F V)) ⊆ 𝒬 ∧ (l₂ : Set (ℙ F V)) ⊆ 𝒬 ∧
          ((l₁ : Set (ℙ F V)) ∩ l₂).Nonempty ∧
          (π : Set (ℙ F V)) ∩ 𝒬 = (l₁ : Set (ℙ F V)) ∪ l₂) := by
  obtain ⟨hV, Q, hQ, hw, rfl⟩ := h𝒬
  obtain ⟨p, rfl⟩ : π ∈ Set.range (polarPlane Q) := (range_polarPlane_eq_planes hV hQ).symm ▸ hπ
  by_cases hp : p ∈ projectiveQuadric Q
  · obtain ⟨l₁, l₂, hl₁, hl₂, hne, hs₁, hs₂, hp12, hunion⟩ :=
      generator_lines_inter_polarPlane_of_mem ⟨hV, Q, hQ, hw, rfl⟩ hp
    exact Or.inr ⟨mem_tangentPlanes_iff.mpr ⟨finrank_polarPlane hV hQ p,
      fun hs ↦ (polarPlane_mem_secantPlanes_iff hV hQ hw).mp hs hp⟩,
      l₁, l₂, hl₁, hl₂, hne, hs₁, hs₂, ⟨p, hp12⟩, hunion⟩
  · exact Or.inl ((polarPlane_mem_secantPlanes_iff hV hQ hw).mpr hp)

/-- Every secant plane meets `𝒬` in `Nat.card F + 1` points. -/
theorem ncard_inter_secantPlane {𝒬 : Set (ℙ F V)} {π : Projectivization.Subspace F V}
    (hπ : π ∈ secantPlanes 𝒬) :
    ((π : Set (ℙ F V)) ∩ 𝒬).ncard = Nat.card F + 1 :=
  (isPlanarOval_iff.mp (mem_secantPlanes_iff_isIrreducibleConicInPlane.mp hπ).isPlanarOval).2.2.2.2

/-- A subspace `π` belongs to `tangentPlanes (secantPlanes 𝒬)` if and only if `π` is a plane of
$\mathrm{PG}(3, q)$ meeting `𝒬` in the union of two distinct intersecting generator lines of
`𝒬`. -/
theorem mem_tangentPlanes_secantPlanes_iff {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬)
    {π : Projectivization.Subspace F V} :
    π ∈ tangentPlanes (secantPlanes 𝒬) ↔
      π ∈ planes F V ∧
        ∃ l₁ l₂ : Projectivization.Subspace F V,
          l₁ ∈ lines F V ∧ l₂ ∈ lines F V ∧ l₁ ≠ l₂ ∧
          (l₁ : Set (ℙ F V)) ⊆ 𝒬 ∧ (l₂ : Set (ℙ F V)) ⊆ 𝒬 ∧
          ((l₁ : Set (ℙ F V)) ∩ l₂).Nonempty ∧
          (π : Set (ℙ F V)) ∩ 𝒬 = (l₁ : Set (ℙ F V)) ∪ l₂ := by
  refine ⟨fun hπ ↦ ?_, fun ⟨hπ, l₁, l₂, hl₁, hl₂, hne, _, _, hinter, heq⟩ ↦ ?_⟩
  · have hpl : π ∈ planes F V := mem_planes_iff.mpr (mem_tangentPlanes_iff.mp hπ).1
    exact (plane_inter_hyperbolicQuadric_dichotomy h𝒬 hpl).elim
      (fun hsec ↦ ((mem_tangentPlanes_iff.mp hπ).2 hsec).elim) (fun ⟨_, hex⟩ ↦ ⟨hpl, hex⟩)
  · refine mem_tangentPlanes_iff.mpr ⟨mem_planes_iff.mp hπ, fun hsec ↦ ?_⟩
    have hc1 := ncard_inter_secantPlane hsec
    have hc2 : ((π : Set (ℙ F V)) ∩ 𝒬).ncard = 2 * Nat.card F + 1 :=
      heq ▸ ncard_union_lines_of_ne_inter_nonempty h𝒬.1
        (mem_lines_iff.mp hl₁) (mem_lines_iff.mp hl₂) hne hinter
    have hq := two_le_card_field (F := F); omega

/-- Every tangent plane of a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$ meets `𝒬` in
`2 * Nat.card F + 1` points. -/
theorem ncard_inter_tangentPlane {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬)
    {π : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes (secantPlanes 𝒬)) :
    ((π : Set (ℙ F V)) ∩ 𝒬).ncard = 2 * Nat.card F + 1 := by
  obtain ⟨_, l₁, l₂, hl₁, hl₂, hne, _, _, hinter, heq⟩ :=
    (mem_tangentPlanes_secantPlanes_iff h𝒬).mp hπ
  exact heq ▸ ncard_union_lines_of_ne_inter_nonempty h𝒬.1
    (mem_lines_iff.mp hl₁) (mem_lines_iff.mp hl₂) hne hinter

/-- The number of secant planes of a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$ is
`Nat.card F ^ 3 - Nat.card F`. -/
theorem ncard_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    (secantPlanes 𝒬).ncard = Nat.card F ^ 3 - Nat.card F := by
  have hQ_card := h𝒬.ncard_eq
  obtain ⟨hV, Q, hQ, hw, rfl⟩ := h𝒬
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  rw [secantPlanes_eq_image_polarPlane hV hQ hw,
    Set.ncard_image_of_injective _ (polarPlane_injective hV hQ),
    Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), ncard_univ_points hV, hQ_card]
  have hq3 := card_lt_card_cubed (F := F)
  have hsq : (Nat.card F + 1) ^ 2 = Nat.card F ^ 2 + 2 * Nat.card F + 1 := by ring
  rw [hsq]; omega

/-- The family of secant planes of a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$ is nonempty. -/
theorem secantPlanes_nonempty {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    (secantPlanes 𝒬).Nonempty := by
  apply Set.nonempty_of_ncard_ne_zero
  rw [ncard_secantPlanes h𝒬]
  have hq3 := card_lt_card_cubed (F := F); omega

/-- The number of tangent planes of a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$ is
`(Nat.card F + 1) ^ 2`. -/
theorem ncard_tangentPlanes_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    (tangentPlanes (secantPlanes 𝒬)).ncard = (Nat.card F + 1) ^ 2 := by
  have hQ_card := h𝒬.ncard_eq
  obtain ⟨hV, Q, hQ, hw, rfl⟩ := h𝒬
  rw [tangentPlanes_secantPlanes_eq_image_polarPlane hV hQ hw,
    Set.ncard_image_of_injective _ (polarPlane_injective hV hQ), hQ_card]

/-- For the secant-plane family of a hyperbolic quadric `𝒬` in $\mathrm{PG}(3, q)$, the
plane-blackness parameter `planeBlackMultiplicity (secantPlanes 𝒬)` equals `1`. -/
theorem planeBlackMultiplicity_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    planeBlackMultiplicity (secantPlanes 𝒬) = 1 := by
  rw [planeBlackMultiplicity_def, ncard_secantPlanes h𝒬]
  have hq := two_le_card_field (F := F)
  have hq3 := card_lt_card_cubed (F := F)
  have hsub : Nat.card F ^ 3 - (Nat.card F ^ 3 - Nat.card F) = Nat.card F := by omega
  rw [hsub, Nat.div_self (by omega)]

/-- Every point `x ∈ 𝒬` on a hyperbolic quadric in $\mathrm{PG}(3, q)$ lies on
`Nat.card F ^ 2 - Nat.card F` secant planes. -/
theorem ncard_planesThroughPoint_secantPlanes_of_mem {𝒬 : Set (ℙ F V)}
    (h𝒬 : IsHyperbolicQuadric 𝒬) {x : ℙ F V} (hx : x ∈ 𝒬) :
    (planesThroughPoint (secantPlanes 𝒬) x).ncard = Nat.card F ^ 2 - Nat.card F := by
  obtain ⟨hV, Q, hQ, hw, rfl⟩ := h𝒬
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  have htan : polarPlane Q x ∈ tangentPlanes (secantPlanes (projectiveQuadric Q)) := by
    rw [tangentPlanes_secantPlanes_eq_image_polarPlane hV hQ hw]; exact ⟨x, hx, rfl⟩
  have hinter := ncard_inter_tangentPlane ⟨hV, Q, hQ, hw, rfl⟩ htan
  rw [planesThroughPoint_secantPlanes_eq_image hV hQ hw x,
    Set.ncard_image_of_injective _ (polarPlane_injective hV hQ),
    ← Set.sdiff_inter_self_eq_sdiff, Set.ncard_sdiff Set.inter_subset_right (Set.toFinite _),
    ncard_plane_points hV (finrank_polarPlane hV hQ x), Set.inter_comm, hinter]
  have hq := two_le_card_field (F := F)
  have hle : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
  omega

/-- Every point `x ∉ 𝒬` outside a hyperbolic quadric in $\mathrm{PG}(3, q)$ lies on
`Nat.card F ^ 2` secant planes. -/
theorem ncard_planesThroughPoint_secantPlanes_of_notMem {𝒬 : Set (ℙ F V)}
    (h𝒬 : IsHyperbolicQuadric 𝒬) {x : ℙ F V} (hx : x ∉ 𝒬) :
    (planesThroughPoint (secantPlanes 𝒬) x).ncard = Nat.card F ^ 2 := by
  obtain ⟨hV, Q, hQ, hw, rfl⟩ := h𝒬
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  have hinter := ncard_inter_secantPlane ((polarPlane_mem_secantPlanes_iff hV hQ hw).mpr hx)
  rw [planesThroughPoint_secantPlanes_eq_image hV hQ hw x,
    Set.ncard_image_of_injective _ (polarPlane_injective hV hQ),
    ← Set.sdiff_inter_self_eq_sdiff, Set.ncard_sdiff Set.inter_subset_right (Set.toFinite _),
    ncard_plane_points hV (finrank_polarPlane hV hQ x), Set.inter_comm, hinter]
  omega

/-- The family `secantPlanes 𝒬` of a hyperbolic quadric in $\mathrm{PG}(3, q)$ satisfies
`PointPlaneProperty`. -/
theorem pointPlaneProperty_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    PointPlaneProperty (secantPlanes 𝒬) := by
  rw [pointPlaneProperty_iff]; intro x; by_cases hx : x ∈ 𝒬
  · exact Or.inl (ncard_planesThroughPoint_secantPlanes_of_mem h𝒬 hx)
  · exact Or.inr (ncard_planesThroughPoint_secantPlanes_of_notMem h𝒬 hx)

/-- With respect to `secantPlanes 𝒬`, the set of black points coincides with `𝒬`. -/
theorem blackPoints_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    blackPoints (secantPlanes 𝒬) = 𝒬 := by
  ext x; rw [mem_blackPoints_iff]
  by_cases hx : x ∈ 𝒬
  · simp [hx, ncard_planesThroughPoint_secantPlanes_of_mem h𝒬 hx]
  · simp only [hx, iff_false]; rw [ncard_planesThroughPoint_secantPlanes_of_notMem h𝒬 hx]
    have hq := two_le_card_field (F := F)
    have hle : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
    omega

/-- With respect to `secantPlanes 𝒬`, the set of white points is the complement `𝒬ᶜ`. -/
theorem whitePoints_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    whitePoints (secantPlanes 𝒬) = 𝒬ᶜ := by
  ext x; rw [mem_whitePoints_iff, Set.mem_compl_iff]
  by_cases hx : x ∈ 𝒬
  · simp only [hx, not_true_eq_false, iff_false]
    rw [ncard_planesThroughPoint_secantPlanes_of_mem h𝒬 hx]
    have hq := two_le_card_field (F := F)
    have hle : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
    omega
  · simp [hx, ncard_planesThroughPoint_secantPlanes_of_notMem h𝒬 hx]

/-- With respect to `secantPlanes 𝒬`, the black lines are precisely the generator lines of `𝒬`. -/
theorem blackLines_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    blackLines (secantPlanes 𝒬) = {l ∈ lines F V | (l : Set (ℙ F V)) ⊆ 𝒬} := by
  ext l; simp [mem_blackLines_iff, blackPoints_secantPlanes h𝒬, mem_lines_iff]

/-- Every projective line `l` (`finrank = 2`) in $\mathrm{PG}(3, q)$ meets a hyperbolic quadric `𝒬`
in `0`, `1`, `2`, or `Nat.card F + 1` points. -/
theorem ncard_inter_line_hyperbolicQuadric_mem {𝒬 : Set (ℙ F V)}
    (h𝒬 : IsHyperbolicQuadric 𝒬) {l : Projectivization.Subspace F V}
    (hl : Module.finrank F l.submodule = 2) :
    ((l : Set (ℙ F V)) ∩ 𝒬).ncard ∈ ({0, 1, 2, Nat.card F + 1} : Set ℕ) := by
  obtain ⟨hV, Q, _, _, rfl⟩ := h𝒬
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  set S : Set (ℙ F V) := (l : Set (ℙ F V)) ∩ projectiveQuadric Q
  by_cases hle : S.ncard ≤ 2
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · push Not at hle
    obtain ⟨p₁, hp₁⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hc1 : (S \ {p₁}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hp₁
    obtain ⟨p₂, hp₂⟩ : (S \ {p₁}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hc2 : ((S \ {p₁}) \ {p₂}).ncard = (S \ {p₁}).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem hp₂
    obtain ⟨p₃, hp₃⟩ : ((S \ {p₁}) \ {p₂}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have heq : S = l := Set.inter_eq_left.mpr <|
      line_subset_projectiveQuadric_of_three_mem hl hp₁.1 hp₂.1.1 hp₃.1.1.1
        hp₁.2 hp₂.1.2 hp₃.1.1.2 (Ne.symm (Set.mem_singleton_iff.not.mp hp₂.2))
        (Ne.symm (Set.mem_singleton_iff.not.mp hp₃.1.2))
        (Ne.symm (Set.mem_singleton_iff.not.mp hp₃.2))
    simp only [heq, ncard_line_points hV hl, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]

/-- The family `secantPlanes 𝒬` of a hyperbolic quadric in $\mathrm{PG}(3, q)$ satisfies
`LinePlaneProperty`: every line lies on `0`, `q - 1`, `q`, or `q + 1` secant planes. -/
theorem linePlaneProperty_secantPlanes {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    LinePlaneProperty (secantPlanes 𝒬) := by
  rw [linePlaneProperty_iff]; intro l hl
  have hQ_hyp := h𝒬
  obtain ⟨hV, Q, hQ, hw, rfl⟩ := h𝒬
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  have hm : Module.finrank F (polarOrtho Q l).submodule = 2 := by
    have h := finrank_add_finrank_polarOrtho hV hQ l; omega
  rw [planesThroughLine_secantPlanes_eq_image hV hQ hw l,
    Set.ncard_image_of_injective _ (polarPlane_injective hV hQ),
    ← Set.sdiff_inter_self_eq_sdiff, Set.ncard_sdiff Set.inter_subset_right (Set.toFinite _),
    Set.inter_comm, ncard_line_points hV hm]
  have hk := ncard_inter_line_hyperbolicQuadric_mem hQ_hyp hm
  have hq := two_le_card_field (F := F)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk ⊢
  rcases hk with h0 | h1 | h2 | hfull <;> omega

/-- Forward direction of the main characterization theorem: for any hyperbolic quadric `𝒬` in
$\mathrm{PG}(3, q)$, `secantPlanes 𝒬` is a nonempty family of planes satisfying both
`PointPlaneProperty` and `LinePlaneProperty`. -/
theorem secantPlanes_satisfies_characterization {𝒬 : Set (ℙ F V)} (h𝒬 : IsHyperbolicQuadric 𝒬) :
    secantPlanes 𝒬 ⊆ planes F V ∧ (secantPlanes 𝒬).Nonempty ∧
      PointPlaneProperty (secantPlanes 𝒬) ∧ LinePlaneProperty (secantPlanes 𝒬) :=
  ⟨secantPlanes_subset_planes 𝒬, secantPlanes_nonempty h𝒬,
    pointPlaneProperty_secantPlanes h𝒬, linePlaneProperty_secantPlanes h𝒬⟩

end FiniteSecantPlanes

/-! ### 3. Concrete witnesses over `ZMod 2` ($q = 2$) and `ZMod 3` ($q = 3$) -/

section ConcreteWitnesses

/-- Concrete intended-domain witness in characteristic `2` ($\mathrm{PG}(3, 2)$): the secant planes
`𝒮₂ = secantPlanes (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 2)))` form a nonempty
`6`-element family of planes satisfying `PointPlaneProperty` and `LinePlaneProperty`. -/
theorem exists_klein_secantPlanes_zmod_two :
    ∃ 𝒮₂ : Set (Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2)),
      𝒮₂ = secantPlanes (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 2))) ∧
      𝒮₂ ⊆ planes (ZMod 2) (Fin 4 → ZMod 2) ∧ 𝒮₂.Nonempty ∧ 𝒮₂.ncard = 6 ∧
      PointPlaneProperty 𝒮₂ ∧ LinePlaneProperty 𝒮₂ := by
  have h𝒬 := isHyperbolicQuadric_kleinQuadric (ZMod 2)
  refine ⟨secantPlanes (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 2))),
    rfl, secantPlanes_subset_planes _, secantPlanes_nonempty h𝒬, ?_,
    pointPlaneProperty_secantPlanes h𝒬, linePlaneProperty_secantPlanes h𝒬⟩
  rw [ncard_secantPlanes h𝒬, Nat.card_zmod]; norm_num

/-- Concrete intended-domain witness in odd characteristic ($\mathrm{PG}(3, 3)$): the secant planes
`𝒮₃ = secantPlanes (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 3)))` form a nonempty
`24`-element family of planes satisfying `PointPlaneProperty` and `LinePlaneProperty`. -/
theorem exists_klein_secantPlanes_zmod_three :
    ∃ 𝒮₃ : Set (Projectivization.Subspace (ZMod 3) (Fin 4 → ZMod 3)),
      𝒮₃ = secantPlanes (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 3))) ∧
      𝒮₃ ⊆ planes (ZMod 3) (Fin 4 → ZMod 3) ∧ 𝒮₃.Nonempty ∧ 𝒮₃.ncard = 24 ∧
      PointPlaneProperty 𝒮₃ ∧ LinePlaneProperty 𝒮₃ := by
  have h𝒬 := isHyperbolicQuadric_kleinQuadric (ZMod 3)
  refine ⟨secantPlanes (projectiveQuadric (QuadraticForm.kleinQuadric (ZMod 3))),
    rfl, secantPlanes_subset_planes _, secantPlanes_nonempty h𝒬, ?_,
    pointPlaneProperty_secantPlanes h𝒬, linePlaneProperty_secantPlanes h𝒬⟩
  rw [ncard_secantPlanes h𝒬, Nat.card_zmod]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2102_03813
