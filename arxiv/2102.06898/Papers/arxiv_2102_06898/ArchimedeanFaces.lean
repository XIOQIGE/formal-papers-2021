module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Archimedean Classes and Cone Faces

This module formalizes Archimedean classes, Barker's lemma on smallest faces, regular faces of the
positive cone, and the order-theoretic characterizations in McCarthy, Mikkola, and Thomas
(`arXiv:2102.06898v1`, Section 3.1, Appendix B, and Appendix C):
1. Lemma `\ref{l:wdom}`: cone comparison characterization of weak domination.
2. Barker's lemma (`mem_smallestFace_iff`), regular faces (`RegularFace`), and Proposition
   `\ref{p:faces}` (i)–(iv), including the order isomorphism
   `ArchimedeanClass M ≃o (RegularFace (positiveCone e))ᵒᵈ`
   (`archimedeanClassOrderIsoRegularFaceDual`).
3. Order-theoretic characterizations `\ref{p:val:Ar}` (`|ArchCl| ≤ 2`), `\ref{p:val:SD}`
   (minimum element), and `\ref{p:val:CD}` (countable coinitial subset).

## Main declarations

* `weaklyDominates_iff_exists_pos_smul_sub_le`: Lemma `\ref{l:wdom}`.
* `smallestFace`, `mem_smallestFace_iff`, `RegularFace`: smallest face and Barker's lemma.
* `weaklyDominates_iff_smallestFace_le`, `archimedeanClassOrderIsoRegularFaceDual`,
  `isMin_archimedeanClass_iff`, `archimedeanClass_min_unique`: Proposition `\ref{p:faces}`
  (i)–(iv).
* `archimedeanClassMk_eq_top_of_le`, `archimedeanClassMk_eq_top_iff`,
  `archimedeanClassMk_eq_top_iff_indiff`: characterization of the maximal Archimedean class `⊤`
  as indifferent pairs (`main.tex` line 1195).
* `isArchimedeanDom_iff_mk_archimedeanClass_le_two`,
  `hasSingletonDomination_iff_exists_min_archimedeanClass`,
  `hasCountableDomination_iff_exists_countable_coinitial`: `\ref{p:val:Ar}`, `\ref{p:val:SD}`,
  `\ref{p:val:CD}`.

## Source correspondence

* `main.tex`:
  * Section 3.1 (lines 1181–1211): `archimedeanClassMk_eq_top_of_le`,
    `archimedeanClassMk_eq_top_iff`, `archimedeanClassMk_eq_top_iff_indiff`, `\ref{p:val:Ar}`,
    `\ref{p:val:SD}`, `\ref{p:val:CD}`.
  * Appendix B (lines 2565–2637): `smallestFace`, Barker's lemma, `RegularFace`,
    Proposition `\ref{p:faces}`.
  * Appendix C (lines 3082–3113): Lemma `\ref{l:wdom}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

/-! ### Appendix C (`l:wdom`) and Appendix B (`p:faces`, Barker's Lemma, Archimedean Classes) -/

section FacesAndArchimedean

/-- Lemma `\ref{l:wdom}`: for `(s, t) ∈ Γ_≿`, `x, y ∈ M`, and `μ > 0`, there exists `λ > 0` with
`λ(e x - e y) ≿_V μ(e s - e t)` if and only if `(x, y) ∈ Γ_≿` and `(x, y)` weakly dominates
`(s, t)`. -/
theorem weaklyDominates_iff_exists_pos_smul_sub_le
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M]
    {s t : M} (hst : t ≤ s) (x y : M) {μ : ℝ} (hμ : 0 < μ) :
    (∃ l : ℝ, 0 < l ∧ (linearExtension e).le (μ • (e s - e t)) (l • (e x - e y))) ↔
      y ≤ x ∧ WeaklyDominates M (x, y) (s, t) := by
  rw [weaklyDominates_iff]
  constructor
  · rintro ⟨l, hl, hle⟩
    change l • (e x - e y) - μ • (e s - e t) ∈ positiveCone e at hle
    have hst_cone : μ • (e s - e t) ∈ positiveCone e :=
      (positiveCone e).smul_mem hμ.le (mem_positiveCone_of_le e hst)
    have hlxy_cone : l • (e x - e y) ∈ positiveCone e := by
      have heq : l • (e x - e y) = (l • (e x - e y) - μ • (e s - e t)) + μ • (e s - e t) := by
        abel
      rw [heq]
      exact (positiveCone e).add_mem hle hst_cone
    have hxy_cone : e x - e y ∈ positiveCone e := by
      have hinv := (positiveCone e).smul_mem (inv_nonneg.mpr hl.le) hlxy_cone
      rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at hinv
    have hxy : y ≤ x := (le_iff_sub_mem_positiveCone e x y).mpr hxy_cone
    have hlμ : 0 < l + μ := add_pos hl hμ
    let α : unitInterval := ⟨l / (l + μ),
      ⟨div_nonneg hl.le hlμ.le, (div_le_one hlμ).mpr (le_add_of_nonneg_right hμ.le)⟩⟩
    have h1α : 1 - (α : ℝ) = μ / (l + μ) := by
      change 1 - l / (l + μ) = μ / (l + μ)
      field_simp [hlμ.ne']
      ring
    have hα_pos : 0 < α := by change (0 : ℝ) < l / (l + μ); exact div_pos hl hlμ
    have hα_lt : α < 1 := by
      change l / (l + μ) < 1
      exact (div_lt_one hlμ).mpr (lt_add_of_pos_right l hμ)
    have hmix_cone :
        e (MixtureSpace.mix x t α) - e (MixtureSpace.mix y s α) ∈ positiveCone e := by
      rw [e.map_mix x t α, e.map_mix y s α]
      have heq : ((α : ℝ) • e x + (1 - (α : ℝ)) • e t) -
          ((α : ℝ) • e y + (1 - (α : ℝ)) • e s) =
          (l + μ)⁻¹ • (l • (e x - e y) - μ • (e s - e t)) := by
        have hαval : (α : ℝ) = l / (l + μ) := rfl
        rw [hαval, h1α]
        simp only [smul_sub, smul_smul]
        have h1 : (l + μ)⁻¹ * l = l / (l + μ) := by ring
        have h2 : (l + μ)⁻¹ * μ = μ / (l + μ) := by ring
        rw [h1, h2]
        abel
      rw [heq]
      exact (positiveCone e).smul_mem (inv_nonneg.mpr hlμ.le) hle
    exact ⟨hxy, α, hα_pos, hα_lt, (le_iff_sub_mem_positiveCone e _ _).mpr hmix_cone⟩
  · rintro ⟨_, α, hα0, hα1, hmix⟩
    have h1α : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
    let l : ℝ := (α : ℝ) * μ / (1 - (α : ℝ))
    have hl : 0 < l := div_pos (mul_pos hα0 hμ) h1α
    refine ⟨l, hl, ?_⟩
    change l • (e x - e y) - μ • (e s - e t) ∈ positiveCone e
    have hmix_cone :
        e (MixtureSpace.mix x t α) - e (MixtureSpace.mix y s α) ∈ positiveCone e :=
      (le_iff_sub_mem_positiveCone e _ _).mp hmix
    rw [e.map_mix x t α, e.map_mix y s α] at hmix_cone
    have hscale : l • (e x - e y) - μ • (e s - e t) =
        (μ / (1 - (α : ℝ))) • (((α : ℝ) • e x + (1 - (α : ℝ)) • e t) -
          ((α : ℝ) • e y + (1 - (α : ℝ)) • e s)) := by
      simp only [l, smul_sub, smul_add, smul_smul]
      have h1 : (μ / (1 - (α : ℝ))) * (α : ℝ) = (α : ℝ) * μ / (1 - (α : ℝ)) := by ring
      have h2 : (μ / (1 - (α : ℝ))) * (1 - (α : ℝ)) = μ := by
        field_simp [h1α.ne']
      rw [h1, h2]
      abel
    rw [hscale]
    exact (positiveCone e).smul_mem (div_nonneg hμ.le h1α.le) hmix_cone

/-- The smallest face `Φ(v)` of a pointed cone `C` containing `v ∈ C`. -/
def smallestFace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) {v : V} (_hv : v ∈ C) : PointedCone.Face C :=
  sInf {F : PointedCone.Face C | v ∈ F}

theorem mem_smallestFace_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) {v : V} (hv : v ∈ C) :
    v ∈ smallestFace C hv := by
  have hmem : v ∈ (smallestFace C hv : PointedCone ℝ V) := by
    change v ∈ (sInf {F : PointedCone.Face C | v ∈ F} : PointedCone.Face C)
    rw [← PointedCone.Face.mem_toPointedCone]
    have hs :
        ((sInf {F : PointedCone.Face C | v ∈ F} : PointedCone.Face C) : PointedCone ℝ V) =
          C ⊓ sInf {F.1 | F ∈ {F : PointedCone.Face C | v ∈ F}} := rfl
    rw [hs, Submodule.mem_inf, Submodule.mem_sInf]
    refine ⟨hv, ?_⟩
    rintro S ⟨F, hFv, rfl⟩
    exact hFv
  exact hmem

theorem smallestFace_le_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V} {v : V} (hv : v ∈ C) {F : PointedCone.Face C} (hvF : v ∈ F) :
    smallestFace C hv ≤ F :=
  sInf_le hvF

private def barkerPointedCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) (v : V) (hv : v ∈ C) : PointedCone ℝ V where
  carrier := {w : V | w ∈ C ∧ ∃ l : ℝ, 0 < l ∧ v - l • w ∈ C}
  zero_mem' := ⟨C.zero_mem, 1, one_pos, by simpa using hv⟩
  add_mem' := by
    rintro w₁ w₂ ⟨hw₁C, l₁, hl₁, hv₁⟩ ⟨hw₂C, l₂, hl₂, hv₂⟩
    refine ⟨C.add_mem hw₁C hw₂C, (l₁ * l₂) / (l₁ + l₂), by positivity, ?_⟩
    have hl12 : 0 < l₁ + l₂ := add_pos hl₁ hl₂
    have hsum : l₂ / (l₁ + l₂) + l₁ / (l₁ + l₂) = 1 := by
      field_simp [hl12.ne']
      ring
    have h1 : (l₂ / (l₁ + l₂)) * l₁ = (l₁ * l₂) / (l₁ + l₂) := by ring
    have h2 : (l₁ / (l₁ + l₂)) * l₂ = (l₁ * l₂) / (l₁ + l₂) := by ring
    have heq : v - ((l₁ * l₂) / (l₁ + l₂)) • (w₁ + w₂) =
        (l₂ / (l₁ + l₂)) • (v - l₁ • w₁) + (l₁ / (l₁ + l₂)) • (v - l₂ • w₂) := by
      calc v - ((l₁ * l₂) / (l₁ + l₂)) • (w₁ + w₂)
          = (l₂ / (l₁ + l₂) + l₁ / (l₁ + l₂)) • v -
              ((l₁ * l₂) / (l₁ + l₂)) • (w₁ + w₂) := by rw [hsum, one_smul]
        _ = (l₂ / (l₁ + l₂)) • (v - l₁ • w₁) + (l₁ / (l₁ + l₂)) • (v - l₂ • w₂) := by
            simp only [add_smul, smul_add, smul_sub, smul_smul, h1, h2]
            abel
    rw [heq]
    exact C.add_mem
      (C.smul_mem (div_nonneg hl₂.le hl12.le) hv₁)
      (C.smul_mem (div_nonneg hl₁.le hl12.le) hv₂)
  smul_mem' := by
    rintro c w ⟨hwC, l, hl, hv_sub⟩
    refine ⟨C.smul_mem c.2 hwC, ?_⟩
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · have hc : (c : ℝ) = 0 := hc0.symm
      refine ⟨1, one_pos, ?_⟩
      change v - (1 : ℝ) • ((c : ℝ) • w) ∈ C
      rw [hc, zero_smul, smul_zero, sub_zero]
      exact hv
    · refine ⟨l / c, div_pos hl hcpos, ?_⟩
      change v - (l / (c : ℝ)) • ((c : ℝ) • w) ∈ C
      rw [smul_smul, div_mul_cancel₀ l hcpos.ne']
      exact hv_sub

private def barkerFace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) {v : V} (hv : v ∈ C) : PointedCone.Face C where
  toSubmodule := barkerPointedCone C v hv
  isFaceOf := by
    apply PointedCone.IsFaceOf.of_mem_of_add_mem_left
    · intro w hw
      exact hw.1
    · rintro x y hxC hyC ⟨_, l, hl, hxy⟩
      refine ⟨hxC, l, hl, ?_⟩
      have heq : v - l • x = (v - l • (x + y)) + l • y := by
        rw [smul_add]
        abel
      rw [heq]
      exact C.add_mem hxy (C.smul_mem hl.le hyC)

/-- Barker's lemma (`\citet[Lemma 2.8]{gB1973}`): for `v ∈ C`, `w ∈ smallestFace C hv` if and only
if `w ∈ C` and there exists `λ > 0` such that `v - λ • w ∈ C`. -/
theorem mem_smallestFace_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) {v : V} (hv : v ∈ C) (w : V) :
    w ∈ smallestFace C hv ↔ w ∈ C ∧ ∃ l : ℝ, 0 < l ∧ v - l • w ∈ C := by
  constructor
  · intro hw
    have hv_barker : v ∈ barkerFace C hv := ⟨hv, 1, one_pos, by simp⟩
    exact (smallestFace_le_of_mem hv hv_barker) hw
  · rintro ⟨hwC, l, hl, hsub⟩
    have hcomb : v = l • w + (v - l • w) := by abel
    have hv_mem : l • w + (v - l • w) ∈ smallestFace C hv := by
      rw [← hcomb]
      exact mem_smallestFace_self C hv
    exact (smallestFace C hv).isFaceOf.mem_of_smul_add_mem hwC hsub hl hv_mem

theorem smallestFace_le_iff_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) {v₁ v₂ : V} (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C) :
    smallestFace C hv₁ ≤ smallestFace C hv₂ ↔ v₁ ∈ smallestFace C hv₂ :=
  ⟨fun hle ↦ hle (mem_smallestFace_self C hv₁), fun hmem ↦ smallestFace_le_of_mem hv₁ hmem⟩

/-- A face `F` of `C` is regular if `F = smallestFace C hv` for some `v ∈ C`. -/
def RegularFace {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V) : Type _ :=
  {F : PointedCone.Face C // ∃ (v : V) (hv : v ∈ C), F = smallestFace C hv}

instance instPartialOrderRegularFace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) : PartialOrder (RegularFace C) :=
  inferInstanceAs
    (PartialOrder {F : PointedCone.Face C // ∃ (v : V) (hv : v ∈ C), F = smallestFace C hv})

@[ext]
theorem RegularFace.ext {V : Type*} [AddCommGroup V] [Module ℝ V] {C : PointedCone ℝ V}
    {F₁ F₂ : RegularFace C} (h : F₁.1 = F₂.1) : F₁ = F₂ :=
  Subtype.ext h

/-- Proposition `\ref{p:faces}` (i): for `(x, y), (s, t) ∈ Γ_≿`, `(x, y)` weakly dominates
`(s, t)` if and only if `Φ(e s - e t) ⊆ Φ(e x - e y)`. -/
theorem weaklyDominates_iff_smallestFace_le
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M]
    {x y s t : M} (hxy : y ≤ x) (hst : t ≤ s) :
    WeaklyDominates M (x, y) (s, t) ↔
      smallestFace (positiveCone e) (mem_positiveCone_of_le e hst) ≤
        smallestFace (positiveCone e) (mem_positiveCone_of_le e hxy) := by
  rw [smallestFace_le_iff_mem, mem_smallestFace_iff]
  have hst_cone : e s - e t ∈ positiveCone e := mem_positiveCone_of_le e hst
  refine ⟨fun hdom ↦ ⟨hst_cone, ?_⟩, fun ⟨_, l, hl, hsub⟩ ↦ ?_⟩
  · have h := (weaklyDominates_iff_exists_pos_smul_sub_le e hst x y one_pos).mpr ⟨hxy, hdom⟩
    rcases h with ⟨l, hl, hle⟩
    change l • (e x - e y) - (1 : ℝ) • (e s - e t) ∈ positiveCone e at hle
    rw [one_smul] at hle
    refine ⟨l⁻¹, inv_pos.mpr hl, ?_⟩
    have heq : (e x - e y) - l⁻¹ • (e s - e t) =
        l⁻¹ • (l • (e x - e y) - (e s - e t)) := by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [heq]
    exact (positiveCone e).smul_mem (inv_nonneg.mpr hl.le) hle
  · refine ((weaklyDominates_iff_exists_pos_smul_sub_le e hst x y one_pos).mp
      ⟨l⁻¹, inv_pos.mpr hl, ?_⟩).2
    change l⁻¹ • (e x - e y) - (1 : ℝ) • (e s - e t) ∈ positiveCone e
    rw [one_smul]
    have heq : l⁻¹ • (e x - e y) - (e s - e t) =
        l⁻¹ • ((e x - e y) - l • (e s - e t)) := by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [heq]
    exact (positiveCone e).smul_mem (inv_nonneg.mpr hl.le) hsub

/-- Proposition `\ref{p:faces}` (ii): weak dominance is reflexive on `Γ_≿`. -/
theorem weaklyDominates_refl_of_mem_preorderGraph
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    {p : M × M} (hp : p ∈ PreorderGraph M) :
    WeaklyDominates M p p := by
  rcases p with ⟨x, y⟩
  exact (weaklyDominates_iff_smallestFace_le
    (EfficientEmbedding.canonicalEfficientEmbedding M) hp hp).mpr le_rfl

/-- Proposition `\ref{p:faces}` (ii): weak dominance is transitive on `Γ_≿`. -/
theorem weaklyDominates_trans_of_mem_preorderGraph
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    {p q r : M × M} (hp : p ∈ PreorderGraph M) (hq : q ∈ PreorderGraph M)
    (hr : r ∈ PreorderGraph M)
    (hpq : WeaklyDominates M p q) (hqr : WeaklyDominates M q r) :
    WeaklyDominates M p r := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨s, t⟩
  rcases r with ⟨u, v⟩
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  have h1 := (weaklyDominates_iff_smallestFace_le e hp hq).mp hpq
  have h2 := (weaklyDominates_iff_smallestFace_le e hq hr).mp hqr
  exact (weaklyDominates_iff_smallestFace_le e hp hr).mpr (h2.trans h1)

/-- Equivalence relation on `Γ_≿` identifying pairs that mutually weakly dominate each other. -/
@[instance_reducible]
def archimedeanSetoid (M : Type*) [MixtureSpace M] [Preorder M] [IsMixturePreorder M] :
    Setoid (PreorderGraph M) where
  r p q := WeaklyDominates M p.1 q.1 ∧ WeaklyDominates M q.1 p.1
  iseqv :=
    { refl := fun p ↦
        ⟨weaklyDominates_refl_of_mem_preorderGraph p.2,
         weaklyDominates_refl_of_mem_preorderGraph p.2⟩
      symm := fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      trans := fun {p q r} ⟨hpq, hqp⟩ ⟨hqr, hrq⟩ ↦
        ⟨weaklyDominates_trans_of_mem_preorderGraph p.2 q.2 r.2 hpq hqr,
         weaklyDominates_trans_of_mem_preorderGraph r.2 q.2 p.2 hrq hqp⟩ }

/-- The set `Π_≿` of Archimedean classes of `(M, ≿)`, ordered by `[(x, y)] ≤ [(s, t)]`
iff `(x, y)` weakly dominates `(s, t)` (matching `[(s, t)] ≥ [(x, y)]` in standard valuation
convention). -/
def ArchimedeanClass (M : Type*) [MixtureSpace M] [Preorder M] [IsMixturePreorder M] : Type _ :=
  Quotient (archimedeanSetoid M)

section ArchimedeanOrder

variable {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]

/-- Quotient projection `Γ_≿ → ArchimedeanClass M`. -/
def archimedeanClassMk (p : PreorderGraph M) : ArchimedeanClass M :=
  @Quotient.mk (PreorderGraph M) (archimedeanSetoid M) p

theorem ArchimedeanClass.ind {motive : ArchimedeanClass M → Prop}
    (h : ∀ p : PreorderGraph M, motive (archimedeanClassMk p))
    (a : ArchimedeanClass M) : motive a :=
  Quotient.inductionOn a h

theorem archimedeanClassMk_sound {p q : PreorderGraph M}
    (hpq : WeaklyDominates M p.1 q.1) (hqp : WeaklyDominates M q.1 p.1) :
    archimedeanClassMk p = archimedeanClassMk q :=
  Quotient.sound ⟨hpq, hqp⟩

theorem archimedeanClassMk_exact {p q : PreorderGraph M}
    (h : archimedeanClassMk p = archimedeanClassMk q) :
    WeaklyDominates M p.1 q.1 ∧ WeaklyDominates M q.1 p.1 :=
  Quotient.exact h

theorem archimedeanClass_exists_rep (a : ArchimedeanClass M) :
    ∃ p : PreorderGraph M, archimedeanClassMk p = a :=
  Quotient.exists_rep a

instance instPartialOrderArchimedeanClass : PartialOrder (ArchimedeanClass M) where
  le a b := Quotient.liftOn₂ a b (fun p q ↦ WeaklyDominates M p.1 q.1)
    (fun p₁ q₁ p₂ q₂ hp hq ↦ propext ⟨
      fun h ↦ weaklyDominates_trans_of_mem_preorderGraph p₂.2 p₁.2 q₂.2 hp.2
        (weaklyDominates_trans_of_mem_preorderGraph p₁.2 q₁.2 q₂.2 h hq.1),
      fun h ↦ weaklyDominates_trans_of_mem_preorderGraph p₁.2 p₂.2 q₁.2 hp.1
        (weaklyDominates_trans_of_mem_preorderGraph p₂.2 q₂.2 q₁.2 h hq.2)⟩)
  le_refl a := by
    induction a using ArchimedeanClass.ind with
    | h p => exact weaklyDominates_refl_of_mem_preorderGraph p.2
  le_trans a b c := by
    induction a using ArchimedeanClass.ind with
    | h p =>
      induction b using ArchimedeanClass.ind with
      | h q =>
        induction c using ArchimedeanClass.ind with
        | h r => exact weaklyDominates_trans_of_mem_preorderGraph p.2 q.2 r.2
  le_antisymm a b := by
    induction a using ArchimedeanClass.ind with
    | h p =>
      induction b using ArchimedeanClass.ind with
      | h q => exact fun hpq hqp ↦ archimedeanClassMk_sound hpq hqp

@[simp]
theorem archimedeanClassMk_le_iff (p q : PreorderGraph M) :
    archimedeanClassMk p ≤ archimedeanClassMk q ↔ WeaklyDominates M p.1 q.1 :=
  Iff.rfl

theorem weaklyDominates_diag (p : PreorderGraph M) (x₀ : M) :
    WeaklyDominates M p.1 (x₀, x₀) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf0 : 0 < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  refine ⟨half, hhalf0, hhalf1, ?_⟩
  change MixtureSpace.mix p.1.2 x₀ half ≤ MixtureSpace.mix p.1.1 x₀ half
  exact (IsMixturePreorder.mix_le_mix_iff p.1.2 p.1.1 x₀ half hhalf0 hhalf1).mp p.2

noncomputable instance instOrderTopArchimedeanClass : OrderTop (ArchimedeanClass M) where
  top := archimedeanClassMk ⟨(Classical.arbitrary M, Classical.arbitrary M), le_rfl⟩
  le_top a := by
    induction a using ArchimedeanClass.ind with
    | h p => exact weaklyDominates_diag p (Classical.arbitrary M)

/-- Proposition `\ref{p:faces}` (iii): under an efficient embedding `e : EfficientEmbedding M V`,
`ArchimedeanClass M` (where `[(x, y)] ≥ [(s, t)]` iff `(s, t)` weakly dominates `(x, y)`) is
order-isomorphic to `(RegularFace (positiveCone e))ᵒᵈ`. -/
noncomputable def archimedeanClassOrderIsoRegularFaceDual
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : EfficientEmbedding M V) :
    ArchimedeanClass M ≃o (RegularFace (positiveCone e))ᵒᵈ :=
  have hex : ∀ F : RegularFace (positiveCone e),
      ∃ p : PreorderGraph M,
        F.1 = smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) := by
    intro F
    rcases F.2 with ⟨v, hv, hFv⟩
    rcases (mem_positiveCone_iff e v).mp hv with ⟨l, hl, x, y, hyx, rfl⟩
    refine ⟨⟨(x, y), (mem_preorderGraph_iff (x, y)).mpr hyx⟩, hFv.trans (le_antisymm ?_ ?_)⟩
    · rw [smallestFace_le_iff_mem, mem_smallestFace_iff]
      refine ⟨hv, l⁻¹, inv_pos.mpr hl, ?_⟩
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul, sub_self]
      exact (positiveCone e).zero_mem
    · rw [smallestFace_le_iff_mem, mem_smallestFace_iff]
      refine ⟨mem_positiveCone_of_le e hyx, l, hl, ?_⟩
      rw [sub_self]
      exact (positiveCone e).zero_mem
  { toFun := fun a ↦ Quotient.liftOn a
      (fun p ↦ OrderDual.toDual ⟨smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2),
        ⟨e p.1.1 - e p.1.2, mem_positiveCone_of_le e p.2, rfl⟩⟩)
      (fun p q ⟨hpq, hqp⟩ ↦ by
        congr 1
        apply RegularFace.ext
        exact le_antisymm
          ((weaklyDominates_iff_smallestFace_le e q.2 p.2).mp hqp)
          ((weaklyDominates_iff_smallestFace_le e p.2 q.2).mp hpq))
    invFun := fun F ↦ archimedeanClassMk (Classical.choose (hex (OrderDual.ofDual F)))
    left_inv := fun a ↦ by
      induction a using ArchimedeanClass.ind with
      | h p =>
        let F : (RegularFace (positiveCone e))ᵒᵈ :=
          OrderDual.toDual ⟨smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2),
            ⟨e p.1.1 - e p.1.2, mem_positiveCone_of_le e p.2, rfl⟩⟩
        let q := Classical.choose (hex (OrderDual.ofDual F))
        have hface : smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) =
            smallestFace (positiveCone e) (mem_positiveCone_of_le e q.2) :=
          Classical.choose_spec (hex (OrderDual.ofDual F))
        apply archimedeanClassMk_sound
        · exact (weaklyDominates_iff_smallestFace_le e q.2 p.2).mpr hface.le
        · exact (weaklyDominates_iff_smallestFace_le e p.2 q.2).mpr hface.ge
    right_inv := fun F ↦ by
      apply OrderDual.toDual.injective
      apply RegularFace.ext
      exact (Classical.choose_spec (hex (OrderDual.ofDual F))).symm
    map_rel_iff' := fun {a b} ↦ by
      induction a using ArchimedeanClass.ind with
      | h p =>
        induction b using ArchimedeanClass.ind with
        | h q =>
          change smallestFace (positiveCone e) (mem_positiveCone_of_le e q.2) ≤
            smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) ↔
            WeaklyDominates M p.1 q.1
          exact (weaklyDominates_iff_smallestFace_le e p.2 q.2).symm }

/-- Proposition `\ref{p:faces}` (iv): `[(x, y)] ∈ ArchimedeanClass M` is minimal if and only if
`Φ(e x - e y) = C`. -/
theorem isMin_archimedeanClass_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : EfficientEmbedding M V)
    (p : PreorderGraph M) :
    IsMin (archimedeanClassMk p) ↔
      (smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) : PointedCone ℝ V) =
        positiveCone e := by
  constructor
  · intro hmin
    apply le_antisymm (smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2)).isFaceOf.le
    intro w hw
    rcases e.eq_pos_smul_sub w with ⟨l, hl, s, t, rfl⟩
    have hst : t ≤ s := by
      rw [le_iff_sub_mem_positiveCone e s t]
      have hinv := (positiveCone e).smul_mem (inv_nonneg.mpr hl.le) hw
      rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at hinv
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hr_le : MixtureSpace.mix p.1.2 t half ≤ MixtureSpace.mix p.1.1 s half :=
      mix_le_mix_of_le p.2 hst half
    let r : PreorderGraph M :=
      ⟨(MixtureSpace.mix p.1.1 s half, MixtureSpace.mix p.1.2 t half), hr_le⟩
    have hrp : archimedeanClassMk r ≤ archimedeanClassMk p := by
      rw [archimedeanClassMk_le_iff, weaklyDominates_iff_smallestFace_le e r.2 p.2,
        smallestFace_le_iff_mem, mem_smallestFace_iff]
      refine ⟨mem_positiveCone_of_le e p.2, 1 / 2, by norm_num, ?_⟩
      change (e (MixtureSpace.mix p.1.1 s half) - e (MixtureSpace.mix p.1.2 t half)) -
        (1 / 2 : ℝ) • (e p.1.1 - e p.1.2) ∈ positiveCone e
      rw [e.map_mix p.1.1 s half, e.map_mix p.1.2 t half]
      have heq : (((1 / 2 : ℝ) • e p.1.1 + (1 - (1 / 2 : ℝ)) • e s) -
          ((1 / 2 : ℝ) • e p.1.2 + (1 - (1 / 2 : ℝ)) • e t)) -
          (1 / 2 : ℝ) • (e p.1.1 - e p.1.2) = (1 / 2 : ℝ) • (e s - e t) := by
        module
      rw [heq]
      exact (positiveCone e).smul_mem (by norm_num) (mem_positiveCone_of_le e hst)
    have hpr : archimedeanClassMk p ≤ archimedeanClassMk r := hmin hrp
    have hmem_st : e s - e t ∈ smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) := by
      have hface_le := (weaklyDominates_iff_smallestFace_le e p.2 hr_le).mp
        ((archimedeanClassMk_le_iff p r).mp hpr)
      rw [smallestFace_le_iff_mem, mem_smallestFace_iff] at hface_le
      rcases hface_le with ⟨_, k, hk, hsub⟩
      have heq : ((e p.1.1 - e p.1.2) -
          k • (e (MixtureSpace.mix p.1.1 s half) - e (MixtureSpace.mix p.1.2 t half))) +
          (k / 2) • (e s - e t) = (1 - k / 2) • (e p.1.1 - e p.1.2) := by
        rw [e.map_mix p.1.1 s half, e.map_mix p.1.2 t half]
        change ((e p.1.1 - e p.1.2) -
          k • (((1 / 2 : ℝ) • e p.1.1 + (1 - (1 / 2 : ℝ)) • e s) -
            ((1 / 2 : ℝ) • e p.1.2 + (1 - (1 / 2 : ℝ)) • e t))) +
          (k / 2) • (e s - e t) = (1 - k / 2) • (e p.1.1 - e p.1.2)
        module
      rcases lt_or_ge k 2 with hk2 | hk2
      · have h1 : (1 - k / 2) • (e p.1.1 - e p.1.2) ∈
            smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) :=
          PointedCone.smul_mem
            (smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2)).toPointedCone
            (by linarith : (0 : ℝ) ≤ 1 - k / 2) (mem_smallestFace_self _ _)
        rw [← heq, add_comm] at h1
        exact (smallestFace (positiveCone e)
          (mem_positiveCone_of_le e p.2)).isFaceOf.mem_of_smul_add_mem
          (mem_positiveCone_of_le e hst) hsub (by linarith : 0 < k / 2) h1
      · have h3 : (k / 2 - 1) • (e p.1.1 - e p.1.2) ∈ positiveCone e :=
          (positiveCone e).smul_mem (by linarith : (0 : ℝ) ≤ k / 2 - 1)
            (mem_positiveCone_of_le e p.2)
        have hsum_pos := (positiveCone e).add_mem hsub h3
        have hadd := congrArg (· + (k / 2 - 1) • (e p.1.1 - e p.1.2)) heq
        have hzero : (1 - k / 2) • (e p.1.1 - e p.1.2) +
            (k / 2 - 1) • (e p.1.1 - e p.1.2) = 0 := by
          rw [← add_smul]
          have hcoeff : (1 - k / 2) + (k / 2 - 1) = 0 := by ring
          rw [hcoeff, zero_smul]
        rw [hzero] at hadd
        have hmem_neg : -((k / 2) • (e s - e t)) ∈ positiveCone e :=
          eq_neg_of_add_eq_zero_left ((add_right_comm _ _ _).trans hadd) ▸ hsum_pos
        have hk2_pos : 0 < k / 2 := by linarith
        have hneg_st : -(e s - e t) ∈ positiveCone e := by
          have hinv := (positiveCone e).smul_mem (inv_nonneg.mpr hk2_pos.le) hmem_neg
          rwa [smul_neg, smul_smul, inv_mul_cancel₀ hk2_pos.ne', one_smul] at hinv
        rw [mem_smallestFace_iff]
        refine ⟨mem_positiveCone_of_le e hst, 1, one_pos, ?_⟩
        rw [one_smul, sub_eq_add_neg]
        exact (positiveCone e).add_mem (mem_positiveCone_of_le e p.2) hneg_st
    exact (smallestFace (positiveCone e)
      (mem_positiveCone_of_le e p.2) : PointedCone ℝ V).smul_mem hl.le hmem_st
  · intro hC a _
    induction a using ArchimedeanClass.ind with
    | h q =>
      rw [archimedeanClassMk_le_iff, weaklyDominates_iff_smallestFace_le e p.2 q.2]
      have hle :
          (smallestFace (positiveCone e) (mem_positiveCone_of_le e q.2) : PointedCone ℝ V) ≤
            smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2) := by
        rw [hC]
        exact (smallestFace (positiveCone e) (mem_positiveCone_of_le e q.2)).isFaceOf.le
      exact hle

/-- Proposition `\ref{p:faces}` (iv): `ArchimedeanClass M` has at most one minimal element. -/
theorem archimedeanClass_min_unique (a b : ArchimedeanClass M) (ha : IsMin a) (hb : IsMin b) :
    a = b := by
  induction a using ArchimedeanClass.ind with
  | h p =>
    induction b using ArchimedeanClass.ind with
    | h q =>
      let e := EfficientEmbedding.canonicalEfficientEmbedding M
      let Fp := smallestFace (positiveCone e) (mem_positiveCone_of_le e p.2)
      let Fq := smallestFace (positiveCone e) (mem_positiveCone_of_le e q.2)
      have hpa : (Fp : PointedCone ℝ _) = positiveCone e :=
        (isMin_archimedeanClass_iff e p).mp ha
      have hqb : (Fq : PointedCone ℝ _) = positiveCone e :=
        (isMin_archimedeanClass_iff e q).mp hb
      have hle_pq : Fp ≤ Fq := (hpa.trans hqb.symm).le
      have hle_qp : Fq ≤ Fp := (hpa.trans hqb.symm).ge
      apply archimedeanClassMk_sound
      · exact (weaklyDominates_iff_smallestFace_le e p.2 q.2).mpr hle_qp
      · exact (weaklyDominates_iff_smallestFace_le e q.2 p.2).mpr hle_pq

/-- Every pair `(x, y) ∈ Γ_≿` with `x ≤ y` maps to the maximal Archimedean class `⊤`
(`main.tex` line 1195). -/
theorem archimedeanClassMk_eq_top_of_le (q : PreorderGraph M) (hq : q.1.1 ≤ q.1.2) :
    archimedeanClassMk q = ⊤ := by
  apply archimedeanClassMk_sound
  · exact weaklyDominates_diag q (Classical.arbitrary M)
  · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨half, by change (0 : ℝ) < 1 / 2; norm_num,
      by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
    change MixtureSpace.mix (Classical.arbitrary M) q.1.1 half ≤
      MixtureSpace.mix (Classical.arbitrary M) q.1.2 half
    exact (mix_le_mix_iff_right q.1.1 q.1.2 (Classical.arbitrary M)
      (by change (0 : ℝ) < 1 / 2; norm_num)
      (by change (1 / 2 : ℝ) < 1; norm_num)).mp hq

/-- Maximal Archimedean class characterization (`main.tex` line 1195): for `(x, y) ∈ Γ_≿`,
`[(x, y)] = ⊤` if and only if `x ≤ y`. -/
theorem archimedeanClassMk_eq_top_iff (q : PreorderGraph M) :
    archimedeanClassMk q = ⊤ ↔ q.1.1 ≤ q.1.2 := by
  constructor
  · intro heq
    have hle : (⊤ : ArchimedeanClass M) ≤ archimedeanClassMk q := le_of_eq heq.symm
    change WeaklyDominates M (Classical.arbitrary M, Classical.arbitrary M) q.1 at hle
    rcases hle with ⟨α, hα0, hα1, hmix⟩
    change MixtureSpace.mix (Classical.arbitrary M) q.1.1 α ≤
      MixtureSpace.mix (Classical.arbitrary M) q.1.2 α at hmix
    exact (mix_le_mix_iff_right q.1.1 q.1.2 (Classical.arbitrary M) hα0 hα1).mpr hmix
  · exact archimedeanClassMk_eq_top_of_le q

/-- Maximal Archimedean class indifference characterization (`main.tex` line 1195): for
`(x, y) ∈ Γ_≿`, `[(x, y)] = ⊤` if and only if `x ≤ y ∧ y ≤ x`. -/
theorem archimedeanClassMk_eq_top_iff_indiff (q : PreorderGraph M) :
    archimedeanClassMk q = ⊤ ↔ q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ q.1.1 :=
  ⟨fun h ↦ ⟨(archimedeanClassMk_eq_top_iff q).mp h, q.2⟩,
   fun h ↦ archimedeanClassMk_eq_top_of_le q h.1⟩

/-- Equivalence `\ref{p:val:Ar}` of Section 3.1: `Ar` holds iff `|ArchCl| ≤ 2`. -/
theorem isArchimedeanDom_iff_mk_archimedeanClass_le_two :
    IsArchimedeanDom M ↔ Cardinal.mk (ArchimedeanClass M) ≤ 2 := by
  classical
  rw [isArchimedeanDom_iff]
  constructor
  · intro hAr
    by_cases hne : (StrictPreorderGraph M).Nonempty
    · rcases hne with ⟨p₀, hp₀⟩
      let a₀ : ArchimedeanClass M :=
        archimedeanClassMk ⟨p₀, strictPreorderGraph_subset_preorderGraph hp₀⟩
      have huniv :
          (Set.univ : Set (ArchimedeanClass M)) ⊆ ({a₀, ⊤} : Set (ArchimedeanClass M)) := by
        intro c _
        induction c using ArchimedeanClass.ind with
        | h q =>
          by_cases hq_strict : q.1 ∈ StrictPreorderGraph M
          · left
            apply archimedeanClassMk_sound
            · exact hAr q.1 hq_strict p₀ (strictPreorderGraph_subset_preorderGraph hp₀)
            · exact hAr p₀ hp₀ q.1 q.2
          · right
            have hq_le : q.1.1 ≤ q.1.2 := by
              by_contra hle
              exact hq_strict (lt_iff_le_not_ge.mpr ⟨q.2, hle⟩)
            rw [Set.mem_singleton_iff]
            exact archimedeanClassMk_eq_top_of_le q hq_le
      have hsub_fin : ({a₀, ⊤} : Set (ArchimedeanClass M)) ⊆
          (({a₀, ⊤} : Finset (ArchimedeanClass M)) : Set (ArchimedeanClass M)) := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢
        exact hx
      have hfin : ({a₀, ⊤} : Finset (ArchimedeanClass M)).card ≤ 2 := Finset.card_le_two
      calc Cardinal.mk (ArchimedeanClass M)
          = Cardinal.mk (Set.univ : Set (ArchimedeanClass M)) := (Cardinal.mk_univ).symm
        _ ≤ Cardinal.mk ({a₀, ⊤} : Set (ArchimedeanClass M)) := Cardinal.mk_le_mk_of_subset huniv
        _ ≤ Cardinal.mk (({a₀, ⊤} : Finset (ArchimedeanClass M)) : Set (ArchimedeanClass M)) :=
            Cardinal.mk_le_mk_of_subset hsub_fin
        _ ≤ 2 :=
            (Cardinal.mk_coe_finset (s := ({a₀, ⊤} : Finset (ArchimedeanClass M)))).trans_le
              (Nat.cast_le.mpr hfin)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have huniv :
          (Set.univ : Set (ArchimedeanClass M)) ⊆ ({⊤} : Set (ArchimedeanClass M)) := by
        intro c _
        induction c using ArchimedeanClass.ind with
        | h q =>
          have hq_strict : q.1 ∉ StrictPreorderGraph M := by rw [hne]; exact Set.notMem_empty _
          have hq_le : q.1.1 ≤ q.1.2 := by
            by_contra hle
            exact hq_strict (lt_iff_le_not_ge.mpr ⟨q.2, hle⟩)
          rw [Set.mem_singleton_iff]
          exact archimedeanClassMk_eq_top_of_le q hq_le
      calc Cardinal.mk (ArchimedeanClass M)
          = Cardinal.mk (Set.univ : Set (ArchimedeanClass M)) := (Cardinal.mk_univ).symm
        _ ≤ Cardinal.mk ({⊤} : Set (ArchimedeanClass M)) := Cardinal.mk_le_mk_of_subset huniv
        _ ≤ 2 := by simp
  · intro hmk p hp q hq
    let a := archimedeanClassMk ⟨p, strictPreorderGraph_subset_preorderGraph hp⟩
    let b := archimedeanClassMk ⟨q, hq⟩
    have ha_ne_top : a ≠ ⊤ := by
      intro heq
      have hle : (⊤ : ArchimedeanClass M) ≤ a := le_of_eq heq.symm
      rcases hle with ⟨α, hα0, hα1, hmix⟩
      change MixtureSpace.mix (Classical.arbitrary M) p.1 α ≤
        MixtureSpace.mix (Classical.arbitrary M) p.2 α at hmix
      have hle_p : p.1 ≤ p.2 :=
        (mix_le_mix_iff_right p.1 p.2 (Classical.arbitrary M) hα0 hα1).mpr hmix
      exact (not_lt_of_ge hle_p) hp
    by_cases hb_top : b = ⊤
    · have hle : a ≤ b := hb_top ▸ le_top
      exact (archimedeanClassMk_le_iff _ _).mp hle
    · have hab : a = b := by
        by_contra hne_ab
        have h3 : 3 ≤ Cardinal.mk (ArchimedeanClass M) := by
          have hinj : Function.Injective (fun i : ULift (Fin 3) ↦
              if i.down = 0 then a
              else if i.down = 1 then b
              else (⊤ : ArchimedeanClass M)) := by
            intro ⟨i⟩ ⟨j⟩ hij
            congr 1
            fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
          simpa using Cardinal.mk_le_of_injective hinj
        have : (3 : Cardinal) ≤ 2 := h3.trans hmk
        norm_num at this
      exact (archimedeanClassMk_le_iff _ _).mp (le_of_eq hab)

/-- Equivalence `\ref{p:val:SD}` of Section 3.1: `SD` holds iff `ArchimedeanClass M` has a
minimum element. -/
theorem hasSingletonDomination_iff_exists_min_archimedeanClass :
    HasSingletonDomination M ↔ ∃ m : ArchimedeanClass M, ∀ c : ArchimedeanClass M, m ≤ c := by
  rw [hasSingletonDomination_iff]
  constructor
  · rintro ⟨p, hp, hdom⟩
    refine ⟨archimedeanClassMk ⟨p, hp⟩, fun c ↦ ?_⟩
    induction c using ArchimedeanClass.ind with
    | h q => exact (archimedeanClassMk_le_iff ⟨p, hp⟩ q).mpr (hdom q.1 q.2)
  · rintro ⟨m, hm⟩
    induction m using ArchimedeanClass.ind with
    | h p =>
      exact ⟨p.1, p.2, fun q hq ↦
        (archimedeanClassMk_le_iff p ⟨q, hq⟩).mp (hm (archimedeanClassMk ⟨q, hq⟩))⟩

/-- Equivalence `\ref{p:val:CD}` of Section 3.1: `CD` holds iff `ArchimedeanClass M` has a
countable coinitial subset. -/
theorem hasCountableDomination_iff_exists_countable_coinitial :
    HasCountableDomination M ↔
      ∃ S : Set (ArchimedeanClass M), S.Countable ∧ ∀ c : ArchimedeanClass M, ∃ d ∈ S, d ≤ c := by
  rw [hasCountableDomination_iff]
  constructor
  · rintro ⟨D, hDsub, hDcount, hdom⟩
    let S : Set (ArchimedeanClass M) :=
      {c : ArchimedeanClass M | ∃ p : PreorderGraph M, p.1 ∈ D ∧ c = archimedeanClassMk p}
    refine ⟨S, ?_, fun c ↦ ?_⟩
    · have himg : S = (fun p : D ↦ archimedeanClassMk ⟨p.1, hDsub p.2⟩) '' Set.univ := by
        ext c
        simp only [S, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range, Subtype.exists]
        constructor
        · rintro ⟨p, hp_pg, hpD, rfl⟩
          exact ⟨p, hpD, rfl⟩
        · rintro ⟨p, hpD, rfl⟩
          exact ⟨p, hDsub hpD, hpD, rfl⟩
      rw [himg]
      have : Countable D := hDcount.to_subtype
      exact Set.Countable.image (Set.countable_univ) _
    · induction c using ArchimedeanClass.ind with
      | h q =>
        rcases hdom q.1 q.2 with ⟨p, hpD, hpq⟩
        exact ⟨archimedeanClassMk ⟨p, hDsub hpD⟩, ⟨⟨p, hDsub hpD⟩, hpD, rfl⟩,
          (archimedeanClassMk_le_iff ⟨p, hDsub hpD⟩ q).mpr hpq⟩
  · rintro ⟨S, hScount, hcoinit⟩
    have hrep : ∀ c : S, ∃ p : PreorderGraph M, archimedeanClassMk p = c.1 :=
      fun c ↦ archimedeanClass_exists_rep c.1
    let f : S → M × M := fun c ↦ (Classical.choose (hrep c)).1
    have : Countable S := hScount.to_subtype
    refine ⟨Set.range f, ?_, Set.countable_range f, fun q hq ↦ ?_⟩
    · rintro _ ⟨c, rfl⟩
      exact (Classical.choose (hrep c)).2
    · rcases hcoinit (archimedeanClassMk ⟨q, hq⟩) with ⟨d, hdS, hdq⟩
      refine ⟨f ⟨d, hdS⟩, ⟨⟨d, hdS⟩, rfl⟩, ?_⟩
      have hmk : archimedeanClassMk (Classical.choose (hrep ⟨d, hdS⟩)) = d :=
        Classical.choose_spec (hrep ⟨d, hdS⟩)
      rw [← hmk] at hdq
      exact (archimedeanClassMk_le_iff _ ⟨q, hq⟩).mp hdq

end ArchimedeanOrder

end FacesAndArchimedean

end Papers.arxiv_2102_06898
