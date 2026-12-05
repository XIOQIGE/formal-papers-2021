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

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_2102_06898.ArchimedeanFaces
public import Papers.arxiv_2102_06898.ConeCharacterization
public import Papers.arxiv_2102_06898.CountableDim
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Countable Domination, Kantorovich Extension, and Multi-Representations

This module formalizes the countable domination representation theorem (`\ref{t:CD}`), its
supporting cone characterizations (`\ref{p:misc}`), Kantorovich's monotone linear extension
theorem (`\ref{t:kantorovich}`), Cantor's diagonal counterexample (`\ref{ex:cantor}`), the
cofinal-subspace characterization (`\ref{c:CD dim}`), and the forward direction of Proposition
`\ref{p:dim}` from McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`, Sections 3.2 and 4.2.3
and Appendix C).

## Main declarations

* `RelativeAlgebraicInterior`, `mem_relativeAlgebraicInterior_pointedCone_iff`: relative
  algebraic interior of a set and its simplification on pointed cones.
* `IsCofinalIn`: cofinality of a subset inside a cone or subspace with respect to a preorder.
* `hasSingletonDomination_iff_nonempty_relativeAlgebraicInterior`,
  `hasCountableDomination_iff_exists_countable_cofinal`: Proposition `\ref{p:misc}` (i)–(ii).
* `kantorovich_extension`: Kantorovich extension theorem (`\ref{t:kantorovich}`) proved from
  Mathlib's `riesz_extension`.
* `RealSeq`, `realSeq_hasMultiRep`, `realSeq_not_hasCountableDomination`: Cantor's sequence-space
  counterexample (`\ref{ex:cantor}`).
* `isMixtureContinuous_and_hasCountableDomination_imp_hasMultiRep`,
  `exists_hasMultiRep_not_hasCountableDomination`,
  `not_forall_hasMultiRep_imp_hasCountableDomination`: Theorem `\ref{t:CD}`.
* `hasCountableDomination_iff_exists_countable_rank_cofinal_subspace`,
  `hasCountableDomination_iff_exists_countable_rank_cofinal_in_span`: Corollary `\ref{c:CD dim}`.
* `countable_mixDim_imp_hasCountableDomination`: Proposition `\ref{p:dim}` forward direction.

## Source correspondence

* `main.tex`:
  * Section 2 & Appendix C.2 (lines 887–893, 1282–1284, 2839–2847): Theorem `\ref{t:CD}` and
    Proposition `\ref{p:dim}`.
  * Section 4.2.3 & Appendix C.4 (lines 1776–1883, 3117–3165): `RelativeAlgebraicInterior`,
    `IsCofinalIn`, Proposition `\ref{p:misc}`, Theorem `\ref{t:kantorovich}`, Example
    `\ref{ex:cantor}`, proof of Theorem `\ref{t:CD}`, and Corollary `\ref{c:CD dim}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set

universe u

section ConeGeom

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Relative algebraic interior of a subset `S ⊆ V`: points `v ∈ S` such that for every `w`
with `v + w ∈ affineSpan ℝ S`, some initial segment `[v, v + ε • w]` (`ε > 0`) lies in `S`. -/
def RelativeAlgebraicInterior (S : Set V) : Set V :=
  {v ∈ S | ∀ w : V, v + w ∈ (affineSpan ℝ S : Set V) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, v + (t * ε) • w ∈ S}

theorem mem_relativeAlgebraicInterior_iff (S : Set V) (v : V) :
    v ∈ RelativeAlgebraicInterior S ↔
      v ∈ S ∧ ∀ w : V, v + w ∈ (affineSpan ℝ S : Set V) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, v + (t * ε) • w ∈ S :=
  Iff.rfl

theorem affineSpan_pointedCone_eq_span (C : PointedCone ℝ V) :
    affineSpan ℝ (C : Set V) = (Submodule.span ℝ (C : Set V)).toAffineSubspace :=
  affineSpan_eq_span_iff_zero_mem.mpr (subset_affineSpan ℝ (C : Set V) C.zero_mem)

theorem mem_span_cone_iff_sub (C : PointedCone ℝ V) (w : V) :
    w ∈ Submodule.span ℝ (C : Set V) ↔ ∃ c₁ ∈ C, ∃ c₂ ∈ C, w = c₁ - c₂ := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      exact ⟨x, hx, 0, C.zero_mem, (sub_zero x).symm⟩
    | zero =>
      exact ⟨0, C.zero_mem, 0, C.zero_mem, (sub_zero 0).symm⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases ihy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      refine ⟨x₁ + y₁, C.add_mem hx₁ hy₁, x₂ + y₂, C.add_mem hx₂ hy₂, ?_⟩
      abel
    | smul a x _ ihx =>
      rcases ihx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases le_total 0 a with ha | ha
      · exact ⟨a • x₁, C.smul_mem ha hx₁, a • x₂, C.smul_mem ha hx₂, smul_sub a x₁ x₂⟩
      · have han : 0 ≤ -a := neg_nonneg.mpr ha
        refine ⟨(-a) • x₂, C.smul_mem han hx₂, (-a) • x₁, C.smul_mem han hx₁, ?_⟩
        rw [smul_sub, neg_smul, neg_smul]
        abel
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hc₁) (Submodule.subset_span hc₂)

theorem mem_affineSpan_pointedCone_iff_sub (C : PointedCone ℝ V) (w : V) :
    w ∈ (affineSpan ℝ (C : Set V) : Set V) ↔ ∃ c₁ ∈ C, ∃ c₂ ∈ C, w = c₁ - c₂ := by
  rw [affineSpan_pointedCone_eq_span, Submodule.coe_toAffineSubspace, SetLike.mem_coe]
  exact mem_span_cone_iff_sub C w

private theorem add_mem_affineSpan_pointedCone_iff (C : PointedCone ℝ V) {v : V} (hv : v ∈ C)
    (w : V) :
    v + w ∈ (affineSpan ℝ (C : Set V) : Set V) ↔ w ∈ (affineSpan ℝ (C : Set V) : Set V) := by
  rw [affineSpan_pointedCone_eq_span, Submodule.coe_toAffineSubspace, SetLike.mem_coe,
    SetLike.mem_coe]
  have hv_span : v ∈ Submodule.span ℝ (C : Set V) := Submodule.subset_span hv
  constructor
  · intro hvw
    have heq : (v + w) - v = w := add_sub_cancel_left v w
    rw [← heq]
    exact Submodule.sub_mem _ hvw hv_span
  · exact fun hw ↦ Submodule.add_mem _ hv_span hw

/-- For a pointed cone `C`, `v ∈ RelativeAlgebraicInterior (C : Set V)` if and only if `v ∈ C`
and for every `w ∈ affineSpan ℝ (C : Set V)` there exists `ε > 0` with `v + ε • w ∈ C`. -/
theorem mem_relativeAlgebraicInterior_pointedCone_iff (C : PointedCone ℝ V) (v : V) :
    v ∈ RelativeAlgebraicInterior (C : Set V) ↔
      v ∈ C ∧ ∀ w ∈ (affineSpan ℝ (C : Set V) : Set V), ∃ ε : ℝ, 0 < ε ∧ v + ε • w ∈ C := by
  rw [mem_relativeAlgebraicInterior_iff]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    obtain ⟨ε, hε, hIcc⟩ := h w ((add_mem_affineSpan_pointedCone_iff C hv w).mpr hw)
    refine ⟨ε, hε, ?_⟩
    have h1 := hIcc 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_mul] at h1
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun w hvw ↦ ?_⟩
    obtain ⟨ε, hε, hC⟩ := h w ((add_mem_affineSpan_pointedCone_iff C hv w).mp hvw)
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcomb : (1 - t) • v + t • (v + ε • w) = v + (t * ε) • w := by
      rw [smul_add, smul_smul, sub_smul, one_smul]
      abel
    rw [← hcomb]
    exact C.add_mem (C.smul_mem h1t hv) (C.smul_mem ht.1 hC)

/-- Segment formulation of `mem_relativeAlgebraicInterior_pointedCone_iff` matching
`\ref{s:t:CD}` (`[v, v + ε • w] ⊆ C`). -/
theorem mem_relativeAlgebraicInterior_pointedCone_Icc_iff (C : PointedCone ℝ V) (v : V) :
    v ∈ RelativeAlgebraicInterior (C : Set V) ↔
      v ∈ C ∧ ∀ w ∈ (affineSpan ℝ (C : Set V) : Set V),
        ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, v + (t * ε) • w ∈ C := by
  rw [mem_relativeAlgebraicInterior_iff]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun w hw ↦ h w ((add_mem_affineSpan_pointedCone_iff C hv w).mpr hw)⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun w hvw ↦ h w ((add_mem_affineSpan_pointedCone_iff C hv w).mp hvw)⟩

/-- Cofinality of `S` inside `C` with respect to a preorder `P`: `S ⊆ C` and every `v ∈ C` is
dominated by some `s ∈ S` (`P.le v s`, matching `s ≿_V v`). -/
def IsCofinalIn {V : Type*} (S C : Set V) (P : Preorder V) : Prop :=
  S ⊆ C ∧ ∀ v ∈ C, ∃ s ∈ S, P.le v s

theorem isCofinalIn_iff {V : Type*} (S C : Set V) (P : Preorder V) :
    IsCofinalIn S C P ↔ S ⊆ C ∧ ∀ v ∈ C, ∃ s ∈ S, P.le v s :=
  Iff.rfl

end ConeGeom

section PropMisc

variable {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]

/-- Proposition `\ref{p:misc}` (i): `SD` holds if and only if the positive cone `C` has a
nonempty relative algebraic interior. -/
theorem hasSingletonDomination_iff_nonempty_relativeAlgebraicInterior
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    HasSingletonDomination M ↔
      (RelativeAlgebraicInterior (positiveCone e : Set V)).Nonempty := by
  rw [hasSingletonDomination_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hdom⟩
    have hxy' : y ≤ x := (mem_preorderGraph_iff (x, y)).mp hxy
    have hv : e x - e y ∈ positiveCone e := mem_positiveCone_of_le e hxy'
    refine ⟨e x - e y, (mem_relativeAlgebraicInterior_pointedCone_iff (positiveCone e) _).mpr
      ⟨hv, fun w hw ↦ ?_⟩⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ :=
      (mem_affineSpan_pointedCone_iff_sub (positiveCone e) w).mp hw
    obtain ⟨μ, hμ, s, t, hst, hw₂eq⟩ := (mem_positiveCone_iff e w₂).mp hw₂
    have hwdom : WeaklyDominates M (x, y) (s, t) :=
      hdom (s, t) ((mem_preorderGraph_iff (s, t)).mpr hst)
    obtain ⟨l, hl, hle⟩ :=
      ((weaklyDominates_iff_exists_pos_smul_sub_le e hst x y hμ).mpr ⟨hxy', hwdom⟩)
    change l • (e x - e y) - μ • (e s - e t) ∈ positiveCone e at hle
    rw [← hw₂eq] at hle
    have hsub : (e x - e y) - l⁻¹ • w₂ ∈ positiveCone e := by
      have heq : (e x - e y) - l⁻¹ • w₂ = l⁻¹ • (l • (e x - e y) - w₂) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
      rw [heq]
      exact (positiveCone e).smul_mem (inv_nonneg.mpr hl.le) hle
    refine ⟨l⁻¹, inv_pos.mpr hl, ?_⟩
    have heq : (e x - e y) + l⁻¹ • (w₁ - w₂) = ((e x - e y) - l⁻¹ • w₂) + l⁻¹ • w₁ := by
      rw [smul_sub]
      abel
    rw [heq]
    exact (positiveCone e).add_mem hsub ((positiveCone e).smul_mem (inv_nonneg.mpr hl.le) hw₁)
  · rintro ⟨v, hv⟩
    rw [mem_relativeAlgebraicInterior_pointedCone_iff] at hv
    rcases hv with ⟨hvC, hrai⟩
    obtain ⟨l, hl, x, y, hxy, rfl⟩ := (mem_positiveCone_iff e v).mp hvC
    refine ⟨(x, y), (mem_preorderGraph_iff (x, y)).mpr hxy, fun ⟨s, t⟩ hst ↦ ?_⟩
    have hst' : t ≤ s := (mem_preorderGraph_iff (s, t)).mp hst
    have hts_aff : e t - e s ∈ (affineSpan ℝ (positiveCone e : Set V) : Set V) := by
      rw [mem_affineSpan_pointedCone_iff_sub]
      exact ⟨0, (positiveCone e).zero_mem, e s - e t, mem_positiveCone_of_le e hst', by abel⟩
    obtain ⟨ε, hε, hmem⟩ := hrai (e t - e s) hts_aff
    have hle : (linearExtension e).le (ε • (e s - e t)) (l • (e x - e y)) := by
      change l • (e x - e y) - ε • (e s - e t) ∈ positiveCone e
      have heq : l • (e x - e y) - ε • (e s - e t) = l • (e x - e y) + ε • (e t - e s) := by
        rw [← neg_sub (e s) (e t), smul_neg]
        abel
      rwa [heq]
    exact ((weaklyDominates_iff_exists_pos_smul_sub_le e hst' x y hε).mp ⟨l, hl, hle⟩).2

/-- Proposition `\ref{p:misc}` (ii): `CD` holds if and only if there is a countable set that is
cofinal in the positive cone `C` with respect to `≿_V`. -/
theorem hasCountableDomination_iff_exists_countable_cofinal
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    HasCountableDomination M ↔
      ∃ S : Set V, S.Countable ∧ IsCofinalIn S (positiveCone e : Set V) (linearExtension e) := by
  classical
  rw [hasCountableDomination_iff]
  constructor
  · rintro ⟨D, hDsub, hDcount, hdom⟩
    have : Countable D := hDcount.to_subtype
    let f : ℕ × D → V := fun np ↦ (np.1 : ℝ) • (e np.2.1.1 - e np.2.1.2)
    let S : Set V := Set.range f
    refine ⟨S, Set.countable_range f, ?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨⟨n, ⟨⟨x, y⟩, hxyD⟩⟩, rfl⟩
      have hxy : y ≤ x := (mem_preorderGraph_iff (x, y)).mp (hDsub hxyD)
      exact (positiveCone e).smul_mem (Nat.cast_nonneg n) (mem_positiveCone_of_le e hxy)
    · obtain ⟨μ, hμ, s, t, hst, rfl⟩ := (mem_positiveCone_iff e w).mp hw
      obtain ⟨⟨x, y⟩, hxyD, hwdom⟩ := hdom (s, t) ((mem_preorderGraph_iff (s, t)).mpr hst)
      have hxy : y ≤ x := (mem_preorderGraph_iff (x, y)).mp (hDsub hxyD)
      obtain ⟨l, hl, hle⟩ :=
        (weaklyDominates_iff_exists_pos_smul_sub_le e hst x y hμ).mpr ⟨hxy, hwdom⟩
      obtain ⟨n, hn⟩ := exists_nat_gt l
      refine ⟨f (n, ⟨(x, y), hxyD⟩), ⟨(n, ⟨(x, y), hxyD⟩), rfl⟩, ?_⟩
      refine (linearExtension e).le_trans _ _ _ hle ?_
      change (n : ℝ) • (e x - e y) - l • (e x - e y) ∈ positiveCone e
      rw [← sub_smul]
      exact (positiveCone e).smul_mem (sub_nonneg.mpr hn.le) (mem_positiveCone_of_le e hxy)
  · rintro ⟨S, hScount, hSsub, hScof⟩
    have : Countable S := hScount.to_subtype
    have hrep : ∀ v : S,
        ∃ p : M × M, p ∈ PreorderGraph M ∧ ∃ l : ℝ, 0 < l ∧ v.1 = l • (e p.1 - e p.2) := by
      intro ⟨v, hvS⟩
      obtain ⟨l, hl, x, y, hxy, rfl⟩ := (mem_positiveCone_iff e v).mp (hSsub hvS)
      exact ⟨(x, y), (mem_preorderGraph_iff (x, y)).mpr hxy, l, hl, rfl⟩
    let g : S → M × M := fun v ↦ Classical.choose (hrep v)
    refine ⟨Set.range g, ?_, Set.countable_range g, fun ⟨s, t⟩ hst ↦ ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (Classical.choose_spec (hrep v)).1
    · have hst' : t ≤ s := (mem_preorderGraph_iff (s, t)).mp hst
      obtain ⟨v, hvS, hle⟩ := hScof (e s - e t) (mem_positiveCone_of_le e hst')
      obtain ⟨hp_pg, l, hl, hv_eq⟩ := Classical.choose_spec (hrep ⟨v, hvS⟩)
      refine ⟨g ⟨v, hvS⟩, ⟨⟨v, hvS⟩, rfl⟩, ?_⟩
      have hle' : (linearExtension e).le ((1 : ℝ) • (e s - e t))
          (l • (e (g ⟨v, hvS⟩).1 - e (g ⟨v, hvS⟩).2)) := by
        rw [one_smul, ← hv_eq]
        exact hle
      exact ((weaklyDominates_iff_exists_pos_smul_sub_le e hst' _ _ one_pos).mp ⟨l, hl, hle'⟩).2

end PropMisc

section Kantorovich

/-- Theorem `\ref{t:kantorovich}` (Kantorovich): if `W` is a cofinal linear subspace of a
linearly preordered real vector space `V`, then any monotone linear functional on `W` extends to
a monotone linear functional on `V`. -/
theorem kantorovich_extension
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Preorder V] [IsLinearPreorder V]
    (W : Submodule ℝ V) (hcof : ∀ y : V, ∃ x : W, y ≤ (x : V))
    (f : W →ₗ[ℝ] ℝ) (hf : ∀ x y : W, (x : V) ≤ (y : V) → f x ≤ f y) :
    ∃ g : V →ₗ[ℝ] ℝ, (∀ x : W, g x = f x) ∧ Monotone g := by
  let s : PointedCone ℝ V := coneOfLinearPreorder (V := V)
  let fP : V →ₗ.[ℝ] ℝ := ⟨W, f⟩
  have hnonneg : ∀ x : fP.domain, (x : V) ∈ s → 0 ≤ fP x := by
    intro x hx
    have h0x : ((0 : W) : V) ≤ (x : V) := (mem_coneOfLinearPreorder_iff (x : V)).mp hx
    simpa [fP] using hf 0 x h0x
  have hdense : ∀ y : V, ∃ x : fP.domain, (x : V) + y ∈ s := by
    intro y
    obtain ⟨x, hx⟩ := hcof (-y)
    refine ⟨x, ?_⟩
    rw [mem_coneOfLinearPreorder_iff]
    have h := (IsLinearPreorder.smul_add_le_iff (-y) (x : V) y 1 one_pos).mp hx
    simpa using h
  obtain ⟨g, hg_ext, hg_nonneg⟩ := riesz_extension s fP hnonneg hdense
  refine ⟨g, fun x ↦ hg_ext x, fun u v huv ↦ ?_⟩
  have hvu : v - u ∈ s := (le_iff_sub_mem_coneOfLinearPreorder u v).mp huv
  have hdiff : 0 ≤ g (v - u) := hg_nonneg (v - u) hvu
  rw [map_sub, sub_nonneg] at hdiff
  exact hdiff

end Kantorovich

section CantorExample

/-- Wrapper around `ℕ → ℝ` used for Cantor's diagonal counterexample (`\ref{ex:cantor}`),
avoiding global instances on `ℕ → ℝ`. -/
@[ext]
structure RealSeq : Type where
  /-- Underlying real-valued sequence `ℕ → ℝ`. -/
  toFun : ℕ → ℝ

namespace RealSeq

theorem toFun_injective : Function.Injective RealSeq.toFun := fun f g h ↦ by
  cases f
  cases g
  congr

instance : CoeFun RealSeq (fun _ ↦ ℕ → ℝ) where
  coe := RealSeq.toFun

instance : Zero RealSeq := ⟨⟨0⟩⟩
instance : Add RealSeq := ⟨fun f g ↦ ⟨f.toFun + g.toFun⟩⟩
instance : Neg RealSeq := ⟨fun f ↦ ⟨-f.toFun⟩⟩
instance : Sub RealSeq := ⟨fun f g ↦ ⟨f.toFun - g.toFun⟩⟩
instance : SMul ℕ RealSeq := ⟨fun n f ↦ ⟨n • f.toFun⟩⟩
instance : SMul ℤ RealSeq := ⟨fun n f ↦ ⟨n • f.toFun⟩⟩
instance : SMul ℝ RealSeq := ⟨fun c f ↦ ⟨c • f.toFun⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : RealSeq) n = 0 := rfl
@[simp] theorem add_apply (f g : RealSeq) (n : ℕ) : (f + g) n = f n + g n := rfl
@[simp] theorem neg_apply (f : RealSeq) (n : ℕ) : (-f) n = -f n := rfl
@[simp] theorem sub_apply (f g : RealSeq) (n : ℕ) : (f - g) n = f n - g n := rfl
@[simp] theorem smul_apply (c : ℝ) (f : RealSeq) (n : ℕ) : (c • f) n = c * f n := rfl

instance : AddCommGroup RealSeq :=
  toFun_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ RealSeq :=
  toFun_injective.module ℝ
    { toFun := RealSeq.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instMixtureSpace : MixtureSpace RealSeq := MixtureSpace.ofModule

instance instIsModuleMixtureSpace : MixtureSpace.IsModuleMixtureSpace RealSeq :=
  MixtureSpace.isModuleMixtureSpace_ofModule RealSeq

@[simp]
theorem mix_apply (f g : RealSeq) (α : unitInterval) (n : ℕ) :
    MixtureSpace.mix f g α n = (α : ℝ) * f n + (1 - (α : ℝ)) * g n :=
  rfl

instance instPreorder : Preorder RealSeq where
  le g f := ∀ n : ℕ, g n ≤ f n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 n := (h1 n).trans (h2 n)

theorem le_iff (g f : RealSeq) : g ≤ f ↔ ∀ n : ℕ, g n ≤ f n := Iff.rfl

instance instIsLinearPreorder : IsLinearPreorder RealSeq where
  smul_add_le_iff v v' w l hl := by
    simp only [le_iff, add_apply, smul_apply]
    constructor
    · intro h n
      linarith [mul_le_mul_of_nonneg_left (h n) hl.le]
    · intro h n
      have hmul : l * v n ≤ l * v' n := by linarith [h n]
      exact (mul_le_mul_iff_right₀ hl).mp hmul

instance instIsMixturePreorder : IsMixturePreorder RealSeq :=
  IsLinearPreorder.toIsMixturePreorder

/-- Coordinate projection `f ↦ f n` as a mixture homomorphism `RealSeq → ℝ`. -/
def eval (n : ℕ) : MixtureHom RealSeq ℝ where
  toFun f := f n
  map_mix' _ _ _ := rfl

@[simp]
theorem eval_apply (n : ℕ) (f : RealSeq) : eval n f = f n := rfl

end RealSeq

/-- Example `\ref{ex:cantor}` (positive half): `RealSeq` admits a mixture-preserving
multi-representation via coordinate projections. -/
theorem realSeq_hasMultiRep : HasMultiRep RealSeq := by
  refine ⟨Set.range RealSeq.eval, ⟨RealSeq.eval 0, 0, rfl⟩, fun f g ↦ ?_⟩
  rw [RealSeq.le_iff]
  constructor
  · rintro h u ⟨n, rfl⟩
    exact h n
  · intro h n
    exact h (RealSeq.eval n) ⟨n, rfl⟩

/-- Example `\ref{ex:cantor}` (negative half): `RealSeq` fails `CD`, by Cantor's diagonal
construction `f k = seq k k + 1`. -/
theorem realSeq_not_hasCountableDomination : ¬ HasCountableDomination RealSeq := by
  intro hCD
  let e := EfficientEmbedding.self RealSeq
  obtain ⟨S, hScount, hSsub, hScof⟩ :=
    (hasCountableDomination_iff_exists_countable_cofinal e).mp hCD
  have hmem_cone_iff : ∀ g : RealSeq, g ∈ positiveCone e ↔ 0 ≤ g := fun g ↦ by
    constructor
    · intro hg
      obtain ⟨l, hl, x, y, hxy, rfl⟩ := (mem_positiveCone_iff e g).mp hg
      intro n
      have hsub : 0 ≤ x n - y n := sub_nonneg.mpr (hxy n)
      simpa [e] using mul_nonneg hl.le hsub
    · intro hg
      have h0g : (0 : RealSeq) ≤ g := hg
      have heq : e g - e 0 = g := by simp [e]
      rw [← heq]
      exact mem_positiveCone_of_le e h0g
  have hle_iff : ∀ g h : RealSeq, (linearExtension e).le g h ↔ g ≤ h := fun g h ↦ by
    change h - g ∈ positiveCone e ↔ g ≤ h
    rw [hmem_cone_iff (h - g), RealSeq.le_iff, RealSeq.le_iff]
    simp only [RealSeq.zero_apply, RealSeq.sub_apply, sub_nonneg]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · obtain ⟨s, hs, _⟩ := hScof 0 (positiveCone e).zero_mem
    exact Set.notMem_empty s hs
  · obtain ⟨seq, hrange⟩ := hScount.exists_eq_range hSne
    let f : RealSeq := ⟨fun k ↦ seq k k + 1⟩
    have hf_nonneg : 0 ≤ f := fun k ↦ by
      have hkS : seq k ∈ S := hrange ▸ Set.mem_range_self k
      have hk_cone : 0 ≤ seq k := (hmem_cone_iff (seq k)).mp (hSsub hkS)
      have h0k : 0 ≤ seq k k := hk_cone k
      change 0 ≤ seq k k + 1
      linarith
    obtain ⟨s, hsS, hfs⟩ := hScof f ((hmem_cone_iff f).mpr hf_nonneg)
    rw [hrange] at hsS
    obtain ⟨k, rfl⟩ := hsS
    have hfk : f k ≤ seq k k := (hle_iff f (seq k)).mp hfs k
    change seq k k + 1 ≤ seq k k at hfk
    linarith

end CantorExample

section TheoremCD

private theorem isAlgebraicallyClosed_preimage_linear
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) {S : Set F} (hS : IsAlgebraicallyClosed S) :
    IsAlgebraicallyClosed (f ⁻¹' S) := by
  rw [isAlgebraicallyClosed_iff] at hS ⊢
  intro v w hseg
  rw [Set.mem_preimage]
  apply hS (f v) (f w)
  intro α hα0 hα1
  have hmem := hseg α hα0 hα1
  rw [Set.mem_preimage, map_add, map_smul, map_smul] at hmem
  exact hmem

/-- Theorem `\ref{t:CD}` (forward direction): every mixture-continuous mixture preorder
satisfying countable domination (`CD`) admits a mixture-preserving multi-representation
(`MR`). -/
theorem isMixtureContinuous_and_hasCountableDomination_imp_hasMultiRep
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hMC : IsMixtureContinuous M) (hCD : HasCountableDomination M) :
    HasMultiRep M := by
  classical
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  let C : PointedCone ℝ V := positiveCone e
  obtain ⟨Z, hZcount, hZsub, hZcof⟩ :=
    (hasCountableDomination_iff_exists_countable_cofinal e).mp hCD
  have hCalg : IsAlgebraicallyClosed (C : Set V) :=
    (isMixtureContinuous_iff_isAlgebraicallyClosed e).mp hMC
  have hsep : ∀ w : V, w ∉ C →
      ∃ L : V →ₗ[ℝ] ℝ, (∀ c ∈ C, 0 ≤ L c) ∧ L w < 0 := by
    intro w hw
    let Z_w : Submodule ℝ V := Submodule.span ℝ (insert w Z)
    have hZw_rank : Module.rank ℝ Z_w ≤ Cardinal.aleph0 :=
      (rank_span_le (R := ℝ) (insert w Z)).trans
        (Cardinal.le_aleph0_iff_set_countable.mpr (hZcount.insert w))
    let C_Zw : Set Z_w := Z_w.subtype ⁻¹' (C : Set V)
    have hCZw_conv : Convex ℝ C_Zw := C.convex.linear_preimage Z_w.subtype
    have hCZw_alg : IsAlgebraicallyClosed C_Zw :=
      isAlgebraicallyClosed_preimage_linear Z_w.subtype hCalg
    have hCZw_closed : @IsClosed Z_w (weakTopology Z_w) C_Zw :=
      isWeaklyClosed_of_isAlgebraicallyClosed_of_countable_rank hZw_rank hCZw_conv hCZw_alg
    let W := WeakBilin (dualEvalPairing Z_w)
    let CW : Set W := C_Zw
    have hconv : Convex ℝ CW := hCZw_conv
    have hcl : @IsClosed W inferInstance CW := hCZw_closed
    let w_sub : W := (⟨w, Submodule.subset_span (Set.mem_insert w Z)⟩ : Z_w)
    have hw_sub : w_sub ∉ CW := hw
    obtain ⟨f, r, hfw, hfb⟩ := geometric_hahn_banach_point_closed hconv hcl hw_sub
    obtain ⟨L'_w, hL'_w⟩ := LinearMap.dualEmbedding_surjective (dualEvalPairing Z_w) f
    have hL'_eq : ∀ z : Z_w, f z = L'_w z := fun z ↦ by
      rw [← hL'_w]
      exact dualEvalPairing_apply Z_w z L'_w
    have hr_neg : r < 0 := by
      have h0 : r < f (0 : W) := hfb (0 : W) C.zero_mem
      rwa [map_zero] at h0
    have hL'_nonneg : ∀ z ∈ C_Zw, 0 ≤ L'_w z := by
      intro z hz
      by_contra! hz_neg
      let t : ℝ := (1 - r) / (-L'_w z)
      have ht_pos : 0 < t := div_pos (by linarith) (neg_pos.mpr hz_neg)
      have htz_mem : t • z ∈ C_Zw := C.smul_mem ht_pos.le hz
      have htz := hfb (t • z) htz_mem
      rw [hL'_eq (t • z), map_smul, smul_eq_mul] at htz
      have hmul : t * L'_w z = r - 1 := by
        dsimp [t]
        field_simp [hz_neg.ne]
        ring
      linarith
    have hL'_w_neg : L'_w ⟨w, Submodule.subset_span (Set.mem_insert w Z)⟩ < 0 := by
      have hlt : L'_w w_sub < r := hL'_eq w_sub ▸ hfw
      exact hlt.trans hr_neg
    let Y_w : Submodule ℝ V := Submodule.span ℝ (insert w (C : Set V))
    have hZY : Z_w ≤ Y_w := Submodule.span_mono (Set.insert_subset_insert hZsub)
    let C_Yw : PointedCone ℝ Y_w :=
      { carrier := Y_w.subtype ⁻¹' (C : Set V)
        zero_mem' := C.zero_mem
        add_mem' := fun ha hb ↦ C.add_mem ha hb
        smul_mem' := fun c _ ha ↦ C.smul_mem c.2 ha }
    let P_Yw : Preorder Y_w := preorderOfCone C_Yw
    have hP_Yw : @IsLinearPreorder Y_w _ _ P_Yw := isLinearPreorder_preorderOfCone C_Yw
    let W_w : Submodule ℝ Y_w := Z_w.comap Y_w.subtype
    let fW : W_w →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ L'_w ⟨(x : Y_w).1, x.2⟩
        map_add' := fun x y ↦ L'_w.map_add ⟨(x : Y_w).1, x.2⟩ ⟨(y : Y_w).1, y.2⟩
        map_smul' := fun c x ↦ L'_w.map_smul c ⟨(x : Y_w).1, x.2⟩ }
    have hfW_mono : ∀ x y : W_w, P_Yw.le (x : Y_w) (y : Y_w) → fW x ≤ fW y := by
      intro x y hxy
      have hdiff_C : ((y : Y_w) : V) - ((x : Y_w) : V) ∈ C := hxy
      have hdiff_nonneg := hL'_nonneg ⟨((y : Y_w) : V) - ((x : Y_w) : V),
        Z_w.sub_mem y.2 x.2⟩ hdiff_C
      have hsub : fW y - fW x =
          L'_w ⟨((y : Y_w) : V) - ((x : Y_w) : V), Z_w.sub_mem y.2 x.2⟩ := by
        change L'_w ⟨(y : Y_w).1, y.2⟩ - L'_w ⟨(x : Y_w).1, x.2⟩ = _
        rw [← map_sub]
        rfl
      linarith
    have hcof_Yw : ∀ y : Y_w, ∃ x : W_w, P_Yw.le y (x : Y_w) := by
      intro ⟨y, hy⟩
      obtain ⟨a, z₀, hz₀_span, rfl⟩ := Submodule.mem_span_insert.mp hy
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := (mem_span_cone_iff_sub C z₀).mp hz₀_span
      obtain ⟨z₁, hz₁Z, hc₁z₁⟩ := hZcof c₁ hc₁
      have hz₁_Zw : z₁ ∈ Z_w := Submodule.subset_span (Set.mem_insert_of_mem w hz₁Z)
      have hw_Zw : w ∈ Z_w := Submodule.subset_span (Set.mem_insert w Z)
      have hz_Zw : a • w + z₁ ∈ Z_w := Z_w.add_mem (Z_w.smul_mem a hw_Zw) hz₁_Zw
      refine ⟨⟨⟨a • w + z₁, hZY hz_Zw⟩, hz_Zw⟩, ?_⟩
      change (a • w + z₁) - (a • w + (c₁ - c₂)) ∈ C
      have heq : (a • w + z₁) - (a • w + (c₁ - c₂)) = (z₁ - c₁) + c₂ := by abel
      rw [heq]
      exact C.add_mem hc₁z₁ hc₂
    obtain ⟨L''_w, hL''_ext, hL''_mono⟩ :=
      @kantorovich_extension Y_w _ _ P_Yw hP_Yw W_w hcof_Yw fW hfW_mono
    obtain ⟨L_w, hL_w⟩ := LinearMap.exists_extend L''_w
    refine ⟨L_w, fun c hc ↦ ?_, ?_⟩
    · have hc_Yw : c ∈ Y_w := Submodule.subset_span (Set.mem_insert_of_mem w hc)
      have h0c : P_Yw.le 0 ⟨c, hc_Yw⟩ := by
        change c - 0 ∈ C
        simpa using hc
      have hmono := hL''_mono h0c
      rw [map_zero] at hmono
      have heval : L_w c = L''_w ⟨c, hc_Yw⟩ := by
        simpa using DFunLike.congr_fun hL_w ⟨c, hc_Yw⟩
      rwa [heval]
    · have hw_Zw : w ∈ Z_w := Submodule.subset_span (Set.mem_insert w Z)
      have hw_Yw : w ∈ Y_w := Submodule.subset_span (Set.mem_insert w (C : Set V))
      have h1 : L_w w = L''_w ⟨w, hw_Yw⟩ := by
        simpa using DFunLike.congr_fun hL_w ⟨w, hw_Yw⟩
      have h2 : L''_w ⟨w, hw_Yw⟩ = fW ⟨⟨w, hw_Yw⟩, hw_Zw⟩ := hL''_ext ⟨⟨w, hw_Yw⟩, hw_Zw⟩
      rw [h1, h2]
      exact hL'_w_neg
  let U : Set (MixtureHom M ℝ) :=
    {u : MixtureHom M ℝ | ∀ c ∈ C, 0 ≤ e.linearExtend u c}
  have hu0 : (0 : MixtureHom M ℝ) ∈ U := fun c _ ↦ by
    rcases e.eq_pos_smul_sub c with ⟨l, _, x, y, rfl⟩
    rw [map_smul, e.linearExtend_sub]
    simp
  refine ⟨U, (isMultiRep_iff_positiveCone_eq_iInter e U).mpr ⟨⟨0, hu0⟩, ?_⟩⟩
  apply Set.Subset.antisymm
  · intro v hv
    simp only [mem_iInter, Set.mem_ofPred_eq]
    intro u hu
    rw [← sub_nonneg, ← e.linearExtend_apply_eq_sub]
    exact hu v hv
  · intro w hw_inter
    by_contra hwC
    obtain ⟨L_w, hL_nonneg, hLw_neg⟩ := hsep w hwC
    let u_w : MixtureHom M ℝ :=
      { toFun := fun x ↦ L_w (e x)
        map_mix' := fun x y α ↦ by
          rw [e.map_mix x y α, map_add, L_w.map_smul, L_w.map_smul, smul_eq_mul, smul_eq_mul]
          rfl }
    have hu_lin : e.linearExtend u_w = L_w := by
      apply LinearMap.ext
      intro v
      rcases e.eq_pos_smul_sub v with ⟨l, _, x, y, rfl⟩
      rw [map_smul, map_smul, e.linearExtend_sub, map_sub]
      rfl
    have hu_mem : u_w ∈ U := fun c hc ↦ by
      rw [hu_lin]
      exact hL_nonneg c hc
    have hwu := mem_iInter₂.mp hw_inter u_w hu_mem
    have hLw_nonneg : 0 ≤ L_w w := by
      rw [← hu_lin, e.linearExtend_apply_eq_sub, sub_nonneg]
      exact hwu
    linarith

/-- Universe-polymorphic witness for the irreversibility of Theorem `\ref{t:CD}`, constructed
on `ULift.{u} RealSeq`. -/
theorem exists_hasMultiRep_not_hasCountableDomination :
    ∃ (M : Type u) (_ : MixtureSpace M) (P : Preorder M) (_ : @IsMixturePreorder M _ P),
      @HasMultiRep M _ P ∧ ¬ @HasCountableDomination M _ P := by
  let mixU : MixtureSpace (ULift.{u} RealSeq) :=
    { nonempty := ⟨ULift.up 0⟩
      mix := fun x y α ↦ ULift.up (MixtureSpace.mix x.down y.down α)
      mix_symm := fun x y α ↦ congrArg ULift.up (MixtureSpace.mix_symm x.down y.down α)
      mix_self := fun x α ↦ congrArg ULift.up (MixtureSpace.mix_self x.down α)
      mix_left_cancel := fun x y z α hα h ↦ by
        apply ULift.down_injective
        exact MixtureSpace.mix_left_cancel x.down y.down z.down α hα (congrArg ULift.down h)
      mix_assoc := fun x y z α β hab ↦
        congrArg ULift.up (MixtureSpace.mix_assoc x.down y.down z.down α β hab) }
  let P : Preorder (ULift.{u} RealSeq) :=
    { le := fun x y ↦ x.down ≤ y.down
      le_refl := fun x ↦ le_refl x.down
      le_trans := fun _ _ _ h1 h2 ↦ le_trans h1 h2 }
  let hMP : @IsMixturePreorder (ULift.{u} RealSeq) mixU P :=
    @IsMixturePreorder.mk (ULift.{u} RealSeq) mixU P fun x y z α h0 h1 ↦
      IsMixturePreorder.mix_le_mix_iff x.down y.down z.down α h0 h1
  let downHom : @MixtureHom (ULift.{u} RealSeq) RealSeq mixU _ :=
    { toFun := ULift.down
      map_mix' := fun _ _ _ ↦ rfl }
  refine ⟨ULift.{u} RealSeq, mixU, P, hMP, ?_, ?_⟩
  · obtain ⟨U, ⟨u₀, hu₀⟩, hU⟩ := realSeq_hasMultiRep
    refine ⟨(fun u : MixtureHom RealSeq ℝ ↦ @MixtureHom.comp _ _ _ mixU _ _ u downHom) '' U,
      ⟨@MixtureHom.comp _ _ _ mixU _ _ u₀ downHom, u₀, hu₀, rfl⟩, fun x y ↦ ?_⟩
    change y.down ≤ x.down ↔ _
    rw [hU x.down y.down]
    constructor
    · rintro h _ ⟨u, hu, rfl⟩
      exact h u hu
    · intro h u hu
      exact h (@MixtureHom.comp _ _ _ mixU _ _ u downHom) ⟨u, hu, rfl⟩
  · intro hCD
    apply realSeq_not_hasCountableDomination
    obtain ⟨D, hDsub, hDcount, hdom⟩ := hCD
    let proj : ULift.{u} RealSeq × ULift.{u} RealSeq → RealSeq × RealSeq :=
      fun p ↦ (p.1.down, p.2.down)
    refine ⟨proj '' D, ?_, hDcount.image proj, fun ⟨s, t⟩ hst ↦ ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hDsub hp
    · obtain ⟨p, hpD, α, hα0, hα1, hmix⟩ :=
        hdom (ULift.up s, ULift.up t) (by exact hst)
      exact ⟨proj p, ⟨p, hpD, rfl⟩, α, hα0, hα1, hmix⟩

/-- Theorem `\ref{t:CD}` (irreversibility): `MR` does not imply `CD`. -/
theorem not_forall_hasMultiRep_imp_hasCountableDomination :
    ¬ ∀ (M : Type u) [MixtureSpace M] [Preorder M] [IsMixturePreorder M],
      HasMultiRep M → HasCountableDomination M := by
  intro h
  obtain ⟨M, _, P, _, hMR, hnCD⟩ := exists_hasMultiRep_not_hasCountableDomination.{u}
  exact hnCD (h M hMR)

end TheoremCD

section CorollaryAndPropDim

private theorem exists_list_sum_eq_finset_sum {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (c : I → V) (s : Finset I) (n : I → ℕ) :
    ∃ l : List I, (l.map c).sum = ∑ i ∈ s, (n i : ℝ) • c i := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨[], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨List.replicate (n a) a ++ l, ?_⟩
    rw [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      ← Nat.cast_smul_eq_nsmul ℝ (n a) (c a), hl, Finset.sum_insert ha]

/-- Remark `\ref{rem:CD}` / Corollary `\ref{c:CD dim}` (subspace-inside-`Span C` form): `CD`
holds if and only if there is a countable-dimensional subspace `Z ≤ Span(C)` cofinal in
`Span(C)`. -/
theorem hasCountableDomination_iff_exists_countable_rank_cofinal_in_span
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    HasCountableDomination M ↔
      ∃ Z : Submodule ℝ V, Module.rank ℝ Z ≤ Cardinal.aleph0 ∧
        IsCofinalIn (Z : Set V) (Submodule.span ℝ (positiveCone e : Set V) : Set V)
          (linearExtension e) := by
  classical
  rw [hasCountableDomination_iff_exists_countable_cofinal e]
  constructor
  · rintro ⟨S, hScount, hSsub, hScof⟩
    refine ⟨Submodule.span ℝ S, ?_, Submodule.span_mono hSsub, fun v hv ↦ ?_⟩
    · exact (rank_span_le (R := ℝ) S).trans (Cardinal.le_aleph0_iff_set_countable.mpr hScount)
    · obtain ⟨x, hx, y, hy, rfl⟩ := (mem_span_cone_iff_sub (positiveCone e) v).mp hv
      obtain ⟨s, hsS, hxs⟩ := hScof x hx
      refine ⟨s, Submodule.subset_span hsS, ?_⟩
      change s - (x - y) ∈ positiveCone e
      have heq : s - (x - y) = (s - x) + y := by abel
      rw [heq]
      exact (positiveCone e).add_mem hxs hy
  · rintro ⟨Z, hZrank, hZsub, hZcof⟩
    let b := Module.Basis.ofVectorSpace ℝ Z
    let I := Module.Basis.ofVectorSpaceIndex ℝ Z
    have hcard : Cardinal.mk I ≤ Cardinal.aleph0 := by
      rwa [b.mk_eq_rank'']
    have hIcount : Countable I := Cardinal.mk_le_aleph0_iff.mp hcard
    have hdecomp : ∀ i : I,
        ∃ x ∈ positiveCone e, ∃ y ∈ positiveCone e, (b i : V) = x - y := fun i ↦
      (mem_span_cone_iff_sub (positiveCone e) (b i : V)).mp (hZsub (b i).2)
    let x : I → V := fun i ↦ Classical.choose (hdecomp i)
    let y : I → V := fun i ↦ Classical.choose (Classical.choose_spec (hdecomp i)).2
    have hxC : ∀ i : I, x i ∈ positiveCone e := fun i ↦
      (Classical.choose_spec (hdecomp i)).1
    have hyC : ∀ i : I, y i ∈ positiveCone e := fun i ↦
      (Classical.choose_spec (Classical.choose_spec (hdecomp i)).2).1
    have hbi_eq : ∀ i : I, (b i : V) = x i - y i := fun i ↦
      (Classical.choose_spec (Classical.choose_spec (hdecomp i)).2).2
    let c : I → V := fun i ↦ x i + y i
    have hcC : ∀ i : I, c i ∈ positiveCone e := fun i ↦
      (positiveCone e).add_mem (hxC i) (hyC i)
    let S : Set V := Set.range fun l : List I ↦ (l.map c).sum
    refine ⟨S, Set.countable_range _, ?_, fun v hv ↦ ?_⟩
    · rintro _ ⟨l, rfl⟩
      induction l with
      | nil => exact (positiveCone e).zero_mem
      | cons i l ih =>
        dsimp only
        rw [List.map_cons, List.sum_cons]
        exact (positiveCone e).add_mem (hcC i) ih
    · obtain ⟨z, hzZ, hvz⟩ := hZcof v (Submodule.subset_span hv)
      let repr : I →₀ ℝ := b.repr ⟨z, hzZ⟩
      have hz_eq : z = repr.sum fun i r ↦ r • (b i : V) := by
        have hrepr : (⟨z, hzZ⟩ : Z) = Finsupp.linearCombination ℝ b repr :=
          (b.linearCombination_repr ⟨z, hzZ⟩).symm
        rw [Finsupp.linearCombination_apply] at hrepr
        have hval := congrArg (fun u : Z ↦ (u : V)) hrepr
        simpa [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul] using hval
      let n : I → ℕ := fun i ↦ Nat.ceil |repr i|
      obtain ⟨l, hl⟩ := exists_list_sum_eq_finset_sum c repr.support n
      refine ⟨(l.map c).sum, ⟨l, rfl⟩, (linearExtension e).le_trans _ _ _ hvz ?_⟩
      change (l.map c).sum - z ∈ positiveCone e
      rw [hl, hz_eq, Finsupp.sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : I, (n i : ℝ) • c i - repr i • (b i : V) ∈ positiveCone e := by
        intro i
        rw [hbi_eq i]
        have heq : (n i : ℝ) • (x i + y i) - repr i • (x i - y i) =
            ((n i : ℝ) - repr i) • x i + ((n i : ℝ) + repr i) • y i := by
          rw [smul_add, smul_sub, sub_smul, add_smul]
          abel
        rw [heq]
        have hceil : |repr i| ≤ (n i : ℝ) := Nat.le_ceil |repr i|
        have hle_pos : 0 ≤ (n i : ℝ) - repr i := by linarith [(abs_le.mp hceil).2]
        have hle_neg : 0 ≤ (n i : ℝ) + repr i := by linarith [(abs_le.mp hceil).1]
        exact (positiveCone e).add_mem
          ((positiveCone e).smul_mem hle_pos (hxC i))
          ((positiveCone e).smul_mem hle_neg (hyC i))
      clear hl hz_eq
      induction repr.support using Finset.induction with
      | empty =>
        simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (positiveCone e).add_mem (hterm i) ih

/-- Remark `\ref{rem:CD}` / Corollary `\ref{c:CD dim}`: `CD` holds if and only if there is a
subspace of `V` of countable dimension that dominates every element of `Span(C)`. -/
theorem hasCountableDomination_iff_exists_countable_rank_cofinal_subspace
    {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
    (e : EfficientEmbedding M V) [Preorder M] [IsMixturePreorder M] :
    HasCountableDomination M ↔
      ∃ Z : Submodule ℝ V, Module.rank ℝ Z ≤ Cardinal.aleph0 ∧
        ∀ v ∈ Submodule.span ℝ (positiveCone e : Set V),
          ∃ z ∈ Z, (linearExtension e).le v z := by
  rw [hasCountableDomination_iff_exists_countable_rank_cofinal_in_span e]
  constructor
  · rintro ⟨Z, hZrank, _, hZcof⟩
    exact ⟨Z, hZrank, hZcof⟩
  · rintro ⟨Z, hZrank, hZcof⟩
    let S := Submodule.span ℝ (positiveCone e : Set V)
    refine ⟨Z ⊓ S, (Submodule.rank_mono (inf_le_left : Z ⊓ S ≤ Z)).trans hZrank,
      fun _ hz ↦ hz.2, fun v hv ↦ ?_⟩
    obtain ⟨z, hzZ, hvz⟩ := hZcof v hv
    have hzS : z ∈ S := by
      have heq : z = v + (z - v) := by abel
      rw [heq]
      exact S.add_mem hv (Submodule.subset_span hvz)
    exact ⟨z, ⟨hzZ, hzS⟩, hvz⟩

/-- Proposition `\ref{p:dim}` (forward direction): if a preordered mixture space has countable
mixture dimension, then it satisfies `CD`. -/
theorem countable_mixDim_imp_hasCountableDomination
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hdim : mixDim M ≤ Cardinal.aleph0) :
    HasCountableDomination M := by
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  have hrank : Module.rank ℝ V ≤ Cardinal.aleph0 := by
    rw [← mixDim_eq_rank e]
    exact hdim
  rw [hasCountableDomination_iff_exists_countable_rank_cofinal_subspace e]
  refine ⟨Submodule.span ℝ (positiveCone e : Set V), (Submodule.rank_le _).trans hrank, ?_⟩
  exact fun v hv ↦ ⟨v, hv, (linearExtension e).le_refl v⟩

end CorollaryAndPropDim

end Papers.arxiv_2102_06898
