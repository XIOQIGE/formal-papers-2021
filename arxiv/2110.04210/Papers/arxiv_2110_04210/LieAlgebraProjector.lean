/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Compact

import Papers.arxiv_2110_04210.LieAlgebraProblems
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Centralizer Projector, Algebraic Universality, and Membership Criteria (`arXiv:2110.04210`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
centralizer projector `P_X`, generated-subalgebra splitting, and algebraic universality and
membership criteria from Section 2 (``–``, L147–224) of
*On the universality and membership problems for quantum gates* by Lorenzo Mattioli and Adam
Sawicki (`Paper.tex`), together with sharpness and joint
non-vacuity witnesses on `u(Fin 2)`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2110_04210`:

- **Centralizer projector `P_X`**: `centralizerProj`, `centralizerProj_def`,
  `range_centralizerProj`, `ker_centralizerProj`, `isIdempotentElem_centralizerProj`,
  `centralizerProj_idem`, `centralizerProj_apply_mem`, `centralizerProj_eq_self_iff`,
  `centralizerProj_of_mem`, `centralizerProj_eq_zero_iff`, `sub_centralizerProj_mem`,
  `centralizerProj_spec`, `existsUnique_centralizerProj`, `centralizerProj_lieSpan`,
  `range_centralizerProj_univ`, `ker_centralizerProj_univ`.
- **Center/derived splitting of `\langle X \rangle`**:
  `map_center_lieSpan_eq_span_centralizerProj`, `map_derivedSeries_lieSpan_eq_lieSpan`,
  `subgenerators_lieSpan`.
- **Algebraic universality and membership criteria**:
  `lieSpan_eq_top_iff_adCommutant_eq_and_finrank_centralizerProj`, `universality_problem_algebra`,
  `lieSpan_eq_lieSpan_of_subset_iff`, `lieSpan_eq_lieSpan_of_subset_iff_right`,
  `lieSpan_eq_lieSpan_union_iff`, `lieSpan_eq_lieSpan_union_iff_right`,
  `membership_problem_algebra`, `subset_lieSpan_iff_membership`,
  `membership_problem_algebra_right`, `subset_lieSpan_iff_membership_right`.
- **Sharpness and intended-domain witnesses on `u(Fin 2)`**:
  `u_fin_two_universality_sharp_adCommutant`, `u_fin_two_universality_sharp_center`,
  `u_fin_two_universality_and_membership_witness`.

## Source correspondence

- ``, ``, `` (L147–175):
  `centralizerProj`, `centralizerProj_spec`, `existsUnique_centralizerProj`,
  `centralizerProj_lieSpan`, `map_center_lieSpan_eq_span_centralizerProj`,
  `map_derivedSeries_lieSpan_eq_lieSpan`, `subgenerators_lieSpan`.
- ``, ``,
  `` (L190–224):
  `lieSpan_eq_top_iff_adCommutant_eq_and_finrank_centralizerProj`, `universality_problem_algebra`,
  `lieSpan_eq_lieSpan_of_subset_iff`, `lieSpan_eq_lieSpan_of_subset_iff_right`,
  `lieSpan_eq_lieSpan_union_iff`, `lieSpan_eq_lieSpan_union_iff_right`,
  `membership_problem_algebra`, `subset_lieSpan_iff_membership`,
  `membership_problem_algebra_right`, `subset_lieSpan_iff_membership_right`.
- Concrete `u(Fin 2)` sharpness and joint witnesses:
  `u_fin_two_universality_sharp_adCommutant`, `u_fin_two_universality_sharp_center`,
  `u_fin_two_universality_and_membership_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_04210

/-! ### Centralizer projector `P_X` -/

section Projector

variable (k : Type*) [LieRing k] [LieAlgebra ℝ k] [LieAlgebra.IsCompact k] (X : Set k)

/-- The canonical projector `P_X : k →ₗ[ℝ] k` with `range (P_X) = C_k(X)` and
`ker (P_X) = k' ∩ (C_k(X))^⊥_κ`. -/
noncomputable def centralizerProj : k →ₗ[ℝ] k :=
  (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule.projection
    ((LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓
      (killingForm ℝ k).orthogonal (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule)
    (LieAlgebra.isCompl_centralizer_inf_orthogonal_derivedSeries k X)

/-- Definitional expression of `centralizerProj`. -/
theorem centralizerProj_def :
    centralizerProj k X =
      (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule.projection
        ((LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓
          (killingForm ℝ k).orthogonal
            (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule)
        (LieAlgebra.isCompl_centralizer_inf_orthogonal_derivedSeries k X) := (rfl)

/-- The range of `centralizerProj k X` is `C_k(X)`. -/
@[simp, grind =] theorem range_centralizerProj :
    LinearMap.range (centralizerProj k X) =
      (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule :=
  Submodule.range_projection _

/-- The kernel of `centralizerProj k X` is `k' ∩ (C_k(X))^⊥_κ`. -/
@[simp, grind =] theorem ker_centralizerProj :
    LinearMap.ker (centralizerProj k X) =
      (LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓
        (killingForm ℝ k).orthogonal
          (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule :=
  Submodule.ker_projection _

/-- `centralizerProj k X` is idempotent. -/
@[simp] theorem isIdempotentElem_centralizerProj :
    IsIdempotentElem (centralizerProj k X) :=
  Submodule.isIdempotentElem_projection _

/-- `centralizerProj k X` satisfies `P_X (P_X x) = P_X x`. -/
@[simp] theorem centralizerProj_idem (x : k) :
    centralizerProj k X (centralizerProj k X x) = centralizerProj k X x :=
  Submodule.projection_apply_left _ _

/-- The output of `centralizerProj k X` always lies in `C_k(X)`. -/
theorem centralizerProj_apply_mem (x : k) :
    centralizerProj k X x ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X :=
  Submodule.projection_apply_mem _ x

/-- `centralizerProj k X` fixes `x` if and only if `x ∈ C_k(X)`. -/
@[simp] theorem centralizerProj_eq_self_iff (x : k) :
    centralizerProj k X x = x ↔ x ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X :=
  Submodule.projection_eq_self_iff _ x

/-- `centralizerProj k X` acts as the identity on `C_k(X)`. -/
theorem centralizerProj_of_mem {x : k}
    (hx : x ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X) :
    centralizerProj k X x = x := (centralizerProj_eq_self_iff k X x).mpr hx

/-- `centralizerProj k X x = 0` if and only if `x ∈ k' ∩ (C_k(X))^⊥_κ`. -/
@[simp] theorem centralizerProj_eq_zero_iff (x : k) :
    centralizerProj k X x = 0 ↔
      x ∈ (LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓
        (killingForm ℝ k).orthogonal
          (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule :=
  Submodule.projection_apply_eq_zero_iff _

/-- `x - centralizerProj k X x` lies in `k' ∩ (C_k(X))^⊥_κ`. -/
theorem sub_centralizerProj_mem (x : k) :
    x - centralizerProj k X x ∈
      (LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓
        (killingForm ℝ k).orthogonal
          (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule :=
  Submodule.sub_projection_mem _ x

/-- The projector `P_{⟨X⟩}` equals `P_X`. -/
@[simp] theorem centralizerProj_lieSpan :
    centralizerProj k (LieSubalgebra.lieSpan ℝ k X : Set k) = centralizerProj k X :=
  LinearMap.IsIdempotentElem.ext (isIdempotentElem_centralizerProj k _)
    (isIdempotentElem_centralizerProj k X)
    ⟨by rw [range_centralizerProj, range_centralizerProj, centralizer_lieSpan],
      by rw [ker_centralizerProj, ker_centralizerProj, centralizer_lieSpan]⟩

/-- For `X = Set.univ`, `centralizerProj k Set.univ` projects onto `LieAlgebra.center ℝ k`. -/
theorem range_centralizerProj_univ :
    LinearMap.range (centralizerProj k Set.univ) = (LieAlgebra.center ℝ k).toSubmodule := by
  rw [range_centralizerProj, LieAlgebra.centralizer_top_univ,
    LieIdeal.toLieSubalgebra_toSubmodule]

/-- For `X = Set.univ`, the kernel of `centralizerProj k Set.univ` is
`LieAlgebra.derivedSeries ℝ k 1`. -/
theorem ker_centralizerProj_univ :
    LinearMap.ker (centralizerProj k Set.univ) = (LieAlgebra.derivedSeries ℝ k 1).toSubmodule := by
  rw [ker_centralizerProj, LieAlgebra.centralizer_top_univ,
    LieIdeal.toLieSubalgebra_toSubmodule]
  refine inf_eq_left.mpr fun d hd ↦ ?_
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro z hz
  have hz' : z ∈ LieIdeal.killingCompl ℝ k (LieAlgebra.derivedSeries ℝ k 1) := by
    rw [TauCeti.killingCompl_derivedSeries_eq_center ℝ k]; exact hz
  rw [LieModule.traceForm_comm]; exact (LieIdeal.mem_killingCompl ℝ k _).mp hz' d hd

end Projector

/-- `P_X` is idempotent with range `C_k(X)` and kernel `k' \cap C_k(X)^{\perp}`. -/
theorem centralizerProj_spec {k : Type*} [LieRing k] [LieAlgebra ℝ k] [LieAlgebra.IsCompact k]
    (X : Set k) :
    IsIdempotentElem (centralizerProj k X) ∧
      LinearMap.range (centralizerProj k X) =
        (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule ∧
      LinearMap.ker (centralizerProj k X) = (LieAlgebra.derivedSeries ℝ k 1).toSubmodule
        ⊓ (killingForm ℝ k).orthogonal
          (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule :=
  ⟨isIdempotentElem_centralizerProj k X, range_centralizerProj k X, ker_centralizerProj k X⟩

/-- Existence and uniqueness of the idempotent projector `P_X` onto `C_k(X)` along
`k' \cap C_k(X)^{\perp}`. -/
theorem existsUnique_centralizerProj {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [LieAlgebra.IsCompact k] (X : Set k) :
    ∃! P : k →ₗ[ℝ] k,
      IsIdempotentElem P ∧
        LinearMap.range P = (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule ∧
        LinearMap.ker P = (LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓
          (killingForm ℝ k).orthogonal
            (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule :=
  ⟨centralizerProj k X, centralizerProj_spec X, fun _ hP ↦
    LinearMap.IsIdempotentElem.ext hP.1 (isIdempotentElem_centralizerProj k X)
      ⟨hP.2.1.trans (range_centralizerProj k X).symm,
        hP.2.2.trans (ker_centralizerProj k X).symm⟩⟩

/-! ### Splitting of `\langle X \rangle` via `P_X` -/

section Subgenerators

variable {k : Type*} [LieRing k] [LieAlgebra ℝ k] [LieAlgebra.IsCompact k]

omit [LieAlgebra.IsCompact k] in
private lemma map_derivedSeries_one_le_iff (g : LieSubalgebra ℝ k) (W : Submodule ℝ k) :
    (LieAlgebra.derivedSeries ℝ g 1).toSubmodule.map g.incl.toLinearMap ≤ W ↔
      ∀ a ∈ g, ∀ b ∈ g, ⁅a, b⁆ ∈ W := by
  have hspan : (LieAlgebra.derivedSeries ℝ g 1).toSubmodule =
      Submodule.span ℝ {⁅a, b⁆ | (a : g) (b : g)} := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  rw [hspan, Submodule.map_span_le]
  exact ⟨fun h a ha b hb ↦ h _ ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩,
    fun h _ ⟨a, b, hab⟩ ↦ hab ▸ h a.1 a.2 b.1 b.2⟩

private lemma bracket_mem_ker_centralizerProj_of_mem_lieSpan (X : Set k)
    {a b : k} (ha : a ∈ LieSubalgebra.lieSpan ℝ k X) (_hb : b ∈ LieSubalgebra.lieSpan ℝ k X) :
    ⁅a, b⁆ ∈ LinearMap.ker (centralizerProj k X) := by
  rw [ker_centralizerProj]
  refine ⟨LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b), ?_⟩
  rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
  intro c hc
  rw [← centralizer_lieSpan, LieSubalgebra.mem_toSubmodule, mem_centralizer_iff] at hc
  rw [← LieModule.traceForm_apply_lie_apply ℝ k k c a b, hc.2 a ha, map_zero,
    LinearMap.zero_apply]

private lemma centralizerProj_mem_map_center_of_mem_lieSpan (X : Set k)
    {x : k} (hx : x ∈ LieSubalgebra.lieSpan ℝ k X) :
    centralizerProj k X x ∈
      (LieAlgebra.center ℝ (LieSubalgebra.lieSpan ℝ k X)).toSubmodule.map
        (LieSubalgebra.lieSpan ℝ k X).incl.toLinearMap ∧
      x - centralizerProj k X x ∈
        (LieAlgebra.derivedSeries ℝ (LieSubalgebra.lieSpan ℝ k X) 1).toSubmodule.map
          (LieSubalgebra.lieSpan ℝ k X).incl.toLinearMap := by
  set g := LieSubalgebra.lieSpan ℝ k X
  obtain ⟨z, hz, d, hd, hzd⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℝ g ⟨x, hx⟩
  have hzc : (z : k) ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X := by
    rw [← centralizer_lieSpan, mem_centralizer_iff]
    refine ⟨LieSubalgebra.mem_top _, fun y hy ↦ ?_⟩
    rw [← lie_skew]
    exact neg_eq_zero.mpr (congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℝ g g z).mp hz
      ⟨y, hy⟩))
  have hker : (LieAlgebra.derivedSeries ℝ g 1).toSubmodule.map g.incl.toLinearMap ≤
      LinearMap.ker (centralizerProj k X) :=
    (map_derivedSeries_one_le_iff g _).mpr fun a ha b hb ↦
      bracket_mem_ker_centralizerProj_of_mem_lieSpan X ha hb
  have hPd : centralizerProj k X (d : k) = 0 := LinearMap.mem_ker.mp (hker ⟨d, hd, rfl⟩)
  have hx_eq : x = (z : k) + (d : k) := (congrArg Subtype.val hzd).symm
  have hPx : centralizerProj k X x = (z : k) := by
    rw [hx_eq, map_add, centralizerProj_of_mem k X hzc, hPd, add_zero]
  exact ⟨hPx ▸ ⟨z, hz, rfl⟩,
    hPx ▸ (show x - (z : k) = (d : k) by rw [hx_eq, add_sub_cancel_left]) ▸ ⟨d, hd, rfl⟩⟩

omit [LieAlgebra.IsCompact k] in
private lemma lie_center_add_eq (g : LieSubalgebra ℝ k) (za zb : LieAlgebra.center ℝ g)
    {da db : k} (hda : da ∈ g) (hdb : db ∈ g) : ⁅(za : k) + da, (zb : k) + db⁆ = ⁅da, db⁆ := by
  have hl (w : g) : ⁅(za : k), (w : k)⁆ = 0 := by
    rw [← lie_skew]; exact neg_eq_zero.mpr (congrArg Subtype.val
      ((LieModule.mem_maxTrivSubmodule ℝ g g za).mp za.2 w))
  have hr (w : g) : ⁅(w : k), (zb : k)⁆ = 0 :=
    congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℝ g g zb).mp zb.2 w)
  rw [add_lie, lie_add, lie_add, hl zb, hl ⟨db, hdb⟩, hr ⟨da, hda⟩]
  simp only [zero_add, add_zero]

private lemma lieSpan_le_sup_of_sub_mem (X : Set k) (D' : LieSubalgebra ℝ k)
    (hD' : D' ≤ LieSubalgebra.lieSpan ℝ k X)
    (hQ : ∀ x ∈ X, ((LinearMap.id : k →ₗ[ℝ] k) - centralizerProj k X) x ∈ D') :
    LieSubalgebra.lieSpan ℝ k X ≤
      ({ Submodule.span ℝ (centralizerProj k X '' X) ⊔ D'.toSubmodule with
          lie_mem' := fun {a b} ha hb ↦ by
            have hUZ : Submodule.span ℝ (centralizerProj k X '' X) ≤
                (LieAlgebra.center ℝ (LieSubalgebra.lieSpan ℝ k X)).toSubmodule.map
                  (LieSubalgebra.lieSpan ℝ k X).incl.toLinearMap :=
              Submodule.span_le.mpr fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸
                (centralizerProj_mem_map_center_of_mem_lieSpan X
                  (LieSubalgebra.subset_lieSpan hx)).1
            obtain ⟨_, hua, da, hda, rfl⟩ := Submodule.mem_sup.mp ha
            obtain ⟨_, hub, db, hdb, rfl⟩ := Submodule.mem_sup.mp hb
            obtain ⟨za, hza, rfl⟩ := hUZ hua; obtain ⟨zb, hzb, rfl⟩ := hUZ hub
            change ⁅(za : k) + da, (zb : k) + db⁆ ∈ _
            rw [lie_center_add_eq (LieSubalgebra.lieSpan ℝ k X) ⟨za, hza⟩ ⟨zb, hzb⟩
              (hD' hda) (hD' hdb)]
            exact Submodule.mem_sup_right (D'.lie_mem hda hdb) } : LieSubalgebra ℝ k) :=
  LieSubalgebra.lieSpan_le.mpr fun x hx ↦ by
    rw [show x = centralizerProj k X x + ((LinearMap.id : k →ₗ[ℝ] k) - centralizerProj k X) x by
      simp only [LinearMap.sub_apply, LinearMap.id_apply]; abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, rfl⟩))
      (Submodule.mem_sup_right (hQ x hx))

/-- The central summand of `g = lieSpan ℝ k X` mapped into `k` equals `\mathrm{Span}(P_X(X))`. -/
theorem map_center_lieSpan_eq_span_centralizerProj (X : Set k) :
    (LieAlgebra.center ℝ (LieSubalgebra.lieSpan ℝ k X)).toSubmodule.map
        (LieSubalgebra.lieSpan ℝ k X).incl.toLinearMap =
      Submodule.span ℝ (centralizerProj k X '' X) := by
  set g := LieSubalgebra.lieSpan ℝ k X
  set U : Submodule ℝ k := Submodule.span ℝ (centralizerProj k X '' X)
  set Z : Submodule ℝ k := (LieAlgebra.center ℝ g).toSubmodule.map g.incl.toLinearMap
  let D : LieSubalgebra ℝ k := (LieAlgebra.derivedSeries ℝ g 1).toLieSubalgebra.map g.incl
  have hUZ : U ≤ Z := Submodule.span_le.mpr fun _ ⟨x, hx, hfx⟩ ↦
    hfx ▸ (centralizerProj_mem_map_center_of_mem_lieSpan X (LieSubalgebra.subset_lieSpan hx)).1
  refine le_antisymm ?_ hUZ
  have hZD : Disjoint Z D.toSubmodule :=
    Submodule.disjoint_def.mpr fun _ ⟨z, hz, hzx⟩ ⟨d, hd, hdz⟩ ↦ by
    have hbot : d ∈ LieAlgebra.center ℝ g ⊓ LieAlgebra.derivedSeries ℝ g 1 :=
      ⟨Subtype.ext (hdz.trans hzx.symm) ▸ hz, hd⟩
    rw [(TauCeti.isCompl_center_derivedSeries ℝ g).inf_eq_bot, LieSubmodule.mem_bot] at hbot
    rw [← hdz, hbot]; rfl
  have hgS := lieSpan_le_sup_of_sub_mem X D (fun _ ⟨d, _, h⟩ ↦ h ▸ d.2) fun x hx ↦ by
    obtain ⟨d, hd, hdeq⟩ :=
      (centralizerProj_mem_map_center_of_mem_lieSpan X (LieSubalgebra.subset_lieSpan hx)).2
    exact ⟨d, hd, hdeq⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨u, hu, d, hd, hud⟩ := Submodule.mem_sup.mp (hgS z.2)
  have hd0 : d = 0 := hZD.le_bot ⟨eq_sub_of_add_eq' hud ▸ Z.sub_mem ⟨z, hz, rfl⟩ (hUZ hu), hd⟩
  rw [hd0, add_zero] at hud; change (z : k) ∈ U; exact hud ▸ hu

/-- The derived ideal of `g = lieSpan ℝ k X`, viewed as a Lie subalgebra of `k`, equals
`\langle (\mathrm{id} - P_X)(X) \rangle`. -/
theorem map_derivedSeries_lieSpan_eq_lieSpan (X : Set k) :
    (LieAlgebra.derivedSeries ℝ (LieSubalgebra.lieSpan ℝ k X) 1).toLieSubalgebra.map
        (LieSubalgebra.lieSpan ℝ k X).incl =
      LieSubalgebra.lieSpan ℝ k (((LinearMap.id : k →ₗ[ℝ] k) - centralizerProj k X) '' X) := by
  set g := LieSubalgebra.lieSpan ℝ k X
  set D := (LieAlgebra.derivedSeries ℝ g 1).toLieSubalgebra.map g.incl
  set D₀ := LieSubalgebra.lieSpan ℝ k (((LinearMap.id : k →ₗ[ℝ] k) - centralizerProj k X) '' X)
  have hD₀_le : D₀ ≤ D := LieSubalgebra.lieSpan_le.mpr fun _ ⟨x, hx, hfx⟩ ↦ by
    obtain ⟨d, hd, hdeq⟩ :=
      (centralizerProj_mem_map_center_of_mem_lieSpan X (LieSubalgebra.subset_lieSpan hx)).2
    exact ⟨d, hd, hdeq.trans hfx⟩
  refine le_antisymm ?_ hD₀_le
  have hUZ : Submodule.span ℝ (centralizerProj k X '' X) ≤
      (LieAlgebra.center ℝ g).toSubmodule.map g.incl.toLinearMap := by
    rw [map_center_lieSpan_eq_span_centralizerProj]
  have hD_le_g : D ≤ g := fun _ ⟨d, _, h⟩ ↦ h ▸ d.2
  have hgS := lieSpan_le_sup_of_sub_mem X D₀ (hD₀_le.trans hD_le_g) fun x hx ↦
    LieSubalgebra.subset_lieSpan ⟨x, hx, rfl⟩
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule]
  change (LieAlgebra.derivedSeries ℝ g 1).toSubmodule.map g.incl.toLinearMap ≤ D₀.toSubmodule
  rw [map_derivedSeries_one_le_iff]
  intro a ha b hb
  obtain ⟨_, hua, da, hda, ha_eq⟩ := Submodule.mem_sup.mp (hgS ha)
  obtain ⟨_, hub, db, hdb, hb_eq⟩ := Submodule.mem_sup.mp (hgS hb)
  obtain ⟨za, hza, rfl⟩ := hUZ hua; obtain ⟨zb, hzb, rfl⟩ := hUZ hub
  rw [← ha_eq, ← hb_eq]
  change ⁅(za : k) + da, (zb : k) + db⁆ ∈ D₀.toSubmodule
  rw [lie_center_add_eq g ⟨za, hza⟩ ⟨zb, hzb⟩ (hD_le_g (hD₀_le hda)) (hD_le_g (hD₀_le hdb))]
  exact D₀.lie_mem hda hdb

/-- Independent generation of the center and derived subalgebra of `g = \langle X \rangle`. -/
theorem subgenerators_lieSpan (X : Set k) :
    let g := LieSubalgebra.lieSpan ℝ k X
    (LieAlgebra.center ℝ g).toSubmodule.map g.incl.toLinearMap =
        Submodule.span ℝ (centralizerProj k X '' X) ∧
      (LieAlgebra.derivedSeries ℝ g 1).toLieSubalgebra.map g.incl =
        LieSubalgebra.lieSpan ℝ k
          (((LinearMap.id : k →ₗ[ℝ] k) - centralizerProj k X) '' X) :=
  ⟨map_center_lieSpan_eq_span_centralizerProj X, map_derivedSeries_lieSpan_eq_lieSpan X⟩

end Subgenerators

/-! ### Algebraic universality and membership criteria -/

section UniversalityAndMembership

variable {k : Type*} [LieRing k] [LieAlgebra ℝ k] [LieAlgebra.IsCompact k]

private lemma invt_of_adCommutant_eq (X Y : Set k)
    (hcomm : LieAlgebra.adCommutant ℝ k X = LieAlgebra.adCommutant ℝ k Y)
    (B : LinearMap.BilinForm ℝ k) (hsymm : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (hinv : B.lieInvariant k) (W : Submodule ℝ k) (hW : ∀ x ∈ X, ∀ w ∈ W, ⁅x, w⁆ ∈ W) :
    ∀ y ∈ Y, ∀ w ∈ W, ⁅y, w⁆ ∈ W := by
  have hcomp : IsCompl W (B.orthogonal W) := by
    apply B.isCompl_orthogonal_of_restrict_nondegenerate hsymm.isRefl
    rw [LinearMap.BilinForm.restrict_eq_compl₁₂]
    exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
      (B.anisotropic_toQuadraticMap_compl₁₂ hpos.anisotropic W.subtype W.injective_subtype)
  let π : Module.End ℝ k := W.projection (B.orthogonal W) hcomp
  have hπ_idem : IsIdempotentElem π := Submodule.isIdempotentElem_projection hcomp
  have hπ_comm : π ∈ LieAlgebra.adCommutant ℝ k X := by
    rw [LieAlgebra.mem_adCommutant_iff_commute]
    intro x hx
    rw [LinearMap.IsIdempotentElem.commute_iff hπ_idem, Submodule.range_projection,
      Submodule.ker_projection]
    refine ⟨fun w hw ↦ hW x hx w hw, fun v hv ↦ ?_⟩
    rw [Submodule.mem_comap, LieAlgebra.ad_apply, LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [← neg_neg (B w ⁅x, v⁆), ← hinv x w v,
      LinearMap.BilinForm.mem_orthogonal_iff.mp hv ⁅x, w⁆ (hW x hx w hw), neg_zero]
  rw [hcomm, LieAlgebra.mem_adCommutant_iff_commute] at hπ_comm
  intro y hy w hw
  have hinv_y := (LinearMap.IsIdempotentElem.commute_iff hπ_idem |>.mp (hπ_comm y hy)).1
  rw [Submodule.range_projection] at hinv_y
  exact hinv_y hw

private lemma derivedSeries_and_center_of_adCommutant_eq (X₁ X₂ : Set k) (hX : X₁ ⊆ X₂)
    (hcomm : LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k X₂) :
    let g₁ := LieSubalgebra.lieSpan ℝ k X₁
    let g₂ := LieSubalgebra.lieSpan ℝ k X₂
    (∀ a ∈ g₂, ∀ b ∈ g₂, ∃ ua ∈ g₁, ∃ ub ∈ g₁, ⁅a, b⁆ = ⁅ua, ub⁆) ∧
      (LieAlgebra.center ℝ g₁).toSubmodule.map g₁.incl.toLinearMap ≤
        (LieAlgebra.center ℝ g₂).toSubmodule.map g₂.incl.toLinearMap := by
  set g₁ := LieSubalgebra.lieSpan ℝ k X₁
  set g₂ := LieSubalgebra.lieSpan ℝ k X₂
  have hg : g₁ ≤ g₂ := LieSubalgebra.lieSpan_mono hX
  obtain ⟨B, hsymm, hpos, hinv⟩ := LieAlgebra.IsCompact.exists_posDef_lieInvariant (L := k)
  have hcomm_g : LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (g₂ : Set k) := by
    rw [hcomm, adCommutant_lieSpan]
  have hg₁_inv := invt_of_adCommutant_eq X₁ (g₂ : Set k) hcomm_g B hsymm hpos hinv g₁.toSubmodule
    fun x hx w hw ↦ g₁.lie_mem (LieSubalgebra.subset_lieSpan hx) hw
  let J : Submodule ℝ k := g₂.toSubmodule ⊓ B.orthogonal g₁.toSubmodule
  have hcomp_g₁ : IsCompl g₁.toSubmodule (B.orthogonal g₁.toSubmodule) := by
    apply B.isCompl_orthogonal_of_restrict_nondegenerate hsymm.isRefl
    rw [LinearMap.BilinForm.restrict_eq_compl₁₂]
    exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
      (B.anisotropic_toQuadraticMap_compl₁₂ hpos.anisotropic g₁.toSubmodule.subtype
        g₁.toSubmodule.injective_subtype)
  have hJ_split : ∀ y ∈ g₂, ∃ u ∈ g₁, ∃ v ∈ J, u + v = y := fun y hy ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hcomp_g₁.sup_eq_top ▸ Submodule.mem_top)
    exact ⟨u, hu, v, ⟨eq_sub_of_add_eq' huv ▸ g₂.sub_mem hy (hg hu), hv⟩, huv⟩
  have hcomm_g₁_J : ∀ x ∈ g₁, ∀ y ∈ J, ⁅x, y⁆ = 0 := fun x hx y hy ↦
    hcomp_g₁.disjoint.le_bot ⟨by rw [← lie_skew]; exact g₁.neg_mem (hg₁_inv y hy.1 x hx),
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
        rw [← neg_neg (B w ⁅x, y⁆), ← hinv x w y,
          LinearMap.BilinForm.mem_orthogonal_iff.mp hy.2 ⁅x, w⁆ (g₁.lie_mem hx hw), neg_zero]⟩
  have hJ_center : ∀ y ∈ J, ∀ z ∈ g₂, ⁅z, y⁆ = 0 := fun y hy z hz ↦ by
    by_cases hy0 : y = 0; · simp [hy0]
    have hUz : ⁅z, y⁆ ∈ Submodule.span ℝ {y} :=
      invt_of_adCommutant_eq X₁ (g₂ : Set k) hcomm_g B hsymm hpos hinv (Submodule.span ℝ {y})
        (fun x hx w hw ↦ by
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [lie_smul, hcomm_g₁_J x (LieSubalgebra.subset_lieSpan hx) y hy, smul_zero]
          exact Submodule.zero_mem _) z hz y (Submodule.mem_span_singleton_self y)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hUz
    have hinv_y : B ⁅z, y⁆ y = -B y ⁅z, y⁆ := hinv z y y
    rw [hsymm.eq y ⁅z, y⁆] at hinv_y
    have hB0 : B ⁅z, y⁆ y = 0 := by linarith
    rw [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul] at hB0
    rw [← hc, (mul_eq_zero.mp hB0).resolve_right (hpos y hy0).ne', zero_smul]
  refine ⟨fun a ha b hb ↦ ?_, ?_⟩
  · obtain ⟨ua, hua, va, hva, ha_eq⟩ := hJ_split a ha
    obtain ⟨ub, hub, vb, hvb, hb_eq⟩ := hJ_split b hb
    have hva_comm : ∀ w ∈ g₂, ⁅va, w⁆ = 0 := fun w hw ↦ by
      rw [← lie_skew, hJ_center va hva w hw, neg_zero]
    refine ⟨ua, hua, ub, hub, ?_⟩
    rw [← ha_eq, ← hb_eq, add_lie, lie_add, lie_add, hva_comm ub (hg hub), hva_comm vb hvb.1,
      hJ_center vb hvb ua (hg hua)]
    simp only [add_zero]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z.1, hg z.2⟩, (LieModule.mem_maxTrivSubmodule ℝ g₂ g₂ _).mpr fun w ↦ Subtype.ext ?_,
      rfl⟩
    obtain ⟨u, hu, v, hv, hvu⟩ := hJ_split w.1 w.2
    have huz : ⁅u, (z : k)⁆ = 0 :=
      congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℝ g₁ g₁ z).mp hz ⟨u, hu⟩)
    change ⁅w.1, (z : k)⁆ = 0
    rw [← hvu, add_lie, huz, ← lie_skew, hJ_center v hv (z : k) (hg z.2), neg_zero, add_zero]

/-- **Universality problem for compact Lie algebras**: `g = lieSpan ℝ k X` equals `k` if and only
if `C_{gl(k)}(ad_X) = C_{gl(k)}(ad_k)` and `dim Span(P_k(X)) = dim Z(k)`. -/
theorem lieSpan_eq_top_iff_adCommutant_eq_and_finrank_centralizerProj (X : Set k) :
    LieSubalgebra.lieSpan ℝ k X = ⊤ ↔
      LieAlgebra.adCommutant ℝ k X = LieAlgebra.adCommutant ℝ k (Set.univ : Set k) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k Set.univ '' X)) =
          Module.finrank ℝ (LieAlgebra.center ℝ k) := by
  set g := LieSubalgebra.lieSpan ℝ k X
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · rw [← adCommutant_lieSpan]; change LieAlgebra.adCommutant ℝ k (g : Set k) = _; rw [hg]; rfl
    · have hP : centralizerProj k X = centralizerProj k Set.univ := by
        rw [← centralizerProj_lieSpan]; change centralizerProj k (g : Set k) = _; rw [hg]; rfl
      have hmap := map_center_lieSpan_eq_span_centralizerProj X
      rw [hP] at hmap
      rw [← hmap]
      have hcenter : (LieAlgebra.center ℝ g).toSubmodule.map g.incl.toLinearMap =
          (LieAlgebra.center ℝ k).toSubmodule := by
        ext z
        simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule, LieHom.coe_toLinearMap,
          LieSubalgebra.coe_incl, LieModule.mem_maxTrivSubmodule]
        exact ⟨fun ⟨w, hw, h⟩ y ↦ h ▸ congrArg Subtype.val (hw ⟨y, hg ▸ LieSubalgebra.mem_top y⟩),
          fun hz ↦ ⟨⟨z, hg ▸ LieSubalgebra.mem_top z⟩, fun y ↦ Subtype.ext (hz y.1), rfl⟩⟩
      rw [hcenter]; rfl
  · rintro ⟨hcomm, hdim⟩
    have hsplit := (derivedSeries_and_center_of_adCommutant_eq X (Set.univ : Set k)
      (Set.subset_univ X) hcomm).1
    have hD_le_g : (LieAlgebra.derivedSeries ℝ k 1).toSubmodule ≤ g.toSubmodule := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
        Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      obtain ⟨ua, hua, ub, hub, heq⟩ := hsplit a (by simp) b (by simp)
      rw [heq]; exact g.lie_mem hua hub
    have hcenter_eq : Submodule.span ℝ (centralizerProj k Set.univ '' X) =
        (LieAlgebra.center ℝ k).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ ⟨x, _, hfx⟩ ↦ by
        rw [← hfx, ← range_centralizerProj_univ]; exact LinearMap.mem_range_self _ _) hdim
    have hZ_le_g : (LieAlgebra.center ℝ k).toSubmodule ≤ g.toSubmodule := by
      rw [← hcenter_eq, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hker : x - centralizerProj k Set.univ x ∈
          (LieAlgebra.derivedSeries ℝ k 1).toSubmodule := by
        rw [← ker_centralizerProj_univ, LinearMap.mem_ker, map_sub, centralizerProj_idem, sub_self]
      simpa using g.sub_mem (LieSubalgebra.subset_lieSpan hx) (hD_le_g hker)
    have htop : (⊤ : Submodule ℝ k) ≤ g.toSubmodule := by
      rw [← LieSubmodule.top_toSubmodule (R := ℝ) (L := k) (M := k),
        ← (TauCeti.isCompl_center_derivedSeries ℝ k).sup_eq_top, LieSubmodule.sup_toSubmodule]
      exact sup_le hZ_le_g hD_le_g
    exact LieSubalgebra.toSubmodule_injective (top_unique htop)

/-- **Algebraic universality problem** for a compact real Lie algebra `k`: `\langle X \rangle = k`
iff `C_{\mathrm{gl}(k)}(\mathrm{ad}_X) = C_{\mathrm{gl}(k)}(\mathrm{ad}_k)` and
`\dim \mathrm{Span}(P_k(X)) = \dim C_k(k)`. -/
theorem universality_problem_algebra (X : Set k) :
    LieSubalgebra.lieSpan ℝ k X = ⊤ ↔
      LieAlgebra.adCommutant ℝ k X = LieAlgebra.adCommutant ℝ k (Set.univ : Set k) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k Set.univ '' X)) =
          Module.finrank ℝ (LieAlgebra.center ℝ k) :=
  lieSpan_eq_top_iff_adCommutant_eq_and_finrank_centralizerProj X

/-- **Membership problem for compact Lie algebras** (variant using `P_{X₁}`, general subset
form `X₁ ⊆ X₂`). -/
theorem lieSpan_eq_lieSpan_of_subset_iff {X₁ X₂ : Set k} (hX : X₁ ⊆ X₂) :
    LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k X₂ ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k X₂ ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' X₁)) =
          Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' X₂)) := by
  set g₁ := LieSubalgebra.lieSpan ℝ k X₁
  set g₂ := LieSubalgebra.lieSpan ℝ k X₂
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · rw [← adCommutant_lieSpan]; change LieAlgebra.adCommutant ℝ k (g₁ : Set k) = _
      rw [hg, adCommutant_lieSpan]
    have hsub : Submodule.span ℝ (centralizerProj k X₁ '' X₂) ≤
        Submodule.span ℝ (centralizerProj k X₁ '' X₁) := by
      rw [← map_center_lieSpan_eq_span_centralizerProj X₁, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact (centralizerProj_mem_map_center_of_mem_lieSpan X₁ (by
        rw [show LieSubalgebra.lieSpan ℝ k X₁ = g₂ from hg]
        exact LieSubalgebra.subset_lieSpan hy)).1
    rw [le_antisymm (Submodule.span_mono (Set.image_mono hX)) hsub]
  · rintro ⟨hcomm, hdim⟩
    have hsplit := (derivedSeries_and_center_of_adCommutant_eq X₁ X₂ hX hcomm).1
    have hspan_eq := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono hX)) hdim
    refine le_antisymm (LieSubalgebra.lieSpan_mono hX) (LieSubalgebra.lieSpan_le.mpr fun y hy ↦ ?_)
    obtain ⟨z₂, hz₂, d₂, hd₂, hzd₂⟩ :=
      TauCeti.exists_mem_center_add_mem_derivedSeries ℝ g₂ ⟨y, LieSubalgebra.subset_lieSpan hy⟩
    have hz₂_c : (z₂ : k) ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X₁ :=
      (mem_centralizer_iff _ _).mpr ⟨LieSubalgebra.mem_top _, fun x hx ↦ by
        rw [← lie_skew]
        exact neg_eq_zero.mpr (congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℝ g₂ g₂ z₂).mp
          hz₂ ⟨x, LieSubalgebra.subset_lieSpan (hX hx)⟩))⟩
    have hD₂_le : (LieAlgebra.derivedSeries ℝ g₂ 1).toSubmodule.map g₂.incl.toLinearMap ≤
        LinearMap.ker (centralizerProj k X₁) ⊓ g₁.toSubmodule :=
      (map_derivedSeries_one_le_iff g₂ _).mpr fun a ha b hb ↦ by
        obtain ⟨ua, hua, ub, hub, heq⟩ := hsplit a ha b hb
        exact heq ▸ ⟨bracket_mem_ker_centralizerProj_of_mem_lieSpan X₁ hua hub, g₁.lie_mem hua hub⟩
    have hd₂_mem := hD₂_le ⟨d₂, hd₂, rfl⟩
    simp only [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, Submodule.mem_inf,
      LinearMap.mem_ker] at hd₂_mem
    have hy_eq : y = (z₂ : k) + (d₂ : k) := (congrArg Subtype.val hzd₂).symm
    have hPy : centralizerProj k X₁ y = (z₂ : k) := by
      rw [hy_eq, map_add, centralizerProj_of_mem k X₁ hz₂_c, hd₂_mem.1, add_zero]
    have hz₂_g₁ : (z₂ : k) ∈ g₁ := by
      have hz₂_span : (z₂ : k) ∈ Submodule.span ℝ (centralizerProj k X₁ '' X₁) :=
        hspan_eq ▸ hPy ▸ Submodule.subset_span ⟨y, hy, rfl⟩
      rw [← map_center_lieSpan_eq_span_centralizerProj X₁] at hz₂_span
      obtain ⟨z₁, _, hz₁⟩ := hz₂_span
      exact hz₁ ▸ z₁.2
    exact hy_eq ▸ g₁.add_mem hz₂_g₁ hd₂_mem.2

/-- **Membership problem for compact Lie algebras** (variant using `P_{X₂}`, general subset
form `X₁ ⊆ X₂`). -/
theorem lieSpan_eq_lieSpan_of_subset_iff_right {X₁ X₂ : Set k} (hX : X₁ ⊆ X₂) :
    LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k X₂ ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k X₂ ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₂ '' X₁)) =
          Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₂ '' X₂)) := by
  set g₁ := LieSubalgebra.lieSpan ℝ k X₁
  set g₂ := LieSubalgebra.lieSpan ℝ k X₂
  constructor
  · intro hg
    have hP : centralizerProj k X₂ = centralizerProj k X₁ := by
      rw [← centralizerProj_lieSpan]; change centralizerProj k (g₂ : Set k) = _
      rw [← hg, centralizerProj_lieSpan]
    rw [hP]
    exact (lieSpan_eq_lieSpan_of_subset_iff hX).mp hg
  · rintro ⟨hcomm, hdim⟩
    have hle : g₁ ≤ g₂ := LieSubalgebra.lieSpan_mono hX
    have hsplit := derivedSeries_and_center_of_adCommutant_eq X₁ X₂ hX hcomm
    have hspan_eq := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono hX)) hdim
    have hP₂_X₁ : ∀ x ∈ X₁, centralizerProj k X₂ x ∈ g₁ := fun x hx ↦ by
      obtain ⟨z₁, hz₁, d₁, hd₁, hzd₁⟩ :=
        TauCeti.exists_mem_center_add_mem_derivedSeries ℝ g₁ ⟨x, LieSubalgebra.subset_lieSpan hx⟩
      have hz₁_c : (z₁ : k) ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X₂ := by
        obtain ⟨z₂, hz₂, hzeq⟩ := hsplit.2 ⟨z₁, hz₁, rfl⟩
        simp only [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] at hzeq
        rw [← centralizer_lieSpan, mem_centralizer_iff]
        exact ⟨LieSubalgebra.mem_top _, fun w hw ↦ by
          rw [← hzeq, ← lie_skew]
          exact neg_eq_zero.mpr (congrArg Subtype.val
            ((LieModule.mem_maxTrivSubmodule ℝ g₂ g₂ z₂).mp hz₂ ⟨w, hw⟩))⟩
      have hker₁ : (LieAlgebra.derivedSeries ℝ g₁ 1).toSubmodule.map g₁.incl.toLinearMap ≤
          LinearMap.ker (centralizerProj k X₂) :=
        (map_derivedSeries_one_le_iff g₁ _).mpr fun a ha b hb ↦
          bracket_mem_ker_centralizerProj_of_mem_lieSpan X₂ (hle ha) (hle hb)
      have hd₁_ker : centralizerProj k X₂ (d₁ : k) = 0 :=
        LinearMap.mem_ker.mp (hker₁ ⟨d₁, hd₁, rfl⟩)
      have hx_eq : x = (z₁ : k) + (d₁ : k) := (congrArg Subtype.val hzd₁).symm
      rw [hx_eq, map_add, centralizerProj_of_mem k X₂ hz₁_c, hd₁_ker, add_zero]
      exact z₁.2
    have hZ₂_le : (LieAlgebra.center ℝ g₂).toSubmodule.map g₂.incl.toLinearMap ≤
        g₁.toSubmodule := by
      rw [map_center_lieSpan_eq_span_centralizerProj X₂, ← hspan_eq, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩; exact hP₂_X₁ x hx
    have hD₂_le : (LieAlgebra.derivedSeries ℝ g₂ 1).toSubmodule.map g₂.incl.toLinearMap ≤
        g₁.toSubmodule :=
      (map_derivedSeries_one_le_iff g₂ _).mpr fun a ha b hb ↦ by
        obtain ⟨ua, hua, ub, hub, heq⟩ := hsplit.1 a ha b hb; exact heq ▸ g₁.lie_mem hua hub
    refine le_antisymm hle fun y hy ↦ ?_
    obtain ⟨z₂, hz₂, d₂, hd₂, hzd₂⟩ :=
      TauCeti.exists_mem_center_add_mem_derivedSeries ℝ g₂ ⟨y, hy⟩
    have hy_eq : y = (z₂ : k) + (d₂ : k) := (congrArg Subtype.val hzd₂).symm
    exact hy_eq ▸ g₁.add_mem (hZ₂_le ⟨z₂, hz₂, rfl⟩) (hD₂_le ⟨d₂, hd₂, rfl⟩)

/-- **Membership problem for compact Lie algebras** (`P_{X₁}` variant). -/
theorem lieSpan_eq_lieSpan_union_iff (X₁ Y : Set k) :
    LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k (X₁ ∪ Y) ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (X₁ ∪ Y) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' X₁)) =
          Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' (X₁ ∪ Y))) :=
  lieSpan_eq_lieSpan_of_subset_iff Set.subset_union_left

/-- **Membership problem for compact Lie algebras** (`P_{X₂}` variant). -/
theorem lieSpan_eq_lieSpan_union_iff_right (X₁ Y : Set k) :
    LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k (X₁ ∪ Y) ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (X₁ ∪ Y) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k (X₁ ∪ Y) '' X₁)) =
          Module.finrank ℝ (Submodule.span ℝ (centralizerProj k (X₁ ∪ Y) '' (X₁ ∪ Y))) :=
  lieSpan_eq_lieSpan_of_subset_iff_right Set.subset_union_left

/-- **Algebraic membership problem** for a compact real Lie algebra `k` (using `P_{X_1}`):
`\langle X_1 \rangle = \langle X_1 \cup Y \rangle` iff adjoint commutants and
`\dim \mathrm{Span}(P_{X_1}(\cdot))` agree on `X_1` and `X_1 \cup Y`. -/
theorem membership_problem_algebra (X₁ Y : Set k) :
    LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k (X₁ ∪ Y) ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (X₁ ∪ Y) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' X₁)) =
          Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' (X₁ ∪ Y))) :=
  lieSpan_eq_lieSpan_union_iff X₁ Y

omit [LieAlgebra.IsCompact k] in
private lemma subset_lieSpan_iff_lieSpan_eq_union (X₁ Y : Set k) :
    Y ⊆ (LieSubalgebra.lieSpan ℝ k X₁ : Set k) ↔
      LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k (X₁ ∪ Y) :=
  ⟨fun hY ↦ le_antisymm (LieSubalgebra.lieSpan_mono Set.subset_union_left)
      (LieSubalgebra.lieSpan_le.mpr (Set.union_subset LieSubalgebra.subset_lieSpan hY)),
    fun heq _ hy ↦ heq ▸ LieSubalgebra.subset_lieSpan (Or.inr hy)⟩

/-- Subset form of the algebraic membership problem (`Y \subseteq \langle X_1 \rangle`). -/
theorem subset_lieSpan_iff_membership (X₁ Y : Set k) :
    Y ⊆ (LieSubalgebra.lieSpan ℝ k X₁ : Set k) ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (X₁ ∪ Y) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' X₁)) =
          Module.finrank ℝ (Submodule.span ℝ (centralizerProj k X₁ '' (X₁ ∪ Y))) :=
  (subset_lieSpan_iff_lieSpan_eq_union X₁ Y).trans (membership_problem_algebra X₁ Y)

/-- Alternative algebraic membership criterion with `P_{X_1}` replaced by `P_{X_1 \cup Y}`. -/
theorem membership_problem_algebra_right (X₁ Y : Set k) :
    LieSubalgebra.lieSpan ℝ k X₁ = LieSubalgebra.lieSpan ℝ k (X₁ ∪ Y) ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (X₁ ∪ Y) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k (X₁ ∪ Y) '' X₁)) =
          Module.finrank ℝ
            (Submodule.span ℝ (centralizerProj k (X₁ ∪ Y) '' (X₁ ∪ Y))) :=
  lieSpan_eq_lieSpan_union_iff_right X₁ Y

/-- Subset form of the alternative algebraic membership criterion using `P_{X_1 \cup Y}`. -/
theorem subset_lieSpan_iff_membership_right (X₁ Y : Set k) :
    Y ⊆ (LieSubalgebra.lieSpan ℝ k X₁ : Set k) ↔
      LieAlgebra.adCommutant ℝ k X₁ = LieAlgebra.adCommutant ℝ k (X₁ ∪ Y) ∧
        Module.finrank ℝ (Submodule.span ℝ (centralizerProj k (X₁ ∪ Y) '' X₁)) =
          Module.finrank ℝ
            (Submodule.span ℝ (centralizerProj k (X₁ ∪ Y) '' (X₁ ∪ Y))) :=
  (subset_lieSpan_iff_lieSpan_eq_union X₁ Y).trans (membership_problem_algebra_right X₁ Y)

end UniversalityAndMembership

/-! ### Sharpness and Joint Non-Vacuity Witnesses on `u (Fin 2)` -/

section NonVacuityWitness

open LieAlgebra.Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In `u (Fin 2)`, `{diagI, offDiagReal}` has full adjoint commutant yet fails the central
projector dimension test (`0 ≠ 1`) and does not generate `u (Fin 2)`. -/
theorem u_fin_two_universality_sharp_adCommutant :
    let X : Set (u (Fin 2)) :=
      {⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩, ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩}
    LieAlgebra.adCommutant ℝ (u (Fin 2)) X =
        LieAlgebra.adCommutant ℝ (u (Fin 2)) (Set.univ : Set (u (Fin 2))) ∧
      Module.finrank ℝ (Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' X)) = 0 ∧
      LieSubalgebra.lieSpan ℝ (u (Fin 2)) X ≠ ⊤ := by
  intro X
  let x : u (Fin 2) := ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
  let y : u (Fin 2) := ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩
  have hcomm : LieAlgebra.adCommutant ℝ (u (Fin 2)) X =
      LieAlgebra.adCommutant ℝ (u (Fin 2)) (Set.univ : Set (u (Fin 2))) := by
    refine le_antisymm (fun T hT ↦ ?_) (LieAlgebra.adCommutant_antitone (Set.subset_univ X))
    rw [LieAlgebra.mem_adCommutant_iff_commute] at hT ⊢
    suffices ∀ A : u (Fin 2), Commute T (LieAlgebra.ad ℝ (u (Fin 2)) A) from fun A _ ↦ this A
    intro A
    have hgen : A ∈ LieSubalgebra.lieSpan ℝ (u (Fin 2)) ({centralUnit (Fin 2)} ∪ X) := by
      rw [show ({centralUnit (Fin 2)} ∪ X : Set (u (Fin 2))) = {centralUnit (Fin 2), x, y} by
        ext; simp [X, x, y]; tauto, lieSpan_centralUnit_diagI_offDiagReal_eq_top_u]
      exact LieSubalgebra.mem_top A
    induction hgen using LieSubalgebra.lieSpan_induction with
    | mem w hw =>
      rcases hw with rfl | hw
      · have had0 : LieAlgebra.ad ℝ (u (Fin 2)) (centralUnit (Fin 2)) = 0 := by
          ext v; rw [LieAlgebra.ad_apply, ← lie_skew,
            (LieModule.mem_maxTrivSubmodule ℝ (u (Fin 2)) (u (Fin 2)) _).mp
              centralUnit_mem_center v, neg_zero, LinearMap.zero_apply]
        simp [had0]
      · exact hT w hw
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact ha.add_right hb
    | smul _ _ _ ha => rw [map_smul]; exact ha.smul_right _
    | lie _ _ _ _ ha hb =>
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      exact (ha.mul_right hb).sub_right (hb.mul_right ha)
  have hder (z : u (Fin 2))
      (hz : z = (1 / 4 : ℝ) • ⁅y, ⁅x, y⁆⁆ ∨ z = (1 / 4 : ℝ) • ⁅⁅x, y⁆, x⁆) :
      z ∈ LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1 := by
    rcases hz with rfl | rfl <;> exact (LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1).smul_mem _
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  have hx_der : x ∈ LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1 := hder x (Or.inl (by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [x, y, SetLike.val_smul, LieSubalgebra.coe_bracket,
        LieRing.of_associative_ring_bracket, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, diagI_apply, offDiagReal_apply,
        Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> norm_num))
  have hy_der : y ∈ LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1 := hder y (Or.inr (by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [x, y, SetLike.val_smul, LieSubalgebra.coe_bracket,
        LieRing.of_associative_ring_bracket, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, diagI_apply, offDiagReal_apply,
        Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> norm_num))
  have hspan0 : Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' X) = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ by
      rw [← LinearMap.mem_ker, ker_centralizerProj_univ]
      rcases hw with rfl | rfl <;> assumption
  have hdim0 : Module.finrank ℝ
      (Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' X)) = 0 := by
    rw [hspan0, finrank_bot]
  have hne : LieSubalgebra.lieSpan ℝ (u (Fin 2)) X ≠ ⊤ := fun htop ↦ by
    have h := (lieSpan_eq_top_iff_adCommutant_eq_and_finrank_centralizerProj X).mp htop
    rw [hdim0, finrank_center_u_fin_two] at h; exact absurd h.2 (by decide)
  exact ⟨hcomm, hdim0, hne⟩

/-- In `u (Fin 2)`, `{centralUnit (Fin 2)}` passes the central dimension test (`1 = 1`) yet fails
the adjoint commutant test and does not generate `u (Fin 2)`. -/
theorem u_fin_two_universality_sharp_center :
    let X : Set (u (Fin 2)) := {centralUnit (Fin 2)}
    Module.finrank ℝ (Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' X)) =
        Module.finrank ℝ (LieAlgebra.center ℝ (u (Fin 2))) ∧
      LieAlgebra.adCommutant ℝ (u (Fin 2)) X ≠
        LieAlgebra.adCommutant ℝ (u (Fin 2)) (Set.univ : Set (u (Fin 2))) ∧
      LieSubalgebra.lieSpan ℝ (u (Fin 2)) X ≠ ⊤ := by
  intro X
  have hPz : centralizerProj (u (Fin 2)) Set.univ (centralUnit (Fin 2)) =
      centralUnit (Fin 2) := by
    rw [centralizerProj_eq_self_iff, LieAlgebra.centralizer_top_univ]
    exact centralUnit_mem_center
  have hdim : Module.finrank ℝ
      (Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' X)) =
      Module.finrank ℝ (LieAlgebra.center ℝ (u (Fin 2))) := by
    dsimp [X]; rw [Set.image_singleton, hPz,
      finrank_span_singleton (centralUnit_ne_zero (N := Fin 2)), finrank_center_u_fin_two]
  have hne : LieSubalgebra.lieSpan ℝ (u (Fin 2)) X ≠ ⊤ := fun htop ↦ by
    have hx : (⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩ : u (Fin 2)) ∈
        LieSubalgebra.lieSpan ℝ (u (Fin 2)) X := htop ▸ LieSubalgebra.mem_top _
    have hle : LieSubalgebra.lieSpan ℝ (u (Fin 2)) X ≤
        (LieAlgebra.center ℝ (u (Fin 2))).toLieSubalgebra :=
      LieSubalgebra.lieSpan_le.mpr (by simpa [X] using centralUnit_mem_center)
    have hcomm := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℝ (u (Fin 2))
      (u (Fin 2)) _).mp (hle hx) ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩)
    change ⁅offDiagReal, diagI⁆ = 0 at hcomm
    rw [← lie_skew, neg_eq_zero] at hcomm; exact bracket_diagI_offDiagReal_ne_zero hcomm
  exact ⟨hdim, fun h ↦ hne
    ((lieSpan_eq_top_iff_adCommutant_eq_and_finrank_centralizerProj X).mpr ⟨h, hdim⟩),
    hne⟩

private lemma iterated_bracket_diagI_and_offDiagReal :
    let x : u (Fin 2) := ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
    let y : u (Fin 2) := ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩
    x = (1 / 4 : ℝ) • ⁅y, ⁅x, y⁆⁆ ∧ y = (1 / 4 : ℝ) • ⁅⁅x, y⁆, x⁆ := by
  constructor <;> (
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [SetLike.val_smul, LieSubalgebra.coe_bracket,
        LieRing.of_associative_ring_bracket, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, diagI_apply, offDiagReal_apply,
        Complex.real_smul, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> norm_num)

private lemma centralizerProj_eq_zero_of_eq_smul_bracket {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [LieAlgebra.IsCompact k] (X : Set k) {w a b : k} (r : ℝ) (hw : w = r • ⁅a, b⁆)
    (ha : ∀ c ∈ LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X, ⁅c, a⁆ = 0) :
    centralizerProj k X w = 0 := by
  rw [centralizerProj_eq_zero_iff]
  refine ⟨hw ▸ (LieAlgebra.derivedSeries ℝ k 1).smul_mem r
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)), ?_⟩
  rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
  intro c hc; rw [LieSubalgebra.mem_toSubmodule] at hc
  rw [hw, map_smul, smul_eq_mul, ← LieModule.traceForm_apply_lie_apply ℝ k k c a b, ha c hc,
    map_zero, LinearMap.zero_apply, mul_zero]

/-- Joint non-vacuity witness on `u (Fin 2)` for both universality and membership:
`{centralUnit (Fin 2), diagI, offDiagReal}` generates `u (Fin 2)`, `{diagI, offDiagReal}` fails
the center-dimension test, `[diagI, offDiagReal]` lies outside `\mathrm{Span}(X_1)` yet passes
membership into `\langle X_1 \rangle`, and `centralUnit (Fin 2)` fails membership via `P_{X_1}`. -/
theorem u_fin_two_universality_and_membership_witness :
    let z : u (Fin 2) := centralUnit (Fin 2)
    let x : u (Fin 2) := ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
    let y : u (Fin 2) := ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩
    let X₁ : Set (u (Fin 2)) := {x, y}
    let Xuniv : Set (u (Fin 2)) := {z, x, y}
    (LieAlgebra.adCommutant ℝ (u (Fin 2)) Xuniv =
        LieAlgebra.adCommutant ℝ (u (Fin 2)) (Set.univ : Set (u (Fin 2))) ∧
      Module.finrank ℝ
        (Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' Xuniv)) =
        Module.finrank ℝ (LieAlgebra.center ℝ (u (Fin 2))) ∧
      LieSubalgebra.lieSpan ℝ (u (Fin 2)) Xuniv = ⊤) ∧
    (LieAlgebra.adCommutant ℝ (u (Fin 2)) X₁ =
        LieAlgebra.adCommutant ℝ (u (Fin 2)) (Set.univ : Set (u (Fin 2))) ∧
      Module.finrank ℝ
        (Submodule.span ℝ (centralizerProj (u (Fin 2)) Set.univ '' X₁)) = 0 ∧
      LieSubalgebra.lieSpan ℝ (u (Fin 2)) X₁ ≠ ⊤) ∧
    (⁅x, y⁆ ∉ Submodule.span ℝ X₁ ∧
      LieAlgebra.adCommutant ℝ (u (Fin 2)) X₁ =
        LieAlgebra.adCommutant ℝ (u (Fin 2)) (X₁ ∪ {⁅x, y⁆}) ∧
      Module.finrank ℝ (Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' X₁)) =
        Module.finrank ℝ
          (Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' (X₁ ∪ {⁅x, y⁆}))) ∧
      {⁅x, y⁆} ⊆ (LieSubalgebra.lieSpan ℝ (u (Fin 2)) X₁ : Set (u (Fin 2)))) ∧
    (LieAlgebra.adCommutant ℝ (u (Fin 2)) X₁ = LieAlgebra.adCommutant ℝ (u (Fin 2)) (X₁ ∪ {z}) ∧
      Module.finrank ℝ (Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' X₁)) = 0 ∧
      Module.finrank ℝ
        (Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' (X₁ ∪ {z}))) = 1 ∧
      ¬ ({z} ⊆ (LieSubalgebra.lieSpan ℝ (u (Fin 2)) X₁ : Set (u (Fin 2))))) := by
  intro z x y X₁ Xuniv
  have hgen_univ : LieSubalgebra.lieSpan ℝ (u (Fin 2)) Xuniv = ⊤ :=
    lieSpan_centralUnit_diagI_offDiagReal_eq_top_u
  have huniv := (universality_problem_algebra Xuniv).mp hgen_univ
  have hsharp := u_fin_two_universality_sharp_adCommutant
  have hnot_span : ⁅x, y⁆ ∉ Submodule.span ℝ X₁ := by
    intro hmem
    have hmem' : ⁅x, y⁆ ∈ Submodule.span ℝ {x, y} := hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem'
    have h01 := congrArg (fun M : u (Fin 2) ↦ ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im) hab
    dsimp only [x, y] at h01
    simp [Complex.real_smul, bracket_diagI_offDiagReal_apply_zero_one] at h01
  have hmem_br : {⁅x, y⁆} ⊆ (LieSubalgebra.lieSpan ℝ (u (Fin 2)) X₁ : Set (u (Fin 2))) :=
    Set.singleton_subset_iff.mpr ((LieSubalgebra.lieSpan ℝ (u (Fin 2)) X₁).lie_mem
      (LieSubalgebra.subset_lieSpan (Or.inl rfl)) (LieSubalgebra.subset_lieSpan (Or.inr rfl)))
  have hmem_conds := (subset_lieSpan_iff_membership X₁ {⁅x, y⁆}).mp hmem_br
  have hunion_eq : X₁ ∪ {z} = Xuniv := by ext w; simp [X₁, Xuniv]
  have hcomm_out : LieAlgebra.adCommutant ℝ (u (Fin 2)) X₁ =
      LieAlgebra.adCommutant ℝ (u (Fin 2)) (X₁ ∪ {z}) := by rw [hunion_eq, hsharp.1, huniv.1]
  obtain ⟨hx_br, hy_br⟩ := iterated_bracket_diagI_and_offDiagReal
  have hPx0 : centralizerProj (u (Fin 2)) X₁ x = 0 :=
    centralizerProj_eq_zero_of_eq_smul_bracket X₁ (1 / 4) hx_br fun c hc ↦
      (mem_centralizer_iff _ _).mp hc |>.2 y (Or.inr rfl)
  have hPy0 : centralizerProj (u (Fin 2)) X₁ y = 0 :=
    centralizerProj_eq_zero_of_eq_smul_bracket X₁ (1 / 4) hy_br fun c hc ↦
      (mem_centralizer_iff _ _).mp
        ((centralizer_lieSpan (⊤ : LieSubalgebra ℝ (u (Fin 2))) X₁).symm ▸ hc) |>.2
          _ (hmem_br rfl)
  have hPz : centralizerProj (u (Fin 2)) X₁ z = z :=
    centralizerProj_of_mem (u (Fin 2)) X₁
      (LieAlgebra.center_le_centralizer X₁ centralUnit_mem_center)
  have hspan_X₁ : Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' X₁) = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨_, hw, h⟩ ↦ h ▸ hw.elim (· ▸ hPx0) (· ▸ hPy0)
  have hdim_X₁ : Module.finrank ℝ
      (Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' X₁)) = 0 := by
    rw [hspan_X₁, finrank_bot]
  have hspan_union : Submodule.span ℝ
      (centralizerProj (u (Fin 2)) X₁ '' (X₁ ∪ {z})) = Submodule.span ℝ {z} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, (rfl | rfl) | rfl, rfl⟩
      · simp [hPx0]
      · simp [hPy0]
      · simp [hPz]
    · rintro _ rfl; exact Submodule.subset_span ⟨z, Or.inr rfl, hPz⟩
  have hdim_union : Module.finrank ℝ
      (Submodule.span ℝ (centralizerProj (u (Fin 2)) X₁ '' (X₁ ∪ {z}))) = 1 := by
    rw [hspan_union, finrank_span_singleton (centralUnit_ne_zero (N := Fin 2))]
  have hz_not_mem : ¬ ({z} ⊆ (LieSubalgebra.lieSpan ℝ (u (Fin 2)) X₁ : Set (u (Fin 2)))) := by
    intro hsub; have hcontra := (subset_lieSpan_iff_membership X₁ {z}).mp hsub
    rw [hdim_X₁, hdim_union] at hcontra; exact absurd hcontra.2 (by decide)
  exact ⟨⟨huniv.1, huniv.2, hgen_univ⟩, hsharp, ⟨hnot_span, hmem_conds.1, hmem_conds.2, hmem_br⟩,
    ⟨hcomm_out, hdim_X₁, hdim_union, hz_not_mem⟩⟩

end NonVacuityWitness

end Papers.arxiv_2110_04210
