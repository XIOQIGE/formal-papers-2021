module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01647.Generators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Olver Determining System and Master Symmetry Integration

General third-order Olver determining system on open rectangular jet domains `I × ℝ² × U` for the
unified PDE residual `u_t + f(u) u_z + λ(t) u_{zzz} + ε(t) u_{xxz} = 0`, together with the
integrated functional form `exists_integrated_of_isScalarPde3SymmetryOn_masterQzkPde` and the
complete Lie point symmetry characterization and Ovsiannikov classifying ODE for `genQzkPde f`
(Sections 3 and 4 of `arXiv:2107.01647v1`).

## Main declarations

- `fieldDom`, `timeDom`, `masterQzkPde`, `prolong3Action_masterQzkPde`: rectangular base domains
  and unified third-order scalar jet residual interpolating `genQzkPde` and `timeVarQzkPde`.
- `exists_integrated_of_isScalarPde3SymmetryOn_masterQzkPde`: complete spatial/field integration of
  the third-order Olver determining system on `timeDom I ∩ fieldDom U`.
- `eq_caseA_of_isScalarPde3SymmetryOn_const`, `eq_caseA_of_isScalarPde3SymmetryOn_const_univ`,
  `eq_affineGen_of_isScalarPde3SymmetryOn_nonconst`,
  `eq_affineGen_of_isScalarPde3SymmetryOn_nonconst_univ`: complete Lie point symmetry
  characterization and Ovsiannikov classifying ODE for `genQzkPde f`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sv.17}`, lines 205–213),
  Section 3 (lines 273–280), Section 4 Proposition 1 and Table 3 (lines 410–707), and Section 5
  Proposition 2 (lines 712–736).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2107_01647

open Manifold
open ContinuousLinearMap (fst snd proj)
open scoped ContDiff

/-! ### 1. Rectangular jet-space domains and master PDE residual -/

/-- Rectangular base domain `{q ∈ ℝ³ × ℝ | q.2 ∈ U}` restricting the dependent variable `u`. -/
def fieldDom (U : Set ℝ) : Set ((Fin 3 → ℝ) × ℝ) := {q | q.2 ∈ U}
theorem fieldDom_def (U : Set ℝ) : fieldDom U = {q | q.2 ∈ U} := by rfl
@[simp] theorem mem_fieldDom_iff {U : Set ℝ} {q : (Fin 3 → ℝ) × ℝ} : q ∈ fieldDom U ↔ q.2 ∈ U := by
  rfl
@[simp] theorem fieldDom_univ : fieldDom Set.univ = Set.univ := by ext q; simp

/-- Rectangular base domain `{q ∈ ℝ³ × ℝ | q.1 0 ∈ I}` restricting the time coordinate `t`. -/
def timeDom (I : Set ℝ) : Set ((Fin 3 → ℝ) × ℝ) := {q | q.1 0 ∈ I}
theorem timeDom_def (I : Set ℝ) : timeDom I = {q | q.1 0 ∈ I} := by rfl
@[simp] theorem mem_timeDom_iff {I : Set ℝ} {q : (Fin 3 → ℝ) × ℝ} : q ∈ timeDom I ↔ q.1 0 ∈ I := by
  rfl
@[simp] theorem timeDom_univ : timeDom Set.univ = Set.univ := by ext q; simp

/-- Master `(2+1)` qZK 3-jet residual `u_t + f(u) u_z + λ(t) u_{zzz} + ε(t) u_{xxz}` unifying
`genQzkPde` (`λ = ε = 1`) and `timeVarQzkPde (fun _ ↦ 1)` (`f = id`). -/
def masterQzkPde (f lam eps : ℝ → ℝ) (q : ScalarJet3 3) : ℝ :=
  q.2.2.1 0 + f q.2.1 * q.2.2.1 2 + lam (q.1 0) * q.2.2.2.2 2 2 2 + eps (q.1 0) * q.2.2.2.2 1 1 2

theorem masterQzkPde_def (f lam eps : ℝ → ℝ) (q : ScalarJet3 3) :
    masterQzkPde f lam eps q =
      q.2.2.1 0 + f q.2.1 * q.2.2.1 2 +
        lam (q.1 0) * q.2.2.2.2 2 2 2 + eps (q.1 0) * q.2.2.2.2 1 1 2 := by rfl

@[simp] theorem masterQzkPde_apply (f lam eps : ℝ → ℝ) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    masterQzkPde f lam eps (w, u, u₁, u₂, u₃) =
      u₁ 0 + f u * u₁ 2 + lam (w 0) * u₃ 2 2 2 + eps (w 0) * u₃ 1 1 2 := by rfl

theorem masterQzkPde_ones (f : ℝ → ℝ) :
    masterQzkPde f (fun _ ↦ 1) (fun _ ↦ 1) = genQzkPde f := by funext ⟨_, _, _, _, _⟩; simp

theorem masterQzkPde_id (lam eps : ℝ → ℝ) :
    masterQzkPde id lam eps = timeVarQzkPde (fun _ ↦ 1) lam eps := by funext ⟨_, _, _, _, _⟩; simp

private noncomputable abbrev mJ3W0 : ScalarJet3 3 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp (fst ℝ (Fin 3 → ℝ) _)
private noncomputable abbrev mJ3U : ScalarJet3 3 →L[ℝ] ℝ :=
  (fst ℝ ℝ _).comp (snd ℝ (Fin 3 → ℝ) _)
private noncomputable abbrev mJ3U1 (i : Fin 3) : ScalarJet3 3 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    ((fst ℝ (Fin 3 → ℝ) _).comp ((snd ℝ ℝ _).comp (snd ℝ (Fin 3 → ℝ) _)))
private noncomputable abbrev mJ3U3 (i j k : Fin 3) : ScalarJet3 3 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
    ((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) j).comp
      ((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → Fin 3 → ℝ) i).comp
        (((snd ℝ (Fin 3 → Fin 3 → ℝ) _).comp
          ((snd ℝ (Fin 3 → ℝ) _).comp (snd ℝ ℝ _))).comp (snd ℝ (Fin 3 → ℝ) _))))

/-- Explicit third-prolongation action of any point vector field `X` on `masterQzkPde`. -/
theorem prolong3Action_masterQzkPde {f lam eps : ℝ → ℝ} (X : ScalarPdeVectorField 3)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ f u) (hlam : DifferentiableAt ℝ lam (w 0))
    (heps : DifferentiableAt ℝ eps (w 0)) :
    X.prolong3Action (masterQzkPde f lam eps) (w, u, u₁, u₂, u₃) =
      X.prolong1 w u u₁ 0 +
        (deriv f u * X.eta w u * u₁ 2 + f u * X.prolong1 w u u₁ 2) +
        (deriv lam (w 0) * X.xi w u 0 * u₃ 2 2 2 + lam (w 0) * X.prolong3 w u u₁ u₂ u₃ 2 2 2) +
        (deriv eps (w 0) * X.xi w u 0 * u₃ 1 1 2 + eps (w 0) * X.prolong3 w u u₁ u₂ u₃ 1 1 2) := by
  let q : ScalarJet3 3 := (w, u, u₁, u₂, u₃)
  have hfc : HasFDerivAt (fun r : ScalarJet3 3 ↦ f (mJ3U r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f u)).comp mJ3U) q :=
    hf.hasDerivAt.hasFDerivAt.comp q mJ3U.hasFDerivAt
  have hlc : HasFDerivAt (fun r : ScalarJet3 3 ↦ lam (mJ3W0 r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv lam (w 0))).comp mJ3W0) q :=
    hlam.hasDerivAt.hasFDerivAt.comp q mJ3W0.hasFDerivAt
  have hec : HasFDerivAt (fun r : ScalarJet3 3 ↦ eps (mJ3W0 r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv eps (w 0))).comp mJ3W0) q :=
    heps.hasDerivAt.hasFDerivAt.comp q mJ3W0.hasFDerivAt
  have hall := ((((mJ3U1 0).hasFDerivAt.fun_add (hfc.fun_mul (mJ3U1 2).hasFDerivAt)).fun_add
      (hlc.fun_mul (mJ3U3 2 2 2).hasFDerivAt)).fun_add (hec.fun_mul (mJ3U3 1 1 2).hasFDerivAt))
  have heq : masterQzkPde f lam eps = fun r : ScalarJet3 3 ↦
      mJ3U1 0 r + f (mJ3U r) * mJ3U1 2 r + lam (mJ3W0 r) * mJ3U3 2 2 2 r +
        eps (mJ3W0 r) * mJ3U3 1 1 2 r := by funext ⟨_, _, _, _, _⟩; simp
  rw [ScalarPdeVectorField.prolong3Action_def, heq]
  change (fderiv ℝ _ q) _ = _
  rw [hall.fderiv]; simp [q]; ring

/-! ### 2. General Olver determining equations on open `I × ℝ² × U` -/

private noncomputable abbrev j1Base : ScalarJet1 3 →L[ℝ] (Fin 3 → ℝ) × ℝ :=
  (fst ℝ (Fin 3 → ℝ) _).prod ((fst ℝ ℝ _).comp (snd ℝ (Fin 3 → ℝ) _))
private noncomputable abbrev j1U1 (a : Fin 3) : ScalarJet1 3 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp ((snd ℝ ℝ _).comp (snd ℝ (Fin 3 → ℝ) _))
private noncomputable abbrev j2ToJ1 : ScalarJet2 3 →L[ℝ] ScalarJet1 3 :=
  (fst ℝ (Fin 3 → ℝ) _).prod (((fst ℝ ℝ _).comp (snd ℝ (Fin 3 → ℝ) _)).prod
    (((fst ℝ (Fin 3 → ℝ) _).comp (snd ℝ ℝ _)).comp (snd ℝ (Fin 3 → ℝ) _)))
private noncomputable abbrev j2U2 (a b : Fin 3) : ScalarJet2 3 →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).comp
    ((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) a).comp
      (((snd ℝ (Fin 3 → ℝ) _).comp (snd ℝ ℝ _)).comp (snd ℝ (Fin 3 → ℝ) _)))

private lemma pdeTotalDeriv2_base (i : Fin 3) {G : (Fin 3 → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv2 i (fun r : ScalarJet1 3 ↦ G (r.1, r.2.1)) w u u₁ u₂ =
      pdeTotalDeriv1 i G w u u₁ := by
  have hc : HasFDerivAt (fun r : ScalarJet1 3 ↦ G (j1Base r))
      ((fderiv ℝ G (w, u)).comp j1Base) (w, u, u₁) :=
    (hG.differentiable (by simp) (w, u)).hasFDerivAt.comp (w, u, u₁) j1Base.hasFDerivAt
  rw [pdeTotalDeriv2_def, pdeTotalDeriv1_def]
  change (fderiv ℝ (fun r : ScalarJet1 3 ↦ G (j1Base r)) (w, u, u₁)) _ = _; rw [hc.fderiv]; rfl

private lemma pdeTotalDeriv2_mul (i : Fin 3) {B₁ B₂ : ScalarJet1 3 → ℝ}
    {w : Fin 3 → ℝ} {u : ℝ} {u₁ : Fin 3 → ℝ} {u₂ : Fin 3 → Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ B₁ (w, u, u₁)) (h₂ : DifferentiableAt ℝ B₂ (w, u, u₁)) :
    pdeTotalDeriv2 i (fun r ↦ B₁ r * B₂ r) w u u₁ u₂ =
      B₁ (w, u, u₁) * pdeTotalDeriv2 i B₂ w u u₁ u₂ +
        B₂ (w, u, u₁) * pdeTotalDeriv2 i B₁ w u u₁ u₂ := by
  rw [pdeTotalDeriv2_def, fderiv_fun_mul h₁ h₂]; simp [pdeTotalDeriv2_def]

private lemma pdeTotalDeriv2_u1 (i a : Fin 3) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv2 i (fun r : ScalarJet1 3 ↦ r.2.2 a) w u u₁ u₂ = u₂ i a := by
  rw [pdeTotalDeriv2_def]; change (fderiv ℝ (fun r ↦ j1U1 a r) (w, u, u₁)) _ = _
  rw [(j1U1 a).hasFDerivAt.fderiv]; rfl

private lemma pdeTotalDeriv3_j1 (i : Fin 3) {B : ScalarJet1 3 → ℝ} (hB : ContDiff ℝ ∞ B)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv3 i (fun q : ScalarJet2 3 ↦ B (q.1, q.2.1, q.2.2.1)) w u u₁ u₂ u₃ =
      pdeTotalDeriv2 i B w u u₁ u₂ := by
  have hc : HasFDerivAt (fun q : ScalarJet2 3 ↦ B (j2ToJ1 q))
      ((fderiv ℝ B (w, u, u₁)).comp j2ToJ1) (w, u, u₁, u₂) :=
    (hB.differentiable (by simp) (w, u, u₁)).hasFDerivAt.comp (w, u, u₁, u₂) j2ToJ1.hasFDerivAt
  rw [pdeTotalDeriv3_def, pdeTotalDeriv2_def]
  change (fderiv ℝ (fun q : ScalarJet2 3 ↦ B (j2ToJ1 q)) (w, u, u₁, u₂)) _ = _; rw [hc.fderiv]; rfl

private lemma pdeTotalDeriv2_D1_expand (j k : Fin 3) {A : (Fin 3 → ℝ) × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k A r.1 r.2.1 r.2.2) w u u₁ u₂ =
      (indepPartial j (fun s ↦ indepPartial k A s.1 s.2) w u +
        u₁ j * indepPartial k (fun s ↦ depPartial A s.1 s.2) w u) +
      (u₁ k * indepPartial j (fun s ↦ depPartial A s.1 s.2) w u +
        (u₁ k * u₁ j) * depPartial (fun s ↦ depPartial A s.1 s.2) w u) +
      u₂ j k * depPartial A w u := by
  have hAk := contDiff_indepPartial k hA; have hAu := contDiff_depPartial hA
  have d1 : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ indepPartial k A r.1 r.2.1) (w, u, u₁) :=
    (hAk.comp j1Base.contDiff).differentiable (by simp) _
  have d2a : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ r.2.2 k) (w, u, u₁) :=
    (j1U1 k).differentiableAt
  have d2b : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ depPartial A r.1 r.2.1) (w, u, u₁) :=
    (hAu.comp j1Base.contDiff).differentiable (by simp) _
  have hD1 : (fun r : ScalarJet1 3 ↦ pdeTotalDeriv1 k A r.1 r.2.1 r.2.2) =
      fun r ↦ indepPartial k A r.1 r.2.1 + r.2.2 k * depPartial A r.1 r.2.1 :=
    funext fun r ↦ pdeTotalDeriv1_eq_coord k (hA.differentiable (by simp) _)
  rw [hD1, pdeTotalDeriv2_add j d1 (d2a.fun_mul d2b),
    pdeTotalDeriv2_base j hAk, pdeTotalDeriv2_mul j d2a d2b,
    pdeTotalDeriv2_u1 j k, pdeTotalDeriv2_base j hAu,
    pdeTotalDeriv1_eq_coord j (hAk.differentiable (by simp) _),
    pdeTotalDeriv1_eq_coord j (hAu.differentiable (by simp) _),
    ← indepPartial_depPartial_comm k ((hA.of_le (by simp)).contDiffAt)]
  ring

private lemma pdeTotalDeriv3_u2 (i j k : Fin 3) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv3 i (fun q : ScalarJet2 3 ↦ q.2.2.2 j k) w u u₁ u₂ u₃ = u₃ i j k := by
  rw [pdeTotalDeriv3_def]; change (fderiv ℝ (fun q ↦ j2U2 j k q) (w, u, u₁, u₂)) _ = _
  rw [(j2U2 j k).hasFDerivAt.fderiv]; rfl

private lemma pdeTotalDeriv3_D2_D1_expand (i j k : Fin 3) {A : (Fin 3 → ℝ) × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
        (fun r ↦ pdeTotalDeriv1 k A r.1 r.2.1 r.2.2) q.1 q.2.1 q.2.2.1 q.2.2.2) w u u₁ u₂ u₃ =
      pdeTotalDeriv1 i (fun s ↦ indepPartial j (fun r ↦ indepPartial k A r.1 r.2) s.1 s.2)
          w u u₁ +
        u₁ j * pdeTotalDeriv1 i (fun s ↦ indepPartial k (fun r ↦ depPartial A r.1 r.2) s.1 s.2)
          w u u₁ +
        u₁ k * pdeTotalDeriv1 i (fun s ↦ indepPartial j (fun r ↦ depPartial A r.1 r.2) s.1 s.2)
          w u u₁ +
        u₁ k * u₁ j * pdeTotalDeriv1 i (fun s ↦ depPartial (fun r ↦ depPartial A r.1 r.2) s.1 s.2)
          w u u₁ +
        (u₂ j k * pdeTotalDeriv1 i (fun s ↦ depPartial A s.1 s.2) w u u₁ +
          u₂ i k * pdeTotalDeriv1 j (fun s ↦ depPartial A s.1 s.2) w u u₁ +
          u₂ i j * pdeTotalDeriv1 k (fun s ↦ depPartial A s.1 s.2) w u u₁) +
        u₃ i j k * depPartial A w u := by
  let Au : (Fin 3 → ℝ) × ℝ → ℝ := fun s ↦ depPartial A s.1 s.2
  have hAu : ContDiff ℝ ∞ Au := contDiff_depPartial hA
  have hAjk := contDiff_indepPartial j (contDiff_indepPartial k hA)
  have hAku := contDiff_indepPartial k hAu; have hAju := contDiff_indepPartial j hAu
  have hAuu := contDiff_depPartial hAu
  have hb : ∀ {G : (Fin 3 → ℝ) × ℝ → ℝ}, ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ (fun r : ScalarJet1 3 ↦ G (r.1, r.2.1)) := fun hG ↦ hG.comp j1Base.contDiff
  have hu1 : ∀ a : Fin 3, ContDiff ℝ ∞ (fun r : ScalarJet1 3 ↦ r.2.2 a) := fun a ↦ (j1U1 a).contDiff
  let B1a : ScalarJet1 3 → ℝ := fun r ↦
    indepPartial j (fun s ↦ indepPartial k A s.1 s.2) r.1 r.2.1 +
      r.2.2 j * indepPartial k Au r.1 r.2.1
  let B1b : ScalarJet1 3 → ℝ := fun r ↦
    r.2.2 k * indepPartial j Au r.1 r.2.1 + (r.2.2 k * r.2.2 j) * depPartial Au r.1 r.2.1
  let B1 : ScalarJet1 3 → ℝ := fun r ↦ B1a r + B1b r
  have hB1a : ContDiff ℝ ∞ B1a := (hb hAjk).add ((hu1 j).mul (hb hAku))
  have hB1b : ContDiff ℝ ∞ B1b := ((hu1 k).mul (hb hAju)).add (((hu1 k).mul (hu1 j)).mul (hb hAuu))
  have hB1 : ContDiff ℝ ∞ B1 := hB1a.add hB1b
  have hD2 : (fun q : ScalarJet2 3 ↦ pdeTotalDeriv2 j
      (fun r ↦ pdeTotalDeriv1 k A r.1 r.2.1 r.2.2) q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ B1 (q.1, q.2.1, q.2.2.1) + q.2.2.2 j k * Au (q.1, q.2.1) :=
    funext fun q ↦ pdeTotalDeriv2_D1_expand j k hA q.1 q.2.1 q.2.2.1 q.2.2.2
  have d_u2 : DifferentiableAt ℝ (fun q : ScalarJet2 3 ↦ q.2.2.2 j k) (w, u, u₁, u₂) :=
    (j2U2 j k).differentiableAt
  have d_Au : DifferentiableAt ℝ (fun q : ScalarJet2 3 ↦ Au (q.1, q.2.1)) (w, u, u₁, u₂) :=
    ((hb hAu).comp j2ToJ1.contDiff).differentiable (by simp) _
  have d_B1 : DifferentiableAt ℝ (fun q : ScalarJet2 3 ↦ B1 (q.1, q.2.1, q.2.2.1)) (w, u, u₁, u₂) :=
    (hB1.comp j2ToJ1.contDiff).differentiable (by simp) _
  have hm : pdeTotalDeriv3 i (fun q : ScalarJet2 3 ↦ q.2.2.2 j k * Au (q.1, q.2.1))
      w u u₁ u₂ u₃ = u₂ j k * pdeTotalDeriv1 i Au w u u₁ + u₃ i j k * Au (w, u) := by
    rw [pdeTotalDeriv3_def, fderiv_fun_mul d_u2 d_Au]
    simp only [add_apply, smul_apply, smul_eq_mul, ← pdeTotalDeriv3_def,
      pdeTotalDeriv3_j1 i (hb hAu), pdeTotalDeriv2_base i hAu, pdeTotalDeriv3_u2]
    ring
  have d_Ajk : DifferentiableAt ℝ
      (fun r : ScalarJet1 3 ↦ indepPartial j (fun s ↦ indepPartial k A s.1 s.2) r.1 r.2.1)
      (w, u, u₁) := (hb hAjk).differentiable (by simp) _
  have d_Aku : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ indepPartial k Au r.1 r.2.1)
      (w, u, u₁) := (hb hAku).differentiable (by simp) _
  have d_Aju : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ indepPartial j Au r.1 r.2.1)
      (w, u, u₁) := (hb hAju).differentiable (by simp) _
  have d_Auu : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ depPartial Au r.1 r.2.1)
      (w, u, u₁) := (hb hAuu).differentiable (by simp) _
  have d_uj : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ r.2.2 j) (w, u, u₁) :=
    (j1U1 j).differentiableAt
  have d_uk : DifferentiableAt ℝ (fun r : ScalarJet1 3 ↦ r.2.2 k) (w, u, u₁) :=
    (j1U1 k).differentiableAt
  rw [hD2, pdeTotalDeriv3_add i d_B1 (d_u2.fun_mul d_Au),
    pdeTotalDeriv3_j1 i hB1, hm,
    pdeTotalDeriv2_add i (hB1a.differentiable (by simp) _) (hB1b.differentiable (by simp) _)]
  dsimp only [B1a, B1b]
  rw [pdeTotalDeriv2_add i d_Ajk (d_uj.fun_mul d_Aku),
    pdeTotalDeriv2_add i (d_uk.fun_mul d_Aju) ((d_uk.fun_mul d_uj).fun_mul d_Auu),
    pdeTotalDeriv2_base i hAjk,
    pdeTotalDeriv2_mul i d_uj d_Aku,
    pdeTotalDeriv2_mul i d_uk d_Aju,
    pdeTotalDeriv2_mul i (d_uk.fun_mul d_uj) d_Auu,
    pdeTotalDeriv2_mul i d_uk d_uj,
    pdeTotalDeriv2_u1 i j, pdeTotalDeriv2_u1 i k, pdeTotalDeriv2_base i hAku,
    pdeTotalDeriv2_base i hAju, pdeTotalDeriv2_base i hAuu,
    pdeTotalDeriv1_eq_coord j (hAu.differentiable (by simp) _),
    pdeTotalDeriv1_eq_coord k (hAu.differentiable (by simp) _)]
  simp only [Au]; ring

private lemma prolong3_sub_zero_u3 {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (E₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    X.prolong3 w u u₁ u₂ E₃ i j k - X.prolong3 w u u₁ u₂ 0 i j k =
      E₃ i j k * (depPartial (fun s ↦ X.eta s.1 s.2) w u -
          ∑ m : Fin 3, u₁ m * depPartial (fun s ↦ X.xi s.1 s.2 m) w u) -
        ∑ m : Fin 3,
          (E₃ i j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) w u u₁ +
           E₃ i m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) w u u₁ +
           E₃ m j k * pdeTotalDeriv1 i (fun s ↦ X.xi s.1 s.2 m) w u u₁) := by
  have heta := congrArg₂ (· - ·)
    (pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u u₁ u₂ E₃)
    (pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u u₁ u₂ 0)
  have hsum : (∑ m : Fin 3, u₁ m * pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
      (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
        q.1 q.2.1 q.2.2.1 q.2.2.2) w u u₁ u₂ E₃) -
      (∑ m : Fin 3, u₁ m * pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
        (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2) w u u₁ u₂ 0) =
      E₃ i j k * ∑ m : Fin 3, u₁ m * depPartial (fun s ↦ X.xi s.1 s.2 m) w u := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pdeTotalDeriv3_D2_D1_expand i j k (hX.contDiff_xi_coord m) w u u₁ u₂ E₃,
      pdeTotalDeriv3_D2_D1_expand i j k (hX.contDiff_xi_coord m) w u u₁ u₂ 0]; simp; ring
  rw [hX.prolong3_eq_totalDeriv w u u₁ u₂ E₃ i j k, hX.prolong3_eq_totalDeriv w u u₁ u₂ 0 i j k]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, Finset.sum_add_distrib]
    at heta ⊢
  linarith

private lemma isSymmJet3_zero : IsSymmJet3 (0 : Fin 3 → Fin 3 → ℝ) 0 :=
  isSymmJet3_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

private def sym3 (a b c : Fin 3) (i j k : Fin 3) : ℝ :=
  if (i = a ∧ j = b ∧ k = c) ∨ (i = a ∧ j = c ∧ k = b) ∨
     (i = b ∧ j = a ∧ k = c) ∨ (i = b ∧ j = c ∧ k = a) ∨
     (i = c ∧ j = a ∧ k = b) ∨ (i = c ∧ j = b ∧ k = a) then 1 else 0

private lemma isSymmJet3_zero_sym3 (a b c : Fin 3) : IsSymmJet3 0 (sym3 a b c) :=
  isSymmJet3_iff.mpr ⟨fun _ _ ↦ rfl, fun i j k ↦ ⟨by
    simp only [sym3]; refine if_congr ?_ rfl rfl; tauto, by
    simp only [sym3]; refine if_congr ?_ rfl rfl; tauto⟩⟩

private def sym2 (a b : Fin 3) (i j : Fin 3) : ℝ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

private lemma isSymmJet3_sym2_zero (a b : Fin 3) : IsSymmJet3 (sym2 a b) 0 :=
  isSymmJet3_iff.mpr ⟨fun i j ↦ by simp only [sym2]; refine if_congr ?_ rfl rfl; tauto,
    fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

private lemma lin_zero_coeffs {A B : ℝ} (h : ∀ s : ℝ, A + s * B = 0) : A = 0 ∧ B = 0 := by
  have h0 := h 0; have h1 := h 1; exact ⟨by linarith, by linarith⟩

private lemma exists_ne_of_isOpen {U : Set ℝ} (hUo : IsOpen U) {u₀ : ℝ} (hu₀ : u₀ ∈ U) :
    ∃ u₁ ∈ U, u₁ ≠ u₀ := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hUo u₀ hu₀
  refine ⟨u₀ + ε / 2, hb ?_, by linarith⟩
  simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith

private lemma deriv_indep_line (i : Fin 3) {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (w : Fin 3 → ℝ) (u s : ℝ) :
    deriv (fun τ : ℝ ↦ F (w + τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ), u)) s =
      indepPartial i F (w + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) u := by
  let q : (Fin 3 → ℝ) × ℝ := (w + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ), u)
  have hl : HasDerivAt (fun τ : ℝ ↦ (w + τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ), u))
      (Pi.single i (1 : ℝ), 0) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ w + τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
        (Pi.single i (1 : ℝ)) s := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).const_add w
    exact h1.prodMk (hasDerivAt_const s u)
  have hf := (hF.differentiable (by simp) q).hasFDerivAt
  rw [indepPartial_eq_fderiv i (hF.differentiable (by simp) q)]
  simpa [Function.comp_def, q] using (hf.comp_hasDerivAt s hl).deriv

private lemma deriv_dep_line {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (w : Fin 3 → ℝ) (u : ℝ) : deriv (fun τ : ℝ ↦ F (w, τ)) u = depPartial F w u := by
  have hl : HasDerivAt (fun τ : ℝ ↦ (w, τ)) (0, (1 : ℝ)) u :=
    (hasDerivAt_const u w).prodMk (hasDerivAt_id u)
  have hf := (hF.differentiable (by simp) (w, u)).hasFDerivAt
  rw [depPartial_eq_fderiv (hF.differentiable (by simp) (w, u))]
  simpa [Function.comp_def] using (hf.comp_hasDerivAt u hl).deriv

private lemma indepPartial_eq_zero_const (i : Fin 3) {F : (Fin 3 → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (w : Fin 3 → ℝ) (u : ℝ)
    (h0 : ∀ s : ℝ, indepPartial i F (w + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) u = 0) (s : ℝ) :
    F (w + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ), u) = F (w, u) := by
  have hg : Differentiable ℝ (fun τ : ℝ ↦ F (w + τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ), u)) :=
    fun τ ↦ (hF.differentiable (by simp) _).comp τ
      ((((differentiableAt_id).smul_const _).const_add w).prodMk (differentiableAt_const u))
  simpa using is_const_of_deriv_eq_zero hg (fun τ ↦ by rw [deriv_indep_line i hF w u τ, h0 τ]) s 0

private lemma indepPartial_eq_zero_const_on {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (x z u : ℝ)
    (h0 : ∀ t ∈ I, indepPartial 0 F (mkCoord t x z) u = 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : F (mkCoord t₁ x z, u) = F (mkCoord t₂ x z, u) := by
  have heq : ∀ τ : ℝ, mkCoord τ x z = mkCoord 0 x z + τ • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) :=
    fun τ ↦ by ext i; fin_cases i <;> simp
  have heq' : (fun τ : ℝ ↦ F (mkCoord τ x z, u)) =
      fun τ ↦ F (mkCoord 0 x z + τ • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ), u) :=
    funext fun τ ↦ by rw [heq τ]
  have hd : Differentiable ℝ (fun τ : ℝ ↦ F (mkCoord τ x z, u)) := by
    rw [heq']; exact fun τ ↦ (hF.differentiable (by simp) _).comp τ
      ((((differentiableAt_id).smul_const _).const_add _).prodMk (differentiableAt_const u))
  refine hIo.is_const_of_deriv_eq_zero hIc hd.differentiableOn (fun τ hτ ↦ ?_) ht₁ ht₂
  change deriv (fun s : ℝ ↦ F (mkCoord s x z, u)) τ = 0
  rw [heq', deriv_indep_line 0 hF _ u τ, ← heq τ, h0 τ hτ]

private lemma depPartial_eq_zero_const_on {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (w : Fin 3 → ℝ)
    (h0 : ∀ u ∈ U, depPartial F w u = 0) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    F (w, u₁) = F (w, u₂) := by
  have hd : Differentiable ℝ (fun τ : ℝ ↦ F (w, τ)) := fun τ ↦
    (hF.differentiable (by simp) _).comp τ ((differentiableAt_const w).prodMk differentiableAt_id)
  exact hUo.is_const_of_deriv_eq_zero hUc hd.differentiableOn
    (fun τ hτ ↦ by simp [deriv_dep_line hF w τ, h0 τ hτ]) hu₁ hu₂

private lemma indepPartial_congr_rect {I U : Set ℝ} (hIo : IsOpen I) (hUo : IsOpen U)
    {F G : (Fin 3 → ℝ) × ℝ → ℝ} (h : ∀ w u, w 0 ∈ I → u ∈ U → F (w, u) = G (w, u))
    (i : Fin 3) {w : Fin 3 → ℝ} {u : ℝ} (hw : w 0 ∈ I) (hu : u ∈ U) :
    indepPartial i F w u = indepPartial i G w u :=
  indepPartial_congr_nhds i (Filter.eventuallyEq_of_mem
    (((hIo.preimage ((continuous_apply (0 : Fin 3)).comp continuous_fst)).inter
      (hUo.preimage continuous_snd)).mem_nhds ⟨hw, hu⟩) fun q hq ↦ h q.1 q.2 hq.1 hq.2)

private lemma depPartial_congr_rect {I U : Set ℝ} (hIo : IsOpen I) (hUo : IsOpen U)
    {F G : (Fin 3 → ℝ) × ℝ → ℝ} (h : ∀ w u, w 0 ∈ I → u ∈ U → F (w, u) = G (w, u))
    {w : Fin 3 → ℝ} {u : ℝ} (hw : w 0 ∈ I) (hu : u ∈ U) :
    depPartial F w u = depPartial G w u :=
  depPartial_congr_nhds (Filter.eventuallyEq_of_mem
    (((hIo.preimage ((continuous_apply (0 : Fin 3)).comp continuous_fst)).inter
      (hUo.preimage continuous_snd)).mem_nhds ⟨hw, hu⟩) fun q hq ↦ h q.1 q.2 hq.1 hq.2)

private lemma indepPartial_eq_zero_on_open {I U : Set ℝ} (hIo : IsOpen I) (hUo : IsOpen U)
    {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : ∀ w u, w 0 ∈ I → u ∈ U → F (w, u) = 0)
    (i : Fin 3) {w : Fin 3 → ℝ} {u : ℝ} (hw : w 0 ∈ I) (hu : u ∈ U) :
    indepPartial i F w u = 0 := by
  rw [indepPartial_congr_rect hIo hUo (G := 0) hF i hw hu, indepPartial_zero]

private lemma depPartial_eq_zero_on_open {I U : Set ℝ} (hIo : IsOpen I) (hUo : IsOpen U)
    {F : (Fin 3 → ℝ) × ℝ → ℝ} (hF : ∀ w u, w 0 ∈ I → u ∈ U → F (w, u) = 0)
    {w : Fin 3 → ℝ} {u : ℝ} (hw : w 0 ∈ I) (hu : u ∈ U) : depPartial F w u = 0 := by
  rw [depPartial_congr_rect hIo hUo (G := 0) hF hw hu, depPartial_zero]

private lemma deriv_lin_comb_at_zero {g h : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (a c : ℝ) :
    deriv (fun τ : ℝ ↦ g (a + τ) * c + h (a + τ)) 0 = deriv g a * c + deriv h a := by
  have hl : HasDerivAt (fun τ : ℝ ↦ a + τ) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have h1 := ((hg a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (add_zero a).symm).mul_const c
  have h2 := (hh a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (add_zero a).symm
  simpa using (h1.fun_add h2).deriv

private lemma contDiff_mkCoord_t : ContDiff ℝ ∞ (fun t : ℝ ↦ mkCoord t 0 0) :=
  contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, mkCoord_zero]; exact contDiff_fun_id
    · simp only [Fin.mk_one, Fin.isValue, mkCoord_one]; exact contDiff_const
    · simp only [Fin.reduceFinMk, mkCoord_two]; exact contDiff_const

private lemma affine_of_deriv_const {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ)
    (h : ∀ s : ℝ, deriv g s = c) (s : ℝ) : g s = c * s + g 0 := by
  have hd : Differentiable ℝ (fun τ : ℝ ↦ g τ - c * τ) := hg.sub (differentiable_id.const_mul c)
  have hc := is_const_of_deriv_eq_zero hd (fun τ ↦ by
    have hd' : HasDerivAt (fun x : ℝ ↦ g x - c * x) (deriv g τ - c * 1) τ :=
      (hg τ).hasDerivAt.fun_sub ((hasDerivAt_id' τ).const_mul c)
    rw [hd'.deriv, h τ]; ring) s 0
  simp only [mul_zero, sub_zero] at hc; linarith

private lemma D2_D1_of_dep_zero {I U : Set ℝ} (hIo : IsOpen I) (hUo : IsOpen U) (j k : Fin 3)
    {A : (Fin 3 → ℝ) × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hAu : ∀ w u, w 0 ∈ I → u ∈ U → depPartial A w u = 0)
    {w : Fin 3 → ℝ} {u : ℝ} (hw : w 0 ∈ I) (hu : u ∈ U) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k A r.1 r.2.1 r.2.2) w u u₁ u₂ =
      indepPartial j (fun s ↦ indepPartial k A s.1 s.2) w u := by
  rw [pdeTotalDeriv2_D1_expand j k hA, hAu w u hw hu,
    indepPartial_eq_zero_on_open hIo hUo (F := fun s ↦ depPartial A s.1 s.2) hAu k hw hu,
    indepPartial_eq_zero_on_open hIo hUo (F := fun s ↦ depPartial A s.1 s.2) hAu j hw hu,
    depPartial_eq_zero_on_open hIo hUo (F := fun s ↦ depPartial A s.1 s.2) hAu hw hu]; ring

private lemma D3_D2_D1_of_dep_zero {I U : Set ℝ} (hIo : IsOpen I) (hUo : IsOpen U)
    (i j k : Fin 3) {A : (Fin 3 → ℝ) × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hAu : ∀ w u, w 0 ∈ I → u ∈ U → depPartial A w u = 0)
    {w : Fin 3 → ℝ} {u : ℝ} (hw : w 0 ∈ I) (hu : u ∈ U) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
        (fun r ↦ pdeTotalDeriv1 k A r.1 r.2.1 r.2.2) q.1 q.2.1 q.2.2.1 q.2.2.2) w u u₁ u₂ u₃ =
      indepPartial i (fun s ↦ indepPartial j (fun r ↦ indepPartial k A r.1 r.2) s.1 s.2) w u := by
  have hD1z : ∀ a {G : (Fin 3 → ℝ) × ℝ → ℝ}, ContDiff ℝ ∞ G →
      (∀ w' u', w' 0 ∈ I → u' ∈ U → G (w', u') = 0) → pdeTotalDeriv1 a G w u u₁ = 0 :=
    fun a _ hG h0 ↦ by
      rw [pdeTotalDeriv1_eq_coord a (hG.differentiable (by simp) _),
        indepPartial_eq_zero_on_open hIo hUo h0 a hw hu,
        depPartial_eq_zero_on_open hIo hUo h0 hw hu, mul_zero, add_zero]
  have hAjk_u : depPartial (fun s ↦ indepPartial j (fun r ↦ indepPartial k A r.1 r.2) s.1 s.2)
      w u = 0 := by
    rw [← indepPartial_depPartial_comm j
      (((contDiff_indepPartial k hA).of_le (by simp)).contDiffAt)]
    exact indepPartial_eq_zero_on_open hIo hUo (fun w' u' hw' hu' ↦ by
      rw [← indepPartial_depPartial_comm k ((hA.of_le (by simp)).contDiffAt)]
      exact indepPartial_eq_zero_on_open hIo hUo hAu k hw' hu') j hw hu
  rw [pdeTotalDeriv3_D2_D1_expand i j k hA, hAu w u hw hu,
    pdeTotalDeriv1_eq_coord i
      ((contDiff_indepPartial j (contDiff_indepPartial k hA)).differentiable (by simp) _), hAjk_u,
    hD1z i (contDiff_indepPartial k (contDiff_depPartial hA))
      (fun w' u' hw' hu' ↦ indepPartial_eq_zero_on_open hIo hUo hAu k hw' hu'),
    hD1z i (contDiff_indepPartial j (contDiff_depPartial hA))
      (fun w' u' hw' hu' ↦ indepPartial_eq_zero_on_open hIo hUo hAu j hw' hu'),
    hD1z i (contDiff_depPartial (contDiff_depPartial hA))
      (fun w' u' hw' hu' ↦ depPartial_eq_zero_on_open hIo hUo hAu hw' hu'),
    hD1z i (contDiff_depPartial hA) hAu, hD1z j (contDiff_depPartial hA) hAu,
    hD1z k (contDiff_depPartial hA) hAu]; ring

private structure MasterDetEqs (f lam eps : ℝ → ℝ) (I U : Set ℝ)
    (X : ScalarPdeVectorField 3) : Prop where
  xi0_x : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 1 (fun s ↦ X.xi s.1 s.2 0) w u = 0
  xi0_z : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 2 (fun s ↦ X.xi s.1 s.2 0) w u = 0
  xi0_u : ∀ w u, w 0 ∈ I → u ∈ U → depPartial (fun s ↦ X.xi s.1 s.2 0) w u = 0
  xi1_t : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 0 (fun s ↦ X.xi s.1 s.2 1) w u = 0
  xi1_z : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 2 (fun s ↦ X.xi s.1 s.2 1) w u = 0
  xi1_u : ∀ w u, w 0 ∈ I → u ∈ U → depPartial (fun s ↦ X.xi s.1 s.2 1) w u = 0
  xi1_xx : ∀ w u, w 0 ∈ I → u ∈ U →
    indepPartial 1 (fun s ↦ indepPartial 1 (fun r ↦ X.xi r.1 r.2 1) s.1 s.2) w u = 0
  xi2_x : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 1 (fun s ↦ X.xi s.1 s.2 2) w u = 0
  xi2_u : ∀ w u, w 0 ∈ I → u ∈ U → depPartial (fun s ↦ X.xi s.1 s.2 2) w u = 0
  xi2_zz : ∀ w u, w 0 ∈ I → u ∈ U →
    indepPartial 2 (fun s ↦ indepPartial 2 (fun r ↦ X.xi r.1 r.2 2) s.1 s.2) w u = 0
  disp_lam : ∀ w u, w 0 ∈ I → u ∈ U → deriv lam (w 0) * X.xi w u 0 + lam (w 0) *
    (indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u -
      3 * indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) = 0
  disp_eps : ∀ w u, w 0 ∈ I → u ∈ U → deriv eps (w 0) * X.xi w u 0 + eps (w 0) *
    (indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u -
      2 * indepPartial 1 (fun s ↦ X.xi s.1 s.2 1) w u -
      indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) = 0
  eta_ux : ∀ w u, w 0 ∈ I → u ∈ U →
    indepPartial 1 (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u = 0
  eta_uz : ∀ w u, w 0 ∈ I → u ∈ U →
    indepPartial 2 (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u = 0
  eta_uu : ∀ w u, w 0 ∈ I → u ∈ U →
    depPartial (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u = 0
  drift : ∀ w u, w 0 ∈ I → u ∈ U → deriv f u * X.eta w u + f u *
    (indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u -
      indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) -
    indepPartial 0 (fun s ↦ X.xi s.1 s.2 2) w u = 0
  pde_eta : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 0 (fun s ↦ X.eta s.1 s.2) w u +
    f u * indepPartial 2 (fun s ↦ X.eta s.1 s.2) w u +
    lam (w 0) * indepPartial 2 (fun s ↦ indepPartial 2
      (fun r ↦ indepPartial 2 (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u +
    eps (w 0) * indepPartial 1 (fun s ↦ indepPartial 1
      (fun r ↦ indepPartial 2 (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u = 0

private lemma masterDetEqs_of_symmetry {f lam eps : ℝ → ℝ} {I U : Set ℝ}
    (hIo : IsOpen I) (hUo : IsOpen U) (hf : ∀ u ∈ U, DifferentiableAt ℝ f u)
    (hlam : ∀ t ∈ I, DifferentiableAt ℝ lam t) (heps : ∀ t ∈ I, DifferentiableAt ℝ eps t)
    (hlam_ne : ∀ t ∈ I, lam t ≠ 0) (heps_ne : ∀ t ∈ I, eps t ≠ 0)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (timeDom I ∩ fieldDom U) X (masterQzkPde f lam eps)) :
    MasterDetEqs f lam eps I U X := by
  have hjet := (isScalarPde3SymmetryOn_iff_symmJet3 _ X _).mp hsym
  have hact : ∀ w u u₁ u₂ u₃, w 0 ∈ I → u ∈ U → IsSymmJet3 u₂ u₃ →
      u₁ 0 + f u * u₁ 2 + lam (w 0) * u₃ 2 2 2 + eps (w 0) * u₃ 1 1 2 = 0 →
      X.prolong1 w u u₁ 0 + (deriv f u * X.eta w u * u₁ 2 + f u * X.prolong1 w u u₁ 2) +
        (deriv lam (w 0) * X.xi w u 0 * u₃ 2 2 2 + lam (w 0) * X.prolong3 w u u₁ u₂ u₃ 2 2 2) +
        (deriv eps (w 0) * X.xi w u 0 * u₃ 1 1 2 + eps (w 0) * X.prolong3 w u u₁ u₂ u₃ 1 1 2) =
        0 := fun w u u₁ u₂ u₃ hw hu hsm hM ↦ by
    have h := hjet w u u₁ u₂ u₃ ⟨hw, hu⟩ hsm (by simpa [masterQzkPde_apply] using hM)
    rwa [prolong3Action_masterQzkPde X w u u₁ u₂ u₃ (hf u hu) (hlam (w 0) hw)
      (heps (w 0) hw)] at h
  have hdiff3 : ∀ w u u₁ E₃, w 0 ∈ I → u ∈ U → IsSymmJet3 0 E₃ →
      u₁ 0 + f u * u₁ 2 = 0 → E₃ 2 2 2 = 0 → E₃ 1 1 2 = 0 →
      lam (w 0) * (X.prolong3 w u u₁ 0 E₃ 2 2 2 - X.prolong3 w u u₁ 0 0 2 2 2) +
        eps (w 0) * (X.prolong3 w u u₁ 0 E₃ 1 1 2 - X.prolong3 w u u₁ 0 0 1 1 2) = 0 := by
    intro w u u₁ E₃ hw hu hsm h1 h222 h112
    have hE := hact w u u₁ 0 E₃ hw hu hsm (by simp [h222, h112, h1])
    have h0 := hact w u u₁ 0 0 hw hu isSymmJet3_zero (by simp [h1])
    simp only [h222, h112, Pi.zero_apply, mul_zero, zero_add] at hE h0; linarith
  have hD1 : ∀ i m w u u₁, pdeTotalDeriv1 i (fun s ↦ X.xi s.1 s.2 m) w u u₁ =
      indepPartial i (fun s ↦ X.xi s.1 s.2 m) w u +
        u₁ i * depPartial (fun s ↦ X.xi s.1 s.2 m) w u := fun i m w u u₁ ↦
    pdeTotalDeriv1_eq_coord i ((hX.contDiff_xi_coord m).differentiable (by simp) (w, u))
  have hxi0_zu : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 2 (fun s ↦ X.xi s.1 s.2 0) w u = 0 ∧
      depPartial (fun s ↦ X.xi s.1 s.2 0) w u = 0 := fun w u hw hu ↦ lin_zero_coeffs fun s ↦ by
    have h := hdiff3 w u (mkCoord (-f u * s) 0 s) (sym3 0 2 2) hw hu (isSymmJet3_zero_sym3 0 2 2)
      (by simp) (by simp [sym3]) (by simp [sym3])
    rw [prolong3_sub_zero_u3 hX, prolong3_sub_zero_u3 hX] at h
    simp only [Fin.sum_univ_three, sym3, Fin.isValue, hD1, mkCoord_zero, mkCoord_one,
      mkCoord_two] at h
    norm_num at h; linarith [h.resolve_left (hlam_ne (w 0) hw)]
  have hxi0_x : ∀ w u, w 0 ∈ I → u ∈ U → indepPartial 1 (fun s ↦ X.xi s.1 s.2 0) w u = 0 := by
    intro w u hw hu
    have h := hdiff3 w u 0 (sym3 0 1 2) hw hu (isSymmJet3_zero_sym3 0 1 2)
      (by simp) (by simp [sym3]) (by simp [sym3])
    rw [prolong3_sub_zero_u3 hX, prolong3_sub_zero_u3 hX] at h
    simp only [Fin.sum_univ_three, sym3, Fin.isValue, hD1, Pi.zero_apply] at h
    norm_num at h; exact h.resolve_left (heps_ne (w 0) hw)
  have hxi1_zu : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 2 (fun s ↦ X.xi s.1 s.2 1) w u = 0 ∧
      depPartial (fun s ↦ X.xi s.1 s.2 1) w u = 0 := fun w u hw hu ↦ lin_zero_coeffs fun s ↦ by
    have h := hdiff3 w u (mkCoord (-f u * s) 0 s) (sym3 1 1 1) hw hu (isSymmJet3_zero_sym3 1 1 1)
      (by simp) (by simp [sym3]) (by simp [sym3])
    rw [prolong3_sub_zero_u3 hX, prolong3_sub_zero_u3 hX] at h
    simp only [Fin.sum_univ_three, sym3, Fin.isValue, hD1, mkCoord_zero, mkCoord_one,
      mkCoord_two] at h
    norm_num at h; linarith [h.resolve_left (heps_ne (w 0) hw)]
  have hxi2_xu : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 1 (fun s ↦ X.xi s.1 s.2 2) w u = 0 ∧
      depPartial (fun s ↦ X.xi s.1 s.2 2) w u = 0 := fun w u hw hu ↦ lin_zero_coeffs fun s ↦ by
    have h := hdiff3 w u (mkCoord 0 s 0) (sym3 1 2 2) hw hu (isSymmJet3_zero_sym3 1 2 2)
      (by simp) (by simp [sym3]) (by simp [sym3])
    rw [prolong3_sub_zero_u3 hX, prolong3_sub_zero_u3 hX] at h
    simp only [Fin.sum_univ_three, sym3, Fin.isValue, hD1, mkCoord_zero, mkCoord_one,
      mkCoord_two, (hxi1_zu w u hw hu).1, (hxi1_zu w u hw hu).2] at h
    norm_num at h; linarith [h.resolve_left (heps_ne (w 0) hw)]
  have hxim_u : ∀ m w u, w 0 ∈ I → u ∈ U → depPartial (fun s ↦ X.xi s.1 s.2 m) w u = 0 := by
    intro m w u hw hu; fin_cases m
    · exact (hxi0_zu w u hw hu).2
    · exact (hxi1_zu w u hw hu).2
    · exact (hxi2_xu w u hw hu).2
  have hp1_0 : ∀ w u u₁, w 0 ∈ I → u ∈ U → X.prolong1 w u u₁ 0 =
      indepPartial 0 (fun s ↦ X.eta s.1 s.2) w u +
        u₁ 0 * depPartial (fun s ↦ X.eta s.1 s.2) w u -
        (u₁ 0 * indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u +
         u₁ 1 * indepPartial 0 (fun s ↦ X.xi s.1 s.2 1) w u +
         u₁ 2 * indepPartial 0 (fun s ↦ X.xi s.1 s.2 2) w u) := fun w u u₁ hw hu ↦ by
    rw [ScalarPdeVectorField.prolong1_eq_coord X 0 u₁ (hX.contDiff_eta.differentiable (by simp) _)
      fun m ↦ (hX.contDiff_xi_coord m).differentiable (by simp) _, Fin.sum_univ_three]
    simp only [Fin.isValue, hxim_u 0 w u hw hu, hxim_u 1 w u hw hu, hxim_u 2 w u hw hu,
      mul_zero, add_zero]
  have hp1_2 : ∀ w u u₁, w 0 ∈ I → u ∈ U → X.prolong1 w u u₁ 2 =
      indepPartial 2 (fun s ↦ X.eta s.1 s.2) w u +
        u₁ 2 * (depPartial (fun s ↦ X.eta s.1 s.2) w u -
          indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) := fun w u u₁ hw hu ↦ by
    rw [ScalarPdeVectorField.prolong1_eq_coord X 2 u₁ (hX.contDiff_eta.differentiable (by simp) _)
      fun m ↦ (hX.contDiff_xi_coord m).differentiable (by simp) _, Fin.sum_univ_three]
    simp only [Fin.isValue, (hxi0_zu w u hw hu).1, (hxi1_zu w u hw hu).1, hxim_u 0 w u hw hu,
      hxim_u 1 w u hw hu, hxim_u 2 w u hw hu, mul_zero, add_zero, zero_add]; ring
  have hp3_u10 : ∀ w u c₀ i j k, w 0 ∈ I → u ∈ U → i ≠ 0 → j ≠ 0 → k ≠ 0 →
      X.prolong3 w u (mkCoord c₀ 0 0) 0 0 i j k = X.prolong3 w u 0 0 0 i j k := by
    intro w u c₀ i j k hw hu hi hj hk
    have hu1 : ∀ a : Fin 3, a ≠ 0 → mkCoord c₀ 0 0 a = 0 := fun a ha ↦ by fin_cases a <;> simp_all
    have h0k : ∀ w' u', w' 0 ∈ I → u' ∈ U → indepPartial k (fun p ↦ X.xi p.1 p.2 0) w' u' = 0 :=
      fun w' u' hw' hu' ↦ by
        fin_cases k
        · exact (hk rfl).elim
        · exact hxi0_x w' u' hw' hu'
        · exact (hxi0_zu w' u' hw' hu').1
    have h0_ijk : indepPartial i (fun s ↦ indepPartial j
        (fun r ↦ indepPartial k (fun p ↦ X.xi p.1 p.2 0) r.1 r.2) s.1 s.2) w u = 0 :=
      indepPartial_eq_zero_on_open hIo hUo
        (fun w' u' hw' hu' ↦ indepPartial_eq_zero_on_open hIo hUo h0k j hw' hu') i hw hu
    rw [hX.prolong3_eq_totalDeriv w u (mkCoord c₀ 0 0) 0 0 i j k,
      hX.prolong3_eq_totalDeriv w u 0 0 0 i j k]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, Fin.sum_univ_three,
      mkCoord_zero, mkCoord_one, mkCoord_two,
      D3_D2_D1_of_dep_zero hIo hUo i j k (hX.contDiff_xi_coord 0) (hxim_u 0) hw hu, h0_ijk,
      mul_zero, add_zero]
    rw [pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u (mkCoord c₀ 0 0) 0 0,
      pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u 0 0 0]
    simp only [Pi.zero_apply, zero_mul, add_zero, hu1 j hj, hu1 k hk,
      pdeTotalDeriv1_eq_coord i
        ((contDiff_indepPartial j (contDiff_indepPartial k hX.contDiff_eta)).differentiable
          (by simp) _), hu1 i hi]
  have hdisp : ∀ w u, w 0 ∈ I → u ∈ U →
      (deriv lam (w 0) * X.xi w u 0 + lam (w 0) *
        (indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u -
          3 * indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) = 0) ∧
      (deriv eps (w 0) * X.xi w u 0 + eps (w 0) *
        (indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u -
          2 * indepPartial 1 (fun s ↦ X.xi s.1 s.2 1) w u -
          indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) = 0) := fun w u hw hu ↦ by
    have h0 := hact w u 0 0 0 hw hu isSymmJet3_zero (by simp)
    rw [hp1_0 w u 0 hw hu, hp1_2 w u 0 hw hu] at h0
    simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero] at h0
    refine ⟨?_, ?_⟩
    · let u₁ := mkCoord (-lam (w 0)) 0 0
      have hE := hact w u u₁ 0 (sym3 2 2 2) hw hu (isSymmJet3_zero_sym3 2 2 2) (by simp [u₁, sym3])
      have hd1 := congrArg (lam (w 0) * ·) (prolong3_sub_zero_u3 hX w u u₁ 0 (sym3 2 2 2) 2 2 2)
      have hd2 := congrArg (eps (w 0) * ·) (prolong3_sub_zero_u3 hX w u u₁ 0 (sym3 2 2 2) 1 1 2)
      rw [hp3_u10 w u _ 2 2 2 hw hu (by decide) (by decide) (by decide), mul_sub] at hd1
      rw [hp3_u10 w u _ 1 1 2 hw hu (by decide) (by decide) (by decide), mul_sub] at hd2
      rw [hp1_0 w u u₁ hw hu, hp1_2 w u u₁ hw hu] at hE
      simp only [Fin.sum_univ_three, sym3, Fin.isValue, hD1, u₁, mkCoord_zero, mkCoord_one,
        mkCoord_two, (hxi0_zu w u hw hu).1, (hxi1_zu w u hw hu).1, (hxi2_xu w u hw hu).1,
        hxim_u 0 w u hw hu, hxim_u 1 w u hw hu, hxim_u 2 w u hw hu] at hd1 hd2 hE
      norm_num [mul_sub, mul_add] at hd1 hd2 hE; linarith
    · let u₁ := mkCoord (-eps (w 0)) 0 0
      have hE := hact w u u₁ 0 (sym3 1 1 2) hw hu (isSymmJet3_zero_sym3 1 1 2) (by simp [u₁, sym3])
      have hd1 := congrArg (lam (w 0) * ·) (prolong3_sub_zero_u3 hX w u u₁ 0 (sym3 1 1 2) 2 2 2)
      have hd2 := congrArg (eps (w 0) * ·) (prolong3_sub_zero_u3 hX w u u₁ 0 (sym3 1 1 2) 1 1 2)
      rw [hp3_u10 w u _ 2 2 2 hw hu (by decide) (by decide) (by decide), mul_sub] at hd1
      rw [hp3_u10 w u _ 1 1 2 hw hu (by decide) (by decide) (by decide), mul_sub] at hd2
      rw [hp1_0 w u u₁ hw hu, hp1_2 w u u₁ hw hu] at hE
      simp only [Fin.sum_univ_three, sym3, Fin.isValue, hD1, u₁, mkCoord_zero, mkCoord_one,
        mkCoord_two, (hxi0_zu w u hw hu).1, (hxi1_zu w u hw hu).1, (hxi2_xu w u hw hu).1,
        hxim_u 0 w u hw hu, hxim_u 1 w u hw hu, hxim_u 2 w u hw hu] at hd1 hd2 hE
      norm_num [mul_sub, mul_add] at hd1 hd2 hE; linarith
  have hxi1_xx : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 1 (fun s ↦ indepPartial 1 (fun r ↦ X.xi r.1 r.2 1) s.1 s.2) w u = 0 := by
    intro w u hw hu
    have hfn : ∀ τ : ℝ, indepPartial 1 (fun r ↦ X.xi r.1 r.2 1)
        (w + τ • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) u =
        (deriv eps (w 0) * X.xi w u 0 / eps (w 0) +
          indepPartial 0 (fun r ↦ X.xi r.1 r.2 0) w u -
          indepPartial 2 (fun r ↦ X.xi r.1 r.2 2) w u) / 2 := fun τ ↦ by
      have hde := (hdisp (w + τ • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) u (by simpa using hw) hu).2
      have h0 := indepPartial_eq_zero_const 1 (hX.contDiff_xi_coord 0) w u
        (fun s ↦ hxi0_x _ u (by simpa using hw) hu) τ
      have h0t := indepPartial_eq_zero_const 1 (contDiff_indepPartial 0 (hX.contDiff_xi_coord 0))
        w u (fun s ↦ by
          rw [indepPartial_comm 1 0 (((hX.contDiff_xi_coord 0).of_le (by simp)).contDiffAt)]
          exact indepPartial_eq_zero_on_open hIo hUo hxi0_x 0 (by simpa using hw) hu) τ
      have h2z := indepPartial_eq_zero_const 1 (contDiff_indepPartial 2 (hX.contDiff_xi_coord 2))
        w u (fun s ↦ by
          rw [indepPartial_comm 1 2 (((hX.contDiff_xi_coord 2).of_le (by simp)).contDiffAt)]
          exact indepPartial_eq_zero_on_open hIo hUo (fun w' u' hw' hu' ↦ (hxi2_xu w' u' hw' hu').1)
            2 (by simpa using hw) hu) τ
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        smul_zero, add_zero] at hde
      rw [h0, h0t, h2z] at hde; have he := heps_ne (w 0) hw; field_simp [he]; linarith
    rw [indepPartial_def]; simp_rw [hfn]; simp
  have hp3_u2_diff : ∀ w u u₁ E₂ i j k, w 0 ∈ I → u ∈ U →
      X.prolong3 w u u₁ E₂ 0 i j k - X.prolong3 w u u₁ 0 0 i j k =
        (E₂ j k * pdeTotalDeriv1 i (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u u₁ +
         E₂ i k * pdeTotalDeriv1 j (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u u₁ +
         E₂ i j * pdeTotalDeriv1 k (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u u₁) -
        ∑ m : Fin 3,
          (E₂ j m * indepPartial i (fun s ↦ indepPartial k (fun r ↦ X.xi r.1 r.2 m) s.1 s.2) w u +
           E₂ i m * indepPartial j (fun s ↦ indepPartial k (fun r ↦ X.xi r.1 r.2 m) s.1 s.2) w u +
           E₂ m k *
             indepPartial i (fun s ↦ indepPartial j (fun r ↦ X.xi r.1 r.2 m) s.1 s.2) w u) := by
    intro w u u₁ E₂ i j k hw hu
    have heta := congrArg₂ (· - ·)
      (pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u u₁ E₂ 0)
      (pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u u₁ 0 0)
    have hD2xi : ∀ a b m, pdeTotalDeriv2 a (fun r ↦ pdeTotalDeriv1 b
        (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2) w u u₁ E₂ =
        indepPartial a (fun s ↦ indepPartial b (fun r ↦ X.xi r.1 r.2 m) s.1 s.2) w u :=
      fun a b m ↦ D2_D1_of_dep_zero hIo hUo a b (hX.contDiff_xi_coord m) (hxim_u m) hw hu u₁ E₂
    have hD3xi : ∀ m E₂', pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
        (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2) w u u₁ E₂' 0 =
        indepPartial i (fun s ↦ indepPartial j
          (fun r ↦ indepPartial k (fun p ↦ X.xi p.1 p.2 m) r.1 r.2) s.1 s.2) w u :=
      fun m E₂' ↦ D3_D2_D1_of_dep_zero hIo hUo i j k (hX.contDiff_xi_coord m) (hxim_u m) hw hu u₁
        E₂' 0
    rw [hX.prolong3_eq_totalDeriv w u u₁ E₂ 0 i j k, hX.prolong3_eq_totalDeriv w u u₁ 0 0 i j k]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, hD2xi, hD3xi, add_zero,
      Finset.sum_add_distrib] at heta ⊢; linarith
  have hdiff2 : ∀ w u u₁ E₂, w 0 ∈ I → u ∈ U → IsSymmJet3 E₂ 0 → u₁ 0 + f u * u₁ 2 = 0 →
      lam (w 0) * (X.prolong3 w u u₁ E₂ 0 2 2 2 - X.prolong3 w u u₁ 0 0 2 2 2) +
        eps (w 0) * (X.prolong3 w u u₁ E₂ 0 1 1 2 - X.prolong3 w u u₁ 0 0 1 1 2) = 0 := by
    intro w u u₁ E₂ hw hu hsm h1
    have hE := hact w u u₁ E₂ 0 hw hu hsm (by simp [h1])
    have h0 := hact w u u₁ 0 0 hw hu isSymmJet3_zero (by simp [h1])
    simp only [Pi.zero_apply, mul_zero, zero_add] at hE h0; linarith
  have hD1_etau : ∀ i w u u₁,
      pdeTotalDeriv1 i (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u u₁ =
        indepPartial i (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u +
          u₁ i * depPartial (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u :=
    fun i w u u₁ ↦ pdeTotalDeriv1_eq_coord i
      ((contDiff_depPartial hX.contDiff_eta).differentiable (by simp) _)
  have h1xz : ∀ a w u, w 0 ∈ I → u ∈ U →
      indepPartial a (fun s ↦ indepPartial 2 (fun r ↦ X.xi r.1 r.2 1) s.1 s.2) w u = 0 :=
    fun a _ _ hw hu ↦ indepPartial_eq_zero_on_open hIo hUo
      (F := fun s ↦ indepPartial 2 (fun r ↦ X.xi r.1 r.2 1) s.1 s.2)
      (fun w' u' hw' hu' ↦ (hxi1_zu w' u' hw' hu').1) a hw hu
  have h2xa : ∀ a w u, w 0 ∈ I → u ∈ U →
      indepPartial 1 (fun s ↦ indepPartial a (fun r ↦ X.xi r.1 r.2 2) s.1 s.2) w u = 0 :=
    fun a w u hw hu ↦ by
      rw [indepPartial_comm 1 a (((hX.contDiff_xi_coord 2).of_le (by simp)).contDiffAt)]
      exact indepPartial_eq_zero_on_open hIo hUo
        (F := fun s ↦ indepPartial 1 (fun r ↦ X.xi r.1 r.2 2) s.1 s.2)
        (fun w' u' hw' hu' ↦ (hxi2_xu w' u' hw' hu').1) a hw hu
  have heta_uz : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 2 (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u = 0 :=
    fun w u hw hu ↦ by
      have h := hdiff2 w u 0 (sym2 1 1) hw hu (isSymmJet3_sym2_zero 1 1) (by simp)
      rw [hp3_u2_diff w u 0 (sym2 1 1) 2 2 2 hw hu, hp3_u2_diff w u 0 (sym2 1 1) 1 1 2 hw hu] at h
      simp only [Fin.sum_univ_three, sym2, Fin.isValue, hD1_etau, Pi.zero_apply,
        h1xz 1 w u hw hu] at h
      norm_num at h; exact h.resolve_left (heps_ne (w 0) hw)
  have heta_uu_xi2_zz : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 2 (fun s ↦ indepPartial 2 (fun r ↦ X.xi r.1 r.2 2) s.1 s.2) w u = 0 ∧
      depPartial (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u = 0 := fun w u hw hu ↦ by
    have ⟨hA, hB⟩ := lin_zero_coeffs (A := -3 * indepPartial 2 (fun s ↦ indepPartial 2
        (fun r ↦ X.xi r.1 r.2 2) s.1 s.2) w u)
      (B := 3 * depPartial (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u) fun s ↦ by
        have h := hdiff2 w u (mkCoord (-f u * s) 0 s) (sym2 2 2) hw hu (isSymmJet3_sym2_zero 2 2)
          (by simp)
        rw [hp3_u2_diff w u _ (sym2 2 2) 2 2 2 hw hu, hp3_u2_diff w u _ (sym2 2 2) 1 1 2 hw hu] at h
        simp only [Fin.sum_univ_three, sym2, Fin.isValue, hD1_etau, mkCoord_one,
          mkCoord_two, heta_uz w u hw hu, h2xa 1 w u hw hu] at h
        norm_num at h; linarith [h.resolve_left (hlam_ne (w 0) hw)]
    exact ⟨by linarith, by linarith⟩
  have heta_ux : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 1 (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w u = 0 :=
    fun w u hw hu ↦ by
    have h := hdiff2 w u 0 (sym2 1 2) hw hu (isSymmJet3_sym2_zero 1 2) (by simp)
    rw [hp3_u2_diff w u 0 (sym2 1 2) 2 2 2 hw hu, hp3_u2_diff w u 0 (sym2 1 2) 1 1 2 hw hu] at h
    simp only [Fin.sum_univ_three, sym2, Fin.isValue, hD1_etau, Pi.zero_apply, hxi1_xx w u hw hu,
      h2xa 2 w u hw hu, h1xz 1 w u hw hu, h2xa 1 w u hw hu, h1xz 2 w u hw hu] at h
    norm_num at h; linarith [h.resolve_left (heps_ne (w 0) hw)]
  have hp3_zero23 : ∀ w u u₁ i j k, w 0 ∈ I → u ∈ U → i ≠ 0 → j ≠ 0 → k ≠ 0 →
      X.prolong3 w u u₁ 0 0 i j k = indepPartial i (fun s ↦ indepPartial j
        (fun r ↦ indepPartial k (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u := by
    intro w u u₁ i j k hw hu _ hj hk
    have hη_ua : ∀ a : Fin 3, a ≠ 0 → ∀ w' u', w' 0 ∈ I → u' ∈ U →
        indepPartial a (fun s ↦ depPartial (fun r ↦ X.eta r.1 r.2) s.1 s.2) w' u' = 0 := by
      intro a ha w' u' hw' hu'; fin_cases a
      · exact (ha rfl).elim
      · exact heta_ux w' u' hw' hu'
      · exact heta_uz w' u' hw' hu'
    have hη_jku : depPartial (fun s ↦ indepPartial j (fun r ↦ indepPartial k
        (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u = 0 := by
      rw [← indepPartial_depPartial_comm j
        (((contDiff_indepPartial k hX.contDiff_eta).of_le (by simp)).contDiffAt)]
      exact indepPartial_eq_zero_on_open hIo hUo (fun w' u' hw' hu' ↦ by
        rw [← indepPartial_depPartial_comm k ((hX.contDiff_eta.of_le (by simp)).contDiffAt)]
        exact hη_ua k hk w' u' hw' hu') j hw hu
    have hxim_jk : ∀ m w' u', w' 0 ∈ I → u' ∈ U →
        indepPartial j (fun r ↦ indepPartial k (fun p ↦ X.xi p.1 p.2 m) r.1 r.2) w' u' = 0 := by
      intro m w' u' hw' hu'; fin_cases m
      · exact indepPartial_eq_zero_on_open hIo hUo (fun w'' u'' hw'' hu'' ↦ by
          fin_cases k
          · exact (hk rfl).elim
          · exact hxi0_x w'' u'' hw'' hu''
          · exact (hxi0_zu w'' u'' hw'' hu'').1) j hw' hu'
      · fin_cases k
        · exact (hk rfl).elim
        · fin_cases j
          · exact (hj rfl).elim
          · exact hxi1_xx w' u' hw' hu'
          · change indepPartial 2 (fun r ↦ indepPartial 1 (fun p ↦ X.xi p.1 p.2 1) r.1 r.2)
              w' u' = 0
            rw [indepPartial_comm 2 1 (((hX.contDiff_xi_coord 1).of_le (by simp)).contDiffAt)]
            exact h1xz 1 w' u' hw' hu'
        · exact h1xz j w' u' hw' hu'
      · fin_cases j
        · exact (hj rfl).elim
        · exact h2xa k w' u' hw' hu'
        · fin_cases k
          · exact (hk rfl).elim
          · change indepPartial 2 (fun r ↦ indepPartial 1 (fun p ↦ X.xi p.1 p.2 2) r.1 r.2)
              w' u' = 0
            rw [indepPartial_comm 2 1 (((hX.contDiff_xi_coord 2).of_le (by simp)).contDiffAt)]
            exact h2xa 2 w' u' hw' hu'
          · exact (heta_uu_xi2_zz w' u' hw' hu').1
    have hD1z : ∀ {G : (Fin 3 → ℝ) × ℝ → ℝ}, ContDiff ℝ ∞ G →
        (∀ w' u', w' 0 ∈ I → u' ∈ U → G (w', u') = 0) → pdeTotalDeriv1 i G w u u₁ = 0 :=
      fun hG h0 ↦ by
        rw [pdeTotalDeriv1_eq_coord i (hG.differentiable (by simp) _),
          indepPartial_eq_zero_on_open hIo hUo h0 i hw hu,
          depPartial_eq_zero_on_open hIo hUo h0 hw hu, mul_zero, add_zero]
    rw [hX.prolong3_eq_totalDeriv w u u₁ 0 0 i j k]
    have hxi3 : ∀ m : Fin 3, pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
        (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2) w u u₁ 0 0 = 0 := fun m ↦ by
      rw [D3_D2_D1_of_dep_zero hIo hUo i j k (hX.contDiff_xi_coord m) (hxim_u m) hw hu u₁ 0 0]
      exact indepPartial_eq_zero_on_open hIo hUo
        (F := fun s ↦ indepPartial j (fun r ↦ indepPartial k (fun p ↦ X.xi p.1 p.2 m) r.1 r.2)
          s.1 s.2) (hxim_jk m) i hw hu
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, hxi3, mul_zero]
    rw [pdeTotalDeriv3_D2_D1_expand i j k hX.contDiff_eta w u u₁ 0 0]
    simp only [Pi.zero_apply, zero_mul, add_zero,
      pdeTotalDeriv1_eq_coord i
        ((contDiff_indepPartial j (contDiff_indepPartial k hX.contDiff_eta)).differentiable
          (by simp) _), hη_jku,
      hD1z (contDiff_indepPartial k (contDiff_depPartial hX.contDiff_eta)) (hη_ua k hk),
      hD1z (contDiff_indepPartial j (contDiff_depPartial hX.contDiff_eta)) (hη_ua j hj),
      hD1z (contDiff_depPartial (contDiff_depPartial hX.contDiff_eta))
        (fun w' u' hw' hu' ↦ (heta_uu_xi2_zz w' u' hw' hu').2)]; ring
  have h10 : ∀ w u s₁ s₂, w 0 ∈ I → u ∈ U →
      (indepPartial 0 (fun s ↦ X.eta s.1 s.2) w u +
        f u * indepPartial 2 (fun s ↦ X.eta s.1 s.2) w u +
        lam (w 0) * indepPartial 2 (fun s ↦ indepPartial 2
          (fun r ↦ indepPartial 2 (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u +
        eps (w 0) * indepPartial 1 (fun s ↦ indepPartial 1
          (fun r ↦ indepPartial 2 (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u) -
        s₁ * indepPartial 0 (fun s ↦ X.xi s.1 s.2 1) w u +
        s₂ * (deriv f u * X.eta w u + f u *
          (indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u -
            indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u) -
          indepPartial 0 (fun s ↦ X.xi s.1 s.2 2) w u) = 0 := fun w u s₁ s₂ hw hu ↦ by
    have h := hact w u (mkCoord (-f u * s₂) s₁ s₂) 0 0 hw hu isSymmJet3_zero (by simp)
    rw [hp1_0 w u _ hw hu, hp1_2 w u _ hw hu,
      hp3_zero23 w u _ 2 2 2 hw hu (by decide) (by decide) (by decide),
      hp3_zero23 w u _ 1 1 2 hw hu (by decide) (by decide) (by decide)] at h
    simp only [mkCoord_zero, mkCoord_one, mkCoord_two, Pi.zero_apply, mul_zero, zero_add] at h
    linarith
  exact ⟨hxi0_x, fun w u hw hu ↦ (hxi0_zu w u hw hu).1, fun w u hw hu ↦ (hxi0_zu w u hw hu).2,
    fun w u hw hu ↦ by linarith [h10 w u 0 0 hw hu, h10 w u 1 0 hw hu],
    fun w u hw hu ↦ (hxi1_zu w u hw hu).1, fun w u hw hu ↦ (hxi1_zu w u hw hu).2, hxi1_xx,
    fun w u hw hu ↦ (hxi2_xu w u hw hu).1, fun w u hw hu ↦ (hxi2_xu w u hw hu).2,
    fun w u hw hu ↦ (heta_uu_xi2_zz w u hw hu).1, fun w u hw hu ↦ (hdisp w u hw hu).1,
    fun w u hw hu ↦ (hdisp w u hw hu).2, heta_ux, heta_uz,
    fun w u hw hu ↦ (heta_uu_xi2_zz w u hw hu).2,
    fun w u hw hu ↦ by linarith [h10 w u 0 0 hw hu, h10 w u 0 1 hw hu],
    fun w u hw hu ↦ by linarith [h10 w u 0 0 hw hu]⟩

private structure IntegratedForm (f lam eps : ℝ → ℝ) (I U : Set ℝ)
    (X : ScalarPdeVectorField 3) where
  τ : ℝ → ℝ
  b_x : ℝ
  b₁ : ℝ
  σ : ℝ → ℝ
  ζ₀ : ℝ → ℝ
  α : ℝ → ℝ
  β : (Fin 3 → ℝ) → ℝ
  hτ : ContDiff ℝ ∞ τ
  hσ : ContDiff ℝ ∞ σ
  hζ₀ : ContDiff ℝ ∞ ζ₀
  hα : ContDiff ℝ ∞ α
  hβ : ContDiff ℝ ∞ β
  xi0_eq : ∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 0 = τ (w 0)
  xi1_eq : ∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 1 = b_x * w 1 + b₁
  xi2_eq : ∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 2 = σ (w 0) * w 2 + ζ₀ (w 0)
  eta_eq : ∀ w u, w 0 ∈ I → u ∈ U → X.eta w u = α (w 0) * u + β w
  disp_lam : ∀ t ∈ I, deriv lam t * τ t + lam t * (deriv τ t - 3 * σ t) = 0
  disp_eps : ∀ t ∈ I, deriv eps t * τ t + eps t * (deriv τ t - 2 * b_x - σ t) = 0
  drift : ∀ w u, w 0 ∈ I → u ∈ U → deriv f u * (α (w 0) * u + β w) +
    f u * (deriv τ (w 0) - σ (w 0)) - (deriv σ (w 0) * w 2 + deriv ζ₀ (w 0)) = 0
  pde_eta : ∀ w u, w 0 ∈ I → u ∈ U → deriv α (w 0) * u + spatialPartial 0 β w +
    f u * spatialPartial 2 β w +
    lam (w 0) * spatialPartial 2 (spatialPartial 2 (spatialPartial 2 β)) w +
    eps (w 0) * spatialPartial 1 (spatialPartial 1 (spatialPartial 2 β)) w = 0

private noncomputable def integrate_masterDetEqs {f lam eps : ℝ → ℝ} {I U : Set ℝ}
    (hIo : IsOpen I) (hIne : I.Nonempty) (hIc : IsPreconnected I)
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUc : IsPreconnected U)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) (hD : MasterDetEqs f lam eps I U X) :
    IntegratedForm f lam eps I U X := by
  let t₀ : ℝ := hIne.some; have ht₀ : t₀ ∈ I := hIne.some_mem
  let u₀ : ℝ := hUne.some; have hu₀ : u₀ ∈ U := hUne.some_mem
  have he0 : ContDiff ℝ ∞ (fun t : ℝ ↦ (mkCoord t 0 0, u₀)) :=
    contDiff_mkCoord_t.prodMk contDiff_const
  let τ : ℝ → ℝ := fun t ↦ X.xi (mkCoord t 0 0) u₀ 0
  let b_x : ℝ := indepPartial 1 (fun s ↦ X.xi s.1 s.2 1) (mkCoord t₀ 0 0) u₀
  let b₁ : ℝ := X.xi (mkCoord t₀ 0 0) u₀ 1
  let σ : ℝ → ℝ := fun t ↦ indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) (mkCoord t 0 0) u₀
  let ζ₀ : ℝ → ℝ := fun t ↦ X.xi (mkCoord t 0 0) u₀ 2
  let α : ℝ → ℝ := fun t ↦ depPartial (fun s ↦ X.eta s.1 s.2) (mkCoord t 0 0) u₀
  let β : (Fin 3 → ℝ) → ℝ := fun w ↦ X.eta w u₀ - α (w 0) * u₀
  have hτ : ContDiff ℝ ∞ τ := (hX.contDiff_xi_coord 0).comp he0
  have hσ : ContDiff ℝ ∞ σ := (contDiff_indepPartial 2 (hX.contDiff_xi_coord 2)).comp he0
  have hζ₀ : ContDiff ℝ ∞ ζ₀ := (hX.contDiff_xi_coord 2).comp he0
  have hα : ContDiff ℝ ∞ α := (contDiff_depPartial hX.contDiff_eta).comp he0
  have hβ : ContDiff ℝ ∞ β := (hX.contDiff_eta.comp (contDiff_id.prodMk contDiff_const)).sub
    ((hα.comp (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff).mul contDiff_const)
  have hw_dec : ∀ w : Fin 3 → ℝ,
      w = mkCoord (w 0) 0 (w 2) + w 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ∧
      mkCoord (w 0) 0 (w 2) = mkCoord (w 0) 0 0 + w 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) :=
    fun w ↦ ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩
  have hconst_xzu : ∀ {G : (Fin 3 → ℝ) × ℝ → ℝ}, ContDiff ℝ ∞ G →
      (∀ w u, w 0 ∈ I → u ∈ U → indepPartial 1 G w u = 0) →
      (∀ w u, w 0 ∈ I → u ∈ U → indepPartial 2 G w u = 0) →
      (∀ w u, w 0 ∈ I → u ∈ U → depPartial G w u = 0) →
      ∀ w u, w 0 ∈ I → u ∈ U → G (w, u) = G (mkCoord (w 0) 0 0, u₀) :=
    fun hG hx hz hu_z w u hw hu ↦ by
      have h1 := depPartial_eq_zero_const_on hUo hUc hG w (fun u' hu' ↦ hu_z w u' hw hu') hu hu₀
      have h2 := indepPartial_eq_zero_const 1 hG (mkCoord (w 0) 0 (w 2)) u₀
        (fun s ↦ hx _ u₀ (by simpa using hw) hu₀) (w 1)
      have h3 := indepPartial_eq_zero_const 2 hG (mkCoord (w 0) 0 0) u₀
        (fun s ↦ hz _ u₀ (by simpa using hw) hu₀) (w 2)
      rw [← (hw_dec w).1] at h2; rw [← (hw_dec w).2] at h3; exact h1.trans (h2.trans h3)
  have hxi0 : ∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 0 = τ (w 0) :=
    hconst_xzu (hX.contDiff_xi_coord 0) hD.xi0_x hD.xi0_z hD.xi0_u
  have hetau : ∀ w u, w 0 ∈ I → u ∈ U → depPartial (fun s ↦ X.eta s.1 s.2) w u = α (w 0) :=
    hconst_xzu (contDiff_depPartial hX.contDiff_eta) hD.eta_ux hD.eta_uz hD.eta_uu
  have hxi1 : ∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 1 = b_x * w 1 + b₁ := fun w u hw hu ↦ by
    have h1 := depPartial_eq_zero_const_on hUo hUc (hX.contDiff_xi_coord 1) w
      (fun u' hu' ↦ hD.xi1_u w u' hw hu') hu hu₀
    have hwz : w = mkCoord (w 0) (w 1) 0 + w 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> simp
    have h2 := indepPartial_eq_zero_const 2 (hX.contDiff_xi_coord 1) (mkCoord (w 0) (w 1) 0) u₀
      (fun s ↦ hD.xi1_z _ u₀ (by simpa using hw) hu₀) (w 2)
    rw [← hwz] at h2
    have h3 := indepPartial_eq_zero_const_on hIo hIc (hX.contDiff_xi_coord 1) (w 1) 0 u₀
      (fun t ht ↦ hD.xi1_t (mkCoord t (w 1) 0) u₀ (by simpa using ht) hu₀) hw ht₀
    have hl : (fun s : ℝ ↦ X.xi (mkCoord t₀ s 0) u₀ 1) =
        fun s ↦ X.xi (mkCoord t₀ 0 0 + s • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) u₀ 1 :=
      funext fun s ↦ congrArg (fun v ↦ X.xi v u₀ 1) (by ext i; fin_cases i <;> simp)
    have hgd : Differentiable ℝ (fun s : ℝ ↦ X.xi (mkCoord t₀ s 0) u₀ 1) := by
      rw [hl]; exact fun s ↦ ((hX.contDiff_xi_coord 1).differentiable (by simp) _).comp s
        ((((differentiableAt_id).smul_const _).const_add _).prodMk (differentiableAt_const u₀))
    have h4 := affine_of_deriv_const hgd b_x (fun s ↦ by
      rw [hl, deriv_indep_line 1 (hX.contDiff_xi_coord 1) _ u₀ s]
      exact indepPartial_eq_zero_const 1 (contDiff_indepPartial 1 (hX.contDiff_xi_coord 1)) _ u₀
        (fun r ↦ hD.xi1_xx _ u₀ (by simpa using ht₀) hu₀) s) (w 1)
    exact h1.trans (h2.trans (h3.trans h4))
  have hxi2 : ∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 2 = σ (w 0) * w 2 + ζ₀ (w 0) := fun w u hw hu ↦ by
    have h1 := depPartial_eq_zero_const_on hUo hUc (hX.contDiff_xi_coord 2) w
      (fun u' hu' ↦ hD.xi2_u w u' hw hu') hu hu₀
    have h2 := indepPartial_eq_zero_const 1 (hX.contDiff_xi_coord 2) (mkCoord (w 0) 0 (w 2)) u₀
      (fun s ↦ hD.xi2_x _ u₀ (by simpa using hw) hu₀) (w 1)
    rw [← (hw_dec w).1] at h2
    have hl : (fun s : ℝ ↦ X.xi (mkCoord (w 0) 0 s) u₀ 2) =
        fun s ↦ X.xi (mkCoord (w 0) 0 0 + s • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) u₀ 2 :=
      funext fun s ↦ congrArg (fun v ↦ X.xi v u₀ 2) (by ext i; fin_cases i <;> simp)
    have hgd : Differentiable ℝ (fun s : ℝ ↦ X.xi (mkCoord (w 0) 0 s) u₀ 2) := by
      rw [hl]; exact fun s ↦ ((hX.contDiff_xi_coord 2).differentiable (by simp) _).comp s
        ((((differentiableAt_id).smul_const _).const_add _).prodMk (differentiableAt_const u₀))
    have h3 := affine_of_deriv_const hgd (σ (w 0)) (fun s ↦ by
      rw [hl, deriv_indep_line 2 (hX.contDiff_xi_coord 2) _ u₀ s]
      exact indepPartial_eq_zero_const 2 (contDiff_indepPartial 2 (hX.contDiff_xi_coord 2)) _ u₀
        (fun r ↦ hD.xi2_zz _ u₀ (by simpa using hw) hu₀) s) (w 2)
    exact h1.trans (h2.trans h3)
  have heta : ∀ w u, w 0 ∈ I → u ∈ U → X.eta w u = α (w 0) * u + β w := fun w u hw hu ↦ by
    have hηw : Differentiable ℝ (fun r : ℝ ↦ X.eta w r) := fun r ↦
      (hX.contDiff_eta.differentiable (by simp) _).comp r
        ((differentiableAt_const w).prodMk differentiableAt_id)
    have hd : Differentiable ℝ (fun r : ℝ ↦ X.eta w r - α (w 0) * r) :=
      hηw.sub (differentiable_id.const_mul (α (w 0)))
    have hc := hUo.is_const_of_deriv_eq_zero hUc hd.differentiableOn (fun r hr ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ X.eta w s) (α (w 0)) r := by
        rw [← hetau w r hw hr, ← deriv_dep_line hX.contDiff_eta w r]; exact (hηw r).hasDerivAt
      have hd' : HasDerivAt (fun s : ℝ ↦ X.eta w s - α (w 0) * s) (α (w 0) - α (w 0) * 1) r :=
        h1.fun_sub ((hasDerivAt_id' r).const_mul (α (w 0)))
      change deriv (fun s : ℝ ↦ X.eta w s - α (w 0) * s) r = 0
      rw [hd'.deriv]; ring) hu hu₀
    simp only [β] at hc ⊢; linarith
  have hd0_x0 : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 0 (fun s ↦ X.xi s.1 s.2 0) w u = deriv τ (w 0) := fun w u hw hu ↦ by
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ τ (s.1 0)) hxi0 0 hw hu, indepPartial_def]
    have h := deriv_lin_comb_at_zero (hτ.differentiable (by simp)) (differentiable_const 0) (w 0) 1
    simpa using h
  have hd1_x1 : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 1 (fun s ↦ X.xi s.1 s.2 1) w u = b_x := fun w u hw hu ↦ by
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ b_x * s.1 1 + b₁) hxi1 1 hw hu,
      indepPartial_def]
    have h1 : (fun τ : ℝ ↦ b_x * (w + τ • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) 1 + b₁) =
        fun τ ↦ b_x * (w 1 + τ) + b₁ := by funext τ; simp
    rw [h1]; simp
  have hd2_x2 : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 2 (fun s ↦ X.xi s.1 s.2 2) w u = σ (w 0) := fun w u hw hu ↦ by
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ σ (s.1 0) * s.1 2 + ζ₀ (s.1 0)) hxi2 2 hw hu,
      indepPartial_def]
    have h1 : (fun τ : ℝ ↦ σ ((w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0) *
        (w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 2 +
        ζ₀ ((w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0)) =
        fun τ ↦ σ (w 0) * (w 2 + τ) + ζ₀ (w 0) := by funext τ; simp
    rw [h1]; simp
  have hd0_x2 : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 0 (fun s ↦ X.xi s.1 s.2 2) w u = deriv σ (w 0) * w 2 + deriv ζ₀ (w 0) := by
    intro w u hw hu
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ σ (s.1 0) * s.1 2 + ζ₀ (s.1 0)) hxi2 0 hw hu,
      indepPartial_def]
    simpa using deriv_lin_comb_at_zero (hσ.differentiable (by simp)) (hζ₀.differentiable (by simp))
      (w 0) (w 2)
  have hd0_eta : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 0 (fun s ↦ X.eta s.1 s.2) w u = deriv α (w 0) * u + spatialPartial 0 β w := by
    intro w u hw hu
    have hF1 : ContDiff ℝ ∞ (fun s : (Fin 3 → ℝ) × ℝ ↦ α (s.1 0) * s.2) :=
      (hα.comp ((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
        (fst ℝ (Fin 3 → ℝ) ℝ)).contDiff).mul contDiff_snd
    have hF2 : ContDiff ℝ ∞ (fun s : (Fin 3 → ℝ) × ℝ ↦ β s.1) := hβ.comp contDiff_fst
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ α (s.1 0) * s.2 + β s.1) heta 0 hw hu,
      indepPartial_add 0 (hF1.differentiable (by simp) (w, u))
        (hF2.differentiable (by simp) (w, u)),
      indepPartial_fst_only, indepPartial_def]
    have h := deriv_lin_comb_at_zero (hα.differentiable (by simp)) (differentiable_const 0) (w 0) u
    simp only [add_zero] at h; simpa using h
  have hd2_eta : ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial 2 (fun s ↦ X.eta s.1 s.2) w u = spatialPartial 2 β w := fun w u hw hu ↦ by
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ α (s.1 0) * s.2 + β s.1) heta 2 hw hu,
      indepPartial_def]
    have h1 : (fun τ : ℝ ↦ α ((w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0) * u +
        β (w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))) =
        fun τ ↦ α (w 0) * u + β (w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) := by funext τ; simp
    rw [h1, deriv_const_add, spatialPartial_def]
  have hd_iter : ∀ a b : Fin 3, ∀ w u, w 0 ∈ I → u ∈ U →
      indepPartial a (fun s ↦ indepPartial b (fun r ↦ indepPartial 2
        (fun p ↦ X.eta p.1 p.2) r.1 r.2) s.1 s.2) w u =
        spatialPartial a (spatialPartial b (spatialPartial 2 β)) w := fun a b w u hw hu ↦ by
    have h1 : ∀ w' u', w' 0 ∈ I → u' ∈ U →
        indepPartial b (fun r ↦ indepPartial 2 (fun p ↦ X.eta p.1 p.2) r.1 r.2) w' u' =
          spatialPartial b (spatialPartial 2 β) w' := fun w' u' hw' hu' ↦ by
      rw [indepPartial_congr_rect hIo hUo (G := fun r ↦ spatialPartial 2 β r.1) hd2_eta b hw' hu',
        indepPartial_fst_only]
    rw [indepPartial_congr_rect hIo hUo (G := fun s ↦ spatialPartial b (spatialPartial 2 β) s.1)
      h1 a hw hu, indepPartial_fst_only]
  exact ⟨τ, b_x, b₁, σ, ζ₀, α, β, hτ, hσ, hζ₀, hα, hβ, hxi0, hxi1, hxi2, heta,
    fun t ht ↦ by
      have h := hD.disp_lam (mkCoord t 0 0) u₀ (by simpa using ht) hu₀
      rw [hxi0 _ _ (by simpa using ht) hu₀, hd0_x0 _ _ (by simpa using ht) hu₀,
        hd2_x2 _ _ (by simpa using ht) hu₀] at h; simpa using h,
    fun t ht ↦ by
      have h := hD.disp_eps (mkCoord t 0 0) u₀ (by simpa using ht) hu₀
      rw [hxi0 _ _ (by simpa using ht) hu₀, hd0_x0 _ _ (by simpa using ht) hu₀,
        hd1_x1 _ _ (by simpa using ht) hu₀, hd2_x2 _ _ (by simpa using ht) hu₀] at h; simpa using h,
    fun w u hw hu ↦ by
      have h := hD.drift w u hw hu
      rw [heta w u hw hu, hd0_x0 w u hw hu, hd2_x2 w u hw hu, hd0_x2 w u hw hu] at h; exact h,
    fun w u hw hu ↦ by
      have h := hD.pde_eta w u hw hu
      rw [hd0_eta w u hw hu, hd2_eta w u hw hu, hd_iter 2 2 w u hw hu,
        hd_iter 1 1 w u hw hu] at h; linarith⟩

/-- Complete spatial and field integration of the third-order Olver determining system for any
smooth Lie point symmetry of `masterQzkPde f lam eps` on an open connected rectangle
`timeDom I ∩ fieldDom U`. -/
theorem exists_integrated_of_isScalarPde3SymmetryOn_masterQzkPde {f lam eps : ℝ → ℝ} {I U : Set ℝ}
    (hIo : IsOpen I) (hIne : I.Nonempty) (hIc : IsPreconnected I)
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUc : IsPreconnected U)
    (hf : ∀ u ∈ U, DifferentiableAt ℝ f u)
    (hlam : ∀ t ∈ I, DifferentiableAt ℝ lam t) (heps : ∀ t ∈ I, DifferentiableAt ℝ eps t)
    (hlam_ne : ∀ t ∈ I, lam t ≠ 0) (heps_ne : ∀ t ∈ I, eps t ≠ 0)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (timeDom I ∩ fieldDom U) X (masterQzkPde f lam eps)) :
    ∃ (τ σ ζ₀ α : ℝ → ℝ) (b_x b₁ : ℝ) (β : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ ζ₀ ∧ ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      (∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 0 = τ (w 0)) ∧
      (∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 1 = b_x * w 1 + b₁) ∧
      (∀ w u, w 0 ∈ I → u ∈ U → X.xi w u 2 = σ (w 0) * w 2 + ζ₀ (w 0)) ∧
      (∀ w u, w 0 ∈ I → u ∈ U → X.eta w u = α (w 0) * u + β w) ∧
      (∀ t ∈ I, deriv lam t * τ t + lam t * (deriv τ t - 3 * σ t) = 0) ∧
      (∀ t ∈ I, deriv eps t * τ t + eps t * (deriv τ t - 2 * b_x - σ t) = 0) ∧
      (∀ w u, w 0 ∈ I → u ∈ U → deriv f u * (α (w 0) * u + β w) +
        f u * (deriv τ (w 0) - σ (w 0)) - (deriv σ (w 0) * w 2 + deriv ζ₀ (w 0)) = 0) ∧
      (∀ w u, w 0 ∈ I → u ∈ U → deriv α (w 0) * u + spatialPartial 0 β w +
        f u * spatialPartial 2 β w +
        lam (w 0) * spatialPartial 2 (spatialPartial 2 (spatialPartial 2 β)) w +
        eps (w 0) * spatialPartial 1 (spatialPartial 1 (spatialPartial 2 β)) w = 0) := by
  let F := integrate_masterDetEqs hIo hIne hIc hUo hUne hUc hX
    (masterDetEqs_of_symmetry hIo hUo hf hlam heps hlam_ne heps_ne hX hsym)
  exact ⟨F.τ, F.σ, F.ζ₀, F.α, F.b_x, F.b₁, F.β, F.hτ, F.hσ, F.hζ₀, F.hα, F.hβ,
    F.xi0_eq, F.xi1_eq, F.xi2_eq, F.eta_eq, F.disp_lam, F.disp_eps, F.drift, F.pde_eta⟩

/-! ### 3. Specialization A: Complete determining theorem for `genQzkPde f` on `fieldDom U` -/

private lemma genQzk_det_form {U : Set ℝ} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUc : IsPreconnected U) {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde f)) :
    ∃ c₁ c₂ c₅ : ℝ, ∃ ζ₀ α : ℝ → ℝ, ∃ β : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ ζ₀ ∧ ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      (∀ w u, u ∈ U → X.xi w u = mkCoord (3 * c₅ * w 0 + c₁) (c₅ * w 1 + c₂)
          (c₅ * w 2 + ζ₀ (w 0)) ∧ X.eta w u = α (w 0) * u + β w) ∧
      (∀ w u, u ∈ U → deriv f u * (α (w 0) * u + β w) + 2 * c₅ * f u - deriv ζ₀ (w 0) = 0) ∧
      (∀ w u, u ∈ U → deriv α (w 0) * u + spatialPartial 0 β w + f u * spatialPartial 2 β w +
        spatialPartial 2 (spatialPartial 2 (spatialPartial 2 β)) w +
        spatialPartial 1 (spatialPartial 1 (spatialPartial 2 β)) w = 0) := by
  have hsym' : IsScalarPde3SymmetryOn (timeDom Set.univ ∩ fieldDom U) X
      (masterQzkPde f (fun _ ↦ 1) (fun _ ↦ 1)) := by
    simpa [masterQzkPde_ones, timeDom_univ] using hsym
  have hD := masterDetEqs_of_symmetry isOpen_univ hUo hf (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) hX hsym'
  let F := integrate_masterDetEqs isOpen_univ ⟨0, trivial⟩ isPreconnected_univ hUo hUne hUc hX hD
  have hσc : ∀ t : ℝ, F.σ t = F.b_x := fun t ↦ by
    have h1 := F.disp_lam t trivial; have h2 := F.disp_eps t trivial
    simp only [deriv_const', zero_mul, zero_add, one_mul] at h1 h2; linarith
  have hτd : ∀ t : ℝ, deriv F.τ t = 3 * F.b_x := fun t ↦ by
    have h1 := F.disp_lam t trivial; simp only [deriv_const', zero_mul, zero_add, one_mul] at h1
    linarith [hσc t]
  have hτeq : ∀ t : ℝ, F.τ t = 3 * F.b_x * t + F.τ 0 :=
    affine_of_deriv_const (F.hτ.differentiable (by simp)) (3 * F.b_x) hτd
  have hσd : ∀ t : ℝ, deriv F.σ t = 0 := fun t ↦ by
    rw [show F.σ = fun _ ↦ F.b_x from funext hσc]; simp
  refine ⟨F.τ 0, F.b₁, F.b_x, F.ζ₀, F.α, F.β, F.hζ₀, F.hα, F.hβ,
    fun w u hu ↦ ⟨?_, F.eta_eq w u trivial hu⟩, fun w u hu ↦ ?_, fun w u hu ↦ ?_⟩
  · ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mkCoord_zero, mkCoord_one, mkCoord_two]
    · rw [F.xi0_eq w u trivial hu, hτeq (w 0)]
    · exact F.xi1_eq w u trivial hu
    · rw [F.xi2_eq w u trivial hu, hσc (w 0)]
  · have h := F.drift w u trivial hu; rw [hτd, hσc, hσd] at h; linarith
  · have h := F.pde_eta w u trivial hu; simp only [one_mul] at h; exact h

/-- Complete Lie point symmetry characterization for Case A (`f(u) = u₀`) of `genQzkPde` on an
open nonempty connected domain `U ⊆ ℝ`. -/
theorem eq_caseA_of_isScalarPde3SymmetryOn_const {U : Set ℝ} (hUo : IsOpen U)
    (hUne : U.Nonempty) (hUc : IsPreconnected U) (u₀ : ℝ)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde (fun _ ↦ u₀))) :
    ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ b : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ b ∧ IsClassicalGenQzkSolOn (fun _ ↦ u₀) Set.univ b ∧
        ∀ w : Fin 3 → ℝ, ∀ u ∈ U,
          X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A +
            c₅ • symX5A u₀ + symXbA b).xi w u ∧
          X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A +
            c₅ • symX5A u₀ + symXbA b).eta w u := by
  obtain ⟨c₁, c₂, c₅, ζ₀, α, b, hζ₀, hα, hb, hXY, hdrift, hpde⟩ :=
    genQzk_det_form hUo hUne hUc (fun _ _ ↦ differentiableAt_const u₀) hX hsym
  obtain ⟨u₁, hu₁⟩ := hUne
  obtain ⟨u₂, hu₂, hne⟩ := exists_ne_of_isOpen hUo hu₁
  have hζd : ∀ t : ℝ, deriv ζ₀ t = 2 * u₀ * c₅ := fun t ↦ by
    have h := hdrift (mkCoord t 0 0) u₁ hu₁
    simp only [deriv_const', zero_mul, zero_add, mkCoord_zero] at h; linarith
  have hζeq : ∀ t : ℝ, ζ₀ t = 2 * u₀ * c₅ * t + ζ₀ 0 :=
    affine_of_deriv_const (hζ₀.differentiable (by simp)) (2 * u₀ * c₅) hζd
  have hαd : ∀ t : ℝ, deriv α t = 0 := fun t ↦ by
    have h1 := hpde (mkCoord t 0 0) u₁ hu₁; have h2 := hpde (mkCoord t 0 0) u₂ hu₂
    simp only [mkCoord_zero] at h1 h2
    exact (mul_eq_zero.mp (by linarith : deriv α t * (u₂ - u₁) = 0)).resolve_right
      (sub_ne_zero.mpr hne)
  have hαeq : ∀ t : ℝ, α t = α 0 := fun t ↦
    is_const_of_deriv_eq_zero (hα.differentiable (by simp)) hαd t 0
  have hsol : IsClassicalGenQzkSolOn (fun _ ↦ u₀) Set.univ b :=
    (isClassicalGenQzkSolOn_iff _ _ _).mpr ⟨(hb.of_le (by simp)).contDiffOn, fun w _ ↦ by
      have h := hpde w u₁ hu₁; rw [hαd] at h; linarith⟩
  refine ⟨c₁, c₂, ζ₀ 0, α 0, c₅, b, hb, hsol, fun w u hu ↦ ⟨?_, ?_⟩⟩
  · ext i; rw [(hXY w u hu).1]; fin_cases i
    · simp [symX1_def, symX2_def, symX3_def, symX4A_def, symX5A_def]; ring
    · simp [symX1_def, symX2_def, symX3_def, symX4A_def, symX5A_def]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, mkCoord_two]
      rw [hζeq (w 0)]
      simp [symX1_def, symX2_def, symX3_def, symX4A_def, symX5A_def]; ring
  · rw [(hXY w u hu).2, hαeq]
    simp [symX1_def, symX2_def, symX3_def, symX4A_def, symX5A_def]

/-- Global (`U = Set.univ`) specialization of `eq_caseA_of_isScalarPde3SymmetryOn_const`. -/
theorem eq_caseA_of_isScalarPde3SymmetryOn_const_univ (u₀ : ℝ)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun _ ↦ u₀))) :
    ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ b : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ b ∧ IsClassicalGenQzkSolOn (fun _ ↦ u₀) Set.univ b ∧
        X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A + c₅ • symX5A u₀ + symXbA b := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, b, hb, hsol, heq⟩ := eq_caseA_of_isScalarPde3SymmetryOn_const
    isOpen_univ ⟨0, trivial⟩ isPreconnected_univ u₀ hX (by simpa [fieldDom_univ] using hsym)
  refine ⟨c₁, c₂, c₃, c₄, c₅, b, hb, hsol, ?_⟩
  ext w u i
  · exact congrFun (heq w u trivial).1 i
  · exact (heq w u trivial).2

/-- Complete Lie point symmetry characterization and Ovsiannikov classifying ODE for non-constant
`f` in `genQzkPde f` on an open connected domain `U ⊆ ℝ`. -/
theorem eq_affineGen_of_isScalarPde3SymmetryOn_nonconst {U : Set ℝ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u)
    (hnc : ∃ u₁ ∈ U, deriv f u₁ ≠ 0) {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde f)) :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₀ : ℝ,
      (∀ w : Fin 3 → ℝ, ∀ u ∈ U,
        X.xi w u = (affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆).xi w u ∧
        X.eta w u = (affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆).eta w u) ∧
      ∀ u ∈ U, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀ := by
  obtain ⟨u₁, hu₁, hne1⟩ := hnc
  obtain ⟨u₂, hu₂, hne12⟩ := exists_ne_of_isOpen hUo hu₁
  obtain ⟨c₁, c₂, c₅, ζ₀, α, β, hζ₀, hα, hβ, hXY, hdrift, hpde⟩ :=
    genQzk_det_form hUo ⟨u₁, hu₁⟩ hUc hf hX hsym
  let β₀ : ℝ → ℝ := fun t ↦ β (mkCoord t 0 0)
  have hβ₀ : ContDiff ℝ ∞ β₀ := hβ.comp contDiff_mkCoord_t
  have hβeq : ∀ w : Fin 3 → ℝ, β w = β₀ (w 0) := fun w ↦ by
    have h1 := hdrift w u₁ hu₁; have h2 := hdrift (mkCoord (w 0) 0 0) u₁ hu₁
    simp only [mkCoord_zero] at h2
    exact (mul_eq_zero.mp (by linarith : deriv f u₁ * (β w - β₀ (w 0)) = 0)).resolve_left hne1
      |> sub_eq_zero.mp
  have hβ2 : ∀ w : Fin 3 → ℝ, spatialPartial 2 β w = 0 := fun w ↦ by
    rw [spatialPartial_def]; simp_rw [hβeq]; simp
  have hβ0 : ∀ w : Fin 3 → ℝ, spatialPartial 0 β w = deriv β₀ (w 0) := fun w ↦ by
    rw [spatialPartial_def]; simp_rw [hβeq]
    have h := deriv_lin_comb_at_zero (hβ₀.differentiable (by simp)) (differentiable_const 0) (w 0) 1
    simpa using h
  have hlin : ∀ t u, u ∈ U → deriv α t * u + deriv β₀ t = 0 := fun t u hu ↦ by
    have h := hpde (mkCoord t 0 0) u hu
    rw [show spatialPartial 2 β = 0 from funext hβ2, hβ0] at h
    have hz1 : spatialPartial 1 (0 : (Fin 3 → ℝ) → ℝ) = 0 := funext fun y ↦ spatialPartial_zero 1 y
    have hz2 : spatialPartial 2 (0 : (Fin 3 → ℝ) → ℝ) = 0 := funext fun y ↦ spatialPartial_zero 2 y
    rw [hz1, hz2] at h; simpa [mkCoord_zero] using h
  have hαd : ∀ t : ℝ, deriv α t = 0 := fun t ↦ by
    have h1 := hlin t u₁ hu₁; have h2 := hlin t u₂ hu₂
    exact (mul_eq_zero.mp (by linarith : deriv α t * (u₂ - u₁) = 0)).resolve_right
      (sub_ne_zero.mpr hne12)
  have hβd : ∀ t : ℝ, deriv β₀ t = 0 := fun t ↦ by have h := hlin t u₁ hu₁; rw [hαd] at h; linarith
  have hαeq : ∀ t : ℝ, α t = α 0 := fun t ↦
    is_const_of_deriv_eq_zero (hα.differentiable (by simp)) hαd t 0
  have hβ0eq : ∀ t : ℝ, β₀ t = β₀ 0 := fun t ↦
    is_const_of_deriv_eq_zero (hβ₀.differentiable (by simp)) hβd t 0
  let c₀ : ℝ := (α 0 * u₁ + β₀ 0) * deriv f u₁ + 2 * c₅ * f u₁
  have hζd : ∀ t : ℝ, deriv ζ₀ t = c₀ := fun t ↦ by
    have h := hdrift (mkCoord t 0 0) u₁ hu₁
    rw [hαeq, hβeq, hβ0eq] at h; simp only [mkCoord_zero] at h; simp only [c₀]; linarith
  have hζeq : ∀ t : ℝ, ζ₀ t = c₀ * t + ζ₀ 0 :=
    affine_of_deriv_const (hζ₀.differentiable (by simp)) c₀ hζd
  refine ⟨c₁, c₂, ζ₀ 0, α 0, c₅, β₀ 0, c₀, fun w u hu ↦ ⟨?_, ?_⟩, fun u hu ↦ ?_⟩
  · ext i; rw [(hXY w u hu).1]; fin_cases i
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.isValue, mkCoord_two, affineGen_xi_two]
      rw [hζeq (w 0)]; ring
  · rw [(hXY w u hu).2, hαeq, hβeq, hβ0eq]; simp
  · have h := hdrift 0 u hu; rw [hαeq, hβeq, hβ0eq, hζd] at h; linarith

/-- Global (`U = Set.univ`) specialization of `eq_affineGen_of_isScalarPde3SymmetryOn_nonconst`. -/
theorem eq_affineGen_of_isScalarPde3SymmetryOn_nonconst_univ {f : ℝ → ℝ}
    (hf : ∀ u : ℝ, DifferentiableAt ℝ f u) (hnc : ∃ u₁ : ℝ, deriv f u₁ ≠ 0)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn Set.univ X (genQzkPde f)) :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₀ : ℝ,
      X = affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆ ∧
      ∀ u : ℝ, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀ := by
  obtain ⟨u₁, hne⟩ := hnc
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, heq, hode⟩ :=
    eq_affineGen_of_isScalarPde3SymmetryOn_nonconst isOpen_univ isPreconnected_univ
      (fun u _ ↦ hf u) ⟨u₁, trivial, hne⟩ hX (by simpa [fieldDom_univ] using hsym)
  refine ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, ?_, fun u ↦ hode u trivial⟩
  ext w u i
  · exact congrFun (heq w u trivial).1 i
  · exact (heq w u trivial).2

/-- Integrated spatial/field determining relations specialized to
`timeVarQzkPde (fun _ ↦ 1) lam eps` on `timeDom I`, providing the smooth `t`-functions
`(τ, σ, ζ₀, α)` and `(b_x, b₁)` for Section 5. -/
theorem timeVarQzk_det_form {I : Set ℝ} (hIo : IsOpen I) (hIne : I.Nonempty)
    (hIc : IsPreconnected I) {lam eps : ℝ → ℝ} (hlam : ∀ t ∈ I, DifferentiableAt ℝ lam t)
    (heps : ∀ t ∈ I, DifferentiableAt ℝ eps t) (hlam_ne : ∀ t ∈ I, lam t ≠ 0)
    (heps_ne : ∀ t ∈ I, eps t ≠ 0) {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (timeDom I) X (timeVarQzkPde (fun _ ↦ 1) lam eps)) :
    ∃ (τ σ ζ₀ α : ℝ → ℝ) (b_x b₁ : ℝ) (β : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ ζ₀ ∧ ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧
      (∀ w u, w 0 ∈ I → X.xi w u 0 = τ (w 0)) ∧
      (∀ w u, w 0 ∈ I → X.xi w u 1 = b_x * w 1 + b₁) ∧
      (∀ w u, w 0 ∈ I → X.xi w u 2 = σ (w 0) * w 2 + ζ₀ (w 0)) ∧
      (∀ w u, w 0 ∈ I → X.eta w u = α (w 0) * u + β w) ∧
      (∀ t ∈ I, deriv lam t * τ t + lam t * (deriv τ t - 3 * σ t) = 0) ∧
      (∀ t ∈ I, deriv eps t * τ t + eps t * (deriv τ t - 2 * b_x - σ t) = 0) ∧
      (∀ t ∈ I, α t = σ t - deriv τ t) ∧
      (∀ w, w 0 ∈ I → β w = deriv σ (w 0) * w 2 + deriv ζ₀ (w 0)) ∧
      (∀ t ∈ I, ∀ z u : ℝ,
        (deriv α t + deriv σ t) * u + deriv (deriv σ) t * z + deriv (deriv ζ₀) t = 0) := by
  have hsym' : IsScalarPde3SymmetryOn (timeDom I ∩ fieldDom Set.univ) X
      (masterQzkPde id lam eps) := by simpa [masterQzkPde_id, fieldDom_univ] using hsym
  have hD := masterDetEqs_of_symmetry hIo isOpen_univ (fun _ _ ↦ differentiableAt_id) hlam heps
    hlam_ne heps_ne hX hsym'
  let F := integrate_masterDetEqs hIo hIne hIc isOpen_univ ⟨0, trivial⟩ isPreconnected_univ hX hD
  have hα_rel : ∀ t ∈ I, F.α t = F.σ t - deriv F.τ t := fun t ht ↦ by
    have ⟨_, hB⟩ := lin_zero_coeffs (A := F.β (mkCoord t 0 0) - deriv F.ζ₀ t)
      (B := F.α t + deriv F.τ t - F.σ t) fun u ↦ by
        have h := F.drift (mkCoord t 0 0) u (by simpa using ht) trivial
        rw [deriv_id] at h
        simp only [id_eq, one_mul, mkCoord_zero, mkCoord_two, mul_zero, zero_add] at h; linarith
    linarith
  have hβ_rel : ∀ w : Fin 3 → ℝ, w 0 ∈ I → F.β w = deriv F.σ (w 0) * w 2 + deriv F.ζ₀ (w 0) :=
    fun w hw ↦ by
      have h := F.drift w 0 hw trivial; rw [deriv_id] at h
      simp only [id_eq, one_mul, mul_zero, zero_add] at h; linarith
  have hsp_congr : ∀ {g h : (Fin 3 → ℝ) → ℝ}, (∀ w, w 0 ∈ I → g w = h w) →
      ∀ i w, w 0 ∈ I → spatialPartial i g w = spatialPartial i h w := fun heq i w hw ↦
    spatialPartial_congr_nhds i (Filter.eventuallyEq_of_mem
      ((hIo.preimage (continuous_apply (0 : Fin 3))).mem_nhds hw) heq)
  have hβ2 : ∀ w : Fin 3 → ℝ, w 0 ∈ I → spatialPartial 2 F.β w = deriv F.σ (w 0) := fun w hw ↦ by
    rw [hsp_congr hβ_rel 2 w hw, spatialPartial_def]
    have h1 : (fun τ : ℝ ↦ deriv F.σ ((w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0) *
        (w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 2 +
        deriv F.ζ₀ ((w + τ • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0)) =
        fun τ ↦ deriv F.σ (w 0) * (w 2 + τ) + deriv F.ζ₀ (w 0) := by funext τ; simp
    rw [h1]; simp
  have hβ2_k : ∀ a : Fin 3, a ≠ 0 → ∀ w : Fin 3 → ℝ, w 0 ∈ I →
      spatialPartial a (spatialPartial 2 F.β) w = 0 := fun a ha w hw ↦ by
    rw [hsp_congr hβ2 a w hw, spatialPartial_def]
    have h1 : (fun τ : ℝ ↦ deriv F.σ ((w + τ • (Pi.single a (1 : ℝ) : Fin 3 → ℝ)) 0)) =
        fun _ ↦ deriv F.σ (w 0) := by funext τ; simp [Pi.single_eq_of_ne ha.symm]
    rw [h1]; simp
  have hdσ : ContDiff ℝ ∞ (deriv F.σ) := (contDiff_infty_iff_deriv.mp F.hσ).2
  have hdζ₀ : ContDiff ℝ ∞ (deriv F.ζ₀) := (contDiff_infty_iff_deriv.mp F.hζ₀).2
  have hβ0 : ∀ w : Fin 3 → ℝ, w 0 ∈ I →
      spatialPartial 0 F.β w = deriv (deriv F.σ) (w 0) * w 2 + deriv (deriv F.ζ₀) (w 0) := by
    intro w hw; rw [hsp_congr hβ_rel 0 w hw, spatialPartial_def]
    simpa using deriv_lin_comb_at_zero (hdσ.differentiable (by simp))
      (hdζ₀.differentiable (by simp)) (w 0) (w 2)
  refine ⟨F.τ, F.σ, F.ζ₀, F.α, F.b_x, F.b₁, F.β, F.hτ, F.hσ, F.hζ₀, F.hα, F.hβ,
    fun w u hw ↦ F.xi0_eq w u hw trivial, fun w u hw ↦ F.xi1_eq w u hw trivial,
    fun w u hw ↦ F.xi2_eq w u hw trivial, fun w u hw ↦ F.eta_eq w u hw trivial,
    F.disp_lam, F.disp_eps, hα_rel, hβ_rel, fun t ht z u ↦ ?_⟩
  have h := F.pde_eta (mkCoord t 0 z) u (by simpa using ht) trivial
  rw [hβ0 _ (by simpa using ht), hβ2 _ (by simpa using ht),
    hsp_congr (hβ2_k 2 (by decide)) 2 _ (by simpa using ht),
    hsp_congr (hβ2_k 1 (by decide)) 1 _ (by simpa using ht)] at h
  simp only [spatialPartial_const, mkCoord_zero, mkCoord_two, id_eq, mul_zero, add_zero] at h
  linarith

end Papers.arxiv_2107_01647
