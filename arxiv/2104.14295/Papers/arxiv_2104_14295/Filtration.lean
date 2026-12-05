module

/- Source paper attribution (adapted work):
   Adapted from: Żywilla Fechner, Eszter Gselmann, and László Székelyhidi,
   "Moment functions and exponential monomials on commutative hypergroups",
   arXiv:2104.14295 (2021-04-29), https://arxiv.org/abs/2104.14295.
   Copyright (c) 2021 Żywilla Fechner, Eszter Gselmann, László Székelyhidi.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.Variety

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Nilpotent Translation Filtration on Commutative Hypergroups

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
nilpotent translation filtration associated to an exponential `m : C(X, ℂ)` inside a hypergroup
variety `V : Hypergroup.Variety X`, supporting the proof of Theorem `` in Żywilla
Fechner, Eszter Gselmann, and László Székelyhidi, *Moment functions and exponential monomials on
commutative hypergroups*, `arXiv:2104.14295` (`2021-04-29`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2104_14295.nilpFiltration`: recursive filtration `F 0 = ⊥`,
  `F (k + 1) = {f ∈ V | ∀ y, translate y f - m y • f ∈ F k}`.
* `Papers.arxiv_2104_14295.nilpFiltration_one_eq_span`,
  `Papers.arxiv_2104_14295.nilpFiltration_two_eq_sup`: explicit descriptions of levels `1` and `2`
  as `ℂ ∙ m` and `ℂ ∙ m ⊔ mSineSubmodule V m`.
* `Papers.arxiv_2104_14295.finrank_nilpFiltration_one`,
  `Papers.arxiv_2104_14295.finrank_nilpFiltration_two`: dimensions `1` and `2` at levels `1` and
  `2` when `mSineSubmodule V m` has dimension `1`.
* `Papers.arxiv_2104_14295.finrank_nilpFiltration_succ_le`,
  `Papers.arxiv_2104_14295.nilpFiltration_lt_succ_of_lt`,
  `Papers.arxiv_2104_14295.nilpFiltration_finrank_eq`,
  `Papers.arxiv_2104_14295.finrank_nilpFiltration_eq_of_le`: unit dimension growth, strict
  ascension, exhaustion at `Module.finrank ℂ V.toSubmodule`, and exact dimension `k` for
  `k ≤ Module.finrank ℂ V.toSubmodule`.

## Source correspondence

* `main.tex` (`arXiv:2104.14295`):
  * Section 2, Proof of Theorem `` (lines 163–344): filtration structure and
    dimension growth up to `Module.finrank ℂ (variety φ).toSubmodule`.
-/

public section

namespace Papers.arxiv_2104_14295

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib PaperLib.Hypergroup

/-! ### Nilpotent translation filtration -/

section Filtration

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Hypergroup X]

/-- The nilpotent translation filtration `nilpFiltration V m k` of a variety `V` relative to `m`,
defined recursively by `F 0 = ⊥` and
`F (k + 1) = {f ∈ V | ∀ y : X, translate y f - m y • f ∈ F k}`. -/
noncomputable def nilpFiltration (V : Variety X) (m : C(X, ℂ)) : ℕ → Submodule ℂ C(X, ℂ)
  | 0 => ⊥
  | k + 1 =>
    { carrier :=
        {f : C(X, ℂ) | f ∈ V ∧ ∀ y : X, translate y f - m y • f ∈ nilpFiltration V m k}
      zero_mem' := ⟨zero_mem V, fun _ ↦ by
        rw [translate_zero, smul_zero, sub_zero]; exact zero_mem _⟩
      add_mem' := fun h₁ h₂ ↦ ⟨add_mem h₁.1 h₂.1, fun y ↦ by
        rw [translate_add, smul_add, add_sub_add_comm]; exact add_mem (h₁.2 y) (h₂.2 y)⟩
      smul_mem' := fun c _ hf ↦ ⟨SMulMemClass.smul_mem c hf.1, fun y ↦ by
        rw [translate_smul, smul_comm (m y), ← smul_sub]; exact Submodule.smul_mem _ c (hf.2 y)⟩ }

/-- Definitional unfolding of `nilpFiltration` at `0`. -/
@[simp, grind =] theorem nilpFiltration_zero (V : Variety X) (m : C(X, ℂ)) :
    nilpFiltration V m 0 = ⊥ := by rfl

/-- Membership characterization for `nilpFiltration` at `k + 1`. -/
@[simp, grind =] theorem mem_nilpFiltration_succ {V : Variety X} {m : C(X, ℂ)} {k : ℕ}
    {f : C(X, ℂ)} : f ∈ nilpFiltration V m (k + 1) ↔
      f ∈ V ∧ ∀ y : X, translate y f - m y • f ∈ nilpFiltration V m k := by rfl

/-- Every level of `nilpFiltration V m` is contained in `V.toSubmodule`. -/
theorem nilpFiltration_le_variety (V : Variety X) (m : C(X, ℂ)) :
    ∀ k : ℕ, nilpFiltration V m k ≤ V.toSubmodule := by
  intro k
  cases k with
  | zero => exact bot_le
  | succ _ => exact fun _ hf ↦ hf.1

/-- The nilpotent translation filtration is monotone in the level `k`. -/
theorem nilpFiltration_monotone (V : Variety X) (m : C(X, ℂ)) : Monotone (nilpFiltration V m) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact bot_le
  | succ _ ih => exact fun _ hf ↦ ⟨hf.1, fun y ↦ ih (hf.2 y)⟩

/-- Every level of `nilpFiltration V m` is invariant under hypergroup translation `translate y`. -/
theorem translate_mem_nilpFiltration {V : Variety X} {m : C(X, ℂ)} :
    ∀ (k : ℕ) (y : X) {f : C(X, ℂ)},
      f ∈ nilpFiltration V m k → translate y f ∈ nilpFiltration V m k := by
  intro k y f hf
  cases k with
  | zero =>
    rw [nilpFiltration_zero, Submodule.mem_bot] at hf; rw [hf, translate_zero]; exact zero_mem _
  | succ k =>
    simpa [sub_add_cancel] using add_mem
      (nilpFiltration_monotone V m (Nat.le_succ k) (hf.2 y)) (Submodule.smul_mem _ (m y) hf)

/-- Level `1` of `nilpFiltration V m` is `ℂ ∙ m` whenever `m` is exponential and lies in `V`. -/
theorem nilpFiltration_one_eq_span {V : Variety X} {m : C(X, ℂ)}
    (hm : IsExponential m) (hmV : m ∈ V) : nilpFiltration V m 1 = Submodule.span ℂ {m} := by
  refine le_antisymm ?_ ?_
  · intro f hf; rw [mem_nilpFiltration_succ, nilpFiltration_zero] at hf
    have hfeq : f = f idElem • m := by
      ext y; have hy := DFunLike.congr_fun ((Submodule.mem_bot ℂ).mp (hf.2 y)) idElem
      simp only [ContinuousMap.sub_apply, translate_apply, convEval_idElem_left,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply, sub_eq_zero] at hy
      rw [ContinuousMap.smul_apply, smul_eq_mul, hy, mul_comm]
    exact hfeq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_nilpFiltration_succ]
    exact ⟨hmV, fun y ↦ by rw [nilpFiltration_zero, Submodule.mem_bot, hm.translate_eq y, sub_self]⟩

/-- Level `2` of `nilpFiltration V m` equals `ℂ ∙ m ⊔ mSineSubmodule V m`. -/
theorem nilpFiltration_two_eq_sup {V : Variety X} {m : C(X, ℂ)}
    (hm : IsExponential m) (hmV : m ∈ V) :
    nilpFiltration V m 2 = Submodule.span ℂ {m} ⊔ mSineSubmodule V m := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro f hf; rw [mem_nilpFiltration_succ, nilpFiltration_one_eq_span hm hmV] at hf
    let s : C(X, ℂ) := f - f idElem • m
    have hs_id : s idElem = 0 := by simp [s, hm.apply_idElem]
    have hs_mem : s ∈ mSineSubmodule V m := by
      refine mem_mSineSubmodule_iff.mpr ⟨sub_mem hf.1 (SMulMemClass.smul_mem _ hmV), fun x y ↦ ?_⟩
      have htr : translate y s - m y • s = translate y f - m y • f := by
        simp only [s, translate_sub, translate_smul, smul_sub, hm.translate_eq y,
          smul_comm (m y) (f idElem) m]; abel
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htr ▸ hf.2 y)
      have hid := DFunLike.congr_fun hc.symm idElem
      simp only [ContinuousMap.sub_apply, translate_apply, convEval_idElem_left,
        ContinuousMap.smul_apply, smul_eq_mul, hs_id, mul_zero, sub_zero, hm.apply_idElem,
        mul_one] at hid
      have hx := DFunLike.congr_fun hc.symm x
      simp only [ContinuousMap.sub_apply, translate_apply, ContinuousMap.smul_apply,
        smul_eq_mul, sub_eq_iff_eq_add] at hx; rw [hx, hid]; ring
    exact (show f = f idElem • m + s by simp [s]) ▸
      Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hs_mem
  · rw [← nilpFiltration_one_eq_span hm hmV]; exact nilpFiltration_monotone V m (by omega)
  · intro s hs; rw [mem_mSineSubmodule_iff] at hs
    rw [mem_nilpFiltration_succ, nilpFiltration_one_eq_span hm hmV]
    refine ⟨hs.1, fun y ↦ ?_⟩; rw [hs.2.translate_eq y, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- For an exponential `m`, `ℂ ∙ m` and `mSineSubmodule V m` are disjoint. -/
theorem disjoint_span_mSineSubmodule {V : Variety X} {m : C(X, ℂ)} (hm : IsExponential m) :
    Disjoint (Submodule.span ℂ {m}) (mSineSubmodule V m) := by
  rw [Submodule.disjoint_def]; intro f hfm hfs
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hfm
  have hid := (mem_mSineSubmodule_iff.mp hfs).2.apply_idElem hm
  rw [ContinuousMap.smul_apply, smul_eq_mul, hm.apply_idElem, mul_one] at hid; simp [hid]

/-- Dimension `1` of `nilpFiltration V m 1` when `m ∈ V` is exponential. -/
theorem finrank_nilpFiltration_one {V : Variety X} {m : C(X, ℂ)}
    (hm : IsExponential m) (hmV : m ∈ V) : Module.finrank ℂ (nilpFiltration V m 1) = 1 := by
  rw [nilpFiltration_one_eq_span hm hmV, finrank_span_singleton hm.ne_zero]

/-- Dimension `2` of `nilpFiltration V m 2` when `m ∈ V` is exponential and `mSineSubmodule V m`
is one-dimensional. -/
theorem finrank_nilpFiltration_two {V : Variety X} {m : C(X, ℂ)} (hm : IsExponential m)
    (hmV : m ∈ V) (hsine : Module.finrank ℂ (mSineSubmodule V m) = 1) :
    Module.finrank ℂ (nilpFiltration V m 2) = 2 := by
  have _ : FiniteDimensional ℂ (Submodule.span ℂ {m}) := inferInstance
  have _ : FiniteDimensional ℂ (mSineSubmodule V m) := Module.finite_of_finrank_eq_succ hsine
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {m}) (mSineSubmodule V m)
  rw [(disjoint_span_mSineSubmodule hm).eq_bot, finrank_bot, add_zero,
    ← nilpFiltration_two_eq_sup hm hmV, finrank_span_singleton hm.ne_zero, hsine] at hsum
  exact hsum

end Filtration

/-! ### Commutative hypergroup filtration growth and exhaustion -/

section CommFiltration

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]

private noncomputable def shiftOp (m : C(X, ℂ)) (y : X) : C(X, ℂ) →ₗ[ℂ] C(X, ℂ) :=
  translateLinearMap y - m y • LinearMap.id

private lemma shiftOp_comm (m : C(X, ℂ)) (y z : X) : Commute (shiftOp m y) (shiftOp m z) := by
  ext f x; simp only [mul_apply_eq_comp, shiftOp, LinearMap.sub_apply, translateLinearMap_apply,
    LinearMap.smul_apply, LinearMap.id_apply, translate_sub, translate_smul, smul_sub,
    translate_comm y z f, smul_comm (m y) (m z)]; abel_nf

private lemma shiftOp_pow_mem_zero {V : Variety X} {m : C(X, ℂ)} (y : X) :
    ∀ (k : ℕ) {f : C(X, ℂ)}, f ∈ nilpFiltration V m k → ((shiftOp m y) ^ k) f = 0
  | 0, f, hf => by rw [nilpFiltration_zero, Submodule.mem_bot] at hf; simpa using hf
  | k + 1, _, hf => by rw [pow_succ, mul_apply_eq_comp]; exact shiftOp_pow_mem_zero y k (hf.2 y)

private lemma exists_base_sine_of_finrank_eq_one {V : Variety X} {m : C(X, ℂ)}
    (hsine : Module.finrank ℂ (mSineSubmodule V m) = 1) :
    ∃ s : C(X, ℂ),
      s ∈ mSineSubmodule V m ∧ s ≠ 0 ∧ mSineSubmodule V m = Submodule.span ℂ {s} := by
  have hne : mSineSubmodule V m ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hsine; omega
  obtain ⟨s, hs_mem, hs_ne⟩ := (Submodule.ne_bot_iff _).mp hne
  have _ : FiniteDimensional ℂ (mSineSubmodule V m) := Module.finite_of_finrank_eq_succ hsine
  exact ⟨s, hs_mem, hs_ne, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs_mem))
    (by rw [finrank_span_singleton hs_ne, hsine])).symm⟩

private lemma mem_nilpFiltration_iff_eval_pow_shiftOp {V : Variety X} {m s : C(X, ℂ)}
    (hm : IsExponential m) (hmV : m ∈ V) (hs_mem : s ∈ mSineSubmodule V m)
    (hsp : mSineSubmodule V m = Submodule.span ℂ {s}) {y₀ : X} (hy₀ : s y₀ ≠ 0) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (f : C(X, ℂ)), f ∈ nilpFiltration V m (k + 1) →
      (f ∈ nilpFiltration V m k ↔ ((shiftOp m y₀ ^ k) f) idElem = 0)
  | 0, hk, _, _ => by omega
  | 1, _, f, hf => ⟨fun hfk ↦ by rw [shiftOp_pow_mem_zero y₀ 1 hfk]; rfl, fun heval ↦ by
      rw [nilpFiltration_two_eq_sup hm hmV] at hf
      obtain ⟨g, hg, s', hs', rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hs')
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hg
      have hact : ((shiftOp m y₀ ^ 1) (d • m + c • s)) idElem = c * s y₀ := by
        simp only [pow_one, map_add, map_smul, shiftOp, LinearMap.sub_apply,
          translateLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, hm.translate_eq y₀,
          sub_self, smul_zero, zero_add, (mem_mSineSubmodule_iff.mp hs_mem).2.translate_eq y₀,
          add_sub_cancel_left]
        simp [hm.apply_idElem]
      rw [hact, mul_eq_zero] at heval; rcases heval with rfl | h0
      · rw [zero_smul, add_zero, nilpFiltration_one_eq_span hm hmV]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact absurd h0 hy₀⟩
  | k + 2, _, f, hf => by
    have ih := mem_nilpFiltration_iff_eval_pow_shiftOp hm hmV hs_mem hsp hy₀ (k + 1) (by omega)
    refine ⟨fun hfk ↦ by rw [shiftOp_pow_mem_zero y₀ (k + 2) hfk]; rfl, fun heval ↦ ?_⟩
    have heval' : ((shiftOp m y₀ ^ (k + 1)) (shiftOp m y₀ f)) idElem = 0 := by
      simpa [pow_succ, mul_apply_eq_comp] using heval
    have hy₀_fk : shiftOp m y₀ f ∈ nilpFiltration V m (k + 1) := (ih _ (hf.2 y₀)).mpr heval'
    refine ⟨hf.1, fun y ↦ (ih _ (hf.2 y)).mpr ?_⟩
    have hcomm : shiftOp m y₀ (shiftOp m y f) = shiftOp m y (shiftOp m y₀ f) := by
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun (shiftOp_comm m y₀ y).eq f
    have hy₀_y : shiftOp m y (shiftOp m y₀ f) ∈ nilpFiltration V m k := hy₀_fk.2 y
    change ((shiftOp m y₀ ^ (k + 1)) (shiftOp m y f)) idElem = 0
    rw [pow_succ, mul_apply_eq_comp, hcomm, shiftOp_pow_mem_zero y₀ k hy₀_y]; rfl

/-- Each step `k ≥ 1` of the nilpotent filtration increases dimension by at most `1` when
`mSineSubmodule V m` is one-dimensional. -/
theorem finrank_nilpFiltration_succ_le {V : Variety X} {m : C(X, ℂ)}
    [FiniteDimensional ℂ V.toSubmodule] (hm : IsExponential m) (hmV : m ∈ V)
    (hsine : Module.finrank ℂ (mSineSubmodule V m) = 1) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (nilpFiltration V m (k + 1)) ≤
      Module.finrank ℂ (nilpFiltration V m k) + 1 := by
  obtain ⟨s, hs_mem, hs_ne, hsp⟩ := exists_base_sine_of_finrank_eq_one hsine
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, s y₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hs_ne (DFunLike.ext _ _ h0)
  let evalOp : nilpFiltration V m (k + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ((shiftOp m y₀ ^ k) g.1) idElem
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hker : LinearMap.ker evalOp =
      (nilpFiltration V m k).comap (nilpFiltration V m (k + 1)).subtype := by
    ext g; exact (mem_nilpFiltration_iff_eval_pow_shiftOp hm hmV hs_mem hsp hy₀ k hk g.1 g.2).symm
  have _ : FiniteDimensional ℂ (nilpFiltration V m (k + 1)) :=
    FiniteDimensional.of_injective (Submodule.inclusion (nilpFiltration_le_variety V m (k + 1)))
      (Submodule.inclusion_injective _)
  have hsum := LinearMap.finrank_range_add_finrank_ker evalOp
  have hker_dim : Module.finrank ℂ (LinearMap.ker evalOp) =
      Module.finrank ℂ (nilpFiltration V m k) := by
    rw [hker]
    exact LinearEquiv.finrank_eq
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
        invFun := fun x ↦ ⟨⟨x.1, nilpFiltration_monotone V m (Nat.le_succ k) x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange_le : Module.finrank ℂ (LinearMap.range evalOp) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range evalOp)
  omega

private noncomputable def invtSubvariety (V : Variety X) [FiniteDimensional ℂ V.toSubmodule]
    (P : Submodule ℂ V.toSubmodule) (hP : ∀ z : X, ∀ v ∈ P, V.translateRestrict z v ∈ P) :
    Variety X where
  toSubmodule := P.map V.toSubmodule.subtype
  isClosed' := by
    have _ : FiniteDimensional ℂ (P.map V.toSubmodule.subtype) :=
      (Submodule.equivMapOfInjective V.toSubmodule.subtype
        (Submodule.injective_subtype _) P).finiteDimensional
    exact (P.map V.toSubmodule.subtype).isClosed_of_finiteDimensional
  translate_mem' z _ hf := by
    rw [Submodule.mem_map] at hf ⊢; obtain ⟨v, hv, rfl⟩ := hf
    exact ⟨V.translateRestrict z v, hP z v hv, rfl⟩

private lemma nilpotent_shift_on_expMonomial_variety {V : Variety X}
    [FiniteDimensional ℂ V.toSubmodule] {m : C(X, ℂ)} (hm : IsExponential m) (hmV : m ∈ V)
    (huniq : ∀ m' : C(X, ℂ), IsExponential m' → m' ∈ V → m' = m) (y : X) :
    (V.translateRestrict y - m y • (1 : Module.End ℂ V.toSubmodule)) ^
      (Module.finrank ℂ V.toSubmodule) = 0 := by
  let d := Module.finrank ℂ V.toSubmodule
  let T : X → Module.End ℂ V.toSubmodule := V.translateRestrict
  have _ : Nontrivial V.toSubmodule := ⟨⟨⟨m, hmV⟩, 0, fun h ↦ hm.ne_zero (congrArg Subtype.val h)⟩⟩
  have hR_bot : (T y).genEigenrange (m y) d = ⊥ := by
    by_contra hne
    let R₀ := (T y).genEigenrange (m y) d
    have hR_inv : ∀ z : X, ∀ v ∈ R₀, T z v ∈ R₀ := fun z v hv ↦ by
      dsimp only [R₀] at hv ⊢; rw [Module.End.genEigenrange_nat, LinearMap.mem_range] at hv ⊢
      obtain ⟨w, rfl⟩ := hv
      have hc : Commute ((T y - m y • (1 : Module.End ℂ V.toSubmodule)) ^ d) (T z) :=
        ((V.commute_translateRestrict y z).sub_left
          (Algebra.commute_algebraMap_left (m y) (T z))).pow_left d
      exact ⟨T z w, LinearMap.congr_fun hc.eq w⟩
    let V₂ : Variety X := invtSubvariety V R₀ hR_inv
    have hV₂_le : V₂ ≤ V := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2
    have _ : FiniteDimensional ℂ V₂.toSubmodule :=
      FiniteDimensional.of_injective (Submodule.inclusion hV₂_le) (Submodule.inclusion_injective _)
    have hV₂_ne : V₂ ≠ ⊥ := fun hbot ↦ hne <| (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
      have hmem : v.1 ∈ V₂ := ⟨v, hv, rfl⟩
      rw [hbot, Variety.mem_bot] at hmem; exact Subtype.ext hmem
    obtain ⟨m', hm'_mem, hm'_exp⟩ := V₂.exists_isExponential_of_ne_bot hV₂_ne
    rw [huniq m' hm'_exp (hV₂_le hm'_mem)] at hm'_mem
    obtain ⟨v, hvR, hveq⟩ := hm'_mem; rw [show v = ⟨m, hmV⟩ from Subtype.ext hveq] at hvR
    have hvK : (⟨m, hmV⟩ : V.toSubmodule) ∈ (T y).genEigenspace (m y) d := by
      rw [Module.End.genEigenspace_nat, LinearMap.mem_ker]
      have h1 : (T y - m y • (1 : Module.End ℂ V.toSubmodule)) ⟨m, hmV⟩ = 0 :=
        Subtype.ext (by simpa [T, sub_eq_zero] using hm.translate_eq y)
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero
        (Module.finrank_pos (R := ℂ) (M := V.toSubmodule)).ne'
      dsimp only [d]; rw [hd', pow_succ, mul_apply_eq_comp, h1, map_zero]
    exact hm.ne_zero (congrArg Subtype.val <| Submodule.disjoint_def.mp
      (Module.End.generalized_eigenvec_disjoint_range_ker (T y) (m y)) _ hvR hvK)
  have hK_top : (T y).genEigenspace (m y) d = ⊤ := by
    let eR :=
      LinearEquiv.ofEq _ _ (Module.End.genEigenrange_nat (f := T y) (μ := m y) (k := d))
    let eK :=
      LinearEquiv.ofEq _ _ (Module.End.genEigenspace_nat (f := T y) (μ := m y) (k := d))
    have hsum := LinearMap.finrank_range_add_finrank_ker
      ((T y - m y • (1 : Module.End ℂ V.toSubmodule)) ^ d)
    rw [← eR.finrank_eq, ← eK.finrank_eq, hR_bot, finrank_bot, zero_add] at hsum
    exact Submodule.eq_top_of_finrank_eq hsum
  exact LinearMap.ext fun v ↦ by
    have hv : v ∈ (T y).genEigenspace (m y) d := hK_top ▸ Submodule.mem_top
    rw [Module.End.genEigenspace_nat, LinearMap.mem_ker] at hv; exact hv

/-- If `nilpFiltration V m k < V.toSubmodule`, then `nilpFiltration V m (k + 1)` strictly enlarges
`nilpFiltration V m k` when every exponential in `V` equals `m`. -/
theorem nilpFiltration_lt_succ_of_lt {V : Variety X} [FiniteDimensional ℂ V.toSubmodule]
    {m : C(X, ℂ)} (hm : IsExponential m) (hmV : m ∈ V)
    (huniq : ∀ m' : C(X, ℂ), IsExponential m' → m' ∈ V → m' = m)
    {k : ℕ} (hlt : nilpFiltration V m k < V.toSubmodule) :
    nilpFiltration V m k < nilpFiltration V m (k + 1) := by
  refine lt_of_le_of_ne (nilpFiltration_monotone V m (Nat.le_succ k)) fun heq ↦ ?_
  let K : Submodule ℂ V.toSubmodule := (nilpFiltration V m k).comap V.toSubmodule.subtype
  have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hlt.ne <| le_antisymm hlt.le
    fun f hfV ↦ show (⟨f, hfV⟩ : V.toSubmodule) ∈ K from htop ▸ Submodule.mem_top
  let D : X → Module.End ℂ V.toSubmodule :=
    fun y ↦ V.translateRestrict y - m y • (1 : Module.End ℂ V.toSubmodule)
  have hK_inv : ∀ y : X, K ≤ K.comap (D y) := fun y _ hv ↦
    sub_mem (translate_mem_nilpFiltration k y hv) (Submodule.smul_mem _ (m y) hv)
  let Q := V.toSubmodule ⧸ K
  have _ : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hK_lt.ne
  have _ : FiniteDimensional ℂ Q := inferInstance
  let DQ : X → Module.End ℂ Q := fun y ↦ K.mapQ K (D y) (hK_inv y)
  have hcomm : Pairwise fun y z : X ↦ Commute (DQ y) (DQ z) := fun y z _ ↦
    LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K q
      change Submodule.Quotient.mk (D y (D z v)) = Submodule.Quotient.mk (D z (D y v))
      congr 1; apply Subtype.ext
      simp only [D, Variety.coe_translateRestrict_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, Submodule.coe_sub, SetLike.val_smul, translate_sub, translate_smul,
        smul_sub, translate_comm y z v.1, smul_comm (m y) (m z)]; abel
  obtain ⟨χ, q, hq_ne, hq_eig⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed DQ hcomm
  have hχ0 : ∀ y : X, χ y = 0 := fun y ↦ by
    have hpow : DQ y ^ (Module.finrank ℂ V.toSubmodule) = 0 := LinearMap.ext fun r ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective K r
      rw [← K.mapQ_pow (hK_inv y) (Module.finrank ℂ V.toSubmodule), Submodule.mapQ_apply,
        LinearMap.congr_fun (nilpotent_shift_on_expMonomial_variety hm hmV huniq y) w]; rfl
    have hpow_eig : (DQ y ^ (Module.finrank ℂ V.toSubmodule)) q =
        (χ y ^ (Module.finrank ℂ V.toSubmodule)) • q := by
      induction (Module.finrank ℂ V.toSubmodule) with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
          Module.End.mem_eigenspace_iff.mp (hq_eig y), smul_smul, pow_succ]
    rw [hpow, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hpow_eig
    rcases hpow_eig with h0 | hq0
    · exact eq_zero_of_pow_eq_zero h0
    · exact absurd hq0 hq_ne
  obtain ⟨v, hv_eq⟩ := Submodule.Quotient.mk_surjective K q
  have hv_notK : v.1 ∉ nilpFiltration V m k := fun hvK ↦
    hq_ne (by rw [← hv_eq, Submodule.Quotient.mk_eq_zero]; exact hvK)
  have hv_succ : v.1 ∈ nilpFiltration V m (k + 1) := ⟨v.2, fun y ↦ by
    have hy := Module.End.mem_eigenspace_iff.mp (hq_eig y)
    rw [hχ0 y, zero_smul, ← hv_eq] at hy; exact (Submodule.Quotient.mk_eq_zero K).mp hy⟩
  exact hv_notK (heq ▸ hv_succ)

/-- `nilpFiltration V m` exhausts `V.toSubmodule` at `Module.finrank ℂ V.toSubmodule`. -/
theorem nilpFiltration_finrank_eq {V : Variety X} [FiniteDimensional ℂ V.toSubmodule]
    {m : C(X, ℂ)} (hm : IsExponential m) (hmV : m ∈ V)
    (huniq : ∀ m' : C(X, ℂ), IsExponential m' → m' ∈ V → m' = m) :
    nilpFiltration V m (Module.finrank ℂ V.toSubmodule) = V.toSubmodule := by
  have hstep : ∀ k : ℕ, nilpFiltration V m k = V.toSubmodule ∨
      k ≤ Module.finrank ℂ (nilpFiltration V m k) := fun k ↦ by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with heq | hle
      · left; exact le_antisymm (nilpFiltration_le_variety V m (k + 1))
          (heq ▸ nilpFiltration_monotone V m (Nat.le_succ k))
      · rcases eq_or_lt_of_le (nilpFiltration_le_variety V m k) with heq | hlt
        · left; exact le_antisymm (nilpFiltration_le_variety V m (k + 1))
            (heq ▸ nilpFiltration_monotone V m (Nat.le_succ k))
        · right
          have hlt_succ := nilpFiltration_lt_succ_of_lt hm hmV huniq hlt
          have _ : FiniteDimensional ℂ (nilpFiltration V m (k + 1)) :=
            FiniteDimensional.of_injective
              (Submodule.inclusion (nilpFiltration_le_variety V m (k + 1)))
              (Submodule.inclusion_injective _)
          have := Submodule.finrank_lt_finrank_of_lt hlt_succ; omega
  rcases hstep (Module.finrank ℂ V.toSubmodule) with heq | hle
  · exact heq
  · exact Submodule.eq_of_le_of_finrank_eq
      (nilpFiltration_le_variety V m (Module.finrank ℂ V.toSubmodule))
      (le_antisymm (Submodule.finrank_mono (nilpFiltration_le_variety V m _)) hle)

/-- For every `k ≤ Module.finrank ℂ V.toSubmodule`, `nilpFiltration V m k` has dimension `k`
when every exponential in `V` equals `m` and `mSineSubmodule V m` is one-dimensional. -/
theorem finrank_nilpFiltration_eq_of_le {V : Variety X} [FiniteDimensional ℂ V.toSubmodule]
    {m : C(X, ℂ)} (hm : IsExponential m) (hmV : m ∈ V)
    (huniq : ∀ m' : C(X, ℂ), IsExponential m' → m' ∈ V → m' = m)
    (hsine : Module.finrank ℂ (mSineSubmodule V m) = 1) :
    ∀ {k : ℕ}, k ≤ Module.finrank ℂ V.toSubmodule →
      Module.finrank ℂ (nilpFiltration V m k) = k := by
  have hup : ∀ k : ℕ, 1 ≤ k → Module.finrank ℂ (nilpFiltration V m k) ≤ k := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [finrank_nilpFiltration_one hm hmV]
      · have := finrank_nilpFiltration_succ_le hm hmV hsine hkpos; have := ih hkpos; omega
  intro k hk; rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [nilpFiltration_zero, finrank_bot]
  have htop := hup k hkpos
  have hgap : ∀ r : ℕ, k ≤ r → r ≤ Module.finrank ℂ V.toSubmodule →
      Module.finrank ℂ (nilpFiltration V m r) ≤
        Module.finrank ℂ (nilpFiltration V m k) + (r - k) := by
    intro r hkr _
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · simp
      · have := finrank_nilpFiltration_succ_le hm hmV hsine (by omega : 1 ≤ r)
        have := ih (Nat.lt_succ_iff.mp hlt); omega
  have hbot := hgap (Module.finrank ℂ V.toSubmodule) hk le_rfl
  rw [nilpFiltration_finrank_eq hm hmV huniq] at hbot; omega

end CommFiltration

end Papers.arxiv_2104_14295
