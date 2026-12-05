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

public import Papers.arxiv_2104_14295.Filtration

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Moment Functions and Exponential Monomials: Main Theorem

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
main theorem of Żywilla Fechner, Eszter Gselmann, and László Székelyhidi, *Moment functions and
exponential monomials on commutative hypergroups*, `arXiv:2104.14295` (`2021-04-29`,
`main.tex`): for an exponential `m : C(X, ℂ)` and an
`m`-exponential monomial `φ : C(X, ℂ)` on a locally compact commutative hypergroup `X` with
`Module.finrank ℂ (mSineSubmodule (variety φ) m) = 1`, `(variety φ).toSubmodule` equals the
`ℂ`-linear span of generalized moment functions in `variety φ`.

The nilpotent translation filtration `Papers.arxiv_2104_14295.nilpFiltration` is developed in
`Papers.arxiv_2104_14295.Filtration`; concrete real-line intended-domain witnesses and the
arbitrary-basis proof-step counterexample reside in `Papers.arxiv_2104_14295.RealWitnesses`.

## Main declarations

* `Papers.arxiv_2104_14295.expMonomial_variety_eq_span_momentFun`: main theorem equating
  `(variety φ).toSubmodule` with the `ℂ`-linear span of generalized moment functions in
  `variety φ`.
* `Papers.arxiv_2104_14295.expMonomial_variety_eq_sInf_momentFun`: lattice formulation
  characterizing `variety φ` as the infimum of all varieties containing the generalized moment
  functions in `variety φ`.
* `Papers.arxiv_2104_14295.expMonomial_mem_span_momentFun`: membership corollary for `φ`.

## Source correspondence

* `main.tex` (`arXiv:2104.14295`):
  * Section 2, Theorem 2.1 (``, lines 159–161):
    `Papers.arxiv_2104_14295.expMonomial_variety_eq_span_momentFun`,
    `Papers.arxiv_2104_14295.expMonomial_variety_eq_sInf_momentFun`,
    `Papers.arxiv_2104_14295.expMonomial_mem_span_momentFun`.
  * Proof of Theorem 2.1 (lines 163–344): constructed inductively along
    `Papers.arxiv_2104_14295.nilpFiltration`.
-/

public section

namespace Papers.arxiv_2104_14295

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib PaperLib.Hypergroup

section Helpers

private lemma sum_apply_c {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (g : ι → C(X, ℂ)) (x : X) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma sum_range_eq_sum_fin_ite {m k : ℕ} (hm : m ≤ k) (g : ℕ → ℂ) :
    (∑ j ∈ Finset.range m, g j) = ∑ j : Fin k, if j.1 < m then g j.1 else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ g t) m]
  let e : Fin m → Fin k := fun t ↦ ⟨t.1, lt_of_lt_of_le t.isLt hm⟩
  have he : Function.Injective e := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
  have himg : (∑ j ∈ Finset.univ.image e, if j.1 < m then g j.1 else 0) = ∑ t : Fin m, g t.1 := by
    rw [Finset.sum_image (g := e) (fun _ _ _ _ h ↦ he h)]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [e, t.isLt]
  rw [← himg, Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  intro j _ hj; simp [show ¬ j.1 < m from fun hlt ↦
    hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]

end Helpers

/-! ### Generalized moment sequence construction -/

section MomentHelpers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]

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

private lemma convEval_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → C(X, ℂ))
    (x y : X) : convEval (∑ i ∈ s, c i • g i) x y = ∑ i ∈ s, c i * convEval (g i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma sum_range_add_shift_eq_fin_ite {r k m : ℕ} (hm : r + m + 1 ≤ k) (g : ℕ → ℂ) :
    (∑ t ∈ Finset.range m, g (r + t + 1)) =
      ∑ i : Fin k, if r < i.1 ∧ i.1 ≤ r + m then g i.1 else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ g (r + t + 1)) m]
  let e : Fin m → Fin k := fun t ↦ ⟨r + t.1 + 1, by omega⟩
  have he : Function.Injective e := fun _ _ hab ↦
    Fin.ext (by have := congrArg (Fin.val : Fin k → ℕ) hab; simp only [e] at this; omega)
  have himg : (∑ i ∈ Finset.univ.image e, if r < i.1 ∧ i.1 ≤ r + m then g i.1 else 0) =
      ∑ t : Fin m, g (r + t.1 + 1) := by
    rw [Finset.sum_image (g := e) (fun _ _ _ _ h ↦ he h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h2 : (e t).1 ≤ r + m := by simp [e]
    simp [e, h2]
  rw [← himg, Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  intro i _ hinot
  simp [show ¬ (r < i.1 ∧ i.1 ≤ r + m) from fun ⟨hlt, hle⟩ ↦ hinot (Finset.mem_image.mpr
    ⟨⟨i.1 - r - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [e]; omega)⟩)]

private lemma linearIndependent_of_filtration {V : Variety X} {m : C(X, ℂ)} {f : ℕ → C(X, ℂ)} :
    ∀ k : ℕ, (∀ i < k, f i ∈ nilpFiltration V m (i + 1) ∧ f i ∉ nilpFiltration V m i) →
      LinearIndependent ℂ (fun i : Fin k ↦ f i.1)
  | 0, _ => linearIndependent_empty_type
  | k + 1, hf => by
    have ih := linearIndependent_of_filtration k fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have hnot : f k ∉ Submodule.span ℂ (Set.range fun i : Fin k ↦ f i.1) := fun hmem ↦
      (hf k (Nat.lt_succ_self k)).2 <| (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩; exact nilpFiltration_monotone V m i.isLt
          (hf i.1 (Nat.lt_succ_of_lt i.isLt)).1)) hmem
    rw [Fintype.linearIndependent_iff] at ih ⊢; intro g hg i
    have hgk : g (Fin.last k) = 0 := by
      by_contra hne
      have hsum : (∑ j : Fin k, g j.castSucc • f j.1) + g (Fin.last k) • f k = 0 := by
        simpa [Fin.sum_univ_castSucc] using hg
      have hfk : f k = ∑ j : Fin k, (-(g (Fin.last k))⁻¹ * g j.castSucc) • f j.1 := by
        have h2 := congrArg ((g (Fin.last k))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib] at h2; simpa [neg_mul] using h2
      exact hnot (hfk ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hg0 : ∑ j : Fin k, g j.castSucc • f j.1 = 0 := by
      simpa [Fin.sum_univ_castSucc, hgk] using hg
    exact Fin.lastCases hgk (fun j ↦ ih (fun t ↦ g t.castSucc) hg0 j) i

private lemma span_eq_nilpFiltration {V : Variety X} [FiniteDimensional ℂ V.toSubmodule]
    {m : C(X, ℂ)} {f : ℕ → C(X, ℂ)} {k : ℕ}
    (hf : ∀ i < k, f i ∈ nilpFiltration V m (i + 1) ∧ f i ∉ nilpFiltration V m i)
    (hdim : Module.finrank ℂ (nilpFiltration V m k) = k) :
    Submodule.span ℂ (Set.range fun i : Fin k ↦ f i.1) = nilpFiltration V m k := by
  have hle : Submodule.span ℂ (Set.range fun i : Fin k ↦ f i.1) ≤ nilpFiltration V m k :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact nilpFiltration_monotone V m i.isLt (hf i.1 i.isLt).1)
  have _ : FiniteDimensional ℂ (nilpFiltration V m k) :=
    FiniteDimensional.of_injective (Submodule.inclusion (nilpFiltration_le_variety V m k))
      (Submodule.inclusion_injective _)
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card (linearIndependent_of_filtration k hf), Fintype.card_fin, hdim])

private lemma isMomentSeq_apply_idElem_eq_zero {m : C(X, ℂ)} (hm : IsExponential m)
    {f : ℕ → C(X, ℂ)} (hf0 : f 0 = m) {N : ℕ} (hf : IsMomentSeq f N) :
    ∀ {r : ℕ}, 1 ≤ r → r ≤ N → f r idElem = 0 := by
  intro r; induction r using Nat.strong_induction_on with | ind r ih =>
  intro hr1 hrN; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hconv := hf (r' + 1) hrN idElem idElem
  rw [convEval_idElem_left, Finset.sum_range_succ, Finset.sum_range_succ'] at hconv
  have hmid : ∑ j ∈ Finset.range r',
      (Nat.choose (r' + 1) (j + 1) : ℂ) * f (j + 1) idElem * f (r' + 1 - (j + 1)) idElem = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j + 1 < r' + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      rw [ih (j + 1) hjlt (Nat.succ_pos j) (le_trans hjlt.le hrN), mul_zero, zero_mul]
  rw [hmid, zero_add] at hconv
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.sub_self, hf0, hm.apply_idElem, mul_one] at hconv
  have hsub : (1 - 2 : ℂ) * f (r' + 1) idElem = 0 := by linear_combination hconv
  exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)

private lemma exists_coeff_translate_sub {V : Variety X} [FiniteDimensional ℂ V.toSubmodule]
    {m : C(X, ℂ)} (hmV : m ∈ V) {f : ℕ → C(X, ℂ)} {k : ℕ}
    (hf : ∀ i < k, f i ∈ nilpFiltration V m (i + 1) ∧ f i ∉ nilpFiltration V m i)
    (hdim : Module.finrank ℂ (nilpFiltration V m k) = k)
    {ψ : C(X, ℂ)} (hψ : ψ ∈ nilpFiltration V m (k + 1)) :
    ∃ b : Fin k → C(X, ℂ), (∀ j, b j ∈ V) ∧
      ∀ y : X, translate y ψ - m y • ψ = ∑ j : Fin k, b j y • f j.1 := by
  classical
  let W := nilpFiltration V m k
  have _ : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion (nilpFiltration_le_variety V m k))
      (Submodule.inclusion_injective _)
  have hli := linearIndependent_of_filtration k hf
  have hsp := span_eq_nilpFiltration hf hdim
  let wVec : Fin k → W := fun i ↦ ⟨f i.1, nilpFiltration_monotone V m i.isLt (hf i.1 i.isLt).1⟩
  have hw_li : LinearIndependent ℂ wVec := LinearIndependent.of_comp W.subtype hli
  have hw_sp : ⊤ ≤ Submodule.span ℂ (Set.range wVec) := by
    have himg : (Submodule.span ℂ (Set.range wVec)).map W.subtype = W := by
      rw [Submodule.map_span, ← Set.range_comp]; exact hsp
    exact (Submodule.map_injective_of_injective W.injective_subtype
      (himg.trans (Submodule.map_subtype_top W).symm)).ge
  let B : Module.Basis (Fin k) ℂ W := Module.Basis.mk hw_li hw_sp
  let ev : X → Module.Dual ℂ W := fun x ↦
    { toFun := fun w ↦ w.1 x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let D : Submodule ℂ (Module.Dual ℂ W) := Submodule.span ℂ (Set.range ev)
  have hD_co : D.dualCoannihilator = ⊥ := by
    ext w; rw [Submodule.mem_dualCoannihilator, Submodule.mem_bot]
    exact ⟨fun hw ↦ Subtype.ext (DFunLike.ext _ _ fun x ↦
      hw (ev x) (Submodule.subset_span ⟨x, rfl⟩)), fun hw _ _ ↦ by simp [hw]⟩
  have hD_top : D = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq D
    rw [hD_co, finrank_bot, add_zero] at hsum; exact hsum.trans Subspace.dual_finrank_eq.symm
  have hcoord : ∀ j : Fin k, ∃ c : X →₀ ℂ,
      ∀ w : W, B.coord j w = ∑ x ∈ c.support, c x * w.1 x := fun j ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hD_top ▸ Submodule.mem_top : B.coord j ∈ D)
    exact ⟨c, fun w ↦ by rw [← hc]; simp [Finsupp.sum, ev, smul_eq_mul]⟩
  choose c hc using hcoord
  let b : Fin k → C(X, ℂ) := fun j ↦ ∑ x ∈ (c j).support, c j x • (translate x ψ - ψ x • m)
  refine ⟨b, fun j ↦ Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _
      (sub_mem (V.translate_mem x (nilpFiltration_le_variety V m (k + 1) hψ))
        (SMulMemClass.smul_mem _ hmV)), fun y ↦ ?_⟩
  have hcoe := congrArg Subtype.val
    (B.sum_repr ⟨translate y ψ - m y • ψ, (mem_nilpFiltration_succ.mp hψ).2 y⟩)
  rw [Submodule.coe_sum] at hcoe; refine hcoe.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hBj : ((B j : W) : C(X, ℂ)) = f j.1 := by simp [B, Module.Basis.mk_apply, wVec]
  rw [SetLike.val_smul, hBj]; congr 1
  change B.coord j ⟨translate y ψ - m y • ψ, (mem_nilpFiltration_succ.mp hψ).2 y⟩ = b j y
  rw [hc j ⟨translate y ψ - m y • ψ, (mem_nilpFiltration_succ.mp hψ).2 y⟩]
  dsimp [b]; rw [sum_apply_c]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply, translate_apply]
  rw [convEval_comm ψ x y]; ring

private lemma convEval_coeff_eq {m : C(X, ℂ)} (hm : IsExponential m)
    {f : ℕ → C(X, ℂ)} (hf0 : f 0 = m) {k : ℕ}
    (hfseq : IsMomentSeq f (k - 1)) (hli : LinearIndependent ℂ (fun i : Fin k ↦ f i.1))
    (ψ : C(X, ℂ)) (b : Fin k → C(X, ℂ))
    (hb : ∀ y : X, translate y ψ - m y • ψ = ∑ j : Fin k, b j y • f j.1) :
    ∀ (j : Fin k) (y z : X),
      convEval (b j) y z = b j y * m z + m y * b j z +
        ∑ i : Fin k, if j.1 < i.1 then
          (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0 := by
  intro j y z
  have htr_x : ∀ x : X, translate x ψ = ψ x • m + ∑ j : Fin k, f j.1 x • b j := fun x ↦ by
    ext w; have hwx := DFunLike.congr_fun (hb w) x; rw [sum_apply_c] at hwx
    simp only [ContinuousMap.sub_apply, translate_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.add_apply, sum_apply_c] at hwx ⊢
    rw [convEval_comm ψ w x, show (∑ i : Fin k, f i.1 x * b i w) = ∑ i : Fin k, b i w * f i.1 x
      from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    linear_combination hwx
  have hRHS : ∀ x : X, convEval (translate x ψ) y z =
      ψ x * (m y * m z) + ∑ j : Fin k, f j.1 x * convEval (b j) y z := fun x ↦ by
    rw [htr_x x, convEval_add, convEval_smul, hm.convEval_eq y z, convEval_sum_smul]
  have hLHS : ∀ x : X, convEval (translate z ψ) x y =
      ψ x * (m y * m z) + ∑ j : Fin k, f j.1 x *
        (m z * b j y + ∑ i : Fin k, if j.1 ≤ i.1 then
          (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0) := fun x ↦ by
    have htz : translate z ψ = m z • ψ + ∑ i : Fin k, b i z • f i.1 := by
      rw [← hb z, add_sub_cancel]
    have hψxy : convEval ψ x y = ψ x * m y + ∑ j : Fin k, b j y * f j.1 x := by
      have hxy := DFunLike.congr_fun (hb y) x; rw [sum_apply_c] at hxy
      simp only [ContinuousMap.sub_apply, translate_apply, ContinuousMap.smul_apply,
        smul_eq_mul] at hxy; linear_combination hxy
    have hfi : ∀ i : Fin k, convEval (f i.1) x y = ∑ j : Fin k, if j.1 ≤ i.1 then
        (Nat.choose i.1 j.1 : ℂ) * f j.1 x * f (i.1 - j.1) y else 0 := fun i ↦ by
      rw [hfseq i.1 (Nat.le_sub_one_of_lt i.isLt) x y,
        sum_range_eq_sum_fin_ite (Nat.succ_le_of_lt i.isLt)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp
    have hswap : (∑ i : Fin k, b i z * convEval (f i.1) x y) =
        ∑ j : Fin k, f j.1 x * ∑ i : Fin k, if j.1 ≤ i.1 then
          (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0 := by
      simp_rw [hfi, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [htz, convEval_add, convEval_smul, convEval_sum_smul, hψxy, hswap, mul_add, Finset.mul_sum,
      add_assoc, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hvanish : ∑ j : Fin k, (convEval (b j) y z - (m z * b j y + ∑ i : Fin k,
      if j.1 ≤ i.1 then (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0)) •
      f j.1 = 0 := by
    ext x; rw [sum_apply_c]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply]
    have hc := DFunLike.congr_fun (translate_comm z x ψ) y; simp only [translate_apply] at hc
    have heq := (hRHS x).symm.trans (by rw [hc, convEval_comm (translate z ψ) y x, hLHS x])
    have hdiff : (∑ j : Fin k, f j.1 x * convEval (b j) y z) -
        ∑ j : Fin k, f j.1 x * (m z * b j y + ∑ i : Fin k,
          if j.1 ≤ i.1 then (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0) = 0 := by
      linear_combination heq
    rw [← Finset.sum_sub_distrib] at hdiff; convert hdiff using 2 with j _; ring
  have hj := (Fintype.linearIndependent_iff.mp hli) _ hvanish j
  have hsplit : (∑ i : Fin k, if j.1 ≤ i.1 then
      (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0) =
      m y * b j z + ∑ i : Fin k, if j.1 < i.1 then
        (Nat.choose i.1 j.1 : ℂ) * f (i.1 - j.1) y * b i z else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hf0]
    congr 1; rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) _ (Finset.mem_univ j)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [show j.1 ≤ i.1 ↔ j.1 < i.1 from
      ⟨fun hle ↦ lt_of_le_of_ne hle (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h.symm)),
        le_of_lt⟩]
  rw [sub_eq_zero.mp hj, hsplit]; ring

private lemma translate_sub_of_isMomentSeq {f : ℕ → C(X, ℂ)} {m : C(X, ℂ)} (hf0 : f 0 = m)
    {s k : ℕ} (hs1 : s ≤ k - 1) (hfseq : IsMomentSeq f (k - 1)) (hs_lt : s ≤ k) (y : X) :
    translate y (f s) - m y • f s = ∑ j : Fin k, (if j.1 < s then
      ((Nat.choose s j.1 : ℂ) * f (s - j.1) y) else 0) • f j.1 := by
  ext x; have hconv := hfseq s hs1 x y
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp only [Nat.not_lt_zero, ↓reduceIte, zero_smul, Finset.sum_const_zero,
      ContinuousMap.zero_apply, ContinuousMap.sub_apply, translate_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hf0]
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hconv
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hf0] at hconv
    rw [hconv]; ring
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hspos.ne'
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, hf0] at hconv
    simp only [Nat.cast_one, one_mul, ContinuousMap.sub_apply, translate_apply,
      ContinuousMap.smul_apply, smul_eq_mul, sum_apply_c] at hconv ⊢
    have hsub : convEval (f (s' + 1)) x y - m y * f (s' + 1) x =
        ∑ j ∈ Finset.range (s' + 1), (Nat.choose (s' + 1) j : ℂ) * f (s' + 1 - j) y * f j x := by
      rw [hconv, show ∑ j ∈ Finset.range (s' + 1),
          (Nat.choose (s' + 1) j : ℂ) * f j x * f (s' + 1 - j) y =
          ∑ j ∈ Finset.range (s' + 1),
            (Nat.choose (s' + 1) j : ℂ) * f (s' + 1 - j) y * f j x from
        Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
    rw [hsub, sum_range_eq_sum_fin_ite hs_lt]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma adjust_coeff_step {V : Variety X}
    {m s : C(X, ℂ)} (hm : IsExponential m) (hsp : mSineSubmodule V m = Submodule.span ℂ {s})
    {f : ℕ → C(X, ℂ)} (hf0 : f 0 = m) (hf1 : f 1 = s)
    {k : ℕ} (hk2 : 2 ≤ k) (hfseq : IsMomentSeq f (k - 1))
    (hf_filt : ∀ i < k, f i ∈ nilpFiltration V m (i + 1) ∧ f i ∉ nilpFiltration V m i)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k - 2)
    {ψ : C(X, ℂ)} (hψ_in : ψ ∈ nilpFiltration V m (k + 1)) (hψ_out : ψ ∉ nilpFiltration V m k)
    {b : Fin k → C(X, ℂ)} (hbV : ∀ j, b j ∈ V)
    (hb_eq : ∀ y : X, translate y ψ - m y • ψ = ∑ j : Fin k, b j y • f j.1)
    (hb_hi : ∀ j : Fin k, r < j.1 → b j = (Nat.choose k j.1 : ℂ) • f (k - j.1)) :
    ∃ (ψ' : C(X, ℂ)) (b' : Fin k → C(X, ℂ)),
      ψ' ∈ nilpFiltration V m (k + 1) ∧ ψ' ∉ nilpFiltration V m k ∧ (∀ j, b' j ∈ V) ∧
      (∀ y : X, translate y ψ' - m y • ψ' = ∑ j : Fin k, b' j y • f j.1) ∧
      (∀ j : Fin k, r ≤ j.1 → b' j = (Nat.choose k j.1 : ℂ) • f (k - j.1)) := by
  let rFin : Fin k := ⟨r, by omega⟩
  have hconv_br := convEval_coeff_eq hm hf0 hfseq (linearIndependent_of_filtration k hf_filt)
    ψ b hb_eq rFin
  have hconv_target : ∀ y z : X,
      convEval ((Nat.choose k r : ℂ) • f (k - r)) y z =
        ((Nat.choose k r : ℂ) * f (k - r) y) * m z + m y * ((Nat.choose k r : ℂ) * f (k - r) z) +
        ∑ i : Fin k, if rFin.1 < i.1 then
          (Nat.choose i.1 r : ℂ) * f (i.1 - r) y * b i z else 0 := fun y z ↦ by
    have hkr_succ : k - r = (k - r - 1) + 1 := by omega
    rw [convEval_smul, hfseq (k - r) (by omega) y z, hkr_succ, Finset.sum_range_succ,
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.sub_self, hf0, mul_add, Finset.mul_sum]
    have hsh := sum_range_add_shift_eq_fin_ite (r := r) (k := k) (m := k - r - 1) (by omega)
      (fun i ↦ (Nat.choose k r : ℂ) * (Nat.choose (k - r) (i - r) : ℂ) *
        f (i - r) y * f (k - i) z)
    have hsh1 : (∑ t ∈ Finset.range (k - r - 1), (Nat.choose k r : ℂ) *
        ((Nat.choose (k - r - 1 + 1) (t + 1) : ℂ) * f (t + 1) y *
          f (k - r - 1 + 1 - (t + 1)) z)) =
        ∑ t ∈ Finset.range (k - r - 1), (Nat.choose k r : ℂ) *
          (Nat.choose (k - r) (r + t + 1 - r) : ℂ) * f (r + t + 1 - r) y *
          f (k - (r + t + 1)) z := Finset.sum_congr rfl fun t _ ↦ by
      rw [show r + t + 1 - r = t + 1 by omega,
        show k - (r + t + 1) = k - r - 1 + 1 - (t + 1) by omega, ← hkr_succ]; ring
    rw [hsh1, hsh]
    have hmid : (∑ i : Fin k, if r < i.1 ∧ i.1 ≤ r + (k - r - 1) then
        (Nat.choose k r : ℂ) * (Nat.choose (k - r) (i.1 - r) : ℂ) * f (i.1 - r) y * f (k - i.1) z
        else 0) = ∑ i : Fin k, if rFin.1 < i.1 then
          (Nat.choose i.1 r : ℂ) * f (i.1 - r) y * b i z else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hlt : rFin.1 < i.1
      · have hcond : r < i.1 ∧ i.1 ≤ r + (k - r - 1) := ⟨hlt, by omega⟩
        simp only [hlt, hcond, and_self, ↓reduceIte, hb_hi i hlt, ContinuousMap.smul_apply,
          smul_eq_mul]
        have h1 := Nat.choose_mul (n := k) (k := i.1) (s := r) (le_of_lt hlt)
        rw [Nat.mul_comm (Nat.choose k i.1)] at h1
        have hch : (Nat.choose k r : ℂ) * (Nat.choose (k - r) (i.1 - r) : ℂ) =
            (Nat.choose i.1 r : ℂ) * (Nat.choose k i.1 : ℂ) := by exact_mod_cast h1.symm
        rw [hch]; ring
      · simp [hlt, show ¬ (r < i.1 ∧ i.1 ≤ r + (k - r - 1)) from fun ⟨h, _⟩ ↦ hlt h]
    rw [hmid]; ring
  let g : C(X, ℂ) := b rFin - (Nat.choose k r : ℂ) • f (k - r)
  have hg_sine : IsMSine m g := fun y z ↦ by
    rw [convEval_sub, hconv_br y z, hconv_target y z]
    simp only [g, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hsp ▸ mem_mSineSubmodule_iff.mpr
    ⟨sub_mem (hbV rFin) (SMulMemClass.smul_mem _
      (nilpFiltration_le_variety V m (k - r + 1) (hf_filt (k - r) (by omega)).1)), hg_sine⟩)
  let c₀ : ℂ := lam / ((r : ℂ) + 1)
  let ψ' : C(X, ℂ) := ψ - c₀ • f (r + 1)
  have hfr_filt : f (r + 1) ∈ nilpFiltration V m k :=
    nilpFiltration_monotone V m (by omega) (hf_filt (r + 1) (by omega)).1
  have hψ'_in : ψ' ∈ nilpFiltration V m (k + 1) :=
    sub_mem hψ_in (Submodule.smul_mem _ c₀ (nilpFiltration_monotone V m (Nat.le_succ k) hfr_filt))
  have hψ'_out : ψ' ∉ nilpFiltration V m k := fun hmem ↦ hψ_out <| by
    have hadd := add_mem hmem (Submodule.smul_mem _ c₀ hfr_filt); simpa [ψ'] using hadd
  let b' : Fin k → C(X, ℂ) := fun j ↦
    b j - if h : j.1 < r + 1 then (c₀ * (Nat.choose (r + 1) j.1 : ℂ)) • f (r + 1 - j.1) else 0
  refine ⟨ψ', b', hψ'_in, hψ'_out, fun j ↦ sub_mem (hbV j) ?_, fun y ↦ ?_, fun j hj ↦ ?_⟩
  · split_ifs with hlt
    · exact SMulMemClass.smul_mem _
        (nilpFiltration_le_variety V m (r + 1 - j.1 + 1) (hf_filt (r + 1 - j.1) (by omega)).1)
    · exact zero_mem V
  · have htr_f := translate_sub_of_isMomentSeq hf0 (by omega : r + 1 ≤ k - 1) hfseq
      (by omega : r + 1 ≤ k) y
    calc
      translate y ψ' - m y • ψ'
        = (translate y ψ - m y • ψ) - c₀ • (translate y (f (r + 1)) - m y • f (r + 1)) := by
            simp only [ψ', translate_sub, translate_smul, smul_sub, smul_comm (m y) c₀]; abel
      _ = ∑ j : Fin k, b' j y • f j.1 := by
            rw [hb_eq y, htr_f, Finset.smul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              dsimp [b']; split_ifs <;> simp [sub_smul, smul_smul, mul_assoc]
  · rcases eq_or_lt_of_le hj with hjeq | hjgt
    · have hjfin : j = rFin := Fin.ext hjeq.symm; subst hjfin
      have hr0 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hrlt : rFin.1 < r + 1 := by simp [rFin]
      have h1 : (c₀ * (Nat.choose (r + 1) rFin.1 : ℂ)) • f (r + 1 - rFin.1) = lam • s := by
        have hch : (Nat.choose (r + 1) rFin.1 : ℂ) = (r : ℂ) + 1 := by simp [rFin]
        rw [hch, div_mul_cancel₀ lam hr0, show r + 1 - rFin.1 = 1 by simp [rFin], hf1]
      have hite : (if ↑rFin < r + 1 then
          (c₀ * ↑((r + 1).choose ↑rFin)) • f (r + 1 - ↑rFin) else 0) = lam • s := by
        simp [hrlt, h1]
      dsimp [b']; rw [hite, hlam]; simp [rFin]
    · dsimp [b']; simp [show ¬ j.1 < r + 1 by omega, hb_hi j hjgt]

private lemma extend_momentSeq_step {V : Variety X} [FiniteDimensional ℂ V.toSubmodule]
    {m s : C(X, ℂ)} (hm : IsExponential m) (hmV : m ∈ V)
    (hsp : mSineSubmodule V m = Submodule.span ℂ {s})
    {f : ℕ → C(X, ℂ)} (hf0 : f 0 = m) (hf1 : f 1 = s)
    {k : ℕ} (hk2 : 2 ≤ k) (hfseq : IsMomentSeq f (k - 1))
    (hf_filt : ∀ i < k, f i ∈ nilpFiltration V m (i + 1) ∧ f i ∉ nilpFiltration V m i)
    (hdim_k : Module.finrank ℂ (nilpFiltration V m k) = k)
    (hlt : nilpFiltration V m k < nilpFiltration V m (k + 1)) :
    ∃ fk : C(X, ℂ),
      fk ∈ nilpFiltration V m (k + 1) ∧ fk ∉ nilpFiltration V m k ∧
      ∀ x y : X, convEval fk x y =
        fk x * m y + m x * fk y +
          ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℂ) * f j x * f (k - j) y := by
  obtain ⟨ψ₀, hψ₀_in, hψ₀_out⟩ : ∃ ψ₀ : C(X, ℂ),
      ψ₀ ∈ nilpFiltration V m (k + 1) ∧ ψ₀ ∉ nilpFiltration V m k := by
    by_contra hnone; push Not at hnone; exact hlt.ne (le_antisymm hlt.le fun g hg ↦ hnone g hg)
  obtain ⟨b₀, hb₀_V, hb₀_eq⟩ := exists_coeff_translate_sub hmV hf_filt hdim_k hψ₀_in
  let lastFin : Fin k := ⟨k - 1, by omega⟩
  have hconv_last := convEval_coeff_eq hm hf0 hfseq (linearIndependent_of_filtration k hf_filt)
    ψ₀ b₀ hb₀_eq lastFin
  have hsine_last : IsMSine m (b₀ lastFin) := fun y z ↦ by
    rw [hconv_last y z]
    have hzero : (∑ i : Fin k, if lastFin.1 < i.1 then
        (Nat.choose i.1 lastFin.1 : ℂ) * f (i.1 - lastFin.1) y * b₀ i z else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ by simp [lastFin] at h; omega)
    rw [hzero, add_zero]
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
    (hsp ▸ (mem_mSineSubmodule_iff.mpr ⟨hb₀_V lastFin, hsine_last⟩))
  have hα_ne : α ≠ 0 := by
    rintro rfl; rw [zero_smul] at hα; apply hψ₀_out
    rw [show k = (k - 1) + 1 by omega, mem_nilpFiltration_succ]
    refine ⟨nilpFiltration_le_variety V m (k + 1) hψ₀_in, fun y ↦ ?_⟩
    rw [hb₀_eq y]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rcases eq_or_ne j lastFin with rfl | hne
    · rw [← hα]; simp
    · have hjlt : j.1 < k - 1 := by
        have h1 := j.isLt; have h2 : j.1 ≠ lastFin.1 := fun h ↦ hne (Fin.ext h)
        simp [lastFin] at h2; omega
      exact Submodule.smul_mem _ _ (nilpFiltration_monotone V m (by omega) (hf_filt j.1 j.isLt).1)
  let scale : ℂ := (k : ℂ) / α
  have hscale_ne : scale ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hα_ne
  let ψ₁ : C(X, ℂ) := scale • ψ₀
  let b₁ : Fin k → C(X, ℂ) := fun j ↦ scale • b₀ j
  have hψ₁_in : ψ₁ ∈ nilpFiltration V m (k + 1) := Submodule.smul_mem _ scale hψ₀_in
  have hψ₁_out : ψ₁ ∉ nilpFiltration V m k := fun hmem ↦ hψ₀_out <| by
    have hback := Submodule.smul_mem _ scale⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hscale_ne, one_smul] at hback
  have hb₁_eq : ∀ y : X, translate y ψ₁ - m y • ψ₁ = ∑ j : Fin k, b₁ j y • f j.1 := fun y ↦ by
    simp only [ψ₁, translate_smul, smul_comm (m y) scale ψ₀, ← smul_sub, hb₀_eq y, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [b₁, smul_smul]
  have hb₁_last : b₁ lastFin = (Nat.choose k lastFin.1 : ℂ) • f (k - lastFin.1) := by
    have hch : Nat.choose k (k - 1) = k := by
      rw [Nat.choose_symm (by omega : 1 ≤ k), Nat.choose_one_right]
    dsimp [b₁]; rw [← hα, smul_smul, div_mul_cancel₀ (k : ℂ) hα_ne,
      show k - lastFin.1 = 1 by simp [lastFin]; omega, hf1]; simp [lastFin, hch]
  have hloop : ∀ d : ℕ, d ≤ k - 2 →
      ∃ (ψ : C(X, ℂ)) (b : Fin k → C(X, ℂ)),
        ψ ∈ nilpFiltration V m (k + 1) ∧ ψ ∉ nilpFiltration V m k ∧ (∀ j, b j ∈ V) ∧
        (∀ y : X, translate y ψ - m y • ψ = ∑ j : Fin k, b j y • f j.1) ∧
        (∀ j : Fin k, k - 1 - d ≤ j.1 → b j = (Nat.choose k j.1 : ℂ) • f (k - j.1)) := fun d ↦ by
    induction d with
    | zero =>
      intro _; exact ⟨ψ₁, b₁, hψ₁_in, hψ₁_out, fun j ↦ SMulMemClass.smul_mem _ (hb₀_V j),
        hb₁_eq, fun j hj ↦ (Fin.ext (by simp [lastFin]; omega) : j = lastFin) ▸ hb₁_last⟩
    | succ d ih =>
      intro hd; obtain ⟨ψ, b, hψ_in, hψ_out, hbV, hb_eq, hb_hi⟩ := ih (Nat.le_of_succ_le hd)
      exact adjust_coeff_step hm hsp hf0 hf1 hk2 hfseq hf_filt
        (by omega) (by omega) hψ_in hψ_out hbV hb_eq (fun j hj ↦ hb_hi j (by omega))
  obtain ⟨ψ, b, hψ_in, hψ_out, _, hb_eq, hb_all⟩ := hloop (k - 2) le_rfl
  let fk : C(X, ℂ) := ψ - ψ idElem • m
  have hm_fk : m ∈ nilpFiltration V m k := by
    have hm1 : m ∈ nilpFiltration V m 1 := by
      rw [nilpFiltration_one_eq_span hm hmV]; exact Submodule.subset_span rfl
    exact nilpFiltration_monotone V m (by omega) hm1
  have hfk_in : fk ∈ nilpFiltration V m (k + 1) :=
    sub_mem hψ_in (Submodule.smul_mem _ _ (nilpFiltration_monotone V m (Nat.le_succ k) hm_fk))
  have hfk_out : fk ∉ nilpFiltration V m k := fun hmem ↦ hψ_out <| by
    have hadd := add_mem hmem (Submodule.smul_mem _ (ψ idElem) hm_fk); simpa [fk] using hadd
  have hfk_tr : ∀ y : X, translate y fk - m y • fk = ∑ j : Fin k, b j y • f j.1 := fun y ↦ by
    have htr_m : translate y (ψ idElem • m) - m y • (ψ idElem • m) = 0 := by
      rw [translate_smul, hm.translate_eq y, smul_comm (m y) (ψ idElem) m, sub_self]
    simp only [fk, translate_sub, smul_sub]; rw [sub_sub_sub_comm, htr_m, sub_zero, hb_eq y]
  have hfk_id : fk idElem = 0 := by simp [fk, hm.apply_idElem]
  have hfid_zero : ∀ j : Fin k, 1 ≤ j.1 → f j.1 idElem = 0 := fun j hj ↦
    isMomentSeq_apply_idElem_eq_zero hm hf0 hfseq hj (Nat.le_sub_one_of_lt j.isLt)
  have hb0_eq : ∀ y : X, b ⟨0, by omega⟩ y = fk y := fun y ↦ by
    have hid := DFunLike.congr_fun (hfk_tr y) idElem; rw [sum_apply_c] at hid
    simp only [ContinuousMap.sub_apply, translate_apply, convEval_idElem_left,
      ContinuousMap.smul_apply, smul_eq_mul, hfk_id, mul_zero, sub_zero] at hid
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))] at hid
    have hrest0 : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), b j y * f j.1 idElem = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hfid_zero j (Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)),
          mul_zero]
    rw [hrest0, add_zero, hf0, hm.apply_idElem, mul_one] at hid; exact hid.symm
  refine ⟨fk, hfk_in, hfk_out, fun x y ↦ ?_⟩
  have hxy := DFunLike.congr_fun (hfk_tr y) x; rw [sum_apply_c] at hxy
  simp only [ContinuousMap.sub_apply, translate_apply, ContinuousMap.smul_apply, smul_eq_mul] at hxy
  have hconv : convEval fk x y = fk x * m y + ∑ j : Fin k, b j y * f j.1 x := by
    linear_combination hxy
  rw [hconv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)), hb0_eq y, hf0]
  have hico : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), b j y * f j.1 x =
      ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℂ) * f j x * f (k - j) y := by
    have himg : (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).image Fin.val = Finset.Ico 1 k := by
      ext j; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
        Finset.mem_Ico]
      exact ⟨by rintro ⟨a, ha0, rfl⟩; exact ⟨Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h)), a.isLt⟩,
        by rintro ⟨hj1, hjk⟩; exact ⟨⟨j, hjk⟩, fun h ↦ by
          have h0 : j = 0 := congrArg Fin.val h; omega, rfl⟩⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab ↦ Fin.val_injective hab)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    rw [hb_all j (show k - 1 - (k - 2) ≤ j.1 by omega), ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hico]; ring

end MomentHelpers

/-! ### Main theorems -/

section MainTheorems

/-- If `m : C(X, ℂ)` is exponential, `φ : C(X, ℂ)` is an `m`-exponential monomial, and the space
of `m`-sine functions inside `variety φ` has dimension `1`, then `(variety φ).toSubmodule` equals
the `ℂ`-linear span of all generalized moment functions in `variety φ`. -/
theorem expMonomial_variety_eq_span_momentFun
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]
    {m φ : C(X, ℂ)} (hm : IsExponential m) (hφ : IsExpMonomialOf m φ)
    (hsine : Module.finrank ℂ (mSineSubmodule (variety φ) m) = 1) :
    (variety φ).toSubmodule =
      Submodule.span ℂ {ψ : C(X, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ} := by
  let V := variety φ
  have _ : FiniteDimensional ℂ V.toSubmodule := hφ.isExpPoly
  have hmV : m ∈ V := hφ.mem_variety
  have huniq : ∀ m' : C(X, ℂ), IsExponential m' → m' ∈ V → m' = m :=
    fun m' hm' hm'V ↦ hφ.eq_of_isExponential_mem_variety hm' hm'V
  have hF2_dim : Module.finrank ℂ (nilpFiltration V m 2) = 2 :=
    finrank_nilpFiltration_two hm hmV hsine
  let d := Module.finrank ℂ V.toSubmodule
  have hd_ge2 : 2 ≤ d := by
    have := Submodule.finrank_mono (nilpFiltration_le_variety V m 2); omega
  let n := d - 1
  have hn_succ : n + 1 = d := by omega
  obtain ⟨s, hs_mem, hs_ne, hsp⟩ := exists_base_sine_of_finrank_eq_one hsine
  have hs_sine : IsMSine m s := (mem_mSineSubmodule_iff.mp hs_mem).2
  have hm_notin_0 : m ∉ nilpFiltration V m 0 := by
    rw [nilpFiltration_zero, Submodule.mem_bot]; exact hm.ne_zero
  have hs_notin_1 : s ∉ nilpFiltration V m 1 := by
    rw [nilpFiltration_one_eq_span hm hmV, Submodule.mem_span_singleton]
    rintro ⟨c, rfl⟩; have hc := hs_sine.apply_idElem hm
    rw [ContinuousMap.smul_apply, smul_eq_mul, hm.apply_idElem, mul_one] at hc
    exact hs_ne (by simp [hc])
  have hchain : ∀ k : ℕ, k ≤ n →
      ∃ f : ℕ → C(X, ℂ), f 0 = m ∧ f 1 = s ∧
        (∀ i ≤ k, f i ∈ nilpFiltration V m (i + 1) ∧ f i ∉ nilpFiltration V m i) ∧
        IsMomentSeq f k := fun k ↦ by
    induction k with
    | zero =>
      intro _; refine ⟨fun i ↦ if i = 0 then m else s, rfl, rfl, fun i hi ↦ ?_, fun r hr x y ↦ ?_⟩
      · rw [Nat.le_zero.mp hi, nilpFiltration_one_eq_span hm hmV]
        exact ⟨Submodule.subset_span rfl, hm_notin_0⟩
      · rw [Nat.le_zero.mp hr]; simpa using hm.convEval_eq x y
    | succ k ih =>
      intro hkn; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine ⟨fun i ↦ if i = 0 then m else s, rfl, rfl, fun i hi ↦ ?_, fun r hr x y ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with h0 | rfl
          · rw [Nat.lt_one_iff.mp h0, nilpFiltration_one_eq_span hm hmV]
            exact ⟨Submodule.subset_span rfl, hm_notin_0⟩
          · rw [nilpFiltration_two_eq_sup hm hmV]
            exact ⟨Submodule.mem_sup_right hs_mem, hs_notin_1⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr) with h0 | rfl
          · rw [Nat.lt_one_iff.mp h0]; simpa using hm.convEval_eq x y
          · rw [Finset.sum_range_succ, Finset.sum_range_one]
            simpa [mul_comm, add_comm] using hs_sine x y
      · obtain ⟨f, hf0, hf1, hfilt, hfseq⟩ := ih (Nat.le_of_succ_le hkn)
        have hdim_k : Module.finrank ℂ (nilpFiltration V m (k + 1)) = k + 1 :=
          finrank_nilpFiltration_eq_of_le hm hmV huniq hsine (by omega)
        have hlt_k : nilpFiltration V m (k + 1) < V.toSubmodule :=
          lt_of_le_of_ne (nilpFiltration_le_variety V m (k + 1)) fun heq ↦ by
            have h1 := congrArg (fun S : Submodule ℂ C(X, ℂ) ↦ Module.finrank ℂ S) heq
            rw [hdim_k] at h1; omega
        obtain ⟨fk, hfk_in, hfk_out, hfk_conv⟩ :=
          extend_momentSeq_step hm hmV hsp hf0 hf1 (by omega) (by simpa using hfseq)
            (fun i hi ↦ hfilt i (Nat.lt_succ_iff.mp hi)) hdim_k
            (nilpFiltration_lt_succ_of_lt hm hmV huniq hlt_k)
        let f' : ℕ → C(X, ℂ) := fun i ↦ if i = k + 1 then fk else f i
        refine ⟨f', ?_, ?_, fun i hi ↦ ?_, fun r hr x y ↦ ?_⟩
        · simp [f', hf0]
        · simp [f', Nat.ne_of_gt hkpos, hf1]
        · rcases eq_or_lt_of_le hi with rfl | hilt
          · simp only [f', ite_true]; exact ⟨hfk_in, hfk_out⟩
          · simpa [f', Nat.ne_of_lt hilt] using hfilt i (Nat.lt_succ_iff.mp hilt)
        · rcases eq_or_lt_of_le hr with rfl | hrlt
          · simp only [f', ite_true]
            rw [hfk_conv x y, Finset.sum_range_succ, Finset.sum_range_succ']
            have hmid : ∑ j ∈ Finset.range k,
                (Nat.choose (k + 1) (j + 1) : ℂ) *
                  (if j + 1 = k + 1 then fk else f (j + 1)) x *
                  (if k + 1 - (j + 1) = k + 1 then fk else f (k + 1 - (j + 1))) y =
                ∑ j ∈ Finset.Ico 1 (k + 1),
                  (Nat.choose (k + 1) j : ℂ) * f j x * f (k + 1 - j) y := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht_lt : t < k := Finset.mem_range.mp ht
              rw [show t + 1 = 1 + t from add_comm t 1,
                ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_right_iff.mpr (fun h ↦ by omega)]
            rw [hmid]
            simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
              Nat.sub_zero, Nat.sub_self, ite_false, Nat.ne_of_lt (Nat.zero_lt_succ k), hf0]
            simp only [ite_true]; ring
          · simp only [f', Nat.ne_of_lt hrlt, ite_false]
            rw [hfseq r (Nat.lt_succ_iff.mp hrlt) x y]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [show j ≠ k + 1 by omega, show r - j ≠ k + 1 by omega]
  obtain ⟨f, hf0, _, hfilt, hfseq⟩ := hchain n le_rfl
  refine le_antisymm ?_ (Submodule.span_le.mpr fun ψ hψ ↦ hψ.1)
  have hfull : nilpFiltration V m (n + 1) = V.toSubmodule :=
    hn_succ ▸ nilpFiltration_finrank_eq hm hmV huniq
  have hspan_f : Submodule.span ℂ (Set.range fun i : Fin (n + 1) ↦ f i.1) = V.toSubmodule :=
    hfull ▸ span_eq_nilpFiltration (fun i hi ↦ hfilt i (Nat.lt_succ_iff.mp hi))
      (by rw [hfull, hn_succ])
  rw [← hspan_f, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span
    ⟨nilpFiltration_le_variety V m (i.1 + 1) (hfilt i.1 (Nat.lt_succ_iff.mp i.isLt)).1,
      i.1, f, hf0 ▸ hm, isMomentSeq_mono (Nat.lt_succ_iff.mp i.isLt) hfseq, rfl⟩

/-- Under the hypotheses of `expMonomial_variety_eq_span_momentFun`, `variety φ` is the
smallest variety containing all generalized moment functions in `variety φ`. -/
theorem expMonomial_variety_eq_sInf_momentFun
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]
    {m φ : C(X, ℂ)} (hm : IsExponential m) (hφ : IsExpMonomialOf m φ)
    (hsine : Module.finrank ℂ (mSineSubmodule (variety φ) m) = 1) :
    variety φ =
      sInf {V : Variety X | {ψ : C(X, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ} ⊆ V} := by
  refine le_antisymm (le_sInf fun V hV ↦ ?_) (sInf_le fun _ h ↦ h.1)
  rw [← Variety.toSubmodule_le_iff, expMonomial_variety_eq_span_momentFun hm hφ hsine,
    Submodule.span_le]
  exact hV

/-- Corollary of `expMonomial_variety_eq_span_momentFun`: an `m`-exponential monomial `φ` whose
variety has a one-dimensional space of `m`-sines lies in the `ℂ`-linear span of the generalized
moment functions in `variety φ`. -/
theorem expMonomial_mem_span_momentFun
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]
    {m φ : C(X, ℂ)} (hm : IsExponential m) (hφ : IsExpMonomialOf m φ)
    (hsine : Module.finrank ℂ (mSineSubmodule (variety φ) m) = 1) :
    φ ∈ Submodule.span ℂ {ψ : C(X, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ} := by
  rw [← expMonomial_variety_eq_span_momentFun hm hφ hsine]; exact mem_variety_self φ

end MainTheorems

end Papers.arxiv_2104_14295
