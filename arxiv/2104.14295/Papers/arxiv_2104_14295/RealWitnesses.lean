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

public import Papers.arxiv_2104_14295.MainTheorem

/-!
# Moment Functions and Exponential Monomials: Real-Line Witnesses

Concrete intended-domain witnesses and proof-step counterexample on `(ℝ, +)` for Żywilla
Fechner, Eszter Gselmann, and László Székelyhidi, *Moment functions and exponential monomials on
commutative hypergroups*, `arXiv:2104.14295` (`2021-04-29`,
`main.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2104_14295.cubic_real_satisfies_main_hypotheses`: joint intended-domain
  non-vacuity witness showing that on `(ℝ, +)` with `m = 1`, `φ(x) = x^3 / 6` satisfies all
  hypotheses of `Papers.arxiv_2104_14295.expMonomial_variety_eq_span_momentFun`.
* `Papers.arxiv_2104_14295.cubic_real_mem_span_momentFun`: membership witness showing that
  `φ(x) = x^3 / 6` lies in the `ℂ`-linear span of generalized moment functions in `variety φ`.
* `Papers.arxiv_2104_14295.proof_arbitrary_basis_counterexample_real`: compiling counterexample
  on `(ℝ, +)` showing that the arbitrary increasing-degree basis scaling claim in Section 2 of
  `main.tex` (lines 266–268 and 306–343) fails without lower-degree
  adjustment.
-/

public section

namespace Papers.arxiv_2104_14295

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib PaperLib.Hypergroup
open scoped PaperLib.Hypergroup

private noncomputable def realId : C(ℝ, ℂ) :=
  ⟨fun x : ℝ ↦ (x : ℂ), Complex.continuous_ofReal⟩

private noncomputable def realPhi2 : C(ℝ, ℂ) :=
  ⟨fun x : ℝ ↦ (x : ℂ) ^ 2 / 2 + (x : ℂ),
    ((Complex.continuous_ofReal.pow 2).div_const 2).add Complex.continuous_ofReal⟩

private noncomputable def realPhi3 : C(ℝ, ℂ) :=
  ⟨fun x : ℝ ↦ (x : ℂ) ^ 3 / 6, (Complex.continuous_ofReal.pow 3).div_const 6⟩

private lemma isMSine_real_eq_smul {s : C(ℝ, ℂ)} (hs : IsMSine (1 : C(ℝ, ℂ)) s) :
    s = s 1 • realId := by
  let f : ℝ →+ ℂ :=
    { toFun := s
      map_zero' := by
        have h := hs 0 0
        simp only [convEval_lcaCommHypergroup, add_zero, ContinuousMap.one_apply, mul_one,
          one_mul] at h
        linear_combination -h
      map_add' := fun x y ↦ by simpa [convEval_lcaCommHypergroup] using hs x y }
  ext x; have hlin := map_real_smul f s.continuous x (1 : ℝ)
  simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, mul_one,
    Complex.real_smul] at hlin
  simp only [ContinuousMap.smul_apply, realId, ContinuousMap.coe_mk, smul_eq_mul]
  rw [hlin, mul_comm]

private lemma real_cubic_generators_mem_variety :
    (1 : C(ℝ, ℂ)) ∈ variety realPhi3 ∧
      realId ∈ variety realPhi3 ∧ realPhi2 ∈ variety realPhi3 := by
  let d₁ : C(ℝ, ℂ) := translate (1 : ℝ) realPhi3 - realPhi3
  let d₂ : C(ℝ, ℂ) := translate (1 : ℝ) d₁ - d₁
  let d₃ : C(ℝ, ℂ) := translate (1 : ℝ) d₂ - d₂
  have hd₁ : d₁ ∈ variety realPhi3 :=
    sub_mem (translate_mem_variety realPhi3 1) (mem_variety_self _)
  have hd₂ : d₂ ∈ variety realPhi3 := sub_mem ((variety realPhi3).translate_mem 1 hd₁) hd₁
  have hd₃ : d₃ ∈ variety realPhi3 := sub_mem ((variety realPhi3).translate_mem 1 hd₂) hd₂
  have hd₃_eq : d₃ = 1 := by
    ext x; simp only [d₃, d₂, d₁, ContinuousMap.sub_apply, translate_apply,
      convEval_lcaCommHypergroup, realPhi3, ContinuousMap.coe_mk, ContinuousMap.one_apply,
      Complex.ofReal_add, Complex.ofReal_one]; ring
  have hs_eq : realId = d₂ - d₃ := by
    ext x; simp only [d₃, d₂, d₁, ContinuousMap.sub_apply, translate_apply,
      convEval_lcaCommHypergroup, realPhi3, realId, ContinuousMap.coe_mk, Complex.ofReal_add,
      Complex.ofReal_one]; ring
  have hφ₂_eq : realPhi2 = d₁ + (1 / 2 : ℂ) • realId - (1 / 6 : ℂ) • (1 : C(ℝ, ℂ)) := by
    ext x; simp only [d₁, ContinuousMap.sub_apply, ContinuousMap.add_apply, translate_apply,
      convEval_lcaCommHypergroup, ContinuousMap.smul_apply, smul_eq_mul, realPhi3, realPhi2,
      realId, ContinuousMap.coe_mk, ContinuousMap.one_apply, Complex.ofReal_add,
      Complex.ofReal_one]; ring
  exact ⟨hd₃_eq ▸ hd₃, hs_eq ▸ sub_mem hd₂ hd₃,
    hφ₂_eq ▸ sub_mem (add_mem hd₁ (SMulMemClass.smul_mem _ (hs_eq ▸ sub_mem hd₂ hd₃)))
      (SMulMemClass.smul_mem _ (hd₃_eq ▸ hd₃))⟩

private lemma real_cubic_basis_linearIndependent :
    LinearIndependent ℂ ![1, realId, realPhi2, realPhi3] := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have heval : ∀ x : ℝ, a 0 + a 1 * (x : ℂ) + a 2 * ((x : ℂ) ^ 2 / 2 + x) +
      a 3 * ((x : ℂ) ^ 3 / 6) = 0 := fun x ↦ by
    have hx := DFunLike.congr_fun ha x
    rw [ContinuousMap.coe_sum, Finset.sum_apply] at hx
    simpa [Fin.sum_univ_four, realId, realPhi2, realPhi3] using hx
  have h0 := heval 0; have h1 := heval 1; have hm1 := heval (-1); have h2 := heval 2
  push_cast at h0 h1 hm1 h2; norm_num at h0 h1 hm1 h2
  have ha0 : a 0 = 0 := by linear_combination h0
  have ha2 : a 2 = 0 := by linear_combination h1 + hm1 - 2 * ha0
  have ha3 : a 3 = 0 := by linear_combination h2 - 2 * h1 + ha0 - ha2
  have ha1 : a 1 = 0 := by linear_combination h1 - ha0 - (3 / 2 : ℂ) * ha2 - (1 / 6 : ℂ) * ha3
  fin_cases i <;> assumption

private lemma real_cubic_basis_filtration :
    ∀ k : Fin 4,
      (![1, realId, realPhi2, realPhi3] k) ∈ nilpFiltration (variety realPhi3) 1 (k.1 + 1) ∧
        (![1, realId, realPhi2, realPhi3] k) ∉ nilpFiltration (variety realPhi3) 1 k.1 := by
  have hgens := real_cubic_generators_mem_variety
  have hm_exp : IsExponential (1 : C(ℝ, ℂ)) := isExponential_one_real
  have hm_mem : (1 : C(ℝ, ℂ)) ∈ variety realPhi3 := hgens.1
  have htr2 : ∀ y : ℝ, translate y realPhi2 - (1 : C(ℝ, ℂ)) y • realPhi2 =
      (y : ℂ) • realId + ((y : ℂ) ^ 2 / 2 + (y : ℂ)) • (1 : C(ℝ, ℂ)) := fun y ↦ by
    ext x; simp [realId, realPhi2, Complex.ofReal_add]; ring
  have htr3 : ∀ y : ℝ, translate y realPhi3 - (1 : C(ℝ, ℂ)) y • realPhi3 =
      (y : ℂ) • realPhi2 + ((y : ℂ) ^ 2 / 2 - (y : ℂ)) • realId +
        ((y : ℂ) ^ 3 / 6) • (1 : C(ℝ, ℂ)) := fun y ↦ by
    ext x; simp [realId, realPhi2, realPhi3, Complex.ofReal_add]; ring
  have hb0_in : (1 : C(ℝ, ℂ)) ∈ nilpFiltration (variety realPhi3) 1 1 := by
    rw [nilpFiltration_one_eq_span hm_exp hm_mem]; exact Submodule.subset_span rfl
  have hb0_out : (1 : C(ℝ, ℂ)) ∉ nilpFiltration (variety realPhi3) 1 0 := fun h0 ↦ by
    rw [nilpFiltration_zero, Submodule.mem_bot] at h0
    have := DFunLike.congr_fun h0 0; simp at this
  have hb1_in : realId ∈ nilpFiltration (variety realPhi3) 1 2 := by
    rw [nilpFiltration_two_eq_sup hm_exp hm_mem]
    exact Submodule.mem_sup_right (mem_mSineSubmodule_iff.mpr ⟨hgens.2.1, isMSine_one_id_real⟩)
  have hb1_out : realId ∉ nilpFiltration (variety realPhi3) 1 1 := by
    rw [nilpFiltration_one_eq_span hm_exp hm_mem, Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have h0 : a = 0 := by simpa [realId] using DFunLike.congr_fun ha 0
    have h1 : a = 1 := by simpa [realId] using DFunLike.congr_fun ha 1
    exact one_ne_zero (h1.symm.trans h0)
  have hb2_in : realPhi2 ∈ nilpFiltration (variety realPhi3) 1 3 := by
    refine mem_nilpFiltration_succ.mpr ⟨hgens.2.2, fun y ↦ ?_⟩; rw [htr2 y]
    exact add_mem (Submodule.smul_mem _ _ hb1_in)
      (Submodule.smul_mem _ _ (nilpFiltration_monotone (variety realPhi3) 1 (by omega : 1 ≤ 2)
        hb0_in))
  have hb2_out : realPhi2 ∉ nilpFiltration (variety realPhi3) 1 2 := fun hmem ↦ by
    have h1 := (mem_nilpFiltration_succ.mp hmem).2 1; rw [htr2 1] at h1
    have hsub := sub_mem h1 (Submodule.smul_mem _ ((1 : ℂ) ^ 2 / 2 + 1) hb0_in)
    simp only [add_sub_cancel_right, Complex.ofReal_one, one_smul] at hsub; exact hb1_out hsub
  have hb3_in : realPhi3 ∈ nilpFiltration (variety realPhi3) 1 4 := by
    refine mem_nilpFiltration_succ.mpr ⟨mem_variety_self realPhi3, fun y ↦ ?_⟩; rw [htr3 y]
    exact add_mem (add_mem (Submodule.smul_mem _ _ hb2_in)
      (Submodule.smul_mem _ _ (nilpFiltration_monotone (variety realPhi3) 1 (by omega : 2 ≤ 3)
        hb1_in)))
      (Submodule.smul_mem _ _ (nilpFiltration_monotone (variety realPhi3) 1 (by omega : 1 ≤ 3)
        hb0_in))
  have hb3_out : realPhi3 ∉ nilpFiltration (variety realPhi3) 1 3 := fun hmem ↦ by
    have h1 := (mem_nilpFiltration_succ.mp hmem).2 1; rw [htr3 1] at h1
    have hsub1 := sub_mem h1 (Submodule.smul_mem _ ((1 : ℂ) ^ 3 / 6)
      (nilpFiltration_monotone (variety realPhi3) 1 (by omega : 1 ≤ 2) hb0_in))
    simp only [add_sub_cancel_right, Complex.ofReal_one] at hsub1
    have hsub2 := sub_mem hsub1 (Submodule.smul_mem _ ((1 : ℂ) ^ 2 / 2 - 1) hb1_in)
    simp only [add_sub_cancel_right, one_smul] at hsub2; exact hb2_out hsub2
  intro k; fin_cases k
  · exact ⟨hb0_in, hb0_out⟩
  · exact ⟨hb1_in, hb1_out⟩
  · exact ⟨hb2_in, hb2_out⟩
  · exact ⟨hb3_in, hb3_out⟩

/-- Joint intended-domain non-vacuity witness: on `(ℝ, +)` with `instCommHypergroupReal`,
`m = 1` and `φ(x) = (x : ℂ)^3 / 6` satisfy all hypotheses of
`expMonomial_variety_eq_span_momentFun`. -/
theorem cubic_real_satisfies_main_hypotheses :
    let m : C(ℝ, ℂ) := 1
    let φ : C(ℝ, ℂ) := ⟨fun x : ℝ ↦ (x : ℂ) ^ 3 / 6,
      (Complex.continuous_ofReal.pow 3).div_const 6⟩
    IsExponential m ∧ IsExpMonomialOf m φ ∧
      Module.finrank ℂ (mSineSubmodule (variety φ) m) = 1 := by
  intro m φ
  have hcube : IsExpMonomialOf m
      ⟨fun x : ℝ ↦ (x : ℂ) ^ 3, Complex.continuous_ofReal.pow 3⟩ := by
    have hne : (⟨fun x : ℝ ↦ (x : ℂ) ^ 3, Complex.continuous_ofReal.pow 3⟩ : C(ℝ, ℂ)) ≠ 0 :=
      fun h0 ↦ by have := DFunLike.congr_fun h0 1; simp at this
    exact (isMomentSeqFor_pow_real 3).isExpMonomialOf le_rfl hne
  have hφ_eq : φ = (1 / 6 : ℂ) •
      (⟨fun x : ℝ ↦ (x : ℂ) ^ 3, Complex.continuous_ofReal.pow 3⟩ : C(ℝ, ℂ)) := by
    ext x; simp [φ, div_eq_inv_mul]
  have hsp : mSineSubmodule (variety φ) m = Submodule.span ℂ {realId} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_mSineSubmodule_iff.mpr ⟨real_cubic_generators_mem_variety.2.1, isMSine_one_id_real⟩)))
    intro g hg
    exact Submodule.mem_span_singleton.mpr
      ⟨g 1, (isMSine_real_eq_smul (mem_mSineSubmodule_iff.mp hg).2).symm⟩
  have hs_ne : realId ≠ 0 := fun h0 ↦ by have := DFunLike.congr_fun h0 1; simp [realId] at this
  refine ⟨isExponential_one_real, hφ_eq ▸ isExpMonomialOf_const_smul (by norm_num) hcube, ?_⟩
  rw [hsp, finrank_span_singleton hs_ne]

/-- On `(ℝ, +)`, `φ(x) = (x : ℂ)^3 / 6` belongs to the `ℂ`-linear span of generalized moment
functions in `variety φ`. -/
theorem cubic_real_mem_span_momentFun :
    let φ : C(ℝ, ℂ) := ⟨fun x : ℝ ↦ (x : ℂ) ^ 3 / 6,
      (Complex.continuous_ofReal.pow 3).div_const 6⟩
    φ ∈ Submodule.span ℂ {ψ : C(ℝ, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ} := by
  have h := cubic_real_satisfies_main_hypotheses
  exact expMonomial_mem_span_momentFun h.1 h.2.1 h.2.2

/-- Explicit counterexample on `(ℝ, +)` with `m = 1`, `s(x) = x`, and `φ(x) = x^3 / 6` showing
that for the strictly increasing-degree basis `φ₀ = 1`, `φ₁ = x`, `φ₂ = x^2 / 2 + x`,
`φ₃ = x^3 / 6` of `variety φ₃`, the translation matrix `C(y)` has superdiagonal scalars
`α₁₂ = α₂₃ = α₃₄ = 1` and entries `c₂₄(y) = y^2 / 2 + y ≠ y^2 / 2 - y = c₁₃(y)`, and the
scaled first-row sequence `f₀ = (1, x, x^2 - 2x, x^3)` does not satisfy `IsMomentSeq f₀ 3`. -/
theorem proof_arbitrary_basis_counterexample_real :
    let m : C(ℝ, ℂ) := 1
    let s : C(ℝ, ℂ) := ⟨fun x : ℝ ↦ (x : ℂ), Complex.continuous_ofReal⟩
    let φ₂ : C(ℝ, ℂ) := ⟨fun x : ℝ ↦ (x : ℂ) ^ 2 / 2 + (x : ℂ),
      ((Complex.continuous_ofReal.pow 2).div_const 2).add Complex.continuous_ofReal⟩
    let φ₃ : C(ℝ, ℂ) := ⟨fun x : ℝ ↦ (x : ℂ) ^ 3 / 6,
      (Complex.continuous_ofReal.pow 3).div_const 6⟩
    let basis : Fin 4 → C(ℝ, ℂ) := ![m, s, φ₂, φ₃]
    let c₁₃ : C(ℝ, ℂ) := ⟨fun y : ℝ ↦ (y : ℂ) ^ 2 / 2 - (y : ℂ),
      ((Complex.continuous_ofReal.pow 2).div_const 2).sub Complex.continuous_ofReal⟩
    let c₂₄ : C(ℝ, ℂ) := φ₂
    let c₁₄ : C(ℝ, ℂ) := φ₃
    let c : Fin 4 → Fin 4 → C(ℝ, ℂ) := fun i j ↦
      match i, j with
      | 0, 0 => m | 0, 1 => (1 : ℂ) • s | 0, 2 => c₁₃ | 0, 3 => c₁₄
      | 1, 1 => m | 1, 2 => (1 : ℂ) • s | 1, 3 => c₂₄
      | 2, 2 => m | 2, 3 => (1 : ℂ) • s
      | 3, 3 => m
      | _, _ => 0
    let f₀ : ℕ → C(ℝ, ℂ)
      | 0 => m
      | 1 => s
      | 2 => ⟨fun x : ℝ ↦ (x : ℂ) ^ 2 - 2 * (x : ℂ),
        (Complex.continuous_ofReal.pow 2).sub (continuous_const.mul Complex.continuous_ofReal)⟩
      | 3 => ⟨fun x : ℝ ↦ (x : ℂ) ^ 3, Complex.continuous_ofReal.pow 3⟩
      | _ + 4 => 0
    LinearIndependent ℂ basis ∧
      Submodule.span ℂ (Set.range basis) = (variety φ₃).toSubmodule ∧
      (∀ k : Fin 4,
        basis k ∈ nilpFiltration (variety φ₃) m (k.1 + 1) ∧
          basis k ∉ nilpFiltration (variety φ₃) m k.1) ∧
      (∀ (k : Fin 4) (x y : ℝ),
        convEval (basis (Fin.rev k)) x y = ∑ i : Fin 4, c k i y * basis (Fin.rev i) x) ∧
      (∀ x y : ℝ,
        Matrix.of (fun i j : Fin 4 ↦ c i j (x + y)) =
          Matrix.of (fun i j : Fin 4 ↦ c i j x) * Matrix.of (fun i j : Fin 4 ↦ c i j y)) ∧
      c₂₄ ≠ c₁₃ ∧
      f₀ 1 = ((Nat.factorial 1 : ℂ) / (1 : ℂ)) • c 0 1 ∧
      f₀ 2 = ((Nat.factorial 2 : ℂ) / ((1 : ℂ) * 1)) • c 0 2 ∧
      f₀ 3 = ((Nat.factorial 3 : ℂ) / ((1 : ℂ) * 1 * 1)) • c 0 3 ∧
      ¬ IsMomentSeq f₀ 3 := by
  intro m s φ₂ φ₃ basis c₁₃ c₂₄ c₁₄ c f₀
  have hgens := real_cubic_generators_mem_variety
  have hspan_le : Submodule.span ℂ (Set.range basis) ≤ (variety φ₃).toSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hgens.1
    · exact hgens.2.1
    · exact hgens.2.2
    · exact mem_variety_self φ₃
  have hconv_eq : ∀ (k : Fin 4) (x y : ℝ),
      convEval (basis (Fin.rev k)) x y = ∑ i : Fin 4, c k i y * basis (Fin.rev i) x := by
    intro k x y
    fin_cases k <;>
      simp [Fin.rev, Fin.sum_univ_four, basis, c, m, s, φ₂, φ₃, c₁₃, c₂₄, c₁₄,
        convEval_lcaCommHypergroup, Complex.ofReal_add] <;> ring
  have hspan_eq : Submodule.span ℂ (Set.range basis) = (variety φ₃).toSubmodule := by
    refine le_antisymm hspan_le ?_
    let S := Submodule.span ℂ (Set.range basis)
    have _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range basis)
    have hS_trans : ∀ y : ℝ, ∀ g ∈ S, translate y g ∈ S := fun y g hg ↦ by
      induction hg using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        have htr : translate y (basis j) =
            ∑ i : Fin 4, c (Fin.rev j) i y • basis (Fin.rev i) := by
          ext x
          rw [ContinuousMap.coe_sum, Finset.sum_apply]
          simpa [translate_apply] using hconv_eq (Fin.rev j) x y
        rw [htr]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.rev i, rfl⟩)
      | zero => rw [translate_zero]; exact S.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [translate_add]; exact S.add_mem h₁ h₂
      | smul a _ _ h₁ => rw [translate_smul]; exact S.smul_mem a h₁
    exact (variety_le_iff (V := ⟨S, S.isClosed_of_finiteDimensional, hS_trans⟩)).mpr
      (Submodule.subset_span ⟨3, rfl⟩)
  have hmat : ∀ x y : ℝ,
      Matrix.of (fun i j : Fin 4 ↦ c i j (x + y)) =
        Matrix.of (fun i j : Fin 4 ↦ c i j x) * Matrix.of (fun i j : Fin 4 ↦ c i j y) := by
    intro x y; ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [c, m, s, c₁₃, c₂₄, c₁₄, φ₂, φ₃, Complex.ofReal_add] <;> ring
  have hc_ne : c₂₄ ≠ c₁₃ := fun heq ↦ by
    have h1 := DFunLike.congr_fun heq 1; simp [c₂₄, c₁₃, φ₂] at h1; norm_num at h1
  have hnot_mom : ¬ IsMomentSeq f₀ 3 := fun hmom ↦ by
    have h3 := hmom 3 le_rfl 1 1
    simp only [convEval_lcaCommHypergroup, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      f₀, m, s, ContinuousMap.one_apply, ContinuousMap.coe_mk] at h3
    norm_num at h3
  exact ⟨real_cubic_basis_linearIndependent, hspan_eq, real_cubic_basis_filtration,
    hconv_eq, hmat, hc_ne,
    by ext x; simp [f₀, c, s],
    by ext x; simp [f₀, c, c₁₃]; ring,
    by ext x; simp [f₀, c, c₁₄, φ₃]; ring,
    hnot_mom⟩

end Papers.arxiv_2104_14295
