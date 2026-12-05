module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.MultipleTensor

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Zero-Free-Flow Emergent Limits for Lohe Tensor Models

Formalizes Section 4.3 (`main.tex` lines 1002–1063, including an unconditional proof of Remark 4.2
of `[H-P4]` under standard Lean axioms) of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`):

- Ensemble centroid `loheCentroid` and contracted commutator `loheCommutator`.
- Exact centroid Lyapunov identity `hasDerivAt_norm_sq_loheCentroid` (`d/dt ‖T_c‖² ≥ 0`).
- Unconditional asymptotic commutator vanishing `zeroFreeFlow_commutator_tendsto_zero` via the
  generalized Barbalat lemma (`ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn`).
- Asymptotic vanishing of coupling terms for zero-free-flow double and multiple tensor systems
  (`doubleTensor_zeroFreeFlow_coupling_tendsto_zero`,
  `multiTensor_zeroFreeFlow_coupling_tendsto_zero`).
-/

@[expose] public section

open Filter Metric MeasureTheory Set Topology
open scoped InnerProductSpace Matrix NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

section ZeroFreeFlow

/-- Sub-index restricted to the coordinate positions where `istar r = b`. -/
abbrev TensorIdx.BoolSubIdx (d : List ℕ) (istar : Fin d.length → Bool) (b : Bool) : Type :=
  ∀ r : {r : Fin d.length // istar r = b}, Fin d[r.1]

/-- Extract the sub-index of `α` at positions where `istar r = b`. -/
def TensorIdx.splitByBool {d : List ℕ} (istar : Fin d.length → Bool) (b : Bool)
    (α : TensorIdx d) : TensorIdx.BoolSubIdx d istar b :=
  fun r ↦ ⟨α.1[r.1.1]'(by simp [α.length_val]),
    (List.forall₂_iff_get.1 α.2).2 r.1.1 (by simp [α.length_val]) r.1.2⟩

/-- Recombine uncontracted (`false`) and contracted (`true`) sub-indices into `TensorIdx d`. -/
def TensorIdx.mergeByBool {d : List ℕ} (istar : Fin d.length → Bool)
    (x : TensorIdx.BoolSubIdx d istar false) (y : TensorIdx.BoolSubIdx d istar true) :
    TensorIdx d :=
  ⟨List.ofFn fun r : Fin d.length ↦
      if h : istar r = false then (x ⟨r, h⟩).1 else (y ⟨r, Bool.eq_true_of_not_eq_false h⟩).1,
    (by
      refine List.forall₂_iff_get.2 ⟨by simp, fun k hk₁ hk₂ ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      split_ifs with h
      · exact (x ⟨⟨k, hk₂⟩, h⟩).2
      · exact (y ⟨⟨k, hk₂⟩, Bool.eq_true_of_not_eq_false h⟩).2 : List.Forall₂ (· < ·) _ d)⟩

private lemma getElem_mergeByBool {d : List ℕ} (istar : Fin d.length → Bool)
    (x : TensorIdx.BoolSubIdx d istar false) (y : TensorIdx.BoolSubIdx d istar true)
    (r : Fin d.length) :
    (TensorIdx.mergeByBool istar x y).1[r.1]'(by simp [TensorIdx.length_val]) =
      if h : istar r = false then (x ⟨r, h⟩).1 else
        (y ⟨r, Bool.eq_true_of_not_eq_false h⟩).1 := by
  simp [TensorIdx.mergeByBool]

/-- Equivalence splitting `TensorIdx d` into uncontracted (`false`) and contracted (`true`)
sub-indices along `istar`. -/
def TensorIdx.splitBoolEquiv {d : List ℕ} (istar : Fin d.length → Bool) :
    TensorIdx d ≃ TensorIdx.BoolSubIdx d istar false × TensorIdx.BoolSubIdx d istar true where
  toFun α := (TensorIdx.splitByBool istar false α, TensorIdx.splitByBool istar true α)
  invFun p := TensorIdx.mergeByBool istar p.1 p.2
  left_inv α := TensorIdx.ext_getElem fun r ↦ by rw [getElem_mergeByBool]; split_ifs <;> rfl
  right_inv p := by
    ext ⟨r, hr⟩ <;> dsimp [TensorIdx.splitByBool] <;> rw [getElem_mergeByBool] <;> simp [hr]

/-- Mixing `mergeByBool istar x₀ y₀` and `mergeByBool istar x₁ y₁` along `istar` selects
`(x₀, y₁)`. -/
theorem TensorIdx.mix_mergeByBool {d : List ℕ} (istar : Fin d.length → Bool)
    (x₀ x₁ : TensorIdx.BoolSubIdx d istar false) (y₀ y₁ : TensorIdx.BoolSubIdx d istar true) :
    TensorIdx.mix istar (TensorIdx.mergeByBool istar x₀ y₀)
        (TensorIdx.mergeByBool istar x₁ y₁) =
      TensorIdx.mergeByBool istar x₀ y₁ := by
  refine TensorIdx.ext_getElem fun r ↦ ?_
  rw [TensorIdx.getElem_mix, getElem_mergeByBool, getElem_mergeByBool, getElem_mergeByBool]
  by_cases hi : istar r = false <;> simp [hi]

/-- Mixing `mergeByBool istar x₀ y₀` and `mergeByBool istar x₁ y₁` along `!istar` selects
`(x₁, y₀)`. -/
theorem TensorIdx.mix_not_mergeByBool {d : List ℕ} (istar : Fin d.length → Bool)
    (x₀ x₁ : TensorIdx.BoolSubIdx d istar false) (y₀ y₁ : TensorIdx.BoolSubIdx d istar true) :
    TensorIdx.mix (fun r ↦ !(istar r)) (TensorIdx.mergeByBool istar x₀ y₀)
        (TensorIdx.mergeByBool istar x₁ y₁) =
      TensorIdx.mergeByBool istar x₁ y₀ := by
  refine TensorIdx.ext_getElem fun r ↦ ?_
  rw [TensorIdx.getElem_mix, getElem_mergeByBool, getElem_mergeByBool, getElem_mergeByBool]
  by_cases hi : istar r = false <;> simp [hi]

/-- Ensemble centroid `T_c = (1 / N) ∑_{j=1}^N T_j` (`main.tex:1006`). -/
def loheCentroid {N : ℕ} {d : List ℕ} (T : Fin N → TensorSpace d) : TensorSpace d :=
  ((1 / (N : ℝ) : ℝ)) • ∑ j : Fin N, T j

@[simp] theorem loheCentroid_apply {N : ℕ} {d : List ℕ} (T : Fin N → TensorSpace d)
    (α : TensorIdx d) :
    loheCentroid T α = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ j : Fin N, T j α := by
  simp [loheCentroid, Complex.real_smul]

/-- Contracted commutator `[T_c]_{α_{*i_*}} [S̄]_{α_{*1}} - [S]_{α_{*i_*}} [T̄_c]_{α_{*1}}`
summed over contracted positions `istar r = true` at uncontracted indices `x₀, x₁`. -/
def loheCommutator {d : List ℕ} (istar : Fin d.length → Bool) (T S : TensorSpace d)
    (x₀ x₁ : TensorIdx.BoolSubIdx d istar false) : ℂ :=
  ∑ y : TensorIdx.BoolSubIdx d istar true,
    (T (TensorIdx.mergeByBool istar x₀ y) * star (S (TensorIdx.mergeByBool istar x₁ y)) -
      S (TensorIdx.mergeByBool istar x₀ y) * star (T (TensorIdx.mergeByBool istar x₁ y)))

private lemma sum_mix_prod_eq_card_mul {d : List ℕ}
    (istar : Fin d.length → Bool) (T S : TensorSpace d) (α₀ α₁ : TensorIdx d) :
    (∑ β : TensorIdx d, T (TensorIdx.mix istar α₀ β) * star (S (TensorIdx.mix istar α₁ β))) =
      (Fintype.card (TensorIdx.BoolSubIdx d istar false) : ℂ) *
        ∑ y : TensorIdx.BoolSubIdx d istar true,
          T (TensorIdx.mergeByBool istar (TensorIdx.splitByBool istar false α₀) y) *
            star (S (TensorIdx.mergeByBool istar (TensorIdx.splitByBool istar false α₁) y)) := by
  have hα₀ := ((TensorIdx.splitBoolEquiv istar).symm_apply_apply α₀).symm
  have hα₁ := ((TensorIdx.splitBoolEquiv istar).symm_apply_apply α₁).symm
  rw [← Fintype.sum_equiv (TensorIdx.splitBoolEquiv istar).symm _ _ fun _ ↦ rfl,
    Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext xβ; arg 2; ext yβ
    rw [hα₀, hα₁]; dsimp only [TensorIdx.splitBoolEquiv, Equiv.coe_fn_symm_mk]
    rw [TensorIdx.mix_mergeByBool, TensorIdx.mix_mergeByBool]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl

private lemma sum_mix_commutator_eq_card_mul_loheCommutator {d : List ℕ}
    (istar : Fin d.length → Bool) (T S : TensorSpace d) (α₀ α₁ : TensorIdx d) :
    (∑ β : TensorIdx d,
      (T (TensorIdx.mix istar α₀ β) * star (S (TensorIdx.mix istar α₁ β)) -
        S (TensorIdx.mix istar α₀ β) * star (T (TensorIdx.mix istar α₁ β)))) =
      (Fintype.card (TensorIdx.BoolSubIdx d istar false) : ℂ) *
        loheCommutator istar T S
          (TensorIdx.splitByBool istar false α₀) (TensorIdx.splitByBool istar false α₁) := by
  rw [Finset.sum_sub_distrib, sum_mix_prod_eq_card_mul, sum_mix_prod_eq_card_mul,
    ← mul_sub, loheCommutator, Finset.sum_sub_distrib]

private lemma re_sum_inner_coupling_centroid {N : ℕ} (hN : 0 < N) {d : List ℕ}
    (istar : Fin d.length → Bool) (T : Fin N → TensorSpace d) :
    2 * (∑ j : Fin N, ∑ k : Fin N,
      ⟪loheCentroid T, loheTensorCouplingTerm istar (T j) (T k)⟫_ℂ).re =
    (N : ℝ) * ∑ j : Fin N, ∑ x₀ : TensorIdx.BoolSubIdx d istar false,
      ∑ x₁ : TensorIdx.BoolSubIdx d istar false,
        ‖loheCommutator istar (loheCentroid T) (T j) x₀ x₁‖ ^ 2 := by
  have hsumT : ∀ α, (∑ k : Fin N, T k α) = (N : ℂ) * loheCentroid T α := fun α ↦ by
    rw [loheCentroid_apply, one_div, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]
  let B : Fin N → TensorIdx.BoolSubIdx d istar false → TensorIdx.BoolSubIdx d istar false → ℂ :=
    fun j x₀ x₁ ↦ ∑ y : TensorIdx.BoolSubIdx d istar true,
      loheCentroid T (TensorIdx.mergeByBool istar x₀ y) *
        star (T j (TensorIdx.mergeByBool istar x₁ y))
  have hcomm_B : ∀ j x₀ x₁,
      loheCommutator istar (loheCentroid T) (T j) x₀ x₁ = B j x₀ x₁ - star (B j x₁ x₀) := by
    intro j x₀ x₁
    simp only [loheCommutator, B, Finset.sum_sub_distrib, Complex.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hinner_eq : (∑ j : Fin N, ∑ k : Fin N,
      ⟪loheCentroid T, loheTensorCouplingTerm istar (T j) (T k)⟫_ℂ) =
      (N : ℂ) * ∑ j : Fin N, ∑ x₀, ∑ x₁, star (B j x₀ x₁) * (B j x₀ x₁ - star (B j x₁ x₀)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', loheTensorCouplingTerm_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hreidx : ∀ k : Fin N,
        (∑ α₀ : TensorIdx d, (starRingEnd ℂ) (loheCentroid T α₀) *
          ∑ α₁ : TensorIdx d,
            (T k (TensorIdx.mix istar α₀ α₁) * star (T j α₁) *
                T j (TensorIdx.mix (fun r ↦ !(istar r)) α₀ α₁) -
              T j (TensorIdx.mix istar α₀ α₁) * star (T k α₁) *
                T j (TensorIdx.mix (fun r ↦ !(istar r)) α₀ α₁))) =
        ∑ x₀, ∑ y₀, ∑ x₁, ∑ y₁,
          star (loheCentroid T (TensorIdx.mergeByBool istar x₀ y₀)) *
            (T k (TensorIdx.mergeByBool istar x₀ y₁) *
                star (T j (TensorIdx.mergeByBool istar x₁ y₁)) -
              T j (TensorIdx.mergeByBool istar x₀ y₁) *
                star (T k (TensorIdx.mergeByBool istar x₁ y₁))) *
            T j (TensorIdx.mergeByBool istar x₁ y₀) := fun k ↦ by
      rw [← Fintype.sum_equiv (TensorIdx.splitBoolEquiv istar).symm _ _ fun _ ↦ rfl,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
      rw [Finset.mul_sum,
        ← Fintype.sum_equiv (TensorIdx.splitBoolEquiv istar).symm _ _ fun _ ↦ rfl,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
      dsimp only [TensorIdx.splitBoolEquiv, Equiv.coe_fn_symm_mk, Complex.star_def]
      rw [TensorIdx.mix_mergeByBool, TensorIdx.mix_not_mergeByBool]; ring
    simp_rw [hreidx]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    have hy₀ : (∑ y₀, star (loheCentroid T (TensorIdx.mergeByBool istar x₀ y₀)) *
        T j (TensorIdx.mergeByBool istar x₁ y₀)) = star (B j x₀ x₁) := by
      simp only [B, Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    have hy₁ : (∑ k : Fin N, ∑ y₁,
        (T k (TensorIdx.mergeByBool istar x₀ y₁) *
            star (T j (TensorIdx.mergeByBool istar x₁ y₁)) -
          T j (TensorIdx.mergeByBool istar x₀ y₁) *
            star (T k (TensorIdx.mergeByBool istar x₁ y₁)))) =
        (N : ℂ) * (B j x₀ x₁ - star (B j x₁ x₀)) := by
      rw [Finset.sum_comm, ← hcomm_B j x₀ x₁, loheCommutator, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsumT]
      have hst : (∑ k : Fin N, star (T k (TensorIdx.mergeByBool istar x₁ y₁))) =
          star (N : ℂ) * star (loheCentroid T (TensorIdx.mergeByBool istar x₁ y₁)) := by
        rw [← star_sum, hsumT, star_mul']
      rw [hst, Complex.star_def, Complex.conj_natCast]; ring
    calc _ = (∑ y₀, star (loheCentroid T (TensorIdx.mergeByBool istar x₀ y₀)) *
              T j (TensorIdx.mergeByBool istar x₁ y₀)) *
            (∑ k : Fin N, ∑ y₁,
              (T k (TensorIdx.mergeByBool istar x₀ y₁) *
                  star (T j (TensorIdx.mergeByBool istar x₁ y₁)) -
                T j (TensorIdx.mergeByBool istar x₀ y₁) *
                  star (T k (TensorIdx.mergeByBool istar x₁ y₁)))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℂ) * (star (B j x₀ x₁) * (B j x₀ x₁ - star (B j x₁ x₀))) := by
          rw [hy₀, hy₁]; ring
  have hreN : ∀ z : ℂ, ((N : ℂ) * z).re = (N : ℝ) * z.re := fun z ↦ by
    simp [Complex.mul_re]
  rw [hinner_eq, hreN, ← mul_assoc, mul_comm 2 (N : ℝ), mul_assoc,
    Complex.re_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let Z : ℂ := ∑ x₀, ∑ x₁, star (B j x₀ x₁) * (B j x₀ x₁ - star (B j x₁ x₀))
  have hZ : 2 * Z.re = (Z + star Z).re := by
    rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hstarZ : star Z = ∑ x₀, ∑ x₁, B j x₁ x₀ * (star (B j x₁ x₀) - B j x₀ x₁) := by
    dsimp only [Z]; simp only [Complex.star_def, map_sum, map_mul, map_sub,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; rw [Finset.sum_comm]
  have hsumZ : Z + star Z = ∑ x₀, ∑ x₁,
      ((‖loheCommutator istar (loheCentroid T) (T j) x₀ x₁‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [Z]; rw [hstarZ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [hcomm_B j x₀ x₁, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    apply Complex.ext <;> simp <;> ring
  rw [hZ, hsumZ, Complex.re_sum]
  exact Finset.sum_congr rfl fun x₀ _ ↦ by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun x₁ _ ↦ Complex.ofReal_re _

/-- Exact centroid Lyapunov derivative for zero-free-flow Lohe tensor systems (`A = 0`):
`d/dt ‖T_c(t)‖² = ∑_{i_*} (κ_{i_*} / N) ∑_{j, x₀, x₁} ‖commutator_{i_*}(T_c, T_j, x₀, x₁)‖²`. -/
theorem hasDerivAt_norm_sq_loheCentroid {N : ℕ} (hN : 0 < N) {d : List ℕ}
    {K : CouplingTensor d.length} {T₀ : Fin N → TensorSpace d}
    {T : ℝ → Fin N → TensorSpace d} (hsol : IsLoheTensorODE K 0 T₀ T) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖loheCentroid (T s)‖ ^ 2)
      (∑ istar : Fin d.length → Bool, (K istar / (N : ℝ)) *
        ∑ j : Fin N, ∑ x₀ : TensorIdx.BoolSubIdx d istar false,
          ∑ x₁ : TensorIdx.BoolSubIdx d istar false,
            ‖loheCommutator istar (loheCentroid (T t)) (T t j) x₀ x₁‖ ^ 2) t := by
  have hd_sum : HasDerivAt (fun s ↦ loheCentroid (T s))
      (((1 / (N : ℝ) : ℝ)) • ∑ j : Fin N, loheTensorRHS K 0 (T t) j) t :=
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hsol.2 t j).const_smul ((1 / (N : ℝ) : ℝ))
  have hsq := hasDerivAt_norm_sq_complex hd_sum
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hrhs : 2 * (⟪loheCentroid (T t),
      ((1 / (N : ℝ) : ℝ)) • ∑ j : Fin N, loheTensorRHS K 0 (T t) j⟫_ℂ).re =
      ∑ istar : Fin d.length → Bool, (K istar / (N : ℝ)) *
        ∑ j : Fin N, ∑ x₀, ∑ x₁,
          ‖loheCommutator istar (loheCentroid (T t)) (T t j) x₀ x₁‖ ^ 2 := by
    rw [inner_smul_right_eq_smul, Complex.real_smul, Complex.re_ofReal_mul, inner_sum,
      Complex.re_sum]
    have h0 : ∀ j, (⟪loheCentroid (T t), loheTensorRHS K 0 (T t) j⟫_ℂ).re =
        ∑ istar : Fin d.length → Bool, (K istar / (N : ℝ)) * ∑ k : Fin N,
          (⟪loheCentroid (T t), loheTensorCouplingTerm istar (T t j) (T t k)⟫_ℂ).re := by
      intro j; rw [loheTensorRHS_def, inner_add_right, Complex.add_re]
      simp [inner_sum, Complex.re_sum, inner_smul_right_eq_smul, Complex.real_smul]
    simp_rw [h0]; rw [Finset.sum_comm, Finset.mul_sum _ _ _, Finset.mul_sum _ _ _]
    refine Finset.sum_congr rfl fun istar _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← Complex.re_sum]
    have hcomm := re_sum_inner_coupling_centroid hN istar (T t)
    calc 2 * ((1 / (N : ℝ)) * ((K istar / (N : ℝ)) * (∑ j : Fin N, ∑ k : Fin N,
            ⟪loheCentroid (T t), loheTensorCouplingTerm istar (T t j) (T t k)⟫_ℂ).re))
        = (1 / (N : ℝ)) * (K istar / (N : ℝ)) * ((N : ℝ) * ∑ j : Fin N, ∑ x₀, ∑ x₁,
            ‖loheCommutator istar (loheCentroid (T t)) (T t j) x₀ x₁‖ ^ 2) := by
          rw [← hcomm]; ring
      _ = (K istar / (N : ℝ)) * ∑ j : Fin N, ∑ x₀, ∑ x₁,
            ‖loheCommutator istar (loheCentroid (T t)) (T t j) x₀ x₁‖ ^ 2 := by
          field_simp [hN0]
  rwa [hrhs] at hsq

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_complex {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_loheCommutator_eval {N : ℕ} {d : List ℕ}
    (istar : Fin d.length → Bool) (j : Fin N) (x₀ x₁ : TensorIdx.BoolSubIdx d istar false) :
    Continuous (fun S : Fin N → TensorSpace d ↦
      ‖loheCommutator istar (loheCentroid S) (S j) x₀ x₁‖ ^ 2) := by
  have evalEntry : ∀ (k : Fin N) (α : TensorIdx d),
      Continuous (fun S : Fin N → TensorSpace d ↦ S k α) :=
    fun k α ↦ (continuous_apply α).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply k))
  have hcent : ∀ α, Continuous (fun S : Fin N → TensorSpace d ↦ loheCentroid S α) := fun α ↦ by
    have h1 : (fun S : Fin N → TensorSpace d ↦ loheCentroid S α) =
        fun S ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, S k α :=
      funext fun S ↦ loheCentroid_apply S α
    rw [h1]
    exact continuous_const.mul (continuous_finset_sum_complex _ fun k _ ↦ evalEntry k α)
  have hcomm : Continuous (fun S : Fin N → TensorSpace d ↦
      loheCommutator istar (loheCentroid S) (S j) x₀ x₁) :=
    continuous_finset_sum_complex _ fun y _ ↦
      ((hcent _).mul (continuous_star.comp (evalEntry j _))).sub
        ((evalEntry j _).mul (continuous_star.comp (hcent _)))
  exact hcomm.norm.pow 2

/-- **Unconditional Remark 4.2 of `[H-P4]` (`main.tex:1005-1007`)**: for any zero-free-flow Lohe
tensor solution (`A = 0`) with `K ≥ 0` and `K istar > 0`, `loheCommutator istar T_c T_i → 0`. -/
theorem zeroFreeFlow_commutator_tendsto_zero {N : ℕ} (hN : 0 < N) {d : List ℕ}
    {K : CouplingTensor d.length} (hK : ∀ jstar, 0 ≤ K jstar)
    {T₀ : Fin N → TensorSpace d} {T : ℝ → Fin N → TensorSpace d}
    (hsol : IsLoheTensorODE K 0 T₀ T)
    {istar : Fin d.length → Bool} (hKi : 0 < K istar) (i : Fin N)
    (x₀ x₁ : TensorIdx.BoolSubIdx d istar false) :
    Tendsto (fun t ↦ loheCommutator istar (loheCentroid (T t)) (T t i) x₀ x₁)
      atTop (𝓝 0) := by
  let R : ℝ := ((Finset.univ.sup fun j : Fin N ↦ ‖T₀ j‖₊ : ℝ≥0) : ℝ)
  have hR_nonneg : 0 ≤ R := NNReal.coe_nonneg _
  have hT_bd : ∀ t j, ‖T t j‖ ≤ R := fun t j ↦ by
    rw [hsol.norm_eq t j]
    exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun k : Fin N ↦ ‖T₀ k‖₊) (Finset.mem_univ j))
  have hTc_bd : ∀ t, ‖loheCentroid (T t)‖ ≤ R := fun t ↦ by
    dsimp only [loheCentroid]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hT_bd t j)) (by positivity)).trans_eq
      (by simp [Nat.cast_ne_zero.2 hN.ne'])
  let Φ : (Fin N → TensorSpace d) → ℝ := fun S ↦ ∑ jstar : Fin d.length → Bool,
    (K jstar / (N : ℝ)) * ∑ j : Fin N, ∑ a₀, ∑ a₁,
      ‖loheCommutator jstar (loheCentroid S) (S j) a₀ a₁‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sum_real _ fun jstar _ ↦ continuous_const.mul
      (continuous_finset_sum_real _ fun j _ ↦ continuous_finset_sum_real _ fun a₀ _ ↦
        continuous_finset_sum_real _ fun a₁ _ ↦ continuous_loheCommutator_eval jstar j a₀ a₁)
  let g : ℝ → ℝ := fun t ↦ Φ (T t)
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦
    Finset.sum_nonneg fun jstar _ ↦ mul_nonneg (div_nonneg (hK jstar) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hT_cont : Continuous T := continuous_pi fun j ↦
    continuous_iff_continuousAt.2 fun t ↦ (hsol.2 t j).continuousAt
  have hg_cont : Continuous g := hΦ_cont.comp hT_cont
  have hg_int : IntegrableOn g (Ici (0 : ℝ)) volume := by
    refine (integrableOn_Ioi_of_intervalIntegral_norm_bounded (R ^ 2) 0
      (fun _ ↦ hg_cont.integrableOn_Ioc) tendsto_id
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)).congr_set_ae
      Ioi_ae_eq_Ici.symm
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_norm_sq_loheCentroid hN hsol s) (hg_cont.intervalIntegrable 0 t)
    simp_rw [id_eq, Real.norm_of_nonneg (hg_nonneg _)]; rw [hsub]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hTc_bd t) 2)
  have hg_uc : UniformContinuousOn g (Ici (0 : ℝ)) := by
    have hΦ_uc : UniformContinuousOn Φ (Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R) :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).uniformContinuousOn_of_continuous
        hΦ_cont.continuousOn
    let M : ℝ := ∑ jstar : Fin d.length → Bool, |K jstar / (N : ℝ)| *
      ((N : ℝ) * (2 * ((Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3)))
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    have hT_lip : LipschitzWith ⟨M, hM_nonneg⟩ T := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM_nonneg (norm_nonneg _))).2 fun j ↦ ?_
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hsol.2 s j).hasDerivWithinAt) (fun s _ ↦ ?_)
        convex_univ (mem_univ _) (mem_univ _)
      have h0apply : (0 : NatFreqTensor d).apply (T s j) = 0 := by ext α; simp
      rw [loheTensorRHS_def, Pi.zero_apply, h0apply, zero_add]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun jstar _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
      calc ∑ k : Fin N, ‖loheTensorCouplingTerm jstar (T s j) (T s k)‖
          ≤ ∑ _k : Fin N, 2 * ((Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3) := by
            gcongr with k _; rw [loheTensorCouplingTerm_eq_tensorGain_sub_tensorLoss]
            have hgl := norm_tensorGain_and_loss_le jstar (hT_bd s j) (hT_bd s k)
            linarith [norm_sub_le (tensorGain jstar (T s j) (T s k))
              (tensorLoss jstar (T s j) (T s k))]
        _ = (N : ℝ) * (2 * ((Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 3)) := by simp
    exact (hΦ_uc.comp hT_lip.uniformContinuous.uniformContinuousOn
      (fun t _ j _ ↦ mem_closedBall_zero_iff.2 (hT_bd t j))).mono (subset_univ _)
  have hg_zero : Tendsto g atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hg_int hg_uc
  have hsq_le : ∀ t, 0 ≤ (K istar / (N : ℝ)) *
      ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ x₁‖ ^ 2 ∧
      (K istar / (N : ℝ)) * ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ x₁‖ ^ 2 ≤
        g t := by
    intro t
    refine ⟨mul_nonneg (div_nonneg (hK istar) (Nat.cast_nonneg _)) (sq_nonneg _), ?_⟩
    let term : (Fin d.length → Bool) → ℝ := fun jstar ↦ (K jstar / (N : ℝ)) *
      ∑ j : Fin N, ∑ a₀, ∑ a₁, ‖loheCommutator jstar (loheCentroid (T t)) (T t j) a₀ a₁‖ ^ 2
    have h1 : ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ x₁‖ ^ 2 ≤
        ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ a₁‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun a₁ ↦ ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ a₁‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x₁)
    have h2 : ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ a₁‖ ^ 2 ≤
        ∑ a₀, ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t i) a₀ a₁‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun a₀ ↦ ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t i) a₀ a₁‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x₀)
    have h3 : ∑ a₀, ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t i) a₀ a₁‖ ^ 2 ≤
        ∑ j, ∑ a₀, ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t j) a₀ a₁‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun j ↦ ∑ a₀, ∑ a₁, ‖loheCommutator istar (loheCentroid (T t)) (T t j) a₀ a₁‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have h4 : term istar ≤ ∑ jstar, term jstar :=
      Finset.single_le_sum (f := term) (fun jstar _ ↦
        mul_nonneg (div_nonneg (hK jstar) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ istar)
    exact (mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3))
      (div_nonneg (hK istar) (Nat.cast_nonneg _))).trans h4
  have hprod_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_zero
    (fun t ↦ (hsq_le t).1) (fun t ↦ (hsq_le t).2)
  have hc_pos : 0 < K istar / (N : ℝ) := div_pos hKi (Nat.cast_pos.2 hN)
  have hnorm_sq : Tendsto (fun t ↦ ‖loheCommutator istar (loheCentroid (T t)) (T t i) x₀ x₁‖ ^ 2)
      atTop (𝓝 0) := by
    have hmul := hprod_zero.const_mul (K istar / (N : ℝ))⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun t ↦ ?_; field_simp [hc_pos.ne', Nat.cast_ne_zero.2 hN.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Zero-free-flow limit for the first component of the double tensor model (`main.tex:1042`,
`1049`) when `0 < K₁ j₁` and `A₁ = A₂ = 0`. -/
theorem doubleTensor_zeroFreeFlow_coupling_tendsto_zero {N : ℕ} (hN : 0 < N)
    {d₁ d₂ : List ℕ} {K₁ : CouplingTensor d₁.length} {K₂ : CouplingTensor d₂.length}
    (hK₁ : ∀ j₁, 0 ≤ K₁ j₁) (hK₂ : ∀ j₂, 0 ≤ K₂ j₂)
    {T₁₀ : Fin N → TensorSpace d₁} {T₂₀ : Fin N → TensorSpace d₂}
    {T₁ : ℝ → Fin N → TensorSpace d₁} {T₂ : ℝ → Fin N → TensorSpace d₂}
    (hsol : IsDoubleTensorODE K₁ K₂ 0 0 T₁₀ T₂₀ T₁ T₂)
    {j₁ : Fin d₁.length → Bool} (hKj₁ : 0 < K₁ j₁) (i : Fin N)
    (x₀ x₁ : TensorIdx.BoolSubIdx d₁ j₁ false) :
    Tendsto (fun t ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
      (⟪T₂ t i, T₂ t k⟫_ℂ * (∑ y₁ : TensorIdx.BoolSubIdx d₁ j₁ true,
        T₁ t k (TensorIdx.mergeByBool j₁ x₀ y₁) *
          star (T₁ t i (TensorIdx.mergeByBool j₁ x₁ y₁))) -
       ⟪T₂ t k, T₂ t i⟫_ℂ * (∑ y₁ : TensorIdx.BoolSubIdx d₁ j₁ true,
        T₁ t i (TensorIdx.mergeByBool j₁ x₀ y₁) *
          star (T₁ t k (TensorIdx.mergeByBool j₁ x₁ y₁)))))
      atTop (𝓝 0) := by
  by_cases hne1 : Nonempty (TensorIdx.BoolSubIdx d₁ j₁ true)
  swap
  · have : IsEmpty (TensorIdx.BoolSubIdx d₁ j₁ true) := not_nonempty_iff.1 hne1; simp
  by_cases hne2 : Nonempty (TensorIdx d₂)
  swap
  · have : IsEmpty (TensorIdx d₂) := not_nonempty_iff.1 hne2
    have h0 : ∀ t, T₂ t i = 0 := fun t ↦ by ext b; exact False.elim (IsEmpty.false b)
    simp [h0]
  obtain ⟨y₁₀⟩ := hne1; obtain ⟨b₀⟩ := hne2
  let K : CouplingTensor (d₁ ++ d₂).length :=
    CouplingTensor.cast (@List.length_append _ d₁ d₂).symm (fuseCoupling K₁ K₂)
  have hK_nonneg : ∀ istar, 0 ≤ K istar := fun istar ↦ by
    dsimp only [K]; rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
    have h1 := hK₁ (fun a ↦ istar (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a)))
    have h2 := hK₂ (fun b ↦ istar (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b)))
    split_ifs <;> linarith
  have hlohe : IsLoheTensorODE K 0
      (fun j ↦ TensorSpace.tensorProd (T₁₀ j) (T₂₀ j))
      (fun t j ↦ TensorSpace.tensorProd (T₁ t j) (T₂ t j)) := by
    have h := doubleTensor_to_loheTensor hsol
    have hfreq : (fun j : Fin N ↦
        NatFreqTensor.fuseFreq ((0 : Fin N → NatFreqTensor d₁) j)
          ((0 : Fin N → NatFreqTensor d₂) j)) = 0 :=
      funext fun _ ↦ by ext μ ν; rw [NatFreqTensor.fuseFreq_def]; simp
    rwa [hfreq] at h
  let istar : Fin (d₁ ++ d₂).length → Bool :=
    fun r ↦ Fin.append j₁ (onesVec d₂.length) (Fin.cast List.length_append r)
  have hi₁ : (fun a ↦ istar (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) = j₁ :=
    funext fun a ↦ by simp [istar, Fin.append_left]
  have hi₂ : (fun b ↦ istar (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))) =
      onesVec d₂.length := funext fun b ↦ by simp [istar, Fin.append_right]
  have hKi : 0 < K istar := by
    dsimp only [K]; rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker, hi₁, hi₂]
    simp only [↓reduceIte]; split_ifs with h1 <;> linarith [hK₂ (onesVec d₂.length)]
  let a₀ : TensorIdx d₁ := TensorIdx.mergeByBool j₁ x₀ y₁₀
  let a₁ : TensorIdx d₁ := TensorIdx.mergeByBool j₁ x₁ y₁₀
  let α₀ : TensorIdx (d₁ ++ d₂) := TensorIdx.appendEquiv d₁ d₂ (a₀, b₀)
  let α₁ : TensorIdx (d₁ ++ d₂) := TensorIdx.appendEquiv d₁ d₂ (a₁, b₀)
  have hlim := zeroFreeFlow_commutator_tendsto_zero hN hK_nonneg hlohe hKi i
    (TensorIdx.splitByBool istar false α₀) (TensorIdx.splitByBool istar false α₁)
  have hfact : ∀ t,
      (Fintype.card (TensorIdx.BoolSubIdx (d₁ ++ d₂) istar false) : ℂ) *
        loheCommutator istar (loheCentroid fun k ↦ TensorSpace.tensorProd (T₁ t k) (T₂ t k))
          (TensorSpace.tensorProd (T₁ t i) (T₂ t i))
          (TensorIdx.splitByBool istar false α₀) (TensorIdx.splitByBool istar false α₁) =
      (Fintype.card (TensorIdx.BoolSubIdx d₁ j₁ false) : ℂ) *
        (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
          (⟪T₂ t i, T₂ t k⟫_ℂ * (∑ y₁ : TensorIdx.BoolSubIdx d₁ j₁ true,
            T₁ t k (TensorIdx.mergeByBool j₁ x₀ y₁) *
              star (T₁ t i (TensorIdx.mergeByBool j₁ x₁ y₁))) -
           ⟪T₂ t k, T₂ t i⟫_ℂ * (∑ y₁ : TensorIdx.BoolSubIdx d₁ j₁ true,
            T₁ t i (TensorIdx.mergeByBool j₁ x₀ y₁) *
              star (T₁ t k (TensorIdx.mergeByBool j₁ x₁ y₁))))) := by
    intro t; rw [← sum_mix_commutator_eq_card_mul_loheCommutator]
    have hprod_sum : ∀ (X₁ Y₁ : TensorSpace d₁) (X₂ Y₂ : TensorSpace d₂) (u₀ u₁ : TensorIdx d₁),
        (∑ β : TensorIdx (d₁ ++ d₂),
          TensorSpace.tensorProd X₁ X₂ (TensorIdx.mix istar
            (TensorIdx.appendEquiv d₁ d₂ (u₀, b₀)) β) *
          star (TensorSpace.tensorProd Y₁ Y₂ (TensorIdx.mix istar
            (TensorIdx.appendEquiv d₁ d₂ (u₁, b₀)) β))) =
        (∑ a : TensorIdx d₁, X₁ (TensorIdx.mix j₁ u₀ a) * star (Y₁ (TensorIdx.mix j₁ u₁ a))) *
          ⟪Y₂, X₂⟫_ℂ := fun X₁ Y₁ X₂ Y₂ u₀ u₁ ↦ by
      rw [← Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂) _ _ fun _ ↦ rfl,
        Fintype.sum_prod_type]
      have ho : onesVec d₂.length = fun _ ↦ true := funext fun r ↦ onesVec_apply (m := _) r
      conv_lhs =>
        arg 2; ext a; arg 2; ext b
        rw [TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv, hi₁, hi₂, ho,
          TensorIdx.mix_true, TensorSpace.tensorProd_apply_appendEquiv,
          TensorSpace.tensorProd_apply_appendEquiv]
      simp only [star_mul', PiLp.inner_apply, RCLike.inner_apply', Complex.star_def,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hstep1 :
        (∑ β : TensorIdx (d₁ ++ d₂),
          (loheCentroid (fun k ↦ TensorSpace.tensorProd (T₁ t k) (T₂ t k))
              (TensorIdx.mix istar α₀ β) *
            star (TensorSpace.tensorProd (T₁ t i) (T₂ t i) (TensorIdx.mix istar α₁ β)) -
          TensorSpace.tensorProd (T₁ t i) (T₂ t i) (TensorIdx.mix istar α₀ β) *
            star (loheCentroid (fun k ↦ TensorSpace.tensorProd (T₁ t k) (T₂ t k))
              (TensorIdx.mix istar α₁ β)))) =
        ∑ k : Fin N, ∑ β : TensorIdx (d₁ ++ d₂),
          (((1 / (N : ℝ) : ℝ) : ℂ) *
            (TensorSpace.tensorProd (T₁ t k) (T₂ t k) (TensorIdx.mix istar α₀ β) *
              star (TensorSpace.tensorProd (T₁ t i) (T₂ t i) (TensorIdx.mix istar α₁ β))) -
          ((1 / (N : ℝ) : ℝ) : ℂ) *
            (TensorSpace.tensorProd (T₁ t i) (T₂ t i) (TensorIdx.mix istar α₀ β) *
              star (TensorSpace.tensorProd (T₁ t k) (T₂ t k) (TensorIdx.mix istar α₁ β)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [loheCentroid_apply, Complex.star_def, map_mul, map_sum, Complex.conj_ofReal,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep1]
    have hswap : ∀ k : Fin N,
        (∑ β : TensorIdx (d₁ ++ d₂),
          (((1 / (N : ℝ) : ℝ) : ℂ) *
            (TensorSpace.tensorProd (T₁ t k) (T₂ t k) (TensorIdx.mix istar α₀ β) *
              star (TensorSpace.tensorProd (T₁ t i) (T₂ t i) (TensorIdx.mix istar α₁ β))) -
          ((1 / (N : ℝ) : ℝ) : ℂ) *
            (TensorSpace.tensorProd (T₁ t i) (T₂ t i) (TensorIdx.mix istar α₀ β) *
              star (TensorSpace.tensorProd (T₁ t k) (T₂ t k) (TensorIdx.mix istar α₁ β))))) =
        ((1 / (N : ℝ) : ℝ) : ℂ) *
          (⟪T₂ t i, T₂ t k⟫_ℂ * (∑ a : TensorIdx d₁,
            T₁ t k (TensorIdx.mix j₁ a₀ a) * star (T₁ t i (TensorIdx.mix j₁ a₁ a))) -
           ⟪T₂ t k, T₂ t i⟫_ℂ * (∑ a : TensorIdx d₁,
            T₁ t i (TensorIdx.mix j₁ a₀ a) * star (T₁ t k (TensorIdx.mix j₁ a₁ a)))) := fun k ↦ by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; dsimp only [α₀, α₁]
      rw [hprod_sum (T₁ t k) (T₁ t i) (T₂ t k) (T₂ t i) a₀ a₁,
        hprod_sum (T₁ t i) (T₁ t k) (T₂ t i) (T₂ t k) a₀ a₁]; ring
    simp_rw [hswap, ← Finset.mul_sum]
    have hs₀ : TensorIdx.splitByBool j₁ false a₀ = x₀ :=
      congrArg Prod.fst ((TensorIdx.splitBoolEquiv j₁).right_inv (x₀, y₁₀))
    have hs₁ : TensorIdx.splitByBool j₁ false a₁ = x₁ :=
      congrArg Prod.fst ((TensorIdx.splitBoolEquiv j₁).right_inv (x₁, y₁₀))
    have hcard_comm : ∀ k : Fin N,
        (⟪T₂ t i, T₂ t k⟫_ℂ * (∑ a : TensorIdx d₁,
            T₁ t k (TensorIdx.mix j₁ a₀ a) * star (T₁ t i (TensorIdx.mix j₁ a₁ a))) -
         ⟪T₂ t k, T₂ t i⟫_ℂ * (∑ a : TensorIdx d₁,
            T₁ t i (TensorIdx.mix j₁ a₀ a) * star (T₁ t k (TensorIdx.mix j₁ a₁ a)))) =
        (Fintype.card (TensorIdx.BoolSubIdx d₁ j₁ false) : ℂ) *
          (⟪T₂ t i, T₂ t k⟫_ℂ * (∑ y₁ : TensorIdx.BoolSubIdx d₁ j₁ true,
            T₁ t k (TensorIdx.mergeByBool j₁ x₀ y₁) *
              star (T₁ t i (TensorIdx.mergeByBool j₁ x₁ y₁))) -
           ⟪T₂ t k, T₂ t i⟫_ℂ * (∑ y₁ : TensorIdx.BoolSubIdx d₁ j₁ true,
            T₁ t i (TensorIdx.mergeByBool j₁ x₀ y₁) *
              star (T₁ t k (TensorIdx.mergeByBool j₁ x₁ y₁)))) := fun k ↦ by
      rw [sum_mix_prod_eq_card_mul j₁ (T₁ t k) (T₁ t i) a₀ a₁,
        sum_mix_prod_eq_card_mul j₁ (T₁ t i) (T₁ t k) a₀ a₁, hs₀, hs₁]; ring
    simp_rw [hcard_comm, ← Finset.mul_sum]; ring
  have hcard1_ne : (Fintype.card (TensorIdx.BoolSubIdx d₁ j₁ false) : ℂ) ≠ 0 := by
    have : Nonempty (TensorIdx.BoolSubIdx d₁ j₁ false) := ⟨x₀⟩
    exact Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hscaled := hlim.const_mul
    ((Fintype.card (TensorIdx.BoolSubIdx d₁ j₁ false) : ℂ)⁻¹ *
      (Fintype.card (TensorIdx.BoolSubIdx (d₁ ++ d₂) istar false) : ℂ))
  rw [mul_zero] at hscaled
  refine hscaled.congr fun t ↦ ?_
  rw [mul_assoc, hfact t, inv_mul_cancel_left₀ hcard1_ne]

private lemma fuseCouplingFin_nonneg {n : ℕ} {d : Fin n → List ℕ}
    {K : ∀ ℓ, CouplingTensor (d ℓ).length} (hK : ∀ ℓ i, 0 ≤ K ℓ i)
    (i : Fin (tensorListSize d).length → Bool) : 0 ≤ fuseCouplingFin K i := by
  induction n with
  | zero => simp [fuseCouplingFin_zero]
  | succ n ih =>
    let K' : ∀ ℓ : Fin n, CouplingTensor (Fin.tail d ℓ).length := Fin.tail K
    let i' : Fin (d 0 ++ tensorListSize (Fin.tail d)).length → Bool := i
    change 0 ≤ CouplingTensor.cast (@List.length_append _ (d 0) (tensorListSize (Fin.tail d))).symm
      (fuseCoupling (K 0) (fuseCouplingFin K')) i'
    rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
    have h1 := hK 0 (fun a ↦ i' (Fin.cast List.length_append.symm (Fin.castAdd _ a)))
    have h2 := ih (d := Fin.tail d) (K := K') (fun ℓ ↦ hK ℓ.succ)
      (fun b ↦ i' (Fin.cast List.length_append.symm (Fin.natAdd _ b)))
    split_ifs <;> linarith

private lemma fuseFreqFin_zero_eq {n : ℕ} {d : Fin n → List ℕ} :
    fuseFreqFin (fun ℓ : Fin n ↦ (0 : NatFreqTensor (d ℓ))) =
      (0 : NatFreqTensor (tensorListSize d)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fuseFreqFin_succ]
    have htl : fuseFreqFin (Fin.tail fun ℓ : Fin (n + 1) ↦ (0 : NatFreqTensor (d ℓ))) = 0 :=
      ih (d := Fin.tail d)
    rw [htl]; ext μ ν; rw [NatFreqTensor.fuseFreq_def]; simp; rfl

private lemma prod_succAbove_eq_erase {m : ℕ} (ℓ : Fin (m + 1)) (f : Fin (m + 1) → ℂ) :
    (∏ q : Fin m, f (ℓ.succAbove q)) = ∏ p ∈ Finset.univ.erase ℓ, f p := by
  refine Finset.prod_bij (fun (q : Fin m) _ ↦ ℓ.succAbove q) ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_erase.2 ⟨Fin.succAbove_ne ℓ q, Finset.mem_univ _⟩
  · intro _ _ _ _ h; exact ℓ.succAbove_right_injective h
  · intro p hp
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hp).1
    exact ⟨q, Finset.mem_univ q, rfl⟩
  · intro _ _; rfl

private lemma prod_erase_succAbove {m : ℕ} (ℓ : Fin (m + 1)) (q : Fin m) (f : Fin (m + 1) → ℂ) :
    f ℓ * ∏ r ∈ Finset.univ.erase q, f (ℓ.succAbove r) =
      ∏ p ∈ Finset.univ.erase (ℓ.succAbove q), f p := by
  have hℓ : ℓ ∈ Finset.univ.erase (ℓ.succAbove q) :=
    Finset.mem_erase.2 ⟨(Fin.succAbove_ne ℓ q).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase (ℓ.succAbove q)) f hℓ]
  congr 1
  refine Finset.prod_bij (fun (r : Fin m) _ ↦ ℓ.succAbove r) ?_ ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_erase.2 ⟨Fin.succAbove_ne ℓ r,
      Finset.mem_erase.2 ⟨ℓ.succAbove_right_injective.ne (Finset.mem_erase.1 hr).1,
        Finset.mem_univ _⟩⟩
  · intro _ _ _ _ h; exact ℓ.succAbove_right_injective h
  · intro p hp
    obtain ⟨hpℓ, hpq⟩ := Finset.mem_erase.1 hp
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hpℓ
    exact ⟨r, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hpq).1 (by rw [h]),
      Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

/-- Zero-free-flow limit for the `ℓ`-th factor of the `n`-fold multiple tensor model
(`main.tex:1058-1062`) when `0 < K ℓ j_ℓ` and `A = 0`. -/
theorem multiTensor_zeroFreeFlow_coupling_tendsto_zero {N n : ℕ} (hN : 0 < N)
    {d : Fin n → List ℕ} {K : ∀ ℓ, CouplingTensor (d ℓ).length}
    (hK : ∀ ℓ j_ℓ, 0 ≤ K ℓ j_ℓ)
    {T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)} {T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)}
    (hsol : IsMultiTensorODE K 0 T₀ T)
    (ℓ : Fin n) {j_ℓ : Fin (d ℓ).length → Bool} (hKj : 0 < K ℓ j_ℓ) (i : Fin N)
    (x₀ x₁ : TensorIdx.BoolSubIdx (d ℓ) j_ℓ false) :
    Tendsto (fun t ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
      ((∏ p ∈ Finset.univ.erase ℓ, ⟪T p t i, T p t k⟫_ℂ) *
        (∑ y : TensorIdx.BoolSubIdx (d ℓ) j_ℓ true,
          T ℓ t k (TensorIdx.mergeByBool j_ℓ x₀ y) *
            star (T ℓ t i (TensorIdx.mergeByBool j_ℓ x₁ y))) -
       (∏ p ∈ Finset.univ.erase ℓ, ⟪T p t k, T p t i⟫_ℂ) *
        (∑ y : TensorIdx.BoolSubIdx (d ℓ) j_ℓ true,
          T ℓ t i (TensorIdx.mergeByBool j_ℓ x₀ y) *
            star (T ℓ t k (TensorIdx.mergeByBool j_ℓ x₁ y)))))
      atTop (𝓝 0) := by
  cases n with
  | zero => exact Fin.elim0 ℓ
  | succ m =>
    let d_rem : Fin m → List ℕ := fun q ↦ d (ℓ.succAbove q)
    let K_rem : ∀ q : Fin m, CouplingTensor (d_rem q).length := fun q ↦ K (ℓ.succAbove q)
    let T₂ : ℝ → Fin N → TensorSpace (tensorListSize d_rem) :=
      fun t j ↦ tensorProdFin (d := d_rem) fun q ↦ T (ℓ.succAbove q) t j
    let T₂₀ : Fin N → TensorSpace (tensorListSize d_rem) :=
      fun j ↦ tensorProdFin (d := d_rem) fun q ↦ T₀ (ℓ.succAbove q) j
    let K₂ : CouplingTensor (tensorListSize d_rem).length := fuseCouplingFin K_rem
    have hinner2 : ∀ t a b, ⟪T₂ t a, T₂ t b⟫_ℂ =
        ∏ p ∈ Finset.univ.erase ℓ, ⟪T p t a, T p t b⟫_ℂ := fun t a b ↦ by
      dsimp only [T₂]; rw [inner_tensorProdFin]
      exact prod_succAbove_eq_erase ℓ fun p ↦ ⟪T p t a, T p t b⟫_ℂ
    have hdouble : IsDoubleTensorODE (K ℓ) K₂ 0 0 (T₀ ℓ) T₂₀ (T ℓ) T₂ := by
      rw [isDoubleTensorODE_iff]
      refine ⟨fun j ↦ hsol.1 ℓ j, fun j ↦ by simp [T₂, T₂₀, hsol.1], fun t j ↦ ?_, fun t j ↦ ?_⟩
      · have hd := hsol.2 ℓ t j
        have hrhs : multiTensorField K 0 (fun p ↦ T p t) ℓ j =
            doubleTensorField₁ (K ℓ) 0 (T ℓ t) (T₂ t) j := by
          rw [multiTensorField_eq_weightedLoheTensorRHS,
            doubleTensorField₁_eq_weightedLoheTensorRHS]
          have hw : (fun a b ↦ ∏ p ∈ Finset.univ.erase ℓ, ⟪T p t a, T p t b⟫_ℂ) =
              fun a b ↦ ⟪T₂ t a, T₂ t b⟫_ℂ :=
            funext fun a ↦ funext fun b ↦ (hinner2 t a b).symm
          rw [hw]; rfl
        rwa [hrhs] at hd
      · have hd := hasDerivAt_tensorProdFin (d := d_rem) fun q : Fin m ↦ hsol.2 (ℓ.succAbove q) t j
        have htail_rhs : ∀ q : Fin m,
            multiTensorField K 0 (fun p ↦ T p t) (ℓ.succAbove q) j =
            weightedLoheTensorRHS
              (fun a b ↦ ⟪T ℓ t a, T ℓ t b⟫_ℂ *
                ∏ r ∈ Finset.univ.erase q, ⟪T (ℓ.succAbove r) t a, T (ℓ.succAbove r) t b⟫_ℂ)
              (K_rem q) 0 (fun k ↦ T (ℓ.succAbove q) t k) j := fun q ↦ by
          rw [multiTensorField_eq_weightedLoheTensorRHS]
          have hw : (fun a b ↦ ∏ p ∈ Finset.univ.erase (ℓ.succAbove q), ⟪T p t a, T p t b⟫_ℂ) =
              fun a b ↦ ⟪T ℓ t a, T ℓ t b⟫_ℂ *
                ∏ r ∈ Finset.univ.erase q, ⟪T (ℓ.succAbove r) t a, T (ℓ.succAbove r) t b⟫_ℂ :=
            funext fun a ↦ funext fun b ↦
              (prod_erase_succAbove ℓ q fun p ↦ ⟪T p t a, T p t b⟫_ℂ).symm
          rw [hw]; rfl
        simp_rw [htail_rhs] at hd
        have hrhs := weightedLoheTensorRHS_tensorProdFin (d := d_rem)
          (fun a b ↦ ⟪T ℓ t a, T ℓ t b⟫_ℂ) K_rem
          (fun q : Fin m ↦ (0 : Fin N → NatFreqTensor (d_rem q)))
          (fun q : Fin m ↦ T (ℓ.succAbove q) t) j
        have hfreq0 : (fun k : Fin N ↦ fuseFreqFin (d := d_rem) fun q : Fin m ↦
            (0 : Fin N → NatFreqTensor (d_rem q)) k) = 0 :=
          funext fun _ ↦ fuseFreqFin_zero_eq (d := d_rem)
        rw [hfreq0, ← doubleTensorField₁_eq_weightedLoheTensorRHS] at hrhs
        change HasDerivAt (fun s ↦ T₂ s j) _ t at hd; rwa [← hrhs] at hd
    have hlim := doubleTensor_zeroFreeFlow_coupling_tendsto_zero hN
      (fun j₁ ↦ hK ℓ j₁) (fuseCouplingFin_nonneg (d := d_rem) fun q j_q ↦ hK (ℓ.succAbove q) j_q)
      hdouble hKj i x₀ x₁
    refine hlim.congr fun t ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hinner2 t i k, hinner2 t k i]

end ZeroFreeFlow

end Papers.arxiv_2112_14272
