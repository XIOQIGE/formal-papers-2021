module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062 (v2),
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Papers.arxiv_2111_15062.ShuffleAlgebra
public import Papers.arxiv_2111_15062.Simplex

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated-Integral Change of Variables and Classical MZV Comparison

This module formalizes Remark 3.2 in Section 3.1 of Jiangtao Li's paper `"A continuous version of
multiple zeta functions and multiple zeta values"` (`arXiv:2111.15062` v2,
`main.tex`, `lines 363–388`).

1. **Change of variables $u_l = e^{-t_l}$**: substituting $u_l = e^{-t_l}$ transforms `wordOmega w`
   on `descendingSimplex` into the logarithmic $1$-form density `wordLambda w` on `openSimplex`
   (`contMZVWordIntegral_eq_openSimplex_lambda`, `contMZVList_eq_openSimplex_lambda`).
2. **Classical multiple zeta value comparison**: expanding $(1 - t_l)^{-1}$ as a geometric series
   and integrating termwise over `openSimplex` establishes the classical MZV iterated-integral
   representation (`multipleZeta_reverse_eq_openSimplex_omega`), paired with the explicit
   index-order bridge `multipleZeta_reverse_eq_tsum_strictMono`.

## Main declarations

- `Papers.arxiv_2111_15062.wordLambda`
- `Papers.arxiv_2111_15062.wordLambda_nonneg`
- `Papers.arxiv_2111_15062.measurable_wordLambda`
- `Papers.arxiv_2111_15062.integrableOn_wordLambda_of_isHoffmanZeroWord`
- `Papers.arxiv_2111_15062.contMZVWordIntegral_eq_openSimplex_lambda`
- `Papers.arxiv_2111_15062.contMZVList_eq_openSimplex_lambda`
- `Papers.arxiv_2111_15062.multipleZeta_reverse_eq_tsum_strictMono`
- `Papers.arxiv_2111_15062.multipleZeta_reverse_eq_openSimplex_omega`

## Source correspondence

- `main.tex` (`arXiv:2111.15062` v2, Section 3.1, Remark 3.2,
  `lines 363–388`): `wordLambda`, `contMZVWordIntegral_eq_openSimplex_lambda`,
  `contMZVList_eq_openSimplex_lambda`, `multipleZeta_reverse_eq_openSimplex_omega`.

## Formalization Notes

- In Remark 3.2 (`v2`, `line 378`), `main.tex` indexes classical multiple zeta values
  $\zeta(k_1, \dots, k_r) = \sum_{0 < n_1 < \dots < n_r} \prod_{i=1}^r n_i^{-k_i}$ over strictly
  increasing tuples, whereas `MultipleZeta.multipleZeta` sums over strictly antitone tuples.
  Consequently, `main.tex`'s $\zeta(k_1, \dots, k_r)$ corresponds to
  `MultipleZeta.multipleZeta k.reverse`, bridged explicitly in
  `multipleZeta_reverse_eq_tsum_strictMono`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set

section RemarkThreeTwo

private lemma toList_of_x_pow_remark (n : ℕ) :
    (FreeMonoid.of MultipleZeta.HoffmanLetter.x ^ n).toList = List.replicate n .x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl

private lemma wordOfIndex_toList_length {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    (MultipleZeta.hoffmanWordOfIndex k).toList.length = k.sum := by
  induction k with
  | nil => rfl
  | cons c cs ih =>
    have hc : 1 ≤ c := hk c List.mem_cons_self
    have hcs : ∀ x ∈ cs, 1 ≤ x := fun x hx ↦ hk x (List.mem_cons_of_mem c hx)
    rw [MultipleZeta.hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, toList_of_x_pow_remark]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      ih hcs, List.sum_cons]
    omega

private lemma wordOfIndex_toList_getElem_eq_y_iff :
    ∀ (k : List ℕ) (_ : ∀ c ∈ k, 1 ≤ c) (l : ℕ)
      (hl : l < (MultipleZeta.hoffmanWordOfIndex k).toList.length),
      (MultipleZeta.hoffmanWordOfIndex k).toList[l] = .y ↔
        ∃ j : Fin k.length, (k.take j.1).sum = l
  | [], _, l, hl => by
    simp only [MultipleZeta.hoffmanWordOfIndex_nil, FreeMonoid.toList_one, List.length_nil] at hl
    omega
  | c :: cs, hk, l, hl => by
    have hc : 1 ≤ c := hk c List.mem_cons_self
    have hcs : ∀ x ∈ cs, 1 ≤ x := fun x hx ↦ hk x (List.mem_cons_of_mem c hx)
    let pref : List MultipleZeta.HoffmanLetter := .y :: List.replicate (c - 1) .x
    have hlist : (MultipleZeta.hoffmanWordOfIndex (c :: cs)).toList =
        pref ++ (MultipleZeta.hoffmanWordOfIndex cs).toList := by
      rw [MultipleZeta.hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, toList_of_x_pow_remark, List.append_assoc, List.singleton_append]
      rfl
    have hpref_len : pref.length = c := by
      simp only [pref, List.length_cons, List.length_replicate]; omega
    by_cases hl0 : l = 0
    · subst hl0
      have h0 : (MultipleZeta.hoffmanWordOfIndex (c :: cs)).toList[0] = .y := by
        simp only [hlist]; rw [List.getElem_append_left (by omega)]; rfl
      exact ⟨fun _ ↦ ⟨⟨0, Nat.succ_pos _⟩, rfl⟩, fun _ ↦ h0⟩
    · by_cases hlc : l < c
      · have hne : (MultipleZeta.hoffmanWordOfIndex (c :: cs)).toList[l] ≠ .y := by
          simp only [hlist]; rw [List.getElem_append_left (by omega)]
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, by omega⟩
          simp only [pref, List.getElem_cons_succ, List.getElem_replicate]
          exact MultipleZeta.HoffmanLetter.noConfusion
        have hnex : ¬ ∃ j : Fin (c :: cs).length, ((c :: cs).take j.1).sum = l := by
          rintro ⟨j, hj⟩
          obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
          · exact hl0 (by simpa using hj.symm)
          · simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons] at hj; omega
        exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hnex⟩
      · have helem : (MultipleZeta.hoffmanWordOfIndex (c :: cs)).toList[l] =
            (MultipleZeta.hoffmanWordOfIndex cs).toList[l - c]'(by
              rw [hlist, List.length_append, hpref_len] at hl; omega) := by
          simp only [hlist]; rw [List.getElem_append_right (by omega)]; congr 1; omega
        rw [helem, wordOfIndex_toList_getElem_eq_y_iff cs hcs (l - c)]
        constructor
        · rintro ⟨j', hj'⟩; refine ⟨j'.succ, ?_⟩
          simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons]; omega
        · rintro ⟨j, hj⟩
          obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
          · simp at hj; omega
          · simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons] at hj
            exact ⟨j', by omega⟩

/-- The logarithmic $1$-form density $\lambda_w(u) = \prod_{l} \lambda_{w_l}(u_l)$ on
`openSimplex w.toList.length`, where $\lambda_y(u) = (\log(1/u))^{-1}$ and $\lambda_x(u) = u^{-1}$
(Remark 3.2, `main.tex` lines 369–375). -/
noncomputable def wordLambda (w : MultipleZeta.HoffmanWord) (u : Fin w.toList.length → ℝ) : ℝ :=
  ∏ l : Fin w.toList.length,
    match w.toList[l] with
    | .y => (Real.log (1 / u l))⁻¹
    | .x => (u l)⁻¹

lemma wordLambda_def (w : MultipleZeta.HoffmanWord) (u : Fin w.toList.length → ℝ) :
    wordLambda w u = ∏ l : Fin w.toList.length,
      match w.toList[l] with
      | .y => (Real.log (1 / u l))⁻¹
      | .x => (u l)⁻¹ := by rfl

@[simp, grind =]
lemma wordLambda_apply (w : MultipleZeta.HoffmanWord) (u : Fin w.toList.length → ℝ) :
    wordLambda w u = ∏ l : Fin w.toList.length,
      match w.toList[l] with
      | .y => (Real.log (1 / u l))⁻¹
      | .x => (u l)⁻¹ := by rfl

lemma wordLambda_nonneg (w : MultipleZeta.HoffmanWord) {u : Fin w.toList.length → ℝ}
    (hu : ∀ l, u l ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ wordLambda w u := by
  rw [wordLambda_apply]
  refine Finset.prod_nonneg fun l _ ↦ ?_
  cases w.toList[l] with
  | y =>
    rw [one_div, Real.log_inv]
    exact inv_nonneg.mpr (neg_nonneg.mpr ((Real.log_neg_iff (hu l).1).mpr (hu l).2).le)
  | x => exact inv_nonneg.mpr (hu l).1.le

lemma measurable_wordLambda (w : MultipleZeta.HoffmanWord) : Measurable (wordLambda w) := by
  change Measurable (fun u : Fin w.toList.length → ℝ ↦ ∏ l : Fin w.toList.length,
    match w.toList[l] with | .y => (Real.log (1 / u l))⁻¹ | .x => (u l)⁻¹)
  refine Finset.measurable_prod Finset.univ fun l _ ↦ ?_
  cases w.toList[l] with
  | y => exact (Real.measurable_log.comp (measurable_const.div (measurable_pi_apply l))).inv
  | x => exact (measurable_pi_apply l).inv

private noncomputable def negLogMap (n : ℕ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun l ↦ -Real.log (u l)

private noncomputable def negLogMapDeriv (n : ℕ) (u : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun l ↦
    (-(u l)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l

private lemma negLogMap_image_openSimplex (n : ℕ) :
    negLogMap n '' openSimplex n = descendingSimplex n := by
  ext t; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_openSimplex_iff] at hu; rw [mem_descendingSimplex_iff]
    exact ⟨fun l ↦ neg_pos.mpr ((Real.log_neg_iff (hu.1 l).1).mpr (hu.1 l).2),
      fun _ _ hij ↦ neg_lt_neg (Real.log_lt_log (hu.1 _).1 (hu.2 hij))⟩
  · intro ht
    rw [mem_descendingSimplex_iff] at ht
    refine ⟨fun l ↦ Real.exp (-t l), ?_, funext fun l ↦ by simp [negLogMap, Real.log_exp]⟩
    rw [mem_openSimplex_iff]
    exact ⟨fun l ↦ ⟨Real.exp_pos _, by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (ht.1 l))⟩,
      fun _ _ hij ↦ Real.exp_lt_exp.mpr (neg_lt_neg (ht.2 hij))⟩

private lemma negLogMap_injOn_openSimplex (n : ℕ) : InjOn (negLogMap n) (openSimplex n) := by
  intro u hu v hv h; ext l
  have hl : Real.log (u l) = Real.log (v l) := neg_inj.mp (congrFun h l)
  rw [← Real.exp_log ((mem_openSimplex_iff.mp hu).1 l).1, hl,
    Real.exp_log ((mem_openSimplex_iff.mp hv).1 l).1]

private lemma negLogMap_hasFDerivWithinAt {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ openSimplex n) :
    HasFDerivWithinAt (negLogMap n) (negLogMapDeriv n u) (openSimplex n) u := by
  refine (hasFDerivAt_pi.2 fun l ↦ ?_).hasFDerivWithinAt
  have hproj : HasFDerivAt (fun z : Fin n → ℝ ↦ z l)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).hasFDerivAt
  have h1 := ((Real.hasDerivAt_log ((mem_openSimplex_iff.mp hu).1 l).1.ne').comp_hasFDerivAt u
    hproj).neg
  rw [show (fun x : Fin n → ℝ ↦ negLogMap n x l) = -(Real.log ∘ fun z : Fin n → ℝ ↦ z l)
    from rfl, neg_smul]
  exact h1

private lemma negLogMapDeriv_abs_det {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ openSimplex n) :
    |(negLogMapDeriv n u).det| = ∏ l : Fin n, (u l)⁻¹ := by
  have hdet_eq : (negLogMapDeriv n u).det = ∏ l : Fin n, -(u l)⁻¹ := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        ((negLogMapDeriv n u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
          (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        Matrix.diagonal (fun l ↦ -(u l)⁻¹) := by
      ext i j
      simp only [negLogMapDeriv, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.basisFun_repr, Pi.basisFun_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [hmat, Matrix.det_diagonal]
  rw [hdet_eq, Finset.abs_prod]
  exact Finset.prod_congr rfl fun l _ ↦ by
    rw [abs_neg, abs_of_pos (inv_pos.mpr ((mem_openSimplex_iff.mp hu).1 l).1)]

private lemma negLogMap_wordOmega_eq_wordLambda (w : MultipleZeta.HoffmanWord)
    {u : Fin w.toList.length → ℝ} (hu : u ∈ openSimplex w.toList.length) :
    |(negLogMapDeriv w.toList.length u).det| • wordOmega w (negLogMap w.toList.length u) =
      wordLambda w u := by
  have hul : ∀ l, 0 < u l := fun l ↦ ((mem_openSimplex_iff.mp hu).1 l).1
  rw [smul_eq_mul, negLogMapDeriv_abs_det hu, wordOmega_apply, wordLambda_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  cases w.toList[l] with
  | y =>
    dsimp only [negLogMap]
    rw [neg_neg, Real.exp_log (hul l), one_div, Real.log_inv, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (hul l).ne', one_mul]
  | x => simp

/-- Integrability of the logarithmic $1$-form density `wordLambda w` on
`openSimplex w.toList.length` for every admissible Hoffman word $w \in \mathfrak{H}^0$. -/
theorem integrableOn_wordLambda_of_isHoffmanZeroWord {w : MultipleZeta.HoffmanWord}
    (hw : MultipleZeta.IsHoffmanZeroWord w) :
    IntegrableOn (wordLambda w) (openSimplex w.toList.length) := by
  have hint := integrableOn_wordOmega_of_isHoffmanZeroWord hw
  rw [← negLogMap_image_openSimplex w.toList.length,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (measurableSet_openSimplex w.toList.length)
      (fun _ hu ↦ negLogMap_hasFDerivWithinAt hu)
      (negLogMap_injOn_openSimplex w.toList.length)] at hint
  exact hint.congr_fun (fun u hu ↦ negLogMap_wordOmega_eq_wordLambda w hu)
    (measurableSet_openSimplex w.toList.length)

/-- Remark 3.2 (`main.tex` lines 363–375): under the change of variables $u_l = e^{-t_l}$, the
iterated integral `contMZVWordIntegral w` on `descendingSimplex w.toList.length` transforms into
the iterated integral of `wordLambda w` on `openSimplex w.toList.length`. -/
theorem contMZVWordIntegral_eq_openSimplex_lambda {w : MultipleZeta.HoffmanWord}
    (hw : MultipleZeta.IsHoffmanZeroWord w) :
    contMZVWordIntegral w = ∫ u in openSimplex w.toList.length, wordLambda w u := by
  have hint_omega := integrableOn_wordOmega_of_isHoffmanZeroWord hw
  have hint_lambda := integrableOn_wordLambda_of_isHoffmanZeroWord hw
  have hnn_omega : 0 ≤ᵐ[volume.restrict (descendingSimplex w.toList.length)] wordOmega w := by
    filter_upwards [ae_restrict_mem (measurableSet_descendingSimplex w.toList.length)] with t ht
    exact wordOmega_nonneg w (mem_descendingSimplex_iff.mp ht).1
  have hnn_lambda : 0 ≤ᵐ[volume.restrict (openSimplex w.toList.length)] wordLambda w := by
    filter_upwards [ae_restrict_mem (measurableSet_openSimplex w.toList.length)] with u hu
    exact wordLambda_nonneg w (mem_openSimplex_iff.mp hu).1
  have h0_omega : 0 ≤ contMZVWordIntegral w := by
    rw [contMZVWordIntegral_def]; exact integral_nonneg_of_ae hnn_omega
  have h0_lambda : 0 ≤ ∫ u in openSimplex w.toList.length, wordLambda w u :=
    integral_nonneg_of_ae hnn_lambda
  refine (ENNReal.ofReal_eq_ofReal_iff h0_omega h0_lambda).mp ?_
  rw [contMZVWordIntegral_def, ofReal_integral_eq_lintegral_ofReal hint_omega hnn_omega,
    ofReal_integral_eq_lintegral_ofReal hint_lambda hnn_lambda,
    ← negLogMap_image_openSimplex w.toList.length,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_openSimplex w.toList.length)
      (fun _ hu ↦ negLogMap_hasFDerivWithinAt hu)
      (negLogMap_injOn_openSimplex w.toList.length)]
  refine setLIntegral_congr_fun (measurableSet_openSimplex w.toList.length) fun u hu ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← smul_eq_mul,
    negLogMap_wordOmega_eq_wordLambda w hu]

/-- Remark 3.2 (`main.tex` lines 363–375): for every admissible index $k = [k_1, \dots, k_r]$,
$\zeta^{\mathcal{C}}(k_1, \dots, k_r) = \int_{0 < u_0 < \dots < u_{N-1} < 1}
\lambda_0(u_0) \cdots \lambda_{N-1}(u_{N-1})\,du$, where $\lambda_l(u) = (\log(1/u))^{-1}$ when
$l = k_0 + \dots + k_{j-1}$ and $\lambda_l(u) = u^{-1}$ otherwise. -/
theorem contMZVList_eq_openSimplex_lambda {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    contMZVList k = ∫ u in openSimplex k.sum,
      ∏ l : Fin k.sum,
        if (∃ j : Fin k.length, (k.take j.1).sum = l.1) then (Real.log (1 / u l))⁻¹
        else (u l)⁻¹ := by
  let w := MultipleZeta.hoffmanWordOfIndex k
  have hlen : w.toList.length = k.sum := wordOfIndex_toList_length hk
  rw [contMZVList_eq_contMZVWordIntegral hk hlast,
    contMZVWordIntegral_eq_openSimplex_lambda (isHoffmanZeroWord_hoffmanWordOfIndex hk hlast)]
  let e : (Fin w.toList.length → ℝ) ≃ᵐ (Fin k.sum → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr hlen)
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr hlen)
  have hsymm : ∀ (u : Fin k.sum → ℝ) (i : Fin w.toList.length),
      e.symm u i = u (finCongr hlen i) := fun _ _ ↦ rfl
  have hpre : e.symm ⁻¹' openSimplex w.toList.length = openSimplex k.sum := by
    ext u; simp only [mem_preimage, mem_openSimplex_iff, hsymm]
    constructor
    · rintro ⟨hu, hmono⟩
      refine ⟨fun l ↦ (Equiv.apply_symm_apply (finCongr hlen) l) ▸ hu _, fun i j hij ↦ ?_⟩
      simpa only [hsymm, Equiv.apply_symm_apply] using
        @hmono ((finCongr hlen).symm i) ((finCongr hlen).symm j)
          (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    · rintro ⟨hu, hmono⟩
      exact ⟨fun _ ↦ hu _, fun _ _ hij ↦ hmono (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))⟩
  rw [← hpre, ← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding _
    (openSimplex w.toList.length), hpre]
  refine setIntegral_congr_fun (measurableSet_openSimplex k.sum) fun u _ ↦ ?_
  rw [wordLambda_apply]
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
  have hval : (finCongr hlen i).1 = i.1 := finCongr_apply_coe hlen i
  rw [hsymm u i]
  cases hletter : w.toList[i.1]'i.isLt with
  | y =>
    have hex : ∃ j : Fin k.length, (k.take j.1).sum = (finCongr hlen i).1 :=
      hval ▸ (wordOfIndex_toList_getElem_eq_y_iff k hk i.1 i.isLt).mp hletter
    simp only [hex, ↓reduceIte]
  | x =>
    have hnex : ¬ ∃ j : Fin k.length, (k.take j.1).sum = (finCongr hlen i).1 := by
      rw [hval]; intro hex
      exact MultipleZeta.HoffmanLetter.noConfusion
        (hletter ▸ (wordOfIndex_toList_getElem_eq_y_iff k hk i.1 i.isLt).mpr hex)
    simp only [hnex, ↓reduceIte]

private noncomputable def mzvOmegaIntegrand (k : List ℕ) (t : Fin k.sum → ℝ) : ℝ :=
  ∏ l : Fin k.sum,
    if (∃ j : Fin k.length, (k.take j.1).sum = l.1) then (1 - t l)⁻¹ else (t l)⁻¹

private lemma mzvOmegaIntegrand_nonneg (k : List ℕ) {t : Fin k.sum → ℝ}
    (ht : ∀ l, t l ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ mzvOmegaIntegrand k t := by
  refine Finset.prod_nonneg fun l _ ↦ ?_
  split_ifs
  · exact inv_nonneg.mpr (sub_nonneg.mpr (ht l).2.le)
  · exact inv_nonneg.mpr (ht l).1.le

private lemma measurable_mzvOmegaIntegrand (k : List ℕ) : Measurable (mzvOmegaIntegrand k) := by
  refine Finset.measurable_prod Finset.univ fun l _ ↦ ?_
  split_ifs
  · exact (measurable_const.sub (measurable_pi_apply l)).inv
  · exact (measurable_pi_apply l).inv

private lemma summable_multipleZeta_of_two_le_head :
    ∀ (s : List ℕ), (∀ c ∈ s, 1 ≤ c) → (hs : s ≠ []) →
      2 ≤ s[0]'(List.length_pos_of_ne_nil hs) →
      Summable (fun m : {m : Fin s.length → ℕ // StrictAnti m} ↦
        ∏ i : Fin s.length, 1 / ((m.1 i + 1 : ℝ) ^ s[i]))
  | [], _, hs, _ => absurd rfl hs
  | s₀ :: ss, hs1, _, hs0 => by
    have hss : ∀ c ∈ ss, 1 ≤ c := fun c hc ↦ hs1 c (List.mem_cons_of_mem s₀ hc)
    let G : {n : Fin (ss.length + 1) → ℕ // Antitone n} → ℝ := fun n ↦
      (1 / ((n.1 0 + 1 : ℝ) ^ 2)) * ∏ i : Fin ss.length, (1 / ((n.1 i.succ + 1 : ℝ)))
    have hG_sum : Summable G := by
      rw [← (MultipleZeta.antitoneSuccEquiv ss.length).symm.summable_iff]
      refine (summable_sigma_of_nonneg fun _ ↦ by
        dsimp only [Function.comp_apply]; positivity).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      have hsum : (fun x : ℕ ↦ ∑' y : MultipleZeta.BoundedAntitone ss.length x,
          (G ∘ (MultipleZeta.antitoneSuccEquiv ss.length).symm) ⟨x, y⟩) =
          fun x : ℕ ↦ MultipleZeta.boundedAntitoneSum x ss.length / ((x + 1 : ℝ) ^ 1) := by
        ext x
        rw [tsum_fintype, pow_one, MultipleZeta.boundedAntitoneSum_def]
        simp only [Function.comp_apply, MultipleZeta.antitoneSuccEquiv_symm_apply_zero,
          MultipleZeta.antitoneSuccEquiv_symm_apply_succ, G]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [div_eq_mul_inv]
        rw [← inv_pow]
        ring
      rw [hsum]
      exact MultipleZeta.summable_boundedAntitoneSum_div_pow le_rfl ss.length
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (Summable.comp_injective hG_sum
        (show Function.Injective (fun m : {m : Fin (ss.length + 1) → ℕ // StrictAnti m} ↦
            (⟨m.1, m.2.antitone⟩ : {n : Fin (ss.length + 1) → ℕ // Antitone n})) from
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : {n : Fin (ss.length + 1) → ℕ // Antitone n} ↦
            x.1) h)))
    dsimp only [Function.comp_apply, List.length_cons, G]
    rw [Fin.prod_univ_succ]
    have hm0 : (1 : ℝ) ≤ m.1 0 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m.1 0)]
    have hhead_le : (1 : ℝ) / ((m.1 0 + 1 : ℝ) ^ (s₀ :: ss)[0]) ≤
        (1 : ℝ) / ((m.1 0 + 1 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm0 hs0)
    have htail_le : (∏ i : Fin ss.length,
          (1 : ℝ) / ((m.1 i.succ + 1 : ℝ) ^ (s₀ :: ss)[i.succ])) ≤
        ∏ i : Fin ss.length, (1 : ℝ) / ((m.1 i.succ + 1 : ℝ)) := by
      gcongr with i
      have hmi : (1 : ℝ) ≤ m.1 i.succ + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (m.1 i.succ)]
      have hge : 1 ≤ (s₀ :: ss)[i.succ] := hss ss[i] (List.getElem_mem i.isLt)
      simpa only [pow_one] using pow_le_pow_right₀ hmi hge
    exact mul_le_mul hhead_le htail_le (by positivity) (by positivity)

private def strictAntiReverseEquiv (k : List ℕ) :
    {m : Fin k.reverse.length → ℕ // StrictAnti m} ≃
      {p : Fin k.length → ℕ // StrictMono p} where
  toFun m := ⟨fun j ↦ m.1 (finCongr k.length_reverse.symm (Fin.rev j)),
    fun _ _ hij ↦ m.2 (by
      rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe]; exact Fin.rev_lt_rev.mpr hij)⟩
  invFun p := ⟨fun i ↦ p.1 (Fin.rev (finCongr k.length_reverse i)),
    fun _ _ hij ↦ p.2 (Fin.rev_lt_rev.mpr (by
      rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe]; exact Fin.lt_def.mp hij))⟩
  left_inv m := Subtype.ext (funext fun i ↦ congrArg m.1 (Fin.ext (by
    simp only [finCongr_apply_coe, Fin.val_rev]
    have hi : i.1 < k.length := k.length_reverse ▸ i.isLt
    omega)))
  right_inv p := Subtype.ext (funext fun j ↦ congrArg p.1 (Fin.ext (by
    simp only [finCongr_apply_coe, Fin.val_rev]; have hj := j.isLt; omega)))

/-- Bridge between the `main.tex` convention $\zeta(k_1, \dots, k_r) =
\sum_{0 < n_1 < \dots < n_r} \prod_{i=1}^r n_i^{-k_i}$ (`v2`, `line 378`) and
`MultipleZeta.multipleZeta s.reverse`, which sums over strictly antitone tuples. -/
theorem multipleZeta_reverse_eq_tsum_strictMono (s : List ℕ) :
    MultipleZeta.multipleZeta s.reverse =
      ∑' n : {n : Fin s.length → ℕ // StrictMono n},
        ∏ i : Fin s.length, 1 / ((n.1 i + 1 : ℝ) ^ s[i]) := by
  rw [MultipleZeta.multipleZeta_def, ← (strictAntiReverseEquiv s).symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  let eqv : Fin s.reverse.length ≃ Fin s.length := (finCongr s.length_reverse).trans Fin.revPerm
  refine Fintype.prod_equiv eqv _ _ fun i ↦ ?_
  have hget : s.reverse[i] = s[(eqv i).1] := by
    simp only [Fin.getElem_fin, List.getElem_reverse, eqv, Equiv.trans_apply,
      Fin.revPerm_apply, Fin.val_rev, finCongr_apply_coe]
    congr 1; omega
  rw [hget]
  rfl

private def prefixStrictMono {r : ℕ} (a : Fin r → ℕ) (j : Fin r) : ℕ :=
  (∑ i ∈ Finset.Iic j, a i) + j.1

private lemma prefixStrictMono_zero {r : ℕ} (a : Fin r → ℕ) (j : Fin r) (hj : j.1 = 0) :
    prefixStrictMono a j = a j := by
  have hIic : Finset.Iic j = {j} := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
    omega
  simp [prefixStrictMono, hIic, hj]

private lemma prefixStrictMono_step {r : ℕ} (a : Fin r → ℕ) (j : Fin r) (hj : 0 < j.1) :
    prefixStrictMono a j = prefixStrictMono a ⟨j.1 - 1, by omega⟩ + a j + 1 := by
  let j' : Fin r := ⟨j.1 - 1, by omega⟩
  have hIic : Finset.Iic j = insert j (Finset.Iic j') := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val]
    dsimp only [j']; omega
  have hnot : j ∉ Finset.Iic j' := by
    simp only [Finset.mem_Iic, Fin.le_iff_val_le_val]; dsimp only [j']; omega
  dsimp only [prefixStrictMono]; rw [hIic, Finset.sum_insert hnot]; dsimp only [j']; omega

private def natFunEquivStrictMono (r : ℕ) :
    (Fin r → ℕ) ≃ {p : Fin r → ℕ // StrictMono p} where
  toFun a := ⟨prefixStrictMono a, fun i j hij ↦ by
    dsimp only [prefixStrictMono]
    have hle := Finset.sum_le_sum_of_subset (f := a) (Finset.Iic_subset_Iic.mpr hij.le)
    have hlt : i.1 < j.1 := Fin.lt_def.mp hij
    omega⟩
  invFun p j := if h : j.1 = 0 then p.1 j else p.1 j - p.1 ⟨j.1 - 1, by omega⟩ - 1
  left_inv a := by
    ext j; by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte, prefixStrictMono_zero a j hj]
    · simp only [hj, ↓reduceDIte, prefixStrictMono_step a j (Nat.pos_of_ne_zero hj)]; omega
  right_inv p := Subtype.ext (funext fun j ↦ by
    have hrec : ∀ m (hm : m < r),
        prefixStrictMono (fun l ↦
          if h : l.1 = 0 then p.1 l else p.1 l - p.1 ⟨l.1 - 1, by omega⟩ - 1) ⟨m, hm⟩ =
          p.1 ⟨m, hm⟩ := by
      intro m; induction m with
      | zero => intro hm; rw [prefixStrictMono_zero _ ⟨0, hm⟩ rfl]; simp
      | succ m ih =>
        intro hm
        rw [prefixStrictMono_step _ ⟨m + 1, hm⟩ (Nat.succ_pos m),
          show (⟨(⟨m + 1, hm⟩ : Fin r).1 - 1, by omega⟩ : Fin r) = ⟨m, by omega⟩ from
            Fin.ext (Nat.add_sub_cancel m 1),
          ih (by omega)]
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        have hlt : p.1 ⟨m, by omega⟩ < p.1 ⟨m + 1, hm⟩ :=
          p.2 (Fin.lt_def.mpr (Nat.lt_succ_self m))
        omega
    exact hrec j.1 j.isLt)

private lemma prefixStrictMono_add_one {r : ℕ} (a : Fin r → ℕ) (j : Fin r) :
    prefixStrictMono a j + 1 = ∑ i ∈ Finset.Iic j, (a i + 1) := by
  dsimp only [prefixStrictMono]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Fin.card_Iic]
  omega

private lemma ofReal_multipleZeta_reverse_eq_tsum {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) (hne : k ≠ []) :
    ENNReal.ofReal (MultipleZeta.multipleZeta k.reverse) =
      ∑' a : Fin k.length → ℕ,
        ∏ j : Fin k.length, ENNReal.ofReal ((((∑ i ∈ Finset.Iic j, (a i +
          1) : ℕ) : ℝ) ^ k[j])⁻¹) := by
  have hk_rev : ∀ c ∈ k.reverse, 1 ≤ c := fun c hc ↦ hk c (List.mem_reverse.mp hc)
  have hrev_ne : k.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  have hrev_head : 2 ≤ k.reverse[0]'(List.length_pos_of_ne_nil hrev_ne) := by
    rw [List.getElem_reverse]; simpa [List.getLast_eq_getElem] using hlast hne
  have hsum := summable_multipleZeta_of_two_le_head k.reverse hk_rev hrev_ne hrev_head
  rw [MultipleZeta.multipleZeta_def,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hsum,
    ← (strictAntiReverseEquiv k).symm.tsum_eq, ← (natFunEquivStrictMono k.length).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  let p := natFunEquivStrictMono k.length a
  let m := (strictAntiReverseEquiv k).symm p
  have hprod_eq : (∏ i : Fin k.reverse.length, 1 / ((m.1 i + 1 : ℝ) ^ k.reverse[i])) =
      ∏ j : Fin k.length, (((∑ i ∈ Finset.Iic j, (a i + 1) : ℕ) : ℝ) ^ k[j])⁻¹ := by
    let eqv : Fin k.reverse.length ≃ Fin k.length := (finCongr k.length_reverse).trans Fin.revPerm
    refine Fintype.prod_equiv eqv _ _ fun i ↦ ?_
    have hm_val : m.1 i = p.1 (eqv i) := rfl
    have hki : k.reverse[i] = k[(eqv i).1] := by
      simp only [Fin.getElem_fin, List.getElem_reverse, eqv, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.val_rev, finCongr_apply_coe]
      congr 1; omega
    rw [hm_val, one_div, hki]
    congr 2; exact_mod_cast prefixStrictMono_add_one a (eqv i)
  rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]

private def finConsEquiv (r : ℕ) : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun a := (a 0, a ∘ Fin.succ)
  left_inv _ := rfl
  right_inv a := funext fun i ↦ by
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> rfl

private def mzvExponent : (k : List ℕ) → (Fin k.length → ℕ) → Fin k.sum → ℤ
  | [], _, l => Fin.elim0 l
  | c :: cs, a, l =>
      if l.1 = 0 then (a 0 : ℤ)
      else if hlt : l.1 < c then (-1 : ℤ)
      else mzvExponent cs (a ∘ Fin.succ) ⟨l.1 - c, by have := l.isLt; simp at this; omega⟩

private lemma prod_ofReal_mzvOmega_eq_tsum :
    ∀ (k : List ℕ) (_ : ∀ c ∈ k, 1 ≤ c) (t : Fin k.sum → ℝ) (_ : ∀ l, t l ∈ Set.Ioo (0 : ℝ) 1),
      (∏ l : Fin k.sum, ENNReal.ofReal
        (if (∃ j : Fin k.length, (k.take j.1).sum = l.1) then (1 - t l)⁻¹ else (t l)⁻¹)) =
        ∑' a : Fin k.length → ℕ, ∏ l : Fin k.sum, ENNReal.ofReal ((t l) ^ (mzvExponent k a l))
  | [], _, _, _ => by
    have hfin : (Fin ([] : List ℕ).length → ℕ) ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ Fin.elim0,
      fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
    rw [← hfin.symm.tsum_eq, tsum_fintype, Fintype.sum_unique]
    change (∏ l : Fin 0, ENNReal.ofReal _) = ∏ l : Fin 0, ENNReal.ofReal _
    simp
  | c :: cs, hk, t, ht => by
    have hc : 1 ≤ c := hk c List.mem_cons_self
    have hcs : ∀ y ∈ cs, 1 ≤ y := fun y hy ↦ hk y (List.mem_cons_of_mem c hy)
    have hc_sum : (c :: cs).sum = c + cs.sum := List.sum_cons
    let t' : Fin (c + cs.sum) → ℝ := t ∘ finCongr hc_sum.symm
    have ht' : ∀ l, t' l ∈ Set.Ioo (0 : ℝ) 1 := fun l ↦ ht _
    have hre : (∏ l : Fin (c :: cs).sum, ENNReal.ofReal
        (if (∃ j : Fin (c :: cs).length, ((c :: cs).take j.1).sum = l.1)
          then (1 - t l)⁻¹ else (t l)⁻¹)) =
        ∏ l : Fin (c + cs.sum), ENNReal.ofReal
          (if (∃ j : Fin (c :: cs).length, ((c :: cs).take j.1).sum = l.1)
            then (1 - t' l)⁻¹ else (t' l)⁻¹) :=
      Fintype.prod_equiv (finCongr hc_sum) _ _ fun l ↦ by
        have hll : finCongr hc_sum.symm (finCongr hc_sum l) = l := by
          rw [← finCongr_symm]; exact Equiv.symm_apply_apply _ _
        simp only [t', Function.comp_apply, hll, finCongr_apply_coe]
    rw [hre, Fin.prod_univ_add]
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    subst hc'; rw [Fin.prod_univ_succ]
    have h0_mem : ∃ j : Fin ((c' + 1) :: cs).length,
        (((c' + 1) :: cs).take j.1).sum = (Fin.castAdd cs.sum (0 : Fin (c' + 1))).1 := ⟨0, rfl⟩
    have h0_eq : ENNReal.ofReal (if (∃ j : Fin ((c' + 1) :: cs).length,
          (((c' + 1) :: cs).take j.1).sum = (Fin.castAdd cs.sum (0 : Fin (c' + 1))).1)
          then (1 - t' (Fin.castAdd cs.sum 0))⁻¹ else (t' (Fin.castAdd cs.sum 0))⁻¹) =
        ∑' a₀ : ℕ, ENNReal.ofReal (t' (Fin.castAdd cs.sum 0) ^ a₀) := by
      have ht0 := ht' (Fin.castAdd cs.sum 0)
      simp only [h0_mem, ↓reduceIte]
      rw [← (hasSum_geometric_of_lt_one ht0.1.le ht0.2).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg ht0.1.le _)
          (hasSum_geometric_of_lt_one ht0.1.le ht0.2).summable]
    have hmid_eq : (∏ i : Fin c', ENNReal.ofReal
        (if (∃ j : Fin ((c' + 1) :: cs).length,
            (((c' + 1) :: cs).take j.1).sum = (Fin.castAdd cs.sum i.succ).1)
          then (1 - t' (Fin.castAdd cs.sum i.succ))⁻¹
          else (t' (Fin.castAdd cs.sum i.succ))⁻¹)) =
        ∏ i : Fin c', ENNReal.ofReal ((t' (Fin.castAdd cs.sum i.succ))⁻¹) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hnex : ¬ ∃ j : Fin ((c' + 1) :: cs).length,
          (((c' + 1) :: cs).take j.1).sum = (Fin.castAdd cs.sum i.succ).1 := by
        rintro ⟨j, hj⟩; simp only [Fin.val_castAdd, Fin.val_succ] at hj
        obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
        · simp at hj
        · simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons] at hj; omega
      simp only [hnex, ↓reduceIte]
    have htail_eq : (∏ i : Fin cs.sum, ENNReal.ofReal
        (if (∃ j : Fin ((c' + 1) :: cs).length,
            (((c' + 1) :: cs).take j.1).sum = (Fin.natAdd (c' + 1) i).1)
          then (1 - t' (Fin.natAdd (c' + 1) i))⁻¹
          else (t' (Fin.natAdd (c' + 1) i))⁻¹)) =
        ∑' a' : Fin cs.length → ℕ, ∏ i : Fin cs.sum,
          ENNReal.ofReal (t' (Fin.natAdd (c' + 1) i) ^ (mzvExponent cs a' i)) := by
      rw [← prod_ofReal_mzvOmega_eq_tsum cs hcs (fun i ↦ t' (Fin.natAdd (c' + 1) i))
        (fun i ↦ ht' (Fin.natAdd (c' + 1) i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hiff : (∃ j : Fin ((c' + 1) :: cs).length,
          (((c' + 1) :: cs).take j.1).sum = (Fin.natAdd (c' + 1) i).1) ↔
          ∃ j' : Fin cs.length, (cs.take j'.1).sum = i.1 := by
        simp only [Fin.val_natAdd]; constructor
        · rintro ⟨j, hj⟩
          obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
          · simp at hj; omega
          · simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons] at hj
            exact ⟨j', by omega⟩
        · rintro ⟨j', hj'⟩; refine ⟨j'.succ, ?_⟩
          simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons]; omega
      simp only [hiff]
    rw [h0_eq, hmid_eq, htail_eq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod' (f := fun p : ℕ × (Fin cs.length → ℕ) ↦
        (ENNReal.ofReal (t' (Fin.castAdd cs.sum 0) ^ p.1) *
          ∏ i : Fin c', ENNReal.ofReal (t' (Fin.castAdd cs.sum i.succ))⁻¹) *
        ∏ i : Fin cs.sum, ENNReal.ofReal (t' (Fin.natAdd (c' + 1) i) ^ mzvExponent cs p.2 i))]
    conv_rhs => dsimp only [List.length_cons]
    rw [← (finConsEquiv cs.length).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    let a : Fin ((c' + 1) :: cs).length → ℕ := finConsEquiv cs.length p
    have hrhs : (∏ l : Fin ((c' + 1) :: cs).sum, ENNReal.ofReal ((t l) ^ (mzvExponent _ a l))) =
        ∏ l : Fin ((c' + 1) + cs.sum),
          ENNReal.ofReal ((t' l) ^ (mzvExponent ((c' + 1) :: cs) a (finCongr hc_sum.symm l))) :=
      Fintype.prod_equiv (finCongr hc_sum) _ _ fun l ↦ by
        have hll : finCongr hc_sum.symm (finCongr hc_sum l) = l := by
          rw [← finCongr_symm]; exact Equiv.symm_apply_apply _ _
        simp only [t', Function.comp_apply, hll]
    rw [hrhs, Fin.prod_univ_add, Fin.prod_univ_succ]
    have h0_exp : mzvExponent ((c' + 1) :: cs) a
        (finCongr hc_sum.symm (Fin.castAdd cs.sum 0)) = (p.1 : ℤ) := by
      have hv0 : (finCongr hc_sum.symm (Fin.castAdd cs.sum (0 : Fin (c' + 1)))).1 = 0 := by
        simp only [finCongr_apply_coe, Fin.val_castAdd, Fin.val_zero]
      dsimp only [mzvExponent]
      simp only [hv0, ↓reduceIte]
      rfl
    have hmid_exp : ∀ i : Fin c',
        mzvExponent ((c' + 1) :: cs) a (finCongr hc_sum.symm (Fin.castAdd cs.sum i.succ)) =
          (-1 : ℤ) := fun i ↦ by
      have hv : (finCongr hc_sum.symm (Fin.castAdd cs.sum i.succ)).1 = i.1 + 1 := by
        rw [finCongr_apply_coe, Fin.val_castAdd, Fin.val_succ]
      dsimp only [mzvExponent]
      split_ifs <;> [omega; rfl; omega]
    have htail_exp : ∀ i : Fin cs.sum,
        mzvExponent ((c' + 1) :: cs) a (finCongr hc_sum.symm (Fin.natAdd (c' + 1) i)) =
          mzvExponent cs p.2 i := fun i ↦ by
      have hv : (finCongr hc_sum.symm (Fin.natAdd (c' + 1) i)).1 = (c' + 1) + i.1 := by
        rw [finCongr_apply_coe, Fin.val_natAdd]
      dsimp only [mzvExponent]
      split_ifs <;> [omega; omega; skip]
      have hasucc : a ∘ Fin.succ = p.2 := funext fun _ ↦ rfl
      rw [hasucc]; congr 1; apply Fin.ext; dsimp only; omega
    simp_rw [h0_exp, hmid_exp, htail_exp, zpow_natCast, zpow_neg_one]

private lemma sum_Iic_mzvExponent_add {c : ℕ} (hc : 1 ≤ c) (cs : List ℕ)
    (a : Fin (c :: cs).length → ℕ) :
    (∀ i : Fin c,
      ∑ r ∈ Finset.Iic (finCongr (List.sum_cons (a := c) (l := cs)).symm
        (Fin.castAdd cs.sum i)), (mzvExponent (c :: cs) a r + 1) = (a 0 : ℤ) + 1) ∧
    (∀ m : Fin cs.sum,
      ∑ r ∈ Finset.Iic (finCongr (List.sum_cons (a := c) (l := cs)).symm
        (Fin.natAdd c m)), (mzvExponent (c :: cs) a r + 1) =
      ((a 0 : ℤ) + 1) +
        ∑ q ∈ Finset.Iic m, (mzvExponent cs (a ∘ Fin.succ) q + 1)) := by
  have hc_sum : (c :: cs).sum = c + cs.sum := List.sum_cons
  have hsum_split (bound : Fin (c :: cs).sum) :
      ∑ r ∈ Finset.Iic bound, (mzvExponent (c :: cs) a r + 1) =
        (∑ i : Fin c,
          if (finCongr hc_sum.symm (Fin.castAdd cs.sum i)).1 ≤ bound.1 then
            mzvExponent (c :: cs) a (finCongr hc_sum.symm (Fin.castAdd cs.sum i)) + 1
          else 0) +
        (∑ q : Fin cs.sum,
          if (finCongr hc_sum.symm (Fin.natAdd c q)).1 ≤ bound.1 then
            mzvExponent (c :: cs) a (finCongr hc_sum.symm (Fin.natAdd c q)) + 1
          else 0) := by
    have hfilt : Finset.Iic bound =
        Finset.univ.filter (fun r : Fin (c :: cs).sum ↦ r.1 ≤ bound.1) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    rw [hfilt, Finset.sum_filter,
      Fintype.sum_equiv (finCongr hc_sum) _
        (fun l ↦ if (finCongr hc_sum.symm l).1 ≤ bound.1 then
          mzvExponent (c :: cs) a (finCongr hc_sum.symm l) + 1 else 0)
        (fun r ↦ by
          have hrr : finCongr hc_sum.symm (finCongr hc_sum r) = r := by
            rw [← finCongr_symm]; exact Equiv.symm_apply_apply _ _
          rw [hrr]),
      Fin.sum_univ_add]
  have hhead (bound : Fin (c :: cs).sum) :
      (∑ i : Fin c,
        if (finCongr hc_sum.symm (Fin.castAdd cs.sum i)).1 ≤ bound.1 then
          mzvExponent (c :: cs) a (finCongr hc_sum.symm (Fin.castAdd cs.sum i)) + 1
        else 0) = (a 0 : ℤ) + 1 := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    have h0 : (finCongr hc_sum.symm (Fin.castAdd cs.sum (0 : Fin (c' + 1)))).1 = 0 := by
      simp only [finCongr_apply_coe, Fin.val_castAdd, Fin.val_zero]
    have hfirst : (if (finCongr hc_sum.symm (Fin.castAdd cs.sum (0 : Fin (c' + 1)))).1 ≤ bound.1
        then mzvExponent ((c' + 1) :: cs) a
          (finCongr hc_sum.symm (Fin.castAdd cs.sum (0 : Fin (c' + 1)))) + 1 else 0) =
        (a 0 : ℤ) + 1 := by
      dsimp only [mzvExponent]
      simp only [h0, Nat.zero_le, ↓reduceIte]
    have hrest : (∑ i : Fin c',
        if (finCongr hc_sum.symm (Fin.castAdd cs.sum i.succ)).1 ≤ bound.1 then
          mzvExponent ((c' + 1) :: cs) a
            (finCongr hc_sum.symm (Fin.castAdd cs.sum i.succ)) + 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hv : (finCongr hc_sum.symm (Fin.castAdd cs.sum i.succ)).1 = i.1 + 1 := by
        rw [finCongr_apply_coe, Fin.val_castAdd, Fin.val_succ]
      split_ifs with hle
      · dsimp only [mzvExponent]
        split_ifs <;> [omega; ring; omega]
      · rfl
    rw [hfirst, hrest, add_zero]
  constructor
  · intro i
    rw [hsum_split, hhead]
    have htail : (∑ q : Fin cs.sum,
        if (finCongr hc_sum.symm (Fin.natAdd c q)).1 ≤
            (finCongr hc_sum.symm (Fin.castAdd cs.sum i)).1 then
          mzvExponent (c :: cs) a (finCongr hc_sum.symm (Fin.natAdd c q)) + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        split_ifs with hle
        · simp only [finCongr_apply_coe, Fin.val_natAdd, Fin.val_castAdd] at hle; omega
        · rfl
    rw [htail, add_zero]
  · intro m
    rw [hsum_split, hhead]
    congr 1
    have hfilt : Finset.Iic m = Finset.univ.filter (fun q : Fin cs.sum ↦ q.1 ≤ m.1) := by
      ext q; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h1 h2
    · have hv1 : (finCongr hc_sum.symm (Fin.natAdd c q)).1 = c + q.1 := by
        rw [finCongr_apply_coe, Fin.val_natAdd]
      dsimp only [mzvExponent]
      split_ifs <;> [omega; omega; skip]
      congr 2; apply Fin.ext; dsimp only; omega
    · simp only [finCongr_apply_coe, Fin.val_natAdd] at h1; omega
    · simp only [finCongr_apply_coe, Fin.val_natAdd] at h1; omega
    · rfl

private lemma sum_Iic_mzvExponent_add_pos :
    ∀ (k : List ℕ) (_ : ∀ c ∈ k, 1 ≤ c) (a : Fin k.length → ℕ) (l : Fin k.sum),
      1 ≤ ∑ i ∈ Finset.Iic l, (mzvExponent k a i + 1)
  | [], _, _, l => Fin.elim0 l
  | c :: cs, hk, a, l => by
    have hc : 1 ≤ c := hk c List.mem_cons_self
    have hcs : ∀ y ∈ cs, 1 ≤ y := fun y hy ↦ hk y (List.mem_cons_of_mem c hy)
    have hc_sum : (c :: cs).sum = c + cs.sum := List.sum_cons
    obtain ⟨hleft, hright⟩ := sum_Iic_mzvExponent_add hc cs a
    let l' := finCongr hc_sum l
    have hll' : finCongr hc_sum.symm l' = l := by
      rw [← finCongr_symm]; exact Equiv.symm_apply_apply _ _
    rw [← hll']
    cases l' using Fin.addCases with
    | left i => rw [hleft i]; omega
    | right m =>
      rw [hright m]
      have htail := sum_Iic_mzvExponent_add_pos cs hcs (a ∘ Fin.succ) m
      omega

private lemma sum_Iic_succ_fin_rem {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (j : Fin n) :
    ∑ i ∈ Finset.Iic j.succ, f i = f 0 + ∑ i ∈ Finset.Iic j, f i.succ := by
  have hIic : Finset.Iic j.succ =
      insert (0 : Fin (n + 1)) ((Finset.Iic j).map (Fin.succEmb n)) := by
    rw [Fin.map_succEmb_Iic]
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioc, Fin.pos_iff_ne_zero]
    rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
  rw [hIic, Finset.sum_insert (by simp), Finset.sum_map]; rfl

private lemma prod_mzvExponent_inv_prefix :
    ∀ (k : List ℕ) (_ : ∀ c ∈ k, 1 ≤ c) (T : ℕ) (a : Fin k.length → ℕ),
      ∏ l : Fin k.sum, (((T : ℤ) + ∑ i ∈ Finset.Iic l, (mzvExponent k a i + 1) : ℤ) : ℝ)⁻¹ =
        ∏ j : Fin k.length, ((((T + ∑ i ∈ Finset.Iic j, (a i + 1) : ℕ) : ℝ)) ^ k[j])⁻¹
  | [], _, _, _ => by
    change (∏ l : Fin 0, _) = ∏ j : Fin 0, _
    simp
  | c :: cs, hk, T, a => by
    have hc : 1 ≤ c := hk c List.mem_cons_self
    have hcs : ∀ y ∈ cs, 1 ≤ y := fun y hy ↦ hk y (List.mem_cons_of_mem c hy)
    have hc_sum : (c :: cs).sum = c + cs.sum := List.sum_cons
    have hre : (∏ l : Fin (c :: cs).sum,
          (((T : ℤ) + ∑ i ∈ Finset.Iic l, (mzvExponent (c :: cs) a i + 1) : ℤ) : ℝ)⁻¹) =
        ∏ l : Fin (c + cs.sum),
          (((T : ℤ) + ∑ i ∈ Finset.Iic (finCongr hc_sum.symm l),
            (mzvExponent (c :: cs) a i + 1) : ℤ) : ℝ)⁻¹ :=
      Fintype.prod_equiv (finCongr hc_sum) _ _ fun l ↦ by
        have hll : finCongr hc_sum.symm (finCongr hc_sum l) = l := by
          rw [← finCongr_symm]; exact Equiv.symm_apply_apply _ _
        rw [hll]
    rw [hre, Fin.prod_univ_add]
    change _ = ∏ j : Fin (cs.length + 1),
      ((((T + ∑ i ∈ Finset.Iic j, (a i + 1) : ℕ) : ℝ)) ^ (c :: cs)[j])⁻¹
    rw [Fin.prod_univ_succ]
    obtain ⟨hleft, hright⟩ := sum_Iic_mzvExponent_add hc cs a
    have hL : (∏ i : Fin c, (((T : ℤ) + ∑ r ∈ Finset.Iic
          (finCongr hc_sum.symm (Fin.castAdd cs.sum i)),
            (mzvExponent (c :: cs) a r + 1) : ℤ) : ℝ)⁻¹) =
        ((((T + ∑ i ∈ Finset.Iic (0 : Fin (c :: cs).length), (a i + 1) : ℕ) : ℝ)) ^ c)⁻¹ := by
      have h0 : Finset.Iic (0 : Fin (c :: cs).length) = {0} := by ext i; simp
      rw [h0, Finset.sum_singleton]
      simp_rw [hleft, show (((T : ℤ) + ((a 0 : ℤ) + 1) : ℤ) : ℝ) = ((T + (a 0 + 1) : ℕ) : ℝ) by
        push_cast; ring, Finset.prod_const, Finset.card_fin, inv_pow]
    have hR : (∏ m : Fin cs.sum, (((T : ℤ) + ∑ r ∈ Finset.Iic
          (finCongr hc_sum.symm (Fin.natAdd c m)),
            (mzvExponent (c :: cs) a r + 1) : ℤ) : ℝ)⁻¹) =
        ∏ j : Fin cs.length, ((((T + ∑ i ∈ Finset.Iic j.succ,
          (a i + 1) : ℕ) : ℝ)) ^ (c :: cs)[j.succ])⁻¹ := by
      have hR1 : (∏ m : Fin cs.sum, (((T : ℤ) + ∑ r ∈ Finset.Iic
            (finCongr hc_sum.symm (Fin.natAdd c m)),
              (mzvExponent (c :: cs) a r + 1) : ℤ) : ℝ)⁻¹) =
          ∏ m : Fin cs.sum, ((((T + (a 0 + 1) : ℕ) : ℤ) +
            ∑ q ∈ Finset.Iic m, (mzvExponent cs (a ∘ Fin.succ) q + 1) : ℤ) : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun m _ ↦ by rw [hright m]; congr 2; push_cast; ring
      rw [hR1, prod_mzvExponent_inv_prefix cs hcs (T + (a 0 + 1)) (a ∘ Fin.succ)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sum_Iic_succ_fin_rem (fun i ↦ a i + 1) j, add_assoc]; rfl
    rw [hL, hR]; rfl

private lemma openSimplex_cons_mem_iff {m : ℕ} (t₀ : ℝ) (u : Fin (m + 1) → ℝ) :
    Fin.cons t₀ u ∈ openSimplex (m + 2) ↔
      u ∈ openSimplex (m + 1) ∧ t₀ ∈ Set.Ioo (0 : ℝ) (u 0) := by
  simp only [mem_openSimplex_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hmem, hmono⟩
    refine ⟨⟨fun i ↦ hmem i.succ, fun _ _ hij ↦ ?_⟩, (hmem 0).1, ?_⟩
    · simpa only [Fin.cons_succ] using hmono (Fin.succ_lt_succ_iff.mpr hij)
    · simpa only [Fin.cons_zero, Fin.cons_succ] using hmono (Fin.succ_pos (0 : Fin (m + 1)))
  · rintro ⟨⟨hmem_u, hmono_u⟩, ht0_pos, ht0_lt⟩
    refine ⟨fun l ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ l
      · exact ⟨ht0_pos, ht0_lt.trans (hmem_u 0).2⟩
      · exact hmem_u i
    · obtain rfl | ⟨i', rfl⟩ := Fin.eq_zero_or_eq_succ i
      · obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
        · exact absurd hij (lt_irrefl _)
        · simpa only [Fin.cons_zero, Fin.cons_succ] using
            ht0_lt.trans_le (hmono_u.monotone (Fin.zero_le j'))
      · obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
        · exact absurd hij (Fin.not_lt_zero _)
        · simpa only [Fin.cons_succ] using hmono_u (Fin.succ_lt_succ_iff.mp hij)

private lemma lintegral_Ioo_pow_ofReal {m : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ m) =
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹ * b ^ (m + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ m) (Set.Ioo (0 : ℝ) b) :=
    (continuous_pow m).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) b)] fun t : ℝ ↦ t ^ m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact pow_nonneg ht.1.le m
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hb.le, integral_pow]
  simp only [Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero m), sub_zero,
    div_eq_mul_inv, mul_comm]

private lemma lintegral_openSimplex_zpow :
    ∀ (n : ℕ), 1 ≤ n → ∀ (e : Fin n → ℤ),
      (∀ l : Fin n, 1 ≤ ∑ i ∈ Finset.Iic l, (e i + 1)) →
      ∫⁻ t in openSimplex n, ∏ l : Fin n, ENNReal.ofReal (t l ^ e l) =
        ∏ l : Fin n, ENNReal.ofReal (((∑ i ∈ Finset.Iic l, (e i + 1) : ℤ) : ℝ)⁻¹) := by
  intro n; induction n with
  | zero => intro hn; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ e hsum
      have h0_iic : Finset.Iic (0 : Fin 1) = {0} := by ext i; simp [Fin.eq_zero i]
      have he0 : 0 ≤ e 0 := by have h1 := hsum 0; rw [h0_iic, Finset.sum_singleton] at h1; omega
      let d : ℕ := (e 0).toNat
      have hd : (d : ℤ) = e 0 := Int.toNat_of_nonneg he0
      let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
      have hpre : em.symm ⁻¹' openSimplex 1 = Set.Ioo (0 : ℝ) 1 := by
        ext u; simp only [mem_preimage, mem_openSimplex_iff, mem_Ioo]
        refine ⟨fun h ↦ h.1 0, fun hu ↦ ⟨fun _ ↦ hu, fun i j hij ↦ ?_⟩⟩
        have := Fin.eq_zero i; have := Fin.eq_zero j; subst_vars; exact absurd hij (lt_irrefl _)
      rw [← (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm.setLIntegral_comp_preimage_emb
        em.symm.measurableEmbedding _ (openSimplex 1), hpre]
      have hfun : (fun u : ℝ ↦ ∏ l : Fin 1, ENNReal.ofReal (em.symm u l ^ e l)) =
          fun u : ℝ ↦ ENNReal.ofReal (u ^ d) := by
        ext u; simp only [em, Fin.prod_univ_one, MeasurableEquiv.piUnique_symm_apply, ← hd,
          zpow_natCast]; rfl
      rw [hfun, lintegral_Ioo_pow_ofReal zero_lt_one, one_pow, mul_one,
        Fin.prod_univ_one, h0_iic, Finset.sum_singleton, ← hd]
      push_cast; rfl
    | succ m' =>
      intro _ e hsum
      have h0_iic : Finset.Iic (0 : Fin (m' + 2)) = {0} := by ext i; simp
      have he0 : 0 ≤ e 0 := by have h1 := hsum 0; rw [h0_iic, Finset.sum_singleton] at h1; omega
      let d : ℕ := (e 0).toNat
      have hd : (d : ℤ) = e 0 := Int.toNat_of_nonneg he0
      let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0
      have hsymm_eq : ∀ p : ℝ × (Fin (m' + 1) → ℝ), em.symm p = Fin.cons p.1 p.2 := fun p ↦ by
        ext i; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> simp
      let S : Set (ℝ × (Fin (m' + 1) → ℝ)) :=
        {p | p.2 ∈ openSimplex (m' + 1) ∧ p.1 ∈ Set.Ioo (0 : ℝ) (p.2 0)}
      have hpre : em.symm ⁻¹' openSimplex (m' + 2) = S := by
        ext ⟨t₀, u⟩; simp only [mem_preimage, hsymm_eq, openSimplex_cons_mem_iff, S, mem_ofPred_eq]
      have hS_meas : MeasurableSet S := by
        have heq : S = (Set.univ ×ˢ openSimplex (m' + 1)) ∩
            ({p : ℝ × (Fin (m' + 1) → ℝ) | 0 < p.1} ∩
              {p : ℝ × (Fin (m' + 1) → ℝ) | p.1 < p.2 0}) := by
          ext ⟨t₀, u⟩; simp [S, Set.mem_Ioo, and_assoc]
        rw [heq]
        exact (MeasurableSet.univ.prod (measurableSet_openSimplex _)).inter
          ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
            (isOpen_lt continuous_fst
              ((continuous_apply (A := fun _ : Fin (m' + 1) ↦ ℝ) 0).comp
                continuous_snd)).measurableSet)
      let F : ℝ × (Fin (m' + 1) → ℝ) → ENNReal := fun p ↦
        ENNReal.ofReal (p.1 ^ e 0) * ∏ i : Fin (m' + 1), ENNReal.ofReal (p.2 i ^ e i.succ)
      have hF_meas : Measurable F := by fun_prop
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ)
        0).symm.setLIntegral_comp_preimage_emb em.symm.measurableEmbedding _
        (openSimplex (m' + 2)), hpre]
      have hcong : (fun p : ℝ × (Fin (m' + 1) → ℝ) ↦
          ∏ l : Fin (m' + 2), ENNReal.ofReal (em.symm p l ^ e l)) = F := funext fun p ↦ by
        rw [hsymm_eq p, Fin.prod_univ_succ]; rfl
      change ∫⁻ p in S, (fun p ↦ ∏ l : Fin (m' + 2), ENNReal.ofReal (em.symm p l ^ e l)) p = _
      rw [hcong]
      rw [← lintegral_indicator hS_meas]
      have hind_eq : S.indicator F = fun p : ℝ × (Fin (m' + 1) → ℝ) ↦
          (openSimplex (m' + 1)).indicator
            (fun u ↦ (Set.Ioo (0 : ℝ) (u 0)).indicator (fun t₀ ↦ F (t₀, u)) p.1) p.2 := by
        ext ⟨t₀, u⟩
        by_cases hu : u ∈ openSimplex (m' + 1)
        · by_cases ht : t₀ ∈ Set.Ioo (0 : ℝ) (u 0)
          · have hmem : (t₀, u) ∈ S := ⟨hu, ht⟩; simp [hmem, hu, ht]
          · have hmem : (t₀, u) ∉ S := fun h ↦ ht h.2; simp [hmem, hu, ht]
        · have hmem : (t₀, u) ∉ S := fun h ↦ hu h.1; simp [hmem, hu]
      rw [hind_eq, Measure.volume_eq_prod, lintegral_prod_symm _
        ((hF_meas.indicator hS_meas).aemeasurable.congr (Filter.Eventually.of_forall fun p ↦ by
          rw [hind_eq]))]
      have hinner : ∀ u, (∫⁻ t₀, (openSimplex (m' + 1)).indicator
            (fun u ↦ (Set.Ioo (0 : ℝ) (u 0)).indicator (fun t₀ ↦ F (t₀, u)) t₀) u) =
          (openSimplex (m' + 1)).indicator (fun u ↦
            ENNReal.ofReal (((d + 1 : ℕ) : ℝ)⁻¹ * (u 0) ^ (d + 1)) *
              ∏ i : Fin (m' + 1), ENNReal.ofReal (u i ^ e i.succ)) u := fun u ↦ by
        by_cases hu : u ∈ openSimplex (m' + 1)
        · simp only [Set.indicator_of_mem hu]; rw [lintegral_indicator measurableSet_Ioo]
          have hpow_eq : (fun t₀ : ℝ ↦ F (t₀, u)) = fun t₀ : ℝ ↦
              ENNReal.ofReal (t₀ ^ d) * ∏ i : Fin (m' + 1), ENNReal.ofReal (u i ^ e i.succ) :=
            funext fun t₀ ↦ by dsimp only [F]; rw [← hd, zpow_natCast]
          rw [hpow_eq, lintegral_mul_const _ (by fun_prop),
            lintegral_Ioo_pow_ofReal ((mem_openSimplex_iff.mp hu).1 0).1]
        · simp [Set.indicator_of_notMem hu]
      simp_rw [hinner, lintegral_indicator (measurableSet_openSimplex _)]
      let e' : Fin (m' + 1) → ℤ := fun i ↦
        if i = 0 then e 0 + 1 + e (0 : Fin (m' + 1)).succ else e i.succ
      have hsum_eq : ∀ l : Fin (m' + 1),
          ∑ i ∈ Finset.Iic l, (e' i + 1) = ∑ i ∈ Finset.Iic l.succ, (e i + 1) := fun l ↦ by
        obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ l
        · have h0' : Finset.Iic (0 : Fin (m' + 1)) = {0} := by ext i; simp
          rw [h0', Finset.sum_singleton, sum_Iic_succ_fin_rem, h0', Finset.sum_singleton]
          simp only [e', ↓reduceIte]; ring
        · rw [sum_Iic_succ_fin_rem, sum_Iic_succ_fin_rem, sum_Iic_succ_fin_rem]
          simp only [e', ↓reduceIte, Fin.succ_ne_zero]; ring
      have hsplit : (∫⁻ u in openSimplex (m' + 1),
            ENNReal.ofReal (((d + 1 : ℕ) : ℝ)⁻¹ * u 0 ^ (d + 1)) *
              ∏ i : Fin (m' + 1), ENNReal.ofReal (u i ^ e i.succ)) =
          ENNReal.ofReal (((d + 1 : ℕ) : ℝ)⁻¹) *
            ∫⁻ u in openSimplex (m' + 1), ∏ i : Fin (m' + 1), ENNReal.ofReal (u i ^ e' i) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun (measurableSet_openSimplex _) fun u hu ↦ ?_
        have hu0 : 0 < u 0 := ((mem_openSimplex_iff.mp hu).1 0).1
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]; congr 1
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hu0.le _), ← zpow_natCast, ← zpow_add₀ hu0.ne']
        have he0' : ((d + 1 : ℕ) : ℤ) + e (0 : Fin (m' + 1)).succ = e' 0 := by
          simp only [e', ↓reduceIte, Nat.cast_add, Nat.cast_one, hd]
        have htail' : (∏ i : Fin m', ENNReal.ofReal (u i.succ ^ e i.succ.succ)) =
            ∏ i : Fin m', ENNReal.ofReal (u i.succ ^ e' i.succ) :=
          Finset.prod_congr rfl fun i _ ↦ by simp [e', Fin.succ_ne_zero]
        rw [he0', htail']
      rw [hsplit, ih (Nat.succ_pos m') e' (fun l ↦ (hsum_eq l).symm ▸ hsum l.succ)]
      conv_rhs => rw [Fin.prod_univ_succ]
      congr 1
      · rw [h0_iic, Finset.sum_singleton, ← hd]; push_cast; rfl
      · exact Finset.prod_congr rfl fun l _ ↦ by rw [hsum_eq l]

/-- Remark 3.2 (`main.tex` lines 376–387): for every admissible index $k = [k_1, \dots, k_r]$,
the classical multiple zeta value $\zeta(k_1, \dots, k_r)$ (`MultipleZeta.multipleZeta k.reverse`)
is given by the simplex integral
$\int_{0 < t_0 < \dots < t_{N-1} < 1} \omega_0(t_0) \cdots \omega_{N-1}(t_{N-1})\,dt$, where
$\omega_l(t) = (1 - t)^{-1}$ when $l = k_0 + \dots + k_{j-1}$ and $\omega_l(t) = t^{-1}$
otherwise. -/
theorem multipleZeta_reverse_eq_openSimplex_omega {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    MultipleZeta.multipleZeta k.reverse = ∫ t in openSimplex k.sum,
      ∏ l : Fin k.sum,
        if (∃ j : Fin k.length, (k.take j.1).sum = l.1) then (1 - t l)⁻¹ else (t l)⁻¹ := by
  by_cases hne : k = []
  · subst hne; rw [List.reverse_nil, MultipleZeta.multipleZeta_nil]
    change (1 : ℝ) = ∫ t in openSimplex 0, ∏ l : Fin 0, _
    have huniv : openSimplex 0 = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ mem_openSimplex_iff.mpr ⟨fun l ↦ Fin.elim0 l,
        fun l ↦ Fin.elim0 l⟩
    have hfun : (fun t : Fin 0 → ℝ ↦ ∏ l : Fin 0,
        if (∃ j : Fin ([] : List ℕ).length, (([] : List ℕ).take j.1).sum = l.1)
          then (1 - t l)⁻¹ else (t l)⁻¹) = fun _ ↦ (1 : ℝ) := by ext t; simp
    rw [huniv, hfun]; simp [volume_pi, Measure.pi_empty_univ, measureReal_def]
  · change MultipleZeta.multipleZeta k.reverse = ∫ t in openSimplex k.sum, mzvOmegaIntegrand k t
    have hk_sum_pos : 1 ≤ k.sum := by
      cases k with
      | nil => exact absurd rfl hne
      | cons c cs => have hc := hk c List.mem_cons_self; rw [List.sum_cons]; omega
    have hlint_eq : ∫⁻ t in openSimplex k.sum, ENNReal.ofReal (mzvOmegaIntegrand k t) =
        ENNReal.ofReal (MultipleZeta.multipleZeta k.reverse) := by
      have hpt : ∀ t ∈ openSimplex k.sum, ENNReal.ofReal (mzvOmegaIntegrand k t) =
          ∑' a : Fin k.length → ℕ,
            ∏ l : Fin k.sum, ENNReal.ofReal (t l ^ mzvExponent k a l) := fun t ht ↦ by
        rw [mem_openSimplex_iff] at ht
        rw [mzvOmegaIntegrand, ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ by
          split_ifs
          · exact inv_nonneg.mpr (sub_nonneg.mpr (ht.1 l).2.le)
          · exact inv_nonneg.mpr (ht.1 l).1.le)]
        exact prod_ofReal_mzvOmega_eq_tsum k hk t ht.1
      have hmeas : ∀ a : Fin k.length → ℕ,
          AEMeasurable (fun t : Fin k.sum → ℝ ↦
            ∏ l : Fin k.sum, ENNReal.ofReal (t l ^ mzvExponent k a l))
            (volume.restrict (openSimplex k.sum)) := fun a ↦
        (Finset.measurable_prod Finset.univ fun l _ ↦
          ENNReal.measurable_ofReal.comp ((measurable_pi_apply l).pow_const _)).aemeasurable
      rw [setLIntegral_congr_fun (measurableSet_openSimplex k.sum) hpt, lintegral_tsum hmeas]
      have hterm : ∀ a : Fin k.length → ℕ,
          (∫⁻ t in openSimplex k.sum,
            ∏ l : Fin k.sum, ENNReal.ofReal (t l ^ mzvExponent k a l)) =
          ∏ j : Fin k.length,
            ENNReal.ofReal ((((∑ i ∈ Finset.Iic j, (a i + 1) : ℕ) : ℝ) ^ k[j])⁻¹) := fun a ↦ by
        rw [lintegral_openSimplex_zpow k.sum hk_sum_pos (mzvExponent k a)
          (sum_Iic_mzvExponent_add_pos k hk a)]
        have hpos_fac : ∀ l : Fin k.sum,
            0 ≤ ((∑ i ∈ Finset.Iic l, (mzvExponent k a i + 1) : ℤ) : ℝ)⁻¹ := fun l ↦ by
          have hl := sum_Iic_mzvExponent_add_pos k hk a l
          exact inv_nonneg.mpr (by exact_mod_cast (by omega :
            (0 : ℤ) ≤ ∑ i ∈ Finset.Iic l, (mzvExponent k a i + 1)))
        rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ hpos_fac l),
          ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
        congr 1; simpa only [Nat.cast_zero, zero_add] using prod_mzvExponent_inv_prefix k hk 0 a
      simp_rw [hterm]
      exact (ofReal_multipleZeta_reverse_eq_tsum hk hlast hne).symm
    have hnn : 0 ≤ᵐ[volume.restrict (openSimplex k.sum)] mzvOmegaIntegrand k := by
      filter_upwards [ae_restrict_mem (measurableSet_openSimplex k.sum)] with t ht
      exact mzvOmegaIntegrand_nonneg k (mem_openSimplex_iff.mp ht).1
    have hint : IntegrableOn (mzvOmegaIntegrand k) (openSimplex k.sum) :=
      ⟨(measurable_mzvOmegaIntegrand k).aestronglyMeasurable,
        by rw [hasFiniteIntegral_iff_ofReal hnn, hlint_eq]; exact ENNReal.ofReal_lt_top⟩
    have hmzv_nn : 0 ≤ MultipleZeta.multipleZeta k.reverse := by
      rw [MultipleZeta.multipleZeta_def]
      exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    refine (ENNReal.ofReal_eq_ofReal_iff hmzv_nn (integral_nonneg_of_ae hnn)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn, hlint_eq]

end RemarkThreeTwo

end Papers.arxiv_2111_15062
