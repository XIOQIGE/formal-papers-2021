module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15062.ShuffleAlgebra

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shuffle Product and Algebra Structure of Continuous Multiple Zeta Values

This module completes the formalization of Section 3.1 (and the algebra closure statement of
Section 1) of Jiangtao Li's paper `"A continuous version of multiple zeta functions and multiple
zeta values"` (`arXiv:2111.15062` v2, `main.tex`). The Remark 3.2
change-of-variables iterated-integral formula (`wordLambda`, `contMZVList_eq_openSimplex_lambda`,
`multipleZeta_reverse_eq_openSimplex_omega`) lives in `Papers.arxiv_2111_15062.IteratedIntegrals`.

1. **Iterated-integral shuffle product**: using an upper-bounded descending simplex
   $0 < t_{n-1} < \dots < t_0 < B$ ($B \in \mathrm{WithTop}\,\mathbb{R}$) and Tonelli's theorem
   to split the outer $(t_0, s_0)$ domain along the measure-zero diagonal $\{t_0 = s_0\}$, we
   prove Chen's shuffle product identity for word integrals
   (`contMZVWordIntegral_mul_eq_sum_wordShuffle`).
2. **Shuffle homomorphism and $\mathbb{Q}$-algebra structure**: combining the iterated-integral
   representation from `Papers.arxiv_2111_15062.ShuffleAlgebra` with the word-integral shuffle
   identity, we prove:
   - `contMZVLinearEval_hoffmanShuffle`: $Z(f \mathbin{\mathrm{sh}} g) = Z(f) Z(g)$ on
     $\mathfrak{H}^0$,
   - `contMZVList_mul_eq_hoffmanShuffle` (Theorem `\label{shu}`): continuous multiple zeta values
     satisfy the shuffle product,
   - `contMZVSpace_mul_mem` and `contMZVSubalgebra`: the $\mathbb{Q}$-linear space
     $\mathcal{Z}^{\mathcal{C}}$ is closed under multiplication and forms a $\mathbb{Q}$-subalgebra
     of $\mathbb{R}$,
   - `contMZVShuffleAlgHom` and `contMZVShuffleAlgHom_surjective` (Theorem `\label{shuf}`):
     $Z : \mathfrak{H}^0 \to \mathcal{Z}^{\mathcal{C}}$ is a surjective $\mathbb{Q}$-algebra
     homomorphism under the shuffle product.

## Main declarations

- `Papers.arxiv_2111_15062.contMZVWordIntegral_mul_eq_sum_wordShuffle`
- `Papers.arxiv_2111_15062.contMZVLinearEval_hoffmanShuffle`
- `Papers.arxiv_2111_15062.contMZVList_mul_eq_hoffmanShuffle`
- `Papers.arxiv_2111_15062.contMZVSpace_mul_mem`
- `Papers.arxiv_2111_15062.contMZVSubalgebra`
- `Papers.arxiv_2111_15062.contMZVShuffleAlgHom`
- `Papers.arxiv_2111_15062.contMZVShuffleAlgHom_surjective`
- `Papers.arxiv_2111_15062.contMZVShuffleAlgHom_nonvacuous`

## Source correspondence

- `main.tex` (`arXiv:2111.15062` v2, Section 1 `lines 129–136`,
  Theorem `\label{shu}` and algebra closure of $\mathcal{Z}^{\mathcal{C}}$):
  `contMZVList_mul_eq_hoffmanShuffle`, `contMZVSpace_mul_mem`, `contMZVSubalgebra`.
- `main.tex` (`arXiv:2111.15062` v2, Section 3.1 `lines 319–361`,
  Theorem `\label{shuf}`):
  `contMZVWordIntegral_mul_eq_sum_wordShuffle`, `contMZVLinearEval_hoffmanShuffle`,
  `contMZVShuffleAlgHom`, `contMZVShuffleAlgHom_surjective`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set

/-! ### 1. Upper-Bounded Iterated Integrals and Chen's Shuffle Identity -/

section IteratedIntegralShuffle

private def intervalBelow (B : WithTop ℝ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ (x : WithTop ℝ) < B}

private lemma measurableSet_intervalBelow (B : WithTop ℝ) : MeasurableSet (intervalBelow B) := by
  cases B with
  | top =>
    have heq : intervalBelow ⊤ = Set.Ioi (0 : ℝ) := by
      ext x; simp [intervalBelow, WithTop.coe_lt_top]
    rw [heq]; exact measurableSet_Ioi
  | coe b =>
    have heq : intervalBelow (b : WithTop ℝ) = Set.Ioo (0 : ℝ) b := by
      ext x; simp [intervalBelow, WithTop.coe_lt_coe]
    rw [heq]; exact measurableSet_Ioo

private def descendingSimplexBelow (n : ℕ) (B : WithTop ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ l, 0 < t l ∧ (t l : WithTop ℝ) < B) ∧ StrictAnti t}

private lemma descendingSimplexBelow_top (n : ℕ) :
    descendingSimplexBelow n ⊤ = descendingSimplex n := by
  ext t
  simp [descendingSimplexBelow, mem_descendingSimplex_iff, WithTop.coe_lt_top]

private lemma measurableSet_descendingSimplexBelow (n : ℕ) (B : WithTop ℝ) :
    MeasurableSet (descendingSimplexBelow n B) := by
  have heq : descendingSimplexBelow n B =
      descendingSimplex n ∩ Set.univ.pi (fun _ : Fin n ↦ intervalBelow B) := by
    ext t
    simp only [descendingSimplexBelow, mem_inter_iff, mem_descendingSimplex_iff, mem_univ_pi,
      intervalBelow, mem_ofPred_eq]
    constructor
    · rintro ⟨h, ha⟩; exact ⟨⟨fun l ↦ (h l).1, ha⟩, h⟩
    · rintro ⟨⟨_, ha⟩, h⟩; exact ⟨h, ha⟩
  rw [heq]
  exact (measurableSet_descendingSimplex n).inter
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_intervalBelow B)

private lemma descendingSimplexBelow_cons_iff {m : ℕ} (B : WithTop ℝ) (t₀ : ℝ)
    (u : Fin m → ℝ) :
    Fin.cons t₀ u ∈ descendingSimplexBelow (m + 1) B ↔
      t₀ ∈ intervalBelow B ∧ u ∈ descendingSimplexBelow m (t₀ : WithTop ℝ) := by
  simp only [descendingSimplexBelow, intervalBelow, mem_ofPred_eq]
  constructor
  · rintro ⟨hb, hanti⟩
    refine ⟨hb 0, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · refine ⟨(hb i.succ).1, WithTop.coe_lt_coe.mpr ?_⟩
      simpa only [Fin.cons_zero, Fin.cons_succ] using hanti (Fin.succ_pos i)
    · simpa only [Fin.cons_succ] using hanti (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨⟨ht0, htB⟩, ⟨hub, huanti⟩⟩
    refine ⟨fun l ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ l
      · exact ⟨ht0, htB⟩
      · exact ⟨(hub i).1, (hub i).2.trans htB⟩
    · obtain rfl | ⟨i', rfl⟩ := Fin.eq_zero_or_eq_succ i
      · obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
        · exact absurd hij (lt_irrefl _)
        · simpa only [Fin.cons_zero, Fin.cons_succ] using WithTop.coe_lt_coe.mp (hub j').2
      · obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
        · exact absurd hij (Fin.not_lt_zero _)
        · simpa only [Fin.cons_succ] using huanti (Fin.succ_lt_succ_iff.mp hij)

private noncomputable def letterDensity (a : MultipleZeta.HoffmanLetter) (x : ℝ) : ENNReal :=
  match a with
  | .y => ENNReal.ofReal (Real.exp (-x) / x)
  | .x => 1

private lemma measurable_letterDensity (a : MultipleZeta.HoffmanLetter) :
    Measurable (letterDensity a) := by
  cases a with
  | y =>
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp measurable_neg).div measurable_id)
  | x => exact measurable_const

private noncomputable def wordLIntegral (u : List MultipleZeta.HoffmanLetter) (B : WithTop ℝ) :
    ENNReal :=
  ∫⁻ t in descendingSimplexBelow u.length B,
    ∏ l : Fin u.length, letterDensity u[l] (t l)

private lemma wordLIntegral_nil (B : WithTop ℝ) : wordLIntegral [] B = 1 := by
  unfold wordLIntegral
  have huniv : descendingSimplexBelow 0 B = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ ⟨fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩
  simp [huniv, volume_pi, Measure.pi_empty_univ]

private lemma measurable_wordLIntegral (u : List MultipleZeta.HoffmanLetter) :
    Measurable (fun x : ℝ ↦ wordLIntegral u (x : WithTop ℝ)) := by
  let S : Set (ℝ × (Fin u.length → ℝ)) :=
    {p | p.2 ∈ descendingSimplexBelow u.length (p.1 : WithTop ℝ)}
  have hS_meas : MeasurableSet S := by
    have heq : S = (Prod.snd ⁻¹' descendingSimplex u.length) ∩
        ⋂ l : Fin u.length, {p : ℝ × (Fin u.length → ℝ) | p.2 l < p.1} := by
      ext ⟨x, t⟩
      simp only [S, descendingSimplexBelow, mem_inter_iff, mem_preimage, mem_descendingSimplex_iff,
        mem_iInter, mem_ofPred_eq, WithTop.coe_lt_coe]
      constructor
      · rintro ⟨h, ha⟩; exact ⟨⟨fun l ↦ (h l).1, ha⟩, fun l ↦ (h l).2⟩
      · rintro ⟨⟨hp, ha⟩, hlt⟩; exact ⟨fun l ↦ ⟨hp l, hlt l⟩, ha⟩
    rw [heq]
    refine (measurable_snd (measurableSet_descendingSimplex u.length)).inter
      (MeasurableSet.iInter fun l ↦ ?_)
    exact (isOpen_lt (f := fun p : ℝ × (Fin u.length → ℝ) ↦ p.2 l)
      (g := fun p : ℝ × (Fin u.length → ℝ) ↦ p.1) (by fun_prop) (by fun_prop)).measurableSet
  let F : ℝ × (Fin u.length → ℝ) → ENNReal :=
    fun p ↦ ∏ l : Fin u.length, letterDensity u[l] (p.2 l)
  have hF_meas : Measurable F :=
    Finset.measurable_prod Finset.univ fun l _ ↦
      (measurable_letterDensity _).comp ((measurable_pi_apply l).comp measurable_snd)
  have hmeas : Measurable (fun x : ℝ ↦ ∫⁻ t : Fin u.length → ℝ, S.indicator F (x, t)) :=
    (hF_meas.indicator hS_meas).lintegral_prod_right'
  have hfun : (fun x : ℝ ↦ wordLIntegral u (x : WithTop ℝ)) =
      fun x : ℝ ↦ ∫⁻ t : Fin u.length → ℝ, S.indicator F (x, t) := by
    ext x
    unfold wordLIntegral
    rw [← lintegral_indicator (measurableSet_descendingSimplexBelow u.length (x : WithTop ℝ))]
    rfl
  rw [hfun]; exact hmeas

private lemma wordLIntegral_cons (a : MultipleZeta.HoffmanLetter)
    (u : List MultipleZeta.HoffmanLetter) (B : WithTop ℝ) :
    wordLIntegral (a :: u) B =
      ∫⁻ t₀ in intervalBelow B, letterDensity a t₀ * wordLIntegral u (t₀ : WithTop ℝ) := by
  unfold wordLIntegral
  let m := u.length
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving em volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hsymm_eq : ∀ p : ℝ × (Fin m → ℝ), em.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> simp
  let S : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.1 ∈ intervalBelow B ∧ p.2 ∈ descendingSimplexBelow m (p.1 : WithTop ℝ)}
  have hpre : em.symm ⁻¹' descendingSimplexBelow (m + 1) B = S := by
    ext ⟨t₀, t'⟩
    simp only [mem_preimage, hsymm_eq, descendingSimplexBelow_cons_iff, S, mem_ofPred_eq]
  have hS_meas : MeasurableSet S :=
    hpre ▸ em.symm.measurable (measurableSet_descendingSimplexBelow _ _)
  let F : ℝ × (Fin m → ℝ) → ENNReal := fun p ↦
    letterDensity a p.1 * ∏ i : Fin m, letterDensity u[i] (p.2 i)
  have hF_meas : Measurable F :=
    ((measurable_letterDensity a).comp measurable_fst).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_letterDensity _).comp ((measurable_pi_apply i).comp measurable_snd))
  change (∫⁻ t in descendingSimplexBelow (m + 1) B,
    ∏ l : Fin (m + 1), letterDensity (a :: u)[l] (t l)) = _
  rw [← hmp.symm.setLIntegral_comp_preimage_emb em.symm.measurableEmbedding _
    (descendingSimplexBelow (m + 1) B), hpre]
  have hcong : ∀ p : ℝ × (Fin m → ℝ),
      (∏ l : Fin (m + 1), letterDensity (a :: u)[l] (em.symm p l)) = F p := fun p ↦ by
    rw [hsymm_eq p, Fin.prod_univ_succ]
    simp [F]
  simp_rw [hcong]
  rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod,
    lintegral_prod _ (hF_meas.indicator hS_meas).aemeasurable]
  rw [← lintegral_indicator (measurableSet_intervalBelow B)]
  congr 1; ext t₀
  by_cases ht₀ : t₀ ∈ intervalBelow B
  · simp only [Set.indicator_of_mem ht₀]
    have hinner : (fun t' : Fin m → ℝ ↦ S.indicator F (t₀, t')) =
        (descendingSimplexBelow m (t₀ : WithTop ℝ)).indicator
          (fun t' ↦ letterDensity a t₀ * ∏ i : Fin m, letterDensity u[i] (t' i)) := by
      ext t'
      by_cases ht' : t' ∈ descendingSimplexBelow m (t₀ : WithTop ℝ)
      · have hmem : (t₀, t') ∈ S := ⟨ht₀, ht'⟩
        simp [hmem, ht', F]
      · have hmem : (t₀, t') ∉ S := fun h ↦ ht' h.2
        simp [hmem, ht']
    rw [hinner, lintegral_indicator (measurableSet_descendingSimplexBelow m (t₀ : WithTop ℝ))]
    have hprod_meas : Measurable (fun t' : Fin m → ℝ ↦ ∏ i : Fin m, letterDensity u[i] (t' i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_letterDensity _).comp (measurable_pi_apply i)
    exact lintegral_const_mul (letterDensity a t₀) hprod_meas
  · simp only [Set.indicator_of_notMem ht₀]
    have hzero : ∀ t' : Fin m → ℝ, S.indicator F (t₀, t') = 0 := fun t' ↦
      Set.indicator_of_notMem (fun (h : (t₀, t') ∈ S) ↦ ht₀ h.1) _
    simp_rw [hzero, lintegral_zero]

private lemma list_mul_sum_ennreal (c : ENNReal) (l : List ENNReal) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma lintegral_list_sum {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (l : List β) (f : β → α → ENNReal) (hf : ∀ b ∈ l, Measurable (f b)) :
    ∫⁻ x, (l.map (fun b ↦ f b x)).sum ∂μ = (l.map (fun b ↦ ∫⁻ x, f b x ∂μ)).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [lintegral_add_left (hf b List.mem_cons_self),
      ih fun b' hb' ↦ hf b' (List.mem_cons_of_mem b hb')]

private lemma intervalBelow_split_ae (B : WithTop ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ intervalBelow B) :
    (intervalBelow B : Set ℝ) =ᵐ[volume]
      (intervalBelow (t₀ : WithTop ℝ) ∪ {s : ℝ | t₀ < s ∧ (s : WithTop ℝ) < B} : Set ℝ) := by
  have hsub : intervalBelow (t₀ : WithTop ℝ) ∪ {s : ℝ | t₀ < s ∧ (s : WithTop ℝ) < B} ⊆
      intervalBelow B := by
    rintro s (⟨hs0, hst⟩ | ⟨hts, hsB⟩)
    · exact ⟨hs0, hst.trans ht₀.2⟩
    · exact ⟨ht₀.1.trans hts, hsB⟩
  have hdiff : intervalBelow B \
      (intervalBelow (t₀ : WithTop ℝ) ∪ {s : ℝ | t₀ < s ∧ (s : WithTop ℝ) < B}) ⊆ {t₀} := by
    rintro s ⟨⟨hs0, hsB⟩, hnot⟩
    simp only [mem_union, intervalBelow, mem_ofPred_eq, WithTop.coe_lt_coe, not_or] at hnot
    rcases lt_trichotomy s t₀ with hlt | rfl | hgt
    · exact absurd ⟨hs0, hlt⟩ hnot.1
    · rfl
    · exact absurd ⟨hgt, hsB⟩ hnot.2
  refine ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp), ?_⟩
  rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

private lemma wordLIntegral_mul (u v : List MultipleZeta.HoffmanLetter) :
    ∀ B : WithTop ℝ,
      wordLIntegral u B * wordLIntegral v B =
        ((MultipleZeta.listShuffle u v).map (fun w ↦ wordLIntegral w B)).sum := by
  induction u generalizing v with
  | nil =>
    intro B
    simp [wordLIntegral_nil]
  | cons a us ihu =>
    induction v with
    | nil =>
      intro B
      simp [wordLIntegral_nil]
    | cons b vs ihv =>
      intro B
      let F : ℝ → ENNReal := fun t₀ ↦ letterDensity a t₀ * wordLIntegral us (t₀ : WithTop ℝ)
      let G : ℝ → ENNReal := fun s₀ ↦ letterDensity b s₀ * wordLIntegral vs (s₀ : WithTop ℝ)
      have hF_meas : Measurable F :=
        (measurable_letterDensity a).mul (measurable_wordLIntegral us)
      have hG_meas : Measurable G :=
        (measurable_letterDensity b).mul (measurable_wordLIntegral vs)
      have hprod : wordLIntegral (a :: us) B * wordLIntegral (b :: vs) B =
          ∫⁻ t₀ in intervalBelow B, F t₀ * ∫⁻ s₀ in intervalBelow B, G s₀ := by
        rw [wordLIntegral_cons a us B, wordLIntegral_cons b vs B, ← lintegral_mul_const _ hF_meas]
      let upperB (t₀ : ℝ) : Set ℝ := {s : ℝ | t₀ < s ∧ (s : WithTop ℝ) < B}
      have hupperB_meas : ∀ t₀ : ℝ, MeasurableSet (upperB t₀) := fun t₀ ↦ by
        cases B with
        | top =>
          have heq : upperB t₀ = Set.Ioi t₀ := by ext s; simp [upperB, WithTop.coe_lt_top]
          rw [heq]; exact measurableSet_Ioi
        | coe r =>
          have heq : upperB t₀ = Set.Ioo t₀ r := by ext s; simp [upperB, WithTop.coe_lt_coe]
          rw [heq]; exact measurableSet_Ioo
      have hsplit_inner : ∀ t₀ ∈ intervalBelow B,
          F t₀ * ∫⁻ s₀ in intervalBelow B, G s₀ =
            F t₀ * wordLIntegral (b :: vs) (t₀ : WithTop ℝ) +
              F t₀ * ∫⁻ s₀ in upperB t₀, G s₀ := by
        intro t₀ ht₀
        have hdisj : Disjoint (intervalBelow (t₀ : WithTop ℝ)) (upperB t₀) := by
          rw [Set.disjoint_left]
          rintro s ⟨_, hlt⟩ ⟨hgt, _⟩
          exact lt_asymm (WithTop.coe_lt_coe.mp hlt) hgt
        rw [setLIntegral_congr (intervalBelow_split_ae B ht₀),
          lintegral_union (hupperB_meas t₀) hdisj, mul_add,
          ← wordLIntegral_cons b vs (t₀ : WithTop ℝ)]
      have hterm1_meas : Measurable (fun t₀ ↦ F t₀ * wordLIntegral (b :: vs) (t₀ : WithTop ℝ)) :=
        hF_meas.mul (measurable_wordLIntegral (b :: vs))
      have hsplit : wordLIntegral (a :: us) B * wordLIntegral (b :: vs) B =
          (∫⁻ t₀ in intervalBelow B, F t₀ * wordLIntegral (b :: vs) (t₀ : WithTop ℝ)) +
            (∫⁻ t₀ in intervalBelow B, F t₀ * ∫⁻ s₀ in upperB t₀, G s₀) := by
        rw [hprod, setLIntegral_congr_fun (measurableSet_intervalBelow B) hsplit_inner,
          lintegral_add_left hterm1_meas]
      have hterm1 : (∫⁻ t₀ in intervalBelow B, F t₀ * wordLIntegral (b :: vs) (t₀ : WithTop ℝ)) =
          (((MultipleZeta.listShuffle us (b :: vs)).map (a :: ·)).map
            (fun w ↦ wordLIntegral w B)).sum := by
        have hpt : ∀ t₀ : ℝ,
            F t₀ * wordLIntegral (b :: vs) (t₀ : WithTop ℝ) =
              ((MultipleZeta.listShuffle us (b :: vs)).map
                (fun w ↦ letterDensity a t₀ * wordLIntegral w (t₀ : WithTop ℝ))).sum := by
          intro t₀
          dsimp only [F]
          rw [mul_assoc, ihu (b :: vs) (t₀ : WithTop ℝ), list_mul_sum_ennreal, List.map_map]
          rfl
        simp_rw [hpt]
        rw [lintegral_list_sum (volume.restrict (intervalBelow B)) _
          (fun w t₀ ↦ letterDensity a t₀ * wordLIntegral w (t₀ : WithTop ℝ))
          (fun w _ ↦ (measurable_letterDensity a).mul (measurable_wordLIntegral w)),
          List.map_map]
        congr 1
        refine List.map_congr_left fun w _ ↦ ?_
        exact (wordLIntegral_cons a w B).symm
      have hterm2 : (∫⁻ t₀ in intervalBelow B, F t₀ * ∫⁻ s₀ in upperB t₀, G s₀) =
          (((MultipleZeta.listShuffle (a :: us) vs).map (b :: ·)).map
            (fun w ↦ wordLIntegral w B)).sum := by
        let T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ (p.2 : WithTop ℝ) < B}
        have hT_meas : MeasurableSet T := by
          have hB_meas : MeasurableSet {s : ℝ | (s : WithTop ℝ) < B} := by
            cases B with
            | top =>
              have heq : {s : ℝ | (s : WithTop ℝ) < ⊤} = Set.univ := by
                ext s; simp [WithTop.coe_lt_top]
              rw [heq]; exact MeasurableSet.univ
            | coe r =>
              have heq : {s : ℝ | (s : WithTop ℝ) < (r : WithTop ℝ)} = Set.Iio r := by
                ext s; simp [WithTop.coe_lt_coe]
              rw [heq]; exact measurableSet_Iio
          have heq : T = ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < p.2}) ∩
              (Prod.snd ⁻¹' {s : ℝ | (s : WithTop ℝ) < B}) := by
            ext ⟨t₀, s₀⟩; simp [T, and_assoc]
          rw [heq]
          exact ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
            (isOpen_lt continuous_fst continuous_snd).measurableSet).inter
            (measurable_snd hB_meas)
        let K : ℝ × ℝ → ENNReal := fun p ↦ F p.1 * G p.2
        have hK_meas : Measurable K :=
          (hF_meas.comp measurable_fst).mul (hG_meas.comp measurable_snd)
        have hswap_lhs : (∫⁻ t₀ in intervalBelow B, F t₀ * ∫⁻ s₀ in upperB t₀, G s₀) =
            ∫⁻ t₀, ∫⁻ s₀, T.indicator K (t₀, s₀) := by
          rw [← lintegral_indicator (measurableSet_intervalBelow B)]
          congr 1; ext t₀
          by_cases ht₀ : t₀ ∈ intervalBelow B
          · simp only [Set.indicator_of_mem ht₀]
            rw [← lintegral_const_mul (F t₀) hG_meas, ← lintegral_indicator (hupperB_meas t₀)]
            congr 1; ext s₀
            by_cases hs₀ : s₀ ∈ upperB t₀
            · have hmem : (t₀, s₀) ∈ T := ⟨ht₀.1, hs₀.1, hs₀.2⟩
              simp [hs₀, hmem, K]
            · have hmem : (t₀, s₀) ∉ T := fun h ↦ hs₀ ⟨h.2.1, h.2.2⟩
              simp [hs₀, hmem]
          · simp only [Set.indicator_of_notMem ht₀]
            have hzero : ∀ s₀ : ℝ, T.indicator K (t₀, s₀) = 0 := fun s₀ ↦ by
              refine Set.indicator_of_notMem (fun h ↦ ht₀ ?_) _
              exact ⟨h.1, (WithTop.coe_lt_coe.mpr h.2.1).trans h.2.2⟩
            simp_rw [hzero, lintegral_zero]
        have hswap_rhs : (∫⁻ s₀, ∫⁻ t₀, T.indicator K (t₀, s₀)) =
            ∫⁻ s₀ in intervalBelow B, wordLIntegral (a :: us) (s₀ : WithTop ℝ) * G s₀ := by
          rw [← lintegral_indicator (measurableSet_intervalBelow B)]
          congr 1; ext s₀
          by_cases hs₀ : s₀ ∈ intervalBelow B
          · simp only [Set.indicator_of_mem hs₀]
            rw [wordLIntegral_cons a us (s₀ : WithTop ℝ), ← lintegral_mul_const (G s₀) hF_meas,
              ← lintegral_indicator (measurableSet_intervalBelow (s₀ : WithTop ℝ))]
            congr 1; ext t₀
            by_cases ht₀ : t₀ ∈ intervalBelow (s₀ : WithTop ℝ)
            · have hmem : (t₀, s₀) ∈ T := ⟨ht₀.1, WithTop.coe_lt_coe.mp ht₀.2, hs₀.2⟩
              simp [ht₀, hmem, K]
            · have hmem : (t₀, s₀) ∉ T := fun h ↦ ht₀ ⟨h.1, WithTop.coe_lt_coe.mpr h.2.1⟩
              simp [ht₀, hmem]
          · simp only [Set.indicator_of_notMem hs₀]
            have hzero : ∀ t₀ : ℝ, T.indicator K (t₀, s₀) = 0 := fun t₀ ↦ by
              refine Set.indicator_of_notMem (fun h ↦ hs₀ ?_) _
              exact ⟨h.1.trans h.2.1, h.2.2⟩
            simp_rw [hzero, lintegral_zero]
        rw [hswap_lhs, lintegral_lintegral_swap (f := fun t₀ s₀ ↦ T.indicator K (t₀, s₀))
          (hK_meas.indicator hT_meas).aemeasurable, hswap_rhs]
        have hpt : ∀ s₀ : ℝ,
            wordLIntegral (a :: us) (s₀ : WithTop ℝ) * G s₀ =
              ((MultipleZeta.listShuffle (a :: us) vs).map
                (fun w ↦ letterDensity b s₀ * wordLIntegral w (s₀ : WithTop ℝ))).sum := by
          intro s₀
          dsimp only [G]
          rw [mul_left_comm, ihv (s₀ : WithTop ℝ), list_mul_sum_ennreal, List.map_map]
          rfl
        simp_rw [hpt]
        rw [lintegral_list_sum (volume.restrict (intervalBelow B)) _
          (fun w s₀ ↦ letterDensity b s₀ * wordLIntegral w (s₀ : WithTop ℝ))
          (fun w _ ↦ (measurable_letterDensity b).mul (measurable_wordLIntegral w)),
          List.map_map]
        congr 1
        refine List.map_congr_left fun w _ ↦ ?_
        exact (wordLIntegral_cons b w B).symm
      rw [hsplit, hterm1, hterm2, MultipleZeta.listShuffle_cons_cons, List.map_append,
        List.sum_append]

private lemma wordLIntegral_top_eq_ofReal (w : MultipleZeta.HoffmanWord)
    (hw : MultipleZeta.IsHoffmanZeroWord w) :
    wordLIntegral w.toList ⊤ = ENNReal.ofReal (contMZVWordIntegral w) := by
  have hint := integrableOn_wordOmega_of_isHoffmanZeroWord hw
  have hnn : 0 ≤ᵐ[volume.restrict (descendingSimplex w.toList.length)] wordOmega w := by
    filter_upwards [ae_restrict_mem (measurableSet_descendingSimplex w.toList.length)] with t ht
    exact wordOmega_nonneg w (mem_descendingSimplex_iff.mp ht).1
  rw [contMZVWordIntegral_def, ofReal_integral_eq_lintegral_ofReal hint hnn]
  unfold wordLIntegral
  rw [descendingSimplexBelow_top]
  refine setLIntegral_congr_fun (measurableSet_descendingSimplex w.toList.length) fun t ht ↦ ?_
  rw [wordOmega_apply, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    cases h : w.toList[l] with
    | y => simp [letterDensity]
    | x => simp [letterDensity]
  · intro l _
    cases h : w.toList[l] with
    | y => exact div_nonneg (Real.exp_pos _).le ((mem_descendingSimplex_iff.mp ht).1 l).le
    | x => exact zero_le_one

private lemma contMZVWordIntegral_nonneg (w : MultipleZeta.HoffmanWord) :
    0 ≤ contMZVWordIntegral w := by
  rw [contMZVWordIntegral_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_descendingSimplex w.toList.length)] with t ht
  exact wordOmega_nonneg w (mem_descendingSimplex_iff.mp ht).1

private lemma ofReal_list_sum_of_nonneg (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    ENNReal.ofReal l.sum = (l.map ENNReal.ofReal).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.map_cons]
    rw [ENNReal.ofReal_add hx (List.sum_nonneg hxs), ih hxs]

/-- Chen's shuffle product identity for word iterated integrals: for any two admissible words
$u, v \in \mathfrak{H}^0$,
$I(u)\,I(v) = \sum_{w \in u \mathbin{\mathrm{sh}} v} I(w)$. -/
theorem contMZVWordIntegral_mul_eq_sum_wordShuffle {u v : MultipleZeta.HoffmanWord}
    (hu : MultipleZeta.IsHoffmanZeroWord u) (hv : MultipleZeta.IsHoffmanZeroWord v) :
    contMZVWordIntegral u * contMZVWordIntegral v =
      ((MultipleZeta.wordShuffle u v).map contMZVWordIntegral).sum := by
  have hnn_lhs : 0 ≤ contMZVWordIntegral u * contMZVWordIntegral v :=
    mul_nonneg (contMZVWordIntegral_nonneg u) (contMZVWordIntegral_nonneg v)
  have hnn_terms : ∀ x ∈ (MultipleZeta.wordShuffle u v).map contMZVWordIntegral, 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
    exact contMZVWordIntegral_nonneg w
  have hnn_rhs : 0 ≤ ((MultipleZeta.wordShuffle u v).map contMZVWordIntegral).sum :=
    List.sum_nonneg hnn_terms
  refine (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp ?_
  rw [ENNReal.ofReal_mul (contMZVWordIntegral_nonneg u), ← wordLIntegral_top_eq_ofReal u hu,
    ← wordLIntegral_top_eq_ofReal v hv, wordLIntegral_mul u.toList v.toList ⊤,
    ofReal_list_sum_of_nonneg _ hnn_terms, MultipleZeta.wordShuffle_def, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun l hl ↦ ?_
  have hw_mem : FreeMonoid.ofList l ∈ MultipleZeta.wordShuffle u v :=
    List.mem_map.mpr ⟨l, hl, rfl⟩
  have hw0 : MultipleZeta.IsHoffmanZeroWord (FreeMonoid.ofList l) :=
    MultipleZeta.isHoffmanZeroWord_of_mem_wordShuffle hu hv hw_mem
  simpa only [Function.comp_apply, FreeMonoid.toList_ofList] using
    wordLIntegral_top_eq_ofReal (FreeMonoid.ofList l) hw0

end IteratedIntegralShuffle

/-! ### 2. Shuffle Homomorphism and $\mathbb{Q}$-Algebra Structure of $\mathcal{Z}^{\mathcal{C}}$ -/

section ShuffleHomomorphism

/-- On $\mathfrak{H}^0$, the $\mathbb{Q}$-linear evaluation map `contMZVLinearEval` is
multiplicative for the Hoffman shuffle product `MultipleZeta.hoffmanShuffle`. -/
theorem contMZVLinearEval_hoffmanShuffle {f g : MultipleZeta.HoffmanAlgebra}
    (hf : f ∈ MultipleZeta.HoffmanZero) (hg : g ∈ MultipleZeta.HoffmanZero) :
    contMZVLinearEval (MultipleZeta.hoffmanShuffle f g) =
      contMZVLinearEval f * contMZVLinearEval g := by
  have hsingle : ∀ u v : MultipleZeta.HoffmanWord, MultipleZeta.IsHoffmanZeroWord u →
      MultipleZeta.IsHoffmanZeroWord v → ∀ c d : ℚ,
      contMZVLinearEval (MultipleZeta.hoffmanShuffle
          (MonoidAlgebra.single u c) (MonoidAlgebra.single v d)) =
        contMZVLinearEval (MonoidAlgebra.single u c) *
          contMZVLinearEval (MonoidAlgebra.single v d) := by
    intro u v hu hv c d
    rw [MultipleZeta.hoffmanShuffle_single, map_smul, map_list_sum, List.map_map]
    have hmap : ((MultipleZeta.wordShuffle u v).map
          (contMZVLinearEval ∘ fun w ↦ MonoidAlgebra.single w (1 : ℚ))) =
        (MultipleZeta.wordShuffle u v).map contMZVWordIntegral := by
      refine List.map_congr_left fun w hw ↦ ?_
      exact contMZVLinearEval_single_eq_wordIntegral
        (MultipleZeta.isHoffmanZeroWord_of_mem_wordShuffle hu hv hw)
    rw [hmap, ← contMZVWordIntegral_mul_eq_sum_wordShuffle hu hv]
    have hsmul_u : MonoidAlgebra.single u c = c • MonoidAlgebra.single u (1 : ℚ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hsmul_v : MonoidAlgebra.single v d = d • MonoidAlgebra.single v (1 : ℚ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul_u, hsmul_v, map_smul, map_smul, contMZVLinearEval_single_eq_wordIntegral hu,
      contMZVLinearEval_single_eq_wordIntegral hv]
    simp only [Rat.smul_def, Rat.cast_mul]
    ring
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  have hu0 := MultipleZeta.mem_hoffmanZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv0 := MultipleZeta.mem_hoffmanZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  exact hsingle u v hu0 hv0 (f.coeff u) (g.coeff v)

/-- Theorem `\label{shu}` (`main.tex` v2 lines 130–132): continuous multiple zeta values satisfy the
shuffle product identity
$\zeta^{\mathcal{C}}(k)\,\zeta^{\mathcal{C}}(l) = Z(w_k \mathbin{\mathrm{sh}} w_l)$. -/
theorem contMZVList_mul_eq_hoffmanShuffle {k l : List ℕ}
    (hk : ∀ c ∈ k, 1 ≤ c) (hklast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne)
    (hl : ∀ c ∈ l, 1 ≤ c) (hllast : ∀ hne : l ≠ [], 2 ≤ l.getLast hne) :
    contMZVList k * contMZVList l =
      contMZVLinearEval (MultipleZeta.hoffmanShuffle
        (MonoidAlgebra.single (MultipleZeta.hoffmanWordOfIndex k) 1)
        (MonoidAlgebra.single (MultipleZeta.hoffmanWordOfIndex l) 1)) := by
  have hf := MultipleZeta.single_mem_hoffmanZero (isHoffmanZeroWord_hoffmanWordOfIndex hk hklast) 1
  have hg := MultipleZeta.single_mem_hoffmanZero (isHoffmanZeroWord_hoffmanWordOfIndex hl hllast) 1
  rw [contMZVLinearEval_hoffmanShuffle hf hg, contMZVLinearEval_wordOfIndex hk,
    contMZVLinearEval_wordOfIndex hl]

/-- Section 1 (`main.tex` v2 lines 135–136): the $\mathbb{Q}$-linear space
$\mathcal{Z}^{\mathcal{C}}$ is closed under multiplication. -/
theorem contMZVSpace_mul_mem {a b : ℝ} (ha : a ∈ contMZVSpace) (hb : b ∈ contMZVSpace) :
    a * b ∈ contMZVSpace := by
  obtain ⟨f, hf, rfl⟩ := exists_hoffmanZero_eq_of_mem_contMZVSpace ha
  obtain ⟨g, hg, rfl⟩ := exists_hoffmanZero_eq_of_mem_contMZVSpace hb
  rw [← contMZVLinearEval_hoffmanShuffle hf hg]
  exact contMZVLinearEval_mem_contMZVSpace (MultipleZeta.hoffmanShuffle_mem_hoffmanZero hf hg)

/-- The $\mathbb{Q}$-subalgebra $\mathcal{Z}^{\mathcal{C}} \subseteq \mathbb{R}$ generated by $1$
and all admissible continuous multiple zeta values (`main.tex` v2 lines 135–136). -/
noncomputable def contMZVSubalgebra : Subalgebra ℚ ℝ where
  carrier := contMZVSpace
  mul_mem' ha hb := contMZVSpace_mul_mem ha hb
  one_mem' := one_mem_contMZVSpace
  add_mem' ha hb := contMZVSpace.add_mem ha hb
  zero_mem' := contMZVSpace.zero_mem
  algebraMap_mem' q := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact contMZVSpace.smul_mem q one_mem_contMZVSpace

lemma contMZVSubalgebra_def : contMZVSubalgebra.carrier = (contMZVSpace : Set ℝ) := by rfl

@[simp, grind =]
lemma mem_contMZVSubalgebra_iff {x : ℝ} : x ∈ contMZVSubalgebra ↔ x ∈ contMZVSpace := Iff.rfl

@[simp]
lemma toSubmodule_contMZVSubalgebra : contMZVSubalgebra.toSubmodule = contMZVSpace := by rfl

/-- Theorem `\label{shuf}` (`main.tex` v2 lines 330–332): the $\mathbb{Q}$-linear map
$Z : \mathfrak{H}^0 \to \mathcal{Z}^{\mathcal{C}}$ is a $\mathbb{Q}$-algebra homomorphism under
the shuffle product on $\mathfrak{H}^0$. -/
noncomputable def contMZVShuffleAlgHom : ShuffleHoffmanZero →ₐ[ℚ] contMZVSubalgebra where
  toFun x :=
    ⟨contMZVLinearEval x.val,
      mem_contMZVSubalgebra_iff.mpr (contMZVLinearEval_mem_contMZVSpace x.mem)⟩
  map_one' := Subtype.ext contMZVLinearEval_one
  map_mul' x y := Subtype.ext (contMZVLinearEval_hoffmanShuffle x.mem y.mem)
  map_zero' := Subtype.ext (map_zero contMZVLinearEval)
  map_add' x y := Subtype.ext (map_add contMZVLinearEval x.val y.val)
  commutes' q := Subtype.ext (by
    change contMZVLinearEval (q • (1 : MultipleZeta.HoffmanAlgebra)) = algebraMap ℚ ℝ q
    rw [map_smul, contMZVLinearEval_one, Algebra.algebraMap_eq_smul_one])

lemma contMZVShuffleAlgHom_def (x : ShuffleHoffmanZero) :
    contMZVShuffleAlgHom x =
      ⟨contMZVLinearEval x.val,
        mem_contMZVSubalgebra_iff.mpr (contMZVLinearEval_mem_contMZVSpace x.mem)⟩ := by rfl

@[simp, grind =]
lemma coe_contMZVShuffleAlgHom_apply (x : ShuffleHoffmanZero) :
    (contMZVShuffleAlgHom x : ℝ) = contMZVLinearEval x.val := by rfl

@[simp]
lemma contMZVShuffleAlgHom_ofIndex (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c)
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    contMZVShuffleAlgHom (shuffleHoffmanZeroOfIndex k hk hlast) =
      ⟨contMZVList k, mem_contMZVSubalgebra_iff.mpr (contMZVList_mem_contMZVSpace hk hlast)⟩ := by
  apply Subtype.ext
  rw [coe_contMZVShuffleAlgHom_apply, val_shuffleHoffmanZeroOfIndex,
    contMZVLinearEval_wordOfIndex hk]

/-- The shuffle algebra homomorphism $Z : \mathfrak{H}^0 \to \mathcal{Z}^{\mathcal{C}}$ is
surjective onto $\mathcal{Z}^{\mathcal{C}}$. -/
theorem contMZVShuffleAlgHom_surjective : Function.Surjective contMZVShuffleAlgHom := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, hfeq⟩ :=
    exists_hoffmanZero_eq_of_mem_contMZVSpace (mem_contMZVSubalgebra_iff.mp hx)
  exact ⟨⟨f, hf⟩, Subtype.ext hfeq⟩

/-- Non-degenerate witness for `ShuffleHoffmanZero` and `contMZVShuffleAlgHom`: the admissible
index `[1, 2]` gives a non-unit, nonzero element of $\mathfrak{H}^0$ whose image under
`contMZVShuffleAlgHom` is strictly positive in $\mathcal{Z}^{\mathcal{C}}$. -/
theorem contMZVShuffleAlgHom_nonvacuous :
    ∃ w : ShuffleHoffmanZero,
      w ≠ 0 ∧ w ≠ 1 ∧
      0 < (contMZVShuffleAlgHom w : ℝ) ∧
      (contMZVShuffleAlgHom w : ℝ) = contMZVList [1, 2] := by
  have hk : ∀ c ∈ ([1, 2] : List ℕ), 1 ≤ c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  have hlast : ∀ hne : ([1, 2] : List ℕ) ≠ [], 2 ≤ ([1, 2] : List ℕ).getLast hne :=
    fun _ ↦ le_rfl
  let w₀ : MultipleZeta.HoffmanWord := MultipleZeta.hoffmanWordOfIndex [1, 2]
  refine ⟨shuffleHoffmanZeroOfIndex [1, 2] hk hlast, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun x : ShuffleHoffmanZero ↦ x.val.coeff w₀) h0
    rw [val_shuffleHoffmanZeroOfIndex, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      ShuffleHoffmanZero.val_zero, MonoidAlgebra.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  · intro h1
    have hne1 : w₀ ≠ (1 : MultipleZeta.HoffmanWord) := by
      rw [← MultipleZeta.hoffmanWordOfIndex_nil]
      intro heq
      exact List.cons_ne_nil 1 [2]
        (MultipleZeta.hoffmanWordOfIndex_injective_of_pos hk (fun _ hc ↦ nomatch hc) heq)
    have hcoeff := congrArg (fun x : ShuffleHoffmanZero ↦ x.val.coeff w₀) h1
    rw [val_shuffleHoffmanZeroOfIndex, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      ShuffleHoffmanZero.val_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hne1] at hcoeff
    exact one_ne_zero hcoeff
  · rw [contMZVShuffleAlgHom_ofIndex]
    change 0 < contMZVList [1, 2]
    rw [contMZVList_def]
    refine contMZVReal_pos (admissible_tail_two_mem_cmzvRealConvRegion ?_ ?_)
    · intro j _
      exact hk _ (List.getElem_mem j.isLt)
    · intro j hj
      have hj1 : j = ⟨1, by decide⟩ := by
        ext
        simp only [List.length_cons, List.length_nil] at hj
        exact Nat.succ_inj.mp hj
      rw [hj1]
      exact le_rfl
  · rw [contMZVShuffleAlgHom_ofIndex]

end ShuffleHomomorphism

end Papers.arxiv_2111_15062
