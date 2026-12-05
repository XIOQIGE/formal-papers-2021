module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Constraints
public import Papers.arxiv_2103_06650.EntropyDerivatives

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fourth-Order Jet Expansion and Integral Reduction Inequality

Pointwise fourth-order coordinate-jet expansion of `f2nDensity` (`\eqref{T333}`–`\eqref{T334}`)
and whole-space integral reduction inequalities (`\eqref{E2n}`) for the second time derivative of
generalized Rényi entropy power along regular solutions of `\partial_t u = \Delta(u^p)`:
- Pointwise jet identity `f2nDensity_eq_sum_tJetPoly` (`\eqref{T333}`, `\eqref{T334}`, and
  `\eqref{eq-tab}`), expanding `\Delta(u^{p-1})^2 u^p` and `\partial_t (u^{p-1} \partial_t u)` into
  `tJetPoly`.
- Integral reduction inequality `second_deriv_genRenyiEntropyPower_le_e2n_integral` (`\eqref{E2n}`
  under `0 \le \mu` and `p \ge 1 - \mu / n`).
- Reversed inequality `second_deriv_genRenyiEntropyPower_ge_e2n_integral_of_nonpos` when
  `\mu \le 0` and `p \ge 1 - \mu / n`.

## Main declarations

- `Papers.arxiv_2103_06650.f2nDensity_eq_sum_tJetPoly`
- `Papers.arxiv_2103_06650.second_deriv_genRenyiEntropyPower_le_e2n_integral`
- `Papers.arxiv_2103_06650.second_deriv_genRenyiEntropyPower_ge_e2n_integral_of_nonpos`

## Source correspondence

- `arXiv:2103.06650v1`, Section 2.4, `\eqref{T333}`, `\eqref{T334}`, and `\eqref{eq-tab}`:
  `f2nDensity_eq_sum_tJetPoly`.
- `arXiv:2103.06650v1`, Section 2.4, `\eqref{E2n}`:
  `second_deriv_genRenyiEntropyPower_le_e2n_integral`,
  `second_deriv_genRenyiEntropyPower_ge_e2n_integral_of_nonpos`.

## Formalization notes

- In `\eqref{E2n}` (`main.tex` line 728), multiplying `\eqref{T33}` by
  `(\mu / n) \exp((\mu / n) H_p(u))` preserves the inequality direction when `0 \le \mu`
  (`second_deriv_genRenyiEntropyPower_le_e2n_integral`) and reverses it when `\mu \le 0`
  (`second_deriv_genRenyiEntropyPower_ge_e2n_integral_of_nonpos`); see
  `Papers/arxiv_2103_06650/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter InformationTheory InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_06650

section JetExpansion

private lemma contDiff_rpow_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ m f) (hf_pos : ∀ x, 0 < f x) (q : ℝ) :
    ContDiff ℝ m (fun x ↦ (f x) ^ q) :=
  ((contDiffOn_id (s := {y : ℝ | y ≠ 0})).rpow_const_of_ne (p := q) fun _ hx ↦ hx).comp_contDiff
    hf fun x ↦ (hf_pos x).ne'

private lemma contDiffOn_rpow_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {s : Set E} {f : E → ℝ} (hf : ContDiffOn ℝ m f s)
    (hf_pos : ∀ x ∈ s, 0 < f x) (q : ℝ) :
    ContDiffOn ℝ m (fun x ↦ (f x) ^ q) s :=
  ((contDiffOn_id (s := {y : ℝ | y ≠ 0})).rpow_const_of_ne (p := q) fun _ hx ↦ hx).comp hf
    fun x hx ↦ (hf_pos x hx).ne'

private lemma coordDeriv_single_rpow_eq {n : ℕ} (q : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [a] (fun y ↦ (f y) ^ q) x =
      q * (f x) ^ (q - 1) * TauCeti.coordinateDeriv [a] f x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd : HasFDerivAt (fun y ↦ (f y) ^ q)
      ((q * (f x) ^ (q - 1)) • fderiv ℝ f x) x :=
    ((hf.differentiable (by decide)) x).hasFDerivAt.rpow_const (Or.inl (hf_pos x).ne')
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul]

private lemma coordDeriv_pair_rpow_eq {n : ℕ} (q : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ q) x =
      q * (f x) ^ (q - 2) *
        (f x * TauCeti.coordinateDeriv [a, a] f x +
          (q - 1) * (TauCeti.coordinateDeriv [a] f x) ^ 2) := by
  have h1 : TauCeti.coordinateDeriv [a] (fun y ↦ (f y) ^ q) =
      fun y ↦ q * ((f y) ^ (q - 1) * TauCeti.coordinateDeriv [a] f y) :=
    funext fun y ↦ by rw [coordDeriv_single_rpow_eq q hf hf_pos a y]; ring
  rw [TauCeti.coordinateDeriv_cons, h1]
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by decide)) x
  have ha_diff : DifferentiableAt ℝ (TauCeti.coordinateDeriv [a] f) x := by
    refine (hf.coordinateDeriv_of_le [a] ?_).differentiable one_ne_zero x
    simp only [List.length_singleton]
    exact_mod_cast (by omega : 1 + 1 ≤ 4)
  have hpow : HasFDerivAt (fun y ↦ (f y) ^ (q - 1))
      (((q - 1) * (f x) ^ ((q - 1) - 1)) • fderiv ℝ f x) x :=
    hf_diff.hasFDerivAt.rpow_const (Or.inl (hf_pos x).ne')
  have hmul :
      HasFDerivAt (fun y ↦ q * ((f y) ^ (q - 1) * TauCeti.coordinateDeriv [a] f y))
        (q • ((f x) ^ (q - 1) • fderiv ℝ (TauCeti.coordinateDeriv [a] f) x +
          TauCeti.coordinateDeriv [a] f x •
            (((q - 1) * (f x) ^ ((q - 1) - 1)) • fderiv ℝ f x))) x :=
    (hpow.mul ha_diff.hasFDerivAt).const_mul q
  rw [hmul.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have haa : fderiv ℝ (TauCeti.coordinateDeriv [a] f) x (EuclideanSpace.single a 1) =
      TauCeti.coordinateDeriv [a, a] f x :=
    (TauCeti.coordinateDeriv_cons a [a] f x).symm
  have ha : fderiv ℝ f x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] f x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [haa, ha, show (q - 1 : ℝ) - 1 = q - 2 by ring,
    show (q - 1 : ℝ) = (q - 2) + 1 by ring, Real.rpow_add_one (hf_pos x).ne']
  ring

private lemma deriv_eq_fderiv_one {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv f x = fderiv ℝ f x 1 :=
  hf.hasFDerivAt.hasDerivAt.deriv

private lemma fderiv_prod_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × F → G} {s : E} {y : F}
    (hg : DifferentiableAt ℝ g (s, y)) (v : F) :
    fderiv ℝ (fun z ↦ g (s, z)) y v = fderiv ℝ g (s, y) (0, v) := by
  have hp :
      HasFDerivAt (fun z : F ↦ (s, z)) ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have hc := hg.hasFDerivAt.comp y hp
  have hcomp : (fun z ↦ g (s, z)) = g ∘ Prod.mk s := rfl
  rw [hcomp, hc.fderiv]
  simp

private lemma fderiv_prod_left {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × F → G} {t : E} {y : F}
    (hg : DifferentiableAt ℝ g (t, y)) (w : E) :
    fderiv ℝ (fun r ↦ g (r, y)) t w = fderiv ℝ g (t, y) (w, 0) := by
  have hp :
      HasFDerivAt (fun r : E ↦ (r, y)) ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have hc := hg.hasFDerivAt.comp t hp
  have hcomp : (fun r ↦ g (r, y)) = g ∘ fun r ↦ (r, y) := rfl
  rw [hcomp, hc.fderiv]
  simp

private lemma laplacian_rpow_eq_sum {n : ℕ} (q : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ (f y) ^ q) x =
      ∑ a : Fin n, TauCeti.coordinateDeriv [a, a] (fun y ↦ (f y) ^ q) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_apply (a : Fin n) : b a = EuclideanSpace.single a 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hq : ContDiff ℝ 4 (fun y ↦ (f y) ^ q) :=
    contDiff_rpow_of_pos hf hf_pos q
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hq.fderiv_right (m := 3) (by norm_num)).differentiable (by norm_num) x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : TauCeti.coordinateDeriv [a] (fun y ↦ (f y) ^ q) =
      fun y ↦ fderiv ℝ (fun z ↦ (f z) ^ q) y (EuclideanSpace.single a 1) := funext fun y ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [TauCeti.coordinateDeriv_cons, ha, hb_apply]

private lemma coordDeriv_aa_const_mul {n : ℕ} (a : Fin n) (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [a, a] (fun y ↦ c * g y) x =
      c * TauCeti.coordinateDeriv [a, a] g x := by
  have hcg : TauCeti.coordinateDeriv [a] (fun y ↦ c * g y) =
      fun y ↦ fderiv ℝ (fun z ↦ c * g z) y (EuclideanSpace.single a 1) := funext fun y ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hg1 : TauCeti.coordinateDeriv [a] g =
      fun y ↦ fderiv ℝ g y (EuclideanSpace.single a 1) := funext fun y ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, hcg, hg1]
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ c * g z) y (EuclideanSpace.single a 1)) =
      fun y ↦ c * fderiv ℝ g y (EuclideanSpace.single a 1) := funext fun y ↦ by
    rw [fderiv_const_mul (hg.differentiable (by decide) y)]
    simp only [smul_apply, smul_eq_mul]
  rw [h1, fderiv_const_mul (((hg.fderiv_right (m := 1) (by decide)).differentiable
    (by decide) x).clm_apply (differentiableAt_const _))]
  simp only [smul_apply, smul_eq_mul]

private lemma deriv_time_comm_coordDeriv_single {n : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcd : ContDiffOn ℝ 3 (Function.uncurry h) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ TauCeti.coordinateDeriv [a] (fun y ↦ h s y) x) t =
      TauCeti.coordinateDeriv [a] (fun y ↦ deriv (fun s ↦ h s y) t) x := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_Ioi.prod isOpen_univ
  let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := Function.uncurry h
  let v : ℝ × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single a 1)
  let w : ℝ × EuclideanSpace ℝ (Fin n) := (1, 0)
  have h_ca (s : ℝ) (hs : 0 < s) (y : EuclideanSpace ℝ (Fin n)) :
      TauCeti.coordinateDeriv [a] (fun z ↦ h s z) y = fderiv ℝ g (s, y) v := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hg_diff : DifferentiableAt ℝ g (s, y) :=
      (hcd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨mem_Ioi.mpr hs, mem_univ _⟩))).differentiableAt
        (by norm_num)
    exact fderiv_prod_right hg_diff (EuclideanSpace.single a 1)
  have h_dt (y : EuclideanSpace ℝ (Fin n)) :
      deriv (fun r ↦ h r y) t = fderiv ℝ g (t, y) w := by
    have hg_diff : DifferentiableAt ℝ g (t, y) :=
      (hcd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨mem_Ioi.mpr ht, mem_univ _⟩))).differentiableAt
        (by norm_num)
    have hdiff_r : DifferentiableAt ℝ (fun r ↦ h r y) t := by
      change DifferentiableAt ℝ (g ∘ fun r ↦ (r, y)) t
      exact hg_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const y))
    rw [deriv_eq_fderiv_one hdiff_r]
    exact fderiv_prod_left hg_diff 1
  have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
    ((hcd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨mem_Ioi.mpr ht, mem_univ _⟩))).fderiv_right
      (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have h_lhs :
      deriv (fun s ↦ TauCeti.coordinateDeriv [a] (fun z ↦ h s z) x) t =
        fderiv ℝ (fderiv ℝ g) (t, x) w v := by
    have hev : (fun s ↦ TauCeti.coordinateDeriv [a] (fun z ↦ h s z) x) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ g (s, x) v := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact h_ca s hs x
    have h1 : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g (s, x)) t :=
      hDg_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
    rw [hev.deriv_eq, deriv_eq_fderiv_one (h1.clm_apply (differentiableAt_const v)),
      fderiv_clm_apply h1 (differentiableAt_const v)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [fderiv_prod_left hDg_diff 1]
  have h_rhs :
      TauCeti.coordinateDeriv [a] (fun z ↦ deriv (fun r ↦ h r z) t) x =
        fderiv ℝ (fderiv ℝ g) (t, x) v w := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, funext h_dt]
    have h1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g (t, z)) x :=
      hDg_diff.comp x (differentiableAt_const t |>.prodMk differentiableAt_id)
    rw [fderiv_clm_apply h1 (differentiableAt_const w)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [fderiv_prod_right hDg_diff (EuclideanSpace.single a 1)]
  rw [h_lhs, h_rhs]
  have hcd_tx : ContDiffAt ℝ 3 g (t, x) :=
    hcd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨mem_Ioi.mpr ht, mem_univ _⟩))
  refine (hcd_tx.isSymmSndFDerivAt ?_).eq w v
  rw [minSmoothness_of_isRCLikeNormedField]
  norm_num

private lemma differentiableAt_time_coordDeriv_aa_rpow {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ
      (fun s ↦ TauCeti.coordinateDeriv [a, a] (fun y ↦ (u s y) ^ p) x) t := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_Ioi.prod isOpen_univ
  let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (u z.1 z.2) ^ p
  have hg_cd : ContDiffOn ℝ 4 g (Ioi (0 : ℝ) ×ˢ univ) :=
    contDiffOn_rpow_of_pos hu.contDiffOn (fun z hz ↦ hu.pos z.1 hz.1 z.2) p
  let v : ℝ × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single a 1)
  have hev :
      (fun s ↦ TauCeti.coordinateDeriv [a, a] (fun y ↦ (u s y) ^ p) x) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (fderiv ℝ g) (s, x) v v := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [TauCeti.coordinateDeriv_cons]
    have hca : TauCeti.coordinateDeriv [a] (fun y ↦ (u s y) ^ p) =
        fun y ↦ fderiv ℝ g (s, y) v := funext fun y ↦ by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
      have hg_diff : DifferentiableAt ℝ g (s, y) :=
        (hg_cd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨hs, mem_univ _⟩))).differentiableAt
          (by norm_num)
      exact fderiv_prod_right hg_diff (EuclideanSpace.single a 1)
    rw [hca]
    have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) (s, x) :=
      ((hg_cd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨hs, mem_univ _⟩))).fderiv_right
        (m := 3) (by norm_num)).differentiableAt (by norm_num)
    have h1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g (s, z)) x :=
      hDg_diff.comp x (differentiableAt_const s |>.prodMk differentiableAt_id)
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [fderiv_prod_right hDg_diff (EuclideanSpace.single a 1)]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hD2g_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) (t, x) :=
    (((hg_cd.contDiffAt (hopen.mem_nhds (mem_prod.mpr ⟨mem_Ioi.mpr ht, mem_univ _⟩))).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fderiv ℝ g) (s, x)) t :=
    hD2g_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have h2 : DifferentiableAt ℝ (fun s ↦ (fderiv ℝ (fderiv ℝ g) (s, x)) v) t :=
    (h1.hasFDerivAt.clm_apply (hasFDerivAt_const v t)).differentiableAt
  exact (h2.hasFDerivAt.clm_apply (hasFDerivAt_const v t)).differentiableAt

private lemma deriv_time_rpow_comm_coordDeriv {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (a : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ TauCeti.coordinateDeriv [a, a] (fun y ↦ (u s y) ^ p) x) t =
      TauCeti.coordinateDeriv [a, a] (fun y ↦ deriv (fun s ↦ (u s y) ^ p) t) x := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_Ioi.prod isOpen_univ
  let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (u z.1 z.2) ^ p
  have hg_cd : ContDiffOn ℝ 4 g (Ioi (0 : ℝ) ×ˢ univ) :=
    contDiffOn_rpow_of_pos hu.contDiffOn (fun z hz ↦ hu.pos z.1 hz.1 z.2) p
  let v : ℝ × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single a 1)
  have hDf_cd : ContDiffOn ℝ 3 (fderiv ℝ g) (Ioi (0 : ℝ) ×ˢ univ) := fun z hz ↦
    ((hg_cd.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := 3)
      (by norm_num)).contDiffWithinAt
  have h1_cd : ContDiffOn ℝ 3
      (Function.uncurry fun s y ↦ TauCeti.coordinateDeriv [a] (fun z ↦ (u s z) ^ p) y)
      (Ioi (0 : ℝ) ×ˢ univ) := by
    refine (hDf_cd.clm_apply (contDiffOn_const (c := v))).congr fun z hz ↦ ?_
    dsimp only [Function.uncurry]
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hg_diff : DifferentiableAt ℝ g z :=
      (hg_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
    exact fderiv_prod_right hg_diff (EuclideanSpace.single a 1)
  have h_aa (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
      TauCeti.coordinateDeriv [a, a] f y =
        TauCeti.coordinateDeriv [a] (TauCeti.coordinateDeriv [a] f) y := by
    simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have step1 := deriv_time_comm_coordDeriv_single h1_cd ht a x
  have step2 : (fun y ↦ deriv (fun s ↦ TauCeti.coordinateDeriv [a] (fun z ↦ (u s z) ^ p) y) t) =
      fun y ↦ TauCeti.coordinateDeriv [a] (fun z ↦ deriv (fun s ↦ (u s z) ^ p) t) y :=
    funext fun y ↦ deriv_time_comm_coordDeriv_single (hg_cd.of_le (by norm_num)) ht a y
  simp_rw [h_aa]
  rw [step1, step2]

private lemma coordDeriv_rpow_mul_two {n : ℕ} (a : Fin n) (q : ℝ)
    {f g h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hfx : 0 < f x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    TauCeti.coordinateDeriv [a] (fun y ↦ (f y) ^ q * (g y * h y)) x =
      q * (f x) ^ (q - 1) * TauCeti.coordinateDeriv [a] f x * g x * h x +
        (f x) ^ q * TauCeti.coordinateDeriv [a] g x * h x +
        (f x) ^ q * g x * TauCeti.coordinateDeriv [a] h x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd_pow : HasFDerivAt (fun y ↦ (f y) ^ q)
      ((q * (f x) ^ (q - 1)) • fderiv ℝ f x) x :=
    hf.hasFDerivAt.rpow_const (Or.inl hfx.ne')
  have hd_all : HasFDerivAt (fun y ↦ (f y) ^ q * (g y * h y))
      ((f x) ^ q • (g x • fderiv ℝ h x + h x • fderiv ℝ g x) +
        (g x * h x) • ((q * (f x) ^ (q - 1)) • fderiv ℝ f x)) x :=
    hd_pow.mul (hg.hasFDerivAt.mul hh.hasFDerivAt)
  rw [hd_all.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have ha_f : fderiv ℝ f x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] f x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have ha_g : fderiv ℝ g x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] g x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have ha_h : fderiv ℝ h x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] h x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [ha_f, ha_g, ha_h]
  ring

private lemma coordDeriv_rpow_mul_three {n : ℕ} (a : Fin n) (q : ℝ)
    {f g h k : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hfx : 0 < f x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (hk : DifferentiableAt ℝ k x) :
    TauCeti.coordinateDeriv [a] (fun y ↦ (f y) ^ q * (g y * (h y * k y))) x =
      q * (f x) ^ (q - 1) * TauCeti.coordinateDeriv [a] f x * g x * h x * k x +
        (f x) ^ q * TauCeti.coordinateDeriv [a] g x * h x * k x +
        (f x) ^ q * g x * TauCeti.coordinateDeriv [a] h x * k x +
        (f x) ^ q * g x * h x * TauCeti.coordinateDeriv [a] k x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd_pow : HasFDerivAt (fun y ↦ (f y) ^ q)
      ((q * (f x) ^ (q - 1)) • fderiv ℝ f x) x :=
    hf.hasFDerivAt.rpow_const (Or.inl hfx.ne')
  have hd_all : HasFDerivAt (fun y ↦ (f y) ^ q * (g y * (h y * k y)))
      ((f x) ^ q • (g x • (h x • fderiv ℝ k x + k x • fderiv ℝ h x) +
        (h x * k x) • fderiv ℝ g x) +
        (g x * (h x * k x)) • ((q * (f x) ^ (q - 1)) • fderiv ℝ f x)) x :=
    hd_pow.mul (hg.hasFDerivAt.mul (hh.hasFDerivAt.mul hk.hasFDerivAt))
  rw [hd_all.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have ha_f : fderiv ℝ f x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] f x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have ha_g : fderiv ℝ g x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] g x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have ha_h : fderiv ℝ h x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] h x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have ha_k : fderiv ℝ k x (EuclideanSpace.single a 1) = TauCeti.coordinateDeriv [a] k x := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [ha_f, ha_g, ha_h, ha_k]
  ring

private lemma coordDeriv_linear_comb2 {n : ℕ} (a : Fin n) (c₁ c₂ : ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    TauCeti.coordinateDeriv [a] (fun y ↦ c₁ * g₁ y + c₂ * g₂ y) x =
      c₁ * TauCeti.coordinateDeriv [a] g₁ x +
        c₂ * TauCeti.coordinateDeriv [a] g₂ x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd : HasFDerivAt (fun y ↦ c₁ * g₁ y + c₂ * g₂ y)
      (c₁ • fderiv ℝ g₁ x + c₂ • fderiv ℝ g₂ x) x :=
    (hg₁.hasFDerivAt.const_mul c₁).add (hg₂.hasFDerivAt.const_mul c₂)
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma coordDeriv_linear_comb3 {n : ℕ} (a : Fin n) (c₁ c₂ c₃ : ℝ)
    {g₁ g₂ g₃ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x)
    (hg₃ : DifferentiableAt ℝ g₃ x) :
    TauCeti.coordinateDeriv [a] (fun y ↦ c₁ * g₁ y + c₂ * g₂ y + c₃ * g₃ y) x =
      c₁ * TauCeti.coordinateDeriv [a] g₁ x +
        c₂ * TauCeti.coordinateDeriv [a] g₂ x +
        c₃ * TauCeti.coordinateDeriv [a] g₃ x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd : HasFDerivAt (fun y ↦ c₁ * g₁ y + c₂ * g₂ y + c₃ * g₃ y)
      (c₁ • fderiv ℝ g₁ x + c₂ • fderiv ℝ g₂ x + c₃ • fderiv ℝ g₃ x) x :=
    ((hg₁.hasFDerivAt.const_mul c₁).add (hg₂.hasFDerivAt.const_mul c₂)).add
      (hg₃.hasFDerivAt.const_mul c₃)
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma coordDeriv_aa_rpow_mul_rpow_aa {n : ℕ} (p : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ y, 0 < f y)
    (a b : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [a, a]
        (fun y ↦ (f y) ^ (p - 1) * TauCeti.coordinateDeriv [b, b] (fun z ↦ (f z) ^ p) y) x =
      p * (f x) ^ (2 * p - 5) *
        ((p - 1) * (2 * p - 3) * (2 * p - 4) *
            (jetDeriv a b 1 0 f x) ^ 2 * (jetDeriv a b 0 1 f x) ^ 2 +
          (p - 1) * (2 * p - 3) * f x * jetDeriv a b 2 0 f x * (jetDeriv a b 0 1 f x) ^ 2 +
          4 * (p - 1) * (2 * p - 3) * f x * jetDeriv a b 1 0 f x * jetDeriv a b 0 1 f x *
            jetDeriv a b 1 1 f x +
          (2 * p - 2) * (2 * p - 3) * f x * (jetDeriv a b 1 0 f x) ^ 2 * jetDeriv a b 0 2 f x +
          2 * (p - 1) * (f x) ^ 2 * jetDeriv a b 0 1 f x * jetDeriv a b 2 1 f x +
          (2 * p - 2) * (f x) ^ 2 * jetDeriv a b 2 0 f x * jetDeriv a b 0 2 f x +
          2 * (2 * p - 2) * (f x) ^ 2 * jetDeriv a b 1 0 f x * jetDeriv a b 1 2 f x +
          2 * (p - 1) * (f x) ^ 2 * (jetDeriv a b 1 1 f x) ^ 2 +
          (f x) ^ 3 * jetDeriv a b 2 2 f x) := by
  have hd_f (y : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ f y :=
    (hf.differentiable (by decide)) y
  have hd_j (r s : ℕ) (hrs : r + s ≤ 3) (y : EuclideanSpace ℝ (Fin n)) :
      DifferentiableAt ℝ (jetDeriv a b r s f) y := by
    rw [jetDeriv_def]
    refine (hf.coordinateDeriv_of_le _ ?_).differentiable one_ne_zero y
    simp only [List.length_append, List.length_replicate]
    exact_mod_cast (by omega : 1 + (r + s) ≤ 4)
  have hca_j (r s : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
      TauCeti.coordinateDeriv [a] (jetDeriv a b r s f) y = jetDeriv a b (r + 1) s f y :=
    jetDeriv_succ_left a b r s f y
  have h01 : TauCeti.coordinateDeriv [b] f = jetDeriv a b 0 1 f := rfl
  have h02 : TauCeti.coordinateDeriv [b, b] f = jetDeriv a b 0 2 f := rfl
  have hprod : (fun y ↦ (f y) ^ (p - 1) * TauCeti.coordinateDeriv [b, b] (fun z ↦ (f z) ^ p) y) =
      fun y ↦ p *
        ((f y) ^ (2 * p - 2) * (jetDeriv a b 0 2 f y * (1 * 1)) +
          (p - 1) * ((f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * jetDeriv a b 0 1 f y))) := by
    funext y
    rw [coordDeriv_pair_rpow_eq p hf hf_pos b y, h01, h02]
    have h1 : (f y) ^ (p - 1) * ((f y) ^ (p - 2) * f y) = (f y) ^ (2 * p - 2) := by
      have hp2 : (f y) ^ (p - 2) * f y = (f y) ^ (p - 1) := by
        rw [← Real.rpow_add_one (hf_pos y).ne']
        congr 1; ring
      rw [hp2, ← Real.rpow_add (hf_pos y)]
      congr 1; ring
    have h2 : (f y) ^ (p - 1) * (f y) ^ (p - 2) = (f y) ^ (2 * p - 3) := by
      rw [← Real.rpow_add (hf_pos y)]
      congr 1; ring
    calc
      (f y) ^ (p - 1) *
          (p * (f y) ^ (p - 2) *
            (f y * jetDeriv a b 0 2 f y + (p - 1) * (jetDeriv a b 0 1 f y) ^ 2))
          = p * (((f y) ^ (p - 1) * ((f y) ^ (p - 2) * f y)) * jetDeriv a b 0 2 f y +
              (p - 1) * (((f y) ^ (p - 1) * (f y) ^ (p - 2)) * (jetDeriv a b 0 1 f y) ^ 2)) := by
            ring
      _ = p * ((f y) ^ (2 * p - 2) * (jetDeriv a b 0 2 f y * (1 * 1)) +
            (p - 1) * ((f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * jetDeriv a b 0 1 f y))) := by
          rw [h1, h2]; ring
  have hfirst (y : EuclideanSpace ℝ (Fin n)) :
      TauCeti.coordinateDeriv [a]
          (fun z ↦ (f z) ^ (p - 1) * TauCeti.coordinateDeriv [b, b] (fun w ↦ (f w) ^ p) z) y =
        p *
          ((f y) ^ (2 * p - 2) * (jetDeriv a b 1 2 f y * (1 * 1)) +
            (2 * p - 2) *
              ((f y) ^ (2 * p - 3) * (jetDeriv a b 1 0 f y * (jetDeriv a b 0 2 f y * 1))) +
            2 * (p - 1) *
              ((f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * (jetDeriv a b 1 1 f y * 1))) +
            (p - 1) * (2 * p - 3) *
              ((f y) ^ (2 * p - 4) *
                (jetDeriv a b 1 0 f y * (jetDeriv a b 0 1 f y * jetDeriv a b 0 1 f y)))) := by
    rw [hprod, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hd1 : DifferentiableAt ℝ
        (fun z ↦ (f z) ^ (2 * p - 2) * (jetDeriv a b 0 2 f z * (1 * 1))) y :=
      ((hd_f y).rpow_const (Or.inl (hf_pos y).ne')).mul
        ((hd_j 0 2 (by omega) y).mul (differentiableAt_const _))
    have hd2 : DifferentiableAt ℝ
        (fun z ↦ (f z) ^ (2 * p - 3) * (jetDeriv a b 0 1 f z * jetDeriv a b 0 1 f z)) y :=
      ((hd_f y).rpow_const (Or.inl (hf_pos y).ne')).mul
        ((hd_j 0 1 (by omega) y).mul (hd_j 0 1 (by omega) y))
    have hd_rhs : HasFDerivAt
        (fun y ↦ p *
          ((f y) ^ (2 * p - 2) * (jetDeriv a b 0 2 f y * (1 * 1)) +
            (p - 1) * ((f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * jetDeriv a b 0 1 f y))))
        (p • (fderiv ℝ (fun z ↦ (f z) ^ (2 * p - 2) * (jetDeriv a b 0 2 f z * (1 * 1))) y +
          (p - 1) • fderiv ℝ
            (fun z ↦ (f z) ^ (2 * p - 3) * (jetDeriv a b 0 1 f z * jetDeriv a b 0 1 f z)) y)) y :=
      (hd1.hasFDerivAt.add (hd2.hasFDerivAt.const_mul (p - 1))).const_mul p
    rw [hd_rhs.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (fun z ↦ (f z) ^ (2 * p - 2) * (jetDeriv a b 0 2 f z * (1 * 1))) y
        (EuclideanSpace.single a 1) =
        TauCeti.coordinateDeriv [a]
          (fun z ↦ (f z) ^ (2 * p - 2) * (jetDeriv a b 0 2 f z * (1 * 1))) y := by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have h2 : fderiv ℝ
        (fun z ↦ (f z) ^ (2 * p - 3) * (jetDeriv a b 0 1 f z * jetDeriv a b 0 1 f z)) y
        (EuclideanSpace.single a 1) =
        TauCeti.coordinateDeriv [a]
          (fun z ↦ (f z) ^ (2 * p - 3) * (jetDeriv a b 0 1 f z * jetDeriv a b 0 1 f z)) y := by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [h1, h2,
      coordDeriv_rpow_mul_two a (2 * p - 2) (hf_pos y) (hd_f y)
        (hd_j 0 2 (by omega) y) (differentiableAt_const (1 * 1)),
      coordDeriv_rpow_mul_two a (2 * p - 3) (hf_pos y) (hd_f y)
        (hd_j 0 1 (by omega) y) (hd_j 0 1 (by omega) y),
      hca_j 0 2 y, hca_j 0 1 y]
    have ha_f : TauCeti.coordinateDeriv [a] f y = jetDeriv a b 1 0 f y := rfl
    have ha_c :
        TauCeti.coordinateDeriv [a] (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 * 1 : ℝ)) y = 0 := by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
      simp
    rw [ha_f, ha_c, show (2 * p - 2 : ℝ) - 1 = 2 * p - 3 by ring,
      show (2 * p - 3 : ℝ) - 1 = 2 * p - 4 by ring]
    ring
  rw [TauCeti.coordinateDeriv_cons, funext hfirst]
  have hd_t1 : DifferentiableAt ℝ
      (fun y ↦ (f y) ^ (2 * p - 2) * (jetDeriv a b 1 2 f y * (1 * 1))) x :=
    ((hd_f x).rpow_const (Or.inl (hf_pos x).ne')).mul
      ((hd_j 1 2 (by omega) x).mul (differentiableAt_const _))
  have hd_t2 : DifferentiableAt ℝ
      (fun y ↦ (f y) ^ (2 * p - 3) * (jetDeriv a b 1 0 f y * (jetDeriv a b 0 2 f y * 1))) x :=
    ((hd_f x).rpow_const (Or.inl (hf_pos x).ne')).mul
      ((hd_j 1 0 (by omega) x).mul ((hd_j 0 2 (by omega) x).mul (differentiableAt_const _)))
  have hd_t2b : DifferentiableAt ℝ
      (fun y ↦ (f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * (jetDeriv a b 1 1 f y * 1))) x :=
    ((hd_f x).rpow_const (Or.inl (hf_pos x).ne')).mul
      ((hd_j 0 1 (by omega) x).mul ((hd_j 1 1 (by omega) x).mul (differentiableAt_const _)))
  have hd_t3 : DifferentiableAt ℝ
      (fun y ↦ (f y) ^ (2 * p - 4) *
        (jetDeriv a b 1 0 f y * (jetDeriv a b 0 1 f y * jetDeriv a b 0 1 f y))) x :=
    ((hd_f x).rpow_const (Or.inl (hf_pos x).ne')).mul
      ((hd_j 1 0 (by omega) x).mul ((hd_j 0 1 (by omega) x).mul (hd_j 0 1 (by omega) x)))
  have hrewrite_sum :
      (fun x ↦ p * ((f x) ^ (2 * p - 2) * (jetDeriv a b 1 2 f x * (1 * 1)) +
        (2 * p - 2) *
          ((f x) ^ (2 * p - 3) * (jetDeriv a b 1 0 f x * (jetDeriv a b 0 2 f x * 1))) +
        2 * (p - 1) *
          ((f x) ^ (2 * p - 3) * (jetDeriv a b 0 1 f x * (jetDeriv a b 1 1 f x * 1))) +
        (p - 1) * (2 * p - 3) *
          ((f x) ^ (2 * p - 4) *
            (jetDeriv a b 1 0 f x * (jetDeriv a b 0 1 f x * jetDeriv a b 0 1 f x))))) =
      fun y ↦ 1 * (p * ((f y) ^ (2 * p - 2) * (jetDeriv a b 1 2 f y * (1 * 1))) +
        p * (2 * p - 2) *
          ((f y) ^ (2 * p - 3) * (jetDeriv a b 1 0 f y * (jetDeriv a b 0 2 f y * 1))) +
        p * (2 * (p - 1)) *
          ((f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * (jetDeriv a b 1 1 f y * 1)))) +
        (p * ((p - 1) * (2 * p - 3))) *
          ((f y) ^ (2 * p - 4) *
            (jetDeriv a b 1 0 f y * (jetDeriv a b 0 1 f y * jetDeriv a b 0 1 f y))) :=
    funext fun y ↦ by ring
  have hd_left3 : DifferentiableAt ℝ
      (fun y ↦ p * ((f y) ^ (2 * p - 2) * (jetDeriv a b 1 2 f y * (1 * 1))) +
        p * (2 * p - 2) *
          ((f y) ^ (2 * p - 3) * (jetDeriv a b 1 0 f y * (jetDeriv a b 0 2 f y * 1))) +
        p * (2 * (p - 1)) *
          ((f y) ^ (2 * p - 3) * (jetDeriv a b 0 1 f y * (jetDeriv a b 1 1 f y * 1)))) x :=
    ((hd_t1.const_mul p).add (hd_t2.const_mul (p * (2 * p - 2)))).add
      (hd_t2b.const_mul (p * (2 * (p - 1))))
  rw [hrewrite_sum, ← TauCeti.coordinateDeriv_nil (fun y ↦ 1 * _ + _),
    ← TauCeti.coordinateDeriv_cons,
    coordDeriv_linear_comb2 a 1 (p * ((p - 1) * (2 * p - 3))) hd_left3 hd_t3,
    one_mul,
    coordDeriv_linear_comb3 a p (p * (2 * p - 2)) (p * (2 * (p - 1)))
      hd_t1 hd_t2 hd_t2b,
    coordDeriv_rpow_mul_two a (2 * p - 2) (hf_pos x) (hd_f x)
      (hd_j 1 2 (by omega) x) (differentiableAt_const (1 * 1)),
    coordDeriv_rpow_mul_three a (2 * p - 3) (hf_pos x) (hd_f x)
      (hd_j 1 0 (by omega) x) (hd_j 0 2 (by omega) x) (differentiableAt_const 1),
    coordDeriv_rpow_mul_three a (2 * p - 3) (hf_pos x) (hd_f x)
      (hd_j 0 1 (by omega) x) (hd_j 1 1 (by omega) x) (differentiableAt_const 1),
    coordDeriv_rpow_mul_three a (2 * p - 4) (hf_pos x) (hd_f x)
      (hd_j 1 0 (by omega) x) (hd_j 0 1 (by omega) x) (hd_j 0 1 (by omega) x),
    hca_j 1 2 x, hca_j 1 0 x, hca_j 0 2 x, hca_j 0 1 x, hca_j 1 1 x]
  have ha_f : TauCeti.coordinateDeriv [a] f x = jetDeriv a b 1 0 f x := rfl
  have ha_c : TauCeti.coordinateDeriv [a] (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x = 0 := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    simp
  have ha_c1 :
      TauCeti.coordinateDeriv [a] (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 * 1 : ℝ)) x = 0 := by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    simp
  rw [ha_f, ha_c, ha_c1, show (2 * p - 2 : ℝ) - 1 = 2 * p - 3 by ring,
    show (2 * p - 3 : ℝ) - 1 = 2 * p - 4 by ring,
    show (2 * p - 4 : ℝ) - 1 = 2 * p - 5 by ring]
  have hp1 : (f x) ^ (2 * p - 2) = (f x) ^ (2 * p - 5) * (f x) ^ 3 := by
    rw [show (f x) ^ 3 = (f x) ^ ((3 : ℕ) : ℝ) by norm_num, ← Real.rpow_add (hf_pos x)]
    congr 1; ring
  have hp2 : (f x) ^ (2 * p - 3) = (f x) ^ (2 * p - 5) * (f x) ^ 2 := by
    rw [show (f x) ^ 2 = (f x) ^ ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_add (hf_pos x)]
    congr 1; ring
  have hp3 : (f x) ^ (2 * p - 4) = (f x) ^ (2 * p - 5) * f x := by
    rw [← Real.rpow_add_one (hf_pos x).ne']
    congr 1; ring
  rw [hp1, hp2, hp3]
  ring

/-- Pointwise expansion of `f2nDensity` into the fourth-order jet polynomial `tJetPoly`
(`\eqref{T333}`–`\eqref{T334}`):
`F_{2,n}(t, x) = -(p^2 / ((p - 1) * n)) * u(t, x)^{3p - 6} * ∑_{a,b} T_{a,b}(u(t))(x)`. -/
theorem f2nDensity_eq_sum_tJetPoly {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≠ 1) (μ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    f2nDensity p μ u t x =
      ∑ a : Fin n, ∑ b : Fin n,
        (-((u t x) ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
          evalJet a b (u t) x (tJetPoly n p μ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hslice := slice_contDiff_of_regular hu ht
  have hpos := hu.pos t ht
  have hdt_u : deriv (fun r ↦ u r x) t =
      ∑ a : Fin n, TauCeti.coordinateDeriv [a, a] (fun y ↦ (u t y) ^ p) x := by
    rw [deriv_time_eq_laplacian_of_regular hu ht x, laplacian_rpow_eq_sum p hslice hpos x]
  have hdt_score :
      deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t =
        ∑ a : Fin n, ∑ b : Fin n,
          ((p - 1) * (u t x) ^ (p - 2) *
              TauCeti.coordinateDeriv [a, a] (fun y ↦ (u t y) ^ p) x *
              TauCeti.coordinateDeriv [b, b] (fun y ↦ (u t y) ^ p) x +
            p * (u t x) ^ (p - 1) *
              TauCeti.coordinateDeriv [a, a]
                (fun y ↦ (u t y) ^ (p - 1) *
                  TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p) y) x) := by
    have hcd_t : ContDiffAt ℝ 4 (fun s ↦ u s x) t := time_contDiffAt_of_regular hu ht x
    have hd1 : HasDerivAt (fun s ↦ (u s x) ^ (p - 1))
        ((p - 1) * (u t x) ^ (p - 2) * deriv (fun r ↦ u r x) t) t := by
      have h := ((hcd_t.differentiableAt (by simp)).hasDerivAt).rpow_const (p := p - 1)
        (Or.inl (hpos x).ne')
      exact h.congr_deriv (by rw [show (p - 1 : ℝ) - 1 = p - 2 by ring]; ring)
    have hd2 : DifferentiableAt ℝ (fun r ↦ deriv (fun q ↦ u q x) r) t := by
      have heq : (fun r ↦ deriv (fun q ↦ u q x) r) = fun r ↦ fderiv ℝ (fun q ↦ u q x) r 1 :=
        funext fun r ↦ by rw [fderiv_eq_smul_deriv, one_smul]
      rw [heq]
      exact ((hcd_t.fderiv_right (m := 3) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num)
    have hprod_d : deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t =
        (p - 1) * (u t x) ^ (p - 2) * deriv (fun r ↦ u r x) t * deriv (fun r ↦ u r x) t +
          (u t x) ^ (p - 1) * deriv (fun s ↦ deriv (fun r ↦ u r x) s) t := by
      rw [show (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) =
        (fun s ↦ (u s x) ^ (p - 1)) * (fun r ↦ deriv (fun q ↦ u q x) r) from rfl,
        (hd1.mul hd2.hasDerivAt).deriv]
    have hsecond_u : deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
        ∑ a : Fin n, ∑ b : Fin n,
          p * TauCeti.coordinateDeriv [a, a]
            (fun y ↦ (u t y) ^ (p - 1) *
              TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p) y) x := by
      have hev : (fun s ↦ deriv (fun r ↦ u r x) s) =ᶠ[𝓝 t]
          fun s ↦ ∑ a : Fin n, TauCeti.coordinateDeriv [a, a] (fun y ↦ (u s y) ^ p) x := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [deriv_time_eq_laplacian_of_regular hu hs x,
          laplacian_rpow_eq_sum p (slice_contDiff_of_regular hu hs) (hu.pos s hs) x]
      rw [hev.deriv_eq,
        (HasDerivAt.fun_sum fun a _ ↦
          (differentiableAt_time_coordDeriv_aa_rpow hu ht a x).hasDerivAt).deriv]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [deriv_time_rpow_comm_coordDeriv hu ht a x]
      have hdt_rpow : (fun y ↦ deriv (fun s ↦ (u s y) ^ p) t) =
          fun y ↦ ∑ b : Fin n, p * ((u t y) ^ (p - 1) *
            TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p) y) := by
        funext y
        have hcd_y : ContDiffAt ℝ 4 (fun s ↦ u s y) t := time_contDiffAt_of_regular hu ht y
        have hd_y : HasDerivAt (fun s ↦ (u s y) ^ p)
            (p * (u t y) ^ (p - 1) * deriv (fun s ↦ u s y) t) t :=
          (((hcd_y.differentiableAt (by simp)).hasDerivAt).rpow_const (p := p)
            (Or.inl (hpos y).ne')).congr_deriv (by ring)
        rw [hd_y.deriv, deriv_time_eq_laplacian_of_regular hu ht y,
          laplacian_rpow_eq_sum p hslice hpos y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      have hlhs_aa :
          TauCeti.coordinateDeriv [a, a] (fun y ↦ deriv (fun s ↦ (u s y) ^ p) t) x =
            fderiv ℝ
              (fun y ↦ fderiv ℝ
                (fun z ↦ ∑ b : Fin n, p * ((u t z) ^ (p - 1) *
                  TauCeti.coordinateDeriv [b, b] (fun w ↦ (u t w) ^ p) z)) y
                (EuclideanSpace.single a 1)) x (EuclideanSpace.single a 1) := by
        rw [hdt_rpow, TauCeti.coordinateDeriv_cons]
        have hfn :
            TauCeti.coordinateDeriv [a]
              (fun z ↦ ∑ b : Fin n, p * ((u t z) ^ (p - 1) *
                TauCeti.coordinateDeriv [b, b] (fun w ↦ (u t w) ^ p) z)) =
            fun y ↦ fderiv ℝ
              (fun z ↦ ∑ b : Fin n, p * ((u t z) ^ (p - 1) *
                TauCeti.coordinateDeriv [b, b] (fun w ↦ (u t w) ^ p) z)) y
              (EuclideanSpace.single a 1) := funext fun y ↦ by
          rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        rw [hfn]
      rw [hlhs_aa]
      have hfp : ContDiff ℝ 4 (fun z ↦ (u t z) ^ p) :=
        contDiff_rpow_of_pos hslice hpos p
      have hprod_b (b : Fin n) :
          ContDiff ℝ 2
            (fun y ↦ (u t y) ^ (p - 1) *
              TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p) y) := by
        have hbb : ContDiff ℝ 2 (TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p)) := by
          refine hfp.coordinateDeriv_of_le [b, b] ?_
          simp only [List.length_cons, List.length_nil]
          exact_mod_cast (by omega : 2 + 2 ≤ 4)
        exact ((contDiff_rpow_of_pos hslice hpos (p - 1)).of_le (by decide)).mul hbb
      have hcd_b (b : Fin n) :
          ContDiff ℝ 2
            (fun y ↦ p * ((u t y) ^ (p - 1) *
              TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p) y)) :=
        (contDiff_const (c := p)).mul (hprod_b b)
      have hinner (y : EuclideanSpace ℝ (Fin n)) :
          fderiv ℝ
            (fun z ↦ ∑ b : Fin n, p * ((u t z) ^ (p - 1) *
              TauCeti.coordinateDeriv [b, b] (fun w ↦ (u t w) ^ p) z)) y
            (EuclideanSpace.single a 1) =
          ∑ b : Fin n,
            fderiv ℝ
              (fun z ↦ p * ((u t z) ^ (p - 1) *
                TauCeti.coordinateDeriv [b, b] (fun w ↦ (u t w) ^ p) z)) y
              (EuclideanSpace.single a 1) := by
        rw [HasFDerivAt.fderiv
          (HasFDerivAt.fun_sum fun b _ ↦ ((hcd_b b).differentiable (by decide) y).hasFDerivAt),
          sum_apply]
      simp_rw [hinner]
      rw [HasFDerivAt.fderiv
        (HasFDerivAt.fun_sum fun b _ ↦
          ((((hcd_b b).fderiv_right (m := 1) (by decide)).differentiable (by decide) x).clm_apply
            (differentiableAt_const _)).hasFDerivAt),
        sum_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 :
          TauCeti.coordinateDeriv [a]
            (fun y ↦ p * ((u t y) ^ (p - 1) *
              TauCeti.coordinateDeriv [b, b] (fun z ↦ (u t z) ^ p) y)) =
          fun y ↦ fderiv ℝ
            (fun z ↦ p * ((u t z) ^ (p - 1) *
              TauCeti.coordinateDeriv [b, b] (fun w ↦ (u t w) ^ p) z)) y
            (EuclideanSpace.single a 1) := funext fun y ↦ by
        rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
      rw [← coordDeriv_aa_const_mul a p (hprod_b b) x, TauCeti.coordinateDeriv_cons, h1]
    rw [hprod_d, hdt_u, hsecond_u, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hsq :
      ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
          (∑ a : Fin n, TauCeti.coordinateDeriv [a, a] (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 *
        (u t x) ^ p =
      ∑ a : Fin n, ∑ b : Fin n,
        ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
          (TauCeti.coordinateDeriv [a, a] (fun y ↦ (u t y) ^ (p - 1)) x *
            TauCeti.coordinateDeriv [b, b] (fun y ↦ (u t y) ^ (p - 1)) x) *
          (u t x) ^ p := by
    have hsq_sum :
        (∑ a : Fin n, TauCeti.coordinateDeriv [a, a] (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 =
          ∑ a : Fin n, ∑ b : Fin n,
            TauCeti.coordinateDeriv [a, a] (fun y ↦ (u t y) ^ (p - 1)) x *
              TauCeti.coordinateDeriv [b, b] (fun y ↦ (u t y) ^ (p - 1)) x := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum ..
    rw [hsq_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [f2nDensity_def, laplacian_rpow_eq_sum (p - 1) hslice hpos x, hdt_score, hsq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coordDeriv_pair_rpow_eq (p - 1) hslice hpos a x,
    coordDeriv_pair_rpow_eq (p - 1) hslice hpos b x,
    coordDeriv_pair_rpow_eq p hslice hpos a x,
    coordDeriv_pair_rpow_eq p hslice hpos b x,
    coordDeriv_aa_rpow_mul_rpow_aa p hslice hpos a b x]
  have h10_a : TauCeti.coordinateDeriv [a] (u t) x = jetDeriv a b 1 0 (u t) x := rfl
  have h01_b : TauCeti.coordinateDeriv [b] (u t) x = jetDeriv a b 0 1 (u t) x := rfl
  have h20_a : TauCeti.coordinateDeriv [a, a] (u t) x = jetDeriv a b 2 0 (u t) x := rfl
  have h02_b : TauCeti.coordinateDeriv [b, b] (u t) x = jetDeriv a b 0 2 (u t) x := rfl
  rw [h10_a, h01_b, h20_a, h02_b]
  have hpow1 : (u t x) ^ p * ((u t x) ^ ((p - 1) - 2) * (u t x) ^ ((p - 1) - 2)) =
      (u t x) ^ (3 * p - 6) := by
    rw [← Real.rpow_add (hpos x), ← Real.rpow_add (hpos x)]
    congr 1; ring
  have hpow2 : (u t x) ^ (p - 2) * ((u t x) ^ (p - 2) * (u t x) ^ (p - 2)) =
      (u t x) ^ (3 * p - 6) := by
    rw [← Real.rpow_add (hpos x), ← Real.rpow_add (hpos x)]
    congr 1; ring
  have hpow3 : (u t x) ^ (p - 1) * (u t x) ^ (2 * p - 5) = (u t x) ^ (3 * p - 6) := by
    rw [← Real.rpow_add (hpos x)]
    congr 1; ring
  simp only [tJetPoly_def, evalJet_add, evalJet_mul, evalJet_pow, evalJet_C,
    evalJet_ju, evalJet_ju10, evalJet_ju01, evalJet_ju20, evalJet_ju11,
    evalJet_ju02, evalJet_ju21, evalJet_ju12, evalJet_ju22]
  set U := u t x
  set U10 := jetDeriv a b 1 0 (u t) x
  set U01 := jetDeriv a b 0 1 (u t) x
  set U20 := jetDeriv a b 2 0 (u t) x
  set U11 := jetDeriv a b 1 1 (u t) x
  set U02 := jetDeriv a b 0 2 (u t) x
  set U21 := jetDeriv a b 2 1 (u t) x
  set U12 := jetDeriv a b 1 2 (u t) x
  set U22 := jetDeriv a b 2 2 (u t) x
  have htermA :
      ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
          (((p - 1) * U ^ ((p - 1) - 2) *
              (U * U20 + ((p - 1) - 1) * U10 ^ 2)) *
            ((p - 1) * U ^ ((p - 1) - 2) *
              (U * U02 + ((p - 1) - 1) * U01 ^ 2))) * U ^ p =
        (-(U ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
          (-((μ - (n : ℝ) * (1 - p)) * (p - 1)) *
            (U * U20 + (p - 2) * U10 ^ 2) * (U * U02 + (p - 2) * U01 ^ 2)) := by
    have hcoeff :
        ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) * (p - 1) * (p - 1) =
          -(p ^ 2 / ((p - 1) * (n : ℝ))) * (-((μ - (n : ℝ) * (1 - p)) * (p - 1))) := by
      field_simp [hn_pos.ne', h1p, hp1]
      ring
    calc
      ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
          (((p - 1) * U ^ ((p - 1) - 2) *
              (U * U20 + ((p - 1) - 1) * U10 ^ 2)) *
            ((p - 1) * U ^ ((p - 1) - 2) *
              (U * U02 + ((p - 1) - 1) * U01 ^ 2))) * U ^ p
          = (U ^ p * (U ^ ((p - 1) - 2) * U ^ ((p - 1) - 2))) *
              ((((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
                  (p - 1) * (p - 1)) *
                (U * U20 + (p - 2) * U10 ^ 2) * (U * U02 + (p - 2) * U01 ^ 2)) := by ring
      _ = (-(U ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
            (-((μ - (n : ℝ) * (1 - p)) * (p - 1)) *
              (U * U20 + (p - 2) * U10 ^ 2) * (U * U02 + (p - 2) * U01 ^ 2)) := by
          rw [hpow1, hcoeff]
          ring
  have htermB :
      (p / (1 - p)) *
          ((p - 1) * U ^ (p - 2) *
            (p * U ^ (p - 2) * (U * U20 + (p - 1) * U10 ^ 2)) *
            (p * U ^ (p - 2) * (U * U02 + (p - 1) * U01 ^ 2))) =
        (-(U ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
          ((n : ℝ) * p * (p - 1) *
            (U * U20 + (p - 1) * U10 ^ 2) * (U * U02 + (p - 1) * U01 ^ 2)) := by
    have hcoeff :
        (p / (1 - p)) * (p - 1) * p * p =
          -(p ^ 2 / ((p - 1) * (n : ℝ))) * ((n : ℝ) * p * (p - 1)) := by
      field_simp [hn_pos.ne', h1p, hp1]
      ring
    calc
      (p / (1 - p)) *
          ((p - 1) * U ^ (p - 2) *
            (p * U ^ (p - 2) * (U * U20 + (p - 1) * U10 ^ 2)) *
            (p * U ^ (p - 2) * (U * U02 + (p - 1) * U01 ^ 2)))
          = (U ^ (p - 2) * (U ^ (p - 2) * U ^ (p - 2))) *
              (((p / (1 - p)) * (p - 1) * p * p) *
                (U * U20 + (p - 1) * U10 ^ 2) * (U * U02 + (p - 1) * U01 ^ 2)) := by ring
      _ = (-(U ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
            ((n : ℝ) * p * (p - 1) *
              (U * U20 + (p - 1) * U10 ^ 2) * (U * U02 + (p - 1) * U01 ^ 2)) := by
          rw [hpow2, hcoeff]
          ring
  have htermC :
      (p / (1 - p)) *
          (p * U ^ (p - 1) *
            (p * U ^ (2 * p - 5) *
              ((p - 1) * (2 * p - 3) * (2 * p - 4) * U10 ^ 2 * U01 ^ 2 +
                (p - 1) * (2 * p - 3) * U * U20 * U01 ^ 2 +
                4 * (p - 1) * (2 * p - 3) * U * U10 * U01 * U11 +
                (2 * p - 2) * (2 * p - 3) * U * U10 ^ 2 * U02 +
                2 * (p - 1) * U ^ 2 * U01 * U21 +
                (2 * p - 2) * U ^ 2 * U20 * U02 +
                2 * (2 * p - 2) * U ^ 2 * U10 * U12 +
                2 * (p - 1) * U ^ 2 * U11 ^ 2 +
                U ^ 3 * U22))) =
        (-(U ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
          ((n : ℝ) * p *
            ((p - 1) * (2 * p - 3) * (2 * p - 4) * U10 ^ 2 * U01 ^ 2 +
              (p - 1) * (2 * p - 3) * U * U20 * U01 ^ 2 +
              4 * (p - 1) * (2 * p - 3) * U * U10 * U01 * U11 +
              (2 * p - 2) * (2 * p - 3) * U * U10 ^ 2 * U02 +
              2 * (p - 1) * U ^ 2 * U01 * U21 +
              (2 * p - 2) * U ^ 2 * U20 * U02 +
              2 * (2 * p - 2) * U ^ 2 * U10 * U12 +
              2 * (p - 1) * U ^ 2 * U11 ^ 2 +
              U ^ 3 * U22)) := by
    have hcoeff :
        (p / (1 - p)) * p * p = -(p ^ 2 / ((p - 1) * (n : ℝ))) * ((n : ℝ) * p) := by
      field_simp [hn_pos.ne', h1p, hp1]
      ring
    calc
      (p / (1 - p)) *
          (p * U ^ (p - 1) *
            (p * U ^ (2 * p - 5) *
              ((p - 1) * (2 * p - 3) * (2 * p - 4) * U10 ^ 2 * U01 ^ 2 +
                (p - 1) * (2 * p - 3) * U * U20 * U01 ^ 2 +
                4 * (p - 1) * (2 * p - 3) * U * U10 * U01 * U11 +
                (2 * p - 2) * (2 * p - 3) * U * U10 ^ 2 * U02 +
                2 * (p - 1) * U ^ 2 * U01 * U21 +
                (2 * p - 2) * U ^ 2 * U20 * U02 +
                2 * (2 * p - 2) * U ^ 2 * U10 * U12 +
                2 * (p - 1) * U ^ 2 * U11 ^ 2 +
                U ^ 3 * U22)))
          = (U ^ (p - 1) * U ^ (2 * p - 5)) *
              (((p / (1 - p)) * p * p) *
                ((p - 1) * (2 * p - 3) * (2 * p - 4) * U10 ^ 2 * U01 ^ 2 +
                  (p - 1) * (2 * p - 3) * U * U20 * U01 ^ 2 +
                  4 * (p - 1) * (2 * p - 3) * U * U10 * U01 * U11 +
                  (2 * p - 2) * (2 * p - 3) * U * U10 ^ 2 * U02 +
                  2 * (p - 1) * U ^ 2 * U01 * U21 +
                  (2 * p - 2) * U ^ 2 * U20 * U02 +
                  2 * (2 * p - 2) * U ^ 2 * U10 * U12 +
                  2 * (p - 1) * U ^ 2 * U11 ^ 2 +
                  U ^ 3 * U22)) := by ring
      _ = (-(U ^ (3 * p - 6) * p ^ 2 / ((p - 1) * (n : ℝ)))) *
            ((n : ℝ) * p *
              ((p - 1) * (2 * p - 3) * (2 * p - 4) * U10 ^ 2 * U01 ^ 2 +
                (p - 1) * (2 * p - 3) * U * U20 * U01 ^ 2 +
                4 * (p - 1) * (2 * p - 3) * U * U10 * U01 * U11 +
                (2 * p - 2) * (2 * p - 3) * U * U10 ^ 2 * U02 +
                2 * (p - 1) * U ^ 2 * U01 * U21 +
                (2 * p - 2) * U ^ 2 * U20 * U02 +
                2 * (2 * p - 2) * U ^ 2 * U10 * U12 +
                2 * (p - 1) * U ^ 2 * U11 ^ 2 +
                U ^ 3 * U22)) := by
          rw [hpow3, hcoeff]
          ring
  rw [htermA, mul_add (p / (1 - p)), htermB, htermC, ← mul_add, ← mul_add]
  congr 1
  ring

private lemma integral_f2nDensity_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≠ 1) (μ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    (∫ x, f2nDensity p μ u t x) =
      -(p ^ 2 / (n : ℝ)) * ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hpt : (fun x ↦ f2nDensity p μ u t x) =
      fun x ↦ -(p ^ 2 / (n : ℝ)) *
        ((u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x) := by
    funext x
    rw [f2nDensity_eq_sum_tJetPoly hn hp μ hu ht x, e2nDensity_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ ?_
    refine Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) ↦ ?_
    field_simp [hn_pos.ne', hp1]
  rw [hpt, integral_const_mul]

/-- Integral reduction inequality for the second time derivative of generalized entropy power
(`\eqref{E2n}` with the sign hypothesis `0 ≤ μ`):
`d²/dt² N_p(u(t)) ≤ -(p^2 μ / n^2) exp((μ / n) H_p(u(t))) (∫ u(t)^p)⁻¹`
`  * ∫ u(t)^{3p-6} E_{2,n}(u(t))`. -/
theorem second_deriv_genRenyiEntropyPower_le_e2n_integral {n : ℕ} (hn : 1 ≤ n)
    {p μ : ℝ} (hp : p ≠ 1) (hμ : 0 ≤ μ) (hpmu : p ≥ 1 - μ / (n : ℝ))
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) t ≤
      -(p ^ 2 * μ / (n : ℝ) ^ 2) *
        Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
        (∫ x, (u t x) ^ p)⁻¹ *
        ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd2 := (hasDerivAt_deriv_genRenyiEntropyPower hn hp μ hu ht).deriv
  have hi2 := i2n_le_integral_f2n hn hp hpmu hu ht
  have hf2n_eq := integral_f2nDensity_eq hn hp μ hu ht
  rw [hd2]
  have hpre : 0 ≤ (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) :=
    mul_nonneg (div_nonneg hμ hn_pos.le) (Real.exp_pos _).le
  calc
    (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
        (deriv (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r) t +
          (μ / (n : ℝ)) * (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) ^ 2)
        ≤ (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
            ((∫ x, (u t x) ^ p)⁻¹ * ∫ x, f2nDensity p μ u t x) :=
          mul_le_mul_of_nonneg_left hi2 hpre
    _ = (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
          ((∫ x, (u t x) ^ p)⁻¹ *
            (-(p ^ 2 / (n : ℝ)) *
              ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x)) := by
          rw [hf2n_eq]
    _ = -(p ^ 2 * μ / (n : ℝ) ^ 2) *
          Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
          (∫ x, (u t x) ^ p)⁻¹ *
          ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x := by
          field_simp [hn_pos.ne']

/-- Companion reversed integral reduction inequality when `μ ≤ 0` and `p ≥ 1 - μ / n`:
`-(p^2 μ / n^2) exp((μ / n) H_p(u(t))) (∫ u(t)^p)⁻¹ * ∫ u(t)^{3p-6} E_{2,n}(u(t))`
`  ≤ d²/dt² N_p(u(t))`. -/
theorem second_deriv_genRenyiEntropyPower_ge_e2n_integral_of_nonpos {n : ℕ} (hn : 1 ≤ n)
    {p μ : ℝ} (hp : p ≠ 1) (hμ : μ ≤ 0) (hpmu : p ≥ 1 - μ / (n : ℝ))
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    -(p ^ 2 * μ / (n : ℝ) ^ 2) *
        Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
        (∫ x, (u t x) ^ p)⁻¹ *
        ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x ≤
      deriv (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd2 := (hasDerivAt_deriv_genRenyiEntropyPower hn hp μ hu ht).deriv
  have hi2 := i2n_le_integral_f2n hn hp hpmu hu ht
  have hf2n_eq := integral_f2nDensity_eq hn hp μ hu ht
  rw [hd2]
  have hpre : (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hμ hn_pos.le)
      (Real.exp_pos _).le
  calc
    -(p ^ 2 * μ / (n : ℝ) ^ 2) *
        Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
        (∫ x, (u t x) ^ p)⁻¹ *
        ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x
        = (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
            ((∫ x, (u t x) ^ p)⁻¹ *
              (-(p ^ 2 / (n : ℝ)) *
                ∫ x, (u t x) ^ (3 * p - 6) * e2nDensity p μ (u t) x)) := by
          field_simp [hn_pos.ne']
    _ = (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
          ((∫ x, (u t x) ^ p)⁻¹ * ∫ x, f2nDensity p μ u t x) := by
          rw [← hf2n_eq]
    _ ≤ (μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
          (deriv (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r) t +
            (μ / (n : ℝ)) * (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) ^ 2) :=
          mul_le_mul_of_nonpos_left hi2 hpre

end JetExpansion

end Papers.arxiv_2103_06650
