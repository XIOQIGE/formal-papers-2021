module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Composite Primal-Dual Splitting and Discrete Variational Objectives

This module formalizes the discrete joint Kullback-Leibler divergence, the box-constrained
light-sheet infimal-convolution objective (`LS-IC`), Condat's over-relaxed composite primal-dual
hybrid gradient (`PDHG`) splitting framework, the explicit three-term (`m = 3`) operator splitting
instantiation of `LS-IC`, and the Section 5.1 baseline reconstruction objectives (`PSF-L2`,
`LS-L2`, `PSF-IC`) and normalised primal-dual gap stopping criterion from `arXiv:2108.03642v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03642.scalarJointKL`, `Papers.arxiv_2108_03642.discreteJointKL`,
  `Papers.arxiv_2108_03642.discreteLSICObjective`, and
  `Papers.arxiv_2108_03642.convex_epigraph_discreteLSICObjective`: extended-real discrete joint
  Kullback-Leibler divergence, box-constrained light-sheet infimal-convolution objective, and
  joint epigraph convexity.
* `Papers.arxiv_2108_03642.compositePrimalObj`, `Papers.arxiv_2108_03642.compositeLagrangian`,
  `Papers.arxiv_2108_03642.compositeDualObj`, `Papers.arxiv_2108_03642.compositePrimalDualGap`,
  `Papers.arxiv_2108_03642.condatPDHGStep`, `Papers.arxiv_2108_03642.condatPDHGIter`, and
  `Papers.arxiv_2108_03642.proximalMap_fenchelConjugate_add_smul`: composite primal-dual saddle
  formulation, weak and strong gap optimality, Condat PDHG iteration, fixed-point optimality, and
  Moreau's identity.
* `Papers.arxiv_2108_03642.lsicTargetSpace`, `Papers.arxiv_2108_03642.lsicPrimalG`,
  `Papers.arxiv_2108_03642.lsicDualH`, `Papers.arxiv_2108_03642.lsicOp`, and
  `Papers.arxiv_2108_03642.compositePrimalObj_lsic_eq_discreteLSICObjective`: explicit `m = 3`
  Hilbert-space splitting of `discreteLSICObjective` into box indicator, squared `L²` fidelity,
  joint KL divergence, and directional `ℓ¹` total variation.
* `Papers.arxiv_2108_03642.imageBoxSet`, `Papers.arxiv_2108_03642.discreteL2TVObjective`,
  `Papers.arxiv_2108_03642.discretePSFICObjective`,
  `Papers.arxiv_2108_03642.convex_epigraph_discreteL2TVObjective`,
  `Papers.arxiv_2108_03642.convex_epigraph_discretePSFICObjective`, and
  `Papers.arxiv_2108_03642.normalizedPrimalDualGap`: Section 5.1 comparison reconstruction
  objectives (`PSF-L2`, `LS-L2`, `PSF-IC`), epigraph convexity, and normalised primal-dual gap.

## Source correspondence

* `arXiv:2108.03642v1`, Section 4.1 (``):
  ``, ``, `m = 3` splitting
  (Equations (4.3)–(4.8)), ``, ``,
  ``, Moreau's identity (Equation (4.13)), ``, and
  ``.
* `arXiv:2108.03642v1`, Section 5.1 (``): ``,
  ``, ``, and normalised primal-dual gap (Equation (5.4)).

## Formalization Notes

None. Minor formalization notes on display typos: in Section 4.1, Equation (4.4) defining `H₁`
omits the exponent `2` on `‖· - f‖₂` present in `\eqref{eq:min problem impl}` (`lsicDualH` and
`discreteLSICObjective` follow `\eqref{eq:min problem impl}` with `‖· - f‖₂² / (2 σ_G²)`), and
`\eqref{eq:saddle point problem}` writes `L_i x` for `L_i w`. In Section 5.1, `\eqref{eq:psf l2}`
and `\eqref{eq:ls l2}` write `χ_{[0, B]^{2N}}([u, v]^T)` by copy-paste from `\eqref{eq:psf ic}`
although the minimization is over `u` alone and `v` does not otherwise appear;
`discreteL2TVObjective` imposes `χ_{[0, B]^N}(u)`.
-/

public section

namespace Papers.arxiv_2108_03642

open InformationTheory Real Set
open scoped NNReal Topology InnerProductSpace

/-! ### Section 4.1: Discrete Joint KL Divergence and LS-IC Objective -/

/-- Extended-real scalar joint Kullback-Leibler integrand equal to `u - v + v log(v / u)` on the
nonnegative cone `{0 ≤ v, 0 ≤ u, u = 0 → v = 0}` and `⊤` outside it. -/
noncomputable def scalarJointKL (v u : ℝ) : EReal :=
  @ite EReal (0 ≤ v ∧ 0 ≤ u ∧ (u = 0 → v = 0)) (Classical.propDecidable _)
    ((u - v + v * Real.log (v / u) : ℝ) : EReal) ⊤

theorem scalarJointKL_def (v u : ℝ) :
    scalarJointKL v u = @ite EReal (0 ≤ v ∧ 0 ≤ u ∧ (u = 0 → v = 0))
      (Classical.propDecidable _) ((u - v + v * Real.log (v / u) : ℝ) : EReal) ⊤ := (rfl)

theorem scalarJointKL_of_domain {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (huv : u = 0 → v = 0) :
    scalarJointKL v u = ((u - v + v * Real.log (v / u) : ℝ) : EReal) :=
  (scalarJointKL_def v u).trans <|
    (@ite_eq_left_iff EReal _ (Classical.propDecidable _) _ _).mpr fun hc ↦ absurd ⟨hv, hu, huv⟩ hc

theorem scalarJointKL_of_not_domain {v u : ℝ} (h : ¬ (0 ≤ v ∧ 0 ≤ u ∧ (u = 0 → v = 0))) :
    scalarJointKL v u = ⊤ :=
  (scalarJointKL_def v u).trans <|
    (@ite_eq_right_iff EReal _ (Classical.propDecidable _) _ _).mpr fun hd ↦ absurd hd h

@[simp] theorem scalarJointKL_zero_zero : scalarJointKL 0 0 = 0 := by
  rw [scalarJointKL_of_domain le_rfl le_rfl id]; simp

theorem scalarJointKL_of_pos {v u : ℝ} (hv : 0 ≤ v) (hu : 0 < u) :
    scalarJointKL v u = ((u - v + v * Real.log (v / u) : ℝ) : EReal) :=
  scalarJointKL_of_domain hv hu.le fun hu0 ↦ absurd hu0 hu.ne'

private lemma scalarJointKL_real_eq_mul_klFun {v u : ℝ} (hu : 0 < u) :
    u - v + v * Real.log (v / u) = u * klFun (v / u) := by
  rw [klFun_apply]; have := hu.ne'; field_simp; ring

theorem scalarJointKL_eq_mul_klFun {v u : ℝ} (hv : 0 ≤ v) (hu : 0 < u) :
    scalarJointKL v u = ((u * klFun (v / u) : ℝ) : EReal) := by
  rw [scalarJointKL_of_pos hv hu, scalarJointKL_real_eq_mul_klFun hu]

theorem scalarJointKL_nonneg (v u : ℝ) : 0 ≤ scalarJointKL v u := by
  by_cases h : 0 ≤ v ∧ 0 ≤ u ∧ (u = 0 → v = 0)
  · rw [scalarJointKL_of_domain h.1 h.2.1 h.2.2]
    rcases eq_or_lt_of_le h.2.1 with rfl | hu_pos
    · simp [h.2.2 rfl]
    · rw [scalarJointKL_real_eq_mul_klFun hu_pos]
      exact EReal.coe_nonneg.mpr (mul_nonneg hu_pos.le (klFun_nonneg (div_nonneg h.1 hu_pos.le)))
  · rw [scalarJointKL_of_not_domain h]; exact le_top

theorem scalarJointKL_ne_bot (v u : ℝ) : scalarJointKL v u ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (scalarJointKL_nonneg v u)

/-- The extended-real scalar joint Kullback-Leibler integrand has a convex real epigraph. -/
theorem convex_epigraph_scalarJointKL :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | scalarJointKL p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨v₁, u₁⟩, r₁⟩ h₁ ⟨⟨v₂, u₂⟩, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hab ⊢; subst hab; simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_smul, add_zero] at hab ⊢; subst hab; simpa using h₁
  have hd₁ : 0 ≤ v₁ ∧ 0 ≤ u₁ ∧ (u₁ = 0 → v₁ = 0) := by
    by_contra hc; exact EReal.coe_ne_top r₁ (top_le_iff.mp (scalarJointKL_of_not_domain hc ▸ h₁))
  have hd₂ : 0 ≤ v₂ ∧ 0 ≤ u₂ ∧ (u₂ = 0 → v₂ = 0) := by
    by_contra hc; exact EReal.coe_ne_top r₂ (top_le_iff.mp (scalarJointKL_of_not_domain hc ▸ h₂))
  rw [scalarJointKL_of_domain hd₁.1 hd₁.2.1 hd₁.2.2, EReal.coe_le_coe_iff] at h₁
  rw [scalarJointKL_of_domain hd₂.1 hd₂.2.1 hd₂.2.2, EReal.coe_le_coe_iff] at h₂
  set v := a * v₁ + b * v₂; set u := a * u₁ + b * u₂
  have hv : 0 ≤ v := add_nonneg (mul_nonneg ha hd₁.1) (mul_nonneg hb hd₂.1)
  have hu : 0 ≤ u := add_nonneg (mul_nonneg ha hd₁.2.1) (mul_nonneg hb hd₂.2.1)
  have huv : u = 0 → v = 0 := fun hu0 ↦ by
    simp [v, hd₁.2.2 (by nlinarith [hd₁.2.1, hd₂.2.1]), hd₂.2.2 (by nlinarith [hd₁.2.1, hd₂.2.1])]
  change scalarJointKL v u ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [scalarJointKL_of_domain hv hu huv, EReal.coe_le_coe_iff]
  rcases eq_or_lt_of_le hu with hu0 | hu_pos
  · have hu₁0 : u₁ = 0 := by nlinarith [hd₁.2.1, hd₂.2.1]
    have hu₂0 : u₂ = 0 := by nlinarith [hd₁.2.1, hd₂.2.1]
    have hr₁ : 0 ≤ r₁ := by simpa [hu₁0, hd₁.2.2 hu₁0] using h₁
    have hr₂ : 0 ≤ r₂ := by simpa [hu₂0, hd₂.2.2 hu₂0] using h₂
    rw [← hu0, huv hu0.symm]; nlinarith
  · rcases eq_or_lt_of_le hd₁.2.1 with rfl | hu₁_pos
    · have hv₁0 : v₁ = 0 := hd₁.2.2 rfl
      have hr₁ : 0 ≤ r₁ := by simpa [hv₁0] using h₁
      have hu₂_pos : 0 < u₂ := by nlinarith
      rw [scalarJointKL_real_eq_mul_klFun hu_pos, show v / u = v₂ / u₂ by
        simp only [v, u, hv₁0, mul_zero, zero_add]; exact mul_div_mul_left _ _ hb_pos.ne']
      rw [scalarJointKL_real_eq_mul_klFun hu₂_pos] at h₂
      simp only [u, mul_zero, zero_add]; nlinarith
    · rcases eq_or_lt_of_le hd₂.2.1 with rfl | hu₂_pos
      · have hv₂0 : v₂ = 0 := hd₂.2.2 rfl
        have hr₂ : 0 ≤ r₂ := by simpa [hv₂0] using h₂
        rw [scalarJointKL_real_eq_mul_klFun hu_pos, show v / u = v₁ / u₁ by
          simp only [v, u, hv₂0, mul_zero, add_zero]; exact mul_div_mul_left _ _ ha_pos.ne']
        rw [scalarJointKL_real_eq_mul_klFun hu₁_pos] at h₁
        simp only [u, mul_zero, add_zero]; nlinarith
      · set θ₁ := a * u₁ / u; set θ₂ := b * u₂ / u
        have hθ₁ : 0 ≤ θ₁ := div_nonneg (mul_nonneg ha hu₁_pos.le) hu_pos.le
        have hθ₂ : 0 ≤ θ₂ := div_nonneg (mul_nonneg hb hu₂_pos.le) hu_pos.le
        have hθ : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; rw [← add_div, div_self hu_pos.ne']
        have hcomb : θ₁ * (v₁ / u₁) + θ₂ * (v₂ / u₂) = v / u := by
          dsimp [θ₁, θ₂, v]
          have := hu₁_pos.ne'; have := hu₂_pos.ne'; have := hu_pos.ne'; field_simp
        have hconv := convexOn_klFun.2 (mem_Ici.mpr (div_nonneg hd₁.1 hu₁_pos.le))
          (mem_Ici.mpr (div_nonneg hd₂.1 hu₂_pos.le)) hθ₁ hθ₂ hθ
        simp only [smul_eq_mul] at hconv; rw [hcomb] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv hu_pos.le
        have hmul_eq : u * (θ₁ * klFun (v₁ / u₁) + θ₂ * klFun (v₂ / u₂)) =
            a * (u₁ * klFun (v₁ / u₁)) + b * (u₂ * klFun (v₂ / u₂)) := by
          dsimp [θ₁, θ₂]; have := hu_pos.ne'; field_simp
        rw [hmul_eq] at hmul; rw [scalarJointKL_real_eq_mul_klFun hu_pos]
        rw [scalarJointKL_real_eq_mul_klFun hu₁_pos] at h₁
        rw [scalarJointKL_real_eq_mul_klFun hu₂_pos] at h₂; nlinarith

private lemma finset_sum_ereal_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ereal_le_coe_iff_exists {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hf : ∀ i, f i ≠ ⊥) {r : ℝ} :
    (∑ i : ι, f i) ≤ (r : EReal) ↔
      ∃ c : ι → ℝ, (∀ i, f i ≤ (c i : EReal)) ∧ (∑ i : ι, c i) ≤ r := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨c, hfc, hcr⟩ ↦ (Finset.sum_le_sum fun i _ ↦ hfc i).trans
    ((finset_sum_ereal_coe _ c).trans_le (EReal.coe_le_coe_iff.mpr hcr))⟩
  have hne_top (i₀ : ι) : f i₀ ≠ ⊤ := fun hi₀ ↦ EReal.coe_ne_top r <| top_le_iff.mp <| by
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
      EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ fun i _ ↦ hf i)] at h
  refine ⟨fun i ↦ (f i).toReal, fun i ↦ (EReal.coe_toReal (hne_top i) (hf i)).symm.le, ?_⟩
  rw [← EReal.coe_le_coe_iff, ← finset_sum_ereal_coe]
  simpa [fun i ↦ EReal.coe_toReal (hne_top i) (hf i)] using h

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : E → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | f p.1 + g p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  have hx₁f : f x₁ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₁ (top_le_iff.mp ((EReal.top_add_of_ne_bot (hg_bot x₁)) ▸ ht ▸ h₁))
  have hx₁g : g x₁ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₁ (top_le_iff.mp ((EReal.add_top_of_ne_bot (hf_bot x₁)) ▸ ht ▸ h₁))
  have hx₂f : f x₂ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₂ (top_le_iff.mp ((EReal.top_add_of_ne_bot (hg_bot x₂)) ▸ ht ▸ h₂))
  have hx₂g : g x₂ ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₂ (top_le_iff.mp ((EReal.add_top_of_ne_bot (hf_bot x₂)) ▸ ht ▸ h₂))
  have hsum₁ : (f x₁).toReal + (g x₁).toReal ≤ r₁ := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hx₁f (hf_bot x₁),
      EReal.coe_toReal hx₁g (hg_bot x₁)]
  have hsum₂ : (f x₂).toReal + (g x₂).toReal ≤ r₂ := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hx₂f (hf_bot x₂),
      EReal.coe_toReal hx₂g (hg_bot x₂)]
  have hcf := hf (x := (x₁, (f x₁).toReal)) (EReal.coe_toReal hx₁f (hf_bot x₁)).symm.le
    (y := (x₂, (f x₂).toReal)) (EReal.coe_toReal hx₂f (hf_bot x₂)).symm.le ha hb hab
  have hcg := hg (x := (x₁, (g x₁).toReal)) (EReal.coe_toReal hx₁g (hg_bot x₁)).symm.le
    (y := (x₂, (g x₂).toReal)) (EReal.coe_toReal hx₂g (hg_bot x₂)).symm.le ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hcf hcg ⊢
  exact (add_le_add hcf hcg).trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith)

/-- Discrete joint Kullback-Leibler divergence on `EuclideanSpace ℝ (Fin N)`, summing
`scalarJointKL (v j) (u j)` over pixels `j : Fin N` (``). -/
noncomputable def discreteJointKL (N : ℕ) (v u : EuclideanSpace ℝ (Fin N)) : EReal :=
  ∑ j : Fin N, scalarJointKL (v j) (u j)

theorem discreteJointKL_def (N : ℕ) :
    discreteJointKL N = fun v u ↦ ∑ j : Fin N, scalarJointKL (v j) (u j) := (rfl)

@[simp] theorem discreteJointKL_apply (N : ℕ) (v u : EuclideanSpace ℝ (Fin N)) :
    discreteJointKL N v u = ∑ j : Fin N, scalarJointKL (v j) (u j) := (rfl)

theorem discreteJointKL_nonneg (N : ℕ) (v u : EuclideanSpace ℝ (Fin N)) :
    0 ≤ discreteJointKL N v u := Finset.sum_nonneg fun j _ ↦ scalarJointKL_nonneg (v j) (u j)

theorem discreteJointKL_ne_bot (N : ℕ) (v u : EuclideanSpace ℝ (Fin N)) :
    discreteJointKL N v u ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (discreteJointKL_nonneg N v u)

theorem discreteJointKL_of_pos {N : ℕ} {v u : EuclideanSpace ℝ (Fin N)}
    (hv : ∀ j, 0 ≤ v j) (hu : ∀ j, 0 < u j) :
    discreteJointKL N v u =
      ((∑ j : Fin N, (u j - v j + v j * Real.log (v j / u j)) : ℝ) : EReal) := by
  rw [discreteJointKL_apply, ← finset_sum_ereal_coe]
  exact Finset.sum_congr rfl fun j _ ↦ scalarJointKL_of_pos (hv j) (hu j)

theorem isProper_discreteJointKL (N : ℕ) :
    TauCeti.IsProper (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      discreteJointKL N p.1 p.2) :=
  TauCeti.isProper_iff.mpr ⟨fun p ↦ discreteJointKL_ne_bot N p.1 p.2,
    ⟨(0, 0), by simp [discreteJointKL_apply]⟩⟩

/-- Joint convexity of the real epigraph of `discreteJointKL N`. -/
theorem convex_epigraph_discreteJointKL (N : ℕ) :
    Convex ℝ {p : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ |
      discreteJointKL N p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨v₁, u₁⟩, r₁⟩ h₁ ⟨⟨v₂, u₂⟩, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, discreteJointKL_apply] at h₁ h₂ ⊢
  obtain ⟨c₁, hc₁, hsum₁⟩ := (sum_ereal_le_coe_iff_exists fun _ ↦ scalarJointKL_ne_bot _ _).mp h₁
  obtain ⟨c₂, hc₂, hsum₂⟩ := (sum_ereal_le_coe_iff_exists fun _ ↦ scalarJointKL_ne_bot _ _).mp h₂
  refine (sum_ereal_le_coe_iff_exists fun _ ↦ scalarJointKL_ne_bot _ _).mpr
    ⟨fun j ↦ a * c₁ j + b * c₂ j, fun j ↦ ?_, ?_⟩
  · simpa [mem_ofPred_eq] using convex_epigraph_scalarJointKL
      (x := ((v₁ j, u₁ j), c₁ j)) (hc₁ j) (y := ((v₂ j, u₂ j), c₂ j)) (hc₂ j) ha hb hab
  · change ∑ j : Fin N, (a * c₁ j + b * c₂ j) ≤ a * r₁ + b * r₂
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith

/-- Box constraint set `[l₁, l₂]^N × [l₁, l₂]^N` in the joint image-denoising Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))`. -/
def jointBoxSet (N : ℕ) (l₁ l₂ : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :=
  {w | (∀ j : Fin N, w.ofLp.1 j ∈ Icc l₁ l₂) ∧ (∀ j : Fin N, w.ofLp.2 j ∈ Icc l₁ l₂)}

theorem jointBoxSet_def (N : ℕ) (l₁ l₂ : ℝ) :
    jointBoxSet N l₁ l₂ =
      {w | (∀ j : Fin N, w.ofLp.1 j ∈ Icc l₁ l₂) ∧ (∀ j : Fin N, w.ofLp.2 j ∈ Icc l₁ l₂)} := (rfl)

@[simp] theorem mem_jointBoxSet_iff {N : ℕ} {l₁ l₂ : ℝ}
    {w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))} :
    w ∈ jointBoxSet N l₁ l₂ ↔
      (∀ j : Fin N, w.ofLp.1 j ∈ Icc l₁ l₂) ∧ (∀ j : Fin N, w.ofLp.2 j ∈ Icc l₁ l₂) := Iff.rfl

theorem convex_jointBoxSet (N : ℕ) (l₁ l₂ : ℝ) : Convex ℝ (jointBoxSet N l₁ l₂) :=
  fun _ hw₁ _ hw₂ _ _ ha hb hab ↦
    ⟨fun j ↦ convex_Icc l₁ l₂ (hw₁.1 j) (hw₂.1 j) ha hb hab,
      fun j ↦ convex_Icc l₁ l₂ (hw₁.2 j) (hw₂.2 j) ha hb hab⟩

/-- Box-constrained discrete light-sheet infimal-convolution objective
(``) `α ∑_{d=1}^3 ‖∇_d u‖₁ + ‖f - v‖₂² / (2 σ_G²) + D_{KL}(v, L u)
+ χ_{[l₁, l₂]^{2N}}(u, v)` on `WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))`. -/
noncomputable def discreteLSICObjective {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG l₁ l₂ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) : EReal :=
  ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j| : ℝ) : EReal) +
    ((‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
    discreteJointKL N w.ofLp.2 (L w.ofLp.1) + TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w

theorem discreteLSICObjective_def {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG l₁ l₂ : ℝ) :
    discreteLSICObjective L gradOp f α σG l₁ l₂ = fun w ↦
      ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j| : ℝ) : EReal) +
        ((‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
        discreteJointKL N w.ofLp.2 (L w.ofLp.1) +
        TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w := (rfl)

@[simp] theorem discreteLSICObjective_apply {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG l₁ l₂ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    discreteLSICObjective L gradOp f α σG l₁ l₂ w =
      ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j| : ℝ) : EReal) +
        ((‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
        discreteJointKL N w.ofLp.2 (L w.ofLp.1) +
        TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w := (rfl)

private lemma convex_epigraph_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ univ g) : Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at h₁ h₂
  have hc := hg.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hc ⊢; nlinarith

private lemma convexOn_sub_norm_sq_div {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E) {c : ℝ} (hc : 0 < c) : ConvexOn ℝ univ (fun v : E ↦ ‖f - v‖ ^ 2 / c) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : f - (a • v₁ + b • v₂) = a • (f - v₁) + b • (f - v₂) := by
    calc f - (a • v₁ + b • v₂) = (a + b) • f - (a • v₁ + b • v₂) := by rw [hab, one_smul]
      _ = a • (f - v₁) + b • (f - v₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  have hnorm : ‖a • (f - v₁) + b • (f - v₂)‖ ≤ a * ‖f - v₁‖ + b * ‖f - v₂‖ :=
    (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : (a * ‖f - v₁‖ + b * ‖f - v₂‖) ^ 2 ≤ a * ‖f - v₁‖ ^ 2 + b * ‖f - v₂‖ ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖f - v₁‖ - ‖f - v₂‖)),
      show a * ‖f - v₁‖ ^ 2 + b * ‖f - v₂‖ ^ 2 - (a * ‖f - v₁‖ + b * ‖f - v₂‖) ^ 2 =
        (a + b) * (a * ‖f - v₁‖ ^ 2 + b * ‖f - v₂‖ ^ 2) - (a * ‖f - v₁‖ + b * ‖f - v₂‖) ^ 2 by
        rw [hab, one_mul],
      show (a + b) * (a * ‖f - v₁‖ ^ 2 + b * ‖f - v₂‖ ^ 2) -
        (a * ‖f - v₁‖ + b * ‖f - v₂‖) ^ 2 = a * b * (‖f - v₁‖ - ‖f - v₂‖) ^ 2 by ring]
  exact (div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq)
    hc.le).trans_eq (by ring)

private lemma convexOn_discreteTV {N : ℕ}
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (univ : Set (EuclideanSpace ℝ (Fin N)))
      (fun u : EuclideanSpace ℝ (Fin N) ↦ α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d u j|) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]; rw [mul_left_comm a α, mul_left_comm b α, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hα
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  exact (abs_add_le _ _).trans (by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- For `α ≥ 0` and `σ_G > 0`, the box-constrained discrete light-sheet infimal-convolution
objective has a convex real epigraph. -/
theorem convex_epigraph_discreteLSICObjective {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) {α σG : ℝ} (hα : 0 ≤ α) (hσG : 0 < σG) (l₁ l₂ : ℝ) :
    Convex ℝ {p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ |
      discreteLSICObjective L gradOp f α σG l₁ l₂ p.1 ≤ (p.2 : EReal)} := by
  let U := EuclideanSpace ℝ (Fin N); let W := WithLp 2 (U × U)
  have htv_u := convexOn_discreteTV gradOp hα
  have htv : ConvexOn ℝ (univ : Set W)
      (fun w : W ↦ α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j|) :=
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ htv_u.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hgauss : ConvexOn ℝ (univ : Set W) (fun w : W ↦ ‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2)) :=
    ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ (convexOn_sub_norm_sq_div f
      (by positivity : 0 < 2 * σG ^ 2)).2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hkl : Convex ℝ {p : W × ℝ | discreteJointKL N p.1.ofLp.2 (L p.1.ofLp.1) ≤ p.2} := by
    rintro ⟨w₁, r₁⟩ h₁ ⟨w₂, r₂⟩ h₂ a b ha hb hab
    have hc := convex_epigraph_discreteJointKL N (x := ((w₁.ofLp.2, L w₁.ofLp.1), r₁)) h₁
      (y := ((w₂.ofLp.2, L w₂.ofLp.1), r₂)) h₂ ha hb hab
    have hL : L (a • w₁ + b • w₂).ofLp.1 = a • L w₁.ofLp.1 + b • L w₂.ofLp.1 := by
      change L (a • w₁.ofLp.1 + b • w₂.ofLp.1) = _; rw [map_add, map_smul, map_smul]
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hc ⊢
    rwa [show (a • w₁ + b • w₂).ofLp.2 = a • w₁.ofLp.2 + b • w₂.ofLp.2 from rfl, hL]
  have hbox := TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_jointBoxSet N l₁ l₂)
  let f₁ : W → EReal := fun w ↦ ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j| : ℝ) : EReal)
  let f₂ : W → EReal := fun w ↦ ((‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal)
  let f₃ : W → EReal := fun w ↦ discreteJointKL N w.ofLp.2 (L w.ofLp.1)
  let f₄ : W → EReal := TauCeti.erealIndicator (jointBoxSet N l₁ l₂)
  have h12 := convex_epigraph_add (f := f₁) (g := f₂)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    (convex_epigraph_of_convexOn htv) (convex_epigraph_of_convexOn hgauss)
  have h123 := convex_epigraph_add (f := fun w ↦ f₁ w + f₂ w) (g := f₃)
    (fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩)
    (fun w : W ↦ discreteJointKL_ne_bot N w.ofLp.2 (L w.ofLp.1)) h12 hkl
  exact convex_epigraph_add (f := fun w ↦ f₁ w + f₂ w + f₃ w) (g := f₄)
    (fun w : W ↦ EReal.add_ne_bot_iff.mpr
      ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩,
        discreteJointKL_ne_bot N w.ofLp.2 (L w.ofLp.1)⟩)
    (fun w : W ↦ TauCeti.erealIndicator_ne_bot _ w) h123 hbox

/-! ### Composite Primal-Dual Hybrid Gradient (PDHG) Framework -/

section CompositePDHG

variable {m : ℕ} {W : Type*} {Y : Fin m → Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]

/-- Composite primal objective `G(w) + ∑_{i=1}^m H_i(L_i w)` on Hilbert spaces
(``). -/
noncomputable def compositePrimalObj (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (w : W) : EReal :=
  G w + ∑ i : Fin m, H i (L i w)

omit [CompleteSpace W] [∀ i, CompleteSpace (Y i)] in
theorem compositePrimalObj_def (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i) :
    compositePrimalObj G H L = fun w ↦ G w + ∑ i : Fin m, H i (L i w) := (rfl)

omit [CompleteSpace W] [∀ i, CompleteSpace (Y i)] in
@[simp] theorem compositePrimalObj_apply (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (w : W) :
    compositePrimalObj G H L w = G w + ∑ i : Fin m, H i (L i w) := (rfl)

/-- Fenchel saddle-point Lagrangian `G(w) + ∑_{i=1}^m (⟪y_i, L_i w⟫ - H_i^*(y_i))` associated with
the composite primal problem (``). -/
noncomputable def compositeLagrangian (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (w : W) (y : ∀ i, Y i) : EReal :=
  G w + ∑ i : Fin m, (((inner ℝ (y i) (L i w) : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i))

omit [CompleteSpace W] [∀ i, CompleteSpace (Y i)] in
theorem compositeLagrangian_def (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i) :
    compositeLagrangian G H L = fun w y ↦
      G w + ∑ i : Fin m, (((inner ℝ (y i) (L i w) : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) := (rfl)

omit [CompleteSpace W] [∀ i, CompleteSpace (Y i)] in
@[simp] theorem compositeLagrangian_apply (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (w : W) (y : ∀ i, Y i) :
    compositeLagrangian G H L w y =
      G w + ∑ i : Fin m, (((inner ℝ (y i) (L i w) : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) := (rfl)

/-- Fenchel-Rockafellar dual objective `-G^*(-∑_{i=1}^m L_i^* y_i) - ∑_{i=1}^m H_i^*(y_i)`
(``). -/
noncomputable def compositeDualObj (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (y : ∀ i, Y i) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ W) G
      (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) -
    ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)

theorem compositeDualObj_def (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i) :
    compositeDualObj G H L = fun y ↦
      -TauCeti.fenchelConjugate (innerₗ W) G
          (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) -
        ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i) := (rfl)

@[simp] theorem compositeDualObj_apply (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (y : ∀ i, Y i) :
    compositeDualObj G H L y =
      -TauCeti.fenchelConjugate (innerₗ W) G
          (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) -
        ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i) := (rfl)

/-- Primal-dual gap `G(w) + ∑_{i=1}^m H_i(L_i w) + G^*(-∑_{i=1}^m L_i^* y_i) + ∑_{i=1}^m H_i^*(y_i)`
(``). -/
noncomputable def compositePrimalDualGap (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (w : W) (y : ∀ i, Y i) : EReal :=
  G w + (∑ i : Fin m, H i (L i w)) +
    TauCeti.fenchelConjugate (innerₗ W) G
      (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) +
    ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)

theorem compositePrimalDualGap_def (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) :
    compositePrimalDualGap G H L = fun w y ↦
      G w + (∑ i : Fin m, H i (L i w)) +
        TauCeti.fenchelConjugate (innerₗ W) G
          (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) +
        ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i) := (rfl)

@[simp] theorem compositePrimalDualGap_apply (G : W → EReal) (H : ∀ i, Y i → EReal)
    (L : ∀ i, W →L[ℝ] Y i) (w : W) (y : ∀ i, Y i) :
    compositePrimalDualGap G H L w y =
      G w + (∑ i : Fin m, H i (L i w)) +
        TauCeti.fenchelConjugate (innerₗ W) G
          (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) +
        ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i) := (rfl)

private lemma adjoint_sum_inner_cancel (L : ∀ i, W →L[ℝ] Y i) (w : W) (y : ∀ i, Y i) :
    inner ℝ w (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) +
      ∑ i : Fin m, inner ℝ (L i w) (y i) = 0 := by
  rw [inner_neg_right, inner_sum]
  have h : ∑ i : Fin m, inner ℝ w (ContinuousLinearMap.adjoint (L i) (y i)) =
      ∑ i : Fin m, inner ℝ (L i w) (y i) :=
    Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.adjoint_inner_right (L i) w (y i)
  linarith

omit [CompleteSpace W] in
/-- For proper convex lower semicontinuous functionals `H_i` and proper `G`, maximizing the
saddle-point Lagrangian over the dual variables recovers the composite primal objective. -/
theorem iSup_compositeLagrangian_eq_compositePrimalObj {G : W → EReal} {H : ∀ i, Y i → EReal}
    (L : ∀ i, W →L[ℝ] Y i) (hG : TauCeti.IsProper G) (hH : ∀ i, TauCeti.IsProper (H i))
    (hHconv : ∀ i, Convex ℝ {p : Y i × ℝ | H i p.1 ≤ (p.2 : EReal)})
    (hHlsc : ∀ i, LowerSemicontinuous (H i)) (w : W) :
    (⨆ y : ∀ i, Y i, compositeLagrangian G H L w y) = compositePrimalObj G H L w := by
  classical
  have hbiconj (i : Fin m) : TauCeti.fenchelConjugate (innerₗ (Y i))
      (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) (L i w) = H i (L i w) :=
    congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (hHconv i) (hHlsc i)
      (hH i).ne_bot) (L i w)
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · rw [compositeLagrangian_apply, compositePrimalObj_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← hbiconj i]
    simpa only [innerₗ_apply_apply] using TauCeti.sub_le_fenchelConjugate (innerₗ (Y i))
      (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) (y i) (L i w)
  · choose y₀ r₀ hr₀ using fun i ↦
      (TauCeti.isProper_fenchelConjugate_innerₗ (hH i) (hHconv i) (hHlsc i)).exists_eq_coe
    rcases eq_or_ne (G w) ⊤ with hGw_top | hGw_ne_top
    · refine le_trans le_top (le_iSup_of_le y₀ ?_)
      rw [compositeLagrangian_apply, hGw_top, EReal.top_add_of_ne_bot]
      exact finset_sum_ereal_ne_bot _ fun i _ ↦ by
        rw [hr₀ i, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
    · set g := (G w).toReal
      have hGw : G w = (g : EReal) := (EReal.coe_toReal hGw_ne_top (hG.ne_bot w)).symm
      rw [compositePrimalObj_apply, hGw]
      have hy₀_lt : (⊥ : EReal) < compositeLagrangian G H L w y₀ := by
        rw [compositeLagrangian_apply, hGw]
        simp only [hr₀, ← EReal.coe_sub, finset_sum_ereal_coe, ← EReal.coe_add]
        exact EReal.bot_lt_coe _
      refine le_of_forall_lt fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot => exact hy₀_lt.trans_le (le_iSup (compositeLagrangian G H L w) y₀)
      | top => exact absurd hc (not_lt_of_ge le_top)
      | coe c =>
        have ht_ex : ∃ t : Fin m → ℝ, (∀ i, (t i : EReal) < H i (L i w)) ∧ c < g + ∑ i, t i := by
          by_cases hex : ∃ i₀ : Fin m, H i₀ (L i₀ w) = ⊤
          · obtain ⟨i₀, hi₀⟩ := hex
            let base : Fin m → ℝ := fun i ↦ inner ℝ (y₀ i) (L i w) - r₀ i - 1
            have hbase (i : Fin m) : (base i : EReal) < H i (L i w) := by
              have hlt : (base i : EReal) < ((inner ℝ (y₀ i) (L i w) : ℝ) : EReal) -
                  TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y₀ i) := by
                rw [hr₀ i, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; dsimp [base]; linarith
              refine hlt.trans_le (hbiconj i ▸ ?_)
              simpa only [innerₗ_apply_apply] using TauCeti.sub_le_fenchelConjugate (innerₗ (Y i))
                (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) (y₀ i) (L i w)
            let δ := max 0 (c - g - (∑ i : Fin m, base i) + 1)
            refine ⟨Function.update base i₀ (base i₀ + δ), fun i ↦ ?_, ?_⟩
            · by_cases hi : i = i₀
              · subst hi; rw [hi₀]; exact EReal.coe_lt_top _
              · simpa [Function.update_of_ne hi] using hbase i
            · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self,
                Finset.sum_congr rfl fun i hi ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hi) _ base]
              linarith [Finset.add_sum_erase Finset.univ base (Finset.mem_univ i₀),
                le_max_right 0 (c - g - (∑ i : Fin m, base i) + 1)]
          · push Not at hex
            let hval : Fin m → ℝ := fun i ↦ (H i (L i w)).toReal
            have hhval (i : Fin m) : H i (L i w) = (hval i : EReal) :=
              (EReal.coe_toReal (hex i) ((hH i).ne_bot _)).symm
            simp only [hhval, finset_sum_ereal_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
            let ε := (g + (∑ i : Fin m, hval i) - c) / ((m : ℝ) + 1)
            have hε : 0 < ε := div_pos (by linarith) (by positivity)
            refine ⟨fun i ↦ hval i - ε, fun i ↦ by rw [hhval i, EReal.coe_lt_coe_iff]; linarith, ?_⟩
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            linarith [mul_div_cancel₀ (g + (∑ i : Fin m, hval i) - c)
              (by positivity : (m : ℝ) + 1 ≠ 0)]
        obtain ⟨t, ht_lt, hc_lt⟩ := ht_ex
        have hyi (i : Fin m) : ∃ v : Y i, (t i : EReal) <
            ((inner ℝ v (L i w) : ℝ) : EReal) -
              TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) v := by
          have hlt := ht_lt i; rw [← hbiconj i, TauCeti.fenchelConjugate_apply] at hlt
          obtain ⟨v, hv⟩ := lt_iSup_iff.mp hlt
          exact ⟨v, by simpa [innerₗ_apply_apply] using hv⟩
        choose y hy using hyi
        refine lt_of_lt_of_le ?_ (le_iSup (compositeLagrangian G H L w) y)
        rw [compositeLagrangian_apply, hGw]
        have hsum_le : (((∑ i : Fin m, t i : ℝ) : EReal)) ≤
            ∑ i : Fin m, (((inner ℝ (y i) (L i w) : ℝ) : EReal) -
              TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) := by
          rw [← finset_sum_ereal_coe]; exact Finset.sum_le_sum fun i _ ↦ (hy i).le
        exact (EReal.coe_lt_coe_iff.mpr hc_lt).trans_le
          (by rw [EReal.coe_add]; exact add_le_add le_rfl hsum_le)

/-- The composite primal-dual gap is nonnegative for proper `G` and `H_i`. -/
theorem compositePrimalDualGap_nonneg {G : W → EReal} {H : ∀ i, Y i → EReal}
    (L : ∀ i, W →L[ℝ] Y i) (hG : TauCeti.IsProper G) (hH : ∀ i, TauCeti.IsProper (H i))
    (w : W) (y : ∀ i, Y i) :
    0 ≤ compositePrimalDualGap G H L w y := by
  set q := -∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)
  have hfyG := TauCeti.le_add_fenchelConjugate (innerₗ W) (x := w) (y := q)
    (hG.ne_bot w) (hG.fenchelConjugate_ne_bot _ q)
  have hsum : (((∑ i : Fin m, inner ℝ (L i w) (y i) : ℝ) : EReal)) ≤
      (∑ i : Fin m, H i (L i w)) +
        ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i) := by
    rw [← finset_sum_ereal_coe, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ TauCeti.le_add_fenchelConjugate (innerₗ (Y i))
      ((hH i).ne_bot _) ((hH i).fenchelConjugate_ne_bot _ _)
  have h0 : (0 : EReal) = ((inner ℝ w q : ℝ) : EReal) +
      (((∑ i : Fin m, inner ℝ (L i w) (y i) : ℝ) : EReal)) := by
    rw [← EReal.coe_add, adjoint_sum_inner_cancel L w y, EReal.coe_zero]
  rw [h0, compositePrimalDualGap_apply]
  exact (add_le_add hfyG hsum).trans_eq (by ac_rfl)

/-- Weak duality for the composite primal-dual problem: the dual objective never exceeds the
primal objective. -/
theorem compositeDualObj_le_compositePrimalObj {G : W → EReal} {H : ∀ i, Y i → EReal}
    (L : ∀ i, W →L[ℝ] Y i) (hG : TauCeti.IsProper G) (hH : ∀ i, TauCeti.IsProper (H i))
    (w : W) (y : ∀ i, Y i) :
    compositeDualObj G H L y ≤ compositePrimalObj G H L w := by
  set a := TauCeti.fenchelConjugate (innerₗ W) G
    (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i))
  set b := ∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)
  have ha_bot : a ≠ ⊥ := hG.fenchelConjugate_ne_bot _ _
  have hb_bot : b ≠ ⊥ := finset_sum_ereal_ne_bot _ fun i _ ↦ (hH i).fenchelConjugate_ne_bot _ _
  rcases eq_or_ne a ⊤ with ha_top | ha_top; · simp [compositeDualObj_apply, a, ha_top]
  rcases eq_or_ne b ⊤ with hb_top | hb_top; · simp [compositeDualObj_apply, b, hb_top]
  have hra : a = (a.toReal : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
  have hrb : b = (b.toReal : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
  have hgap := compositePrimalDualGap_nonneg L hG hH w y
  rw [compositePrimalDualGap_apply] at hgap
  change 0 ≤ compositePrimalObj G H L w + a + b at hgap
  rw [hra, hrb, add_assoc, ← EReal.coe_add] at hgap
  rw [compositeDualObj_apply]; change -a - b ≤ compositePrimalObj G H L w
  rw [hra, hrb, ← EReal.coe_neg, ← EReal.coe_sub]
  rcases hcp : compositePrimalObj G H L w with _ | _ | rp
  · exact absurd hcp (EReal.add_ne_bot_iff.mpr
      ⟨hG.ne_bot w, finset_sum_ereal_ne_bot _ fun i _ ↦ (hH i).ne_bot _⟩)
  · exact le_top
  · rw [hcp] at hgap; change 0 ≤ (rp : EReal) + ((a.toReal + b.toReal : ℝ) : EReal) at hgap
    rw [← EReal.coe_add, EReal.coe_nonneg] at hgap; exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma finset_ereal_ne_top_of_sum_ne_top {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hf : ∀ i, f i ≠ ⊥) (hsum : (∑ i : ι, f i) ≠ ⊤) (i : ι) : f i ≠ ⊤ := fun ht ↦ hsum <| by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ht]
  exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ fun j _ ↦ hf j)

private lemma finset_sum_ereal_eq_coe_toReal {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hbot : ∀ i, f i ≠ ⊥) (htop : ∀ i, f i ≠ ⊤) :
    ∑ i : ι, f i = ((∑ i : ι, (f i).toReal : ℝ) : EReal) := by
  rw [← finset_sum_ereal_coe]
  exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (htop i) (hbot i)).symm

/-- Zero composite primal-dual gap is equivalent to the coupled Fenchel-Rockafellar subdifferential
optimality inclusions `-∑_i L_i^* y_i ∈ ∂G(w)` and `y_i ∈ ∂H_i(L_i w)`. -/
theorem compositePrimalDualGap_eq_zero_iff {G : W → EReal} {H : ∀ i, Y i → EReal}
    (L : ∀ i, W →L[ℝ] Y i) (hG : TauCeti.IsProper G) (hH : ∀ i, TauCeti.IsProper (H i))
    (w : W) (y : ∀ i, Y i) :
    compositePrimalDualGap G H L w y = 0 ↔
      (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) ∈
        TauCeti.subdifferential (innerₗ W) G w ∧
      ∀ i : Fin m, y i ∈ TauCeti.subdifferential (innerₗ (Y i)) (H i) (L i w) := by
  set q := -∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)
  constructor
  · intro hzero
    have h1_bot : G w ≠ ⊥ := hG.ne_bot w
    have h2_bot := finset_sum_ereal_ne_bot Finset.univ fun i _ ↦ (hH i).ne_bot (L i w)
    have h3_bot : TauCeti.fenchelConjugate (innerₗ W) G q ≠ ⊥ := hG.fenchelConjugate_ne_bot _ q
    have h4_bot := finset_sum_ereal_ne_bot Finset.univ
      fun i _ ↦ (hH i).fenchelConjugate_ne_bot (innerₗ (Y i)) (y i)
    have hne_top : compositePrimalDualGap G H L w y ≠ ⊤ := hzero ▸ EReal.zero_ne_top
    rw [compositePrimalDualGap_apply] at hne_top hzero
    have h123_bot := EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨h1_bot, h2_bot⟩, h3_bot⟩
    have ⟨h123_top, h4_top⟩ := (EReal.add_ne_top_iff_ne_top₂ h123_bot h4_bot).mp hne_top
    have ⟨h12_top, h3_top⟩ := (EReal.add_ne_top_iff_ne_top₂
      (EReal.add_ne_bot_iff.mpr ⟨h1_bot, h2_bot⟩) h3_bot).mp h123_top
    have ⟨h1_top, h2_top⟩ := (EReal.add_ne_top_iff_ne_top₂ h1_bot h2_bot).mp h12_top
    have hi_top := finset_ereal_ne_top_of_sum_ne_top (fun j ↦ (hH j).ne_bot _) h2_top
    have hci_top := finset_ereal_ne_top_of_sum_ne_top
      (fun j ↦ (hH j).fenchelConjugate_ne_bot _ _) h4_top
    have hfyG : 0 ≤ (G w).toReal + (TauCeti.fenchelConjugate (innerₗ W) G q).toReal -
        inner ℝ w q := by
      have := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ W) h1_top h3_top
      simp only [innerₗ_apply_apply] at this; linarith
    have hfyH (i : Fin m) : 0 ≤ (H i (L i w)).toReal +
        (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)).toReal - inner ℝ (L i w) (y i) := by
      have := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (Y i)) (hi_top i) (hci_top i)
      simp only [innerₗ_apply_apply] at this; linarith
    have hreal_zero : (G w).toReal + (∑ i : Fin m, (H i (L i w)).toReal) +
        (TauCeti.fenchelConjugate (innerₗ W) G q).toReal +
        ∑ i : Fin m, (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)).toReal = 0 := by
      change G w + (∑ i : Fin m, H i (L i w)) + TauCeti.fenchelConjugate (innerₗ W) G q +
        (∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) = 0 at hzero
      rwa [← EReal.coe_toReal h1_top h1_bot, ← EReal.coe_toReal h3_top h3_bot,
        finset_sum_ereal_eq_coe_toReal (fun j ↦ (hH j).ne_bot _) hi_top,
        finset_sum_ereal_eq_coe_toReal (fun j ↦ (hH j).fenchelConjugate_ne_bot _ _) hci_top,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_zero] at hzero
    have htot : ((G w).toReal + (TauCeti.fenchelConjugate (innerₗ W) G q).toReal - inner ℝ w q) +
        ∑ i : Fin m, ((H i (L i w)).toReal +
          (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)).toReal -
            inner ℝ (L i w) (y i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith [adjoint_sum_inner_cancel L w y]
    have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hfyH i
    have hH_eq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hfyH i).mp (by linarith)
    refine ⟨(TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ W)).mpr ?_,
      fun i ↦ (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ (Y i))).mpr ?_⟩
    · rw [← EReal.coe_toReal h1_top h1_bot, ← EReal.coe_toReal h3_top h3_bot, ← EReal.coe_add,
        innerₗ_apply_apply]; congr 1; linarith
    · rw [← EReal.coe_toReal (hi_top i) ((hH i).ne_bot _),
        ← EReal.coe_toReal (hci_top i) ((hH i).fenchelConjugate_ne_bot _ _), ← EReal.coe_add,
        innerₗ_apply_apply]; congr 1; linarith [hH_eq i (Finset.mem_univ i)]
  · rintro ⟨hsubG, hsubH⟩
    have hG_eq := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ W)).mp hsubG
    have hH_eq (i : Fin m) :=
      (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ (Y i))).mp (hsubH i)
    simp only [innerₗ_apply_apply] at hG_eq hH_eq
    rw [compositePrimalDualGap_apply]
    have hcomm : G w + (∑ i : Fin m, H i (L i w)) + TauCeti.fenchelConjugate (innerₗ W) G q +
        (∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) =
        (G w + TauCeti.fenchelConjugate (innerₗ W) G q) +
          ∑ i : Fin m, (H i (L i w) + TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) := by
      rw [Finset.sum_add_distrib]; ac_rfl
    rw [hcomm, hG_eq, Finset.sum_congr rfl fun i _ ↦ hH_eq i, finset_sum_ereal_coe,
      ← EReal.coe_add, adjoint_sum_inner_cancel L w y, EReal.coe_zero]

/-- Zero primal-dual gap certifies strong duality (`compositeDualObj y = compositePrimalObj w`),
global primal optimality of `w`, and global dual optimality of `y`. -/
theorem isMinOn_and_isMaxOn_of_compositePrimalDualGap_eq_zero {G : W → EReal}
    {H : ∀ i, Y i → EReal} (L : ∀ i, W →L[ℝ] Y i) (hG : TauCeti.IsProper G)
    (hH : ∀ i, TauCeti.IsProper (H i)) {w : W} {y : ∀ i, Y i}
    (hzero : compositePrimalDualGap G H L w y = 0) :
    compositeDualObj G H L y = compositePrimalObj G H L w ∧
      IsMinOn (compositePrimalObj G H L) univ w ∧
      IsMaxOn (compositeDualObj G H L) univ y := by
  obtain ⟨hsubG, hsubH⟩ := (compositePrimalDualGap_eq_zero_iff L hG hH w y).mp hzero
  set q := -∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)
  have hGq := (EReal.coe_toReal
    (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ W) hsubG)
    (hG.fenchelConjugate_ne_bot _ q)).symm
  have hHy := finset_sum_ereal_eq_coe_toReal (fun i ↦ (hH i).fenchelConjugate_ne_bot _ _)
    fun i ↦ TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ (Y i)) (hsubH i)
  have hG_coe := (EReal.coe_toReal
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ W) hsubG) (hG.ne_bot w)).symm
  have hHw := finset_sum_ereal_eq_coe_toReal (fun i ↦ (hH i).ne_bot _)
    fun i ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ (Y i)) (hsubH i)
  rw [compositePrimalDualGap_apply] at hzero
  change G w + (∑ i : Fin m, H i (L i w)) + TauCeti.fenchelConjugate (innerₗ W) G q +
    (∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) = 0 at hzero
  rw [hG_coe, hHw, hGq, hHy, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_zero] at hzero
  have heq : compositeDualObj G H L y = compositePrimalObj G H L w := by
    rw [compositeDualObj_apply, compositePrimalObj_apply]
    change -TauCeti.fenchelConjugate (innerₗ W) G q -
      (∑ i : Fin m, TauCeti.fenchelConjugate (innerₗ (Y i)) (H i) (y i)) =
      G w + ∑ i : Fin m, H i (L i w)
    rw [hGq, hHy, hG_coe, hHw, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add]
    exact EReal.coe_eq_coe_iff.mpr (by linarith)
  exact ⟨heq, fun w' _ ↦ heq ▸ compositeDualObj_le_compositePrimalObj L hG hH w' y,
    fun y' _ ↦ heq.symm ▸ compositeDualObj_le_compositePrimalObj L hG hH w y'⟩

/-- One iteration of Condat's over-relaxed primal-dual hybrid gradient algorithm for the composite
problem `min_w G(w) + ∑_{i=1}^m H_i(L_i w)` (``). -/
noncomputable def condatPDHGStep (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i)
    (τ σ : ℝ≥0) (ρ : ℝ) (state : W × (∀ i, Y i)) : W × (∀ i, Y i) :=
  let w_tilde := TauCeti.proximalMap G τ
    (state.1 - (τ : ℝ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (state.2 i))
  (ρ • w_tilde + (1 - ρ) • state.1,
    fun i ↦ ρ • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) σ
      (state.2 i + (σ : ℝ) • L i ((2 : ℝ) • w_tilde - state.1)) + (1 - ρ) • state.2 i)

theorem condatPDHGStep_def (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i)
    (τ σ : ℝ≥0) (ρ : ℝ) :
    condatPDHGStep G H L τ σ ρ = fun state ↦
      let w_tilde := TauCeti.proximalMap G τ
        (state.1 - (τ : ℝ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (state.2 i))
      (ρ • w_tilde + (1 - ρ) • state.1,
        fun i ↦ ρ • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) σ
          (state.2 i + (σ : ℝ) • L i ((2 : ℝ) • w_tilde - state.1)) +
          (1 - ρ) • state.2 i) := (rfl)

/-- Sequence of iterates produced by Condat's composite PDHG algorithm with relaxation sequence
`ρ : ℕ → ℝ` (``). -/
noncomputable def condatPDHGIter (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i)
    (τ σ : ℝ≥0) (ρ : ℕ → ℝ) (init : W × (∀ i, Y i)) : ℕ → W × (∀ i, Y i)
  | 0 => init
  | k + 1 => condatPDHGStep G H L τ σ (ρ k) (condatPDHGIter G H L τ σ ρ init k)

@[simp] theorem condatPDHGIter_zero (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i)
    (τ σ : ℝ≥0) (ρ : ℕ → ℝ) (init : W × (∀ i, Y i)) :
    condatPDHGIter G H L τ σ ρ init 0 = init := (rfl)

@[simp] theorem condatPDHGIter_succ (G : W → EReal) (H : ∀ i, Y i → EReal) (L : ∀ i, W →L[ℝ] Y i)
    (τ σ : ℝ≥0) (ρ : ℕ → ℝ) (init : W × (∀ i, Y i)) (k : ℕ) :
    condatPDHGIter G H L τ σ ρ init (k + 1) =
      condatPDHGStep G H L τ σ (ρ k) (condatPDHGIter G H L τ σ ρ init k) := (rfl)

/-- Every fixed point of `condatPDHGStep` with positive step sizes `τ, σ > 0` and nonzero
relaxation `ρ ≠ 0` has zero primal-dual gap. -/
theorem compositePrimalDualGap_eq_zero_of_condatPDHGStep_fixedPt {G : W → EReal}
    {H : ∀ i, Y i → EReal} (L : ∀ i, W →L[ℝ] Y i)
    (hG : TauCeti.IsProper G) (hGconv : Convex ℝ {p : W × ℝ | G p.1 ≤ (p.2 : EReal)})
    (hGlsc : LowerSemicontinuous G) (hH : ∀ i, TauCeti.IsProper (H i))
    (hHconv : ∀ i, Convex ℝ {p : Y i × ℝ | H i p.1 ≤ (p.2 : EReal)})
    (hHlsc : ∀ i, LowerSemicontinuous (H i))
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) {ρ : ℝ} (hρ : ρ ≠ 0)
    {w : W} {y : ∀ i, Y i} (hfix : condatPDHGStep G H L τ σ ρ (w, y) = (w, y)) :
    compositePrimalDualGap G H L w y = 0 := by
  rw [condatPDHGStep_def, Prod.mk.injEq] at hfix
  rcases hfix with ⟨hw_fix, hy_fix⟩
  set w_tilde := TauCeti.proximalMap G τ
    (w - (τ : ℝ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i))
  have hw_eq : w_tilde = w := by
    have h0 : ρ • (w_tilde - w) = 0 := by
      calc ρ • (w_tilde - w) = (ρ • w_tilde + (1 - ρ) • w) - w := by
            rw [smul_sub, sub_smul, one_smul]; abel
        _ = 0 := by rw [hw_fix, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hρ)
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
  have hsubG : (-∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) ∈
      TauCeti.subdifferential (innerₗ W) G w := by
    have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hG hGconv hGlsc hτ
      (w - (τ : ℝ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i))
    change (τ : ℝ)⁻¹ • ((w - (τ : ℝ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (L i) (y i)) -
      w_tilde) ∈ TauCeti.subdifferential (innerₗ W) G w_tilde at hmem
    rwa [hw_eq, sub_right_comm, sub_self, zero_sub, smul_neg, inv_smul_smul₀ hτ_ne] at hmem
  have hsubH (i : Fin m) : y i ∈ TauCeti.subdifferential (innerₗ (Y i)) (H i) (L i w) := by
    have hyi := congrFun hy_fix i
    set y_tilde := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) σ
      (y i + (σ : ℝ) • L i ((2 : ℝ) • w_tilde - w))
    have hy_eq : y_tilde = y i := by
      have h0 : ρ • (y_tilde - y i) = 0 := by
        calc ρ • (y_tilde - y i) = (ρ • y_tilde + (1 - ρ) • y i) - y i := by
              rw [smul_sub, sub_smul, one_smul]; abel
          _ = 0 := by rw [hyi, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hρ)
    have h2w : (2 : ℝ) • w_tilde - w = w := by
      rw [hw_eq, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul, add_sub_cancel_right]
    have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential
      (TauCeti.isProper_fenchelConjugate_innerₗ (hH i) (hHconv i) (hHlsc i))
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (Y i)) (H i))
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (H i)) hσ
      (y i + (σ : ℝ) • L i ((2 : ℝ) • w_tilde - w))
    change (σ : ℝ)⁻¹ • ((y i + (σ : ℝ) • L i ((2 : ℝ) • w_tilde - w)) - y_tilde) ∈
      TauCeti.subdifferential (innerₗ (Y i))
        (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) y_tilde at hmem
    rw [hy_eq, h2w, add_sub_cancel_left, inv_smul_smul₀ hσ_ne] at hmem
    have hbiconj : TauCeti.fenchelConjugate (innerₗ (Y i)).flip
        (TauCeti.fenchelConjugate (innerₗ (Y i)) (H i)) (L i w) = H i (L i w) := by
      rw [flip_innerₗ]
      exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (hHconv i)
        (hHlsc i) (hH i).ne_bot) (L i w)
    exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (Y i)) hbiconj).mp
      (by rwa [flip_innerₗ])
  exact (compositePrimalDualGap_eq_zero_iff L hG hH w y).mpr ⟨hsubG, hsubH⟩

end CompositePDHG

/-- **Moreau's identity** in the dual-step form used by PDHG (Equation (4.13)): for proper lower
semicontinuous `φ` with convex epigraph on a Hilbert space and `σ > 0`,
`prox_{σ φ^*}(y) + σ prox_{φ / σ}(y / σ) = y`. -/
theorem proximalMap_fenchelConjugate_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {σ : ℝ≥0} (hσ : 0 < σ) (y : E) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ E) φ) σ y +
      (σ : ℝ) • TauCeti.proximalMap φ σ⁻¹ ((σ : ℝ)⁻¹ • y) = y := by
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
  have hm := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate
    hφ hconv hlsc (inv_pos.mpr hσ) ((σ : ℝ)⁻¹ • y)
  simp only [inv_inv, NNReal.coe_inv] at hm; rw [smul_inv_smul₀ hσ_ne] at hm
  have hmul := congrArg ((σ : ℝ) • ·) hm.symm
  rwa [smul_add, smul_inv_smul₀ hσ_ne, smul_inv_smul₀ hσ_ne, add_comm] at hmul

/-! ### Explicit `m = 3` Condat-PDHG Splitting Instantiation for LS-IC -/

/-- Three-component dual Hilbert space family `Y : Fin 3 → Type` for the `m = 3` LS-IC splitting
(Equations (4.4)–(4.8)): Gaussian residual space `ℝ^N`, joint KL space `ℝ^N × ℝ^N`, and stacked
three-directional gradient space `(ℝ^N)^3`. -/
abbrev lsicTargetSpace (N : ℕ) : Fin 3 → Type
  | 0 => EuclideanSpace ℝ (Fin N)
  | 1 => WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
  | 2 => PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin N))

noncomputable instance instNormedAddCommGroupLsicTargetSpace (N : ℕ) :
    ∀ i : Fin 3, NormedAddCommGroup (lsicTargetSpace N i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

noncomputable instance instInnerProductSpaceLsicTargetSpace (N : ℕ) :
    ∀ i : Fin 3, InnerProductSpace ℝ (lsicTargetSpace N i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

instance instCompleteSpaceLsicTargetSpace (N : ℕ) :
    ∀ i : Fin 3, CompleteSpace (lsicTargetSpace N i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

/-- Primal functional `G(w) = χ_{[l₁, l₂]^{2N}}([u, v]^T)` in the `m = 3` LS-IC splitting
(Equation (4.3)). -/
noncomputable def lsicPrimalG (N : ℕ) (l₁ l₂ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) : EReal :=
  TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w

theorem lsicPrimalG_def (N : ℕ) (l₁ l₂ : ℝ) :
    lsicPrimalG N l₁ l₂ = TauCeti.erealIndicator (jointBoxSet N l₁ l₂) := (rfl)

@[simp] theorem lsicPrimalG_apply (N : ℕ) (l₁ l₂ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    lsicPrimalG N l₁ l₂ w = TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w := (rfl)

/-- Three composite functionals `(H₁, H₂, H₃)` for the `m = 3` LS-IC splitting (Equations
(4.4), (4.6), and (4.8)): `H₁(y₁) = ‖y₁ - f‖₂² / (2 σ_G²)` (restoring the exponent `2` from
`\eqref{eq:min problem impl}` omitted as a display typo in Equation (4.4)),
`H₂([u', v']^T) = D_{KL}(v', u')`, and `H₃(y₃) = α ‖y₃‖₁`. -/
noncomputable def lsicDualH (N : ℕ) (f : EuclideanSpace ℝ (Fin N)) (α σG : ℝ) :
    ∀ i : Fin 3, lsicTargetSpace N i → EReal
  | 0 => fun y₁ ↦ ((‖y₁ - f‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal)
  | 1 => fun y₂ ↦ discreteJointKL N y₂.ofLp.2 y₂.ofLp.1
  | 2 => fun y₃ ↦ ((α * ∑ d : Fin 3, ∑ j : Fin N, |y₃ d j| : ℝ) : EReal)

@[simp] theorem lsicDualH_zero_apply (N : ℕ) (f : EuclideanSpace ℝ (Fin N)) (α σG : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin N)) :
    lsicDualH N f α σG 0 y₁ = ((‖y₁ - f‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) := (rfl)

@[simp] theorem lsicDualH_one_apply (N : ℕ) (f : EuclideanSpace ℝ (Fin N)) (α σG : ℝ)
    (y₂ : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    lsicDualH N f α σG 1 y₂ = discreteJointKL N y₂.ofLp.2 y₂.ofLp.1 := (rfl)

@[simp] theorem lsicDualH_two_apply (N : ℕ) (f : EuclideanSpace ℝ (Fin N)) (α σG : ℝ)
    (y₃ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin N))) :
    lsicDualH N f α σG 2 y₃ = ((α * ∑ d : Fin 3, ∑ j : Fin N, |y₃ d j| : ℝ) : EReal) := (rfl)

/-- Three continuous linear block operators `(L₁, L₂, L₃)` for the `m = 3` LS-IC splitting
(Equations (4.4), (4.6), and (4.8)): `L₁([u, v]^T) = v`, `L₂([u, v]^T) = [L u, v]^T`, and
`L₃([u, v]^T) = [∇_x u, ∇_y u, ∇_z u]^T`. -/
noncomputable def lsicOp {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) :
    ∀ i : Fin 3,
      WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) →L[ℝ] lsicTargetSpace N i
  | 0 =>
    let U := EuclideanSpace ℝ (Fin N)
    (ContinuousLinearMap.snd ℝ U U).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ U U).toContinuousLinearMap
  | 1 =>
    let U := EuclideanSpace ℝ (Fin N)
    (WithLp.prodContinuousLinearEquiv 2 ℝ U U).symm.toContinuousLinearMap.comp
      (((L.comp (ContinuousLinearMap.fst ℝ U U)).prod (ContinuousLinearMap.snd ℝ U U)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ U U).toContinuousLinearMap)
  | 2 =>
    let U := EuclideanSpace ℝ (Fin N)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ U)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun d : Fin 3 ↦
          (gradOp d).comp (ContinuousLinearMap.fst ℝ U U)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ U U).toContinuousLinearMap)

theorem lsicOp_zero_apply {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    lsicOp L gradOp 0 w = w.ofLp.2 := (rfl)

theorem lsicOp_one_apply {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    lsicOp L gradOp 1 w = WithLp.toLp 2 (L w.ofLp.1, w.ofLp.2) := (rfl)

theorem lsicOp_two_apply {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    lsicOp L gradOp 2 w = WithLp.toLp 2 (fun d : Fin 3 ↦ gradOp d w.ofLp.1) := (rfl)

/-- For nonempty box bounds `l₁ ≤ l₂`, `lsicPrimalG N l₁ l₂` is proper. -/
theorem isProper_lsicPrimalG (N : ℕ) {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂) :
    TauCeti.IsProper (lsicPrimalG N l₁ l₂) := by
  let c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ l₁)
  refine TauCeti.isProper_iff.mpr ⟨fun w ↦ TauCeti.erealIndicator_ne_bot _ w,
    ⟨WithLp.toLp 2 (c, c), ?_⟩⟩
  have hmem : WithLp.toLp 2 (c, c) ∈ jointBoxSet N l₁ l₂ :=
    ⟨fun _ ↦ left_mem_Icc.mpr hl, fun _ ↦ left_mem_Icc.mpr hl⟩
  simp [lsicPrimalG_apply, TauCeti.erealIndicator_of_mem hmem]

/-- Every component of `lsicDualH N f α σG` is proper. -/
theorem isProper_lsicDualH (N : ℕ) (f : EuclideanSpace ℝ (Fin N)) (α σG : ℝ) (i : Fin 3) :
    TauCeti.IsProper (lsicDualH N f α σG i) := by
  fin_cases i
  · exact TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  · exact TauCeti.isProper_iff.mpr ⟨fun y ↦ discreteJointKL_ne_bot N y.ofLp.2 y.ofLp.1,
      ⟨0, by simp⟩⟩
  · exact TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- The primal box indicator `lsicPrimalG N l₁ l₂` has a convex real epigraph. -/
theorem convex_epigraph_lsicPrimalG (N : ℕ) (l₁ l₂ : ℝ) :
    Convex ℝ {p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ |
      lsicPrimalG N l₁ l₂ p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_jointBoxSet N l₁ l₂)

/-- For `α ≥ 0` and `σ_G > 0`, every component of `lsicDualH N f α σG` has a convex real
epigraph. -/
theorem convex_epigraph_lsicDualH (N : ℕ) (f : EuclideanSpace ℝ (Fin N)) {α σG : ℝ}
    (hα : 0 ≤ α) (hσG : 0 < σG) :
    ∀ i : Fin 3, Convex ℝ {p : lsicTargetSpace N i × ℝ | lsicDualH N f α σG i p.1 ≤ (p.2 : EReal)}
  | 0 => by
    rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, lsicDualH_zero_apply, EReal.coe_le_coe_iff, norm_sub_rev] at h₁ h₂
    have hc := (convexOn_sub_norm_sq_div f (by positivity : 0 < 2 * σG ^ 2)).2
      (mem_univ y₁) (mem_univ y₂) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, lsicDualH_zero_apply, EReal.coe_le_coe_iff, norm_sub_rev] at hc ⊢
    nlinarith
  | 1 => by
    rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
    simpa [mem_ofPred_eq] using convex_epigraph_discreteJointKL N
      (x := ((y₁.ofLp.2, y₁.ofLp.1), r₁)) h₁ (y := ((y₂.ofLp.2, y₂.ofLp.1), r₂)) h₂ ha hb hab
  | 2 => by
    rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb _
    simp only [mem_ofPred_eq, lsicDualH_two_apply, EReal.coe_le_coe_iff] at h₁ h₂
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, lsicDualH_two_apply, EReal.coe_le_coe_iff]
    have hsum : α * ∑ d : Fin 3, ∑ j : Fin N, |(a • y₁ + b • y₂) d j| ≤
        a * (α * ∑ d : Fin 3, ∑ j : Fin N, |y₁ d j|) +
          b * (α * ∑ d : Fin 3, ∑ j : Fin N, |y₂ d j|) := by
      rw [mul_left_comm a α, mul_left_comm b α, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hα
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change |a * y₁ d j + b * y₂ d j| ≤ a * |y₁ d j| + b * |y₂ d j|
      exact (abs_add_le _ _).trans (by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    nlinarith

/-- The `m = 3` composite primal objective `G(w) + ∑_{i=1}^3 H_i(L_i w)` coincides identically with
the box-constrained discrete light-sheet infimal-convolution objective `discreteLSICObjective`
(Equations (4.1)–(4.8)). -/
theorem compositePrimalObj_lsic_eq_discreteLSICObjective {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG l₁ l₂ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    compositePrimalObj (lsicPrimalG N l₁ l₂) (lsicDualH N f α σG) (lsicOp L gradOp) w =
      discreteLSICObjective L gradOp f α σG l₁ l₂ w := by
  rw [compositePrimalObj_apply, Fin.sum_univ_three, discreteLSICObjective_apply,
    lsicOp_zero_apply, lsicOp_one_apply, lsicOp_two_apply]
  simp only [lsicPrimalG_apply, lsicDualH_zero_apply, lsicDualH_one_apply, lsicDualH_two_apply,
    norm_sub_rev]
  change TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w +
      (((‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
        discreteJointKL N w.ofLp.2 (L w.ofLp.1) +
        ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j| : ℝ) : EReal)) =
    ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d w.ofLp.1 j| : ℝ) : EReal) +
      ((‖f - w.ofLp.2‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
      discreteJointKL N w.ofLp.2 (L w.ofLp.1) + TauCeti.erealIndicator (jointBoxSet N l₁ l₂) w
  ac_rfl

/-! ### Section 5.1: Comparison Reconstruction Objectives and Normalised Primal-Dual Gap -/

/-- Single-image pixelwise box constraint set `[l₁, l₂]^N` in `EuclideanSpace ℝ (Fin N)`. -/
def imageBoxSet (N : ℕ) (l₁ l₂ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {u | ∀ j : Fin N, u j ∈ Icc l₁ l₂}

theorem imageBoxSet_def (N : ℕ) (l₁ l₂ : ℝ) :
    imageBoxSet N l₁ l₂ = {u | ∀ j : Fin N, u j ∈ Icc l₁ l₂} := (rfl)

@[simp] theorem mem_imageBoxSet_iff {N : ℕ} {l₁ l₂ : ℝ} {u : EuclideanSpace ℝ (Fin N)} :
    u ∈ imageBoxSet N l₁ l₂ ↔ ∀ j : Fin N, u j ∈ Icc l₁ l₂ := Iff.rfl

theorem convex_imageBoxSet (N : ℕ) (l₁ l₂ : ℝ) : Convex ℝ (imageBoxSet N l₁ l₂) :=
  fun _ hu₁ _ hu₂ _ _ ha hb hab j ↦ convex_Icc l₁ l₂ (hu₁ j) (hu₂ j) ha hb hab

/-- Box-constrained discrete `L²`-TV reconstruction objective
`α ∑_{d=1}^3 ‖∇_d u‖₁ + ‖f - A u‖₂² / (2 σ_G²) + χ_{[0, B]^N}(u)` covering both `(PSF-L2)`
(``, with `A = H`) and `(LS-L2)` (``, with `A = L`). Note that
`\eqref{eq:psf l2}` and `\eqref{eq:ls l2}` write `χ_{[0, B]^{2N}}([u, v]^T)` by copy-paste even
though `v` does not appear in those `u`-only minimization problems. -/
noncomputable def discreteL2TVObjective {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG B : ℝ) (u : EuclideanSpace ℝ (Fin N)) : EReal :=
  ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d u j| : ℝ) : EReal) +
    ((‖f - A u‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
    TauCeti.erealIndicator (imageBoxSet N 0 B) u

theorem discreteL2TVObjective_def {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG B : ℝ) :
    discreteL2TVObjective A gradOp f α σG B = fun u ↦
      ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d u j| : ℝ) : EReal) +
        ((‖f - A u‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
        TauCeti.erealIndicator (imageBoxSet N 0 B) u := (rfl)

@[simp] theorem discreteL2TVObjective_apply {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG B : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    discreteL2TVObjective A gradOp f α σG B u =
      ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d u j| : ℝ) : EReal) +
        ((‖f - A u‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal) +
        TauCeti.erealIndicator (imageBoxSet N 0 B) u := (rfl)

/-- For `α ≥ 0` and `σ_G > 0`, `discreteL2TVObjective` has a convex real epigraph. -/
theorem convex_epigraph_discreteL2TVObjective {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) {α σG : ℝ} (hα : 0 ≤ α) (hσG : 0 < σG) (B : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin N) × ℝ |
      discreteL2TVObjective A gradOp f α σG B p.1 ≤ (p.2 : EReal)} := by
  let U := EuclideanSpace ℝ (Fin N)
  have htv := convexOn_discreteTV gradOp hα
  have hgauss : ConvexOn ℝ (univ : Set U) (fun u : U ↦ ‖f - A u‖ ^ 2 / (2 * σG ^ 2)) := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    have hc := (convexOn_sub_norm_sq_div f (by positivity : 0 < 2 * σG ^ 2)).2
      (mem_univ (A u₁)) (mem_univ (A u₂)) ha hb hab
    dsimp only at hc ⊢
    rwa [map_add, map_smul, map_smul]
  have hbox := TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_imageBoxSet N 0 B)
  let f₁ : U → EReal := fun u ↦ ((α * ∑ d : Fin 3, ∑ j : Fin N, |gradOp d u j| : ℝ) : EReal)
  let f₂ : U → EReal := fun u ↦ ((‖f - A u‖ ^ 2 / (2 * σG ^ 2) : ℝ) : EReal)
  let f₃ : U → EReal := TauCeti.erealIndicator (imageBoxSet N 0 B)
  have h12 := convex_epigraph_add (f := f₁) (g := f₂)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    (convex_epigraph_of_convexOn htv) (convex_epigraph_of_convexOn hgauss)
  exact convex_epigraph_add (f := fun u ↦ f₁ u + f₂ u) (g := f₃)
    (fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩)
    (fun u : U ↦ TauCeti.erealIndicator_ne_bot _ u) h12 hbox

/-- Detection-PSF infimal-convolution baseline objective `(PSF-IC)` (``),
specializing `discreteLSICObjective` to convolution operator `H` and box `[0, B]^{2N}`. -/
noncomputable def discretePSFICObjective {N : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG B : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) : EReal :=
  discreteLSICObjective H gradOp f α σG 0 B w

theorem discretePSFICObjective_def {N : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG B : ℝ) :
    discretePSFICObjective H gradOp f α σG B = discreteLSICObjective H gradOp f α σG 0 B := (rfl)

@[simp] theorem discretePSFICObjective_apply {N : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) (α σG B : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    discretePSFICObjective H gradOp f α σG B w =
      discreteLSICObjective H gradOp f α σG 0 B w := (rfl)

/-- For `α ≥ 0` and `σ_G > 0`, `discretePSFICObjective` has a convex real epigraph. -/
theorem convex_epigraph_discretePSFICObjective {N : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (gradOp : Fin 3 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N)) {α σG : ℝ} (hα : 0 ≤ α) (hσG : 0 < σG) (B : ℝ) :
    Convex ℝ {p : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ |
      discretePSFICObjective H gradOp f α σG B p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_discreteLSICObjective H gradOp f hα hσG 0 B

/-- Normalised primal-dual gap `gap / (N * max_{j=1,...,N} f_j)` used as the PDHG stopping
criterion in Section 5.1 (Equation (5.4)). -/
noncomputable def normalizedPrimalDualGap (N : ℕ) [NeZero N]
    (f : EuclideanSpace ℝ (Fin N)) (gap : ℝ) : ℝ :=
  gap / ((N : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ f j))

theorem normalizedPrimalDualGap_def (N : ℕ) [NeZero N] (f : EuclideanSpace ℝ (Fin N)) :
    normalizedPrimalDualGap N f = fun gap ↦
      gap / ((N : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ f j)) := (rfl)

@[simp] theorem normalizedPrimalDualGap_apply (N : ℕ) [NeZero N]
    (f : EuclideanSpace ℝ (Fin N)) (gap : ℝ) :
    normalizedPrimalDualGap N f gap =
      gap / ((N : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ f j)) := (rfl)

/-- When `gap ≥ 0` and the measured image `f` has at least one strictly positive pixel, the
normalised primal-dual gap is nonnegative. -/
theorem normalizedPrimalDualGap_nonneg (N : ℕ) [NeZero N] {f : EuclideanSpace ℝ (Fin N)}
    (hf : ∃ j : Fin N, 0 < f j) {gap : ℝ} (hgap : 0 ≤ gap) :
    0 ≤ normalizedPrimalDualGap N f gap := by
  rcases hf with ⟨j, hj⟩
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ f k) :=
    lt_of_lt_of_le hj (Finset.le_sup' (fun k : Fin N ↦ f k) (Finset.mem_univ j))
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact div_nonneg hgap (mul_pos hN hsup).le

/-- When the measured image `f` has at least one strictly positive pixel, the normalised
primal-dual gap vanishes if and only if the unnormalised primal-dual gap vanishes. -/
theorem normalizedPrimalDualGap_eq_zero_iff (N : ℕ) [NeZero N] {f : EuclideanSpace ℝ (Fin N)}
    (hf : ∃ j : Fin N, 0 < f j) (gap : ℝ) :
    normalizedPrimalDualGap N f gap = 0 ↔ gap = 0 := by
  rcases hf with ⟨j, hj⟩
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ f k) :=
    lt_of_lt_of_le hj (Finset.le_sup' (fun k : Fin N ↦ f k) (Finset.mem_univ j))
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [normalizedPrimalDualGap_apply, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (mul_pos hN hsup).ne', Or.inl⟩

end Papers.arxiv_2108_03642
