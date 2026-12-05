module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Finite `ℓ^p` Duality and Contractively Complemented Subspaces

This module establishes the finite-dimensional `ℓ^p` background required for the characterization
of projective $L_p$-spaces in Section 3 of Helemskii and Oikhberg
(*Free and projective generalized multinormed spaces*, arXiv:2109.01786v1):

1. **Continuous dual of finite `PiLp` spaces**: for every `[RCLike 𝕜]`, finite index type `ι`,
   and Hölder conjugate exponents `1 ≤ p, q ≤ ∞`, the coordinate pairing
   `(g, x) ↦ ∑ i, g i * x i` induces a linear isometric equivalence
   `piLpStrongDualEquiv : PiLp q (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))`.
2. **One-dimensional `PiLp` spaces**: any `1`-dimensional normed space over `𝕜` is linearly
   isometrically equivalent to `PiLp p (fun _ : Fin 1 ↦ 𝕜)`.
3. **Contractive projections on finite `ℓ^p` spaces (finite-dimensional Tzafriri–Ando theorem)**:
   for every `[RCLike 𝕜]`, `1 ≤ p ≤ ∞`, and subspace `Z ≤ PiLp p (fun _ : Fin m ↦ 𝕜)` admitting
   a contractive linear retraction `P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z` (`‖P‖ ≤ 1`),
   `Z ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin (Module.finrank 𝕜 Z) ↦ 𝕜)`.

## Main declarations

- `Papers.arxiv_2109_01786.piLpStrongDualEquiv`: isometric identification of the strong dual
  of `PiLp p (fun _ : ι ↦ 𝕜)` with `PiLp q (fun _ : ι ↦ 𝕜)`.
- `Papers.arxiv_2109_01786.nonempty_linearIsometryEquiv_piLp_of_finrank_eq_one`: isometric
  equivalence of a `1`-dimensional normed space with `PiLp p (fun _ : Fin 1 ↦ 𝕜)`.
- `Papers.arxiv_2109_01786.piLp_subspace_equiv_piLp_of_contractive_proj`: any contractively
  complemented subspace `Z ≤ PiLp p (fun _ : Fin m ↦ 𝕜)` is linearly isometrically equivalent to
  `PiLp p (fun _ : Fin (Module.finrank 𝕜 Z) ↦ 𝕜)`.
- `Papers.arxiv_2109_01786.piLp_range_equiv_piLp_of_contractive_idem`: convenience corollary
  for contractive idempotents on `PiLp p (fun _ : Fin m ↦ 𝕜)`.

## Source correspondence

- Section 3 (supporting the equivalence between well-composed `L_p^0(X)`-spaces and
  $\ell_1$-sums of $\mathrm{MIN}(\ell_q^n)$ in `\label{l:well composed}`):
  `piLpStrongDualEquiv`, `piLp_subspace_equiv_piLp_of_contractive_proj`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

open Module
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2109_01786

section Helpers

private lemma holder_sub_one_mul {a b : ℝ} (hab : a.HolderConjugate b) :
    (a - 1) * b = a := by
  have h := hab.inv_add_inv_eq_one
  have ha : a ≠ 0 := hab.ne_zero
  have hb : b ≠ 0 := hab.symm.ne_zero
  field_simp at h ⊢; linarith

private lemma holder_one_add_div {a b : ℝ} (hab : a.HolderConjugate b) :
    1 + b / a = b := by
  have ha : a ≠ 0 := hab.ne_zero
  have h := holder_sub_one_mul hab.symm
  field_simp; linarith

private lemma piLp_norm_rpow {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞}
    (hp : 0 < p.toReal) (x : PiLp p fun _ : ι ↦ 𝕜) :
    ‖x‖ ^ p.toReal = ∑ i : ι, ‖x i‖ ^ p.toReal := by
  rw [PiLp.norm_eq_sum hp, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma piLp_sum_single_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) (x : PiLp p fun _ : ι ↦ 𝕜) :
    x = ∑ i : ι, x i • PiLp.single p i (1 : 𝕜) := by
  ext j; simp [Pi.single_apply]

private lemma norm_inv_norm_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {v : E} (hv : v ≠ 0) :
    ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1 := by
  simp only [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (norm_pos_iff.2 hv))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)

end Helpers

section FinitePiLpDual

private lemma sum_norm_mul_le_piLp_norm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (g : PiLp q (fun _ : ι ↦ 𝕜)) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    ∑ i : ι, ‖g i‖ * ‖x i‖ ≤ ‖g‖ * ‖x‖ := by
  by_cases hp1 : p = 1
  · subst hp1
    obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    calc ∑ i : ι, ‖g i‖ * ‖x i‖
        ≤ ∑ i : ι, ‖g‖ * ‖x i‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le g i) (norm_nonneg _)
      _ = ‖g‖ * ‖x‖ := by rw [← Finset.mul_sum, PiLp.norm_eq_of_L1]
  by_cases hpinf : p = ∞
  · subst hpinf
    obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    calc ∑ i : ι, ‖g i‖ * ‖x i‖
        ≤ ∑ i : ι, ‖g i‖ * ‖x‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
      _ = ‖g‖ * ‖x‖ := by rw [← Finset.sum_mul, PiLp.norm_eq_of_L1]
  have hqinf : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hpinf
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hqinf
  have hqp_real : q.toReal.HolderConjugate p.toReal :=
    (ENNReal.HolderConjugate.toReal_of_ne_top hpinf hqinf).symm
  calc ∑ i : ι, ‖g i‖ * ‖x i‖
      ≤ (∑ i : ι, ‖g i‖ ^ q.toReal) ^ (1 / q.toReal) *
          (∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hqp_real
          (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    _ = ‖g‖ * ‖x‖ := by rw [PiLp.norm_eq_sum hq_pos, PiLp.norm_eq_sum hp_pos]

private def piLpPairingElem (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (g : PiLp q (fun _ : ι ↦ 𝕜)) :
    StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i : ι, g i * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
    ‖g‖ fun x ↦ (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ (norm_mul (g i) (x i)).le).trans
        (sum_norm_mul_le_piLp_norm g x)

private lemma piLpPairingElem_norm_le (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (g : PiLp q (fun _ : ι ↦ 𝕜)) :
    ‖piLpPairingElem 𝕜 ι p q g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

private def piLpPairingCLM (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    PiLp q (fun _ : ι ↦ 𝕜) →L[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) :=
  LinearMap.mkContinuous
    { toFun := piLpPairingElem 𝕜 ι p q
      map_add' := fun g h ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [piLpPairingElem, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ ContinuousLinearMap.ext fun x ↦ by
        simp only [piLpPairingElem, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply,
          PiLp.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
    1 fun g ↦ by rw [one_mul]; exact piLpPairingElem_norm_le 𝕜 ι p q g

private lemma piLpPairingCLM_apply (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (g : PiLp q (fun _ : ι ↦ 𝕜)) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    piLpPairingCLM 𝕜 ι p q g x = ∑ i : ι, g i * x i :=
  rfl

private def piLpPairingLI (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    PiLp q (fun _ : ι ↦ 𝕜) →ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) where
  toLinearMap := (piLpPairingCLM 𝕜 ι p q).toLinearMap
  norm_map' g := by
    refine le_antisymm ((piLpPairingCLM 𝕜 ι p q).le_opNorm g |>.trans (by
      have h1 : ‖piLpPairingCLM 𝕜 ι p q‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg g)).trans_eq (one_mul _))) ?_
    by_cases hg0 : g = 0
    · simp [hg0]
    have hne : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h
      exact hg0 (PiLp.ext fun i ↦ (IsEmpty.false i).elim)
    classical
    by_cases hq1 : q = 1
    · subst hq1
      obtain rfl : p = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one p 1).2 rfl
      let c : ι → 𝕜 := fun i ↦ Classical.choose (RCLike.exists_norm_eq_mul_self (g i))
      have hc_norm : ∀ i, ‖c i‖ = 1 := fun i ↦
        (Classical.choose_spec (RCLike.exists_norm_eq_mul_self (g i))).1
      have hc_mul : ∀ i, (‖g i‖ : 𝕜) = c i * g i := fun i ↦
        (Classical.choose_spec (RCLike.exists_norm_eq_mul_self (g i))).2
      let x : PiLp ∞ (fun _ : ι ↦ 𝕜) := WithLp.toLp ∞ c
      have hx_norm : ‖x‖ ≤ 1 := by
        rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]; exact fun i ↦ (hc_norm i).le
      have hpair : piLpPairingCLM 𝕜 ι ∞ 1 g x = ((‖g‖ : ℝ) : 𝕜) := by
        rw [piLpPairingCLM_apply, PiLp.norm_eq_of_L1, RCLike.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply, mul_comm, ← hc_mul i]
      calc ‖g‖ = ‖((‖g‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_of_nonneg (norm_nonneg g)]
        _ = ‖piLpPairingCLM 𝕜 ι ∞ 1 g x‖ := by rw [hpair]
        _ ≤ ‖piLpPairingCLM 𝕜 ι ∞ 1 g‖ * ‖x‖ := (piLpPairingCLM 𝕜 ι ∞ 1 g).le_opNorm x
        _ ≤ ‖piLpPairingCLM 𝕜 ι ∞ 1 g‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = ‖piLpPairingCLM 𝕜 ι ∞ 1 g‖ := mul_one _
    by_cases hqinf : q = ∞
    · subst hqinf
      obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ ‖g i‖)
      have hg_eq : ‖g‖ = ‖g i₀‖ := by
        rw [PiLp.norm_eq_ciSup]
        exact le_antisymm (ciSup_le fun i ↦ (Finset.le_sup' (fun j : ι ↦ ‖g j‖)
          (Finset.mem_univ i)).trans_eq hi₀)
          (le_ciSup (Finite.bddAbove_range (fun i : ι ↦ ‖g i‖)) i₀)
      let x : PiLp 1 (fun _ : ι ↦ 𝕜) := PiLp.single 1 i₀ (1 : 𝕜)
      have hpair : piLpPairingCLM 𝕜 ι 1 ∞ g x = g i₀ := by
        rw [piLpPairingCLM_apply, Finset.sum_eq_single i₀]
        · simp [x]
        · intro j _ hj; simp [x, hj]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      calc ‖g‖ = ‖g i₀‖ := hg_eq
        _ = ‖piLpPairingCLM 𝕜 ι 1 ∞ g x‖ := by rw [hpair]
        _ ≤ ‖piLpPairingCLM 𝕜 ι 1 ∞ g‖ * ‖x‖ := (piLpPairingCLM 𝕜 ι 1 ∞ g).le_opNorm x
        _ = ‖piLpPairingCLM 𝕜 ι 1 ∞ g‖ := by simp [x]
    have hpinf : p ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2 hq1
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hpinf
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hqinf
    have hqp_real : q.toReal.HolderConjugate p.toReal :=
      (ENNReal.HolderConjugate.toReal_of_ne_top hpinf hqinf).symm
    let x : PiLp p (fun _ : ι ↦ 𝕜) := WithLp.toLp p fun i ↦
      ((‖g i‖ ^ (q.toReal - 2) : ℝ) : 𝕜) * star (g i)
    have hx_coord : ∀ i : ι, ‖x i‖ ^ p.toReal = ‖g i‖ ^ q.toReal := fun i ↦ by
      change ‖((‖g i‖ ^ (q.toReal - 2) : ℝ) : 𝕜) * star (g i)‖ ^ p.toReal = ‖g i‖ ^ q.toReal
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        RCLike.star_def, RCLike.norm_conj]
      by_cases hgi : g i = 0
      · simp [hgi, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']
      · have hpos : 0 < ‖g i‖ := norm_pos_iff.2 hgi
        rw [show q.toReal - 2 = (q.toReal - 1) - 1 by ring, Real.rpow_sub hpos, Real.rpow_one,
          div_mul_cancel₀ _ hpos.ne', ← Real.rpow_mul hpos.le, holder_sub_one_mul hqp_real]
    have hgnorm_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
    have hx_norm : ‖x‖ = ‖g‖ ^ (q.toReal / p.toReal) := by
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]
      simp_rw [hx_coord, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1; field_simp [hq_pos.ne']
    have hpair : piLpPairingCLM 𝕜 ι p q g x = ((‖g‖ ^ q.toReal : ℝ) : 𝕜) := by
      rw [piLpPairingCLM_apply]
      have hsum_eq : ∑ i : ι, g i * x i = ∑ i : ι, ((‖g i‖ ^ q.toReal : ℝ) : 𝕜) :=
        Finset.sum_congr rfl fun i _ ↦ by
          change g i * (((‖g i‖ ^ (q.toReal - 2) : ℝ) : 𝕜) * star (g i)) = _
          by_cases hgi : g i = 0
          · simp [hgi, Real.zero_rpow hq_pos.ne']
          · have hpos : 0 < ‖g i‖ := norm_pos_iff.2 hgi
            calc g i * (((‖g i‖ ^ (q.toReal - 2) : ℝ) : 𝕜) * star (g i))
                = ((‖g i‖ ^ (q.toReal - 2) : ℝ) : 𝕜) * (g i * star (g i)) := by ring
              _ = ((‖g i‖ ^ (q.toReal - 2) * ‖g i‖ ^ 2 : ℝ) : 𝕜) := by
                  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_mul]
              _ = ((‖g i‖ ^ q.toReal : ℝ) : 𝕜) := by
                  congr 1; rw [← Real.rpow_two ‖g i‖, ← Real.rpow_add hpos]; simp
      rw [hsum_eq, ← RCLike.ofReal_sum, ← piLp_norm_rpow hq_pos]
    have hpow_le : ‖g‖ ^ q.toReal ≤
        ‖piLpPairingCLM 𝕜 ι p q g‖ * ‖g‖ ^ (q.toReal / p.toReal) := by
      calc ‖g‖ ^ q.toReal
          = ‖((‖g‖ ^ q.toReal : ℝ) : 𝕜)‖ :=
            (RCLike.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg g) _)).symm
        _ = ‖piLpPairingCLM 𝕜 ι p q g x‖ := by rw [hpair]
        _ ≤ ‖piLpPairingCLM 𝕜 ι p q g‖ * ‖x‖ := (piLpPairingCLM 𝕜 ι p q g).le_opNorm x
        _ = ‖piLpPairingCLM 𝕜 ι p q g‖ * ‖g‖ ^ (q.toReal / p.toReal) := by rw [hx_norm]
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hgnorm_pos (q.toReal / p.toReal))
    calc ‖g‖ * ‖g‖ ^ (q.toReal / p.toReal)
        = ‖g‖ ^ (1 : ℝ) * ‖g‖ ^ (q.toReal / p.toReal) := by rw [Real.rpow_one]
      _ = ‖g‖ ^ (1 + q.toReal / p.toReal) := (Real.rpow_add hgnorm_pos 1 _).symm
      _ = ‖g‖ ^ q.toReal := by rw [holder_one_add_div hqp_real.symm]
      _ ≤ ‖piLpPairingCLM 𝕜 ι p q g‖ * ‖g‖ ^ (q.toReal / p.toReal) := hpow_le

private lemma piLpPairingLI_surjective (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Function.Surjective (piLpPairingLI 𝕜 ι p q) := by
  classical
  intro φ
  refine ⟨WithLp.toLp q fun i ↦ φ (PiLp.single p i (1 : 𝕜)), ContinuousLinearMap.ext fun x ↦ ?_⟩
  conv_rhs => rw [piLp_sum_single_eq p x]
  simp only [piLpPairingLI, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    piLpPairingCLM_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Isometric equivalence between `PiLp q (fun _ : ι ↦ 𝕜)` and
`StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))` via `(g, x) ↦ ∑ i, g i * x i`, for all `1 ≤ p, q ≤ ∞`
with `p.HolderConjugate q`. -/
def piLpStrongDualEquiv (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    PiLp q (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) :=
  LinearIsometryEquiv.ofSurjective (piLpPairingLI 𝕜 ι p q) (piLpPairingLI_surjective 𝕜 ι p q)

@[simp]
theorem piLpStrongDualEquiv_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (g : PiLp q (fun _ : ι ↦ 𝕜)) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    piLpStrongDualEquiv 𝕜 ι p q g x = ∑ i : ι, g i * x i := by
  unfold piLpStrongDualEquiv piLpPairingLI; rfl

@[simp]
theorem piLpStrongDualEquiv_symm_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (φ : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) (i : ι) :
    (piLpStrongDualEquiv 𝕜 ι p q).symm φ i = φ (PiLp.single p i (1 : 𝕜)) := by
  have h1 : piLpStrongDualEquiv 𝕜 ι p q ((piLpStrongDualEquiv 𝕜 ι p q).symm φ)
      (PiLp.single p i (1 : 𝕜)) = φ (PiLp.single p i (1 : 𝕜)) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [piLpStrongDualEquiv_apply, Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro j _ hj; simp [hj]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

theorem sum_piLpStrongDualEquiv_symm_mul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (φ : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    ∑ i : ι, (piLpStrongDualEquiv 𝕜 ι p q).symm φ i * x i = φ x := by
  rw [← piLpStrongDualEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end FinitePiLpDual

section LowDimAndDual

private lemma finrank_piLp (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] (p : ℝ≥0∞) :
    Module.finrank 𝕜 (PiLp p fun _ : ι ↦ 𝕜) = Fintype.card ι := by
  rw [(WithLp.linearEquiv p 𝕜 (ι → 𝕜)).finrank_eq, Module.finrank_fintype_fun_eq_card]

private theorem nonempty_piLp_of_finrank_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hdim : Module.finrank 𝕜 E = 0) :
    Nonempty (E ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin 0 ↦ 𝕜)) := by
  have hE : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let e : E ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin 0 ↦ 𝕜) :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_add' := fun _ _ ↦ Subsingleton.elim _ _, map_smul' := fun _ _ ↦ Subsingleton.elim _ _,
      norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
  exact ⟨e⟩

/-- Every `1`-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) is linearly isometrically equivalent
to `PiLp p (fun _ : Fin 1 ↦ 𝕜)` for every `1 ≤ p ≤ ∞`. -/
theorem nonempty_linearIsometryEquiv_piLp_of_finrank_eq_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hdim : Module.finrank 𝕜 E = 1) :
    Nonempty (E ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin 1 ↦ 𝕜)) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e₀ : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have he₀_norm : ‖e₀‖ = 1 := norm_inv_norm_smul hv
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [he₀_norm]; exact one_ne_zero)
  let φ : PiLp p (fun _ : Fin 1 ↦ 𝕜) →ₗᵢ[𝕜] E :=
    { toFun := fun u ↦ u 0 • e₀
      map_add' := fun u w ↦ by simp [PiLp.add_apply, add_smul]
      map_smul' := fun c u ↦ by simp [PiLp.smul_apply, smul_smul]
      norm_map' := fun u ↦ by
        change ‖u 0 • e₀‖ = ‖u‖
        rw [norm_smul, he₀_norm, mul_one, PiLp.norm_apply_eq_norm u 0] }
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim he₀_ne x
    exact ⟨WithLp.toLp p (fun _ ↦ c), rfl⟩
  exact ⟨(LinearIsometryEquiv.ofSurjective φ hsurj).symm⟩

private def strongDualEquivOfLinearIsometryEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 F where
  toFun φ := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.toLinearIsometry.toContinuousLinearMap
  left_inv φ := ContinuousLinearMap.ext fun x ↦ by simp
  right_inv ψ := ContinuousLinearMap.ext fun y ↦ by simp
  map_add' φ₁ φ₂ := ContinuousLinearMap.ext fun y ↦ by simp
  map_smul' c φ := ContinuousLinearMap.ext fun y ↦ by simp
  norm_map' φ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ by
      simpa [e.symm.norm_map y] using φ.le_opNorm (e.symm y))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [e.norm_map x] using
        (φ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x))

private def finiteDimDoubleDualEquiv (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

private theorem piLp_subspace_equiv_piLp_of_dual {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq_proj : ∀ (W : Submodule 𝕜 (PiLp q fun _ : Fin m ↦ 𝕜))
      (Q : PiLp q (fun _ : Fin m ↦ 𝕜) →L[𝕜] W),
      ‖Q‖ ≤ 1 → (∀ y : W, Q y = y) →
      Nonempty (W ≃ₗᵢ[𝕜] PiLp q (fun _ : Fin (Module.finrank 𝕜 W) ↦ 𝕜)))
    (Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜))
    (P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z) (hP_norm : ‖P‖ ≤ 1)
    (hP_proj : ∀ y : Z, P y = y) :
    Nonempty (Z ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin (Module.finrank 𝕜 Z) ↦ 𝕜)) := by
  let J : Z →L[𝕜] PiLp p (fun _ : Fin m ↦ 𝕜) := Z.subtypeL
  let E_dual := piLpStrongDualEquiv 𝕜 (Fin m) p q
  let J_star : PiLp q (fun _ : Fin m ↦ 𝕜) →L[𝕜] StrongDual 𝕜 Z :=
    (ContinuousLinearMap.precomp 𝕜 J).comp E_dual.toLinearIsometry.toContinuousLinearMap
  let P_star_clm : StrongDual 𝕜 Z →L[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜) :=
    E_dual.symm.toLinearIsometry.toContinuousLinearMap.comp (ContinuousLinearMap.precomp 𝕜 P)
  have hJP : J_star.comp P_star_clm = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Z) := by
    ext φ y; simp [J_star, P_star_clm, J, hP_proj y]
  have hJ_star_norm : ‖J_star‖ ≤ 1 := by
    calc ‖J_star‖ ≤ ‖(ContinuousLinearMap.precomp 𝕜 J :
          StrongDual 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜) →L[𝕜] StrongDual 𝕜 Z)‖ *
          ‖E_dual.toLinearIsometry.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖J‖ * 1 := by
          rw [ContinuousLinearMap.norm_precomp]
          exact mul_le_mul_of_nonneg_left
            E_dual.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
      _ ≤ 1 := (mul_one _).trans_le Z.norm_subtypeL_le
  have hP_star_norm : ‖P_star_clm‖ ≤ 1 := by
    calc ‖P_star_clm‖ ≤ ‖E_dual.symm.toLinearIsometry.toContinuousLinearMap‖ *
          ‖(ContinuousLinearMap.precomp 𝕜 P :
            StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖P‖ := by
          rw [ContinuousLinearMap.norm_precomp]
          exact mul_le_mul_of_nonneg_right
            E_dual.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
      _ ≤ 1 := (one_mul _).trans_le hP_norm
  let P_star : StrongDual 𝕜 Z →ₗᵢ[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜) :=
    { toLinearMap := P_star_clm.toLinearMap
      norm_map' := fun φ ↦ le_antisymm
        ((P_star_clm.le_opNorm φ).trans
          ((mul_le_mul_of_nonneg_right hP_star_norm (norm_nonneg φ)).trans_eq (one_mul _)))
        (by
          have h1 : φ = J_star (P_star_clm φ) := DFunLike.congr_fun hJP.symm φ
          calc ‖φ‖ = ‖J_star (P_star_clm φ)‖ := by rw [← h1]
            _ ≤ ‖J_star‖ * ‖P_star_clm φ‖ := J_star.le_opNorm _
            _ ≤ ‖P_star_clm φ‖ := (mul_le_mul_of_nonneg_right hJ_star_norm
                (norm_nonneg _)).trans_eq (one_mul _)) }
  let W : Submodule 𝕜 (PiLp q fun _ : Fin m ↦ 𝕜) := LinearMap.range P_star.toLinearMap
  let eW : StrongDual 𝕜 Z ≃ₗᵢ[𝕜] W := P_star.equivRange
  let Q_W : PiLp q (fun _ : Fin m ↦ 𝕜) →L[𝕜] W :=
    eW.toLinearIsometry.toContinuousLinearMap.comp J_star
  have hQ_norm : ‖Q_W‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul eW.toLinearIsometry.norm_toContinuousLinearMap_le hJ_star_norm
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hQ_proj : ∀ y : W, Q_W y = y := by
    rintro ⟨_, φ, rfl⟩
    change eW (J_star (P_star_clm φ)) = eW φ
    rw [show J_star (P_star_clm φ) = φ from DFunLike.congr_fun hJP φ]
  obtain ⟨e_q⟩ := hq_proj W Q_W hQ_norm hQ_proj
  let d : ℕ := Module.finrank 𝕜 W
  let e_dual : StrongDual 𝕜 Z ≃ₗᵢ[𝕜] PiLp q (fun _ : Fin d ↦ 𝕜) := eW.trans e_q
  have hd : d = Module.finrank 𝕜 Z :=
    eW.symm.toLinearEquiv.finrank_eq.trans ContinuousLinearMap.dual_finrank_eq
  let e_double : Z ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin d ↦ 𝕜) :=
    (finiteDimDoubleDualEquiv 𝕜 Z).trans ((strongDualEquivOfLinearIsometryEquiv e_dual).trans
      (piLpStrongDualEquiv 𝕜 (Fin d) q p).symm)
  exact ⟨e_double.trans (LinearIsometryEquiv.piLpCongrLeft p 𝕜 𝕜 (finCongr hd))⟩

end LowDimAndDual

section TopCase

private theorem piLp_subspace_equiv_piLp_top {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (Z : Submodule 𝕜 (PiLp ∞ fun _ : Fin m ↦ 𝕜))
    (P : PiLp ∞ (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z) (hP_norm : ‖P‖ ≤ 1)
    (hP_proj : ∀ y : Z, P y = y) :
    Nonempty (Z ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin (Module.finrank 𝕜 Z) ↦ 𝕜)) := by
  by_cases h0 : Module.finrank 𝕜 Z = 0
  · rw [h0]; exact nonempty_piLp_of_finrank_zero ∞ h0
  classical
  let IsNorming : Finset (Fin m) → Prop := fun S ↦
    ∀ z : Z, ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ =
      ‖WithLp.toLp ∞ (fun i : S ↦ (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) i.1)‖
  let F : Finset (Finset (Fin m)) := Finset.univ.powerset.filter IsNorming
  have hF_univ : (Finset.univ : Finset (Fin m)) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun z ↦ ?_⟩
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.iSup_congr fun _ ↦ rfl
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image F Finset.card ⟨Finset.univ, hF_univ⟩
  have hS : IsNorming S := (Finset.mem_filter.mp hS_mem).2
  let Φ : Z →ₗᵢ[𝕜] PiLp ∞ (fun _ : S ↦ 𝕜) :=
    { toLinearMap :=
        { toFun := fun z ↦ WithLp.toLp ∞ fun i : S ↦ (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) i.1
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun z ↦ (hS z).symm }
  let M : Submodule 𝕜 (PiLp ∞ fun _ : S ↦ 𝕜) := LinearMap.range Φ.toLinearMap
  let eΦ : Z ≃ₗᵢ[𝕜] M := Φ.equivRange
  let T₀ : M →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜) :=
    Z.subtypeL.comp eΦ.symm.toLinearIsometry.toContinuousLinearMap
  have hT₀_norm : ‖T₀‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul Z.norm_subtypeL_le eΦ.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨T, hT_ext, hT_norm⟩ := M.exists_extension_piLp_top T₀
  have hT_le : ‖T‖ ≤ 1 := hT_norm.le.trans hT₀_norm
  have hTZ : ∀ z : Z, T (Φ z) = (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) := fun z ↦ by
    have h1 := hT_ext (eΦ z)
    change T (Φ z) = (eΦ.symm (eΦ z) : PiLp ∞ fun _ : Fin m ↦ 𝕜) at h1
    rwa [eΦ.symm_apply_apply] at h1
  let Q : PiLp ∞ (fun _ : S ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : S ↦ 𝕜) :=
    Φ.toContinuousLinearMap.comp (P.comp T)
  have hQ_norm : ‖Q‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul Φ.norm_toContinuousLinearMap_le (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _) zero_le_one).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul hP_norm hT_le (norm_nonneg T) zero_le_one)
        zero_le_one).trans_eq (by norm_num)
  have hQ_fix : ∀ z : Z, Q (Φ z) = Φ z := fun z ↦ by
    change Φ (P (T (Φ z))) = Φ z; rw [hTZ z, hP_proj z]
  have hQ_id : Q = ContinuousLinearMap.id 𝕜 (PiLp ∞ fun _ : S ↦ 𝕜) := by
    ext u i
    let a : S → 𝕜 := fun k ↦ Q (PiLp.single ∞ k (1 : 𝕜)) i
    have hQu : ∀ v : PiLp ∞ (fun _ : S ↦ 𝕜), Q v i = ∑ k : S, a k * v k := fun v ↦ by
      conv_lhs => rw [piLp_sum_single_eq ∞ v, map_sum]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    have ha_sum : ∑ k : S, ‖a k‖ ≤ 1 := by
      let c : S → 𝕜 := fun k ↦ Classical.choose (RCLike.exists_norm_eq_mul_self (a k))
      have hc_norm : ∀ k, ‖c k‖ = 1 := fun k ↦
        (Classical.choose_spec (RCLike.exists_norm_eq_mul_self (a k))).1
      have hc_mul : ∀ k, (‖a k‖ : 𝕜) = c k * a k := fun k ↦
        (Classical.choose_spec (RCLike.exists_norm_eq_mul_self (a k))).2
      let v : PiLp ∞ (fun _ : S ↦ 𝕜) := WithLp.toLp ∞ c
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]; exact fun k ↦ (hc_norm k).le
      have hv_val : Q v i = ((∑ k : S, ‖a k‖ : ℝ) : 𝕜) := by
        rw [hQu v, RCLike.ofReal_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.toLp_apply, mul_comm, ← hc_mul k]
      calc ∑ k : S, ‖a k‖
          ≤ ‖((∑ k : S, ‖a k‖ : ℝ) : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ = ‖Q v i‖ := by rw [hv_val]
        _ ≤ ‖Q v‖ := PiLp.norm_apply_le (Q v) i
        _ ≤ ‖Q‖ * ‖v‖ := Q.le_opNorm v
        _ ≤ 1 * 1 := mul_le_mul hQ_norm hv_norm (norm_nonneg v) zero_le_one
        _ = 1 := one_mul 1
    have hS_not : ¬ IsNorming (S.erase i.1) := fun h_er ↦ by
      have h_le := hS_min (S.erase i.1) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h_er⟩)
      have h_lt : (S.erase i.1).card < S.card := Finset.card_erase_lt_of_mem i.2
      omega
    dsimp only [IsNorming] at hS_not; push Not at hS_not
    obtain ⟨z, hz_ne⟩ := hS_not
    let z_er : PiLp ∞ (fun _ : ↥(S.erase i.1) ↦ 𝕜) :=
      WithLp.toLp ∞ fun j ↦ (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) j.1
    have hzr_le : ‖z_er‖ ≤ ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ := by
      rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun j ↦ PiLp.norm_apply_le _ j.1
    have hzr_lt : ‖z_er‖ < ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ := lt_of_le_of_ne hzr_le hz_ne.symm
    have hz_pos : 0 < ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ :=
      lt_of_le_of_lt (norm_nonneg _) hzr_lt
    have h_att : ∃ j₀ : S, ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ =
        ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜) j₀.1‖ := by
      have : Nonempty S := ⟨i⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : S ↦ ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜) j.1‖)
      refine ⟨j₀, ?_⟩
      rw [hS z, PiLp.norm_eq_ciSup]
      exact le_antisymm (ciSup_le fun j ↦ (Finset.le_sup' (fun k : S ↦
        ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜) k.1‖) (Finset.mem_univ j)).trans_eq hj₀)
        (le_ciSup (Finite.bddAbove_range (fun k : S ↦
          ‖(WithLp.toLp ∞ fun j : S ↦ (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) j.1) k‖)) j₀)
    obtain ⟨j₀, hj₀⟩ := h_att
    have hj₀_eq : j₀ = i := by
      by_contra hne
      have h1 : ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ ≤ ‖z_er‖ := by
        rw [hj₀]
        exact PiLp.norm_apply_le z_er ⟨j₀.1, Finset.mem_erase.mpr
          ⟨fun h ↦ hne (Subtype.ext h), j₀.2⟩⟩
      linarith
    have hzi_ne : (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) i.1 ≠ 0 := fun hzero ↦ by
      rw [hj₀_eq, hzero, norm_zero] at hj₀; linarith
    let x : Z := ((z : PiLp ∞ fun _ : Fin m ↦ 𝕜) i.1)⁻¹ • z
    have hx_i : Φ x i = 1 := inv_mul_cancel₀ hzi_ne
    have hx_norm : ‖Φ x‖ = 1 := by
      rw [Φ.norm_map]
      change ‖((z : PiLp ∞ fun _ : Fin m ↦ 𝕜) i.1)⁻¹ • (z : PiLp ∞ fun _ : Fin m ↦ 𝕜)‖ = 1
      rw [norm_smul, norm_inv, ← hj₀_eq, ← hj₀, inv_mul_cancel₀ hz_pos.ne']
    have hx_lt : ∀ k : S, k ≠ i → ‖Φ x k‖ < 1 := fun k hk ↦ by
      have hk_le : ‖(z : PiLp ∞ fun _ : Fin m ↦ 𝕜) k.1‖ ≤ ‖z_er‖ :=
        PiLp.norm_apply_le z_er ⟨k.1, Finset.mem_erase.mpr ⟨fun h ↦ hk (Subtype.ext h), k.2⟩⟩
      change ‖((z : PiLp ∞ fun _ : Fin m ↦ 𝕜) i.1)⁻¹ *
        (z : PiLp ∞ fun _ : Fin m ↦ 𝕜) k.1‖ < 1
      rw [norm_mul, norm_inv, ← hj₀_eq, ← hj₀, inv_mul_lt_iff₀ hz_pos, mul_one]
      exact hk_le.trans_lt hzr_lt
    have h_eq1 : (1 : 𝕜) = ∑ k : S, a k * Φ x k := by
      calc (1 : 𝕜) = Φ x i := hx_i.symm
        _ = Q (Φ x) i := by rw [hQ_fix x]
        _ = ∑ k : S, a k * Φ x k := hQu (Φ x)
    have h_le_one : ∀ k : S, ‖Φ x k‖ ≤ 1 := fun k ↦
      (PiLp.norm_apply_le (Φ x) k).trans_eq hx_norm
    have h_sum_zero : ∑ k : S, ‖a k‖ * (1 - ‖Φ x k‖) = 0 := by
      have h1 : (1 : ℝ) ≤ ∑ k : S, ‖a k‖ * ‖Φ x k‖ := by
        calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
          _ = ‖∑ k : S, a k * Φ x k‖ := by rw [h_eq1]
          _ ≤ ∑ k : S, ‖a k * Φ x k‖ := norm_sum_le _ _
          _ = ∑ k : S, ‖a k‖ * ‖Φ x k‖ := by simp only [norm_mul]
      have h_nonneg : 0 ≤ ∑ k : S, ‖a k‖ * (1 - ‖Φ x k‖) := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (h_le_one k))
      have h_le0 : ∑ k : S, ‖a k‖ * (1 - ‖Φ x k‖) ≤ 0 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith
      exact le_antisymm h_le0 h_nonneg
    have ha_zero : ∀ k : S, k ≠ i → a k = 0 := fun k hk ↦ by
      have hk_term : ‖a k‖ * (1 - ‖Φ x k‖) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (norm_nonneg _)
          (sub_nonneg.mpr (h_le_one j)))).mp h_sum_zero k (Finset.mem_univ k)
      have hpos : 0 < 1 - ‖Φ x k‖ := sub_pos.mpr (hx_lt k hk)
      exact norm_eq_zero.mp ((mul_eq_zero.mp hk_term).resolve_right hpos.ne')
    have ha_one : a i = 1 := by
      rw [Finset.sum_eq_single i] at h_eq1
      · rw [hx_i, mul_one] at h_eq1; exact h_eq1.symm
      · intro k _ hk; rw [ha_zero k hk, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    rw [hQu u, Finset.sum_eq_single i]
    · simp [ha_one]
    · intro k _ hk; rw [ha_zero k hk, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hΦ_surj : Function.Surjective Φ := fun u ↦ ⟨P (T u), DFunLike.congr_fun hQ_id u⟩
  let e₁ : Z ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : S ↦ 𝕜) := LinearIsometryEquiv.ofSurjective Φ hΦ_surj
  have hcard : Fintype.card S = Module.finrank 𝕜 Z := by
    rw [← finrank_piLp 𝕜 S ∞]; exact e₁.symm.toLinearEquiv.finrank_eq
  exact ⟨e₁.trans (LinearIsometryEquiv.piLpCongrLeft ∞ 𝕜 𝕜 (Fintype.equivFinOfCardEq hcard))⟩

end TopCase

section GtTwoCase

private def extremalCoord {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (z : 𝕜) : 𝕜 :=
  ((‖z‖ ^ r : ℝ) : 𝕜) * star z

private lemma extremalCoord_zero {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    extremalCoord r (0 : 𝕜) = 0 := by
  simp [extremalCoord]

private lemma mul_extremalCoord {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : r + 2 ≠ 0) (z : 𝕜) :
    z * extremalCoord r z = ((‖z‖ ^ (r + 2) : ℝ) : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow hr]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  calc z * (((‖z‖ ^ r : ℝ) : 𝕜) * star z)
      = ((‖z‖ ^ r : ℝ) : 𝕜) * (z * star z) := by ring
    _ = ((‖z‖ ^ r * ‖z‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
    _ = ((‖z‖ ^ (r + 2) : ℝ) : 𝕜) := by
        congr 1; rw [← Real.rpow_two ‖z‖, ← Real.rpow_add hpos]

private lemma norm_extremalCoord {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : r + 1 ≠ 0) (z : 𝕜) :
    ‖extremalCoord r z‖ = ‖z‖ ^ (r + 1) := by
  by_cases hz : z = 0
  · simp [hz, extremalCoord_zero, Real.zero_rpow hr]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [extremalCoord, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), RCLike.star_def, RCLike.norm_conj]
  rw [Real.rpow_add hpos, Real.rpow_one]

private lemma extremalCoord_smul {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (c z : 𝕜) :
    extremalCoord r (c * z) = (((‖c‖ ^ r : ℝ) : 𝕜) * star c) * extremalCoord r z := by
  simp only [extremalCoord, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg z),
    RCLike.ofReal_mul, star_mul]
  ring

private lemma extremalCoord_invol {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q) (z : 𝕜) :
    extremalCoord (q - 2) (extremalCoord (p - 2) z) = z := by
  by_cases hz : z = 0
  · simp [hz, extremalCoord_zero]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hexp : (p - 1) * (q - 2) + (p - 2) = 0 := by
    have := holder_sub_one_mul hpq; linarith
  have hsn : ‖((‖z‖ ^ (p - 2) : ℝ) : 𝕜) * star z‖ = ‖z‖ ^ (p - 1) := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      RCLike.star_def, RCLike.norm_conj, show p - 1 = (p - 2) + 1 by ring,
      Real.rpow_add hpos, Real.rpow_one]
  have hsr : star ((‖z‖ ^ (p - 2) : ℝ) : 𝕜) = ((‖z‖ ^ (p - 2) : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_ofReal]
  simp only [extremalCoord, star_mul, star_star]
  rw [hsn, hsr, ← Real.rpow_mul hpos.le]
  calc ((‖z‖ ^ ((p - 1) * (q - 2)) : ℝ) : 𝕜) * (z * ((‖z‖ ^ (p - 2) : ℝ) : 𝕜))
      = ((‖z‖ ^ ((p - 1) * (q - 2)) * ‖z‖ ^ (p - 2) : ℝ) : 𝕜) * z := by
        rw [RCLike.ofReal_mul]; ring
    _ = ((‖z‖ ^ ((p - 1) * (q - 2) + (p - 2)) : ℝ) : 𝕜) * z := by rw [← Real.rpow_add hpos]
    _ = z := by rw [hexp, Real.rpow_zero, RCLike.ofReal_one, one_mul]

private lemma norm_extremal_eq_one_and_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    [p.HolderConjugate q] {x : PiLp p fun _ : ι ↦ 𝕜} (hx : ‖x‖ = 1) :
    ‖WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (x k))‖ = 1 ∧
      ∑ k : ι, WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (x k)) k * x k = 1 := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
  have hpq_real := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  refine ⟨?_, ?_⟩
  · rw [PiLp.norm_eq_sum hq_pos]
    have hsum : ∑ k : ι, ‖WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (x k)) k‖ ^
        q.toReal = 1 := by
      have hcoord : ∀ k : ι,
          ‖WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (x k)) k‖ ^ q.toReal =
            ‖x k‖ ^ p.toReal := fun k ↦ by
        change ‖extremalCoord (p.toReal - 2) (x k)‖ ^ q.toReal = ‖x k‖ ^ p.toReal
        rw [norm_extremalCoord (by linarith [hpq_real.lt]), ← Real.rpow_mul (norm_nonneg _),
          show (p.toReal - 2 + 1) * q.toReal = (p.toReal - 1) * q.toReal by ring,
          holder_sub_one_mul hpq_real]
      simp_rw [hcoord, ← piLp_norm_rpow hp_pos, hx, Real.one_rpow]
    rw [hsum, Real.one_rpow]
  · have hcoord : ∀ k : ι, WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (x k)) k * x k =
        ((‖x k‖ ^ p.toReal : ℝ) : 𝕜) := fun k ↦ by
      change extremalCoord (p.toReal - 2) (x k) * x k = _
      rw [mul_comm, mul_extremalCoord (by linarith [hpq_real.lt])]
      simp
    simp_rw [hcoord, ← RCLike.ofReal_sum, ← piLp_norm_rpow hp_pos, hx, Real.one_rpow,
      RCLike.ofReal_one]

private lemma toLp_extremalCoord_eq_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) {r : ℝ} {x : PiLp p fun _ : ι ↦ 𝕜} (hx : x ≠ 0) :
    WithLp.toLp q (fun k ↦ extremalCoord r (x k)) =
      ((‖x‖ ^ (r + 1) : ℝ) : 𝕜) •
        WithLp.toLp q (fun k ↦ extremalCoord r ((((‖x‖⁻¹ : ℝ) : 𝕜) • x) k)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  ext k
  have hx_eq : x k = ((‖x‖ : ℝ) : 𝕜) * (((‖x‖⁻¹ : ℝ) : 𝕜) • x) k := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hxpos.ne', RCLike.ofReal_one, one_mul]
  rw [PiLp.toLp_apply, hx_eq, extremalCoord_smul, RCLike.norm_of_nonneg hxpos.le,
    RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, PiLp.smul_apply, smul_eq_mul]
  have hexp : ‖x‖ ^ r * ‖x‖ = ‖x‖ ^ (r + 1) := by
    rw [Real.rpow_add hxpos, Real.rpow_one]
  rw [hexp]; rfl

private lemma eq_extremalCoord_of_sum_mul_eq_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ q)]
    [p.HolderConjugate q] {x : PiLp p (fun _ : ι ↦ 𝕜)} {w : PiLp q (fun _ : ι ↦ 𝕜)}
    (hx : ‖x‖ = 1) (hw : ‖w‖ ≤ 1) (hsum : ∑ i : ι, w i * x i = 1) :
    ∀ i : ι, w i = extremalCoord (p.toReal - 2) (x i) := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
  have hpq_real := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hqp_real := hpq_real.symm
  have hx_sum : ∑ i : ι, ‖x i‖ ^ p.toReal = 1 := by
    rw [← piLp_norm_rpow hp_pos, hx, Real.one_rpow]
  have hw_sum : ∑ i : ι, ‖w i‖ ^ q.toReal ≤ 1 := by
    rw [← piLp_norm_rpow hq_pos]; exact Real.rpow_le_one (norm_nonneg w) hw hq_pos.le
  have hterm_nonneg : ∀ i : ι, 0 ≤ ‖w i‖ ^ q.toReal / q.toReal +
      ‖x i‖ ^ p.toReal / p.toReal - RCLike.re (w i * x i) := fun i ↦ by
    have h1 : RCLike.re (w i * x i) ≤ ‖w i‖ * ‖x i‖ :=
      (RCLike.re_le_norm (w i * x i)).trans_eq (norm_mul (w i) (x i))
    have h2 := Real.young_inequality_of_nonneg (norm_nonneg (w i)) (norm_nonneg (x i)) hqp_real
    linarith
  have hdiff_zero : ∑ i : ι, (‖w i‖ ^ q.toReal / q.toReal +
      ‖x i‖ ^ p.toReal / p.toReal - RCLike.re (w i * x i)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    have hre : ∑ i : ι, RCLike.re (w i * x i) = 1 := by
      rw [← map_sum RCLike.re, hsum, RCLike.one_re]
    have hle_sum : (∑ i : ι, ‖w i‖ ^ q.toReal) / q.toReal +
        (∑ i : ι, ‖x i‖ ^ p.toReal) / p.toReal ≤ 1 / q.toReal + 1 / p.toReal := by
      gcongr; exact hx_sum.le
    have hinv := hqp_real.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hinv; linarith
  intro i
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp
    hdiff_zero i (Finset.mem_univ i)
  have h1 : RCLike.re (w i * x i) ≤ ‖w i‖ * ‖x i‖ :=
    (RCLike.re_le_norm (w i * x i)).trans_eq (norm_mul (w i) (x i))
  have h2 := Real.young_inequality_of_nonneg (norm_nonneg (w i)) (norm_nonneg (x i)) hqp_real
  have h_re_eq : RCLike.re (w i * x i) = ‖w i‖ * ‖x i‖ := by linarith
  have h_pow_eq : ‖w i‖ ^ q.toReal = ‖x i‖ ^ p.toReal :=
    (Real.young_inequality_eq_iff_of_nonneg (norm_nonneg _) (norm_nonneg _) hqp_real).mp
      (by linarith)
  by_cases hxi : x i = 0
  · have hwq : ‖w i‖ ^ q.toReal = 0 := by rw [h_pow_eq, hxi, norm_zero, Real.zero_rpow hp_pos.ne']
    have hwnorm : ‖w i‖ = 0 := by
      have h := congrArg (fun t : ℝ ↦ t ^ (1 / q.toReal)) hwq
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        Real.zero_rpow (one_div_pos.mpr hq_pos).ne'] at h
    rw [norm_eq_zero.mp hwnorm, hxi, extremalCoord_zero]
  · have hx_pos : 0 < ‖x i‖ := norm_pos_iff.2 hxi
    have hwnorm : ‖w i‖ = ‖x i‖ ^ (p.toReal - 1) := by
      have h := congrArg (fun t : ℝ ↦ t ^ (1 / q.toReal)) h_pow_eq
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hx_pos.le] at h
      rw [h]; congr 1
      have hinv := holder_sub_one_mul hpq_real
      have hq0 : q.toReal ≠ 0 := hq_pos.ne'
      field_simp at hinv ⊢; linarith
    have hmul_real : w i * x i = ((‖w i‖ * ‖x i‖ : ℝ) : 𝕜) := by
      have h := RCLike.norm_le_re_iff_eq_norm.mp (by rw [h_re_eq, norm_mul])
      rwa [norm_mul] at h
    have hstar : w i * ((‖x i‖ ^ 2 : ℝ) : 𝕜) =
        extremalCoord (p.toReal - 2) (x i) * ((‖x i‖ ^ 2 : ℝ) : 𝕜) := by
      calc w i * ((‖x i‖ ^ 2 : ℝ) : 𝕜)
          = w i * (x i * star (x i)) := by
            rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
        _ = (w i * x i) * star (x i) := by ring
        _ = ((‖x i‖ ^ (p.toReal - 1) * ‖x i‖ : ℝ) : 𝕜) * star (x i) := by
            rw [hmul_real, hwnorm]
        _ = ((‖x i‖ ^ p.toReal : ℝ) : 𝕜) * star (x i) := by
            congr 2
            conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring, Real.rpow_add hx_pos,
              Real.rpow_one]
        _ = ((‖x i‖ ^ (p.toReal - 2) * ‖x i‖ ^ 2 : ℝ) : 𝕜) * star (x i) := by
            congr 2; rw [← Real.rpow_two ‖x i‖, ← Real.rpow_add hx_pos]; simp
        _ = (((‖x i‖ ^ (p.toReal - 2) : ℝ) : 𝕜) * star (x i)) * ((‖x i‖ ^ 2 : ℝ) : 𝕜) := by
            rw [RCLike.ofReal_mul]; ring
    exact mul_right_cancel₀ (RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 hx_pos.ne')) hstar

private lemma hasDerivAt_extremalCoord {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) (u v : 𝕜) :
    HasDerivAt (fun t : ℝ ↦ extremalCoord r (u + (t : 𝕜) * v))
      (if u = 0 then (0 : 𝕜) else
        ((r * ‖u‖ ^ (r - 2) * RCLike.re (u * star v) : ℝ) : 𝕜) * star u +
          ((‖u‖ ^ r : ℝ) : 𝕜) * star v)
      0 := by
  by_cases hu : u = 0
  · subst hu; simp only [ite_true]
    refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hnorm_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ‖slope (fun s : ℝ ↦ extremalCoord r (0 + (s : 𝕜) * v)) 0 t‖ =
          |t| ^ r * ‖v‖ ^ (r + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [slope, vsub_eq_sub, sub_zero, zero_add, RCLike.ofReal_zero, zero_mul,
        extremalCoord_zero]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, norm_extremalCoord (by linarith),
        norm_mul, RCLike.norm_ofReal, Real.mul_rpow (abs_nonneg t) (norm_nonneg v),
        show r + 1 = 1 + r by ring, Real.rpow_add (abs_pos.mpr ht0), Real.rpow_one,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]
    have h_lim : Filter.Tendsto (fun t : ℝ ↦ |t| ^ r * ‖v‖ ^ (r + 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ |t| ^ r * ‖v‖ ^ (r + 1) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr hr.le).mul continuous_const
      simpa [Real.zero_rpow hr.ne'] using (hcont.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact h_lim.congr' (by filter_upwards [hnorm_eq] with t ht; simpa using ht.symm)
  · simp only [hu, ite_false]
    let g : ℝ → ℝ := fun t ↦ ‖u‖ ^ 2 + 2 * RCLike.re (u * star v) * t + ‖v‖ ^ 2 * t ^ 2
    have hg_eq : ∀ t : ℝ, ‖u + (t : 𝕜) * v‖ ^ 2 = g t := fun t ↦ by
      rw [← RCLike.normSq_eq_def', RCLike.normSq_add, RCLike.normSq_eq_def',
        RCLike.normSq_eq_def', norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
      have hstar : star ((t : 𝕜) * v) = (t : 𝕜) * star v := by
        rw [star_mul, RCLike.star_def, RCLike.conj_ofReal, mul_comm]
      have hre : RCLike.re (u * star ((t : 𝕜) * v)) = t * RCLike.re (u * star v) := by
        rw [hstar, show u * ((t : 𝕜) * star v) = (t : 𝕜) * (u * star v) by ring,
          RCLike.re_ofReal_mul]
      simp only [g, RCLike.star_def] at hre ⊢; rw [hre]; ring
    have hnorm_eq : ∀ t : ℝ, ‖u + (t : 𝕜) * v‖ ^ r = (g t) ^ (r / 2) := fun t ↦ by
      have hsqrt : ‖u + (t : 𝕜) * v‖ = (g t) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hg_eq t, Real.sqrt_eq_rpow]
      rw [hsqrt, ← Real.rpow_mul (by rw [← hg_eq t]; positivity)]; congr 1; ring
    have hg0_pos : 0 < g 0 := by rw [← hg_eq 0]; simpa using sq_pos_of_pos (norm_pos_iff.2 hu)
    have hg_deriv : HasDerivAt g (2 * RCLike.re (u * star v)) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (‖u‖ ^ 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * RCLike.re (u * star v)))).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2))
      convert h1 using 1
      · rfl
      · simp
    have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ ‖u + (t : 𝕜) * v‖ ^ r)
        (r * ‖u‖ ^ (r - 2) * RCLike.re (u * star v)) 0 := by
      simp_rw [hnorm_eq]
      convert hg_deriv.rpow_const (p := r / 2) (Or.inl hg0_pos.ne') using 1
      have hg0_val : g 0 = ‖u‖ ^ 2 := by simp [g]
      rw [hg0_val, ← Real.rpow_two ‖u‖, ← Real.rpow_mul (norm_nonneg u),
        show (2 : ℝ) * (r / 2 - 1) = r - 2 by ring]; ring
    have hofReal_deriv : HasDerivAt (fun t : ℝ ↦ ((‖u + (t : 𝕜) * v‖ ^ r : ℝ) : 𝕜))
        ((r * ‖u‖ ^ (r - 2) * RCLike.re (u * star v) : ℝ) : 𝕜) 0 :=
      (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt 0 hrpow_deriv
    have hstar_deriv : HasDerivAt (fun t : ℝ ↦ star (u + (t : 𝕜) * v)) (star v) 0 := by
      have h_eq : (fun t : ℝ ↦ star (u + (t : 𝕜) * v)) =
          fun t : ℝ ↦ star u + (t : 𝕜) * star v := by
        ext t; rw [star_add, star_mul, RCLike.star_def, RCLike.conj_ofReal, mul_comm]
      rw [h_eq]
      have hid : HasDerivAt (fun t : ℝ ↦ (t : 𝕜)) 1 0 := by
        simpa using (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
      convert (hasDerivAt_const (0 : ℝ) (star u)).fun_add (hid.mul_const (star v)) using 1
      simp
    have hprod := hofReal_deriv.fun_mul hstar_deriv
    rw [hasDerivAt_iff_isLittleO]
    convert hasDerivAt_iff_isLittleO.mp hprod using 1
    ext t; simp [extremalCoord]

private lemma extremalCoord_deriv_comb {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) (u v : 𝕜) :
    (if u = 0 then (0 : 𝕜) else
      ((r * ‖u‖ ^ (r - 2) * RCLike.re (u * star v) : ℝ) : 𝕜) * star u +
        ((‖u‖ ^ r : ℝ) : 𝕜) * star v) +
      (RCLike.I : 𝕜) * (if u = 0 then (0 : 𝕜) else
        ((r * ‖u‖ ^ (r - 2) * RCLike.re (u * star ((RCLike.I : 𝕜) * v)) : ℝ) : 𝕜) * star u +
          ((‖u‖ ^ r : ℝ) : 𝕜) * star ((RCLike.I : 𝕜) * v)) =
      ((r : 𝕜) + 1 - (RCLike.I : 𝕜) * RCLike.I) * ((‖u‖ ^ r : ℝ) : 𝕜) * star v := by
  by_cases hu : u = 0
  · simp [hu, Real.zero_rpow hr.ne']
  simp only [hu, ite_false]
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hstar_I : star ((RCLike.I : 𝕜) * v) = -(RCLike.I : 𝕜) * star v := by
    rw [star_mul, RCLike.star_def, RCLike.conj_I, mul_comm]
  have hre_I : RCLike.re (u * star ((RCLike.I : 𝕜) * v)) = RCLike.im (u * star v) := by
    rw [hstar_I, show u * (-(RCLike.I : 𝕜) * star v) = -((RCLike.I : 𝕜) * (u * star v)) by ring,
      map_neg, RCLike.I_mul_re, neg_neg]
  have hcomb : ((RCLike.re (u * star v) : ℝ) : 𝕜) +
      (RCLike.I : 𝕜) * ((RCLike.re (u * star ((RCLike.I : 𝕜) * v)) : ℝ) : 𝕜) = u * star v := by
    rw [hre_I, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  have hnorm_r : ((‖u‖ ^ (r - 2) : ℝ) : 𝕜) * ((‖u‖ ^ 2 : ℝ) : 𝕜) = ((‖u‖ ^ r : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul, ← Real.rpow_two ‖u‖, ← Real.rpow_add hpos]; simp
  have h1 : (((r * ‖u‖ ^ (r - 2) * RCLike.re (u * star v) : ℝ) : 𝕜) * star u) +
      (RCLike.I : 𝕜) * (((r * ‖u‖ ^ (r - 2) *
        RCLike.re (u * star ((RCLike.I : 𝕜) * v)) : ℝ) : 𝕜) * star u) =
      (r : 𝕜) * ((‖u‖ ^ r : ℝ) : 𝕜) * star v := by
    simp_rw [RCLike.ofReal_mul]
    calc ((r : 𝕜) * ((‖u‖ ^ (r - 2) : ℝ) : 𝕜) * ((RCLike.re (u * star v) : ℝ) : 𝕜)) * star u +
          (RCLike.I : 𝕜) * (((r : 𝕜) * ((‖u‖ ^ (r - 2) : ℝ) : 𝕜) *
            ((RCLike.re (u * star ((RCLike.I : 𝕜) * v)) : ℝ) : 𝕜)) * star u)
        = (r : 𝕜) * ((‖u‖ ^ (r - 2) : ℝ) : 𝕜) *
            (((RCLike.re (u * star v) : ℝ) : 𝕜) +
              (RCLike.I : 𝕜) * ((RCLike.re (u * star ((RCLike.I : 𝕜) * v)) : ℝ) : 𝕜)) *
            star u := by ring
      _ = (r : 𝕜) * ((‖u‖ ^ (r - 2) : ℝ) : 𝕜) * (u * star u) * star v := by
          rw [hcomb]; ring
      _ = (r : 𝕜) * (((‖u‖ ^ (r - 2) : ℝ) : 𝕜) * ((‖u‖ ^ 2 : ℝ) : 𝕜)) * star v := by
          rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]; ring
      _ = (r : 𝕜) * ((‖u‖ ^ r : ℝ) : 𝕜) * star v := by rw [hnorm_r]
  have h2 : ((‖u‖ ^ r : ℝ) : 𝕜) * star v +
      (RCLike.I : 𝕜) * (((‖u‖ ^ r : ℝ) : 𝕜) * star ((RCLike.I : 𝕜) * v)) =
      (1 - (RCLike.I : 𝕜) * RCLike.I) * ((‖u‖ ^ r : ℝ) : 𝕜) * star v := by
    rw [hstar_I]; ring
  calc _ = ((((r * ‖u‖ ^ (r - 2) * RCLike.re (u * star v) : ℝ) : 𝕜) * star u) +
          (RCLike.I : 𝕜) * (((r * ‖u‖ ^ (r - 2) *
            RCLike.re (u * star ((RCLike.I : 𝕜) * v)) : ℝ) : 𝕜) * star u)) +
        (((‖u‖ ^ r : ℝ) : 𝕜) * star v +
          (RCLike.I : 𝕜) * (((‖u‖ ^ r : ℝ) : 𝕜) * star ((RCLike.I : 𝕜) * v))) := by ring
    _ = ((r : 𝕜) + 1 - (RCLike.I : 𝕜) * RCLike.I) * ((‖u‖ ^ r : ℝ) : 𝕜) * star v := by
        rw [h1, h2]; ring

private def dualFixedSubmodule {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {p q : ℝ≥0∞}
    (Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜))
    (P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z) :
    Submodule 𝕜 (PiLp q fun _ : Fin m ↦ 𝕜) where
  carrier := {w | ∀ u : PiLp p (fun _ : Fin m ↦ 𝕜),
    ∑ k : Fin m, w k * (P u : PiLp p fun _ : Fin m ↦ 𝕜) k = ∑ k : Fin m, w k * u k}
  add_mem' hw₁ hw₂ u := by
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, hw₁ u, hw₂ u]
  zero_mem' u := by simp
  smul_mem' c w hw u := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw u]

private lemma extremal_mem_dualFixedSubmodule {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q]
    {Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜)}
    {P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z} (hP_norm : ‖P‖ ≤ 1)
    (hP_proj : ∀ y : Z, P y = y)
    {x : PiLp p (fun _ : Fin m ↦ 𝕜)} (hx_mem : x ∈ Z) (hx_ne : x ≠ 0) :
    WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (x k)) ∈ dualFixedSubmodule Z P := by
  let x₀ : PiLp p (fun _ : Fin m ↦ 𝕜) := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hx₀_mem : x₀ ∈ Z := Z.smul_mem _ hx_mem
  have hx₀_norm : ‖x₀‖ = 1 := norm_inv_norm_smul hx_ne
  let w₀ : PiLp q (fun _ : Fin m ↦ 𝕜) :=
    WithLp.toLp q fun k ↦ extremalCoord (p.toReal - 2) (x₀ k)
  obtain ⟨hw₀_norm, h_pair⟩ := norm_extremal_eq_one_and_sum (q := q) hp hp_top hx₀_norm
  let φ₀ := piLpStrongDualEquiv 𝕜 (Fin m) p q w₀
  let φ : StrongDual 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜) := φ₀.comp (Z.subtypeL.comp P)
  have hφ_norm : ‖φ‖ ≤ 1 := by
    calc ‖φ‖ ≤ ‖φ₀‖ * ‖Z.subtypeL.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖Z.subtypeL‖ * ‖P‖) := by
          gcongr
          · rw [(piLpStrongDualEquiv 𝕜 (Fin m) p q).norm_map]; exact hw₀_norm.le
          · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul Z.norm_subtypeL_le hP_norm (norm_nonneg P) zero_le_one) zero_le_one
      _ = 1 := by norm_num
  let w₁ := (piLpStrongDualEquiv 𝕜 (Fin m) p q).symm φ
  have hw₁_norm : ‖w₁‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hw₁_sum : ∑ k : Fin m, w₁ k * x₀ k = 1 := by
    rw [sum_piLpStrongDualEquiv_symm_mul]
    change φ₀ (P x₀ : PiLp p fun _ : Fin m ↦ 𝕜) = 1
    rw [show P x₀ = ⟨x₀, hx₀_mem⟩ from hP_proj ⟨x₀, hx₀_mem⟩]; exact h_pair
  have hw₁_eq : w₁ = w₀ := PiLp.ext fun k ↦
    eq_extremalCoord_of_sum_mul_eq_one hp hp_top hx₀_norm hw₁_norm hw₁_sum k
  have hw₀_mem : w₀ ∈ dualFixedSubmodule Z P := fun u ↦ by
    have h1 : piLpStrongDualEquiv 𝕜 (Fin m) p q w₁ u =
        φ₀ (P u : PiLp p fun _ : Fin m ↦ 𝕜) := by
      rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    rw [hw₁_eq, piLpStrongDualEquiv_apply] at h1; exact h1.symm
  rw [toLp_extremalCoord_eq_smul q hx_ne]
  exact (dualFixedSubmodule Z P).smul_mem _ hw₀_mem

private lemma extremal_symm_mem_submodule {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {p q : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q]
    {Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜)}
    {P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z} (hP_norm : ‖P‖ ≤ 1)
    {w : PiLp q (fun _ : Fin m ↦ 𝕜)} (hw_mem : w ∈ dualFixedSubmodule Z P) (hw_ne : w ≠ 0) :
    WithLp.toLp p (fun k ↦ extremalCoord (q.toReal - 2) (w k)) ∈ Z := by
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  let w₀ : PiLp q (fun _ : Fin m ↦ 𝕜) := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have hw₀_mem : w₀ ∈ dualFixedSubmodule Z P := (dualFixedSubmodule Z P).smul_mem _ hw_mem
  have hw₀_norm : ‖w₀‖ = 1 := norm_inv_norm_smul hw_ne
  let y₀ : PiLp p (fun _ : Fin m ↦ 𝕜) :=
    WithLp.toLp p fun k ↦ extremalCoord (q.toReal - 2) (w₀ k)
  obtain ⟨hy₀_norm, h_pair⟩ := norm_extremal_eq_one_and_sum (q := p) hq hq_top hw₀_norm
  let Py₀ : PiLp p (fun _ : Fin m ↦ 𝕜) := (P y₀ : PiLp p fun _ : Fin m ↦ 𝕜)
  have hPy₀_norm : ‖Py₀‖ ≤ 1 :=
    (P.le_opNorm y₀).trans ((mul_le_mul hP_norm hy₀_norm.le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  have hPy₀_sum : ∑ k : Fin m, Py₀ k * w₀ k = 1 := by
    calc ∑ k : Fin m, Py₀ k * w₀ k
        = ∑ k : Fin m, w₀ k * Py₀ k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ∑ k : Fin m, w₀ k * y₀ k := hw₀_mem y₀
      _ = 1 := by rw [← h_pair]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hy₀_eq : Py₀ = y₀ := PiLp.ext fun k ↦
    eq_extremalCoord_of_sum_mul_eq_one hq hq_top hw₀_norm hPy₀_norm hPy₀_sum k
  have hy₀_mem : y₀ ∈ Z := by rw [← hy₀_eq]; exact (P y₀).2
  rw [toLp_extremalCoord_eq_smul p hw_ne]
  exact Z.smul_mem _ hy₀_mem

private lemma exists_min_support_proportional {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {p q : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q]
    {Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜)}
    {P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z} (hP_norm : ‖P‖ ≤ 1)
    (hP_proj : ∀ y : Z, P y = y) (hZ_ne : Z ≠ ⊥) :
    ∃ (a : PiLp p fun _ : Fin m ↦ 𝕜), a ∈ Z ∧ ‖a‖ = 1 ∧
      ∀ b ∈ Z, ∃ c : 𝕜, ∀ k : Fin m, a k ≠ 0 → b k = c * a k := by
  classical
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp1.ne'
  have hpq_real := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hqp_real := hpq_real.symm
  have hp_gt_two : 2 < p.toReal := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [← h2]; exact (ENNReal.toReal_lt_toReal (by simp) hp_top).mpr hp
  have hr_pos : 0 < p.toReal - 2 := sub_pos.mpr hp_gt_two
  let supp : (PiLp p fun _ : Fin m ↦ 𝕜) → Finset (Fin m) := fun x ↦
    Finset.univ.filter fun k ↦ x k ≠ 0
  have h_exists_card : ∃ n : ℕ, ∃ x : PiLp p (fun _ : Fin m ↦ 𝕜),
      x ∈ Z ∧ x ≠ 0 ∧ (supp x).card = n := by
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ_ne
    exact ⟨(supp x).card, x, hx_mem, hx_ne, rfl⟩
  obtain ⟨a₀, ha₀_mem, ha₀_ne, ha₀_card⟩ := Nat.find_spec h_exists_card
  have ha₀_min : ∀ x : PiLp p (fun _ : Fin m ↦ 𝕜),
      x ∈ Z → x ≠ 0 → (supp a₀).card ≤ (supp x).card := fun x hx hne ↦ by
    rw [ha₀_card]; exact Nat.find_min' h_exists_card ⟨x, hx, hne, rfl⟩
  have ha₀_norm_pos : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀_ne
  let a : PiLp p (fun _ : Fin m ↦ 𝕜) := ((‖a₀‖⁻¹ : ℝ) : 𝕜) • a₀
  have ha_mem : a ∈ Z := Z.smul_mem _ ha₀_mem
  have ha_norm : ‖a‖ = 1 := norm_inv_norm_smul ha₀_ne
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha_norm]; exact one_ne_zero)
  have ha_supp : supp a = supp a₀ := by
    ext k
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, a, PiLp.smul_apply,
      smul_eq_mul, ne_eq, mul_eq_zero, RCLike.ofReal_eq_zero, inv_eq_zero,
      ha₀_norm_pos.ne', false_or]
  have ha_min : ∀ x : PiLp p (fun _ : Fin m ↦ 𝕜),
      x ∈ Z → x ≠ 0 → (supp a).card ≤ (supp x).card := fun x hx hne ↦ by
    rw [ha_supp]; exact ha₀_min x hx hne
  refine ⟨a, ha_mem, ha_norm, fun b hb_mem ↦ ?_⟩
  let D : (PiLp p fun _ : Fin m ↦ 𝕜) → PiLp q (fun _ : Fin m ↦ 𝕜) := fun v ↦
    WithLp.toLp q fun k ↦ if a k = 0 then (0 : 𝕜) else
      (((p.toReal - 2) * ‖a k‖ ^ (p.toReal - 4) * RCLike.re (a k * star (v k)) : ℝ) : 𝕜) *
        star (a k) + ((‖a k‖ ^ (p.toReal - 2) : ℝ) : 𝕜) * star (v k)
  have hD_mem : ∀ v ∈ Z, D v ∈ dualFixedSubmodule Z P := fun v hv_mem ↦ by
    let γ : ℝ → PiLp q (fun _ : Fin m ↦ 𝕜) := fun t ↦
      WithLp.toLp q fun k ↦ extremalCoord (p.toReal - 2) (a k + (t : 𝕜) * v k)
    have hγ_eq : ∀ t : ℝ, γ t =
        WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) ((a + (t : 𝕜) • v) k)) :=
      fun _ ↦ rfl
    have hγ0 : γ 0 = WithLp.toLp q (fun k ↦ extremalCoord (p.toReal - 2) (a k)) := by
      ext k; simp [γ]
    have hγ_ev : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ dualFixedSubmodule Z P := by
      have hcont : Continuous fun t : ℝ ↦ a + ((t : ℝ) : 𝕜) • v := by fun_prop
      have hne_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), a + ((t : ℝ) : 𝕜) • v ≠ 0 :=
        hcont.continuousAt.eventually_ne (by simpa using ha_ne)
      filter_upwards [hne_ev] with t ht
      rw [hγ_eq t]
      exact extremal_mem_dualFixedSubmodule hp1 hp_top hP_norm hP_proj
        (Z.add_mem ha_mem (Z.smul_mem _ hv_mem)) ht
    have hγ_deriv : HasDerivAt γ (D v) 0 := by
      let e : Fin m → PiLp q (fun _ : Fin m ↦ 𝕜) := fun k ↦ PiLp.single q k (1 : 𝕜)
      let L : Fin m → 𝕜 →L[ℝ] PiLp q (fun _ : Fin m ↦ 𝕜) := fun k ↦
        (ContinuousLinearMap.toSpanSingleton 𝕜 (e k)).restrictScalars ℝ
      have h_term : ∀ k ∈ Finset.univ, HasDerivAt (fun t : ℝ ↦
          extremalCoord (p.toReal - 2) (a k + (t : 𝕜) * v k) • e k)
          (D v k • e k) 0 := fun k _ ↦ by
        have hk := (L k).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_extremalCoord hr_pos (a k) (v k))
        rw [show p.toReal - 2 - 2 = p.toReal - 4 by ring] at hk
        exact hk
      have h_sum := HasDerivAt.fun_sum h_term
      convert h_sum using 1
      · funext t; exact piLp_sum_single_eq q (γ t)
      · exact piLp_sum_single_eq q (D v)
    have hclosed : IsClosed (dualFixedSubmodule (q := q) Z P : Set (PiLp q fun _ : Fin m ↦ 𝕜)) :=
      (dualFixedSubmodule (q := q) Z P).isClosed_of_finiteDimensional
    have hslope_mem : ∀ᶠ t : ℝ in 𝓝[≠] 0, slope γ 0 t ∈ dualFixedSubmodule Z P := by
      filter_upwards [nhdsWithin_le_nhds hγ_ev] with t ht
      rw [slope, vsub_eq_sub, sub_zero, RCLike.real_smul_eq_coe_smul (K := 𝕜), hγ0]
      exact (dualFixedSubmodule Z P).smul_mem _
        ((dualFixedSubmodule Z P).sub_mem ht
          (extremal_mem_dualFixedSubmodule hp1 hp_top hP_norm hP_proj ha_mem ha_ne))
    exact hclosed.mem_of_tendsto hγ_deriv.tendsto_slope hslope_mem
  have hDb := hD_mem b hb_mem
  have hDIb := hD_mem ((RCLike.I : 𝕜) • b) (Z.smul_mem _ hb_mem)
  let c₀ : 𝕜 := ((p.toReal - 2 : ℝ) : 𝕜) + 1 - (RCLike.I : 𝕜) * RCLike.I
  have hc₀_ne : c₀ ≠ 0 := by
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
    · have : c₀ = ((p.toReal - 1 : ℝ) : 𝕜) := by
        simp only [c₀, hI, mul_zero, sub_zero]; push_cast; ring
      rw [this]; exact RCLike.ofReal_ne_zero.mpr (by linarith)
    · have : c₀ = (p.toReal : 𝕜) := by simp only [c₀, hI]; push_cast; ring
      rw [this]; exact RCLike.ofReal_ne_zero.mpr (by linarith)
  let w : PiLp q (fun _ : Fin m ↦ 𝕜) :=
    WithLp.toLp q fun k ↦ ((‖a k‖ ^ (p.toReal - 2) : ℝ) : 𝕜) * star (b k)
  have hw_eq : c₀ • w = D b + (RCLike.I : 𝕜) • D ((RCLike.I : 𝕜) • b) := by
    ext k
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, w, D, c₀]
    have h := extremalCoord_deriv_comb hr_pos (a k) (b k)
    simpa [mul_assoc, show p.toReal - 2 - 2 = p.toReal - 4 by ring] using h.symm
  have hw_mem : w ∈ dualFixedSubmodule Z P := by
    have hsum : c₀ • w ∈ dualFixedSubmodule Z P := by
      rw [hw_eq]
      exact (dualFixedSubmodule Z P).add_mem hDb ((dualFixedSubmodule Z P).smul_mem _ hDIb)
    simpa [smul_smul, inv_mul_cancel₀ hc₀_ne] using (dualFixedSubmodule Z P).smul_mem c₀⁻¹ hsum
  by_cases hw0 : w = 0
  · refine ⟨0, fun k hk ↦ ?_⟩
    have hwk := congrArg (fun u : PiLp q (fun _ : Fin m ↦ 𝕜) ↦ u k) hw0
    simp only [w, PiLp.zero_apply, mul_eq_zero, RCLike.ofReal_eq_zero] at hwk
    have hnorm_pos : 0 < ‖a k‖ ^ (p.toReal - 2) := Real.rpow_pos_of_pos (norm_pos_iff.2 hk) _
    have hbk : b k = 0 := by simpa using congrArg star (hwk.resolve_left hnorm_pos.ne')
    simp [hbk]
  · let u : PiLp p (fun _ : Fin m ↦ 𝕜) :=
      WithLp.toLp p fun k ↦ extremalCoord (q.toReal - 2) (w k)
    have hu_mem : u ∈ Z := extremal_symm_mem_submodule hp1 hp_top hP_norm hw_mem hw0
    have hu_ne : u ≠ 0 := fun hu0 ↦ hw0 <| PiLp.ext fun k ↦ by
      have huk := congrArg (fun z : PiLp p (fun _ : Fin m ↦ 𝕜) ↦ z k) hu0
      simp only [u, PiLp.zero_apply] at huk
      have hinv := extremalCoord_invol hqp_real (w k)
      rw [huk, extremalCoord_zero] at hinv
      rw [PiLp.zero_apply]; exact hinv.symm
    have hu_supp : supp u ⊆ supp a := fun k hk ↦ by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      intro ha0; apply hk
      simp [u, w, ha0, Real.zero_rpow hr_pos.ne', extremalCoord_zero]
    obtain ⟨k₀, hk₀_mem⟩ : (supp u).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hu_ne <| PiLp.ext fun k ↦ by
        have hk_not : k ∉ supp u := by rw [h]; exact Finset.notMem_empty k
        simpa [supp] using hk_not
    have hk₀_a : a k₀ ≠ 0 := (Finset.mem_filter.mp (hu_supp hk₀_mem)).2
    let c' : 𝕜 := u k₀ / a k₀
    have hu_eq : u = c' • a := by
      by_contra hdiff
      let v : PiLp p (fun _ : Fin m ↦ 𝕜) := u - c' • a
      have hv_supp : supp v ⊆ (supp a).erase k₀ := fun k hk ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
        refine ⟨fun hk0 ↦ hk ?_, fun ha0 ↦ hk ?_⟩
        · subst hk0; simp [v, c', div_mul_cancel₀ _ hk₀_a]
        · have hu0 : u k = 0 := by
            by_contra hu_ne_k
            exact (Finset.mem_filter.mp (hu_supp (Finset.mem_filter.mpr
              ⟨Finset.mem_univ k, hu_ne_k⟩))).2 ha0
          simp [v, hu0, ha0]
      have hcard_le := ha_min v (Z.sub_mem hu_mem (Z.smul_mem c' ha_mem)) (sub_ne_zero.mpr hdiff)
      have hcard_lt : ((supp a).erase k₀).card < (supp a).card :=
        Finset.card_erase_lt_of_mem (hu_supp hk₀_mem)
      have hcard_er := Finset.card_le_card hv_supp
      omega
    refine ⟨((‖c'‖ ^ (p.toReal - 2) : ℝ) : 𝕜) * c', fun k hk ↦ ?_⟩
    have hwk : w k = extremalCoord (p.toReal - 2) (u k) :=
      (extremalCoord_invol hqp_real (w k)).symm
    rw [hu_eq, PiLp.smul_apply, smul_eq_mul, extremalCoord_smul] at hwk
    simp only [w, extremalCoord] at hwk
    have hnorm_ne : ((‖a k‖ ^ (p.toReal - 2) : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.2 hk) _).ne'
    have hstar_eq : star (b k) = (((‖c'‖ ^ (p.toReal - 2) : ℝ) : 𝕜) * star c') * star (a k) := by
      apply mul_left_cancel₀ hnorm_ne; rw [hwk]; ring
    have hb_eq := congrArg star hstar_eq
    simp only [star_star, star_mul] at hb_eq
    rw [RCLike.star_def, RCLike.conj_ofReal] at hb_eq
    rw [hb_eq]; ring

private def coordCutoff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : Finset (Fin m)) :
    PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] PiLp p (fun _ : Fin m ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp p fun k ↦ if k ∈ S then 0 else x k
      map_add' := fun x y ↦ by ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext k; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul]; refine PiLp.norm_mono fun k ↦ ?_
      change ‖if k ∈ S then (0 : 𝕜) else x k‖ ≤ ‖x k‖; split_ifs <;> simp

private lemma piLp_subspace_equiv_piLp_gt_two_aux (d : ℕ) :
    ∀ {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {p : ℝ≥0∞}, 2 < p → p ≠ ∞ →
      ∀ [Fact (1 ≤ p)] (Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜))
        (P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z),
        ‖P‖ ≤ 1 → (∀ y : Z, P y = y) → Module.finrank 𝕜 Z = d →
        Nonempty (Z ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin d ↦ 𝕜)) := by
  induction d with
  | zero =>
    intro _ _ _ p _ _ _ _ _ _ _ hdim
    exact nonempty_piLp_of_finrank_zero p hdim
  | succ n ih =>
    intro 𝕜 _ m p hp hp_top _ Z P hP_norm hP_proj hdim
    classical
    have hq_fact : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
    have hZ_ne : Z ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim; exact Nat.succ_ne_zero n hdim.symm
    obtain ⟨a, ha_mem, ha_norm, ha_prop⟩ :=
      exists_min_support_proportional (q := p.conjExponent) hp hp_top hP_norm hP_proj hZ_ne
    have ha_ne : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha_norm]; exact one_ne_zero)
    have hp1 : 1 < p := lt_trans (by norm_num) hp
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p p.conjExponent) hp_top
    let S : Finset (Fin m) := Finset.univ.filter fun k ↦ a k ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      exact ha_ne <| PiLp.ext fun k ↦ by
        have hk : k ∉ S := by rw [h]; exact Finset.notMem_empty k
        simpa [S] using hk
    obtain ⟨k₀, hk₀_mem⟩ := hS_ne
    have hk₀ : a k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
    let ℓ : Z →ₗ[𝕜] 𝕜 :=
      { toFun := fun b ↦ (b : PiLp p fun _ : Fin m ↦ 𝕜) k₀ / a k₀
        map_add' := fun b₁ b₂ ↦ by simp [add_div]
        map_smul' := fun c b ↦ by simp [mul_div_assoc] }
    have hℓ_a : ℓ ⟨a, ha_mem⟩ = 1 := div_self hk₀
    have h_vanish : ∀ b : Z, ∀ k ∈ S,
        (b : PiLp p fun _ : Fin m ↦ 𝕜) k - ℓ b * a k = 0 := fun b k hk ↦ by
      obtain ⟨c, hc⟩ := ha_prop b.1 b.2
      have hℓ_val : ℓ b = c := by
        change b.1 k₀ / a k₀ = c; rw [hc k₀ hk₀, mul_div_cancel_right₀ _ hk₀]
      rw [hℓ_val, hc k (Finset.mem_filter.mp hk).2, sub_self]
    let Z' : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜) :=
      { carrier := {x | x ∈ Z ∧ ∀ k ∈ S, x k = 0}
        add_mem' := fun hx hy ↦ ⟨Z.add_mem hx.1 hy.1, fun k hk ↦ by simp [hx.2 k hk, hy.2 k hk]⟩
        zero_mem' := ⟨Z.zero_mem, fun _ _ ↦ rfl⟩
        smul_mem' := fun c x hx ↦ ⟨Z.smul_mem c hx.1, fun k hk ↦ by simp [hx.2 k hk]⟩ }
    have h_decomp_mem : ∀ b : Z, (b : PiLp p fun _ : Fin m ↦ 𝕜) - ℓ b • a ∈ Z' := fun b ↦
      ⟨Z.sub_mem b.2 (Z.smul_mem _ ha_mem), fun k hk ↦ h_vanish b k hk⟩
    have hZ'_finrank : Module.finrank 𝕜 Z' = n := by
      have h_eq : LinearMap.ker ℓ = Z'.comap Z.subtype := by
        ext b
        simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · intro hb; refine ⟨b.2, fun k hk ↦ ?_⟩
          have h0 := h_vanish b k hk
          rwa [hb, zero_mul, sub_zero] at h0
        · rintro ⟨_, hb⟩; change b.1 k₀ / a k₀ = 0; rw [hb k₀ hk₀_mem, zero_div]
      have h_iso : Z' ≃ₗ[𝕜] LinearMap.ker ℓ := by
        rw [h_eq]
        exact
          ({ toFun := fun (y : Z') ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩
             invFun := fun (y : ↥(Z'.comap Z.subtype)) ↦ ⟨y.1.1, y.2⟩
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } : Z' ≃ₗ[𝕜] ↥(Z'.comap Z.subtype))
      have hℓ_surj : LinearMap.range ℓ = ⊤ :=
        Submodule.eq_top_iff'.mpr fun c ↦
          ⟨c • ⟨a, ha_mem⟩, by rw [map_smul, hℓ_a, smul_eq_mul, mul_one]⟩
      have hrk := ℓ.finrank_range_add_finrank_ker
      rw [hℓ_surj, finrank_top, Module.finrank_self, hdim] at hrk
      rw [h_iso.finrank_eq]; omega
    let cut := coordCutoff (𝕜 := 𝕜) p S
    have hcut_norm : ‖cut‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have h_ext_a :=
      extremal_mem_dualFixedSubmodule (q := p.conjExponent) hp1 hp_top hP_norm hP_proj ha_mem ha_ne
    let w₀ : PiLp p.conjExponent (fun _ : Fin m ↦ 𝕜) :=
      WithLp.toLp p.conjExponent fun k ↦ extremalCoord (p.toReal - 2) (a k)
    have hw₀_pair : ∑ k : Fin m, w₀ k * a k = 1 :=
      (norm_extremal_eq_one_and_sum (q := p.conjExponent) hp1 hp_top ha_norm).2
    have hPcut_mem : ∀ x : PiLp p (fun _ : Fin m ↦ 𝕜),
        (P (cut x) : PiLp p fun _ : Fin m ↦ 𝕜) ∈ Z' := fun x ↦ by
      refine ⟨(P (cut x)).2, fun k hk ↦ ?_⟩
      obtain ⟨c, hc⟩ := ha_prop (P (cut x)).1 (P (cut x)).2
      have h_a_zero : ∀ j ∉ S, a j = 0 := fun j hj ↦ by
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have h_zero : ∑ j : Fin m, w₀ j * (cut x) j = 0 := Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j ∈ S
        · simp [cut, coordCutoff, hj]
        · simp [w₀, h_a_zero j hj, extremalCoord_zero]
      have h_c_sum : ∑ j : Fin m, w₀ j * (P (cut x) : PiLp p fun _ : Fin m ↦ 𝕜) j = c := by
        calc ∑ j : Fin m, w₀ j * (P (cut x) : PiLp p fun _ : Fin m ↦ 𝕜) j
            = ∑ j : Fin m, w₀ j * (c * a j) := Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j ∈ S
              · rw [hc j (Finset.mem_filter.mp hj).2]
              · simp [w₀, h_a_zero j hj, extremalCoord_zero]
          _ = c * ∑ j : Fin m, w₀ j * a j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = c := by rw [hw₀_pair, mul_one]
      have hc0 : c = 0 := h_c_sum.symm.trans ((h_ext_a (cut x)).trans h_zero)
      rw [hc k (Finset.mem_filter.mp hk).2, hc0, zero_mul]
    let P' : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z' :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ ⟨(P (cut x) : PiLp p fun _ : Fin m ↦ 𝕜), hPcut_mem x⟩
          map_add' := fun x y ↦ Subtype.ext (by simp)
          map_smul' := fun c x ↦ Subtype.ext (by simp) }
        1 fun x ↦ by
          rw [one_mul]
          exact (P.le_opNorm _).trans <|
            (mul_le_mul hP_norm (cut.le_opNorm x) (norm_nonneg _) zero_le_one).trans <|
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut_norm (norm_nonneg x))
                zero_le_one).trans_eq (by ring)
    have hP'_norm : ‖P'‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hP'_proj : ∀ y : Z', P' y = y := fun y ↦ Subtype.ext <| by
      have hcut_y : cut y = y := by
        ext k
        simp only [cut, coordCutoff, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, PiLp.toLp_apply]
        split_ifs with hk
        · exact (y.2.2 k hk).symm
        · rfl
      change (P (cut y) : PiLp p fun _ : Fin m ↦ 𝕜) = y; rw [hcut_y]
      exact congrArg Subtype.val (hP_proj ⟨y.1, y.2.1⟩)
    obtain ⟨e'⟩ := ih hp hp_top Z' P' hP'_norm hP'_proj hZ'_finrank
    have hnorm_split : ∀ (c : 𝕜) (y : Z'),
        ‖c • a + (y : PiLp p fun _ : Fin m ↦ 𝕜)‖ ^ p.toReal =
          ‖c‖ ^ p.toReal + ‖y‖ ^ p.toReal := fun c y ↦ by
      rw [piLp_norm_rpow hp_pos]
      have hsum_a : ∑ k : Fin m, ‖a k‖ ^ p.toReal = 1 := by
        rw [← piLp_norm_rpow hp_pos, ha_norm, Real.one_rpow]
      have hy_pow : ‖y‖ ^ p.toReal =
          ∑ k : Fin m, ‖(y : PiLp p fun _ : Fin m ↦ 𝕜) k‖ ^ p.toReal :=
        piLp_norm_rpow hp_pos y.1
      have hcoord : ∀ k : Fin m,
          ‖(c • a + (y : PiLp p fun _ : Fin m ↦ 𝕜)) k‖ ^ p.toReal =
            ‖c‖ ^ p.toReal * ‖a k‖ ^ p.toReal +
              ‖(y : PiLp p fun _ : Fin m ↦ 𝕜) k‖ ^ p.toReal := fun k ↦ by
        by_cases hk : k ∈ S
        · rw [PiLp.add_apply, PiLp.smul_apply, y.2.2 k hk, add_zero, norm_smul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_zero,
            Real.zero_rpow hp_pos.ne', add_zero]
        · have hak : a k = 0 := by
            by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          rw [PiLp.add_apply, PiLp.smul_apply, hak, smul_zero, zero_add, norm_zero,
            Real.zero_rpow hp_pos.ne', mul_zero, zero_add]
      simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_a, mul_one, hy_pow]
    let decomp : Z → Z' := fun b ↦ ⟨b.1 - ℓ b • a, h_decomp_mem b⟩
    let e_fin : Z ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) :=
      { toFun := fun b ↦
          WithLp.toLp p (@Fin.cons n (fun _ ↦ 𝕜) (ℓ b) (fun j : Fin n ↦ e' (decomp b) j))
        invFun := fun u ↦ ⟨u 0 • a + (e'.symm (WithLp.toLp p (Fin.tail u))).1,
          Z.add_mem (Z.smul_mem _ ha_mem) (e'.symm (WithLp.toLp p (Fin.tail u))).2.1⟩
        left_inv := fun b ↦ Subtype.ext <| by
          have htail : WithLp.toLp p (Fin.tail (@Fin.cons n (fun _ ↦ 𝕜) (ℓ b)
              (fun j : Fin n ↦ e' (decomp b) j))) = e' (decomp b) := by
            ext j; simp [Fin.tail_cons]
          change ℓ b • a + (e'.symm (WithLp.toLp p (Fin.tail
            (@Fin.cons n (fun _ ↦ 𝕜) (ℓ b) (fun j : Fin n ↦ e' (decomp b) j))))).1 = b.1
          rw [htail, e'.symm_apply_apply]; simp [decomp]
        right_inv := fun u ↦ by
          ext j
          let y : Z' := e'.symm (WithLp.toLp p (Fin.tail u))
          have hℓ_u : ℓ ⟨u 0 • a + y.1, Z.add_mem (Z.smul_mem _ ha_mem) y.2.1⟩ = u 0 := by
            change (u 0 * a k₀ + y.1 k₀) / a k₀ = u 0
            rw [y.2.2 k₀ hk₀_mem, add_zero, mul_div_cancel_right₀ _ hk₀]
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp only [Fin.cons_zero]; exact hℓ_u
          have hsub : decomp ⟨u 0 • a + y.1, Z.add_mem (Z.smul_mem _ ha_mem) y.2.1⟩ = y :=
            Subtype.ext (by simp [decomp, hℓ_u])
          change e' (decomp ⟨u 0 • a + y.1, Z.add_mem (Z.smul_mem _ ha_mem) y.2.1⟩) k = u k.succ
          rw [hsub]; simp [y, Fin.tail]
        map_add' := fun b₁ b₂ ↦ by
          ext j
          refine Fin.cases (by simp [Fin.cons_zero]) (fun k ↦ ?_) j
          have h_eq : decomp (b₁ + b₂) = decomp b₁ + decomp b₂ :=
            Subtype.ext (by simp [decomp, add_smul]; abel)
          simp [Fin.cons_succ, h_eq]
        map_smul' := fun c b ↦ by
          ext j
          refine Fin.cases (by simp [Fin.cons_zero]) (fun k ↦ ?_) j
          have h_eq : decomp (c • b) = c • decomp b :=
            Subtype.ext (by simp [decomp, smul_sub, smul_smul])
          simp [Fin.cons_succ, h_eq]
        norm_map' := fun b ↦ by
          dsimp only
          have hb_eq : (b : PiLp p fun _ : Fin m ↦ 𝕜) = ℓ b • a + (decomp b).1 := by simp [decomp]
          have hpow_eq : ‖WithLp.toLp p (@Fin.cons n (fun _ ↦ 𝕜) (ℓ b)
              (fun j : Fin n ↦ e' (decomp b) j))‖ ^ p.toReal = ‖b‖ ^ p.toReal := by
            rw [piLp_norm_rpow hp_pos, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have he'_norm :
                ∑ i : Fin n, ‖e' (decomp b) i‖ ^ p.toReal = ‖decomp b‖ ^ p.toReal := by
              rw [← piLp_norm_rpow hp_pos, e'.norm_map]
            rw [he'_norm, ← hnorm_split (ℓ b) (decomp b), ← hb_eq]; rfl
          have h := congrArg (fun t : ℝ ↦ t ^ (1 / p.toReal)) hpow_eq
          rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h }
    exact ⟨e_fin⟩

end GtTwoCase

section MainTheorems

/-- **Finite-dimensional Tzafriri–Ando theorem.** Every subspace `Z` of
`PiLp p (fun _ : Fin m ↦ 𝕜)` (`𝕜 ∈ {ℝ, ℂ}`, `1 ≤ p ≤ ∞`) that is the range of a contractive
linear projection `P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z` (`‖P‖ ≤ 1`, `∀ y : Z, P y = y`) is
linearly isometrically equivalent to `PiLp p (fun _ : Fin (Module.finrank 𝕜 Z) ↦ 𝕜)`. -/
theorem piLp_subspace_equiv_piLp_of_contractive_proj {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Z : Submodule 𝕜 (PiLp p fun _ : Fin m ↦ 𝕜))
    (P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z) (hP_norm : ‖P‖ ≤ 1)
    (hP_proj : ∀ y : Z, P y = y) :
    Nonempty (Z ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin (Module.finrank 𝕜 Z) ↦ 𝕜)) := by
  by_cases h2 : p = 2
  · subst h2; exact ⟨(stdOrthonormalBasis 𝕜 Z).repr⟩
  by_cases hinf : p = ∞
  · subst hinf; exact piLp_subspace_equiv_piLp_top Z P hP_norm hP_proj
  by_cases h1 : p = 1
  · subst h1
    exact piLp_subspace_equiv_piLp_of_dual (q := ∞)
      (fun W Q hQn hQp ↦ piLp_subspace_equiv_piLp_top W Q hQn hQp) Z P hP_norm hP_proj
  rcases lt_or_gt_of_ne h2 with h_lt2 | h_gt2
  · have hp_gt1 : 1 < p := lt_of_le_of_ne Fact.out (Ne.symm h1)
    let q := p.conjExponent
    have hq_fact : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp_gt1.ne'
    have hq_gt2 : 2 < q := by
      have hpq_real := ENNReal.HolderConjugate.toReal_of_ne_top hinf hq_top
      have hp_lt2_r : p.toReal < 2 := by
        have h2r : (2 : ℝ≥0∞).toReal = 2 := by simp
        rw [← h2r]; exact (ENNReal.toReal_lt_toReal hinf (by simp)).mpr h_lt2
      have hq_gt2_r : 2 < q.toReal := by
        have hmul := holder_sub_one_mul hpq_real
        have hp1_r : 1 < p.toReal := hpq_real.lt
        have hq_pos : 0 < q.toReal := hpq_real.symm.pos
        nlinarith
      have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h2e, ← ENNReal.ofReal_toReal hq_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hq_gt2_r
    exact piLp_subspace_equiv_piLp_of_dual (q := q)
      (fun W Q hQn hQp ↦ piLp_subspace_equiv_piLp_gt_two_aux (Module.finrank 𝕜 W)
        hq_gt2 hq_top W Q hQn hQp rfl)
      Z P hP_norm hP_proj
  · exact piLp_subspace_equiv_piLp_gt_two_aux (Module.finrank 𝕜 Z)
      h_gt2 hinf Z P hP_norm hP_proj rfl

/-- Convenience corollary of `piLp_subspace_equiv_piLp_of_contractive_proj` for a contractive
idempotent endomorphism `P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] PiLp p (fun _ : Fin m ↦ 𝕜)`. -/
theorem piLp_range_equiv_piLp_of_contractive_idem {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] PiLp p fun _ : Fin m ↦ 𝕜)
    (hP_norm : ‖P‖ ≤ 1) (hP_idem : P.comp P = P) :
    Nonempty ((LinearMap.range P.toLinearMap) ≃ₗᵢ[𝕜]
      PiLp p (fun _ : Fin (Module.finrank 𝕜 (LinearMap.range P.toLinearMap)) ↦ 𝕜)) := by
  let Z := LinearMap.range P.toLinearMap
  let P' : PiLp p (fun _ : Fin m ↦ 𝕜) →L[𝕜] Z := P.codRestrict Z (fun x ↦ ⟨x, rfl⟩)
  have hP'_norm : ‖P'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hP_norm)
  have hP'_proj : ∀ y : Z, P' y = y := by
    rintro ⟨_, x, rfl⟩; apply Subtype.ext
    change P (P x) = P x; exact DFunLike.congr_fun hP_idem x
  exact piLp_subspace_equiv_piLp_of_contractive_proj Z P' hP'_norm hP'_proj

end MainTheorems

end Papers.arxiv_2109_01786

end
