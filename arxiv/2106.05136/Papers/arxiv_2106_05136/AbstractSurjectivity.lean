module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2106_05136.MultivaluedOperators

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Abstract Surjectivity for Pseudomonotone and `L`-Pseudomonotone Multivalued Operators

This module formalizes the Browder–Hess surjectivity theorem for bounded, coercive,
pseudomonotone multivalued operators and the Papageorgiou–Papalini–Renzacci surjectivity theorem
for sums `L + A` on reflexive Banach spaces from `arXiv:2106.05136v1` (Section 2.2, lines
287–293), building on `Papers.arxiv_2106_05136.MultivaluedOperators`.

## Main declarations

* `Papers.arxiv_2106_05136.exists_mem_of_isPseudomonotoneOp`: Browder–Hess surjectivity for
  bounded,
  coercive, pseudomonotone multivalued operators on reflexive Banach spaces.
* `Papers.arxiv_2106_05136.surjective_add_of_isLPseudomonotoneOp`: Papageorgiou–Papalini–Renzacci
  surjectivity for `L + A` on a reflexive Banach space (``, without needing strict
  convexity).

## Source correspondence

Read against `arXiv:2106.05136v1`, Section 2.2 (lines 287–293):

* Surjectivity of `L + A` (``, lines 288–293): `exists_mem_of_isPseudomonotoneOp`,
  `surjective_add_of_isLPseudomonotoneOp`.

## Formalization Notes

Formalization notes:

* In the surjectivity statement for `L + A` (``, line 289), the solution `u` is
  typed explicitly in the domain submodule `D` of `L` (`∃ u : D, ∃ uStar ∈ A u, L u + uStar = f`).
* `surjective_add_of_isLPseudomonotoneOp` proves the general reflexive Banach space version
  directly via the Clarke subdifferential of `‖·‖^2 / 2` on the reflexive graph space, dropping
  the strict convexity assumption (`[StrictConvexSpace ℝ E]`, lines 292–293) without needing
  Troyanski renorming.
-/

public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_05136
/-! ### Browder–Hess and Papageorgiou–Papalini–Renzacci surjectivity theorems -/

section Surjectivity

private lemma exists_galerkin_zero_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {A : MultivaluedOp E}
    (hA_val : ∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u))
    (hA_bdd : IsBoundedMultivaluedOp A) (hA_usc : IsFiniteDimWeakUSCOp A)
    (f : StrongDual ℝ E) {R : ℝ} (hR : 0 < R)
    (hbdy : ∀ x : E, ‖x‖ = R → ∀ uStar ∈ A x, 0 < (uStar - f) x)
    (F : Submodule ℝ E) [FiniteDimensional ℝ F] :
    ∃ x ∈ closedBall (0 : F) R, ∃ uStar ∈ A (x : E), ∀ y : F, uStar (y : E) = f (y : E) := by
  classical
  let K : Set F := closedBall (0 : F) R
  have hK_comp : IsCompact K := isCompact_closedBall (0 : F) R
  have hK_conv : Convex ℝ K := convex_closedBall (0 : F) R
  have hK_ne : K.Nonempty := nonempty_closedBall.mpr hR.le
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let res : StrongDual ℝ E →L[ℝ] StrongDual ℝ F := ContinuousLinearMap.precomp ℝ F.subtypeL
  let resWeak : WeakDual ℝ E →L[ℝ] WeakDual ℝ F :=
    { toLinearMap := StrongDual.toWeakDual.toLinearMap.comp
        (res.toLinearMap.comp WeakDual.toStrongDual.toLinearMap)
      cont := WeakBilin.continuous_of_continuous_eval _ fun y ↦ WeakDual.eval_continuous (y : E) }
  have : FiniteDimensional ℝ (WeakDual ℝ F) :=
    LinearEquiv.finiteDimensional StrongDual.toWeakDual
  have : T2Space (WeakDual ℝ F) := WeakDual.instT2Space
  have hId_cont : Continuous (StrongDual.toWeakDual.symm : WeakDual ℝ F → StrongDual ℝ F) :=
    LinearMap.continuous_of_finiteDimensional
      (StrongDual.toWeakDual.symm.toLinearMap : WeakDual ℝ F →ₗ[ℝ] StrongDual ℝ F)
  let rMap : WeakDual ℝ E → StrongDual ℝ F := fun w ↦
    StrongDual.toWeakDual.symm (resWeak w) - res f
  have hrMap_cont : Continuous rMap := (hId_cont.comp resWeak.continuous).sub continuous_const
  have hrefl_dual : Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hE
  have hrefl_F : Surjective (NormedSpace.inclusionInDoubleDual ℝ F) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hA_wusc := (isFiniteDimWeakUSCOp_iff_toWeakDual hE).mp hA_usc F
  have hToWeakDual_wcomp (x : E) : IsCompact (StrongDual.toWeakDual '' A x) := by
    obtain ⟨Mx, -, hMx⟩ := hA_bdd.exists_norm_le (isBounded_singleton (x := x))
    have hwcomp : IsCompact (toWeakSpace ℝ (StrongDual ℝ E) '' A x) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl_dual
        (hA_val x).2.1 (hA_val x).2.2
        (isBounded_closedBall.subset fun ξ hξ ↦ mem_closedBall_zero_iff.mpr (hMx _ rfl ξ hξ))
    have himg : StrongDual.toWeakDual '' A x =
        weakSpaceStrongDualEquivWeakDual hE '' (toWeakSpace ℝ (StrongDual ℝ E) '' A x) := by
      rw [← image_comp]
      rfl
    exact himg ▸ hwcomp.image (weakSpaceStrongDualEquivWeakDual hE).continuous
  by_contra! hno_zero
  have hex_dir :
      ∀ x : K, ∃ w : F, ‖w‖ ≤ R ∧ ∀ uStar ∈ A (x : E), 0 < (uStar - f) ((x : E) - w) := by
    intro x
    by_cases hx_lt : ‖(x : F)‖ < R
    · let Sx : Set (StrongDual ℝ F) := (fun ξ ↦ res (ξ - f)) '' A (x : E)
      have hSx_eq : Sx = rMap '' (StrongDual.toWeakDual '' A (x : E)) := by
        rw [← image_comp]
        rfl
      have hSx_comp : IsCompact Sx := hSx_eq ▸ (hToWeakDual_wcomp (x : E)).image hrMap_cont
      have hSx_conv : Convex ℝ Sx := by
        rintro _ ⟨ξ₁, hξ₁, rfl⟩ _ ⟨ξ₂, hξ₂, rfl⟩ a b ha hb hab
        refine ⟨a • ξ₁ + b • ξ₂, (hA_val (x : E)).2.2 hξ₁ hξ₂ ha hb hab, ?_⟩
        ext y
        change (a * ξ₁ (y : E) + b * ξ₂ (y : E)) - f (y : E) =
          a * (ξ₁ (y : E) - f (y : E)) + b * (ξ₂ (y : E) - f (y : E))
        have hf_ab : a * f (y : E) + b * f (y : E) = f (y : E) := by rw [← add_mul, hab, one_mul]
        linarith
      have h0_not : (0 : StrongDual ℝ F) ∉ Sx := by
        rintro ⟨ξ, hξ, h0⟩
        obtain ⟨y, hy⟩ := hno_zero x x.2 ξ hξ
        have hy0 := DFunLike.congr_fun h0 y
        exact hy (sub_eq_zero.mp hy0)
      obtain ⟨Φ, α, hΦ0, hΦS⟩ :=
        geometric_hahn_banach_point_closed hSx_conv hSx_comp.isClosed h0_not
      obtain ⟨v, rfl⟩ := hrefl_F Φ
      have hα_pos : 0 < α := by simpa using hΦ0
      set δ : ℝ := (R - ‖(x : F)‖) / (‖v‖ + 1)
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hx_lt) (by positivity)
      refine ⟨(x : F) - δ • v, ?_, fun ξ hξ ↦ ?_⟩
      · have hnorm_δv : ‖δ • v‖ ≤ R - ‖(x : F)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (sub_pos.mpr hx_lt).le
        calc ‖(x : F) - δ • v‖ ≤ ‖(x : F)‖ + ‖δ • v‖ := norm_sub_le _ _
          _ ≤ R := by linarith
      · have hdiff : ((x : F) : E) - (((x : F) - δ • v : F) : E) = δ • (v : E) := by simp
        have hlt := hΦS (res (ξ - f)) ⟨ξ, hξ, rfl⟩
        change α < (ξ - f) (v : E) at hlt
        rw [hdiff, (ξ - f).map_smul, smul_eq_mul]
        exact mul_pos hδ_pos (by linarith)
    · have hx_le : ‖(x : F)‖ ≤ R := mem_closedBall_zero_iff.mp x.2
      have hx_eq : ‖((x : F) : E)‖ = R := by
        rw [Submodule.norm_coe]; exact le_antisymm hx_le (not_lt.mp hx_lt)
      refine ⟨0, by simp [hR.le], fun uStar huStar ↦ ?_⟩
      simpa using hbdy (x : E) hx_eq uStar huStar
  choose w hw_norm hw_pos using hex_dir
  obtain ⟨M, hM_nn, hM⟩ :=
    hA_bdd.exists_norm_le (isBounded_closedBall (x := (0 : E)) (r := R))
  let B : ℝ := M + ‖f‖ + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith [hM_nn, norm_nonneg f]
  let U : K → Set K := fun x ↦
    Subtype.val ⁻¹' {y : F | ∀ uStar ∈ A (y : E), 0 < (uStar - f) ((y : E) - (w x : E))}
  have hU_open : ∀ x : K, IsOpen (U x) := fun x ↦ by
    let y₀ : F := w x
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    have hval_comp : IsCompact ((fun ψ : WeakDual ℝ E ↦ (ψ - StrongDual.toWeakDual f)
        ((y : E) - (y₀ : E))) '' (StrongDual.toWeakDual '' A (y : E))) :=
      (hToWeakDual_wcomp (y : E)).image
        ((WeakDual.eval_continuous _).comp (continuous_id.sub continuous_const))
    have hval_ne : (((fun ψ : WeakDual ℝ E ↦ (ψ - StrongDual.toWeakDual f)
        ((y : E) - (y₀ : E))) '' (StrongDual.toWeakDual '' A (y : E)))).Nonempty := by
      obtain ⟨ξ₀, hξ₀⟩ := (hA_val (y : E)).1
      exact ⟨_, ⟨StrongDual.toWeakDual ξ₀, ⟨ξ₀, hξ₀, rfl⟩, rfl⟩⟩
    obtain ⟨μ, hμ_mem, hμ_min⟩ := hval_comp.exists_isMinOn hval_ne continuousOn_id
    have hμ_pos : 0 < μ := by
      rcases hμ_mem with ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; exact hy ξ hξ
    let Wy : Set (WeakDual ℝ E) :=
      {ψ : WeakDual ℝ E | μ / 2 < (ψ - StrongDual.toWeakDual f) ((y : E) - (y₀ : E))}
    have hWy_open : IsOpen Wy :=
      isOpen_lt continuous_const
        ((WeakDual.eval_continuous _).comp (continuous_id.sub continuous_const))
    let G₁ : Set F := {z : F | A (z : E) ⊆ StrongDual.toWeakDual ⁻¹' Wy}
    have hG₁_open : IsOpen G₁ := hA_wusc Wy hWy_open
    have hy_G₁ : (y : F) ∈ G₁ := fun ξ hξ ↦ by
      have hle : μ ≤ (ξ - f) ((y : E) - (y₀ : E)) :=
        hμ_min ⟨StrongDual.toWeakDual ξ, ⟨ξ, hξ, rfl⟩, rfl⟩
      change μ / 2 < (ξ - f) ((y : E) - (y₀ : E)); linarith
    let r_y : ℝ := μ / (4 * B)
    have hry_pos : 0 < r_y := div_pos hμ_pos (by positivity)
    refine ⟨Subtype.val ⁻¹' (G₁ ∩ ball (y : F) r_y), ?_,
      (hG₁_open.inter isOpen_ball).preimage continuous_subtype_val, ⟨hy_G₁, mem_ball_self hry_pos⟩⟩
    intro z ⟨hz_G₁, hz_ball⟩ uStar huStar
    have hz_norm : ‖(z : E)‖ ≤ R :=
      (Submodule.norm_coe (z : F)).trans_le (mem_closedBall_zero_iff.mp z.2)
    have huStar_norm : ‖uStar‖ ≤ M := hM (z : E) (mem_closedBall_zero_iff.mpr hz_norm) uStar huStar
    have hdiff_norm : ‖uStar - f‖ ≤ B := by dsimp [B]; linarith [norm_sub_le uStar f]
    have hzy_norm : ‖(z : E) - (y : E)‖ < r_y := by
      simpa [mem_ball, dist_eq_norm] using hz_ball
    have herr : |(uStar - f) ((z : E) - (y : E))| ≤ μ / 4 := by
      rw [← Real.norm_eq_abs]
      calc ‖(uStar - f) ((z : E) - (y : E))‖
          ≤ ‖uStar - f‖ * ‖(z : E) - (y : E)‖ := (uStar - f).le_opNorm _
        _ ≤ B * r_y := mul_le_mul hdiff_norm hzy_norm.le (norm_nonneg _) hB_pos.le
        _ = μ / 4 := by dsimp [r_y]; field_simp [hB_pos.ne']
    have hmain : μ / 2 < (uStar - f) ((y : E) - (y₀ : E)) := hz_G₁ huStar
    have hsplit : (uStar - f) ((z : E) - (y₀ : E)) =
        (uStar - f) ((y : E) - (y₀ : E)) + (uStar - f) ((z : E) - (y : E)) := by
      rw [← map_add]; congr 1; abel
    rw [hsplit]; linarith [(abs_le.mp herr).1]
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hw_pos x⟩)
  obtain ⟨ρ, hρ_sub, -⟩ :=
    PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space isCompact_univ
      (fun i : s ↦ U i.1) (fun i ↦ hU_open i.1) (locallyFinite_of_finite _)
      (fun x _ ↦ by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs_cover (mem_univ x))
        exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
  have hgMap_mem (y : K) : ∑ i : s, ρ i y • w i.1 ∈ K := by
    rw [mem_closedBall_zero_iff]
    calc ‖∑ i : s, ρ i y • w i.1‖
        ≤ ∑ i : s, ‖ρ i y • w i.1‖ := norm_sum_le _ _
      _ = ∑ i : s, ρ i y * ‖w i.1‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i y)]
      _ ≤ ∑ i : s, ρ i y * R := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hw_norm i.1) (ρ.nonneg i y)
      _ = (∑ i : s, ρ i y) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right
          (by simpa [finsum_eq_sum_of_fintype] using ρ.sum_le_one y) hR.le
      _ = R := one_mul R
  let gMap : C(K, K) :=
    { toFun := fun y ↦ ⟨∑ i : s, ρ i y • w i.1, hgMap_mem y⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_finsetSum Finset.univ fun i _ ↦ (ρ i).continuous.smul continuous_const)
        hgMap_mem }
  obtain ⟨y_fix, hy_fix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex hK_comp hK_conv hK_ne gMap
  obtain ⟨uStar₀, huStar₀⟩ := (hA_val (y_fix : E)).1
  have hsum_one : ∑ i : s, ρ i y_fix = 1 := by
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y_fix)
  have hpos_sum : 0 < ∑ i : s, ρ i y_fix * (uStar₀ - f) ((y_fix : E) - (w i.1 : E)) := by
    obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i ∈ (Finset.univ : Finset s), 0 < ρ i y_fix := by
      by_contra! hall; have h0 := Finset.sum_nonpos hall; linarith
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hρ0 : ρ i y_fix = 0
      · simp [hρ0]
      · have hpos_i : 0 < ρ i y_fix := lt_of_le_of_ne (ρ.nonneg i y_fix) (Ne.symm hρ0)
        exact mul_nonneg hpos_i.le
          (((hρ_sub i (subset_tsupport _ (ne_of_gt hpos_i))) uStar₀ huStar₀)).le
    · exact mul_pos hi₀_pos
        ((hρ_sub i₀ (subset_tsupport _ (ne_of_gt hi₀_pos))) uStar₀ huStar₀)
  have hzero_sum : ∑ i : s, ρ i y_fix * (uStar₀ - f) ((y_fix : E) - (w i.1 : E)) = 0 := by
    have hfix_E : ∑ i : s, ρ i y_fix • (w i.1 : E) = (y_fix : E) := by
      have hfix' : gMap y_fix = y_fix := hy_fix
      have hfix_F : (∑ i : s, ρ i y_fix • w i.1) = (y_fix : F) :=
        congrArg Subtype.val hfix'
      simpa using congrArg (Subtype.val : F → E) hfix_F
    calc ∑ i : s, ρ i y_fix * (uStar₀ - f) ((y_fix : E) - (w i.1 : E))
        = (uStar₀ - f) (∑ i : s, ρ i y_fix • ((y_fix : E) - (w i.1 : E))) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [(uStar₀ - f).map_smul, smul_eq_mul]
      _ = (uStar₀ - f) ((∑ i : s, ρ i y_fix) • (y_fix : E) - ∑ i : s, ρ i y_fix • (w i.1 : E)) := by
            congr 1; rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _
      _ = 0 := by rw [hsum_one, one_smul, hfix_E, sub_self, map_zero]
  linarith

private lemma exists_weak_limit_of_galerkin_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {A : MultivaluedOp E}
    (hA_val : ∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u))
    (hA_bdd : IsBoundedMultivaluedOp A) (hA_usc : IsFiniteDimWeakUSCOp A)
    (f : StrongDual ℝ E) {R : ℝ} (hR : 0 < R)
    (hbdy : ∀ x : E, ‖x‖ = R → ∀ uStar ∈ A x, 0 < (uStar - f) x) :
    ∃ x₀ : E, ‖x₀‖ ≤ R ∧ ∀ v : E,
      ∃ (u_seq : ℕ → E) (uStar : ℕ → StrongDual ℝ E),
        Tendsto (fun k ↦ toWeakSpace ℝ E (u_seq k)) atTop (𝓝 (toWeakSpace ℝ E x₀)) ∧
        (∀ k, ‖u_seq k‖ ≤ R) ∧ (∀ k, uStar k ∈ A (u_seq k)) ∧
        (∀ k, (uStar k) (u_seq k - x₀) = f (u_seq k - x₀)) ∧
        (∀ k, (uStar k) (u_seq k - v) = f (u_seq k - v)) := by
  classical
  let FinSub := {F : Submodule ℝ E // FiniteDimensional ℝ F}
  have : Nonempty FinSub := ⟨⟨⊥, inferInstance⟩⟩
  let S : FinSub → Set E := fun F ↦
    {x : E | ∃ G : FinSub, F.1 ≤ G.1 ∧ x ∈ G.1 ∧ ‖x‖ ≤ R ∧
      ∃ uStar ∈ A x, ∀ y : G.1, uStar (y : E) = f (y : E)}
  have hS_sub_ball : ∀ F : FinSub, S F ⊆ closedBall 0 R := fun _ _ ⟨_, _, _, hxR, _⟩ ↦
    mem_closedBall_zero_iff.mpr hxR
  have hS_ne : ∀ F : FinSub, (S F).Nonempty := fun F ↦ by
    let := F.2
    obtain ⟨x, hx_ball, uStar, huStar, heq⟩ :=
      exists_galerkin_zero_on_closedBall hE hA_val hA_bdd hA_usc f hR hbdy F.1
    exact ⟨(x : E), F, le_refl F.1, x.2,
      (Submodule.norm_coe x).trans_le (mem_closedBall_zero_iff.mp hx_ball), uStar, huStar, heq⟩
  have hS_anti : ∀ ⦃F₁ F₂ : FinSub⦄, F₁.1 ≤ F₂.1 → S F₂ ⊆ S F₁ := by
    rintro F₁ F₂ hle x ⟨G, hF₂G, hxG⟩; exact ⟨G, hle.trans hF₂G, hxG⟩
  let W : FinSub → Set (WeakSpace ℝ E) := fun F ↦ closure (toWeakSpace ℝ E '' S F)
  have hBall_wcomp : IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hE 0 R
  have hW_sub_ball : ∀ F : FinSub, W F ⊆ toWeakSpace ℝ E '' closedBall (0 : E) R := fun F ↦
    closure_minimal (image_mono (hS_sub_ball F)) hBall_wcomp.isClosed
  have hW_dir : Directed (· ⊇ ·) W := by
    intro F₁ F₂
    let := F₁.2; let := F₂.2
    have : FiniteDimensional ℝ ↥(F₁.1 ⊔ F₂.1) := Submodule.finiteDimensional_sup F₁.1 F₂.1
    exact ⟨⟨F₁.1 ⊔ F₂.1, inferInstance⟩,
      closure_mono (image_mono (hS_anti le_sup_left)),
      closure_mono (image_mono (hS_anti le_sup_right))⟩
  obtain ⟨w₀, hw₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    W hW_dir (fun F ↦ ((hS_ne F).image _).closure)
    (fun F ↦ hBall_wcomp.of_isClosed_subset isClosed_closure (hW_sub_ball F))
    (fun _ ↦ isClosed_closure)
  obtain ⟨u₀, hu₀_ball, hw₀_eq⟩ :=
    hW_sub_ball ⟨⊥, inferInstance⟩ (mem_iInter.mp hw₀ ⟨⊥, inferInstance⟩)
  rw [← hw₀_eq] at hw₀
  refine ⟨u₀, mem_closedBall_zero_iff.mp hu₀_ball, fun v ↦ ?_⟩
  let V₀ : Submodule ℝ E := Submodule.span ℝ ({u₀, v} : Set E)
  have hfin_V₀ : FiniteDimensional ℝ V₀ := FiniteDimensional.span_of_finite ℝ (by simp)
  let F₀ : FinSub := ⟨V₀, hfin_V₀⟩
  have hφ : NormedSpace.inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E u₀) ∈
      closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' S F₀)) :=
    mem_closure_image (NormedSpace.inclusionInDoubleDualWeak ℝ E).continuous.continuousAt
      (mem_iInter.mp hw₀ F₀)
  obtain ⟨z, hzS, hz_uniq⟩ := TauCeti.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure hφ
  obtain ⟨-, ⟨u_lim, -, rfl⟩, σ, hσ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact hBall_wcomp)
      (x := fun n ↦ toWeakSpace ℝ E (z n)) fun n ↦ mem_image_of_mem _ (hS_sub_ball F₀ (hzS n))
  have hu_eq : u_lim = u₀ :=
    (toWeakSpace ℝ E).injective
      ((NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).injective
        (hz_uniq u_lim σ hσ hlim))
  have hlim' : Tendsto (fun k ↦ toWeakSpace ℝ E (z (σ k))) atTop (𝓝 (toWeakSpace ℝ E u₀)) :=
    hu_eq ▸ hlim
  choose G hFG huG hnorm_z uStar huStar heq_f using fun k ↦ hzS (σ k)
  refine ⟨fun k ↦ z (σ k), uStar, hlim', hnorm_z, huStar, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact heq_f k ⟨z (σ k) - u₀,
      (G k).1.sub_mem (huG k) (hFG k (Submodule.subset_span (mem_insert u₀ {v})))⟩
  · exact heq_f k ⟨z (σ k) - v, (G k).1.sub_mem (huG k)
      (hFG k (Submodule.subset_span (mem_insert_of_mem u₀ (mem_singleton v))))⟩

/-- **Browder–Hess Surjectivity Theorem**: on a reflexive Banach space `E`, every bounded,
coercive, pseudomonotone multivalued operator `A : E → Set (StrongDual ℝ E)` is surjective onto
`StrongDual ℝ E`. -/
theorem exists_mem_of_isPseudomonotoneOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {A : MultivaluedOp E}
    (hA_bdd : IsBoundedMultivaluedOp A) (hA_coerc : IsCoerciveOp A) (hA_pm : IsPseudomonotoneOp A)
    (f : StrongDual ℝ E) :
    ∃ u : E, f ∈ A u := by
  classical
  rcases hA_pm with ⟨hA_val, hA_usc, hA_lim⟩
  obtain ⟨c, hc_top, hc_coerc⟩ := hA_coerc
  obtain ⟨R₀, hR₀⟩ := (tendsto_atTop.mp hc_top (‖f‖ + 1)).exists_forall_of_atTop
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hbdy : ∀ x : E, ‖x‖ = R → ∀ uStar ∈ A x, 0 < (uStar - f) x := by
    intro x hx uStar huStar
    have hcR : ‖f‖ + 1 ≤ c ‖x‖ := hR₀ ‖x‖ (hx.symm ▸ le_max_left R₀ 1)
    have hux : c ‖x‖ * ‖x‖ ≤ uStar x := hc_coerc x uStar huStar
    have hfx : f x ≤ ‖f‖ * ‖x‖ := le_trans (le_abs_self (f x)) (by simpa using f.le_opNorm x)
    have hmul : (‖f‖ + 1) * ‖x‖ ≤ c ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hcR (norm_nonneg x)
    rw [sub_apply]; nlinarith
  obtain ⟨u₀, -, hgal⟩ :=
    exists_weak_limit_of_galerkin_on_closedBall hE hA_val hA_bdd hA_usc f hR_pos hbdy
  have hv_ineq : ∀ v : E, ∃ vStar ∈ A u₀, vStar (u₀ - v) ≤ f (u₀ - v) := by
    intro v
    obtain ⟨u_seq, uStar, hlim', -, huStar, hpair_u₀, hpair_v⟩ := hgal v
    have hfu_tendsto : Tendsto (fun k ↦ f (u_seq k)) atTop (𝓝 (f u₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim' f
    have hlimsup_u₀ :
        Filter.limsup (fun k ↦ (((uStar k) (u_seq k - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
      have htend0 : Tendsto (fun k ↦ f (u_seq k - u₀)) atTop (𝓝 0) := by
        simpa only [f.map_sub, sub_self] using hfu_tendsto.sub_const (f u₀)
      exact ((EReal.tendsto_coe.mpr
        (htend0.congr fun k ↦ (hpair_u₀ k).symm)).limsup_eq.trans EReal.coe_zero).le
    obtain ⟨vStar, hvStar, hv_liminf⟩ := hA_lim u_seq uStar u₀ hlim' huStar hlimsup_u₀ v
    have hliminf_v :
        Filter.liminf (fun k ↦ (((uStar k) (u_seq k - v) : ℝ) : EReal)) atTop =
          ((f (u₀ - v) : ℝ) : EReal) := by
      have htend_fv : Tendsto (fun k ↦ f (u_seq k - v)) atTop (𝓝 (f (u₀ - v))) := by
        simpa only [f.map_sub] using hfu_tendsto.sub_const (f v)
      exact (EReal.tendsto_coe.mpr (htend_fv.congr fun k ↦ (hpair_v k).symm)).liminf_eq
    exact ⟨vStar, hvStar, EReal.coe_le_coe_iff.mp (hv_liminf.trans_eq hliminf_v)⟩
  refine ⟨u₀, ?_⟩
  by_contra hf_not
  obtain ⟨Φ, α, hΦf, hΦA⟩ :=
    geometric_hahn_banach_point_closed (hA_val u₀).2.2 (hA_val u₀).2.1 hf_not
  obtain ⟨z, rfl⟩ := hE Φ
  obtain ⟨vStar, hvStar, hv_le⟩ := hv_ineq (u₀ - z)
  rw [show u₀ - (u₀ - z) = z by abel] at hv_le
  have hlt := hΦA vStar hvStar
  change f z < α at hΦf; change α < vStar z at hlt; linarith

private lemma locallyLipschitz_half_norm_sq {E : Type*} [SeminormedAddCommGroup E] :
    LocallyLipschitz (fun y : E ↦ ‖y‖ ^ 2 / 2) := by
  intro x
  refine ⟨‖x‖₊ + 1, ball x 1, ball_mem_nhds x zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have ha_norm : ‖a‖ ≤ ‖x‖ + 1 := by
    have hd : ‖a - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using ha
    linarith [norm_sub_norm_le a x]
  have hb_norm : ‖b‖ ≤ ‖x‖ + 1 := by
    have hd : ‖b - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hb
    linarith [norm_sub_norm_le b x]
  rw [Real.dist_eq, dist_eq_norm,
    show ‖a‖ ^ 2 / 2 - ‖b‖ ^ 2 / 2 = ((‖a‖ + ‖b‖) / 2) * (‖a‖ - ‖b‖) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  calc ((‖a‖ + ‖b‖) / 2) * |‖a‖ - ‖b‖|
      ≤ (‖x‖ + 1) * ‖a - b‖ := mul_le_mul (by linarith) (abs_norm_sub_norm_le a b)
          (abs_nonneg _) (by positivity)
    _ = ((‖x‖₊ + 1 : ℝ≥0) : ℝ) * ‖a - b‖ := by push_cast; rfl

private lemma convexOn_half_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ univ (fun y : E ↦ ‖y‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  have hconv_sq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  change ‖a • x + b • y‖ ^ 2 / 2 ≤ a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)
  linarith

private lemma norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {j : StrongDual ℝ E}
    (hj : j ∈ TauCeti.clarkeSubdiff (fun y : E ↦ ‖y‖ ^ 2 / 2) x) :
    ‖j‖ ≤ ‖x‖ ∧ j x = ‖x‖ ^ 2 := by
  have hsub : j ∈ convexSubdiff (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) x := by
    rwa [← clarkeSubdiff_eq_convexSubdiff_of_convex locallyLipschitz_half_norm_sq
      convexOn_half_norm_sq x]
  have hineq : ∀ y : E, ‖x‖ ^ 2 / 2 + j (y - x) ≤ ‖y‖ ^ 2 / 2 := fun y ↦ by
    have hy := hsub.2.2 y; rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hy
  have hjx : j x = ‖x‖ ^ 2 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let t : ℝ := min (1 / 2) (ε / (‖x‖ ^ 2 + 1))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
        have ht_le : t ≤ 1 / 2 := min_le_left _ _
        have ht_eps : t * ‖x‖ ^ 2 / 2 ≤ ε := by
          have h1 : t ≤ ε / (‖x‖ ^ 2 + 1) := min_le_right _ _
          have h2 : t * ‖x‖ ^ 2 ≤ ε / (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          have h3 : ε / (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg ‖x‖]
          linarith
        have hm := hineq ((1 - t) • x)
        have hdiff : (1 - t) • x - x = -(t • x) := by module
        rw [hdiff, map_neg, map_smul, smul_eq_mul, norm_smul,
          Real.norm_of_nonneg (by linarith)] at hm
        have hsq : ((1 - t) * ‖x‖) ^ 2 / 2 = ‖x‖ ^ 2 / 2 - t * ‖x‖ ^ 2 + t ^ 2 * ‖x‖ ^ 2 / 2 := by
          ring
        rw [hsq] at hm
        have hmul : t * (‖x‖ ^ 2 - j x) ≤ t * (t * ‖x‖ ^ 2 / 2) := by nlinarith
        have hle := le_of_mul_le_mul_left hmul ht_pos
        linarith)
    let t : ℝ := ε / (‖x‖ ^ 2 + 1)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    have ht_eps : t * ‖x‖ ^ 2 / 2 ≤ ε := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖x‖]
    have hp := hineq ((1 + t) • x)
    have hdiff : (1 + t) • x - x = t • x := by module
    rw [hdiff, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (by positivity)] at hp
    have hsq : ((1 + t) * ‖x‖) ^ 2 / 2 = ‖x‖ ^ 2 / 2 + t * ‖x‖ ^ 2 + t ^ 2 * ‖x‖ ^ 2 / 2 := by
      ring
    rw [hsq] at hp
    have hmul : t * (j x - ‖x‖ ^ 2) ≤ t * (t * ‖x‖ ^ 2 / 2) := by nlinarith
    have hle := le_of_mul_le_mul_left hmul ht_pos
    linarith
  refine ⟨j.opNorm_le_bound (norm_nonneg x) fun v ↦ ?_, hjx⟩
  by_cases hv : ‖v‖ = 0
  · have hnv1 : ‖x + v‖ ≤ ‖x‖ := (norm_add_le x v).trans_eq (by rw [hv, add_zero])
    have hnv2 : ‖x - v‖ ≤ ‖x‖ := (norm_sub_le x v).trans_eq (by rw [hv, add_zero])
    have hpos := hineq (x + v); rw [add_sub_cancel_left] at hpos
    have hneg := hineq (x - v); rw [sub_sub_cancel_left, map_neg] at hneg
    have hs1 := pow_le_pow_left₀ (norm_nonneg _) hnv1 2
    have hs2 := pow_le_pow_left₀ (norm_nonneg _) hnv2 2
    rw [Real.norm_eq_abs, abs_le, hv, mul_zero]; exact ⟨by linarith, by linarith⟩
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    have h_step (s : E) (hs : ‖s‖ = ‖v‖) : j s ≤ ‖x‖ * ‖v‖ := by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let lam : ℝ := ε / (‖v‖ ^ 2 + 1)
        have hlam_pos : 0 < lam := div_pos hε (by positivity)
        have hlam := hineq (lam • s)
        have hxs : j (lam • s - x) = lam * j s := by
          rw [map_sub, hjx, ← hx0, zero_pow two_ne_zero, sub_zero, map_smul, smul_eq_mul]
        rw [hxs, ← hx0, zero_pow two_ne_zero, zero_div, zero_add, norm_smul,
          Real.norm_of_nonneg hlam_pos.le, hs] at hlam
        have hdiv : j s ≤ lam * ‖v‖ ^ 2 / 2 := by nlinarith
        have hle_ε : lam * ‖v‖ ^ 2 / 2 ≤ ε := by
          dsimp [lam]; rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg ‖v‖]
        have hzero_mul : ‖x‖ * ‖v‖ = 0 := by rw [← hx0, zero_mul]
        linarith [hdiv, hle_ε, hzero_mul]
      · set t : ℝ := ‖x‖ / ‖v‖
        have ht_pos : 0 < t := div_pos hx_pos hv_pos
        have hts0 := hineq (t • s)
        rw [map_sub, hjx, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le,
          hs] at hts0
        have hts_eq : (t * ‖v‖) ^ 2 / 2 = ‖x‖ ^ 2 / 2 := by
          dsimp [t]; rw [div_mul_cancel₀ _ hv_pos.ne']
        rw [hts_eq] at hts0
        have hjs_le : t * j s ≤ ‖x‖ ^ 2 := by linarith
        have hgoal : t * (‖x‖ * ‖v‖) = ‖x‖ ^ 2 := by dsimp [t]; field_simp [hv_pos.ne']
        nlinarith
    rw [Real.norm_eq_abs, abs_le]
    have hneg := h_step (-v) (norm_neg v); rw [map_neg] at hneg
    exact ⟨by linarith, h_step v rfl⟩

private lemma surjective_inclusionInDoubleDual_withLp_prod {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (WithLp 2 (E × F))) := by
  let e : (E × F) ≃L[ℝ] WithLp 2 (E × F) := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
  rw [← e.surjective_inclusionInDoubleDual_iff]
  intro Φ
  let inl : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  let inr : F →L[ℝ] E × F := ContinuousLinearMap.inr ℝ E F
  let fst : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
  let snd : E × F →L[ℝ] F := ContinuousLinearMap.snd ℝ E F
  obtain ⟨x, hx⟩ := hE (Φ.comp (ContinuousLinearMap.precomp ℝ fst))
  obtain ⟨y, hy⟩ := hF (Φ.comp (ContinuousLinearMap.precomp ℝ snd))
  refine ⟨(x, y), ContinuousLinearMap.ext fun ψ ↦ ?_⟩
  have hdecomp : ψ = (ψ.comp inl).comp fst + (ψ.comp inr).comp snd := by
    ext p
    · simp [inl, fst, snd]
    · simp [inr, fst, snd]
  have hxψ := DFunLike.congr_fun hx (ψ.comp inl)
  have hyψ := DFunLike.congr_fun hy (ψ.comp inr)
  change ψ (x, 0) = Φ ((ψ.comp inl).comp fst) at hxψ
  change ψ (0, y) = Φ ((ψ.comp inr).comp snd) at hyψ
  calc NormedSpace.inclusionInDoubleDual ℝ (E × F) (x, y) ψ
      = ψ (x, y) := rfl
    _ = ψ (x, 0) + ψ (0, y) := by rw [← map_add]; simp
    _ = Φ ((ψ.comp inl).comp fst) + Φ ((ψ.comp inr).comp snd) := by rw [hxψ, hyψ]
    _ = Φ ψ := by rw [← map_add, ← hdecomp]

private lemma mem_clarkeSubdiff_half_norm_sq_of_weak_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X} {x₀ : X} {j : ℕ → StrongDual ℝ X} {j₀ : StrongDual ℝ X}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ X (x k)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hj : ∀ k, j k ∈ TauCeti.clarkeSubdiff (fun y : X ↦ ‖y‖ ^ 2 / 2) (x k))
    (hj_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (j k)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) j₀)))
    (hj_diff : Tendsto (fun k ↦ (j k) (x k - x₀)) atTop (𝓝 0)) :
    j₀ ∈ TauCeti.clarkeSubdiff (fun y : X ↦ ‖y‖ ^ 2 / 2) x₀ ∧
      Tendsto (fun k ↦ (j k) (x k)) atTop (𝓝 (j₀ x₀)) := by
  have hj_pair : Tendsto (fun k ↦ (j k) (x k)) atTop (𝓝 (j₀ x₀)) := by
    have hjx₀ : Tendsto (fun k ↦ (j k) x₀) atTop (𝓝 (j₀ x₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hj_weak
        (NormedSpace.inclusionInDoubleDual ℝ X x₀)
    have hsum := hj_diff.add hjx₀
    rw [zero_add] at hsum
    exact hsum.congr fun k ↦ by rw [map_sub, sub_add_cancel]
  refine ⟨?_, hj_pair⟩
  rw [clarkeSubdiff_eq_convexSubdiff_of_convex locallyLipschitz_half_norm_sq convexOn_half_norm_sq]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun v ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  obtain ⟨φ, hφ_norm, hφ_x₀⟩ := exists_dual_vector'' ℝ x₀
  have hnorm_sq_le : ‖x₀‖ ^ 2 ≤ j₀ x₀ := by
    have hφ_lim : Tendsto (fun k ↦ (φ (x k)) ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) := by
      simpa [hφ_x₀] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx φ).pow 2
    refine le_of_tendsto_of_tendsto hφ_lim hj_pair (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [(norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj k)).2]
    have habs : |φ (x k)| ≤ ‖x k‖ := by
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm (x k)).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
  have hlhs_lim : Tendsto (fun k ↦ ‖x k‖ ^ 2 / 2 + (j k) (v - x k)) atTop
      (𝓝 (j₀ x₀ / 2 + j₀ (v - x₀))) := by
    have h1 : Tendsto (fun k ↦ ‖x k‖ ^ 2 / 2) atTop (𝓝 (j₀ x₀ / 2)) :=
      (hj_pair.congr fun k ↦
        (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj k)).2).div_const 2
    have h2 : Tendsto (fun k ↦ (j k) (v - x₀)) atTop (𝓝 (j₀ (v - x₀))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hj_weak
        (NormedSpace.inclusionInDoubleDual ℝ X (v - x₀))
    have h3 : Tendsto (fun k ↦ ‖x k‖ ^ 2 / 2 + ((j k) (v - x₀) - (j k) (x k - x₀))) atTop
        (𝓝 (j₀ x₀ / 2 + (j₀ (v - x₀) - 0))) := h1.add (h2.sub hj_diff)
    rw [sub_zero] at h3
    exact h3.congr fun k ↦ by rw [← map_sub, show v - x₀ - (x k - x₀) = v - x k by abel]
  have hlim_le : j₀ x₀ / 2 + j₀ (v - x₀) ≤ ‖v‖ ^ 2 / 2 :=
    le_of_tendsto hlhs_lim (Eventually.of_forall fun k ↦ by
      have hk_conv : j k ∈ convexSubdiff (fun y : X ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) (x k) :=
        (clarkeSubdiff_eq_convexSubdiff_of_convex locallyLipschitz_half_norm_sq
          convexOn_half_norm_sq (x k)) ▸ hj k
      have hkv := hk_conv.2.2 v
      rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hkv)
  linarith

private def regularizedGraphOp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (π₁ : G →L[ℝ] E) (π₂ : G →L[ℝ] StrongDual ℝ E)
    (A : MultivaluedOp E) (ε : ℝ) : MultivaluedOp G := fun x ↦
  {η : StrongDual ℝ G |
    ∃ uStar ∈ A (π₁ x),
    ∃ j ∈ TauCeti.clarkeSubdiff (fun y : E ↦ ‖y‖ ^ 2 / 2) (π₁ x),
    ∃ Ψ ∈ TauCeti.clarkeSubdiff (fun y : StrongDual ℝ E ↦ ‖y‖ ^ 2 / 2) (π₂ x),
      η = ContinuousLinearMap.precomp ℝ π₁ (π₂ x + uStar + ε • j) +
        ε • ContinuousLinearMap.precomp ℝ π₂ Ψ}

private lemma properties_regularizedGraphOp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hG : Surjective (NormedSpace.inclusionInDoubleDual ℝ G))
    {π₁ : G →L[ℝ] E} {π₂ : G →L[ℝ] StrongDual ℝ E}
    (hnorm₁ : ∀ x : G, ‖π₁ x‖ ≤ ‖x‖) (hnorm₂ : ∀ x : G, ‖π₂ x‖ ≤ ‖x‖)
    {A : MultivaluedOp E}
    (hA_val : ∀ u : E, (A u).Nonempty ∧ IsClosed (A u) ∧ Convex ℝ (A u))
    (hA_bdd : IsBoundedMultivaluedOp A) (hA_usc : IsFiniteDimWeakUSCOp A)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : G, (regularizedGraphOp π₁ π₂ A ε x).Nonempty ∧
      IsClosed (regularizedGraphOp π₁ π₂ A ε x) ∧
      Convex ℝ (regularizedGraphOp π₁ π₂ A ε x)) ∧
    IsBoundedMultivaluedOp (regularizedGraphOp π₁ π₂ A ε) ∧
    IsFiniteDimWeakUSCOp (regularizedGraphOp π₁ π₂ A ε) := by
  classical
  have hrefl_dual : Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hE
  have hrefl_bidual :
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ (StrongDual ℝ E))) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl_dual
  let J_E : MultivaluedOp E := TauCeti.clarkeSubdiff (fun y : E ↦ ‖y‖ ^ 2 / 2)
  let J_D : MultivaluedOp (StrongDual ℝ E) :=
    TauCeti.clarkeSubdiff (fun y : StrongDual ℝ E ↦ ‖y‖ ^ 2 / 2)
  have hJE_val (u : E) : (J_E u).Nonempty ∧ IsClosed (J_E u) ∧ Convex ℝ (J_E u) :=
    ⟨TauCeti.nonempty_clarkeSubdiff isOpen_univ locallyLipschitz_half_norm_sq.locallyLipschitzOn
      (mem_univ u), TauCeti.isClosed_clarkeSubdiff _ u, TauCeti.convex_clarkeSubdiff _ u⟩
  have hJD_val (ξ : StrongDual ℝ E) : (J_D ξ).Nonempty ∧ IsClosed (J_D ξ) ∧ Convex ℝ (J_D ξ) :=
    ⟨TauCeti.nonempty_clarkeSubdiff isOpen_univ locallyLipschitz_half_norm_sq.locallyLipschitzOn
      (mem_univ ξ), TauCeti.isClosed_clarkeSubdiff _ ξ, TauCeti.convex_clarkeSubdiff _ ξ⟩
  let adj₁ : StrongDual ℝ E →L[ℝ] StrongDual ℝ G := ContinuousLinearMap.precomp ℝ π₁
  let adj₂ : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ G :=
    ContinuousLinearMap.precomp ℝ π₂
  let adj₁Weak : WeakSpace ℝ (StrongDual ℝ E) →L[ℝ] WeakSpace ℝ (StrongDual ℝ G) :=
    { toLinearMap := (toWeakSpace ℝ (StrongDual ℝ G)).toLinearMap.comp
        (adj₁.toLinearMap.comp (toWeakSpace ℝ (StrongDual ℝ E)).symm.toLinearMap)
      cont := WeakBilin.continuous_of_continuous_eval _ fun Φ ↦ by
        obtain ⟨x, rfl⟩ := hG Φ
        exact WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)).flip
          (NormedSpace.inclusionInDoubleDual ℝ E (π₁ x)) }
  let adj₂Weak :
      WeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) →L[ℝ] WeakSpace ℝ (StrongDual ℝ G) :=
    { toLinearMap := (toWeakSpace ℝ (StrongDual ℝ G)).toLinearMap.comp
        (adj₂.toLinearMap.comp
          (toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E))).symm.toLinearMap)
      cont := WeakBilin.continuous_of_continuous_eval _ fun Φ ↦ by
        obtain ⟨x, rfl⟩ := hG Φ
        exact WeakBilin.eval_continuous
          (topDualPairing ℝ (StrongDual ℝ (StrongDual ℝ E))).flip
          (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E) (π₂ x)) }
  have hadj₁Weak_eq (ξ : StrongDual ℝ E) :
      adj₁Weak (toWeakSpace ℝ (StrongDual ℝ E) ξ) =
        toWeakSpace ℝ (StrongDual ℝ G) (adj₁ ξ) := rfl
  have hadj₂Weak_eq (Ψ : StrongDual ℝ (StrongDual ℝ E)) :
      adj₂Weak (toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) Ψ) =
        toWeakSpace ℝ (StrongDual ℝ G) (adj₂ Ψ) := rfl
  let P_prod := WeakSpace ℝ (StrongDual ℝ E) × WeakSpace ℝ (StrongDual ℝ E) ×
    WeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E))
  let combWeak (x : G) : P_prod → WeakSpace ℝ (StrongDual ℝ G) := fun q ↦
    adj₁Weak (toWeakSpace ℝ (StrongDual ℝ E) (π₂ x) + q.1 + ε • q.2.1) + ε • adj₂Weak q.2.2
  have hcomb_eq (x : G) (uStar j : StrongDual ℝ E) (Ψ : StrongDual ℝ (StrongDual ℝ E)) :
      combWeak x (toWeakSpace ℝ _ uStar, toWeakSpace ℝ _ j, toWeakSpace ℝ _ Ψ) =
        toWeakSpace ℝ (StrongDual ℝ G) (adj₁ (π₂ x + uStar + ε • j) + ε • adj₂ Ψ) := by
    dsimp [combWeak]
    rw [← map_smul, ← map_add, ← map_add, hadj₁Weak_eq, hadj₂Weak_eq, ← map_smul, ← map_add]
  have hT_wcomp (x : G) :
      IsCompact (toWeakSpace ℝ (StrongDual ℝ G) '' regularizedGraphOp π₁ π₂ A ε x) := by
    obtain ⟨M_x, -, hMx⟩ := hA_bdd.exists_norm_le (isBounded_singleton (x := π₁ x))
    have hAx : IsCompact (toWeakSpace ℝ (StrongDual ℝ E) '' A (π₁ x)) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl_dual
        (hA_val (π₁ x)).2.1 (hA_val (π₁ x)).2.2
        (isBounded_closedBall.subset fun ξ hξ ↦ mem_closedBall_zero_iff.mpr (hMx _ rfl ξ hξ))
    have hJx : IsCompact (toWeakSpace ℝ (StrongDual ℝ E) '' J_E (π₁ x)) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl_dual
        (hJE_val (π₁ x)).2.1 (hJE_val (π₁ x)).2.2
        (isBounded_closedBall.subset fun ξ hξ ↦
          mem_closedBall_zero_iff.mpr (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq hξ).1)
    have hJDx : IsCompact
        (toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) '' J_D (π₂ x)) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl_bidual
        (hJD_val (π₂ x)).2.1 (hJD_val (π₂ x)).2.2
        (isBounded_closedBall.subset fun Ψ hΨ ↦
          mem_closedBall_zero_iff.mpr (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq hΨ).1)
    have hcont_c : Continuous (combWeak x) :=
      (adj₁Weak.continuous.comp
        ((continuous_const.add continuous_fst).add (continuous_snd.fst.const_smul ε))).add
        ((adj₂Weak.continuous.comp continuous_snd.snd).const_smul ε)
    have himg_eq : toWeakSpace ℝ (StrongDual ℝ G) '' regularizedGraphOp π₁ π₂ A ε x =
        combWeak x '' ((toWeakSpace ℝ (StrongDual ℝ E) '' A (π₁ x)) ×ˢ
          ((toWeakSpace ℝ (StrongDual ℝ E) '' J_E (π₁ x)) ×ˢ
            (toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) '' J_D (π₂ x)))) := by
      ext w
      constructor
      · rintro ⟨_, ⟨uStar, huStar, j, hj, Ψ, hΨ, rfl⟩, rfl⟩
        exact ⟨(toWeakSpace ℝ _ uStar, toWeakSpace ℝ _ j, toWeakSpace ℝ _ Ψ),
          ⟨⟨uStar, huStar, rfl⟩, ⟨j, hj, rfl⟩, ⟨Ψ, hΨ, rfl⟩⟩, hcomb_eq x uStar j Ψ⟩
      · rintro ⟨⟨w₁, w₂, w₃⟩, ⟨⟨uStar, huStar, hw₁⟩, ⟨j, hj, hw₂⟩, ⟨Ψ, hΨ, hw₃⟩⟩, rfl⟩
        dsimp only at hw₁ hw₂ hw₃
        refine ⟨adj₁ (π₂ x + uStar + ε • j) + ε • adj₂ Ψ,
          ⟨uStar, huStar, j, hj, Ψ, hΨ, rfl⟩, ?_⟩
        rw [← hw₁, ← hw₂, ← hw₃]
        exact (hcomb_eq x uStar j Ψ).symm
    exact himg_eq ▸ (hAx.prod (hJx.prod hJDx)).image hcont_c
  refine ⟨fun x ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨uStar, huStar⟩ := (hA_val (π₁ x)).1
    obtain ⟨j, hj⟩ := (hJE_val (π₁ x)).1
    obtain ⟨Ψ, hΨ⟩ := (hJD_val (π₂ x)).1
    exact ⟨adj₁ (π₂ x + uStar + ε • j) + ε • adj₂ Ψ, uStar, huStar, j, hj, Ψ, hΨ, rfl⟩
  · have hpre : regularizedGraphOp π₁ π₂ A ε x = toWeakSpace ℝ (StrongDual ℝ G) ⁻¹'
        (toWeakSpace ℝ (StrongDual ℝ G) '' regularizedGraphOp π₁ π₂ A ε x) :=
      ((toWeakSpace ℝ (StrongDual ℝ G)).preimage_image _).symm
    rw [hpre]
    exact (hT_wcomp x).isClosed.preimage (toWeakSpaceCLM ℝ (StrongDual ℝ G)).continuous
  · rintro _ ⟨u₁, hu₁, j₁, hj₁, Ψ₁, hΨ₁, rfl⟩ _ ⟨u₂, hu₂, j₂, hj₂, Ψ₂, hΨ₂, rfl⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, (hA_val (π₁ x)).2.2 hu₁ hu₂ ha hb hab,
      a • j₁ + b • j₂, (hJE_val (π₁ x)).2.2 hj₁ hj₂ ha hb hab,
      a • Ψ₁ + b • Ψ₂, (hJD_val (π₂ x)).2.2 hΨ₁ hΨ₂ ha hb hab, ?_⟩
    ext y
    change a * ((π₂ x + u₁ + ε • j₁) (π₁ y) + ε * Ψ₁ (π₂ y)) +
        b * ((π₂ x + u₂ + ε • j₂) (π₁ y) + ε * Ψ₂ (π₂ y)) =
      (π₂ x + (a • u₁ + b • u₂) + ε • (a • j₁ + b • j₂)) (π₁ y) +
        ε * ((a • Ψ₁ + b • Ψ₂) (π₂ y))
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hab_π₂ : (a + b) * π₂ x (π₁ y) = π₂ x (π₁ y) := by rw [hab, one_mul]
    linarith
  · intro B hB
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
    set R_B : ℝ := max C 0
    have hB_π₁ : π₁ '' B ⊆ closedBall 0 R_B := by
      rintro _ ⟨x, hxB, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((hnorm₁ x).trans ((hC x hxB).trans (le_max_left C 0)))
    obtain ⟨M_A, -, hMA⟩ := hA_bdd.exists_norm_le (isBounded_closedBall.subset hB_π₁)
    refine isBounded_iff_forall_norm_le.mpr
      ⟨‖adj₁‖ * (R_B + M_A + ε * R_B) + ε * (‖adj₂‖ * R_B), ?_⟩
    rintro η hη
    rcases mem_iUnion₂.mp hη with ⟨x, hxB, uStar, huStar, j, hj, Ψ, hΨ, rfl⟩
    have hx_le : ‖x‖ ≤ R_B := (hC x hxB).trans (le_max_left C 0)
    have hπ₁_le : ‖π₁ x‖ ≤ R_B := (hnorm₁ x).trans hx_le
    have hπ₂_le : ‖π₂ x‖ ≤ R_B := (hnorm₂ x).trans hx_le
    have huStar_le : ‖uStar‖ ≤ M_A := hMA (π₁ x) (mem_image_of_mem π₁ hxB) uStar huStar
    have hj_le : ‖j‖ ≤ R_B :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq hj).1.trans hπ₁_le
    have hΨ_le : ‖Ψ‖ ≤ R_B :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq hΨ).1.trans hπ₂_le
    have hsum1 : ‖π₂ x + uStar + ε • j‖ ≤ R_B + M_A + ε * R_B := by
      have h12 : ‖π₂ x + uStar‖ ≤ R_B + M_A := (norm_add_le _ _).trans (add_le_add hπ₂_le huStar_le)
      have h3 : ‖ε • j‖ ≤ ε * R_B := by
        rw [norm_smul, Real.norm_of_nonneg hε.le]; exact mul_le_mul_of_nonneg_left hj_le hε.le
      exact (norm_add_le _ _).trans (add_le_add h12 h3)
    have hn1 : ‖adj₁ (π₂ x + uStar + ε • j)‖ ≤ ‖adj₁‖ * (R_B + M_A + ε * R_B) :=
      (adj₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hsum1 (norm_nonneg adj₁))
    have hn2 : ‖ε • adj₂ Ψ‖ ≤ ε * (‖adj₂‖ * R_B) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left
        ((adj₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hΨ_le (norm_nonneg adj₂))) hε.le
    exact (norm_add_le _ _).trans (add_le_add hn1 hn2)
  · intro F _ W hW
    rw [Metric.isOpen_iff]
    intro x₀ hx₀
    by_contra! hnot
    choose y hy_ball hy_not using fun n : ℕ ↦
      not_subset.mp (hnot (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
    choose η hηT hηW using fun n : ℕ ↦ not_subset.mp (hy_not n)
    choose uStar huStar j hj Ψ hΨ hη_eq using hηT
    have hylim : Tendsto y atTop (𝓝 x₀) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (mem_ball.mp (hy_ball n)).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hy_G : Tendsto (fun n ↦ (y n : G)) atTop (𝓝 (x₀ : G)) :=
      continuous_subtype_val.tendsto x₀ |>.comp hylim
    have hy_norm (n : ℕ) : ‖(y n : G)‖ ≤ ‖(x₀ : G)‖ + 1 := by
      have hd : ‖(y n : G) - (x₀ : G)‖ < 1 := by
        have hd' : dist (y n) x₀ < 1 :=
          (mem_ball.mp (hy_ball n)).trans_le
            (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        rwa [Subtype.dist_eq, dist_eq_norm] at hd'
      linarith [norm_sub_norm_le (y n : G) (x₀ : G)]
    set R₀ : ℝ := ‖(x₀ : G)‖ + 1
    obtain ⟨M₀, -, hM₀⟩ := hA_bdd.exists_norm_le (isBounded_closedBall (x := (0 : E)) (r := R₀))
    have huStar_n (n : ℕ) : ‖uStar n‖ ≤ M₀ :=
      hM₀ (π₁ (y n : G))
        (mem_closedBall_zero_iff.mpr ((hnorm₁ _).trans (hy_norm n))) (uStar n) (huStar n)
    have hj_n (n : ℕ) : ‖j n‖ ≤ R₀ :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj n)).1.trans
        ((hnorm₁ _).trans (hy_norm n))
    have hΨ_n (n : ℕ) : ‖Ψ n‖ ≤ R₀ :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hΨ n)).1.trans
        ((hnorm₂ _).trans (hy_norm n))
    have hseq_d : IsSeqCompact
        (toWeakSpace ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) (max M₀ R₀)) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual 0 (max M₀ R₀))
    have hseq_b : IsSeqCompact
        (toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) ''
          closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) R₀) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl_bidual 0 R₀)
    obtain ⟨-, ⟨uStar₀, -, rfl⟩, τ₁, hτ₁, hu_lim₁⟩ := hseq_d
      (x := fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar n)) fun n ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
          ((huStar_n n).trans (le_max_left M₀ R₀)))
    obtain ⟨-, ⟨j₀, -, rfl⟩, τ₂, hτ₂, hj_lim₂⟩ := hseq_d
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (j (τ₁ k))) fun k ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
          ((hj_n (τ₁ k)).trans (le_max_right M₀ R₀)))
    obtain ⟨-, ⟨Ψ₀, -, rfl⟩, τ₃, hτ₃, hΨ_lim₃⟩ := hseq_b
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) (Ψ (τ₁ (τ₂ k)))) fun k ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hΨ_n (τ₁ (τ₂ k))))
    let τ : ℕ → ℕ := τ₁ ∘ τ₂ ∘ τ₃
    have hτ : StrictMono τ := hτ₁.comp (hτ₂.comp hτ₃)
    have hu_lim : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar (τ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) uStar₀)) :=
      hu_lim₁.comp (hτ₂.comp hτ₃).tendsto_atTop
    have hj_lim : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (j (τ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) j₀)) :=
      hj_lim₂.comp hτ₃.tendsto_atTop
    let F₁' : Submodule ℝ E := F.map π₁.toLinearMap
    have : FiniteDimensional ℝ F₁' := Module.Finite.map F _
    let map₁ : F →L[ℝ] F₁' :=
      { toLinearMap := (π₁.toLinearMap.comp F.subtype).codRestrict F₁'
          (fun z ↦ ⟨(z : G), z.2, rfl⟩)
        cont := (π₁.continuous.comp continuous_subtype_val).subtype_mk _ }
    have huStar₀_mem : uStar₀ ∈ A (π₁ (x₀ : G)) := by
      by_contra hnot_A
      obtain ⟨Ξ, α, hΞ_u, hΞ_A⟩ :=
        geometric_hahn_banach_point_closed (hA_val _).2.2 (hA_val _).2.1 hnot_A
      let U_A : Set (WeakSpace ℝ (StrongDual ℝ E)) :=
        {w | α < WeakBilin.eval (topDualPairing ℝ (StrongDual ℝ E)).flip Ξ w}
      have hUA_open : IsOpen U_A := isOpen_lt continuous_const
        (WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)).flip Ξ)
      have hx₀_A : map₁ x₀ ∈ {z : F₁' | A (z : E) ⊆ toWeakSpace ℝ (StrongDual ℝ E) ⁻¹' U_A} :=
        fun ξ hξ ↦ hΞ_A ξ hξ
      have hmem_ev := ((map₁.continuous.tendsto x₀).comp (hylim.comp hτ.tendsto_atTop)).eventually
        ((hA_usc F₁' U_A hUA_open).mem_nhds hx₀_A)
      have hle_α : WeakBilin.eval (topDualPairing ℝ (StrongDual ℝ E)).flip Ξ
          (toWeakSpace ℝ (StrongDual ℝ E) uStar₀) < α := hΞ_u
      have hge_α : α ≤ WeakBilin.eval (topDualPairing ℝ (StrongDual ℝ E)).flip Ξ
          (toWeakSpace ℝ (StrongDual ℝ E) uStar₀) :=
        ge_of_tendsto
          (((WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)).flip Ξ).tendsto _).comp
            hu_lim)
          (hmem_ev.mono fun k hk ↦ (hk (huStar (τ k))).le)
      linarith
    have hj₀_mem : j₀ ∈ J_E (π₁ (x₀ : G)) :=
      mem_clarkeSubdiff_of_tendsto_weakDual locallyLipschitz_half_norm_sq
        ((π₁.continuous.tendsto (x₀ : G)).comp (hy_G.comp hτ.tendsto_atTop))
        (fun k ↦ hj (τ k))
        (((weakSpaceStrongDualEquivWeakDual hE).continuous.tendsto _).comp hj_lim)
    have hΨ₀_mem : Ψ₀ ∈ J_D (π₂ (x₀ : G)) :=
      mem_clarkeSubdiff_of_tendsto_weakDual locallyLipschitz_half_norm_sq
        ((π₂.continuous.tendsto (x₀ : G)).comp (hy_G.comp hτ.tendsto_atTop))
        (fun k ↦ hΨ (τ k))
        (((weakSpaceStrongDualEquivWeakDual hrefl_dual).continuous.tendsto _).comp hΨ_lim₃)
    let η₀ : StrongDual ℝ G :=
      adj₁ (π₂ (x₀ : G) + uStar₀ + ε • j₀) + ε • adj₂ Ψ₀
    have hη₀_T : η₀ ∈ regularizedGraphOp π₁ π₂ A ε (x₀ : G) :=
      ⟨uStar₀, huStar₀_mem, j₀, hj₀_mem, Ψ₀, hΨ₀_mem, rfl⟩
    have hη_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ G) (η (τ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ G) η₀)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro Φ
      obtain ⟨z, rfl⟩ := hG Φ
      have h1 : Tendsto (fun k ↦ π₂ (y (τ k) : G) (π₁ z)) atTop
          (𝓝 (π₂ (x₀ : G) (π₁ z))) :=
        (((ContinuousLinearMap.apply ℝ ℝ (π₁ z)).continuous.comp π₂.continuous).tendsto
          (x₀ : G)).comp (hy_G.comp hτ.tendsto_atTop)
      have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_lim
        (NormedSpace.inclusionInDoubleDual ℝ E (π₁ z))
      have h3 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hj_lim
        (NormedSpace.inclusionInDoubleDual ℝ E (π₁ z))
      have h4 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hΨ_lim₃
        (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E) (π₂ z))
      have hs := ((h1.add h2).add (h3.const_mul ε)).add (h4.const_mul ε)
      refine (hs.congr fun k ↦ ?_).trans_eq (congrArg 𝓝 ?_)
      · rw [hη_eq (τ k)]; rfl
      · rfl
    have hη₀_notW : toWeakSpace ℝ (StrongDual ℝ G) η₀ ∈ Wᶜ :=
      hW.isClosed_compl.mem_of_tendsto hη_weak (Eventually.of_forall fun k ↦ hηW (τ k))
    exact hη₀_notW (hx₀ hη₀_T)

private lemma exists_regularized_solution_of_isLPseudomonotoneOp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {D : Submodule ℝ E} {L : D →ₗ[ℝ] StrongDual ℝ E}
    (hL : IsMaximalMonotoneOp (linearSubmoduleOp D L))
    {A : MultivaluedOp E} (hA_bdd : IsBoundedMultivaluedOp A)
    (hA_lpm : IsLPseudomonotoneOp D L A) (f : StrongDual ℝ E)
    {r₂ K₀ : ℝ} (hr₂_pos : 0 < r₂) (hK₀_nn : 0 ≤ K₀)
    (hAf_lower : ∀ u : E, ∀ uStar ∈ A u, -K₀ ≤ (uStar - f) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : D) (uStar : StrongDual ℝ E) (j : StrongDual ℝ E) (w : E),
      uStar ∈ A (u : E) ∧
      j ∈ TauCeti.clarkeSubdiff (fun y : E ↦ ‖y‖ ^ 2 / 2) (u : E) ∧
      NormedSpace.inclusionInDoubleDual ℝ E w ∈
        TauCeti.clarkeSubdiff (fun y : StrongDual ℝ E ↦ ‖y‖ ^ 2 / 2) (L u) ∧
      ∀ v : D, (L u + uStar + ε • j) (v : E) + ε * L v w = f (v : E) := by
  classical
  rcases hA_lpm with ⟨hA_val, hA_usc, hA_lim⟩
  have hrefl_dual : Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hE
  have hrefl_bidual :
      Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ (StrongDual ℝ E))) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl_dual
  let Z := WithLp 2 (E × StrongDual ℝ E)
  have hrefl_Z : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) :=
    surjective_inclusionInDoubleDual_withLp_prod hE hrefl_dual
  let eZ : Z ≃L[ℝ] E × StrongDual ℝ E := WithLp.prodContinuousLinearEquiv 2 ℝ E (StrongDual ℝ E)
  let G_prod : Submodule ℝ (E × StrongDual ℝ E) :=
    { carrier := opGraph (linearSubmoduleOp D L)
      add_mem' := fun ⟨hx₁, hL₁⟩ ⟨hx₂, hL₂⟩ ↦ ⟨D.add_mem hx₁ hx₂, by
        change L (⟨_, hx₁⟩ + ⟨_, hx₂⟩) = _; rw [L.map_add, hL₁, hL₂]; rfl⟩
      zero_mem' := ⟨D.zero_mem, L.map_zero⟩
      smul_mem' := fun c _ ⟨hu, hLz⟩ ↦ ⟨D.smul_mem c hu, by
        change L (c • ⟨_, hu⟩) = _; rw [L.map_smul, hLz]; rfl⟩ }
  let G_sub : Submodule ℝ Z := G_prod.comap eZ.toLinearMap
  have hG_closed : IsClosed (G_sub : Set Z) :=
    (isClosed_opGraph_linearSubmoduleOp hL).preimage eZ.continuous
  have hrefl_G : Surjective (NormedSpace.inclusionInDoubleDual ℝ G_sub) :=
    G_sub.surjective_inclusionInDoubleDual hG_closed hrefl_Z
  let π₁ : G_sub →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).comp
    (eZ.toContinuousLinearMap.comp G_sub.subtypeL)
  let π₂ : G_sub →L[ℝ] StrongDual ℝ E := (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).comp
    (eZ.toContinuousLinearMap.comp G_sub.subtypeL)
  have hπ_mem (x : G_sub) : π₁ x ∈ D := x.2.1
  have hπ_eq (x : G_sub) : L ⟨π₁ x, hπ_mem x⟩ = π₂ x := x.2.2
  have hnorm_G (x : G_sub) : ‖x‖ ^ 2 = ‖π₁ x‖ ^ 2 + ‖π₂ x‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (x : Z)
  have hnorm_π₁_le (x : G_sub) : ‖π₁ x‖ ≤ ‖x‖ :=
    le_of_sq_le_sq (by nlinarith [hnorm_G x, sq_nonneg ‖π₂ x‖]) (norm_nonneg x)
  have hnorm_π₂_le (x : G_sub) : ‖π₂ x‖ ≤ ‖x‖ :=
    le_of_sq_le_sq (by nlinarith [hnorm_G x, sq_nonneg ‖π₁ x‖]) (norm_nonneg x)
  let J_E : MultivaluedOp E := TauCeti.clarkeSubdiff (fun y : E ↦ ‖y‖ ^ 2 / 2)
  let J_D : MultivaluedOp (StrongDual ℝ E) :=
    TauCeti.clarkeSubdiff (fun y : StrongDual ℝ E ↦ ‖y‖ ^ 2 / 2)
  have hJE_mono : IsMonotoneOp J_E := by
    have heq : J_E = convexSubdiff (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) :=
      funext (clarkeSubdiff_eq_convexSubdiff_of_convex locallyLipschitz_half_norm_sq
        convexOn_half_norm_sq)
    exact heq ▸ isMonotoneOp_convexSubdiff _
  have hJD_mono : IsMonotoneOp J_D := by
    have heq : J_D = convexSubdiff (fun y : StrongDual ℝ E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) :=
      funext (clarkeSubdiff_eq_convexSubdiff_of_convex locallyLipschitz_half_norm_sq
        convexOn_half_norm_sq)
    exact heq ▸ isMonotoneOp_convexSubdiff _
  have hJE_ne (u : E) : (J_E u).Nonempty :=
    TauCeti.nonempty_clarkeSubdiff isOpen_univ locallyLipschitz_half_norm_sq.locallyLipschitzOn
      (mem_univ u)
  have hJD_ne (ξ : StrongDual ℝ E) : (J_D ξ).Nonempty :=
    TauCeti.nonempty_clarkeSubdiff isOpen_univ locallyLipschitz_half_norm_sq.locallyLipschitzOn
      (mem_univ ξ)
  let adj₁ : StrongDual ℝ E →L[ℝ] StrongDual ℝ G_sub := ContinuousLinearMap.precomp ℝ π₁
  let adj₂ : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ G_sub :=
    ContinuousLinearMap.precomp ℝ π₂
  let T : MultivaluedOp G_sub := regularizedGraphOp π₁ π₂ A ε
  obtain ⟨hT_val, hT_bdd, hT_usc⟩ := properties_regularizedGraphOp hE hrefl_G hnorm_π₁_le
    hnorm_π₂_le hA_val hA_bdd hA_usc hε
  set R_ε : ℝ := max (r₂ + 1) (Real.sqrt ((K₀ + 1) / ε) + 1)
  have hRε_pos : 0 < R_ε := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbdy_T : ∀ x : G_sub, ‖x‖ = R_ε → ∀ η ∈ T x, 0 < (η - adj₁ f) x := by
    rintro x hx η ⟨uStar, huStar, j, hj, Ψ, hΨ, hη_eq⟩
    rw [hη_eq]
    have hL_nn : 0 ≤ π₂ x (π₁ x) := by
      rw [← hπ_eq x]
      simpa using hL.1 (u := π₁ x) (v := 0) (uStar := L ⟨π₁ x, hπ_mem x⟩) (vStar := 0)
        ⟨hπ_mem x, rfl⟩ ⟨D.zero_mem, L.map_zero⟩
    have hj_eq : j (π₁ x) = ‖π₁ x‖ ^ 2 :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq hj).2
    have hΨ_eq : Ψ (π₂ x) = ‖π₂ x‖ ^ 2 :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq hΨ).2
    have hval : (ContinuousLinearMap.precomp ℝ π₁ (π₂ x + uStar + ε • j) +
        ε • ContinuousLinearMap.precomp ℝ π₂ Ψ - adj₁ f) x =
        π₂ x (π₁ x) + (uStar - f) (π₁ x) + ε * ‖x‖ ^ 2 := by
      change (π₂ x + uStar + ε • j) (π₁ x) + ε * Ψ (π₂ x) - f (π₁ x) = _
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hj_eq, hΨ_eq, hnorm_G x]; ring
    rw [hval]
    have hlo := hAf_lower (π₁ x) uStar huStar
    have hgt_sqrt : Real.sqrt ((K₀ + 1) / ε) < ‖x‖ :=
      hx.symm ▸ lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hsq_gt : (K₀ + 1) / ε < ‖x‖ ^ 2 := by
      calc (K₀ + 1) / ε = Real.sqrt ((K₀ + 1) / ε) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (by positivity) hε.le)).symm
        _ < ‖x‖ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((K₀ + 1) / ε)]) hgt_sqrt
    have hε_sq : K₀ + 1 < ε * ‖x‖ ^ 2 := by rwa [div_lt_iff₀ hε, mul_comm] at hsq_gt
    linarith
  obtain ⟨x₀, -, hgal_G⟩ :=
    exists_weak_limit_of_galerkin_on_closedBall hrefl_G hT_val hT_bdd hT_usc (adj₁ f) hRε_pos hbdy_T
  have hadj_mem : adj₁ f ∈ T x₀ := by
    by_contra hnot_mem
    obtain ⟨Ξ, α, hΞ_f, hΞ_T⟩ :=
      geometric_hahn_banach_point_closed (hT_val x₀).2.2 (hT_val x₀).2.1 hnot_mem
    obtain ⟨z_sep, rfl⟩ := hrefl_G Ξ
    set v₀ : G_sub := x₀ - z_sep
    obtain ⟨x_k, η_k, hlim_x, hxR_k, hη_k, heq_x₀_k, heq_v₀_k⟩ := hgal_G v₀
    choose uStar_k huStar_k j_k hj_k Ψ_k hΨ_k hη_eq_k using hη_k
    obtain ⟨M_R, hMR_nn, hMR⟩ :=
      hA_bdd.exists_norm_le (isBounded_closedBall (x := (0 : E)) (r := R_ε))
    have huStar_le (k : ℕ) : ‖uStar_k k‖ ≤ M_R :=
      hMR (π₁ (x_k k)) (mem_closedBall_zero_iff.mpr ((hnorm_π₁_le _).trans (hxR_k k)))
        (uStar_k k) (huStar_k k)
    have hj_le (k : ℕ) : ‖j_k k‖ ≤ R_ε :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj_k k)).1.trans
        ((hnorm_π₁_le _).trans (hxR_k k))
    have hΨ_le (k : ℕ) : ‖Ψ_k k‖ ≤ R_ε :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hΨ_k k)).1.trans
        ((hnorm_π₂_le _).trans (hxR_k k))
    have hseq_dual : IsSeqCompact
        (toWeakSpace ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) (max M_R R_ε)) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual 0 (max M_R R_ε))
    have hseq_bidual : IsSeqCompact
        (toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) ''
          closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) R_ε) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl_bidual 0 R_ε)
    obtain ⟨-, ⟨uStar₀, -, rfl⟩, σ₁, hσ₁, huStar_lim₁⟩ := hseq_dual
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar_k k)) fun k ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
          ((huStar_le k).trans (le_max_left M_R R_ε)))
    obtain ⟨-, ⟨j₀, -, rfl⟩, σ₂, hσ₂, hj_lim₂⟩ := hseq_dual
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (j_k (σ₁ k))) fun k ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
          ((hj_le (σ₁ k)).trans (le_max_right M_R R_ε)))
    obtain ⟨-, ⟨Ψ₀, -, rfl⟩, σ₃, hσ₃, hΨ_lim₃⟩ := hseq_bidual
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) (Ψ_k (σ₁ (σ₂ k)))) fun k ↦
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hΨ_le (σ₁ (σ₂ k))))
    let ρ : ℕ → ℕ := σ₁ ∘ σ₂ ∘ σ₃
    have hρ : StrictMono ρ := hσ₁.comp (hσ₂.comp hσ₃)
    have huStar_lim : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar_k (ρ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) uStar₀)) :=
      huStar_lim₁.comp (hσ₂.comp hσ₃).tendsto_atTop
    have hj_lim : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (j_k (ρ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) j₀)) :=
      hj_lim₂.comp hσ₃.tendsto_atTop
    have hπ₁_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (π₁ (x_k (ρ k)))) atTop
        (𝓝 (toWeakSpace ℝ E (π₁ x₀))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim_x (g.comp π₁)).comp
          hρ.tendsto_atTop
    have hπ₂_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (π₂ (x_k (ρ k)))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (π₂ x₀))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Φ ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim_x (Φ.comp π₂)).comp
          hρ.tendsto_atTop
    have htot_tend0 : Tendsto (fun k ↦ η_k (ρ k) (x_k (ρ k) - x₀)) atTop (𝓝 0) :=
      (show Tendsto (fun k ↦ f (π₁ (x_k (ρ k)) - π₁ x₀)) atTop (𝓝 0) by
        simpa only [f.map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₁_weak f).sub_const
            (f (π₁ x₀))).congr
        fun k ↦ by simpa [adj₁, map_sub] using (heq_x₀_k (ρ k)).symm
    obtain ⟨j_x₀, hj_x₀⟩ := hJE_ne (π₁ x₀)
    obtain ⟨Ψ_x₀, hΨ_x₀⟩ := hJD_ne (π₂ x₀)
    let a_k : ℕ → ℝ := fun k ↦ (π₂ (x_k (ρ k)) - π₂ x₀) (π₁ (x_k (ρ k)) - π₁ x₀)
    let b_k : ℕ → ℝ := fun k ↦ (j_k (ρ k) - j_x₀) (π₁ (x_k (ρ k)) - π₁ x₀)
    let c_k : ℕ → ℝ := fun k ↦ (Ψ_k (ρ k) - Ψ_x₀) (π₂ (x_k (ρ k)) - π₂ x₀)
    let d_k : ℕ → ℝ := fun k ↦ (uStar_k (ρ k)) (π₁ (x_k (ρ k)) - π₁ x₀)
    let r_k : ℕ → ℝ := fun k ↦ π₂ x₀ (π₁ (x_k (ρ k)) - π₁ x₀) +
      ε * j_x₀ (π₁ (x_k (ρ k)) - π₁ x₀) + ε * Ψ_x₀ (π₂ (x_k (ρ k)) - π₂ x₀)
    have ha_nn (k : ℕ) : 0 ≤ a_k k := by
      dsimp [a_k]; rw [← hπ_eq (x_k (ρ k)), ← hπ_eq x₀]; exact hL.1 ⟨hπ_mem _, rfl⟩ ⟨hπ_mem _, rfl⟩
    have hb_nn (k : ℕ) : 0 ≤ b_k k := hJE_mono (hj_k (ρ k)) hj_x₀
    have hc_nn (k : ℕ) : 0 ≤ c_k k := hJD_mono (hΨ_k (ρ k)) hΨ_x₀
    have hr_tend0 : Tendsto r_k atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ π₂ x₀ (π₁ (x_k (ρ k)) - π₁ x₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₁_weak (π₂ x₀)).sub_const
            (π₂ x₀ (π₁ x₀))
      have h2 : Tendsto (fun k ↦ j_x₀ (π₁ (x_k (ρ k)) - π₁ x₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₁_weak j_x₀).sub_const
            (j_x₀ (π₁ x₀))
      have h3 : Tendsto (fun k ↦ Ψ_x₀ (π₂ (x_k (ρ k)) - π₂ x₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₂_weak Ψ_x₀).sub_const
            (Ψ_x₀ (π₂ x₀))
      simpa [r_k] using (h1.add (h2.const_mul ε)).add (h3.const_mul ε)
    have htot_decomp (k : ℕ) :
        η_k (ρ k) (x_k (ρ k) - x₀) = a_k k + d_k k + ε * b_k k + ε * c_k k + r_k k := by
      rw [hη_eq_k (ρ k)]
      change (π₂ (x_k (ρ k)) + uStar_k (ρ k) + ε • j_k (ρ k)) (π₁ (x_k (ρ k)) - π₁ x₀) +
        ε * Ψ_k (ρ k) (π₂ (x_k (ρ k)) - π₂ x₀) = _
      dsimp [a_k, b_k, c_k, d_k, r_k]; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
        map_sub]; ring
    have hd_cob : atTop.IsCoboundedUnder (· ≤ ·) d_k :=
      Filter.IsCoboundedUnder.of_frequently_ge (a := -(M_R * (R_ε + ‖π₁ x₀‖)))
        ((Eventually.of_forall fun k ↦ by
          have habs : |d_k k| ≤ M_R * (R_ε + ‖π₁ x₀‖) := by
            dsimp [d_k]; rw [← Real.norm_eq_abs]
            exact ((uStar_k (ρ k)).le_opNorm _).trans (mul_le_mul (huStar_le (ρ k))
              ((norm_sub_le _ _).trans (add_le_add ((hnorm_π₁_le _).trans (hxR_k (ρ k))) le_rfl))
              (norm_nonneg _) hMR_nn)
          exact (abs_le.mp habs).1).frequently)
    have hd_limsup : Filter.limsup d_k atTop ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ Filter.limsup_le_of_le hd_cob ?_
      filter_upwards [(htot_tend0.sub hr_tend0).eventually
        (gt_mem_nhds (by simpa using hδ))] with k hk
      have hnn : 0 ≤ a_k k + ε * b_k k + ε * c_k k :=
        add_nonneg (add_nonneg (ha_nn k) (mul_nonneg hε.le (hb_nn k)))
          (mul_nonneg hε.le (hc_nn k))
      linarith [htot_decomp k]
    have hLu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E)
        (L ⟨π₁ (x_k (ρ k)), hπ_mem (x_k (ρ k))⟩)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (L ⟨π₁ x₀, hπ_mem x₀⟩))) := by
      simp_rw [hπ_eq]; exact hπ₂_weak
    obtain ⟨huStar₀_mem, huStar_pair_lim⟩ :=
      hA_lim (fun k ↦ ⟨π₁ (x_k (ρ k)), hπ_mem _⟩) (fun k ↦ uStar_k (ρ k))
        ⟨π₁ x₀, hπ_mem x₀⟩ uStar₀ hπ₁_weak hLu_weak (fun k ↦ huStar_k (ρ k)) huStar_lim hd_limsup
    have hd_tend0 : Tendsto d_k atTop (𝓝 0) := by
      simpa [d_k, map_sub] using huStar_pair_lim.sub
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp huStar_lim
          (NormedSpace.inclusionInDoubleDual ℝ E (π₁ x₀)))
    have hsum_nn_tend0 : Tendsto (fun k ↦ a_k k + ε * b_k k + ε * c_k k) atTop (𝓝 0) := by
      have hzero : Tendsto (fun k ↦ η_k (ρ k) (x_k (ρ k) - x₀) - d_k k - r_k k) atTop (𝓝 0) := by
        simpa using (htot_tend0.sub hd_tend0).sub hr_tend0
      exact hzero.congr fun k ↦ by linarith [htot_decomp k]
    have ha_tend0 : Tendsto a_k atTop (𝓝 0) := squeeze_zero ha_nn (fun k ↦ by
      linarith [mul_nonneg hε.le (hb_nn k), mul_nonneg hε.le (hc_nn k)]) hsum_nn_tend0
    have hb_tend0 : Tendsto b_k atTop (𝓝 0) := by
      have hεb := squeeze_zero (fun k ↦ mul_nonneg hε.le (hb_nn k))
        (fun k ↦ by linarith [ha_nn k, mul_nonneg hε.le (hc_nn k)]) hsum_nn_tend0
      simpa [inv_mul_cancel_left₀ hε.ne'] using hεb.const_mul ε⁻¹
    have hc_tend0 : Tendsto c_k atTop (𝓝 0) := by
      have hεc := squeeze_zero (fun k ↦ mul_nonneg hε.le (hc_nn k))
        (fun k ↦ by linarith [ha_nn k, mul_nonneg hε.le (hb_nn k)]) hsum_nn_tend0
      simpa [inv_mul_cancel_left₀ hε.ne'] using hεc.const_mul ε⁻¹
    have hj_diff0 : Tendsto (fun k ↦ (j_k (ρ k)) (π₁ (x_k (ρ k)) - π₁ x₀)) atTop (𝓝 0) := by
      have hjx₀ : Tendsto (fun k ↦ j_x₀ (π₁ (x_k (ρ k)) - π₁ x₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₁_weak j_x₀).sub_const
            (j_x₀ (π₁ x₀))
      simpa [b_k, sub_apply] using hb_tend0.add hjx₀
    have hΨ_diff0 : Tendsto (fun k ↦ (Ψ_k (ρ k)) (π₂ (x_k (ρ k)) - π₂ x₀)) atTop (𝓝 0) := by
      have hΨx₀ : Tendsto (fun k ↦ Ψ_x₀ (π₂ (x_k (ρ k)) - π₂ x₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₂_weak Ψ_x₀).sub_const
            (Ψ_x₀ (π₂ x₀))
      simpa [c_k, sub_apply] using hc_tend0.add hΨx₀
    obtain ⟨hj₀_mem, hj_pair⟩ :=
      mem_clarkeSubdiff_half_norm_sq_of_weak_tendsto hπ₁_weak (fun k ↦ hj_k (ρ k))
        hj_lim hj_diff0
    obtain ⟨hΨ₀_mem, hΨ_pair⟩ :=
      mem_clarkeSubdiff_half_norm_sq_of_weak_tendsto hπ₂_weak (fun k ↦ hΨ_k (ρ k))
        hΨ_lim₃ hΨ_diff0
    let η₀ : StrongDual ℝ G_sub := adj₁ (π₂ x₀ + uStar₀ + ε • j₀) + ε • adj₂ Ψ₀
    have hη₀_mem : η₀ ∈ T x₀ := ⟨uStar₀, huStar₀_mem, j₀, hj₀_mem, Ψ₀, hΨ₀_mem, rfl⟩
    have hπ₂_pair : Tendsto (fun k ↦ π₂ (x_k (ρ k)) (π₁ (x_k (ρ k)))) atTop
        (𝓝 (π₂ x₀ (π₁ x₀))) := by
      have h1 : Tendsto (fun k ↦ π₂ x₀ (π₁ (x_k (ρ k)) - π₁ x₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₁_weak (π₂ x₀)).sub_const
            (π₂ x₀ (π₁ x₀))
      have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₂_weak
        (NormedSpace.inclusionInDoubleDual ℝ E (π₁ x₀))
      have h3 := (ha_tend0.add h1).add h2; rw [zero_add, zero_add] at h3
      refine h3.congr fun k ↦ ?_; dsimp [a_k]; simp only [sub_apply, map_sub]; ring
    have hp_lim : Tendsto (fun k ↦ η_k (ρ k) (x_k (ρ k))) atTop (𝓝 (η₀ x₀)) :=
      ((((hπ₂_pair.add huStar_pair_lim).add (hj_pair.const_mul ε)).add
        (hΨ_pair.const_mul ε)).congr fun k ↦ by rw [hη_eq_k (ρ k)]; rfl).trans_eq (congrArg 𝓝 rfl)
    have hv₀_lim : Tendsto (fun k ↦ η_k (ρ k) v₀) atTop (𝓝 (η₀ v₀)) := by
      have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hπ₂_weak
        (NormedSpace.inclusionInDoubleDual ℝ E (π₁ v₀))
      have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp huStar_lim
        (NormedSpace.inclusionInDoubleDual ℝ E (π₁ v₀))
      have h3 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hj_lim
        (NormedSpace.inclusionInDoubleDual ℝ E (π₁ v₀))
      have h4 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hΨ_lim₃
        (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E) (π₂ v₀))
      exact ((((h1.add h2).add (h3.const_mul ε)).add (h4.const_mul ε)).congr fun k ↦ by
        rw [hη_eq_k (ρ k)]; rfl).trans_eq (congrArg 𝓝 rfl)
    have hη_xv₀_lim : Tendsto (fun k ↦ η_k (ρ k) (x_k (ρ k) - v₀)) atTop
        (𝓝 (η₀ (x₀ - v₀))) := by simpa [map_sub] using hp_lim.sub hv₀_lim
    have hf_xv₀_lim : Tendsto (fun k ↦ adj₁ f (x_k (ρ k) - v₀)) atTop
        (𝓝 (adj₁ f (x₀ - v₀))) := by
      simpa [adj₁, map_sub] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        hπ₁_weak f).sub_const (f (π₁ v₀))
    have heq_xv₀ (k : ℕ) : η_k (ρ k) (x_k (ρ k) - v₀) = adj₁ f (x_k (ρ k) - v₀) :=
      heq_v₀_k (ρ k)
    have hη₀_eq_f : η₀ (x₀ - v₀) = adj₁ f (x₀ - v₀) :=
      tendsto_nhds_unique hη_xv₀_lim (hf_xv₀_lim.congr fun k ↦ (heq_xv₀ k).symm)
    rw [show x₀ - v₀ = z_sep by dsimp [v₀]; abel] at hη₀_eq_f
    have hlt_sep := hΞ_T η₀ hη₀_mem
    change adj₁ f z_sep < α at hΞ_f; change α < η₀ z_sep at hlt_sep; linarith
  rcases hadj_mem with ⟨uStar, huStar, j, hj, Ψ, hΨ, hη_eq⟩
  obtain ⟨w, hw⟩ := hE Ψ
  have hΨ' : NormedSpace.inclusionInDoubleDual ℝ E w ∈
      TauCeti.clarkeSubdiff (fun y : StrongDual ℝ E ↦ ‖y‖ ^ 2 / 2) (L ⟨π₁ x₀, hπ_mem x₀⟩) := by
    rwa [hw, hπ_eq x₀]
  refine ⟨⟨π₁ x₀, hπ_mem x₀⟩, uStar, j, w, huStar, hj, hΨ', fun v ↦ ?_⟩
  let z_v : Z := eZ.symm (v.1, L v)
  have hzv_mem : z_v ∈ G_sub := by
    change ∃ hu : (eZ (eZ.symm (v.1, L v))).1 ∈ D, L ⟨_, hu⟩ = (eZ (eZ.symm (v.1, L v))).2
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact ⟨v.2, rfl⟩
  have hv_eq := DFunLike.congr_fun hη_eq ⟨z_v, hzv_mem⟩
  have hπ₁_zv : π₁ ⟨z_v, hzv_mem⟩ = v.1 := by
    change (eZ (eZ.symm (v.1, L v))).1 = v.1; rw [ContinuousLinearEquiv.apply_symm_apply]
  have hπ₂_zv : π₂ ⟨z_v, hzv_mem⟩ = L v := by
    change (eZ (eZ.symm (v.1, L v))).2 = L v; rw [ContinuousLinearEquiv.apply_symm_apply]
  have hv_eq' : f (π₁ ⟨z_v, hzv_mem⟩) =
      (π₂ x₀ + uStar + ε • j) (π₁ ⟨z_v, hzv_mem⟩) + ε * Ψ (π₂ ⟨z_v, hzv_mem⟩) := hv_eq
  rw [hπ₁_zv, hπ₂_zv, ← hw, ← hπ_eq x₀] at hv_eq'
  exact hv_eq'.symm

/-- **Papageorgiou–Papalini–Renzacci Surjectivity Theorem** (general reflexive Banach space form,
without strict convexity): if `E` is a reflexive Banach space, `L : D →ₗ[ℝ] StrongDual ℝ E` is a
linear maximal monotone operator on a submodule `D ≤ E`, and `A : MultivaluedOp E` is bounded,
coercive, and `L`-pseudomonotone, then `L + A` is surjective onto `StrongDual ℝ E`. -/
theorem surjective_add_of_isLPseudomonotoneOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {D : Submodule ℝ E} {L : D →ₗ[ℝ] StrongDual ℝ E}
    (hL : IsMaximalMonotoneOp (linearSubmoduleOp D L))
    {A : MultivaluedOp E} (hA_bdd : IsBoundedMultivaluedOp A)
    (hA_coerc : IsCoerciveOp A) (hA_lpm : IsLPseudomonotoneOp D L A)
    (f : StrongDual ℝ E) :
    ∃ u : D, ∃ uStar ∈ A (u : E), L u + uStar = f := by
  classical
  have hrefl_dual : Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hE
  obtain ⟨c_A, hc_top, hc_coerc⟩ := hA_coerc
  obtain ⟨r₁, hr₁⟩ := (tendsto_atTop.mp hc_top (‖f‖ + 1)).exists_forall_of_atTop
  set r₂ : ℝ := max r₁ 1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one (le_max_right r₁ 1)
  obtain ⟨M₁, hM₁_nn, hM₁⟩ :=
    hA_bdd.exists_norm_le (isBounded_closedBall (x := (0 : E)) (r := r₂))
  let K₀ : ℝ := (M₁ + ‖f‖) * r₂
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (by positivity) hr₂_pos.le
  have hAf_lower : ∀ u : E, ∀ uStar ∈ A u, -K₀ ≤ (uStar - f) u ∧
      (r₂ < ‖u‖ → ‖u‖ ≤ (uStar - f) u) := by
    intro u uStar huStar
    by_cases hu_le : ‖u‖ ≤ r₂
    · refine ⟨?_, fun hlt ↦ absurd hlt (not_lt.mpr hu_le)⟩
      have hu_norm : ‖uStar‖ ≤ M₁ := hM₁ u (mem_closedBall_zero_iff.mpr hu_le) uStar huStar
      have habs : |(uStar - f) u| ≤ (M₁ + ‖f‖) * r₂ := by
        rw [← Real.norm_eq_abs]
        exact ((uStar - f).le_opNorm u).trans (mul_le_mul ((norm_sub_le uStar f).trans
          (add_le_add hu_norm le_rfl)) hu_le (norm_nonneg u) (by positivity))
      linarith [(abs_le.mp habs).1]
    · have hu_gt : r₂ < ‖u‖ := lt_of_not_ge hu_le
      have hc_ge : ‖f‖ + 1 ≤ c_A ‖u‖ := hr₁ ‖u‖ ((le_max_left r₁ 1).trans hu_gt.le)
      have hux : c_A ‖u‖ * ‖u‖ ≤ uStar u := hc_coerc u uStar huStar
      have hfx : f u ≤ ‖f‖ * ‖u‖ := (le_abs_self (f u)).trans (by simpa using f.le_opNorm u)
      have hmul : (‖f‖ + 1) * ‖u‖ ≤ c_A ‖u‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right hc_ge (norm_nonneg u)
      have hge : ‖u‖ ≤ (uStar - f) u := by rw [sub_apply]; linarith
      exact ⟨by linarith [norm_nonneg u], fun _ ↦ hge⟩
  let ε_n : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε_n n := Nat.one_div_pos_of_nat
  have hε_le_one (n : ℕ) : ε_n n ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_tend0 : Tendsto ε_n atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u_n uStar_n j_n w_n huStar_n hj_n hw_n heq_n using fun n ↦
    exists_regularized_solution_of_isLPseudomonotoneOp hE hL hA_bdd hA_lpm f hr₂_pos hK₀_nn
      (fun u uStar huStar ↦ (hAf_lower u uStar huStar).1) (hε_pos n)
  set R_u : ℝ := max r₂ K₀
  have hu_bound (n : ℕ) : ‖(u_n n : E)‖ ≤ R_u := by
    by_contra! hgt
    have hr₂_lt : r₂ < ‖(u_n n : E)‖ := lt_of_le_of_lt (le_max_left r₂ K₀) hgt
    have hK₀_lt : K₀ < ‖(u_n n : E)‖ := lt_of_le_of_lt (le_max_right r₂ K₀) hgt
    have hcoerc_u := (hAf_lower (u_n n : E) (uStar_n n) (huStar_n n)).2 hr₂_lt
    have hL_nn : 0 ≤ L (u_n n) (u_n n : E) := by
      simpa using hL.1 (u := (u_n n : E)) (v := 0) (uStar := L (u_n n)) (vStar := 0)
        ⟨(u_n n).2, rfl⟩ ⟨D.zero_mem, L.map_zero⟩
    have hj_nn : 0 ≤ (j_n n) (u_n n : E) := by
      rw [(norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj_n n)).2]; exact sq_nonneg _
    have hΨ_eq : L (u_n n) (w_n n) = ‖L (u_n n)‖ ^ 2 :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hw_n n)).2
    have hid := heq_n n (u_n n)
    have hval : (L (u_n n) + uStar_n n + ε_n n • j_n n) (u_n n : E) +
        ε_n n * L (u_n n) (w_n n) - f (u_n n : E) = 0 := by linarith
    simp only [add_apply, smul_apply, smul_eq_mul, hΨ_eq] at hval
    have heps_nn1 : 0 ≤ ε_n n * (j_n n) (u_n n : E) := mul_nonneg (hε_pos n).le hj_nn
    have heps_nn2 : 0 ≤ ε_n n * ‖L (u_n n)‖ ^ 2 := by positivity
    have hdiff_eq : (uStar_n n - f) (u_n n : E) = uStar_n n (u_n n : E) - f (u_n n : E) := rfl
    linarith [hr₂_pos]
  obtain ⟨M_u, hMu_nn, hMu⟩ :=
    hA_bdd.exists_norm_le (isBounded_closedBall (x := (0 : E)) (r := R_u))
  have huStar_bound (n : ℕ) : ‖uStar_n n‖ ≤ M_u :=
    hMu (u_n n : E) (mem_closedBall_zero_iff.mpr (hu_bound n)) (uStar_n n) (huStar_n n)
  have hj_bound (n : ℕ) : ‖j_n n‖ ≤ R_u :=
    (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj_n n)).1.trans (hu_bound n)
  set C_L : ℝ := ‖f‖ + M_u + R_u
  have hLu_bound (n : ℕ) : ‖L (u_n n)‖ ≤ C_L := by
    have hadj_n : ∀ v : D, L v (w_n n) =
        ((ε_n n)⁻¹ • (f - L (u_n n) - uStar_n n - ε_n n • j_n n)) (v : E) := fun v ↦ by
      have hv := heq_n n v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at hv ⊢
      have h1 : ε_n n * L v (w_n n) =
          f (v : E) - L (u_n n) (v : E) - (uStar_n n) (v : E) - ε_n n * (j_n n) (v : E) := by
        linarith
      rw [← mul_inv_cancel_left₀ (hε_pos n).ne' (L v (w_n n)), mul_comm (ε_n n)⁻¹, ← mul_assoc, h1]
      ring
    have hpos_adj := nonneg_apply_of_isMaximalMonotoneOp_linearSubmoduleOp hL hadj_n
    simp only [smul_apply, smul_eq_mul, sub_apply] at hpos_adj
    have hmul_pos := nonneg_of_mul_nonneg_right hpos_adj (inv_pos.mpr (hε_pos n))
    have hLw_eq : L (u_n n) (w_n n) = ‖L (u_n n)‖ ^ 2 :=
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hw_n n)).2
    have hwn_norm : ‖w_n n‖ ≤ ‖L (u_n n)‖ :=
      ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map (w_n n)).symm.trans_le
        (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hw_n n)).1
    have hfuj_bound : (f - uStar_n n - ε_n n • j_n n) (w_n n) ≤ C_L * ‖L (u_n n)‖ := by
      have hnorm_op : ‖f - uStar_n n - ε_n n • j_n n‖ ≤ C_L := by
        have h12 : ‖f - uStar_n n‖ ≤ ‖f‖ + M_u :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (huStar_bound n))
        have h3 : ‖ε_n n • j_n n‖ ≤ 1 * R_u := by
          rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le]
          exact mul_le_mul (hε_le_one n) (hj_bound n) (norm_nonneg _) zero_le_one
        calc ‖f - uStar_n n - ε_n n • j_n n‖
            ≤ ‖f - uStar_n n‖ + ‖ε_n n • j_n n‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + M_u + 1 * R_u := add_le_add h12 h3
          _ = C_L := by dsimp [C_L]; ring
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]
        exact ((f - uStar_n n - ε_n n • j_n n).le_opNorm (w_n n)).trans
          (mul_le_mul hnorm_op hwn_norm (norm_nonneg _) (by positivity)))
    have hsq_le : ‖L (u_n n)‖ ^ 2 ≤ C_L * ‖L (u_n n)‖ := by
      simp only [sub_apply, smul_apply, smul_eq_mul] at hfuj_bound
      linarith [hmul_pos, hLw_eq, hfuj_bound]
    rcases eq_or_lt_of_le (norm_nonneg (L (u_n n))) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by rwa [sq, mul_comm] at hsq_le) hpos
  have hw_bound (n : ℕ) : ‖w_n n‖ ≤ C_L :=
    ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map (w_n n)).symm.trans_le
      (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hw_n n)).1 |>.trans (hLu_bound n)
  have hseq_E : IsSeqCompact (toWeakSpace ℝ E '' closedBall (0 : E) R_u) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hE 0 R_u)
  have hseq_D : IsSeqCompact
      (toWeakSpace ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) (max C_L M_u)) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual 0 (max C_L M_u))
  obtain ⟨-, ⟨u₀, -, rfl⟩, σ₁, hσ₁, hu_lim₁⟩ := hseq_E
    (x := fun n ↦ toWeakSpace ℝ E (u_n n : E)) fun n ↦
      mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu_bound n))
  obtain ⟨-, ⟨l₀, -, rfl⟩, σ₂, hσ₂, hl_lim₂⟩ := hseq_D
    (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (L (u_n (σ₁ k)))) fun k ↦
      mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
        ((hLu_bound (σ₁ k)).trans (le_max_left C_L M_u)))
  obtain ⟨-, ⟨uStar₀, -, rfl⟩, σ₃, hσ₃, huStar_lim₃⟩ := hseq_D
    (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar_n (σ₁ (σ₂ k)))) fun k ↦
      mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
        ((huStar_bound (σ₁ (σ₂ k))).trans (le_max_right C_L M_u)))
  let φ : ℕ → ℕ := σ₁ ∘ σ₂ ∘ σ₃
  have hφ : StrictMono φ := hσ₁.comp (hσ₂.comp hσ₃)
  have hu_lim : Tendsto (fun k ↦ toWeakSpace ℝ E (u_n (φ k) : E)) atTop
      (𝓝 (toWeakSpace ℝ E u₀)) := hu_lim₁.comp (hσ₂.comp hσ₃).tendsto_atTop
  have hl_lim : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (L (u_n (φ k)))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) l₀)) := hl_lim₂.comp hσ₃.tendsto_atTop
  have huStar_lim : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (uStar_n (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) uStar₀)) := huStar_lim₃
  have hgraph_mem : l₀ ∈ linearSubmoduleOp D L u₀ := by
    change (u₀, l₀) ∈ opGraph (linearSubmoduleOp D L)
    by_contra hnot_gr
    have hconv_gr : Convex ℝ (opGraph (linearSubmoduleOp D L)) := by
      rintro ⟨x₁, ξ₁⟩ ⟨hx₁, hξ₁⟩ ⟨x₂, ξ₂⟩ ⟨hx₂, hξ₂⟩ a b _ _ _
      dsimp only at hx₁ hξ₁ hx₂ hξ₂
      exact ⟨D.add_mem (D.smul_mem a hx₁) (D.smul_mem b hx₂), by
        change L (a • ⟨x₁, hx₁⟩ + b • ⟨x₂, hx₂⟩) = a • ξ₁ + b • ξ₂
        rw [L.map_add, L.map_smul, L.map_smul, hξ₁, hξ₂]⟩
    obtain ⟨Ψ, α, hΨ₀, hΨ_gr⟩ :=
      geometric_hahn_banach_point_closed hconv_gr (isClosed_opGraph_linearSubmoduleOp hL) hnot_gr
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_lim
      (Ψ.comp (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E)))
    have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hl_lim
      (Ψ.comp (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)))
    have hΨ_lim : Tendsto (fun k ↦ Ψ ((u_n (φ k) : E), L (u_n (φ k)))) atTop (𝓝 (Ψ (u₀, l₀))) :=
      ((h1.add h2).congr fun k ↦ by
        change Ψ ((u_n (φ k) : E), 0) + Ψ (0, L (u_n (φ k))) = _
        rw [← map_add]; simp).trans_eq (congrArg 𝓝 (by
          change Ψ (u₀, 0) + Ψ (0, l₀) = _; rw [← map_add]; simp))
    have hge_α : α ≤ Ψ (u₀, l₀) :=
      ge_of_tendsto hΨ_lim (Eventually.of_forall fun k ↦ (hΨ_gr _ ⟨(u_n (φ k)).2, rfl⟩).le)
    linarith
  obtain ⟨hu₀_D, hLu₀_eq⟩ := hgraph_mem
  have hsum_eq_D : ∀ v : D, (L ⟨u₀, hu₀_D⟩ + uStar₀) (v : E) = f (v : E) := by
    intro v
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hl_lim
      (NormedSpace.inclusionInDoubleDual ℝ E (v : E))
    have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp huStar_lim
      (NormedSpace.inclusionInDoubleDual ℝ E (v : E))
    have h3 : Tendsto (fun k ↦ ε_n (φ k) * (j_n (φ k)) (v : E)) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun k ↦ ε_n (φ k) * (R_u * ‖(v : E)‖)) (fun k ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hε_pos (φ k)).le]
        exact mul_le_mul_of_nonneg_left (((j_n (φ k)).le_opNorm (v : E)).trans
          (mul_le_mul_of_nonneg_right (hj_bound (φ k)) (norm_nonneg _))) (hε_pos (φ k)).le)
        (by simpa only [Function.comp_apply, zero_mul] using
          (hε_tend0.comp hφ.tendsto_atTop).mul_const (R_u * ‖(v : E)‖))
    have h4 : Tendsto (fun k ↦ ε_n (φ k) * L v (w_n (φ k))) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun k ↦ ε_n (φ k) * (‖L v‖ * C_L)) (fun k ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hε_pos (φ k)).le]
        exact mul_le_mul_of_nonneg_left (((L v).le_opNorm (w_n (φ k))).trans
          (mul_le_mul_of_nonneg_left (hw_bound (φ k)) (norm_nonneg _))) (hε_pos (φ k)).le)
        (by simpa only [Function.comp_apply, zero_mul] using
          (hε_tend0.comp hφ.tendsto_atTop).mul_const (‖L v‖ * C_L))
    have hlhs : Tendsto (fun k ↦ (L (u_n (φ k)) + uStar_n (φ k) + ε_n (φ k) • j_n (φ k)) (v : E) +
        ε_n (φ k) * L v (w_n (φ k))) atTop (𝓝 ((l₀ + uStar₀) (v : E))) := by
      simpa [add_apply, smul_apply, smul_eq_mul] using ((h1.add h2).add h3).add h4
    have heq_f : l₀ (v : E) + uStar₀ (v : E) = f (v : E) :=
      tendsto_nhds_unique hlhs (tendsto_const_nhds.congr fun k ↦ (heq_n (φ k) v).symm)
    rw [hLu₀_eq, add_apply, heq_f]
  have hsum_eq_E : L ⟨u₀, hu₀_D⟩ + uStar₀ = f :=
    ContinuousLinearMap.ext <| congrFun <|
      Continuous.ext_on (dense_of_isMaximalMonotoneOp_linearSubmoduleOp hL)
        (L ⟨u₀, hu₀_D⟩ + uStar₀).continuous f.continuous fun y hy ↦ hsum_eq_D ⟨y, hy⟩
  have huStar_limsup :
      Filter.limsup (fun k ↦ (uStar_n (φ k)) ((u_n (φ k) : E) - u₀)) atTop ≤ 0 := by
    have hcob : atTop.IsCoboundedUnder (· ≤ ·)
        (fun k ↦ (uStar_n (φ k)) ((u_n (φ k) : E) - u₀)) :=
      Filter.IsCoboundedUnder.of_frequently_ge (a := -(M_u * (R_u + ‖u₀‖)))
        ((Eventually.of_forall fun k ↦ by
          have habs : |(uStar_n (φ k)) ((u_n (φ k) : E) - u₀)| ≤ M_u * (R_u + ‖u₀‖) := by
            rw [← Real.norm_eq_abs]
            exact ((uStar_n (φ k)).le_opNorm _).trans (mul_le_mul (huStar_bound (φ k))
              ((norm_sub_le _ _).trans (add_le_add (hu_bound (φ k)) le_rfl))
              (norm_nonneg _) hMu_nn)
          exact (abs_le.mp habs).1).frequently)
    let maj_k : ℕ → ℝ := fun k ↦
      f (u_n (φ k) : E) - L (u_n (φ k)) u₀ - l₀ ((u_n (φ k) : E) - u₀) - (uStar_n (φ k)) u₀
    have hmaj_tend0 : Tendsto maj_k atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ f (u_n (φ k) : E)) atTop (𝓝 (f u₀)) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_lim f
      have h2 : Tendsto (fun k ↦ L (u_n (φ k)) u₀) atTop (𝓝 (l₀ u₀)) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hl_lim
          (NormedSpace.inclusionInDoubleDual ℝ E u₀)
      have h3 : Tendsto (fun k ↦ l₀ ((u_n (φ k) : E) - u₀)) atTop (𝓝 0) := by
        simpa only [l₀.map_sub, sub_self] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_lim l₀).sub_const (l₀ u₀)
      have h4 : Tendsto (fun k ↦ (uStar_n (φ k)) u₀) atTop (𝓝 (uStar₀ u₀)) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp huStar_lim
          (NormedSpace.inclusionInDoubleDual ℝ E u₀)
      have hlim_val : f u₀ - l₀ u₀ - 0 - uStar₀ u₀ = 0 := by
        have hfu₀ := DFunLike.congr_fun hsum_eq_E u₀; rw [hLu₀_eq, add_apply] at hfu₀; linarith
      have hcomb := ((h1.sub h2).sub h3).sub h4
      rwa [hlim_val] at hcomb
    refine le_of_forall_pos_le_add fun δ hδ ↦ Filter.limsup_le_of_le hcob ?_
    filter_upwards [hmaj_tend0.eventually (gt_mem_nhds (show 0 < 0 + δ by linarith))] with k hk
    have hid := heq_n (φ k) (u_n (φ k))
    simp only [add_apply, smul_apply, smul_eq_mul] at hid
    have hj_nn : 0 ≤ ε_n (φ k) * (j_n (φ k)) (u_n (φ k) : E) := by
      rw [(norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hj_n (φ k))).2]; positivity
    have hw_nn : 0 ≤ ε_n (φ k) * L (u_n (φ k)) (w_n (φ k)) := by
      have hLw_sq : L (u_n (φ k)) (w_n (φ k)) = ‖L (u_n (φ k))‖ ^ 2 :=
        (norm_le_and_apply_eq_of_mem_clarkeSubdiff_half_norm_sq (hw_n (φ k))).2
      rw [hLw_sq]; positivity
    have hL_mon : 0 ≤ (L (u_n (φ k)) - l₀) ((u_n (φ k) : E) - u₀) :=
      hL.1 ⟨(u_n (φ k)).2, rfl⟩ ⟨hu₀_D, hLu₀_eq⟩
    simp only [sub_apply, map_sub] at hL_mon
    have hle : (uStar_n (φ k)) ((u_n (φ k) : E) - u₀) ≤ maj_k k := by
      dsimp [maj_k]; simp only [map_sub]; linarith
    exact hle.trans hk.le
  have hLu_lim' : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (L (u_n (φ k)))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) (L ⟨u₀, hu₀_D⟩))) := by rwa [hLu₀_eq]
  obtain ⟨huStar₀_mem, -⟩ :=
    hA_lpm.2.2 (fun k ↦ u_n (φ k)) (fun k ↦ uStar_n (φ k)) ⟨u₀, hu₀_D⟩ uStar₀ hu_lim hLu_lim'
      (fun k ↦ huStar_n (φ k)) huStar_lim huStar_limsup
  exact ⟨⟨u₀, hu₀_D⟩, uStar₀, huStar₀_mem, hsum_eq_E⟩

end Surjectivity

end Papers.arxiv_2106_05136
