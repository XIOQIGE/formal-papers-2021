module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2102_12989.Algorithm

import Mathlib.Analysis.LocallyConvex.Separation
import PaperLib.Optimization.FirstOrder.InexactAcceleratedGradient.ProximalSmoothness
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Well-Posedness of the IPLUX Primal Step `(22)` and Centralized Sequence

Formalizes Section 3.4 (`ssec:alg`, `eq:finalupdatey`) of Wu, Wang, and Lu (`arXiv:2102.12989`),
proving existence and uniqueness of the centralized IPLUX primal minimizer `y(k+1)` via Fenchel
epigraph separation and coercivity, and defining the centralized IPLUX sequence `IsIpluxSeq`.

## Main declarations

- `Papers.«arxiv-2102.12989».SeparatedProblem.existsUnique_isMinOn_ipluxObj`: existence and
  uniqueness of the minimizer of `(22)`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq`: centralized IPLUX trajectory.
- `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.y_mem_liftDom`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.v_mem_range`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.q_nonneg_add_G`: basic invariants.
- `Papers.«arxiv-2102.12989».SeparatedProblem.exists_isIpluxSeq`: existence from arbitrary
  `(y₀ ∈ dom(h), v₀ ∈ Range((B^s)^T), u₀)`.

## Source correspondence

- `ssec:alg` / `eq:finalupdatey` (`nonseparable_JL08_arxiv.tex:469-477`):
  `existsUnique_isMinOn_ipluxObj`, `IsIpluxSeq`, `exists_isIpluxSeq`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. Lower Semicontinuity, Epigraph Separation, and Existence of `(22)` -/

section PrimalStepWellPosed

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

private lemma ereal_lt_coe_witness {a : EReal} {r : ℝ} (h : a < (r : EReal)) :
    ∃ s : ℝ, a < (s : EReal) ∧ s < r := by
  by_cases ha : a = ⊥
  · subst ha; exact ⟨r - 1, EReal.bot_lt_coe _, by linarith⟩
  · have htop : a ≠ ⊤ := ne_top_of_lt (h.trans (EReal.coe_lt_top r))
    have hcoe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal htop ha
    have hlt : a.toReal < r := by rwa [← hcoe, EReal.coe_lt_coe_iff] at h
    refine ⟨(a.toReal + r) / 2, ?_, by linarith⟩
    conv_lhs => rw [← hcoe]
    exact EReal.coe_lt_coe_iff.2 (by linarith)

private lemma coe_lt_ereal_witness {r : ℝ} {a : EReal} (ha : a ≠ ⊥) (h : (r : EReal) < a) :
    ∃ s : ℝ, r < s ∧ (s : EReal) < a := by
  by_cases htop : a = ⊤
  · subst htop; exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩
  · have hcoe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal htop ha
    have hlt : r < a.toReal := by rwa [← hcoe, EReal.coe_lt_coe_iff] at h
    refine ⟨(r + a.toReal) / 2, by linarith, ?_⟩
    conv_rhs => rw [← hcoe]
    exact EReal.coe_lt_coe_iff.2 (by linarith)

private lemma sum_ereal_ne_bot {ι : Type*} (S : Finset ι) {f : ι → EReal}
    (hf : ∀ i, f i ≠ ⊥) : (∑ i ∈ S, f i) ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro h
    rcases EReal.add_eq_bot_iff.1 h with h1 | h2
    · exact hf a h1
    · exact ih h2

private lemma sum_ereal_eq_top_of_mem {ι : Type*} {S : Finset ι} {f : ι → EReal}
    (hf : ∀ i, f i ≠ ⊥) {i₀ : ι} (hi₀S : i₀ ∈ S) (hi₀ : f i₀ = ⊤) :
    (∑ i ∈ S, f i) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase S f hi₀S, hi₀]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot (S.erase i₀) hf)

private lemma isClosed_epigraph_of_lsc {E : Type*} [NormedAddCommGroup E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f) :
    IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, r⟩ hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
  obtain ⟨s, hrs, hsf⟩ := coe_lt_ereal_witness (hbot x) hp
  refine ⟨{p : E × ℝ | (s : EReal) < f p.1 ∧ p.2 < s}, ?_, ?_, ⟨hsf, hrs⟩⟩
  · rintro ⟨x', r'⟩ ⟨h1, h2⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact lt_trans (EReal.coe_lt_coe_iff.2 h2) h1
  · exact ((hlsc.isOpen_preimage (s : EReal)).preimage continuous_fst).inter
      (isOpen_Iio.preimage continuous_snd)

private lemma affine_lower_bound_of_lsc_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hepi : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) {x₀ : E} (hx₀ : f x₀ ≠ ⊤) :
    ∃ (a : StrongDual ℝ E) (b : ℝ), ∀ x : E, f x ≠ ⊤ → a x + b ≤ (f x).toReal := by
  let S : Set (E × ℝ) := {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}
  have hS_closed : IsClosed S := isClosed_epigraph_of_lsc hbot hlsc
  let r₀ : ℝ := (f x₀).toReal - 1
  have hnotMem : (x₀, r₀) ∉ S := by
    have hcoe : ((f x₀).toReal : EReal) = f x₀ := EReal.coe_toReal hx₀ (hbot x₀)
    have hlt : (r₀ : EReal) < ((f x₀).toReal : EReal) :=
      EReal.coe_lt_coe_iff.2 (by dsimp [r₀]; linarith)
    exact not_le_of_gt (by simpa only [hcoe] using hlt)
  obtain ⟨L, u, hL_lt, hL_gt⟩ := geometric_hahn_banach_closed_point hepi hS_closed hnotMem
  have hmem0 : (x₀, (f x₀).toReal) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, EReal.coe_toReal hx₀ (hbot x₀), le_rfl]
  have hlt0 := hL_lt (x₀, (f x₀).toReal) hmem0
  have hL01_pos : 0 < -L (0, 1) := by
    have hsplit : (x₀, (f x₀).toReal) = (x₀, r₀) + (1 : ℝ) • ((0 : E), (1 : ℝ)) := by
      ext <;> simp [r₀]
    rw [hsplit, map_add, map_smul, smul_eq_mul, one_mul] at hlt0
    linarith [hL_gt]
  let a : StrongDual ℝ E := (-L (0, 1))⁻¹ • (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
  refine ⟨a, -u * (-L (0, 1))⁻¹, fun x hx ↦ ?_⟩
  have hmem : (x, (f x).toReal) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, EReal.coe_toReal hx (hbot x), le_rfl]
  have hLx := hL_lt (x, (f x).toReal) hmem
  have hsplit : (x, (f x).toReal) = (x, 0) + (f x).toReal • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hLx
  have hlin : (a x) + -u * (-L (0, 1))⁻¹ = (L (x, 0) - u) / (-L (0, 1)) := by
    simp [a, div_eq_mul_inv]; ring
  rw [hlin, div_le_iff₀ hL01_pos]
  linarith

private lemma lowerSemicontinuous_liftH
    (hbot : ∀ i x, P.h i x ≠ ⊥) (hlsc : ∀ i, LowerSemicontinuous (P.h i)) :
    LowerSemicontinuous P.liftH := by
  by_cases hVne : Nonempty V
  · intro z b hb
    have hsum_gt : ∃ s_i : V → ℝ, (b < ((∑ i : V, s_i i : ℝ) : EReal)) ∧
        ∀ i : V, (s_i i : EReal) < P.h i (yToX z i) := by
      by_cases hz : z ∈ P.liftDom
      · rw [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot z).2 hz) (P.liftH_ne_bot hbot z),
          P.liftH_toReal_eq_sum hbot hz] at hb
        obtain ⟨r₀, hbr₀, hr₀_lt⟩ := ereal_lt_coe_witness hb
        have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
        let η := (∑ i : V, (P.h i (yToX z i)).toReal - r₀) / Fintype.card V
        refine ⟨fun i ↦ (P.h i (yToX z i)).toReal - η, ?_, fun i ↦ ?_⟩
        · have hsum_s : ∑ i : V, ((P.h i (yToX z i)).toReal - η) = r₀ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, η]
            field_simp [hcard_pos.ne']; ring
          rwa [hsum_s]
        · rw [← EReal.coe_toReal (P.mem_liftDom_iff.1 hz i) (hbot i _), EReal.coe_lt_coe_iff]
          have hη_pos : 0 < η := div_pos (sub_pos.2 hr₀_lt) hcard_pos
          linarith
      · rw [P.liftH_def] at hb
        have htop_ex : ∃ i₀ : V, P.h i₀ (yToX z i₀) = ⊤ := by
          by_contra hall; push Not at hall; exact hz (P.mem_liftDom_iff.2 hall)
        obtain ⟨i₀, hi₀⟩ := htop_ex
        have hb_ne_top : b ≠ ⊤ := by
          intro hb_top
          rw [hb_top, sum_ereal_eq_top_of_mem (fun i ↦ hbot i _) (Finset.mem_univ i₀) hi₀] at hb
          exact lt_irrefl ⊤ hb
        obtain ⟨r₀, hbr₀⟩ : ∃ r₀ : ℝ, b < (r₀ : EReal) := by
          by_cases hbb : b = ⊥
          · subst hbb; exact ⟨0, EReal.bot_lt_coe 0⟩
          · have hcoe : ((b.toReal : ℝ) : EReal) = b := EReal.coe_toReal hb_ne_top hbb
            refine ⟨b.toReal + 1, ?_⟩
            conv_lhs => rw [← hcoe]
            exact EReal.coe_lt_coe_iff.2 (by linarith)
        have hlt_other : ∀ i : V, ∃ s : ℝ, (s : EReal) < P.h i (yToX z i) := fun i ↦ by
          by_cases htop_i : P.h i (yToX z i) = ⊤
          · exact ⟨0, by rw [htop_i]; exact EReal.coe_lt_top 0⟩
          · have hcoe : (((P.h i (yToX z i)).toReal : ℝ) : EReal) = P.h i (yToX z i) :=
              EReal.coe_toReal htop_i (hbot i _)
            refine ⟨(P.h i (yToX z i)).toReal - 1, ?_⟩
            conv_rhs => rw [← hcoe]
            exact EReal.coe_lt_coe_iff.2 (by linarith)
        choose s0 hs0 using hlt_other
        let s_fin := Function.update s0 i₀ (r₀ + 1 - ∑ i ∈ Finset.univ.erase i₀, s0 i)
        refine ⟨s_fin, ?_, fun i ↦ ?_⟩
        · have hsum_f : ∑ i : V, s_fin i = r₀ + 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            simp only [s_fin, Function.update_self]
            have her : ∑ x ∈ Finset.univ.erase i₀, Function.update s0 i₀
                (r₀ + 1 - ∑ i ∈ Finset.univ.erase i₀, s0 i) x =
                ∑ x ∈ Finset.univ.erase i₀, s0 x :=
              Finset.sum_congr rfl fun x hx ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
            rw [her]; ring
          rw [hsum_f]
          exact hbr₀.trans (EReal.coe_lt_coe_iff.2 (by linarith))
        · by_cases hi : i = i₀
          · subst hi; rw [hi₀]; exact EReal.coe_lt_top _
          · simp only [s_fin, Function.update_of_ne hi]; exact hs0 i
    obtain ⟨s_i, hbs, hsi⟩ := hsum_gt
    have hnhds : ∀ i : V, ∀ᶠ w in 𝓝 z, (s_i i : EReal) < P.h i (yToX w i) := fun i ↦
      (((PiLp.continuous_apply 2 _ i).comp yToX.continuous).tendsto z).eventually
        (hlsc i (yToX z i) (s_i i : EReal) (hsi i))
    filter_upwards [Filter.eventually_all.2 hnhds] with w hw
    have : Nonempty V := hVne
    by_cases htop_w : ∃ i₁ : V, P.h i₁ (yToX w i₁) = ⊤
    · obtain ⟨i₁, hi₁⟩ := htop_w
      have htop_sum : ∑ i : V, P.h i (yToX w i) = ⊤ :=
        sum_ereal_eq_top_of_mem (fun i ↦ hbot i _) (Finset.mem_univ i₁) hi₁
      exact hbs.trans (by rw [P.liftH_def, htop_sum]; exact EReal.coe_lt_top _)
    · push Not at htop_w
      have hreal_lt : ∀ i : V, s_i i < (P.h i (yToX w i)).toReal := fun i ↦ by
        have hcoe : (((P.h i (yToX w i)).toReal : ℝ) : EReal) = P.h i (yToX w i) :=
          EReal.coe_toReal (htop_w i) (hbot i _)
        have hlt := hw i
        rwa [← hcoe, EReal.coe_lt_coe_iff] at hlt
      have hsum_lt : ∑ i : V, s_i i < ∑ i : V, (P.h i (yToX w i)).toReal :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hreal_lt i
      have hw_dom : w ∈ P.liftDom := P.mem_liftDom_iff.2 htop_w
      rw [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot w).2 hw_dom) (P.liftH_ne_bot hbot w),
        P.liftH_toReal_eq_sum hbot hw_dom]
      exact hbs.trans (EReal.coe_lt_coe_iff.2 hsum_lt)
  · have : IsEmpty V := not_nonempty_iff.1 hVne
    have heq : P.liftH = fun _ ↦ (0 : EReal) := by
      ext z; rw [P.liftH_def, Finset.univ_eq_empty, Finset.sum_empty]
    rw [heq]
    exact lowerSemicontinuous_const

private lemma smoothPart_lower_bound {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G)
    (hG_lip : ∃ LG ≥ 0, ∀ y ∈ P.liftDom, ∀ y' ∈ P.liftDom,
      ‖P.liftG y - P.liftG y'‖ ≤ LG * ‖y - y'‖)
    (params : IpluxParams) (yk vk : YSpace V d pTilde)
    (uk zk : USpace V mTilde pTilde) (qk : QSpace V P.V_in pTilde pS)
    (hyk : yk ∈ P.liftDom) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ y ∈ P.liftDom,
      (params.alpha / 2) * ‖y - yk‖ ^ 2 - C₁ * ‖y - yk‖ - C₂ ≤
        P.ipluxSmoothPart WA params yk vk uk zk qk y := by
  obtain ⟨LG, hLG_nn, hG_lip_bound⟩ := hG_lip
  let gGrad : YSpace V d pTilde :=
    mkY (WithLp.toLp 2 (fun i ↦ ∇ (P.f i) (yToX yk i)), (0 : TSpace V pTilde))
  have hgrad_inner : ∀ y : YSpace V d pTilde,
      (∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) = ⟪gGrad, y - yk⟫_ℝ := fun y ↦ by
    rw [ySpace_inner_eq, map_sub, map_sub]
    simp only [gGrad, yToX_mkY, yToT_mkY, inner_zero_left, add_zero, PiLp.inner_apply,
      PiLp.sub_apply]
  let w2 : USpace V mTilde pTilde := WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk
  let w3 : QSpace V P.V_in pTilde pS := qk + P.liftG yk
  let C₁ : ℝ := ‖gGrad‖ + ‖vk‖ + ‖P.denseB‖ * ‖w2‖ + ‖w3‖ * LG
  let C₂ : ℝ := |⟪vk, yk⟫_ℝ| + |⟪w2, P.denseB yk - P.denseC⟫_ℝ| + ‖w3‖ * ‖P.liftG yk‖
  have hC1_nn : 0 ≤ C₁ := by
    dsimp only [C₁]
    exact add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (mul_nonneg (norm_nonneg _) hLG_nn)
  have hC2_nn : 0 ≤ C₂ := by
    dsimp only [C₂]
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨C₁, C₂, hC1_nn, hC2_nn, fun y hy ↦ ?_⟩
  have h1 : -‖gGrad‖ * ‖y - yk‖ ≤ ⟪gGrad, y - yk⟫_ℝ := by
    have hcs := abs_real_inner_le_norm gGrad (y - yk)
    have hneg := (neg_le_neg hcs).trans (neg_abs_le ⟪gGrad, y - yk⟫_ℝ)
    simpa [neg_mul] using hneg
  have h2 : -‖vk‖ * ‖y - yk‖ - |⟪vk, yk⟫_ℝ| ≤ P.Delta1 params.gamma params.lam vk yk y := by
    rw [P.delta1_def]
    have hsplit : ⟪vk, y⟫_ℝ = ⟪vk, y - yk⟫_ℝ + ⟪vk, yk⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    have hcs : -‖vk‖ * ‖y - yk‖ ≤ ⟪vk, y - yk⟫_ℝ := by
      simpa [neg_mul] using (neg_le_neg (abs_real_inner_le_norm vk (y - yk))).trans (neg_abs_le _)
    have hsq_nn : 0 ≤ ((params.gamma * params.lam ^ 2) / 2) *
        ‖y - yk + (params.lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC)‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg params.gamma_pos.le (sq_nonneg _)) (by norm_num))
        (sq_nonneg _)
    rw [hsplit, sub_eq_add_neg]
    exact le_add_of_le_of_nonneg (add_le_add hcs (neg_abs_le _)) hsq_nn
  have h3 : -‖P.denseB‖ * ‖w2‖ * ‖y - yk‖ - |⟪w2, P.denseB yk - P.denseC⟫_ℝ| ≤
      P.tildeDelta2 WA params.rho uk zk y := by
    rw [P.tildeDelta2_def]
    change -‖P.denseB‖ * ‖w2‖ * ‖y - yk‖ - |⟪w2, P.denseB yk - P.denseC⟫_ℝ| ≤
      ⟪w2, P.denseB y - P.denseC⟫_ℝ + (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2
    have hsplit : P.denseB y - P.denseC = P.denseB (y - yk) + (P.denseB yk - P.denseC) := by
      rw [map_sub]; abel
    have hinner : ⟪w2, P.denseB y - P.denseC⟫_ℝ =
        ⟪w2, P.denseB (y - yk)⟫_ℝ + ⟪w2, P.denseB yk - P.denseC⟫_ℝ := by
      rw [hsplit, inner_add_right]
    have hcs : |⟪w2, P.denseB (y - yk)⟫_ℝ| ≤ ‖w2‖ * (‖P.denseB‖ * ‖y - yk‖) :=
      (abs_real_inner_le_norm w2 _).trans
        (mul_le_mul_of_nonneg_left (P.denseB.le_opNorm _) (norm_nonneg _))
    have h1' : -‖P.denseB‖ * ‖w2‖ * ‖y - yk‖ ≤ ⟪w2, P.denseB (y - yk)⟫_ℝ := by
      have hle := (neg_le_neg hcs).trans (neg_abs_le _)
      linarith only [hle]
    have hnn : 0 ≤ (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 :=
      mul_nonneg (inv_nonneg.2 (mul_nonneg (by norm_num) params.rho_pos.le)) (sq_nonneg _)
    rw [hinner, sub_eq_add_neg]
    exact le_add_of_le_of_nonneg (add_le_add h1' (neg_abs_le _)) hnn
  have h4 : (params.alpha / 2) * ‖y - yk‖ ^ 2 - ‖w3‖ * LG * ‖y - yk‖ - ‖w3‖ * ‖P.liftG yk‖ ≤
      P.tildeDelta3 params.alpha qk yk y := by
    rw [P.tildeDelta3_def]
    change (params.alpha / 2) * ‖y - yk‖ ^ 2 - ‖w3‖ * LG * ‖y - yk‖ - ‖w3‖ * ‖P.liftG yk‖ ≤
      ⟪w3, P.liftG y⟫_ℝ + (params.alpha / 2) * ‖y - yk‖ ^ 2
    have hG_bd : ‖P.liftG y‖ ≤ ‖P.liftG yk‖ + LG * ‖y - yk‖ := by
      calc ‖P.liftG y‖ = ‖P.liftG yk + (P.liftG y - P.liftG yk)‖ := by congr 1; abel
        _ ≤ ‖P.liftG yk‖ + ‖P.liftG y - P.liftG yk‖ := norm_add_le _ _
        _ ≤ ‖P.liftG yk‖ + LG * ‖y - yk‖ := add_le_add le_rfl (hG_lip_bound y hy yk hyk)
    have hcs := (abs_real_inner_le_norm w3 (P.liftG y)).trans
      (mul_le_mul_of_nonneg_left hG_bd (norm_nonneg w3))
    have hneg : -(‖w3‖ * (‖P.liftG yk‖ + LG * ‖y - yk‖)) ≤ ⟪w3, P.liftG y⟫_ℝ :=
      (neg_le_neg hcs).trans (neg_abs_le _)
    linarith only [hneg]
  have hsum : (params.alpha / 2) * ‖y - yk‖ ^ 2 - C₁ * ‖y - yk‖ - C₂ ≤
      ⟪gGrad, y - yk⟫_ℝ + P.Delta1 params.gamma params.lam vk yk y +
        P.tildeDelta2 WA params.rho uk zk y + P.tildeDelta3 params.alpha qk yk y := by
    have hcomb := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    have hL : -‖gGrad‖ * ‖y - yk‖ + (-‖vk‖ * ‖y - yk‖ - |⟪vk, yk⟫_ℝ|) +
        (-‖P.denseB‖ * ‖w2‖ * ‖y - yk‖ - |⟪w2, P.denseB yk - P.denseC⟫_ℝ|) +
        ((params.alpha / 2) * ‖y - yk‖ ^ 2 - ‖w3‖ * LG * ‖y - yk‖ - ‖w3‖ * ‖P.liftG yk‖) =
        (params.alpha / 2) * ‖y - yk‖ ^ 2 - C₁ * ‖y - yk‖ - C₂ := by
      dsimp only [C₁, C₂]; ring
    rwa [hL] at hcomb
  rwa [P.ipluxSmoothPart_eq_tildeDelta, hgrad_inner]

/-- Well-posedness of `(22)` (`eq:finalupdatey`): under proper convex lower-semicontinuous
`h_i`, convex Lipschitz `G`, and `q_k + G(y_k) ≥ 0`, `\mathcal{L}^k` admits a unique global
minimizer `y(k+1) ∈ dom(h)`. -/
theorem SeparatedProblem.existsUnique_isMinOn_ipluxObj {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hepi : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin (d i)) × ℝ | P.h i p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ i, LowerSemicontinuous (P.h i))
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (hG_lip : ∃ LG ≥ 0, ∀ y ∈ P.liftDom, ∀ y' ∈ P.liftDom,
      ‖P.liftG y - P.liftG y'‖ ≤ LG * ‖y - y'‖)
    (params : IpluxParams) (yk vk : YSpace V d pTilde)
    (uk zk : USpace V mTilde pTilde) (qk : QSpace V P.V_in pTilde pS)
    (hyk : yk ∈ P.liftDom) (hq : QSpace.le 0 (qk + P.liftG yk)) :
    ∃! yNew : YSpace V d pTilde,
      yNew ∈ P.liftDom ∧ IsMinOn (P.ipluxObjReal WA params yk vk uk zk qk) P.liftDom yNew := by
  obtain ⟨LG, hLG_nn, hG_lip_bound⟩ := hG_lip
  have hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤} := fun i ↦ TauCeti.convex_setOf_ne_top (hepi i)
  have hh : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal) :=
    fun i ↦ TauCeti.convexOn_toReal (hepi i) (hbot i)
  have hstrong := P.strongConvexOn_ipluxObjReal WA hbot hdom hh hg_conv hgS_conv params
    yk vk uk zk qk hq
  have hμ_pos : 0 < params.alpha + params.gamma * params.lam ^ 2 := by
    linarith [params.alpha_pos, mul_pos params.gamma_pos (sq_pos_of_pos params.lam_pos)]
  let φ : YSpace V d pTilde → EReal := P.ipluxObj WA params yk vk uk zk qk
  have hφ_conv : Convex ℝ {p : YSpace V d pTilde × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    intro ⟨y₁, r₁⟩ hp₁ ⟨y₂, r₂⟩ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, φ, SeparatedProblem.ipluxObj_def, Prod.fst_add,
      Prod.snd_add] at hp₁ hp₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · simp only [zero_add, zero_smul] at hab ⊢; subst hab; simpa using hp₂
    · rcases eq_or_lt_of_le hb with rfl | _
      · simp only [add_zero, zero_smul] at hab ⊢; subst hab; simpa using hp₁
      · have hy₁ : y₁ ∈ P.liftDom := by
          by_contra hnot
          have htop : P.liftH y₁ = ⊤ := not_not.1 (mt (P.liftH_ne_top_iff hbot y₁).1 hnot)
          rw [htop, EReal.coe_add_top] at hp₁; exact (EReal.coe_lt_top _).not_ge hp₁
        have hy₂ : y₂ ∈ P.liftDom := by
          by_contra hnot
          have htop : P.liftH y₂ = ⊤ := not_not.1 (mt (P.liftH_ne_top_iff hbot y₂).1 hnot)
          rw [htop, EReal.coe_add_top] at hp₂; exact (EReal.coe_lt_top _).not_ge hp₂
        have hy' : a • y₁ + b • y₂ ∈ P.liftDom := hstrong.1 hy₁ hy₂ ha hb hab
        have hp1' : P.ipluxObjReal WA params yk vk uk zk qk y₁ ≤ r₁ := by
          rwa [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot y₁).2 hy₁) (P.liftH_ne_bot hbot y₁),
            ← EReal.coe_add, ← P.ipluxObjReal_def, EReal.coe_le_coe_iff] at hp₁
        have hp2' : P.ipluxObjReal WA params yk vk uk zk qk y₂ ≤ r₂ := by
          rwa [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot y₂).2 hy₂) (P.liftH_ne_bot hbot y₂),
            ← EReal.coe_add, ← P.ipluxObjReal_def, EReal.coe_le_coe_iff] at hp₂
        have hconv_real := (hstrong.convexOn fun r ↦
          mul_nonneg (div_nonneg hμ_pos.le (by norm_num)) (sq_nonneg r)).2 hy₁ hy₂ ha hb hab
        change ↑(P.ipluxSmoothPart WA params yk vk uk zk qk (a • y₁ + b • y₂)) +
          P.liftH (a • y₁ + b • y₂) ≤ ↑(a • r₁ + b • r₂)
        rw [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot _).2 hy') (P.liftH_ne_bot hbot _),
          ← EReal.coe_add, ← P.ipluxObjReal_def, EReal.coe_le_coe_iff]
        change P.ipluxObjReal WA params yk vk uk zk qk (a • y₁ + b • y₂) ≤ a * r₁ + b * r₂
        simp only [smul_eq_mul] at hconv_real
        nlinarith only [hconv_real, hp1', hp2', ha, hb]
  have haff_h : ∀ i : V, ∃ (a : StrongDual ℝ (EuclideanSpace ℝ (Fin (d i)))) (b : ℝ),
      ∀ x, P.h i x ≠ ⊤ → a x + b ≤ (P.h i x).toReal := fun i ↦
    affine_lower_bound_of_lsc_convex (hbot i) (hepi i) (hlsc i)
      (P.mem_liftDom_iff.1 hyk i)
  choose a_h b_h ha_h using haff_h
  let projX : ∀ i : V, YSpace V d pTilde →L[ℝ] EuclideanSpace ℝ (Fin (d i)) := fun i ↦
    { toFun := fun z ↦ yToX z i
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul]
      cont := (PiLp.continuous_apply 2 _ i).comp yToX.continuous }
  let a_sum : YSpace V d pTilde →L[ℝ] ℝ := ∑ i : V, (a_h i).comp (projX i)
  let b_sum : ℝ := ∑ i : V, b_h i
  have hH_aff : ∀ y ∈ P.liftDom, a_sum y + b_sum ≤ (P.liftH y).toReal := fun y hy ↦ by
    rw [P.liftH_toReal_eq_sum hbot hy]
    simp only [a_sum, b_sum, sum_apply, ContinuousLinearMap.comp_apply,
      projX, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ ha_h i _ (P.mem_liftDom_iff.1 hy i)
  obtain ⟨C₁, C₂, hC1_nn, hC2_nn, h_sm_lb⟩ :=
    smoothPart_lower_bound P WA ⟨LG, hLG_nn, hG_lip_bound⟩ params yk vk uk zk qk hyk
  have hH_lsc : LowerSemicontinuous P.liftH := lowerSemicontinuous_liftH P hbot hlsc
  have hφ_lsc : LowerSemicontinuous φ := by
    intro y a ha
    by_cases hy : y ∈ P.liftDom
    · have hreal_lt : a < (P.ipluxObjReal WA params yk vk uk zk qk y : EReal) := by
        rwa [← P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hy]
      obtain ⟨r, har, hr_lt⟩ := ereal_lt_coe_witness hreal_lt
      let δ := P.ipluxObjReal WA params yk vk uk zk qk y - r
      have hδ_pos : 0 < δ := sub_pos.2 hr_lt
      have hsm_cont : ContinuousOn (P.ipluxSmoothPart WA params yk vk uk zk qk) P.liftDom := by
        have hG_cont : ContinuousOn P.liftG P.liftDom := by
          rw [Metric.continuousOn_iff]
          intro z hz ε hε
          refine ⟨ε / (LG + 1), by positivity, fun z' hz' hdist ↦ ?_⟩
          have h1 := hG_lip_bound z' hz' z hz
          rw [dist_eq_norm] at hdist ⊢
          calc ‖P.liftG z' - P.liftG z‖ ≤ LG * ‖z' - z‖ := h1
            _ ≤ LG * (ε / (LG + 1)) := mul_le_mul_of_nonneg_left hdist.le hLG_nn
            _ < (LG + 1) * (ε / (LG + 1)) :=
                mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
            _ = ε := mul_div_cancel₀ ε (by positivity)
        exact P.continuousOn_ipluxSmoothPart WA params yk vk uk zk qk hG_cont
      obtain ⟨ε, hε, hU_sub⟩ := Metric.continuousOn_iff.1 hsm_cont y hy (δ / 2) (by positivity)
      have hU_nhds : Metric.ball y ε ∈ 𝓝 y := Metric.ball_mem_nhds y hε
      have hH_ev : ∀ᶠ y' in 𝓝 y, (((P.liftH y).toReal - δ / 2 : ℝ) : EReal) < P.liftH y' :=
        hH_lsc y (((P.liftH y).toReal - δ / 2 : ℝ) : EReal) <| by
          change (((P.liftH y).toReal - δ / 2 : ℝ) : EReal) < P.liftH y
          conv_rhs => rw [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot y).2 hy)
            (P.liftH_ne_bot hbot y)]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [hU_nhds, hH_ev] with y' hy'U hy'H
      dsimp only [φ]
      by_cases hy'D : y' ∈ P.liftDom
      · rw [P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hy'D]
        have hsm_diff := hU_sub y' hy'D (Metric.mem_ball.1 hy'U)
        have hsm_gt : P.ipluxSmoothPart WA params yk vk uk zk qk y - δ / 2 <
            P.ipluxSmoothPart WA params yk vk uk zk qk y' := by
          linarith only [abs_lt.1 (Real.dist_eq _ _ ▸ hsm_diff)]
        conv at hy'H => rhs; rw [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot y').2 hy'D)
          (P.liftH_ne_bot hbot y')]
        rw [EReal.coe_lt_coe_iff] at hy'H
        have htot : r < P.ipluxObjReal WA params yk vk uk zk qk y' := by
          have hdef1 := P.ipluxObjReal_def WA params yk vk uk zk qk y
          have hdef2 := P.ipluxObjReal_def WA params yk vk uk zk qk y'
          dsimp only [δ] at hsm_gt hy'H
          linarith only [hdef1, hdef2, hsm_gt, hy'H]
        exact har.trans (EReal.coe_lt_coe_iff.2 htot)
      · rw [P.ipluxObj_eq_top_of_notMem WA hbot params yk vk uk zk qk hy'D]
        exact lt_of_lt_of_le har le_top
    · dsimp only [φ] at ha
      rw [P.ipluxObj_eq_top_of_notMem WA hbot params yk vk uk zk qk hy] at ha
      have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
      obtain ⟨r, har⟩ : ∃ r : ℝ, a < (r : EReal) := by
        by_cases hab : a = ⊥
        · subst hab; exact ⟨0, EReal.bot_lt_coe 0⟩
        · have hcoe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal ha_ne_top hab
          refine ⟨a.toReal + 1, ?_⟩
          conv_lhs => rw [← hcoe]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
      let R : ℝ := ‖y - yk‖ + 1
      let M : ℝ := C₁ * R + C₂
      have hH_ev : ∀ᶠ y' in 𝓝 y, ((r + M : ℝ) : EReal) < P.liftH y' :=
        hH_lsc y ((r + M : ℝ) : EReal) <| by
          change ((r + M : ℝ) : EReal) < P.liftH y
          have htop : P.liftH y = ⊤ := not_not.1 (mt (P.liftH_ne_top_iff hbot y).1 hy)
          rw [htop]; exact EReal.coe_lt_top _
      filter_upwards [Metric.ball_mem_nhds y zero_lt_one, hH_ev] with y' hy'B hy'H
      dsimp only [φ]
      by_cases hy'D : y' ∈ P.liftDom
      · have hdist : ‖y' - yk‖ ≤ R := by
          calc ‖y' - yk‖ = ‖(y' - y) + (y - yk)‖ := by congr 1; abel
            _ ≤ ‖y' - y‖ + ‖y - yk‖ := norm_add_le _ _
            _ ≤ 1 + ‖y - yk‖ := by
                have hd : ‖y' - y‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy'B
                linarith only [hd]
            _ = R := by dsimp only [R]; ring
        have hsm_ge : -M ≤ P.ipluxSmoothPart WA params yk vk uk zk qk y' := by
          have h1 := h_sm_lb y' hy'D
          have hsq_nn : 0 ≤ (params.alpha / 2) * ‖y' - yk‖ ^ 2 :=
            mul_nonneg (div_nonneg params.alpha_pos.le (by norm_num)) (sq_nonneg _)
          have hC1_le : C₁ * ‖y' - yk‖ ≤ C₁ * R := mul_le_mul_of_nonneg_left hdist hC1_nn
          dsimp only [M]; linarith only [h1, hsq_nn, hC1_le]
        rw [P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hy'D]
        have hdef := P.ipluxObjReal_def WA params yk vk uk zk qk y'
        rw [← EReal.coe_toReal ((P.liftH_ne_top_iff hbot y').2 hy'D) (P.liftH_ne_bot hbot y'),
          EReal.coe_lt_coe_iff] at hy'H
        exact har.trans (EReal.coe_lt_coe_iff.2 (by linarith only [hdef, hsm_ge, hy'H]))
      · rw [P.ipluxObj_eq_top_of_notMem WA hbot params yk vk uk zk qk hy'D]
        exact lt_of_lt_of_le har le_top
  have hcoerc : TauCeti.IsNormCoercive φ := by
    let D₁ : ℝ := C₁ + ‖a_sum‖
    let D₂ : ℝ := C₂ + ‖a_sum‖ * ‖yk‖ + |b_sum|
    let β : ℝ := D₂ + (params.alpha / 4) * ‖yk‖ ^ 2 + 2 * D₁ ^ 2 / params.alpha
    refine TauCeti.isNormCoercive_of_rpow_norm_le (α := params.alpha / 8) (β := β) (p := 2)
      (by linarith [params.alpha_pos]) (by norm_num) fun y ↦ ?_
    dsimp only [φ]
    by_cases hy : y ∈ P.liftDom
    · rw [P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hy, EReal.coe_le_coe_iff,
        show (‖y‖ ^ (2 : ℝ)) = ‖y‖ ^ (2 : ℕ) by simp]
      have ha_lb : -‖a_sum‖ * ‖y - yk‖ - ‖a_sum‖ * ‖yk‖ - |b_sum| ≤ (P.liftH y).toReal := by
        have ha_cs : |a_sum (y - yk)| ≤ ‖a_sum‖ * ‖y - yk‖ := a_sum.le_opNorm _
        have ha_yk : |a_sum yk| ≤ ‖a_sum‖ * ‖yk‖ := a_sum.le_opNorm _
        have hsplit : a_sum y = a_sum (y - yk) + a_sum yk := by rw [← map_add, sub_add_cancel]
        linarith only [hH_aff y hy, ha_cs, ha_yk, hsplit, neg_abs_le (a_sum (y - yk)),
          neg_abs_le (a_sum yk), neg_abs_le b_sum]
      have htot : (params.alpha / 2) * ‖y - yk‖ ^ 2 - D₁ * ‖y - yk‖ - D₂ ≤
          P.ipluxObjReal WA params yk vk uk zk qk y := by
        have hdef := P.ipluxObjReal_def WA params yk vk uk zk qk y
        have hsm := h_sm_lb y hy
        dsimp only [D₁, D₂]
        linarith only [hdef, hsm, ha_lb]
      have hnorm_sq : ‖y‖ ^ 2 / 2 - ‖yk‖ ^ 2 ≤ ‖y - yk‖ ^ 2 := by
        have htri : ‖y‖ ≤ ‖y - yk‖ + ‖yk‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - yk) yk
        nlinarith only [htri, sq_nonneg (‖y - yk‖ - ‖yk‖), norm_nonneg y, norm_nonneg yk,
          norm_nonneg (y - yk)]
      have hα_pos : 0 < params.alpha := params.alpha_pos
      have hα_part1 : (params.alpha / 8) * ‖y‖ ^ 2 - (params.alpha / 4) * ‖yk‖ ^ 2 ≤
          (params.alpha / 4) * ‖y - yk‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hnorm_sq
          (by linarith only [hα_pos] : 0 ≤ params.alpha / 4)
        linarith only [hm]
      have hquad_compl : 0 ≤ (params.alpha / 8) * ‖y - yk‖ ^ 2 - D₁ * ‖y - yk‖ +
          2 * D₁ ^ 2 / params.alpha := by
        have hsq : 0 ≤ (params.alpha / 8) * (‖y - yk‖ - 4 * D₁ / params.alpha) ^ 2 := by positivity
        have hid : (params.alpha / 8) * (‖y - yk‖ - 4 * D₁ / params.alpha) ^ 2 =
            (params.alpha / 8) * ‖y - yk‖ ^ 2 - D₁ * ‖y - yk‖ + 2 * D₁ ^ 2 / params.alpha := by
          field_simp [hα_pos.ne']; ring
        linarith only [hsq, hid]
      have hrem_nn : 0 ≤ (params.alpha / 8) * ‖y - yk‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hβ : β = D₂ + (params.alpha / 4) * ‖yk‖ ^ 2 + 2 * D₁ ^ 2 / params.alpha := rfl
      linarith only [htot, hα_part1, hquad_compl, hrem_nn, hβ]
    · rw [P.ipluxObj_eq_top_of_notMem WA hbot params yk vk uk zk qk hy]
      exact le_top
  obtain ⟨yNew, -, hmin_univ, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    Set.univ_nonempty isClosed_univ convex_univ hφ_conv hφ_lsc
    (Or.inr (TauCeti.isNormCoerciveOn_univ.2 hcoerc))
  have hyNew : yNew ∈ P.liftDom := by
    by_contra hnot
    have hle : P.ipluxObj WA params yk vk uk zk qk yNew ≤
        P.ipluxObj WA params yk vk uk zk qk yk := hmin_univ (Set.mem_univ yk)
    rw [P.ipluxObj_eq_top_of_notMem WA hbot params yk vk uk zk qk hnot,
      P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hyk] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  have hmin_dom := (P.isMinOn_ipluxObj_iff_isMinOn_ipluxObjReal WA hbot params yk vk uk zk qk
    hyNew).1 hmin_univ
  refine ⟨yNew, ⟨hyNew, hmin_dom⟩, fun y' ⟨hy', hmin'⟩ ↦ ?_⟩
  exact PaperLib.Optimization.eq_of_isMinOn_strongConvexOn hstrong hμ_pos hy' hmin' hyNew hmin_dom

end PrimalStepWellPosed

/-! ### 2. Centralized IPLUX Sequence (`ssec:alg`, `(22)`) -/

section CentralizedIPLUX

private lemma qSpace_zero_le_max_add {V : Type*} {V_in : Finset V} {pTilde : ℕ}
    {pS : V → ℕ} [DecidablePred (· ∈ V_in)] (a b : QSpace V V_in pTilde pS) :
    QSpace.le 0 (QSpace.max (-a) b + a) := by
  refine QSpace.le_iff.2 fun i ↦ ⟨coordLE_iff.2 fun ℓ ↦ ?_, coordLE_iff.2 fun ℓ ↦ ?_⟩
  · have h := le_max_left (-(a i).fst.ofLp ℓ) ((b i).fst.ofLp ℓ)
    have h0 : ((0 : QSpace V V_in pTilde pS) i).fst.ofLp ℓ = 0 := by simp
    have h1 : ((QSpace.max (-a) b + a) i).fst.ofLp ℓ =
        max (-(a i).fst.ofLp ℓ) ((b i).fst.ofLp ℓ) + (a i).fst.ofLp ℓ := by
      simp
    rw [h0, h1]
    linarith
  · have h := le_max_left (-(a i).snd.ofLp ℓ) ((b i).snd.ofLp ℓ)
    have h0 : ((0 : QSpace V V_in pTilde pS) i).snd.ofLp ℓ = 0 := by simp
    have h1 : ((QSpace.max (-a) b + a) i).snd.ofLp ℓ =
        max (-(a i).snd.ofLp ℓ) ((b i).snd.ofLp ℓ) + (a i).snd.ofLp ℓ := by
      simp
    rw [h0, h1]
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Trajectory generated by centralized IPLUX (`ssec:alg`, `nonseparable_JL08_arxiv.tex:476`),
combining `(22)` (`eq:finalupdatey`), `(8)` (`eq:sparsetildevupdate`), `(19)`
(`eq:relationofdualandprimal`), `(18)` (`eq:pextrazupdate`), and `(21)` (`eq:virtualqueueq`). -/
structure SeparatedProblem.IsIpluxSeq {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (y v : ℕ → YSpace V d pTilde)
    (u z : ℕ → USpace V mTilde pTilde) (q : ℕ → QSpace V P.V_in pTilde pS) : Prop where
  y0_dom : y 0 ∈ P.liftDom
  v0_range : v 0 ∈ P.sparseB.adjoint.range
  z0_eq : z 0 = params.rho • WA.HMat mTilde pTilde (u 0)
  q0_eq : q 0 = QSpace.max (-P.liftG (y 0)) 0
  y_step : ∀ k : ℕ, y (k + 1) ∈ P.liftDom ∧
    IsMinOn (P.ipluxObjReal WA params (y k) (v k) (u k) (z k) (q k)) P.liftDom (y (k + 1))
  v_step : ∀ k : ℕ,
    v (k + 1) = v k + params.gamma • P.sparseB.adjoint (P.sparseB (y (k + 1)) - P.sparseC)
  u_step : ∀ k : ℕ,
    u (k + 1) = WA.WMat mTilde pTilde (u k) +
      params.rho⁻¹ • (P.denseB (y (k + 1)) - P.denseC - z k)
  z_step : ∀ k : ℕ, z (k + 1) = z k + params.rho • WA.HMat mTilde pTilde (u (k + 1))
  q_step : ∀ k : ℕ, q (k + 1) = QSpace.max (-P.liftG (y (k + 1))) (q k + P.liftG (y (k + 1)))

theorem SeparatedProblem.IsIpluxSeq.y_mem_liftDom {G : SimpleGraph V} {WA : WeightMatrixAssm V G}
    {params : IpluxParams} {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    y k ∈ P.liftDom := by
  cases k with
  | zero => exact hseq.y0_dom
  | succ k => exact (hseq.y_step k).1

theorem SeparatedProblem.IsIpluxSeq.v_mem_range {G : SimpleGraph V} {WA : WeightMatrixAssm V G}
    {params : IpluxParams} {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    v k ∈ P.sparseB.adjoint.range := by
  induction k with
  | zero => exact hseq.v0_range
  | succ k ih =>
    rw [hseq.v_step k]
    exact Submodule.add_mem _ ih
      (Submodule.smul_mem _ _ ⟨P.sparseB (y (k + 1)) - P.sparseC, rfl⟩)

theorem SeparatedProblem.IsIpluxSeq.q_nonneg_add_G {G : SimpleGraph V} {WA : WeightMatrixAssm V G}
    {params : IpluxParams} {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (k : ℕ) :
    QSpace.le 0 (q k + P.liftG (y k)) := by
  cases k with
  | zero =>
    rw [hseq.q0_eq]
    exact qSpace_zero_le_max_add _ _
  | succ k =>
    rw [hseq.q_step k]
    exact qSpace_zero_le_max_add _ _

/-- Existence of the IPLUX sequence from any admissible initialization `(y₀, v₀, u₀)`. -/
theorem SeparatedProblem.exists_isIpluxSeq {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hepi : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin (d i)) × ℝ | P.h i p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ i, LowerSemicontinuous (P.h i))
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (hG_lip : ∃ LG ≥ 0, ∀ y ∈ P.liftDom, ∀ y' ∈ P.liftDom,
      ‖P.liftG y - P.liftG y'‖ ≤ LG * ‖y - y'‖)
    (params : IpluxParams) {y0 v0 : YSpace V d pTilde} (hy0 : y0 ∈ P.liftDom)
    (hv0 : v0 ∈ P.sparseB.adjoint.range) (u0 : USpace V mTilde pTilde) :
    ∃ (y v : ℕ → YSpace V d pTilde) (u z : ℕ → USpace V mTilde pTilde)
      (q : ℕ → QSpace V P.V_in pTilde pS),
      y 0 = y0 ∧ v 0 = v0 ∧ u 0 = u0 ∧ P.IsIpluxSeq WA params y v u z q := by
  let State := {st : YSpace V d pTilde × YSpace V d pTilde × USpace V mTilde pTilde ×
      USpace V mTilde pTilde × QSpace V P.V_in pTilde pS //
      st.1 ∈ P.liftDom ∧ QSpace.le 0 (st.2.2.2.2 + P.liftG st.1)}
  let hstep : State → State := fun ⟨⟨yk, vk, uk, zk, qk⟩, hyk, hqk⟩ ↦
    let hEx := P.existsUnique_isMinOn_ipluxObj WA hbot hepi hlsc hg_conv hgS_conv hG_lip
      params yk vk uk zk qk hyk hqk
    let yNew := Classical.choose hEx.exists
    have hyNew := Classical.choose_spec hEx.exists
    let vNew := vk + params.gamma • P.sparseB.adjoint (P.sparseB yNew - P.sparseC)
    let uNew := WA.WMat mTilde pTilde uk + params.rho⁻¹ • (P.denseB yNew - P.denseC - zk)
    let zNew := zk + params.rho • WA.HMat mTilde pTilde uNew
    let qNew := QSpace.max (-P.liftG yNew) (qk + P.liftG yNew)
    ⟨(yNew, vNew, uNew, zNew, qNew), hyNew.1, qSpace_zero_le_max_add _ _⟩
  let q0 := QSpace.max (-P.liftG y0) 0
  have hq0_nn : QSpace.le 0 (q0 + P.liftG y0) := qSpace_zero_le_max_add _ _
  let st0 : State := ⟨(y0, v0, u0, params.rho • WA.HMat mTilde pTilde u0, q0), hy0, hq0_nn⟩
  let traj : ℕ → State := Nat.rec st0 fun _ st ↦ hstep st
  refine ⟨fun k ↦ (traj k).1.1, fun k ↦ (traj k).1.2.1, fun k ↦ (traj k).1.2.2.1,
    fun k ↦ (traj k).1.2.2.2.1, fun k ↦ (traj k).1.2.2.2.2, rfl, rfl, rfl,
    ⟨hy0, hv0, rfl, rfl, fun k ↦ ?_, fun k ↦ rfl, fun k ↦ rfl, fun k ↦ rfl, fun k ↦ rfl⟩⟩
  exact Classical.choose_spec
    (P.existsUnique_isMinOn_ipluxObj WA hbot hepi hlsc hg_conv hgS_conv hG_lip params
      (traj k).1.1 (traj k).1.2.1 (traj k).1.2.2.1 (traj k).1.2.2.2.1 (traj k).1.2.2.2.2
      (traj k).2.1 (traj k).2.2).exists

end CentralizedIPLUX

end Papers.arxiv_2102_12989
