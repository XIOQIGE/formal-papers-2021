module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.LocalTreeCoupling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Exploration Tree Coupling and Balanced-Fiber Small-Component Sandwich

This module proves the finite-horizon coupling between balanced-matching `StubState` fibers and
`treeEvalProb (shiftedNatSizeBias D)`, together with the Phase 2 exit bound and balanced-fiber
small-component sandwich used in Section 4.4 of Ivan Kryven and Rik Versendaal, *Giant component
in the configuration model under geometric constraints* (`arXiv:2108.04112`), under standard Lean
axioms:

1. **One-step offspring law coupling & backward tree induction**:
   `exists_one_step_offspring_bounds` and `exploreClean_fiber_treeEvalProb_diff_le` establish a
   uniform finite-horizon coupling between balanced-matching `StubState` fibers and
   `treeEvalProb (shiftedNatSizeBias D)`.
2. **Phase 2 exit & balanced-fiber sandwich**:
   `fiber_smallComponent_sandwich` and `emptyStubState_extinct_partition` bound small-component
   probabilities starting from any bounded initial exploration state `st_init`.

## Main declarations

- `Papers.arxiv_2108_04112.exists_one_step_offspring_bounds`
- `Papers.arxiv_2108_04112.exploreClean_fiber_treeEvalProb_diff_le`
- `Papers.arxiv_2108_04112.fiber_smallComponent_sandwich`
- `Papers.arxiv_2108_04112.emptyStubState_extinct_partition`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.4 ``).
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. General Helpers and One-Step Offspring Law Coupling -/

section OneStepCoupling

private lemma rolloverGen_V_seen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : st.rolloverGen.V_seen = st.V_seen := by
  rw [StubState.rolloverGen_def]; split_ifs <;> rfl

private lemma card_halfEdge_filter_vertex_local {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (S : Finset (CompartmentVertex d k m)) :
    #(Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1 ∈ S)) = ∑ x ∈ S, deg x := by
  let T := S.sigma fun x ↦ (Finset.univ : Finset (Fin (deg x)))
  have himg : Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1 ∈ S) =
      T.image fun p ↦ ⟨p.1, p.2⟩ := by
    ext ⟨x, r⟩; simp [T]
  rw [himg, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl),
    Finset.card_sigma]
  simp

theorem hm_top_of_hkmn_poly {d : ℕ} {k m : ℕ → ℕ}
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
  obtain ⟨κ, hκ⟩ := hm_poly
  have hrat : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ) := by
    filter_upwards [hkmn.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn; rw [Real.dist_eq, abs_lt] at hn; linarith
  have hpol := hκ.eventually (gt_mem_nhds one_pos)
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨N, hN⟩ := (hrat.and (hpol.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop
    ((max M 1) ^ κ)))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hgt, hdiv1, hbig⟩
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by
    by_contra hle; have h0 : (m n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    simp [h0] at hgt; linarith
  have hlt_pow : (max M 1) ^ κ < (m n : ℝ) ^ κ :=
    hbig.trans ((div_lt_one (pow_pos hm_pos κ)).mp hdiv1)
  by_contra hltM
  exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((not_le.mp hltM).le.trans (le_max_left M 1)) κ) hlt_pow

theorem integral_natCast_pos_of_super {D : Measure ℕ}
    (hInt1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) :
    0 < ∫ r : ℕ, (r : ℝ) ∂D :=
  (integral_nonneg fun _ ↦ Nat.cast_nonneg _).lt_of_ne' fun hz ↦
    hsuper.ne' (integral_eq_zero_of_ae (by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _) hInt1).mp hz]
        with r hr; simp [hr]))

private lemma mul_pair_bds {R q Z lo hi eR eC E : ℝ}
    (hE : 0 ≤ E) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1)
    (hhi0 : 0 ≤ hi) (hhi1 : hi ≤ 1)
    (heR : 0 ≤ eR) (heC : 0 ≤ eC) (hR_lo : Z - eR ≤ R) (hR_hi : R ≤ Z + eR)
    (hq_lo : (lo - eC) * E ≤ q) (hq_hi : q ≤ (hi + eC) * E) :
    (Z * lo - (eC + eR)) * E ≤ R * q ∧ R * q ≤ (Z * hi + (eC + eR)) * E := by
  have hReC : R * eC * E ≤ eC * E :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left heC hR1) hE
  have heRhi : eR * hi * E ≤ eR * E :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right heR hhi1) hE
  have heRlo : eR * lo * E ≤ eR * E :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right heR hlo1) hE
  constructor
  · have h1 : R * (lo - eC) * E ≤ R * q := by nlinarith only [hR0, hq_lo]
    have h2 : (Z - eR) * lo * E ≤ R * lo * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_lo hlo0) hE
    nlinarith only [h1, h2, hReC, heRlo]
  · have h1 : R * q ≤ R * (hi + eC) * E := by nlinarith only [hR0, hq_hi]
    have h2 : R * hi * E ≤ (Z + eR) * hi * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_hi hhi0) hE
    nlinarith only [h1, h2, hReC, heRhi]

private lemma card_unexposedComp_eq {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (A : Finset (SimpleGraph.HalfEdge deg)) (j : CompartmentIdx d k) :
    2 * halfTotalDeg deg j = (#(unexposedComp A j) : ℝ) + (#(A.filter (·.1.1 = j)) : ℝ) := by
  have hpart : #(Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1.1 = j)) =
      #(unexposedComp A j) + #(A.filter (·.1.1 = j)) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (mem_unexposedComp.mp hu1).2 (Finset.mem_filter.mp hu2).1)]
    congr 1; ext u; simp [mem_unexposedComp]; tauto
  rw [← card_halfEdge_compartment_eq]; exact_mod_cast hpart

private lemma one_step_offspring_bounds_at_n {d k m : ℕ} (hd : 1 ≤ d) [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {D : Measure ℕ}
    (hInt1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (hk3 : 3 ≤ k) (hm_pos : 0 < (m : ℝ)) (J V_cap A_cap : ℕ) (hJ : 1 ≤ J)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1) {δ_err η₁ η₂ err_Z err_comp_cap : ℝ}
    (hη₁ : η₁ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hη₂ : 0 < η₂) (herr_cc : 0 ≤ err_comp_cap)
    (herrZ_1 : η₁ / (1 - η₁) + η₂ / ((1 - η₁) * (∫ r : ℕ, (r : ℝ) ∂D)) ≤ err_Z)
    (herrZ_2 : η₁ / (1 + η₁) + η₂ / ((1 + η₁) * (∫ r : ℕ, (r : ℝ) ∂D)) ≤ err_Z)
    (herr_sum : (J : ℝ) * (2 * (d : ℝ) + 1) * (err_comp_cap + err_Z) ≤ δ_err)
    (hm_A : (A_cap : ℝ) + 1 ≤ (η₁ * (∫ r : ℕ, (r : ℝ) ∂D) / 2) * (m : ℝ))
    (hm_V : 1 + (A_cap : ℝ) + (J : ℝ) * (V_cap : ℝ) ≤ (η₂ / 2) * (m : ℝ))
    (hm_comp : (A_cap : ℝ) ≤ err_comp_cap * ((∫ r : ℕ, (r : ℝ) ∂D) / 2) * (m : ℝ))
    (hN₁ : ∀ i r, |(degCount deg i r : ℝ) / (m : ℝ) - D.real {r}| ≤ η₂ / (2 * (J : ℝ)))
    (hN₂ : ∀ i, |halfTotalDeg deg i / (m : ℝ) - (∫ r : ℕ, (r : ℝ) ∂D) / 2| ≤
      η₁ * (∫ r : ℕ, (r : ℝ) ∂D) / 4)
    {st : StubState deg} (hinv : StubInv st) (hVs : #st.V_seen ≤ V_cap)
    (hAs : #st.A ≤ A_cap) (hq : 0 < st.totalQueue) :
    let h' := st.rolloverGen.Q_cur.head (rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq)
    let μ := compartmentModelMeasure deg
    let E₁ := {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ}
    ∑ c ∈ Finset.range J,
      |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
        (shiftedNatSizeBias D).real {c} * μ.real E₁| ≤
      (2 * (d : ℝ) * θ₁ + δ_err) * μ.real E₁ := by
  intro h' μ E₁
  let Z := shiftedNatSizeBias D
  let μ_D := ∫ r : ℕ, (r : ℝ) ∂D
  let B_R : ℝ := 2 * (d : ℝ) + 1
  let i := h'.1.1
  have hμD_ne : μ_D ≠ 0 := hμD_pos.ne'
  have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  have h1mη : 0 < 1 - η₁ := by linarith only [hη₁.2]
  have h1pη : 0 < 1 + η₁ := by linarith only [hη₁.1]
  have hh'_un : h' ∈ unexposedComp st.A i := mem_unexposedComp.mpr ⟨rfl, by
    simpa [StubState.rolloverGen_A] using hinv.rolloverGen.A_disj_Q_cur h' (List.head_mem _)⟩
  have hh'_not_A : h' ∉ st.A := (mem_unexposedComp.mp hh'_un).2
  have hA_le : (#st.A : ℝ) ≤ A_cap := Nat.cast_le.mpr hAs
  have hhalf_bds (j : CompartmentIdx d k) :
      (1 - η₁ / 2) * μ_D * (m : ℝ) ≤ 2 * halfTotalDeg deg j ∧
      2 * halfTotalDeg deg j ≤ (1 + η₁ / 2) * μ_D * (m : ℝ) := by
    have h2 := abs_le.mp (hN₂ j)
    have hlo : μ_D / 2 - η₁ * μ_D / 4 ≤ halfTotalDeg deg j / (m : ℝ) := by linarith only [h2.1]
    have hhi : halfTotalDeg deg j / (m : ℝ) ≤ μ_D / 2 + η₁ * μ_D / 4 := by linarith only [h2.2]
    rw [le_div_iff₀ hm_pos] at hlo; rw [div_le_iff₀ hm_pos] at hhi
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hunComp_half : (μ_D / 2) * (m : ℝ) ≤ (#(unexposedComp st.A i) : ℝ) := by
    have hcast := card_unexposedComp_eq st.A i
    have hAf : (#(st.A.filter (·.1.1 = i)) : ℝ) ≤ A_cap :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hA_le
    have h12 : (1 / 2 : ℝ) ≤ 1 - η₁ := by linarith only [hη₁.2]
    nlinarith only [(hhalf_bds i).1, hcast, hAf, hm_A, hμD_pos, hm_pos, h12]
  have hunComp_pos : 0 < (#(unexposedComp st.A i) : ℝ) :=
    lt_of_lt_of_le (mul_pos (half_pos hμD_pos) hm_pos) hunComp_half
  have hunComp_le : (#(unexposedComp st.A i) : ℝ) ≤ 2 * halfTotalDeg deg i := by
    rw [← card_halfEdge_compartment_eq]; exact_mod_cast Finset.card_le_card fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_unexposedComp.mp hu).1⟩
  have hunDest_bds (j : CompartmentIdx d k) :
      (1 - η₁) * μ_D * (m : ℝ) ≤ (#(unexposedDest st.A h' j) : ℝ) ∧
      (#(unexposedDest st.A h' j) : ℝ) ≤ (1 + η₁) * μ_D * (m : ℝ) ∧
      (μ_D / 2) * (m : ℝ) ≤ (#(unexposedDest st.A h' j) : ℝ) := by
    have hpart : #(Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1.1 = j)) ≤
        #(unexposedDest st.A h' j) + #(insert h' st.A) :=
      (Finset.card_le_card fun u hu ↦ by
        simp only [Finset.mem_union, mem_unexposedDest, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and] at hu ⊢; tauto).trans (Finset.card_union_le _ _)
    have hcast : 2 * halfTotalDeg deg j ≤ (#(unexposedDest st.A h' j) : ℝ) + ((A_cap : ℝ) + 1) := by
      rw [← card_halfEdge_compartment_eq]
      have h1 : (#(insert h' st.A) : ℝ) ≤ (A_cap : ℝ) + 1 := by
        exact_mod_cast (Finset.card_insert_le _ _).trans (by omega)
      have h2 : (#(Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1.1 = j)) : ℝ) ≤
          (#(unexposedDest st.A h' j) : ℝ) + (#(insert h' st.A) : ℝ) := by exact_mod_cast hpart
      linarith only [h1, h2]
    have hhi1 : (#(unexposedDest st.A h' j) : ℝ) ≤ 2 * halfTotalDeg deg j := by
      rw [← card_halfEdge_compartment_eq]; exact_mod_cast Finset.card_le_card fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_unexposedDest.mp hu).1⟩
    have hlo : (1 - η₁) * μ_D * (m : ℝ) ≤ (#(unexposedDest st.A h' j) : ℝ) := by
      linarith only [(hhalf_bds j).1, hcast, hm_A]
    have hhi : (#(unexposedDest st.A h' j) : ℝ) ≤ (1 + η₁) * μ_D * (m : ℝ) := by
      nlinarith only [(hhalf_bds j).2, hhi1, hη₁.1, hμD_pos, hm_pos]
    exact ⟨hlo, hhi, by nlinarith only [hlo, hη₁.2, hμD_pos, hm_pos]⟩
  have hcomp_err : (A_cap : ℝ) / (#(unexposedComp st.A i) : ℝ) ≤ err_comp_cap := by
    rw [div_le_iff₀ hunComp_pos]
    exact hm_comp.trans (by
      have := mul_le_mul_of_nonneg_left hunComp_half herr_cc
      nlinarith only [this])
  let q_j (j : CompartmentIdx d k) : ℝ :=
    μ.real {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ ∧
      σ h' ≠ h' ∧ (σ h').1.1 = j}
  have hq_bds (j : CompartmentIdx d k) (hj : j ∈ torusBall i 1) :
      ((1 - θ₁) / B_R - err_comp_cap) * μ.real E₁ ≤ q_j j ∧
      q_j j ≤ ((1 + 2 * (d : ℝ) * θ₁) / B_R + err_comp_cap) * μ.real E₁ := by
    have hij := mem_torusBall_one_iff_areAllowedCompartments.mp hj
    have hge := compartmentModelMeasure_real_agreesOn_bal_dest_ge (deg := deg) (θ := θ₁)
      hh'_un hinv.f_closed hij
    have hle := compartmentModelMeasure_real_agreesOn_bal_dest_le (deg := deg) hk3 (θ := θ₁)
      hh'_un hinv.f_closed hij
    have hlo_f : (1 - θ₁) / B_R - err_comp_cap ≤
        ((1 - θ₁) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) -
          (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ h ∈ st.A)) : ℝ)) /
          #(unexposedComp st.A i) := by
      have h1 : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
          h.1.1 = i ∧ h ∈ st.A)) : ℝ) ≤ A_cap :=
        (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
          (Finset.mem_filter.mp hx).2.2)).trans hA_le
      have h2 : (1 - θ₁) / B_R * (#(unexposedComp st.A i) : ℝ) ≤
          (1 - θ₁) / B_R * (2 * halfTotalDeg deg i) :=
        mul_le_mul_of_nonneg_left hunComp_le (div_nonneg (by linarith only [hθ₁.2]) hBR_pos.le)
      have h3 := (div_le_iff₀ hunComp_pos).mp hcomp_err
      rw [le_div_iff₀ hunComp_pos, sub_mul]
      dsimp only [B_R] at h2 h3 ⊢; linarith only [h1, h2, h3]
    have hhi_f : ((1 + 2 * (d : ℝ) * θ₁) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) /
        #(unexposedComp st.A i)) ≤ (1 + 2 * (d : ℝ) * θ₁) / B_R + err_comp_cap := by
      have hcast := card_unexposedComp_eq st.A i
      have hAf : (#(st.A.filter (·.1.1 = i)) : ℝ) ≤ A_cap :=
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hA_le
      have hc1 : (1 + 2 * (d : ℝ) * θ₁) / B_R ≤ 1 := by
        rw [div_le_one hBR_pos]; dsimp only [B_R]
        nlinarith only [hθ₁.2, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      have hc0 : 0 ≤ (1 + 2 * (d : ℝ) * θ₁) / B_R :=
        div_nonneg (by nlinarith only [hθ₁.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hBR_pos.le
      have h3 := (div_le_iff₀ hunComp_pos).mp hcomp_err
      rw [div_le_iff₀ hunComp_pos, add_mul]
      dsimp only [B_R] at hc0 hc1 ⊢
      nlinarith only [hcast, hAf, hc0, hc1, h3]
    exact ⟨(mul_le_mul_of_nonneg_right hlo_f measureReal_nonneg).trans hge,
      hle.trans (mul_le_mul_of_nonneg_right hhi_f measureReal_nonneg)⟩
  have hterm_c : ∀ c ∈ Finset.range J,
      |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
        Z.real {c} * μ.real E₁| ≤
      (2 * (d : ℝ) * θ₁ * Z.real {c} + B_R * (err_comp_cap + err_Z)) * μ.real E₁ := by
    intro c hc
    have hc_lt : c < J := Finset.mem_range.mp hc
    let S_c (j : CompartmentIdx d k) : Finset (SimpleGraph.HalfEdge deg) :=
      (unexposedDest st.A h' j).filter (fun u ↦ u.1 ∉ st.V_seen ∧ deg u.1 = c + 1)
    have hsplit_ev :
        E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c} =
          ⋃ j ∈ torusBall i 1,
            {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ ∧ σ h' ∈ S_c j} := by
      ext σ; simp only [E₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨hbal, hagr⟩, hne, hnotV, hdeg⟩
        have hallow := (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
        have hinv_σ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
        have hnoA : σ h' ∉ st.A := fun hm ↦ hh'_not_A
          (((hinv_σ h').symm.trans (agreesOn_iff.mp hagr (σ h') hm)) ▸ hinv.f_closed (σ h') hm)
        have hpos_d : 1 ≤ deg (σ h').1 := Fin.pos (σ h').2
        refine ⟨(σ h').1.1, mem_torusBall_one_iff_areAllowedCompartments.mpr
          ((isAllowedPartialMatching_iff.mp hallow).2 h' hne), hbal, hagr,
          Finset.mem_filter.mpr ⟨mem_unexposedDest.mpr ⟨rfl, hnoA, hne⟩, hnotV, by omega⟩⟩
      · rintro ⟨j, -, hbal, hagr, hS⟩
        obtain ⟨hdest, hnotV, hdeg⟩ := Finset.mem_filter.mp hS
        exact ⟨⟨hbal, hagr⟩, (mem_unexposedDest.mp hdest).2.2, hnotV, by omega⟩
    have hdisj_S : (↑(torusBall i 1) : Set (CompartmentIdx d k)).PairwiseDisjoint
        (fun j ↦ {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ ∧
          σ h' ∈ S_c j}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <|
        (mem_unexposedDest.mp (Finset.mem_filter.mp h1.2.2).1).1.symm.trans
          (mem_unexposedDest.mp (Finset.mem_filter.mp h2.2.2).1).1
    rw [hsplit_ev, measureReal_biUnion_finset hdisj_S (fun _ _ ↦ .of_discrete)
      (fun _ _ ↦ measure_ne_top _ _)]
    have hR_bds (j : CompartmentIdx d k) :
        let R := (#(S_c j) : ℝ) / (#(unexposedDest st.A h' j) : ℝ)
        0 ≤ R ∧ R ≤ 1 ∧ Z.real {c} - err_Z ≤ R ∧ R ≤ Z.real {c} + err_Z := by
      intro R
      have hdest_pos : 0 < (#(unexposedDest st.A h' j) : ℝ) :=
        lt_of_lt_of_le (mul_pos (half_pos hμD_pos) hm_pos) (hunDest_bds j).2.2
      have hR_nn : 0 ≤ R := div_nonneg (Nat.cast_nonneg _) hdest_pos.le
      have hR_le1 : R ≤ 1 := (div_le_one hdest_pos).mpr (Nat.cast_le.mpr
        (Finset.card_le_card (Finset.filter_subset _ _)))
      let H_c := Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦
        u.1.1 = j ∧ deg u.1 = c + 1)
      have hHc_card : (#H_c : ℝ) = ((c + 1 : ℕ) : ℝ) * (degCount deg j (c + 1) : ℝ) := by
        let V_c := (compartmentFinset d k m j).filter (fun x ↦ deg x = c + 1)
        rw [show H_c = Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1 ∈ V_c) by
            ext u; simp [H_c, V_c, mem_compartmentFinset],
          card_halfEdge_filter_vertex_local,
          Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
          smul_eq_mul, ← degCount_def]; push_cast; ring
      have hHc_diff : H_c \ S_c j ⊆ insert h' st.A ∪
          Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1 ∈ st.V_seen.filter
            (fun x ↦ deg x = c + 1)) := fun u hu ↦ by
        rw [Finset.mem_sdiff] at hu; obtain ⟨hj_eq, hdeg_eq⟩ := (Finset.mem_filter.mp hu.1).2
        simp only [S_c, Finset.mem_filter, mem_unexposedDest, not_and] at hu
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases huA : u ∈ st.A
        · exact .inl (.inr huA)
        · by_cases huh : u = h'
          · exact .inl (.inl huh)
          · exact .inr ⟨by by_contra hnv; exact hu.2 ⟨hj_eq, huA, huh⟩ hnv hdeg_eq, hdeg_eq⟩
      have hdiff_card : (#H_c : ℝ) ≤
          (#(S_c j) : ℝ) + (1 + (A_cap : ℝ) + (J : ℝ) * (V_cap : ℝ)) := by
        have hV_deg : #(Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦
            u.1 ∈ st.V_seen.filter (fun x ↦ deg x = c + 1))) ≤ J * V_cap := by
          rw [card_halfEdge_filter_vertex_local]
          calc ∑ x ∈ st.V_seen.filter (fun x ↦ deg x = c + 1), deg x
              = ∑ _x ∈ st.V_seen.filter (fun x ↦ deg x = c + 1), (c + 1) :=
                Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
            _ = #(st.V_seen.filter (fun x ↦ deg x = c + 1)) * (c + 1) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ V_cap * J := Nat.mul_le_mul ((Finset.card_filter_le _ _).trans hVs) hc_lt
            _ = J * V_cap := Nat.mul_comm _ _
        have := Finset.card_sdiff_add_card_inter H_c (S_c j)
        have := Finset.card_le_card (Finset.inter_subset_right : H_c ∩ S_c j ⊆ S_c j)
        have := (Finset.card_le_card hHc_diff).trans (Finset.card_union_le _ _)
        have := Finset.card_insert_le h' st.A
        exact_mod_cast (by omega : #H_c ≤ #(S_c j) + (1 + A_cap + J * V_cap))
      have hSc_le_Hc : (#(S_c j) : ℝ) ≤ (#H_c : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ by
          obtain ⟨hdest, -, hdeg⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_unexposedDest.mp hdest).1, hdeg⟩)
      have hZ_eq : ((c + 1 : ℕ) : ℝ) * D.real {c + 1} = μ_D * Z.real {c} := by
        rw [shiftedNatSizeBias_real_singleton_of_integrable hInt1 c]
        change _ = μ_D * (((c + 1 : ℕ) : ℝ) * D.real {c + 1} / μ_D)
        rw [mul_div_cancel₀ _ hμD_pos.ne']
      have hHc_err : |(#H_c : ℝ) / (m : ℝ) - μ_D * Z.real {c}| ≤ η₂ / 2 := by
        rw [hHc_card, mul_div_assoc, ← hZ_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (c + 1))]
        have hc1_le : ((c + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hc_lt
        have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
        exact (mul_le_mul hc1_le (hN₁ j (c + 1)) (abs_nonneg _) hJ_pos.le).trans_eq
          (by field_simp [hJ_pos.ne'])
      have hSc_lo : (μ_D * Z.real {c} - η₂) * (m : ℝ) ≤ (#(S_c j) : ℝ) := by
        have h1 : μ_D * Z.real {c} - η₂ / 2 ≤ (#H_c : ℝ) / (m : ℝ) :=
          by linarith only [(abs_le.mp hHc_err).1]
        rw [le_div_iff₀ hm_pos] at h1; linarith only [h1, hdiff_card, hm_V]
      have hSc_hi : (#(S_c j) : ℝ) ≤ (μ_D * Z.real {c} + η₂) * (m : ℝ) := by
        have h1 : (#H_c : ℝ) / (m : ℝ) ≤ μ_D * Z.real {c} + η₂ / 2 :=
          by linarith only [(abs_le.mp hHc_err).2]
        rw [div_le_iff₀ hm_pos] at h1; nlinarith only [h1, hSc_le_Hc, hη₂, hm_pos]
      have hZ1 : Z.real {c} ≤ 1 := measureReal_le_one
      have hR_hi : R ≤ Z.real {c} + err_Z := by
        have hdiv : R ≤ ((μ_D * Z.real {c} + η₂) * (m : ℝ)) / ((1 - η₁) * μ_D * (m : ℝ)) :=
          div_le_div₀ (by positivity) hSc_hi (mul_pos (mul_pos h1mη hμD_pos) hm_pos)
            (hunDest_bds j).1
        have heq : ((μ_D * Z.real {c} + η₂) * (m : ℝ)) / ((1 - η₁) * μ_D * (m : ℝ)) =
            Z.real {c} / (1 - η₁) + η₂ / ((1 - η₁) * μ_D) := by
          field_simp [hm_pos.ne', hμD_ne, h1mη.ne']
        have hZd : Z.real {c} / (1 - η₁) - Z.real {c} ≤ η₁ / (1 - η₁) := by
          have : Z.real {c} / (1 - η₁) - Z.real {c} = Z.real {c} * (η₁ / (1 - η₁)) := by
            field_simp [h1mη.ne']; ring
          rw [this]; exact mul_le_of_le_one_left (div_nonneg hη₁.1.le h1mη.le) hZ1
        linarith only [hdiv, heq, hZd, herrZ_1]
      have hR_lo : Z.real {c} - err_Z ≤ R := by
        have hZd : Z.real {c} - Z.real {c} / (1 + η₁) ≤ η₁ / (1 + η₁) := by
          have : Z.real {c} - Z.real {c} / (1 + η₁) = Z.real {c} * (η₁ / (1 + η₁)) := by
            field_simp [h1pη.ne']; ring
          rw [this]; exact mul_le_of_le_one_left (div_nonneg hη₁.1.le h1pη.le) hZ1
        by_cases hsign : 0 ≤ μ_D * Z.real {c} - η₂
        · have hdiv : ((μ_D * Z.real {c} - η₂) * (m : ℝ)) / ((1 + η₁) * μ_D * (m : ℝ)) ≤ R :=
            div_le_div₀ (Nat.cast_nonneg _) hSc_lo hdest_pos (hunDest_bds j).2.1
          have heq : ((μ_D * Z.real {c} - η₂) * (m : ℝ)) / ((1 + η₁) * μ_D * (m : ℝ)) =
              Z.real {c} / (1 + η₁) - η₂ / ((1 + η₁) * μ_D) := by
            field_simp [hm_pos.ne', hμD_ne, h1pη.ne']
          linarith only [hdiv, heq, hZd, herrZ_2]
        · have h1 : (μ_D * Z.real {c} - η₂) / ((1 + η₁) * μ_D) < 0 :=
            div_neg_of_neg_of_pos (lt_of_not_ge hsign) (mul_pos h1pη hμD_pos)
          have h2 : (μ_D * Z.real {c} - η₂) / ((1 + η₁) * μ_D) =
              Z.real {c} / (1 + η₁) - η₂ / ((1 + η₁) * μ_D) := by
            field_simp [hμD_ne, h1pη.ne']
          linarith only [hR_nn, hZd, herrZ_2, h1, h2]
      exact ⟨hR_nn, hR_le1, hR_lo, hR_hi⟩
    have hT_bds (j : CompartmentIdx d k) (hj : j ∈ torusBall i 1) :
        let T := μ.real {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ ∧
          σ h' ∈ S_c j}
        (Z.real {c} * ((1 - θ₁) / B_R) - (err_comp_cap + err_Z)) * μ.real E₁ ≤ T ∧
        T ≤ (Z.real {c} * ((1 + 2 * (d : ℝ) * θ₁) / B_R) + (err_comp_cap + err_Z)) * μ.real E₁ := by
      intro T
      have hcard_eq := card_unexposedDest_mul_measureReal_mem (deg := deg) (θ := θ₁) hh'_not_A
        hinv.f_closed (Finset.filter_subset _ _ : S_c j ⊆ _)
      have hdest_pos : 0 < (#(unexposedDest st.A h' j) : ℝ) :=
        lt_of_lt_of_le (mul_pos (half_pos hμD_pos) hm_pos) (hunDest_bds j).2.2
      let R := (#(S_c j) : ℝ) / (#(unexposedDest st.A h' j) : ℝ)
      have hT_eq : T = R * q_j j := by
        dsimp only [T, R, q_j]
        rw [div_mul_eq_mul_div, eq_div_iff hdest_pos.ne',
          mul_comm _ (#(unexposedDest st.A h' j) : ℝ)]
        exact hcard_eq
      obtain ⟨hR_nn, hR_le1, hR_lo, hR_hi⟩ := hR_bds j
      obtain ⟨hq_lo, hq_hi⟩ := hq_bds j hj
      have hc_lo0 : 0 ≤ (1 - θ₁) / B_R := div_nonneg (by linarith only [hθ₁.2]) hBR_pos.le
      have hc_lo1 : (1 - θ₁) / B_R ≤ 1 :=
        (div_le_one hBR_pos).mpr (by
          dsimp only [B_R]; linarith only [hθ₁.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      have hc_hi0 : 0 ≤ (1 + 2 * (d : ℝ) * θ₁) / B_R :=
        div_nonneg (by nlinarith only [hθ₁.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hBR_pos.le
      have hc_hi1 : (1 + 2 * (d : ℝ) * θ₁) / B_R ≤ 1 := by
        rw [div_le_one hBR_pos]; dsimp only [B_R]
        nlinarith only [hθ₁.2, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      have heZ0 : 0 ≤ err_Z :=
        le_trans (add_nonneg (div_nonneg hη₁.1.le h1mη.le) (by positivity)) herrZ_1
      rw [hT_eq]
      exact mul_pair_bds measureReal_nonneg hR_nn hR_le1 hc_lo0 hc_lo1 hc_hi0 hc_hi1 heZ0 herr_cc
        hR_lo hR_hi hq_lo hq_hi
    have hcard_ball : (#(torusBall i 1) : ℝ) = B_R := by
      rw [torusBall_one_card_eq hk3 i]; push_cast [B_R]; ring
    have hsum_hi : ∑ j ∈ torusBall i 1,
        μ.real {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ ∧ σ h' ∈ S_c j} ≤
        ((1 + 2 * (d : ℝ) * θ₁) * Z.real {c} + B_R * (err_comp_cap + err_Z)) * μ.real E₁ := by
      refine (Finset.sum_le_sum fun j hj ↦ (hT_bds j hj).2).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_ball]; field_simp [hBR_pos.ne']
    have hsum_lo : ((1 - θ₁) * Z.real {c} - B_R * (err_comp_cap + err_Z)) * μ.real E₁ ≤
        ∑ j ∈ torusBall i 1,
          μ.real {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ ∧ σ h' ∈ S_c j} := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j hj ↦ (hT_bds j hj).1)
      rw [Finset.sum_const, nsmul_eq_mul, hcard_ball]; field_simp [hBR_pos.ne']
    have hθ_bd : θ₁ ≤ 2 * (d : ℝ) * θ₁ := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith only [hd1, hθ₁.1]
    have hZ_nn : 0 ≤ Z.real {c} := measureReal_nonneg
    have hE_nn : 0 ≤ μ.real E₁ := measureReal_nonneg
    rw [abs_le]
    constructor <;> nlinarith only [hsum_hi, hsum_lo, mul_le_mul_of_nonneg_right hθ_bd hZ_nn, hE_nn]
  have hsum_Z_le1 : ∑ c ∈ Finset.range J, Z.real {c} ≤ 1 := by
    rw [← measureReal_biUnion_finset (s := Finset.range J) (f := fun c : ℕ ↦ ({c} : Set ℕ))
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ .of_discrete)
      (fun _ _ ↦ measure_ne_top _ _)]
    exact measureReal_le_one
  calc ∑ c ∈ Finset.range J,
        |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
          Z.real {c} * μ.real E₁|
      ≤ ∑ c ∈ Finset.range J,
          (2 * (d : ℝ) * θ₁ * Z.real {c} + B_R * (err_comp_cap + err_Z)) * μ.real E₁ :=
        Finset.sum_le_sum hterm_c
    _ = (2 * (d : ℝ) * θ₁ * (∑ c ∈ Finset.range J, Z.real {c}) +
          (J : ℝ) * B_R * (err_comp_cap + err_Z)) * μ.real E₁ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (2 * (d : ℝ) * θ₁ + δ_err) * μ.real E₁ := by
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ herr_sum) measureReal_nonneg
        exact mul_le_of_le_one_right (by nlinarith only [hθ₁.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
          hsum_Z_le1

/-- Asymptotically uniform one-step offspring coupling bound for `exploreClean` on balanced
fibers. -/
theorem exists_one_step_offspring_bounds {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    (hconv : ConvergentDegreeSeq k m deg D)
    (hInt1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D) (hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n) (hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (J V_cap A_cap : ℕ) (hJ : 1 ≤ J) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1)
    {δ_err : ℝ} (hδ : 0 < δ_err) :
    ∃ N : ℕ, ∀ n ≥ N, 3 ≤ k n ∧ 1 ≤ m n ∧
      ∀ (st : StubState (deg n)), StubInv st → #st.V_seen ≤ V_cap → #st.A ≤ A_cap →
        (hq : 0 < st.totalQueue) →
        let h' := st.rolloverGen.Q_cur.head (rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq)
        let μ := compartmentModelMeasure (deg n)
        let E₁ := {σ | IsMacroBalancedMatching (deg n) θ₁ σ ∧ AgreesOn st.A st.f σ}
        ∑ c ∈ Finset.range J,
          |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg n (σ h').1 - 1 = c}) -
            (shiftedNatSizeBias D).real {c} * μ.real E₁| ≤
          (2 * (d : ℝ) * θ₁ + δ_err) * μ.real E₁ := by
  let μ_D := ∫ r : ℕ, (r : ℝ) ∂D
  let B_R : ℝ := 2 * (d : ℝ) + 1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hBR_pos : 0 < B_R := by dsimp [B_R]; positivity
  let err_Z : ℝ := δ_err / (2 * (J : ℝ) * B_R)
  have herrZ_pos : 0 < err_Z := by dsimp [err_Z]; positivity
  let η₁ : ℝ := min (1 / 4) (err_Z / 8)
  have hη₁ : η₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  let η₂ : ℝ := μ_D * err_Z / 8
  have hη₂ : 0 < η₂ := by dsimp [η₂]; positivity
  have h1mη_ge : (3 / 4 : ℝ) ≤ 1 - η₁ := by linarith only [min_le_left (1 / 4 : ℝ) (err_Z / 8)]
  have herrZ_1 : η₁ / (1 - η₁) + η₂ / ((1 - η₁) * μ_D) ≤ err_Z := by
    have h1 : η₁ / (1 - η₁) ≤ err_Z / 6 :=
      (div_le_div₀ (by positivity) (min_le_right _ _) (by norm_num) h1mη_ge).trans_eq (by ring)
    have h2 : η₂ / ((1 - η₁) * μ_D) ≤ err_Z / 6 := by
      refine (div_le_div₀ hη₂.le le_rfl (by positivity)
        (mul_le_mul_of_nonneg_right h1mη_ge hμD_pos.le)).trans_eq ?_
      dsimp only [η₂]; field_simp [hμD_pos.ne']; ring
    linarith only [h1, h2, herrZ_pos]
  have herrZ_2 : η₁ / (1 + η₁) + η₂ / ((1 + η₁) * μ_D) ≤ err_Z := by
    have h1 : η₁ / (1 + η₁) ≤ η₁ := div_le_self hη₁.1.le (by linarith only [hη₁.1])
    have h2 : η₂ / ((1 + η₁) * μ_D) ≤ η₂ / μ_D :=
      div_le_div_of_nonneg_left hη₂.le hμD_pos
        (le_mul_of_one_le_left hμD_pos.le (by linarith [hη₁.1]))
    have h3 : η₂ / μ_D = err_Z / 8 := by
      dsimp only [η₂]; rw [div_right_comm, mul_div_cancel_left₀ _ hμD_pos.ne']
    linarith only [h1, h2, h3, min_le_right (1 / 4 : ℝ) (err_Z / 8), herrZ_pos]
  have herr_sum : (J : ℝ) * B_R * (err_Z + err_Z) ≤ δ_err := by
    dsimp [err_Z]; field_simp [hJ_pos.ne', hBR_pos.ne']; linarith only [hδ]
  let ε_deg : ℝ := min (η₁ * μ_D / 4) (η₂ / (2 * (J : ℝ)))
  have hεd_pos : 0 < ε_deg := lt_min (by positivity) (by positivity)
  let M_cap : ℝ := max 1 (max (((A_cap : ℝ) + 1) / (η₁ * μ_D / 2))
    (max ((1 + (A_cap : ℝ) + (J : ℝ) * (V_cap : ℝ)) / (η₂ / 2))
      ((A_cap : ℝ) / (err_Z * (μ_D / 2)))))
  obtain ⟨N₁, hN₁⟩ := (convergentDegreeSeq_iff.mp hconv).1 ε_deg hεd_pos
  obtain ⟨N₂, hN₂⟩ := (convergentDegreeSeq_iff.mp hconv).2 ε_deg hεd_pos
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hk_top.and (hm_top.eventually_ge_atTop M_cap))
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  obtain ⟨hk3, hmM⟩ := hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hm1_r : (1 : ℝ) ≤ (m n : ℝ) := (le_max_left _ _).trans hmM
  have hm_pos : 0 < (m n : ℝ) := by linarith only [hm1_r]
  have hm_A : (A_cap : ℝ) + 1 ≤ (η₁ * μ_D / 2) * (m n : ℝ) := by
    have h1 := ((div_le_iff₀ (by positivity)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hmM)))
    linarith only [h1]
  have hm_V : 1 + (A_cap : ℝ) + (J : ℝ) * (V_cap : ℝ) ≤ (η₂ / 2) * (m n : ℝ) := by
    have h1 := ((div_le_iff₀ (by positivity)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmM))))
    linarith only [h1]
  have hm_comp : (A_cap : ℝ) ≤ err_Z * (μ_D / 2) * (m n : ℝ) := by
    have h1 := ((div_le_iff₀ (by positivity)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hmM))))
    linarith only [h1]
  exact ⟨hk3, by exact_mod_cast hm1_r, fun st hinv hVs hAs hq ↦
    one_step_offspring_bounds_at_n hd hInt1 hμD_pos hk3 hm_pos J V_cap A_cap hJ hθ₁ hη₁ hη₂
      herrZ_pos.le herrZ_1 herrZ_2 herr_sum hm_A hm_V hm_comp
      (fun i r ↦ (hN₁ n (le_trans (le_max_left _ _) hn) i r).le.trans (min_le_right _ _))
      (fun i ↦ (hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) i).le.trans
        (min_le_left _ _))
      hinv hVs hAs hq⟩

end OneStepCoupling

/-! ### 2. Backward Tree Coupling Induction for `exploreClean` -/

section CleanTreeInduction

/-- Uniform backward-induction finite-horizon coupling between `exploreClean` on balanced fibers
and `treeEvalProb Z h J Φ`. -/
theorem exploreClean_fiber_treeEvalProb_diff_le {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {Z : Measure ℕ} [IsProbabilityMeasure Z]
    {h J V_cap A_cap : ℕ} {θ₁ η_step : ℝ} (hη_nn : 0 ≤ η_step)
    (hone : ∀ st : StubState deg, StubInv st → #st.V_seen ≤ V_cap → #st.A ≤ A_cap →
      (hq : 0 < st.totalQueue) →
      let h' := st.rolloverGen.Q_cur.head (rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq)
      let μ := compartmentModelMeasure deg
      let E₁ := {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ}
      ∑ c ∈ Finset.range J,
        |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
          Z.real {c} * μ.real E₁| ≤ η_step * μ.real E₁) :
    ∀ (N : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) (st : StubState deg),
      StubInv st → #st.V_seen + N ≤ V_cap → #st.A + 2 * N ≤ A_cap →
      let μ := compartmentModelMeasure deg
      let E₁ := {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ}
      |μ.real (E₁ ∩ {σ | let res := exploreClean deg h J N σ st;
          res.2 = true ∧ Φ res.1.gen res.1.Q_cur.length res.1.Q_next.length = true}) -
        treeEvalProb Z h J Φ N st.gen st.Q_cur.length st.Q_next.length * μ.real E₁| ≤
        (N : ℝ) * η_step * μ.real E₁ := by
  classical
  let μ := compartmentModelMeasure deg
  intro N; induction N with
  | zero =>
    intro Φ st _ _ _
    have hterm_iff : (st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h)) ↔
        (st.Q_cur.length + st.Q_next.length = 0 ∨ (st.Q_cur.length = 0 ∧ st.gen + 1 = h)) := by
      rw [StubState.totalQueue_def, List.length_eq_zero_iff]
    rw [treeEvalProb_zero]
    simp_rw [exploreClean_zero]
    by_cases ht : st.Q_cur.length + st.Q_next.length = 0 ∨ (st.Q_cur.length = 0 ∧ st.gen + 1 = h)
    · have ht' := hterm_iff.mpr ht
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd ht hm]
      by_cases hphi : Φ st.gen st.Q_cur.length st.Q_next.length = true
      · simp [ht', hphi]
      · simp [ht', hphi]
    · have ht' : ¬ (st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h)) := mt hterm_iff.mp ht
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm ht]
      simp [ht']
  | succ N ih =>
    intro Φ st hinv hVs hAs
    have hterm_iff : (st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h)) ↔
        (st.Q_cur.length + st.Q_next.length = 0 ∨ (st.Q_cur.length = 0 ∧ st.gen + 1 = h)) := by
      rw [StubState.totalQueue_def, List.length_eq_zero_iff]
    by_cases ht : st.Q_cur.length + st.Q_next.length = 0 ∨ (st.Q_cur.length = 0 ∧ st.gen + 1 = h)
    · have ht' := hterm_iff.mpr ht
      rw [treeEvalProb_succ, ite_eq_left_iff.mpr fun hm ↦ absurd ht hm]
      simp_rw [exploreClean_succ, ite_eq_left_iff.mpr fun hm ↦ absurd ht' hm]
      by_cases hphi : Φ st.gen st.Q_cur.length st.Q_next.length = true
      · exact (le_of_eq (by simp [hphi])).trans
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη_nn) measureReal_nonneg)
      · exact (le_of_eq (by simp [hphi])).trans
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη_nn) measureReal_nonneg)
    · have ht' : ¬ (st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h)) := mt hterm_iff.mp ht
      have hq_pos : 0 < st.totalQueue := Nat.pos_of_ne_zero fun h0 ↦ ht' (.inl h0)
      have hQr_ne := rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq_pos
      obtain ⟨h', rest, hQr⟩ := List.exists_cons_of_ne_nil hQr_ne
      have hh'_head : st.rolloverGen.Q_cur.head hQr_ne = h' := by simp [hQr]
      let E₁ := {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ}
      let E₁_of (st₁ : StubState deg) :=
        {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st₁.A st₁.f σ}
      have hbal_inv {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
          (hb : IsMacroBalancedMatching deg θ₁ σ) : Function.Involutive σ :=
        (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hb).1).1).1
      obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg) (θ := θ₁)
        (A₀ := st.A) (f₀ := st.f) (fun σ ↦ stubStep σ st)
        (fun σ _ _ ↦ by
          rw [stubStep_def]; simpa [StubState.rolloverGen_A] using
            A_subset_popQCurStep σ st.rolloverGen)
        (fun σ hb ha ↦ agreesOn_old_stubStep (hbal_inv hb) hinv ha)
        (fun σ hb ha ↦ agreesOn_stubStep_of_agreesOn (hbal_inv hb) ha)
        (fun σ hb ha σ' _ ha' ↦ stubStep_congr_of_agreesOn Finset.Subset.rfl
          (agreesOn_stubStep_of_agreesOn (hbal_inv hb) ha) ha')
      have hh'_mem_A : ∀ st₁ ∈ I, h' ∈ st₁.A := fun st₁ hst₁ ↦ by
        obtain ⟨⟨σ₀, _, _, rfl⟩, -, -, -, -⟩ := hI st₁ hst₁
        rw [stubStep_def, popQCurStep_def, hQr]; dsimp only
        split_ifs <;> exact Finset.mem_insert_self _ _
      let I_c (c : ℕ) : Finset (StubState deg) :=
        I.filter (fun st₁ ↦ st₁.f h' ≠ h' ∧ (st₁.f h').1 ∉ st.V_seen ∧ deg (st₁.f h').1 - 1 = c)
      have hIc_disj : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint I_c :=
        fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun st₁ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      have hIc_eq_inter (c : ℕ) :
          ⋃ st₁ ∈ I_c c, E₁_of st₁ =
            E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c} := by
        ext σ; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
        constructor
        · rintro ⟨st₁, hst₁, hb, ha⟩
          obtain ⟨hst₁I, hne, hnotV, hdeg⟩ := Finset.mem_filter.mp hst₁
          have hσE₁ : σ ∈ E₁ := by
            dsimp only [E₁]; rw [hunion]; exact Set.mem_iUnion₂.mpr ⟨st₁, hst₁I, hb, ha⟩
          have hσh : σ h' = st₁.f h' := agreesOn_iff.mp ha h' (hh'_mem_A st₁ hst₁I)
          exact ⟨hσE₁, hσh ▸ hne, hσh ▸ hnotV, hσh ▸ hdeg⟩
        · rintro ⟨hσE₁, hne, hnotV, hdeg⟩
          have hmemU : σ ∈ ⋃ s ∈ I, E₁_of s := hunion ▸ hσE₁
          obtain ⟨st₁, hst₁I, hb, ha⟩ := Set.mem_iUnion₂.mp hmemU
          have hσh : st₁.f h' = σ h' := (agreesOn_iff.mp ha h' (hh'_mem_A st₁ hst₁I)).symm
          exact ⟨st₁, Finset.mem_filter.mpr ⟨hst₁I, hσh ▸ hne, hσh ▸ hnotV, hσh ▸ hdeg⟩, hb, ha⟩
      have hIc_meas (c : ℕ) :
          μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) =
            ∑ st₁ ∈ I_c c, μ.real (E₁_of st₁) := by
        rw [← hIc_eq_inter c]
        exact measureReal_biUnion_finset
          (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
      let g' := if st.Q_cur.length = 0 then st.gen + 1 else st.gen
      let q_c' := if st.Q_cur.length = 0 then st.Q_next.length else st.Q_cur.length
      let q_n' := if st.Q_cur.length = 0 then 0 else st.Q_next.length
      have hst₁_props : ∀ c ∈ Finset.range J, ∀ st₁ ∈ I_c c,
          StubInv st₁ ∧ #st₁.V_seen + N ≤ V_cap ∧ #st₁.A + 2 * N ≤ A_cap ∧
          st₁.gen = g' ∧ st₁.Q_cur.length = q_c' - 1 ∧ st₁.Q_next.length = q_n' + c ∧
          (∀ σ ∈ E₁_of st₁, exploreClean deg h J (N + 1) σ st = exploreClean deg h J N σ st₁) := by
        intro c hc st₁ hst₁
        have hcJ : c < J := Finset.mem_range.mp hc
        obtain ⟨hst₁I, hne, hnotV, hdeg⟩ := Finset.mem_filter.mp hst₁
        obtain ⟨⟨σ₀, hb₀, ha₀, hst_eq⟩, -, -, -, hdet⟩ := hI st₁ hst₁I
        have hσ₀_inv := hbal_inv hb₀
        have hinv₁ : StubInv st₁ := hst_eq ▸ hinv.stubStep hσ₀_inv ha₀
        have hV₁ : #st₁.V_seen ≤ #st.V_seen + 1 := by
          have h2 : #(st₁.V_seen \ st.V_seen) ≤ 1 := by
            rw [← hst_eq, stubStep_def]; simpa [rolloverGen_V_seen] using
              card_V_seen_sdiff_popQCurStep_le σ₀ st.rolloverGen
          have h3 : #st₁.V_seen ≤ #st.V_seen + #(st₁.V_seen \ st.V_seen) :=
            (Finset.card_le_card fun x hx ↦ by
              by_cases hm : x ∈ st.V_seen <;> simp [hm, hx]).trans (Finset.card_union_le _ _)
          omega
        have hA₁ : #st₁.A ≤ #st.A + 2 := by
          have h2 : #(st₁.A \ st.A) ≤ 2 := by
            rw [← hst_eq, stubStep_def]; simpa [StubState.rolloverGen_A] using
              card_A_sdiff_popQCurStep_le σ₀ st.rolloverGen
          have h3 : #st₁.A ≤ #st.A + #(st₁.A \ st.A) :=
            (Finset.card_le_card fun x hx ↦ by
              by_cases hm : x ∈ st.A <;> simp [hm, hx]).trans (Finset.card_union_le _ _)
          omega
        have hσ₀_h' : σ₀ h' = st₁.f h' :=
          agreesOn_iff.mp (hst_eq ▸ agreesOn_stubStep_of_agreesOn hσ₀_inv ha₀) h'
            (hh'_mem_A st₁ hst₁I)
        have hfresh₀ : σ₀ h' ≠ h' ∧ (σ₀ h').1 ∉ st.rolloverGen.V_seen := by
          rw [rolloverGen_V_seen, hσ₀_h']; exact ⟨hne, hnotV⟩
        have hroll_fields : st.rolloverGen.gen = g' ∧ st.rolloverGen.Q_cur.length = q_c' ∧
            st.rolloverGen.Q_next.length = q_n' := by
          have hQn_ne : st.Q_cur = [] → st.Q_next ≠ [] := fun h0 h1 ↦ by
            apply ht' (.inl _); rw [StubState.totalQueue_def, h0, h1]; rfl
          by_cases hQ0 : st.Q_cur = []
          · have hQl : st.Q_cur.length = 0 := List.length_eq_zero_iff.mpr hQ0
            rw [StubState.rolloverGen_def, ite_eq_left_iff.mpr fun hm ↦ absurd ⟨hQ0, hQn_ne hQ0⟩ hm]
            simp [g', q_c', q_n', hQl]
          · have hQl : st.Q_cur.length ≠ 0 := mt List.length_eq_zero_iff.mp hQ0
            rw [StubState.rolloverGen_def,
              ite_eq_right_iff.mpr fun hm ↦ absurd hm (fun m ↦ hQ0 m.1)]
            simp [g', q_c', q_n', hQl]
        have hpop_eq : st₁ = popQCurStep σ₀ st.rolloverGen := by rw [← hst_eq, stubStep_def]
        have hgen₁ : st₁.gen = g' := by rw [hpop_eq, gen_popQCurStep, hroll_fields.1]
        have hQc₁ : st₁.Q_cur.length = q_c' - 1 := by
          have hqr_len : rest.length + 1 = q_c' := by
            rw [← hroll_fields.2.1, hQr, List.length_cons]
          rw [hpop_eq, popQCurStep_def, hQr]; dsimp only
          rw [ite_eq_left_iff.mpr fun hm ↦ absurd hfresh₀ hm]; dsimp only; omega
        have hQn₁ : st₁.Q_next.length = q_n' + c := by
          rw [hpop_eq, popQCurStep_def, hQr]; dsimp only
          rw [ite_eq_left_iff.mpr fun hm ↦ absurd hfresh₀ hm]
          simp only [List.length_append, length_vertexHalfEdgesOther]
          rw [hroll_fields.2.2, hσ₀_h', hdeg]
        refine ⟨hinv₁, by omega, by omega, hgen₁, hQc₁, hQn₁, fun σ hσ ↦ ?_⟩
        have hσ_h' : σ h' = st₁.f h' := agreesOn_iff.mp hσ.2 h' (hh'_mem_A st₁ hst₁I)
        have hcond : σ h' ≠ h' ∧ (σ h').1 ∉ st.rolloverGen.V_seen ∧ deg (σ h').1 - 1 < J := by
          rw [rolloverGen_V_seen, hσ_h']; exact ⟨hne, hnotV, hdeg ▸ hcJ⟩
        rw [exploreClean_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm ht']; dsimp only
        rw [hQr]; dsimp only; rw [ite_eq_left_iff.mpr fun hm ↦ absurd hcond hm, hdet σ hσ.1 hσ.2]
      let Good₁ : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
        {σ | let res := exploreClean deg h J (N + 1) σ st;
          res.2 = true ∧ Φ res.1.gen res.1.Q_cur.length res.1.Q_next.length = true}
      let Good₀ (st₁ : StubState deg) : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
        {σ | let res := exploreClean deg h J N σ st₁;
          res.2 = true ∧ Φ res.1.gen res.1.Q_cur.length res.1.Q_next.length = true}
      have hbad_empty : ∀ st₁ ∈ I \ (Finset.range J).biUnion I_c, E₁_of st₁ ∩ Good₁ = ∅ := by
        intro st₁ hst₁; rw [Finset.mem_sdiff, Finset.mem_biUnion] at hst₁
        ext σ; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hσ, hres⟩
        have hσh : σ h' = st₁.f h' := agreesOn_iff.mp hσ.2 h' (hh'_mem_A st₁ hst₁.1)
        have hnot_cond :
            ¬ (σ h' ≠ h' ∧ (σ h').1 ∉ st.rolloverGen.V_seen ∧ deg (σ h').1 - 1 < J) := by
          intro hc; apply hst₁.2
          refine ⟨deg (σ h').1 - 1, Finset.mem_range.mpr hc.2.2, Finset.mem_filter.mpr ⟨hst₁.1, ?_⟩⟩
          rw [rolloverGen_V_seen] at hc; rw [← hσh]; exact ⟨hc.1, hc.2.1, rfl⟩
        dsimp only [Good₁, Set.mem_ofPred_eq] at hres
        rw [exploreClean_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm ht'] at hres
        dsimp only at hres; rw [hQr] at hres; dsimp only at hres
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot_cond] at hres; simp at hres
      have hLHS_eq : μ.real (E₁ ∩ Good₁) =
          ∑ c ∈ Finset.range J, ∑ st₁ ∈ I_c c, μ.real (E₁_of st₁ ∩ Good₀ st₁) := by
        have hEU : E₁ ∩ Good₁ = ⋃ st₁ ∈ I, (E₁_of st₁ ∩ Good₁) := by
          dsimp only [E₁]; rw [hunion, Set.iUnion₂_inter]
        rw [hEU, measureReal_biUnion_finset (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono
          Set.inter_subset_left Set.inter_subset_left) (fun _ _ ↦ .of_discrete)
          (fun _ _ ↦ measure_ne_top _ _)]
        have hsub_I : (Finset.range J).biUnion I_c ⊆ I :=
          Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsub_I, Finset.sum_eq_zero (fun st₁ hst₁ ↦ by
          rw [hbad_empty st₁ hst₁, measureReal_empty]), zero_add, Finset.sum_biUnion hIc_disj]
        refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun st₁ hst₁ ↦ ?_
        congr 1; ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Good₁, Good₀]
        exact and_congr_right fun h1 ↦ by rw [(hst₁_props c hc st₁ hst₁).2.2.2.2.2.2 σ h1]
      rw [treeEvalProb_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm ht]
      dsimp only
      change |μ.real (E₁ ∩ Good₁) - (∑ c ∈ Finset.range J, Z.real {c} *
        treeEvalProb Z h J Φ N g' (q_c' - 1) (q_n' + c)) * μ.real E₁| ≤
        ((N + 1 : ℕ) : ℝ) * η_step * μ.real E₁
      rw [hLHS_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have hstep_c : ∀ c ∈ Finset.range J,
          |∑ st₁ ∈ I_c c, μ.real (E₁_of st₁ ∩ Good₀ st₁) -
              Z.real {c} * treeEvalProb Z h J Φ N g' (q_c' - 1) (q_n' + c) * μ.real E₁| ≤
            (∑ st₁ ∈ I_c c, (N : ℝ) * η_step * μ.real (E₁_of st₁)) +
              |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
                Z.real {c} * μ.real E₁| := by
        intro c hc
        let p_c := treeEvalProb Z h J Φ N g' (q_c' - 1) (q_n' + c)
        have halg : ∑ st₁ ∈ I_c c, μ.real (E₁_of st₁ ∩ Good₀ st₁) -
              Z.real {c} * p_c * μ.real E₁ =
            (∑ st₁ ∈ I_c c, (μ.real (E₁_of st₁ ∩ Good₀ st₁) - p_c * μ.real (E₁_of st₁))) +
              p_c * (∑ st₁ ∈ I_c c, μ.real (E₁_of st₁) - Z.real {c} * μ.real E₁) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        rw [halg]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun st₁ hst₁ ↦ ?_)
          obtain ⟨hi₁, hV₁, hA₁, hg₁, hqc₁, hqn₁, -⟩ := hst₁_props c hc st₁ hst₁
          have hih := ih Φ st₁ hi₁ hV₁ hA₁
          dsimp only at hih; rwa [hg₁, hqc₁, hqn₁] at hih
        · rw [abs_mul, abs_of_nonneg (treeEvalProb_nonneg Z h J Φ N g' (q_c' - 1) (q_n' + c)),
            ← hIc_meas c]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (treeEvalProb_le_one Z h J Φ N g' (q_c' - 1) (q_n' + c))
      have hsum_all_I : ∑ c ∈ Finset.range J, ∑ st₁ ∈ I_c c, (N : ℝ) * η_step * μ.real (E₁_of st₁) ≤
          (N : ℝ) * η_step * μ.real E₁ := by
        have hsub_I : (Finset.range J).biUnion I_c ⊆ I :=
          Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
        have hE_sum : ∑ st₁ ∈ I, μ.real (E₁_of st₁) = μ.real E₁ := by
          dsimp only [E₁]; rw [hunion]
          exact (measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete)
            (fun _ _ ↦ measure_ne_top _ _)).symm
        calc ∑ c ∈ Finset.range J, ∑ st₁ ∈ I_c c, (N : ℝ) * η_step * μ.real (E₁_of st₁)
            = (N : ℝ) * η_step * ∑ c ∈ Finset.range J, ∑ st₁ ∈ I_c c, μ.real (E₁_of st₁) := by
              simp only [← Finset.mul_sum]
          _ = (N : ℝ) * η_step * ∑ st₁ ∈ (Finset.range J).biUnion I_c, μ.real (E₁_of st₁) := by
              rw [Finset.sum_biUnion hIc_disj]
          _ ≤ (N : ℝ) * η_step * ∑ st₁ ∈ I, μ.real (E₁_of st₁) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun _ _ _ ↦ measureReal_nonneg)
                (mul_nonneg (Nat.cast_nonneg N) hη_nn)
          _ = (N : ℝ) * η_step * μ.real E₁ := by rw [hE_sum]
      have hone_bd := hone st hinv (by omega) (by omega) hq_pos
      rw [hh'_head] at hone_bd
      calc |∑ c ∈ Finset.range J, (∑ st₁ ∈ I_c c, μ.real (E₁_of st₁ ∩ Good₀ st₁) -
              Z.real {c} * treeEvalProb Z h J Φ N g' (q_c' - 1) (q_n' + c) * μ.real E₁)|
          ≤ ∑ c ∈ Finset.range J, |∑ st₁ ∈ I_c c, μ.real (E₁_of st₁ ∩ Good₀ st₁) -
              Z.real {c} * treeEvalProb Z h J Φ N g' (q_c' - 1) (q_n' + c) * μ.real E₁| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c ∈ Finset.range J,
              ((∑ st₁ ∈ I_c c, (N : ℝ) * η_step * μ.real (E₁_of st₁)) +
                |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
                  Z.real {c} * μ.real E₁|) := Finset.sum_le_sum hstep_c
        _ = (∑ c ∈ Finset.range J, ∑ st₁ ∈ I_c c, (N : ℝ) * η_step * μ.real (E₁_of st₁)) +
              ∑ c ∈ Finset.range J, |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧
                deg (σ h').1 - 1 = c}) - Z.real {c} * μ.real E₁| :=
            Finset.sum_add_distrib
        _ ≤ (N : ℝ) * η_step * μ.real E₁ + η_step * μ.real E₁ := add_le_add hsum_all_I hone_bd
        _ = ((N + 1 : ℕ) : ℝ) * η_step * μ.real E₁ := by push_cast; ring

end CleanTreeInduction

/-! ### 3. Phase 2 Exit Bound and Balanced-Fiber Sandwich -/

section FiberSandwich

private lemma balSet_phase2_small_comp_le {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ δ_exp ε_A ε_coll q_root s_step ρ_step β : ℝ}
    (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hloc : ∀ (i : CompartmentIdx d k) (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A i →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∧
      ∀ t_base ∈ ({q_root, s_step} : Set ℝ),
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          t_base ^ stepDelta deg σ A V_seen B_max h' ∂(compartmentModelMeasure deg) ≤
          (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (S M_target : ℕ) (hlogM : β * Real.log (m : ℝ) < (M_target : ℝ))
    {res : StubState deg} {v : CompartmentVertex d k m} (hinv : StubInv res)
    (hS : S ≤ res.totalQueue)
    (hV_cap : ∀ c, (#(res.V_seen.filter (·.1 = c)) : ℝ) + ((3 * M_target : ℕ) : ℝ) ≤
      δ_exp * (m : ℝ))
    (hcomp : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn res.A res.f σ →
      StubCompInv σ v res) :
    let μ := compartmentModelMeasure deg
    let E_θ := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn res.A res.f σ}
    μ.real (E_θ ∩ {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m : ℝ)}) ≤
      (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real E_θ := by
  intro μ E_θ
  let N₂ := 3 * M_target
  let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
  let step := fun σ s ↦ if stop0 s then s else stubStep σ s
  let W_q := fun s : StubState deg ↦ q_root ^ (s.totalQueue : ℤ)
  let W_v := fun s : StubState deg ↦
    if s.totalQueue = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (#s.V_cur)
  let P_inv (j : ℕ) (st : StubState deg) : Prop :=
    StubInv st ∧ res.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ res.V_seen) ≤ j
  have hP0 : P_inv 0 res := ⟨hinv, Finset.Subset.rfl, by simp⟩
  have hP_step : ∀ j < N₂, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) := fun j _ σ st ⟨hi, hs, hc⟩ hb ha ↦ by
    have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
      (isMacroBalancedMatching_iff.mp hb).1).1).1
    dsimp only [step]; split_ifs
    · exact ⟨hi, hs, hc.trans (Nat.le_succ _)⟩
    · have hsr : st.V_seen ⊆ (stubStep σ st).V_seen := by
        rw [stubStep_def]; simpa [rolloverGen_V_seen] using
          V_seen_subset_popQCurStep σ st.rolloverGen
      have hcr : #((stubStep σ st).V_seen \ st.V_seen) ≤ 1 := by
        rw [stubStep_def]; simpa [rolloverGen_V_seen] using
          card_V_seen_sdiff_popQCurStep_le σ st.rolloverGen
      have htri : #((stubStep σ st).V_seen \ res.V_seen) ≤
          #((stubStep σ st).V_seen \ st.V_seen) + #(st.V_seen \ res.V_seen) :=
        (Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxm : x ∈ st.V_seen <;> [exact .inr ⟨hxm, hx.2⟩; exact .inl ⟨hx.1, hxm⟩]).trans
          (Finset.card_union_le _ _)
      exact ⟨hi.stubStep hσ_inv ha, hs.trans hsr, by omega⟩
  have hA_step : ∀ j < N₂, ∀ σ st, P_inv j st → IsMacroBalancedMatching deg θ σ →
      AgreesOn st.A st.f σ → st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' →
        AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
    fun _ _ σ st ⟨hi, _, _⟩ hb ha ↦ stubStep_agrees_bundle stop0
      ((isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1) hi ha
  have hV_cap_j : ∀ j < N₂, ∀ st, P_inv j st →
      ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) :=
    fun j hj st ⟨_, _, hc⟩ c ↦ by
    have hsub : st.V_seen.filter (·.1 = c) ⊆
        res.V_seen.filter (·.1 = c) ∪ (st.V_seen \ res.V_seen) := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have hle_nat : #(st.V_seen.filter (·.1 = c)) ≤ #(res.V_seen.filter (·.1 = c)) + N₂ :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    exact ((Nat.cast_le (α := ℝ)).mpr hle_nat).trans (by push_cast; exact hV_cap c)
  have hint_q : ∫ σ in E_θ, W_q (runSteps N₂ stop0 σ res) ∂μ ≤ W_q res * μ.real E_θ := by
    dsimp only [E_θ, μ, step]
    simpa [runSteps_def, one_pow, one_mul] using balSet_supermartingale_steps zero_le_one N₂ step
      (fun _ s ↦ W_q s) P_inv hP_step hA_step (fun j hj st hP _ ↦
        (phase_step_integrals hq hs hεc hdeg_sub hloc hP.1 (hV_cap_j j hj st hP)).2.1)
      N₂ 0 (zero_add N₂).le res hP0
  have hint_v : ∫ σ in E_θ, W_v (runSteps N₂ stop0 σ res) ∂μ ≤
      (9 / 16 : ℝ) ^ N₂ * W_v res * μ.real E_θ := by
    dsimp only [E_θ, μ, step]
    simpa [runSteps_def] using balSet_supermartingale_steps (by norm_num) N₂ step
      (fun _ s ↦ W_v s) P_inv hP_step hA_step (fun j hj st hP _ ↦
        (phase_step_integrals hq hs hεc hdeg_sub hloc hP.1 (hV_cap_j j hj st hP)).2.2)
      N₂ 0 (zero_add N₂).le res hP0
  have hpart_q : μ.real (E_θ ∩ {σ | (runSteps N₂ stop0 σ res).totalQueue = 0}) ≤
      q_root ^ S * μ.real E_θ := by
    have hmark := integral_balSet_le_of_nonneg_weight (deg := deg) (E := E_θ)
      {σ | (runSteps N₂ stop0 σ res).totalQueue = 0} (by norm_num : (0 : ℝ) < 1)
      (W := fun σ ↦ W_q (runSteps N₂ stop0 σ res))
      (fun σ _ ↦ zpow_nonneg hq.1.le _)
      (fun σ hσ ↦ by dsimp only [W_q]; rw [Set.mem_ofPred_eq.mp hσ.2]; norm_num)
    rw [div_one] at hmark
    refine hmark.trans (hint_q.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
    dsimp only [W_q]; rw [zpow_natCast]; exact pow_le_pow_of_le_one hq.1.le hq.2.le hS
  have hpart_v : μ.real (E_θ ∩ {σ | 0 < (runSteps N₂ stop0 σ res).totalQueue ∧
        #(runSteps N₂ stop0 σ res).V_cur < M_target}) ≤
      (1 / 2 : ℝ) ^ M_target * μ.real E_θ := by
    let thv := (1 / 2 : ℝ) ^ M_target
    have hthv : 0 < thv := by positivity
    have hmark := integral_balSet_le_of_nonneg_weight (deg := deg) (E := E_θ)
      {σ | 0 < (runSteps N₂ stop0 σ res).totalQueue ∧
        #(runSteps N₂ stop0 σ res).V_cur < M_target} hthv
      (W := fun σ ↦ W_v (runSteps N₂ stop0 σ res))
      (fun σ _ ↦ by dsimp only [W_v]; split_ifs <;> positivity)
      (fun σ hσ ↦ by
        dsimp only [W_v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ.2.1.ne']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hσ.2.2.le)
    have hWv_le1 : W_v res ≤ 1 := by
      dsimp only [W_v]; split_ifs <;> [norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)]
    have hratio : (9 / 16 : ℝ) ^ N₂ / thv ≤ (1 / 2 : ℝ) ^ M_target := by
      dsimp only [N₂, thv]
      rw [pow_mul, div_eq_mul_inv, show ((1 / 2 : ℝ) ^ M_target)⁻¹ = (2 : ℝ) ^ M_target by
        rw [← inv_pow]; norm_num, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) M_target
    calc μ.real (E_θ ∩ {σ | 0 < (runSteps N₂ stop0 σ res).totalQueue ∧
            #(runSteps N₂ stop0 σ res).V_cur < M_target})
        ≤ (∫ σ in E_θ, W_v (runSteps N₂ stop0 σ res) ∂μ) / thv := hmark
      _ ≤ ((9 / 16 : ℝ) ^ N₂ * W_v res * μ.real E_θ) / thv :=
          div_le_div_of_nonneg_right hint_v hthv.le
      _ ≤ ((9 / 16 : ℝ) ^ N₂ * 1 * μ.real E_θ) / thv :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWv_le1 (by positivity)) measureReal_nonneg) hthv.le
      _ = ((9 / 16 : ℝ) ^ N₂ / thv) * μ.real E_θ := by ring
      _ ≤ (1 / 2 : ℝ) ^ M_target * μ.real E_θ :=
          mul_le_mul_of_nonneg_right hratio measureReal_nonneg
  have hsub : E_θ ∩ {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m : ℝ)} ⊆
      (E_θ ∩ {σ | (runSteps N₂ stop0 σ res).totalQueue = 0}) ∪
        (E_θ ∩ {σ | 0 < (runSteps N₂ stop0 σ res).totalQueue ∧
          #(runSteps N₂ stop0 σ res).V_cur < M_target}) := by
    intro σ ⟨hσE, hsmall⟩
    by_cases h0 : (runSteps N₂ stop0 σ res).totalQueue = 0
    · exact .inl ⟨hσE, h0⟩
    · refine .inr ⟨hσE, Nat.pos_of_ne_zero h0, ?_⟩
      have hallow := (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hσE.1).1).1
      have hcinv2 := (hcomp σ hσE.1 hσE.2).runSteps hallow N₂ stop0 hinv
      have hle : (#(runSteps N₂ stop0 σ res).V_cur : ℝ) ≤ (#(componentFinset σ v) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hcinv2.V_cur_sub_comp)
      exact_mod_cast (hle.trans hsmall).trans_lt hlogM
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by linarith only [hpart_q, hpart_v]))

/-- Balanced-fiber small-component probability sandwich starting from an arbitrary valid initial
state `st_init` (`StubInv`, `#V_seen ≤ M₀ + 1`, `#A ≤ 2 * M₀`) and fresh `v ∉ st_init.V_seen`. -/
theorem fiber_smallComponent_sandwich {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (D : Measure ℕ)
    [IsProbabilityMeasure (shiftedNatSizeBias D)]
    {θ θ₁ δ_exp ε_A ε_coll q_root s_step ρ_step β η_step : ℝ}
    (hθ₁_le : θ₁ ≤ θ) (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) (hs : s_step ∈ Set.Ioo q_root 1)
    (hεc : ε_coll ∈ Set.Ioo (0 : ℝ) (1 / 8)) (hη_nn : 0 ≤ η_step)
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hloc : ∀ (i : CompartmentIdx d k) (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A i →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∧
      ∀ t_base ∈ ({q_root, s_step} : Set ℝ),
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          t_base ^ stepDelta deg σ A V_seen B_max h' ∂(compartmentModelMeasure deg) ≤
          (if t_base = q_root then 1 else ρ_step) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    {S h M₀ J M_target : ℕ} (hh1 : 1 ≤ h)
    (hone : ∀ st : StubState deg, StubInv st → #st.V_seen ≤ 2 * M₀ + 2 → #st.A ≤ 4 * M₀ →
      (hq : 0 < st.totalQueue) →
      let h' := st.rolloverGen.Q_cur.head (rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq)
      let μ := compartmentModelMeasure deg
      let E₁ := {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st.A st.f σ}
      ∑ c ∈ Finset.range J,
        |μ.real (E₁ ∩ {σ | σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen ∧ deg (σ h').1 - 1 = c}) -
          (shiftedNatSizeBias D).real {c} * μ.real E₁| ≤ η_step * μ.real E₁)
    (hM₀_log : ((M₀ + 1 : ℕ) : ℝ) ≤ β * Real.log (m : ℝ))
    (hlogM : β * Real.log (m : ℝ) < (M_target : ℝ))
    (hcap_M : ((2 * M₀ + 2 : ℕ) : ℝ) + ((3 * M_target : ℕ) : ℝ) ≤ δ_exp * (m : ℝ))
    {st_init : StubState deg} (hinv_init : StubInv st_init)
    (hVs_init : #st_init.V_seen ≤ M₀ + 1) (hAs_init : #st_init.A ≤ 2 * M₀)
    {v : CompartmentVertex d k m} (hv : v ∉ st_init.V_seen) :
    let μ := compartmentModelMeasure deg
    let Z := shiftedNatSizeBias D
    let E₁ := {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st_init.A st_init.f σ}
    let E_θ := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st_init.A st_init.f σ}
    let Small := {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m : ℝ)}
    let Extinct := {σ | let res := exploreClean deg h J M₀ σ (st_init.nextAttempt v);
      res.2 = true ∧ res.1.totalQueue = 0}
    let p_h := (TauCeti.Probability.pgf id Z)^[h] 0
    let lam_err := (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ (deg v) h}
    let mid_err := (deg v : ℝ) * (gwDescendantMeasure Z h).real (Set.Ico 1 S)
    (E₁ ∩ Extinct ⊆ E₁ ∩ Small) ∧
    (p_h ^ (deg v) - (lam_err + (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step)) *
        μ.real E₁ ≤ μ.real (E₁ ∩ Extinct) ∧
    μ.real (E₁ ∩ Extinct) ≤ (p_h ^ (deg v) + (M₀ : ℝ) * η_step) * μ.real E₁ ∧
    μ.real (E₁ ∩ Small) ≤
      (p_h ^ (deg v) + lam_err + mid_err + (M₀ : ℝ) * Z.real (Set.Ici J) +
          3 * ((M₀ : ℝ) * η_step)) * μ.real E₁ +
        (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real E_θ := by
  classical
  intro μ Z E₁ E_θ Small Extinct p_h lam_err mid_err
  let st₀ := st_init.nextAttempt v
  have hst₀_A : st₀.A = st_init.A := by simp [st₀, StubState.nextAttempt_def]
  have hst₀_f : st₀.f = st_init.f := by simp [st₀, StubState.nextAttempt_def]
  have hst₀_V : st₀.V_seen = insert v st_init.V_seen := by simp [st₀, StubState.nextAttempt_def]
  have hst₀_Vc : #st₀.V_cur = 1 := by simp [st₀, StubState.nextAttempt_def]
  have hst₀_Qc : st₀.Q_cur.length = deg v := by simp [st₀, StubState.nextAttempt_def]
  have hst₀_Qn : st₀.Q_next.length = 0 := by simp [st₀, StubState.nextAttempt_def]
  have hst₀_gen : st₀.gen = 0 := by simp [st₀, StubState.nextAttempt_def]
  have hinv₀ : StubInv st₀ := hinv_init.nextAttempt hv
  have hVs₀ : #st₀.V_seen + M₀ ≤ 2 * M₀ + 2 := by
    have := Finset.card_insert_le v st_init.V_seen; rw [hst₀_V]; omega
  have hAs₀ : #st₀.A + 2 * M₀ ≤ 4 * M₀ := by rw [hst₀_A]; omega
  have hE₁_eq : {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st₀.A st₀.f σ} = E₁ := by
    simp [hst₀_A, hst₀_f, E₁]
  have hbal_allow {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {t : ℝ}
      (hb : IsMacroBalancedMatching deg t σ) : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1
  have hbal_inv {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {t : ℝ}
      (hb : IsMacroBalancedMatching deg t σ) : Function.Involutive σ :=
    (isAllowedPartialMatching_iff.mp (hbal_allow hb)).1
  have hExt_sub : E₁ ∩ Extinct ⊆ E₁ ∩ Small := by
    intro σ ⟨hσE, hok, hq0⟩
    refine ⟨hσE, ?_⟩
    have hallow := hbal_allow hσE.1
    have hsp := exploreClean_spec h J M₀ hallow hinv₀
      (stubCompInv_nextAttempt hσE.2 v) (NoInitHitInv.nextAttempt σ hv)
    have hcomp_eq := componentFinset_eq_V_cur_of_noInitHitInv (hbal_inv hσE.1)
      hsp.2.2.2.2.2.2.2.1 (hsp.2.2.2.2.2.2.2.2.2.2 hok).1 hq0
    have hcard_le : #(componentFinset σ v) ≤ M₀ + 1 := by
      rw [← hcomp_eq]
      have h1 : #(exploreClean deg h J M₀ σ st₀).1.V_cur ≤
          #st₀.V_cur + #((exploreClean deg h J M₀ σ st₀).1.V_cur \ st₀.V_cur) :=
        (Finset.card_le_card fun x hx ↦ by
          by_cases hm : x ∈ st₀.V_cur <;> simp [hm, hx]).trans (Finset.card_union_le _ _)
      have h2 := hsp.2.2.2.2.2.1
      omega
    exact (Nat.cast_le.mpr hcard_le).trans hM₀_log
  let Φ_ext : ℕ → ℕ → ℕ → Bool := fun _ q_c q_n ↦ decide (q_c + q_n = 0)
  let Φ_mid : ℕ → ℕ → ℕ → Bool := fun _ q_c q_n ↦ decide (1 ≤ q_c + q_n ∧ q_c + q_n < S)
  let Φ_true : ℕ → ℕ → ℕ → Bool := fun _ _ _ ↦ true
  have htree_ext := exploreClean_fiber_treeEvalProb_diff_le (deg := deg) (Z := Z) (h := h) (J := J)
    (V_cap := 2 * M₀ + 2) (A_cap := 4 * M₀) (θ₁ := θ₁) hη_nn hone M₀ Φ_ext st₀ hinv₀ hVs₀ hAs₀
  have htree_mid := exploreClean_fiber_treeEvalProb_diff_le (deg := deg) (Z := Z) (h := h) (J := J)
    (V_cap := 2 * M₀ + 2) (A_cap := 4 * M₀) (θ₁ := θ₁) hη_nn hone M₀ Φ_mid st₀ hinv₀ hVs₀ hAs₀
  have htree_true := exploreClean_fiber_treeEvalProb_diff_le (deg := deg) (Z := Z) (h := h) (J := J)
    (V_cap := 2 * M₀ + 2) (A_cap := 4 * M₀) (θ₁ := θ₁) hη_nn hone M₀ Φ_true st₀ hinv₀ hVs₀ hAs₀
  rw [hE₁_eq, hst₀_gen, hst₀_Qc, hst₀_Qn] at htree_ext htree_mid htree_true
  have hExt_set : E₁ ∩ Extinct = E₁ ∩ {σ | let res := exploreClean deg h J M₀ σ st₀;
      res.2 = true ∧ Φ_ext res.1.gen res.1.Q_cur.length res.1.Q_next.length = true} := by
    ext σ; simp [Extinct, Φ_ext, StubState.totalQueue_def, st₀]
  have hExt_lo : (p_h ^ (deg v) - (lam_err + (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step)) *
      μ.real E₁ ≤ μ.real (E₁ ∩ Extinct) := by
    rw [hExt_set]
    have h1 := (abs_le.mp htree_ext).1
    have h2 := sub_treeEvalProb_ext_le Z h J M₀ (deg v) hh1
    dsimp only [p_h, lam_err, Φ_ext] at h1 h2 ⊢
    nlinarith only [h1, h2, measureReal_nonneg (μ := μ) (s := E₁)]
  have hExt_hi : μ.real (E₁ ∩ Extinct) ≤ (p_h ^ (deg v) + (M₀ : ℝ) * η_step) * μ.real E₁ := by
    rw [hExt_set]
    have h1 := (abs_le.mp htree_ext).2
    have h2 := treeEvalProb_ext_le Z h J M₀ (deg v) hh1
    dsimp only [p_h, Φ_ext] at h1 h2 ⊢
    nlinarith only [h1, h2, measureReal_nonneg (μ := μ) (s := E₁)]
  let Fail : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | (exploreClean deg h J M₀ σ st₀).2 = false}
  let Mid : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | let res := exploreClean deg h J M₀ σ st₀;
      res.2 = true ∧ 1 ≤ res.1.totalQueue ∧ res.1.totalQueue < S}
  let Big : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | let res := exploreClean deg h J M₀ σ st₀;
      res.2 = true ∧ S ≤ res.1.totalQueue}
  have hFail_hi : μ.real (E₁ ∩ Fail) ≤
      (lam_err + (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step) * μ.real E₁ := by
    let Pass : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      {σ | let res := exploreClean deg h J M₀ σ st₀;
        res.2 = true ∧ Φ_true res.1.gen res.1.Q_cur.length res.1.Q_next.length = true}
    have hdiff_eq : E₁ ∩ Fail = E₁ \ (E₁ ∩ Pass) := by
      ext σ; by_cases h2 : (exploreClean deg h J M₀ σ st₀).2 = true <;>
        simp [Fail, Pass, Φ_true, h2]
    have hmeas_diff : μ.real (E₁ ∩ Fail) = μ.real E₁ - μ.real (E₁ ∩ Pass) := by
      rw [hdiff_eq, measureReal_sdiff Set.inter_subset_left .of_discrete (measure_ne_top _ _)]
    have h1 := (abs_le.mp htree_true).1
    have h2 := one_sub_treeEvalProb_true_le Z h J M₀ (deg v) hh1
    dsimp only [Pass] at hmeas_diff; rw [hmeas_diff]
    dsimp only [lam_err, Φ_true] at h1 h2 ⊢
    nlinarith only [h1, h2, measureReal_nonneg (μ := μ) (s := E₁)]
  have hMid_hi : μ.real (E₁ ∩ Mid) ≤ (mid_err + (M₀ : ℝ) * η_step) * μ.real E₁ := by
    have hMid_eq : E₁ ∩ Mid = E₁ ∩ {σ | let res := exploreClean deg h J M₀ σ st₀;
        res.2 = true ∧ Φ_mid res.1.gen res.1.Q_cur.length res.1.Q_next.length = true} := by
      ext σ; simp [Mid, Φ_mid, StubState.totalQueue_def]
    rw [hMid_eq]
    have h1 := (abs_le.mp htree_mid).2
    have h2 := treeEvalProb_mid_le Z h J M₀ S (deg v) hh1
    dsimp only [mid_err, Φ_mid] at h1 h2 ⊢
    nlinarith only [h1, h2, measureReal_nonneg (μ := μ) (s := E₁)]
  have hBig_hi : μ.real (E₁ ∩ Big ∩ Small) ≤
      (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real E_θ := by
    obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg) (θ := θ₁)
      (A₀ := st₀.A) (f₀ := st₀.f) (fun σ ↦ (exploreClean deg h J M₀ σ st₀).1)
      (fun σ hb ha ↦ (exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
        (stubCompInv_nextAttempt (hst₀_A ▸ hst₀_f ▸ ha) v) (NoInitHitInv.nextAttempt σ hv)).1)
      (fun σ hb ha ↦ (exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
        (stubCompInv_nextAttempt (hst₀_A ▸ hst₀_f ▸ ha) v)
        (NoInitHitInv.nextAttempt σ hv)).2.2.2.2.2.2.2.2.1)
      (fun σ hb ha ↦ (exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
        (stubCompInv_nextAttempt (hst₀_A ▸ hst₀_f ▸ ha) v)
        (NoInitHitInv.nextAttempt σ hv)).2.2.2.2.2.2.2.2.2.1)
      (fun σ hb ha σ' _ ha' ↦ congrArg Prod.fst (exploreClean_congr_of_agreesOn h J M₀
        (hbal_inv hb) hinv₀ ha ha'))
    let E₁_of (res : StubState deg) :=
      {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn res.A res.f σ}
    let Eθ_of (res : StubState deg) :=
      {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn res.A res.f σ}
    have hEθ_sub : ∀ res ∈ I, Eθ_of res ⊆ E_θ := fun res hres σ hσ ↦ by
      obtain ⟨-, hA_sub, hagr_old, -, -⟩ := hI res hres
      refine ⟨hσ.1, agreesOn_iff.mpr fun x hx ↦ ?_⟩
      exact (agreesOn_iff.mp hσ.2 x (hA_sub (hst₀_A ▸ hx))).trans
        ((agreesOn_iff.mp hagr_old x (hst₀_A ▸ hx)).trans (congrFun hst₀_f x))
    have hEθ_disj : (↑I : Set (StubState deg)).PairwiseDisjoint Eθ_of := by
      intro r₁ hr₁ r₂ hr₂ hne
      obtain ⟨⟨σ₁, hb₁, ha₁, hr₁_eq⟩, -, -, -, -⟩ := hI r₁ hr₁
      obtain ⟨⟨σ₂, hb₂, ha₂, hr₂_eq⟩, -, -, -, -⟩ := hI r₂ hr₂
      refine Set.disjoint_left.mpr fun σ h1 h2 ↦ hne ?_
      have heq1 := congrArg Prod.fst (exploreClean_congr_of_agreesOn h J M₀
        (hbal_inv hb₁) hinv₀ ha₁ (hr₁_eq ▸ h1.2))
      have heq2 := congrArg Prod.fst (exploreClean_congr_of_agreesOn h J M₀
        (hbal_inv hb₂) hinv₀ ha₂ (hr₂_eq ▸ h2.2))
      exact hr₁_eq.symm.trans (heq1.symm.trans (heq2.trans hr₂_eq))
    let I_S := I.filter (fun res ↦ ∃ σ ∈ E₁_of res, σ ∈ Big)
    have hBig_sub : E₁ ∩ Big ∩ Small ⊆ ⋃ res ∈ I_S, (Eθ_of res ∩ Small) := by
      intro σ ⟨⟨hσE₁, hBig⟩, hSmall⟩
      have hσE_mem : σ ∈ {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st₀.A st₀.f σ} := by
        rwa [hE₁_eq]
      rw [hunion] at hσE_mem
      obtain ⟨res, hresI, hb, ha⟩ := Set.mem_iUnion₂.mp hσE_mem
      exact Set.mem_iUnion₂.mpr ⟨res, Finset.mem_filter.mpr ⟨hresI, σ, ⟨hb, ha⟩, hBig⟩,
        ⟨isMacroBalancedMatching_mono_theta hθ₁_le hb, ha⟩, hSmall⟩
    have hres_phase2 : ∀ res ∈ I_S,
        μ.real (Eθ_of res ∩ Small) ≤
          (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real (Eθ_of res) := by
      intro res hres
      obtain ⟨hresI, σ₁, hσ₁, hBig₁⟩ := Finset.mem_filter.mp hres
      obtain ⟨⟨σ₀, hb₀, ha₀, hr_eq⟩, hA_sub, hagr_old, -, -⟩ := hI res hresI
      have hsp₀ := exploreClean_spec h J M₀ (hbal_allow hb₀) hinv₀
        (stubCompInv_nextAttempt (hst₀_A ▸ hst₀_f ▸ ha₀) v) (NoInitHitInv.nextAttempt σ₀ hv)
      have hres_eq_σ₁ := exploreClean_congr_of_agreesOn h J M₀ (hbal_inv hb₀) hinv₀ ha₀
        (hr_eq ▸ hσ₁.2)
      have hS_res : S ≤ res.totalQueue := by rw [← hr_eq, ← hres_eq_σ₁]; exact hBig₁.2
      have hVs_res : #res.V_seen ≤ 2 * M₀ + 2 := by
        have h1 : #res.V_seen ≤ #st₀.V_seen + #(res.V_seen \ st₀.V_seen) :=
          (Finset.card_le_card fun x hx ↦ by
            by_cases hm : x ∈ st₀.V_seen <;> simp [hm, hx]).trans (Finset.card_union_le _ _)
        have h2 : #(res.V_seen \ st₀.V_seen) ≤ M₀ := hr_eq ▸ hsp₀.2.2.2.2.1
        omega
      have hV_cap_res : ∀ c, (#(res.V_seen.filter (·.1 = c)) : ℝ) + ((3 * M_target : ℕ) : ℝ) ≤
          δ_exp * (m : ℝ) := fun c ↦ by
        have h1 : (#(res.V_seen.filter (·.1 = c)) : ℝ) ≤ ((2 * M₀ + 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hVs_res)
        linarith only [h1, hcap_M]
      have hcomp_res : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn res.A res.f σ →
          StubCompInv σ v res := fun σ hb ha ↦ by
        have heq_σ := exploreClean_congr_of_agreesOn h J M₀ (hbal_inv hb₀) hinv₀ ha₀ (hr_eq ▸ ha)
        have hagr_st₀ : AgreesOn st_init.A st_init.f σ := agreesOn_iff.mpr fun x hx ↦
          (agreesOn_iff.mp ha x (hA_sub (hst₀_A ▸ hx))).trans
            ((agreesOn_iff.mp hagr_old x (hst₀_A ▸ hx)).trans (congrFun hst₀_f x))
        have hsp_σ := exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
          (stubCompInv_nextAttempt hagr_st₀ v) (NoInitHitInv.nextAttempt σ hv)
        rw [← hr_eq, ← heq_σ]; exact hsp_σ.2.2.2.2.2.2.2.1
      exact balSet_phase2_small_comp_le hq hs hεc hdeg_sub hloc S M_target hlogM
        (hr_eq ▸ hsp₀.2.2.2.2.2.2.1) hS_res hV_cap_res hcomp_res
    have hsum_Eθ : ∑ res ∈ I_S, μ.real (Eθ_of res) ≤ μ.real E_θ := by
      rw [← measureReal_biUnion_finset
        (hEθ_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)]
      exact measureReal_mono (Set.iUnion₂_subset fun res hres ↦
        hEθ_sub res (Finset.filter_subset _ _ hres)) (measure_ne_top _ _)
    calc μ.real (E₁ ∩ Big ∩ Small)
        ≤ μ.real (⋃ res ∈ I_S, (Eθ_of res ∩ Small)) :=
          measureReal_mono hBig_sub (measure_ne_top _ _)
      _ = ∑ res ∈ I_S, μ.real (Eθ_of res ∩ Small) :=
          measureReal_biUnion_finset (fun r₁ hr₁ r₂ hr₂ hne ↦
            (hEθ_disj (Finset.filter_subset _ _ hr₁) (Finset.filter_subset _ _ hr₂) hne).mono
              Set.inter_subset_left Set.inter_subset_left) (fun _ _ ↦ .of_discrete)
            (fun _ _ ↦ measure_ne_top _ _)
      _ ≤ ∑ res ∈ I_S, (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real (Eθ_of res) :=
          Finset.sum_le_sum hres_phase2
      _ = (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * ∑ res ∈ I_S, μ.real (Eθ_of res) := by
          rw [← Finset.mul_sum]
      _ ≤ (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real E_θ :=
          mul_le_mul_of_nonneg_left hsum_Eθ (by have := hq.1; positivity)
  have hSmall_sub : E₁ ∩ Small ⊆
      (E₁ ∩ Extinct) ∪ (E₁ ∩ Fail) ∪ (E₁ ∩ Mid) ∪ (E₁ ∩ Big ∩ Small) := by
    intro σ ⟨hσE₁, hSmall⟩
    cases hok : (exploreClean deg h J M₀ σ st₀).2
    · exact .inl (.inl (.inr ⟨hσE₁, hok⟩))
    · by_cases hq0 : (exploreClean deg h J M₀ σ st₀).1.totalQueue = 0
      · exact .inl (.inl (.inl ⟨hσE₁, hok, hq0⟩))
      · by_cases hltS : (exploreClean deg h J M₀ σ st₀).1.totalQueue < S
        · exact .inl (.inr ⟨hσE₁, hok, Nat.pos_of_ne_zero hq0, hltS⟩)
        · exact .inr ⟨⟨hσE₁, hok, not_lt.mp hltS⟩, hSmall⟩
  have hSmall_hi : μ.real (E₁ ∩ Small) ≤
      (p_h ^ (deg v) + lam_err + mid_err + (M₀ : ℝ) * Z.real (Set.Ici J) +
          3 * ((M₀ : ℝ) * η_step)) * μ.real E₁ +
        (q_root ^ S + (1 / 2 : ℝ) ^ M_target) * μ.real E_θ := by
    have hu1 := measureReal_union_le (μ := μ) (E₁ ∩ Extinct) (E₁ ∩ Fail)
    have hu2 := measureReal_union_le (μ := μ) ((E₁ ∩ Extinct) ∪ (E₁ ∩ Fail)) (E₁ ∩ Mid)
    have hu3 := measureReal_union_le (μ := μ)
      (((E₁ ∩ Extinct) ∪ (E₁ ∩ Fail)) ∪ (E₁ ∩ Mid)) (E₁ ∩ Big ∩ Small)
    have hm1 := (measureReal_mono hSmall_sub (measure_ne_top _ _)).trans
      (hu3.trans (add_le_add (hu2.trans (add_le_add hu1 le_rfl)) le_rfl))
    linarith only [hm1, hExt_hi, hFail_hi, hMid_hi, hBig_hi]
  exact ⟨hExt_sub, hExt_lo, hExt_hi, hSmall_hi⟩

theorem emptyStubState_extinct_partition {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ θ₁ : ℝ}
    {h J M₀ : ℕ} (v : CompartmentVertex d k m) :
    let μ := compartmentModelMeasure deg
    let st₀ := (emptyStubState deg).nextAttempt v
    let E₁_empty := {σ | IsMacroBalancedMatching deg θ₁ σ}
    let Extinct := {σ | let res := exploreClean deg h J M₀ σ st₀;
      res.2 = true ∧ res.1.totalQueue = 0}
    ∃ I_ext : Finset (StubState deg),
      (∀ st_v ∈ I_ext, StubInv st_v ∧ #st_v.V_seen ≤ M₀ + 1 ∧ #st_v.A ≤ 2 * M₀) ∧
      (↑I_ext : Set (StubState deg)).PairwiseDisjoint
        (fun st_v ↦ {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st_v.A st_v.f σ}) ∧
      E₁_empty ∩ Extinct =
        ⋃ st_v ∈ I_ext, {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st_v.A st_v.f σ} ∧
      μ.real (E₁_empty ∩ Extinct) =
        ∑ st_v ∈ I_ext,
          μ.real {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st_v.A st_v.f σ} := by
  classical
  intro μ st₀ E₁_empty Extinct
  have hbal_allow {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {t : ℝ}
      (hb : IsMacroBalancedMatching deg t σ) : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1
  have hbal_inv {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {t : ℝ}
      (hb : IsMacroBalancedMatching deg t σ) : Function.Involutive σ :=
    (isAllowedPartialMatching_iff.mp (hbal_allow hb)).1
  have hinv_e := stubInv_emptyStubState deg
  have hv_e : v ∉ (emptyStubState deg).V_seen := by simp
  have hinv₀ : StubInv st₀ := hinv_e.nextAttempt hv_e
  have hVs₀ : #st₀.V_seen = 1 := by simp [st₀, StubState.nextAttempt_def]
  have hAs₀ : #st₀.A = 0 := by simp [st₀, StubState.nextAttempt_def]
  have hE_eq : {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st₀.A st₀.f σ} = E₁_empty := by
    ext σ; simp [st₀, StubState.nextAttempt_def, E₁_empty, agreesOn_iff]
  obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg) (θ := θ₁)
    (A₀ := st₀.A) (f₀ := st₀.f) (fun σ ↦ (exploreClean deg h J M₀ σ st₀).1)
    (fun σ hb _ ↦ (exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
      (stubCompInv_nextAttempt (agreesOn_emptyStubState deg σ) v)
      (NoInitHitInv.nextAttempt σ hv_e)).1)
    (fun σ hb _ ↦ (exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
      (stubCompInv_nextAttempt (agreesOn_emptyStubState deg σ) v)
      (NoInitHitInv.nextAttempt σ hv_e)).2.2.2.2.2.2.2.2.1)
    (fun σ hb _ ↦ (exploreClean_spec h J M₀ (hbal_allow hb) hinv₀
      (stubCompInv_nextAttempt (agreesOn_emptyStubState deg σ) v)
      (NoInitHitInv.nextAttempt σ hv_e)).2.2.2.2.2.2.2.2.2.1)
    (fun σ hb ha σ' _ ha' ↦ congrArg Prod.fst (exploreClean_congr_of_agreesOn h J M₀
      (hbal_inv hb) hinv₀ ha ha'))
  let E₁_of (st_v : StubState deg) :=
    {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st_v.A st_v.f σ}
  let I_ext := I.filter (fun st_v ↦ ∃ σ ∈ E₁_of st_v, σ ∈ Extinct)
  have hpart_set : E₁_empty ∩ Extinct = ⋃ st_v ∈ I_ext, E₁_of st_v := by
    have hconst : ∀ st_v ∈ I_ext, ∀ σ ∈ E₁_of st_v, σ ∈ Extinct := by
      intro st_v hst σ hσ
      obtain ⟨hstI, σ₁, hσ₁, hExt₁⟩ := Finset.mem_filter.mp hst
      obtain ⟨⟨σ₀, hb₀, ha₀, hst_eq⟩, -, -, -, -⟩ := hI st_v hstI
      have h1 := exploreClean_congr_of_agreesOn h J M₀ (hbal_inv hb₀) hinv₀ ha₀ (hst_eq ▸ hσ₁.2)
      have h2 := exploreClean_congr_of_agreesOn h J M₀ (hbal_inv hb₀) hinv₀ ha₀ (hst_eq ▸ hσ.2)
      dsimp only [Extinct, Set.mem_ofPred_eq] at hExt₁ ⊢; rwa [h2, ← h1]
    ext σ; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hσE, hExt⟩
      have hmem : σ ∈ {σ | IsMacroBalancedMatching deg θ₁ σ ∧ AgreesOn st₀.A st₀.f σ} := by
        rwa [hE_eq]
      rw [hunion] at hmem
      obtain ⟨st_v, hstI, hb, ha⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨st_v, Finset.mem_filter.mpr ⟨hstI, σ, ⟨hb, ha⟩, hExt⟩, hb, ha⟩
    · rintro ⟨st_v, hst, hb, ha⟩
      have hmem : σ ∈ ⋃ s ∈ I, E₁_of s := Set.mem_iUnion₂.mpr ⟨st_v, Finset.filter_subset _ _ hst,
        hb, ha⟩
      rw [← hunion, hE_eq] at hmem; exact ⟨hmem, hconst st_v hst σ ⟨hb, ha⟩⟩
  refine ⟨I_ext, fun st_v hst ↦ ?_, fun s₁ h1 s₂ h2 hne ↦ ?_, hpart_set, ?_⟩
  · obtain ⟨⟨σ₀, hb₀, _, rfl⟩, -, -, -, -⟩ := hI st_v (Finset.filter_subset _ _ hst)
    have hsp := exploreClean_spec h J M₀ (hbal_allow hb₀) hinv₀
      (stubCompInv_nextAttempt (agreesOn_emptyStubState deg σ₀) v)
      (NoInitHitInv.nextAttempt σ₀ hv_e)
    have hVs : #(exploreClean deg h J M₀ σ₀ st₀).1.V_seen ≤ M₀ + 1 := by
      have h1 : #(exploreClean deg h J M₀ σ₀ st₀).1.V_seen ≤
          #st₀.V_seen + #((exploreClean deg h J M₀ σ₀ st₀).1.V_seen \ st₀.V_seen) :=
        (Finset.card_le_card fun x hx ↦ by
          by_cases hm : x ∈ st₀.V_seen <;> simp [hm, hx]).trans (Finset.card_union_le _ _)
      have h2 := hsp.2.2.2.2.1; omega
    have hAs : #(exploreClean deg h J M₀ σ₀ st₀).1.A ≤ 2 * M₀ := by
      have h1 : #(exploreClean deg h J M₀ σ₀ st₀).1.A ≤
          #st₀.A + #((exploreClean deg h J M₀ σ₀ st₀).1.A \ st₀.A) :=
        (Finset.card_le_card fun x hx ↦ by
          by_cases hm : x ∈ st₀.A <;> simp [hm, hx]).trans (Finset.card_union_le _ _)
      have h2 := hsp.2.2.2.1; omega
    exact ⟨hsp.2.2.2.2.2.2.1, hVs, hAs⟩
  · obtain ⟨⟨σ₁, hb₁, ha₁, hs₁_eq⟩, -, -, -, -⟩ := hI s₁ (Finset.filter_subset _ _ h1)
    obtain ⟨⟨σ₂, hb₂, ha₂, hs₂_eq⟩, -, -, -, -⟩ := hI s₂ (Finset.filter_subset _ _ h2)
    refine Set.disjoint_left.mpr fun σ hs1 hs2 ↦ hne ?_
    have heq1 := congrArg Prod.fst (exploreClean_congr_of_agreesOn h J M₀
      (hbal_inv hb₁) hinv₀ ha₁ (hs₁_eq ▸ hs1.2))
    have heq2 := congrArg Prod.fst (exploreClean_congr_of_agreesOn h J M₀
      (hbal_inv hb₂) hinv₀ ha₂ (hs₂_eq ▸ hs2.2))
    exact hs₁_eq.symm.trans (heq1.symm.trans (heq2.trans hs₂_eq))
  · rw [hpart_set]
    exact measureReal_biUnion_finset
      (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)

end FiberSandwich

end Papers.arxiv_2108_04112
