module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.BGKAsymptoticLimit

/-!
# Asymptotic-Preserving HyQMOM–BGK Lax–Wendroff DG Scheme

Formalizes the multi-iteration asymptotic-preserving property (`numerics_bgk.tex:457-482`,
`(7.27)`–`(7.29)`) of Johnson, Rossmanith, and Vaughan (`arXiv:2111.03709`). Sections 7.1–7.6a
(`1D1V` Boltzmann–BGK moments, HyQMOM–BGK system and source notes, BGK prediction/post-prediction/
correction steps, Radau quadrature equivalence, limiters, and single-step `ε → 0⁺` convergence
theorems) live in `BoltzmannBGK`, `BGKSchemeStep`, and `BGKAsymptoticLimit`; this module proves
the iterated asymptotic-preserving theorem (`hyqmomBGK_asymptotic_preserving`) and its
non-equilibrium realizable non-vacuity witness (`hyqmomBGK_ap_nonvacuous`).

## Source correspondence & notes

`numerics_bgk.tex` lines 457–482 (equations `(7.27)`–`(7.29)`).
Discrepancy proofs for `numerics_bgk.tex:80` and `numerics_bgk.tex:94,98` live in `BoltzmannBGK`.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped Matrix Topology

namespace Papers.arxiv_2111_03709

section AsymptoticPreservingLemma

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private lemma tendsto_primToCons {α : ℝ → Fin 5 → ℝ} {αLim : Fin 5 → ℝ}
    (hα : Filter.Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds αLim))
    (hρ : αLim 0 ≠ 0) (hp : αLim 2 ≠ 0) :
    Filter.Tendsto (fun ε ↦ primToCons (α ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (primToCons αLim)) := by
  have hc := tendsto_pi_nhds.mp hα
  rw [tendsto_pi_nhds]; intro i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [primToCons_apply] using hc 0
  · simpa [primToCons_apply] using (hc 0).mul (hc 1)
  · simpa [primToCons_apply] using ((hc 0).mul ((hc 1).pow 2)).add (hc 2)
  · simpa [primToCons_apply] using
      (((hc 0).mul ((hc 1).pow 3)).add (((hc 2).const_mul 3).mul (hc 1))).add (hc 3)
  · simp only [primToCons_apply, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    exact (((((hc 0).mul ((hc 1).pow 4)).add (((hc 2).const_mul 6).mul ((hc 1).pow 2))).add
      (((hc 3).const_mul 4).mul (hc 1))).add
      ((((((hc 2).pow 2).div (hc 0) hρ).add (((hc 3).pow 2).div (hc 2) hp))).add (hc 4)))

private lemma tendsto_hyqmomFlux_primToCons {α : ℝ → Fin 5 → ℝ} {αLim : Fin 5 → ℝ}
    (hα : Filter.Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds αLim))
    (hρ : αLim 0 ≠ 0) (hp : αLim 2 ≠ 0) :
    Filter.Tendsto (fun ε ↦ hyqmomFlux (primToCons (α ε))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (hyqmomFlux (primToCons αLim))) := by
  have hc := tendsto_pi_nhds.mp hα
  have hpc := tendsto_pi_nhds.mp (tendsto_primToCons hα hρ hp)
  have hev0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ε 0 ≠ 0 := (hc 0).eventually_ne hρ
  have hev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ε 2 ≠ 0 := (hc 2).eventually_ne hp
  have hm5_prim : Filter.Tendsto (fun ε ↦ hyqmomClosureM5Prim (α ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomClosureM5Prim αLim)) := by
    simp_rw [hyqmomClosureM5Prim_def, fourthCentralOfPrim_apply]
    have h4c := ((((hc 2).pow 2).div (hc 0) hρ).add (((hc 3).pow 2).div (hc 2) hp)).add (hc 4)
    exact ((((((hc 0).mul ((hc 1).pow 5)).add (((hc 2).const_mul 10).mul ((hc 1).pow 3))).add
      (((hc 3).const_mul 10).mul ((hc 1).pow 2))).add ((h4c.const_mul 5).mul (hc 1))).add
      (((hc 3).const_mul 2 |>.mul h4c).div (hc 2) hp)).sub
      (((hc 3).pow 3).div ((hc 2).pow 2) (pow_ne_zero 2 hp))
  have hm5 : Filter.Tendsto (fun ε ↦ hyqmomClosureM5Cons (primToCons (α ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomClosureM5Cons (primToCons αLim))) := by
    rw [hyqmomClosureM5Cons_primToCons hρ hp]
    refine hm5_prim.congr' ?_
    filter_upwards [hev0, hev2] with ε h0 h2
    exact (hyqmomClosureM5Cons_primToCons h0 h2).symm
  rw [tendsto_pi_nhds]; intro i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [hyqmomFlux_apply] using hpc 1
  · simpa [hyqmomFlux_apply] using hpc 2
  · simpa [hyqmomFlux_apply] using hpc 3
  · simpa [hyqmomFlux_apply] using hpc 4
  · simpa [hyqmomFlux_apply] using hm5

private lemma tendsto_hyqmomSpectralRadius {q : ℝ → Fin 5 → ℝ} {qLim : Fin 5 → ℝ}
    (hq : Filter.Tendsto q (nhdsWithin 0 (Set.Ioi 0)) (nhds qLim))
    (hρ : qLim 0 ≠ 0) (hp : pressureOfCons qLim ≠ 0) :
    Filter.Tendsto (fun ε ↦ hyqmomSpectralRadius (q ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomSpectralRadius qLim)) := by
  have hc := tendsto_pi_nhds.mp hq
  have hden_ne : qLim 1 ^ 2 - qLim 0 * qLim 2 ≠ 0 := by
    rw [pressureOfCons_apply] at hp; intro h0; apply hp; field_simp [hρ]; linarith
  have hα : Filter.Tendsto (fun ε ↦ consToPrim (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (consToPrim qLim)) := by
    rw [tendsto_pi_nhds]; intro i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simpa [consToPrim_apply] using hc 0
    · simpa [consToPrim_apply, Pi.div_def] using (hc 1).div (hc 0) hρ
    · simpa [consToPrim_apply] using (hc 2).sub (((hc 1).pow 2).div (hc 0) hρ)
    · simpa [consToPrim_apply] using
        ((hc 3).sub (((((hc 1).const_mul 3).mul (hc 2)).div (hc 0) hρ))).add
          ((((hc 1).pow 3).const_mul 2).div ((hc 0).pow 2) (pow_ne_zero 2 hρ))
    · simp only [consToPrim_apply, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      exact (((((hc 2).pow 3).sub ((((hc 1).const_mul 2).mul (hc 2)).mul (hc 3))).add
        ((hc 0).mul ((hc 3).pow 2))).add (((hc 1).pow 2).mul (hc 4))).sub
        (((hc 0).mul (hc 2)).mul (hc 4)) |>.div (((hc 1).pow 2).sub ((hc 0).mul (hc 2))) hden_ne
  have hαc := tendsto_pi_nhds.mp hα
  have hα0 : consToPrim qLim 0 ≠ 0 := by simpa [consToPrim_apply] using hρ
  have hα2 : consToPrim qLim 2 ≠ 0 := by simpa [consToPrim_apply, pressureOfCons_apply] using hp
  have heigA : Filter.Tendsto (fun ε ↦ hyqmomEigA (consToPrim (q ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomEigA (consToPrim qLim))) := by
    simp_rw [hyqmomEigA_def]
    exact (((hαc 2).div (hαc 0) hα0).add ((hαc 4).div (hαc 2) hα2)).add
      (((hαc 3).div ((hαc 2).const_mul 2) (mul_ne_zero two_ne_zero hα2)).pow 2)
  have heigB : Filter.Tendsto (fun ε ↦ hyqmomEigB (consToPrim (q ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomEigB (consToPrim qLim))) := by
    simp_rw [hyqmomEigB_def]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp
      ((((hαc 4).pow 2).div ((hαc 2).pow 2) (pow_ne_zero 2 hα2)).add ((hαc 4).div (hαc 0) hα0))
  have hsqrt : Filter.Tendsto (fun ε ↦ Real.sqrt (hyqmomEigA (consToPrim (q ε)) +
      hyqmomEigB (consToPrim (q ε)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt (hyqmomEigA (consToPrim qLim) + hyqmomEigB (consToPrim qLim)))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp (heigA.add heigB)
  have hvel : Filter.Tendsto (fun ε ↦ velocityOfCons (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (velocityOfCons qLim)) := by
    simp_rw [velocityOfCons_apply]; exact (hc 1).div (hc 0) hρ
  have hheat : Filter.Tendsto (fun ε ↦ heatFluxOfCons (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (heatFluxOfCons qLim)) := by simpa [consToPrim_apply, heatFluxOfCons_apply] using hαc 3
  have hpres : Filter.Tendsto (fun ε ↦ pressureOfCons (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pressureOfCons qLim)) := by simpa [consToPrim_apply, pressureOfCons_apply] using hαc 2
  simp_rw [hyqmomSpectralRadius_eq]
  exact ((hvel.add (hheat.div (hpres.const_mul 2) (mul_ne_zero two_ne_zero hp))).abs).add hsqrt

private lemma tendsto_lxwTimeAvgFlux (M_O : ℕ)
    {WL WR : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WLLim WRLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    (hWL : Filter.Tendsto WL (nhdsWithin 0 (Set.Ioi 0)) (nhds WLLim))
    (hWR : Filter.Tendsto WR (nhdsWithin 0 (Set.Ioi 0)) (nhds WRLim))
    (hL_pos : ∀ a : Fin M_O,
      0 < lxwInterfaceLeft M_O WLLim (glNode M_O a) 0 ∧
      0 < lxwInterfaceLeft M_O WLLim (glNode M_O a) 2)
    (hR_pos : ∀ a : Fin M_O,
      0 < lxwInterfaceRight M_O WRLim (glNode M_O a) 0 ∧
      0 < lxwInterfaceRight M_O WRLim (glNode M_O a) 2) :
    Filter.Tendsto
      (fun ε ↦ lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) (WL ε) (WR ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) WLLim WRLim)) := by
  have hcL := fun b m ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWL b) m
  have hcR := fun b m ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWR b) m
  rw [tendsto_pi_nhds]; intro j
  simp_rw [lxwTimeAvgFlux_apply, lxwInterfaceFlux_apply, rusanovFlux_apply]
  refine (tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_const_nhds.mul ?_).const_mul (1 / 2 : ℝ)
  have hαL : Filter.Tendsto (fun ε ↦ lxwInterfaceLeft M_O (WL ε) (glNode M_O a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lxwInterfaceLeft M_O WLLim (glNode M_O a))) := by
    rw [tendsto_pi_nhds]; intro m; simp_rw [lxwInterfaceLeft_apply]
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hcL b m).mul tendsto_const_nhds
  have hαR : Filter.Tendsto (fun ε ↦ lxwInterfaceRight M_O (WR ε) (glNode M_O a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lxwInterfaceRight M_O WRLim (glNode M_O a))) := by
    rw [tendsto_pi_nhds]; intro m; simp_rw [lxwInterfaceRight_apply]
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hcR b m).mul tendsto_const_nhds
  have hqL := tendsto_primToCons hαL (hL_pos a).1.ne' (hL_pos a).2.ne'
  have hqR := tendsto_primToCons hαR (hR_pos a).1.ne' (hR_pos a).2.ne'
  have hfL := tendsto_hyqmomFlux_primToCons hαL (hL_pos a).1.ne' (hL_pos a).2.ne'
  have hfR := tendsto_hyqmomFlux_primToCons hαR (hR_pos a).1.ne' (hR_pos a).2.ne'
  have hqL0 : 0 < primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) 0 := (hL_pos a).1
  have hqR0 : 0 < primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a)) 0 := (hR_pos a).1
  have hqLp : 0 < pressureOfCons (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a))) := by
    have h2 := congrFun (consToPrim_primToCons (hL_pos a).1.ne' (hL_pos a).2.ne') 2
    have h2' : pressureOfCons (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a))) =
        lxwInterfaceLeft M_O WLLim (glNode M_O a) 2 := by simpa [consToPrim_def] using h2
    rw [h2']; exact (hL_pos a).2
  have hqRp : 0 < pressureOfCons (primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))) := by
    have h2 := congrFun (consToPrim_primToCons (hR_pos a).1.ne' (hR_pos a).2.ne') 2
    have h2' : pressureOfCons (primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))) =
        lxwInterfaceRight M_O WRLim (glNode M_O a) 2 := by simpa [consToPrim_def] using h2
    rw [h2']; exact (hR_pos a).2
  have hmid : Filter.Tendsto
      (fun ε ↦ (1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O (WL ε) (glNode M_O a)) +
        primToCons (lxwInterfaceRight M_O (WR ε) (glNode M_O a))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) +
        primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))))) :=
    (hqL.add hqR).const_smul (1 / 2 : ℝ)
  have hmid_ρ : ((1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) +
      primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a)))) 0 ≠ 0 := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith
  have hmid_p :
      pressureOfCons ((1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) +
        primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a)))) ≠ 0 := by
    have hp_conc := concaveOn_pressureOfCons.2 hqL0 hqR0
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, ← smul_add] at hp_conc
    linarith
  have hlam : Filter.Tendsto
      (fun ε ↦ rusanovInterfaceSpeed hyqmomSpectralRadius
        (primToCons (lxwInterfaceLeft M_O (WL ε) (glNode M_O a)))
        (primToCons (lxwInterfaceRight M_O (WR ε) (glNode M_O a))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (rusanovInterfaceSpeed hyqmomSpectralRadius
        (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)))
        (primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))))) := by
    simp_rw [rusanovInterfaceSpeed_def]
    exact (tendsto_hyqmomSpectralRadius hqL hqL0.ne' hqLp.ne').max
      ((tendsto_hyqmomSpectralRadius hqR hqR0.ne' hqRp.ne').max
        (tendsto_hyqmomSpectralRadius hmid hmid_ρ hmid_p))
  exact (((tendsto_pi_nhds.mp hfL j).add (tendsto_pi_nhds.mp hfR j)).const_mul (1 / 2 : ℝ)).sub
    ((hlam.div_const 2).mul ((tendsto_pi_nhds.mp hqR j).sub (tendsto_pi_nhds.mp hqL j)))

/-- Iterated `J`-step BGK Picard predictor (`bgkPicardStep^J`). -/
def bgkPicardIter (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    ℕ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ
  | 0 => W0
  | j + 1 => bgkPicardStep M_O dt dx ε A (bgkPicardIter M_O dt dx ε A W0 j)

theorem bgkPicardIter_def (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (j : ℕ) :
    bgkPicardIter M_O dt dx ε A W0 j = match j with
      | 0 => W0
      | k + 1 => bgkPicardStep M_O dt dx ε A (bgkPicardIter M_O dt dx ε A W0 k) := by
  cases j <;> rfl

@[simp, grind =] theorem bgkPicardIter_zero (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    bgkPicardIter M_O dt dx ε A W0 0 = W0 := by rfl

@[simp, grind =] theorem bgkPicardIter_succ (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (j : ℕ) :
    bgkPicardIter M_O dt dx ε A W0 (j + 1) =
      bgkPicardStep M_O dt dx ε A (bgkPicardIter M_O dt dx ε A W0 j) := by rfl

/-- Limiting `ε → 0⁺` single Picard step: collision invariants evolve by `lxwPicardStep`, heat
flux is projected to `0`, and modified kurtosis is projected to `2 p^2 / ρ`. -/
def bgkPicardLimitStep (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) : ℝ :=
  let WStar := lxwPicardStep M_O dt dx A W
  if m.val < 3 then WStar b m
  else if m = 3 then 0
  else (C2mat M_O *ᵥ fun a ↦
    2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 / ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)) b

theorem bgkPicardLimitStep_def (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPicardLimitStep M_O dt dx A W b m =
      let WStar := lxwPicardStep M_O dt dx A W
      if m.val < 3 then WStar b m
      else if m = 3 then 0
      else (C2mat M_O *ᵥ fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 /
          ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)) b := by rfl

@[simp, grind =] theorem bgkPicardLimitStep_apply (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPicardLimitStep M_O dt dx A W b m =
      if m.val < 3 then lxwPicardStep M_O dt dx A W b m
      else if m = 3 then 0
      else (C2mat M_O *ᵥ fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ lxwPicardStep M_O dt dx A W c 2) a) ^ 2 /
          ((C1mat M_O *ᵥ fun c ↦ lxwPicardStep M_O dt dx A W c 0) a)) b := by rfl

/-- Iterated `J`-step `ε → 0⁺` limiting Picard predictor (`bgkPicardLimitStep^J`). -/
def bgkPicardLimitIter (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    ℕ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ
  | 0 => W0
  | j + 1 => bgkPicardLimitStep M_O dt dx A (bgkPicardLimitIter M_O dt dx A W0 j)

theorem bgkPicardLimitIter_def (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (j : ℕ) :
    bgkPicardLimitIter M_O dt dx A W0 j = match j with
      | 0 => W0
      | k + 1 => bgkPicardLimitStep M_O dt dx A (bgkPicardLimitIter M_O dt dx A W0 k) := by
  cases j <;> rfl

@[simp, grind =] theorem bgkPicardLimitIter_zero (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    bgkPicardLimitIter M_O dt dx A W0 0 = W0 := by rfl

@[simp, grind =] theorem bgkPicardLimitIter_succ (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W0 : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (j : ℕ) :
    bgkPicardLimitIter M_O dt dx A W0 (j + 1) =
      bgkPicardLimitStep M_O dt dx A (bgkPicardLimitIter M_O dt dx A W0 j) := by rfl

/-- **Main Asymptotic-Preserving Property Lemma** (`numerics_bgk.tex:460–481`): on any periodic
`M_elem`-cell mesh with `0 < M_O`, `0 < dt`, and `J ≥ 1` Picard iterations, as `ε → 0⁺`:
1. The predicted moments `W_i^{n+1/2 (J)}` converge to the equilibrium-relaxed limit `WLim i J`
   (`(7.27)`).
2. The post-prediction conservative BGK source `ΔM_i` converges to `0` (`(7.29a)`).
3. The corrected moments `Q_i^{n+1}` converge to `(QTildeLim_{0..2}, C4mat *ᵥ SHatLim_{3..4})`
   (`(7.29b)`), matching the Maxwell–Boltzmann equilibrium values. -/
theorem hyqmomBGK_asymptotic_preserving {M_elem M_O : ℕ} [NeZero M_elem]
    {dt : ℝ} (hdt : 0 < dt) (dx : ℝ) {J : ℕ} (hJ : 1 ≤ J)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (A : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W0 : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (h_pred : ∀ (i : Fin M_elem) (j : ℕ), j < J →
      let Wj := bgkPicardLimitIter M_O dt dx (A i) (W0 i) j
      let WStar := lxwPicardStep M_O dt dx (A i) Wj
      ∀ a : Fin (M_O * M_O),
        (C1mat M_O *ᵥ fun b ↦ Wj b 0) a ≠ 0 ∧ (C1mat M_O *ᵥ fun b ↦ Wj b 2) a ≠ 0 ∧
        (C1mat M_O *ᵥ fun b ↦ WStar b 0) a ≠ 0 ∧ (C1mat M_O *ᵥ fun b ↦ WStar b 2) a ≠ 0)
    (h_iface : ∀ (i : Fin M_elem) (a : Fin M_O),
      let WJ := bgkPicardLimitIter M_O dt dx (A i) (W0 i) J
      0 < lxwInterfaceLeft M_O WJ (glNode M_O a) 0 ∧
      0 < lxwInterfaceLeft M_O WJ (glNode M_O a) 2 ∧
      0 < lxwInterfaceRight M_O WJ (glNode M_O a) 0 ∧
      0 < lxwInterfaceRight M_O WJ (glNode M_O a) 2)
    (h_corr : ∀ (i : Fin M_elem) (a : Fin M_O),
      let WLim : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
        fun k ↦ bgkPicardLimitIter M_O dt dx (A k) (W0 k) J
      let QTildeLim := lxwCorrStep M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx Q WLim i
      (C3mat M_O *ᵥ fun b ↦ QTildeLim b 0) a ≠ 0)
    (i : Fin M_elem) :
    let W_ε : Fin M_elem → ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
      fun k ε ↦ bgkPicardIter M_O dt dx ε (A k) (W0 k) J
    let WLim : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
      fun k ↦ bgkPicardLimitIter M_O dt dx (A k) (W0 k) J
    let DeltaM_ε : Fin M_elem → ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ :=
      fun k ε ↦ bgkPostPredSourceCons M_O (W_ε k ε)
    let QTildeLim := lxwCorrStep M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx Q WLim i
    (Filter.Tendsto (W_ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (WLim i)) ∧
      (∀ b, WLim i b 3 = 0) ∧
      (fun b ↦ WLim i b 4) = C2mat M_O *ᵥ fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ WLim i c 2) a) ^ 2 /
          ((C1mat M_O *ᵥ fun c ↦ WLim i c 0) a)) ∧
    Filter.Tendsto (DeltaM_ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto
      (fun ε ↦ bgkCorrStep M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx ε Q
        (fun k ↦ W_ε k ε) (fun k ↦ DeltaM_ε k ε) i)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun ℓ m ↦
        if m.val < 3 then QTildeLim ℓ m
        else (C4mat M_O *ᵥ fun a ↦ bgkMaxwellCorrNodes M_O QTildeLim a m) ℓ)) := by
  intro W_ε WLim DeltaM_ε QTildeLim
  have hW_ind : ∀ (k : Fin M_elem) (j : ℕ), j ≤ J →
      Filter.Tendsto (fun ε ↦ bgkPicardIter M_O dt dx ε (A k) (W0 k) j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (bgkPicardLimitIter M_O dt dx (A k) (W0 k) j)) := by
    intro k j hj
    induction j with
    | zero => simp only [bgkPicardIter_zero, bgkPicardLimitIter_zero, tendsto_const_nhds]
    | succ j ih =>
        have hj' : j < J := hj
        have hprev := ih (Nat.le_of_lt hj')
        have hp_j := h_pred k j hj'
        have hstep := hyqmomBGK_pred_limit M_O hdt dx (A k) hprev
          (fun a ↦ (hp_j a).1) (fun a ↦ (hp_j a).2.1)
          (fun a ↦ (hp_j a).2.2.1) (fun a ↦ (hp_j a).2.2.2)
        have hl : bgkPicardLimitIter M_O dt dx (A k) (W0 k) (j + 1) =
            fun b m ↦ if m.val < 3 then lxwPicardStep M_O dt dx (A k)
              (bgkPicardLimitIter M_O dt dx (A k) (W0 k) j) b m
            else if m = 3 then 0
            else (C2mat M_O *ᵥ fun a ↦
              2 * ((C1mat M_O *ᵥ fun c ↦ lxwPicardStep M_O dt dx (A k)
                (bgkPicardLimitIter M_O dt dx (A k) (W0 k) j) c 2) a) ^ 2 /
              ((C1mat M_O *ᵥ fun c ↦ lxwPicardStep M_O dt dx (A k)
                (bgkPicardLimitIter M_O dt dx (A k) (W0 k) j) c 0) a)) b := by
          ext b m; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_def]
        rw [hl]
        simpa only [bgkPicardIter_succ] using hstep
  obtain ⟨J0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  have hWJ_nodes : ∀ (k : Fin M_elem) (a : Fin (M_O * M_O)),
      (C1mat M_O *ᵥ fun b ↦ WLim k b 0) a ≠ 0 ∧ (C1mat M_O *ᵥ fun b ↦ WLim k b 2) a ≠ 0 := by
    intro k a
    have hpJ0 := (h_pred k J0 (Nat.lt_succ_self J0)) a
    have hcol0 : (fun b ↦ WLim k b 0) =
        fun b ↦ lxwPicardStep M_O dt dx (A k)
          (bgkPicardLimitIter M_O dt dx (A k) (W0 k) J0) b 0 := by
      ext b; dsimp only [WLim]; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_apply]; norm_num
    have hcol2 : (fun b ↦ WLim k b 2) =
        fun b ↦ lxwPicardStep M_O dt dx (A k)
          (bgkPicardLimitIter M_O dt dx (A k) (W0 k) J0) b 2 := by
      ext b; dsimp only [WLim]; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_apply]; norm_num
    rw [hcol0, hcol2]; exact ⟨hpJ0.2.2.1, hpJ0.2.2.2⟩
  have hWLim3 : ∀ k b, WLim k b 3 = 0 := fun k b ↦ by
    dsimp only [WLim]; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_apply]; norm_num
  have hWLim4 : ∀ k, (fun b ↦ WLim k b 4) = C2mat M_O *ᵥ fun a ↦
      2 * ((C1mat M_O *ᵥ fun c ↦ WLim k c 2) a) ^ 2 / ((C1mat M_O *ᵥ fun c ↦ WLim k c 0) a) := by
    intro k; ext b
    have hcol0 : (fun c ↦ WLim k c 0) =
        fun c ↦ lxwPicardStep M_O dt dx (A k)
          (bgkPicardLimitIter M_O dt dx (A k) (W0 k) J0) c 0 := by
      ext c; dsimp only [WLim]; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_apply]; norm_num
    have hcol2 : (fun c ↦ WLim k c 2) =
        fun c ↦ lxwPicardStep M_O dt dx (A k)
          (bgkPicardLimitIter M_O dt dx (A k) (W0 k) J0) c 2 := by
      ext c; dsimp only [WLim]; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_apply]; norm_num
    rw [hcol0, hcol2]
    dsimp only [WLim]; rw [bgkPicardLimitIter_succ, bgkPicardLimitStep_apply]; norm_num
  have hDM_tendsto : ∀ k, Filter.Tendsto (DeltaM_ε k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    fun k ↦ hyqmomBGK_postPred_limit M_O (hW_ind k (J0 + 1) le_rfl) (hWLim3 k) (hWLim4 k)
      (fun a ↦ (hWJ_nodes k a).1) (fun a ↦ (hWJ_nodes k a).2)
  have hFL : Filter.Tendsto
      (fun ε ↦ lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius)
        (W_ε (i - 1) ε) (W_ε i ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius)
        (WLim (i - 1)) (WLim i))) :=
    tendsto_lxwTimeAvgFlux M_O
      (hW_ind (i - 1) (J0 + 1) le_rfl) (hW_ind i (J0 + 1) le_rfl)
      (fun a ↦ ⟨(h_iface (i - 1) a).1, (h_iface (i - 1) a).2.1⟩)
      (fun a ↦ ⟨(h_iface i a).2.2.1, (h_iface i a).2.2.2⟩)
  have hFR : Filter.Tendsto
      (fun ε ↦ lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius)
        (W_ε i ε) (W_ε (i + 1) ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius)
        (WLim i) (WLim (i + 1)))) :=
    tendsto_lxwTimeAvgFlux M_O
      (hW_ind i (J0 + 1) le_rfl) (hW_ind (i + 1) (J0 + 1) le_rfl)
      (fun a ↦ ⟨(h_iface i a).1, (h_iface i a).2.1⟩)
      (fun a ↦ ⟨(h_iface (i + 1) a).2.2.1, (h_iface (i + 1) a).2.2.2⟩)
  refine ⟨⟨hW_ind i (J0 + 1) le_rfl, hWLim3 i, hWLim4 i⟩, hDM_tendsto i, ?_⟩
  have hfn : (fun ε ↦ bgkCorrStep M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx ε Q
      (fun k ↦ W_ε k ε) (fun k ↦ DeltaM_ε k ε) i) =
      fun ε ↦ bgkCorrUpdate M_O dt dx ε (Q i) (W_ε i ε) (DeltaM_ε i ε)
        (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) (W_ε (i - 1) ε) (W_ε i ε))
        (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius)
          (W_ε i ε) (W_ε (i + 1) ε)) := by
    funext ε ℓ m; exact bgkCorrStep_def ..
  have hqt : QTildeLim = lxwCorrUpdate M_O dt dx (Q i) (WLim i)
      (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) (WLim (i - 1)) (WLim i))
      (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius)
        (WLim i) (WLim (i + 1))) := by
    funext ℓ; exact lxwCorrStep_def ..
  rw [hfn, hqt]
  exact hyqmomBGK_corr_limit M_O hdt dx (Q i)
    (hW_ind i (J0 + 1) le_rfl) (hDM_tendsto i) hFL hFR
    (fun a ↦ (hWJ_nodes i a).1) (fun a ↦ (hWJ_nodes i a).2)
    (fun a ↦ by simpa only [← hqt] using h_corr i a)

/-- **Intended-domain non-vacuity witness** for `hyqmomBGK_asymptotic_preserving`:
a concrete periodic mesh with `M_O = 2`, `dt = 1 / 10 > 0`, `dx = 1 > 0`, `J = 2 ≥ 1`, and a
strictly realizable **non-equilibrium** initial state `α₀ = ![1, 0, 1, 1, 2]` (`h = 1 ≠ 0`,
`q₀ = primToCons α₀ = ![1, 0, 1, 1, 4]`), proving joint satisfiability of every hypothesis of
`hyqmomBGK_asymptotic_preserving`, exact `WLim = ![1, 0, 1, 0, 2]`, `DeltaM ε → 0`, and
convergence of `bgkCorrStep` to the Maxwellian state `![1, 0, 1, 0, 3]`. -/
theorem hyqmomBGK_ap_nonvacuous :
    ∃ (M_elem : ℕ) (_ : NeZero M_elem) (dt dx : ℝ) (J : ℕ),
      3 ≤ M_elem ∧ 0 < dt ∧ 0 < dx ∧ 1 ≤ J ∧
      ∃ (Q : Fin M_elem → Fin 2 → Fin 5 → ℝ),
        let α₀ : Fin 5 → ℝ := ![1, 0, 1, 1, 2]
        let q₀ : Fin 5 → ℝ := primToCons α₀
        let A : Fin M_elem → Fin 2 → Fin 5 → ℝ := fun i ↦ initPrimProj 2 (Q i)
        let W0 : Fin M_elem → Fin (2 * (2 + 1) / 2) → Fin 5 → ℝ :=
          fun _ b ↦ if b.val = 0 then α₀ else 0
        IsRealizablePrim α₀ ∧ IsRealizableCons q₀ ∧ α₀ 3 ≠ 0 ∧
        (∀ i : Fin M_elem, ∀ j, 1 ≤ j →
          bgkPicardLimitIter 2 dt dx (A i) (W0 i) j =
            fun b ↦ if b.val = 0 then ![1, 0, 1, 0, 2] else 0) ∧
        ∀ i : Fin M_elem,
          Filter.Tendsto
            (fun ε ↦ bgkPostPredSourceCons 2 (bgkPicardIter 2 dt dx ε (A i) (W0 i) J))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
          Filter.Tendsto
            (fun ε ↦ bgkCorrStep 2 (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx ε Q
              (fun k ↦ bgkPicardIter 2 dt dx ε (A k) (W0 k) J)
              (fun k ↦ bgkPostPredSourceCons 2 (bgkPicardIter 2 dt dx ε (A k) (W0 k) J))
              i)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (fun ℓ m ↦ if ℓ.val = 0 then (![1, 0, 1, 0, 3] : Fin 5 → ℝ) m else 0)) := by
  let M_elem : ℕ := 3
  have : NeZero M_elem := ⟨by decide⟩
  let dt : ℝ := 1 / 10
  let dx : ℝ := 1
  let J : ℕ := 2
  have hdt : 0 < dt := by norm_num
  have hdx : 0 < dx := by norm_num
  have hJ : 1 ≤ J := by decide
  let α₀ : Fin 5 → ℝ := ![1, 0, 1, 1, 2]
  let q₀ : Fin 5 → ℝ := primToCons α₀
  let αEq : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
  let qEq : Fin 5 → ℝ := ![1, 0, 1, 0, 3]
  let Q : Fin M_elem → Fin 2 → Fin 5 → ℝ := fun _ ℓ ↦ if ℓ.val = 0 then q₀ else 0
  let A : Fin M_elem → Fin 2 → Fin 5 → ℝ := fun i ↦ initPrimProj 2 (Q i)
  let W0 : Fin M_elem → Fin 3 → Fin 5 → ℝ := fun _ b ↦ if b.val = 0 then α₀ else 0
  let WEq : Fin 3 → Fin 5 → ℝ := fun b ↦ if b.val = 0 then αEq else 0
  have hprim : IsRealizablePrim α₀ := by rw [isRealizablePrim_iff]; norm_num [α₀]
  have hcons : IsRealizableCons q₀ := (isRealizableCons_primToCons_iff α₀).mpr hprim
  have hprimEq : IsRealizablePrim αEq := by rw [isRealizablePrim_iff]; norm_num [αEq]
  have hconsEq : IsRealizableCons (primToCons αEq) :=
    (isRealizableCons_primToCons_iff αEq).mpr hprimEq
  have hq0_eq : consToPrim q₀ = α₀ :=
    consToPrim_primToCons (by norm_num [α₀]) (by norm_num [α₀])
  have hA_eq : ∀ i, A i = fun k : Fin 2 ↦ if k.val = 0 then α₀ else 0 := fun i ↦ by
    ext k m
    simpa [A, hq0_eq] using congrFun (initPrimProj_const (by decide : 0 < 2) q₀
      (by simp [Q]) (fun ℓ hℓ ↦ by dsimp only [Q]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hℓ)
      k) m
  have hW_const : ∀ (v : Fin 5 → ℝ) (m : Fin 5),
      (C1mat 2 *ᵥ fun b : Fin 3 ↦ (if b.val = 0 then v else 0) m) = fun _ ↦ v m :=
    fun v m ↦ by
    ext a
    simp only [Matrix.mulVec, dotProduct, C1mat_apply]
    rw [Fintype.sum_eq_single (0 : Fin 3) fun b hb ↦ by simp [hb]]
    rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl,
      dgSpaceTimeBasisFun_zero (by decide : 0 < 2), one_mul]
    simp
  have hC2_const : ∀ (c : ℝ),
      (C2mat 2 *ᵥ fun _ : Fin (2 * 2) ↦ c) = fun b : Fin 3 ↦ if b.val = 0 then c else 0 :=
    fun c ↦ by
    have h1 : (fun _ : Fin (2 * 2) ↦ c) =
        C1mat 2 *ᵥ fun b : Fin 3 ↦ if b.val = 0 then c else 0 := by
      ext a; simp only [Matrix.mulVec, dotProduct, C1mat_apply]
      rw [Fintype.sum_eq_single (0 : Fin 3) fun b hb ↦ by simp [hb]]
      rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl,
        dgSpaceTimeBasisFun_zero (by decide : 0 < 2), one_mul]
      simp
    rw [h1, Matrix.mulVec_mulVec, C2mat_mul_C1mat, Matrix.one_mulVec]
  have hC4_const : ∀ (c : ℝ),
      (C4mat 2 *ᵥ fun _ : Fin 2 ↦ c) = fun ℓ : Fin 2 ↦ if ℓ.val = 0 then c else 0 :=
    fun c ↦ by
    have h3 : (fun _ : Fin 2 ↦ c) =
        C3mat 2 *ᵥ fun ℓ : Fin 2 ↦ if ℓ.val = 0 then c else 0 := by
      ext a; simp only [Matrix.mulVec, dotProduct, C3mat_apply]
      rw [Fintype.sum_eq_single (0 : Fin 2) fun ℓ hℓ ↦ by simp [hℓ]]
      simp [dgBasisFun_zero]
    rw [h3, Matrix.mulVec_mulVec, C4mat_mul_C3mat, Matrix.one_mulVec]
  have hStar_lt3 : ∀ i (m : Fin 5), m.val < 3 → ∀ b : Fin 3,
      lxwPicardStep 2 dt dx (A i) WEq b m = WEq b m := by
    intro i m hm b
    have hm_eq : α₀ m = αEq m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [α₀, αEq]
    have hRHS_eq : (fun c ↦ lxwPredRHS 2 dt dx (A i) WEq c m) =
        fun c ↦ lxwPredRHS 2 dt dx (fun k ↦ if k.val = 0 then αEq else 0) WEq c m := by
      ext c
      simp only [lxwPredRHS_def, hA_eq i]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [hm_eq]
    rw [lxwPicardStep_def, hRHS_eq, ← lxwPicardStep_def]
    exact congrFun (congrFun (lxwPicardStep_const (by decide : 0 < 2) dt dx αEq) b) m
  have hPicard_eq : ∀ i j, 1 ≤ j →
      bgkPicardLimitIter 2 dt dx (A i) (W0 i) j = WEq := by
    intro i j hj
    induction j with
    | zero => omega
    | succ j ih =>
        rw [bgkPicardLimitIter_succ]
        by_cases hj0 : j = 0
        · subst hj0
          have hStar : lxwPicardStep 2 dt dx (A i) (W0 i) = W0 i := by
            rw [hA_eq i]; exact lxwPicardStep_const (by decide) dt dx α₀
          ext b m
          rw [bgkPicardLimitStep_def, bgkPicardLimitIter_zero, hStar]
          dsimp only
          have hc4 : (C2mat 2 *ᵥ fun a ↦
              2 * ((C1mat 2 *ᵥ fun c ↦ W0 i c 2) a) ^ 2 /
                ((C1mat 2 *ᵥ fun c ↦ W0 i c 0) a)) =
              fun b ↦ if b.val = 0 then 2 else 0 := by
            rw [hW_const α₀ 2, hW_const α₀ 0]
            norm_num [α₀]; simpa only [Fin.val_eq_zero_iff] using hC2_const 2
          rw [hc4]
          rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl <;>
            by_cases hb : b = 0 <;> simp [hb, W0, WEq, α₀, αEq]
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          rw [ih hj1]
          ext b m
          rw [bgkPicardLimitStep_apply]
          rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 5).val < 3) h]
            exact hStar_lt3 i 0 (by decide) b
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : Fin 5).val < 3) h]
            exact hStar_lt3 i 1 (by decide) b
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (2 : Fin 5).val < 3) h]
            exact hStar_lt3 i 2 (by decide) b
          · by_cases hb : b = 0 <;> simp [hb, WEq, αEq]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ (4 : Fin 5).val < 3),
              ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (4 : Fin 5) ≠ 3)]
            have hcol0 : (fun c ↦ lxwPicardStep 2 dt dx (A i) WEq c 0) = fun c ↦ WEq c 0 :=
              funext (hStar_lt3 i 0 (by decide))
            have hcol2 : (fun c ↦ lxwPicardStep 2 dt dx (A i) WEq c 2) = fun c ↦ WEq c 2 :=
              funext (hStar_lt3 i 2 (by decide))
            rw [hcol0, hcol2, hW_const αEq 2, hW_const αEq 0]
            norm_num [αEq]
            rw [hC2_const 2]
            by_cases hb : b = 0 <;> simp [hb, WEq, αEq]
  have h_pred : ∀ (i : Fin M_elem) (j : ℕ), j < J →
      let Wj := bgkPicardLimitIter 2 dt dx (A i) (W0 i) j
      let WStar := lxwPicardStep 2 dt dx (A i) Wj
      ∀ a : Fin (2 * 2),
        (C1mat 2 *ᵥ fun b ↦ Wj b 0) a ≠ 0 ∧ (C1mat 2 *ᵥ fun b ↦ Wj b 2) a ≠ 0 ∧
        (C1mat 2 *ᵥ fun b ↦ WStar b 0) a ≠ 0 ∧ (C1mat 2 *ᵥ fun b ↦ WStar b 2) a ≠ 0 := by
    intro i j hj Wj WStar a
    dsimp only [Wj, WStar]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have hStar : lxwPicardStep 2 dt dx (A i) (W0 i) = W0 i := by
        rw [hA_eq i]; exact lxwPicardStep_const (by decide) dt dx α₀
      rw [bgkPicardLimitIter_zero, hStar]
      have h0 : (C1mat 2 *ᵥ fun b ↦ W0 i b 0) a = 1 := by
        have := congrFun (hW_const α₀ 0) a; norm_num [α₀] at this; exact this
      have h2 : (C1mat 2 *ᵥ fun b ↦ W0 i b 2) a = 1 := by
        have := congrFun (hW_const α₀ 2) a; norm_num [α₀] at this; exact this
      rw [h0, h2]; norm_num
    · have hW1 : bgkPicardLimitIter 2 dt dx (A i) (W0 i) 1 = WEq := hPicard_eq i 1 le_rfl
      have hcol0 : (fun b ↦ lxwPicardStep 2 dt dx (A i) WEq b 0) = fun b ↦ WEq b 0 :=
        funext (hStar_lt3 i 0 (by decide))
      have hcol2 : (fun b ↦ lxwPicardStep 2 dt dx (A i) WEq b 2) = fun b ↦ WEq b 2 :=
        funext (hStar_lt3 i 2 (by decide))
      rw [hW1, hcol0, hcol2]
      have h0 : (C1mat 2 *ᵥ fun b ↦ WEq b 0) a = 1 := by
        have := congrFun (hW_const αEq 0) a; norm_num [αEq] at this; exact this
      have h2 : (C1mat 2 *ᵥ fun b ↦ WEq b 2) a = 1 := by
        have := congrFun (hW_const αEq 2) a; norm_num [αEq] at this; exact this
      rw [h0, h2]; norm_num
  have h_iface : ∀ (i : Fin M_elem) (a : Fin 2),
      let WJ := bgkPicardLimitIter 2 dt dx (A i) (W0 i) J
      0 < lxwInterfaceLeft 2 WJ (glNode 2 a) 0 ∧
      0 < lxwInterfaceLeft 2 WJ (glNode 2 a) 2 ∧
      0 < lxwInterfaceRight 2 WJ (glNode 2 a) 0 ∧
      0 < lxwInterfaceRight 2 WJ (glNode 2 a) 2 := by
    intro i a
    simp only [hPicard_eq i J (by omega), lxwInterfaceLeft_apply, lxwInterfaceRight_apply]
    have hL : ∀ m : Fin 5,
        (∑ b : Fin 3, WEq b m * dgSpaceTimeBasisFun 2 b (glNode 2 a) 1) = αEq m := fun m ↦ by
      rw [Fintype.sum_eq_single (0 : Fin 3) fun b hb ↦ by simp [WEq, hb]]
      rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl,
        dgSpaceTimeBasisFun_zero (by decide : 0 < 2), mul_one]
      simp [WEq]
    have hR : ∀ m : Fin 5,
        (∑ b : Fin 3, WEq b m * dgSpaceTimeBasisFun 2 b (glNode 2 a) (-1)) = αEq m :=
      fun m ↦ by
      rw [Fintype.sum_eq_single (0 : Fin 3) fun b hb ↦ by simp [WEq, hb]]
      rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl,
        dgSpaceTimeBasisFun_zero (by decide : 0 < 2), mul_one]
      simp [WEq]
    simp_rw [hL, hR]
    norm_num [αEq]
  have hWLim_eq : ∀ k : Fin M_elem, bgkPicardLimitIter 2 dt dx (A k) (W0 k) J = WEq :=
    fun k ↦ hPicard_eq k J (by omega)
  have hconsEq_prim : consToPrim (primToCons αEq) = αEq :=
    consToPrim_primToCons (by norm_num [αEq]) (by norm_num [αEq])
  have hQTilde : ∀ i,
      lxwCorrStep 2 (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx Q
        (fun k ↦ bgkPicardLimitIter 2 dt dx (A k) (W0 k) J) i = Q i := by
    intro i; ext ℓ m
    simp_rw [lxwCorrStep_def, hWLim_eq]
    have hWEq_cons :
        WEq = fun b : Fin 3 ↦ if b.val = 0 then consToPrim (primToCons αEq) else 0 := by
      ext b m'; simp [WEq, hconsEq_prim]
    rw [hWEq_cons]
    exact congrFun (lxwCorrUpdate_const_preserved (by decide : 0 < 2)
      (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx hconsEq (Q i) ℓ) m
  have h_corr : ∀ (i : Fin M_elem) (a : Fin 2),
      let WLim : Fin M_elem → Fin 3 → Fin 5 → ℝ :=
        fun k ↦ bgkPicardLimitIter 2 dt dx (A k) (W0 k) J
      let QTildeLim := lxwCorrStep 2 (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx Q WLim i
      (C3mat 2 *ᵥ fun b ↦ QTildeLim b 0) a ≠ 0 := by
    intro i a
    dsimp only
    rw [hQTilde i]
    simp only [Matrix.mulVec, dotProduct, C3mat_apply]
    rw [Fintype.sum_eq_single (0 : Fin 2) fun b hb ↦ by simp [Q, hb]]
    simp [Q, dgBasisFun_zero, q₀, primToCons_apply, α₀]
  refine ⟨M_elem, inferInstance, dt, dx, J, (by decide : 3 ≤ M_elem), hdt, hdx, hJ, Q,
    hprim, hcons, by norm_num [α₀], hPicard_eq, fun i ↦ ?_⟩
  have hap := hyqmomBGK_asymptotic_preserving hdt dx hJ Q A W0 h_pred h_iface h_corr i
  refine ⟨hap.2.1, ?_⟩
  have hq0_0 : q₀ 0 = 1 := by simp [q₀, primToCons_apply, α₀]
  have hq0_1 : q₀ 1 = 0 := by simp [q₀, primToCons_apply, α₀]
  have hq0_2 : q₀ 2 = 1 := by simp [q₀, primToCons_apply, α₀]
  have hlim_eq :
      (fun ℓ (m : Fin 5) ↦
        if m.val < 3 then
          lxwCorrStep 2 (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx Q
            (fun k ↦ bgkPicardLimitIter 2 dt dx (A k) (W0 k) J) i ℓ m
        else (C4mat 2 *ᵥ fun a ↦ bgkMaxwellCorrNodes 2
          (lxwCorrStep 2 (rusanovInterfaceSpeed hyqmomSpectralRadius) dt dx Q
            (fun k ↦ bgkPicardLimitIter 2 dt dx (A k) (W0 k) J) i) a m) ℓ) =
      fun ℓ m ↦ if ℓ.val = 0 then qEq m else 0 := by
    ext ℓ m
    rw [hQTilde i]
    by_cases hm : m.val < 3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      by_cases hℓ : ℓ = 0 <;> rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        simp [Q, qEq, hℓ, hq0_0, hq0_1, hq0_2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hnode : ∀ (a : Fin 2) (m' : Fin 5), (C3mat 2 *ᵥ fun b ↦ Q i b m') a = q₀ m' := by
        intro a m'
        simp only [Matrix.mulVec, dotProduct, C3mat_apply]
        rw [Fintype.sum_eq_single (0 : Fin 2) fun b hb ↦ by simp [Q, hb]]
        simp [Q, dgBasisFun_zero]
      have hmax : ∀ a : Fin 2, bgkMaxwellCorrNodes 2 (Q i) a m = qEq m := fun a ↦ by
        rw [bgkMaxwellCorrNodes_apply]
        simp only [hnode a 0, hnode a 1, hnode a 2, hq0_0, hq0_1, hq0_2]
        rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl <;> norm_num [qEq]
      simp_rw [hmax]
      exact congrFun (hC4_const (qEq m)) ℓ
  dsimp only [A, W0, α₀, qEq] at hap hlim_eq
  simp only [Fin.val_eq_zero_iff] at hap hlim_eq
  rw [hlim_eq] at hap
  simpa only [Fin.val_eq_zero_iff] using hap.2.2

end AsymptoticPreservingLemma

end Papers.arxiv_2111_03709
