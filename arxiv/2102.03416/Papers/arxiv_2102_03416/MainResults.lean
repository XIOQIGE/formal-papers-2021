module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.AppendixLemmas
public import Papers.arxiv_2102_03416.BinaryCoupling
public import Papers.arxiv_2102_03416.BranchingLowerBound
public import Papers.arxiv_2102_03416.LocalSurvivalLowerBound
public import Papers.arxiv_2102_03416.UpperBounds

/-!
# Main Phase-Transition Theorems, Corollaries, and Binary Process Application

This module assembles the headline results of A. M. B. Nascimento, *Multiple Phase Transitions for
an Infinite System of Spiking Neurons* (`arXiv:2102.03416`, Journal of Statistical Physics, 2022):

* **Theorem 2 (`\label{Thm2}`, `\eqref{ub1}`–`\eqref{ub2}`):**
  `Papers.«arxiv-2102.03416».theorem2_critical_bounds` establishes
  $$0 < \gamma_l \le 2\sqrt{w_1 w_2 (d - 1)} - 1 \qquad \text{and} \qquad d - 2 \le \gamma_g \le
  \lambda - 1$$
  for every $d \ge 2$ and every valid interaction weight matrix $w$ on $\mathbb{T}_d$.
* **Theorem 1 (`\label{Thm1}`):**
  `Papers.«arxiv-2102.03416».theorem1_two_phase_transitions` proves $\gamma_l < \gamma_g$ (two phase
  transitions for $\xi_t^{e_o}$) whenever $d > 4 w_1 w_2 + 1$.
* **Corollary 2.1 (`main.tex:237-239`):**
  `Papers.«arxiv-2102.03416».corollary_unitWeight_two_phase_transitions` specializes Theorem 1 to
  $w_{i \to j} = \mathbf{1}\{j \in \mathcal{N}_i\}$, giving $\gamma_l < \gamma_g$ for all $d \ge 6$.
* **Corollary 2.2 (`main.tex:255-261`):**
  `Papers.«arxiv-2102.03416».corollary_at_least_one_phase_transition` establishes
  $0 < \gamma_g \le \lambda - 1$ for all $d \ge 2$.
* **Section 3 Application (`main.tex:442-450`):**
  `Papers.«arxiv-2102.03416».application_binaryProcess_two_phase_transitions` proves
  $0 < \gamma_1 \le 2\sqrt{d - 1} - 1$ and $d - 2 \le \gamma_2 \le d - 1$ for all $d \ge 2$, and
  $\gamma_1 < \gamma_2$ for all $d \ge 6$.
* **Joint Non-Vacuity Witness:**
  `Papers.«arxiv-2102.03416».exists_nonvacuous_two_phase_transition_witness` exhibits a concrete
  non-degenerate parameter triple ($d = 6$, `unitWeight`, $o = \mathrm{regularTreeRoot}\, 6$)
  satisfying all standing and Theorem 1 hypotheses simultaneously.

## Source correspondence

* `main.tex`: Section `\label{SEC2}` (`\label{Thm1}`, Corollary at
  lines 237--239, `\label{Thm2}` / `\eqref{ub1}`--`\eqref{ub2}`, Corollary at lines 255--261) and
  Section `\label{SEC3}` (`Application` at lines 442--450).

## Formalization notes

None (all results in this module hold unconditionally under standard Lean axioms; see
`Papers/arxiv-2102.03416/README.md` for Remark 1 at `main.tex:288-290`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section MainTheorems

/-- **Theorem 2 (`\label{Thm2}`, `\eqref{ub1}`–`\eqref{ub2}`, `main.tex:243-252`):**
For every $d \ge 2$ and every valid interaction weight matrix $w$ on the homogeneous tree
$\mathbb{T}_d$ (`regularTreeGraph d`), the local and global survival critical values satisfy
$$0 < \gamma_l \le 2\sqrt{w_1 w_2 (d - 1)} - 1 \qquad \text{and} \qquad
d - 2 \le \gamma_g \le \lambda - 1.$$ -/
theorem theorem2_critical_bounds {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    (0 < gammaLocal (regularTreeGraph d) w (regularTreeRoot d) ∧
      gammaLocal (regularTreeGraph d) w (regularTreeRoot d) ≤
        2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1) ∧
    ((d : ℝ) - 2 ≤ gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ∧
      gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ≤
        (lambdaSup (regularTreeGraph d) w : ℝ) - 1) :=
  ⟨⟨proposition4_gammaLocal_pos hd w, proposition1_gammaLocal_le hd w⟩,
   ⟨proposition3_gammaGlobal_ge hd w, (proposition2_regularTree hd w).2.2⟩⟩

/-- **Theorem 1 (`\label{Thm1}`, `main.tex:231-233`):**
On the homogeneous tree $\mathbb{T}_d$ (`d ≥ 2`) with valid interaction weight matrix $w$, we have
$\gamma_l < \gamma_g$ (two phase transitions for $\xi_t^{e_o}$) whenever $d > 4 w_1 w_2 + 1$. -/
theorem theorem1_two_phase_transitions {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w]
    (hdom : 4 * w1 hd w * w2 hd w + 1 < d) :
    gammaLocal (regularTreeGraph d) w (regularTreeRoot d) <
      gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) := by
  have hub : gammaLocal (regularTreeGraph d) w (regularTreeRoot d) ≤
      2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 :=
    proposition1_gammaLocal_le hd w
  have hlb : (d : ℝ) - 2 ≤ gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) :=
    proposition3_gammaGlobal_ge hd w
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlt_nat : 4 * w1 hd w * w2 hd w < d - 1 := by omega
  have hlt_real : 4 * (w1 hd w : ℝ) * (w2 hd w : ℝ) < (d : ℝ) - 1 := by
    rw [← hd_sub]
    exact_mod_cast hlt_nat
  have hsq : (w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1) < (((d : ℝ) - 1) / 2) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) < ((d : ℝ) - 1) / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hsq
  linarith

/-- **Corollary 2.1 (`main.tex:237-239`):**
If the weight matrix $w$ satisfies $w_{i \to j} = \mathbf{1}\{j \in \mathcal{N}_i\}$ (`unitWeight`),
then $\gamma_l < \gamma_g$ for all $d \ge 6$. -/
theorem corollary_unitWeight_two_phase_transitions {d : ℕ} (hd : 6 ≤ d) :
    gammaLocal (regularTreeGraph d) (unitWeight (regularTreeGraph d)) (regularTreeRoot d) <
      gammaGlobal (regularTreeGraph d) (unitWeight (regularTreeGraph d)) (regularTreeRoot d) := by
  have hd2 : 2 ≤ d := by omega
  refine theorem1_two_phase_transitions hd2 (unitWeight (regularTreeGraph d)) ?_
  rw [w1_unitWeight hd2, w2_unitWeight hd2]
  omega

/-- **Corollary 2.2 (`main.tex:255-261`):**
For all $d \ge 2$ and every valid interaction weight matrix $w$ on $\mathbb{T}_d$, we have
$$0 < \gamma_g \le \lambda - 1,$$
so the process $\xi_t^{e_o}$ exhibits at least one phase transition. -/
theorem corollary_at_least_one_phase_transition {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    0 < gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ∧
      gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ≤
        (lambdaSup (regularTreeGraph d) w : ℝ) - 1 := by
  have hdeg : ∀ v : RegularTreeVertex d, (regularTreeGraph d).degree v ≤ d :=
    fun v ↦ (degree_regularTreeGraph d v).le
  have hpos_l : 0 < gammaLocal (regularTreeGraph d) w (regularTreeRoot d) :=
    proposition4_gammaLocal_pos hd w
  have hub_g : gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ≤
      (lambdaSup (regularTreeGraph d) w : ℝ) - 1 :=
    (proposition2_regularTree hd w).2.2
  have hne_l : {γ : ℝ | 0 ≤ γ ∧
      0 < probLocalSurvival (regularTreeGraph d) w γ (regularTreeRoot d)}.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h0 : gammaLocal (regularTreeGraph d) w (regularTreeRoot d) = 0 := by
      rw [gammaLocal_def, h_empty, Real.sSup_empty]
    linarith
  have hbdd_g : BddAbove {γ : ℝ | 0 ≤ γ ∧
      0 < probGlobalSurvival (regularTreeGraph d) w γ (regularTreeRoot d)} :=
    ⟨(lambdaSup (regularTreeGraph d) w : ℝ) - 1, fun γ hγ ↦ by
      by_contra hgt
      have h0 := (proposition2_regularTree hd w).2.1 (not_le.mp hgt).le
      linarith [hγ.2]⟩
  have hle_lg : gammaLocal (regularTreeGraph d) w (regularTreeRoot d) ≤
      gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) :=
    gammaLocal_le_gammaGlobal_of_bddAbove (regularTreeGraph d) w hdeg (regularTreeRoot d)
      hne_l hbdd_g
  exact ⟨hpos_l.trans_le hle_lg, hub_g⟩

/-- **Section 3 Application (`main.tex:442-450`):**
For the auxiliary binary spiking process $\eta_t^{e_o}$ (Ferrari et al., 2018) on $\mathbb{T}_d$
($d \ge 2$):
1. $0 < \gamma_1 \le 2\sqrt{d - 1} - 1$;
2. $d - 2 \le \gamma_2 \le d - 1$;
3. for all $d \ge 6$, $\gamma_1 < \gamma_2$ (the binary process $\eta_t^{e_o}$ exhibits two phase
   transitions). -/
theorem application_binaryProcess_two_phase_transitions {d : ℕ} (hd : 2 ≤ d) :
    (0 < gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) ∧
      gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) ≤
        2 * Real.sqrt ((d : ℝ) - 1) - 1) ∧
    ((d : ℝ) - 2 ≤ gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) ∧
      gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) ≤ (d : ℝ) - 1) ∧
    (6 ≤ d →
      gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) <
        gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d)) := by
  let w0 := unitWeight (regularTreeGraph d)
  have hdeg : ∀ v : RegularTreeVertex d, (regularTreeGraph d).degree v ≤ d :=
    fun v ↦ (degree_regularTreeGraph d v).le
  have hbdd_l : BddAbove {γ : ℝ | 0 ≤ γ ∧
      0 < probLocalSurvival (regularTreeGraph d) w0 γ (regularTreeRoot d)} :=
    ⟨(lambdaSup (regularTreeGraph d) w0 : ℝ) - 1, fun γ hγ ↦ by
      by_contra hgt
      have h0 := (proposition2_regularTree hd w0).2.1 (not_le.mp hgt).le
      have hle := probLocalSurvival_le_probGlobalSurvival (regularTreeGraph d) w0 hdeg γ
        (regularTreeRoot d)
      linarith [hγ.2]⟩
  have hbdd_g : BddAbove {γ : ℝ | 0 ≤ γ ∧
      0 < probGlobalSurvival (regularTreeGraph d) w0 γ (regularTreeRoot d)} :=
    ⟨(lambdaSup (regularTreeGraph d) w0 : ℝ) - 1, fun γ hγ ↦ by
      by_contra hgt
      have h0 := (proposition2_regularTree hd w0).2.1 (not_le.mp hgt).le
      linarith [hγ.2]⟩
  have hne_eta_l : {γ : ℝ | 0 ≤ γ ∧
      0 < probEtaLocalSurvival (regularTreeGraph d) γ (regularTreeRoot d)}.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h0 : gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) = 0 := by
      rw [gammaEtaLocal_def, h_empty, Real.sSup_empty]
    linarith [gammaEtaLocal_pos hd]
  have hle_eta_l : gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) ≤
      gammaLocal (regularTreeGraph d) w0 (regularTreeRoot d) :=
    gammaEtaLocal_le_gammaLocal (regularTreeGraph d) w0 (regularTreeRoot d) hne_eta_l hbdd_l
  have hub_l : gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) ≤
      2 * Real.sqrt ((d : ℝ) - 1) - 1 := by
    have h1 := hle_eta_l.trans (proposition1_gammaLocal_le hd w0)
    simpa [w0, w1_unitWeight hd, w2_unitWeight hd] using h1
  have hub_g : gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) ≤ (d : ℝ) - 1 := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have hle_2 : gammaEtaGlobal (regularTreeGraph 2) (regularTreeRoot 2) ≤ (2 : ℝ) - 1 := by
        rw [gammaEtaGlobal_def]
        refine Real.sSup_le ?_ (by norm_num)
        rintro γ ⟨hγ0, hpos⟩
        by_contra hgt
        have hlt : (lambdaSup (regularTreeGraph 2) w0 : ℝ) - 1 < γ := by
          have hlam2 : lambdaSup (regularTreeGraph 2) w0 = 2 := lambdaSup_unitWeight_regularTree 2
          rw [hlam2]; exact not_le.mp hgt
        have h0 := (proposition2_regularTree (by omega : 2 ≤ 2) w0).2.1 hlt.le
        have hle := probEtaGlobalSurvival_le_probGlobalSurvival (regularTreeGraph 2) w0 γ
          (regularTreeRoot 2)
        linarith
      exact hle_2
    · have hne_eta_g : {γ : ℝ | 0 ≤ γ ∧
          0 < probEtaGlobalSurvival (regularTreeGraph d) γ (regularTreeRoot d)}.Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have h0 : gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) = 0 := by
          rw [gammaEtaGlobal_def, h_empty, Real.sSup_empty]
        have hge : (d : ℝ) - 2 ≤ 0 := h0 ▸ gammaEtaGlobal_ge hd
        have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      have h1 := (gammaEtaGlobal_le_gammaGlobal (regularTreeGraph d) w0 (regularTreeRoot d)
        hne_eta_g hbdd_g).trans (proposition2_regularTree hd w0).2.2
      simpa [w0, lambdaSup_unitWeight_regularTree] using h1
  refine ⟨⟨gammaEtaLocal_pos hd, hub_l⟩, ⟨gammaEtaGlobal_ge hd, hub_g⟩, fun hd6 ↦ ?_⟩
  have hlt_sqrt : 2 * Real.sqrt ((d : ℝ) - 1) - 1 < (d : ℝ) - 2 := by
    have hd_r : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
    have hsq : (d : ℝ) - 1 < (((d : ℝ) - 1) / 2) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt ((d : ℝ) - 1) < ((d : ℝ) - 1) / 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      exact hsq
    linarith
  linarith [hub_l, gammaEtaGlobal_ge hd]

/-- Joint non-vacuity witness for Theorem 1 (`\label{Thm1}`), Theorem 2 (`\label{Thm2}`), and
the Corollaries: on the 6-regular tree $\mathbb{T}_6$ (`d = 6`) equipped with `unitWeight`, all
standing and Theorem 1 hypotheses are satisfied simultaneously, `unitConfig (regularTreeRoot 6)` is
non-trivial, and the two phase transitions hold strictly:
`0 < γ_l < γ_g ≤ λ - 1`. -/
theorem exists_nonvacuous_two_phase_transition_witness :
    ∃ (d : ℕ) (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
      (_ : IsValidWeightMatrix (regularTreeGraph d) w),
      4 * w1 hd w * w2 hd w + 1 < d ∧
      totalPotential (unitConfig (regularTreeRoot d)) = 1 ∧
      0 < gammaLocal (regularTreeGraph d) w (regularTreeRoot d) ∧
      gammaLocal (regularTreeGraph d) w (regularTreeRoot d) <
        gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ∧
      gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ≤
        (lambdaSup (regularTreeGraph d) w : ℝ) - 1 := by
  refine ⟨6, by omega, unitWeight (regularTreeGraph 6),
    instIsValidWeightMatrixUnitWeightRegularTree 6, ?_, totalPotential_unitConfig _,
    proposition4_gammaLocal_pos (by omega : 2 ≤ 6) _,
    corollary_unitWeight_two_phase_transitions (by omega : 6 ≤ 6),
    (corollary_at_least_one_phase_transition (by omega : 2 ≤ 6) _).2⟩
  rw [w1_unitWeight (by omega : 2 ≤ 6), w2_unitWeight (by omega : 2 ≤ 6)]
  omega

end MainTheorems

end Papers.arxiv_2102_03416
