module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.BallsInBins
public import Papers.arxiv_2105_00880.ZeroRangeRadonNikodym
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Non-Conservative Zero Range Process: Phase Transition (Theorem 1.1)

This module proves Rubin's monopoly theorem for the auxiliary Balls-in-Bins chain (Theorem 2.1)
and the complete phase-transition theorem for the Non-Conservative Zero
Range process (Theorem 1.1) of Dirk Erhard and Guilherme Reis, *Stochastic
processes with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI
`10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.nczrRefKernel_eq_ballsInBinsKernel`,
  `nczrRefLaw_eq_ballsInBinsLaw`: identification of the auxiliary pure-creation process $K^0$ with
  the nonlinear Balls-in-Bins Markov chain (`ProbabilityTheory.ballsInBinsLaw`) for feedback
  $f(k) = k^p$ ($0^p = 1$).
- `Papers.arxiv_2105_00880.ballsInBins_monopolistic_regime`, `nczrRefLaw_monopoly_eq_one`,
  `nczrRefLaw_pureCreateSet_eq_one`: Theorem 2.1 and almost-sure pure
  creation / monopoly of $K^0$ for $p > 1$.
- `Papers.arxiv_2105_00880.nczrBreakTime`, `nczrBreakIter`: first pure-creation exit stopping
  time $\tau = \inf\{n \ge 0 : H_0^n \notin \mathcal{A}^+\}$ and its
  iterated stopping-time shifts $(\tau_k)_{k \ge 0}$.
- `Papers.arxiv_2105_00880.nczr_supercritical_creat_eq_one`, `nczr_supercritical_mon_eq_one`,
  `nczr_supercritical_creat_and_mon_eq_one`: Theorem 1.1(2) — when $p > 1 + \max\{q, r, 0\}$,
  $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 1$ and $\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 1$ for every
  initial configuration $\eta_0$ on any finite nonempty graph $G$.
- `Papers.arxiv_2105_00880.nczr_subcritical_creat_eq_zero`, `nczr_subcritical_mon_eq_zero`,
  `nczr_phase_transition`: Theorem 1.1(1) and the combined phase transition — when
  $p \le 1 + \max\{q, r\}$ on a connected finite graph with $|V| \ge 2$,
  $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 0$ for every $\eta_0$ (covering $p < 0$ directly via
  empty-site avoidance decay and strictly positive post-entry configurations).

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 2.6 and Section 3.

## Formalization Notes

See `README.md#formalization-notes` (in Theorem 1.1(1), $|V| \ge 2$ and connectedness rule
out isolated vertices where $r$ has no effect; in Theorem 1.1(2), monopoly is proved via the
finite-horizon upper bound $\frac{dH}{dK} \le 1$ on $\mathcal{A}^+$ and monotone limits rather
than an unproved uniform lower bound on $\mathcal{B}^+$).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Section 2.6 & Section 3: Measurability and Bridge to `ballsInBinsLaw` -/

section BallsInBinsBridge

/-- Particle creation `nczrCreate η v` coincides with `ballsInBinsAdd η v`. -/
theorem nczrCreate_eq_ballsInBinsAdd {V : Type*} [DecidableEq V] (η : V → ℕ) (v : V) :
    nczrCreate η v = ballsInBinsAdd η v := by
  rw [nczrCreate_def, ballsInBinsAdd_def]

/-- The NCZR monopoly event `nczrMonEvent V` coincides with `ballsInBinsMonopolyEvent V`. -/
theorem nczrMonEvent_eq_ballsInBinsMonopolyEvent (V : Type*) [DecidableEq V] :
    nczrMonEvent V = ballsInBinsMonopolyEvent V := by
  ext η
  rw [nczrMonEvent_def, ballsInBinsMonopolyEvent_def]
  simp only [Set.mem_ofPred_eq, nczrCreate_eq_ballsInBinsAdd]

/-- Every everywhere pure-creation trajectory lies in $\mathrm{Creat}$. -/
theorem nczrPureCreateSet_subset_nczrCreatEvent (V : Type*) :
    nczrPureCreateSet V ⊆ nczrCreatEvent V := by
  intro η hη
  rw [nczrCreatEvent_eq_exists_pathTail]
  exact ⟨0, by simpa using hη⟩

/-- Every everywhere single-site creation trajectory lies in $\mathrm{Mon}$. -/
theorem nczrPureMonopolySet_subset_nczrMonEvent (V : Type*) :
    nczrPureMonopolySet V ⊆ nczrMonEvent V := by
  intro η hη
  rw [nczrMonEvent_eq_exists_pathTail]
  exact ⟨0, by simpa using hη⟩

private theorem measurable_nczrCreate {V : Type*} (v : V) :
    Measurable (fun η : V → ℕ ↦ nczrCreate η v) := by
  rw [measurable_pi_iff]
  intro u
  have hu_meas : Measurable (fun η : V → ℕ ↦ η u) := measurable_pi_apply u
  by_cases hu : u = v
  · subst hu
    have hfun : (fun η : V → ℕ ↦ nczrCreate η u u) = fun η ↦ η u + 1 :=
      funext fun η ↦ nczrCreate_self η u
    rw [hfun]
    exact hu_meas.add_const 1
  · have hfun : (fun η : V → ℕ ↦ nczrCreate η v u) = fun η ↦ η u :=
      funext fun η ↦ nczrCreate_of_ne η hu
    rw [hfun]
    exact hu_meas

/-- The pure-creation set $\mathcal{A}^+$ is measurable for any countable vertex type `V`. -/
theorem measurableSet_nczrPureCreateSet (V : Type*) [Countable V] :
    MeasurableSet (nczrPureCreateSet V) := by
  have heq : nczrPureCreateSet V =
      ⋂ n : ℕ, ⋃ v : V, {η : ℕ → V → ℕ | η (n + 1) = nczrCreate (η n) v} := by
    ext η
    simp [nczrPureCreateSet_def]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun v ↦ ?_
  exact measurableSet_eq_fun (measurable_pi_apply (n + 1))
    ((measurable_nczrCreate v).comp (measurable_pi_apply n))

/-- The eventual-creation event $\mathrm{Creat}$ is measurable for any countable vertex type. -/
theorem measurableSet_nczrCreatEvent (V : Type*) [Countable V] :
    MeasurableSet (nczrCreatEvent V) := by
  rw [nczrCreatEvent_eq_exists_pathTail]
  have heq : {η : ℕ → V → ℕ | ∃ m : ℕ, pathTail η m ∈ nczrPureCreateSet V} =
      ⋃ m : ℕ, (fun η : ℕ → V → ℕ ↦ pathTail η m) ⁻¹' nczrPureCreateSet V := by
    ext η; simp
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have htail : Measurable (fun η : ℕ → V → ℕ ↦ pathTail η m) := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    have hfn : (fun η : ℕ → V → ℕ ↦ pathTail η m n) = fun η ↦ η (n + m) :=
      funext fun η ↦ pathTail_apply η m n
    rw [hfn]
    exact measurable_pi_apply (n + m)
  exact (measurableSet_nczrPureCreateSet V).preimage htail

/-- The monopoly event $\mathrm{Mon}$ is measurable for any countable vertex type `V`. -/
theorem measurableSet_nczrMonEvent (V : Type*) [Countable V] :
    MeasurableSet (nczrMonEvent V) := by
  classical
  rw [nczrMonEvent_eq_ballsInBinsMonopolyEvent]
  exact measurableSet_ballsInBinsMonopolyEvent V

/-- Outside the single-particle creation image `{nczrCreate η v | v : V}`, the auxiliary
reference kernel `nczrRefKernel V p η` assigns zero mass to any configuration `η'`. -/
theorem nczrRefKernel_apply_of_forall_ne {V : Type*} [Fintype V] [Nonempty V]
    (p : ℝ) (η η' : V → ℕ) (h : ∀ v : V, η' ≠ nczrCreate η v) :
    nczrRefKernel V p η {η'} = 0 := by
  classical
  let S : Finset (V → ℕ) := Finset.univ.image (nczrCreate η)
  have hS_meas : MeasurableSet (S : Set (V → ℕ)) := S.measurableSet
  have hS_prob : nczrRefKernel V p η (S : Set (V → ℕ)) = 1 := by
    have hbi : (S : Set (V → ℕ)) = ⋃ v ∈ (Finset.univ : Finset V), {nczrCreate η v} := by
      ext x; simp [S]
    rw [hbi, measure_biUnion_finset]
    · have hsum : ∑ v : V, nczrRefKernel V p η {nczrCreate η v} =
          ∑ v : V, ENNReal.ofReal (nczrCreateWeight p (η v) / nczrCreateSum p η) := by
        refine Finset.sum_congr rfl fun v _ ↦ nczrRefKernel_apply_create p η v
      rw [hsum]
      have hpos : 0 < nczrCreateSum p η := nczrCreateSum_pos p η
      rw [← ENNReal.ofReal_sum_of_nonneg
          (fun v _ ↦ div_nonneg (nczrCreateWeight_pos p (η v)).le hpos.le),
        ← Finset.sum_div, ← nczrCreateSum_def, div_self hpos.ne', ENNReal.ofReal_one]
    · intro u _ v _ huv
      exact Set.disjoint_singleton.mpr fun heq ↦ huv (nczrCreate_right_injective η heq)
    · intro v _; exact measurableSet_singleton _
  have hcompl : nczrRefKernel V p η (S : Set (V → ℕ))ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hS_meas]
    exact hS_prob
  have hsub : ({η'} : Set (V → ℕ)) ⊆ (S : Set (V → ℕ))ᶜ := by
    intro x hx hmem
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨v, hv⟩
    exact h v hv.symm
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hcompl)

/-- Identification of `nczrRefKernel V p` with `ballsInBinsKernel` for feedback
$k \mapsto \mathrm{nczrCreateWeight}\,p\,k$. -/
theorem nczrRefKernel_eq_ballsInBinsKernel (V : Type*) [Fintype V] [Nonempty V]
    [DecidableEq V] (p : ℝ) :
    nczrRefKernel V p = ballsInBinsKernel (nczrCreateWeight p) (nczrCreateWeight_pos p) := by
  refine Kernel.ext fun η ↦ Measure.ext_of_singleton fun η' ↦ ?_
  by_cases hex : ∃ v : V, η' = nczrCreate η v
  · rcases hex with ⟨v, rfl⟩
    rw [nczrRefKernel_apply_create, nczrCreate_eq_ballsInBinsAdd,
      ballsInBinsKernel_apply_singleton_add, nczrCreateSum_def]
  · push Not at hex
    rw [nczrRefKernel_apply_of_forall_ne p η η' hex, ballsInBinsKernel_apply_singleton,
      ballsInBinsPMF_apply_of_forall_ne]
    intro v hv
    exact hex v (hv.trans (nczrCreate_eq_ballsInBinsAdd η v).symm)

/-- Identification of `nczrRefLaw p η₀` with `ballsInBinsLaw` for feedback
$k \mapsto \mathrm{nczrCreateWeight}\,p\,k$. -/
theorem nczrRefLaw_eq_ballsInBinsLaw {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (p : ℝ) (η₀ : V → ℕ) :
    nczrRefLaw p η₀ = ballsInBinsLaw (nczrCreateWeight p) (nczrCreateWeight_pos p) η₀ := by
  rw [nczrRefLaw_def, ballsInBinsLaw_def]
  congr 1
  exact nczrRefKernel_eq_ballsInBinsKernel V p

/-- **Theorem 2.1 (`\label{thm:Rubin}`, Rubin's construction).** For any positive feedback
function $f : \mathbb{N} \to (0, \infty)$ with $\Sigma(f^{-1}) < \infty$ and any initial
configuration $\eta_0$, the Balls-in-Bins process concentrates probability `1` on the monopoly
event. -/
theorem ballsInBins_monopolistic_regime {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (hsum : seriesSum (fun k ↦ (f k)⁻¹) < ⊤)
    (η₀ : S → ℕ) :
    ballsInBinsLaw f hf η₀ (ballsInBinsMonopolyEvent S) = 1 := by
  have hs : Summable (fun k : ℕ ↦ (f k)⁻¹) :=
    (seriesSum_lt_top_iff fun k ↦ inv_nonneg.mpr (hf k).le).mp hsum
  exact ballsInBinsLaw_monopolyEvent_eq_one hf hs η₀

/-- Summability of $(k^p)^{-1}$ ($0^p = 1$) for $p > 1$. -/
theorem summable_nczrCreateWeight_inv {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (nczrCreateWeight p k)⁻¹) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have h2 : Summable (fun n : ℕ ↦ (nczrCreateWeight p (n + 1))⁻¹) := by
    refine ((summable_nat_add_iff 1).mpr h1).congr fun n ↦ ?_
    simp
  exact (summable_nat_add_iff 1).mp h2

/-- Under $\sum_k (k^p)^{-1} < \infty$, the auxiliary process $K^0$ satisfies
$\mathbb{P}_{\eta_0}(K^0 \in \mathrm{Mon}) = 1$ for every initial configuration $\eta_0$. -/
theorem nczrRefLaw_monopoly_eq_one_of_summable {V : Type*} [Fintype V] [Nonempty V]
    {p : ℝ} (hsum : Summable (fun k : ℕ ↦ (nczrCreateWeight p k)⁻¹)) (η₀ : V → ℕ) :
    nczrRefLaw p η₀ (nczrMonEvent V) = 1 := by
  classical
  rw [nczrRefLaw_eq_ballsInBinsLaw, nczrMonEvent_eq_ballsInBinsMonopolyEvent]
  exact ballsInBinsLaw_monopolyEvent_eq_one (nczrCreateWeight_pos p) hsum η₀

/-- For $p > 1$, the auxiliary process $K^0$ satisfies
$\mathbb{P}_{\eta_0}(K^0 \in \mathrm{Mon}) = 1$ for every initial configuration $\eta_0$. -/
theorem nczrRefLaw_monopoly_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {p : ℝ} (hp : 1 < p) (η₀ : V → ℕ) :
    nczrRefLaw p η₀ (nczrMonEvent V) = 1 :=
  nczrRefLaw_monopoly_eq_one_of_summable (summable_nczrCreateWeight_inv hp) η₀

/-- On a single-vertex space (`|V| = 1`), the auxiliary process $K^0$ concentrates probability `1`
on $\mathrm{Mon}$ for every $p \in \mathbb{R}$. -/
theorem nczrRefLaw_monopoly_eq_one_subsingleton {V : Type*} [Fintype V] [Nonempty V]
    [Subsingleton V] (p : ℝ) (η₀ : V → ℕ) :
    nczrRefLaw p η₀ (nczrMonEvent V) = 1 := by
  classical
  rw [nczrRefLaw_eq_ballsInBinsLaw, nczrMonEvent_eq_ballsInBinsMonopolyEvent]
  exact ballsInBinsLaw_monopolyEvent_subsingleton (nczrCreateWeight p)
    (nczrCreateWeight_pos p) η₀

/-- For every $p \in \mathbb{R}$ and initial configuration $\eta_0$, the auxiliary process $K^0$
concentrates probability `1` on pure-creation trajectories $\mathcal{A}^+$. -/
theorem nczrRefLaw_pureCreateSet_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (p : ℝ) (η₀ : V → ℕ) :
    nczrRefLaw p η₀ (nczrPureCreateSet V) = 1 := by
  classical
  have hae : ∀ᵐ ξ ∂nczrRefLaw p η₀, ξ ∈ nczrPureCreateSet V := by
    rw [nczrRefLaw_eq_ballsInBinsLaw]
    filter_upwards [ae_pure_add_ballsInBinsLaw (nczrCreateWeight p)
      (nczrCreateWeight_pos p) η₀] with ξ ⟨_, hstep⟩
    rw [mem_nczrPureCreateSet_iff]
    intro n
    rcases hstep n with ⟨v, hv⟩
    exact ⟨v, hv.trans (nczrCreate_eq_ballsInBinsAdd (ξ n) v).symm⟩
  exact (mem_ae_iff_prob_eq_one (measurableSet_nczrPureCreateSet V)).mp hae

end BallsInBinsBridge

/-! ### Section 3: Finite-Horizon Prefix Radon–Nikodym Comparison Lemmas -/

section PrefixComparison

private noncomputable def createPrefixOfChoices {V : Type*} (η₀ : V → ℕ) :
    ∀ m : ℕ, (Fin m → V) → (Fin (m + 1) → V → ℕ)
  | 0, _ => fun _ ↦ η₀
  | m + 1, vs =>
    Fin.snoc (createPrefixOfChoices η₀ m (Fin.init vs))
      (nczrCreate (createPrefixOfChoices η₀ m (Fin.init vs) (Fin.last m)) (vs (Fin.last m)))

private theorem subset_range_createPrefixOfChoices {V : Type*} (η₀ : V → ℕ) (m : ℕ) :
    {η : Fin (m + 1) → V → ℕ | nczrPureCreatePrefix η₀ m η} ⊆
      Set.range (createPrefixOfChoices η₀ m) := by
  induction m with
  | zero =>
    intro η hη
    dsimp only [Set.mem_ofPred_eq] at hη
    rw [nczrPureCreatePrefix_def] at hη
    refine ⟨Fin.elim0, ?_⟩
    ext i w
    rw [Fin.eq_zero i, hη.1]
    rfl
  | succ m ih =>
    intro η hη
    dsimp only [Set.mem_ofPred_eq] at hη
    rw [nczrPureCreatePrefix_def] at hη
    have hinit : nczrPureCreatePrefix η₀ m (Fin.init η) := by
      rw [nczrPureCreatePrefix_def]
      refine ⟨by simpa [Fin.init] using hη.1, fun k ↦ ?_⟩
      simpa [Fin.init, Fin.castSucc_succ] using hη.2 k.castSucc
    rcases ih hinit with ⟨vs₀, hvs₀⟩
    rcases hη.2 (Fin.last m) with ⟨v₀, hv₀⟩
    refine ⟨Fin.snoc vs₀ v₀, ?_⟩
    ext i w
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [createPrefixOfChoices, Fin.snoc_last, Fin.init_snoc, hvs₀]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [← hlast, hv₀]
      rfl
    · simp only [createPrefixOfChoices, Fin.snoc_castSucc, Fin.init_snoc, hvs₀]
      rfl

/-- For a finite vertex type `V`, there are only finitely many $(m+1)$-step pure-creation
prefixes starting at $\eta_0$. -/
theorem finite_nczrPureCreatePrefix {V : Type*} [Finite V] (η₀ : V → ℕ) (m : ℕ) :
    Set.Finite {η : Fin (m + 1) → V → ℕ | nczrPureCreatePrefix η₀ m η} := by
  let _ := Fintype.ofFinite V
  exact (Set.finite_range (createPrefixOfChoices η₀ m)).subset
    (subset_range_createPrefixOfChoices η₀ m)

private theorem nczrRnRatio_nonneg {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ) {η : Fin (m + 1) → V → ℕ}
    (hη : nczrPureCreatePrefix η₀ m η) :
    0 ≤ nczrRnRatio G p q r η₀ m η := by
  rw [nczrRnRatio_eq_prod G p q r η₀ m hη]
  exact Finset.prod_nonneg fun k _ ↦
    div_nonneg (nczrCreateSum_pos p _).le (nczrTotalWeight_pos G p q r _).le

private theorem nczrRnRatio_le_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ) {η : Fin (m + 1) → V → ℕ}
    (hη : nczrPureCreatePrefix η₀ m η) :
    nczrRnRatio G p q r η₀ m η ≤ 1 := by
  rw [nczrRnRatio_eq_prod G p q r η₀ m hη]
  have hle : ∏ k : Fin m, (nczrCreateSum p (η k.castSucc) /
        nczrTotalWeight G p q r (η k.castSucc)) ≤ ∏ _k : Fin m, (1 : ℝ) :=
    Finset.prod_le_prod₀
      (fun k _ ↦ div_nonneg (nczrCreateSum_pos p _).le (nczrTotalWeight_pos G p q r _).le)
      (fun k _ ↦ div_le_one_of_le₀ (nczrCreateSum_le_nczrTotalWeight G p q r _)
        (nczrTotalWeight_pos G p q r _).le)
  simpa using hle

private theorem nczrLaw_prefix_singleton_eq_mul_ref {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ) {η : Fin (m + 1) → V → ℕ}
    (hη : nczrPureCreatePrefix η₀ m η) :
    ((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1) {η} =
      ENNReal.ofReal (nczrRnRatio G p q r η₀ m η) *
        ((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1) {η} := by
  have hmeas_p : Measurable (fun h : ℕ → V → ℕ ↦ fun i : Fin (m + 1) ↦ h i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hne1 : ((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1) {η} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [Measure.map_apply hmeas_p (measurableSet_singleton η)]
    exact prob_le_one
  have hne2 : ((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1) {η} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [Measure.map_apply hmeas_p (measurableSet_singleton η)]
    exact prob_le_one
  have href_pos := nczrRefLaw_prefix_real_pos p η₀ m hη
  have hreal : ((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1).real {η} =
      nczrRnRatio G p q r η₀ m η *
        ((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1).real {η} := by
    rw [nczrRnRatio_def, div_mul_cancel₀ _ href_pos.ne']
  have h1 : ((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1) {η} =
      ENNReal.ofReal (((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1).real {η}) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal hne1]
  have h2 : ((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1) {η} =
      ENNReal.ofReal (((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1).real {η}) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal hne2]
  rw [h1, h2, hreal, ENNReal.ofReal_mul (nczrRnRatio_nonneg G p q r η₀ m hη)]

private theorem nczrLaw_finset_prefix_le_mul_ref {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ)
    (F : Finset (Fin (m + 1) → V → ℕ)) {c : ℝ}
    (hc : ∀ η ∈ F, nczrPureCreatePrefix η₀ m η ∧ nczrRnRatio G p q r η₀ m η ≤ c) :
    nczrLaw G p q r η₀ {h | (fun i : Fin (m + 1) ↦ h i.1) ∈ F} ≤
      ENNReal.ofReal c * nczrRefLaw p η₀ {k | (fun i : Fin (m + 1) ↦ k i.1) ∈ F} := by
  have hmeas_p : Measurable (fun h : ℕ → V → ℕ ↦ fun i : Fin (m + 1) ↦ h i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hF_meas : MeasurableSet (F : Set (Fin (m + 1) → V → ℕ)) := F.measurableSet
  have hpre_eq : ∀ μ : Measure (ℕ → V → ℕ),
      μ {h | (fun i : Fin (m + 1) ↦ h i.1) ∈ F} =
        ∑ η ∈ F, (μ.map fun h (i : Fin (m + 1)) ↦ h i.1) {η} := by
    intro μ
    change μ ((fun h (i : Fin (m + 1)) ↦ h i.1) ⁻¹' (F : Set (Fin (m + 1) → V → ℕ))) = _
    rw [← Measure.map_apply hmeas_p hF_meas]
    have hbi : (F : Set (Fin (m + 1) → V → ℕ)) = ⋃ η ∈ F, {η} := by ext x; simp
    rw [hbi, measure_biUnion_finset]
    · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
    · intro a _; exact measurableSet_singleton a
  rw [hpre_eq (nczrLaw G p q r η₀), hpre_eq (nczrRefLaw p η₀), Finset.mul_sum]
  refine Finset.sum_le_sum fun η hηF ↦ ?_
  rcases hc η hηF with ⟨hpre, hrat⟩
  rw [nczrLaw_prefix_singleton_eq_mul_ref G p q r η₀ m hpre]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrat) bot_le

private theorem nczrLaw_finset_prefix_ge_mul_ref {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ)
    (F : Finset (Fin (m + 1) → V → ℕ)) {c : ℝ}
    (hc : ∀ η ∈ F, nczrPureCreatePrefix η₀ m η ∧ c ≤ nczrRnRatio G p q r η₀ m η) :
    ENNReal.ofReal c * nczrRefLaw p η₀ {k | (fun i : Fin (m + 1) ↦ k i.1) ∈ F} ≤
      nczrLaw G p q r η₀ {h | (fun i : Fin (m + 1) ↦ h i.1) ∈ F} := by
  have hmeas_p : Measurable (fun h : ℕ → V → ℕ ↦ fun i : Fin (m + 1) ↦ h i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hF_meas : MeasurableSet (F : Set (Fin (m + 1) → V → ℕ)) := F.measurableSet
  have hpre_eq : ∀ μ : Measure (ℕ → V → ℕ),
      μ {h | (fun i : Fin (m + 1) ↦ h i.1) ∈ F} =
        ∑ η ∈ F, (μ.map fun h (i : Fin (m + 1)) ↦ h i.1) {η} := by
    intro μ
    change μ ((fun h (i : Fin (m + 1)) ↦ h i.1) ⁻¹' (F : Set (Fin (m + 1) → V → ℕ))) = _
    rw [← Measure.map_apply hmeas_p hF_meas]
    have hbi : (F : Set (Fin (m + 1) → V → ℕ)) = ⋃ η ∈ F, {η} := by ext x; simp
    rw [hbi, measure_biUnion_finset]
    · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
    · intro a _; exact measurableSet_singleton a
  rw [hpre_eq (nczrLaw G p q r η₀), hpre_eq (nczrRefLaw p η₀), Finset.mul_sum]
  refine Finset.sum_le_sum fun η hηF ↦ ?_
  rcases hc η hηF with ⟨hpre, hrat⟩
  rw [nczrLaw_prefix_singleton_eq_mul_ref G p q r η₀ m hpre]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrat) bot_le

/-- Uniform positive lower bound on $\mathbb{P}_{\eta_0}(H \in \mathcal{A}^+)$ from a uniform
positive lower bound $\delta > 0$ on $\frac{dH}{dK}(\eta_0^m)$. -/
theorem nczrLaw_pureCreateSet_ge_of_rnRatio_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p q r : ℝ) {δ : ℝ}
    (hδ : ∀ (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ),
      nczrPureCreatePrefix η₀ m η → δ ≤ nczrRnRatio G p q r η₀ m η)
    (η₀ : V → ℕ) :
    ENNReal.ofReal δ ≤ nczrLaw G p q r η₀ (nczrPureCreateSet V) := by
  let C : ℕ → Set (ℕ → V → ℕ) := fun m ↦
    {h | (fun i : Fin (m + 1) ↦ h i.1) ∈ (finite_nczrPureCreatePrefix η₀ m).toFinset}
  have hC_meas : ∀ m : ℕ, MeasurableSet (C m) := fun m ↦ by
    have hmeas_p : Measurable (fun h : ℕ → V → ℕ ↦ fun i : Fin (m + 1) ↦ h i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    exact (finite_nczrPureCreatePrefix η₀ m).toFinset.measurableSet.preimage hmeas_p
  have hC_mem : ∀ m : ℕ, ∀ h : ℕ → V → ℕ,
      h ∈ C m ↔ h 0 = η₀ ∧ ∀ k : Fin m, ∃ v : V, h (k.1 + 1) = nczrCreate (h k.1) v := by
    intro m h
    simp only [C, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, nczrPureCreatePrefix_def]
    rfl
  have hC_anti : Antitone C := by
    intro m n hmn h hh
    rw [hC_mem] at hh ⊢
    exact ⟨hh.1, fun k ↦ hh.2 ⟨k.1, lt_of_lt_of_le k.2 hmn⟩⟩
  have hInter : ⋂ m : ℕ, C m = {h : ℕ → V → ℕ | h 0 = η₀} ∩ nczrPureCreateSet V := by
    ext h
    simp only [Set.mem_iInter, hC_mem, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_nczrPureCreateSet_iff]
    constructor
    · intro hm
      exact ⟨(hm 0).1, fun k ↦ (hm (k + 1)).2 ⟨k, Nat.lt_succ_self k⟩⟩
    · rintro ⟨h0, hstep⟩ m
      exact ⟨h0, fun k ↦ hstep k.1⟩
  have href_C : ∀ m : ℕ, nczrRefLaw p η₀ (C m) = 1 := by
    intro m
    have hsub : {k : ℕ → V → ℕ | k 0 = η₀} ∩ nczrPureCreateSet V ⊆ C m := by
      rw [← hInter]; exact Set.iInter_subset C m
    have hm0 : MeasurableSet {k : ℕ → V → ℕ | k 0 = η₀} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have h0 : nczrRefLaw p η₀ {k : ℕ → V → ℕ | k 0 = η₀} = 1 := by
      rw [nczrRefLaw_def]
      exact (mem_ae_iff_prob_eq_one hm0).mp
        (markovChainLaw_dirac_ae_apply_zero (nczrRefKernel V p) η₀)
    have h1 := nczrRefLaw_pureCreateSet_eq_one (V := V) p η₀
    have hinter1 : nczrRefLaw p η₀ ({k : ℕ → V → ℕ | k 0 = η₀} ∩ nczrPureCreateSet V) = 1 := by
      have hm1 := measurableSet_nczrPureCreateSet V
      have hcompl0 : nczrRefLaw p η₀ {k : ℕ → V → ℕ | k 0 = η₀}ᶜ = 0 :=
        (prob_compl_eq_zero_iff hm0).mpr h0
      have hcompl1 : nczrRefLaw p η₀ (nczrPureCreateSet V)ᶜ = 0 :=
        (prob_compl_eq_zero_iff hm1).mpr h1
      rw [← prob_compl_eq_zero_iff (hm0.inter hm1), Set.compl_inter]
      exact nonpos_iff_eq_zero.mp
        ((measure_union_le _ _).trans (by rw [hcompl0, hcompl1]; simp))
    exact le_antisymm prob_le_one (hinter1 ▸ measure_mono hsub)
  have hlow_m : ∀ m : ℕ, ENNReal.ofReal δ ≤ nczrLaw G p q r η₀ (C m) := by
    intro m
    have hge := nczrLaw_finset_prefix_ge_mul_ref G p q r η₀ m
      (finite_nczrPureCreatePrefix η₀ m).toFinset (c := δ)
      (fun η hη ↦ by
        rw [Set.Finite.mem_toFinset] at hη
        exact ⟨hη, hδ η₀ m η hη⟩)
    rw [href_C m, mul_one] at hge
    exact hge
  have htend := tendsto_measure_iInter_atTop (fun m ↦ (hC_meas m).nullMeasurableSet)
    hC_anti ⟨0, measure_ne_top (nczrLaw G p q r η₀) _⟩
  rw [hInter] at htend
  have hlim : ENNReal.ofReal δ ≤
      nczrLaw G p q r η₀ ({h : ℕ → V → ℕ | h 0 = η₀} ∩ nczrPureCreateSet V) :=
    ge_of_tendsto' htend hlow_m
  exact hlim.trans (measure_mono Set.inter_subset_right)

/-- On pure-creation trajectories $\mathcal{A}^+$, the non-monopoly event has probability zero
under $\mathbb{P}_{\eta_0}$ whenever $p > 1$. -/
theorem nczrLaw_pureCreateSet_inter_compl_monEvent_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p q r : ℝ} (hp : 1 < p) (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrPureCreateSet V ∩ (nczrMonEvent V)ᶜ) = 0 := by
  let noMonBy : ℕ → ℕ → Set (ℕ → V → ℕ) := fun K M ↦
    {h | ∀ w : V, ∃ n : ℕ, K ≤ n ∧ n < M ∧ h (n + 1) ≠ nczrCreate (h n) w}
  let noMonAfter : ℕ → Set (ℕ → V → ℕ) := fun K ↦
    {h | ∀ w : V, ∃ n : ℕ, K ≤ n ∧ h (n + 1) ≠ nczrCreate (h n) w}
  have hstep_meas : ∀ (n : ℕ) (w : V),
      MeasurableSet {h : ℕ → V → ℕ | h (n + 1) ≠ nczrCreate (h n) w} := fun n w ↦
    (measurableSet_eq_fun (measurable_pi_apply (n + 1))
      ((measurable_nczrCreate w).comp (measurable_pi_apply n))).compl
  have hnoMonBy_meas : ∀ K M : ℕ, MeasurableSet (noMonBy K M) := by
    intro K M
    have heq : noMonBy K M =
        ⋂ w : V, ⋃ n ∈ Finset.Ico K M, {h : ℕ → V → ℕ | h (n + 1) ≠ nczrCreate (h n) w} := by
      ext h
      simp only [noMonBy, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
        Finset.mem_Ico, exists_prop]
      exact forall_congr' fun w ↦ exists_congr fun n ↦ and_assoc.symm
    rw [heq]
    exact MeasurableSet.iInter fun w ↦ Finset.measurableSet_biUnion _ fun n _ ↦ hstep_meas n w
  have hnoMonAfter_meas : ∀ K : ℕ, MeasurableSet (noMonAfter K) := by
    intro K
    have heq : noMonAfter K =
        ⋂ w : V, ⋃ n : {n : ℕ // K ≤ n},
          {h : ℕ → V → ℕ | h (n.1 + 1) ≠ nczrCreate (h n.1) w} := by
      ext h
      simp [noMonAfter]
    rw [heq]
    exact MeasurableSet.iInter fun w ↦ MeasurableSet.iUnion fun n ↦ hstep_meas n.1 w
  have hUnion_M : ∀ K : ℕ, ⋃ M : ℕ, noMonBy K M = noMonAfter K := by
    intro K
    ext h
    simp only [Set.mem_iUnion, noMonBy, noMonAfter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, hM⟩ w
      rcases hM w with ⟨n, hnK, _, hne⟩
      exact ⟨n, hnK, hne⟩
    · intro hK
      choose fn hfnK hfne using hK
      refine ⟨Finset.univ.sup fn + 1, fun w ↦ ⟨fn w, hfnK w, ?_, hfne w⟩⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ w))
  have hInter_K : ⋂ K : ℕ, noMonAfter K = (nczrMonEvent V)ᶜ := by
    ext h
    simp only [Set.mem_iInter, noMonAfter, Set.mem_ofPred_eq, Set.mem_compl_iff,
      mem_nczrMonEvent_iff_exists, not_exists, not_forall]
    constructor
    · intro hAll w K
      rcases hAll K w with ⟨n, hnK, hne⟩
      exact ⟨n, hnK, hne⟩
    · intro hNot K w
      rcases hNot w K with ⟨n, hnK, hne⟩
      exact ⟨n, hnK, hne⟩
  have h0_null : nczrLaw G p q r η₀ {h : ℕ → V → ℕ | h 0 ≠ η₀} = 0 := by
    rw [nczrLaw_def]
    exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (nczrKernel G p q r) η₀)
  have hKM_bound : ∀ K M : ℕ,
      nczrLaw G p q r η₀ (nczrPureCreateSet V ∩ noMonBy K M) ≤
        nczrRefLaw p η₀ (noMonBy K M) := by
    intro K M
    let P : Set (Fin (M + 1) → V → ℕ) :=
      {η | nczrPureCreatePrefix η₀ M η ∧
        ∀ w : V, ∃ n : Fin M, K ≤ n.1 ∧ η n.succ ≠ nczrCreate (η n.castSucc) w}
    have hP_fin : Set.Finite P :=
      (finite_nczrPureCreatePrefix η₀ M).subset fun _ h ↦ h.1
    let F := hP_fin.toFinset
    have hsub1 : {h : ℕ → V → ℕ | h 0 = η₀} ∩ (nczrPureCreateSet V ∩ noMonBy K M) ⊆
        {h | (fun i : Fin (M + 1) ↦ h i.1) ∈ F} := by
      rintro h ⟨h0, hA, hB⟩
      simp only [F, Set.Finite.mem_toFinset, P, Set.mem_ofPred_eq, nczrPureCreatePrefix_def]
      refine ⟨⟨h0, fun k ↦ (mem_nczrPureCreateSet_iff.mp hA) k.1⟩, fun w ↦ ?_⟩
      rcases hB w with ⟨n, hnK, hnM, hne⟩
      exact ⟨⟨n, hnM⟩, hnK, hne⟩
    have hsub2 : {h : ℕ → V → ℕ | (fun i : Fin (M + 1) ↦ h i.1) ∈ F} ⊆ noMonBy K M := by
      intro h hh w
      simp only [F, Set.Finite.mem_toFinset, P, Set.mem_ofPred_eq] at hh
      rcases hh.2 w with ⟨n, hnK, hne⟩
      exact ⟨n.1, hnK, n.2, hne⟩
    have heq0 : nczrLaw G p q r η₀ (nczrPureCreateSet V ∩ noMonBy K M) =
        nczrLaw G p q r η₀ ({h : ℕ → V → ℕ | h 0 = η₀} ∩
          (nczrPureCreateSet V ∩ noMonBy K M)) := by
      have hm0 : MeasurableSet {h : ℕ → V → ℕ | h 0 = η₀} :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      have hsplit := measure_inter_add_sdiff (μ := nczrLaw G p q r η₀)
        (nczrPureCreateSet V ∩ noMonBy K M) hm0
      have hdiff0 : nczrLaw G p q r η₀ ((nczrPureCreateSet V ∩ noMonBy K M) \
          {h : ℕ → V → ℕ | h 0 = η₀}) = 0 :=
        measure_mono_null (fun h hh ↦ hh.2) h0_null
      rw [hdiff0, add_zero, Set.inter_comm] at hsplit
      exact hsplit.symm
    have hF_le := nczrLaw_finset_prefix_le_mul_ref G p q r η₀ M F
      (fun η hη ↦ by
        rw [Set.Finite.mem_toFinset] at hη
        exact ⟨hη.1, nczrRnRatio_le_one G p q r η₀ M hη.1⟩)
    rw [ENNReal.ofReal_one, one_mul] at hF_le
    rw [heq0]
    exact (measure_mono hsub1).trans (hF_le.trans (measure_mono hsub2))
  have hK_bound : ∀ K : ℕ,
      nczrLaw G p q r η₀ (nczrPureCreateSet V ∩ noMonAfter K) ≤
        nczrRefLaw p η₀ (noMonAfter K) := by
    intro K
    have hmono1 : Monotone (fun M ↦ nczrPureCreateSet V ∩ noMonBy K M) := by
      intro M₁ M₂ hM h hh
      refine ⟨hh.1, fun w ↦ ?_⟩
      rcases hh.2 w with ⟨n, hnK, hnM, hne⟩
      exact ⟨n, hnK, lt_of_lt_of_le hnM hM, hne⟩
    have hmono2 : Monotone (fun M ↦ noMonBy K M) := by
      intro M₁ M₂ hM h hh w
      rcases hh w with ⟨n, hnK, hnM, hne⟩
      exact ⟨n, hnK, lt_of_lt_of_le hnM hM, hne⟩
    have ht1 := tendsto_measure_iUnion_atTop (μ := nczrLaw G p q r η₀) hmono1
    have ht2 := tendsto_measure_iUnion_atTop (μ := nczrRefLaw p η₀) hmono2
    rw [← Set.inter_iUnion, hUnion_M K] at ht1
    rw [hUnion_M K] at ht2
    exact le_of_tendsto_of_tendsto' ht1 ht2 (hKM_bound K)
  have hanti1 : Antitone (fun K ↦ nczrPureCreateSet V ∩ noMonAfter K) := by
    intro K₁ K₂ hK h hh
    refine ⟨hh.1, fun w ↦ ?_⟩
    rcases hh.2 w with ⟨n, hnK, hne⟩
    exact ⟨n, le_trans hK hnK, hne⟩
  have hanti2 : Antitone (fun K ↦ noMonAfter K) := by
    intro K₁ K₂ hK h hh w
    rcases hh w with ⟨n, hnK, hne⟩
    exact ⟨n, le_trans hK hnK, hne⟩
  have ht1 := tendsto_measure_iInter_atTop (μ := nczrLaw G p q r η₀)
    (fun K ↦ ((measurableSet_nczrPureCreateSet V).inter (hnoMonAfter_meas K)).nullMeasurableSet)
    hanti1 ⟨0, measure_ne_top (nczrLaw G p q r η₀) _⟩
  have ht2 := tendsto_measure_iInter_atTop (μ := nczrRefLaw p η₀)
    (fun K ↦ (hnoMonAfter_meas K).nullMeasurableSet)
    hanti2 ⟨0, measure_ne_top (nczrRefLaw p η₀) _⟩
  rw [← Set.inter_iInter, hInter_K] at ht1
  rw [hInter_K] at ht2
  have hfin := le_of_tendsto_of_tendsto' ht1 ht2 hK_bound
  have href0 : nczrRefLaw p η₀ (nczrMonEvent V)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_nczrMonEvent V)).mpr
      (nczrRefLaw_monopoly_eq_one hp η₀)
  rw [href0] at hfin
  exact nonpos_iff_eq_zero.mp hfin

/-- Under an eventual smallness bound $\sup_{\eta_0^m \in \mathcal{A}^+} \frac{dH}{dK}(\eta_0^m)
< \varepsilon$, pure-creation trajectories have probability zero:
$\mathbb{P}_{\eta_0}(H \in \mathcal{A}^+) = 0$. -/
theorem nczrLaw_pureCreateSet_eq_zero_of_rnRatio_eventually_lt {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ)
    (hlt : ∀ {ε : ℝ}, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ η : Fin (m + 1) → V → ℕ,
      nczrPureCreatePrefix η₀ m η → nczrRnRatio G p q r η₀ m η < ε) :
    nczrLaw G p q r η₀ (nczrPureCreateSet V) = 0 := by
  have h0_null : nczrLaw G p q r η₀ {h : ℕ → V → ℕ | h 0 ≠ η₀} = 0 := by
    rw [nczrLaw_def]
    exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (nczrKernel G p q r) η₀)
  have heq0 : nczrLaw G p q r η₀ (nczrPureCreateSet V) =
      nczrLaw G p q r η₀ ({h : ℕ → V → ℕ | h 0 = η₀} ∩ nczrPureCreateSet V) := by
    have hm0 : MeasurableSet {h : ℕ → V → ℕ | h 0 = η₀} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hsplit := measure_inter_add_sdiff (μ := nczrLaw G p q r η₀) (nczrPureCreateSet V) hm0
    have hdiff0 : nczrLaw G p q r η₀ (nczrPureCreateSet V \ {h : ℕ → V → ℕ | h 0 = η₀}) = 0 :=
      measure_mono_null (fun h hh ↦ hh.2) h0_null
    rw [hdiff0, add_zero, Set.inter_comm] at hsplit
    exact hsplit.symm
  have hle_eps : ∀ {ε : ℝ}, 0 < ε →
      nczrLaw G p q r η₀ (nczrPureCreateSet V) ≤ ENNReal.ofReal ε := by
    intro ε hε
    rcases hlt hε with ⟨m₀, hm₀⟩
    let F := (finite_nczrPureCreatePrefix η₀ m₀).toFinset
    have hsub : {h : ℕ → V → ℕ | h 0 = η₀} ∩ nczrPureCreateSet V ⊆
        {h | (fun i : Fin (m₀ + 1) ↦ h i.1) ∈ F} := by
      rintro h ⟨h0, hA⟩
      simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, nczrPureCreatePrefix_def]
      exact ⟨h0, fun k ↦ (mem_nczrPureCreateSet_iff.mp hA) k.1⟩
    have hF_le := nczrLaw_finset_prefix_le_mul_ref G p q r η₀ m₀ F
      (fun η hη ↦ by
        rw [Set.Finite.mem_toFinset] at hη
        exact ⟨hη, (hm₀ m₀ le_rfl η hη).le⟩)
    rw [heq0]
    exact (measure_mono hsub).trans (hF_le.trans (mul_le_of_le_one_right' prob_le_one))
  by_contra hne
  have hfin : nczrLaw G p q r η₀ (nczrPureCreateSet V) ≠ ⊤ :=
    measure_ne_top (nczrLaw G p q r η₀) _
  set x : ℝ := (nczrLaw G p q r η₀ (nczrPureCreateSet V)).toReal
  have hx_pos : 0 < x := ENNReal.toReal_pos hne hfin
  have hx_eq : nczrLaw G p q r η₀ (nczrPureCreateSet V) = ENNReal.ofReal x :=
    (ENNReal.ofReal_toReal hfin).symm
  have h1 : ENNReal.ofReal x ≤ ENNReal.ofReal (x / 2) :=
    hx_eq ▸ hle_eps (half_pos hx_pos)
  rw [ENNReal.ofReal_le_ofReal_iff (half_pos hx_pos).le] at h1
  linarith

end PrefixComparison

/-! ### Section 3: Pure-Creation Exit Stopping Time $\tau$ and Iterates $(\tau_k)_{k \ge 0}$ -/

section BreakStoppingTimes

/-- First step $n \ge 1$ at which a trajectory `h : ℕ → V → ℕ` fails to perform a pure particle
creation (`\label{eq:stoppNCZR}`: $\tau = \inf\{n \ge 0 : H_0^n \notin \mathcal{A}^+\}$). -/
noncomputable def nczrBreakTime (V : Type*) (h : ℕ → V → ℕ) : WithTop ℕ := by
  classical
  exact if hex : ∃ n : ℕ, 1 ≤ n ∧ ∀ v : V, h n ≠ nczrCreate (h (n - 1)) v then
    WithTop.some (Nat.find hex)
  else ⊤

/-- Defining formula for `nczrBreakTime`. -/
theorem nczrBreakTime_def (V : Type*) (h : ℕ → V → ℕ) :
    nczrBreakTime V h =
      by classical
         exact if hex : ∃ n : ℕ, 1 ≤ n ∧ ∀ v : V, h n ≠ nczrCreate (h (n - 1)) v then
           WithTop.some (Nat.find hex)
         else ⊤ := by
  rw [nczrBreakTime]

/-- Characterization of `nczrBreakTime V h ≤ m`: some step `n ∈ [1, m]` is not a pure creation. -/
theorem nczrBreakTime_le_coe_iff {V : Type*} (h : ℕ → V → ℕ) (m : ℕ) :
    nczrBreakTime V h ≤ WithTop.some m ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∀ v : V, h n ≠ nczrCreate (h (n - 1)) v := by
  classical
  rw [nczrBreakTime_def]
  split_ifs with hex
  · rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      rcases Nat.find_spec hex with ⟨h1, hv⟩
      exact ⟨Nat.find hex, h1, hle, hv⟩
    · rintro ⟨n, h1, hnm, hv⟩
      exact (Nat.find_le ⟨h1, hv⟩).trans hnm
  · constructor
    · intro htop
      exact False.elim (WithTop.coe_ne_top (top_le_iff.mp htop))
    · rintro ⟨n, h1, _, hv⟩
      exact False.elim (hex ⟨n, h1, hv⟩)

/-- `nczrBreakTime V h = ⊤` holds if and only if `h ∈ nczrPureCreateSet V`. -/
@[simp]
theorem nczrBreakTime_eq_top_iff {V : Type*} {h : ℕ → V → ℕ} :
    nczrBreakTime V h = ⊤ ↔ h ∈ nczrPureCreateSet V := by
  classical
  rw [nczrBreakTime_def, mem_nczrPureCreateSet_iff]
  split_ifs with hex
  · simp only [WithTop.coe_ne_top, false_iff]
    intro hall
    rcases hex with ⟨n, hn1, hv⟩
    rcases hall (n - 1) with ⟨v, heq⟩
    apply hv v
    simpa [Nat.sub_add_cancel hn1] using heq
  · simp only [true_iff]
    push Not at hex
    intro k
    exact hex (k + 1) (Nat.le_add_left 1 k)

/-- `nczrBreakTime V h ≠ ⊤` holds if and only if `h ∉ nczrPureCreateSet V`. -/
theorem nczrBreakTime_ne_top_iff {V : Type*} {h : ℕ → V → ℕ} :
    nczrBreakTime V h ≠ ⊤ ↔ h ∉ nczrPureCreateSet V :=
  not_congr nczrBreakTime_eq_top_iff

private theorem measurableSet_piLE_of_factors_prefix {V : Type*} [Finite V] (m : ℕ)
    (P : (Fin (m + 1) → V → ℕ) → Prop) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ) m]
      {h : ℕ → V → ℕ | P (fun i : Fin (m + 1) ↦ h i.1)} := by
  rw [Filtration.piLE_eq_comap_prefix m]
  exact ⟨{w : Fin (m + 1) → V → ℕ | P w},
    Set.Countable.measurableSet (Set.to_countable _), rfl⟩

/-- `nczrBreakTime V` is a stopping time for the natural filtration `Filtration.piLE` on
`ℕ → V → ℕ`. -/
theorem isStoppingTime_nczrBreakTime (V : Type*) [Finite V] :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ)) (nczrBreakTime V) := by
  intro m
  have heq : {ω : ℕ → V → ℕ | nczrBreakTime V ω ≤ WithTop.some m} =
      {ω : ℕ → V → ℕ | ∃ n : Fin (m + 1),
        1 ≤ n.1 ∧ ∀ v : V, ω n.1 ≠ nczrCreate (ω (n.1 - 1)) v} := by
    ext h
    simp only [Set.mem_ofPred_eq, nczrBreakTime_le_coe_iff]
    constructor
    · rintro ⟨n, h1, hnm, hv⟩
      exact ⟨⟨n, Nat.lt_succ_of_le hnm⟩, h1, hv⟩
    · rintro ⟨n, h1, hv⟩
      exact ⟨n.1, h1, Nat.lt_succ_iff.mp n.2, hv⟩
  change MeasurableSet[Filtration.piLE m] {ω : ℕ → V → ℕ | nczrBreakTime V ω ≤ WithTop.some m}
  rw [heq]
  exact measurableSet_piLE_of_factors_prefix m fun w ↦
    ∃ n : Fin (m + 1), 1 ≤ n.1 ∧ ∀ v : V,
      w n ≠ nczrCreate (w ⟨n.1 - 1, lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩) v

/-- Iterated pure-creation break stopping times $(\tau_k)_{k \ge 0}$: $\tau_0 = 0$ and
$\tau_{k+1}(h) = \tau_k(h) + \tau(h_{\tau_k(h)}^\infty)$ on $\{\tau_k < \infty\}$. -/
noncomputable def nczrBreakIter (V : Type*) : ℕ → (ℕ → V → ℕ) → WithTop ℕ
  | 0, _ => 0
  | k + 1, h =>
    WithTop.recTopCoe ⊤
      (fun n : ℕ ↦ WithTop.some n + nczrBreakTime V (pathTail h n))
      (nczrBreakIter V k h)

/-- Base case `nczrBreakIter V 0 h = 0`. -/
@[simp]
theorem nczrBreakIter_zero (V : Type*) (h : ℕ → V → ℕ) :
    nczrBreakIter V 0 h = 0 := by
  rw [nczrBreakIter]

/-- Recursive formula for `nczrBreakIter V (k + 1) h`. -/
theorem nczrBreakIter_succ (V : Type*) (k : ℕ) (h : ℕ → V → ℕ) :
    nczrBreakIter V (k + 1) h =
      WithTop.recTopCoe ⊤
        (fun n : ℕ ↦ WithTop.some n + nczrBreakTime V (pathTail h n))
        (nczrBreakIter V k h) := by
  rw [nczrBreakIter]

/-- Once `nczrBreakIter V k h = ⊤`, all subsequent iterates stay `⊤`. -/
@[simp]
theorem nczrBreakIter_succ_of_eq_top {V : Type*} {k : ℕ} {h : ℕ → V → ℕ}
    (hk : nczrBreakIter V k h = ⊤) :
    nczrBreakIter V (k + 1) h = ⊤ := by
  rw [nczrBreakIter_succ, hk, WithTop.recTopCoe_top]

/-- When `nczrBreakIter V k h = n`, `nczrBreakIter V (k + 1) h` shifts by `nczrBreakTime` along
the tail path `pathTail h n`. -/
@[simp]
theorem nczrBreakIter_succ_of_eq_coe {V : Type*} {k n : ℕ} {h : ℕ → V → ℕ}
    (hk : nczrBreakIter V k h = WithTop.some n) :
    nczrBreakIter V (k + 1) h = WithTop.some n + nczrBreakTime V (pathTail h n) := by
  rw [nczrBreakIter_succ, hk]
  rfl

private theorem isStoppingTime_measurableSet_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | τ ω = WithTop.some n} := by
  induction n with
  | zero =>
    have heq : {ω | τ ω = WithTop.some 0} = {ω | τ ω ≤ WithTop.some 0} := by
      ext ω
      change τ ω = 0 ↔ τ ω ≤ 0
      exact nonpos_iff_eq_zero.symm
    rw [heq]
    exact hτ 0
  | succ n _ =>
    have heq : {ω | τ ω = WithTop.some (n + 1)} =
        {ω | τ ω ≤ WithTop.some (n + 1)} \ {ω | τ ω ≤ WithTop.some n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      induction τ ω using WithTop.recTopCoe with
      | top =>
        constructor
        · intro h; exact False.elim (WithTop.top_ne_coe h)
        · rintro ⟨hle, _⟩; exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hle))
      | coe k =>
        simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
        omega
    rw [heq]
    exact (hτ (n + 1)).diff ((ℱ.mono (Nat.le_succ n)) _ (hτ n))

/-- Every iterated break time `nczrBreakIter V k` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_nczrBreakIter (V : Type*) [Finite V] (k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ)) (nczrBreakIter V k) := by
  induction k with
  | zero =>
    have heq : nczrBreakIter V 0 = fun _ ↦ (0 : WithTop ℕ) :=
      funext fun h ↦ nczrBreakIter_zero V h
    rw [heq]
    exact isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ)) 0
  | succ k ih =>
    intro m
    have heq : {ω : ℕ → V → ℕ | nczrBreakIter V (k + 1) ω ≤ WithTop.some m} =
        ⋃ n ∈ Finset.range (m + 1),
          ({ω | nczrBreakIter V k ω = WithTop.some n} ∩
            {ω | nczrBreakTime V (pathTail ω n) ≤ WithTop.some (m - n)}) := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_inter_iff]
      induction hk : nczrBreakIter V k h using WithTop.recTopCoe with
      | top =>
        rw [nczrBreakIter_succ_of_eq_top hk]
        constructor
        · intro hle; exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hle))
        · rintro ⟨i, _, hi, _⟩; exact False.elim (WithTop.top_ne_coe hi)
      | coe n =>
        rw [nczrBreakIter_succ_of_eq_coe hk]
        simp only [WithTop.coe_eq_coe]
        induction ht : nczrBreakTime V (pathTail h n) using WithTop.recTopCoe with
        | top =>
          rw [WithTop.add_top]
          constructor
          · intro hle; exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hle))
          · rintro ⟨i, _, hi, hle⟩
            have hni : n = i := hi
            subst hni
            rw [ht] at hle
            exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hle))
        | coe d =>
          rw [← WithTop.coe_add, WithTop.coe_le_coe]
          constructor
          · intro hle
            refine ⟨n, by omega, rfl, ?_⟩
            rw [ht, WithTop.coe_le_coe]
            omega
          · rintro ⟨i, _, hi, hle⟩
            have hni : n = i := hi
            subst hni
            rw [ht, WithTop.coe_le_coe] at hle
            omega
    change MeasurableSet[Filtration.piLE m]
      {ω : ℕ → V → ℕ | nczrBreakIter V (k + 1) ω ≤ WithTop.some m}
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    refine MeasurableSet.inter ?_ ?_
    · exact ((Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ)).mono hnm) _
        (isStoppingTime_measurableSet_eq ih n)
    · have htail_eq :
          {ω : ℕ → V → ℕ | nczrBreakTime V (pathTail ω n) ≤ WithTop.some (m - n)} =
            {ω : ℕ → V → ℕ | ∃ j : Fin (m - n + 1),
              1 ≤ j.1 ∧ ∀ v : V,
                ω (j.1 + n) ≠ nczrCreate (ω ((j.1 - 1) + n)) v} := by
        ext h
        simp only [Set.mem_ofPred_eq, nczrBreakTime_le_coe_iff, pathTail_apply]
        constructor
        · rintro ⟨j, hj1, hjm, hv⟩
          exact ⟨⟨j, Nat.lt_succ_of_le hjm⟩, hj1, hv⟩
        · rintro ⟨j, hj1, hv⟩
          exact ⟨j.1, hj1, Nat.lt_succ_iff.mp j.2, hv⟩
      rw [htail_eq]
      exact measurableSet_piLE_of_factors_prefix m fun w ↦
        ∃ j : Fin (m - n + 1), 1 ≤ j.1 ∧ ∀ v : V,
          w ⟨j.1 + n, by omega⟩ ≠ nczrCreate (w ⟨(j.1 - 1) + n, by omega⟩) v

/-- If some iterated break stopping time reaches `⊤`, then the trajectory lies in
$\mathrm{Creat}$. -/
theorem exists_pathTail_mem_nczrPureCreateSet_of_nczrBreakIter_eq_top {V : Type*}
    {h : ℕ → V → ℕ} (hex : ∃ k : ℕ, nczrBreakIter V k h = ⊤) :
    h ∈ nczrCreatEvent V := by
  classical
  let k := Nat.find hex
  have hk_top : nczrBreakIter V k h = ⊤ := Nat.find_spec hex
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    have hzero : nczrBreakIter V 0 h = ⊤ := h0 ▸ hk_top
    simp at hzero
  obtain ⟨j, hj_succ⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
  have hj_lt : j < k := hj_succ ▸ Nat.lt_succ_self j
  have hj_ne_top : nczrBreakIter V j h ≠ ⊤ := Nat.find_min hex hj_lt
  have hj1_top : nczrBreakIter V (j + 1) h = ⊤ := by
    change nczrBreakIter V j.succ h = ⊤
    rw [← hj_succ]
    exact hk_top
  induction hj : nczrBreakIter V j h using WithTop.recTopCoe with
  | top => exact False.elim (hj_ne_top hj)
  | coe m =>
    rw [nczrBreakIter_succ_of_eq_coe hj, WithTop.add_eq_top] at hj1_top
    rcases hj1_top with htop | hbreak
    · exact False.elim (WithTop.coe_ne_top htop)
    · rw [nczrCreatEvent_eq_exists_pathTail]
      exact ⟨m, nczrBreakTime_eq_top_iff.mp hbreak⟩

/-- Strong-Markov geometric decay bound: if
$\mathbb{P}_\eta(\mathcal{A}^+) \ge \delta$ uniformly in $\eta \in \mathbb{N}^V$, then
$\mathbb{P}_{\eta_0}(\tau_k < \infty) \le (1 - \delta)^k$ for all $k \in \mathbb{N}$. -/
theorem nczrLaw_nczrBreakIter_ne_top_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p q r : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ η : V → ℕ, ENNReal.ofReal δ ≤ nczrLaw G p q r η (nczrPureCreateSet V))
    (η₀ : V → ℕ) (k : ℕ) :
    nczrLaw G p q r η₀ {h | nczrBreakIter V k h ≠ ⊤} ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
  have h1_step : ∀ η : V → ℕ,
      nczrLaw G p q r η {ξ | nczrBreakTime V ξ ≠ ⊤} ≤ ENNReal.ofReal (1 - δ) := by
    intro η
    have hset : {ξ : ℕ → V → ℕ | nczrBreakTime V ξ ≠ ⊤} = (nczrPureCreateSet V)ᶜ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, nczrBreakTime_eq_top_iff]
    rw [hset, prob_compl_eq_one_sub (measurableSet_nczrPureCreateSet V),
      ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hlow η) 1
  induction k with
  | zero =>
    simp [nczrBreakIter_zero]
  | succ k ih =>
    let τ_k := nczrBreakIter V k
    have hτ_k : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ)) τ_k :=
      isStoppingTime_nczrBreakIter V k
    have hB_eq : {ξ : ℕ → V → ℕ | nczrBreakTime V ξ ≠ ⊤} = (nczrPureCreateSet V)ᶜ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, nczrBreakTime_eq_top_iff]
    have hB_meas : MeasurableSet {ξ : ℕ → V → ℕ | nczrBreakTime V ξ ≠ ⊤} := by
      rw [hB_eq]
      exact (measurableSet_nczrPureCreateSet V).compl
    have hinter_eq : {h : ℕ → V → ℕ | nczrBreakIter V (k + 1) h ≠ ⊤} =
        Set.univ ∩ {h | τ_k h ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift (V → ℕ))^[n]) τ_k ⁻¹'
            {ξ | nczrBreakTime V ξ ≠ ⊤} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.univ_inter, Set.mem_inter_iff, Set.mem_preimage]
      induction hk : τ_k h using WithTop.recTopCoe with
      | top =>
        have hk' : nczrBreakIter V k h = ⊤ := hk
        rw [nczrBreakIter_succ_of_eq_top hk']
        simp
      | coe n =>
        have hk' : nczrBreakIter V k h = WithTop.some n := hk
        have hstop : stoppedValue (fun m ↦ (shift (V → ℕ))^[m]) τ_k h = pathTail h n := by
          change (shift (V → ℕ))^[(τ_k h).untopA] h = pathTail h n
          rw [hk]
          exact (pathTail_eq_shift_iterate h n).symm
        rw [hstop, nczrBreakIter_succ_of_eq_coe hk', ne_eq, WithTop.add_eq_top]
        simp
    rw [hinter_eq, nczrLaw_def,
      Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
        (Measure.dirac η₀) (nczrKernel G p q r) hτ_k MeasurableSet.univ hB_meas]
    have hlint :
        ∫⁻ h in Set.univ ∩ {h | τ_k h ≠ ⊤},
          markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ_k h))
            (nczrKernel G p q r) {ξ | nczrBreakTime V ξ ≠ ⊤}
          ∂markovChainLaw (Measure.dirac η₀) (nczrKernel G p q r) ≤
        ∫⁻ _ in Set.univ ∩ {h | τ_k h ≠ ⊤}, ENNReal.ofReal (1 - δ)
          ∂markovChainLaw (Measure.dirac η₀) (nczrKernel G p q r) := by
      refine setLIntegral_mono'
        (MeasurableSet.univ.inter ((measurableSet_singleton ⊤).preimage hτ_k.measurable').compl)
        fun h _ ↦ ?_
      rw [← nczrLaw_def]
      exact h1_step _
    refine hlint.trans ?_
    rw [setLIntegral_const, Set.univ_inter, ← nczrLaw_def]
    calc ENNReal.ofReal (1 - δ) * nczrLaw G p q r η₀ {h | τ_k h ≠ ⊤}
        ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ k) :=
          mul_le_mul_of_nonneg_left ih bot_le
      _ = ENNReal.ofReal ((1 - δ) * (1 - δ) ^ k) :=
          (ENNReal.ofReal_mul (sub_nonneg.mpr hδ1)).symm
      _ = ENNReal.ofReal ((1 - δ) ^ (k + 1)) := by rw [pow_succ']

end BreakStoppingTimes

/-! ### Section 3: Main Phase-Transition Theorems (Theorem 1.1 `\label{thm:NCZR}`) -/

section MainTheorems

/-- **Theorem 1.1, Case 2 (`\label{thm:NCZR}`, supercritical creation):** when
$p > 1 + \max\{q, r, 0\}$, $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 1$ for every initial
configuration $\eta_0$ on any finite nonempty graph $G$. -/
theorem nczr_supercritical_creat_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p q r : ℝ} (hp : 1 + max q (max r 0) < p) (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrCreatEvent V) = 1 := by
  obtain ⟨δ, hδ0, hδ_bound⟩ := nczrRnRatio_exists_pos_lower_bound G hp
  have hlow : ∀ η : V → ℕ, ENNReal.ofReal δ ≤ nczrLaw G p q r η (nczrPureCreateSet V) :=
    nczrLaw_pureCreateSet_ge_of_rnRatio_lower_bound G p q r hδ_bound
  have hδ1 : δ ≤ 1 := by
    have hle1 : ENNReal.ofReal δ ≤ 1 := (hlow η₀).trans prob_le_one
    exact ENNReal.ofReal_le_one.mp hle1
  let E : ℕ → Set (ℕ → V → ℕ) := fun k ↦ {h | nczrBreakIter V k h ≠ ⊤}
  have hE_le : ∀ k : ℕ, nczrLaw G p q r η₀ (E k) ≤ ENNReal.ofReal ((1 - δ) ^ k) :=
    nczrLaw_nczrBreakIter_ne_top_le G p q r hδ0 hδ1 hlow η₀
  have hgeom : Summable (fun k : ℕ ↦ (1 - δ) ^ k) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)
  have hsum_lt : (∑' k : ℕ, nczrLaw G p q r η₀ (E k)) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum hE_le) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (sub_nonneg.mpr hδ1) k) hgeom]
    exact ENNReal.ofReal_lt_top
  have hlimsup0 : nczrLaw G p q r η₀ (Filter.limsup E Filter.atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_lt.ne
  have hall_sub : {h : ℕ → V → ℕ | ∀ k : ℕ, nczrBreakIter V k h ≠ ⊤} ⊆
      Filter.limsup E Filter.atTop := by
    intro h hh
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact Set.mem_iInter.mpr fun n ↦
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨le_rfl, hh n⟩⟩
  have hall0 : nczrLaw G p q r η₀ {h : ℕ → V → ℕ | ∀ k : ℕ, nczrBreakIter V k h ≠ ⊤} = 0 :=
    measure_mono_null hall_sub hlimsup0
  have hall_meas : MeasurableSet {h : ℕ → V → ℕ | ∀ k : ℕ, nczrBreakIter V k h ≠ ⊤} := by
    have heq : {h : ℕ → V → ℕ | ∀ k : ℕ, nczrBreakIter V k h ≠ ⊤} = ⋂ k : ℕ, E k := by
      ext h; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      ((measurableSet_singleton ⊤).preimage (isStoppingTime_nczrBreakIter V k).measurable').compl
  have hex_one : nczrLaw G p q r η₀ {h : ℕ → V → ℕ | ∃ k : ℕ, nczrBreakIter V k h = ⊤} = 1 := by
    have hcompl : {h : ℕ → V → ℕ | ∀ k : ℕ, nczrBreakIter V k h ≠ ⊤}ᶜ =
        {h : ℕ → V → ℕ | ∃ k : ℕ, nczrBreakIter V k h = ⊤} := by
      ext h; simp
    rw [← hcompl, prob_compl_eq_one_sub hall_meas, hall0, tsub_zero]
  have hsub : {h : ℕ → V → ℕ | ∃ k : ℕ, nczrBreakIter V k h = ⊤} ⊆ nczrCreatEvent V :=
    fun _ ↦ exists_pathTail_mem_nczrPureCreateSet_of_nczrBreakIter_eq_top
  exact le_antisymm prob_le_one (hex_one ▸ measure_mono hsub)

/-- **Theorem 1.1, Case 2 (`\label{thm:NCZR}`, supercritical monopoly):** when
$p > 1 + \max\{q, r, 0\}$, $\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 1$ for every initial
configuration $\eta_0$ on any finite nonempty graph $G$. -/
theorem nczr_supercritical_mon_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p q r : ℝ} (hp : 1 + max q (max r 0) < p) (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrMonEvent V) = 1 := by
  have hp1 : 1 < p := by
    have hmax : 0 ≤ max q (max r 0) :=
      le_max_of_le_right (le_max_right r 0)
    linarith
  let B : Set (ℕ → V → ℕ) := nczrPureCreateSet V ∩ (nczrMonEvent V)ᶜ
  have hB_meas : MeasurableSet B :=
    (measurableSet_nczrPureCreateSet V).inter (measurableSet_nczrMonEvent V).compl
  have hB_null : ∀ η : V → ℕ, nczrLaw G p q r η B = 0 :=
    nczrLaw_pureCreateSet_inter_compl_monEvent_eq_zero G hp1
  have hdiff_sub : nczrCreatEvent V \ nczrMonEvent V ⊆
      ⋃ m : ℕ, (fun h : ℕ → V → ℕ ↦ pathTail h m) ⁻¹' B := by
    rintro h ⟨hcreat, hnmon⟩
    rw [nczrCreatEvent_eq_exists_pathTail] at hcreat
    rcases hcreat with ⟨m, hmA⟩
    refine Set.mem_iUnion.mpr ⟨m, hmA, fun hmMon ↦ hnmon ?_⟩
    rw [nczrMonEvent_eq_exists_pathTail] at hmMon ⊢
    rcases hmMon with ⟨k, hk⟩
    exact ⟨m + k, pathTail_pathTail h m k ▸ hk⟩
  have hshift_null : ∀ m : ℕ,
      nczrLaw G p q r η₀ ((fun h : ℕ → V → ℕ ↦ pathTail h m) ⁻¹' B) = 0 := by
    intro m
    have hfun : (fun h : ℕ → V → ℕ ↦ pathTail h m) = (shift (V → ℕ))^[m] :=
      funext fun h ↦ pathTail_eq_shift_iterate h m
    rw [hfun, ← Measure.map_apply (measurable_shift_iterate m) hB_meas, nczrLaw_def,
      Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB_meas (Kernel.aemeasurable _)]
    have hzero : (fun η : V → ℕ ↦ (nczrKernel G p q r).markovChainKernel η B) = fun _ ↦ 0 := by
      ext η
      rw [Kernel.markovChainKernel_apply, ← nczrLaw_def]
      exact hB_null η
    rw [hzero, lintegral_const 0, zero_mul]
  have hdiff0 : nczrLaw G p q r η₀ (nczrCreatEvent V \ nczrMonEvent V) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null hshift_null)
  have hcreat1 : nczrLaw G p q r η₀ (nczrCreatEvent V) = 1 :=
    nczr_supercritical_creat_eq_one G hp η₀
  have hsplit := measure_inter_add_sdiff (μ := nczrLaw G p q r η₀)
    (nczrCreatEvent V) (measurableSet_nczrMonEvent V)
  rw [hdiff0, add_zero] at hsplit
  have hle : nczrLaw G p q r η₀ (nczrCreatEvent V ∩ nczrMonEvent V) ≤
      nczrLaw G p q r η₀ (nczrMonEvent V) :=
    measure_mono Set.inter_subset_right
  rw [hsplit, hcreat1] at hle
  exact le_antisymm prob_le_one hle

/-- **Theorem 1.1, Case 2:** when $p > 1 + \max\{q, r, 0\}$,
$\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 1$ and $\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 1$. -/
theorem nczr_supercritical_creat_and_mon_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p q r : ℝ} (hp : 1 + max q (max r 0) < p) (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrCreatEvent V) = 1 ∧
      nczrLaw G p q r η₀ (nczrMonEvent V) = 1 :=
  ⟨nczr_supercritical_creat_eq_one G hp η₀, nczr_supercritical_mon_eq_one G hp η₀⟩

private theorem nczrRefLaw_avoid_site_le {V : Type*} [Fintype V] [Nontrivial V] {p : ℝ}
    (hp0 : p ≤ 0) (v : V) (η : V → ℕ) (m : ℕ) :
    nczrRefLaw p η {k : ℕ → V → ℕ | ∀ i ≤ m, k i v = 0} ≤
      ENNReal.ofReal ((1 - (Fintype.card V : ℝ)⁻¹) ^ m) := by
  let q : ℝ := 1 - (Fintype.card V : ℝ)⁻¹
  have hV2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hq0 : 0 ≤ q := by
    have hinv : (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hVpos]; linarith
    dsimp only [q]; linarith
  let B : ℕ → Set (ℕ → V → ℕ) := fun n ↦ {k | ∀ i ≤ n, k i v = 0}
  have hstep : ∀ ζ : V → ℕ, ζ v = 0 →
      nczrRefKernel V p ζ {ζ' : V → ℕ | ζ' v = 0} ≤ ENNReal.ofReal q := by
    intro ζ hζv
    have hsub : {ζ' : V → ℕ | ζ' v = 0} ⊆ ({nczrCreate ζ v} : Set (V → ℕ))ᶜ := by
      intro ζ' hζ' heq
      rw [Set.mem_singleton_iff] at heq
      have hv : ζ' v = ζ v + 1 := by rw [heq, nczrCreate_self]
      rw [Set.mem_ofPred_eq] at hζ'
      omega
    have hcomp : nczrRefKernel V p ζ ({nczrCreate ζ v} : Set (V → ℕ))ᶜ =
        1 - nczrRefKernel V p ζ {nczrCreate ζ v} :=
      prob_compl_eq_one_sub (measurableSet_singleton _)
    have hcs_le : nczrCreateSum p ζ ≤ (Fintype.card V : ℝ) := by
      rw [nczrCreateSum_def]
      calc ∑ w : V, nczrCreateWeight p (ζ w)
          ≤ ∑ _w : V, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            rcases eq_or_lt_of_le (Nat.zero_le (ζ w)) with hw0 | hwpos
            · simp [← hw0]
            · rw [nczrCreateWeight_of_pos p hwpos]
              have hw1 : 1 ≤ ζ w := hwpos
              simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
                (show (1 : ℝ) ≤ (ζ w : ℝ) by exact_mod_cast hw1) hp0
        _ = (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hprob_ge : ENNReal.ofReal (Fintype.card V : ℝ)⁻¹ ≤
        nczrRefKernel V p ζ {nczrCreate ζ v} := by
      rw [nczrRefKernel_apply_create, hζv, nczrCreateWeight_zero]
      exact ENNReal.ofReal_le_ofReal
        (by simpa [one_div] using one_div_le_one_div_of_le (nczrCreateSum_pos p ζ) hcs_le)
    refine (measure_mono hsub).trans (hcomp ▸ ?_)
    rw [show ENNReal.ofReal q = 1 - ENNReal.ofReal (Fintype.card V : ℝ)⁻¹ by
      dsimp only [q]; rw [ENNReal.ofReal_sub 1 (inv_nonneg.mpr hVpos.le), ENNReal.ofReal_one]]
    exact tsub_le_tsub_left hprob_ge 1
  induction m with
  | zero =>
    calc nczrRefLaw p η (B 0) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (q ^ 0) := by simp
  | succ m ih =>
    have heq : B (m + 1) =
        B m ∩ (fun k : ℕ → V → ℕ ↦ k (m + 1)) ⁻¹' {ζ : V → ℕ | ζ v = 0} := by
      ext k
      simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (m + 1) le_rfl⟩,
        fun ⟨hm, h1⟩ i hi ↦ ?_⟩
      rcases Nat.le_succ_iff.mp hi with hi' | rfl
      · exact hm i hi'
      · exact h1
    have hBm : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ) m] (B m) := by
      have hB_eq : B m = {k : ℕ → V → ℕ | ∀ i : Fin (m + 1), k i.1 v = 0} := by
        ext k; simp only [B, Set.mem_ofPred_eq]
        exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2),
          fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩⟩
      change MeasurableSet[Filtration.piLE m] (B m)
      rw [hB_eq]
      exact measurableSet_piLE_of_factors_prefix m fun w ↦ ∀ i : Fin (m + 1), w i v = 0
    have hCm : MeasurableSet {ζ : V → ℕ | ζ v = 0} :=
      (measurableSet_singleton 0).preimage (measurable_pi_apply v)
    change nczrRefLaw p η (B (m + 1)) ≤ ENNReal.ofReal (q ^ (m + 1))
    rw [heq, nczrRefLaw_def,
      Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac η) (nczrRefKernel V p) m
        hBm hCm]
    have hlint : ∫⁻ k in B m, nczrRefKernel V p (k m) {ζ | ζ v = 0}
          ∂markovChainLaw (Measure.dirac η) (nczrRefKernel V p) ≤
        ∫⁻ _ in B m, ENNReal.ofReal q
          ∂markovChainLaw (Measure.dirac η) (nczrRefKernel V p) :=
      setLIntegral_mono' (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ V → ℕ)) m _ hBm)
        fun k hk ↦ hstep (k m) (hk m le_rfl)
    refine hlint.trans ?_
    rw [setLIntegral_const, ← nczrRefLaw_def]
    calc ENNReal.ofReal q * nczrRefLaw p η (B m)
        ≤ ENNReal.ofReal q * ENNReal.ofReal (q ^ m) := mul_le_mul_of_nonneg_left ih bot_le
      _ = ENNReal.ofReal (q * q ^ m) := (ENNReal.ofReal_mul hq0).symm
      _ = ENNReal.ofReal (q ^ (m + 1)) := by rw [pow_succ']

private theorem nczrLaw_pureCreateSet_inter_const_zero_eq_zero {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) {p q r : ℝ} (hp0 : p ≤ 0) (η₀ : V → ℕ) (v : V) :
    nczrLaw G p q r η₀ (nczrPureCreateSet V ∩ {h : ℕ → V → ℕ | ∀ k : ℕ, h k v = 0}) = 0 := by
  let E : Set (ℕ → V → ℕ) := nczrPureCreateSet V ∩ {h | ∀ k : ℕ, h k v = 0}
  have h0_null : nczrLaw G p q r η₀ {h : ℕ → V → ℕ | h 0 ≠ η₀} = 0 := by
    rw [nczrLaw_def]
    exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (nczrKernel G p q r) η₀)
  have heq0 : nczrLaw G p q r η₀ E = nczrLaw G p q r η₀ ({h : ℕ → V → ℕ | h 0 = η₀} ∩ E) := by
    have hm0 : MeasurableSet {h : ℕ → V → ℕ | h 0 = η₀} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hsplit := measure_inter_add_sdiff (μ := nczrLaw G p q r η₀) E hm0
    have hdiff0 : nczrLaw G p q r η₀ (E \ {h : ℕ → V → ℕ | h 0 = η₀}) = 0 :=
      measure_mono_null (fun _ hh ↦ hh.2) h0_null
    rw [hdiff0, add_zero, Set.inter_comm] at hsplit
    exact hsplit.symm
  have hbound : ∀ m : ℕ, nczrLaw G p q r η₀ E ≤
      ENNReal.ofReal ((1 - (Fintype.card V : ℝ)⁻¹) ^ m) := by
    intro m
    let F := (finite_nczrPureCreatePrefix η₀ m).toFinset.filter
      (fun η : Fin (m + 1) → V → ℕ ↦ ∀ i : Fin (m + 1), η i v = 0)
    have hsub1 : {h : ℕ → V → ℕ | h 0 = η₀} ∩ E ⊆
        {h | (fun i : Fin (m + 1) ↦ h i.1) ∈ F} := by
      rintro h ⟨h0, hA, hz⟩
      simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        nczrPureCreatePrefix_def]
      exact ⟨⟨h0, fun k ↦ (mem_nczrPureCreateSet_iff.mp hA) k.1⟩, fun i ↦ hz i.1⟩
    have hsub2 : {k : ℕ → V → ℕ | (fun i : Fin (m + 1) ↦ k i.1) ∈ F} ⊆
        {k : ℕ → V → ℕ | ∀ i ≤ m, k i v = 0} := by
      intro k hk i hi
      simp only [F, Finset.mem_filter, Set.mem_ofPred_eq] at hk
      exact hk.2 ⟨i, Nat.lt_succ_of_le hi⟩
    have hF_le := nczrLaw_finset_prefix_le_mul_ref G p q r η₀ m F (c := 1)
      (fun η hη ↦ by
        simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at hη
        exact ⟨hη.1, nczrRnRatio_le_one G p q r η₀ m hη.1⟩)
    rw [ENNReal.ofReal_one, one_mul] at hF_le
    rw [heq0]
    exact (measure_mono hsub1).trans
      (hF_le.trans ((measure_mono hsub2).trans (nczrRefLaw_avoid_site_le hp0 v η₀ m)))
  have hV2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hq0 : 0 ≤ 1 - (Fintype.card V : ℝ)⁻¹ := by
    have hinv : (Fintype.card V : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hVpos]; linarith
    linarith
  have hq1 : 1 - (Fintype.card V : ℝ)⁻¹ < 1 := by
    have hinv_pos : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr hVpos
    linarith
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal ((1 - (Fintype.card V : ℝ)⁻¹) ^ m))
      Filter.atTop (nhds 0) :=
    (ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)

private theorem nczrPureCreateSet_monotone {V : Type*} {h : ℕ → V → ℕ}
    (hh : h ∈ nczrPureCreateSet V) {a b : ℕ} (hab : a ≤ b) (v : V) : h a v ≤ h b v := by
  have hadd : ∀ d : ℕ, h a v ≤ h (a + d) v := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      obtain ⟨w, hw⟩ := (mem_nczrPureCreateSet_iff.mp hh) (a + d)
      have hstep : h (a + d) v ≤ h (a + d + 1) v := by
        rw [hw]
        by_cases hvw : v = w
        · subst hvw; rw [nczrCreate_self]; omega
        · rw [nczrCreate_of_ne _ hvw]
      exact ih.trans hstep
  simpa [Nat.add_sub_cancel' hab] using hadd (b - a)

private theorem nczrLaw_pureCreateSet_eq_zero_of_nonpos {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp0 : p ≤ 0)
    (hp : p ≤ 1 + max q r) (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrPureCreateSet V) = 0 := by
  let E₀ : Set (ℕ → V → ℕ) :=
    nczrPureCreateSet V ∩ {h : ℕ → V → ℕ | ∃ v : V, ∀ k : ℕ, h k v = 0}
  have hE₀_eq : E₀ = ⋃ v : V, nczrPureCreateSet V ∩ {h : ℕ → V → ℕ | ∀ k : ℕ, h k v = 0} := by
    ext h; simp [E₀]
  have hE₀_null : nczrLaw G p q r η₀ E₀ = 0 := by
    rw [hE₀_eq]
    exact measure_iUnion_null fun v ↦
      nczrLaw_pureCreateSet_inter_const_zero_eq_zero G hp0 η₀ v
  let S : Set (ℕ → V → ℕ) := {ξ : ℕ → V → ℕ | ∀ v : V, 1 ≤ ξ 0 v} ∩ nczrPureCreateSet V
  have hS_meas : MeasurableSet S := by
    have hinit : {ξ : ℕ → V → ℕ | ∀ v : V, 1 ≤ ξ 0 v} =
        ⋂ v : V, (fun ξ : ℕ → V → ℕ ↦ ξ 0 v) ⁻¹' ({0} : Set ℕ)ᶜ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact forall_congr' fun _ ↦ Nat.one_le_iff_ne_zero
    dsimp only [S]
    rw [hinit]
    exact (MeasurableSet.iInter fun v ↦ (measurableSet_singleton 0).compl.preimage
      ((measurable_pi_apply v).comp (measurable_pi_apply 0))).inter
      (measurableSet_nczrPureCreateSet V)
  have hS_null : ∀ ζ : V → ℕ, nczrLaw G p q r ζ S = 0 := by
    intro ζ
    by_cases hζ : ∀ v : V, 1 ≤ ζ v
    · exact measure_mono_null Set.inter_subset_right
        (nczrLaw_pureCreateSet_eq_zero_of_rnRatio_eventually_lt G p q r ζ
          fun hε ↦ nczrRnRatio_eventually_lt_of_pos_init G hconn hp0 hp ζ hζ hε)
    · push Not at hζ
      rcases hζ with ⟨v, hv⟩
      have h0_null : nczrLaw G p q r ζ {ξ : ℕ → V → ℕ | ξ 0 ≠ ζ} = 0 := by
        rw [nczrLaw_def]
        exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (nczrKernel G p q r) ζ)
      refine measure_mono_null (fun ξ hξ ↦ ?_) h0_null
      intro heq
      have h1 := hξ.1 v
      rw [heq] at h1
      omega
  have hST_null : ∀ T : ℕ,
      nczrLaw G p q r η₀ ((fun h : ℕ → V → ℕ ↦ pathTail h T) ⁻¹' S) = 0 := by
    intro T
    have hfun : (fun h : ℕ → V → ℕ ↦ pathTail h T) = (shift (V → ℕ))^[T] :=
      funext fun h ↦ pathTail_eq_shift_iterate h T
    rw [hfun, ← Measure.map_apply (measurable_shift_iterate T) hS_meas, nczrLaw_def,
      Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hS_meas (Kernel.aemeasurable _)]
    have hzero : (fun ζ : V → ℕ ↦ (nczrKernel G p q r).markovChainKernel ζ S) = fun _ ↦ 0 := by
      ext ζ
      rw [Kernel.markovChainKernel_apply, ← nczrLaw_def]
      exact hS_null ζ
    rw [hzero, lintegral_const 0, zero_mul]
  have hsub : nczrPureCreateSet V ⊆
      E₀ ∪ ⋃ T : ℕ, (fun h : ℕ → V → ℕ ↦ pathTail h T) ⁻¹' S := by
    intro h hh
    by_cases hzero : ∃ v : V, ∀ k : ℕ, h k v = 0
    · exact Or.inl ⟨hh, hzero⟩
    · refine Or.inr ?_
      push Not at hzero
      have hex_pos : ∀ v : V, ∃ k : ℕ, 1 ≤ h k v := fun v ↦ by
        obtain ⟨k, hk⟩ := hzero v
        exact ⟨k, Nat.pos_of_ne_zero hk⟩
      choose kOf hkOf using hex_pos
      let T : ℕ := Finset.univ.sup kOf
      refine Set.mem_iUnion.mpr ⟨T, ?_, ?_⟩
      · intro v
        change 1 ≤ pathTail h T 0 v
        rw [pathTail_apply, zero_add]
        exact (hkOf v).trans (nczrPureCreateSet_monotone hh (Finset.le_sup (Finset.mem_univ v)) v)
      · rw [mem_nczrPureCreateSet_iff]
        intro n
        obtain ⟨v, hv⟩ := (mem_nczrPureCreateSet_iff.mp hh) (n + T)
        exact ⟨v, by simpa [pathTail_apply, Nat.add_right_comm, Nat.add_assoc] using hv⟩
  exact measure_mono_null hsub (measure_union_null hE₀_null (measure_iUnion_null hST_null))

/-- **Theorem 1.1, Case 1 (`\label{thm:NCZR}`, subcritical extinction of pure creation):** on a
connected finite graph `G` with $|V| \ge 2$, when $p \le 1 + \max\{q, r\}$,
$\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 0$ for every initial configuration $\eta_0$. -/
theorem nczr_subcritical_creat_eq_zero {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp : p ≤ 1 + max q r)
    (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrCreatEvent V) = 0 := by
  have hA0 : ∀ η : V → ℕ, nczrLaw G p q r η (nczrPureCreateSet V) = 0 := by
    intro η
    by_cases hp0 : 0 ≤ p
    · exact nczrLaw_pureCreateSet_eq_zero_of_rnRatio_eventually_lt G p q r η
        fun hε ↦ nczrRnRatio_eventually_lt G hconn hp (Or.inl hp0) η hε
    · exact nczrLaw_pureCreateSet_eq_zero_of_nonpos G hconn (le_of_not_ge hp0) hp η
  rw [nczrCreatEvent_eq_exists_pathTail]
  have heq : {η : ℕ → V → ℕ | ∃ m : ℕ, pathTail η m ∈ nczrPureCreateSet V} =
      ⋃ m : ℕ, (fun η : ℕ → V → ℕ ↦ pathTail η m) ⁻¹' nczrPureCreateSet V := by
    ext η; simp
  rw [heq]
  refine measure_iUnion_null fun m ↦ ?_
  have hfun : (fun η : ℕ → V → ℕ ↦ pathTail η m) = (shift (V → ℕ))^[m] :=
    funext fun η ↦ pathTail_eq_shift_iterate η m
  rw [hfun, ← Measure.map_apply (measurable_shift_iterate m) (measurableSet_nczrPureCreateSet V),
    nczrLaw_def, Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurableSet_nczrPureCreateSet V) (Kernel.aemeasurable _)]
  have hzero : (fun η : V → ℕ ↦ (nczrKernel G p q r).markovChainKernel η
      (nczrPureCreateSet V)) = fun _ ↦ 0 := by
    ext η
    rw [Kernel.markovChainKernel_apply, ← nczrLaw_def]
    exact hA0 η
  rw [hzero, lintegral_const 0, zero_mul]

/-- Subcritical extinction of monopoly: under the hypotheses of `nczr_subcritical_creat_eq_zero`,
$\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 0$. -/
theorem nczr_subcritical_mon_eq_zero {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (hp : p ≤ 1 + max q r)
    (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ (nczrMonEvent V) = 0 :=
  measure_mono_null nczrMonEvent_subset_nczrCreatEvent
    (nczr_subcritical_creat_eq_zero G hconn hp η₀)

/-- **Theorem 1.1 (`\label{thm:NCZR}`, NCZR phase transition):** on a connected finite graph `G`
with $|V| \ge 2$ and any initial configuration $\eta_0 \in \mathbb{N}^V$:
1. if $p \le 1 + \max\{q, r\}$, then $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 0$;
2. if $p > 1 + \max\{q, r, 0\}$, then $\mathbb{P}_{\eta_0}(\mathrm{Creat}) = 1$ and
   $\mathbb{P}_{\eta_0}(\mathrm{Mon}) = 1$. -/
theorem nczr_phase_transition {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) {p q r : ℝ} (η₀ : V → ℕ) :
    (p ≤ 1 + max q r → nczrLaw G p q r η₀ (nczrCreatEvent V) = 0) ∧
    (1 + max q (max r 0) < p →
      nczrLaw G p q r η₀ (nczrCreatEvent V) = 1 ∧
        nczrLaw G p q r η₀ (nczrMonEvent V) = 1) :=
  ⟨fun hp ↦ nczr_subcritical_creat_eq_zero G hconn hp η₀,
   fun hp ↦ nczr_supercritical_creat_and_mon_eq_one G hp η₀⟩

end MainTheorems

end Papers.arxiv_2105_00880
