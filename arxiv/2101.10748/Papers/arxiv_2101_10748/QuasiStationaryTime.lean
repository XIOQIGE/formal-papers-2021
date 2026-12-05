module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Manzo, Matteo Quattropani,
   Elisabetta Scoppola, "A probabilistic proof of Cooper and Frieze's "First Visit Time Lemma"",
   arXiv:2101.10748v1, https://arxiv.org/abs/2101.10748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10748.DoobTransform

/-!
# Conditional Strong Quasi-Stationary Times and Minimal Existence

This module formalizes the first part of Section 5 (`\label{sec:conditional}`) of Manzo,
Quattropani, and Scoppola (2021):

1. **Doob separation monotonicity & time-0 evaluation (`doobSepTilt_le_zero`,
   `doobSepTilt_zero_eq`, `doobSepTilt_zero_eq_qsd`)**: establishes $\tilde{s}^{\tilde{\alpha}}(t)
   \le \tilde{s}^{\tilde{\alpha}}(0)$ and $\tilde{s}^{\tilde{\alpha}}(0) = \max_{y \ne x}
   \bigl(1 - \tilde{\alpha}(y) / \nu_x(y)\bigr)$ for any irreducible $[P]_x$.
2. **Conditional Strong Quasi-Stationary Times (`IsCSQSTOfChain`, `IsMinimalCSQST`,
   `csqstStopped`)**: defines CSQSTs (`\label{defCSQST'}`) and minimal CSQSTs without requiring
   nonemptiness of $\mathcal{X} \setminus \{x\}$ as a separate typeclass, derives the stopped
   quasi-stationary law (`csqst_stopped_distribution`, Eq. (5.3) `\label{CSQSTagg}`), and proves
   the representation formula (`csqst_representation_formula`, Eq. (5.4)
   `\label{eq:representation}`):
   $\mathbb{P}_\alpha(\tau_x > t) = \lambda_x^t \langle \alpha, \gamma_x \rangle
   (1 - \tilde{s}^{\tilde{\alpha}}(t)) + \mathbb{P}_\alpha(\tau^\alpha_{\star, x} > t)$.
3. **General minimal CSQST existence (`exists_minimalCSQST`, `exists_minimalCSQST_qsdProb`)**:
   constructs a minimal CSQST on `(ℕ → X) × (ℕ → ℝ)` for any finite irreducible Markov chain
   $(P, \alpha)$ with irreducible $[P]_x$ and $\alpha(x) < 1$ using `minimalSSTHazard` from
   `StrongStationary.lean` applied to Doob's $h$-transform $\widetilde{P}$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section DoobTimeZeroAndUtils

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_subtype_ne_eq (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

private lemma doobTilt_sum_eq_one {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z = 1 := by
  simp only [doobTilt_def, ← Finset.sum_div]
  rw [sum_subtype_ne_eq x (fun w : X ↦ α w * rightEigenvecNorm hIrrSub w) (by simp),
    ← dotProduct, div_self hα_pos.ne']

private lemma isProbDist_doobTilt {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ} (hα : ∀ z, 0 ≤ α z)
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    IsProbDist (doobTilt hIrrSub α) :=
  ⟨fun z ↦ div_nonneg (mul_nonneg (hα z.1) (rightEigenvecNorm_nonneg hIrrSub z.1)) hα_pos.le,
    doobTilt_sum_eq_one hIrrSub hα_pos⟩

private lemma qsdProb_sum_compl {P : Matrix X X ℝ} {x : X} [Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    ∑ y : {w : X // w ≠ x}, qsdProb hIrrSub y.1 = 1 := by
  rw [sum_subtype_ne_eq x (qsdProb hIrrSub) (qsdProb_self hIrrSub), sum_qsdProb hIrrSub]

private lemma qsdProb_mul_step {P : Matrix X X ℝ} {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (w : {v : X // v ≠ x}) :
    ∑ z : {v : X // v ≠ x}, qsdProb hIrrSub z.1 * P z.1 w.1 =
      perronEigenvalue P x * qsdProb hIrrSub w.1 := by
  rw [← qsdProb_left_eigen hIrrSub w.2, ← sum_subtype_ne_eq x
    (fun z : X ↦ qsdProb hIrrSub z * (if z ≠ x then P z w.1 else 0)) (by simp)]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [z.2]

/-- Monotonicity bound at time $0$: $\tilde{s}^{\tilde{\alpha}}(t) \le
\tilde{s}^{\tilde{\alpha}}(0)$ for all $t \ge 0$. -/
theorem doobSepTilt_le_zero {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X} (hIrrSub : (submatrixCompl P x).IsIrreducible)
    {α : X → ℝ} (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) :
    doobSepTilt hIrrSub α t ≤ doobSepTilt hIrrSub α 0 :=
  doobSepTilt_antitone hP hIrr hIrrSub hα_pos (Nat.zero_le t)

/-- Time-0 formula for the tilted Doob separation distance:
$\tilde{s}^{\tilde{\alpha}}(0) = \max_{y \ne x} \bigl(1 - \frac{\tilde{\alpha}(y)}{\nu_x(y)}
\bigr)$. -/
theorem doobSepTilt_zero_eq {P : Matrix X X ℝ} {x : X} [Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    doobSepTilt hIrrSub α 0 = Finset.univ.sup' Finset.univ_nonempty
      (fun y : {w : X // w ≠ x} ↦ 1 - doobTilt hIrrSub α y / doobStationary hIrrSub y) := by
  rw [doobSepTilt_eq_sup']
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun y ↦ ?_)
  have hsum : ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub 0 z y =
      ∑ z : {w : X // w ≠ x}, (doobTilt hIrrSub α z -
        doobTilt hIrrSub α z * ((if z = y then (1 : ℝ) else 0) / doobStationary hIrrSub y)) :=
    Finset.sum_congr rfl fun z _ ↦ by simp only [doobSepPoint_def, pow_zero, Matrix.one_apply]; ring
  rw [hsum, Finset.sum_sub_distrib, doobTilt_sum_eq_one hIrrSub hα_pos]
  have hsingle : ∑ z : {w : X // w ≠ x},
      doobTilt hIrrSub α z * ((if z = y then (1 : ℝ) else 0) / doobStationary hIrrSub y) =
      doobTilt hIrrSub α y / doobStationary hIrrSub y := by
    rw [Finset.sum_eq_single y]
    · simp [div_eq_mul_inv]
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [hsingle]

/-- Time-0 formula for $\tilde{s}^{\tilde{\alpha}}(0)$ in terms of $\alpha$, $\gamma_x$, and
$\mu^\star_x$: $\tilde{s}^{\tilde{\alpha}}(0) = \max_{y \ne x}
\bigl(1 - \frac{\alpha(y)}{\langle \alpha, \gamma_x \rangle \mu^\star_x(y)}\bigr)$. -/
theorem doobSepTilt_zero_eq_qsd {P : Matrix X X ℝ} {x : X} [Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    doobSepTilt hIrrSub α 0 = Finset.univ.sup' Finset.univ_nonempty
      (fun y : {w : X // w ≠ x} ↦
        1 - α y.1 / ((α ⬝ᵥ rightEigenvecNorm hIrrSub) * qsdProb hIrrSub y.1)) := by
  rw [doobSepTilt_zero_eq hIrrSub hα_pos]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun y ↦ ?_)
  rw [doobTilt_def, doobStationary_def]
  congr 1
  field_simp [hα_pos.ne', (rightEigenvecNorm_pos hIrrSub y.2).ne', (qsdProb_pos hIrrSub y.2).ne']

end DoobTimeZeroAndUtils

section CSQSTDefinitions

/-- A random time $\tau^\alpha_\star$ on a probability space $(\Omega, \mu)$ supporting a process
$Y : \mathbb{N} \to \Omega \to \mathcal{X}$ is a **Conditional Strong Quasi-Stationary Time
(CSQST)** for $(P, \alpha)$ at target state $x$ (`\label{defCSQST'}`) if:
1. $\{\tau^\alpha_\star = t\}$ and $Y_t$ are measurable for all $t \ge 0$;
2. $\mu(Y_t = y, \tau^\alpha_\star = t) = \mu^\star_x(y)\,\mu(\tau^\alpha_\star = t < \tau_x)$
   for all $t \ge 0$ and $y \ne x$;
3. $\mu(\tau^\alpha_\star = u, \tau_x > t) = \lambda_x^{t - u}\,\mu(\tau^\alpha_\star = u < \tau_x)$
   for all $u \le t$;
4. $\mu(\tau_x > t) = \mathbb{P}_\alpha(\tau_x > t)$ for all $t \ge 0$. -/
structure IsCSQSTOfChain {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (P : Matrix X X ℝ) (α : X → ℝ)
    (μ : Measure Ω) (Y : ℕ → Ω → X) (x : X)
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (τStar : Ω → WithTop ℕ) : Prop where
  measTau : ∀ t : ℕ, MeasurableSet {ω | τStar ω = (t : WithTop ℕ)}
  measPath : ∀ t : ℕ, Measurable (fun ω ↦ Y t ω)
  csqstLaw : ∀ (t : ℕ) {y : X}, y ≠ x →
    μ.real {ω | Y t ω = y ∧ τStar ω = (t : WithTop ℕ)} =
      qsdProb hIrrSub y *
        μ.real {ω | τStar ω = (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)}
  postSurvival : ∀ {u t : ℕ}, u ≤ t →
    μ.real {ω | τStar ω = (u : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} =
      (perronEigenvalue P x) ^ (t - u) *
        μ.real {ω | τStar ω = (u : WithTop ℕ) ∧ (u : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)}
  totalLaw : ∀ t : ℕ,
    μ.real {ω | (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} = survivalProb P x α t

/-- A CSQST $\tau^\alpha_\star$ is **minimal** if for every $t \ge 0$,
$\mu(\tau^\alpha_\star \le t < \tau_x) = \lambda_x^t \langle \alpha, \gamma_x \rangle
(1 - \tilde{s}^{\tilde{\alpha}}(t))$. -/
@[expose] def IsMinimalCSQST {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (P : Matrix X X ℝ) (α : X → ℝ)
    (μ : Measure Ω) (Y : ℕ → Ω → X) (x : X)
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (τStar : Ω → WithTop ℕ) : Prop :=
  IsCSQSTOfChain P α μ Y x hIrrSub τStar ∧
    ∀ t : ℕ,
      μ.real {ω | τStar ω ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} =
        (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
          (1 - doobSepTilt hIrrSub α t)

theorem isMinimalCSQST_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (P : Matrix X X ℝ) (α : X → ℝ)
    (μ : Measure Ω) (Y : ℕ → Ω → X) (x : X)
    (hIrrSub : (submatrixCompl P x).IsIrreducible) (τStar : Ω → WithTop ℕ) :
    IsMinimalCSQST P α μ Y x hIrrSub τStar ↔
      IsCSQSTOfChain P α μ Y x hIrrSub τStar ∧
      ∀ t : ℕ,
        μ.real {ω | τStar ω ≤ (t : WithTop ℕ) ∧
          (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} =
          (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
            (1 - doobSepTilt hIrrSub α t) :=
  Iff.rfl

/-- Stopped CSQST $\tau^\alpha_{\star, x} := \tau_x \wedge \tau^\alpha_\star$. -/
@[expose] noncomputable def csqstStopped {X Ω : Type*} (Y : ℕ → Ω → X) (x : X)
    (τStar : Ω → WithTop ℕ) (ω : Ω) : WithTop ℕ :=
  min (hittingTime x (fun s ↦ Y s ω)) (τStar ω)

theorem csqstStopped_def {X Ω : Type*} (Y : ℕ → Ω → X) (x : X)
    (τStar : Ω → WithTop ℕ) (ω : Ω) :
    csqstStopped Y x τStar ω = min (hittingTime x (fun s ↦ Y s ω)) (τStar ω) := rfl

@[simp, grind =]
theorem csqstStopped_apply {X Ω : Type*} (Y : ℕ → Ω → X) (x : X)
    (τStar : Ω → WithTop ℕ) (ω : Ω) :
    csqstStopped Y x τStar ω = min (hittingTime x (fun s ↦ Y s ω)) (τStar ω) := rfl

private lemma measurableSet_hittingTime_gt_pull {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] {Y : ℕ → Ω → X}
    (hY : ∀ t : ℕ, Measurable (fun ω ↦ Y t ω)) (x : X) (t : ℕ) :
    MeasurableSet {ω : Ω | (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} :=
  (measurableSet_hittingTime_gt x t).preimage (Measurable.of_eval hY)

private lemma measurableSet_le_of_measTau {Ω : Type*} [MeasurableSpace Ω] {τStar : Ω → WithTop ℕ}
    (hτ : ∀ t : ℕ, MeasurableSet {ω | τStar ω = (t : WithTop ℕ)}) (t : ℕ) :
    MeasurableSet {ω : Ω | τStar ω ≤ (t : WithTop ℕ)} := by
  have heq : {ω : Ω | τStar ω ≤ (t : WithTop ℕ)} =
      ⋃ k ∈ Finset.Iic t, {ω : Ω | τStar ω = (k : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Iic, exists_prop]
    constructor
    · intro h
      have hne : τStar ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      refine ⟨k, ?_, hk.symm⟩
      rw [← hk] at h
      simpa using h
    · rintro ⟨k, hk, hEq⟩
      rw [hEq]
      simpa using hk
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hτ k

private lemma measureReal_iUnion_nat_of_pairwiseDisjoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Set Ω}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (hmeas : ∀ u : ℕ, MeasurableSet (S u)) :
    μ.real (⋃ u : ℕ, S u) = ∑' u : ℕ, μ.real (S u) := by
  have hm : μ (⋃ u : ℕ, S u) = ∑' u : ℕ, μ (S u) := measure_iUnion hdisj hmeas
  rw [measureReal_def, hm]
  exact ENNReal.tsum_toReal_eq fun u ↦ measure_ne_top μ (S u)

private lemma measureReal_hittingTime_sum_compl {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {x : X}
    (μ : Measure ((ℕ → X) × (ℕ → ℝ))) [IsProbabilityMeasure μ]
    (R : (ℕ → X) × (ℕ → ℝ) → Prop) (hR : MeasurableSet {p | R p}) (t : ℕ) :
    μ.real {p | R p ∧ (t : WithTop ℕ) < hittingTime x p.1} =
      ∑ y : {w : X // w ≠ x},
        μ.real {p | R p ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} := by
  have hpart : {p : (ℕ → X) × (ℕ → ℝ) | R p ∧ (t : WithTop ℕ) < hittingTime x p.1} =
      ⋃ y : {w : X // w ≠ x},
        {p | R p ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} := by
    ext p; simp only [Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨⟨p.1 t, (hittingTime_gt_iff_forall_le x p.1 t).mp h2 t le_rfl⟩, h1, h2, rfl⟩,
      fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  rw [hpart]
  exact measureReal_iUnion_fintype (μ := μ)
    (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (Subtype.ext (h1.2.2.symm.trans h2.2.2)))
    (fun y ↦ hR.inter (((measurableSet_hittingTime_gt x t).preimage measurable_fst).inter
      ((measurableSet_singleton y.1).preimage ((measurable_pi_apply t).comp measurable_fst))))

/-- **CSQST aggregated stopped law (Eq. (5.3), `\label{CSQSTagg}`)**: for any CSQST
$\tau^\alpha_\star$ and any $y \ne x$,
$\mathbb{P}_\alpha(Y_{\tau^\alpha_\star} = y,\, \tau^\alpha_\star < \tau_x) =
\mu^\star_x(y)\, \mathbb{P}_\alpha(\tau^\alpha_\star < \tau_x)$. -/
theorem csqst_stopped_distribution {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {Ω : Type*} [MeasurableSpace Ω]
    {P : Matrix X X ℝ} {α : X → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → X} {x : X} {hIrrSub : (submatrixCompl P x).IsIrreducible}
    {τStar : Ω → WithTop ℕ} (hc : IsCSQSTOfChain P α μ Y x hIrrSub τStar)
    {y : X} (hy : y ≠ x) :
    μ.real {ω | τStar ω < hittingTime x (fun s ↦ Y s ω) ∧
        ∃ u : ℕ, τStar ω = (u : WithTop ℕ) ∧ Y u ω = y} =
      qsdProb hIrrSub y * μ.real {ω | τStar ω < hittingTime x (fun s ↦ Y s ω)} := by
  have _ : Nonempty {w : X // w ≠ x} := ⟨⟨y, hy⟩⟩
  let A (u : ℕ) (w : X) : Set Ω := {ω | Y u ω = w ∧ τStar ω = (u : WithTop ℕ)}
  let B (u : ℕ) (w : X) : Set Ω :=
    {ω | (u : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω) ∧
      τStar ω = (u : WithTop ℕ) ∧ Y u ω = w}
  let E (u : ℕ) : Set Ω :=
    {ω | τStar ω = (u : WithTop ℕ) ∧ (u : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)}
  have hB_meas (u : ℕ) (w : X) : MeasurableSet (B u w) :=
    (measurableSet_hittingTime_gt_pull hc.measPath x u).inter
      ((hc.measTau u).inter ((measurableSet_singleton w).preimage (hc.measPath u)))
  have hE_meas (u : ℕ) : MeasurableSet (E u) :=
    (hc.measTau u).inter (measurableSet_hittingTime_gt_pull hc.measPath x u)
  have hB_eq (u : ℕ) (w : {z : X // z ≠ x}) :
      μ.real (B u w.1) = qsdProb hIrrSub w.1 * μ.real (E u) := by
    have hE_part : E u = ⋃ z : {v : X // v ≠ x}, B u z.1 := by
      ext ω; simp only [E, B, Set.mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨hτ, hhit⟩ ↦
        ⟨⟨Y u ω, (hittingTime_gt_iff_forall_le x (fun s ↦ Y s ω) u).mp hhit u le_rfl⟩,
          hhit, hτ, rfl⟩, fun ⟨_, hhit, hτ, _⟩ ↦ ⟨hτ, hhit⟩⟩
    have hsumB : ∑ z : {v : X // v ≠ x}, μ.real (B u z.1) = μ.real (E u) := by
      rw [hE_part, measureReal_iUnion_fintype (μ := μ)
        (f := fun z : {v : X // v ≠ x} ↦ B u z.1)
        (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          hij (Subtype.ext (h1.2.2.symm.trans h2.2.2))) (fun z ↦ hB_meas u z.1)]
    have hsumA : ∑ z : {v : X // v ≠ x}, μ.real (A u z.1) = μ.real (E u) := by
      rw [Finset.sum_congr rfl (fun z _ ↦ hc.csqstLaw u z.2), ← Finset.sum_mul,
        qsdProb_sum_compl hIrrSub, one_mul]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sub_nonneg.mpr
      (measureReal_mono (μ := μ) (s₁ := B u z.1) (s₂ := A u z.1)
        (fun _ h ↦ ⟨h.2.2, h.2.1⟩))).mp
      (by rw [Finset.sum_sub_distrib, hsumA, hsumB, sub_self]) w (Finset.mem_univ w)
    exact (show μ.real (B u w.1) = μ.real (A u w.1) by linarith).trans (hc.csqstLaw u w.2)
  have hLHS_eq : {ω : Ω | τStar ω < hittingTime x (fun s ↦ Y s ω) ∧
      ∃ u : ℕ, τStar ω = (u : WithTop ℕ) ∧ Y u ω = y} = ⋃ u : ℕ, B u y := by
    ext ω; simp only [B, Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hlt, u, hτ, hy_eq⟩ ↦ ⟨u, hτ ▸ hlt, hτ, hy_eq⟩,
      fun ⟨u, hhit, hτ, hy_eq⟩ ↦ ⟨hτ ▸ hhit, u, hτ, hy_eq⟩⟩
  have hRHS_eq : {ω : Ω | τStar ω < hittingTime x (fun s ↦ Y s ω)} = ⋃ u : ℕ, E u := by
    ext ω; simp only [E, Set.mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hlt ↦ let ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
      ⟨u, hu.symm, by rw [← hu] at hlt; exact hlt⟩, fun ⟨u, hτ, hhit⟩ ↦ by rwa [hτ]⟩
  rw [hLHS_eq, hRHS_eq,
    measureReal_iUnion_nat_of_pairwiseDisjoint (S := fun u ↦ B u y)
      (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hij (WithTop.coe_injective (h1.2.1.symm.trans h2.2.1))) (fun u ↦ hB_meas u y),
    measureReal_iUnion_nat_of_pairwiseDisjoint (S := E)
      (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hij (WithTop.coe_injective (h1.1.symm.trans h2.1))) hE_meas]
  simp_rw [fun u ↦ hB_eq u ⟨y, hy⟩, tsum_mul_left]

/-- **CSQST representation formula (Eq. (5.4), `\label{eq:representation}`)**: for any minimal
CSQST $\tau^\alpha_\star$ and any $t \ge 0$,
$\mathbb{P}_\alpha(\tau_x > t) = \lambda_x^t \langle \alpha, \gamma_x \rangle
(1 - \tilde{s}^{\tilde{\alpha}}(t)) + \mathbb{P}_\alpha(\tau^\alpha_{\star, x} > t)$. -/
theorem csqst_representation_formula {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Ω : Type*} [MeasurableSpace Ω] {P : Matrix X X ℝ} {α : X → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X} {x : X}
    {hIrrSub : (submatrixCompl P x).IsIrreducible} {τStar : Ω → WithTop ℕ}
    (hmin : IsMinimalCSQST P α μ Y x hIrrSub τStar) (t : ℕ) :
    survivalProb P x α t =
      (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
        (1 - doobSepTilt hIrrSub α t) +
      μ.real {ω | (t : WithTop ℕ) < csqstStopped Y x τStar ω} := by
  let S₁ : Set Ω :=
    {ω | τStar ω ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)}
  let S₂ : Set Ω := {ω | (t : WithTop ℕ) < csqstStopped Y x τStar ω}
  have hS₂_eq : S₂ =
      {ω | (t : WithTop ℕ) < τStar ω ∧ (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} := by
    ext ω; simp only [S₂, csqstStopped, Set.mem_ofPred_eq, lt_min_iff, and_comm]
  have hdisj : Disjoint S₁ S₂ := by
    rw [hS₂_eq]; exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.1
  have hunion : S₁ ∪ S₂ = {ω | (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s ω)} := by
    rw [hS₂_eq]; ext ω; simp only [S₁, mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦
      (le_or_gt (τStar ω) (t : WithTop ℕ)).elim (fun hle ↦ Or.inl ⟨hle, h⟩)
        (fun hgt ↦ Or.inr ⟨hgt, h⟩)⟩
  have hτ_gt_meas : MeasurableSet {ω : Ω | (t : WithTop ℕ) < τStar ω} := by
    rw [show {ω : Ω | (t : WithTop ℕ) < τStar ω} = {ω : Ω | τStar ω ≤ (t : WithTop ℕ)}ᶜ by
      ext ω; simp]
    exact (measurableSet_le_of_measTau hmin.1.measTau t).compl
  have hsum := measureReal_union (μ := μ) hdisj
    (by rw [hS₂_eq]; exact hτ_gt_meas.inter (measurableSet_hittingTime_gt_pull hmin.1.measPath x t))
  rw [hunion, hmin.1.totalLaw t, hmin.2 t] at hsum; exact hsum

end CSQSTDefinitions

section MinimalCSQSTExistence

private lemma vecSepDist_doobTilt_eq_doobSepTilt {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} {x : X} [Nonempty {w : X // w ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ}
    (hα_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) (t : ℕ) :
    vecSepDist (doobTilt hIrrSub α) (doobMatrix hIrrSub) (doobStationary hIrrSub) t =
      doobSepTilt hIrrSub α t := by
  rw [vecSepDist_def, doobSepTilt_eq_sup']
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun y ↦ ?_)
  have hsum : ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * doobSepPoint hIrrSub t z y =
      ∑ z : {w : X // w ≠ x}, (doobTilt hIrrSub α z -
        doobTilt hIrrSub α z * (((doobMatrix hIrrSub) ^ t) z y / doobStationary hIrrSub y)) :=
    Finset.sum_congr rfl fun z _ ↦ by simp only [doobSepPoint_def]; ring
  rw [hsum, Finset.sum_sub_distrib, doobTilt_sum_eq_one hIrrSub hα_pos]
  have hvec : ∑ z : {w : X // w ≠ x}, doobTilt hIrrSub α z * ((doobMatrix hIrrSub) ^ t) z y =
      (doobTilt hIrrSub α ᵥ* (doobMatrix hIrrSub) ^ t) y := rfl
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, hvec]

private lemma mcLaw_setLIntegral_inter_eval_succ_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {α : X → ℝ} (hα : IsProbDist α)
    {k : ℕ} {z y : X} {S : Set (ℕ → X)} (hS : MeasurableSet[Filtration.piLE k] S)
    (hSz : ∀ ω ∈ S, ω k = z) (f : (Fin (k + 1) → X) → ℝ≥0∞) :
    ∫⁻ ω in (S ∩ (fun ω : ℕ → X ↦ ω (k + 1)) ⁻¹' {y}),
        f (fun i ↦ ω i.1) ∂(mcLaw hP hα) =
      (∫⁻ ω in S, f (fun i ↦ ω i.1) ∂(mcLaw hP hα)) * ENNReal.ofReal (P z y) := by
  classical
  let pref : (ℕ → X) → (Fin (k + 1) → X) := fun ω i ↦ ω i.1
  have hpref_meas : Measurable[Filtration.piLE k] pref :=
    @Measurable.of_eval _ _ _ (Filtration.piLE k) _ _ fun i ↦ (Filtration.adapted_piLE i.1).mono
      ((Filtration.piLE (X := fun _ : ℕ ↦ X)).mono (Nat.lt_succ_iff.mp i.2)) le_rfl
  let piece (c : Fin (k + 1) → X) : Set (ℕ → X) := S ∩ pref ⁻¹' {c}
  have hpiece_meas_le (c) : MeasurableSet[Filtration.piLE k] (piece c) :=
    hS.inter ((measurableSet_singleton c).preimage hpref_meas)
  have hpiece_meas (c) : MeasurableSet (piece c) :=
    Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) k _ (hpiece_meas_le c)
  have hpiece_disj : Pairwise fun c₁ c₂ ↦ Disjoint (piece c₁) (piece c₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hS_part : S = ⋃ c : Fin (k + 1) → X, piece c := by
    ext ω; simp only [piece, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨pref ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hy_meas : MeasurableSet ((fun ω : ℕ → X ↦ ω (k + 1)) ⁻¹' {y}) :=
    (measurableSet_singleton y).preimage (measurable_pi_apply (k + 1))
  rw [show S ∩ (fun ω : ℕ → X ↦ ω (k + 1)) ⁻¹' {y} =
      ⋃ c : Fin (k + 1) → X, piece c ∩ (fun ω : ℕ → X ↦ ω (k + 1)) ⁻¹' {y} by
        rw [hS_part, iUnion_inter],
    lintegral_iUnion (fun c ↦ (hpiece_meas c).inter hy_meas)
      (fun _ _ hne ↦ (hpiece_disj hne).mono inter_subset_left inter_subset_left)]
  conv_rhs => rw [hS_part, lintegral_iUnion hpiece_meas hpiece_disj, tsum_fintype, Finset.sum_mul]
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [setLIntegral_congr_fun ((hpiece_meas c).inter hy_meas)
      (fun _ hω ↦ congrArg f (hω.1.2 : pref _ = c)), setLIntegral_const,
    setLIntegral_congr_fun (hpiece_meas c) (fun _ hω ↦ congrArg f (hω.2 : pref _ = c)),
    setLIntegral_const, mul_assoc]
  congr 1; rw [mcLaw_def]
  rw [Measure.markovChainLaw_inter_preimage_eval_succ _ _ k (hpiece_meas_le c)
      (measurableSet_singleton y),
    setLIntegral_congr_fun (hpiece_meas c) (g := fun _ ↦ ENNReal.ofReal (P z y))
      (fun ω hω ↦ by rw [hSz ω hω.1, mcKernel_apply_singleton hP z y]),
    setLIntegral_const, mul_comm]

private lemma mcLaw_prod_set_pref {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {α : X → ℝ} (hα : IsProbDist α) (k : ℕ)
    (S : Set (ℕ → X)) (hS : MeasurableSet S)
    (E : (Fin (k + 1) → X) → Set (ℕ → ℝ)) (hE : ∀ c, MeasurableSet (E c)) :
    ((mcLaw hP hα).prod iidUniformMeasure)
        {p : (ℕ → X) × (ℕ → ℝ) | p.1 ∈ S ∧ p.2 ∈ E (fun i ↦ p.1 i.1)} =
      ∫⁻ ω in S, iidUniformMeasure (E (fun i ↦ ω i.1)) ∂(mcLaw hP hα) := by
  have hE_meas : MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (fun i ↦ p.1 i.1)} := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (fun i ↦ p.1 i.1)} =
        ⋃ c : Fin (k + 1) → X,
          (((fun ω : ℕ → X ↦ fun i : Fin (k + 1) ↦ ω i.1) ∘ Prod.fst) ⁻¹' {c}) ∩
            (Prod.snd ⁻¹' E c) by ext ⟨ω, v⟩; simp]
    exact MeasurableSet.iUnion fun c ↦ ((measurableSet_singleton c).preimage
      ((Measurable.of_eval fun i ↦ measurable_pi_apply i.1).comp measurable_fst)).inter
      ((hE c).preimage measurable_snd)
  have hset_meas :
      MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | p.1 ∈ S ∧ p.2 ∈ E (fun i ↦ p.1 i.1)} := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | p.1 ∈ S ∧ p.2 ∈ E (fun i ↦ p.1 i.1)} =
        Prod.fst ⁻¹' S ∩ {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (fun i ↦ p.1 i.1)} by ext; rfl]
    exact (hS.preimage measurable_fst).inter hE_meas
  rw [Measure.prod_apply hset_meas, ← lintegral_indicator hS]
  congr 1; ext ω
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω, show Prod.mk ω ⁻¹'
        {p : (ℕ → X) × (ℕ → ℝ) | p.1 ∈ S ∧ p.2 ∈ E (fun i ↦ p.1 i.1)} = E (fun i ↦ ω i.1) by
      ext v; simp [hω]]
  · rw [Set.indicator_of_notMem hω, show Prod.mk ω ⁻¹'
        {p : (ℕ → X) × (ℕ → ℝ) | p.1 ∈ S ∧ p.2 ∈ E (fun i ↦ p.1 i.1)} = ∅ by
      ext v; simp [hω], measure_empty]

private lemma mcLaw_prod_prefix_step {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {α : X → ℝ} (hα : IsProbDist α)
    {x : X} (k : ℕ) (z w : {v : X // v ≠ x})
    (E : (Fin (k + 1) → X) → Set (ℕ → ℝ)) (hE_meas : ∀ c, MeasurableSet (E c)) :
    let μ : Measure ((ℕ → X) × (ℕ → ℝ)) := (mcLaw hP hα).prod iidUniformMeasure
    let pref : (ℕ → X) → (Fin (k + 1) → X) := fun ω i ↦ ω i.1
    μ.real {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (pref p.1) ∧
        ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1 ∧ p.1 (k + 1) = w.1} =
      μ.real {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (pref p.1) ∧
        (k : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1} * P z.1 w.1 := by
  intro μ pref
  let S : Set (ℕ → X) := {ω : ℕ → X | (k : WithTop ℕ) < hittingTime x ω ∧ ω k = z.1}
  have hS_pi : MeasurableSet[Filtration.piLE k] S := (measurableSet_hittingTime_gt_piLE x k).inter
    ((measurableSet_singleton z.1).preimage (Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k))
  have hS_top := Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) k _ hS_pi
  have hL_set : {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (pref p.1) ∧
        ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1 ∧ p.1 (k + 1) = w.1} =
      {p | p.1 ∈ S ∩ (fun ω : ℕ → X ↦ ω (k + 1)) ⁻¹' {w.1} ∧ p.2 ∈ E (pref p.1)} := by
    ext ⟨ω, v⟩; simp only [S, mem_inter_iff, mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hE, hhit1, hz, hw⟩ ↦
        ⟨⟨⟨lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hhit1, hz⟩, hw⟩, hE⟩,
      fun ⟨⟨⟨hhit, hz⟩, hw⟩, hE⟩ ↦ ⟨hE, (hittingTime_gt_iff_forall_le x ω (k + 1)).mpr fun s hs ↦
        (Nat.of_le_succ hs).elim ((hittingTime_gt_iff_forall_le x ω k).mp hhit s)
          (fun hs' ↦ by rw [hs', hw]; exact w.2), hz, hw⟩⟩
  rw [measureReal_def, hL_set, mcLaw_prod_set_pref hP hα k _
      (hS_top.inter ((measurableSet_singleton w.1).preimage (measurable_pi_apply (k +
        1)))) E hE_meas,
    mcLaw_setLIntegral_inter_eval_succ_eq hP hα hS_pi (fun _ hω ↦ hω.2)
      (fun c ↦ iidUniformMeasure (E c)),
    ← mcLaw_prod_set_pref hP hα k S hS_top E hE_meas,
    show {p : (ℕ → X) × (ℕ → ℝ) | p.1 ∈ S ∧ p.2 ∈ E (pref p.1)} =
      {p | p.2 ∈ E (pref p.1) ∧ (k : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1} by
        ext ⟨ω, v⟩; simp only [S, Set.mem_ofPred_eq]; tauto,
    ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal (hP.1 z.1 w.1)]

private lemma mcLaw_prod_prefix_step_qsd {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {x : X}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {α : X → ℝ} (hα : IsProbDist α)
    (k : ℕ) (Q : (ℕ → X) × (ℕ → ℝ) → Prop) (hQ_meas : MeasurableSet {p | Q p})
    (E : (Fin (k + 1) → X) → Set (ℕ → ℝ)) (hE_meas : ∀ c, MeasurableSet (E c))
    (hQ_iff : ∀ ω v, (k : WithTop ℕ) < hittingTime x ω → (v ∈ E (fun i ↦ ω i.1) ↔ Q (ω, v)))
    (C : ℝ) (hC : ∀ z : {v : X // v ≠ x}, ((mcLaw hP hα).prod iidUniformMeasure).real
        {p | Q p ∧ (k : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1} = C * qsdProb hIrrSub z.1)
    (w : {v : X // v ≠ x}) :
    ((mcLaw hP hα).prod iidUniformMeasure).real
        {p | Q p ∧ ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} =
      perronEigenvalue P x * C * qsdProb hIrrSub w.1 := by
  let μ : Measure ((ℕ → X) × (ℕ → ℝ)) := (mcLaw hP hα).prod iidUniformMeasure
  have hterm (z : {v : X // v ≠ x}) : μ.real {p | Q p ∧
      ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1 ∧ p.1 (k + 1) = w.1} =
      C * qsdProb hIrrSub z.1 * P z.1 w.1 := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | Q p ∧ ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧
          p.1 k = z.1 ∧ p.1 (k + 1) = w.1} = {p | p.2 ∈ E (fun i ↦ p.1 i.1) ∧
          ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1 ∧ p.1 (k + 1) = w.1} by
        ext ⟨ω, v⟩; simp only [Set.mem_ofPred_eq]
        exact and_congr_left fun h ↦
          (hQ_iff ω v (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) h.1)).symm,
      mcLaw_prod_prefix_step hP hα k z w E hE_meas,
      show {p : (ℕ → X) × (ℕ → ℝ) | p.2 ∈ E (fun i ↦ p.1 i.1) ∧
          (k : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1} =
        {p | Q p ∧ (k : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1} by
        ext ⟨ω, v⟩; simp only [Set.mem_ofPred_eq]
        exact and_congr_left fun h ↦ hQ_iff ω v h.1, hC z]
  rw [show {p : (ℕ → X) × (ℕ → ℝ) | Q p ∧
          ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} =
        ⋃ z : {v : X // v ≠ x}, {p | Q p ∧
          ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1 ∧ p.1 (k + 1) = w.1} by
      ext p; simp only [Set.mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨hq, hhit1, hw_eq⟩ ↦
        ⟨⟨p.1 k, (hittingTime_gt_iff_forall_le x p.1 (k + 1)).mp hhit1 k (Nat.le_succ k)⟩,
          hq, hhit1, rfl, hw_eq⟩, fun ⟨_, hq, hhit1, _, hw_eq⟩ ↦ ⟨hq, hhit1, hw_eq⟩⟩,
    measureReal_iUnion_fintype (μ := μ)
      (f := fun z : {v : X // v ≠ x} ↦ {p : (ℕ → X) × (ℕ → ℝ) | Q p ∧
        ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 k = z.1 ∧ p.1 (k + 1) = w.1})
      (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hij (Subtype.ext (h1.2.2.1.symm.trans h2.2.2.1)))
      (fun z ↦ hQ_meas.inter (((measurableSet_hittingTime_gt x (k +
        1)).preimage measurable_fst).inter
        (((measurableSet_singleton z.1).preimage
            ((measurable_pi_apply k).comp measurable_fst)).inter
          ((measurableSet_singleton w.1).preimage
            ((measurable_pi_apply (k + 1)).comp measurable_fst))))),
    Finset.sum_congr rfl fun z _ ↦ hterm z,
    show ∑ z : {v : X // v ≠ x}, C * qsdProb hIrrSub z.1 * P z.1 w.1 =
      C * ∑ z : {v : X // v ≠ x}, qsdProb hIrrSub z.1 * P z.1 w.1 from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring,
    qsdProb_mul_step hIrrSub w]; ring

private noncomputable def condHazard {X : Type*} {x : X} (q : ℕ → {w : X // w ≠ x} → ℝ)
    (ω : ℕ → X) (k : ℕ) : ℝ := by
  classical
  exact if h : ∀ j ≤ k, ω j ≠ x then q k ⟨ω k, h k le_rfl⟩ else 0

private lemma condHazard_eq_of_hittingTime_gt {X : Type*} {x : X}
    {q : ℕ → {w : X // w ≠ x} → ℝ} {ω : ℕ → X} {k : ℕ}
    (hk : (k : WithTop ℕ) < hittingTime x ω) :
    condHazard q ω k = q k ⟨ω k, (hittingTime_gt_iff_forall_le x ω k).mp hk k le_rfl⟩ := by
  classical
  have hall := (hittingTime_gt_iff_forall_le x ω k).mp hk
  dsimp [condHazard]
  split_ifs with h
  · rfl
  · exact absurd hall h

private lemma condHazard_bounds {X : Type*} {x : X} {q : ℕ → {w : X // w ≠ x} → ℝ}
    (hq : ∀ k z, 0 ≤ q k z ∧ q k z ≤ 1) (ω : ℕ → X) (k : ℕ) :
    0 ≤ condHazard q ω k ∧ condHazard q ω k ≤ 1 := by
  classical
  dsimp [condHazard]
  split_ifs
  · exact hq k _
  · exact ⟨le_rfl, zero_le_one⟩

private lemma condHazard_prefix_eq {X : Type*} {x : X} (q : ℕ → {w : X // w ≠ x} → ℝ)
    {t : ℕ} {ω ω' : ℕ → X} (hpre : ∀ k ≤ t, ω k = ω' k) :
    ∀ k ≤ t, condHazard q ω k = condHazard q ω' k := by
  classical
  intro k hk
  have heq : (∀ j ≤ k, ω j ≠ x) ↔ (∀ j ≤ k, ω' j ≠ x) :=
    forall₂_congr fun j hj ↦ by rw [hpre j (hj.trans hk)]
  dsimp [condHazard]; split_ifs
  · exact congrArg (q k) (Subtype.ext (hpre k hk))
  · exact absurd (heq.mp ‹_›) ‹_›
  · exact absurd (heq.mpr ‹_›) ‹_›
  · rfl

private def truncPath {X : Type*} (x : X) {k : ℕ} (c : Fin (k + 1) → X) (i : ℕ) : X :=
  if hi : i < k + 1 then c ⟨i, hi⟩ else x

private lemma condHazard_truncPath_eval {X : Type*} {x : X} (q : ℕ → {w : X // w ≠ x} → ℝ)
    {k j : ℕ} (hj : j ≤ k) (ω : ℕ → X) :
    condHazard q (truncPath x (fun i : Fin (k + 1) ↦ ω i.1)) j = condHazard q ω j :=
  condHazard_prefix_eq q (t := k)
    (fun m hm ↦ by simp [truncPath, Nat.lt_succ_of_le hm]) j hj

private noncomputable def minimalCSQSTTime {X : Type*} {x : X}
    (q : ℕ → {w : X // w ≠ x} → ℝ) (p : (ℕ → X) × (ℕ → ℝ)) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, t = (n : WithTop ℕ) ∧
    ∃ (hn : ∀ j ≤ n, p.1 j ≠ x), p.2 n ≤ q n ⟨p.1 n, hn n le_rfl⟩}

private lemma minimalCSQSTTime_eq_iff {X : Type*} {x : X}
    (q : ℕ → {w : X // w ≠ x} → ℝ) (p : (ℕ → X) × (ℕ → ℝ)) (u : ℕ) :
    minimalCSQSTTime q p = (u : WithTop ℕ) ↔
      (u : WithTop ℕ) < hittingTime x p.1 ∧
      (∀ k < u, condHazard q p.1 k < p.2 k) ∧ p.2 u ≤ condHazard q p.1 u := by
  let S : Set (WithTop ℕ) := {t : WithTop ℕ | ∃ n : ℕ, t = (n : WithTop ℕ) ∧
    ∃ (hn : ∀ j ≤ n, p.1 j ≠ x), p.2 n ≤ q n ⟨p.1 n, hn n le_rfl⟩}
  have hu_mem_iff (m : ℕ) : (m : WithTop ℕ) ∈ S ↔
      (m : WithTop ℕ) < hittingTime x p.1 ∧ p.2 m ≤ condHazard q p.1 m := by
    constructor
    · rintro ⟨n, hn_eq, hm, hle⟩; obtain rfl := Nat.cast_injective hn_eq
      have hhit : (m : WithTop ℕ) < hittingTime x p.1 :=
        (hittingTime_gt_iff_forall_le x p.1 m).mpr hm
      rw [condHazard_eq_of_hittingTime_gt hhit]; exact ⟨hhit, hle⟩
    · rintro ⟨hhit, hle⟩
      have hm := (hittingTime_gt_iff_forall_le x p.1 m).mp hhit
      rw [condHazard_eq_of_hittingTime_gt hhit] at hle; exact ⟨m, rfl, hm, hle⟩
  constructor
  · intro hEq
    have hne : S.Nonempty := by_contra fun hempty ↦ by
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      change sInf S = (u : WithTop ℕ) at hEq
      rw [hempty, sInf_empty] at hEq; exact WithTop.top_ne_coe hEq
    have hN : {n : ℕ | (n : WithTop ℕ) ∈ S}.Nonempty :=
      let ⟨_, n, rfl, hn, hle⟩ := hne; ⟨n, ⟨n, rfl, hn, hle⟩⟩
    let m := sInf {n : ℕ | (n : WithTop ℕ) ∈ S}
    have hm_mem : (m : WithTop ℕ) ∈ S := Nat.sInf_mem hN
    have hmu : m = u := Nat.cast_injective ((sInf_le hm_mem).antisymm
      (le_sInf fun _ ⟨n, hn_eq, hn, hle⟩ ↦ hn_eq ▸ Nat.cast_le.mpr (Nat.sInf_le ⟨n, rfl, hn, hle⟩))
      |>.symm.trans hEq)
    obtain ⟨hhit, hle⟩ := (hu_mem_iff u).mp (hmu ▸ Nat.sInf_mem hN)
    refine ⟨hhit, fun k hk ↦ by_contra fun hle_k ↦ ?_, hle⟩
    have h1 : sInf S ≤ (k : WithTop ℕ) :=
      sInf_le ((hu_mem_iff k).mpr ⟨lt_of_le_of_lt (Nat.cast_le.mpr hk.le) hhit, not_lt.mp hle_k⟩)
    change sInf S = (u : WithTop ℕ) at hEq; rw [hEq, Nat.cast_le] at h1; omega
  · rintro ⟨hhit, hlt, hle⟩
    refine le_antisymm (sInf_le ((hu_mem_iff u).mpr ⟨hhit, hle⟩))
      (le_sInf fun _ ⟨n, hn_eq, hn, hle_n⟩ ↦ hn_eq ▸ Nat.cast_le.mpr (by_contra fun hnu ↦ by
        have hlt_n := hlt n (not_le.mp hnu)
        rw [condHazard_eq_of_hittingTime_gt ((hittingTime_gt_iff_forall_le x p.1 n).mpr hn)]
          at hlt_n
        linarith))

private lemma minimalCSQSTTime_gt_and_hittingTime_gt_iff {X : Type*} {x : X}
    (q : ℕ → {w : X // w ≠ x} → ℝ) (p : (ℕ → X) × (ℕ → ℝ)) (t : ℕ) :
    ((t : WithTop ℕ) < minimalCSQSTTime q p ∧ (t : WithTop ℕ) < hittingTime x p.1) ↔
      ((t : WithTop ℕ) < hittingTime x p.1 ∧ ∀ k ≤ t, condHazard q p.1 k < p.2 k) := by
  constructor
  · rintro ⟨hτ, hhit⟩
    refine ⟨hhit, fun k hk ↦ by_contra fun hle ↦ ?_⟩
    have hkhit := lt_of_le_of_lt (Nat.cast_le.mpr hk) hhit
    have hmem : (k : WithTop ℕ) ∈ {u : WithTop ℕ | ∃ n : ℕ, u = (n : WithTop ℕ) ∧
        ∃ (hn : ∀ j ≤ n, p.1 j ≠ x), p.2 n ≤ q n ⟨p.1 n, hn n le_rfl⟩} :=
      ⟨k, rfl, (hittingTime_gt_iff_forall_le x p.1 k).mp hkhit,
        by rw [← condHazard_eq_of_hittingTime_gt (q := q) hkhit]; exact not_lt.mp hle⟩
    exact not_lt.mpr ((sInf_le hmem).trans (Nat.cast_le.mpr hk)) hτ
  · rintro ⟨hhit, hlt⟩
    refine ⟨?_, hhit⟩
    rw [minimalCSQSTTime, lt_sInf_iff]
    refine ⟨((t + 1 : ℕ) : WithTop ℕ), Nat.cast_lt.mpr (Nat.lt_succ_self t),
      fun _ ⟨n, hn_eq, hn, hle⟩ ↦
        hn_eq ▸ Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hnt ↦ ?_))⟩
    have hlt_n := hlt n hnt
    rw [condHazard_eq_of_hittingTime_gt ((hittingTime_gt_iff_forall_le x p.1 n).mpr hn)] at hlt_n
    linarith

private lemma minimalCSQST_surv_and_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (hIrr : P.IsIrreducible)
    (x : X) [Nonempty {w : X // w ≠ x}] (hIrrSub : (submatrixCompl P x).IsIrreducible)
    {α : X → ℝ} (hα : IsProbDist α) (hdot_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub) :
    let μ : Measure ((ℕ → X) × (ℕ → ℝ)) := (mcLaw hP hα).prod iidUniformMeasure
    let q := minimalSSTHazard (doobTilt hIrrSub α) (doobMatrix hIrrSub) (doobStationary hIrrSub)
    let τStar : (ℕ → X) × (ℕ → ℝ) → WithTop ℕ := minimalCSQSTTime q
    (∀ t : ℕ, MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | τStar p = (t : WithTop ℕ)}) ∧
    (∀ (t : ℕ) (y : {w : X // w ≠ x}),
      μ.real {p | τStar p ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧
          p.1 t = y.1} =
        (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
          (1 - doobSepTilt hIrrSub α t) * qsdProb hIrrSub y.1) := by
  intro μ q τStar
  have hlam_pos : 0 < perronEigenvalue P x := by
    rw [perronEigenvalue_def]
    exact (perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub).1
  let Ptilde := doobMatrix hIrrSub
  let αtilde := doobTilt hIrrSub α
  let ν := doobStationary hIrrSub
  have hPtilde := doobMatrix_mem_rowStochastic hP hIrr hIrrSub
  have hαtilde := isProbDist_doobTilt hIrrSub hα.nonneg hdot_pos
  have hν_pos := doobStationary_pos hIrrSub
  have hν_stat := doobStationary_vecMul_doobMatrix hP hIrr hIrrSub
  have hq_bounds (k : ℕ) (z : {w : X // w ≠ x}) :=
    minimalSSTHazard_bounds hαtilde hν_pos hPtilde hν_stat k z
  have hY_meas (t : ℕ) : Measurable (fun p : (ℕ → X) × (ℕ → ℝ) ↦ p.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have hcond_meas (k : ℕ) : Measurable (fun ω : ℕ → X ↦ condHazard q ω k) := by
    classical
    let qExt : X → ℝ := fun w ↦ if hw : w ≠ x then q k ⟨w, hw⟩ else 0
    rw [show (fun ω : ℕ → X ↦ condHazard q ω k) =
        fun ω ↦ if (∀ j ≤ k, ω j ≠ x) then qExt (ω k) else 0 by
      ext ω; by_cases h1 : ∀ j ≤ k, ω j ≠ x
      · dsimp [condHazard, qExt]
        rw [dite_eq_left h1, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), dite_eq_left (h1 k le_rfl)]
      · dsimp [condHazard]
        rw [dite_eq_right h1, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]]
    refine Measurable.ite ?_ ((measurable_of_finite qExt).comp (measurable_pi_apply k))
      measurable_const
    rw [show {ω : ℕ → X | ∀ j ≤ k, ω j ≠ x} =
        ⋂ j ∈ Finset.Iic k, (fun ω : ℕ → X ↦ ω j) ⁻¹' {x}ᶜ by ext ω; simp]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (measurableSet_singleton x).compl.preimage (measurable_pi_apply j)
  have hτ_eq_meas (u : ℕ) : MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | τStar p = (u : WithTop ℕ)} := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | τStar p = (u : WithTop ℕ)} =
        {p | (u : WithTop ℕ) < hittingTime x p.1} ∩
          (⋂ k ∈ Finset.range u, {p | condHazard q p.1 k < p.2 k}) ∩
          {p | p.2 u ≤ condHazard q p.1 u} by
      ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iInter, Finset.mem_range]
      simpa [and_assoc] using minimalCSQSTTime_eq_iff q p u]
    exact (((measurableSet_hittingTime_gt x u).preimage measurable_fst).inter
      (Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_lt ((hcond_meas k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd))).inter
      (measurableSet_le ((measurable_pi_apply u).comp measurable_snd)
        ((hcond_meas u).comp measurable_fst))
  have hτ_gt_meas (t : ℕ) : MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p} := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p} =
        {p | τStar p ≤ (t : WithTop ℕ)}ᶜ by ext p; simp]
    exact (measurableSet_le_of_measTau hτ_eq_meas t).compl
  let g (t : ℕ) (ω : ℕ → X) : ℝ≥0∞ :=
    iidUniformMeasure {u : ℕ → ℝ | ∀ k ≤ t, condHazard q ω k < u k}
  have hg_eq (t : ℕ) (ω : ℕ → X) :
      g t ω = ENNReal.ofReal (∏ k ∈ Finset.Iic t, (1 - condHazard q ω k)) :=
    iidUniformMeasure_rect_le t _ (fun k _ ↦ (condHazard_bounds hq_bounds ω k).1)
      (fun k _ ↦ (condHazard_bounds hq_bounds ω k).2)
  have hg_meas (t : ℕ) : Measurable (g t) := by
    rw [show g t = fun ω ↦ ENNReal.ofReal (∏ k ∈ Finset.Iic t, (1 - condHazard q ω k)) from
      funext (hg_eq t)]
    exact Measurable.ennreal_ofReal (Finset.measurable_prod _ fun k _ ↦
      measurable_const.sub (hcond_meas k))
  have hprod_eq_int (t : ℕ) (z : {w : X // w ≠ x}) :
      μ {p | (t : WithTop ℕ) < τStar p ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = z.1} =
        ∫⁻ ω in {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1},
          g t ω ∂(mcLaw hP hα) := by
    have hS_meas : MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1} :=
      (measurableSet_hittingTime_gt x t).inter
        ((measurableSet_singleton z.1).preimage (measurable_pi_apply t))
    have hset_meas : MeasurableSet
        {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p ∧
          (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = z.1} := by
      rw [show {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p ∧
            (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = z.1} =
          {p | (t : WithTop ℕ) < τStar p} ∩
            (Prod.fst ⁻¹' {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1}) by
        ext p; simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]]
      exact (hτ_gt_meas t).inter (hS_meas.preimage measurable_fst)
    rw [Measure.prod_apply hset_meas, ← lintegral_indicator hS_meas (g t)]
    congr 1; ext ω
    by_cases hω : ((t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1)
    · rw [Set.indicator_of_mem hω, show Prod.mk ω ⁻¹' {p | (t : WithTop ℕ) < τStar p ∧
          (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = z.1} =
          {u : ℕ → ℝ | ∀ k ≤ t, condHazard q ω k < u k} by
        ext u; simp only [mem_preimage, Set.mem_ofPred_eq]
        rw [← and_assoc, minimalCSQSTTime_gt_and_hittingTime_gt_iff]
        exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hω.1, h⟩, hω.2⟩⟩]
    · rw [Set.indicator_of_notMem hω, show Prod.mk ω ⁻¹' {p | (t : WithTop ℕ) < τStar p ∧
          (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = z.1} = ∅ by
        ext u; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩; exact hω ⟨h1, h2⟩, measure_empty]
  have hsurv_and_eq : ∀ (t : ℕ) (y : {w : X // w ≠ x}),
      μ.real {p | (t : WithTop ℕ) < τStar p ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧
          p.1 t = y.1} =
        ((perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) /
          rightEigenvecNorm hIrrSub y.1) *
          ((αtilde ᵥ* Ptilde ^ t) y - (1 - doobSepTilt hIrrSub α t) * ν y) := by
    intro t
    induction t with
    | zero =>
      intro y
      have hset : {p : (ℕ → X) × (ℕ → ℝ) | ((0 : ℕ) : WithTop ℕ) < τStar p ∧
          ((0 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 0 = y.1} =
          {ω : ℕ → X | ω 0 = y.1} ×ˢ {u : ℕ → ℝ | ∀ k ≤ 0, q 0 y < u k} := by
        ext ⟨ω, u⟩; simp only [Set.mem_ofPred_eq, mem_prod]
        rw [← and_assoc, minimalCSQSTTime_gt_and_hittingTime_gt_iff]
        constructor
        · rintro ⟨⟨hhit, hlt⟩, h0⟩; refine ⟨h0, fun k hk ↦ ?_⟩
          rw [Nat.le_zero.mp hk]; have hch := hlt 0 le_rfl
          rw [condHazard_eq_of_hittingTime_gt hhit] at hch; simpa [h0] using hch
        · rintro ⟨h0, hlt⟩
          have hhit : ((0 : ℕ) : WithTop ℕ) < hittingTime x ω :=
            (hittingTime_gt_iff_forall_le x ω 0).mpr fun s hs ↦ by
              rw [Nat.le_zero.mp hs, h0]; exact y.2
          refine ⟨⟨hhit, fun k hk ↦ ?_⟩, h0⟩
          rw [Nat.le_zero.mp hk,
            condHazard_eq_of_hittingTime_gt hhit]; simpa [h0] using hlt 0 le_rfl
      rw [measureReal_def, hset, Measure.prod_prod, mcLaw_apply_eval_zero_singleton hP hα y.1,
        iidUniformMeasure_rect_le 0 _ (fun _ _ ↦ (hq_bounds 0 y).1) (fun _ _ ↦ (hq_bounds 0 y).2),
        show Finset.Iic (0 : ℕ) = {0} by ext k; simp, Finset.prod_singleton,
        ← ENNReal.ofReal_mul (hα.nonneg y.1),
        ENNReal.toReal_ofReal (mul_nonneg (hα.nonneg y.1) (by linarith [(hq_bounds 0 y).2]))]
      have hstep0 := minimalSSTHazard_step_zero hαtilde hν_pos hPtilde y
      rw [vecSepDist_doobTilt_eq_doobSepTilt hIrrSub hdot_pos 0] at hstep0
      have hmul := congrArg (fun r ↦ ((α ⬝ᵥ rightEigenvecNorm hIrrSub) /
        rightEigenvecNorm hIrrSub y.1) * r) hstep0
      rw [pow_zero, one_mul, pow_zero, Matrix.vecMul_one, ← hmul]
      dsimp [q, αtilde, Ptilde, ν]; rw [doobTilt_def]
      field_simp [hdot_pos.ne', (rightEigenvecNorm_pos hIrrSub y.2).ne']
    | succ t ih =>
      intro y
      have hhit_t_meas (z : X) : MeasurableSet[Filtration.piLE t]
          {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z} :=
        (measurableSet_hittingTime_gt_piLE x t).inter
          ((measurableSet_singleton z).preimage (Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) t))
      have hprod_eval : μ {p | ((t + 1 : ℕ) : WithTop ℕ) < τStar p ∧
            ((t + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (t + 1) = y.1} =
          (∫⁻ ω in {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω (t + 1) = y.1},
            g t ω ∂(mcLaw hP hα)) * ENNReal.ofReal (1 - q (t + 1) y) := by
        have hS1 : {ω : ℕ → X | ((t + 1 : ℕ) : WithTop ℕ) < hittingTime x ω ∧ ω (t + 1) = y.1} =
            {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω (t + 1) = y.1} := by
          ext ω; exact ⟨fun h ↦ ⟨lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ t)) h.1, h.2⟩,
            fun h ↦ ⟨(hittingTime_gt_iff_forall_le x ω (t + 1)).mpr fun s hs ↦
              (Nat.of_le_succ hs).elim ((hittingTime_gt_iff_forall_le x ω t).mp h.1 s)
                (fun hs' ↦ by rw [hs', h.2]; exact y.2), h.2⟩⟩
        rw [hprod_eq_int (t + 1) y, hS1, ← lintegral_mul_const _ (hg_meas t)]
        refine setLIntegral_congr_fun ((measurableSet_hittingTime_gt x t).inter
          ((measurableSet_singleton y.1).preimage (measurable_pi_apply (t + 1)))) fun ω hω ↦ ?_
        have hhit1 : ((t + 1 : ℕ) : WithTop ℕ) < hittingTime x ω := by rw [← hS1] at hω; exact hω.1
        rw [hg_eq (t + 1) ω, hg_eq t ω, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦
            by linarith [(condHazard_bounds hq_bounds ω k).2])]
        congr 1; rw [show Finset.Iic (t + 1) = insert (t + 1) (Finset.Iic t) by ext k; simp; omega,
          Finset.prod_insert (by simp), condHazard_eq_of_hittingTime_gt hhit1]
        simp [hω.2, mul_comm]
      have hg_split : ∫⁻ ω in {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω (t + 1) = y.1},
            g t ω ∂(mcLaw hP hα) = ∑ z : {w : X // w ≠ x},
              ∫⁻ ω in ({ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1} ∩
                (fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y.1}), g t ω ∂(mcLaw hP hα) := by
        rw [show {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω (t + 1) = y.1} =
            ⋃ z : {w : X // w ≠ x}, ({ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1} ∩
              (fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y.1}) by
          ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
            mem_singleton_iff]
          exact ⟨fun ⟨hhit, hy_eq⟩ ↦ ⟨⟨ω t, (hittingTime_gt_iff_forall_le x ω t).mp hhit t le_rfl⟩,
            ⟨hhit, rfl⟩, hy_eq⟩, fun ⟨_, ⟨hhit, _⟩, hy_eq⟩ ↦ ⟨hhit, hy_eq⟩⟩,
          lintegral_iUnion (fun z ↦ (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) t _
              (hhit_t_meas z.1)).inter ((measurableSet_singleton y.1).preimage
              (measurable_pi_apply (t + 1))))
            (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
              hij (Subtype.ext (h1.1.2.symm.trans h2.1.2))), tsum_fintype]
      let f_pref : (Fin (t + 1) → X) → ℝ≥0∞ := fun c ↦
        ENNReal.ofReal (∏ k ∈ Finset.Iic t, (1 - condHazard q (truncPath x c) k))
      have hg_as_pref (ω : ℕ → X) : g t ω = f_pref (fun i ↦ ω i.1) := by
        rw [hg_eq t ω]; dsimp [f_pref]; congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [condHazard_truncPath_eval q (Finset.mem_Iic.mp hk) ω]
      have hdiff_nn (z : {w : X // w ≠ x}) :
          0 ≤ (αtilde ᵥ* Ptilde ^ t) z - (1 - doobSepTilt hIrrSub α t) * ν z := by
        have hle := Finset.le_sup' (fun w ↦ 1 - (αtilde ᵥ* Ptilde ^ t) w / ν w) (Finset.mem_univ z)
        change _ ≤ vecSepDist αtilde Ptilde ν t at hle
        rw [vecSepDist_doobTilt_eq_doobSepTilt hIrrSub hdot_pos t] at hle
        exact sub_nonneg.mpr ((le_div_iff₀ (hν_pos z)).mp (by linarith))
      have hpref_nn (z : {w : X // w ≠ x}) : 0 ≤ (perronEigenvalue P x) ^ t *
          (α ⬝ᵥ rightEigenvecNorm hIrrSub) / rightEigenvecNorm hIrrSub z.1 :=
        div_nonneg (mul_nonneg (pow_nonneg hlam_pos.le t) hdot_pos.le)
          (rightEigenvecNorm_nonneg hIrrSub z.1)
      have hg_term (z : {w : X // w ≠ x}) :
          ∫⁻ ω in ({ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = z.1} ∩
              (fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y.1}), g t ω ∂(mcLaw hP hα) =
            ENNReal.ofReal (((perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) /
                rightEigenvecNorm hIrrSub z.1) *
              ((αtilde ᵥ* Ptilde ^ t) z - (1 - doobSepTilt hIrrSub α t) * ν z) * P z.1 y.1) := by
        simp_rw [hg_as_pref]
        rw [mcLaw_setLIntegral_inter_eval_succ_eq hP hα (hhit_t_meas z.1) (fun _ hω ↦ hω.2) f_pref,
          setLIntegral_congr_fun (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) t _
            (hhit_t_meas z.1)) (fun ω _ ↦ (hg_as_pref ω).symm),
          ← hprod_eq_int t z, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
          ih z, ← ENNReal.ofReal_mul (mul_nonneg (hpref_nn z) (hdiff_nn z))]
      have hterm_nn (z : {w : X // w ≠ x}) : 0 ≤ ((perronEigenvalue P x) ^ t *
            (α ⬝ᵥ rightEigenvecNorm hIrrSub) / rightEigenvecNorm hIrrSub z.1) *
          ((αtilde ᵥ* Ptilde ^ t) z - (1 - doobSepTilt hIrrSub α t) * ν z) * P z.1 y.1 :=
        mul_nonneg (mul_nonneg (hpref_nn z) (hdiff_nn z)) (hP.1 z.1 y.1)
      rw [measureReal_def, hprod_eval, hg_split]
      simp_rw [hg_term]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hterm_nn z),
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun z _ ↦ hterm_nn z),
        ENNReal.toReal_ofReal (mul_nonneg (Finset.sum_nonneg fun z _ ↦ hterm_nn z)
          (by linarith [(hq_bounds (t + 1) y).2]))]
      have hterm_eq (z : {w : X // w ≠ x}) : ((perronEigenvalue P x) ^ t *
            (α ⬝ᵥ rightEigenvecNorm hIrrSub) / rightEigenvecNorm hIrrSub z.1) *
            ((αtilde ᵥ* Ptilde ^ t) z - (1 - doobSepTilt hIrrSub α t) * ν z) * P z.1 y.1 =
          ((perronEigenvalue P x) ^ (t + 1) * (α ⬝ᵥ rightEigenvecNorm hIrrSub) /
            rightEigenvecNorm hIrrSub y.1) *
            (((αtilde ᵥ* Ptilde ^ t) z - (1 - doobSepTilt hIrrSub α t) * ν z) * Ptilde z y) := by
        rw [show Ptilde z y = (rightEigenvecNorm hIrrSub y.1 / rightEigenvecNorm hIrrSub z.1) *
            (P z.1 y.1 / perronEigenvalue P x) from doobMatrix_apply hIrrSub z y, pow_succ]
        field_simp [(rightEigenvecNorm_pos hIrrSub z.2).ne',
          (rightEigenvecNorm_pos hIrrSub y.2).ne', hlam_pos.ne']
      rw [Finset.sum_congr rfl fun z _ ↦ hterm_eq z, ← Finset.mul_sum, show ∑ z : {w : X // w ≠ x},
          ((αtilde ᵥ* Ptilde ^ t) z - (1 - doobSepTilt hIrrSub α t) * ν z) * Ptilde z y =
          (αtilde ᵥ* Ptilde ^ (t + 1)) y - (1 - doobSepTilt hIrrSub α t) * ν y by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [show ∑ z : {w : X // w ≠ x}, (αtilde ᵥ* Ptilde ^ t) z * Ptilde z y =
            (αtilde ᵥ* Ptilde ^ (t + 1)) y from by rw [pow_succ, ← Matrix.vecMul_vecMul]; rfl,
          show ∑ z : {w : X // w ≠ x}, ν z * Ptilde z y = ν y from by
            simpa [ν, Ptilde, Matrix.vecMul, dotProduct] using congrFun hν_stat y], mul_assoc]
      have hsucc := minimalSSTHazard_step_succ (α := doobTilt hIrrSub α) hν_pos hPtilde hν_stat t y
      simp_rw [vecSepDist_doobTilt_eq_doobSepTilt hIrrSub hdot_pos] at hsucc; rw [hsucc]
  refine ⟨hτ_eq_meas, fun t y ↦ ?_⟩
  have hs₂_meas : MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p ∧
      (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p ∧
          (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} =
        {p | (t : WithTop ℕ) < τStar p} ∩
          ((Prod.fst ⁻¹' {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω}) ∩
            ((fun p : (ℕ → X) × (ℕ → ℝ) ↦ p.1 t) ⁻¹' {y.1})) by
      ext p; simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_singleton_iff]]
    exact (hτ_gt_meas t).inter (((measurableSet_hittingTime_gt x t).preimage measurable_fst).inter
      ((measurableSet_singleton y.1).preimage (hY_meas t)))
  have hsum := measureReal_union (μ := μ)
    (s₁ := {p : (ℕ → X) × (ℕ → ℝ) | τStar p ≤ (t : WithTop ℕ) ∧
      (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1})
    (s₂ := {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < τStar p ∧
      (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1})
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.1) hs₂_meas
  rw [show {p : (ℕ → X) × (ℕ → ℝ) | τStar p ≤ (t : WithTop ℕ) ∧
          (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} ∪
        {p | (t : WithTop ℕ) < τStar p ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} =
        {p | (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} by
    ext p; simp only [mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.2.1, h1.2.2⟩) (fun h2 ↦ ⟨h2.2.1, h2.2.2⟩),
      fun ⟨h1, h2⟩ ↦ (le_or_gt (τStar p) (t : WithTop ℕ)).elim
        (fun hle ↦ Or.inl ⟨hle, h1, h2⟩) (fun hgt ↦ Or.inr ⟨hgt, h1, h2⟩)⟩] at hsum
  have htot : μ.real {p | (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} =
      ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} =
        {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = y.1} ×ˢ Set.univ by
      ext ⟨ω, u⟩; exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩,
      measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      mcLaw_real_hittingTime_gt_and_eq hP hα x t y.1]
    simp [y.2]
  have hvec : (αtilde ᵥ* Ptilde ^ t) y = (rightEigenvecNorm hIrrSub y.1 /
      ((perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub))) *
      ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    simp only [Matrix.vecMul, dotProduct, αtilde, Ptilde, doobTilt_def,
      doobMatrix_pow_apply hP hIrr hIrrSub]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    field_simp [(rightEigenvecNorm_pos hIrrSub z.2).ne', (pow_pos hlam_pos t).ne', hdot_pos.ne']
  have hpow_alg : ((perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) /
          rightEigenvecNorm hIrrSub y.1) *
        ((αtilde ᵥ* Ptilde ^ t) y - (1 - doobSepTilt hIrrSub α t) * ν y) =
      (∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y) -
        (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
          (1 - doobSepTilt hIrrSub α t) * qsdProb hIrrSub y.1 := by
    rw [hvec]; dsimp [ν]; rw [doobStationary_def]
    field_simp [(rightEigenvecNorm_pos hIrrSub y.2).ne']
  rw [htot, hsurv_and_eq t y, hpow_alg] at hsum; linarith

private lemma minimalCSQST_csqstLaw_and_post {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (x : X) [Nonempty {w : X // w ≠ x}] (hIrrSub : (submatrixCompl P x).IsIrreducible)
    {α : X → ℝ} (hα : IsProbDist α)
    (q : ℕ → {w : X // w ≠ x} → ℝ)
    (hτ_eq_meas : ∀ t : ℕ, MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) |
      minimalCSQSTTime q p = (t : WithTop ℕ)})
    (hle_and_eq : ∀ (t : ℕ) (y : {w : X // w ≠ x}),
      ((mcLaw hP hα).prod iidUniformMeasure).real
        {p | minimalCSQSTTime q p ≤ (t : WithTop ℕ) ∧
          (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} =
        (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
          (1 - doobSepTilt hIrrSub α t) * qsdProb hIrrSub y.1) :
    let μ : Measure ((ℕ → X) × (ℕ → ℝ)) := (mcLaw hP hα).prod iidUniformMeasure
    let τStar : (ℕ → X) × (ℕ → ℝ) → WithTop ℕ := minimalCSQSTTime q
    (∀ t : ℕ, μ.real {p | τStar p ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1} =
      (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
        (1 - doobSepTilt hIrrSub α t)) ∧
    (∀ (t : ℕ) {y : X}, y ≠ x →
      μ.real {p | p.1 t = y ∧ τStar p = (t : WithTop ℕ)} =
        qsdProb hIrrSub y *
          μ.real {p | τStar p = (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1}) ∧
    (∀ {u t : ℕ}, u ≤ t →
      μ.real {p | τStar p = (u : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1} =
        (perronEigenvalue P x) ^ (t - u) *
          μ.real {p | τStar p = (u : WithTop ℕ) ∧ (u : WithTop ℕ) < hittingTime x p.1}) := by
  intro μ τStar
  have hY_meas (t : ℕ) : Measurable (fun p : (ℕ → X) × (ℕ → ℝ) ↦ p.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  have hτ_le_meas (t : ℕ) : MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | τStar p ≤ (t : WithTop ℕ)} :=
    measurableSet_le_of_measTau hτ_eq_meas t
  have hmeas_lt_fin (m : ℕ) (f : ℕ → ℝ) : MeasurableSet {v : ℕ →
    ℝ | ∀ j : Fin m, f j.1 < v j.1} := by
    rw [show {v : ℕ → ℝ | ∀ j : Fin m, f j.1 < v j.1} =
        ⋂ j : Fin m, (fun v : ℕ → ℝ ↦ v j.1) ⁻¹' Set.Ioi (f j.1) by ext v; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_Ioi.preimage (measurable_pi_apply j.1)
  have hfin_iff {k m : ℕ} (hm : m ≤ k + 1) (ω : ℕ → X) (v : ℕ → ℝ) :
      (∀ j : Fin m, condHazard q (truncPath x (fun i : Fin (k + 1) ↦ ω i.1)) j.1 < v j.1) ↔
        (∀ j < m, condHazard q ω j < v j) :=
    ⟨fun h j hj ↦ by
      have hj' := h ⟨j, hj⟩
      rwa [condHazard_truncPath_eval q (by omega) ω] at hj',
    fun h j ↦ by rw [condHazard_truncPath_eval q (by omega) ω]; exact h j.1 j.2⟩
  have hminimal (t : ℕ) :
      μ.real {p | τStar p ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1} =
        (perronEigenvalue P x) ^ t * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
          (1 - doobSepTilt hIrrSub α t) := by
    rw [measureReal_hittingTime_sum_compl μ (fun p ↦ τStar p ≤ (t : WithTop ℕ)) (hτ_le_meas t) t,
      Finset.sum_congr rfl fun y _ ↦ hle_and_eq t y, ← Finset.mul_sum,
      qsdProb_sum_compl hIrrSub, mul_one]
  have hcsqst_eq_y : ∀ (t : ℕ) (y : {w : X // w ≠ x}),
      μ.real {p | τStar p = (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y.1} =
        qsdProb hIrrSub y.1 *
          μ.real {p | τStar p = (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1} := by
    intro t y
    cases t with
    | zero =>
      rw [show {p : (ℕ → X) × (ℕ → ℝ) | τStar p = ((0 : ℕ) : WithTop ℕ) ∧
            ((0 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 0 = y.1} =
          {p | τStar p ≤ ((0 : ℕ) : WithTop ℕ) ∧
            ((0 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 0 = y.1} by
        ext p; simp only [Set.mem_ofPred_eq, Nat.cast_zero, le_zero_iff],
        hle_and_eq 0 y,
        show {p : (ℕ → X) × (ℕ → ℝ) | τStar p = ((0 : ℕ) : WithTop ℕ) ∧
            ((0 : ℕ) : WithTop ℕ) < hittingTime x p.1} =
          {p | τStar p ≤ ((0 : ℕ) : WithTop ℕ) ∧
            ((0 : ℕ) : WithTop ℕ) < hittingTime x p.1} by
        ext p; simp only [Set.mem_ofPred_eq, Nat.cast_zero, le_zero_iff], hminimal 0]; ring
    | succ k =>
      let E_le (c : Fin (k + 1) → X) : Set (ℕ → ℝ) :=
        {v : ℕ → ℝ | ¬ ∀ j : Fin (k + 1), condHazard q (truncPath x c) j.1 < v j.1}
      have hE_le_meas (c : Fin (k + 1) → X) : MeasurableSet (E_le c) := by
        rw [show E_le c = {v : ℕ → ℝ | ∀ j : Fin (k + 1), condHazard q (truncPath x c) j.1 < v j.1}ᶜ
          by ext v; simp [E_le]]
        exact (hmeas_lt_fin (k + 1) (condHazard q (truncPath x c))).compl
      have hE_le_iff (ω : ℕ → X) (v : ℕ → ℝ) (hω : (k : WithTop ℕ) < hittingTime x ω) :
          v ∈ E_le (fun i ↦ ω i.1) ↔ τStar (ω, v) ≤ (k : WithTop ℕ) := by
        simp only [E_le, Set.mem_ofPred_eq, hfin_iff le_rfl ω v, Nat.lt_succ_iff]
        exact ⟨fun hnot ↦ by_contra fun hlt ↦
            hnot ((minimalCSQSTTime_gt_and_hittingTime_gt_iff q (ω, v) k).mp
              ⟨not_le.mp hlt, hω⟩).2,
          fun hle hlt ↦ not_lt.mpr hle
            ((minimalCSQSTTime_gt_and_hittingTime_gt_iff q (ω, v) k).mpr ⟨hω, hlt⟩).1⟩
      have hprev_y (w : {v : X // v ≠ x}) :
          μ.real {p | τStar p ≤ (k : WithTop ℕ) ∧
              ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} =
            (perronEigenvalue P x) ^ (k + 1) * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
              (1 - doobSepTilt hIrrSub α k) * qsdProb hIrrSub w.1 := by
        rw [mcLaw_prod_prefix_step_qsd hP hIrrSub hα k
            (fun p ↦ τStar p ≤ (k : WithTop ℕ)) (hτ_le_meas k) E_le hE_le_meas hE_le_iff
            ((perronEigenvalue P x) ^ k * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
              (1 - doobSepTilt hIrrSub α k)) (hle_and_eq k) w, pow_succ]; ring
      have hsucc_y (w : {v : X // v ≠ x}) :
          μ.real {p | τStar p = ((k + 1 : ℕ) : WithTop ℕ) ∧
              ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} =
            (perronEigenvalue P x) ^ (k + 1) * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
              (doobSepTilt hIrrSub α k - doobSepTilt hIrrSub α (k + 1)) * qsdProb hIrrSub w.1 := by
        have hs₂_meas : MeasurableSet {p : (ℕ → X) × (ℕ → ℝ) | τStar p ≤ (k : WithTop ℕ) ∧
            ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} := by
          rw [show {p : (ℕ → X) × (ℕ → ℝ) | τStar p ≤ (k : WithTop ℕ) ∧
                ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} =
              {p | τStar p ≤ (k : WithTop ℕ)} ∩
                ((Prod.fst ⁻¹' {ω : ℕ → X | ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x ω}) ∩
                  ((fun p : (ℕ → X) × (ℕ → ℝ) ↦ p.1 (k + 1)) ⁻¹' {w.1})) by
            ext p; simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_singleton_iff]]
          exact (hτ_le_meas k).inter (((measurableSet_hittingTime_gt x (k + 1)).preimage
            measurable_fst).inter ((measurableSet_singleton w.1).preimage (hY_meas (k + 1))))
        have hsum := measureReal_union (μ := μ)
          (s₁ := {p : (ℕ → X) × (ℕ → ℝ) | τStar p = ((k + 1 : ℕ) : WithTop ℕ) ∧
            ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1})
          (Set.disjoint_left.mpr fun p h1 h2 ↦ by
            have : k + 1 ≤ k := Nat.cast_le.mp (h1.1 ▸ h2.1); omega)
          hs₂_meas
        rw [show {p : (ℕ → X) × (ℕ → ℝ) | τStar p = ((k + 1 : ℕ) : WithTop ℕ) ∧
                ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} ∪
              {p | τStar p ≤ (k : WithTop ℕ) ∧
                ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} =
              {p | τStar p ≤ ((k + 1 : ℕ) : WithTop ℕ) ∧
                ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (k + 1) = w.1} by
          ext p; simp only [mem_union, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1 ▸ le_rfl, h2⟩
            · exact ⟨h1.trans (Nat.cast_le.mpr (Nat.le_succ k)), h2⟩
          · rintro ⟨hle, h2⟩; rcases lt_or_eq_of_le hle with hlt | heq
            · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
              rw [← hm] at hlt
              exact Or.inr ⟨hm ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)), h2⟩
            · exact Or.inl ⟨heq, h2⟩, hle_and_eq (k + 1) w, hprev_y w] at hsum; linarith
      have hsucc_tot :
          μ.real {p | τStar p = ((k + 1 : ℕ) : WithTop ℕ) ∧
              ((k + 1 : ℕ) : WithTop ℕ) < hittingTime x p.1} =
            (perronEigenvalue P x) ^ (k + 1) * (α ⬝ᵥ rightEigenvecNorm hIrrSub) *
              (doobSepTilt hIrrSub α k - doobSepTilt hIrrSub α (k + 1)) := by
        rw [measureReal_hittingTime_sum_compl μ
            (fun p ↦ τStar p = ((k + 1 : ℕ) : WithTop ℕ)) (hτ_eq_meas (k + 1)) (k + 1),
          Finset.sum_congr rfl fun w _ ↦ hsucc_y w, ← Finset.mul_sum,
          qsdProb_sum_compl hIrrSub, mul_one]
      rw [hsucc_y y, hsucc_tot]; ring
  have hcsqstLaw : ∀ (t : ℕ) {y : X}, y ≠ x →
      μ.real {p | p.1 t = y ∧ τStar p = (t : WithTop ℕ)} =
        qsdProb hIrrSub y *
          μ.real {p | τStar p = (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1} := by
    intro t y hy
    rw [show {p : (ℕ → X) × (ℕ → ℝ) | p.1 t = y ∧ τStar p = (t : WithTop ℕ)} =
        {p | τStar p = (t : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧ p.1 t = y} by
      ext p; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hy_eq, hτ⟩ ↦ ⟨hτ, ((minimalCSQSTTime_eq_iff q p t).mp hτ).1, hy_eq⟩,
        fun ⟨hτ, _, hy_eq⟩ ↦ ⟨hy_eq, hτ⟩⟩]
    exact hcsqst_eq_y t ⟨y, hy⟩
  have hpost_y : ∀ (u m : ℕ) (y : {w : X // w ≠ x}),
      μ.real {p | τStar p = (u : WithTop ℕ) ∧
          ((u + m : ℕ) : WithTop ℕ) < hittingTime x p.1 ∧ p.1 (u + m) = y.1} =
        (perronEigenvalue P x) ^ m *
          μ.real {p | τStar p = (u : WithTop ℕ) ∧ (u : WithTop ℕ) < hittingTime x p.1} *
          qsdProb hIrrSub y.1 := by
    intro u m
    induction m with
    | zero => intro y; simp only [Nat.add_zero, pow_zero, one_mul]; rw [hcsqst_eq_y u y, mul_comm]
    | succ m ih =>
      intro y
      let k := u + m
      let E_eq (c : Fin (k + 1) → X) : Set (ℕ → ℝ) :=
        {v : ℕ → ℝ | (∀ l : Fin u, condHazard q (truncPath x c) l.1 < v l.1) ∧
          v u ≤ condHazard q (truncPath x c) u}
      have hE_eq_meas (c : Fin (k + 1) → X) : MeasurableSet (E_eq c) :=
        (hmeas_lt_fin u (condHazard q (truncPath x c))).inter
          (measurableSet_le (measurable_pi_apply u) measurable_const)
      have hE_eq_iff (ω : ℕ → X) (v : ℕ → ℝ) (hω : (k : WithTop ℕ) < hittingTime x ω) :
          v ∈ E_eq (fun i ↦ ω i.1) ↔ τStar (ω, v) = (u : WithTop ℕ) := by
        have hu_le_k : u ≤ k := Nat.le_add_right u m
        rw [minimalCSQSTTime_eq_iff]
        simp only [E_eq, Set.mem_ofPred_eq]
        rw [hfin_iff (by omega) ω v, condHazard_truncPath_eval q hu_le_k ω]
        exact ⟨fun h ↦ ⟨lt_of_le_of_lt (Nat.cast_le.mpr hu_le_k) hω, h.1, h.2⟩,
          fun h ↦ ⟨h.2.1, h.2.2⟩⟩
      rw [show u + (m + 1) = k + 1 by omega, mcLaw_prod_prefix_step_qsd hP hIrrSub hα k
        (fun p ↦ τStar p = (u : WithTop ℕ)) (hτ_eq_meas u) E_eq hE_eq_meas hE_eq_iff
        ((perronEigenvalue P x) ^ m *
          μ.real {p | τStar p = (u : WithTop ℕ) ∧ (u : WithTop ℕ) < hittingTime x p.1})
        (fun z ↦ ih z) y, pow_succ]; ring
  refine ⟨hminimal, hcsqstLaw, fun {u t} hut ↦ ?_⟩
  have ht_eq : t = u + (t - u) := (Nat.add_sub_of_le hut).symm
  have hpost_t (y : {w : X // w ≠ x}) :
      μ.real {p | τStar p = (u : WithTop ℕ) ∧ (t : WithTop ℕ) < hittingTime x p.1 ∧
          p.1 t = y.1} =
        (perronEigenvalue P x) ^ (t - u) *
          μ.real {p | τStar p = (u : WithTop ℕ) ∧ (u : WithTop ℕ) < hittingTime x p.1} *
          qsdProb hIrrSub y.1 := by
    have hy := hpost_y u (t - u) y
    rw [← ht_eq] at hy
    exact hy
  rw [measureReal_hittingTime_sum_compl μ (fun p ↦ τStar p = (u : WithTop ℕ)) (hτ_eq_meas u) t,
    Finset.sum_congr rfl fun y _ ↦ hpost_t y,
    ← Finset.mul_sum, qsdProb_sum_compl hIrrSub, mul_one]

/-- **Existence of a minimal CSQST (Section 5, `fvtl_arxiv_26012021.tex` line 1342)**:
for any finite irreducible Markov chain $(P, \alpha)$ with irreducible killed submatrix $[P]_x$ and
$\alpha(x) < 1$, there exists a probability space $(\Omega, \mu)$, a path realization $Y$ with law
$\mathbb{P}_\alpha$, and a minimal CSQST $\tau^\alpha_\star$ for $(P, \alpha)$ at $x$. -/
theorem exists_minimalCSQST.{u} {X : Type u} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (hIrr : P.IsIrreducible)
    (x : X) (hIrrSub : (submatrixCompl P x).IsIrreducible)
    {α : X → ℝ} (hα : IsProbDist α) (hα_lt : α x < 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℕ → Ω → X) (τStar : Ω → WithTop ℕ),
      μ.map (fun ω t ↦ Y t ω) = mcLaw hP hα ∧
      IsMinimalCSQST P α μ Y x hIrrSub τStar := by
  have hsum_compl : ∑ w : {u : X // u ≠ x}, α w.1 = 1 - α x := by
    have h1 := sum_subtype_ne_eq x (fun w : X ↦ if w = x then 0 else α w) (by simp)
    have h2 : ∑ w : X, (if w = x then 0 else α w) = (∑ w : X, α w) - α x := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero,
        Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_erase.mp hw).1]
      linarith [Finset.sum_erase_add Finset.univ α (Finset.mem_univ x)]
    rw [h2, hα.sum_eq_one] at h1
    rw [← h1]; exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
  have hex_pos : ∃ w : {u : X // u ≠ x}, 0 < α w.1 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun (w : {u : X // u ≠ x}) _ ↦ hall w]
  obtain ⟨w₀, hw₀_pos⟩ := hex_pos
  have _ : Nonempty {w : X // w ≠ x} := ⟨w₀⟩
  have hdot_pos : 0 < α ⬝ᵥ rightEigenvecNorm hIrrSub := by
    rw [dotProduct, ← sum_subtype_ne_eq x (fun w : X ↦ α w * rightEigenvecNorm hIrrSub w) (by simp)]
    exact Finset.sum_pos'
      (fun w _ ↦ mul_nonneg (hα.nonneg w.1) (rightEigenvecNorm_nonneg hIrrSub w.1))
      ⟨w₀, Finset.mem_univ w₀, mul_pos hw₀_pos (rightEigenvecNorm_pos hIrrSub w₀.2)⟩
  let q := minimalSSTHazard (doobTilt hIrrSub α) (doobMatrix hIrrSub) (doobStationary hIrrSub)
  let Ω : Type u := (ℕ → X) × (ℕ → ℝ)
  let μ : Measure Ω := (mcLaw hP hα).prod iidUniformMeasure
  let Y : ℕ → Ω → X := fun t p ↦ p.1 t
  let τStar : Ω → WithTop ℕ := minimalCSQSTTime q
  have hY_meas (t : ℕ) : Measurable (Y t) := (measurable_pi_apply t).comp measurable_fst
  obtain ⟨hτ_eq_meas, hle_and_eq⟩ := minimalCSQST_surv_and_eq hP hIrr x hIrrSub hα hdot_pos
  obtain ⟨hminimal, hcsqstLaw, hpostSurvival⟩ :=
    minimalCSQST_csqstLaw_and_post hP x hIrrSub hα q hτ_eq_meas hle_and_eq
  have hlaw : μ.map (fun p t ↦ Y t p) = mcLaw hP hα := by
    change μ.map Prod.fst = _; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have htotal (t : ℕ) :
      μ.real {p : Ω | (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s p)} = survivalProb P x α t := by
    rw [measureReal_def, show {p : Ω | (t : WithTop ℕ) < hittingTime x (fun s ↦ Y s p)} =
        (fun p : Ω ↦ fun s : ℕ ↦ Y s p) ⁻¹' {ω : ℕ →
          X | (t : WithTop ℕ) < hittingTime x ω} from rfl,
      ← Measure.map_apply (Measurable.of_eval hY_meas) (measurableSet_hittingTime_gt x t),
      hlaw, ← measureReal_def]
    exact mcLaw_real_hittingTime_gt_eq_survivalProb hP hα x t
  exact ⟨Ω, inferInstance, μ, inferInstance, Y, τStar, hlaw,
    ⟨⟨hτ_eq_meas, hY_meas, hcsqstLaw, hpostSurvival, htotal⟩, hminimal⟩⟩

/-- Corollary of `exists_minimalCSQST` when the chain starts in the quasi-stationary
distribution $\alpha = \mu^\star_x$ ($\alpha(x) = 0 < 1$). -/
theorem exists_minimalCSQST_qsdProb.{u} {X : Type u} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (hIrr : P.IsIrreducible)
    (x : X) [Nonempty {y : X // y ≠ x}] (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℕ → Ω → X) (τStar : Ω → WithTop ℕ),
      μ.map (fun ω t ↦ Y t ω) = mcLaw hP (isProbDist_qsdProb hIrrSub) ∧
      IsMinimalCSQST P (qsdProb hIrrSub) μ Y x hIrrSub τStar :=
  exists_minimalCSQST hP hIrr x hIrrSub (isProbDist_qsdProb hIrrSub) (by simp)

end MinimalCSQSTExistence

end Papers.arxiv_2101_10748
