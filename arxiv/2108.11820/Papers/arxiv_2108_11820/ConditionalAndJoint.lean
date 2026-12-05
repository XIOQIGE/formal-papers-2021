module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Boahen, T. Katsekpor, K.
   Doku-Amponsah, "Large deviations for spatial telecommunication systems: The boolean
   model", arXiv:2108.11820v1, https://arxiv.org/abs/2108.11820. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import PaperLib.Probability.LargeDeviations.PoissonMeasureEntropy
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Papers.arxiv_2108_11820.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Conditional Log-MGF Asymptotics, Legendre Duality, Lower Semicontinuity, and Tightness

This module formalizes the analytic and variational ingredients of Sections 4 and 5 of
A. K. Boahen, T. Katsekpor, and K. Doku-Amponsah,
*Large deviations for spatial telecommunication systems: The boolean model* (`arXiv:2108.11820`):

1. **Conditional log-MGF and asymptotic limit** (`condLogMGF`, `asymptoticCondCGF`,
   `tendsto_inv_mul_log_condMGF`, Lemma `\label{lem:LDP2a}`):
   for conditionally independent Bernoulli edges with connection probabilities
   $p_\lambda(x, y) \sim \lambda^{-1} \Psi(x, y)$ on empirical mark weights
   $\omega_\lambda \to \omega$,
   $$\lim_{\lambda \to \infty} \frac{1}{\lambda} \log \Phi_\lambda(g) =
   -\frac{1}{2} \iint (1 - e^{g(x, y)}) \Psi(x, y) \, \omega(dx) \, \omega(dy).$$
2. **Legendre–Fenchel variational formula** (`variational_sup_eq_conditionalRate`, Section 4):
   identification of the Fenchel–Legendre dual
   $\frac{1}{2} \sup_g \{\int g \, d\pi - \int (e^g - 1) \, d\nu_\omega\}$ with
   `conditionalRate nuOmega pi`
   ($I_\omega(\pi) = \frac{1}{2} D_{\mathrm{KL}}(\pi \,\|\, \nu_\omega)$).
3. **Lower semicontinuity of the conditional rate function** (`lowerSemicontinuous_conditionalRate`,
   Lemma `\label{equbo2}`): weak lower semicontinuity of $\pi \mapsto I_\omega(\pi)$ on
   `FiniteMeasure` spaces.
4. **Exponential tail bound for the total edge count** (`simpleGraph_edgeCount_le_sq_div_two`,
   `poisson_edgeCount_tail_le`, Lemma `\label{lem:expoTighT}`): super-exponential / exponential
   tail decay supporting exponential tightness of the empirical measure family.

## Main declarations

- `Papers.arxiv_2108_11820.condLogMGF`, `Papers.arxiv_2108_11820.asymptoticCondCGF`,
  `Papers.arxiv_2108_11820.tendsto_inv_mul_log_condMGF`
- `Papers.arxiv_2108_11820.variational_sup_eq_conditionalRate`
- `Papers.arxiv_2108_11820.lowerSemicontinuous_conditionalRate`
- `Papers.arxiv_2108_11820.simpleGraph_edgeCount_le_sq_div_two`,
  `Papers.arxiv_2108_11820.poisson_edgeCount_tail_le`

## Source correspondence

- `main.tex`:
  - Lemma (`\label{lem:LDP2a}`, `main.tex:605-665`): `condLogMGF`, `asymptoticCondCGF`,
    `tendsto_inv_mul_log_condMGF`.
  - Equation (`\label{4}`/`\label{8}`, `main.tex:670-683`): `variational_sup_eq_conditionalRate`.
  - Lemma (`\label{equbo2}`, `main.tex:750-758`): `lowerSemicontinuous_conditionalRate`.
  - Lemma (`\label{lem:expoTighT}`, `main.tex:710-733`): `simpleGraph_edgeCount_le_sq_div_two`,
    `poisson_edgeCount_tail_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2108_11820

/-! ### 1. Conditional log-MGF scaling limit (Lemma `\label{lem:LDP2a}`) -/

section ConditionalMGF

/-- Conditional log-moment generating function $\log \Phi_\lambda(g)$ of the empirical
connectivity measure over ordered off-diagonal pairs $(u, v) \in S \times S$ ($u \neq v$) with
empirical weights $w(u), w(v)$ and connection probabilities $p(u, v) \in [0, 1]$:
$$\log \Phi_\lambda(g) = \frac{1}{2} \sum_{u \neq v} \lambda^2 w(u) w(v)
\log\left(1 - p(u, v) (1 - e^{g(u, v)})\right).$$ -/
def condLogMGF {α : Type*} [DecidableEq α] (S : Finset α) (lam : ℝ)
    (w : α → ℝ) (p : α → α → ℝ) (g : α → α → ℝ) : ℝ :=
  2⁻¹ * ∑ u ∈ S, ∑ v ∈ S with u ≠ v,
    lam ^ 2 * w u * w v * Real.log (1 - p u v * (1 - Real.exp (g u v)))

/-- Definitional expansion of `condLogMGF`. -/
theorem condLogMGF_def {α : Type*} [DecidableEq α] (S : Finset α) (lam : ℝ)
    (w : α → ℝ) (p : α → α → ℝ) (g : α → α → ℝ) :
    condLogMGF S lam w p g =
      2⁻¹ * ∑ u ∈ S, ∑ v ∈ S with u ≠ v,
        lam ^ 2 * w u * w v * Real.log (1 - p u v * (1 - Real.exp (g u v))) := rfl

/-- Limiting scaled cumulant generating functional
$\Phi(g) = -\frac{1}{2} \sum_{u \neq v} (1 - e^{g(u, v)}) \Psi(u, v) \omega(u) \omega(v)$
(`Lemma \label{lem:LDP2a}`). -/
def asymptoticCondCGF {α : Type*} [DecidableEq α] (S : Finset α)
    (omega : α → ℝ) (psi : α → α → ℝ) (g : α → α → ℝ) : ℝ :=
  -2⁻¹ * ∑ u ∈ S, ∑ v ∈ S with u ≠ v,
    (1 - Real.exp (g u v)) * psi u v * omega u * omega v

/-- Definitional expansion of `asymptoticCondCGF`. -/
theorem asymptoticCondCGF_def {α : Type*} [DecidableEq α] (S : Finset α)
    (omega : α → ℝ) (psi : α → α → ℝ) (g : α → α → ℝ) :
    asymptoticCondCGF S omega psi g =
      -2⁻¹ * ∑ u ∈ S, ∑ v ∈ S with u ≠ v,
        (1 - Real.exp (g u v)) * psi u v * omega u * omega v := rfl

private def negLogOneSubDiv (t : ℝ) : ℝ := if t = 0 then 1 else -Real.log (1 - t) / t

private lemma neg_mul_negLogOneSubDiv (t : ℝ) : -t * negLogOneSubDiv t = Real.log (1 - t) := by
  by_cases ht : t = 0 <;> simp [ht, negLogOneSubDiv]; field_simp [ht]

private lemma tendsto_negLogOneSubDiv : Tendsto negLogOneSubDiv (𝓝 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 (0 : ℝ) := by
    simpa [Function.comp_def, Pi.neg_def] using ((Real.hasDerivAt_log
      (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)).neg
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hd.tendsto_slope_zero ε hε))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0, negLogOneSubDiv, hε]
  · simpa [negLogOneSubDiv, hx0, slope_def_field, div_eq_inv_mul] using hball hx hx0

private lemma tendsto_finset_sum_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (c j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (𝓝 (∑ j ∈ s, c j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lemma (`\label{lem:LDP2a}`, Section 4)**: under $\lambda p_\lambda(u, v) \to \Psi(u, v)$
and empirical mark convergence $w_\lambda(u) \to \omega(u)$, the scaled conditional log-MGF
converges to $\Phi(g)$:
$$\lim_{\lambda \to \infty} \frac{1}{\lambda} \log \Phi_\lambda(g) = \Phi(g).$$ -/
theorem tendsto_inv_mul_log_condMGF {α : Type*} [DecidableEq α] (S : Finset α)
    {wLam : ℝ → α → ℝ} {omega : α → ℝ} {pLam : ℝ → α → α → ℝ} {psi : α → α → ℝ} (g : α → α → ℝ)
    (hw : ∀ u ∈ S, Tendsto (fun lam ↦ wLam lam u) atTop (𝓝 (omega u)))
    (hp : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      Tendsto (fun lam ↦ lam * pLam lam u v) atTop (𝓝 (psi u v))) :
    Tendsto (fun lam ↦ lam⁻¹ * condLogMGF S lam (wLam lam) (pLam lam) g)
      atTop (𝓝 (asymptoticCondCGF S omega psi g)) := by
  have hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      Tendsto (fun lam ↦ lam⁻¹ * (lam ^ 2 * wLam lam u * wLam lam v *
        Real.log (1 - pLam lam u v * (1 - Real.exp (g u v)))))
        atTop (𝓝 (-((1 - Real.exp (g u v)) * psi u v * omega u * omega v))) := by
    intro u hu v hv huv
    let c : ℝ := 1 - Real.exp (g u v); let t : ℝ → ℝ := fun lam ↦ pLam lam u v * c
    have hlt : Tendsto (fun lam ↦ lam * t lam) atTop (𝓝 (psi u v * c)) :=
      ((hp u hu v hv huv).mul_const c).congr fun lam ↦ by dsimp only [t]; ring
    have ht0 : Tendsto t atTop (𝓝 0) := (hlt.div_atTop tendsto_id).congr'
      (by filter_upwards [eventually_ne_atTop (0 : ℝ)] with lam hlam
          exact mul_div_cancel_left₀ (t lam) hlam)
    have hlog : Tendsto (fun lam ↦ lam * Real.log (1 - t lam)) atTop (𝓝 (-(psi u v * c))) := by
      have h1 := (hlt.mul (tendsto_negLogOneSubDiv.comp ht0)).neg; rw [mul_one] at h1
      exact h1.congr fun lam ↦ by
        dsimp only [Function.comp_apply]; rw [← neg_mul_negLogOneSubDiv (t lam)]; ring
    have hcell := (hlog.mul (hw u hu)).mul (hw v hv)
    rw [show -(psi u v * c) * omega u * omega v =
      -((1 - Real.exp (g u v)) * psi u v * omega u * omega v) by dsimp only [c]; ring] at hcell
    refine hcell.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with lam hlam; dsimp only [t, c]; field_simp [hlam]
  have hscaled := (tendsto_finset_sum_nhds S fun u hu ↦
    tendsto_finset_sum_nhds (S.filter fun v ↦ u ≠ v) fun v hv ↦
      hpair u hu v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2).const_mul (2⁻¹ : ℝ)
  rw [show (2⁻¹ : ℝ) * (∑ u ∈ S, ∑ v ∈ S with u ≠ v,
      -((1 - Real.exp (g u v)) * psi u v * omega u * omega v)) = asymptoticCondCGF S omega psi g
    by rw [asymptoticCondCGF_def]; simp only [Finset.mul_sum]
       exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring] at hscaled
  refine hscaled.congr fun lam ↦ ?_; rw [condLogMGF_def]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

end ConditionalMGF

/-! ### 2. Legendre–Fenchel variational formula and lower semicontinuity (Sections 4 & 5) -/

section VariationalAndLSC

private lemma lt_half_ennreal_iff {y a : ℝ≥0∞} : y < 2⁻¹ * a ↔ 2 * y < a := by
  rw [mul_comm, ← div_eq_mul_inv,
    ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]

private lemma half_ennreal_le_iff {a b : ℝ≥0∞} : 2⁻¹ * a ≤ b ↔ a ≤ 2 * b := by
  rw [mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]

variable {α : Type*} [MeasurableSpace α]

/-- **Legendre–Fenchel variational rate identity (Section 4, Equations `(4)` & `(8)`)**:
for any finite reference connectivity measure $\nu_\omega = \Psi(\omega \otimes \omega)$ and any
finite measure $\pi$ on $\alpha \times \alpha$, the variational dual
$\frac{1}{2} \sup_{g} \{\int g \, d\pi - \int (e^g - 1) \, d\nu_\omega\}$ over bounded measurable
test functions $g : \alpha \times \alpha \to \mathbb{R}$ equals `conditionalRate nuOmega pi`. -/
theorem variational_sup_eq_conditionalRate (nuOmega pi : Measure (α × α))
    [IsFiniteMeasure nuOmega] [IsFiniteMeasure pi] :
    2⁻¹ * (⨆ (g : α × α → ℝ) (_ : Measurable g) (_ : ∃ C : ℝ, ∀ p, |g p| ≤ C),
      ENNReal.ofReal (∫ p, g p ∂pi - ∫ p, (Real.exp (g p) - 1) ∂nuOmega)) =
      conditionalRate nuOmega pi := by
  rw [conditionalRate_def, TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]

/-- **Lemma (`\label{equbo2}`, Section 5)**: for any fixed finite reference measure $\nu_\omega$
on a pseudometrizable Borel space $\alpha \times \alpha$, the conditional rate function
$\pi \mapsto I_\omega(\pi)$ is lower semicontinuous for the weak topology on `FiniteMeasure`. -/
theorem lowerSemicontinuous_conditionalRate
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [SecondCountableTopology α] [BorelSpace α]
    (nuOmega : FiniteMeasure (α × α)) :
    LowerSemicontinuous (fun pi : FiniteMeasure (α × α) ↦
      conditionalRate (nuOmega : Measure (α × α)) (pi : Measure (α × α))) := by
  simp_rw [conditionalRate_def]
  have hcomp := (TauCeti.lowerSemicontinuous_klDiv_finiteMeasure (α := α × α)).comp
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : FiniteMeasure (α × α) ↦ nuOmega)))
  intro pi y hy; dsimp only at hy ⊢; rw [gt_iff_lt, lt_half_ennreal_iff] at hy
  filter_upwards [hcomp pi (2 * y) hy] with pi' hpi'
  rwa [gt_iff_lt, lt_half_ennreal_iff]

end VariationalAndLSC

/-! ### 3. Exponential tail bound for edge counts (Lemma `\label{lem:expoTighT}`) -/

section ExponentialTightness

/-- Any simple undirected graph on $k$ vertices has at most $k^2 / 2$ edges:
$\binom{k}{2} \le k^2 / 2$. -/
theorem simpleGraph_edgeCount_le_sq_div_two (k : ℕ) :
    (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
  rw [Nat.choose_two_right]
  refine (by exact_mod_cast Nat.cast_div_le :
    ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ (k * (k - 1) : ℕ) / 2).trans ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk)
    rw [Nat.cast_mul, hk1]; nlinarith

/-- **Lemma (`\label{lem:expoTighT}`, Section 5)**: if the vertex count
$N \sim \mathrm{Po}(\lambda)$ ($\lambda > 0$) and the edge count satisfies
$|E| \le \binom{N}{2}$, then for every threshold $s > 2$,
$$\mathbb{P}(|E| \ge \lambda^2 s) \le \exp(-\lambda \cdot \mathrm{bennettRate}(\sqrt{2s} - 1)),$$
giving exponential tail decay in $\lambda$ (and super-exponential decay in $\lambda^2$ when edge
connection probabilities scale as $O(1/\lambda)$). -/
theorem poisson_edgeCount_tail_le {lam s : ℝ} (hlam : 0 < lam) (hs : 2 < s) :
    (poissonMeasure ⟨lam, hlam.le⟩).real {k : ℕ | lam ^ 2 * s ≤ (k.choose 2 : ℝ)} ≤
      Real.exp (-lam * bennettRate (Real.sqrt (2 * s) - 1)) := by
  have hsqrt : 2 < Real.sqrt (2 * s) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hsub : {k : ℕ | lam ^ 2 * s ≤ (k.choose 2 : ℝ)} ⊆
      {k : ℕ | lam * (Real.sqrt (2 * s) - 1) ≤ (k : ℝ) - lam} := by
    intro k hk; simp only [mem_ofPred_eq] at hk ⊢
    have hmul : (lam * Real.sqrt (2 * s)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [simpleGraph_edgeCount_le_sq_div_two k]
    nlinarith [mul_nonneg hlam.le (Real.sqrt_nonneg (2 * s)), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let r : ℝ≥0 := ⟨lam, hlam.le⟩
  have hbennett := poissonMeasure_real_sub_ge_le (r := r) (Subtype.mk_lt_mk.mpr hlam)
    (t := lam * (Real.sqrt (2 * s) - 1)) (mul_nonneg hlam.le (by linarith))
  change (poissonMeasure r).real _ ≤ Real.exp (-(r : ℝ) * _) at hbennett
  rw [show (r : ℝ) = lam from rfl, mul_div_cancel_left₀ _ hlam.ne'] at hbennett
  exact (measureReal_mono hsub (measure_ne_top (poissonMeasure r) _)).trans hbennett

end ExponentialTightness

/-! ### 4. Continuous product measures and symmetric reference connectivity measure -/

section SymmetricReferenceMeasure

open BoundedContinuousFunction
open scoped BoundedContinuousFunction

private lemma nonempty_of_finiteMeasure_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : FiniteMeasure α} (hμ : μ ≠ 0) : Nonempty α :=
  by_contra fun h ↦ have _ : IsEmpty α := not_nonempty_iff.mp h
    hμ (FiniteMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty s]; simp)

private lemma normalize_prod_of_ne_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β] {μ : FiniteMeasure α} {ν : FiniteMeasure β}
    (hμ : μ ≠ 0) (hν : ν ≠ 0) : (μ.prod ν).normalize = μ.normalize.prod ν.normalize := by
  have hμm : μ.mass ≠ 0 := μ.mass_ne_zero_iff.mpr hμ
  have hνm : ν.mass ≠ 0 := ν.mass_ne_zero_iff.mpr hν
  have hpn : μ.prod ν ≠ 0 := by
    rw [← FiniteMeasure.mass_ne_zero_iff, FiniteMeasure.mass_prod]; exact mul_ne_zero hμm hνm
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq; intro A _
  rw [(μ.prod ν).toMeasure_normalize_eq_of_ne_zero hpn, ProbabilityMeasure.toMeasure_prod,
    μ.toMeasure_normalize_eq_of_ne_zero hμ, ν.toMeasure_normalize_eq_of_ne_zero hν]
  refine congrFun (congrArg DFunLike.coe (Measure.prod_eq fun s t _ _ ↦ ?_).symm) A
  simp only [smul_apply, FiniteMeasure.toMeasure_prod, Measure.prod_prod, FiniteMeasure.mass_prod,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (mul_ne_zero hμm hνm), ENNReal.coe_mul,
    ENNReal.coe_inv hμm, ENNReal.coe_inv hνm,
    ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hμm)) (Or.inr (ENNReal.coe_ne_zero.mpr hνm))]
  ring

/-- Binary product of finite measures `(μ, ν) ↦ μ.prod ν` is continuous for the weak topology
on separable pseudometrizable spaces with measurable open sets. -/
theorem continuous_prod {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] :
    Continuous (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.1.prod p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨μ, ν⟩
  have hmass : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ (p.1.prod p.2).mass)
      (𝓝 (μ, ν)) (𝓝 (μ.prod ν).mass) := by
    simp_rw [FiniteMeasure.mass_prod]
    exact (FiniteMeasure.continuous_mass.comp continuous_fst).continuousAt.tendsto.mul
      (FiniteMeasure.continuous_mass.comp continuous_snd).continuousAt.tendsto
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [ContinuousAt, FiniteMeasure.zero_prod]
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hmass)
  rcases eq_or_ne ν 0 with rfl | hν
  · rw [ContinuousAt, FiniteMeasure.prod_zero]
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hmass)
  have _ := nonempty_of_finiteMeasure_ne_zero hμ; have _ := nonempty_of_finiteMeasure_ne_zero hν
  have hev : ∀ᶠ p : FiniteMeasure α × FiniteMeasure β in 𝓝 (μ, ν),
      (p.1.prod p.2).normalize = p.1.normalize.prod p.2.normalize := by
    filter_upwards [(FiniteMeasure.continuous_mass.comp
        continuous_fst).continuousAt.tendsto.eventually_ne (μ.mass_ne_zero_iff.mpr hμ),
      (FiniteMeasure.continuous_mass.comp
        continuous_snd).continuousAt.tendsto.eventually_ne (ν.mass_ne_zero_iff.mpr hν)]
      with p hp1 hp2
    exact normalize_prod_of_ne_zero (p.1.mass_ne_zero_iff.mp hp1) (p.2.mass_ne_zero_iff.mp hp2)
  refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_ hmass
  rw [normalize_prod_of_ne_zero hμ hν]
  exact (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto continuous_fst.continuousAt.tendsto hμ).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto
        continuous_snd.continuousAt.tendsto hν))).congr' (hev.mono fun _ h ↦ h.symm)

/-- Self-product `ω ↦ ω.prod ω` on `FiniteMeasure Z` is continuous for the weak topology. -/
theorem continuous_prod_self {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] :
    Continuous (fun ω : FiniteMeasure Z ↦ ω.prod ω) :=
  continuous_prod.comp (continuous_id.prodMk continuous_id)

/-- Reference connectivity finite measure $\nu_\omega = \Psi(\omega \otimes \omega)$ on `Z × Z`
for a nonnegative bounded kernel $\Psi : Z \times Z \to \mathbb{R}$. -/
def symmConnRefMeasure {Z : Type*} [MeasurableSpace Z]
    (ψ : Z → Z → ℝ) (ω : FiniteMeasure Z) : FiniteMeasure (Z × Z) :=
  @dite _ (∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (Classical.propDecidable _)
    (fun h ↦ ⟨((ω.prod ω : FiniteMeasure (Z × Z)) : Measure (Z × Z)).withDensity
      (fun q ↦ ENNReal.ofReal (ψ q.1 q.2)), by
      obtain ⟨B, hB⟩ := h
      refine isFiniteMeasure_withDensity (lt_of_le_of_lt
        (lintegral_mono fun q : Z × Z ↦ ENNReal.ofReal_le_ofReal (hB q.1 q.2).2) ?_).ne
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩)
    (fun _ ↦ 0)

/-- Coercion of `symmConnRefMeasure ψ ω` to `Measure (Z × Z)` when `ψ` is bounded nonnegative. -/
theorem symmConnRefMeasure_toMeasure {Z : Type*} [MeasurableSpace Z]
    (ψ : Z → Z → ℝ) (ω : FiniteMeasure Z)
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) :
    (symmConnRefMeasure ψ ω : Measure (Z × Z)) =
      ((ω.prod ω : FiniteMeasure (Z × Z)) : Measure (Z × Z)).withDensity
        (fun q ↦ ENNReal.ofReal (ψ q.1 q.2)) := by
  simp only [symmConnRefMeasure, hψ_bdd, ↓reduceDIte]; rfl

private lemma withDensity_map_swap {Z : Type*} [MeasurableSpace Z] {ν : Measure (Z × Z)}
    (hν : ν.map Prod.swap = ν) {φ : Z × Z → ℝ≥0∞} (hφ : Measurable φ) :
    (ν.withDensity φ).map Prod.swap = ν.withDensity (fun q ↦ φ q.swap) := by
  have hm : Measurable (fun r : Z × Z ↦ φ r.swap) := hφ.comp measurable_swap
  ext S hS
  rw [Measure.map_apply measurable_swap hS, withDensity_apply _ (measurable_swap hS),
    withDensity_apply _ hS, ← lintegral_indicator (measurable_swap hS), ← lintegral_indicator hS]
  simp_rw [show ∀ q : Z × Z, (Prod.swap ⁻¹' S).indicator φ q =
    S.indicator (fun r ↦ φ r.swap) q.swap from fun q ↦ by by_cases hq : q.swap ∈ S <;> simp [hq]]
  rw [← lintegral_map (hm.indicator hS) measurable_swap, hν]

/-- `symmConnRefMeasure ψ ω` is swap-symmetric whenever `ψ` is measurable and symmetric. -/
theorem isSymmetricFiniteMeasure_symmConnRefMeasure {Z : Type*} [MeasurableSpace Z]
    (ψ : Z → Z → ℝ) (ω : FiniteMeasure Z)
    (hψ_meas : Measurable (Function.uncurry ψ)) (hψ_symm : ∀ u v, ψ u v = ψ v u) :
    IsSymmetricFiniteMeasure (symmConnRefMeasure ψ ω) := by
  rw [isSymmetricFiniteMeasure_iff]
  by_cases hbdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B
  · have hps : ((ω.prod ω : FiniteMeasure (Z × Z)) : Measure (Z × Z)).map Prod.swap =
        (ω.prod ω : FiniteMeasure (Z × Z)) := by
      rw [← FiniteMeasure.toMeasure_map, FiniteMeasure.prod_swap]
    have hm : Measurable (fun q : Z × Z ↦ ENNReal.ofReal (ψ q.1 q.2)) :=
      ENNReal.measurable_ofReal.comp hψ_meas
    rw [symmConnRefMeasure_toMeasure ψ ω hbdd, withDensity_map_swap hps hm]
    simp_rw [Prod.swap, hψ_symm]
  · simp [symmConnRefMeasure, hbdd]

private def kernelBCF {Z : Type*} [TopologicalSpace Z] {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ)) {B : ℝ}
    (hψ_bdd : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) : (Z × Z) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Function.uncurry ψ, hψ_cont⟩ (max B 0) fun p q ↦ by
    rw [Real.dist_eq]; change |ψ p.1 p.2 - ψ q.1 q.2| ≤ max B 0
    exact abs_sub_le_iff.2 ⟨by linarith [(hψ_bdd p.1 p.2).2, le_max_left B 0, (hψ_bdd q.1 q.2).1],
      by linarith [(hψ_bdd q.1 q.2).2, le_max_left B 0, (hψ_bdd p.1 p.2).1]⟩

private lemma integral_symmConnRefMeasure_eq {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    {B : ℝ} (hψ_bdd : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (ω : FiniteMeasure Z) (φ : (Z × Z) →ᵇ ℝ) :
    ∫ q, φ q ∂(symmConnRefMeasure ψ ω : Measure (Z × Z)) =
      ∫ q, (kernelBCF hψ_cont hψ_bdd * φ) q
        ∂((ω.prod ω : FiniteMeasure (Z × Z)) : Measure (Z × Z)) := by
  have hm : Measurable (fun q : Z × Z ↦ ENNReal.ofReal (ψ q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp hψ_cont.measurable
  rw [symmConnRefMeasure_toMeasure ψ ω ⟨B, hψ_bdd⟩,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    simp [kernelBCF, ENNReal.toReal_ofReal (hψ_bdd q.1 q.2).1, smul_eq_mul, Function.uncurry])

/-- Weak continuity of `ω ↦ symmConnRefMeasure ψ ω` when `ψ` is continuous, nonnegative, and
bounded. -/
theorem continuous_symmConnRefMeasure {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) :
    Continuous (fun ω : FiniteMeasure Z ↦ symmConnRefMeasure ψ ω) := by
  obtain ⟨B, hB⟩ := hψ_bdd; rw [continuous_iff_continuousAt]; intro ω
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  simp_rw [integral_symmConnRefMeasure_eq hψ_cont hB _ φ]
  exact ((FiniteMeasure.continuous_integral_boundedContinuousFunction
    (kernelBCF hψ_cont hB * φ)).comp continuous_prod_self).continuousAt.tendsto

end SymmetricReferenceMeasure

/-! ### 5. Symmetric variational formulas, Section 4 MGF–rate relation, and joint LSC -/

section SymmetricVariationalAndJointLSC

open BoundedContinuousFunction
open scoped BoundedContinuousFunction

/-- Bounded continuous functions on `Z × Z` invariant under coordinate swap. -/
abbrev BoundedSymmBCF (Z : Type*) [TopologicalSpace Z] : Type _ :=
  {f : (Z × Z) →ᵇ ℝ // ∀ p, f p.swap = f p}

/-- Exponential of a bounded continuous real function as a bounded continuous function. -/
def expBCF {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ Real.exp (f x),
    Real.continuous_exp.comp f.continuous⟩ (2 * Real.exp ‖f‖) fun x y ↦ by
    rw [Real.dist_eq]; change |Real.exp (f x) - Real.exp (f y)| ≤ 2 * Real.exp ‖f‖
    have hb : ∀ z, Real.exp (f z) ≤ Real.exp ‖f‖ := fun z ↦
      Real.exp_le_exp.2 ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm z))
    linarith [abs_sub (Real.exp (f x)) (Real.exp (f y)),
      abs_of_nonneg (Real.exp_pos (f x)).le, abs_of_nonneg (Real.exp_pos (f y)).le, hb x, hb y]

/-- Evaluation of `expBCF f` at a point `x`. -/
@[simp] theorem expBCF_apply {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) (x : α) :
    expBCF f x = Real.exp (f x) := rfl

/-- Bounded continuous function `x ↦ Real.exp (f x) - 1`. -/
def expSubOneBCF {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) : α →ᵇ ℝ :=
  expBCF f - BoundedContinuousFunction.const α 1

/-- Evaluation of `expSubOneBCF f` at a point `x`. -/
@[simp] theorem expSubOneBCF_apply {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) (x : α) :
    expSubOneBCF f x = Real.exp (f x) - 1 := rfl

/-- Integral of `φ` against the exponential tilt `(τ : Measure α).withDensity (ENNReal.ofReal ∘
Real.exp ∘ f)`. -/
theorem integral_withDensity_expBCF {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (τ : FiniteMeasure α) (f φ : α →ᵇ ℝ) :
    ∫ x, φ x ∂((τ : Measure α).withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) =
      ∫ x, (expBCF f * φ) x ∂(τ : Measure α) := by
  rw [integral_withDensity_eq_integral_toReal_smul f.continuous.measurable.exp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])

private def symmBCF {Z : Type*} [TopologicalSpace Z] (f : (Z × Z) →ᵇ ℝ) : BoundedSymmBCF Z :=
  ⟨(2⁻¹ : ℝ) • (f + f.compContinuous ⟨Prod.swap, continuous_swap⟩), fun p ↦ by
    simp only [smul_apply, add_apply, compContinuous_apply, ContinuousMap.coe_mk,
      Prod.swap_swap, smul_eq_mul]; ring⟩

private lemma integral_swap_of_symm {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (τ : FiniteMeasure (Z × Z)) (hτ : IsSymmetricFiniteMeasure τ) (φ : (Z × Z) →ᵇ ℝ) :
    ∫ p, φ p.swap ∂(τ : Measure (Z × Z)) = ∫ p, φ p ∂(τ : Measure (Z × Z)) := by
  have hmap := integral_map measurable_swap.aemeasurable φ.continuous.aestronglyMeasurable
    (μ := (τ : Measure (Z × Z)))
  rwa [(isSymmetricFiniteMeasure_iff τ).mp hτ, eq_comm] at hmap

private lemma klDiv_eq_iSup_symm_bcf {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (nuOmega pi : FiniteMeasure (Z × Z))
    (hnu : IsSymmetricFiniteMeasure nuOmega) (hpi : IsSymmetricFiniteMeasure pi) :
    klDiv (pi : Measure (Z × Z)) (nuOmega : Measure (Z × Z)) =
      ⨆ f : BoundedSymmBCF Z, ENNReal.ofReal (∫ p, f.1 p ∂(pi : Measure (Z × Z)) -
        ∫ p, (Real.exp (f.1 p) - 1) ∂(nuOmega : Measure (Z × Z))) := by
  rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one]
  refine le_antisymm (iSup_le fun f ↦ (ENNReal.ofReal_le_ofReal ?_).trans
    (le_iSup (fun g : BoundedSymmBCF Z ↦ ENNReal.ofReal (∫ p, g.1 p ∂(pi : Measure (Z × Z)) -
      ∫ p, (Real.exp (g.1 p) - 1) ∂(nuOmega : Measure (Z × Z)))) (symmBCF f)))
    (iSup_le fun f ↦ le_iSup (fun g : (Z × Z) →ᵇ ℝ ↦
      ENNReal.ofReal (∫ p, g p ∂(pi : Measure (Z × Z)) -
        ∫ p, (Real.exp (g p) - 1) ∂(nuOmega : Measure (Z × Z)))) f.1)
  have hpi_symm : ∫ p, (symmBCF f).1 p ∂(pi : Measure (Z × Z)) =
      ∫ p, f p ∂(pi : Measure (Z × Z)) := by
    have hadd := integral_add (f.integrable (pi : Measure (Z × Z)))
      ((f.compContinuous ⟨Prod.swap, continuous_swap⟩).integrable (pi : Measure (Z × Z)))
    change ∫ p, (2⁻¹ : ℝ) * (f p + (f.compContinuous ⟨Prod.swap, continuous_swap⟩) p)
      ∂(pi : Measure (Z × Z)) = _
    rw [integral_const_mul, hadd]
    change (2⁻¹ : ℝ) * (∫ p, f p ∂(pi : Measure (Z × Z)) +
      ∫ p, f p.swap ∂(pi : Measure (Z × Z))) = _
    rw [integral_swap_of_symm pi hpi f]; ring
  have hnu_le : ∫ p, (Real.exp ((symmBCF f).1 p) - 1) ∂(nuOmega : Measure (Z × Z)) ≤
      ∫ p, (Real.exp (f p) - 1) ∂(nuOmega : Measure (Z × Z)) := by
    have hint1 := (expSubOneBCF f).integrable (nuOmega : Measure (Z × Z))
    have hint2 := ((expSubOneBCF f).compContinuous ⟨Prod.swap, continuous_swap⟩).integrable
      (nuOmega : Measure (Z × Z))
    have havg : ∫ p, (2⁻¹ : ℝ) * (expSubOneBCF f p + expSubOneBCF f p.swap)
        ∂(nuOmega : Measure (Z × Z)) =
        ∫ p, (Real.exp (f p) - 1) ∂(nuOmega : Measure (Z × Z)) := by
      change ∫ p, (2⁻¹ : ℝ) * (expSubOneBCF f p +
        ((expSubOneBCF f).compContinuous ⟨Prod.swap, continuous_swap⟩) p)
        ∂(nuOmega : Measure (Z × Z)) = _
      rw [integral_const_mul, integral_add hint1 hint2]
      change (2⁻¹ : ℝ) * (∫ p, expSubOneBCF f p ∂(nuOmega : Measure (Z × Z)) +
        ∫ p, expSubOneBCF f p.swap ∂(nuOmega : Measure (Z × Z))) = _
      rw [integral_swap_of_symm nuOmega hnu (expSubOneBCF f)]
      simp only [expSubOneBCF_apply]; ring
    rw [← havg]
    refine integral_mono ((expSubOneBCF (symmBCF f).1).integrable _)
      ((hint1.add hint2).const_mul _) fun p ↦ ?_
    have hc := convexOn_exp.2 (mem_univ (f p)) (mem_univ (f p.swap))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul] at hc
    change Real.exp (2⁻¹ * (f p + f p.swap)) - 1 ≤
      2⁻¹ * ((Real.exp (f p) - 1) + (Real.exp (f p.swap) - 1))
    rw [show (2⁻¹ : ℝ) * (f p + f p.swap) = 2⁻¹ * f p + 2⁻¹ * f p.swap by ring]; linarith
  linarith

/-- Symmetric bounded-continuous variational formula for `conditionalRate` when both measures are
swap-symmetric. -/
theorem variational_symm_sup_eq_conditionalRate {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (nuOmega pi : FiniteMeasure (Z × Z))
    (hnu : IsSymmetricFiniteMeasure nuOmega) (hpi : IsSymmetricFiniteMeasure pi) :
    2⁻¹ * (⨆ f : BoundedSymmBCF Z,
      ENNReal.ofReal (∫ p, f.1 p ∂(pi : Measure (Z × Z)) -
        ∫ p, (Real.exp (f.1 p) - 1) ∂(nuOmega : Measure (Z × Z)))) =
      conditionalRate (nuOmega : Measure (Z × Z)) (pi : Measure (Z × Z)) := by
  rw [conditionalRate_def, klDiv_eq_iSup_symm_bcf nuOmega pi hnu hpi]

/-- Symmetric bounded-continuous variational representation of `conditionalSymmRate`. -/
theorem conditionalSymmRate_eq_variational_sup {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (nuOmega pi : FiniteMeasure (Z × Z))
    (hnu : IsSymmetricFiniteMeasure nuOmega) (hpi : IsSymmetricFiniteMeasure pi) :
    conditionalSymmRate nuOmega pi =
      2⁻¹ * (⨆ f : BoundedSymmBCF Z,
        ENNReal.ofReal (∫ p, f.1 p ∂(pi : Measure (Z × Z)) -
          ∫ p, (Real.exp (f.1 p) - 1) ∂(nuOmega : Measure (Z × Z)))) := by
  rw [conditionalSymmRate_of_symm hpi, variational_symm_sup_eq_conditionalRate nuOmega pi hnu hpi]

/-- Exact Fenchel–Legendre dual of the symmetric scaled cumulant generating functional
$g \mapsto \frac{1}{2} \int (e^{2g} - 1) \, d\nu_\omega = \Phi(2g)$
(`Section 4`, Equation `\label{4}`). -/
theorem conditionalSymmRate_eq_iSup_symm_half_exp_two_mul {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (nuOmega pi : FiniteMeasure (Z × Z))
    (hnu : IsSymmetricFiniteMeasure nuOmega) (hpi : IsSymmetricFiniteMeasure pi) :
    (⨆ f : BoundedSymmBCF Z,
      ENNReal.ofReal (∫ p, f.1 p ∂(pi : Measure (Z × Z)) -
        2⁻¹ * ∫ p, (Real.exp (2 * f.1 p) - 1) ∂(nuOmega : Measure (Z × Z)))) =
      conditionalSymmRate nuOmega pi := by
  rw [conditionalSymmRate_eq_variational_sup nuOmega pi hnu hpi, ENNReal.mul_iSup]
  have hmul : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine le_antisymm (iSup_le fun f ↦ (le_of_eq ?_).trans
    (le_iSup (fun g : BoundedSymmBCF Z ↦ (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal
      (∫ p, g.1 p ∂(pi : Measure (Z × Z)) -
        ∫ p, (Real.exp (g.1 p) - 1) ∂(nuOmega : Measure (Z × Z))))
      ⟨(2 : ℝ) • f.1, fun p ↦ by simp [smul_eq_mul, f.2 p]⟩))
    (iSup_le fun f ↦ (le_of_eq ?_).trans
      (le_iSup (fun g : BoundedSymmBCF Z ↦ ENNReal.ofReal (∫ p, g.1 p ∂(pi : Measure (Z × Z)) -
        2⁻¹ * ∫ p, (Real.exp (2 * g.1 p) - 1) ∂(nuOmega : Measure (Z × Z))))
        ⟨(2⁻¹ : ℝ) • f.1, fun p ↦ by simp [smul_eq_mul, f.2 p]⟩))
  · rw [hmul, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
    change _ = 2⁻¹ * ((∫ p, 2 * f.1 p ∂_) - ∫ p, (Real.exp (2 * f.1 p) - 1) ∂_)
    rw [integral_const_mul]; ring
  · rw [hmul, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
    change 2⁻¹ * ((∫ p, f.1 p ∂_) - ∫ p, (Real.exp (f.1 p) - 1) ∂_) =
      (∫ p, 2⁻¹ * f.1 p ∂_) - 2⁻¹ * ∫ p, (Real.exp (2 * (2⁻¹ * f.1 p)) - 1) ∂_
    simp_rw [show ∀ p : Z × Z, 2 * (2⁻¹ * f.1 p) = f.1 p from fun p ↦ by ring]
    rw [integral_const_mul]; ring

/-- Without the factor $2$ on $\Phi(g) = \frac{1}{2}\int(e^g - 1)\,d\nu_\omega$ (as written in
Equation `\label{4}`, `main.tex:671`), the functional
$\frac{1}{2} \sup_g \{\int g \, d\pi - \Phi(g)\}$ equals `conditionalRate (2⁻¹ • nuOmega) pi`. -/
theorem half_iSup_sub_half_exp_sub_one_eq_conditionalRate_half {α : Type*} [MeasurableSpace α]
    (nuOmega pi : FiniteMeasure (α × α)) :
    2⁻¹ * (⨆ (g : α × α → ℝ) (_ : Measurable g) (_ : ∃ C : ℝ, ∀ p, |g p| ≤ C),
      ENNReal.ofReal (∫ p, g p ∂(pi : Measure (α × α)) -
        2⁻¹ * ∫ p, (Real.exp (g p) - 1) ∂(nuOmega : Measure (α × α)))) =
      conditionalRate (((2⁻¹ : ℝ≥0) • nuOmega : FiniteMeasure (α × α)) : Measure (α × α))
        (pi : Measure (α × α)) := by
  simp_rw [fun g : α × α → ℝ ↦ show 2⁻¹ * ∫ p, (Real.exp (g p) - 1) ∂(nuOmega : Measure (α × α)) =
    ∫ p, (Real.exp (g p) - 1) ∂(((2⁻¹ : ℝ≥0) • nuOmega : FiniteMeasure (α × α)) :
      Measure (α × α)) by rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
        NNReal.smul_def, smul_eq_mul]; norm_num]
  exact variational_sup_eq_conditionalRate _ _

/-- Joint weak lower semicontinuity of `(ω, π) ↦ conditionalSymmRate (refConn ω) π` whenever
`refConn : FiniteMeasure Z → FiniteMeasure (Z × Z)` is continuous. -/
theorem lowerSemicontinuous_conditionalSymmRate_of_continuous {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {refConn : FiniteMeasure Z → FiniteMeasure (Z × Z)} (hcont : Continuous refConn) :
    LowerSemicontinuous (fun p : FiniteMeasure Z × FiniteMeasure (Z × Z) ↦
      conditionalSymmRate (refConn p.1) p.2) := by
  have hkl := (TauCeti.lowerSemicontinuous_klDiv_finiteMeasure (α := Z × Z)).comp
    (continuous_snd.prodMk (hcont.comp continuous_fst))
  rintro ⟨ω, pi₀⟩ y hy; dsimp only at hy ⊢; rw [gt_iff_lt] at hy
  by_cases hsymm : IsSymmetricFiniteMeasure pi₀
  · rw [conditionalSymmRate_of_symm hsymm, conditionalRate_def, lt_half_ennreal_iff] at hy
    filter_upwards [hkl (ω, pi₀) (2 * y) hy] with ⟨ω', pi'⟩ hp'
    by_cases hsymm' : IsSymmetricFiniteMeasure pi'
    · rwa [gt_iff_lt, conditionalSymmRate_of_symm hsymm', conditionalRate_def, lt_half_ennreal_iff]
    · rw [conditionalSymmRate_of_not_symm hsymm']
      exact lt_of_lt_of_le (lt_half_ennreal_iff.2 hy) le_top
  · have hopen : IsOpen {p : FiniteMeasure Z × FiniteMeasure (Z × Z) |
        IsSymmetricFiniteMeasure p.2}ᶜ :=
      ((isClosed_isSymmetricFiniteMeasure (α := Z)).preimage continuous_snd).isOpen_compl
    filter_upwards [hopen.mem_nhds hsymm] with ⟨ω', pi'⟩ hpi'
    rw [conditionalSymmRate_of_not_symm hpi']; exact lt_of_lt_of_le hy le_top

/-- Weak lower semicontinuity of `π ↦ conditionalSymmRate nuOmega π` for fixed `nuOmega`. -/
theorem lowerSemicontinuous_conditionalSymmRate {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (nuOmega : FiniteMeasure (Z × Z)) :
    LowerSemicontinuous (fun pi : FiniteMeasure (Z × Z) ↦ conditionalSymmRate nuOmega pi) :=
  (lowerSemicontinuous_conditionalSymmRate_of_continuous (Z := Z)
    (continuous_const : Continuous (fun _ : FiniteMeasure Z ↦ nuOmega))).comp
    ((continuous_const : Continuous (fun _ : FiniteMeasure (Z × Z) ↦ (0 : FiniteMeasure Z))).prodMk
      continuous_id)

/-- Joint weak lower semicontinuity of
`(ω, π) ↦ conditionalSymmRate (symmConnRefMeasure ψ ω) π` for continuous bounded nonnegative `ψ`.
-/
theorem lowerSemicontinuous_conditionalSymmRate_joint {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) :
    LowerSemicontinuous (fun p : FiniteMeasure Z × FiniteMeasure (Z × Z) ↦
      conditionalSymmRate (symmConnRefMeasure ψ p.1) p.2) :=
  lowerSemicontinuous_conditionalSymmRate_of_continuous
    (continuous_symmConnRefMeasure hψ_cont hψ_bdd)

/-- Goodness of the conditional symmetric rate function `π ↦ conditionalSymmRate nuOmega π` on a
Polish Borel space `Z`. -/
theorem isGoodRateFunction_conditionalSymmRate {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (nuOmega : FiniteMeasure (Z × Z)) :
    IsGoodRateFunction (conditionalSymmRate nuOmega) where
  lowerSemicontinuous := lowerSemicontinuous_conditionalSymmRate nuOmega
  isCompact_sublevel α hα := by
    refine ((isGoodRateFunction_klDiv_finiteMeasure nuOmega).isCompact_sublevel
      (2 * α) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hα)).of_isClosed_subset
      ((lowerSemicontinuous_conditionalSymmRate nuOmega).isClosed_preimage α) fun pi hpi ↦ ?_
    by_cases hsymm : IsSymmetricFiniteMeasure pi
    · rwa [mem_ofPred_eq, conditionalSymmRate_of_symm hsymm, conditionalRate_def,
        half_ennreal_le_iff] at hpi
    · rw [mem_ofPred_eq, conditionalSymmRate_of_not_symm hsymm] at hpi
      exact absurd (le_antisymm le_top hpi) hα

/-- Explicit Kullback–Leibler divergence formula for an exponential-tilted finite measure
`ν.withDensity (ENNReal.ofReal ∘ Real.exp ∘ f)` relative to `ν`. -/
theorem klDiv_withDensity_expBCF_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (ν : FiniteMeasure α) (f : α →ᵇ ℝ) :
    klDiv ((ν : Measure α).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))))
      (ν : Measure α) = ENNReal.ofReal (∫ x, f x ∂((ν : Measure α).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (f x)))) -
        ∫ x, (Real.exp (f x) - 1) ∂(ν : Measure α)) := by
  have hpt : ∀ x, klFun (Real.exp (f x)) = (expBCF f * f - expSubOneBCF f) x := fun x ↦ by
    simp [klFun_apply, Real.log_exp]; ring
  rw [klDiv_withDensity_ofReal_eq_lintegral ν f.continuous.measurable.exp
      (fun _ ↦ (Real.exp_pos _).le) ((expBCF f).integrable _),
    ← ofReal_integral_eq_lintegral_ofReal
      (((expBCF f * f - expSubOneBCF f).integrable (ν : Measure α)).congr
        (Filter.Eventually.of_forall fun x ↦ (hpt x).symm))
      (Filter.Eventually.of_forall fun _ ↦ klFun_nonneg (Real.exp_pos _).le)]
  congr 1; simp_rw [hpt]
  change ∫ x, ((expBCF f * f) x - expSubOneBCF f x) ∂(ν : Measure α) = _
  rw [integral_sub ((expBCF f * f).integrable _) ((expSubOneBCF f).integrable _),
    ← integral_withDensity_expBCF ν f f]; rfl

end SymmetricVariationalAndJointLSC

/-! ### 6. Symmetric dense approximation in weak topology and relative entropy -/

section SymmetricDenseApprox

open BoundedContinuousFunction
open scoped BoundedContinuousFunction

private def symmFiniteMeasure {Z : Type*} [MeasurableSpace Z]
    (τ : FiniteMeasure (Z × Z)) : FiniteMeasure (Z × Z) :=
  (2⁻¹ : ℝ≥0) • τ + (2⁻¹ : ℝ≥0) • τ.map Prod.swap

private lemma toMeasure_symmFiniteMeasure {Z : Type*} [MeasurableSpace Z]
    (τ : FiniteMeasure (Z × Z)) :
    (symmFiniteMeasure τ : Measure (Z × Z)) =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • (τ : Measure (Z × Z)) +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • (τ : Measure (Z × Z)).map Prod.swap := by
  rw [symmFiniteMeasure, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map]; rfl

/-- Symmetric exponential-tilt approximation in the weak topology and relative entropy for a
symmetric finite measure `pi` with finite `klDiv pi nuOmega`. -/
theorem exists_symm_boundedContinuous_exp_withDensity_klDiv_lt {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (nuOmega pi : FiniteMeasure (Z × Z))
    (hnu : IsSymmetricFiniteMeasure nuOmega) (hpi : IsSymmetricFiniteMeasure pi)
    (hkl : klDiv (pi : Measure (Z × Z)) (nuOmega : Measure (Z × Z)) ≠ ∞)
    {G : Set (FiniteMeasure (Z × Z))} (hG : IsOpen G) (hpiG : pi ∈ G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : BoundedSymmBCF Z,
      (⟨(nuOmega : Measure (Z × Z)).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (f.1 p))),
        isFiniteMeasure_withDensity_ofReal_exp nuOmega f.1⟩ : FiniteMeasure (Z × Z)) ∈ G ∧
      klDiv ((nuOmega : Measure (Z × Z)).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp (f.1 p)))) (nuOmega : Measure (Z × Z)) ≤
        klDiv (pi : Measure (Z × Z)) (nuOmega : Measure (Z × Z)) + ENNReal.ofReal δ := by
  have hsymm_cont : Continuous (symmFiniteMeasure (Z := Z)) :=
    (continuous_id.const_smul (2⁻¹ : ℝ≥0)).add
      ((FiniteMeasure.mapCLM continuous_swap).continuous.const_smul (2⁻¹ : ℝ≥0))
  have hsymm_pi : symmFiniteMeasure pi = pi := by
    apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq; intro S _
    rw [toMeasure_symmFiniteMeasure, add_apply, smul_apply, smul_apply,
      (isSymmetricFiniteMeasure_iff pi).mp hpi, smul_eq_mul, ← add_mul, ← ENNReal.coe_add,
      show (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 by ext; norm_num, ENNReal.coe_one, one_mul]
  obtain ⟨g, hgG, hg_kl⟩ := exists_boundedContinuous_exp_withDensity_klDiv_lt nuOmega pi hkl
    (hG.preimage hsymm_cont) (by simpa [hsymm_pi] using hpiG) hδ
  have hpos : ∀ p : Z × Z, 0 < 2⁻¹ * (Real.exp (g p) + Real.exp (g p.swap)) := fun _ ↦ by positivity
  let f_raw : Z × Z → ℝ := fun p ↦ Real.log (2⁻¹ * (Real.exp (g p) + Real.exp (g p.swap)))
  have hf_bdd : ∀ p : Z × Z, |f_raw p| ≤ ‖g‖ := fun p ↦ by
    have hb : ∀ q, -‖g‖ ≤ g q ∧ g q ≤ ‖g‖ := fun q ↦
      abs_le.1 (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm q)
    exact abs_le.2 ⟨(Real.log_exp (-‖g‖)) ▸ Real.log_le_log (Real.exp_pos _)
        (by linarith [Real.exp_le_exp.2 (hb p).1, Real.exp_le_exp.2 (hb p.swap).1]),
      (Real.log_le_log (hpos p)
        (by linarith [Real.exp_le_exp.2 (hb p).2, Real.exp_le_exp.2 (hb p.swap).2])).trans_eq
        (Real.log_exp _)⟩
  let f : BoundedSymmBCF Z := ⟨BoundedContinuousFunction.mkOfBound ⟨f_raw,
    (((Real.continuous_exp.comp g.continuous).add
      (Real.continuous_exp.comp (g.continuous.comp continuous_swap))).const_mul 2⁻¹).log
    fun p ↦ (hpos p).ne'⟩ (2 * ‖g‖) fun p q ↦ by
      rw [Real.dist_eq]; change |f_raw p - f_raw q| ≤ 2 * ‖g‖
      linarith [abs_sub (f_raw p) (f_raw q), hf_bdd p, hf_bdd q],
    fun p ↦ by simp [f_raw, add_comm]⟩
  let μ_g : FiniteMeasure (Z × Z) :=
    ⟨(nuOmega : Measure (Z × Z)).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (g p))),
      isFiniteMeasure_withDensity_ofReal_exp nuOmega g⟩
  let μ_f : FiniteMeasure (Z × Z) :=
    ⟨(nuOmega : Measure (Z × Z)).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (f.1 p))),
      isFiniteMeasure_withDensity_ofReal_exp nuOmega f.1⟩
  have hnu_swap := (isSymmetricFiniteMeasure_iff nuOmega).mp hnu
  have hexp_raw : ∀ p : Z × Z,
      Real.exp (f.1 p) = 2⁻¹ * Real.exp (g p) + 2⁻¹ * Real.exp (g p.swap) :=
    fun p ↦ by change Real.exp (f_raw p) = _; dsimp only [f_raw]; rw [Real.exp_log (hpos p)]; ring
  have hμ_eq : μ_f = symmFiniteMeasure μ_g := by
    apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq; intro S hS
    have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.coe_inv two_ne_zero]
      rfl
    have hm_g : Measurable (fun p : Z × Z ↦ ENNReal.ofReal (Real.exp (g p))) :=
      g.continuous.measurable.exp.ennreal_ofReal
    have hm_gs : Measurable (fun p : Z × Z ↦ ENNReal.ofReal (Real.exp (g p.swap))) :=
      (g.continuous.comp continuous_swap).measurable.exp.ennreal_ofReal
    have hswap : ((μ_g : Measure (Z × Z)).map Prod.swap) S =
        ((nuOmega : Measure (Z × Z)).withDensity
          (fun p ↦ ENNReal.ofReal (Real.exp (g p.swap)))) S := by
      change ((nuOmega : Measure (Z × Z)).withDensity _).map Prod.swap S = _
      rw [withDensity_map_swap hnu_swap hm_g]
    rw [toMeasure_symmFiniteMeasure, add_apply, smul_apply, smul_apply, hswap, smul_eq_mul,
      smul_eq_mul]
    change ((nuOmega : Measure (Z × Z)).withDensity _) S =
      _ * ((nuOmega : Measure (Z × Z)).withDensity _) S +
        _ * ((nuOmega : Measure (Z × Z)).withDensity _) S
    rw [withDensity_apply _ hS, withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul _ hm_g, ← lintegral_const_mul _ hm_gs,
      ← lintegral_add_left (hm_g.const_mul _)]
    exact lintegral_congr fun p ↦ by
      rw [hexp_raw p, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), hhalf]
  have hμ_f_G : μ_f ∈ G := by rw [hμ_eq]; exact hgG
  refine ⟨f, hμ_f_G, le_trans ?_ hg_kl⟩
  let φ : Z × Z → ℝ := fun p ↦ klFun (Real.exp (g p))
  have hm1 : Measurable (fun p : Z × Z ↦ ENNReal.ofReal (φ p)) :=
    (measurable_klFun.comp g.continuous.measurable.exp).ennreal_ofReal
  have hm2 : Measurable (fun p : Z × Z ↦ ENNReal.ofReal (φ p.swap)) :=
    (measurable_klFun.comp (g.continuous.comp continuous_swap).measurable.exp).ennreal_ofReal
  change klDiv ((nuOmega : Measure (Z × Z)).withDensity _) _ ≤
    klDiv ((nuOmega : Measure (Z × Z)).withDensity _) _
  rw [klDiv_withDensity_ofReal_eq_lintegral nuOmega f.1.continuous.measurable.exp
      (fun _ ↦ (Real.exp_pos _).le) ((expBCF f.1).integrable _),
    klDiv_withDensity_ofReal_eq_lintegral nuOmega g.continuous.measurable.exp
      (fun _ ↦ (Real.exp_pos _).le) ((expBCF g).integrable _)]
  have hkl_swap := lintegral_map hm1 measurable_swap (μ := (nuOmega : Measure (Z × Z)))
  rw [hnu_swap] at hkl_swap
  refine (lintegral_mono (g := fun p ↦ ENNReal.ofReal 2⁻¹ * ENNReal.ofReal (φ p) +
      ENNReal.ofReal 2⁻¹ * ENNReal.ofReal (φ p.swap)) fun p ↦ ?_).trans_eq ?_
  · have hconv := convexOn_klFun.2 (mem_Ici.2 (Real.exp_pos (g p)).le)
      (mem_Ici.2 (Real.exp_pos (g p.swap)).le)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul] at hconv; dsimp only [φ]; rw [hexp_raw p]
    exact (ENNReal.ofReal_le_ofReal hconv).trans_eq (by
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (klFun_nonneg (Real.exp_pos _).le))
        (mul_nonneg (by norm_num) (klFun_nonneg (Real.exp_pos _).le)),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)])
  · rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2,
      ← hkl_swap, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, ENNReal.ofReal_one, one_mul]

end SymmetricDenseApprox

/-! ### 7. Conditional exponential tail bounds and sequential exponential tightness -/

section ConditionalExponentialTightness

private lemma one_sub_add_mul_pos {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : 0 < y) :
    0 < 1 - t + t * y := by
  rcases eq_or_lt_of_le ht1 with rfl | ht; · linarith
  · nlinarith

private lemma integral_finset_sum_dirac' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (x : ι → α) {h : α → ℝ} (hh : Measurable h) :
    Integrable h (∑ i ∈ s, Measure.dirac (x i)) ∧
      ∫ a, h a ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, h (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h0 : Integrable h (Measure.dirac (x i)) :=
      integrable_dirac' hh.stronglyMeasurable (by simp)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure h0 ih.1,
      integral_dirac' h (x i) hh.stronglyMeasurable, ih.2]
    exact ⟨h0.add_measure ih.1, rfl⟩

private lemma integrable_condConnectivityLaw {Z : Type*} [MeasurableSpace Z]
    (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {F : FiniteMeasure (Z × Z) → ℝ} (hF : Measurable F) :
    Integrable F (condConnectivityLaw lam p k z) := by
  classical
  rw [condConnectivityLaw_def]
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha]
  exact ((integrable_dirac' hF.stronglyMeasurable (by simp)).smul_measure
    ENNReal.ofReal_ne_top).add_measure ih

private lemma measurable_integral_finiteMeasure' {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun nu : FiniteMeasure α ↦ ∫ x, g x ∂(nu : Measure α)) := by
  classical
  have hpos := ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg))
  have hneg := ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.neg))
  have heq : (fun μ : Measure α ↦ ∫ x, g x ∂μ) = fun μ ↦ if ∫⁻ x, ‖g x‖ₑ ∂μ < ∞ then
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂μ).toReal else 0 := by
    ext μ; split_ifs with hfin
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨hg.stronglyMeasurable.aestronglyMeasurable, hfin⟩
    · exact integral_undef fun hint ↦ hfin hint.2
  exact ((heq ▸ Measurable.ite (measurableSet_lt (Measure.measurable_lintegral hg.eNorm)
    measurable_const) (hpos.sub hneg) measurable_const) :
    Measurable (fun μ : Measure α ↦ ∫ x, g x ∂μ)).comp measurable_subtype_coe

private lemma markov_condConnectivityLaw_exp {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 ≤ lam) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {g : Z × Z → ℝ} (hg : Measurable g) (c thresh : ℝ) :
    condConnectivityLaw lam p k z
      {nu : FiniteMeasure (Z × Z) | thresh ≤ c * ∫ q, g q ∂(nu : Measure (Z × Z))} ≤
      ENNReal.ofReal (Real.exp (-lam * thresh)) *
        ENNReal.ofReal (∫ nu, Real.exp (lam * (c * ∫ q, g q ∂(nu : Measure (Z × Z))))
          ∂(condConnectivityLaw lam p k z)) := by
  have hm : Measurable (fun nu : FiniteMeasure (Z × Z) ↦
      lam * (c * ∫ q, g q ∂(nu : Measure (Z × Z)))) :=
    measurable_const.mul (measurable_const.mul (measurable_integral_finiteMeasure' hg))
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * thresh))
  have hsub : {nu : FiniteMeasure (Z × Z) | thresh ≤ c * ∫ q, g q ∂(nu : Measure (Z × Z))} ⊆
      {nu | a ≤ ENNReal.ofReal (Real.exp (lam * (c * ∫ q, g q ∂(nu : Measure (Z × Z)))))} :=
    fun _ hnu ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnu hlam))
  have hmgf := (ofReal_integral_eq_lintegral_ofReal
    (integrable_condConnectivityLaw lam p k z hm.exp)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  have hdc : ENNReal.ofReal (Real.exp (-lam * thresh)) * a = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  refine (measure_mono hsub).trans ?_
  calc condConnectivityLaw lam p k z _
      ≤ ENNReal.ofReal (Real.exp (-lam * thresh)) * (a * condConnectivityLaw lam p k z _) := by
        rw [← mul_assoc, hdc, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_meas_ge_le_lintegral₀ hm.exp.ennreal_ofReal.aemeasurable a).trans hmgf.le) bot_le

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma integral_exp_condConnectivityLaw_le_exp_sum {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {g : Z × Z → ℝ} (hg : Measurable g) :
    ∫ nu, Real.exp (lam * ∫ q, g q ∂(nu : Measure (Z × Z))) ∂(condConnectivityLaw lam p k z) ≤
      Real.exp (∑ e : {e : Fin k × Fin k // e.1 < e.2},
        clamp01 (p (z e.1.1) (z e.1.2)) *
          (Real.exp (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)) - 1)) := by
  rw [integral_exp_condConnectivityLaw hlam p k z hg, Real.exp_sum]
  refine finset_prod_le_prod_real Finset.univ (fun e _ ↦ (one_sub_add_mul_pos
    (clamp01_nonneg _) (clamp01_le_one _) (Real.exp_pos _)).le) fun e _ ↦ ?_
  rw [show 1 - clamp01 (p (z e.1.1) (z e.1.2)) + clamp01 (p (z e.1.1) (z e.1.2)) *
      Real.exp (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)) =
    clamp01 (p (z e.1.1) (z e.1.2)) *
      (Real.exp (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)) - 1) + 1 by ring]
  exact Real.add_one_le_exp _

private lemma measure_finset_sum_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma empiricalMarkFiniteMeasure_real_apply {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (z : ℕ → Z) {S : Set Z} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    (empiricalMarkFiniteMeasure lam k z : Measure Z).real S =
      lam⁻¹ * ((Finset.univ.filter (fun i : Fin k ↦ z i ∈ S)).card : ℝ) := by
  rw [Measure.real, empiricalMarkFiniteMeasure_toMeasure, smul_apply, smul_eq_mul,
    measure_finset_sum_apply', ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hlam.le),
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Measure.dirac (z i) S) k,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _), Finset.card_filter, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hS, indicator_apply, Pi.one_apply]; split_ifs <;> simp

private lemma empiricalMark_inv_mul_card {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (z : ℕ → Z) :
    lam⁻¹ * (k : ℝ) = ((empiricalMarkFiniteMeasure lam k z).mass : ℝ) := by
  have h1 := empiricalMarkFiniteMeasure_real_apply hlam k z MeasurableSet.univ
  have h2 : (Finset.univ.filter (fun i : Fin k ↦ z i ∈ (Set.univ : Set Z))).card = k := by
    simp [Finset.card_univ, Fintype.card_fin]
  rw [h2, Measure.real, ← (empiricalMarkFiniteMeasure lam k z).ennreal_mass, ENNReal.coe_toReal]
    at h1
  exact h1.symm

/-- Exponential tail bound for connectivity mass outside a product set $C \times C$ under
`condConnectivityLaw`, controlled by the empirical mark mass $\omega(Z)$ and tail $\omega(C^c)$. -/
theorem condConnectivityLaw_measureReal_compl_prod_gt_le {Z : Type*} [MeasurableSpace Z]
    {lam B_p B₀ δ t u : ℝ} (hlam : 0 < lam) (hBp : 0 ≤ B_p) (hB₀ : 0 ≤ B₀) (ht : 0 < t)
    {p : Z → Z → ℝ} (hp : ∀ x y, lam * clamp01 (p x y) ≤ B_p)
    {k : ℕ} {z : ℕ → Z} (hmass : ((empiricalMarkFiniteMeasure lam k z).mass : ℝ) ≤ B₀)
    {C : Set Z} (hC : MeasurableSet C)
    (htail : (empiricalMarkFiniteMeasure lam k z : Measure Z).real Cᶜ ≤ δ) :
    condConnectivityLaw lam p k z
      {nu : FiniteMeasure (Z × Z) | u < (nu : Measure (Z × Z)).real (C ×ˢ C)ᶜ} ≤
      ENNReal.ofReal (Real.exp (-lam * (t * u - 2 * B_p * B₀ * δ * (Real.exp (2 * t) - 1)))) := by
  classical
  have hCC : MeasurableSet (C ×ˢ C)ᶜ := (hC.prod hC).compl
  let g : Z × Z → ℝ := (C ×ˢ C)ᶜ.indicator (fun _ ↦ t)
  have hg : Measurable g := measurable_const.indicator hCC
  have hsub : {nu : FiniteMeasure (Z × Z) | u < (nu : Measure (Z × Z)).real (C ×ˢ C)ᶜ} ⊆
      {nu : FiniteMeasure (Z × Z) | t * u ≤ 1 * ∫ q, g q ∂(nu : Measure (Z × Z))} := fun nu hnu ↦ by
    rw [mem_ofPred_eq, one_mul, integral_indicator hCC, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hnu.le ht.le
  let indC : Z → ℝ := Cᶜ.indicator 1
  have hexp_pos : 0 ≤ Real.exp (2 * t) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hpt : ∀ x y : Z, clamp01 (p x y) * (Real.exp (g (x, y) + g (y, x)) - 1) ≤
      (B_p / lam) * (Real.exp (2 * t) - 1) * (indC x + indC y) := fun x y ↦ by
    have hgt : g (x, y) + g (y, x) ≤ 2 * t := by
      linarith [(indicator_le_self' (fun _ _ ↦ ht.le) (x, y) : g (x, y) ≤ t),
        (indicator_le_self' (fun _ _ ↦ ht.le) (y, x) : g (y, x) ≤ t)]
    have hgnn : 0 ≤ g (x, y) + g (y, x) :=
      add_nonneg (indicator_nonneg (fun _ _ ↦ ht.le) _) (indicator_nonneg (fun _ _ ↦ ht.le) _)
    have hstep : (1 : ℝ) ≤ indC x + indC y →
        clamp01 (p x y) * (Real.exp (g (x, y) + g (y, x)) - 1) ≤
          (B_p / lam) * (Real.exp (2 * t) - 1) * (indC x + indC y) := fun h1 ↦
      (mul_le_mul ((le_div_iff₀' hlam).2 (hp x y))
        ((sub_le_sub_right (Real.exp_le_exp.2 hgt) 1).trans (le_mul_of_one_le_right hexp_pos h1))
        (sub_nonneg.2 (Real.one_le_exp hgnn)) (div_nonneg hBp hlam.le)).trans_eq (by ring)
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp [g, indC, hx, hy]
    · exact hstep (by simp [indC, hx, hy])
    · exact hstep (by simp [indC, hx, hy])
    · exact hstep (by simp [indC, hx, hy])
  have hsum_ind : (∑ e : {e : Fin k × Fin k // e.1 < e.2}, (indC (z e.1.1) + indC (z e.1.2))) ≤
      2 * (k : ℝ) * ∑ i : Fin k, indC (z i) := by
    rw [← Finset.sum_image (f := fun q : Fin k × Fin k ↦ indC (z q.1) + indC (z q.2))
      (g := Subtype.val) (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦
      add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans_eq ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; simp only [indC, Pi.one_def]; ring
  have hsum_le : (∑ e : {e : Fin k × Fin k // e.1 < e.2},
      clamp01 (p (z e.1.1) (z e.1.2)) *
        (Real.exp (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)) - 1)) ≤
      lam * (2 * B_p * B₀ * δ * (Real.exp (2 * t) - 1)) := by
    have hind_eq : lam⁻¹ * ∑ i : Fin k, indC (z i) =
        (empiricalMarkFiniteMeasure lam k z : Measure Z).real Cᶜ := by
      rw [empiricalMarkFiniteMeasure_real_apply hlam k z hC.compl, Finset.card_filter, Nat.cast_sum]
      exact congrArg (lam⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by simp [indC, indicator_apply])
    refine ((Finset.sum_le_sum fun e _ ↦ hpt (z e.1.1) (z e.1.2)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left hsum_ind
      (mul_nonneg (div_nonneg hBp hlam.le) hexp_pos)).trans ?_)
    rw [show (B_p / lam) * (Real.exp (2 * t) - 1) * (2 * (k : ℝ) * ∑ i : Fin k, indC (z i)) =
        lam * (2 * B_p * (Real.exp (2 * t) - 1)) *
          ((lam⁻¹ * (k : ℝ)) * (lam⁻¹ * ∑ i : Fin k, indC (z i))) by field_simp [hlam.ne'],
      empiricalMark_inv_mul_card hlam k z, hind_eq]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hmass htail measureReal_nonneg hB₀) (by positivity)).trans_eq (by ring)
  refine ((measure_mono hsub).trans
    ((markov_condConnectivityLaw_exp hlam.le p k z hg 1 (t * u)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by
        simpa only [one_mul] using (integral_exp_condConnectivityLaw_le_exp_sum hlam p k z hg).trans
          (Real.exp_le_exp.2 hsum_le))) bot_le))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

/-- Exponential total-mass tail bound under `condConnectivityLaw`. -/
theorem condConnectivityLaw_mass_gt_le {Z : Type*} [MeasurableSpace Z]
    {lam B_p B₀ t u : ℝ} (hlam : 0 < lam) (hBp : 0 ≤ B_p) (hB₀ : 0 ≤ B₀) (ht : 0 < t)
    {p : Z → Z → ℝ} (hp : ∀ x y, lam * clamp01 (p x y) ≤ B_p)
    {k : ℕ} {z : ℕ → Z} (hmass : ((empiricalMarkFiniteMeasure lam k z).mass : ℝ) ≤ B₀) :
    condConnectivityLaw lam p k z {nu : FiniteMeasure (Z × Z) | u < (nu.mass : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-lam * (t * u - 2 * B_p * B₀ ^ 2 * (Real.exp (2 * t) - 1)))) := by
  have htail : (empiricalMarkFiniteMeasure lam k z : Measure Z).real (∅ : Set Z)ᶜ ≤ B₀ := by
    rw [compl_empty, Measure.real, ← (empiricalMarkFiniteMeasure lam k z).ennreal_mass,
      ENNReal.coe_toReal]; exact hmass
  exact ((measure_mono fun nu hnu ↦ by rwa [mem_ofPred_eq, empty_prod, compl_empty, Measure.real,
      ← nu.ennreal_mass, ENNReal.coe_toReal]).trans
    (condConnectivityLaw_measureReal_compl_prod_gt_le hlam hBp hB₀ ht hp hmass
      MeasurableSet.empty htail)).trans_eq (by ring_nf)

private lemma abs_sub_mul_clamp01_le {a L x : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (hL : 0 < L) :
    |a - L * clamp01 x| ≤ |a - L * x| := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [show clamp01 x = 0 by rw [clamp01_apply, min_eq_right (hx0.trans zero_le_one),
      max_eq_left hx0], mul_zero, sub_zero, abs_of_nonneg ha]
    linarith [le_abs_self (a - L * x), mul_nonpos_of_nonneg_of_nonpos hL.le hx0]
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [clamp01_of_mem_Icc hx0.le hx1]
  rw [show clamp01 x = 1 by rw [clamp01_apply, min_eq_left hx1.le, max_eq_right zero_le_one],
    mul_one, abs_of_nonpos (sub_nonpos.2 haL), neg_sub]
  linarith [neg_le_abs (a - L * x), lt_mul_of_one_lt_right hL hx1]

/-- Uniform convergence of `lam n * p n` to a bounded nonnegative kernel `ψ` implies uniform
convergence of `lam n * clamp01 (p n)` to `ψ`. -/
theorem tendstoUniformly_mul_clamp01 {Z : Type*}
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ} {B : ℝ} (hψ_bdd : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop) :
    TendstoUniformly (fun n (q : Z × Z) ↦ lam n * clamp01 (p n q.1 q.2))
      (Function.uncurry ψ) atTop := by
  rw [Metric.tendstoUniformly_iff] at hp_unif ⊢; intro ε hε
  filter_upwards [hp_unif ε hε, hlam.eventually_gt_atTop (max B 0 + 1)] with n hn hlam_gt q
  rw [Real.dist_eq]; change |ψ q.1 q.2 - lam n * clamp01 (p n q.1 q.2)| < ε
  exact (abs_sub_mul_clamp01_le (hψ_bdd q.1 q.2).1
    ((hψ_bdd q.1 q.2).2.trans ((le_max_left B 0).trans (by linarith)))
    (lt_trans (by positivity) hlam_gt)).trans_lt (hn q)

private lemma tsum_inv_two_pow_add_two :
    (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 2)) = (2 : ℝ≥0∞)⁻¹ := by
  have hhalf : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := ENNReal.sub_eq_of_eq_add
    (by finiteness) (by rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])
  rw [show (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (m + 2)) = fun m ↦ ((2 : ℝ≥0∞)⁻¹) ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ m
      from funext fun m ↦ by rw [pow_add, mul_comm], ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    hhalf, sq, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.2 two_ne_zero), mul_one]

private lemma ofReal_exp_neg_mul_le_two_pow {lam B_p B₀ δ t u L : ℝ} {m : ℕ} (hlam : 1 ≤ lam)
    (hdiff : L + (m : ℝ) * Real.log 2 ≤ t * u - 2 * B_p * B₀ * δ * (Real.exp (2 * t) - 1)) :
    ENNReal.ofReal (Real.exp (-lam * (t * u - 2 * B_p * B₀ * δ * (Real.exp (2 * t) - 1)))) ≤
      ENNReal.ofReal (Real.exp (-lam * L)) * ((2 : ℝ≥0∞)⁻¹) ^ m := by
  have hm0 : 0 ≤ (m : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by norm_num))
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left hdiff
    (by linarith)).trans (by nlinarith : -lam * (L + (m : ℝ) * Real.log 2) ≤
      -lam * L - (m : ℝ) * Real.log 2)))).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num),
    ← inv_pow, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Uniform conditional compact-complement tail bound for `condConnectivityLaw`: given uniform
edge-intensity bound `B_p ≥ 0`, empirical mark mass bound `B₀ ≥ 0`, and exponent `L : ℝ`, there
exists a sequence of thresholds `D m > 0` such that for any compact sets `C m ⊆ Z`, there is a
compact set `K ⊆ FiniteMeasure (Z × Z)` outside which `condConnectivityLaw lam p k z` has mass
at most `exp (-lam * L)` whenever `1 ≤ lam`, `lam * clamp01 (p x y) ≤ B_p`,
`ω.mass ≤ B₀`, and `ω (C m)ᶜ ≤ ENNReal.ofReal (D m)⁻¹`. -/
theorem exists_isCompact_condConnectivityLaw_compl_le {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {B_p B₀ : ℝ} (hBp : 0 ≤ B_p) (hB₀ : 0 ≤ B₀) (L : ℝ) :
    ∃ D : ℕ → ℝ, (∀ m, 0 < D m) ∧
      ∀ (C : ℕ → Set Z), (∀ m, IsCompact (C m)) →
        ∃ K : Set (FiniteMeasure (Z × Z)), IsCompact K ∧
          ∀ {lam : ℝ} {p : Z → Z → ℝ} {k : ℕ} {z : ℕ → Z},
            1 ≤ lam → (∀ x y, lam * clamp01 (p x y) ≤ B_p) →
            ((empiricalMarkFiniteMeasure lam k z).mass : ℝ) ≤ B₀ →
            (∀ m, (empiricalMarkFiniteMeasure lam k z : Measure Z) (C m)ᶜ ≤
              ENNReal.ofReal (D m)⁻¹) →
            condConnectivityLaw lam p k z Kᶜ ≤ ENNReal.ofReal (Real.exp (-lam * L)) := by
  let L' : ℝ := max L 0 + 1; have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let t : ℕ → ℝ := fun m ↦ (m + 1 : ℝ) * (L' + 1 + (m + 2 : ℝ) * Real.log 2)
  have ht_pos : ∀ m, 0 < t m := fun m ↦ mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (by dsimp [L']; positivity) (mul_nonneg (by positivity) hlog2))
  let D : ℕ → ℝ := fun m ↦ 2 * B_p * B₀ * (Real.exp (2 * t m) - 1) + 1
  have hD_pos : ∀ m, 0 < D m := fun m ↦ by
    have := sub_nonneg.2 (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * t m))
    dsimp [D]; positivity
  refine ⟨D, hD_pos, fun C hC_comp ↦ ?_⟩
  let B₁ : ℝ≥0 := Real.toNNReal (2 * B_p * B₀ ^ 2 * (Real.exp 2 - 1) + L' + Real.log 2)
  have hB₁_coe : (B₁ : ℝ) = 2 * B_p * B₀ ^ 2 * (Real.exp 2 - 1) + L' + Real.log 2 :=
    Real.coe_toNNReal _ (by
      have := sub_nonneg.2 (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)); dsimp [L']; positivity)
  have hinv_eq : ∀ m : ℕ, ((m + 1 : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((m + 1 : ℝ))⁻¹ := fun m ↦ by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  let S₀ : Set (FiniteMeasure (Z × Z)) :=
    {nu | nu.mass ≤ B₁ ∧ ∀ m : ℕ, (nu : Measure (Z × Z)) (C m ×ˢ C m)ᶜ ≤ ((m + 1 : ℝ≥0∞))⁻¹}
  have hS₀_tight : IsTightMeasureSet {(nu : Measure (Z × Z)) | nu ∈ S₀} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
    rcases eq_or_ne η ∞ with rfl | hη_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    obtain ⟨m, hm⟩ := exists_nat_gt η.toReal⁻¹
    refine ⟨C m ×ˢ C m, (hC_comp m).prod (hC_comp m), fun _ ⟨nu, hnu, hEq⟩ ↦ ?_⟩
    rw [← hEq]; refine (hnu.2 m).trans ?_; rw [← ENNReal.ofReal_toReal hη_top, hinv_eq m]
    exact ENNReal.ofReal_le_ofReal ((inv_le_comm₀ (by positivity)
      (ENNReal.toReal_pos hη.ne' hη_top)).2 (hm.le.trans (by linarith)))
  refine ⟨closure S₀,
    TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le hS₀_tight fun _ hnu ↦ hnu.1,
    fun {lam p k z} hlam1 hp hmass htail ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hsub_compl : (closure S₀)ᶜ ⊆ {nu : FiniteMeasure (Z × Z) | (B₁ : ℝ) < (nu.mass : ℝ)} ∪
      ⋃ m : ℕ, {nu : FiniteMeasure (Z × Z) |
        ((m + 1 : ℝ))⁻¹ < (nu : Measure (Z × Z)).real (C m ×ˢ C m)ᶜ} := by
    intro nu hnuK; have hnuS₀ : nu ∉ S₀ := fun h ↦ hnuK (subset_closure h)
    simp only [S₀, mem_ofPred_eq, not_and_or, not_forall, not_le] at hnuS₀
    exact hnuS₀.elim (fun h ↦ Or.inl (by exact_mod_cast h)) fun ⟨m, hm⟩ ↦ Or.inr (mem_iUnion.2
      ⟨m, (ENNReal.ofReal_lt_iff_lt_toReal (inv_nonneg.2 (by positivity))
        (measure_ne_top _ _)).1 (hinv_eq m ▸ hm)⟩)
  have h_univ : condConnectivityLaw lam p k z {nu | (B₁ : ℝ) < (nu.mass : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-lam * L')) * (2 : ℝ≥0∞)⁻¹ :=
    (condConnectivityLaw_mass_gt_le hlam_pos hBp hB₀ zero_lt_one hp hmass).trans (by
      rw [sq, ← mul_assoc (2 * B_p) B₀ B₀, ← pow_one (2 : ℝ≥0∞)⁻¹]
      exact ofReal_exp_neg_mul_le_two_pow (m := 1) (δ := B₀) (t := 1) (u := B₁) hlam1 (by
        rw [hB₁_coe, Nat.cast_one, one_mul, one_mul, mul_one]; nlinarith))
  have h_m : ∀ m : ℕ, condConnectivityLaw lam p k z
      {nu | ((m + 1 : ℝ))⁻¹ < (nu : Measure (Z × Z)).real (C m ×ˢ C m)ᶜ} ≤
      ENNReal.ofReal (Real.exp (-lam * L')) * ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) := fun m ↦ by
    have htail_m : (empiricalMarkFiniteMeasure lam k z : Measure Z).real (C m)ᶜ ≤ (D m)⁻¹ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail m)).trans
        (ENNReal.toReal_ofReal (inv_nonneg.2 (hD_pos m).le)).le
    refine (condConnectivityLaw_measureReal_compl_prod_gt_le hlam_pos hBp hB₀
      (ht_pos m) hp hmass (hC_comp m).isClosed.measurableSet htail_m).trans ?_
    have htm : t m * ((m + 1 : ℝ))⁻¹ = L' + 1 + (m + 2 : ℝ) * Real.log 2 := by
      dsimp [t]; field_simp [show (m + 1 : ℝ) ≠ 0 by positivity]
    have h2 := mul_le_mul_of_nonneg_left
      (show 2 * B_p * B₀ * (Real.exp (2 * t m) - 1) ≤ D m by dsimp [D]; linarith)
      (inv_nonneg.2 (hD_pos m).le)
    rw [inv_mul_cancel₀ (hD_pos m).ne'] at h2
    refine ofReal_exp_neg_mul_le_two_pow (m := m + 2) hlam1 ?_; push_cast; nlinarith
  refine ((measure_mono hsub_compl).trans ((measure_union_le _ _).trans
    (add_le_add_right (measure_iUnion_le _) _))).trans
    ((add_le_add h_univ (tsum_le_tsum h_m)).trans ?_)
  rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_add_two, ← mul_add, ← two_mul,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
    have : L ≤ L' := (le_max_left L 0).trans (by linarith); nlinarith))

/-- Compact-set specialization of `exists_isCompact_condConnectivityLaw_compl_le` for empirical
mark measures ranging inside a compact set `K_mark ⊆ FiniteMeasure Z`. -/
theorem exists_isCompact_condConnectivityLaw_compl_le_of_isCompact {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {B_p : ℝ} (hBp : 0 ≤ B_p) {K_mark : Set (FiniteMeasure Z)} (hK_mark : IsCompact K_mark)
    (L : ℝ) :
    ∃ K : Set (FiniteMeasure (Z × Z)), IsCompact K ∧
      ∀ {lam : ℝ} {p : Z → Z → ℝ} {k : ℕ} {z : ℕ → Z},
        1 ≤ lam → (∀ x y, lam * clamp01 (p x y) ≤ B_p) →
        empiricalMarkFiniteMeasure lam k z ∈ K_mark →
        condConnectivityLaw lam p k z Kᶜ ≤ ENNReal.ofReal (Real.exp (-lam * L)) := by
  obtain ⟨B_raw, hB_raw⟩ :=
    (hK_mark.image (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)).bddAbove
  obtain ⟨D, hD_pos, hcomp⟩ :=
    exists_isCompact_condConnectivityLaw_compl_le (Z := Z) hBp (le_max_right B_raw 0) L
  have hS_tight : IsTightMeasureSet {(μ : Measure Z) | μ ∈ K_mark} :=
    isTightMeasureSet_of_isCompact_closure_finiteMeasure
      (hK_mark.of_isClosed_subset isClosed_closure (closure_minimal subset_rfl hK_mark.isClosed))
  choose C hC_comp hC_meas using fun m : ℕ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hS_tight
      (ENNReal.ofReal (D m)⁻¹) (ENNReal.ofReal_pos.2 (inv_pos.2 (hD_pos m)))
  obtain ⟨K, hK_comp, hK_bound⟩ := hcomp C hC_comp
  exact ⟨K, hK_comp, fun hlam1 hp hmem ↦ hK_bound hlam1 hp
    ((hB_raw ⟨_, hmem, rfl⟩).trans (le_max_left _ _)) fun m ↦ hC_meas m _ ⟨_, hmem, rfl⟩⟩

/-- Sequential exponential tightness of `condConnectivityLaw (lam n) (p n) (k n) (z n)` on a
Polish Borel space `Z` under `lam n → ∞`, uniform critical scaling `lam n * p n → ψ`, and weak
convergence of empirical mark measures. -/
theorem isExponentiallyTight_condConnectivityLaw {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ} {B : ℝ} (hψ_bdd : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω)) :
    IsExponentiallyTight atTop (fun n ↦ Real.toNNReal (lam n)⁻¹)
      (fun n ↦ condConnectivityLaw (lam n) (p n) (k n) (z n)) := by
  have hlam_pos : ∀ᶠ n in atTop, 0 < lam n := hlam.eventually_gt_atTop 0
  let B_p : ℝ := max B 0 + 1
  have hBp_nn : 0 ≤ B_p := by have : 0 ≤ max B 0 := le_max_right B 0; dsimp [B_p]; positivity
  have hBp_ev : ∀ᶠ n in atTop, ∀ u v, lam n * clamp01 (p n u v) ≤ B_p := by
    filter_upwards [Metric.tendstoUniformly_iff.1
      (tendstoUniformly_mul_clamp01 hlam hψ_bdd hp_unif) 1 zero_lt_one] with n hn u v
    have h1 := hn (u, v); rw [Real.dist_eq] at h1; dsimp [B_p]
    linarith [(le_abs_self (lam n * clamp01 (p n u v) - ψ u v)).trans_lt
      (by rw [abs_sub_comm]; exact h1), (hψ_bdd u v).2.trans (le_max_left B 0)]
  rw [isExponentiallyTight_def]; intro M; set L : ℝ := (M : ℝ) + 1
  obtain ⟨K, hK_comp, hK_bound⟩ := exists_isCompact_condConnectivityLaw_compl_le_of_isCompact
    (Z := Z) hBp_nn hω.isCompact_insert_range L
  refine ⟨K, hK_comp, (limsup_mul_ennrealLog_le_of_eventually_le_exp (r := -L)
    (hlam_pos.mono fun _ hn ↦ Real.toNNReal_pos.2 (inv_pos.2 hn)) (by
      filter_upwards [hlam_pos, hlam.eventually_ge_atTop 1, hBp_ev] with n hn_pos hn_ge1 hn_Bp
      refine (hK_bound hn_ge1 hn_Bp (Set.mem_insert_of_mem _ ⟨n, rfl⟩)).trans_eq ?_
      congr 2; rw [Real.coe_toNNReal _ (inv_nonneg.2 hn_pos.le)]; field_simp [hn_pos.ne'])).trans_lt
    (by rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; dsimp [L]; linarith)⟩

end ConditionalExponentialTightness

end Papers.arxiv_2108_11820
