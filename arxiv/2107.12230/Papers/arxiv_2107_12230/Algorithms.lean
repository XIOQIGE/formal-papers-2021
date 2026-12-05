module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12230.Bethe

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card

/-!
# Generalized Belief Propagation, Bethe Diffusions, Algorithms A and B, and Graph Equivalence

Normalized and raw GBP fluxes, Jeffreys-divergence global diffusion faithfulness, multiplicative
message-passing updates, Algorithm A, Bethe diffusion fluxes, Algorithm B, and equivalence of
Algorithms A and B on simple-graph complexes for *Belief Propagation as Diffusion*
(`arXiv:2107.12230v1`, Olivier Peltre).

## Main declarations

- `Papers.arxiv_2107_12230.gbpFluxRaw`, `gbpFlux`, `bracket0_gibbsBelief_div1_gbpFlux`,
  `gbpFlux_isConsistent`, `gbpFlux_isFaithful`, `div1_gbpFlux_eq_zero_iff`,
  `gbpFlux_isDiffusionFaithful`, `div1_gbpFluxRaw_eq_zero_iff`, `zeta0_div1_apply`,
  `exp_neg_zeta0_eulerStep`, `algAStep`, `algAIter`, `algA`, `algAStep_eq_self_iff`: normalized
  GBP flux, Jeffreys-divergence faithfulness proof, multiplicative GBP equation, and Algorithm A.
- `Papers.arxiv_2107_12230.betheFlux`, `betheFluxBaseFixed`, `betheFlux_isFaithful`,
  `betheFlux_isDiffusionConsistent`, `betheFluxBaseFixed_isFaithful`,
  `betheFluxBaseFixed_isDiffusionConsistent`: Bethe diffusion fluxes and their faithfulness and
  diffusion-consistency properties (global `IsDiffusionFaithful` for Bethe fluxes is stated as an
  open conjecture in Section 4 of the paper).
- `Papers.arxiv_2107_12230.algBFluxRaw`, `algBFlux`, `algBStepRaw`, `algBIterRaw`, `algBRaw`,
  `algBStep`, `algBIter`, `algB`: literal unnormalized Algorithm B and its normalized counterpart.
- `Papers.arxiv_2107_12230.moebius1_eq_id_of_isSimpleGraphComplex_pos`,
  `betheFlux_eq_gbpFlux_of_isSimpleGraphComplex_pos`,
  `algBFlux_eq_gbpFlux_of_isSimpleGraphComplex_pos`, `algB_eq_algA_of_isSimpleGraphComplex`,
  `gibbsBelief_algBIterRaw_eq_algA`, `gibbsBelief_betheIter_eq_algA`: equivalence of Algorithms A
  and B on simple-graph complexes (even in the presence of `∅ ∈ K`).

## Source correspondence

- Section 4 (`main.tex`, lines 510–538, 549–571):
  - Normalized GBP flux & Jeffreys faithfulness (lines 510–517, 552–560): `gbpFluxRaw`, `gbpFlux`,
    `bracket0_gibbsBelief_div1_gbpFlux`, `gbpFlux_isConsistent`, `gbpFlux_isFaithful`,
    `div1_gbpFlux_eq_zero_iff`, `gbpFlux_isDiffusionFaithful`, `div1_gbpFluxRaw_eq_zero_iff`,
    `zeta0_div1_apply`, `exp_neg_zeta0_eulerStep`.
  - Bethe diffusion flux & open faithfulness conjecture (lines 519–538): `betheFlux`,
    `betheFluxBaseFixed`, `betheFlux_isFaithful`, `betheFlux_isDiffusionConsistent`,
    `betheFluxBaseFixed_isFaithful`, `betheFluxBaseFixed_isDiffusionConsistent`.
  - Graph equivalence (lines 568–571): `moebius1_eq_id_of_isSimpleGraphComplex_pos`,
    `betheFlux_eq_gbpFlux_of_isSimpleGraphComplex_pos`, `algB_eq_algA_of_isSimpleGraphComplex`,
    `gibbsBelief_algBIterRaw_eq_algA`, `gibbsBelief_betheIter_eq_algA`.
- Algorithms A & B (`algorithms.tex`, lines 42–86): `algAStep`,
  `algAIter`, `algA`, `algAStep_eq_self_iff`, `algBFluxRaw`, `algBStepRaw`, `algBIterRaw`,
  `algBRaw`, `algBFlux`, `algBStep`, `algBIter`, `algB`.

## Formalization Notes

See `README.md#formalization-notes` for counterexamples comparing unnormalized `gbpFluxRaw` vs
normalized `gbpFlux`, unnormalized `algBRaw` vs normalized `algB`, and $c_\alpha$-weighted
`algBFlux` vs degree-$1$ Möbius-inverted `betheFlux` / `betheFluxBaseFixed` on $\Lambda^2$.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. Generalized Belief Propagation (GBP) Flux and Algorithm A -/

section GBPAndAlgorithmA

variable {Ω : Type*}

/-- Raw (unnormalized) GBP flux $-\mathcal{D}(\zeta_0(u))$ before partition-function
normalization. Compare with normalized `gbpFlux`. -/
noncomputable def gbpFluxRaw [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Cochain1 K E :=
  -effGrad K E (zeta0 K E u)

/-- Evaluation of `gbpFluxRaw`. -/
@[simp, grind =]
lemma gbpFluxRaw_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) :
    gbpFluxRaw K E u p x = -effGrad K E (zeta0 K E u) p x := rfl

/-- Normalized GBP flux $\Phi(u) = -\mathcal{D}(\widetilde{\zeta_0(u)})$ evaluated on normalized
effective local Hamiltonians. -/
noncomputable def gbpFlux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Cochain1 K E :=
  -effGrad K E (normalizePotential K E (zeta0 K E u))

/-- Evaluation of `gbpFlux`. -/
@[simp, grind =]
lemma gbpFlux_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) :
    gbpFlux K E u p x = -effGrad K E (normalizePotential K E (zeta0 K E u)) p x := rfl

/-- Logarithmic belief-ratio evaluation of normalized `gbpFlux`. -/
lemma gbpFlux_eq_log_ratio [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) (p : Chain1 K)
    (x : Microstate E p.1.2.1) :
    gbpFlux K E u p x =
      Real.log (gibbsBelief K E u p.1.2 x /
        marginal p.2.subset (gibbsBelief K E u p.1.1) x) := by
  have hm : 0 < marginal p.2.subset (gibbsBelief K E u p.1.1) x :=
    marginal_pos p.2.subset (gibbsBelief_pos K E u p.1.1) x
  have hq : 0 < gibbsBelief K E u p.1.2 x := gibbsBelief_pos K E u p.1.2 x
  rw [gbpFlux_apply, effGrad_normalizePotential_eq_log_ratio]
  change -Real.log (marginal p.2.subset (gibbsBelief K E u p.1.1) x / gibbsBelief K E u p.1.2 x) = _
  rw [← Real.log_inv (marginal p.2.subset (gibbsBelief K E u p.1.1) x / gibbsBelief K E u p.1.2 x),
    inv_div]

private lemma log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) = 0 ↔ a = b := by
  constructor
  · intro h
    have hpos : 0 < a / b := div_pos ha hb
    rcases Real.log_eq_zero.mp h with h0 | h1 | hm1
    · linarith
    · exact (div_eq_one_iff_eq hb.ne').mp h1
    · linarith
  · rintro rfl
    rw [div_self hb.ne', Real.log_one]

private lemma jeffreys_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases le_total a b with hab | hba
  · have hsub : a - b ≤ 0 := sub_nonpos.mpr hab
    have hlog : Real.log (a / b) ≤ 0 := Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr hab)
    exact mul_nonneg_of_nonpos_of_nonpos hsub hlog
  · have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
    have hlog : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb).mpr hba)
    exact mul_nonneg hsub hlog

private lemma jeffreys_term_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (a / b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hsub | hlog
    · exact sub_eq_zero.mp hsub
    · exact (log_div_eq_zero_iff ha hb).mp hlog
  · rintro rfl
    simp

/-- Jeffreys-divergence duality identity:
$\langle q(u), \delta(\mathrm{gbpFlux}(u)) \rangle = \sum_{\alpha \supset \beta} \sum_{x_\beta}
(q_\beta(x_\beta) - \Sigma^{\beta\alpha} q_\alpha(x_\beta)) \ln \frac{q_\beta(x_\beta)}
{\Sigma^{\beta\alpha} q_\alpha(x_\beta)} \ge 0$. -/
theorem bracket0_gibbsBelief_div1_gbpFlux [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) :
    bracket0 K E (gibbsBelief K E u) (div1 K E (gbpFlux K E u)) =
      ∑ p : Chain1 K, ∑ x : Microstate E p.1.2.1,
        (gibbsBelief K E u p.1.2 x - marginal p.2.subset (gibbsBelief K E u p.1.1) x) *
          Real.log (gibbsBelief K E u p.1.2 x /
            marginal p.2.subset (gibbsBelief K E u p.1.1) x) := by
  classical
  rw [bracket0_div1_eq_bracket1_diff0, bracket1_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
  rw [localBracket_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [diff0_apply, Pi.sub_apply, gbpFlux_eq_log_ratio]

/-- Nonnegativity of the Jeffreys pairing $\langle q(u), \delta(\mathrm{gbpFlux}(u)) \rangle$. -/
lemma bracket0_gibbsBelief_div1_gbpFlux_nonneg [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) :
    0 ≤ bracket0 K E (gibbsBelief K E u) (div1 K E (gbpFlux K E u)) := by
  classical
  rw [bracket0_gibbsBelief_div1_gbpFlux]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
  exact Finset.sum_nonneg fun x _ ↦
    jeffreys_term_nonneg (gibbsBelief_pos K E u p.1.2 x)
      (marginal_pos p.2.subset (gibbsBelief_pos K E u p.1.1) x)

/-- Consistency of normalized `gbpFlux`: $q(u) \in \Gamma \implies \mathrm{gbpFlux}(u) = 0$. -/
theorem gbpFlux_isConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsConsistentFlux K E (gbpFlux K E) := by
  intro u hq
  have hd := ((effGrad_normalizePotential_eq_zero_iff K E (zeta0 K E u)).mpr hq)
  ext p x
  have hx : effGrad K E (normalizePotential K E (zeta0 K E u)) p x = 0 :=
    congrFun (congrFun hd p) x
  rw [gbpFlux_apply, hx, neg_zero]
  rfl

/-- Faithfulness of normalized `gbpFlux`: $\mathrm{gbpFlux}(u) = 0 \iff q(u) \in \Gamma$. -/
theorem gbpFlux_isFaithful [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsFaithfulFlux K E (gbpFlux K E) := by
  rw [isFaithfulFlux_iff]
  intro u
  constructor
  · intro hzero
    have hd : effGrad K E (normalizePotential K E (zeta0 K E u)) = 0 := by
      ext p x
      have hx := congrFun (congrFun hzero p) x
      rw [gbpFlux_apply] at hx
      simpa using neg_eq_zero.mp hx
    exact (effGrad_normalizePotential_eq_zero_iff K E (zeta0 K E u)).mp hd
  · exact gbpFlux_isConsistent K E u

/-- Stationary points of normalized GBP diffusion coincide with consistent beliefs:
$\delta(\mathrm{gbpFlux}(u)) = 0 \iff q(u) \in \Gamma$. -/
theorem div1_gbpFlux_eq_zero_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) :
    div1 K E (gbpFlux K E u) = 0 ↔ IsConsistentBelief K E (gibbsBelief K E u) := by
  classical
  constructor
  · intro hdiv
    have hpair : bracket0 K E (gibbsBelief K E u) (div1 K E (gbpFlux K E u)) = 0 := by
      rw [hdiv, bracket0_def]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      let _ : Fintype (Microstate E α.1) := Pi.instFintype
      simp [localBracket_def]
    rw [bracket0_gibbsBelief_div1_gbpFlux] at hpair
    have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by
      let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
      exact Finset.sum_nonneg fun x _ ↦
        jeffreys_term_nonneg (gibbsBelief_pos K E u p.1.2 x)
          (marginal_pos p.2.subset (gibbsBelief_pos K E u p.1.1) x)).mp hpair
    have hdiff : diff0 K E (gibbsBelief K E u) = 0 := by
      ext p x
      have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦
        jeffreys_term_nonneg (gibbsBelief_pos K E u p.1.2 y)
          (marginal_pos p.2.subset (gibbsBelief_pos K E u p.1.1) y))).mp
        (hp_zero p (Finset.mem_univ p)) x (Finset.mem_univ x)
      have heq := (jeffreys_term_eq_zero_iff (gibbsBelief_pos K E u p.1.2 x)
        (marginal_pos p.2.subset (gibbsBelief_pos K E u p.1.1) x)).mp hx_zero
      rw [diff0_apply, Pi.sub_apply, heq, sub_self]
      rfl
    exact (isConsistentBelief_iff_diff0_eq_zero K E).mpr ⟨gibbsBelief_isBelief K E u, hdiff⟩
  · intro hcons
    rw [(gbpFlux_isFaithful K E).1 u hcons, map_zero]

/-- Normalized GBP flux `gbpFlux` is globally diffusion-faithful (`IsDiffusionFaithful`). -/
theorem gbpFlux_isDiffusionFaithful [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsDiffusionFaithful K E (gbpFlux K E) :=
  div1_gbpFlux_eq_zero_iff K E

/-- Raw unnormalized GBP diffusion $\delta(\mathrm{gbpFluxRaw}(u)) = 0$ holds if and only if the
unnormalized Gibbs densities $r_\alpha = e^{-\zeta_0(u)_\alpha}$ lie in $\ker d_0$. -/
theorem div1_gbpFluxRaw_eq_zero_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) :
    div1 K E (gbpFluxRaw K E u) = 0 ↔
      diff0 K E (fun α x ↦ Real.exp (-zeta0 K E u α x)) = 0 := by
  classical
  let r : Potential0 K E := fun α x ↦ Real.exp (-zeta0 K E u α x)
  have hr_pos : ∀ α x, 0 < r α x := fun _ _ ↦ Real.exp_pos _
  have hflux : ∀ p x, gbpFluxRaw K E u p x =
      Real.log (r p.1.2 x / marginal p.2.subset (r p.1.1) x) := by
    intro p x
    have hm : 0 < marginal p.2.subset (r p.1.1) x := marginal_pos p.2.subset (hr_pos p.1.1) x
    rw [gbpFluxRaw_apply, effGrad_eq_log_ratio_exp]
    change -Real.log (marginal p.2.subset (r p.1.1) x / r p.1.2 x) = _
    rw [← Real.log_inv (marginal p.2.subset (r p.1.1) x / r p.1.2 x), inv_div]
  have hpair_eq : bracket0 K E r (div1 K E (gbpFluxRaw K E u)) =
      ∑ p : Chain1 K, ∑ x : Microstate E p.1.2.1,
        (r p.1.2 x - marginal p.2.subset (r p.1.1) x) *
          Real.log (r p.1.2 x / marginal p.2.subset (r p.1.1) x) := by
    rw [bracket0_div1_eq_bracket1_diff0, bracket1_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
    rw [localBracket_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [diff0_apply, Pi.sub_apply, hflux]
  constructor
  · intro hdiv
    have hpair : bracket0 K E r (div1 K E (gbpFluxRaw K E u)) = 0 := by
      rw [hdiv, bracket0_def]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      let _ : Fintype (Microstate E α.1) := Pi.instFintype
      simp [localBracket_def]
    rw [hpair_eq] at hpair
    have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by
      let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
      exact Finset.sum_nonneg fun x _ ↦
        jeffreys_term_nonneg (hr_pos p.1.2 x)
          (marginal_pos p.2.subset (hr_pos p.1.1) x)).mp hpair
    ext p x
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦
      jeffreys_term_nonneg (hr_pos p.1.2 y)
        (marginal_pos p.2.subset (hr_pos p.1.1) y))).mp
      (hp_zero p (Finset.mem_univ p)) x (Finset.mem_univ x)
    have heq := (jeffreys_term_eq_zero_iff (hr_pos p.1.2 x)
      (marginal_pos p.2.subset (hr_pos p.1.1) x)).mp hx_zero
    rw [diff0_apply, Pi.sub_apply]
    change r p.1.2 x - marginal p.2.subset (r p.1.1) x = 0
    rw [heq, sub_self]
  · intro hdiff
    have hraw0 : gbpFluxRaw K E u = 0 := by
      ext p x
      have hx := sub_eq_zero.mp (congrFun (congrFun hdiff p) x)
      change r p.1.2 x = marginal p.2.subset (r p.1.1) x at hx
      rw [hflux, hx, div_self (marginal_pos p.2.subset (hr_pos p.1.1) x).ne', Real.log_one]
      rfl
    rw [hraw0, map_zero]

/-- Multiplicative GBP message-product identity in additive log-coordinates:
$\zeta_0(\delta \varphi)_\alpha = \sum_{\gamma \subseteq \alpha}
\sum_{\tilde{\alpha} \supset \gamma,\, \tilde{\alpha} \not\subseteq \alpha}
j_{\alpha\gamma}(\varphi_{\tilde{\alpha}\gamma})$. -/
theorem zeta0_div1_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (α : K) (x : Microstate E α.1) :
    zeta0 K E (div1 K E φ) α x =
      ∑ γ : K, if hγα : γ.1 ⊆ α.1 then
        ∑ α' : {α' : K // γ.1 ⊂ α'.1},
          if ¬ α'.1.1 ⊆ α.1 then extend hγα (φ ⟨(α'.1, γ), α'.2⟩) x else 0
      else 0 := by
  classical
  rw [zeta0_apply, Finset.sum_apply]
  have hsplit :
      (∑ β : K, (if hβα : β.1 ⊆ α.1 then extend hβα (div1 K E φ β) else 0) x) =
      (∑ β : K, ∑ α' : {α' : K // β.1 ⊂ α'.1},
        if hβα : β.1 ⊆ α.1 then extend hβα (φ ⟨(α'.1, β), α'.2⟩) x else 0) -
      (∑ β : K, ∑ γ : {γ : K // γ.1 ⊂ β.1},
        if hβα : β.1 ⊆ α.1 then extend (γ.2.subset.trans hβα) (φ ⟨(β, γ.1), γ.2⟩) x else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβα : β.1 ⊆ α.1
    · rw [dite_eq_left hβα, extend_apply, div1_apply]
      congr 1
      · refine Finset.sum_congr rfl fun α' _ ↦ ?_
        rw [dite_eq_left hβα, extend_apply]
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [dite_eq_left hβα, extend_apply, extend_apply, restrict_comp]
    · rw [dite_eq_right hβα, Pi.zero_apply]
      have hz1 : (∑ α' : {α' : K // β.1 ⊂ α'.1},
          if h : β.1 ⊆ α.1 then extend h (φ ⟨(α'.1, β), α'.2⟩) x else 0) = 0 :=
        Finset.sum_eq_zero fun α' _ ↦ dite_eq_right hβα
      have hz2 : (∑ γ : {γ : K // γ.1 ⊂ β.1},
          if h : β.1 ⊆ α.1 then extend (γ.2.subset.trans h) (φ ⟨(β, γ.1), γ.2⟩) x else 0) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ dite_eq_right hβα
      rw [hz1, hz2, sub_self]
  let S_out := (β : K) × {γ : K // γ.1 ⊂ β.1}
  let S_in := (γ : K) × {α' : K // γ.1 ⊂ α'.1}
  let e : S_out ≃ S_in :=
    { toFun := fun ⟨β, γ⟩ ↦ ⟨γ.1, ⟨β, γ.2⟩⟩
      invFun := fun ⟨γ, α'⟩ ↦ ⟨α'.1, ⟨γ, α'.2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h2_eq :
      (∑ β : K, ∑ γ : {γ : K // γ.1 ⊂ β.1},
        if hβα : β.1 ⊆ α.1 then extend (γ.2.subset.trans hβα) (φ ⟨(β, γ.1), γ.2⟩) x else 0) =
      ∑ γ : K, ∑ α' : {α' : K // γ.1 ⊂ α'.1},
        if hγα : γ.1 ⊆ α.1 then
          if α'.1.1 ⊆ α.1 then extend hγα (φ ⟨(α'.1, γ), α'.2⟩) x else 0
        else 0 := by
    rw [← Fintype.sum_sigma (f := fun s : S_out ↦
      if h : s.1.1 ⊆ α.1 then extend (s.2.2.subset.trans h) (φ ⟨(s.1, s.2.1), s.2.2⟩) x else 0)]
    rw [Fintype.sum_equiv e _
      (fun s : S_in ↦ if hγα : s.1.1 ⊆ α.1 then
        if s.2.1.1 ⊆ α.1 then extend hγα (φ ⟨(s.2.1, s.1), s.2.2⟩) x else 0 else 0) ?_]
    · rw [Fintype.sum_sigma]
    · rintro ⟨β, ⟨γ, hγβ⟩⟩
      change (if hβα : β.1 ⊆ α.1 then
          extend (hγβ.subset.trans hβα) (φ ⟨(β, γ), hγβ⟩) x else 0) =
        if hγα : γ.1 ⊆ α.1 then
          if β.1 ⊆ α.1 then extend hγα (φ ⟨(β, γ), hγβ⟩) x else 0 else 0
      by_cases hβα : β.1 ⊆ α.1
      · have hγα : γ.1 ⊆ α.1 := hγβ.subset.trans hβα
        rw [dite_eq_left hβα, dite_eq_left hγα, ite_eq_left hβα]
      · by_cases hγα : γ.1 ⊆ α.1
        · rw [dite_eq_right hβα, dite_eq_left hγα, ite_eq_right hβα]
        · rw [dite_eq_right hβα, dite_eq_right hγα]
  rw [hsplit, h2_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγα : γ.1 ⊆ α.1
  · rw [dite_eq_left hγα, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    by_cases hα'α : α'.1.1 ⊆ α.1
    · simp [hγα, hα'α]
    · simp [hγα, hα'α]
  · rw [dite_eq_right hγα]
    refine sub_eq_zero.mpr (Eq.trans (Finset.sum_eq_zero fun α' _ ↦ dite_eq_right hγα)
      (Finset.sum_eq_zero fun α' _ ↦ dite_eq_right hγα).symm)

/-- Multiplicative Euler update identity for local Gibbs weights under time step $\varepsilon$:
$e^{-\zeta_0(u + \varepsilon \delta\varphi)_\alpha} = e^{-\zeta_0(u)_\alpha}
\prod_{\gamma \subseteq \alpha} \prod_{\tilde{\alpha} \supset \gamma,\,
\tilde{\alpha} \not\subseteq \alpha} \big(e^{-\varphi_{\tilde{\alpha}\gamma}}\big)^\varepsilon$.
-/
theorem exp_neg_zeta0_eulerStep [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (ε : ℝ) (φ : Cochain1 K E) (u : Potential0 K E) (α : K) (x : Microstate E α.1) :
    Real.exp (-zeta0 K E (u + ε • div1 K E φ) α x) =
      Real.exp (-zeta0 K E u α x) *
        ∏ γ : K, if hγα : γ.1 ⊆ α.1 then
          ∏ α' : {α' : K // γ.1 ⊂ α'.1},
            if ¬ α'.1.1 ⊆ α.1 then
              (Real.exp (-extend hγα (φ ⟨(α'.1, γ), α'.2⟩) x)) ^ ε
            else 1
        else 1 := by
  have hzeta : zeta0 K E (u + ε • div1 K E φ) α x =
      zeta0 K E u α x + ε * zeta0 K E (div1 K E φ) α x := by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hzeta, zeta0_div1_apply, neg_add, Real.exp_add]
  congr 1
  have hmul :
      -(ε * ∑ γ : K, if hγα : γ.1 ⊆ α.1 then
        ∑ α' : {α' : K // γ.1 ⊂ α'.1},
          if ¬ α'.1.1 ⊆ α.1 then extend hγα (φ ⟨(α'.1, γ), α'.2⟩) x else 0 else 0) =
      ∑ γ : K, if hγα : γ.1 ⊆ α.1 then
        ∑ α' : {α' : K // γ.1 ⊂ α'.1},
          if ¬ α'.1.1 ⊆ α.1 then (-extend hγα (φ ⟨(α'.1, γ), α'.2⟩) x) * ε else 0 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγα : γ.1 ⊆ α.1
    · rw [dite_eq_left hγα, dite_eq_left hγα, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      split_ifs <;> ring
    · rw [dite_eq_right hγα, dite_eq_right hγα, mul_zero, neg_zero]
  rw [hmul, Real.exp_sum]
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  by_cases hγα : γ.1 ⊆ α.1
  · rw [dite_eq_left hγα, dite_eq_left hγα, Real.exp_sum]
    refine Finset.prod_congr rfl fun α' _ ↦ ?_
    by_cases hnot : ¬ α'.1.1 ⊆ α.1
    · rw [ite_eq_left hnot, ite_eq_left hnot, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    · rw [ite_eq_right hnot, ite_eq_right hnot, Real.exp_zero]
  · rw [dite_eq_right hγα, dite_eq_right hγα, Real.exp_zero]

/-- Single step of Algorithm A (normalized GBP $\varepsilon$-diffusion). -/
noncomputable def algAStep [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : Potential0 K E :=
  eulerStep K E ε (gbpFlux K E) u

/-- Pointwise evaluation of `algAStep`. -/
@[simp, grind =]
lemma algAStep_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) :
    algAStep K E ε u = eulerStep K E ε (gbpFlux K E) u := rfl

/-- Iterated potentials produced by Algorithm A after `n` iterations. -/
noncomputable def algAIter [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : ℕ → Potential0 K E
  | 0 => u
  | n + 1 => algAStep K E ε (algAIter K E ε u n)

/-- Base step of `algAIter`. -/
@[simp, grind =]
lemma algAIter_zero [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) :
    algAIter K E ε u 0 = u := rfl

/-- Inductive step of `algAIter`. -/
@[simp, grind =]
lemma algAIter_succ [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    algAIter K E ε u (n + 1) = algAStep K E ε (algAIter K E ε u n) := rfl

/-- Local Gibbs beliefs output by Algorithm A after `n` iterations from initial potential `u`. -/
noncomputable def algA [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) : Potential0 K E :=
  gibbsBelief K E (algAIter K E ε u n)

/-- Definitional unfolding of `algA`. -/
lemma algA_def [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    algA K E ε u n = gibbsBelief K E (algAIter K E ε u n) := rfl

/-- Pointwise face evaluation of `algA`. -/
@[simp, grind =]
lemma algA_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) (α : K) :
    algA K E ε u n α = gibbsBelief K E (algAIter K E ε u n) α := rfl

/-- Every iterate of Algorithm A conserves total energy: $\zeta_\Omega(u^{(n)}) = \zeta_\Omega(u)$.
-/
@[simp]
lemma zetaOmega_algAIter [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    zetaOmega K E (algAIter K E ε u n) = zetaOmega K E u := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zetaOmega_eulerStep K E ε (gbpFlux K E) _).trans ih

/-- Every output of Algorithm A is a valid belief in $\Delta_0$. -/
lemma algA_isBelief [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    IsBelief K E (algA K E ε u n) :=
  gibbsBelief_isBelief K E (algAIter K E ε u n)

/-- Fixed points of Algorithm A (`ε ≠ 0`) are precisely potentials inducing consistent beliefs
$q(u) \in \Gamma$. -/
theorem algAStep_eq_self_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {ε : ℝ} (hε : ε ≠ 0) (u : Potential0 K E) :
    algAStep K E ε u = u ↔ IsConsistentBelief K E (gibbsBelief K E u) := by
  rw [algAStep_apply, eulerStep_def, add_eq_left, smul_eq_zero, or_iff_right hε,
    div1_gbpFlux_eq_zero_iff]

end GBPAndAlgorithmA

/-! ### 2. Bethe Diffusion Fluxes and Algorithm B -/

section BetheFluxAndAlgorithmB

variable {Ω : Type*}

/-- Bethe diffusion flux $\phi(u) = \mu_1(\mathrm{gbpFlux}(u))$ using componentwise degree-$1$
Möbius inversion on `Chain1 K`. -/
noncomputable def betheFlux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Cochain1 K E :=
  moebius1 K E (gbpFlux K E u)

/-- Pointwise evaluation of `betheFlux`. -/
@[simp, grind =]
lemma betheFlux_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) :
    betheFlux K E u = moebius1 K E (gbpFlux K E u) := rfl

/-- Consistency of `betheFlux`: $q(u) \in \Gamma \implies \mathrm{betheFlux}(u) = 0$. -/
theorem betheFlux_isConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsConsistentFlux K E (betheFlux K E) := fun u hq ↦ by
  rw [betheFlux_apply, gbpFlux_isConsistent K E u hq, map_zero]

/-- Faithfulness of `betheFlux`: $\mathrm{betheFlux}(u) = 0 \iff q(u) \in \Gamma$. -/
theorem betheFlux_isFaithful [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsFaithfulFlux K E (betheFlux K E) := by
  rw [isFaithfulFlux_iff]
  intro u
  rw [betheFlux_apply, moebius1_eq_zero_iff,
    (isFaithfulFlux_iff K E (gbpFlux K E)).mp (gbpFlux_isFaithful K E) u]

/-- Diffusion consistency of `betheFlux`: consistent beliefs yield stationary points
$\delta(\mathrm{betheFlux}(u)) = 0$. -/
theorem betheFlux_isDiffusionConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsDiffusionConsistent K E (betheFlux K E) :=
  (betheFlux_isConsistent K E).isDiffusionConsistent

/-- Base-fixed Bethe diffusion flux $\phi^{\mathrm{base}}(u) =
\mu_1^{\mathrm{base}}(\mathrm{gbpFlux}(u))$. -/
noncomputable def betheFluxBaseFixed [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Cochain1 K E :=
  moebius1BaseFixed K E (gbpFlux K E u)

/-- Pointwise evaluation of `betheFluxBaseFixed`. -/
@[simp, grind =]
lemma betheFluxBaseFixed_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) :
    betheFluxBaseFixed K E u = moebius1BaseFixed K E (gbpFlux K E u) := rfl

/-- Consistency of `betheFluxBaseFixed`. -/
theorem betheFluxBaseFixed_isConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsConsistentFlux K E (betheFluxBaseFixed K E) := fun u hq ↦ by
  rw [betheFluxBaseFixed_apply, gbpFlux_isConsistent K E u hq, map_zero]

/-- Faithfulness of `betheFluxBaseFixed`: $\phi^{\mathrm{base}}(u) = 0 \iff q(u) \in \Gamma$. -/
theorem betheFluxBaseFixed_isFaithful [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsFaithfulFlux K E (betheFluxBaseFixed K E) := by
  rw [isFaithfulFlux_iff]
  intro u
  rw [betheFluxBaseFixed_apply, moebius1BaseFixed_eq_zero_iff,
    (isFaithfulFlux_iff K E (gbpFlux K E)).mp (gbpFlux_isFaithful K E) u]

/-- Diffusion consistency of `betheFluxBaseFixed`. -/
theorem betheFluxBaseFixed_isDiffusionConsistent [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsDiffusionConsistent K E (betheFluxBaseFixed K E) :=
  (betheFluxBaseFixed_isConsistent K E).isDiffusionConsistent

/-- Raw Algorithm B flux $\phi^{\mathrm{raw}}_{\alpha\beta} = c_\alpha \cdot
\Phi^{\mathrm{raw}}_{\alpha\beta}$ scaling unnormalized `gbpFluxRaw` by Bethe numbers. -/
noncomputable def algBFluxRaw [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Cochain1 K E :=
  fun p ↦ (betheNumber K p.1.1 : ℝ) • gbpFluxRaw K E u p

/-- Pointwise evaluation of `algBFluxRaw`. -/
@[simp, grind =]
lemma algBFluxRaw_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) :
    algBFluxRaw K E u p x = (betheNumber K p.1.1 : ℝ) * gbpFluxRaw K E u p x := rfl

/-- Normalized Algorithm B flux $\phi^{\mathrm{algB}}_{\alpha\beta} = c_\alpha \cdot
\Phi_{\alpha\beta}$ scaling normalized `gbpFlux` by Bethe numbers. -/
noncomputable def algBFlux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) : Cochain1 K E :=
  fun p ↦ (betheNumber K p.1.1 : ℝ) • gbpFlux K E u p

/-- Pointwise evaluation of `algBFlux`. -/
@[simp, grind =]
lemma algBFlux_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) (p : Chain1 K) (x : Microstate E p.1.2.1) :
    algBFlux K E u p x = (betheNumber K p.1.1 : ℝ) * gbpFlux K E u p x := rfl

/-- Normalized `algBFlux` is consistent ($q(u) \in \Gamma \implies \mathrm{algBFlux}(u) = 0$).
-/
theorem algBFlux_isConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsConsistentFlux K E (algBFlux K E) := fun u hq ↦ by
  ext p x
  have h0 : gbpFlux K E u p x = 0 := congrFun (congrFun (gbpFlux_isConsistent K E u hq) p) x
  rw [algBFlux_apply, h0, mul_zero]
  rfl

/-- Normalized `algBFlux` is diffusion-consistent ($q(u) \in \Gamma \implies
\delta(\mathrm{algBFlux}(u)) = 0$). -/
theorem algBFlux_isDiffusionConsistent [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsDiffusionConsistent K E (algBFlux K E) :=
  (algBFlux_isConsistent K E).isDiffusionConsistent

/-- Single step of literal unnormalized Algorithm B. -/
noncomputable def algBStepRaw [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : Potential0 K E :=
  eulerStep K E ε (algBFluxRaw K E) u

/-- Pointwise evaluation of `algBStepRaw`. -/
@[simp, grind =]
lemma algBStepRaw_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) :
    algBStepRaw K E ε u = eulerStep K E ε (algBFluxRaw K E) u := rfl

/-- Iterated potentials of literal unnormalized Algorithm B after `n` steps. -/
noncomputable def algBIterRaw [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : ℕ → Potential0 K E
  | 0 => u
  | n + 1 => algBStepRaw K E ε (algBIterRaw K E ε u n)

/-- Base step of `algBIterRaw`. -/
@[simp, grind =] lemma algBIterRaw_zero [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : algBIterRaw K E ε u 0 = u := rfl

/-- Inductive step of `algBIterRaw`. -/
@[simp, grind =] lemma algBIterRaw_succ [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    algBIterRaw K E ε u (n + 1) = algBStepRaw K E ε (algBIterRaw K E ε u n) := rfl

/-- Unnormalized output densities $q_\alpha = e^{-\zeta_0(u^{(n)})_\alpha}$ of literal Algorithm B.
-/
noncomputable def algBRaw [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) : Potential0 K E :=
  fun α x ↦ Real.exp (-zeta0 K E (algBIterRaw K E ε u n) α x)

/-- Pointwise evaluation of `algBRaw`. -/
@[simp, grind =] lemma algBRaw_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) (α : K)
    (x : Microstate E α.1) :
    algBRaw K E ε u n α x = Real.exp (-zeta0 K E (algBIterRaw K E ε u n) α x) := rfl

/-- Unnormalized Algorithm B iterates preserve total energy $\zeta_\Omega$. -/
@[simp]
lemma zetaOmega_algBIterRaw [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    zetaOmega K E (algBIterRaw K E ε u n) = zetaOmega K E u := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zetaOmega_eulerStep K E ε (algBFluxRaw K E) _).trans ih

/-- Single step of normalized Algorithm B. -/
noncomputable def algBStep [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : Potential0 K E :=
  eulerStep K E ε (algBFlux K E) u

/-- Pointwise evaluation of `algBStep`. -/
@[simp, grind =]
lemma algBStep_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) :
    algBStep K E ε u = eulerStep K E ε (algBFlux K E) u := rfl

/-- Iterated potentials of normalized Algorithm B after `n` steps. -/
noncomputable def algBIter [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : ℕ → Potential0 K E
  | 0 => u
  | n + 1 => algBStep K E ε (algBIter K E ε u n)

/-- Base step of `algBIter`. -/
@[simp, grind =] lemma algBIter_zero [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) : algBIter K E ε u 0 = u := rfl

/-- Inductive step of `algBIter`. -/
@[simp, grind =] lemma algBIter_succ [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    algBIter K E ε u (n + 1) = algBStep K E ε (algBIter K E ε u n) := rfl

/-- Local Gibbs beliefs output by normalized Algorithm B after `n` steps. -/
noncomputable def algB [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) : Potential0 K E :=
  gibbsBelief K E (algBIter K E ε u n)

/-- Definitional unfolding of `algB`. -/
lemma algB_def [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    algB K E ε u n = gibbsBelief K E (algBIter K E ε u n) := rfl

/-- Normalized Algorithm B iterates preserve total energy $\zeta_\Omega$. -/
@[simp]
lemma zetaOmega_algBIter [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    zetaOmega K E (algBIter K E ε u n) = zetaOmega K E u := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zetaOmega_eulerStep K E ε (algBFlux K E) _).trans ih

/-- Every output of normalized Algorithm B is a valid belief in $\Delta_0$. -/
lemma algB_isBelief [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    IsBelief K E (algB K E ε u n) :=
  gibbsBelief_isBelief K E (algBIter K E ε u n)

end BetheFluxAndAlgorithmB

/-! ### 3. Equivalence of Algorithms A and B on Simple-Graph Complexes -/

section GraphEquivalence

variable {Ω : Type*}

/-- On a simple-graph complex with nonempty faces (`0 < α.card ≤ 2`), the componentwise order
on `Chain1 K` is discrete: `p' ≤ p → p' = p`. -/
lemma chain1_eq_of_le_of_isSimpleGraphComplex_pos {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) {p p' : Chain1 K}
    (h1 : p'.1.1.1 ⊆ p.1.1.1) (h2 : p'.1.2.1 ⊆ p.1.2.1) : p' = p := by
  have hcard' : p'.1.2.1.card < p'.1.1.1.card := Finset.card_lt_card p'.2
  have hcard : p.1.2.1.card < p.1.1.1.card := Finset.card_lt_card p.2
  have hp1_le : p.1.1.1.card ≤ 2 := hK p.1.1.1 p.1.1.2
  have hp2_pos : 0 < p'.1.2.1.card := hpos p'.1.2.1 p'.1.2.2
  have h1le : p'.1.1.1.card ≤ p.1.1.1.card := Finset.card_le_card h1
  have h2le : p'.1.2.1.card ≤ p.1.2.1.card := Finset.card_le_card h2
  have heq1 : p'.1.1 = p.1.1 :=
    Subtype.ext (Finset.eq_of_subset_of_card_le h1 (by omega))
  have heq2 : p'.1.2 = p.1.2 :=
    Subtype.ext (Finset.eq_of_subset_of_card_le h2 (by omega))
  exact Subtype.ext (Prod.ext heq1 heq2)

/-- On a simple-graph complex with nonempty faces, `zeta1` is the identity map. -/
lemma zeta1_eq_id_of_isSimpleGraphComplex_pos [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) (E : Ω → Type*) :
    zeta1 K E = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ funext fun p ↦ funext fun x ↦ ?_
  rw [zeta1_apply, Finset.sum_apply, LinearMap.id_apply, Finset.sum_eq_single p]
  · rw [dite_eq_left ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, extend_self]
  · intro p' _ hp'
    have hnot : ¬ (p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1) := fun hle ↦
      hp' (chain1_eq_of_le_of_isSimpleGraphComplex_pos hK hpos hle.1 hle.2)
    rw [dite_eq_right hnot, Pi.zero_apply]
  · simp

/-- On a simple-graph complex with nonempty faces, `moebius1` is the identity map. -/
theorem moebius1_eq_id_of_isSimpleGraphComplex_pos [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) (E : Ω → Type*) :
    moebius1 K E = LinearMap.id := by
  refine LinearMap.ext fun Φ ↦ ?_
  have hz : zeta1 K E Φ = Φ :=
    LinearMap.congr_fun (zeta1_eq_id_of_isSimpleGraphComplex_pos hK hpos E) Φ
  calc moebius1 K E Φ
      = moebius1 K E (zeta1 K E Φ) := by rw [hz]
    _ = Φ := moebius1_zeta1 K E Φ

/-- On a simple-graph complex with nonempty faces, `zeta1BaseFixed` is the identity map. -/
lemma zeta1BaseFixed_eq_id_of_isSimpleGraphComplex_pos [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) (E : Ω → Type*) :
    zeta1BaseFixed K E = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ funext fun p ↦ funext fun x ↦ ?_
  rw [zeta1BaseFixed_apply, Finset.sum_apply, LinearMap.id_apply,
    Finset.sum_eq_single ⟨p.1.1, p.2⟩]
  · rw [ite_eq_left Finset.Subset.rfl]
  · intro α' _ hne
    have hnot : ¬ α'.1.1 ⊆ p.1.1.1 := fun hsub ↦ by
      have heq : (⟨(α'.1, p.1.2), α'.2⟩ : Chain1 K) = p :=
        chain1_eq_of_le_of_isSimpleGraphComplex_pos hK hpos hsub Finset.Subset.rfl
      exact hne (Subtype.ext (congrArg (fun q : Chain1 K ↦ q.1.1) heq))
    rw [ite_eq_right hnot, Pi.zero_apply]
  · simp

/-- On a simple-graph complex with nonempty faces, `moebius1BaseFixed` is the identity map. -/
lemma moebius1BaseFixed_eq_id_of_isSimpleGraphComplex_pos [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) (E : Ω → Type*) :
    moebius1BaseFixed K E = LinearMap.id := by
  refine LinearMap.ext fun Φ ↦ ?_
  have hz : zeta1BaseFixed K E Φ = Φ :=
    LinearMap.congr_fun (zeta1BaseFixed_eq_id_of_isSimpleGraphComplex_pos hK hpos E) Φ
  calc moebius1BaseFixed K E Φ
      = moebius1BaseFixed K E (zeta1BaseFixed K E Φ) := by rw [hz]
    _ = Φ := moebius1BaseFixed_zeta1BaseFixed K E Φ

/-- On a simple-graph complex with nonempty faces, `betheFlux` coincides with `gbpFlux`. -/
theorem betheFlux_eq_gbpFlux_of_isSimpleGraphComplex_pos [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) :
    betheFlux K E u = gbpFlux K E u := by
  rw [betheFlux_apply, moebius1_eq_id_of_isSimpleGraphComplex_pos hK hpos E, LinearMap.id_apply]

/-- On a simple-graph complex with nonempty faces, `betheFluxBaseFixed` coincides with
`gbpFlux`. -/
theorem betheFluxBaseFixed_eq_gbpFlux_of_isSimpleGraphComplex_pos [DecidableEq Ω]
    {K : Finset (Finset Ω)} (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card)
    (E : Ω → Type*) [∀ i, Fintype (E i)] (u : Potential0 K E) :
    betheFluxBaseFixed K E u = gbpFlux K E u := by
  rw [betheFluxBaseFixed_apply, moebius1BaseFixed_eq_id_of_isSimpleGraphComplex_pos hK hpos E,
    LinearMap.id_apply]

private lemma betheNumber_eq_one_of_chain1_nonempty [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) {p : Chain1 K} (hne : p.1.2.1 ≠ ∅) :
    betheNumber K p.1.1 = 1 := by
  have hpos : 0 < p.1.2.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hlt : p.1.2.1.card < p.1.1.1.card := Finset.card_lt_card p.2
  have hle : p.1.1.1.card ≤ 2 := hK p.1.1.1 p.1.1.2
  exact betheNumber_graph_edge hK (by omega)

/-- On a simple-graph complex with nonempty faces, `algBFlux` coincides with `gbpFlux`. -/
theorem algBFlux_eq_gbpFlux_of_isSimpleGraphComplex_pos [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (hpos : ∀ α ∈ K, 0 < α.card) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (u : Potential0 K E) :
    algBFlux K E u = gbpFlux K E u := by
  ext p x
  have hne : p.1.2.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
    (Finset.card_pos.mp (hpos p.1.2.1 p.1.2.2))
  rw [algBFlux_apply, betheNumber_eq_one_of_chain1_nonempty hK hne, Int.cast_one, one_mul]

private lemma isConstant_on_empty {E : Ω → Type*} {α : Finset Ω} (hemp : α = ∅)
    (f : Observable E α) (x y : Microstate E α) : f x = f y := by
  congr 1; ext i; exact False.elim (Finset.notMem_empty i.1 (hemp ▸ i.2))

private lemma isConst_div1 [DecidableEq Ω] {K : Finset (Finset Ω)} {E : Ω → Type*}
    {φ : Cochain1 K E} (hφ : ∀ (p : Chain1 K) (x y : Microstate E p.1.2.1), φ p x = φ p y)
    (β : K) (x y : Microstate E β.1) : div1 K E φ β x = div1 K E φ β y := by
  simp only [div1_apply]
  congr 1
  · exact Finset.sum_congr rfl fun α _ ↦ hφ ⟨(α.1, β), α.2⟩ x y
  · exact Finset.sum_congr rfl fun γ _ ↦ by simp only [extend_apply]; exact hφ ⟨(β, γ.1), γ.2⟩ _ _

private lemma isConst_zeta0 [DecidableEq Ω] {K : Finset (Finset Ω)} {E : Ω → Type*}
    {w : Potential0 K E} (hw : ∀ (α : K) (x y : Microstate E α.1), w α x = w α y)
    (α : K) (x y : Microstate E α.1) : zeta0 K E w α x = zeta0 K E w α y := by
  simp only [zeta0_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  by_cases h : β.1 ⊆ α.1
  · simp only [dite_eq_left h, extend_apply]; exact hw β _ _
  · simp only [dite_eq_right h, Pi.zero_apply]

private lemma normalizePotential_add_const_family {K : Finset (Finset Ω)} {E : Ω → Type*}
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (U w : Potential0 K E)
    (hw : ∀ (α : K) (x y : Microstate E α.1), w α x = w α y) :
    normalizePotential K E (U + w) = normalizePotential K E U := by
  ext α x
  have _ : Nonempty (Microstate E α.1) := ⟨fun _ ↦ Classical.arbitrary _⟩
  let x₀ : Microstate E α.1 := Classical.arbitrary _
  have hwα : w α = fun _ ↦ w α x₀ := funext fun y ↦ hw α y x₀
  have hadd : (U + w) α = U α + fun _ ↦ w α x₀ := by rw [Pi.add_apply, hwα]
  rw [normalizePotential_apply, normalizePotential_apply, hadd, Pi.add_apply,
    localPartitionFn_add_const,
    Real.log_mul (Real.exp_pos _).ne' (localPartitionFn_pos α.1 (U α)).ne', Real.log_exp]
  ring

private lemma gibbsBelief_add_const_family [DecidableEq Ω] {K : Finset (Finset Ω)}
    {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u w : Potential0 K E)
    (hw : ∀ (α : K) (x y : Microstate E α.1), w α x = w α y) :
    gibbsBelief K E (u + w) = gibbsBelief K E u := by
  ext α x
  rw [← exp_neg_normalizePotential_zeta0, ← exp_neg_normalizePotential_zeta0, map_add,
    normalizePotential_add_const_family _ _ (isConst_zeta0 hw)]

private lemma gbpFlux_add_const_family [DecidableEq Ω] {K : Finset (Finset Ω)} {E : Ω → Type*}
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u w : Potential0 K E)
    (hw : ∀ (α : K) (x y : Microstate E α.1), w α x = w α y) :
    gbpFlux K E (u + w) = gbpFlux K E u := by
  ext p x
  rw [gbpFlux_apply, gbpFlux_apply, map_add,
    normalizePotential_add_const_family _ _ (isConst_zeta0 hw)]

private lemma gbpFluxRaw_sub_gbpFlux_const [DecidableEq Ω] {K : Finset (Finset Ω)} {E : Ω → Type*}
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (u : Potential0 K E) (p : Chain1 K)
    (x y : Microstate E p.1.2.1) :
    (gbpFluxRaw K E u - gbpFlux K E u) p x = (gbpFluxRaw K E u - gbpFlux K E u) p y := by
  simp only [Pi.sub_apply, gbpFluxRaw_apply, gbpFlux_apply]
  rw [effGrad_eq_effGrad_normalizePotential_add (x := x),
    effGrad_eq_effGrad_normalizePotential_add (x := y)]
  ring

private lemma gibbsBelief_eulerStep_iter_eq_algA [DecidableEq Ω] {K : Finset (Finset Ω)}
    {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {Φ : Potential0 K E → Cochain1 K E}
    (hΦ : ∀ u : Potential0 K E, ∀ (p : Chain1 K) (x y : Microstate E p.1.2.1),
      (Φ u - gbpFlux K E u) p x = (Φ u - gbpFlux K E u) p y)
    (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    gibbsBelief K E (Nat.iterate (eulerStep K E ε Φ) n u) = algA K E ε u n := by
  have hdiff : ∀ (α : K) (x y : Microstate E α.1),
      ((Nat.iterate (eulerStep K E ε Φ) n u) - algAIter K E ε u n) α x =
        ((Nat.iterate (eulerStep K E ε Φ) n u) - algAIter K E ε u n) α y := by
    induction n with
    | zero => intro α x y; rw [Function.iterate_zero_apply, algAIter_zero, sub_self]; rfl
    | succ n ih =>
      intro α x y
      rw [Function.iterate_succ_apply', algAIter_succ]
      let un := Nat.iterate (eulerStep K E ε Φ) n u
      let va := algAIter K E ε u n
      have hgbp : gbpFlux K E un = gbpFlux K E va := by
        have heq : un = va + (un - va) := by ext β z; simp
        rw [heq]; exact gbpFlux_add_const_family va (un - va) ih
      have hdiv : ∀ α' x' y',
          div1 K E (Φ un - gbpFlux K E va) α' x' = div1 K E (Φ un - gbpFlux K E va) α' y' :=
        isConst_div1 (by rw [← hgbp]; exact hΦ un)
      have hstep : eulerStep K E ε Φ un - algAStep K E ε va =
          (un - va) + ε • div1 K E (Φ un - gbpFlux K E va) := by
        ext β z
        simp only [Pi.sub_apply, eulerStep_apply, algAStep_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, map_sub]
        ring
      rw [hstep]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih α x y, hdiv α x y]
  have heq : Nat.iterate (eulerStep K E ε Φ) n u =
      algAIter K E ε u n + (Nat.iterate (eulerStep K E ε Φ) n u - algAIter K E ε u n) := by
    ext α x; simp
  rw [algA_def, heq]
  exact gibbsBelief_add_const_family _ _ hdiff

/-- On any simple-graph complex (even if `∅ ∈ K`), `moebius1 Φ - Φ` is constant on every
subface microstate space `Microstate E p.1.2.1`. -/
lemma moebius1_sub_const_of_isSimpleGraphComplex [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (E : Ω → Type*) (Φ : Cochain1 K E) (p : Chain1 K)
    (x y : Microstate E p.1.2.1) :
    (moebius1 K E Φ - Φ) p x = (moebius1 K E Φ - Φ) p y := by
  classical
  let term : Chain1 K → Microstate E p.1.2.1 → ℝ := fun p' z ↦
    (if h : p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1 then
      (IncidenceAlgebra.mu ℤ (chain1EquivChain K p') (chain1EquivChain K p) : ℝ) •
        extend h.2 (Φ p')
    else 0) z
  have hsub_eq : ∀ z, (moebius1 K E Φ - Φ) p z =
      ∑ p' ∈ (Finset.univ : Finset (Chain1 K)).erase p, term p' z := by
    intro z
    rw [Pi.sub_apply, Pi.sub_apply, moebius1_apply, Finset.sum_apply,
      ← Finset.add_sum_erase (Finset.univ : Finset (Chain1 K)) (fun p' ↦ term p' z)
        (Finset.mem_univ p)]
    have hp : term p z = Φ p z := by
      have hrefl : p.1.1.1 ⊆ p.1.1.1 ∧ p.1.2.1 ⊆ p.1.2.1 :=
        ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      simp only [term, dite_eq_left hrefl, IncidenceAlgebra.mu_self, Int.cast_one, one_smul,
        extend_self]
    change (term p z + ∑ p' ∈ Finset.univ.erase p, term p' z) - Φ p z = _
    rw [hp, add_sub_cancel_left]
  rw [hsub_eq x, hsub_eq y]
  refine Finset.sum_congr rfl fun p' hp' ↦ ?_
  have hne : p' ≠ p := (Finset.mem_erase.mp hp').1
  by_cases hle : p'.1.1.1 ⊆ p.1.1.1 ∧ p'.1.2.1 ⊆ p.1.2.1
  · have hemp : p'.1.2.1 = ∅ := by
      by_contra hne_emp
      have hpos' := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne_emp)
      have hcard' := Finset.card_lt_card p'.2; have hcard := Finset.card_lt_card p.2
      have hp1_le := hK p.1.1.1 p.1.1.2
      have h1le := Finset.card_le_card hle.1; have h2le := Finset.card_le_card hle.2
      exact hne (Subtype.ext (Prod.ext
        (Subtype.ext (Finset.eq_of_subset_of_card_le hle.1 (by omega)))
        (Subtype.ext (Finset.eq_of_subset_of_card_le hle.2 (by omega)))))
    simp only [term, dite_eq_left hle, Pi.smul_apply, smul_eq_mul, extend_apply]
    congr 1; exact isConstant_on_empty hemp (Φ p') _ _
  · simp only [term, dite_eq_right hle, Pi.zero_apply]

/-- On any simple-graph complex (even if `∅ ∈ K`), `algBFlux - gbpFlux` is constant on every
subface microstate space. -/
lemma algBFlux_sub_gbpFlux_const_of_isSimpleGraphComplex [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (E : Ω → Type*) [∀ i, Fintype (E i)] (u : Potential0 K E)
    (p : Chain1 K) (x y : Microstate E p.1.2.1) :
    (algBFlux K E u - gbpFlux K E u) p x = (algBFlux K E u - gbpFlux K E u) p y := by
  by_cases hemp : p.1.2.1 = ∅
  · exact isConstant_on_empty hemp _ x y
  · have hc := betheNumber_eq_one_of_chain1_nonempty hK hemp
    simp only [Pi.sub_apply, algBFlux_apply, hc, Int.cast_one, one_mul, sub_self]

/-- On any simple-graph complex (even if `∅ ∈ K`), `algBFluxRaw - gbpFlux` is constant on every
subface microstate space. -/
lemma algBFluxRaw_sub_gbpFlux_const_of_isSimpleGraphComplex [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (u : Potential0 K E) (p : Chain1 K) (x y : Microstate E p.1.2.1) :
    (algBFluxRaw K E u - gbpFlux K E u) p x = (algBFluxRaw K E u - gbpFlux K E u) p y := by
  by_cases hemp : p.1.2.1 = ∅
  · exact isConstant_on_empty hemp _ x y
  · have hc := betheNumber_eq_one_of_chain1_nonempty hK hemp
    simp only [Pi.sub_apply, algBFluxRaw_apply, hc, Int.cast_one, one_mul]
    exact gbpFluxRaw_sub_gbpFlux_const u p x y

/-- Equivalence of Algorithms A and B on any simple-graph complex (even when `∅ ∈ K`):
$\mathrm{algB}(K, \varepsilon, u, n) = \mathrm{algA}(K, \varepsilon, u, n)$ for all `n`. -/
theorem algB_eq_algA_of_isSimpleGraphComplex [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    algB K E ε u n = algA K E ε u n := by
  have hiter : ∀ m, algBIter K E ε u m = Nat.iterate (eulerStep K E ε (algBFlux K E)) m u :=
    fun m ↦ by induction m with
      | zero => rfl
      | succ m ih => rw [algBIter_succ, algBStep_apply, ih, Function.iterate_succ_apply']
  rw [algB_def, hiter n]
  exact gibbsBelief_eulerStep_iter_eq_algA
    (algBFlux_sub_gbpFlux_const_of_isSimpleGraphComplex hK E) ε u n

/-- On any simple-graph complex (even when `∅ ∈ K`), normalizing the iterates of literal
unnormalized Algorithm B recovers the exact same belief sequence as Algorithm A. -/
theorem gibbsBelief_algBIterRaw_eq_algA [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    gibbsBelief K E (algBIterRaw K E ε u n) = algA K E ε u n := by
  have hiter : ∀ m, algBIterRaw K E ε u m =
      Nat.iterate (eulerStep K E ε (algBFluxRaw K E)) m u := fun m ↦ by induction m with
    | zero => rfl
    | succ m ih => rw [algBIterRaw_succ, algBStepRaw_apply, ih, Function.iterate_succ_apply']
  rw [hiter n]
  exact gibbsBelief_eulerStep_iter_eq_algA
    (algBFluxRaw_sub_gbpFlux_const_of_isSimpleGraphComplex hK E) ε u n

/-- On any simple-graph complex (even when `∅ ∈ K`), discrete Euler iteration along full Bethe
flux `betheFlux` also generates the exact same belief sequence as Algorithm A. -/
theorem gibbsBelief_betheIter_eq_algA [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimpleGraphComplex K) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (ε : ℝ) (u : Potential0 K E) (n : ℕ) :
    gibbsBelief K E (Nat.iterate (eulerStep K E ε (betheFlux K E)) n u) = algA K E ε u n :=
  gibbsBelief_eulerStep_iter_eq_algA
    (fun v p x y ↦ moebius1_sub_const_of_isSimpleGraphComplex hK E (gbpFlux K E v) p x y) ε u n

end GraphEquivalence

end Papers.arxiv_2107_12230
