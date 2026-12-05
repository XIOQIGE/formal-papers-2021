module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Korotyaev, Natalia Saburova, "On
   continuous spectrum of magnetic Schr\"odinger operators on periodic discrete graphs",
   arXiv:2101.05571, https://arxiv.org/abs/2101.05571. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2101_05571.MagneticOperator
public import TauCeti.Analysis.Matrix.Spectrum

import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Trace Formulas and Flat-Spectrum Criteria on the Modified Fundamental Graph

This module constructs the modified fundamental graph $\widetilde{\mathcal{G}}_* =
(\mathcal{V}_*, \widetilde{\mathcal{A}}_*)$ obtained by adjoining a weighted self-loop
$\mathbf{e}_v$ at each vertex $v \in \mathcal{V}_*$, proves Lemma `LDeH` (`\er{mrmL+}`) and
Theorem `TFNL0` (`\er{FsTrD}`) expanding $\mathrm{Tr}(H_\alpha(k)^n)$ as a Fourier series
over closed cycles of length $n$ in $\widetilde{\mathcal{G}}_*$ with Euclidean support bound
$\|\gamma\| \le n \tau_+$, derives Newton's identities and Parseval's identity on $\mathbb{T}^d$,
and establishes Theorem `Tfbs` (`\lb{Tfbs}`) characterizing
$\sigma_{\mathrm{ac}}(H_\alpha) = \emptyset$.

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph.ModQuotEdge`, `ModCycle`: edges and closed cycles of
  length $n$ in $\widetilde{\mathcal{G}}_*$.
* `Papers.arxiv_2101_05571.PeriodicGraph.lemma_LDeH`: modified-graph entry formula for
  $H_\alpha(k)$ (`\er{mrmL+}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.fourierTraceCoeff`, `theorem_TFNL0`,
  `theorem_TFNL0_tsum`: Fourier trace coefficients $\widehat{h}_{\alpha, n, \gamma}$ and finite and
  `tsum` Fourier trace formulas (`\er{FsTrD}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.support_fourierTraceCoeff_subset`: Euclidean support
  bound $\|\gamma\| \le n \tau_+$ for $\widehat{h}_{\alpha, n, \gamma}$.
* `Papers.arxiv_2101_05571.PeriodicGraph.hermitian_charpoly_eq_of_trace_pow_eq`: Newton's
  identities recovering the characteristic polynomial from power traces (`\er{Det}`–`\er{coDe}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.theorem_Tfbs`,
  `integral_trace_pow_sq_eq`, `theorem_Tfbs_traceSq`: four-way equivalence and complex squared-trace
  Parseval criterion for purely flat spectrum (`\lb{Tfbs}`).

## Source correspondence

* `main.tex`, Subsection 2.4 (`\er{wtAs}`–`\er{ghe}`) and
  Subsection 2.5 (`\lb{Tfbs}`–`\er{Trsq}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05571

open scoped Papers.arxiv_2101_05571

universe u v

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-- Oriented edge set $\widetilde{\mathcal{A}}_* = \mathcal{A}_* \sqcup \mathcal{V}_*$ of the
modified fundamental graph $\widetilde{\mathcal{G}}_*$, obtained by adjoining a self-loop
$\mathbf{e}_v$ at each vertex $v \in \mathcal{V}_*$ (`\er{wtAs}`). -/
abbrev ModQuotEdge : Type (max u v) :=
  G.QuotE ⊕ G.QuotV

/-- Initial vertex map on the modified fundamental graph $\widetilde{\mathcal{G}}_*$. -/
@[expose] def modQuotSrc : G.ModQuotEdge → G.QuotV
  | Sum.inl e => G.quotSrc e
  | Sum.inr w => w

@[simp] theorem modQuotSrc_inl (e : G.QuotE) : G.modQuotSrc (Sum.inl e) = G.quotSrc e := rfl
@[simp] theorem modQuotSrc_inr (w : G.QuotV) : G.modQuotSrc (Sum.inr w) = w := rfl

/-- Terminal vertex map on the modified fundamental graph $\widetilde{\mathcal{G}}_*$. -/
@[expose] def modQuotTgt : G.ModQuotEdge → G.QuotV
  | Sum.inl e => G.quotTgt e
  | Sum.inr w => w

@[simp] theorem modQuotTgt_inl (e : G.QuotE) : G.modQuotTgt (Sum.inl e) = G.quotTgt e := rfl
@[simp] theorem modQuotTgt_inr (w : G.QuotV) : G.modQuotTgt (Sum.inr w) = w := rfl

/-- Edge index $\tau(\mathbf{e}) \in \mathbb{Z}^d$ on $\widetilde{\mathcal{A}}_*$, extending
$\tau$ by $\tau(\mathbf{e}_v) = 0$ on added self-loops (`\er{wtAs}`). -/
@[expose] noncomputable def modEdgeIndex : G.ModQuotEdge → (Fin d → ℤ)
  | Sum.inl e => G.quotEdgeIndex e
  | Sum.inr _ => 0

@[simp] theorem modEdgeIndex_inl (e : G.QuotE) :
    G.modEdgeIndex (Sum.inl e) = G.quotEdgeIndex e := rfl
@[simp] theorem modEdgeIndex_inr (w : G.QuotV) : G.modEdgeIndex (Sum.inr w) = 0 := rfl

/-- Magnetic potential $\alpha(\mathbf{e}) \in \mathbb{R}$ on $\widetilde{\mathcal{A}}_*$,
extending $\alpha$ by $\alpha(\mathbf{e}_v) = 0$ on added self-loops (`\er{wtAs}`). -/
@[expose] def modMagVal (α : MagneticPotential G) : G.ModQuotEdge → ℝ
  | Sum.inl e => α.quotVal e
  | Sum.inr _ => 0

@[simp] theorem modMagVal_inl (α : MagneticPotential G) (e : G.QuotE) :
    G.modMagVal α (Sum.inl e) = α.quotVal e := rfl
@[simp] theorem modMagVal_inr (α : MagneticPotential G) (w : G.QuotV) :
    G.modMagVal α (Sum.inr w) = 0 := rfl

@[simp] theorem modMagVal_smul (t : ℝ) (α : MagneticPotential G) (e : G.ModQuotEdge) :
    G.modMagVal (t • α) e = t * G.modMagVal α e := by
  cases e with
  | inl e₀ => exact MagneticPotential.smul_quotVal t α e₀
  | inr _ => simp

/-- Edge weight $\omega(\mathbf{e})$ on $\widetilde{\mathcal{A}}_*$: $-1$ on $\mathcal{A}_*$ and
$q_v = \kappa_v + Q(v)$ on the added loop $\mathbf{e}_v$ (`\er{webe}`). -/
@[expose] noncomputable def modEdgeWeight (Q : ElectricPotential G) : G.ModQuotEdge → ℝ
  | Sum.inl _ => -1
  | Sum.inr w => G.diagPotential Q w

@[simp] theorem modEdgeWeight_inl (Q : ElectricPotential G) (e : G.QuotE) :
    G.modEdgeWeight Q (Sum.inl e) = -1 := rfl
@[simp] theorem modEdgeWeight_inr (Q : ElectricPotential G) (w : G.QuotV) :
    G.modEdgeWeight Q (Sum.inr w) = G.diagPotential Q w := rfl

private def modEdgeBetweenEquiv (u w : G.QuotV) :
    {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w} ≃
      {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w} ⊕
        {v : G.QuotV // v = u ∧ v = w} where
  toFun
    | ⟨Sum.inl e, h⟩ => Sum.inl ⟨e, h⟩
    | ⟨Sum.inr v, h⟩ => Sum.inr ⟨v, h⟩
  invFun
    | Sum.inl ⟨e, h⟩ => ⟨Sum.inl e, h⟩
    | Sum.inr ⟨v, h⟩ => ⟨Sum.inr v, h⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

private theorem sum_modEdgeBetween_eq (Q : ElectricPotential G) (φ : G.ModQuotEdge → ℂ)
    (hφ : ∀ w, φ (Sum.inr w) = 1) (u w : G.QuotV) :
    (∑ e : {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w},
        (G.modEdgeWeight Q e.1 : ℂ) * φ e.1) =
      (if u = w then (G.diagPotential Q u : ℂ) else 0) -
        ∑ e : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w}, φ (Sum.inl e.1) := by
  let f : {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w} → ℂ :=
    fun e => (G.modEdgeWeight Q e.1 : ℂ) * φ e.1
  let g : {e' : G.QuotE // G.quotSrc e' = u ∧ G.quotTgt e' = w} ⊕
      {v : G.QuotV // v = u ∧ v = w} → ℂ
    | Sum.inl e => (G.modEdgeWeight Q (Sum.inl e.1) : ℂ) * φ (Sum.inl e.1)
    | Sum.inr v => (G.modEdgeWeight Q (Sum.inr v.1) : ℂ) * φ (Sum.inr v.1)
  change ∑ e, f e = _
  rw [Fintype.sum_equiv (modEdgeBetweenEquiv G u w) f g (fun x => by
    rcases x with ⟨e | v, _⟩ <;> rfl), Fintype.sum_sum_type, add_comm]
  by_cases huw : u = w
  · subst huw
    have huniv : (Finset.univ : Finset {v : G.QuotV // v = u ∧ v = u}) = {⟨u, ⟨rfl, rfl⟩⟩} := by
      ext ⟨v, hv⟩; simp [hv.1]
    rw [huniv, Finset.sum_singleton, sub_eq_add_neg]
    simp [g, hφ, Finset.sum_neg_distrib]
  · have : IsEmpty {v : G.QuotV // v = u ∧ v = w} :=
      ⟨fun ⟨_, hv1, hv2⟩ => huw (hv1.symm.trans hv2)⟩
    rw [Finset.sum_of_isEmpty, zero_add, ite_eq_right_iff.mpr (fun h => absurd h huw), zero_sub]
    simp [g, Finset.sum_neg_distrib]

/-- Modified-graph entry formula for the conjugate fiber matrix $H_\alpha(k)$ (`\er{mrmL+}`). -/
theorem lemma_LDeH (α : MagneticPotential G) (Q : ElectricPotential G) (k : Torus d)
    (u w : G.QuotV) :
    (G.conjFiberMatrix α Q k) u w =
      ∑ e : {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w},
        (G.modEdgeWeight Q e.1 : ℂ) * Complex.exp (-Complex.I * (G.modMagVal α e.1 : ℂ)) *
          torusChar (G.modEdgeIndex e.1) k := by
  have h := G.sum_modEdgeBetween_eq Q
    (fun e => Complex.exp (-Complex.I * (G.modMagVal α e : ℂ)) * torusChar (G.modEdgeIndex e) k)
    (fun w => by simp) u w
  simp only [modMagVal_inl, modEdgeIndex_inl] at h
  rw [G.conjFiberMatrix_apply, ← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Modified-graph entry formula for the fiber matrix $H_\alpha(k)$ (`\er{fado}`, `\er{mrmL+}`). -/
theorem fiberMatrix_eq_sum_modQuotEdge (α : MagneticPotential G) (Q : ElectricPotential G)
    (k : Torus d) (u w : G.QuotV) :
    (G.fiberMatrix α Q k) u w =
      ∑ e : {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w},
        (G.modEdgeWeight Q e.1 : ℂ) * Complex.exp (Complex.I * (G.modMagVal α e.1 : ℂ)) *
          torusChar (-G.modEdgeIndex e.1) k := by
  have h := G.sum_modEdgeBetween_eq Q
    (fun e => Complex.exp (Complex.I * (G.modMagVal α e : ℂ)) * torusChar (-G.modEdgeIndex e) k)
    (fun w => by simp) u w
  simp only [modMagVal_inl, modEdgeIndex_inl] at h
  rw [G.fiberMatrix_apply, ← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- A closed walk $\mathbf{c} = (\mathbf{e}_1, \ldots, \mathbf{e}_n)$ of length $n$ in the
modified fundamental graph $\widetilde{\mathcal{G}}_*$ (`\er{depa}`, `\er{cNnm}`). -/
@[ext]
structure ModCycle (n : ℕ) where
  /-- Base vertex $v_0 \in \mathcal{V}_*$ of the closed walk. -/
  start : G.QuotV
  /-- Sequence of $n$ oriented edges $(\mathbf{e}_1, \ldots, \mathbf{e}_n)$ in
  $\widetilde{\mathcal{A}}_*$. -/
  edges : Fin n → G.ModQuotEdge
  /-- When $n > 0$, the first edge starts at `start`. -/
  src_zero : ∀ h : 0 < n, G.modQuotSrc (edges ⟨0, h⟩) = start
  /-- Consecutive edges satisfy $\mathrm{tgt}(\mathbf{e}_i) = \mathrm{src}(\mathbf{e}_{i+1})$. -/
  tgt_src : ∀ (i : ℕ) (hi : i + 1 < n),
    G.modQuotTgt (edges ⟨i, Nat.lt_of_succ_lt hi⟩) = G.modQuotSrc (edges ⟨i + 1, hi⟩)
  /-- When $n > 0$, the last edge terminates at `start`. -/
  tgt_last : ∀ h : 0 < n, G.modQuotTgt (edges ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩) = start

noncomputable instance instDecidableEqModCycle (n : ℕ) : DecidableEq (G.ModCycle n) :=
  Classical.decEq _

noncomputable instance instFintypeModCycle (n : ℕ) : Fintype (G.ModCycle n) :=
  Fintype.ofInjective (fun c : G.ModCycle n => (c.start, c.edges)) fun _ _ h => by
    rcases Prod.mk.inj h with ⟨hstart, hedges⟩
    exact ModCycle.ext hstart hedges

/-- Cycle weight $\omega(\mathbf{c}) = \prod_{s=1}^n \omega(\mathbf{e}_s)$ (`\er{Wcy}`). -/
noncomputable def modCycleWeight (Q : ElectricPotential G) {n : ℕ} (c : G.ModCycle n) : ℝ :=
  ∏ i : Fin n, G.modEdgeWeight Q (c.edges i)

/-- Cycle index $\tau(\mathbf{c}) = \sum_{s=1}^n \tau(\mathbf{e}_s) \in \mathbb{Z}^d$
(`\er{cyin}`). -/
noncomputable def modCycleIndex {n : ℕ} (c : G.ModCycle n) : Fin d → ℤ :=
  ∑ i : Fin n, G.modEdgeIndex (c.edges i)

/-- Magnetic flux $\alpha(\mathbf{c}) = \sum_{s=1}^n \alpha(\mathbf{e}_s) \in \mathbb{R}$
through a closed cycle $\mathbf{c}$ (`\er{cyin1}`). -/
def modCycleFlux (α : MagneticPotential G) {n : ℕ} (c : G.ModCycle n) : ℝ :=
  ∑ i : Fin n, G.modMagVal α (c.edges i)

@[simp] theorem modCycleFlux_smul (t : ℝ) (α : MagneticPotential G) {n : ℕ} (c : G.ModCycle n) :
    G.modCycleFlux (t • α) c = t * G.modCycleFlux α c := by
  simp only [modCycleFlux, modMagVal_smul, Finset.mul_sum]

/-- Set $\widetilde{\mathcal{C}}_{n, \gamma}$ of closed cycles of length $n$ in
$\widetilde{\mathcal{G}}_*$ with total cycle index $\tau(\mathbf{c}) = \gamma$ (`\er{cNnm}`). -/
abbrev ModCycleWithIndex (n : ℕ) (γ : Fin d → ℤ) : Type (max u v) :=
  {c : G.ModCycle n // G.modCycleIndex c = γ}

/-- Fourier trace coefficient $\widehat{h}_{\alpha, n, \gamma} = \sum_{\mathbf{c} \in
\widetilde{\mathcal{C}}_{n, \gamma}} \omega(\mathbf{c}) e^{-i\alpha(\mathbf{c})}$ (`\er{FsTrD}`,
`\er{ghe}`). -/
noncomputable def fourierTraceCoeff (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (γ : Fin d → ℤ) : ℂ :=
  ∑ c : G.ModCycleWithIndex n γ,
    (G.modCycleWeight Q c.1 : ℂ) * Complex.exp (-Complex.I * (G.modCycleFlux α c.1 : ℂ))

/-- Coupling-constant dependence of the Fourier trace coefficients: scaling $\alpha$ to $t\alpha$
($t \in \mathbb{R}$) scales every cycle flux $\alpha(\mathbf{c})$ by $t$. -/
theorem fourierTraceCoeff_smul (t : ℝ) (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (γ : Fin d → ℤ) :
    G.fourierTraceCoeff (t • α) Q n γ =
      ∑ c : G.ModCycleWithIndex n γ,
        (G.modCycleWeight Q c.1 : ℂ) *
          Complex.exp (-Complex.I * ((t : ℂ) * (G.modCycleFlux α c.1 : ℂ))) := by
  simp only [fourierTraceCoeff, modCycleFlux_smul, Complex.ofReal_mul]

private theorem fourierTraceCoeff_eq_zero_of_not_mem (α : MagneticPotential G)
    (Q : ElectricPotential G) (n : ℕ) {γ : Fin d → ℤ}
    (hγ : γ ∉ Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c)) :
    G.fourierTraceCoeff α Q n γ = 0 := by
  have : IsEmpty (G.ModCycleWithIndex n γ) :=
    ⟨fun c => hγ (Finset.mem_image.mpr ⟨c.1, Finset.mem_univ _, c.2⟩)⟩
  dsimp only [fourierTraceCoeff]
  exact Finset.sum_of_isEmpty _

/-- Maximal Euclidean edge-index norm
$\tau_+ = \max_{\mathbf{e} \in \mathcal{A}_*} \|\tau(\mathbf{e})\|$
(zero when $\mathcal{A}_*$ is empty; `\er{FsTrD}`). -/
noncomputable def maxQuotEdgeIndexNorm : ℝ :=
  NNReal.toReal
    (Finset.univ.sup fun e : G.QuotE => ‖WithLp.toLp 2 (fun s => (G.quotEdgeIndex e s : ℝ))‖₊)

theorem maxQuotEdgeIndexNorm_nonneg : 0 ≤ G.maxQuotEdgeIndexNorm :=
  NNReal.coe_nonneg _

theorem norm_modEdgeIndex_le (e : G.ModQuotEdge) :
    ‖WithLp.toLp 2 (fun s => (G.modEdgeIndex e s : ℝ))‖ ≤ G.maxQuotEdgeIndexNorm := by
  cases e with
  | inl e₀ =>
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup
        (f := fun x : G.QuotE => ‖WithLp.toLp 2 (fun s => (G.quotEdgeIndex x s : ℝ))‖₊)
        (Finset.mem_univ e₀))
  | inr _ =>
    simp only [modEdgeIndex_inr, Pi.zero_apply, Int.cast_zero]
    rw [show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl, WithLp.toLp_zero, norm_zero]
    exact G.maxQuotEdgeIndexNorm_nonneg

theorem norm_modCycleIndex_le {n : ℕ} (c : G.ModCycle n) :
    ‖WithLp.toLp 2 (fun s => (G.modCycleIndex c s : ℝ))‖ ≤ (n : ℝ) * G.maxQuotEdgeIndexNorm := by
  have hsum : WithLp.toLp 2 (fun s => (G.modCycleIndex c s : ℝ)) =
      ∑ i : Fin n, WithLp.toLp 2 (fun s => (G.modEdgeIndex (c.edges i) s : ℝ)) := by
    rw [← WithLp.toLp_sum]; congr 1; ext s; simp [modCycleIndex]
  rw [hsum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    G.norm_modEdgeIndex_le (c.edges i)).trans (by simp))

/-- Support bound for the Fourier trace coefficients: if $\widehat{h}_{\alpha, n, \gamma} \ne 0$,
then $\|\gamma\| \le n \tau_+$ in the standard Euclidean norm on $\mathbb{R}^d$ (`\er{FsTrD}`). -/
theorem fourierTraceCoeff_ne_zero_norm_le (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (γ : Fin d → ℤ) (hγ : G.fourierTraceCoeff α Q n γ ≠ 0) :
    ‖WithLp.toLp 2 (fun s => (γ s : ℝ))‖ ≤ (n : ℝ) * G.maxQuotEdgeIndexNorm := by
  have hne : Nonempty (G.ModCycleWithIndex n γ) := by
    by_contra hempty
    have : IsEmpty (G.ModCycleWithIndex n γ) := not_nonempty_iff.mp hempty
    apply hγ; dsimp only [fourierTraceCoeff]; exact Finset.sum_of_isEmpty _
  obtain ⟨c⟩ := hne
  rw [← c.2]
  exact G.norm_modCycleIndex_le c.1

/-- The support of $\gamma \mapsto \widehat{h}_{\alpha, n, \gamma}$ lies in the closed Euclidean
ball of radius $n \tau_+$ (`\er{FsTrD}`). -/
theorem support_fourierTraceCoeff_subset (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) :
    Function.support (G.fourierTraceCoeff α Q n) ⊆
      {γ : Fin d → ℤ |
        ‖WithLp.toLp 2 (fun s => (γ s : ℝ))‖ ≤ (n : ℝ) * G.maxQuotEdgeIndexNorm} :=
  fun γ hγ => G.fourierTraceCoeff_ne_zero_norm_le α Q n γ hγ

private def modCycleZeroEquiv : G.ModCycle 0 ≃ G.QuotV where
  toFun c := c.start
  invFun v :=
    { start := v
      edges := fun i => Fin.elim0 i
      src_zero := fun h => False.elim (Nat.not_lt_zero 0 h)
      tgt_src := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
      tgt_last := fun h => False.elim (Nat.not_lt_zero 0 h) }
  left_inv c := by
    ext i
    · rfl
    · exact Fin.elim0 i
  right_inv _ := rfl

private def modCycleSuccEquiv (m : ℕ) :
    (Σ v : Fin (m + 1) → G.QuotV,
      ∀ i : Fin (m + 1),
        {e' : G.ModQuotEdge //
          G.modQuotSrc e' = v i ∧ G.modQuotTgt e' = v (finRotate (m + 1) i)}) ≃
      G.ModCycle (m + 1) where
  toFun p :=
    { start := p.1 ⟨0, Nat.zero_lt_succ m⟩
      edges := fun i => (p.2 i).1
      src_zero := fun _ => (p.2 ⟨0, Nat.zero_lt_succ m⟩).2.1
      tgt_src := fun i hi => by
        have hi' : i < m := Nat.succ_lt_succ_iff.mp hi
        exact (p.2 ⟨i, Nat.lt_of_succ_lt hi⟩).2.2.trans
          ((congrArg p.1 (finRotate_of_lt hi')).trans (p.2 ⟨i + 1, hi⟩).2.1.symm)
      tgt_last := fun _ =>
        (p.2 ⟨m, Nat.lt_succ_self m⟩).2.2.trans (congrArg p.1 finRotate_last') }
  invFun c :=
    ⟨fun i => G.modQuotSrc (c.edges i), fun i =>
      ⟨c.edges i, rfl, by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hlast | hlt
        · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
          subst hi; rw [finRotate_last']
          exact (c.tgt_last (Nat.zero_lt_succ m)).trans (c.src_zero (Nat.zero_lt_succ m)).symm
        · rw [finRotate_of_lt hlt]
          exact c.tgt_src i.1 (Nat.succ_lt_succ hlt)⟩⟩
  left_inv p := by
    rcases p with ⟨v, es⟩
    have hv : (fun i : Fin (m + 1) => G.modQuotSrc (es i).1) = v := funext fun i => (es i).2.1
    refine Sigma.ext hv (Function.hfunext rfl fun i _ hi => ?_)
    cases hi
    exact (Subtype.heq_iff_coe_eq (by simp [congrFun hv])).mpr rfl
  right_inv c := by
    ext i
    · exact c.src_zero (Nat.zero_lt_succ m)
    · rfl

/-- Expansion of the $n$-th power trace of an edge-weighted adjacency matrix over closed cycles
of length $n$ in $\widetilde{\mathcal{G}}_*$. -/
theorem trace_pow_eq_sum_modCycle (f : G.ModQuotEdge → ℂ) (n : ℕ) :
    ((Matrix.of fun u w : G.QuotV =>
        ∑ e : {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w}, f e.1) ^ n).trace =
      ∑ c : G.ModCycle n, ∏ i : Fin n, f (c.edges i) := by
  cases n with
  | zero =>
    simp_rw [Finset.prod_of_isEmpty]
    simp only [pow_zero, Matrix.trace_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_inj]
    exact (Fintype.card_congr (modCycleZeroEquiv G)).symm
  | succ m =>
    rw [Matrix.trace_pow_eq_sum_prod _ (Nat.succ_ne_zero m)]
    change ∑ v : Fin (m + 1) → G.QuotV, ∏ i : Fin (m + 1),
      ∑ e : {e' : G.ModQuotEdge //
          G.modQuotSrc e' = v i ∧ G.modQuotTgt e' = v (finRotate (m + 1) i)},
        f e.1 = _
    simp_rw [Fintype.prod_sum]
    exact (Fintype.sum_sigma (M := ℂ) (f := fun p : Σ v : Fin (m + 1) → G.QuotV,
      ∀ i : Fin (m + 1),
        {e' : G.ModQuotEdge //
          G.modQuotSrc e' = v i ∧ G.modQuotTgt e' = v (finRotate (m + 1) i)} =>
      ∏ i : Fin (m + 1), f (p.2 i).1)).symm.trans
      (Fintype.sum_equiv (modCycleSuccEquiv G m) _ _ fun _ => rfl)

/-- Grouping the cycle sum over $\widetilde{\mathcal{C}}_n$ by cycle index
$\gamma = \tau(\mathbf{c}) \in \mathbb{Z}^d$ yields the finite Fourier expansion with
coefficients $\widehat{h}_{\alpha, n, \gamma}$ (`\er{rg11+}`). -/
theorem sum_modCycle_eq_sum_fourierTraceCoeff (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (k : Torus d) :
    (∑ c : G.ModCycle n,
        (G.modCycleWeight Q c : ℂ) * Complex.exp (-Complex.I * (G.modCycleFlux α c : ℂ)) *
          torusChar (G.modCycleIndex c) k) =
      ∑ γ ∈ Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c),
        G.fourierTraceCoeff α Q n γ * torusChar γ k := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (G.ModCycle n)))
    (t := Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c))
    (g := fun c : G.ModCycle n => G.modCycleIndex c)
    (f := fun c : G.ModCycle n =>
      (G.modCycleWeight Q c : ℂ) * Complex.exp (-Complex.I * (G.modCycleFlux α c : ℂ)) *
        torusChar (G.modCycleIndex c) k)
    (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  refine Finset.sum_congr rfl fun γ _ => ?_
  dsimp only [fourierTraceCoeff]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]]
  exact Finset.sum_subtype (Finset.univ.filter fun c : G.ModCycle n => G.modCycleIndex c = γ)
    (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _

/-- Trace formula (`\er{FsTrD}`): for every $n \in \mathbb{N}$ and $k \in \mathbb{T}^d$,
$\mathrm{Tr}(H_\alpha(k)^n)$ is a finite Fourier series with coefficients
$\widehat{h}_{\alpha, n, \gamma}$. -/
theorem theorem_TFNL0 (α : MagneticPotential G) (Q : ElectricPotential G) (n : ℕ)
    (k : Torus d) :
    ((G.conjFiberMatrix α Q k) ^ n).trace =
      ∑ γ ∈ Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c),
        G.fourierTraceCoeff α Q n γ * torusChar γ k := by
  have hmat : G.conjFiberMatrix α Q k = Matrix.of fun u w : G.QuotV =>
      ∑ e : {e' : G.ModQuotEdge // G.modQuotSrc e' = u ∧ G.modQuotTgt e' = w},
        (G.modEdgeWeight Q e.1 : ℂ) * Complex.exp (-Complex.I * (G.modMagVal α e.1 : ℂ)) *
          torusChar (G.modEdgeIndex e.1) k := by ext u w; exact G.lemma_LDeH α Q k u w
  rw [hmat, G.trace_pow_eq_sum_modCycle (fun e =>
    (G.modEdgeWeight Q e : ℂ) * Complex.exp (-Complex.I * (G.modMagVal α e : ℂ)) *
      torusChar (G.modEdgeIndex e) k) n]
  have hprod : ∀ c : G.ModCycle n,
      (∏ i : Fin n,
        (G.modEdgeWeight Q (c.edges i) : ℂ) *
          Complex.exp (-Complex.I * (G.modMagVal α (c.edges i) : ℂ)) *
          torusChar (G.modEdgeIndex (c.edges i)) k) =
        (G.modCycleWeight Q c : ℂ) * Complex.exp (-Complex.I * (G.modCycleFlux α c : ℂ)) *
          torusChar (G.modCycleIndex c) k := by
    intro c; simp only [Finset.prod_mul_distrib]; congr 1
    · congr 1
      · dsimp only [modCycleWeight]; rw [Complex.ofReal_prod]
      · dsimp only [modCycleFlux]; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
    · dsimp only [modCycleIndex]
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, torusChar_add, ih]
  simp_rw [hprod]; exact G.sum_modCycle_eq_sum_fourierTraceCoeff α Q n k

/-- Companion trace formula for `G.fiberMatrix α Q k` (`\er{FsTrD}`). -/
theorem trace_fiberMatrix_pow_eq_fourier (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (k : Torus d) :
    ((G.fiberMatrix α Q k) ^ n).trace =
      ∑ γ ∈ Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c),
        G.fourierTraceCoeff α Q n γ * torusChar γ k := by
  rw [← G.conjFiberMatrix_trace_pow]; exact G.theorem_TFNL0 α Q n k

/-- Infinite-sum form of Theorem `TFNL0` (`\er{FsTrD}`): $\mathrm{Tr}(H_\alpha(k)^n) =
\sum_{\gamma \in \mathbb{Z}^d} \widehat{h}_{\alpha, n, \gamma} e^{-i\langle \gamma, k \rangle}$. -/
theorem theorem_TFNL0_tsum (α : MagneticPotential G) (Q : ElectricPotential G) (n : ℕ)
    (k : Torus d) :
    ((G.conjFiberMatrix α Q k) ^ n).trace =
      ∑' γ : Fin d → ℤ, G.fourierTraceCoeff α Q n γ * torusChar γ k := by
  rw [G.theorem_TFNL0 α Q n k]
  symm
  exact tsum_eq_sum fun γ hγ => by
    rw [G.fourierTraceCoeff_eq_zero_of_not_mem α Q n hγ, zero_mul]

/-- Infinite-sum companion trace formula for `G.fiberMatrix α Q k` (`\er{FsTrD}`). -/
theorem trace_fiberMatrix_pow_eq_tsum_fourier (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (k : Torus d) :
    ((G.fiberMatrix α Q k) ^ n).trace =
      ∑' γ : Fin d → ℤ, G.fourierTraceCoeff α Q n γ * torusChar γ k := by
  rw [← G.conjFiberMatrix_trace_pow]; exact G.theorem_TFNL0_tsum α Q n k

/-- For every $k \in \mathbb{T}^d$ and $n \in \mathbb{N}$, $\mathrm{Tr}(H_\alpha(k)^n)$ is real
because $H_\alpha(k)$ is Hermitian (`\lb{Tfbs}`). -/
theorem im_trace_fiberMatrix_pow_eq_zero (α : MagneticPotential G) (Q : ElectricPotential G)
    (n : ℕ) (k : Torus d) :
    (((G.fiberMatrix α Q k) ^ n).trace).im = 0 := by
  have hH := G.isHermitian_fiberMatrix α Q k
  rw [hH.trace_pow_eq_sum_eigenvalues_pow n]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_sum]

/-- Newton's identities (`\er{Det}`–`\er{coDe}`): if two Hermitian matrices $A, B$ have equal
power traces $\mathrm{Tr}(A^n) = \mathrm{Tr}(B^n)$ for $1 \le n \le N$, then their characteristic
polynomials coincide. -/
theorem hermitian_charpoly_eq_of_trace_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (_hA : A.IsHermitian) (_hB : B.IsHermitian)
    (htr : ∀ n ∈ Finset.Icc 1 (Fintype.card ι), (A ^ n).trace = (B ^ n).trace) :
    A.charpoly = B.charpoly :=
  Matrix.charpoly_eq_of_trace_pow_eq rfl fun j hj1 hj2 => htr j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

/-- If two Hermitian matrices $A, B$ have equal power traces $\mathrm{Tr}(A^n) = \mathrm{Tr}(B^n)$
for $1 \le n \le N$, then their non-increasingly sorted eigenvalues `eigenvalues₀` are equal. -/
theorem hermitian_eigenvalues₀_eq_of_trace_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htr : ∀ n ∈ Finset.Icc 1 (Fintype.card ι), (A ^ n).trace = (B ^ n).trace) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hchar := hermitian_charpoly_eq_of_trace_pow_eq hA hB htr
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]

private lemma integrable_finset_sum_torus {d : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Torus d → ℂ) (hf : ∀ i ∈ S, MeasureTheory.Integrable (f i) (torusMeasure d)) :
    MeasureTheory.Integrable (fun k : Torus d => ∑ i ∈ S, f i k) (torusMeasure d) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_torus {d : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Torus d → ℂ) (hf : ∀ i ∈ S, MeasureTheory.Integrable (f i) (torusMeasure d)) :
    (∫ k : Torus d, (∑ i ∈ S, f i k) ∂torusMeasure d) =
      ∑ i ∈ S, ∫ k : Torus d, f i k ∂torusMeasure d := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum_torus s f fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

/-- Orthogonality of Fourier characters $e^{-i\langle m, k \rangle}$ on $\mathbb{T}^d$. -/
theorem integral_torusChar_eq {d : ℕ} (m : Fin d → ℤ) :
    (∫ k : Torus d, torusChar m k ∂torusMeasure d) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    have hprod : (∫ k : Torus d, torusChar m k ∂torusMeasure d) =
        ∏ s : Fin d, ∫ t : AddCircle (2 * Real.pi),
          @fourier (2 * Real.pi) (-m s) t ∂AddCircle.haarAddCircle := by
      simp only [torusChar_def, torusMeasure_def]
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun s (t : AddCircle (2 * Real.pi)) => @fourier (2 * Real.pi) (-m s) t)
    rw [hprod]
    have hex : ∃ s : Fin d, m s ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    have hfc := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) (-m s₀)) 0
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply, zero_eq_neg, hs₀,
      ↓reduceIte] at hfc
    exact hfc

/-- Parseval's identity for finite trigonometric polynomials on $\mathbb{T}^d$. -/
theorem parseval_torusTrigPoly {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (∫ k : Torus d, ‖∑ γ ∈ S, c γ * torusChar γ k‖ ^ 2 ∂torusMeasure d) =
      ∑ γ ∈ S, ‖c γ‖ ^ 2 := by
  have hnorm : ∀ k : Torus d,
      ‖∑ γ ∈ S, c γ * torusChar γ k‖ ^ 2 =
        RCLike.re (∑ γ ∈ S, ∑ δ ∈ S, (c γ * starRingEnd ℂ (c δ)) * torusChar (γ - δ) k) := by
    intro k
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    congr 1; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [map_mul, ← torusChar_neg, sub_eq_add_neg, torusChar_add]; ring
  simp_rw [hnorm]
  have hint_term : ∀ γ δ, MeasureTheory.Integrable
      (fun k : Torus d => (c γ * starRingEnd ℂ (c δ)) * torusChar (γ - δ) k) (torusMeasure d) :=
    fun γ δ => (continuous_const.mul (continuous_torusChar (γ - δ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_inner : ∀ γ ∈ S, MeasureTheory.Integrable
      (fun k : Torus d => ∑ δ ∈ S, (c γ * starRingEnd ℂ (c δ)) * torusChar (γ - δ) k)
      (torusMeasure d) := fun γ _ => integrable_finset_sum_torus S _ fun δ _ => hint_term γ δ
  rw [integral_re (integrable_finset_sum_torus S _ hint_inner), RCLike.re_to_complex,
    integral_finset_sum_torus S _ hint_inner]
  simp_rw [integral_finset_sum_torus S _ fun δ _ => hint_term _ δ,
    MeasureTheory.integral_const_mul, integral_torusChar_eq, sub_eq_zero, Complex.re_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  simp only [mul_ite, mul_one, mul_zero, apply_ite (fun z : ℂ => z.re), Complex.zero_re]
  rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd hγ h), Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Theorem `Tfbs` (`\lb{Tfbs}`, `\er{mpco}`, `\er{Trsq}`): four-way equivalence for purely flat
spectrum $\sigma_{\mathrm{ac}}(H_\alpha) = \emptyset$. -/
theorem theorem_Tfbs (α : MagneticPotential G) (Q : ElectricPotential G) :
    List.TFAE
      [ G.acSpectrum α Q = ∅,
        ∀ n ∈ Finset.Icc 1 (Fintype.card G.QuotV), ∀ k₁ k₂ : Torus d,
          ((G.fiberMatrix α Q k₁) ^ n).trace = ((G.fiberMatrix α Q k₂) ^ n).trace,
        ∀ n ∈ Finset.Icc 1 (Fintype.card G.QuotV), ∀ γ : Fin d → ℤ, γ ≠ 0 →
          G.fourierTraceCoeff α Q n γ = 0,
        ∀ n ∈ Finset.Icc 1 (Fintype.card G.QuotV),
          (∫ k : Torus d, ‖((G.fiberMatrix α Q k) ^ n).trace‖ ^ 2 ∂torusMeasure d) =
            ‖G.fourierTraceCoeff α Q n 0‖ ^ 2 ] := by
  tfae_have 1 → 2 := by
    intro hflat n _ k₁ k₂; rw [G.acSpectrum_eq_empty_iff] at hflat
    have heig : (G.isHermitian_fiberMatrix α Q k₁).eigenvalues₀ =
        (G.isHermitian_fiberMatrix α Q k₂).eigenvalues₀ := by
      ext j; have hj := (G.isFlatBand_iff α Q j.rev).mp (hflat j.rev) k₁ k₂
      rwa [G.bandFun_def, G.bandFun_def, Fin.rev_rev] at hj
    rw [(G.isHermitian_fiberMatrix α Q k₁).trace_pow_eq_sum_eigenvalues_pow n,
      (G.isHermitian_fiberMatrix α Q k₂).trace_pow_eq_sum_eigenvalues_pow n]
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card G.QuotV))).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((G.isHermitian_fiberMatrix α Q k₁).eigenvalues₀ (e i) : ℂ) ^ n =
      ((G.isHermitian_fiberMatrix α Q k₂).eigenvalues₀ (e i) : ℂ) ^ n
    rw [heig]
  tfae_have 2 → 1 := by
    intro htr; rw [G.acSpectrum_eq_empty_iff]; intro j; rw [G.isFlatBand_iff]; intro k₁ k₂
    rw [G.bandFun_def, G.bandFun_def]
    exact congrFun (hermitian_eigenvalues₀_eq_of_trace_pow_eq
      (G.isHermitian_fiberMatrix α Q k₁) (G.isHermitian_fiberMatrix α Q k₂)
      (fun n hn => htr n hn k₁ k₂)) j.rev
  tfae_have 3 → 2 := by
    intro hcoeff n hn k₁ k₂
    rw [G.trace_fiberMatrix_pow_eq_fourier, G.trace_fiberMatrix_pow_eq_fourier]
    refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases hγ : γ = 0
    · subst hγ; simp
    · simp [hcoeff n hn γ hγ]
  tfae_have 2 → 4 := by
    intro htr n hn
    let k₀ : Torus d := 0
    have hconst : ∀ k : Torus d,
        ((G.fiberMatrix α Q k) ^ n).trace = ((G.fiberMatrix α Q k₀) ^ n).trace :=
      fun k => htr n hn k k₀
    have hval : ((G.fiberMatrix α Q k₀) ^ n).trace = G.fourierTraceCoeff α Q n 0 := by
      have hint : (∫ k : Torus d, ((G.fiberMatrix α Q k) ^ n).trace ∂torusMeasure d) =
          ((G.fiberMatrix α Q k₀) ^ n).trace := by simp_rw [hconst]; simp
      rw [← hint]; simp_rw [G.trace_fiberMatrix_pow_eq_fourier]
      rw [integral_finset_sum_torus _ (fun γ k => G.fourierTraceCoeff α Q n γ * torusChar γ k)
        (fun γ _ => (continuous_const.mul (continuous_torusChar γ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp_rw [MeasureTheory.integral_const_mul, integral_torusChar_eq]
      by_cases hmem : (0 : Fin d → ℤ) ∈
          Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c)
      · simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hmem]
      · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hmem, ↓reduceIte]
        exact (G.fourierTraceCoeff_eq_zero_of_not_mem α Q n hmem).symm
    simp_rw [hconst, hval]; simp
  tfae_have 4 → 3 := by
    intro hparseval n hn γ hγ
    let S : Finset (Fin d → ℤ) :=
      insert 0 (Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c))
    have hsum_eq : ∀ k : Torus d,
        ((G.fiberMatrix α Q k) ^ n).trace =
          ∑ δ ∈ S, G.fourierTraceCoeff α Q n δ * torusChar δ k := by
      intro k; rw [G.trace_fiberMatrix_pow_eq_fourier]
      by_cases hmem : (0 : Fin d → ℤ) ∈
          Finset.univ.image (fun c : G.ModCycle n => G.modCycleIndex c)
      · simp [S, Finset.insert_eq_of_mem hmem]
      · simp [S, Finset.sum_insert hmem, G.fourierTraceCoeff_eq_zero_of_not_mem α Q n hmem]
    have hp := hparseval n hn; simp_rw [hsum_eq] at hp
    rw [parseval_torusTrigPoly S (G.fourierTraceCoeff α Q n)] at hp
    have hsplit : ∑ δ ∈ S, ‖G.fourierTraceCoeff α Q n δ‖ ^ 2 =
        ‖G.fourierTraceCoeff α Q n 0‖ ^ 2 +
          ∑ δ ∈ S.erase 0, ‖G.fourierTraceCoeff α Q n δ‖ ^ 2 :=
      (Finset.add_sum_erase S (fun δ => ‖G.fourierTraceCoeff α Q n δ‖ ^ 2)
        (Finset.mem_insert_self 0 _)).symm
    rw [hsplit] at hp
    have hrest : ∑ δ ∈ S.erase 0, ‖G.fourierTraceCoeff α Q n δ‖ ^ 2 = 0 :=
      add_left_cancel (hp.trans (add_zero _).symm)
    by_cases hγS : γ ∈ S.erase 0
    · have hsq : ‖G.fourierTraceCoeff α Q n γ‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrest γ hγS
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact G.fourierTraceCoeff_eq_zero_of_not_mem α Q n fun hmem =>
        hγS (Finset.mem_erase.mpr ⟨hγ, Finset.mem_insert_of_mem hmem⟩)
  tfae_finish

/-- Since $\mathrm{Tr}(H_\alpha(k)^n)$ is real for every $k \in \mathbb{T}^d$, the complex
squared-trace integral equals the real $L^2$-norm squared integral (`\er{Trsq}`). -/
theorem integral_trace_pow_sq_eq (α : MagneticPotential G) (Q : ElectricPotential G) (n : ℕ) :
    (∫ k : Torus d, ((G.fiberMatrix α Q k) ^ n).trace ^ 2 ∂torusMeasure d) =
      ((∫ k : Torus d, ‖((G.fiberMatrix α Q k) ^ n).trace‖ ^ 2 ∂torusMeasure d : ℝ) : ℂ) := by
  have hsq : ∀ k : Torus d,
      ((G.fiberMatrix α Q k) ^ n).trace ^ 2 =
        ((‖((G.fiberMatrix α Q k) ^ n).trace‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    have hz : (((G.fiberMatrix α Q k) ^ n).trace).im = 0 :=
      G.im_trace_fiberMatrix_pow_eq_zero α Q n k
    have hconj : starRingEnd ℂ (((G.fiberMatrix α Q k) ^ n).trace) =
        ((G.fiberMatrix α Q k) ^ n).trace :=
      Complex.ext (by simp) (by simp [hz])
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj, sq]
  simp_rw [hsq]
  exact integral_ofReal

/-- Complex squared-trace form of Theorem `Tfbs` (`\lb{Tfbs}`, `\er{Trsq}`):
$\sigma_{\mathrm{ac}}(H_\alpha) = \emptyset$ if and only if
$\int_{\mathbb{T}^d} \mathrm{Tr}(H_\alpha(k)^n)^2 \, dk = |\widehat{h}_{\alpha, n, 0}|^2$
for all $1 \le n \le |\mathcal{V}_*|$. -/
theorem theorem_Tfbs_traceSq (α : MagneticPotential G) (Q : ElectricPotential G) :
    G.acSpectrum α Q = ∅ ↔
      ∀ n ∈ Finset.Icc 1 (Fintype.card G.QuotV),
        (∫ k : Torus d, ((G.fiberMatrix α Q k) ^ n).trace ^ 2 ∂torusMeasure d) =
          (‖G.fourierTraceCoeff α Q n 0‖ ^ 2 : ℂ) := by
  refine ((G.theorem_Tfbs α Q).out 1 4).trans ?_
  exact ⟨fun h n hn => by rw [G.integral_trace_pow_sq_eq α Q n, h n hn, Complex.ofReal_pow],
    fun h n hn => by
      have h' := h n hn
      rwa [G.integral_trace_pow_sq_eq α Q n, ← Complex.ofReal_pow, Complex.ofReal_inj] at h'⟩

end PeriodicGraph

end Papers.arxiv_2101_05571
