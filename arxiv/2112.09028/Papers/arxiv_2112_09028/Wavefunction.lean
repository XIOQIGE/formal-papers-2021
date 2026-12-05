module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_09028.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Representations for the Wavefunction of the Universe

This module formalizes the universal wavefunction integrand $\psi_{\mathcal{G}}$, its equivalence
with the canonical function $\Omega(\mathcal{Y}, \mathcal{P}_{\mathcal{G}})$ and the volume of the
dual cosmological polytope, simplicial-cone Laplace evaluations, external-tree subdivisions and
recursion relations, the all-loop old-fashioned perturbation theory (OFPT) edge-erasure recursion,
complementary markings, and outer-intersection cone triangulations, following Sections 2 and 3 of
Benincasa and Torres Bobadilla (`arXiv:2112.09028v2`, `CP_CR.tex`).

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `bulkPropagator`, `edgePropagator`, `positiveOrthant`, `wavefunctionIntegrand`
- `canonicalFunction`, `dualPolytopeSublevel`, `dualPolytopeVolume`
- `wavefunctionIntegrand_eq_canonicalFunction`, `canonicalFunction_eq_dualPolytopeVolume`
- `simplicialCone`, `integral_exp_neg_simplicialCone`, `canonicalFunction_eq_sum_of_subdivision`
- `leafSubdivision_left_eq`, `leafSubdivision_right_eq`,
  `cosmologicalPolytope_eq_union_leafSubdivision`, `leafDeletedGraph`, `leafShiftWeights`,
  `wavefunctionIntegrand_leaf_recursion`

## Source correspondence

- `CP_CR.tex:372-395, 675-676`, `eq:WFui`, `eq:Gbtb` (wavefunction integrand and dual volume)
- `CP_CR.tex:683-833`, `eq:cfwfvol`, `eq:canformtr`, `eq:CFsum` (subdivisions and leaf recursion)
- `CP_CR.tex:1440-1953`, `eq:CFt`, `eq:lr0`, `eq:cfg`, `eq:cfOFPT` (complementary markings & OFPT)

## Formalization notes

In `eq:CFt` (`CP_CR.tex:1464`) and `eq:cfg` (`CP_CR.tex:1939`), summing over all
$(n_s + n_e - k)$-element sets of subgraphs outside $\mathfrak{G}_{\circ}$ whose hyperplanes cut
out a codimension-$(n_s + n_e - k)$ face omits transversality with
$\mathcal{W}^{(\mathfrak{G}_{\circ})}$ and overcounts non-simple faces when multiple tuples cut out
the same face; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory
open scoped Matrix Pointwise

section WavefunctionAndCanonicalFunction

variable {V E : Type*}

/-- The Euclidean bulk-to-bulk propagator
`G(y, t₁, t₂) = (exp (-y |t₁ - t₂|) - exp (-y (t₁ + t₂))) / (2 y)`. -/
noncomputable def bulkPropagator (y t₁ t₂ : ℝ) : ℝ :=
  (Real.exp (-y * |t₁ - t₂|) - Real.exp (-y * (t₁ + t₂))) / (2 * y)

theorem bulkPropagator_def (y t₁ t₂ : ℝ) :
    bulkPropagator y t₁ t₂ =
      (Real.exp (-y * |t₁ - t₂|) - Real.exp (-y * (t₁ + t₂))) / (2 * y) := by
  unfold bulkPropagator; rfl

theorem bulkPropagator_comm (y t₁ t₂ : ℝ) :
    bulkPropagator y t₁ t₂ = bulkPropagator y t₂ t₁ := by
  unfold bulkPropagator; rw [abs_sub_comm, add_comm]

/-- The propagator factor attached to an edge `e` in `G` (equal to `1` if `e ∉ E(G)`). -/
noncomputable def edgePropagator (G : Graph V E) (y : E → ℝ) (t : V → ℝ) (e : E) : ℝ := by
  classical
  exact if he : e ∈ E(G) then
    let h := G.exists_isLink_of_mem_edgeSet he
    bulkPropagator (y e) (t h.choose) (t h.choose_spec.choose)
  else 1

theorem edgePropagator_of_isLink {G : Graph V E} {e : E} {u v : V}
    (h : G.IsLink e u v) (y : E → ℝ) (t : V → ℝ) :
    edgePropagator G y t e = bulkPropagator (y e) (t u) (t v) := by
  unfold edgePropagator
  have he : e ∈ E(G) := h.edge_mem
  rw [dite_eq_left he]; dsimp only
  have hspec := (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose_spec
  rcases h.eq_and_eq_or_eq_and_eq hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h2, ← h1]
  · rw [← h1, ← h2, bulkPropagator_comm]

@[simp]
theorem edgePropagator_of_not_mem {G : Graph V E} {e : E} (he : e ∉ E(G))
    (y : E → ℝ) (t : V → ℝ) : edgePropagator G y t e = 1 := by
  unfold edgePropagator; exact dite_eq_right he

/-- The open positive orthant `(0, ∞)^V` in `V → ℝ`. -/
def positiveOrthant (V : Type*) : Set (V → ℝ) := {t | ∀ s, 0 < t s}

theorem positiveOrthant_def (V : Type*) : positiveOrthant V = {t | ∀ s, 0 < t s} := by
  unfold positiveOrthant; rfl

@[simp]
theorem mem_positiveOrthant_iff {t : V → ℝ} : t ∈ positiveOrthant V ↔ ∀ s, 0 < t s := Iff.rfl

private theorem positiveOrthant_eq_pi (V : Type*) :
    positiveOrthant V = Set.pi Set.univ (fun _ : V ↦ Set.Ioi (0 : ℝ)) := by
  ext t; simp [positiveOrthant]

private theorem measurableSet_positiveOrthant (V : Type*) [Countable V] :
    MeasurableSet (positiveOrthant V) := by
  rw [positiveOrthant_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- The universal wavefunction integrand $\psi_G(x, y)$ in Euclidean time. -/
noncomputable def wavefunctionIntegrand [Fintype V] [Fintype E]
    (G : Graph V E) (x : V → ℝ) (y : E → ℝ) : ℝ :=
  ∫ t in positiveOrthant V,
    (∏ s : V, Real.exp (-x s * t s)) * (∏ e : E, edgePropagator G y t e)

theorem wavefunctionIntegrand_def [Fintype V] [Fintype E]
    (G : Graph V E) (x : V → ℝ) (y : E → ℝ) :
    wavefunctionIntegrand G x y =
      ∫ t in positiveOrthant V,
        (∏ s : V, Real.exp (-x s * t s)) * (∏ e : E, edgePropagator G y t e) := by
  unfold wavefunctionIntegrand; rfl

theorem wavefunctionIntegrand_eq_of_edgeSet_univ [Fintype V] [Fintype E]
    {G : Graph V E} (_hE : E(G) = Set.univ) (x : V → ℝ) (y : E → ℝ) :
    wavefunctionIntegrand G x y =
      ∫ t in positiveOrthant V,
        (∏ s : V, Real.exp (-x s * t s)) * (∏ e : E, edgePropagator G y t e) :=
  wavefunctionIntegrand_def G x y

/-- The canonical function $\Omega(\mathcal{Y}, \mathcal{P}_G)$ defined via the Laplace integral
over the dual cone $\mathcal{P}_G^\vee$, normalized by $2^{-|E|}$. -/
noncomputable def canonicalFunction [Fintype V] [Fintype E]
    (G : Graph V E) (Y : V ⊕ E → ℝ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card E)⁻¹ * ∫ W in dualCone G, Real.exp (-dotLinear W Y)

theorem canonicalFunction_def [Fintype V] [Fintype E] (G : Graph V E) (Y : V ⊕ E → ℝ) :
    canonicalFunction G Y =
      ((2 : ℝ) ^ Fintype.card E)⁻¹ * ∫ W in dualCone G, Real.exp (-dotLinear W Y) := by
  unfold canonicalFunction; rfl

/-- The compact sublevel slice `{W ∈ dualCone G | W · Y ≤ 1}` representing the affine dual
polytope $\tilde{\mathcal{P}}_G$ in chart `Y`. -/
def dualPolytopeSublevel [Fintype V] [Fintype E]
    (G : Graph V E) (Y : V ⊕ E → ℝ) : Set (V ⊕ E → ℝ) :=
  {W ∈ dualCone G | dotLinear W Y ≤ 1}

theorem dualPolytopeSublevel_def [Fintype V] [Fintype E] (G : Graph V E) (Y : V ⊕ E → ℝ) :
    dualPolytopeSublevel G Y = {W ∈ dualCone G | dotLinear W Y ≤ 1} := by
  unfold dualPolytopeSublevel; rfl

@[simp]
theorem mem_dualPolytopeSublevel_iff [Fintype V] [Fintype E]
    {G : Graph V E} {Y W : V ⊕ E → ℝ} :
    W ∈ dualPolytopeSublevel G Y ↔ W ∈ dualCone G ∧ dotLinear W Y ≤ 1 := Iff.rfl

/-- Normalized Euclidean volume of the dual cosmological polytope
$\mathrm{Vol}(\tilde{\mathcal{P}}_G) = \frac{(|V|+|E|)!}{2^{|E|}} \mathrm{vol}(\{W \in
\mathcal{P}_G^\vee : W \cdot Y \le 1\})$. -/
noncomputable def dualPolytopeVolume [Fintype V] [Fintype E]
    (G : Graph V E) (Y : V ⊕ E → ℝ) : ℝ :=
  ((Nat.factorial (Fintype.card V + Fintype.card E) : ℝ) / (2 : ℝ) ^ Fintype.card E) *
    Measure.real volume (dualPolytopeSublevel G Y)

theorem dualPolytopeVolume_def [Fintype V] [Fintype E] (G : Graph V E) (Y : V ⊕ E → ℝ) :
    dualPolytopeVolume G Y =
      ((Nat.factorial (Fintype.card V + Fintype.card E) : ℝ) / (2 : ℝ) ^ Fintype.card E) *
        Measure.real volume (dualPolytopeSublevel G Y) := by
  unfold dualPolytopeVolume; rfl

private theorem integral_Icc_exp_mul {c a b : ℝ} (hc : c ≠ 0) (hab : a ≤ b) :
    ∫ w in Set.Icc a b, Real.exp (c * w) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hc, integral_exp, smul_eq_mul,
    div_eq_inv_mul]

private theorem integral_Icc_exp_neg_eq_two_bulkPropagator
    {y t₁ t₂ : ℝ} (hy : 0 < y) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ∫ w in Set.Icc |t₁ - t₂| (t₁ + t₂), Real.exp (-y * w) = 2 * bulkPropagator y t₁ t₂ := by
  have hab : |t₁ - t₂| ≤ t₁ + t₂ := abs_le.2 ⟨by linarith, by linarith⟩
  rw [integral_Icc_exp_mul (neg_ne_zero.2 hy.ne') hab, bulkPropagator_def]; field_simp; ring

private theorem integral_Ioi_zero_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 ha) 0]; simp [div_eq_mul_inv]

private theorem integrable_indicator_Ioi_exp_neg {a : ℝ} (ha : 0 < a) :
    Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-a * t))) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).integrable_indicator measurableSet_Ioi

private theorem integrable_indicator_Ici_exp_neg {a : ℝ} (ha : 0 < a) :
    Integrable ((Set.Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-a * t))) volume :=
  ((integrableOn_Ici_iff_integrableOn_Ioi).2
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0)).integrable_indicator measurableSet_Ici

private theorem indicator_univ_pi_prod {ι : Type*} [Fintype ι] {S : ι → Set ℝ}
    (f : ι → ℝ → ℝ) (w : ι → ℝ) :
    (Set.pi Set.univ S).indicator (fun u ↦ ∏ i, f i (u i)) w =
      ∏ i, (S i).indicator (f i) (w i) := by
  by_cases hw : w ∈ Set.pi Set.univ S
  · rw [Set.indicator_of_mem hw]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hw i (Set.mem_univ i)) _).symm
  · rw [Set.indicator_of_notMem hw]
    simp only [Set.mem_univ_pi, not_forall] at hw; obtain ⟨i₀, hi₀⟩ := hw
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

/-- First half of `eq:cfwfvol`: the universal wavefunction integrand $\psi_G(x, y)$ coincides
with the canonical function $\Omega((x, y), \mathcal{P}_G)$. -/
theorem wavefunctionIntegrand_eq_canonicalFunction [Fintype V] [Fintype E]
    {G : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand G x y = canonicalFunction G (Sum.elim x y) := by
  classical
  let uOf : E → V := fun e ↦ (G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)).choose
  let vOf : E → V := fun e ↦
    (G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)).choose_spec.choose
  have hlinkOf : ∀ e : E, G.IsLink e (uOf e) (vOf e) := fun e ↦
    (G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)).choose_spec.choose_spec
  let fiber : (V → ℝ) → Set (E → ℝ) := fun t ↦
    Set.pi Set.univ fun e ↦ Set.Icc |t (uOf e) - t (vOf e)| (t (uOf e) + t (vOf e))
  let D_closed : Set ((V → ℝ) × (E → ℝ)) := {p | (∀ s, 0 ≤ p.1 s) ∧ p.2 ∈ fiber p.1}
  let D_open : Set ((V → ℝ) × (E → ℝ)) :=
    {p | p.1 ∈ positiveOrthant V} ∩
      ⋂ e : E, {p | |p.1 (uOf e) - p.1 (vOf e)| ≤ p.2 e} ∩
        {p | p.2 e ≤ p.1 (uOf e) + p.1 (vOf e)}
  have hD_open_mem : ∀ t w, (t, w) ∈ D_open ↔ t ∈ positiveOrthant V ∧ w ∈ fiber t := by
    intro t w; simp [D_open, fiber, Set.mem_Icc, Pi.le_def, forall_and]
  let eqv := (MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ E ↦ ℝ)).symm
  have hmp : MeasurePreserving eqv volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : V ⊕ E ↦ ℝ)
  have hpre : eqv ⁻¹' dualCone G = D_closed := by
    ext ⟨t, w⟩; change Sum.elim t w ∈ dualCone G ↔ (t, w) ∈ D_closed
    rw [mem_dualCone_iff G hnoIso]
    simp only [D_closed, fiber, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, Sum.elim_inl,
      Sum.elim_inr]
    refine and_congr_right fun _ ↦ ⟨fun h e ↦ h e (uOf e) (vOf e) (hlinkOf e), fun h e u v hl ↦ ?_⟩
    rcases hl.eq_and_eq_or_eq_and_eq (hlinkOf e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h e
    · rw [abs_sub_comm, add_comm]; exact h e
  have hmeas_open : MeasurableSet D_open :=
    (measurable_fst (measurableSet_positiveOrthant V)).inter <|
      MeasurableSet.iInter fun _ ↦
        (measurableSet_le (by fun_prop) (by fun_prop)).inter
          (measurableSet_le (by fun_prop) (by fun_prop))
  have hae : D_closed =ᵐ[volume] D_open := by
    have hsub : D_open ⊆ D_closed := fun ⟨t, w⟩ h ↦
      let ⟨ht, hw⟩ := (hD_open_mem t w).1 h; ⟨fun s ↦ (ht s).le, hw⟩
    have hdiff : D_closed \ D_open ⊆ (⋃ s : V, {t : V → ℝ | t s = 0}) ×ˢ Set.univ := by
      rintro ⟨t, w⟩ ⟨⟨ht0, hw⟩, hnot⟩
      refine ⟨?_, trivial⟩
      by_contra hall; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hall
      exact hnot ((hD_open_mem t w).2 ⟨fun s ↦ lt_of_le_of_ne (ht0 s) (Ne.symm (hall s)), hw⟩)
    have hnullV : (volume : Measure (V → ℝ)) (⋃ s : V, {t : V → ℝ | t s = 0}) = 0 := by
      refine measure_iUnion_null fun s ↦ ?_
      have h_eq : {t : V → ℝ | t s = 0} =
          ((LinearMap.ker (LinearMap.proj (R := ℝ) s) : Submodule ℝ (V → ℝ)) : Set (V → ℝ)) := by
        ext t; rfl
      rw [h_eq]
      refine Measure.addHaar_submodule volume _ fun htop ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_
      exact (htop.symm ▸ Submodule.mem_top :
        (fun _ : V ↦ (1 : ℝ)) ∈ LinearMap.ker (LinearMap.proj (R := ℝ) s))
    have hnull : (volume : Measure ((V → ℝ) × (E → ℝ))) (D_closed \ D_open) = 0 :=
      measure_mono_null hdiff (by rw [Measure.volume_eq_prod, Measure.prod_prod, hnullV, zero_mul])
    exact ae_eq_set.2 ⟨hnull, by rw [Set.sdiff_eq_empty.2 hsub]; exact measure_empty⟩
  let F : (V → ℝ) × (E → ℝ) → ℝ := fun p ↦
    (∏ s : V, Real.exp (-x s * p.1 s)) * (∏ e : E, Real.exp (-y e * p.2 e))
  have hF_eq : ∀ p : (V → ℝ) × (E → ℝ), Real.exp (-dotLinear (eqv p) (Sum.elim x y)) = F p := by
    rintro ⟨t, w⟩; change Real.exp (-dotLinear (Sum.elim t w) (Sum.elim x y)) = F (t, w)
    rw [dotLinear_apply, Fintype.sum_sum_type, neg_add, Real.exp_add]
    simp only [F, Sum.elim_inl, Sum.elim_inr, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : Integrable (D_open.indicator F) volume := by
    let g₁ : (V → ℝ) → ℝ := fun t ↦
      ∏ s : V, (Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-x s * r)) (t s)
    let g₂ : (E → ℝ) → ℝ := fun w ↦
      ∏ e : E, (Set.Ici (0 : ℝ)).indicator (fun r ↦ Real.exp (-y e * r)) (w e)
    have hdom : Integrable (fun p : (V → ℝ) × (E → ℝ) ↦ g₁ p.1 * g₂ p.2) volume := by
      rw [Measure.volume_eq_prod]
      exact Integrable.mul_prod
        (by rw [volume_pi]; exact Integrable.fintype_prod fun s ↦
          integrable_indicator_Ioi_exp_neg (hx s))
        (by rw [volume_pi]; exact Integrable.fintype_prod fun e ↦
          integrable_indicator_Ici_exp_neg (hy e))
    refine hdom.mono' ((Continuous.measurable (by fun_prop)).indicator hmeas_open
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun ⟨t, w⟩ ↦ ?_)
    by_cases hp : (t, w) ∈ D_open
    · have ⟨ht, hw⟩ := (hD_open_mem t w).1 hp
      rw [Set.indicator_of_mem hp, Real.norm_of_nonneg
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
        show g₁ t = ∏ s : V, Real.exp (-x s * t s) from
          Finset.prod_congr rfl fun s _ ↦ Set.indicator_of_mem (ht s) _,
        show g₂ w = ∏ e : E, Real.exp (-y e * w e) from
          Finset.prod_congr rfl fun e _ ↦
            Set.indicator_of_mem (le_trans (abs_nonneg _) (hw e (Set.mem_univ e)).1) _]
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
        (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
  have h_int_eq : ∫ W in dualCone G, Real.exp (-dotLinear W (Sum.elim x y)) =
      (2 : ℝ) ^ Fintype.card E * wavefunctionIntegrand G x y := by
    rw [← hmp.setIntegral_preimage_emb eqv.measurableEmbedding, hpre]
    simp_rw [hF_eq]
    rw [setIntegral_congr_set hae, ← integral_indicator hmeas_open, Measure.volume_eq_prod,
      integral_prod _ hint]
    have hinner : ∀ t : V → ℝ, (∫ w : E → ℝ, D_open.indicator F (t, w)) =
        (positiveOrthant V).indicator (fun t ↦ (2 : ℝ) ^ Fintype.card E *
          ((∏ s : V, Real.exp (-x s * t s)) * (∏ e : E, edgePropagator G y t e))) t := by
      intro t
      by_cases ht : t ∈ positiveOrthant V
      · rw [Set.indicator_of_mem ht]
        have hind : (fun w : E → ℝ ↦ D_open.indicator F (t, w)) =
            fun w ↦ (∏ s : V, Real.exp (-x s * t s)) *
              ∏ e : E, (Set.Icc |t (uOf e) - t (vOf e)| (t (uOf e) + t (vOf e))).indicator
                (fun r ↦ Real.exp (-y e * r)) (w e) := by
          ext w; rw [← indicator_univ_pi_prod]
          by_cases hw : w ∈ fiber t
          · rw [Set.indicator_of_mem ((hD_open_mem t w).2 ⟨ht, hw⟩), Set.indicator_of_mem hw]
          · rw [Set.indicator_of_notMem (fun h ↦ hw ((hD_open_mem t w).1 h).2),
              Set.indicator_of_notMem hw, mul_zero]
        rw [hind, integral_const_mul, integral_fintype_prod_volume_eq_prod]
        have heach : ∀ e : E, (∫ r,
              (Set.Icc |t (uOf e) - t (vOf e)| (t (uOf e) + t (vOf e))).indicator
                (fun r ↦ Real.exp (-y e * r)) r) = 2 * edgePropagator G y t e := fun e ↦ by
          rw [integral_indicator measurableSet_Icc,
            integral_Icc_exp_neg_eq_two_bulkPropagator (hy e) (ht (uOf e)).le (ht (vOf e)).le,
            edgePropagator_of_isLink (hlinkOf e)]
        simp_rw [heach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
      · rw [Set.indicator_of_notMem ht]
        have hzero : (fun w : E → ℝ ↦ D_open.indicator F (t, w)) = 0 := by
          ext w; exact Set.indicator_of_notMem (fun h ↦ ht ((hD_open_mem t w).1 h).1) _
        rw [hzero]; simp
    simp_rw [hinner]
    rw [integral_indicator (measurableSet_positiveOrthant V), integral_const_mul,
      wavefunctionIntegrand_eq_of_edgeSet_univ hE]
  rw [canonicalFunction_def, h_int_eq, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

private theorem integral_Ioi_pow_mul_exp_neg (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-r) = (Nat.factorial n : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1)
    (by positivity) zero_lt_one
  have hcongr : ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (((n : ℝ) + 1) - 1) * Real.exp (-(1 * r)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]
  rw [hcongr, h, div_one, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial]

private theorem measurableSet_dualCone [Fintype V] [Fintype E] (G : Graph V E) :
    MeasurableSet (dualCone G) := by
  have heq : dualCone G = ⋂ z ∈ polytopeVertices G, {W | 0 ≤ dotLinear W z} := by
    ext W; simp [mem_dualCone_iff_vertices]
  rw [heq]; refine (isClosed_biInter fun z _ ↦ isClosed_le continuous_const ?_).measurableSet
  simp only [dotLinear_apply]; fun_prop

/-- Second half of `eq:cfwfvol`: the canonical function $\Omega((x, y), \mathcal{P}_G)$ equals
the normalized volume $\mathrm{Vol}(\tilde{\mathcal{P}}_G)$ of the dual cosmological polytope. -/
theorem canonicalFunction_eq_dualPolytopeVolume [Fintype V] [Fintype E]
    {G : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction G (Sum.elim x y) = dualPolytopeVolume G (Sum.elim x y) := by
  classical
  let Y : V ⊕ E → ℝ := Sum.elim x y
  have hYpos : ∀ i : V ⊕ E, 0 < Y i := fun i ↦ by
    cases i with | inl s => exact hx s | inr e => exact hy e
  have hWnonneg : ∀ W ∈ dualCone G, ∀ i : V ⊕ E, 0 ≤ W i := fun W hW i ↦ by
    cases i with
    | inl s => exact ((mem_dualCone_iff G hnoIso W).1 hW).1 s
    | inr e => exact dualCone_nonneg_edge hE hnoIso hW e
  have hWY_nonneg : ∀ W ∈ dualCone G, 0 ≤ dotLinear W Y := fun W hW ↦ by
    rw [dotLinear_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hWnonneg W hW i) (hYpos i).le
  have hintW : IntegrableOn (fun W ↦ Real.exp (-dotLinear W Y)) (dualCone G) volume := by
    have hdom : Integrable (fun W : V ⊕ E → ℝ ↦ ∏ i : V ⊕ E,
        (Set.Ici (0 : ℝ)).indicator (fun r ↦ Real.exp (-Y i * r)) (W i)) volume := by
      rw [volume_pi]
      exact Integrable.fintype_prod fun i ↦ integrable_indicator_Ici_exp_neg (hYpos i)
    rw [← integrable_indicator_iff (measurableSet_dualCone G)]
    have hmeasF : Measurable (fun W : V ⊕ E → ℝ ↦ Real.exp (-dotLinear W Y)) := by
      simp only [dotLinear_apply]; fun_prop
    refine hdom.mono' (hmeasF.indicator (measurableSet_dualCone G)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W ↦ ?_)
    by_cases hW : W ∈ dualCone G
    · rw [Set.indicator_of_mem hW, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hrhs :
          (∏ i : V ⊕ E, (Set.Ici (0 : ℝ)).indicator (fun r ↦ Real.exp (-Y i * r)) (W i)) =
            Real.exp (-dotLinear W Y) := by
        rw [Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hWnonneg W hW i) _,
          ← Real.exp_sum, dotLinear_apply, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrhs]
    · rw [Set.indicator_of_notMem hW, norm_zero]
      exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  let S : Set ((V ⊕ E → ℝ) × ℝ) :=
    {p | p.1 ∈ dualCone G} ∩ ({p | 0 < p.2} ∩ {p | dotLinear p.1 Y ≤ p.2})
  have hS_mem : ∀ W r, (W, r) ∈ S ↔ W ∈ dualCone G ∧ 0 < r ∧ dotLinear W Y ≤ r :=
    fun _ _ ↦ Iff.rfl
  have hmeasS : MeasurableSet S := by
    refine (measurable_fst (measurableSet_dualCone G)).inter
      ((measurableSet_lt measurable_const measurable_snd).inter ?_)
    have hdot : Measurable (fun p : (V ⊕ E → ℝ) × ℝ ↦ dotLinear p.1 Y) := by
      simp only [dotLinear_apply]; fun_prop
    exact measurableSet_le hdot measurable_snd
  let G_prod : (V ⊕ E → ℝ) × ℝ → ℝ := S.indicator fun p ↦ Real.exp (-p.2)
  have hslice_eq : ∀ W : V ⊕ E → ℝ, (fun r : ℝ ↦ G_prod (W, r)) =ᵐ[volume]
      if W ∈ dualCone G then (Set.Ioi (dotLinear W Y)).indicator (fun r ↦ Real.exp (-r))
      else 0 := by
    intro W
    by_cases hW : W ∈ dualCone G
    · simp only [hW, ite_true]
      have h0 : 0 ≤ dotLinear W Y := hWY_nonneg W hW
      have hset : {r : ℝ | (W, r) ∈ S} =ᵐ[volume] Set.Ioi (dotLinear W Y) := by
        by_cases hpos : 0 < dotLinear W Y
        · have heq : {r : ℝ | (W, r) ∈ S} = Set.Ici (dotLinear W Y) := by
            ext r; simp only [Set.mem_ofPred_eq, hS_mem, hW, true_and, Set.mem_Ici]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le hpos h, h⟩⟩
          rw [heq]; exact Ioi_ae_eq_Ici.symm
        · have heq0 : dotLinear W Y = 0 := le_antisymm (not_lt.1 hpos) h0
          have heq : {r : ℝ | (W, r) ∈ S} = Set.Ioi 0 := by
            ext r; simp only [Set.mem_ofPred_eq, hS_mem, hW, heq0, true_and, Set.mem_Ioi]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩
          rw [heq, heq0]
      filter_upwards [hset] with r hr
      simp only [G_prod, Set.indicator, Set.mem_Ioi] at hr ⊢
      simp [hr]
    · simp only [hW, ite_false]
      exact Filter.Eventually.of_forall fun r ↦
        Set.indicator_of_notMem (fun h ↦ hW ((hS_mem W r).1 h).1) _
  have hint_prod : Integrable G_prod (volume.prod volume) := by
    rw [integrable_prod_iff ((Continuous.measurable (by fun_prop)).indicator hmeasS
      |>.aestronglyMeasurable)]
    refine ⟨Filter.Eventually.of_forall fun W ↦ Integrable.congr ?_ (hslice_eq W).symm, ?_⟩
    · by_cases hW : W ∈ dualCone G
      · simp only [hW, ite_true]
        exact (integrableOn_exp_neg_Ioi (dotLinear W Y)).integrable_indicator measurableSet_Ioi
      · simp only [hW, ite_false]; exact integrable_zero _ _ _
    · have hnorm_eq : (fun W ↦ ∫ r, ‖G_prod (W, r)‖) =
          (dualCone G).indicator (fun W ↦ Real.exp (-dotLinear W Y)) := by
        ext W
        have hn : ∀ r, ‖G_prod (W, r)‖ = G_prod (W, r) := fun _ ↦
          Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
        simp_rw [hn]; rw [integral_congr_ae (hslice_eq W)]
        by_cases hW : W ∈ dualCone G
        · simp [hW, integral_indicator measurableSet_Ioi, integral_exp_Iic]
        · simp [hW]
      rw [hnorm_eq, integrable_indicator_iff (measurableSet_dualCone G)]; exact hintW
  have hlhs : ∫ W in dualCone G, Real.exp (-dotLinear W Y) =
      ∫ p, G_prod p ∂(volume.prod volume) := by
    rw [integral_prod _ hint_prod, ← integral_indicator (measurableSet_dualCone G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only; rw [integral_congr_ae (hslice_eq W)]
    by_cases hW : W ∈ dualCone G
    · simp [hW, integral_indicator measurableSet_Ioi, integral_exp_Iic]
    · simp [hW]
  have hrhs : ∫ p, G_prod p ∂(volume.prod volume) =
      (Nat.factorial (Fintype.card V + Fintype.card E) : ℝ) *
        Measure.real volume (dualPolytopeSublevel G Y) := by
    rw [integral_prod_symm _ hint_prod]
    have hslice_r : ∀ r : ℝ, (∫ W : V ⊕ E → ℝ, G_prod (W, r)) =
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦
          (r ^ (Fintype.card V + Fintype.card E) * Real.exp (-r)) *
            Measure.real volume (dualPolytopeSublevel G Y)) r := by
      intro r
      by_cases hr : 0 < r
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hr)]
        have hsetW : {W : V ⊕ E → ℝ | (W, r) ∈ S} = r • dualPolytopeSublevel G Y := by
          ext W
          simp only [Set.mem_ofPred_eq, hS_mem, hr, true_and,
            Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_dualPolytopeSublevel_iff,
            mem_dualCone_iff_vertices]
          have hdot_inv : ∀ Z, dotLinear (r⁻¹ • W) Z = r⁻¹ * dotLinear W Z := fun Z ↦ by
            simp only [dotLinear_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
          refine ⟨fun ⟨hW, hle⟩ ↦ ⟨fun z hz ↦ ?_, ?_⟩, fun ⟨hW, hle⟩ ↦ ⟨fun z hz ↦ ?_, ?_⟩⟩
          · rw [hdot_inv]; exact mul_nonneg (inv_nonneg.2 hr.le) (hW z hz)
          · rw [hdot_inv, inv_mul_le_iff₀ hr, mul_one]; exact hle
          · have h := mul_nonneg hr.le (hW z hz)
            rwa [hdot_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h
          · rwa [hdot_inv, inv_mul_le_iff₀ hr, mul_one] at hle
        have hfun : (fun W : V ⊕ E → ℝ ↦ G_prod (W, r)) =
            (r • dualPolytopeSublevel G Y).indicator (fun _ ↦ Real.exp (-r)) := by
          ext W; rw [← hsetW]; rfl
        have hm_sub : MeasurableSet (r • dualPolytopeSublevel G Y) := by
          rw [← hsetW]
          have h_eq_inter : {W : V ⊕ E → ℝ | (W, r) ∈ S} =
              dualCone G ∩ ({W | 0 < r} ∩ {W | dotLinear W Y ≤ r}) := rfl
          rw [h_eq_inter]
          refine (measurableSet_dualCone G).inter (MeasurableSet.const _ |>.inter ?_)
          simp only [dotLinear_apply]; exact measurableSet_le (by fun_prop) measurable_const
        rw [hfun, integral_indicator hm_sub, setIntegral_const, smul_eq_mul]
        simp only [Measure.real, Measure.addHaar_smul_of_nonneg volume hr.le, Module.finrank_pi,
          Fintype.card_sum, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
        ring
      · rw [Set.indicator_of_notMem hr]
        have hzero : (fun W : V ⊕ E → ℝ ↦ G_prod (W, r)) = 0 := by
          ext W; exact Set.indicator_of_notMem (fun h ↦ hr ((hS_mem W r).1 h).2.1) _
        rw [hzero]; simp
    simp_rw [hslice_r]
    rw [integral_indicator measurableSet_Ioi, integral_mul_const, integral_Ioi_pow_mul_exp_neg]
  rw [canonicalFunction_def, hlhs, hrhs, dualPolytopeVolume_def]; ring

end WavefunctionAndCanonicalFunction

section SimplicialConeAndSubdivision

variable {V E : Type*}

/-- The open simplicial cone generated by positive linear combinations of a finite family of
rays `B : κ → (ι → ℝ)`. -/
def simplicialCone {κ ι : Type*} [Fintype κ] (B : κ → (ι → ℝ)) : Set (ι → ℝ) :=
  {W | ∃ c : κ → ℝ, (∀ i, 0 < c i) ∧ W = ∑ i, c i • B i}

theorem simplicialCone_def {κ ι : Type*} [Fintype κ] (B : κ → (ι → ℝ)) :
    simplicialCone B = {W | ∃ c : κ → ℝ, (∀ i, 0 < c i) ∧ W = ∑ i, c i • B i} := by
  unfold simplicialCone; rfl

@[simp]
theorem mem_simplicialCone_iff {κ ι : Type*} [Fintype κ] {B : κ → (ι → ℝ)} {W : ι → ℝ} :
    W ∈ simplicialCone B ↔ ∃ c : κ → ℝ, (∀ i, 0 < c i) ∧ W = ∑ i, c i • B i := Iff.rfl

private def rayLinearMap {ι : Type*} [Fintype ι] (B : ι → (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun c := ∑ i, c i • B i
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, smul_smul]

private theorem det_rayLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → (ι → ℝ)) :
    LinearMap.det (rayLinearMap B) = Matrix.det (Matrix.of B) := by
  have hmat : rayLinearMap B = Matrix.toLin' (Matrix.of B)ᵀ := by
    ext c j
    simp [rayLinearMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hmat, LinearMap.det_toLin', Matrix.det_transpose]

private theorem isOpen_simplicialCone {ι : Type*} [Fintype ι] {B : ι → (ι → ℝ)}
    (hdet : LinearMap.det (rayLinearMap B) ≠ 0) : IsOpen (simplicialCone B) := by
  let e := ((rayLinearMap B).equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph
  have himg : simplicialCone B = e '' positiveOrthant ι := by
    ext W
    simp only [simplicialCone, Set.mem_ofPred_eq, Set.mem_image, mem_positiveOrthant_iff]
    exact ⟨fun ⟨c, hc, hW⟩ ↦ ⟨c, hc, hW.symm⟩, fun ⟨c, hc, hW⟩ ↦ ⟨c, hc, hW.symm⟩⟩
  rw [himg]; refine e.isOpenMap _ ?_
  rw [positiveOrthant_eq_pi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

private theorem indicator_simplicialCone_comp [Fintype V] [Fintype E]
    {B : (V ⊕ E) → (V ⊕ E → ℝ)} (hldet : LinearMap.det (rayLinearMap B) ≠ 0) (Y : V ⊕ E → ℝ) :
    ((simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y)) ∘ rayLinearMap B =
      fun c : V ⊕ E → ℝ ↦
        ∏ i : V ⊕ E, (Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ Real.exp (-dotLinear (B i) Y * r)) (c i) := by
  have hinj : Function.Injective (rayLinearMap B) :=
    ((rayLinearMap B).equivOfDetNeZero hldet).injective
  ext c; simp only [Function.comp_apply]
  rw [← indicator_univ_pi_prod, ← positiveOrthant_eq_pi]
  by_cases hc : c ∈ positiveOrthant (V ⊕ E)
  · have hmem : rayLinearMap B c ∈ simplicialCone B := ⟨c, hc, rfl⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hc, ← Real.exp_sum]
    congr 1
    simp only [rayLinearMap, LinearMap.coe_mk, AddHom.coe_mk, dotLinear_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hnot : rayLinearMap B c ∉ simplicialCone B := fun ⟨_, hc', heq⟩ ↦ hc (hinj heq.symm ▸ hc')
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hc]

private theorem integrableOn_exp_neg_simplicialCone [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    {B : (V ⊕ E) → (V ⊕ E → ℝ)} (hdet : Matrix.det (Matrix.of B) ≠ 0)
    {Y : V ⊕ E → ℝ} (hpos : ∀ i, 0 < dotLinear (B i) Y) :
    IntegrableOn (fun W ↦ Real.exp (-dotLinear W Y)) (simplicialCone B) volume := by
  have hldet : LinearMap.det (rayLinearMap B) ≠ 0 := by rwa [det_rayLinearMap]
  have hmeas_cone : MeasurableSet (simplicialCone B) := (isOpen_simplicialCone hldet).measurableSet
  have hint_c : Integrable (((simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y)) ∘
      rayLinearMap B) volume := by
    rw [indicator_simplicialCone_comp hldet Y, volume_pi]
    exact Integrable.fintype_prod fun i ↦ integrable_indicator_Ioi_exp_neg (hpos i)
  have hm : Measurable ((simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y)) := by
    refine Measurable.indicator ?_ hmeas_cone; simp only [dotLinear_apply]; fun_prop
  have hint_map : Integrable ((simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y))
      (Measure.map (rayLinearMap B) volume) :=
    (integrable_map_measure hm.aestronglyMeasurable
      (LinearMap.continuous_of_finiteDimensional _).aemeasurable).2 hint_c
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hldet] at hint_map
  have hne : ENNReal.ofReal |(LinearMap.det (rayLinearMap B))⁻¹| ≠ 0 := by simp [hldet]
  rwa [integrable_smul_measure hne ENNReal.ofReal_ne_top, integrable_indicator_iff hmeas_cone]
    at hint_map

/-- Laplace integral of $\exp(-W \cdot Y)$ over an open simplicial cone in `V ⊕ E → ℝ`. -/
theorem integral_exp_neg_simplicialCone [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    {B : (V ⊕ E) → (V ⊕ E → ℝ)} (hdet : Matrix.det (Matrix.of B) ≠ 0)
    {Y : V ⊕ E → ℝ} (hpos : ∀ i, 0 < dotLinear (B i) Y) :
    ∫ W in simplicialCone B, Real.exp (-dotLinear W Y) =
      |Matrix.det (Matrix.of B)| / ∏ i, dotLinear (B i) Y := by
  have hldet : LinearMap.det (rayLinearMap B) ≠ 0 := by rwa [det_rayLinearMap]
  have hmeas_cone : MeasurableSet (simplicialCone B) := (isOpen_simplicialCone hldet).measurableSet
  let f := (simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y)
  have hf_meas : Measurable f := by
    refine Measurable.indicator ?_ hmeas_cone; simp only [dotLinear_apply]; fun_prop
  have hmap_eq : ∫ W, f W ∂(Measure.map (rayLinearMap B) volume) =
      (∏ i, dotLinear (B i) Y)⁻¹ := by
    rw [integral_map (LinearMap.continuous_of_finiteDimensional _).aemeasurable
      hf_meas.aestronglyMeasurable]
    change ∫ c, (f ∘ rayLinearMap B) c = _
    rw [indicator_simplicialCone_comp hldet Y, integral_fintype_prod_volume_eq_prod]
    have heach : ∀ i : V ⊕ E,
        (∫ r, (Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-dotLinear (B i) Y * r)) r) =
          (dotLinear (B i) Y)⁻¹ := fun i ↦ by
      rw [integral_indicator measurableSet_Ioi, integral_Ioi_zero_exp_neg_mul (hpos i)]
    simp_rw [heach, Finset.prod_inv_distrib]
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hldet, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, det_rayLinearMap, abs_inv,
    integral_indicator hmeas_cone] at hmap_eq
  rw [div_eq_mul_inv, ← hmap_eq, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hdet), one_mul]

private theorem setIntegral_biUnion_ae {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {C : α → Set X} {f : X → ℝ}
    (hmeas : ∀ j ∈ s, NullMeasurableSet (C j) μ)
    (hdisj : (s : Set α).Pairwise (AEDisjoint μ on C))
    (hint : ∀ j ∈ s, IntegrableOn f (C j) μ) :
    ∫ x in ⋃ j ∈ s, C j, f x ∂μ = ∑ j ∈ s, ∫ x in C j, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    simp only [Finset.coe_insert, Set.pairwise_insert, Finset.forall_mem_insert,
      Finset.set_biUnion_insert] at hmeas hdisj hint ⊢
    have hae_disj : AEDisjoint μ (C a) (⋃ j ∈ s', C j) := by
      change μ (C a ∩ ⋃ j ∈ s', C j) = 0; rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s'.countable_toSet).2 fun j hj ↦
        (hdisj.2 j hj (ne_of_mem_of_not_mem hj ha).symm).1
    rw [setIntegral_union₀ hae_disj (NullMeasurableSet.biUnion s'.countable_toSet hmeas.2)
      hint.1 (integrableOn_finset_iUnion.2 hint.2), Finset.sum_insert ha,
      ih hmeas.2 hdisj.1 hint.2]

/-- Finite cone-subdivision additivity of the canonical function (`eq:canformtr`). -/
theorem canonicalFunction_eq_sum_of_subdivision [Fintype V] [Fintype E]
    {α : Type*} {G : Graph V E} (s : Finset α) (C : α → Set (V ⊕ E → ℝ)) (Y : V ⊕ E → ℝ)
    (hmeas : ∀ j ∈ s, NullMeasurableSet (C j) volume)
    (hdisj : (s : Set α).Pairwise (AEDisjoint volume on C))
    (hcov : (⋃ j ∈ s, C j) =ᵐ[volume] dualCone G)
    (hint : ∀ j ∈ s, IntegrableOn (fun W ↦ Real.exp (-dotLinear W Y)) (C j) volume) :
    canonicalFunction G Y =
      ∑ j ∈ s, ((2 : ℝ) ^ Fintype.card E)⁻¹ * ∫ W in C j, Real.exp (-dotLinear W Y) := by
  rw [canonicalFunction_def, ← setIntegral_congr_set hcov,
    setIntegral_biUnion_ae s hmeas hdisj hint, Finset.mul_sum]

end SimplicialConeAndSubdivision

section ExternalTreeSubdivisionAndRecursion

variable {V E : Type*}

private theorem convexHull_sdiff_singleton_eq_inter {S : Set (V ⊕ E → ℝ)}
    {m_drop m_keep q_mid : V ⊕ E → ℝ} (ψ : (V ⊕ E → ℝ) →ₗ[ℝ] ℝ)
    (hkeep_mem : m_keep ∈ S) (hq_mem : q_mid ∈ convexHull ℝ (S \ {m_drop}))
    (hmid : m_drop + m_keep = (2 : ℝ) • q_mid)
    (hψ_drop : ψ m_drop = 2) (hψ_keep : ψ m_keep = -2)
    (hclass : ∀ z ∈ S, z = m_drop ∨ z = m_keep ∨ ψ z = 0) :
    convexHull ℝ (S \ {m_drop}) = convexHull ℝ S ∩ {z | ψ z ≤ 0} := by
  classical
  have hm_ne : m_drop ≠ m_keep := fun h ↦ by linarith [congrArg ψ h]
  apply Set.Subset.antisymm
  · refine convexHull_min (fun z hz ↦ ⟨subset_convexHull ℝ _ hz.1, ?_⟩)
      ((convex_convexHull ℝ _).inter ?_)
    · change ψ z ≤ 0
      rcases hclass z hz.1 with rfl | rfl | h0
      · exact absurd rfl hz.2
      · linarith
      · linarith
    · intro x hx y hy a b ha hb _
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢; nlinarith
  · rintro z ⟨hzS, hle⟩
    rw [convexHull_eq] at hzS
    rcases hzS with ⟨ι, t, w, p, hw0, hw1, hp, rfl⟩
    have hcm : t.centerMass w p = ∑ i ∈ t, w i • p i := by simp [Finset.centerMass, hw1]
    rw [hcm] at hle ⊢
    let wa : ι → ℝ := fun i ↦ if p i = m_drop then w i else 0
    let wb : ι → ℝ := fun i ↦ if p i = m_keep then w i else 0
    let wc : ι → ℝ := fun i ↦ if p i ≠ m_drop ∧ p i ≠ m_keep then w i else 0
    have hw_split : ∀ i ∈ t, w i = wa i + wb i + wc i := fun i _ ↦ by
      by_cases ha : p i = m_drop
      · simp [wa, wb, wc, ha, hm_ne]
      · by_cases hb : p i = m_keep <;> simp [wa, wb, wc, ha, hb, hm_ne.symm]
    let A := ∑ i ∈ t, wa i; let B := ∑ i ∈ t, wb i; let C := ∑ i ∈ t, wc i
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi ↦ by
      simp only [wa]; split_ifs; exacts [hw0 i hi, le_rfl]
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i hi ↦ by
      simp only [wb]; split_ifs; exacts [hw0 i hi, le_rfl]
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi ↦ by
      simp only [wc]; split_ifs; exacts [hw0 i hi, le_rfl]
    have hABC : A + B + C = 1 := by
      rw [← hw1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ (hw_split i hi).symm
    have hz_decomp : ∑ i ∈ t, w i • p i = A • m_drop + B • m_keep + ∑ i ∈ t, wc i • p i := by
      have ha_s : ∑ i ∈ t, wa i • p i = A • m_drop := by
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [wa]; split_ifs with h <;> simp [h]
      have hb_s : ∑ i ∈ t, wb i • p i = B • m_keep := by
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [wb]; split_ifs with h <;> simp [h]
      rw [← ha_s, ← hb_s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_split i hi, add_smul, add_smul]
    have hAB : A ≤ B := by
      rw [Set.mem_ofPred_eq, hz_decomp, map_add, map_add, map_smul, map_smul, map_sum,
        hψ_drop, hψ_keep, smul_eq_mul, smul_eq_mul] at hle
      have hwc0 : ∑ i ∈ t, ψ (wc i • p i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [map_smul, smul_eq_mul]
        by_cases hci : p i ≠ m_drop ∧ p i ≠ m_keep
        · rcases hclass (p i) (hp i hi) with h | h | h0
          · exact absurd h hci.1
          · exact absurd h hci.2
          · rw [h0, mul_zero]
        · simp [wc, hci]
      linarith
    have hpair : A • m_drop + B • m_keep = (2 * A) • q_mid + (B - A) • m_keep := by
      ext j; have hj := congrFun hmid j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linear_combination A * hj
    have hkeep_hull : m_keep ∈ convexHull ℝ (S \ {m_drop}) :=
      subset_convexHull ℝ _ (Set.mem_sdiff_singleton.2 ⟨hkeep_mem, hm_ne.symm⟩)
    let q₀ := if A + B = 0 then q_mid
      else ((2 * A) / (A + B)) • q_mid + ((B - A) / (A + B)) • m_keep
    have hq₀_mem : q₀ ∈ convexHull ℝ (S \ {m_drop}) := by
      dsimp only [q₀]; split_ifs with h0
      · exact hq_mem
      · have hpos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA0 hB0) (Ne.symm h0)
        exact convex_convexHull ℝ _ hq_mem hkeep_hull (by positivity)
          (div_nonneg (sub_nonneg.2 hAB) hpos.le) (by field_simp; ring)
    have hq₀_eq : (A + B) • q₀ = A • m_drop + B • m_keep := by
      rw [hpair]; dsimp only [q₀]; split_ifs with h0
      · have hA : A = 0 := by linarith
        have hB : B = 0 := by linarith
        simp [hA, hB]
      · ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    rw [hz_decomp, ← hq₀_eq]
    by_cases hC : C = 0
    · have hwc0 : ∀ i ∈ t, wc i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ by
        simp only [wc]; split_ifs; exacts [hw0 i hi, le_rfl]).1 hC
      have hsum0 : ∑ i ∈ t, wc i • p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hwc0 i hi, zero_smul]
      have hAB1 : A + B = 1 := by linarith
      rw [hsum0, add_zero, hAB1, one_smul]; exact hq₀_mem
    · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC)
      let q₁ := ∑ i ∈ t, (wc i / C) • (if p i = m_drop then q_mid else p i)
      have hq₁_mem : q₁ ∈ convexHull ℝ (S \ {m_drop}) := by
        refine (convex_convexHull ℝ _).sum_mem (fun i hi ↦ div_nonneg ?_ hCpos.le) ?_ fun i hi ↦ ?_
        · simp only [wc]; split_ifs; exacts [hw0 i hi, le_rfl]
        · simp only [← Finset.sum_div]; exact div_self hC
        · split_ifs with hm
          · exact hq_mem
          · exact subset_convexHull ℝ _ (Set.mem_sdiff_singleton.2 ⟨hp i hi, hm⟩)
      have hq₁_eq : C • q₁ = ∑ i ∈ t, wc i • p i := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hm : p i = m_drop
        · simp [wc, hm]
        · rw [ite_eq_right hm, smul_smul, mul_div_cancel₀ _ hC]
      rw [← hq₁_eq]
      exact convex_convexHull ℝ _ hq₀_mem hq₁_mem (add_nonneg hA0 hB0) hC0 hABC

private theorem leaf_vertex_diff {G : Graph V E} {e₀ : E} {v₁ v₂ : V}
    (hlink₀ : G.IsLink e₀ v₁ v₂) (hne : v₁ ≠ v₂)
    (hdeg₁ : ∀ e u, G.IsLink e v₁ u → e = e₀ ∧ u = v₂) :
    (edgeMidVertex e₀ v₁ v₂ (Sum.inl v₁) - edgeMidVertex e₀ v₁ v₂ (Sum.inr e₀) = 2) ∧
    (edgeEndVertex e₀ v₂ v₁ (Sum.inl v₁) - edgeEndVertex e₀ v₂ v₁ (Sum.inr e₀) = -2) ∧
    ∀ z ∈ polytopeVertices G,
      z = edgeMidVertex e₀ v₁ v₂ ∨ z = edgeEndVertex e₀ v₂ v₁ ∨
        z (Sum.inl v₁) - z (Sum.inr e₀) = 0 := by
  classical
  refine ⟨by simp [hne]; norm_num, by simp [hne]; norm_num, fun z hz ↦ ?_⟩
  rw [mem_polytopeVertices_iff] at hz
  rcases hz with ⟨e, u, v, hlink, rfl | rfl⟩
  · by_cases he : e = e₀
    · subst he
      rcases hlink.eq_and_eq_or_eq_and_eq hlink₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl (edgeMidVertex_comm e u v)
    · have huv₁ : v₁ ≠ u := fun h ↦ he (hdeg₁ e v (h ▸ hlink)).1
      have hvv₁ : v₁ ≠ v := fun h ↦ he (hdeg₁ e u (h ▸ hlink.symm)).1
      exact Or.inr (Or.inr (by simp [huv₁, hvv₁, Ne.symm he]))
  · by_cases he : e = e₀
    · subst he
      rcases hlink.eq_and_eq_or_eq_and_eq hlink₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (by simp [hne]))
      · exact Or.inr (Or.inl rfl)
    · have huv₁ : v₁ ≠ u := fun h ↦ he (hdeg₁ e v (h ▸ hlink)).1
      have hvv₁ : v₁ ≠ v := fun h ↦ he (hdeg₁ e u (h ▸ hlink.symm)).1
      exact Or.inr (Or.inr (by simp [huv₁, hvv₁, Ne.symm he]))

private theorem leaf_siteVec_mem_both {G : Graph V E} {e₀ : E} {v₁ v₂ : V}
    (hlink₀ : G.IsLink e₀ v₁ v₂) (hne : v₁ ≠ v₂)
    (hdeg₁ : ∀ e u, G.IsLink e v₁ u → e = e₀ ∧ u = v₂)
    (hrem : ∃ e' w, (G.deleteVerts {v₁}).IsLink e' v₂ w) :
    siteVec v₂ ∈ convexHull ℝ (polytopeVertices G \ {edgeMidVertex e₀ v₁ v₂}) ∧
      siteVec v₂ ∈ convexHull ℝ (polytopeVertices G \ {edgeEndVertex e₀ v₂ v₁}) := by
  obtain ⟨e', w, hlink'⟩ := hrem
  rw [Graph.deleteVerts_isLink, Set.mem_singleton_iff, Set.mem_singleton_iff] at hlink'
  obtain ⟨hlinkG, _, hwne⟩ := hlink'
  have he' : e' ≠ e₀ := by
    intro h; subst h
    rcases hlinkG.eq_and_eq_or_eq_and_eq hlink₀ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne h1.symm
    · exact hwne h2
  have ⟨hm1, hm2, _⟩ := leaf_vertex_diff hlink₀ hne hdeg₁
  have hvv₁ : v₁ ≠ w := Ne.symm hwne
  have h0_mid : edgeMidVertex e' v₂ w (Sum.inl v₁) - edgeMidVertex e' v₂ w (Sum.inr e₀) = 0 := by
    classical simp [hne, hvv₁, he'.symm]
  have h0_end : edgeEndVertex e' v₂ w (Sum.inl v₁) - edgeEndVertex e' v₂ w (Sum.inr e₀) = 0 := by
    classical simp [hne, hvv₁, he'.symm]
  rw [← midpoint_edgeMid_edgeEnd e' v₂ w]
  refine ⟨convex_convexHull ℝ _
      (subset_convexHull ℝ _ (Set.mem_sdiff_singleton.2 ⟨edgeMidVertex_mem_polytopeVertices hlinkG,
        fun h ↦ by linarith [congrArg (fun f ↦ f (Sum.inl v₁) - f (Sum.inr e₀)) h]⟩))
      (subset_convexHull ℝ _ (Set.mem_sdiff_singleton.2 ⟨edgeEndVertex_mem_polytopeVertices hlinkG,
        fun h ↦ by linarith [congrArg (fun f ↦ f (Sum.inl v₁) - f (Sum.inr e₀)) h]⟩))
      (by norm_num) (by norm_num) (by norm_num),
    convex_convexHull ℝ _
      (subset_convexHull ℝ _ (Set.mem_sdiff_singleton.2 ⟨edgeMidVertex_mem_polytopeVertices hlinkG,
        fun h ↦ by linarith [congrArg (fun f ↦ f (Sum.inl v₁) - f (Sum.inr e₀)) h]⟩))
      (subset_convexHull ℝ _ (Set.mem_sdiff_singleton.2 ⟨edgeEndVertex_mem_polytopeVertices hlinkG,
        fun h ↦ by linarith [congrArg (fun f ↦ f (Sum.inl v₁) - f (Sum.inr e₀)) h]⟩))
      (by norm_num) (by norm_num) (by norm_num)⟩

private def coordDiffLinear (i j : V ⊕ E) : (V ⊕ E → ℝ) →ₗ[ℝ] ℝ where
  toFun z := z i - z j
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Left half-space characterization of the external-tree subdivision polytope
$\mathcal{P}_G^{(1)}$. -/
theorem leafSubdivision_left_eq {G : Graph V E} {e₀ : E} {v₁ v₂ : V}
    (hlink₀ : G.IsLink e₀ v₁ v₂) (hne : v₁ ≠ v₂)
    (hdeg₁ : ∀ e u, G.IsLink e v₁ u → e = e₀ ∧ u = v₂)
    (hrem : ∃ e' w, (G.deleteVerts {v₁}).IsLink e' v₂ w) :
    convexHull ℝ (polytopeVertices G \ {edgeMidVertex e₀ v₁ v₂}) =
      cosmologicalPolytope G ∩ {z | z (Sum.inl v₁) ≤ z (Sum.inr e₀)} := by
  have ⟨hm1, hm2, hclass⟩ := leaf_vertex_diff hlink₀ hne hdeg₁
  have ⟨hsite₁, _⟩ := leaf_siteVec_mem_both hlink₀ hne hdeg₁ hrem
  have hmid : edgeMidVertex e₀ v₁ v₂ + edgeEndVertex e₀ v₂ v₁ = (2 : ℝ) • siteVec v₂ := by
    have h := midpoint_edgeMid_edgeEnd e₀ v₂ v₁; rw [edgeMidVertex_comm] at h
    ext j; have hj := congrFun h j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
  have h := convexHull_sdiff_singleton_eq_inter
    (coordDiffLinear (Sum.inl v₁) (Sum.inr e₀))
    (edgeEndVertex_mem_polytopeVertices hlink₀.symm) hsite₁ hmid hm1 hm2 hclass
  rw [h, cosmologicalPolytope_def]
  congr 1; ext z; change z (Sum.inl v₁) - z (Sum.inr e₀) ≤ 0 ↔ _; exact sub_nonpos

/-- Right half-space characterization of the external-tree subdivision polytope
$\mathcal{P}_G^{(2)}$. -/
theorem leafSubdivision_right_eq {G : Graph V E} {e₀ : E} {v₁ v₂ : V}
    (hlink₀ : G.IsLink e₀ v₁ v₂) (hne : v₁ ≠ v₂)
    (hdeg₁ : ∀ e u, G.IsLink e v₁ u → e = e₀ ∧ u = v₂)
    (hrem : ∃ e' w, (G.deleteVerts {v₁}).IsLink e' v₂ w) :
    convexHull ℝ (polytopeVertices G \ {edgeEndVertex e₀ v₂ v₁}) =
      cosmologicalPolytope G ∩ {z | z (Sum.inr e₀) ≤ z (Sum.inl v₁)} := by
  have ⟨hm1, hm2, hclass⟩ := leaf_vertex_diff hlink₀ hne hdeg₁
  have ⟨_, hsite₂⟩ := leaf_siteVec_mem_both hlink₀ hne hdeg₁ hrem
  have hmid : edgeEndVertex e₀ v₂ v₁ + edgeMidVertex e₀ v₁ v₂ = (2 : ℝ) • siteVec v₂ := by
    have h := midpoint_edgeMid_edgeEnd e₀ v₂ v₁; rw [edgeMidVertex_comm] at h
    ext j; have hj := congrFun h j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
  have h := convexHull_sdiff_singleton_eq_inter
    (coordDiffLinear (Sum.inr e₀) (Sum.inl v₁))
    (edgeMidVertex_mem_polytopeVertices hlink₀) hsite₂ hmid
    (by change edgeEndVertex e₀ v₂ v₁ (Sum.inr e₀) - edgeEndVertex e₀ v₂ v₁ (Sum.inl v₁) = 2
        linarith)
    (by change edgeMidVertex e₀ v₁ v₂ (Sum.inr e₀) - edgeMidVertex e₀ v₁ v₂ (Sum.inl v₁) = -2
        linarith)
    (fun z hz ↦ (hclass z hz).elim (fun h ↦ Or.inr (Or.inl h))
      (fun h ↦ h.elim Or.inl fun h0 ↦ Or.inr (Or.inr
        (by change z (Sum.inr e₀) - z (Sum.inl v₁) = 0; linarith))))
  rw [h, cosmologicalPolytope_def]
  congr 1; ext z; change z (Sum.inr e₀) - z (Sum.inl v₁) ≤ 0 ↔ _; exact sub_nonpos

/-- Polytope subdivision along an external tree edge `e₀ = (v₁, v₂)` (`eq:CFsum`,
`CP_CR.tex:699-782`): $\mathcal{P}_G = \mathcal{P}_G^{(1)} \cup \mathcal{P}_G^{(2)}$. -/
theorem cosmologicalPolytope_eq_union_leafSubdivision {G : Graph V E} {e₀ : E} {v₁ v₂ : V}
    (hlink₀ : G.IsLink e₀ v₁ v₂) (hne : v₁ ≠ v₂)
    (hdeg₁ : ∀ e u, G.IsLink e v₁ u → e = e₀ ∧ u = v₂)
    (hrem : ∃ e' w, (G.deleteVerts {v₁}).IsLink e' v₂ w) :
    cosmologicalPolytope G =
      convexHull ℝ (polytopeVertices G \ {edgeMidVertex e₀ v₁ v₂}) ∪
        convexHull ℝ (polytopeVertices G \ {edgeEndVertex e₀ v₂ v₁}) := by
  rw [leafSubdivision_left_eq hlink₀ hne hdeg₁ hrem,
    leafSubdivision_right_eq hlink₀ hne hdeg₁ hrem]
  ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun hz ↦ (le_total (z (Sum.inl v₁)) (z (Sum.inr e₀))).elim
    (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Reduced graph $\mathcal{G}'$ obtained by deleting a degree-1 leaf site `v₁` and its incident
edge `e₀`. -/
def leafDeletedGraph (G : Graph V E) (v₁ : V) (e₀ : E) :
    Graph {v : V // v ≠ v₁} {e : E // e ≠ e₀} where
  vertexSet := {v | v.1 ∈ V(G)}
  edgeSet := {e | ∃ u v : {v : V // v ≠ v₁}, G.IsLink e.1 u.1 v.1}
  IsLink e u v := G.IsLink e.1 u.1 v.1
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (h1.left_eq_or_eq h2).imp Subtype.ext Subtype.ext
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ h := h.left_mem

@[simp]
theorem leafDeletedGraph_isLink (G : Graph V E) (v₁ : V) (e₀ : E)
    (e : {e : E // e ≠ e₀}) (u v : {v : V // v ≠ v₁}) :
    (leafDeletedGraph G v₁ e₀).IsLink e u v ↔ G.IsLink e.1 u.1 v.1 := by
  unfold leafDeletedGraph; rfl

/-- Site-weight function on `{v : V // v ≠ v₁}` shifting `x v₂` by `δ` (`CP_CR.tex:785-824`). -/
noncomputable def leafShiftWeights (v₁ v₂ : V) (x : V → ℝ) (δ : ℝ)
    (s : {v : V // v ≠ v₁}) : ℝ := by
  classical
  exact x s.1 + if s.1 = v₂ then δ else 0

theorem leafShiftWeights_def (v₁ v₂ : V) [DecidableEq V] (x : V → ℝ) (δ : ℝ) :
    leafShiftWeights v₁ v₂ x δ = fun s : {v : V // v ≠ v₁} ↦
      x s.1 + if s.1 = v₂ then δ else 0 := by
  ext s
  unfold leafShiftWeights
  by_cases h : s.1 = v₂ <;> simp [h]

@[simp]
theorem leafShiftWeights_apply (v₁ v₂ : V) (x : V → ℝ) (δ : ℝ) (s : {v : V // v ≠ v₁})
    [Decidable (s.1 = v₂)] :
    leafShiftWeights v₁ v₂ x δ s = x s.1 + if s.1 = v₂ then δ else 0 := by
  unfold leafShiftWeights
  by_cases h : s.1 = v₂ <;> simp [h]

private theorem bulkPropagator_bounds {y a b : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ bulkPropagator y a b ∧ bulkPropagator y a b ≤ (2 * y)⁻¹ := by
  rw [bulkPropagator_def]
  have hab : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
  have hle1 : Real.exp (-y * (a + b)) ≤ Real.exp (-y * |a - b|) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hle2 : Real.exp (-y * |a - b|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (a - b)])
  refine ⟨div_nonneg (sub_nonneg.2 hle1) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.exp_pos (-y * (a + b)), mul_inv_cancel₀ (by positivity : 2 * y ≠ 0)]

private theorem integrableOn_wavefunction [Fintype V] [Fintype E]
    {G : Graph V E} (hE : E(G) = Set.univ) {x : V → ℝ} {y : E → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    IntegrableOn (fun t : V → ℝ ↦
      (∏ s : V, Real.exp (-x s * t s)) * (∏ e : E, edgePropagator G y t e))
      (positiveOrthant V) volume := by
  let C : ℝ := ∏ e : E, (2 * y e)⁻¹
  have hdom : Integrable (fun t : V → ℝ ↦
      C * ∏ s : V, (Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-x s * r)) (t s)) volume := by
    refine Integrable.const_mul ?_ C
    rw [volume_pi]; exact Integrable.fintype_prod fun s ↦ integrable_indicator_Ioi_exp_neg (hx s)
  rw [← integrable_indicator_iff (measurableSet_positiveOrthant V)]
  have hmeas_edge : ∀ e ∈ (Finset.univ : Finset E),
      Measurable (fun t : V → ℝ ↦ edgePropagator G y t e) := by
    intro e _
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    simp_rw [edgePropagator_of_isLink hlink, bulkPropagator_def]; fun_prop
  have hm : Measurable (fun t : V → ℝ ↦ (∏ s : V, Real.exp (-x s * t s)) *
      (∏ e : E, edgePropagator G y t e)) :=
    Measurable.mul (Finset.measurable_prod _ fun _ _ ↦ by fun_prop)
      (Finset.measurable_prod _ hmeas_edge)
  refine hdom.mono' (hm.indicator (measurableSet_positiveOrthant V)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ positiveOrthant V
  · rw [Set.indicator_of_mem ht]
    have hpe_nonneg : ∀ e ∈ (Finset.univ : Finset E), 0 ≤ edgePropagator G y t e := by
      intro e _
      obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
      rw [edgePropagator_of_isLink hlink]
      exact (bulkPropagator_bounds (hy e) (ht u).le (ht v).le).1
    have hpe_le : (∏ e : E, edgePropagator G y t e) ≤ C := by
      refine Finset.prod_le_prod₀ hpe_nonneg fun e _ ↦ ?_
      obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
      rw [edgePropagator_of_isLink hlink]
      exact (bulkPropagator_bounds (hy e) (ht u).le (ht v).le).2
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.prod_nonneg hpe_nonneg)),
      Finset.prod_congr rfl fun s _ ↦ Set.indicator_of_mem (ht s) _, mul_comm]
    exact mul_le_mul_of_nonneg_right hpe_le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun e _ ↦ inv_nonneg.2 (mul_nonneg zero_le_two (hy e).le))
      (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)

private theorem integral_Ioi_exp_mul_bulkPropagator
    {x₁ y₀ t₂ : ℝ} (hx₁ : 0 < x₁) (hy₀ : 0 < y₀) (ht₂ : 0 < t₂) (hyx : y₀ ≠ x₁) :
    ∫ t₁ in Set.Ioi (0 : ℝ), Real.exp (-x₁ * t₁) * bulkPropagator y₀ t₁ t₂ =
      (Real.exp (-x₁ * t₂) - Real.exp (-y₀ * t₂)) / (y₀ ^ 2 - x₁ ^ 2) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t₂ ∪ Set.Ioi t₂ := by
    ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hr ↦ (le_or_gt r t₂).imp (fun h ↦ ⟨hr, h⟩) id,
      fun h ↦ h.elim And.left (lt_trans ht₂)⟩
  have hdisj : Disjoint (Set.Ioc 0 t₂) (Set.Ioi t₂) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hf_cont : Continuous (fun r : ℝ ↦ Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂) := by
    simp only [bulkPropagator_def]; fun_prop
  have hint_left : IntegrableOn (fun r ↦ Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂)
      (Set.Ioc 0 t₂) volume :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have heq_right : Set.EqOn (fun r ↦ Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂)
      (fun r ↦ ((Real.exp (y₀ * t₂) - Real.exp (-y₀ * t₂)) / (2 * y₀)) *
        Real.exp (-(y₀ + x₁) * r)) (Set.Ioi t₂) := by
    intro r hr; dsimp only
    rw [bulkPropagator_def, abs_of_pos (sub_pos.2 hr)]
    have h1 : -x₁ * r + -y₀ * (r - t₂) = y₀ * t₂ + -(y₀ + x₁) * r := by ring
    have h2 : -x₁ * r + -y₀ * (r + t₂) = -y₀ * t₂ + -(y₀ + x₁) * r := by ring
    rw [← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add, h1, h2, Real.exp_add,
      Real.exp_add]
    ring
  have hint_right : IntegrableOn (fun r ↦ Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂)
      (Set.Ioi t₂) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by linarith : -(y₀ + x₁) < 0) t₂).const_mul _)
      heq_right.symm measurableSet_Ioi
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have heq_left : Set.EqOn (fun r ↦ Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂)
      (fun r ↦ (Real.exp (-y₀ * t₂) / (2 * y₀)) *
        (Real.exp ((y₀ - x₁) * r) - Real.exp (-(y₀ + x₁) * r))) (Set.Ioc 0 t₂) := by
    intro r hr; dsimp only
    rw [bulkPropagator_def, abs_of_nonpos (sub_nonpos.2 hr.2)]
    have h1 : -x₁ * r + -y₀ * -(r - t₂) = -y₀ * t₂ + (y₀ - x₁) * r := by ring
    have h2 : -x₁ * r + -y₀ * (r + t₂) = -y₀ * t₂ + -(y₀ + x₁) * r := by ring
    rw [← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add, h1, h2, Real.exp_add,
      Real.exp_add]
    ring
  have h_int_right : ∫ r in Set.Ioi t₂, Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂ =
      (Real.exp (-x₁ * t₂) - Real.exp (-y₀ * t₂) * Real.exp (-(y₀ + x₁) * t₂)) /
        ((2 * y₀) * (y₀ + x₁)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_right, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -(y₀ + x₁) < 0) t₂]
    have he2 : Real.exp (y₀ * t₂) * Real.exp (-(y₀ + x₁) * t₂) = Real.exp (-x₁ * t₂) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg_div : -Real.exp (-(y₀ + x₁) * t₂) / -(y₀ + x₁) =
        Real.exp (-(y₀ + x₁) * t₂) / (y₀ + x₁) := neg_div_neg_eq _ _
    rw [hneg_div, div_mul_div_comm, sub_mul, he2]
  have h_int_left : ∫ r in Set.Ioc 0 t₂, Real.exp (-x₁ * r) * bulkPropagator y₀ r t₂ =
      (Real.exp (-x₁ * t₂) - Real.exp (-y₀ * t₂)) / ((2 * y₀) * (y₀ - x₁)) +
      (Real.exp (-y₀ * t₂) * Real.exp (-(y₀ + x₁) * t₂) - Real.exp (-y₀ * t₂)) /
        ((2 * y₀) * (y₀ + x₁)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc heq_left, integral_const_mul,
      ← integral_Icc_eq_integral_Ioc, integral_sub
        (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop)),
      integral_Icc_exp_mul (sub_ne_zero.2 hyx) ht₂.le,
      integral_Icc_exp_mul (by linarith : -(y₀ + x₁) ≠ 0) ht₂.le]
    simp only [mul_zero, Real.exp_zero]
    have he1 : Real.exp (-y₀ * t₂) * Real.exp ((y₀ - x₁) * t₂) = Real.exp (-x₁ * t₂) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub, div_mul_div_comm, div_mul_div_comm, mul_sub, mul_one, he1,
      show -(y₀ + x₁) = -(y₀ + x₁) from rfl]
    have hdiff_ne : y₀ - x₁ ≠ 0 := sub_ne_zero.2 hyx
    have hsum_ne : y₀ + x₁ ≠ 0 := by positivity
    have hy₀_ne : 2 * y₀ ≠ 0 := by positivity
    field_simp; ring
  rw [h_int_left, h_int_right]
  have hdiff_ne : y₀ - x₁ ≠ 0 := sub_ne_zero.2 hyx
  have hsum_ne : y₀ + x₁ ≠ 0 := by positivity
  have hy₀_ne : 2 * y₀ ≠ 0 := by positivity
  have hsq_ne : y₀ ^ 2 - x₁ ^ 2 ≠ 0 := by
    have : y₀ ^ 2 - x₁ ^ 2 = (y₀ - x₁) * (y₀ + x₁) := by ring
    rw [this]; exact mul_ne_zero hdiff_ne hsum_ne
  field_simp; ring

/-- Analytic external-tree recursion for the wavefunction integrand (`CP_CR.tex:785-824`):
integrating out a degree-1 leaf `v₁` linked to `v₂` by edge `e₀` produces a shifted difference
of reduced-graph wavefunctions divided by `y_{e₀}^2 - x_{v₁}^2`. -/
theorem wavefunctionIntegrand_leaf_recursion [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {e₀ : E} {v₁ v₂ : V}
    (hE : E(G) = Set.univ) (hlink₀ : G.IsLink e₀ v₁ v₂) (hne : v₁ ≠ v₂)
    (hdeg₁ : ∀ e u, G.IsLink e v₁ u → e = e₀ ∧ u = v₂)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) (hyx : y e₀ ≠ x v₁) :
    wavefunctionIntegrand G x y =
      ((y e₀) ^ 2 - (x v₁) ^ 2)⁻¹ *
        (wavefunctionIntegrand (leafDeletedGraph G v₁ e₀)
          (leafShiftWeights v₁ v₂ x (x v₁)) (fun e ↦ y e.1) -
        wavefunctionIntegrand (leafDeletedGraph G v₁ e₀)
          (leafShiftWeights v₁ v₂ x (y e₀)) (fun e ↦ y e.1)) := by
  let G' := leafDeletedGraph G v₁ e₀
  have hE' : E(G') = Set.univ := by
    ext ⟨e, he⟩; simp only [Set.mem_univ, iff_true]
    obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    exact ⟨⟨u, fun h ↦ he (hdeg₁ e v (h ▸ hl)).1⟩,
      ⟨v, fun h ↦ he (hdeg₁ e u (h ▸ hl.symm)).1⟩, hl⟩
  let eqv₀ := (Homeomorph.piSplitAt v₁ (fun _ : V ↦ ℝ)).toMeasurableEquiv
  let eqv := eqv₀.symm
  have hmp₀ : MeasurePreserving eqv₀ volume (volume.prod volume) := by
    rw [volume_pi, volume_pi]
    exact TauCeti.measurePreserving_piSplitAt (fun _ : V ↦ (volume : Measure ℝ)) v₁
  have hmp : MeasurePreserving eqv (volume.prod volume) volume := hmp₀.symm
  have heqv_self : ∀ p : ℝ × ({v : V // v ≠ v₁} → ℝ), eqv p v₁ = p.1 := fun p ↦ by
    simp [eqv, eqv₀, Homeomorph.piSplitAt]
  have heqv_ne : ∀ (p : ℝ × ({v : V // v ≠ v₁} → ℝ)) (s : {v : V // v ≠ v₁}),
      eqv p s.1 = p.2 s := fun p s ↦ by
    simp [eqv, eqv₀, Homeomorph.piSplitAt, s.2]
  have hpre : eqv ⁻¹' positiveOrthant V = Set.Ioi (0 : ℝ) ×ˢ positiveOrthant {v : V // v ≠ v₁} := by
    ext ⟨t₁, t'⟩; simp only [Set.mem_preimage, mem_positiveOrthant_iff, Set.mem_prod, Set.mem_Ioi]
    refine ⟨fun h ↦ ⟨by simpa [heqv_self] using h v₁, fun s ↦ by simpa [heqv_ne] using h s.1⟩,
      fun ⟨h1, h2⟩ s ↦ ?_⟩
    by_cases hs : s = v₁
    · subst hs; simpa [heqv_self] using h1
    · simpa [heqv_ne (t₁, t') ⟨s, hs⟩] using h2 ⟨s, hs⟩
  let v₂' : {v : V // v ≠ v₁} := ⟨v₂, hne.symm⟩
  let R : ({v : V // v ≠ v₁} → ℝ) → ℝ := fun t' ↦
    (∏ s : {v : V // v ≠ v₁}, Real.exp (-x s.1 * t' s)) *
      (∏ e : {e : E // e ≠ e₀}, edgePropagator G' (fun e ↦ y e.1) t' e)
  have h_factor : ∀ p : ℝ × ({v : V // v ≠ v₁} → ℝ),
      (∏ s : V, Real.exp (-x s * eqv p s)) * (∏ e : E, edgePropagator G y (eqv p) e) =
        (Real.exp (-x v₁ * p.1) * bulkPropagator (y e₀) p.1 (p.2 v₂')) * R p.2 := by
    rintro ⟨t₁, t'⟩
    have hprodV : (∏ s : V, Real.exp (-x s * eqv (t₁, t') s)) =
        Real.exp (-x v₁ * t₁) * ∏ s : {v : V // v ≠ v₁}, Real.exp (-x s.1 * t' s) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₁), heqv_self]
      congr 1; symm
      exact Finset.prod_bij (fun (s : {v : V // v ≠ v₁}) _ ↦ s.1)
        (fun s _ ↦ Finset.mem_erase.2 ⟨s.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Finset.mem_erase.1 hs).1⟩, Finset.mem_univ _, rfl⟩)
        fun s _ ↦ by rw [heqv_ne]
    have hprodE : (∏ e : E, edgePropagator G y (eqv (t₁, t')) e) =
        bulkPropagator (y e₀) t₁ (t' v₂') *
          ∏ e : {e : E // e ≠ e₀}, edgePropagator G' (fun e ↦ y e.1) t' e := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
        edgePropagator_of_isLink hlink₀, heqv_self, heqv_ne (t₁, t') v₂']
      congr 1; symm
      exact Finset.prod_bij (fun (e : {e : E // e ≠ e₀}) _ ↦ e.1)
        (fun e _ ↦ Finset.mem_erase.2 ⟨e.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, (Finset.mem_erase.1 he).1⟩, Finset.mem_univ _, rfl⟩)
        fun ⟨e, he⟩ _ ↦ by
          obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
          have hu : u ≠ v₁ := fun h ↦ he (hdeg₁ e v (h ▸ hl)).1
          have hv : v ≠ v₁ := fun h ↦ he (hdeg₁ e u (h ▸ hl.symm)).1
          have hl' : G'.IsLink ⟨e, he⟩ ⟨u, hu⟩ ⟨v, hv⟩ := hl
          rw [edgePropagator_of_isLink hl, edgePropagator_of_isLink hl',
            heqv_ne (t₁, t') ⟨u, hu⟩, heqv_ne (t₁, t') ⟨v, hv⟩]
    rw [hprodV, hprodE]; dsimp only [R]; ring
  have hint_orig := integrableOn_wavefunction hE hx hy
  have hint_prod : IntegrableOn (fun p : ℝ × ({v : V // v ≠ v₁} → ℝ) ↦
      (Real.exp (-x v₁ * p.1) * bulkPropagator (y e₀) p.1 (p.2 v₂')) * R p.2)
      (Set.Ioi (0 : ℝ) ×ˢ positiveOrthant {v : V // v ≠ v₁}) (volume.prod volume) := by
    have h := (hmp.integrableOn_comp_preimage eqv.measurableEmbedding).2 hint_orig
    rw [hpre] at h
    exact h.congr_fun (fun p _ ↦ h_factor p)
      (measurableSet_Ioi.prod (measurableSet_positiveOrthant _))
  rw [wavefunctionIntegrand_def,
    ← hmp.setIntegral_preimage_emb eqv.measurableEmbedding, hpre]
  simp_rw [h_factor]
  rw [← integral_indicator (measurableSet_Ioi.prod (measurableSet_positiveOrthant _)),
    integral_prod_symm _ (hint_prod.integrable_indicator
      (measurableSet_Ioi.prod (measurableSet_positiveOrthant _)))]
  have hslice : ∀ t' : {v : V // v ≠ v₁} → ℝ,
      (∫ t₁ : ℝ, (Set.Ioi (0 : ℝ) ×ˢ positiveOrthant {v : V // v ≠ v₁}).indicator
        (fun p : ℝ × _ ↦ (Real.exp (-x v₁ * p.1) * bulkPropagator (y e₀) p.1 (p.2 v₂')) * R p.2)
        (t₁, t')) =
      (positiveOrthant {v : V // v ≠ v₁}).indicator
        (fun t' ↦ ((y e₀) ^ 2 - (x v₁) ^ 2)⁻¹ *
          (Real.exp (-x v₁ * t' v₂') * R t' - Real.exp (-y e₀ * t' v₂') * R t')) t' := by
    intro t'
    by_cases ht' : t' ∈ positiveOrthant {v : V // v ≠ v₁}
    · rw [Set.indicator_of_mem ht']
      have hind : (fun t₁ : ℝ ↦ (Set.Ioi (0 : ℝ) ×ˢ positiveOrthant {v : V // v ≠ v₁}).indicator
          (fun p : ℝ × _ ↦ (Real.exp (-x v₁ * p.1) * bulkPropagator (y e₀) p.1 (p.2 v₂')) * R p.2)
          (t₁, t')) =
          (Set.Ioi (0 : ℝ)).indicator
            (fun t₁ ↦ (Real.exp (-x v₁ * t₁) * bulkPropagator (y e₀) t₁ (t' v₂')) * R t') := by
        ext t₁
        by_cases ht₁ : t₁ ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem (Set.mk_mem_prod ht₁ ht'), Set.indicator_of_mem ht₁]
        · rw [Set.indicator_of_notMem (fun h ↦ ht₁ (Set.mem_prod.1 h).1),
            Set.indicator_of_notMem ht₁]
      rw [hind, integral_indicator measurableSet_Ioi, integral_mul_const,
        integral_Ioi_exp_mul_bulkPropagator (hx v₁) (hy e₀) (ht' v₂') hyx]; ring
    · rw [Set.indicator_of_notMem ht']
      have hzero : (fun t₁ : ℝ ↦ (Set.Ioi (0 : ℝ) ×ˢ positiveOrthant {v : V // v ≠ v₁}).indicator
          (fun p : ℝ × _ ↦ (Real.exp (-x v₁ * p.1) * bulkPropagator (y e₀) p.1 (p.2 v₂')) * R p.2)
          (t₁, t')) = 0 := by
        ext t₁; exact Set.indicator_of_notMem (fun h ↦ ht' (Set.mem_prod.1 h).2) _
      rw [hzero]; simp
  simp_rw [hslice]
  rw [integral_indicator (measurableSet_positiveOrthant _), integral_const_mul]
  have hshift_eq : ∀ (δ : ℝ) (t' : {v : V // v ≠ v₁} → ℝ),
      Real.exp (-δ * t' v₂') * R t' =
        (∏ s : {v : V // v ≠ v₁}, Real.exp (-leafShiftWeights v₁ v₂ x δ s * t' s)) *
          (∏ e : {e : E // e ≠ e₀}, edgePropagator G' (fun e ↦ y e.1) t' e) := by
    intro δ t'; dsimp only [R]; rw [← mul_assoc]; congr 1
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1
    have hsingle : -δ * t' v₂' = ∑ s : {v : V // v ≠ v₁},
        (if s.1 = v₂ then -δ * t' s else 0) := by
      rw [Finset.sum_eq_single v₂']
      · simp [v₂']
      · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Subtype.ext h))
      · intro h; exact absurd (Finset.mem_univ v₂') h
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [leafShiftWeights_apply]; split_ifs <;> ring
  have hcongr : Set.EqOn
      (fun t' : {v : V // v ≠ v₁} → ℝ ↦
        Real.exp (-x v₁ * t' v₂') * R t' - Real.exp (-y e₀ * t' v₂') * R t')
      (fun t' : {v : V // v ≠ v₁} → ℝ ↦
        (∏ s, Real.exp (-leafShiftWeights v₁ v₂ x (x v₁) s * t' s)) *
          (∏ e, edgePropagator G' (fun e ↦ y e.1) t' e) -
        (∏ s, Real.exp (-leafShiftWeights v₁ v₂ x (y e₀) s * t' s)) *
          (∏ e, edgePropagator G' (fun e ↦ y e.1) t' e))
      (positiveOrthant {v : V // v ≠ v₁}) := fun t' _ ↦ by
    dsimp only; rw [hshift_eq (x v₁) t', hshift_eq (y e₀) t']
  rw [setIntegral_congr_fun (measurableSet_positiveOrthant _) hcongr]
  have hint1 : IntegrableOn (fun t' : {v : V // v ≠ v₁} → ℝ ↦
      (∏ s, Real.exp (-leafShiftWeights v₁ v₂ x (x v₁) s * t' s)) *
        (∏ e, edgePropagator G' (fun e ↦ y e.1) t' e))
      (positiveOrthant {v : V // v ≠ v₁}) volume :=
    integrableOn_wavefunction hE'
      (fun s ↦ by simp only [leafShiftWeights_apply]; split_ifs <;> linarith [hx s.1, hx v₁])
      (fun e ↦ hy e.1)
  have hint2 : IntegrableOn (fun t' : {v : V // v ≠ v₁} → ℝ ↦
      (∏ s, Real.exp (-leafShiftWeights v₁ v₂ x (y e₀) s * t' s)) *
        (∏ e, edgePropagator G' (fun e ↦ y e.1) t' e))
      (positiveOrthant {v : V // v ≠ v₁}) volume :=
    integrableOn_wavefunction hE'
      (fun s ↦ by simp only [leafShiftWeights_apply]; split_ifs <;> linarith [hx s.1, hy e₀])
      (fun e ↦ hy e.1)
  rw [integral_sub hint1 hint2, ← wavefunctionIntegrand_def, ← wavefunctionIntegrand_def]

end ExternalTreeSubdivisionAndRecursion

end Papers.arxiv_2112_09028
