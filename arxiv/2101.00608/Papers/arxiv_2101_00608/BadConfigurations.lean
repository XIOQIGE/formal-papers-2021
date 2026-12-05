module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.GMeasure
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Finite-Horizon Conditional Probabilities, Uniform Convergence, and Bad Configurations

This module formalizes the second half of Section 1.3 (`main.tex`, lines 217–239) of S. Berghout
and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`), building on
`Papers.«arxiv-2101.00608».GMeasure`.

5. **Finite-horizon conditional probabilities & Erratum 2**: `Dynamics.headPrefixWord`,
   `Dynamics.tailPrefixWord`, `Dynamics.finiteHorizonCondProb`,
   `Dynamics.IsGMeasure.measureReal_oneSidedCylinder_pos_of_isIrreducible`,
   `Dynamics.IsGMeasure.support_eq_univ_of_isIrreducible`,
   `Dynamics.IsGMeasure.abs_finiteHorizonCondProb_sub_le`,
   `Dynamics.tendsto_oneSidedVar_zero_of_continuous`,
   `Dynamics.isGMeasure_iff_tendstoUniformly_of_cylinder_pos`,
   `Dynamics.isSomeGMeasure_iff_tendstoUniformly_of_cylinder_pos`,
   `Dynamics.isGMeasure_iff_tendstoUniformly_of_isIrreducible`,
   `Dynamics.isSomeGMeasure_iff_tendstoUniformly_of_isIrreducible`, `Dynamics.ReducibleTwoCompRel`,
   and `Dynamics.exists_reducible_isStrictGFunction_isGMeasure_not_tendstoUniformly`.
6. **Bad configurations & `[Nontrivial]` witnesses**: `Dynamics.IsBadConfiguration`,
   `Dynamics.not_isSomeGMeasure_of_exists_isBadConfiguration`,
   `Dynamics.not_isGFunction_const_third_fullRel_fin_two`,
   `Dynamics.isStrictGFunction_and_not_isBadConfiguration_bernoulliOneSidedFinTwo`, and
   `Dynamics.exists_nontrivial_isBadConfiguration_and_not_isSomeGMeasure`.

## Source correspondence

- `§1.3`, Uniform convergence characterization (`main.tex`, lines 217–223):
  `Dynamics.finiteHorizonCondProb`, `Dynamics.isGMeasure_iff_tendstoUniformly_of_cylinder_pos`,
  `Dynamics.isSomeGMeasure_iff_tendstoUniformly_of_cylinder_pos`,
  `Dynamics.isGMeasure_iff_tendstoUniformly_of_isIrreducible`,
  `Dynamics.isSomeGMeasure_iff_tendstoUniformly_of_isIrreducible`.
- `§1.3`, Definition of bad configuration & obstruction (`main.tex`, lines 226–238):
  `Dynamics.IsBadConfiguration`, `Dynamics.not_isSomeGMeasure_of_exists_isBadConfiguration`.

## Formalization notes

2. **Missing irreducibility / cylinder-positivity hypothesis (`main.tex`, lines 217–223)**:
   Lines 217–223 state that a shift-invariant probability measure $\nu$ on an arbitrary SFT $\Sigma$
   is a $g$-measure iff $g_n(y_0^n) = \nu(y_0 \mid y_1^n)$ converges uniformly to $g \in
   \mathcal{G}(\Sigma)$, without assuming irreducibility of $\Sigma$ (assumption `(A1)` is stated
   only for $\Omega$ on line 176, while `(A2)` on line 180 only states that $\Sigma$ is an SFT) or
   positivity $\nu([y_1^n]) > 0$. On $\{0, 1\}^{\mathbb{N}} \sqcup \{2, 3\}^{\mathbb{N}} \subseteq
   (\mathrm{Fin}\,4)^{\mathbb{N}}$ (`Dynamics.ReducibleTwoCompRel`), $g \equiv 1/2$ satisfies
   `Dynamics.IsStrictGFunction`, the $(1/2, 1/2)$-Bernoulli measure supported on
   $\{0, 1\}^{\mathbb{N}}$ satisfies `Dynamics.IsGMeasure`, yet $\nu([y_1^n]) = 0$ on
   $\{2, 3\}^{\mathbb{N}}$ so $g_n \equiv 0$ there under totalized division and fails to converge to
   $g$ (`Dynamics.exists_reducible_isStrictGFunction_isGMeasure_not_tendstoUniformly`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2101_00608
open _root_.Dynamics

namespace Dynamics

/-! ### 5. Finite-Horizon Conditional Probabilities, Uniform Convergence, and Erratum 2 -/

section FiniteHorizonAndConvergence

section PrefixWordsAndCondProb
variable {B : Type*} {T' : B → B → Prop}

/-- The length-`(n + 1)` initial prefix word $y_0^n = (y_0, \dots, y_n)$. -/
def headPrefixWord (y : OneSidedMarkovSpace T') (n : ℕ) : Fin (n + 1) → B := fun j ↦ y.1 j.1
lemma headPrefixWord_def (y : OneSidedMarkovSpace T') (n : ℕ) :
    headPrefixWord y n = fun j ↦ y.1 j.1 := rfl
@[simp, grind =] lemma headPrefixWord_apply (y : OneSidedMarkovSpace T') (n : ℕ) (j : Fin (n + 1)) :
    headPrefixWord y n j = y.1 j.1 := rfl
/-- The length-`n` shifted prefix word $y_1^n = (y_1, \dots, y_n)$. -/
def tailPrefixWord (y : OneSidedMarkovSpace T') (n : ℕ) : Fin n → B := fun j ↦ y.1 (j.1 + 1)
lemma tailPrefixWord_def (y : OneSidedMarkovSpace T') (n : ℕ) :
    tailPrefixWord y n = fun j ↦ y.1 (j.1 + 1) := rfl
@[simp, grind =] lemma tailPrefixWord_apply (y : OneSidedMarkovSpace T') (n : ℕ) (j : Fin n) :
    tailPrefixWord y n j = y.1 (j.1 + 1) := rfl
@[simp] lemma headPrefixWord_eq_cons (y : OneSidedMarkovSpace T') (n : ℕ) :
    headPrefixWord y n = Fin.cons (y.1 0) (tailPrefixWord y n) :=
  funext (Fin.cases rfl fun _ ↦ rfl)
lemma self_mem_oneSidedCylinder_headPrefixWord (y : OneSidedMarkovSpace T') (n : ℕ) :
    y ∈ oneSidedCylinder T' (headPrefixWord y n) := fun _ ↦ rfl
lemma shift_mem_oneSidedCylinder_tailPrefixWord (y : OneSidedMarkovSpace T') (n : ℕ) :
    oneSidedMarkovShift T' y ∈ oneSidedCylinder T' (tailPrefixWord y n) := fun _ ↦ rfl
lemma oneSidedCylinder_headPrefixWord_subset_preimage_tailPrefixWord (y : OneSidedMarkovSpace T')
    (n : ℕ) :
    oneSidedCylinder T' (headPrefixWord y n) ⊆
      oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' (tailPrefixWord y n) := fun _ hx j ↦ hx j.succ

variable [MeasurableSpace B]

/-- Finite-horizon conditional probability $g_n(y_0^n) = \nu([y_0^n]) / \nu(\sigma^{-1}[y_1^n])$
(`main.tex`, line 220). Evaluates to `0` by totalized division when the denominator has
`ν.real = 0`; conditional-probability bounds guard positivity explicitly. -/
noncomputable def finiteHorizonCondProb (ν : Measure (OneSidedMarkovSpace T')) (n : ℕ)
    (y : OneSidedMarkovSpace T') : ℝ :=
  ν.real (oneSidedCylinder T' (headPrefixWord y n)) /
    ν.real (oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' (tailPrefixWord y n))
lemma finiteHorizonCondProb_def (ν : Measure (OneSidedMarkovSpace T')) (n : ℕ)
    (y : OneSidedMarkovSpace T') :
    finiteHorizonCondProb ν n y =
      ν.real (oneSidedCylinder T' (headPrefixWord y n)) /
        ν.real (oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' (tailPrefixWord y n)) := rfl
lemma finiteHorizonCondProb_nonneg (ν : Measure (OneSidedMarkovSpace T')) (n : ℕ)
    (y : OneSidedMarkovSpace T') : 0 ≤ finiteHorizonCondProb ν n y :=
  div_nonneg measureReal_nonneg measureReal_nonneg
lemma finiteHorizonCondProb_congr (ν : Measure (OneSidedMarkovSpace T')) {n : ℕ}
    {y₁ y₂ : OneSidedMarkovSpace T'} (h : OneSidedAgreesUpTo (n + 1) y₁ y₂) :
    finiteHorizonCondProb ν n y₁ = finiteHorizonCondProb ν n y₂ := by
  have hhead : headPrefixWord y₁ n = headPrefixWord y₂ n := funext fun j ↦ h j.1 j.2
  have htail : tailPrefixWord y₁ n = tailPrefixWord y₂ n :=
    funext fun j ↦ h (j.1 + 1) (Nat.succ_lt_succ j.2)
  rw [finiteHorizonCondProb_def, finiteHorizonCondProb_def, hhead, htail]
/-- Under shift invariance of `ν`, `finiteHorizonCondProb ν n y` simplifies to cylinder ratio. -/
theorem finiteHorizonCondProb_eq_div_tail [MeasurableSingletonClass B]
    {ν : Measure (OneSidedMarkovSpace T')}
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) (n : ℕ)
    (y : OneSidedMarkovSpace T') :
    finiteHorizonCondProb ν n y =
      ν.real (oneSidedCylinder T' (headPrefixWord y n)) /
        ν.real (oneSidedCylinder T' (tailPrefixWord y n)) := by
  simp only [finiteHorizonCondProb_def, Measure.real,
    hmp.measure_preimage (measurableSet_oneSidedCylinder T' _).nullMeasurableSet]
lemma finiteHorizonCondProb_le_one
    (ν : Measure (OneSidedMarkovSpace T')) [IsFiniteMeasure ν] (n : ℕ)
    (y : OneSidedMarkovSpace T') : finiteHorizonCondProb ν n y ≤ 1 := by
  rw [finiteHorizonCondProb_def]
  by_cases hden : ν.real (oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' (tailPrefixWord y n)) = 0
  · rw [hden, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hden))).mpr
      (measureReal_mono (oneSidedCylinder_headPrefixWord_subset_preimage_tailPrefixWord y n))

end PrefixWordsAndCondProb

section VariationLimit

private lemma exists_oneSidedAgreesUpTo_subset_of_mem_nhds {B : Type*} [TopologicalSpace B]
    {T' : B → B → Prop} {x : OneSidedMarkovSpace T'} {U : Set (OneSidedMarkovSpace T')}
    (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, {z : OneSidedMarkovSpace T' | OneSidedAgreesUpTo N z x} ⊆ U := by
  rw [nhds_induced, Filter.mem_comap] at hU; obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV; obtain ⟨I, hI_fin, t, ht_nhds, hIt⟩ := hV
  refine ⟨hI_fin.toFinset.sup id + 1, fun z hz ↦ hVU (hIt fun k hk ↦ ?_)⟩
  dsimp only [Function.eval]
  rw [hz k (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hk)))]
  exact mem_of_mem_nhds (ht_nhds k)

/-- Every continuous observable `g` on `OneSidedMarkovSpace T'` satisfies `oneSidedVar n g → 0`. -/
theorem tendsto_oneSidedVar_zero_of_continuous {B : Type*} [Finite B] [TopologicalSpace B]
    [DiscreteTopology B] {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ} (hg : Continuous g) :
    Tendsto (fun n ↦ oneSidedVar n g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hloc : ∀ x : OneSidedMarkovSpace T',
      ∃ N : ℕ, ∀ z : OneSidedMarkovSpace T', OneSidedAgreesUpTo N z x → |g z - g x| < ε / 3 :=
    fun x ↦ by
      obtain ⟨N, hN⟩ := exists_oneSidedAgreesUpTo_subset_of_mem_nhds
        (hg.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g x) (ε := ε / 3) (by linarith)))
      exact ⟨N, fun z hz ↦ by
        have hmem : g z ∈ Metric.ball (g x) (ε / 3) := hN hz
        rwa [Metric.mem_ball, Real.dist_eq] at hmem⟩
  choose N hN using hloc
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ oneSidedCylinder T' (fun j : Fin (N x) ↦ x.1 j.1))
    (fun _ ↦ (isClopen_oneSidedCylinder T' _).isOpen) (fun x _ ↦ mem_iUnion.mpr ⟨x, fun _ ↦ rfl⟩)
  refine ⟨s.sup N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (oneSidedVar_nonneg n g)]
  have hle : oneSidedVar n g ≤ 2 * ε / 3 := by
    rw [oneSidedVar_def]; refine Real.sSup_le ?_ (by linarith)
    rintro _ ⟨y₁, y₂, hy, rfl⟩
    obtain ⟨x, hxs, hx1⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y₁))
    have hNx : N x ≤ n := (Finset.le_sup hxs).trans hn
    have hy1x : OneSidedAgreesUpTo (N x) y₁ x := fun k hk ↦ hx1 ⟨k, hk⟩
    have hy2x : OneSidedAgreesUpTo (N x) y₂ x := fun k hk ↦
      (hy k (lt_of_lt_of_le hk hNx)).symm.trans (hy1x k hk)
    linarith [abs_sub_le (g y₁) (g x) (g y₂), hN x y₁ hy1x,
      abs_sub_comm (g x) (g y₂) ▸ hN x y₂ hy2x]
  linarith

end VariationLimit

private lemma exists_isMarkovWord_of_pow_pos {B : Type*} [Fintype B] [DecidableEq B]
    {T' : B → B → Prop} {r : ℕ} {a b : B} (hpos : 0 < (Matrix.transitionMatrix ℝ T' ^ r) a b) :
    ∃ v : Fin (r + 1) → B, IsMarkovWord T' v ∧ v 0 = a ∧ v (Fin.last r) = b := by
  have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ T' ^ r) =
      Matrix.transitionMatrix ℝ T' ^ r := by
    rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
  have hcast : (((Matrix.transitionMatrix ℕ T' ^ r) a b : ℕ) : ℝ) =
      (Matrix.transitionMatrix ℝ T' ^ r) a b := by
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Nat.coe_castRingHom] using
      congrFun (congrFun hmap a) b
  rw [← hcast, pow_transitionMatrix_nat_apply_eq_card] at hpos
  have hcard_pos := Nat.cast_pos.mp hpos; by_contra! hall
  have hemp : IsEmpty {v : Fin (r + 1) → B | IsMarkovWord T' v ∧ v 0 = a ∧ v (Fin.last r) = b} :=
    ⟨fun ⟨v, hv⟩ ↦ hall v hv.1 hv.2.1 hv.2.2⟩
  rw [@Nat.card_of_isEmpty _ hemp] at hcard_pos; exact lt_irrefl 0 hcard_pos

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hjt ↦ hf j (Finset.mem_insert_of_mem hjt))

section CylinderPositivityAndBounds
variable {B : Type*} [Fintype B] [TopologicalSpace B] [DiscreteTopology B]
  [MeasurableSpace B] [BorelSpace B]

private lemma measureReal_cons_pos_of_pos {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} (hG : IsGMeasure T' g ν) {k : ℕ}
    {u : Fin (k + 1) → B} {b : B} (hb : T' b (u 0)) (hu : 0 < ν.real (oneSidedCylinder T' u)) :
    0 < ν.real (oneSidedCylinder T' (Fin.cons b u)) := by
  have _ := hG.isProbabilityMeasure
  obtain ⟨κ, hκ_pos, hκ_le⟩ := hG.isGFunction.exists_pos_le
  have h3 := (isGMeasure_iff_cylinder_integral hG.isGFunction hG.measurePreserving).mp hG
    (k + 1) b u
  have hp_int := integrable_branchWeight_of_isGFunction hG.isGFunction ν b
  have hconst : ∫ _ in oneSidedCylinder T' u, κ ∂ν = κ * ν.real (oneSidedCylinder T' u) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hle : κ * ν.real (oneSidedCylinder T' u) ≤
      ∫ z in oneSidedCylinder T' u, branchWeight T' g b z ∂ν := by
    rw [← hconst]
    refine setIntegral_mono_on (integrable_const κ).integrableOn hp_int.integrableOn
      (measurableSet_oneSidedCylinder T' u) fun z hz ↦ ?_
    have hz0 : z.1 0 = u 0 := hz 0
    have hz_dom : z ∈ oneSidedBranchDomain T' b := by
      rw [mem_oneSidedBranchDomain_iff, hz0]; exact hb
    rw [branchWeight_of_mem hz_dom]; exact hκ_le _
  exact (mul_pos hκ_pos hu).trans_le (hle.trans_eq h3.symm)

/-- **Full cylinder positivity on irreducible SFTs**: every nonempty cylinder has `0 < ν.real`. -/
theorem IsGMeasure.measureReal_oneSidedCylinder_pos_of_isIrreducible {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    (hG : IsGMeasure T' g ν) (hirr : (Matrix.transitionMatrix ℝ T').IsIrreducible)
    {m : ℕ} {w : Fin m → B} (hne : (oneSidedCylinder T' w).Nonempty) :
    0 < ν.real (oneSidedCylinder T' w) := by
  classical
  have _ := hG.isProbabilityMeasure
  have hsum_atoms : ∑ a : B, ν.real (oneSidedCylinder T' (fun _ : Fin 1 ↦ a)) = 1 := by
    have hpart : ∑ a : B, ν.real (oneSidedAtomSet T' a) = 1 := by
      rw [← measureReal_biUnion_finset (s := Finset.univ) (f := oneSidedAtomSet T')
        (fun _ _ _ _ h12 ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h12 (h₁.symm.trans h₂))
        (fun a _ ↦ measurableSet_oneSidedAtomSet T' a),
        show (⋃ a ∈ (Finset.univ : Finset B), oneSidedAtomSet T' a) = Set.univ by
          ext x; simp [oneSidedAtomSet_def], probReal_univ]
    refine (Finset.sum_congr rfl fun a _ ↦ congrArg ν.real ?_).trans hpart
    ext x; simp [oneSidedAtomSet_def, mem_oneSidedCylinder_iff]
  obtain ⟨a₀, _, ha₀_pos⟩ : ∃ a₀ ∈ (Finset.univ : Finset B),
      0 < ν.real (oneSidedCylinder T' (fun _ : Fin 1 ↦ a₀)) := by
    by_contra! hall; linarith [Finset.sum_nonpos hall]
  have hlen1 : ∀ b : B, 0 < ν.real (oneSidedCylinder T' (fun _ : Fin 1 ↦ b)) := fun b ↦ by
    obtain ⟨r, _, hpow⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ T')).mp hirr b a₀
    obtain ⟨v, hv, hv0, hvr⟩ := exists_isMarkovWord_of_pow_pos hpow
    have hsuff : ∀ (k : ℕ) (hk : k ≤ r),
        0 < ν.real (oneSidedCylinder T'
          (fun j : Fin (k + 1) ↦ v ⟨r - k + j.1, by omega⟩)) := by
      intro k; induction k with
      | zero =>
        intro _
        have heq : (fun j : Fin 1 ↦ v ⟨r - 0 + j.1, by omega⟩) = fun _ : Fin 1 ↦ a₀ := by
          ext j; fin_cases j; simpa [Fin.last] using hvr
        rwa [heq]
      | succ d ih =>
        intro hd
        let u : Fin (d + 1) → B := fun j ↦ v ⟨r - d + j.1, by omega⟩
        have hstep : T' (v ⟨r - (d + 1), by omega⟩) (u 0) := by
          have := hv ⟨r - (d + 1), by omega⟩
          rwa [show (⟨r - (d + 1), by omega⟩ : Fin r).succ = ⟨r - d + (0 : Fin (d + 1)).1,
            by omega⟩ from Fin.ext (by dsimp; omega)] at this
        have hcons_eq : (fun j : Fin (d + 2) ↦ v ⟨r - (d + 1) + j.1, by omega⟩) =
            Fin.cons (v ⟨r - (d + 1), by omega⟩) u := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
          · dsimp; congr 1
          · have hi := i.2; dsimp [u]; congr 1; apply Fin.ext; dsimp; omega
        rw [hcons_eq]; exact measureReal_cons_pos_of_pos hG hstep (ih (by omega))
    exact (hsuff r le_rfl).trans_le (measureReal_mono fun x hx j ↦ by
      fin_cases j; simpa [hv0] using hx 0)
  induction m with
  | zero => rw [show oneSidedCylinder T' w = Set.univ by ext x; simp, probReal_univ]; exact one_pos
  | succ k ih =>
    obtain ⟨x₀, hx₀⟩ := hne
    cases k with
    | zero => rw [show w = (fun _ : Fin 1 ↦ w 0) by ext j; fin_cases j; rfl]; exact hlen1 (w 0)
    | succ _ =>
      have hstep : T' (w 0) (Fin.tail w 0) := by
        have h0 := hx₀ 0; have h1 := hx₀ 1; dsimp [Fin.tail]; rw [← h0, ← h1]; exact x₀.2 0
      rw [← Fin.cons_self_tail w]
      exact measureReal_cons_pos_of_pos hG hstep
        (ih ⟨oneSidedMarkovShift T' x₀, fun j ↦ hx₀ j.succ⟩)

/-- Under irreducibility of `T'`, every `tailPrefixWord` cylinder has `0 < ν.real`. -/
theorem IsGMeasure.measureReal_oneSidedCylinder_tailPrefixWord_pos_of_isIrreducible
    {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    (hG : IsGMeasure T' g ν) (hirr : (Matrix.transitionMatrix ℝ T').IsIrreducible) (n : ℕ)
    (y : OneSidedMarkovSpace T') : 0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n)) :=
  hG.measureReal_oneSidedCylinder_pos_of_isIrreducible hirr
    ⟨oneSidedMarkovShift T' y, shift_mem_oneSidedCylinder_tailPrefixWord y n⟩

/-- Under irreducibility of `T'`, every $g$-measure `ν` has full support `ν.support = Set.univ`. -/
theorem IsGMeasure.support_eq_univ_of_isIrreducible {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    (hG : IsGMeasure T' g ν) (hirr : (Matrix.transitionMatrix ℝ T').IsIrreducible) :
    ν.support = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU; obtain ⟨N, hN⟩ := exists_oneSidedAgreesUpTo_subset_of_mem_nhds hU
  have hsub : oneSidedCylinder T' (headPrefixWord x N) ⊆ U :=
    fun z hz ↦ hN fun k hk ↦ hz ⟨k, Nat.lt_succ_of_lt hk⟩
  have hpos_real := hG.measureReal_oneSidedCylinder_pos_of_isIrreducible hirr
    ⟨x, self_mem_oneSidedCylinder_headPrefixWord x N⟩
  have hpos : 0 < ν (oneSidedCylinder T' (headPrefixWord x N)) := pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hpos_real; exact lt_irrefl 0 hpos_real
  exact hpos.trans_le (measure_mono hsub)

/-- **Quantitative finite-horizon conditional-probability bound**:
`|finiteHorizonCondProb ν n y - g y| ≤ oneSidedVar (n + 1) g` whenever `1 ≤ n` and the denominator
cylinder has positive measure. -/
theorem IsGMeasure.abs_finiteHorizonCondProb_sub_le {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    (hG : IsGMeasure T' g ν) {n : ℕ} (hn : 1 ≤ n) {y : OneSidedMarkovSpace T'}
    (hpos : 0 < ν.real (oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' (tailPrefixWord y n))) :
    |finiteHorizonCondProb ν n y - g y| ≤ oneSidedVar (n + 1) g := by
  have _ := hG.isProbabilityMeasure
  have htail_pos : 0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n)) := by
    rwa [Measure.real,
      hG.measurePreserving.measure_preimage (measurableSet_oneSidedCylinder T' _).nullMeasurableSet]
      at hpos
  have h3 := (isGMeasure_iff_cylinder_integral hG.isGFunction hG.measurePreserving).mp hG n (y.1 0)
    (tailPrefixWord y n)
  rw [← headPrefixWord_eq_cons] at h3
  rw [finiteHorizonCondProb_eq_div_tail hG.measurePreserving, h3]
  obtain ⟨M, hM⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hG.isGFunction.continuous.continuousOn
  have hbdd : BddAbove {r : ℝ | ∃ x₁ x₂ : OneSidedMarkovSpace T',
      OneSidedAgreesUpTo (n + 1) x₁ x₂ ∧ r = |g x₁ - g x₂|} := ⟨2 * M, by
    rintro _ ⟨x₁, x₂, _, rfl⟩
    have h1 : |g x₁| ≤ M := Real.norm_eq_abs _ ▸ hM x₁ (mem_univ _)
    have h2 : |g x₂| ≤ M := Real.norm_eq_abs _ ▸ hM x₂ (mem_univ _)
    linarith [abs_sub (g x₁) (g x₂)]⟩
  have hp_int := integrable_branchWeight_of_isGFunction hG.isGFunction ν (y.1 0)
  have hpt : ∀ z ∈ oneSidedCylinder T' (tailPrefixWord y n),
      |branchWeight T' g (y.1 0) z - g y| ≤ oneSidedVar (n + 1) g := fun z hz ↦ by
    have hz_dom : z ∈ oneSidedBranchDomain T' (y.1 0) := by
      rw [mem_oneSidedBranchDomain_iff, hz ⟨0, hn⟩]; exact y.2 0
    rw [branchWeight_of_mem hz_dom, oneSidedVar_def]
    refine le_csSup hbdd ⟨oneSidedInverseBranch T' (y.1 0) z, y, fun k hk ↦ ?_, rfl⟩
    rw [oneSidedInverseBranch_of_mem hz_dom]
    cases k with | zero => rfl | succ j => exact hz ⟨j, by omega⟩
  have hsub_eq : (∫ z in oneSidedCylinder T' (tailPrefixWord y n),
        branchWeight T' g (y.1 0) z ∂ν) / ν.real (oneSidedCylinder T' (tailPrefixWord y n)) - g y =
      (∫ z in oneSidedCylinder T' (tailPrefixWord y n),
        (branchWeight T' g (y.1 0) z - g y) ∂ν) /
        ν.real (oneSidedCylinder T' (tailPrefixWord y n)) := by
    rw [div_sub' htail_pos.ne',
      integral_sub hp_int.integrableOn (integrable_const (g y)).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [hsub_eq, abs_div, abs_of_pos htail_pos, div_le_iff₀ htail_pos]
  calc |∫ z in oneSidedCylinder T' (tailPrefixWord y n), (branchWeight T' g (y.1 0) z - g y) ∂ν|
      ≤ ∫ z in oneSidedCylinder T' (tailPrefixWord y n), |branchWeight T' g (y.1 0) z - g y| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in oneSidedCylinder T' (tailPrefixWord y n), oneSidedVar (n + 1) g ∂ν :=
        setIntegral_mono_on (hp_int.integrableOn.sub (integrable_const _).integrableOn).abs
          (integrable_const _).integrableOn (measurableSet_oneSidedCylinder T' _) hpt
    _ = oneSidedVar (n + 1) g * ν.real (oneSidedCylinder T' (tailPrefixWord y n)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma partition_oneSidedCylinder_finset {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} {m k : ℕ} (hmk : m ≤ k) (u : Fin m → B)
    {f : OneSidedMarkovSpace T' → ℝ} (hf : Integrable f ν)
    [∀ w : Fin k → B, Decidable (∀ j : Fin m, w ⟨j.1, lt_of_lt_of_le j.2 hmk⟩ = u j)] :
    ∫ z in oneSidedCylinder T' u, f z ∂ν =
      ∑ w ∈ Finset.univ.filter
          (fun w : Fin k → B ↦ ∀ j : Fin m, w ⟨j.1, lt_of_lt_of_le j.2 hmk⟩ = u j),
        ∫ z in oneSidedCylinder T' w, f z ∂ν := by
  let S := Finset.univ.filter fun w : Fin k → B ↦
    ∀ j : Fin m, w ⟨j.1, lt_of_lt_of_le j.2 hmk⟩ = u j
  have hcov : (⋃ w ∈ S, oneSidedCylinder T' w) = oneSidedCylinder T' u := by
    ext z; simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_oneSidedCylinder_iff]
    exact ⟨fun ⟨w, hw, hz⟩ j ↦ (hz ⟨j.1, lt_of_lt_of_le j.2 hmk⟩).trans (hw j),
      fun hz ↦ ⟨fun i ↦ z.1 i.1, fun j ↦ hz j, fun _ ↦ rfl⟩⟩
  have hdisj : (↑S : Set (Fin k → B)).PairwiseDisjoint (oneSidedCylinder T') :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      hne (funext fun i ↦ (hz₁ i).symm.trans (hz₂ i))
  rw [← hcov, MeasureTheory.integral_biUnion_finset S
    (fun w _ ↦ measurableSet_oneSidedCylinder T' w) hdisj (fun _ _ ↦ hf.integrableOn)]

private lemma sftBranchTransferOp_one_eq_one_of_tendstoUniformly {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (hcyl : ∀ (n : ℕ) (y : OneSidedMarkovSpace T'),
      0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n)))
    (hg_pos : ∀ y, 0 < g y) (hunif : TendstoUniformly (finiteHorizonCondProb ν) g atTop)
    (z : OneSidedMarkovSpace T') : sftBranchTransferOp T' g (fun _ ↦ 1) z = 1 := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hunif.tendsto_at z).eventually (Ioi_mem_nhds (hg_pos z)))
  have hhead_pos : 0 < ν.real (oneSidedCylinder T' (headPrefixWord z N₀)) := by
    by_contra! hle0; have h0 := le_antisymm hle0 measureReal_nonneg
    have hgt : 0 < finiteHorizonCondProb ν N₀ z := hN₀ N₀ le_rfl
    rw [finiteHorizonCondProb_def, h0, zero_div] at hgt; exact lt_irrefl 0 hgt
  have hatom_pos : 0 < ν.real (oneSidedMarkovShift T' ⁻¹' oneSidedAtomSet T' (z.1 0)) := by
    have h1 : 0 < ν.real (oneSidedAtomSet T' (z.1 0)) :=
      hhead_pos.trans_le (measureReal_mono fun x hx ↦ hx 0)
    rwa [Measure.real,
      hmp.measure_preimage (measurableSet_oneSidedAtomSet T' _).nullMeasurableSet]
  obtain ⟨u₀, hu₀⟩ : (oneSidedMarkovShift T' ⁻¹' oneSidedAtomSet T' (z.1 0)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hatom_pos
    exact lt_irrefl 0 hatom_pos
  have hb₀ : T' (u₀.1 0) (z.1 0) := by have h1 : u₀.1 1 = z.1 0 := hu₀; rw [← h1]; exact u₀.2 0
  let S : Finset B := Finset.univ.filter fun b ↦ T' b (z.1 0)
  have hsum_n : ∀ n : ℕ, 1 ≤ n →
      ∑ b ∈ S, finiteHorizonCondProb ν n (oneSidedInverseBranch T' b z) = 1 := fun n hn ↦ by
    let w : Fin n → B := fun j ↦ z.1 j.1
    have hw_pos : 0 < ν.real (oneSidedCylinder T' w) := hcyl n (oneSidedMarkovCons _ z hb₀)
    have hpart : ∑ b : B, ν.real (oneSidedCylinder T' (Fin.cons b w)) =
        ν.real (oneSidedCylinder T' w) := by
      calc ∑ b : B, ν.real (oneSidedCylinder T' (Fin.cons b w))
          = ∑ b : B, ν.real (oneSidedAtomSet T' b ∩
              oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' w) :=
            Finset.sum_congr rfl fun b _ ↦
              congrArg ν.real (oneSidedAtomSet_inter_preimage_oneSidedCylinder T' b w).symm
        _ = ν.real (⋃ b ∈ (Finset.univ : Finset B),
              oneSidedAtomSet T' b ∩ oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' w) :=
            (measureReal_biUnion_finset (μ := ν) (s := Finset.univ)
              (f := fun b : B ↦
                oneSidedAtomSet T' b ∩ oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' w)
              (fun _ _ _ _ h12 ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
                h12 (h₁.1.symm.trans h₂.1))
              (fun b _ ↦ (measurableSet_oneSidedAtomSet T' b).inter
                (measurable_oneSidedMarkovShift T' (measurableSet_oneSidedCylinder T' w)))).symm
        _ = ν.real (oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' w) :=
            congrArg ν.real (by ext x; simp [oneSidedAtomSet_def])
        _ = ν.real (oneSidedCylinder T' w) := by
            simp only [Measure.real,
              hmp.measure_preimage (measurableSet_oneSidedCylinder T' w).nullMeasurableSet]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b ↦ T' b (z.1 0))] at hpart
    have hnot : ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ T' b (z.1 0)),
        ν.real (oneSidedCylinder T' (Fin.cons b w)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hemp_cyl : oneSidedCylinder T' (Fin.cons b w) = ∅ := by
          ext x; simp only [mem_oneSidedCylinder_iff, Set.mem_empty_iff_false, iff_false]
          intro hx; have hx0 : x.1 0 = b := hx 0
          have hx1 : x.1 1 = z.1 0 := hx ⟨1, Nat.succ_lt_succ hn⟩
          have hstep := x.2 0; rw [hx0, hx1] at hstep; exact (Finset.mem_filter.mp hb).2 hstep
        rw [hemp_cyl, measureReal_empty]
    rw [hnot, add_zero] at hpart
    have hterm : ∑ b ∈ S, finiteHorizonCondProb ν n (oneSidedInverseBranch T' b z) =
        (∑ b ∈ S, ν.real (oneSidedCylinder T' (Fin.cons b w))) /
          ν.real (oneSidedCylinder T' w) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbz : z ∈ oneSidedBranchDomain T' b := (Finset.mem_filter.mp hb).2
      rw [finiteHorizonCondProb_eq_div_tail hmp, oneSidedInverseBranch_of_mem hbz,
        headPrefixWord_eq_cons, oneSidedMarkovCons_val_zero]; rfl
    rw [hterm, hpart, div_self hw_pos.ne']
  rw [sftBranchTransferOp_one_eq_sum_filter]
  exact tendsto_nhds_unique
    (tendsto_sum_finset S fun b _ ↦ hunif.tendsto_at (oneSidedInverseBranch T' b z))
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hsum_n n hn).symm⟩))

/-- **Palmer–Parry–Walters uniform-convergence characterization under cylinder positivity**:
`IsGMeasure T' g ν` iff `g` is continuous, positive, and `finiteHorizonCondProb ν → g` uniformly.
-/
theorem isGMeasure_iff_tendstoUniformly_of_cylinder_pos {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (hcyl : ∀ (n : ℕ) (y : OneSidedMarkovSpace T'),
      0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n))) :
    IsGMeasure T' g ν ↔
      Continuous g ∧ (∀ y, 0 < g y) ∧ TendstoUniformly (finiteHorizonCondProb ν) g atTop := by
  classical
  refine ⟨fun hG ↦ ⟨hG.isGFunction.continuous, hG.isGFunction.pos, ?_⟩,
    fun ⟨hg_cont, hg_pos, hunif⟩ ↦ ?_⟩
  · rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_oneSidedVar_zero_of_continuous hG.isGFunction.continuous)) ε hε
    refine eventually_atTop.mpr ⟨max N 1, fun n hn y ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hpre_pos : 0 < ν.real
        (oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' (tailPrefixWord y n)) := by
      rw [Measure.real,
        hmp.measure_preimage (measurableSet_oneSidedCylinder T' _).nullMeasurableSet]
      exact hcyl n y
    have hvar_lt : oneSidedVar (n + 1) g < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (oneSidedVar_nonneg (n + 1) g)] using hN (n + 1) (by omega)
    rw [Real.dist_eq, abs_sub_comm]
    exact (hG.abs_finiteHorizonCondProb_sub_le hn1 hpre_pos).trans_lt hvar_lt
  · have hg_func : IsGFunction T' g := isGFunction_of_pos_of_sftBranchTransferOp_one hg_cont hg_pos
      (sftBranchTransferOp_one_eq_one_of_tendstoUniformly hmp hcyl hg_pos hunif)
    refine (isGMeasure_iff_cylinder_integral hg_func hmp).mpr fun m b u ↦ ?_
    let F : ℕ → OneSidedMarkovSpace T' → ℝ := fun k z ↦
      if z ∈ oneSidedBranchDomain T' b then finiteHorizonCondProb ν k (oneSidedInverseBranch T' b z)
      else 0
    have hF_meas : ∀ k, Measurable (F k) := fun k ↦ by
      have hfn_cont : Continuous (finiteHorizonCondProb ν k) :=
        continuous_iff_continuousAt.mpr fun y ↦ tendsto_const_nhds.congr' <|
          Filter.mem_of_superset
            ((isClopen_oneSidedCylinder T' (headPrefixWord y k)).isOpen.mem_nhds
              (self_mem_oneSidedCylinder_headPrefixWord y k))
            fun y' (hy' : y' ∈ oneSidedCylinder T' (headPrefixWord y k)) ↦
              finiteHorizonCondProb_congr ν fun j hj ↦ (hy' ⟨j, hj⟩).symm
      exact Measurable.ite (measurableSet_oneSidedBranchDomain T' b)
        (hfn_cont.measurable.comp (measurable_oneSidedInverseBranch T' b)) measurable_const
    have hF_bdd : ∀ k z, ‖F k z‖ ≤ 1 := fun k z ↦ by
      dsimp only [F]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (finiteHorizonCondProb_nonneg ν k _)]
        exact finiteHorizonCondProb_le_one ν k _
      · simp
    have hF_int : ∀ k, Integrable (F k) ν := fun k ↦
      Integrable.of_bound (hF_meas k).aestronglyMeasurable 1 (Eventually.of_forall (hF_bdd k))
    have hF_unif : TendstoUniformly F (branchWeight T' g b) atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with k hk z
      dsimp only [F]; by_cases hz : z ∈ oneSidedBranchDomain T' b
      · rw [ite_eq_left hz, branchWeight_of_mem hz]; exact hk (oneSidedInverseBranch T' b z)
      · rw [ite_eq_right hz, branchWeight_of_notMem hz, dist_self]; exact hε
    have hF_int_lim : Tendsto (fun k ↦ ∫ z in oneSidedCylinder T' u, F k z ∂ν) atTop
        (𝓝 (∫ z in oneSidedCylinder T' u, branchWeight T' g b z ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const 1).integrableOn
        (fun k ↦ Eventually.of_forall (hF_bdd k))
        (Eventually.of_forall fun z ↦ hF_unif.tendsto_at z)
    have hF_exact : ∀ k ≥ max m 1,
        ∫ z in oneSidedCylinder T' u, F k z ∂ν =
          ν.real (oneSidedCylinder T' (Fin.cons b u)) := fun k hk ↦ by
      have hmk : m ≤ k := (le_max_left m 1).trans hk
      have hk1 : 1 ≤ k := (le_max_right m 1).trans hk
      rw [partition_oneSidedCylinder_finset hmk u (hF_int k)]
      let S := Finset.univ.filter fun w : Fin k → B ↦
        ∀ j : Fin m, w ⟨j.1, lt_of_lt_of_le j.2 hmk⟩ = u j
      have hpart_rhs : ν.real (oneSidedCylinder T' (Fin.cons b u)) =
          ∑ w ∈ S, ν.real (oneSidedCylinder T' (Fin.cons b w)) := by
        have hcov : (⋃ w ∈ S, oneSidedCylinder T' (Fin.cons b w)) =
            oneSidedCylinder T' (Fin.cons b u) := by
          ext x; simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_oneSidedCylinder_iff]
          exact ⟨fun ⟨w, hw, hx⟩ ↦ Fin.cases (hx 0) fun j ↦
              (hx ⟨j.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.2 hmk)⟩).trans (hw j),
            fun hx ↦ ⟨fun i ↦ x.1 (i.1 + 1), fun j ↦ hx j.succ, Fin.cases (hx 0) fun _ ↦ rfl⟩⟩
        have hdisj : (↑S : Set (Fin k → B)).PairwiseDisjoint
            (fun w ↦ oneSidedCylinder T' (Fin.cons b w)) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
            hne (funext fun i ↦ (hx₁ i.succ).symm.trans (hx₂ i.succ))
        rw [← hcov, measureReal_biUnion_finset hdisj
          (fun w _ ↦ measurableSet_oneSidedCylinder T' (Fin.cons b w))]
      rw [hpart_rhs]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hne_w : (oneSidedCylinder T' w).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne_w
        by_cases hbw : T' b (w ⟨0, hk1⟩)
        · have hz₀_dom : z₀ ∈ oneSidedBranchDomain T' b := by
            rw [mem_oneSidedBranchDomain_iff, hz₀ ⟨0, hk1⟩]; exact hbw
          let y₀ := oneSidedInverseBranch T' b z₀
          have htail_y₀ : tailPrefixWord y₀ k = w := by
            ext i; dsimp only [y₀]; rw [tailPrefixWord_apply, oneSidedInverseBranch_of_mem hz₀_dom,
              oneSidedMarkovCons_val_succ, hz₀ i]
          have hhead_y₀ : headPrefixWord y₀ k = Fin.cons b w := by
            rw [headPrefixWord_eq_cons, htail_y₀]; dsimp only [y₀]
            rw [oneSidedInverseBranch_of_mem hz₀_dom, oneSidedMarkovCons_val_zero]
          have hconst : ∀ z ∈ oneSidedCylinder T' w, F k z = finiteHorizonCondProb ν k y₀ := by
            intro z hz
            have hz_dom : z ∈ oneSidedBranchDomain T' b := by
              rw [mem_oneSidedBranchDomain_iff, hz ⟨0, hk1⟩]; exact hbw
            dsimp only [F]; rw [ite_eq_left hz_dom]
            refine finiteHorizonCondProb_congr ν fun j hj ↦ ?_
            dsimp only [y₀]; rw [oneSidedInverseBranch_of_mem hz_dom,
              oneSidedInverseBranch_of_mem hz₀_dom]
            cases j with | zero => rfl | succ i => exact (hz ⟨i, by omega⟩).trans (hz₀ _).symm
          rw [setIntegral_congr_fun (measurableSet_oneSidedCylinder T' w) hconst,
            setIntegral_const, smul_eq_mul, finiteHorizonCondProb_eq_div_tail hmp, hhead_y₀,
            htail_y₀]
          exact mul_div_cancel₀ _ (htail_y₀ ▸ hcyl k y₀).ne'
        · have hF0 : ∀ z ∈ oneSidedCylinder T' w, F k z = 0 := fun z hz ↦ by
            have hnot_dom : z ∉ oneSidedBranchDomain T' b := by
              rw [mem_oneSidedBranchDomain_iff, hz ⟨0, hk1⟩]; exact hbw
            dsimp only [F]; rw [ite_eq_right hnot_dom]
          have hemp_cons : oneSidedCylinder T' (Fin.cons b w) = ∅ := by
            ext x; simp only [mem_oneSidedCylinder_iff, Set.mem_empty_iff_false, iff_false]
            intro hx; have hx0 : x.1 0 = b := hx 0
            have hx1 : x.1 1 = w ⟨0, hk1⟩ := hx ⟨1, Nat.succ_lt_succ hk1⟩
            have hstep := x.2 0; rw [hx0, hx1] at hstep; exact hbw hstep
          rw [setIntegral_congr_fun (measurableSet_oneSidedCylinder T' w) hF0, integral_zero,
            hemp_cons, measureReal_empty]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne_w, setIntegral_empty]
        have hemp_cons : oneSidedCylinder T' (Fin.cons b w) = ∅ := by
          ext x; simp only [mem_oneSidedCylinder_iff, Set.mem_empty_iff_false, iff_false]
          exact fun hx ↦ hne_w ⟨oneSidedMarkovShift T' x, fun i ↦ hx i.succ⟩
        rw [hemp_cons, measureReal_empty]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max m 1, fun k hk ↦ (hF_exact k hk).symm⟩))
      hF_int_lim

/-- Existential `IsSomeGMeasure` form under cylinder positivity. -/
theorem isSomeGMeasure_iff_tendstoUniformly_of_cylinder_pos {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (hcyl : ∀ (n : ℕ) (y : OneSidedMarkovSpace T'),
      0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n))) :
    IsSomeGMeasure T' ν ↔
      ∃ g : OneSidedMarkovSpace T' → ℝ,
        Continuous g ∧ (∀ y, 0 < g y) ∧ TendstoUniformly (finiteHorizonCondProb ν) g atTop :=
  exists_congr fun _ ↦ isGMeasure_iff_tendstoUniformly_of_cylinder_pos hmp hcyl

/-- **Palmer–Parry–Walters uniform-convergence characterization on irreducible SFTs**. -/
theorem isGMeasure_iff_tendstoUniformly_of_isIrreducible {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (hirr : (Matrix.transitionMatrix ℝ T').IsIrreducible) :
    IsGMeasure T' g ν ↔
      Continuous g ∧ (∀ y, 0 < g y) ∧
        (∀ (n : ℕ) (y : OneSidedMarkovSpace T'),
          0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n))) ∧
        TendstoUniformly (finiteHorizonCondProb ν) g atTop := by
  refine ⟨fun hG ↦ ?_, fun ⟨hg_c, hg_p, hcyl, hunif⟩ ↦
    (isGMeasure_iff_tendstoUniformly_of_cylinder_pos hmp hcyl).mpr ⟨hg_c, hg_p, hunif⟩⟩
  have hcyl := hG.measureReal_oneSidedCylinder_tailPrefixWord_pos_of_isIrreducible hirr
  obtain ⟨hg_c, hg_p, hunif⟩ := (isGMeasure_iff_tendstoUniformly_of_cylinder_pos hmp hcyl).mp hG
  exact ⟨hg_c, hg_p, hcyl, hunif⟩

/-- Existential `IsSomeGMeasure` form on irreducible SFTs (`main.tex`, lines 217–223, repaired). -/
theorem isSomeGMeasure_iff_tendstoUniformly_of_isIrreducible {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (hirr : (Matrix.transitionMatrix ℝ T').IsIrreducible) :
    IsSomeGMeasure T' ν ↔
      ∃ g : OneSidedMarkovSpace T' → ℝ,
        Continuous g ∧ (∀ y, 0 < g y) ∧
          (∀ (n : ℕ) (y : OneSidedMarkovSpace T'),
            0 < ν.real (oneSidedCylinder T' (tailPrefixWord y n))) ∧
          TendstoUniformly (finiteHorizonCondProb ν) g atTop :=
  exists_congr fun _ ↦ isGMeasure_iff_tendstoUniformly_of_isIrreducible hmp hirr

end CylinderPositivityAndBounds

section ErratumTwoCounterexample

/-- Reducible transition relation on `Fin 4` decomposing `(Fin 4)^ℕ` into `{0, 1}^ℕ ⊔ {2, 3}^ℕ`. -/
def ReducibleTwoCompRel (i j : Fin 4) : Prop := i.1 / 2 = j.1 / 2
lemma reducibleTwoCompRel_def (i j : Fin 4) : ReducibleTwoCompRel i j = (i.1 / 2 = j.1 / 2) := rfl
@[simp, grind =] lemma reducibleTwoCompRel_iff {i j : Fin 4} :
    ReducibleTwoCompRel i j ↔ i.1 / 2 = j.1 / 2 := Iff.rfl

/-- `Dynamics.bernoulliOneSidedFinTwo` is shift-invariant on
`OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem measurePreserving_bernoulliOneSidedFinTwo :
    MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2)))
      bernoulliOneSidedFinTwo bernoulliOneSidedFinTwo :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).measurePreserving_oneSidedMarkovShift_nu

/-- `Dynamics.bernoulliOneSidedFinTwo` is a $g$-measure for `1 / 2` on `FullRel (Fin 2)`. -/
theorem isGMeasure_bernoulliOneSidedFinTwo :
    IsGMeasure (FullRel (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) bernoulliOneSidedFinTwo := by
  have hG := IsRuelleGibbsEquilibrium.isGMeasure
    (isRuelleGibbsEquilibrium_bernoulli_fin_two (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
  have hrw : ruelleNormalizedWeight (FullRel (Fin 2)) 0 2 (fun _ ↦ 1) = fun _ ↦ (1 / 2 : ℝ) := by
    ext y; rw [ruelleNormalizedWeight_def]; norm_num
  rwa [hrw] at hG

/-- Real cylinder evaluation `bernoulliOneSidedFinTwo.real [w] = (1 / 2)^n`. -/
theorem bernoulliOneSidedFinTwo_real_oneSidedCylinder {n : ℕ} (w : Fin n → Fin 2) :
    bernoulliOneSidedFinTwo.real (oneSidedCylinder (FullRel (Fin 2)) w) = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [show oneSidedCylinder (FullRel (Fin 2)) w = Set.univ by ext x; simp,
      probReal_univ, pow_zero]
  | succ k ih =>
    have h3 := (isGMeasure_iff_cylinder_integral isGMeasure_bernoulliOneSidedFinTwo.isGFunction
      measurePreserving_bernoulliOneSidedFinTwo).mp isGMeasure_bernoulliOneSidedFinTwo k (w 0)
      (Fin.tail w)
    have hbw : ∀ z, branchWeight (FullRel (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) (w 0) z = 1 / 2 :=
      fun z ↦ branchWeight_of_mem (show z ∈ oneSidedBranchDomain _ (w 0) from trivial)
    rw [← Fin.cons_self_tail w, h3]
    simp_rw [hbw, setIntegral_const, smul_eq_mul, ih (Fin.tail w), pow_succ]

lemma bernoulliOneSidedFinTwo_oneSidedCylinder {n : ℕ} (w : Fin n → Fin 2) :
    bernoulliOneSidedFinTwo (oneSidedCylinder (FullRel (Fin 2)) w) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
    bernoulliOneSidedFinTwo_real_oneSidedCylinder,
    ENNReal.ofReal_pow (by positivity), show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]

/-- **Erratum 2 counterexample (`main.tex`, lines 217–223)**: on `ReducibleTwoCompRel`, `g ≡ 1 / 2`
satisfies `IsStrictGFunction` and the pushed-forward `(1/2, 1/2)`-Bernoulli measure `ν` satisfies
`IsGMeasure`, yet `finiteHorizonCondProb ν` fails to converge uniformly to `g`. -/
theorem exists_reducible_isStrictGFunction_isGMeasure_not_tendstoUniformly :
    ¬ (Matrix.transitionMatrix ℝ ReducibleTwoCompRel).IsIrreducible ∧
    ∃ (g : OneSidedMarkovSpace ReducibleTwoCompRel → ℝ)
      (ν : Measure (OneSidedMarkovSpace ReducibleTwoCompRel))
      (y : OneSidedMarkovSpace ReducibleTwoCompRel),
      IsStrictGFunction ReducibleTwoCompRel g ∧ IsGMeasure ReducibleTwoCompRel g ν ∧
      ν.real (oneSidedCylinder ReducibleTwoCompRel (tailPrefixWord y 1)) = 0 ∧
      ¬ TendstoUniformly (finiteHorizonCondProb ν) g atTop := by
  classical
  refine ⟨?_, ?_⟩
  · intro hirr
    obtain ⟨r, _, hpow⟩ := (Matrix.isIrreducible_iff_exists_pow_pos
      (Matrix.transitionMatrix_nonneg ℝ ReducibleTwoCompRel)).mp hirr 0 2
    obtain ⟨v, hv, hv0, hvr⟩ := exists_isMarkovWord_of_pow_pos hpow
    have hinv : ∀ k : Fin (r + 1), (v k).1 / 2 = 0 := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => change (v 0).1 / 2 = 0; rw [hv0]; norm_num
      | succ m ih => exact (reducibleTwoCompRel_iff.mp (hv ⟨m, by omega⟩)).symm.trans (ih _)
    have hlast := hinv (Fin.last r); rw [hvr] at hlast; norm_num at hlast
  · let g : OneSidedMarkovSpace ReducibleTwoCompRel → ℝ := fun _ ↦ 1 / 2
    have hg_strict : IsStrictGFunction ReducibleTwoCompRel g := by
      refine ⟨continuous_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun z ↦ ?_⟩
      rw [sftBranchTransferOp_def, Fin.sum_univ_four, mul_one, mul_one, mul_one, mul_one,
        branchWeight_def, branchWeight_def, branchWeight_def, branchWeight_def,
        Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
      simp only [mem_oneSidedBranchDomain_iff, reducibleTwoCompRel_iff, g]
      generalize z.1 0 = c; fin_cases c <;> norm_num
    let emb : OneSidedMarkovSpace (FullRel (Fin 2)) → OneSidedMarkovSpace ReducibleTwoCompRel :=
      oneSidedFactorMap (fun a : Fin 2 ↦ (⟨a.1, by omega⟩ : Fin 4))
        (fun a a' _ ↦ by rw [reducibleTwoCompRel_iff]; dsimp; omega)
    have hemb_m : Measurable emb := measurable_oneSidedFactorMap _ _
    let ν : Measure (OneSidedMarkovSpace ReducibleTwoCompRel) :=
      Measure.map emb bernoulliOneSidedFinTwo
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hemb_m .univ, Set.preimage_univ, measure_univ]⟩
    have hν_mp : MeasurePreserving (oneSidedMarkovShift ReducibleTwoCompRel) ν ν := by
      refine ⟨measurable_oneSidedMarkovShift _, ?_⟩
      have hcomm : oneSidedMarkovShift ReducibleTwoCompRel ∘ emb =
          emb ∘ oneSidedMarkovShift (FullRel (Fin 2)) :=
        funext fun x ↦ oneSidedMarkovShift_oneSidedFactorMap _ _ x
      rw [Measure.map_map (measurable_oneSidedMarkovShift _) hemb_m, hcomm,
        ← Measure.map_map hemb_m (measurable_oneSidedMarkovShift _),
        measurePreserving_bernoulliOneSidedFinTwo.map_eq]
    have hν_cyl : ∀ {n : ℕ} (w : Fin n → Fin 4),
        ν.real (oneSidedCylinder ReducibleTwoCompRel w) =
          if ∀ j : Fin n, (w j).1 < 2 then (1 / 2 : ℝ) ^ n else 0 := by
      intro n w; rw [Measure.real, Measure.map_apply hemb_m (measurableSet_oneSidedCylinder _ w)]
      by_cases hw : ∀ j : Fin n, (w j).1 < 2
      · rw [ite_eq_left hw]; let w' : Fin n → Fin 2 := fun j ↦ ⟨(w j).1, hw j⟩
        have hpre : emb ⁻¹' oneSidedCylinder ReducibleTwoCompRel w =
            oneSidedCylinder (FullRel (Fin 2)) w' := by
          ext x; simp [mem_oneSidedCylinder_iff, emb, Fin.ext_iff, w']
        rw [hpre, ← Measure.real, bernoulliOneSidedFinTwo_real_oneSidedCylinder]
      · rw [ite_eq_right hw]; push Not at hw; obtain ⟨j₀, hj₀⟩ := hw
        have hpre : emb ⁻¹' oneSidedCylinder ReducibleTwoCompRel w = ∅ := by
          ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, Set.mem_empty_iff_false,
            iff_false, emb, oneSidedFactorMap_val_apply]
          intro hx; have hxj := congrArg Fin.val (hx j₀); dsimp at hxj; omega
        rw [hpre, measure_empty, ENNReal.toReal_zero]
    have hG : IsGMeasure ReducibleTwoCompRel g ν := by
      refine (isGMeasure_iff_cylinder_integral hg_strict.isGFunction hν_mp).mpr fun n b w ↦ ?_
      have hcompl : ν {z : OneSidedMarkovSpace ReducibleTwoCompRel | 2 ≤ (z.1 0).1} = 0 := by
        have hm_set : MeasurableSet
            {z : OneSidedMarkovSpace ReducibleTwoCompRel | 2 ≤ (z.1 0).1} :=
          (measurableSet_of_countable_singleton {c : Fin 4 | 2 ≤ c.1}).preimage
            (measurable_val_apply_oneSided _ 0)
        dsimp only [ν]; rw [Measure.map_apply hemb_m hm_set]
        have hemp : emb ⁻¹' {z : OneSidedMarkovSpace ReducibleTwoCompRel | 2 ≤ (z.1 0).1} = ∅ := by
          ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          change ¬ 2 ≤ ((emb x).1 0).1; dsimp [emb]; omega
        rw [hemp, measure_empty]
      have hae_lt2 : ∀ᵐ z ∂ν, (z.1 0).1 < 2 := by
        rw [ae_iff, show {z : OneSidedMarkovSpace ReducibleTwoCompRel | ¬ (z.1 0).1 < 2} =
          {z | 2 ≤ (z.1 0).1} by ext z; simp; omega]; exact hcompl
      let bw : Fin (n + 1) → Fin 4 := Fin.cons b w
      by_cases hw : ∀ j : Fin n, (w j).1 < 2
      · by_cases hb : b.1 < 2
        · have hcons : ∀ j : Fin (n + 1), (bw j).1 < 2 := Fin.cases hb hw
          have hae_eq : branchWeight ReducibleTwoCompRel g b =ᵐ[ν] fun _ ↦ (1 / 2 : ℝ) :=
            hae_lt2.mono fun z hz ↦ by
              have hdom : z ∈ oneSidedBranchDomain ReducibleTwoCompRel b := by
                rw [mem_oneSidedBranchDomain_iff, reducibleTwoCompRel_iff]; omega
              rw [branchWeight_of_mem hdom]
          rw [show Fin.cons b w = bw from rfl, hν_cyl bw, ite_eq_left hcons,
            setIntegral_congr_ae (measurableSet_oneSidedCylinder _ w)
              (hae_eq.mono fun z hz _ ↦ hz),
            setIntegral_const, smul_eq_mul, hν_cyl w, ite_eq_left hw, pow_succ]
        · have hcons : ¬ ∀ j : Fin (n + 1), (bw j).1 < 2 := fun h ↦ hb (h 0)
          have hae_eq : branchWeight ReducibleTwoCompRel g b =ᵐ[ν] fun _ ↦ (0 : ℝ) :=
            hae_lt2.mono fun z hz ↦ by
              have hdom : z ∉ oneSidedBranchDomain ReducibleTwoCompRel b := by
                rw [mem_oneSidedBranchDomain_iff, reducibleTwoCompRel_iff]; omega
              rw [branchWeight_of_notMem hdom]
          rw [show Fin.cons b w = bw from rfl, hν_cyl bw, ite_eq_right hcons,
            setIntegral_congr_ae (measurableSet_oneSidedCylinder _ w)
              (hae_eq.mono fun z hz _ ↦ hz), integral_zero]
      · have hcons : ¬ ∀ j : Fin (n + 1), (bw j).1 < 2 := fun h ↦ hw fun j ↦ h j.succ
        have hnull_w : ν (oneSidedCylinder ReducibleTwoCompRel w) = 0 := by
          have hrw := hν_cyl w; rw [ite_eq_right hw] at hrw
          exact ((ENNReal.toReal_eq_zero_iff _).mp hrw).resolve_right (measure_ne_top ν _)
        rw [show Fin.cons b w = bw from rfl, hν_cyl bw, ite_eq_right hcons,
          setIntegral_measure_zero _ hnull_w]
    let y₂ : OneSidedMarkovSpace ReducibleTwoCompRel := ⟨fun _ ↦ 2, fun _ ↦ rfl⟩
    have hy₂_zero : ∀ n ≥ 1,
        ν.real (oneSidedCylinder ReducibleTwoCompRel (tailPrefixWord y₂ n)) = 0 := fun n hn ↦ by
      rw [hν_cyl, ite_eq_right]; intro hall; have := hall ⟨0, hn⟩; simp [y₂] at this
    refine ⟨g, ν, y₂, hg_strict, hG, hy₂_zero 1 le_rfl, fun hunif ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (1 / 4) (by norm_num))
    have hdist := hN (max N 1) (le_max_left N 1) y₂
    rw [finiteHorizonCondProb_eq_div_tail hν_mp, hy₂_zero (max N 1) (le_max_right N 1), div_zero,
      Real.dist_eq] at hdist
    dsimp [g] at hdist; norm_num at hdist

end ErratumTwoCounterexample
end FiniteHorizonAndConvergence

/-! ### 6. Bad Configurations, Obstruction Theorem, and `[Nontrivial]` Witnesses -/

section BadConfigurationsAndWitnesses

/-- **Bad configuration** (`main.tex`, lines 226–236): `y` is a bad configuration for `ν` if there
exists `c > 0` such that for every `n : ℕ`, there exist `yOver, yUnder` agreeing with `y` on
`0..n` and a horizon shift `m : ℕ` with separated finite-horizon conditional probabilities at
`n + m`. -/
def IsBadConfiguration {B : Type*} [MeasurableSpace B] {T' : B → B → Prop}
    (ν : Measure (OneSidedMarkovSpace T')) (y : OneSidedMarkovSpace T') : Prop :=
  ∃ c > 0, ∀ n : ℕ, ∃ yOver yUnder : OneSidedMarkovSpace T',
    OneSidedAgreesUpTo (n + 1) yOver y ∧ OneSidedAgreesUpTo (n + 1) yUnder y ∧
    ∃ m : ℕ,
      0 < ν.real (oneSidedMarkovShift T' ⁻¹'
        oneSidedCylinder T' (tailPrefixWord yOver (n + m))) ∧
      0 < ν.real (oneSidedMarkovShift T' ⁻¹'
        oneSidedCylinder T' (tailPrefixWord yUnder (n + m))) ∧
      c ≤ finiteHorizonCondProb ν (n + m) yOver - finiteHorizonCondProb ν (n + m) yUnder
lemma isBadConfiguration_def {B : Type*} [MeasurableSpace B] {T' : B → B → Prop}
    (ν : Measure (OneSidedMarkovSpace T')) (y : OneSidedMarkovSpace T') :
    IsBadConfiguration ν y = (∃ c > 0, ∀ n : ℕ, ∃ yOver yUnder : OneSidedMarkovSpace T',
      OneSidedAgreesUpTo (n + 1) yOver y ∧ OneSidedAgreesUpTo (n + 1) yUnder y ∧
      ∃ m : ℕ,
        0 < ν.real (oneSidedMarkovShift T' ⁻¹'
          oneSidedCylinder T' (tailPrefixWord yOver (n + m))) ∧
        0 < ν.real (oneSidedMarkovShift T' ⁻¹'
          oneSidedCylinder T' (tailPrefixWord yUnder (n + m))) ∧
        c ≤ finiteHorizonCondProb ν (n + m) yOver - finiteHorizonCondProb ν (n + m) yUnder) := rfl
@[simp, grind =] lemma isBadConfiguration_iff {B : Type*} [MeasurableSpace B] {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} {y : OneSidedMarkovSpace T'} :
    IsBadConfiguration ν y ↔ ∃ c > 0, ∀ n : ℕ, ∃ yOver yUnder : OneSidedMarkovSpace T',
      OneSidedAgreesUpTo (n + 1) yOver y ∧ OneSidedAgreesUpTo (n + 1) yUnder y ∧
      ∃ m : ℕ,
        0 < ν.real (oneSidedMarkovShift T' ⁻¹'
          oneSidedCylinder T' (tailPrefixWord yOver (n + m))) ∧
        0 < ν.real (oneSidedMarkovShift T' ⁻¹'
          oneSidedCylinder T' (tailPrefixWord yUnder (n + m))) ∧
        c ≤ finiteHorizonCondProb ν (n + m) yOver - finiteHorizonCondProb ν (n + m) yUnder :=
  Iff.rfl

/-- **Bad-configuration obstruction** (`main.tex`, lines 236–238): if `ν` admits a bad
configuration, then `¬ IsSomeGMeasure T' ν`. -/
theorem not_isSomeGMeasure_of_exists_isBadConfiguration {B : Type*} [Fintype B]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {ν : Measure (OneSidedMarkovSpace T')}
    (hbad : ∃ y, IsBadConfiguration ν y) : ¬ IsSomeGMeasure T' ν := by
  rintro ⟨g, hG⟩; rcases hbad with ⟨y, c, hc_pos, hN⟩
  obtain ⟨N, hclose_set⟩ := exists_oneSidedAgreesUpTo_subset_of_mem_nhds
    (hG.isGFunction.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (g y) (ε := c / 4) (by linarith)))
  have hclose : ∀ z : OneSidedMarkovSpace T', OneSidedAgreesUpTo N z y → |g z - g y| < c / 4 :=
    fun z hz ↦ by
      have hmem : g z ∈ Metric.ball (g y) (c / 4) := hclose_set hz
      rwa [Metric.mem_ball, Real.dist_eq] at hmem
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (tendsto_oneSidedVar_zero_of_continuous hG.isGFunction.continuous)) (c / 4) (by linarith)
  let n₀ : ℕ := max N (max K 1)
  obtain ⟨yOver, yUnder, hOver, hUnder, m, hposOver, hposUnder, hgap⟩ := hN n₀
  have hOverN : OneSidedAgreesUpTo N yOver y :=
    fun k hk ↦ hOver k (lt_of_lt_of_le hk (Nat.le_succ_of_le (le_max_left N _)))
  have hUnderN : OneSidedAgreesUpTo N yUnder y :=
    fun k hk ↦ hUnder k (lt_of_lt_of_le hk (Nat.le_succ_of_le (le_max_left N _)))
  have hn1 : 1 ≤ n₀ + m :=
    (le_max_right K 1).trans ((le_max_right N _).trans (Nat.le_add_right n₀ m))
  have hK_le : K ≤ n₀ + m :=
    (le_max_left K 1).trans ((le_max_right N _).trans (Nat.le_add_right n₀ m))
  have hvar_lt : oneSidedVar (n₀ + m + 1) g < c / 4 := by
    simpa [Real.dist_eq, abs_of_nonneg (oneSidedVar_nonneg (n₀ + m + 1) g)] using
      hK (n₀ + m + 1) (by omega)
  have hb1 := (hG.abs_finiteHorizonCondProb_sub_le hn1 hposOver).trans_lt hvar_lt
  have hb2 := (hG.abs_finiteHorizonCondProb_sub_le hn1 hposUnder).trans_lt hvar_lt
  have hc1 := hclose yOver hOverN; have hc2 := hclose yUnder hUnderN
  linarith [le_abs_self (finiteHorizonCondProb ν (n₀ + m) yOver - g yOver),
    le_abs_self (g yOver - g y), le_abs_self (g y - g yUnder), abs_sub_comm (g y) (g yUnder),
    le_abs_self (g yUnder - finiteHorizonCondProb ν (n₀ + m) yUnder),
    abs_sub_comm (g yUnder) (finiteHorizonCondProb ν (n₀ + m) yUnder)]

section WitnessesOnFinTwo

/-- Negative `[Nontrivial]` witness for `Dynamics.IsGFunction`: `1 / 3` fails normalization. -/
theorem not_isGFunction_const_third_fullRel_fin_two :
    ¬ IsGFunction (FullRel (Fin 2)) (fun _ ↦ (1 / 3 : ℝ)) := by
  intro hg; let x₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  have h1 := hg.sftBranchTransferOp_one x₀
  rw [sftBranchTransferOp_def, Fin.sum_univ_two,
    branchWeight_of_mem (show x₀ ∈ oneSidedBranchDomain (FullRel (Fin 2)) 0 from trivial),
    branchWeight_of_mem (show x₀ ∈ oneSidedBranchDomain (FullRel (Fin 2)) 1 from trivial)] at h1
  norm_num at h1

/-- Positive `[Nontrivial]` witness for `IsStrictGFunction`, `IsSomeGMeasure`, and absence of bad
configurations on `FullRel (Fin 2)`. -/
theorem isStrictGFunction_and_not_isBadConfiguration_bernoulliOneSidedFinTwo :
    IsStrictGFunction (FullRel (Fin 2)) (fun _ ↦ (1 / 2 : ℝ)) ∧
      IsSomeGMeasure (FullRel (Fin 2)) bernoulliOneSidedFinTwo ∧
      ∀ y, ¬ IsBadConfiguration bernoulliOneSidedFinTwo y :=
  ⟨isStrictGFunction_iff_isGFunction_fullRel.mpr isGMeasure_bernoulliOneSidedFinTwo.isGFunction,
    isGMeasure_bernoulliOneSidedFinTwo.isSomeGMeasure,
    fun y hy ↦ not_isSomeGMeasure_of_exists_isBadConfiguration ⟨y, hy⟩
      isGMeasure_bernoulliOneSidedFinTwo.isSomeGMeasure⟩

/-- Mixture `(1/4) δ_{0^∞} + (1/4) δ_{1^∞} + (1/2) bernoulliOneSidedFinTwo`: full-support
shift-invariant probability measure with a bad configuration at `0^∞` and hence not a $g$-measure.
-/
theorem exists_nontrivial_isBadConfiguration_and_not_isSomeGMeasure :
    ∃ (ν : Measure (OneSidedMarkovSpace (FullRel (Fin 2))))
      (y : OneSidedMarkovSpace (FullRel (Fin 2))),
      IsProbabilityMeasure ν ∧ MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2))) ν ν ∧
      (∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin 2))),
        0 < ν.real (oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord z n))) ∧
      IsBadConfiguration ν y ∧ ¬ IsSomeGMeasure (FullRel (Fin 2)) ν := by
  classical
  let z₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  let z₁ : OneSidedMarkovSpace (FullRel (Fin 2)) := ⟨fun _ ↦ 1, fun _ ↦ trivial⟩
  let ν : Measure (OneSidedMarkovSpace (FullRel (Fin 2))) :=
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac z₀ + (4 : ℝ≥0∞)⁻¹ • Measure.dirac z₁ +
      (2 : ℝ≥0∞)⁻¹ • bernoulliOneSidedFinTwo
  have hquarter : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_mul]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      measure_univ, mul_one, hquarter, ENNReal.inv_two_add_inv_two]⟩
  have hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2))) ν ν := by
    refine ⟨measurable_oneSidedMarkovShift _, ?_⟩
    have hz₀ : oneSidedMarkovShift (FullRel (Fin 2)) z₀ = z₀ := rfl
    have hz₁ : oneSidedMarkovShift (FullRel (Fin 2)) z₁ = z₁ := rfl
    ext s hs
    simp only [ν, Measure.map_apply (measurable_oneSidedMarkovShift _) hs, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurable_oneSidedMarkovShift _ hs), Measure.dirac_apply' _ hs,
      measurePreserving_bernoulliOneSidedFinTwo.measure_preimage hs.nullMeasurableSet]
    have hi₀ : (oneSidedMarkovShift (FullRel (Fin 2)) ⁻¹' s).indicator
        (1 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ≥0∞) z₀ = s.indicator 1 z₀ := by
      by_cases h : z₀ ∈ s <;> simp [hz₀, h]
    have hi₁ : (oneSidedMarkovShift (FullRel (Fin 2)) ⁻¹' s).indicator
        (1 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ≥0∞) z₁ = s.indicator 1 z₁ := by
      by_cases h : z₁ ∈ s <;> simp [hz₁, h]
    rw [hi₀, hi₁]
  have hν_real_cyl : ∀ {m : ℕ} (w : Fin m → Fin 2),
      ν.real (oneSidedCylinder (FullRel (Fin 2)) w) =
        (if z₀ ∈ oneSidedCylinder (FullRel (Fin 2)) w then (1 / 4 : ℝ) else 0) +
        (if z₁ ∈ oneSidedCylinder (FullRel (Fin 2)) w then (1 / 4 : ℝ) else 0) +
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m w; have hS := measurableSet_oneSidedCylinder (FullRel (Fin 2)) w
    have h4_ne : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have h2_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
    have hind_ne (z : OneSidedMarkovSpace (FullRel (Fin 2))) :
        (oneSidedCylinder (FullRel (Fin 2)) w).indicator
          (1 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ≥0∞) z ≠ ⊤ := by
      by_cases hz : z ∈ oneSidedCylinder (FullRel (Fin 2)) w <;> simp [hz]
    have ht0 := ENNReal.mul_ne_top h4_ne (hind_ne z₀)
    have ht1 := ENNReal.mul_ne_top h4_ne (hind_ne z₁)
    have ht2 := ENNReal.mul_ne_top h2_ne (ENNReal.pow_ne_top h2_ne (n := m))
    have hval : ν (oneSidedCylinder (FullRel (Fin 2)) w) =
        (4 : ℝ≥0∞)⁻¹ * (oneSidedCylinder (FullRel (Fin 2)) w).indicator 1 z₀ +
        (4 : ℝ≥0∞)⁻¹ * (oneSidedCylinder (FullRel (Fin 2)) w).indicator 1 z₁ +
        (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ m := by
      simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hS, smul_eq_mul, bernoulliOneSidedFinTwo_oneSidedCylinder]
    rw [Measure.real, hval, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ht0, ht1⟩) ht2,
      ENNReal.toReal_add ht0 ht1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat, one_div, one_div]
    by_cases h0 : z₀ ∈ oneSidedCylinder (FullRel (Fin 2)) w <;>
      by_cases h1 : z₁ ∈ oneSidedCylinder (FullRel (Fin 2)) w <;> simp [h0, h1]
  have hcyl_pos : ∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin 2))),
      0 < ν.real (oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord z n)) := fun n z ↦ by
    rw [hν_real_cyl]; have hp : 0 < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
    split_ifs <;> linarith
  have hbad : IsBadConfiguration ν z₀ := by
    refine ⟨1 / 6, by norm_num, fun n₀ ↦ ?_⟩
    let K : ℕ := max (n₀ + 1) 2
    let yUnder : OneSidedMarkovSpace (FullRel (Fin 2)) :=
      ⟨fun k ↦ if k < K then 0 else 1, fun _ ↦ trivial⟩
    refine ⟨z₀, yUnder, fun _ _ ↦ rfl, fun k hk ↦ ?_, K - n₀, ?_⟩
    · change (if k < K then (0 : Fin 2) else 1) = 0
      rw [ite_eq_left (lt_of_lt_of_le hk (le_max_left (n₀ + 1) 2))]
    · let n : ℕ := n₀ + (K - n₀)
      have hnK : n = K := Nat.add_sub_of_le ((Nat.le_succ n₀).trans (le_max_left _ 2))
      have hn2 : 2 ≤ n := hnK ▸ le_max_right _ 2
      have hpre_pos : ∀ z, 0 < ν.real (oneSidedMarkovShift (FullRel (Fin 2)) ⁻¹'
          oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord z n)) := fun z ↦ by
        rw [Measure.real,
          hν_mp.measure_preimage (measurableSet_oneSidedCylinder _ _).nullMeasurableSet]
        exact hcyl_pos n z
      refine ⟨hpre_pos z₀, hpre_pos yUnder, ?_⟩
      have hz0_head := self_mem_oneSidedCylinder_headPrefixWord z₀ n
      have hz1_not_head : z₁ ∉ oneSidedCylinder (FullRel (Fin 2)) (headPrefixWord z₀ n) :=
        fun h ↦ Fin.zero_ne_one (h 0).symm
      have hz0_tail : z₀ ∈ oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord z₀ n) := fun _ ↦ rfl
      have hz1_not_tail : z₁ ∉ oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord z₀ n) :=
        fun h ↦ Fin.zero_ne_one (h ⟨0, by omega⟩).symm
      have hOver_ge : 2 / 3 ≤ finiteHorizonCondProb ν n z₀ := by
        rw [finiteHorizonCondProb_eq_div_tail hν_mp, hν_real_cyl, hν_real_cyl,
          ite_eq_left hz0_head, ite_eq_right hz1_not_head, ite_eq_left hz0_tail,
          ite_eq_right hz1_not_tail]
        let p : ℝ := (1 / 2 : ℝ) ^ (n + 1)
        have hp_pos : 0 < p := by positivity
        have hp_le : p ≤ 1 / 8 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 1)).trans_eq
            (by norm_num)
        have hden_pos : 0 < (1 / 4 : ℝ) + 0 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
        rw [le_div_iff₀ hden_pos]
        have hpow_n : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = p := by dsimp [p]; ring
        linarith
      have hz0_not_utail : z₀ ∉ oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord yUnder n) := by
        intro h; have hK := h ⟨K - 1, by omega⟩
        change (0 : Fin 2) = if K - 1 + 1 < K then 0 else 1 at hK
        rw [show K - 1 + 1 = K by omega, ite_eq_right (lt_irrefl K)] at hK
        exact Fin.zero_ne_one hK
      have hz1_not_utail : z₁ ∉ oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord yUnder n) := by
        intro h; have h0 := h ⟨0, by omega⟩
        change (1 : Fin 2) = if 1 < K then 0 else 1 at h0
        rw [ite_eq_left (by omega : 1 < K)] at h0; exact Fin.zero_ne_one h0.symm
      have hz0_not_uhead : z₀ ∉ oneSidedCylinder (FullRel (Fin 2)) (headPrefixWord yUnder n) :=
        fun h ↦ hz0_not_utail fun j ↦ h j.succ
      have hz1_not_uhead : z₁ ∉ oneSidedCylinder (FullRel (Fin 2)) (headPrefixWord yUnder n) :=
        fun h ↦ hz1_not_utail fun j ↦ h j.succ
      have hUnder_eq : finiteHorizonCondProb ν n yUnder = 1 / 2 := by
        rw [finiteHorizonCondProb_eq_div_tail hν_mp, hν_real_cyl, hν_real_cyl,
          ite_eq_right hz0_not_uhead, ite_eq_right hz1_not_uhead, ite_eq_right hz0_not_utail,
          ite_eq_right hz1_not_utail, pow_succ]
        have hpos_pow : (1 / 2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp [hpos_pow]; ring
      linarith
  exact ⟨ν, z₀, hν_prob, hν_mp, hcyl_pos, hbad,
    not_isSomeGMeasure_of_exists_isBadConfiguration ⟨z₀, hbad⟩⟩

end WitnessesOnFinTwo
end BadConfigurationsAndWitnesses
end Dynamics

end Papers.arxiv_2101_00608
