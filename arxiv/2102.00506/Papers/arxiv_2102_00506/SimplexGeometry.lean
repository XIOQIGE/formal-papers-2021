module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, "Kraus operators and
symmetric groups", arXiv:2102.00506, https://arxiv.org/abs/2102.00506 (DOI:
10.1142/S0219887821501425). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2102_00506.CyclicOrbits

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Simplex Geometry of Cyclic Kraus Orbits and Examples

Formalizes Section 4 of Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci,
*Kraus operators and symmetric groups* (`arXiv:2102.00506`,
`Time_orbit_def.tex`):

1. Identification of diagonal density matrices $\rho(0) = \mathrm{diag}(\lambda_1, \dots,
   \lambda_n)$ with points $\sum_i \lambda_i P_i$ of an $(n - 1)$-simplex
   $\Delta(P_1, \dots, P_n)$ on affinely independent vertices $P : \iota \to V$
   (`Papers.arxiv_2102_00506.simplexPoint`,
   `Papers.arxiv_2102_00506.simplexPoint_mem_convexHull`), containment of cyclic Kraus
   orbits in $\Delta(P)$ (`Papers.arxiv_2102_00506.simplexPoint_cyclicEvolution_mem_convexHull`),
   and $\Sigma_n$-equivariance (`Papers.arxiv_2102_00506.simplexPoint_perm_equivariance`).
2. Cycle direction subspaces $L(c)$ (`Papers.arxiv_2102_00506.cycleDirectionSubspace`,
   `Papers.arxiv_2102_00506.cycleDirectionSubspace_eq_span_sub`,
   `Papers.arxiv_2102_00506.finrank_cycleDirectionSubspace`) and cycle
   barycenters $\mathrm{Bar}(c)$ (`Papers.arxiv_2102_00506.cycleBarycenter`,
   `Papers.arxiv_2102_00506.cycleBarycenter_mem_convexHull`,
   `Papers.arxiv_2102_00506.cycleBarycenter_perm_fixed`).
3. Direct-sum independence of $L(c_1) \oplus \dots \oplus L(c_r)$
   (`Papers.arxiv_2102_00506.orbitDirectionSubspace`,
   `Papers.arxiv_2102_00506.iSupIndep_cycleDirectionSubspace`,
   `Papers.arxiv_2102_00506.finrank_orbitDirectionSubspace`), orbit
   containment in the affine translate $\Phi_P(\rho(0)) + \bigoplus_i L(c_i)$, and the unique
   intersection limit theorem (`Papers.arxiv_2102_00506.simplexPoint_cycleLimit_unique_inter`,
   specialized over both $\mathbb{R}$ and $\mathbb{C}$ in
   `Papers.arxiv_2102_00506.simplexPoint_cyclicEvolution_complex_unique_inter`).
4. Explicit qubit ($n = 2$) and qutrit ($n = 3$) models (`Papers.arxiv_2102_00506.qubitCoord`,
   `Papers.arxiv_2102_00506.qubit_swap_evolution`,
   `Papers.arxiv_2102_00506.qutritEquilateralVertices`,
   `Papers.arxiv_2102_00506.qutrit_swap12_evolution`,
   `Papers.arxiv_2102_00506.qutrit_swap02_evolution`,
   `Papers.arxiv_2102_00506.qutrit_swap01_evolution`,
   `Papers.arxiv_2102_00506.qutrit_threeCycle_evolution`), together with the
   qutrit vertex/equilateral discrepancy witness
   (`Papers.arxiv_2102_00506.exists_qutrit_vertex_and_equilateral_mismatch`).

## Main declarations

- `Papers.arxiv_2102_00506.simplexPoint`,
  `Papers.arxiv_2102_00506.simplexPoint_mem_convexHull`,
  `Papers.arxiv_2102_00506.simplexPoint_cyclicEvolution_mem_convexHull`,
  `Papers.arxiv_2102_00506.simplexPoint_perm_equivariance`:
  simplex map, convex-hull orbit containment, and $\Sigma_n$-equivariance.
- `Papers.arxiv_2102_00506.cycleDirectionSubspace`,
  `Papers.arxiv_2102_00506.cycleDirectionSubspace_eq_span_sub`,
  `Papers.arxiv_2102_00506.finrank_cycleDirectionSubspace`,
  `Papers.arxiv_2102_00506.cycleBarycenter`, `Papers.arxiv_2102_00506.cycleBarycenter_def`,
  `Papers.arxiv_2102_00506.cycleBarycenter_mem_convexHull`,
  `Papers.arxiv_2102_00506.cycleBarycenter_perm_fixed`: cycle subspaces
  $L(c)$ and barycenters $\mathrm{Bar}(c)$.
- `Papers.arxiv_2102_00506.orbitDirectionSubspace`,
  `Papers.arxiv_2102_00506.iSupIndep_cycleDirectionSubspace`,
  `Papers.arxiv_2102_00506.finrank_orbitDirectionSubspace`,
  `Papers.arxiv_2102_00506.simplexPoint_cyclicEvolution_mem_orbitAffineSubspace`,
  `Papers.arxiv_2102_00506.simplexCycleLimit`,
  `Papers.arxiv_2102_00506.simplexCycleLimit_def`,
  `Papers.arxiv_2102_00506.simplexPoint_cycleLimit_unique_inter`,
  `Papers.arxiv_2102_00506.simplexPoint_cyclicEvolution_complex_unique_inter`: direct sum,
  affine orbit containment, and unique intersection characterization of the limit.
- `Papers.arxiv_2102_00506.qubitCoord`, `Papers.arxiv_2102_00506.qubit_swap_evolution`,
  `Papers.arxiv_2102_00506.qutritCoord`, `Papers.arxiv_2102_00506.qutritCoord_def`,
  `Papers.arxiv_2102_00506.qutritEquilateralVertices`,
  `Papers.arxiv_2102_00506.qutritEquilateralVertices_equilateral`,
  `Papers.arxiv_2102_00506.qutrit_swap12_evolution`,
  `Papers.arxiv_2102_00506.qutrit_swap02_evolution`,
  `Papers.arxiv_2102_00506.qutrit_swap01_evolution`,
  `Papers.arxiv_2102_00506.qutrit_threeCycle_evolution`,
  `Papers.arxiv_2102_00506.exists_qutrit_vertex_and_equilateral_mismatch`: qubit and qutrit
  examples.

## Source correspondence

- `Time_orbit_def.tex`, Section 4:
  - Simplex $\Delta^{n-1}$, equivariance, $L(c)$, $\mathrm{Bar}(c)$ (line 439): `simplexPoint`,
    `simplexPoint_perm_equivariance`, `cycleDirectionSubspace`, `cycleBarycenter`,
    `cycleBarycenter_perm_fixed`.
  - Orbit path in $\Delta^{n-1}$, affine subspace parallel to $L(c_1)\oplus\dots\oplus L(c_r)$,
    and unique intersection with the affine span of $\mathrm{Bar}(c_1), \dots, \mathrm{Bar}(c_r)$
    (line 441): `simplexPoint_cyclicEvolution_mem_convexHull`,
    `iSupIndep_cycleDirectionSubspace`, `simplexPoint_cyclicEvolution_mem_orbitAffineSubspace`,
    `simplexPoint_cycleLimit_unique_inter`,
    `simplexPoint_cyclicEvolution_complex_unique_inter`.
  - Qubit example (lines 448–454): `qubitCoord`, `qubitCoord_eq_simplexPoint`,
    `qubit_swap_evolution`.
  - Qutrit example (lines 456–472): `qutritCoord`, `qutritEquilateralVertices`,
    `qutritEquilateralVertices_equilateral`, `qutrit_swap12_evolution`,
    `qutrit_swap02_evolution`, `qutrit_swap01_evolution`, `qutrit_threeCycle_evolution`.

## Formalization notes

See `Papers/arxiv_2102_00506/README.md` (`## Formalization Notes`,
`exists_qutrit_vertex_and_equilateral_mismatch`).
-/

public section

noncomputable section

open scoped ComplexOrder DirectSum Matrix

namespace Papers.arxiv_2102_00506

section GeneralSimplex

/-- The point $\sum_{i \in \iota} \lambda_i P_i$ associated to weights
$\lambda : \iota \to \mathbb{k}$ in an affine/vector space $V$ with vertices $P : \iota \to V$. -/
def simplexPoint (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [Fintype ι]
    (P : ι → V) (lam : ι → 𝕜) : V :=
  Finset.univ.affineCombination 𝕜 P lam

/-- Definitional expansion of `Papers.arxiv_2102_00506.simplexPoint`. -/
theorem simplexPoint_def (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (P : ι → V) (lam : ι → 𝕜) :
    simplexPoint 𝕜 P lam = Finset.univ.affineCombination 𝕜 P lam := by rfl

/-- When $\sum_i \lambda_i = 1$, `simplexPoint 𝕜 P lam` equals $\sum_i \lambda_i P_i$. -/
theorem simplexPoint_eq_sum {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [Fintype ι]
    (P : ι → V) {lam : ι → 𝕜} (hsum : ∑ i, lam i = 1) :
    simplexPoint 𝕜 P lam = ∑ i, lam i • P i := by
  rw [simplexPoint_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum]

/-- $\Sigma_n$-equivariance of the simplex association: permuting coordinates by $\sigma^{-1}$
equals permuting vertices by $\sigma$. -/
theorem simplexPoint_perm_equivariance {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (P : ι → V) (lam : ι → 𝕜) (σ : Equiv.Perm ι) :
    simplexPoint 𝕜 P (lam ∘ ⇑σ⁻¹) = simplexPoint 𝕜 (P ∘ ⇑σ) lam := by
  simp only [simplexPoint_def, Finset.affineCombination_apply, Finset.weightedVSubOfPoint_apply,
    vsub_eq_sub, vadd_eq_add, Function.comp_apply]
  congr 1
  exact (Equiv.sum_comp σ fun i ↦ lam (σ⁻¹ i) • (P i - _)).symm.trans (by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp)

/-- For nonnegative weights summing to $1$, `simplexPoint ℝ P lam` lies in the convex hull
$\Delta(P_1, \dots, P_n) = \mathrm{conv}(P(\iota))$. -/
theorem simplexPoint_mem_convexHull {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (P : ι → V) {lam : ι → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    simplexPoint ℝ P lam ∈ convexHull ℝ (Set.range P) :=
  affineCombination_mem_convexHull (fun i _ ↦ hnonneg i) hsum

private lemma sum_cyclicEvolutionWeights_left {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (t : ℝ) (h : ι) :
    ∑ i : ι, cyclicEvolutionWeights σ t i h = 1 := by
  classical
  simp_rw [cyclicEvolutionWeights_def, Finset.sum_add_distrib]
  have h1 :
      (∑ i : ι, @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0) = Real.exp (-t) := by
    have hc :
        (∑ i : ι, @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0) =
          ∑ i : ι, if i = h then Real.exp (-t) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi.symm), ite_eq_left_of_eq_true _ _ (eq_true hi)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hi)),
          ite_eq_right_of_eq_false _ _ (eq_false hi)]
    rw [hc]; simp
  have h2 :
      (∑ i : ι, @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
        ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0) =
        1 - Real.exp (-t) := by
    let O := subgroupOrbitFinset (Subgroup.zpowers σ) h
    have hconst : ∀ i ∈ O,
        ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ) = O.card := fun i hi ↦ by
      have hij : σ.SameCycle h i := (mem_subgroupOrbitFinset_zpowers_iff σ h i).mp hi
      have horb : subgroupOrbitFinset (Subgroup.zpowers σ) i = O := by
        ext k; simp only [O, mem_subgroupOrbitFinset_zpowers_iff]
        exact ⟨fun hik ↦ hij.trans hik, fun hhk ↦ hij.symm.trans hhk⟩
      rw [horb]
    have hc2 :
        (∑ i : ι, @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
          ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0) =
          ∑ i : ι, if i ∈ O then (1 - Real.exp (-t)) / (O.card : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : σ.SameCycle i h ↔ i ∈ O := by
        rw [mem_subgroupOrbitFinset_zpowers_iff]; exact ⟨fun h' ↦ h'.symm, fun h' ↦ h'.symm⟩
      by_cases hmem : i ∈ O
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.mpr hmem)),
          ite_eq_left_of_eq_true _ _ (eq_true hmem), hconst i hmem]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hmem (heq.mp h')),
          ite_eq_right_of_eq_false _ _ (eq_false hmem)]
    rw [hc2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos := card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) h
    have hne : (O.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hne]
  rw [h1, h2]
  ring

private lemma sum_cyclicEvolution_weights_eq_one {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (t : ℝ) {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) :
    ∑ i : ι, ∑ h : ι, cyclicEvolutionWeights σ t i h * lam h = 1 := by
  have hswap :
      (∑ i : ι, ∑ h : ι, cyclicEvolutionWeights σ t i h * lam h) =
        ∑ h : ι, (∑ i : ι, cyclicEvolutionWeights σ t i h) * lam h := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_cyclicEvolutionWeights_left, one_mul]
  exact hsum

/-- The cyclic Kraus orbit of a diagonal density matrix $\mathrm{diag}(\lambda)$ stays inside the
simplex $\Delta(P_1, \dots, P_n)$ for all $t \ge 0$. -/
theorem simplexPoint_cyclicEvolution_mem_convexHull {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] (P : ι → V) (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t)
    {lam : ι → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    simplexPoint ℝ P (fun i ↦ ∑ h : ι, cyclicEvolutionWeights σ t i h * lam h) ∈
      convexHull ℝ (Set.range P) :=
  simplexPoint_mem_convexHull P
    (fun i ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (cyclicEvolutionWeights_nonneg σ ht i h) (hnonneg h))
    (sum_cyclicEvolution_weights_eq_one σ t hsum)

end GeneralSimplex

section CycleAffineGeometry

/-- The direction subspace $L(c)$ associated to a cycle orbit $O \subseteq \iota$: the vector span
of differences $P_i - P_j$ for $i, j \in O$. -/
def cycleDirectionSubspace (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P : ι → V) (O : Finset ι) : Submodule 𝕜 V :=
  vectorSpan 𝕜 (P '' (O : Set ι))

/-- Definitional expansion of `Papers.arxiv_2102_00506.cycleDirectionSubspace`. -/
theorem cycleDirectionSubspace_def (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (P : ι → V) (O : Finset ι) :
    cycleDirectionSubspace 𝕜 P O = vectorSpan 𝕜 (P '' (O : Set ι)) := by rfl

/-- Given a basepoint $i_1 \in O$, $L(c)$ equals the linear span of the $|O| - 1$ difference
vectors $P_{i_1} - P_j$ for $j \in O \setminus \{i_1\}$. -/
theorem cycleDirectionSubspace_eq_span_sub {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P : ι → V) {O : Finset ι} {i₁ : ι} (hi₁ : i₁ ∈ O) :
    cycleDirectionSubspace 𝕜 P O =
      Submodule.span 𝕜 ((fun j : ι ↦ P i₁ - P j) '' ((O : Set ι) \ {i₁})) := by
  rw [cycleDirectionSubspace_def, vectorSpan_image_eq_span_vsub_set_left_ne 𝕜 P hi₁,
    Set.image_image]
  rfl

/-- Characterization of `cycleDirectionSubspace 𝕜 P O`: a vector $w \in V$ belongs to $L(c)$
if and only if $w = \sum_{i \in O} d_i P_i$ for coefficients $d$ supported on $O$ with
$\sum_{i \in O} d_i = 0$. -/
theorem mem_cycleDirectionSubspace_iff {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P : ι → V) {O : Finset ι} (hO : O.Nonempty) (w : V) :
    w ∈ cycleDirectionSubspace 𝕜 P O ↔
      ∃ d : ι → 𝕜, (∀ i ∉ O, d i = 0) ∧ (∑ i ∈ O, d i = 0) ∧ w = ∑ i ∈ O, d i • P i := by
  classical
  constructor
  · intro hw
    let M : Submodule 𝕜 V :=
      { carrier := {u : V |
          ∃ d : ι → 𝕜, (∀ i ∉ O, d i = 0) ∧ (∑ i ∈ O, d i = 0) ∧ u = ∑ i ∈ O, d i • P i}
        add_mem' := by
          rintro u₁ u₂ ⟨d₁, h1, hs1, rfl⟩ ⟨d₂, h2, hs2, rfl⟩
          refine ⟨fun i ↦ d₁ i + d₂ i, fun i hi ↦ by simp [h1 i hi, h2 i hi], ?_, ?_⟩
          · rw [Finset.sum_add_distrib, hs1, hs2, add_zero]
          · simp_rw [add_smul, Finset.sum_add_distrib]
        zero_mem' := ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simp, by simp⟩
        smul_mem' := by
          rintro c u ⟨d, hd, hs, rfl⟩
          refine ⟨fun i ↦ c * d i, fun i hi ↦ by simp [hd i hi], ?_, ?_⟩
          · rw [← Finset.mul_sum, hs, mul_zero]
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul] }
    have hle : cycleDirectionSubspace 𝕜 P O ≤ M := by
      rw [cycleDirectionSubspace_def, vectorSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro v ⟨x, ⟨i, hiO, rfl⟩, y, ⟨j, hjO, rfl⟩, rfl⟩
      change ∃ d : ι → 𝕜, (∀ k ∉ O, d k = 0) ∧ (∑ k ∈ O, d k = 0) ∧
        P i - P j = ∑ k ∈ O, d k • P k
      refine ⟨fun k ↦ Pi.single (M := fun _ ↦ 𝕜) i 1 k - Pi.single (M := fun _ ↦ 𝕜) j 1 k,
        ?_, ?_, ?_⟩
      · intro k hk
        have hki : k ≠ i := fun h ↦ hk (h ▸ hiO)
        have hkj : k ≠ j := fun h ↦ hk (h ▸ hjO)
        simp [hki, hkj]
      · rw [Finset.sum_sub_distrib, Finset.sum_pi_single' i (1 : 𝕜) O,
          Finset.sum_pi_single' j (1 : 𝕜) O]
        simp [Finset.mem_coe.mp hiO, Finset.mem_coe.mp hjO]
      · simp_rw [sub_smul, Finset.sum_sub_distrib]
        have hsum_s : ∀ a ∈ O, (∑ k ∈ O, Pi.single (M := fun _ ↦ 𝕜) a 1 k • P k) = P a :=
          fun a ha ↦ by
            rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hka; simp [hka]
            · intro h; exact absurd ha h
        rw [hsum_s i hiO, hsum_s j hjO]
    exact hle hw
  · rintro ⟨d, _, hdsum, rfl⟩
    obtain ⟨i₀, hi₀⟩ := hO
    have heq : (∑ i ∈ O, d i • P i) = ∑ i ∈ O, d i • (P i -ᵥ P i₀) := by
      simp_rw [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hdsum, zero_smul,
        sub_zero]
    rw [heq, cycleDirectionSubspace_def, vectorSpan_def]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨P i, Set.mem_image_of_mem P hi, P i₀, Set.mem_image_of_mem P hi₀, rfl⟩

/-- When the vertices $P : \iota \to V$ are affinely independent, the dimension of $L(c)$ for a
nonempty orbit $O$ equals $|O| - 1$. -/
theorem finrank_cycleDirectionSubspace {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {P : ι → V} (hP : AffineIndependent 𝕜 P) {O : Finset ι} (hO : O.Nonempty) :
    Module.finrank 𝕜 (cycleDirectionSubspace 𝕜 P O) = O.card - 1 := by
  classical
  rw [cycleDirectionSubspace_def, ← Finset.coe_image]
  have hsub : O.card = (O.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hO)).symm
  exact hP.finrank_vectorSpan_image_finset hsub

/-- The barycenter $\mathrm{Bar}(c)$ of the $(|O| - 1)$-simplex on the vertices indexed by an
orbit $O \subseteq \iota$. -/
def cycleBarycenter (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P : ι → V) (O : Finset ι) : V :=
  O.centroid 𝕜 P

/-- Definitional expansion of `Papers.arxiv_2102_00506.cycleBarycenter`. -/
theorem cycleBarycenter_def (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P : ι → V) (O : Finset ι) :
    cycleBarycenter 𝕜 P O = O.centroid 𝕜 P := by rfl

/-- Explicit formula $\mathrm{Bar}(O) = \frac{1}{|O|} \sum_{i \in O} P_i$ for nonempty $O$ in
characteristic zero. -/
theorem cycleBarycenter_eq_smul_sum {𝕜 V ι : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (P : ι → V) {O : Finset ι} (hO : O.Nonempty) :
    cycleBarycenter 𝕜 P O = ((O.card : 𝕜)⁻¹) • ∑ i ∈ O, P i := by
  rw [cycleBarycenter, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination O P (O.centroidWeights 𝕜)
      (O.sum_centroidWeights_eq_one_of_nonempty 𝕜 hO)]
  simp only [Finset.centroidWeights_apply, ← Finset.smul_sum]

/-- Over $\mathbb{R}$, the cycle barycenter $\mathrm{Bar}(c)$ lies inside the convex hull of the
vertices in the cycle (and hence inside $\Delta(P)$). -/
theorem cycleBarycenter_mem_convexHull {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (P : ι → V) {O : Finset ι} (hO : O.Nonempty) :
    cycleBarycenter ℝ P O ∈ convexHull ℝ (P '' (O : Set ι)) := by
  rw [cycleBarycenter, Finset.centroid_eq_centerMass O hO P]
  refine O.centerMass_mem_convexHull (fun i _ ↦ ?_) ?_ (fun i hi ↦ Set.mem_image_of_mem P hi)
  · simp [Finset.centroidWeights_apply]
  · rw [O.sum_centroidWeights_eq_one_of_nonempty ℝ hO]
    exact zero_lt_one

/-- Each cycle (or any permutation preserving the orbit $O$) fixes the barycenter
$\mathrm{Bar}(c)$. -/
theorem cycleBarycenter_perm_fixed {𝕜 V ι : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (P : ι → V) {O : Finset ι} (hO : O.Nonempty)
    {σ : Equiv.Perm ι} (hinv : ∀ i ∈ O, σ i ∈ O) :
    cycleBarycenter 𝕜 (P ∘ ⇑σ) O = cycleBarycenter 𝕜 P O := by
  classical
  rw [cycleBarycenter_eq_smul_sum _ hO, cycleBarycenter_eq_smul_sum _ hO]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ σ i) (fun i hi ↦ hinv i hi)
    (fun a _ b _ h ↦ σ.injective h) ?_ (fun _ _ ↦ rfl)
  intro j hj
  by_contra hnot
  have him : O.image σ ⊂ O := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact hinv i hi,
      fun heq ↦ hnot (by
        have hj' : j ∈ O.image σ := heq.symm ▸ hj
        obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj'
        exact ⟨i, hi, hij⟩)⟩
  have hlt := Finset.card_lt_card him
  rw [Finset.card_image_of_injective O σ.injective] at hlt
  exact Nat.lt_irrefl O.card hlt

end CycleAffineGeometry

section OrbitIntersectionTheorem

/-- The finite set of all $\langle \sigma \rangle$-orbits on $\iota$. -/
def cyclicOrbits {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) : Finset (Finset ι) :=
  @Finset.image ι (Finset ι) (Classical.decEq _)
    (subgroupOrbitFinset (Subgroup.zpowers σ)) Finset.univ

/-- Definitional expansion of `Papers.arxiv_2102_00506.cyclicOrbits`. -/
theorem cyclicOrbits_def {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    cyclicOrbits σ =
      @Finset.image ι (Finset ι) (Classical.decEq _)
        (subgroupOrbitFinset (Subgroup.zpowers σ)) Finset.univ := by rfl

/-- Membership in `Papers.arxiv_2102_00506.cyclicOrbits σ`. -/
@[simp, grind =]
theorem mem_cyclicOrbits_iff {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (O : Finset ι) :
    O ∈ cyclicOrbits σ ↔ ∃ i : ι, subgroupOrbitFinset (Subgroup.zpowers σ) i = O := by
  rw [cyclicOrbits_def, @Finset.mem_image ι (Finset ι) (Classical.decEq _)]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

/-- Set coercion of `Papers.arxiv_2102_00506.cyclicOrbits σ` equals
`Set.range (subgroupOrbitFinset _)`. -/
@[simp, grind =]
theorem coe_cyclicOrbits_eq_range {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    (cyclicOrbits σ : Set (Finset ι)) = Set.range (subgroupOrbitFinset (Subgroup.zpowers σ)) := by
  ext O
  simp

/-- The total direction subspace $L(c_1) + \dots + L(c_r) = \bigvee_O L(O)$ generated by the
cycles of $\sigma \in \Sigma_n$. -/
def orbitDirectionSubspace (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (P : ι → V) (σ : Equiv.Perm ι) : Submodule 𝕜 V :=
  ⨆ O ∈ cyclicOrbits σ, cycleDirectionSubspace 𝕜 P O

/-- Definitional expansion of `Papers.arxiv_2102_00506.orbitDirectionSubspace`. -/
theorem orbitDirectionSubspace_def {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (P : ι → V) (σ : Equiv.Perm ι) :
    orbitDirectionSubspace 𝕜 P σ =
      ⨆ O ∈ cyclicOrbits σ, cycleDirectionSubspace 𝕜 P O := by rfl

/-- Limit point on the simplex $\Delta(P)$ associated to the cycle-block average $B_\sigma$:
$q_\infty = \sum_{O \in \mathrm{orbits}(\sigma)} \left(\sum_{i \in O} \lambda_i\right)
\mathrm{Bar}(O)$. -/
def simplexCycleLimit (𝕜 : Type*) {V ι : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Fintype ι] (P : ι → V) (σ : Equiv.Perm ι) (lam : ι → 𝕜) : V :=
  simplexPoint 𝕜 P fun i ↦
    ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
      ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h

/-- Definitional expansion of `Papers.arxiv_2102_00506.simplexCycleLimit`. -/
theorem simplexCycleLimit_def {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (P : ι → V) (σ : Equiv.Perm ι) (lam : ι → 𝕜) :
    simplexCycleLimit 𝕜 P σ lam =
      simplexPoint 𝕜 P fun i ↦
        ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
          ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h := by rfl

section OrbitSubspaceVariables

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [Fintype ι]

private lemma orbits_pairwise_disjoint (σ : Equiv.Perm ι) :
    (cyclicOrbits σ : Set (Finset ι)).PairwiseDisjoint id := by
  intro O₁ h₁ O₂ h₂ hne
  change _root_.Disjoint O₁ O₂
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i₁, rfl⟩ := (mem_cyclicOrbits_iff σ O₁).mp (Finset.mem_coe.mp h₁)
  obtain ⟨i₂, rfl⟩ := (mem_cyclicOrbits_iff σ O₂).mp (Finset.mem_coe.mp h₂)
  rw [mem_subgroupOrbitFinset_zpowers_iff] at hx₁ hx₂
  apply hne
  ext y
  simp only [mem_subgroupOrbitFinset_zpowers_iff]
  exact ⟨fun hy ↦ hx₂.trans (hx₁.symm.trans hy), fun hy ↦ hx₁.trans (hx₂.symm.trans hy)⟩

private lemma biUnion_orbits_eq_univ (σ : Equiv.Perm ι) :
    (@Finset.biUnion (Finset ι) ι (Classical.decEq _) (cyclicOrbits σ) id) =
      Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨subgroupOrbitFinset (Subgroup.zpowers σ) i,
    (mem_cyclicOrbits_iff σ _).mpr ⟨i, rfl⟩,
    (mem_subgroupOrbitFinset_zpowers_iff σ i i).mpr Equiv.Perm.SameCycle.rfl⟩

private lemma sum_univ_eq_sum_orbits {α : Type*} [AddCommMonoid α] (σ : Equiv.Perm ι)
    (f : ι → α) :
    ∑ i : ι, f i = ∑ O ∈ cyclicOrbits σ, ∑ i ∈ O, f i := by
  classical
  have hbi : ∑ O ∈ cyclicOrbits σ, ∑ i ∈ O, f i =
      ∑ i ∈ @Finset.biUnion (Finset ι) ι (Classical.decEq _) (cyclicOrbits σ) id, f i := by
    have h := Finset.sum_biUnion (s := cyclicOrbits σ) (t := id) (f := f)
      (orbits_pairwise_disjoint σ)
    simp only [id_eq] at h
    exact h.symm
  rw [hbi]
  exact congrArg (fun s : Finset ι ↦ ∑ i ∈ s, f i) (biUnion_orbits_eq_univ σ).symm

private lemma orbit_eq_of_mem (σ : Equiv.Perm ι) {i k : ι}
    (hk : i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k) :
    subgroupOrbitFinset (Subgroup.zpowers σ) i = subgroupOrbitFinset (Subgroup.zpowers σ) k := by
  have hij : σ.SameCycle k i := (mem_subgroupOrbitFinset_zpowers_iff σ k i).mp hk
  ext m
  simp only [mem_subgroupOrbitFinset_zpowers_iff]
  exact ⟨fun him ↦ hij.trans him, fun hkm ↦ hij.symm.trans hkm⟩

private lemma sum_orbit_cycleAverage [CharZero 𝕜] (σ : Equiv.Perm ι) (lam : ι → 𝕜) {O : Finset ι}
    (hO : O ∈ cyclicOrbits σ) :
    ∑ i ∈ O, ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
      ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h = ∑ h ∈ O, lam h := by
  obtain ⟨k, rfl⟩ := (mem_cyclicOrbits_iff σ O).mp hO
  have hconst : ∀ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k,
      ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
        ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h =
      ((subgroupOrbitFinset (Subgroup.zpowers σ) k).card : 𝕜)⁻¹ *
        ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, lam h := fun i hi ↦ by
    rw [orbit_eq_of_mem σ hi]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hpos := card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) k
  have hne : ((subgroupOrbitFinset (Subgroup.zpowers σ) k).card : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  rw [mul_inv_cancel₀ hne, one_mul]

private lemma sum_cycleAverage_eq_sum [CharZero 𝕜] (σ : Equiv.Perm ι) {lam : ι → 𝕜}
    (hsum : ∑ i, lam i = 1) :
    ∑ i : ι, ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
      ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h = 1 := by
  rw [sum_univ_eq_sum_orbits σ,
    Finset.sum_congr rfl fun O hO ↦ sum_orbit_cycleAverage σ lam hO,
    ← sum_univ_eq_sum_orbits σ]
  exact hsum

/-- **Direct-sum independence**: when the vertices $P : \iota \to V$ are affinely independent, the
cycle direction subspaces $\{L(O) \mid O \in \mathrm{orbits}(\sigma)\}$ are linearly independent
(`iSupIndep`), so `orbitDirectionSubspace 𝕜 P σ` is the internal direct sum
$L(c_1) \oplus \dots \oplus L(c_r)$. -/
theorem iSupIndep_cycleDirectionSubspace {P : ι → V} (hP : AffineIndependent 𝕜 P)
    (σ : Equiv.Perm ι) :
    iSupIndep (fun O : cyclicOrbits σ ↦ cycleDirectionSubspace 𝕜 P O.1) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum O hOs
  have hrep : ∀ M ∈ s, ∃ d : ι → 𝕜, (∀ i ∉ M.1, d i = 0) ∧ (∑ i ∈ M.1, d i = 0) ∧
      f M = ∑ i ∈ M.1, d i • P i := fun M hMs ↦ by
    obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ M.1).mp M.2
    have hk_mem : k ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k :=
      (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)
    have hne : M.1.Nonempty := ⟨k, hk ▸ hk_mem⟩
    exact (mem_cycleDirectionSubspace_iff P hne (f M)).mp (hf M hMs)
  choose d hd_supp hd_sum hd_eq using hrep
  let d_tot : ι → 𝕜 := fun i ↦
    ∑ M ∈ s.attach, if i ∈ M.1.1 then d M.1 M.2 i else 0
  have hdisj : (cyclicOrbits σ : Set (Finset ι)).PairwiseDisjoint id := orbits_pairwise_disjoint σ
  have hd_tot_mem : ∀ M (hM : M ∈ s), ∀ i ∈ M.1, d_tot i = d M hM i := by
    intro M hM i hi
    simp only [d_tot]
    rw [Finset.sum_eq_single ⟨M, hM⟩]
    · simp [hi]
    · rintro ⟨M', hM'⟩ _ hne
      by_cases hi' : i ∈ M'.1
      · exfalso
        have hM_eq : M = M' := by
          apply Subtype.ext
          by_contra hneq
          have hd0 := hdisj M.2 M'.2 hneq
          exact (Finset.disjoint_left.mp hd0 hi) hi'
        exact hne (Subtype.ext hM_eq.symm)
      · simp [hi']
    · intro h; exact absurd (Finset.mem_attach s ⟨M, hM⟩) h
  have hsum_d_tot : ∑ i : ι, d_tot i = 0 := by
    have hswap : (∑ i : ι, d_tot i) = ∑ M ∈ s.attach, ∑ i : ι,
        if i ∈ M.1.1 then d M.1 M.2 i else 0 := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hd_sum M.1 M.2
  have hcomb_zero : Finset.univ.weightedVSub P d_tot = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ hsum_d_tot]
    have hswap : (∑ i : ι, d_tot i • P i) = ∑ M ∈ s.attach, ∑ i : ι,
        (if i ∈ M.1.1 then d M.1 M.2 i else 0) • P i := by
      simp_rw [d_tot, Finset.sum_smul]
      exact Finset.sum_comm
    rw [hswap]
    have hM_sum : ∀ M ∈ s.attach,
        (∑ i : ι, (if i ∈ M.1.1 then d M.1 M.2 i else 0) • P i) = f M.1 := fun M _ ↦ by
      simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      exact (hd_eq M.1 M.2).symm
    rw [Finset.sum_congr rfl hM_sum, Finset.sum_attach s f]
    exact hsum
  have hall_zero : ∀ i : ι, d_tot i = 0 := fun i ↦
    hP Finset.univ d_tot hsum_d_tot hcomb_zero i (Finset.mem_univ i)
  rw [hd_eq O hOs]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [← hd_tot_mem O hOs i hi, hall_zero i, zero_smul]

/-- Dimension of the direct-sum subspace $L(c_1) \oplus \dots \oplus L(c_r)$ equals $n - r$. -/
theorem finrank_orbitDirectionSubspace [DecidableEq ι] {P : ι → V} (hP : AffineIndependent 𝕜 P)
    (σ : Equiv.Perm ι) :
    Module.finrank 𝕜 (orbitDirectionSubspace 𝕜 P σ) =
      Fintype.card ι - σ.partition.parts.card := by
  classical
  have hind := iSupIndep_cycleDirectionSubspace hP σ
  let U : Submodule 𝕜 V := ⨆ O ∈ (cyclicOrbits σ : Set (Finset ι)), cycleDirectionSubspace 𝕜 P O
  have hU_eq : U = orbitDirectionSubspace 𝕜 P σ := by
    rw [orbitDirectionSubspace_def]
    rfl
  let F : cyclicOrbits σ → Submodule 𝕜 U := fun O ↦ (cycleDirectionSubspace 𝕜 P O.1).comap U.subtype
  have hInt : DirectSum.IsInternal F :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep (s := (cyclicOrbits σ : Set (Finset ι)))
      (A := fun O ↦ cycleDirectionSubspace 𝕜 P O) hind
  let eDS : (⨁ O : cyclicOrbits σ, F O) ≃ₗ[𝕜] U :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap F) hInt
  let eU : U ≃ₗ[𝕜] orbitDirectionSubspace 𝕜 P σ := LinearEquiv.ofEq U _ hU_eq
  have hle : ∀ O : cyclicOrbits σ, cycleDirectionSubspace 𝕜 P O.1 ≤ U :=
    fun O ↦ le_biSup (fun M ↦ cycleDirectionSubspace 𝕜 P M) O.2
  have hF_equiv : ∀ O : cyclicOrbits σ, F O ≃ₗ[𝕜] cycleDirectionSubspace 𝕜 P O.1 := fun O ↦
    (cycleDirectionSubspace 𝕜 P O.1).comapSubtypeEquivOfLe (hle O)
  have hfin_cycle : ∀ O : cyclicOrbits σ,
      Module.finrank 𝕜 (cycleDirectionSubspace 𝕜 P O.1) = O.1.card - 1 := by
    intro ⟨O, hO⟩
    obtain ⟨k, rfl⟩ := (mem_cyclicOrbits_iff σ O).mp hO
    exact finrank_cycleDirectionSubspace hP
      ⟨k, (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)⟩
  have hfinite_cycle : ∀ O : cyclicOrbits σ, Module.Finite 𝕜 (cycleDirectionSubspace 𝕜 P O.1) := by
    intro ⟨O, _⟩
    rw [cycleDirectionSubspace_def]
    exact _root_.finiteDimensional_vectorSpan_image_of_finite 𝕜 P (O : Set ι)
  have hfinite_F : ∀ O : cyclicOrbits σ, Module.Finite 𝕜 (F O) := fun O ↦
    Module.Finite.equiv (hF_equiv O).symm
  have hfin_eq : Module.finrank 𝕜 (orbitDirectionSubspace 𝕜 P σ) =
      ∑ O : cyclicOrbits σ, (O.1.card - 1) := by
    rw [← (eDS.trans eU).finrank_eq, Module.finrank_directSum]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [(hF_equiv O).finrank_eq, hfin_cycle O]
  have hsum_card : (∑ O : cyclicOrbits σ, O.1.card) = Fintype.card ι := by
    have hattach : (∑ O : cyclicOrbits σ, O.1.card) = ∑ O ∈ cyclicOrbits σ, O.card :=
      Finset.sum_coe_sort (cyclicOrbits σ) Finset.card
    rw [hattach]
    have hbi := Finset.card_biUnion (s := cyclicOrbits σ) (t := id) (orbits_pairwise_disjoint σ)
    simp only [id_eq] at hbi
    have huniv : (cyclicOrbits σ).biUnion id = Finset.univ := by convert biUnion_orbits_eq_univ σ
    rw [← hbi, huniv, Finset.card_univ]
  have hsum_pos : ∀ O ∈ cyclicOrbits σ, 1 ≤ O.card := fun O hO ↦ by
    obtain ⟨k, rfl⟩ := (mem_cyclicOrbits_iff σ O).mp hO
    exact card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) k
  have hsum_sub : (∑ O : cyclicOrbits σ, (O.1.card - 1)) + (cyclicOrbits σ).card =
      ∑ O : cyclicOrbits σ, O.1.card := by
    have hone : (cyclicOrbits σ).card = ∑ _O : cyclicOrbits σ, 1 := by simp
    rw [hone, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨O, hO⟩ _ ↦ ?_
    exact Nat.sub_add_cancel (hsum_pos O hO)
  have horb_parts : (cyclicOrbits σ).card = σ.partition.parts.card := by
    have h := congrArg Multiset.card (orbits_zpowers_map_card_eq_parts_partition σ)
    rw [Multiset.card_map, Finset.card_val] at h
    have him : cyclicOrbits σ = Finset.univ.image (subgroupOrbitFinset (Subgroup.zpowers σ)) := by
      ext x; simp
    simpa [him] using h
  rw [hfin_eq]
  rw [hsum_card, horb_parts] at hsum_sub
  omega

/-- Expression of `simplexCycleLimit` as a convex/affine combination of the cycle barycenters
$\mathrm{Bar}(O)$. -/
theorem simplexCycleLimit_eq_sum_barycenters [CharZero 𝕜] (P : ι → V) (σ : Equiv.Perm ι)
    {lam : ι → 𝕜} (hsum : ∑ i, lam i = 1) :
    simplexCycleLimit 𝕜 P σ lam =
      ∑ O ∈ cyclicOrbits σ, (∑ i ∈ O, lam i) • cycleBarycenter 𝕜 P O := by
  let w_avg : ι → 𝕜 := fun i ↦
    ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
      ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h
  have hw_sum : ∑ i : ι, w_avg i = 1 := sum_cycleAverage_eq_sum σ hsum
  rw [simplexCycleLimit_def, simplexPoint_eq_sum P hw_sum, sum_univ_eq_sum_orbits σ]
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  obtain ⟨k, rfl⟩ := (mem_cyclicOrbits_iff σ O).mp hO
  have hk_ne : (subgroupOrbitFinset (Subgroup.zpowers σ) k).Nonempty :=
    ⟨k, (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)⟩
  rw [cycleBarycenter_eq_smul_sum P hk_ne, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [w_avg, orbit_eq_of_mem σ hi,
    mul_comm (∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, lam h)]

/-- **Unique intersection limit characterization**: for affinely independent vertices
$P : \iota \to V$ over a field $\mathbb{k}$ (applicable over both $\mathbb{R}$ and $\mathbb{C}$), a
permutation $\sigma \in \Sigma_n$, and weights $\lambda : \iota \to \mathbb{k}$ summing to $1$,
the limit point `simplexCycleLimit 𝕜 P σ lam` is the **unique** point lying simultaneously in:
1. the affine subspace passing through $\Phi_P(\rho(0))$ parallel to
   $L(c_1) \oplus \dots \oplus L(c_r)$, and
2. the affine span of the cycle barycenters $\mathrm{Bar}(c_1), \dots, \mathrm{Bar}(c_r)$. -/
theorem simplexPoint_cycleLimit_unique_inter [CharZero 𝕜] {P : ι → V} (hP : AffineIndependent 𝕜 P)
    (σ : Equiv.Perm ι) {lam : ι → 𝕜} (hsum : ∑ i, lam i = 1) (q : V) :
    (q ∈ AffineSubspace.mk' (simplexPoint 𝕜 P lam) (orbitDirectionSubspace 𝕜 P σ) ∧
      q ∈ affineSpan 𝕜 (cycleBarycenter 𝕜 P ''
        Set.range (subgroupOrbitFinset (Subgroup.zpowers σ)))) ↔
      q = simplexCycleLimit 𝕜 P σ lam := by
  classical
  have hlimit_eq := simplexCycleLimit_eq_sum_barycenters P σ hsum
  have hmem_bar : simplexCycleLimit 𝕜 P σ lam ∈
      affineSpan 𝕜 (cycleBarycenter 𝕜 P ''
        Set.range (subgroupOrbitFinset (Subgroup.zpowers σ))) := by
    rw [← coe_cyclicOrbits_eq_range, hlimit_eq]
    have himg : cycleBarycenter 𝕜 P '' (cyclicOrbits σ : Set (Finset ι)) =
        Set.range (fun O : cyclicOrbits σ ↦ cycleBarycenter 𝕜 P O.1) := by ext v; simp
    rw [himg, mem_affineSpan_iff_eq_affineCombination]
    have hsort_sum : (∑ O : cyclicOrbits σ, ∑ i ∈ O.1, lam i) = 1 := by
      rw [Finset.sum_coe_sort (cyclicOrbits σ) (fun O ↦ ∑ i ∈ O, lam i),
        ← sum_univ_eq_sum_orbits σ]
      exact hsum
    refine ⟨Finset.univ, fun O : cyclicOrbits σ ↦ ∑ i ∈ O.1, lam i, hsort_sum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsort_sum]
    exact (Finset.sum_coe_sort (cyclicOrbits σ)
      (fun O ↦ (∑ i ∈ O, lam i) • cycleBarycenter 𝕜 P O)).symm
  have hmem_orb : simplexCycleLimit 𝕜 P σ lam ∈
      AffineSubspace.mk' (simplexPoint 𝕜 P lam) (orbitDirectionSubspace 𝕜 P σ) := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    let w_avg : ι → 𝕜 := fun i ↦
      ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : 𝕜)⁻¹ *
        ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h
    have hw_sum : ∑ i : ι, w_avg i = 1 := sum_cycleAverage_eq_sum σ hsum
    change simplexPoint 𝕜 P w_avg - simplexPoint 𝕜 P lam ∈ orbitDirectionSubspace 𝕜 P σ
    rw [simplexPoint_eq_sum P hw_sum, simplexPoint_eq_sum P hsum, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [sum_univ_eq_sum_orbits σ, orbitDirectionSubspace_def]
    refine Submodule.sum_mem _ fun O hO ↦ ?_
    obtain ⟨k, rfl⟩ := (mem_cyclicOrbits_iff σ O).mp hO
    have hk_ne : (subgroupOrbitFinset (Subgroup.zpowers σ) k).Nonempty :=
      ⟨k, (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)⟩
    refine Submodule.mem_iSup_of_mem (subgroupOrbitFinset (Subgroup.zpowers σ) k)
      (Submodule.mem_iSup_of_mem hO ?_)
    rw [mem_cycleDirectionSubspace_iff P hk_ne]
    refine ⟨fun i ↦ if i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k then w_avg i - lam i else 0,
      fun i hi ↦ by simp [hi], ?_, ?_⟩
    · have hsum_O : ∑ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, (w_avg i - lam i) = 0 := by
        rw [Finset.sum_sub_distrib, sum_orbit_cycleAverage σ lam hO, sub_self]
      rw [Finset.sum_ite_mem, Finset.inter_self]
      exact hsum_O
    · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  constructor
  · rintro ⟨hq_orb, hq_bar⟩
    rw [← coe_cyclicOrbits_eq_range] at hq_bar
    have himg : cycleBarycenter 𝕜 P '' (cyclicOrbits σ : Set (Finset ι)) =
        Set.range (fun O : cyclicOrbits σ ↦ cycleBarycenter 𝕜 P O.1) := by ext v; simp
    rw [himg, mem_affineSpan_iff_eq_affineCombination] at hq_bar
    obtain ⟨s, α, hα_sum, hq_comb⟩ := hq_bar
    let α' : cyclicOrbits σ → 𝕜 := fun O ↦ if O ∈ s then α O else 0
    have hα'_sum : ∑ O : cyclicOrbits σ, α' O = 1 := by
      rw [← hα_sum]
      have hite : (∑ O : cyclicOrbits σ, α' O) =
          ∑ O : cyclicOrbits σ, if O ∈ s then α O else 0 := rfl
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    have hq_eq_sum : q = ∑ O : cyclicOrbits σ, α' O • cycleBarycenter 𝕜 P O.1 := by
      rw [hq_comb, Finset.affineCombination_eq_linear_combination _ _ _ hα_sum]
      symm
      have hite : (∑ O : cyclicOrbits σ, α' O • cycleBarycenter 𝕜 P O.1) =
          ∑ O : cyclicOrbits σ, if O ∈ s then α O • cycleBarycenter 𝕜 P O.1 else 0 := by
        refine Finset.sum_congr rfl fun O _ ↦ ?_
        dsimp only [α']
        split_ifs <;> simp
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    let orbOf (i : ι) : cyclicOrbits σ :=
      ⟨subgroupOrbitFinset (Subgroup.zpowers σ) i, (mem_cyclicOrbits_iff σ _).mpr ⟨i, rfl⟩⟩
    let y : ι → 𝕜 := fun i ↦ α' (orbOf i) * ((orbOf i).1.card : 𝕜)⁻¹
    have hy_sum : ∑ i : ι, y i = 1 := by
      rw [sum_univ_eq_sum_orbits σ]
      have hO_eq : ∀ O : cyclicOrbits σ, ∑ i ∈ O.1, y i = α' O := fun O ↦ by
        obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ O.1).mp O.2
        have hconst : ∀ i ∈ O.1, y i = α' O * (O.1.card : 𝕜)⁻¹ := fun i hi ↦ by
          have horb : orbOf i = O := by
            apply Subtype.ext
            have hik : i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k := hk ▸ hi
            exact (orbit_eq_of_mem σ hik).trans hk
          simp [y, horb]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
        have hpos : 0 < O.1.card := by
          rw [← hk]; exact card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) k
        have hne : (O.1.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        rw [mul_inv_cancel₀ hne, mul_one]
      have hsum_O : (∑ O ∈ cyclicOrbits σ, ∑ i ∈ O, y i) =
          ∑ O : cyclicOrbits σ, ∑ i ∈ O.1, y i :=
        (Finset.sum_coe_sort (cyclicOrbits σ) (fun O ↦ ∑ i ∈ O, y i)).symm
      rw [hsum_O]
      simp_rw [hO_eq]
      exact hα'_sum
    have hq_y : q = ∑ i : ι, y i • P i := by
      rw [hq_eq_sum, sum_univ_eq_sum_orbits σ,
        ← Finset.sum_coe_sort (cyclicOrbits σ) (fun O ↦ ∑ i ∈ O, y i • P i)]
      refine Finset.sum_congr rfl fun O _ ↦ ?_
      obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ O.1).mp O.2
      have hO_ne : O.1.Nonempty := ⟨k, hk ▸ (mem_subgroupOrbitFinset_iff _ k k).mpr
        (MulAction.mem_orbit_self k)⟩
      rw [cycleBarycenter_eq_smul_sum P hO_ne, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have horb : orbOf i = O := Subtype.ext ((orbit_eq_of_mem σ (hk ▸ hi)).trans hk)
      simp [y, horb, mul_comm (α' O)]
    rw [AffineSubspace.mem_mk', vsub_eq_sub, orbitDirectionSubspace_def] at hq_orb
    obtain ⟨w_O, hw_sum⟩ :=
      (Submodule.mem_iSup_finset_iff_exists_sum (s := cyclicOrbits σ)
        (p := fun O ↦ cycleDirectionSubspace 𝕜 P O) (a := q - simplexPoint 𝕜 P lam)).mp hq_orb
    have hrep : ∀ O : cyclicOrbits σ, ∃ d : ι → 𝕜, (∀ i ∉ O.1, d i = 0) ∧ (∑ i ∈ O.1, d i = 0) ∧
        (w_O O.1 : V) = ∑ i ∈ O.1, d i • P i := fun O ↦ by
      obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ O.1).mp O.2
      have hO_ne : O.1.Nonempty := ⟨k, hk ▸ (mem_subgroupOrbitFinset_iff _ k k).mpr
        (MulAction.mem_orbit_self k)⟩
      exact (mem_cycleDirectionSubspace_iff P hO_ne (w_O O.1 : V)).mp (w_O O.1).2
    choose d hd_supp hd_sum hd_eq using hrep
    let d_tot : ι → 𝕜 := fun i ↦ d (orbOf i) i
    have hsum_d_tot : ∑ i : ι, d_tot i = 0 := by
      rw [sum_univ_eq_sum_orbits σ,
        ← Finset.sum_coe_sort (cyclicOrbits σ) (fun O ↦ ∑ i ∈ O, d_tot i)]
      refine Finset.sum_eq_zero fun O _ ↦ ?_
      obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ O.1).mp O.2
      have hc : ∀ i ∈ O.1, d_tot i = d O i := fun i hi ↦ by
        have horb : orbOf i = O := Subtype.ext ((orbit_eq_of_mem σ (hk ▸ hi)).trans hk)
        simp [d_tot, horb]
      rw [Finset.sum_congr rfl hc]
      exact hd_sum O
    have hw_tot : q - simplexPoint 𝕜 P lam = ∑ i : ι, d_tot i • P i := by
      rw [← hw_sum, sum_univ_eq_sum_orbits σ,
        ← Finset.sum_coe_sort (cyclicOrbits σ) (fun O ↦ ∑ i ∈ O, d_tot i • P i),
        ← Finset.sum_coe_sort (cyclicOrbits σ) (fun O ↦ (w_O O : V))]
      refine Finset.sum_congr rfl fun O _ ↦ ?_
      obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ O.1).mp O.2
      have hc : ∀ i ∈ O.1, d_tot i • P i = d O i • P i := fun i hi ↦ by
        have horb : orbOf i = O := Subtype.ext ((orbit_eq_of_mem σ (hk ▸ hi)).trans hk)
        simp [d_tot, horb]
      rw [Finset.sum_congr rfl hc, ← hd_eq O]
    have h0 : ∑ i : ι, (y i - lam i - d_tot i) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hy_sum, hsum, hsum_d_tot, sub_self, sub_zero]
    have hcomb_diff : Finset.univ.weightedVSub P (fun i ↦ y i - lam i - d_tot i) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination _ h0]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [← hq_y, ← simplexPoint_eq_sum P hsum, ← hw_tot]
      abel
    have hy_eq_d : ∀ i : ι, y i - lam i = d_tot i := fun i ↦ by
      have hi0 := hP Finset.univ (fun i ↦ y i - lam i - d_tot i) h0 hcomb_diff i (Finset.mem_univ i)
      exact sub_eq_zero.mp hi0
    have hα_eq : ∀ O : cyclicOrbits σ, α' O = ∑ i ∈ O.1, lam i := fun O ↦ by
      obtain ⟨k, hk⟩ := (mem_cyclicOrbits_iff σ O.1).mp O.2
      have hO_y : ∑ i ∈ O.1, y i = α' O := by
        have hc : ∀ i ∈ O.1, y i = α' O * (O.1.card : 𝕜)⁻¹ := fun i hi ↦ by
          have horb : orbOf i = O := Subtype.ext ((orbit_eq_of_mem σ (hk ▸ hi)).trans hk)
          simp [y, horb]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
        have hpos : 0 < O.1.card := by
          rw [← hk]; exact card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) k
        have hne : (O.1.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        rw [mul_inv_cancel₀ hne, mul_one]
      have hO_d : ∑ i ∈ O.1, d_tot i = 0 := by
        have hc : ∀ i ∈ O.1, d_tot i = d O i := fun i hi ↦ by
          have horb : orbOf i = O := Subtype.ext ((orbit_eq_of_mem σ (hk ▸ hi)).trans hk)
          simp [d_tot, horb]
        rw [Finset.sum_congr rfl hc]
        exact hd_sum O
      have hsub : ∑ i ∈ O.1, (y i - lam i) = 0 := by
        simp_rw [hy_eq_d]; exact hO_d
      rw [Finset.sum_sub_distrib, hO_y, sub_eq_zero] at hsub
      exact hsub
    rw [hq_eq_sum, hlimit_eq, ← Finset.sum_coe_sort (cyclicOrbits σ)
      (fun O ↦ (∑ i ∈ O, lam i) • cycleBarycenter 𝕜 P O)]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [hα_eq O]
  · rintro rfl
    exact ⟨hmem_orb, hmem_bar⟩

end OrbitSubspaceVariables

/-- Orbit containment: for any weights $\lambda : \iota \to \mathbb{R}$ summing to $1$ and
$t \ge 0$, the evolved simplex point lies in the affine subspace passing through $\Phi_P(\rho(0))$
parallel to $L(c_1) \oplus \dots \oplus L(c_r)$. -/
theorem simplexPoint_cyclicEvolution_mem_orbitAffineSubspace {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] (P : ι → V) (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t)
    {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) :
    simplexPoint ℝ P (fun i ↦ ∑ h : ι, cyclicEvolutionWeights σ t i h * lam h) ∈
      AffineSubspace.mk' (simplexPoint ℝ P lam) (orbitDirectionSubspace ℝ P σ) := by
  classical
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  let w : ι → ℝ := fun i ↦ ∑ h : ι, cyclicEvolutionWeights σ t i h * lam h
  have hw_sum : ∑ i : ι, w i = 1 := sum_cyclicEvolution_weights_eq_one σ t hsum
  rw [simplexPoint_eq_sum P hw_sum, simplexPoint_eq_sum P hsum, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  rw [sum_univ_eq_sum_orbits σ, orbitDirectionSubspace_def]
  refine Submodule.sum_mem _ fun O hO ↦ ?_
  obtain ⟨k, rfl⟩ := (mem_cyclicOrbits_iff σ O).mp hO
  have hO_ne : (subgroupOrbitFinset (Subgroup.zpowers σ) k).Nonempty :=
    ⟨k, (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)⟩
  refine Submodule.mem_iSup_of_mem (subgroupOrbitFinset (Subgroup.zpowers σ) k)
    (Submodule.mem_iSup_of_mem hO ?_)
  rw [mem_cycleDirectionSubspace_iff P hO_ne]
  refine ⟨fun i ↦ if i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k then w i - lam i else 0,
    fun i hi ↦ by simp [hi], ?_, ?_⟩
  · have hsum_O : ∑ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, (w i - lam i) = 0 := by
      have hsub_C : (∑ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k,
          ((w i - lam i : ℝ) : ℂ)) = 0 := by
        have hsys := sum_orbit_diagonal_sub_cyclicEvolution_eq_zero σ ht (fun i ↦ (lam i : ℂ)) k
        have hev := cyclicEvolution_diagonal_eq_convexComb σ ht lam
        simp only [hev, Matrix.sub_apply, Matrix.diagonal_apply_eq] at hsys
        have hneg := congrArg Neg.neg hsys
        simp only [neg_zero] at hneg
        simpa [w] using hneg
      exact_mod_cast hsub_C
    rw [Finset.sum_ite_mem, Finset.inter_self]
    exact hsum_O
  · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Complex $\mathbb{C}$-vector-space specialization of the unique intersection limit
characterization in terms of `cyclicCycleAverage`. -/
theorem simplexPoint_cyclicEvolution_complex_unique_inter {V ι : Type*} [AddCommGroup V]
    [Module ℂ V] [Fintype ι] {P : ι → V} (hP : AffineIndependent ℂ P) (σ : Equiv.Perm ι)
    {lam : ι → ℝ} (hsum : ∑ i, lam i = 1) :
    let q_lim := simplexPoint ℂ P (cyclicCycleAverage σ fun i ↦ (lam i : ℂ))
    q_lim = simplexCycleLimit ℂ P σ (fun i ↦ (lam i : ℂ)) ∧
      ∀ q : V,
        (q ∈ AffineSubspace.mk' (simplexPoint ℂ P fun i ↦ (lam i : ℂ))
            (orbitDirectionSubspace ℂ P σ) ∧
          q ∈ affineSpan ℂ (cycleBarycenter ℂ P ''
            Set.range (subgroupOrbitFinset (Subgroup.zpowers σ)))) ↔
        q = q_lim := by
  have hsum_C : (∑ i : ι, (lam i : ℂ)) = 1 := by exact_mod_cast hsum
  have heq_lim : simplexPoint ℂ P (cyclicCycleAverage σ fun i ↦ (lam i : ℂ)) =
      simplexCycleLimit ℂ P σ (fun i ↦ (lam i : ℂ)) := by
    simp only [simplexCycleLimit_def, simplexPoint_def]
    congr 1
    ext i
    exact cyclicCycleAverage_def σ (fun j ↦ (lam j : ℂ)) i
  refine ⟨heq_lim, fun q ↦ ?_⟩
  rw [heq_lim]
  exact simplexPoint_cycleLimit_unique_inter hP σ hsum_C q

end OrbitIntersectionTheorem

section QubitAndQutrit

/-- Qubit coordinate $X(\lambda) = \lambda_0 - \lambda_1 \in [-1, 1]$ ($n = 2$). -/
def qubitCoord (lam : Fin 2 → ℝ) : ℝ := lam 0 - lam 1

/-- Definitional expansion of `Papers.arxiv_2102_00506.qubitCoord`. -/
theorem qubitCoord_def (lam : Fin 2 → ℝ) : qubitCoord lam = lam 0 - lam 1 := by rfl

/-- The qubit vertices $P_0 = +1, P_1 = -1$ in $\mathbb{R}$ are affinely independent, and
`qubitCoord lam` is the simplex combination $\lambda_0 P_0 + \lambda_1 P_1$ when
$\lambda_0 + \lambda_1 = 1$. -/
theorem qubitCoord_eq_simplexPoint {lam : Fin 2 → ℝ} (hsum : ∑ i : Fin 2, lam i = 1) :
    AffineIndependent ℝ (![(1 : ℝ), -1]) ∧
      simplexPoint ℝ (![(1 : ℝ), -1]) lam = qubitCoord lam := by
  refine ⟨?_, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ (![(1 : ℝ), -1]) 0,
      Fintype.linearIndependent_iff]
    intro g hg ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · have h0 : g ⟨1, by decide⟩ • ((-1 : ℝ) - 1) = 0 := by
        have hsum1 : (∑ j : { x : Fin 2 // x ≠ 0 }, g j • (![(1 : ℝ), -1] j.1 -ᵥ 1)) =
            g ⟨1, by decide⟩ • ((-1 : ℝ) - 1) := by
          have heq : (Finset.univ : Finset { x : Fin 2 // x ≠ 0 }) = {⟨1, by decide⟩} := by
            ext ⟨x, hx⟩
            fin_cases x
            · exact absurd rfl hx
            · simp
          rw [heq, Finset.sum_singleton]
          simp [vsub_eq_sub]
        rw [← hsum1]
        exact hg
      have hne : (-1 : ℝ) - 1 ≠ 0 := by norm_num
      exact (smul_eq_zero.mp h0).resolve_right hne
  · rw [simplexPoint_eq_sum _ hsum, Fin.sum_univ_two, qubitCoord_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Explicit qubit ($n = 2$) Kraus evolution for $\sigma = (0\;1)$: for $t \ge 0$ and
$\lambda_0 + \lambda_1 = 1$,
$\rho_\sigma(t) = \mathrm{diag}\bigl(e^{-t}\lambda_0 + \tfrac{1 - e^{-t}}{2},\,
e^{-t}\lambda_1 + \tfrac{1 - e^{-t}}{2}\bigr)$, tending to $\mathrm{diag}(1/2, 1/2)$, while the
coordinate $X(t) = e^{-t} X(0) \to 0$. -/
theorem qubit_swap_evolution {lam : Fin 2 → ℝ} (hsum : lam 0 + lam 1 = 1) {t : ℝ} (ht : 0 ≤ t) :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal
        ![((Real.exp (-t) * lam 0 + (1 - Real.exp (-t)) / 2 : ℝ) : ℂ),
          ((Real.exp (-t) * lam 1 + (1 - Real.exp (-t)) / 2 : ℝ) : ℂ)] ∧
      subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)] ∧
      qubitCoord ![Real.exp (-t) * lam 0 + (1 - Real.exp (-t)) / 2,
        Real.exp (-t) * lam 1 + (1 - Real.exp (-t)) / 2] = Real.exp (-t) * qubitCoord lam := by
  classical
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have horb0 : subgroupOrbitFinset (Subgroup.zpowers σ) 0 = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true, mem_subgroupOrbitFinset_zpowers_iff]
    fin_cases j
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp [σ]⟩
  have horb1 : subgroupOrbitFinset (Subgroup.zpowers σ) 1 = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true, mem_subgroupOrbitFinset_zpowers_iff]
    fin_cases j
    · exact ⟨1, by simp [σ]⟩
    · exact Equiv.Perm.SameCycle.rfl
  have havg_entry : ∀ i : Fin 2, cyclicCycleAverage σ (fun j ↦ (lam j : ℂ)) i = (1 / 2 : ℂ) := by
    intro i
    have hC : (lam 0 : ℂ) + (lam 1 : ℂ) = 1 := by exact_mod_cast hsum
    fin_cases i
    · change cyclicCycleAverage σ (fun j ↦ (lam j : ℂ)) 0 = 1 / 2
      rw [cyclicCycleAverage_def, horb0, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, hC]
      norm_num
    · change cyclicCycleAverage σ (fun j ↦ (lam j : ℂ)) 1 = 1 / 2
      rw [cyclicCycleAverage_def, horb1, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, hC]
      norm_num
  have havg_eq :
      subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)] := by
    rw [subgroupAverage_zpowers_diagonal]
    congr 1; ext i; fin_cases i <;> simp [havg_entry]
  refine ⟨?_, havg_eq, ?_⟩
  · rw [cyclicEvolution_diagonal_eq σ ht, ← subgroupAverage_zpowers_diagonal, havg_eq]
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1; ext i; fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      push_cast; ring
  · rw [qubitCoord_def, qubitCoord_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The affine qutrit coordinate map $(X_1, X_2) = \bigl(\frac{\lambda_0 - \lambda_1}{2},\,
\frac{\lambda_0 + \lambda_1}{2} - \frac{1}{3}\bigr)$ on $\mathbb{R}^3$. -/
def qutritCoord (lam : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(lam 0 - lam 1) / 2, (lam 0 + lam 1) / 2 - 1 / 3]

/-- Definitional expansion of `Papers.arxiv_2102_00506.qutritCoord`. -/
theorem qutritCoord_def (lam : Fin 3 → ℝ) :
    qutritCoord lam = WithLp.toLp 2 ![(lam 0 - lam 1) / 2, (lam 0 + lam 1) / 2 - 1 / 3] := by rfl

/-- Equilateral triangle vertices $P_0 = (1, 1/\sqrt{3})$, $P_1 = (-1, 1/\sqrt{3})$,
$P_2 = (0, -2/\sqrt{3})$ in $\mathbb{R}^2$ representing the qutrit simplex $\Delta^2$. -/
def qutritEquilateralVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1 / Real.sqrt 3],
    WithLp.toLp 2 ![-1, 1 / Real.sqrt 3],
    WithLp.toLp 2 ![0, -2 / Real.sqrt 3]]

/-- Definitional expansion of `Papers.arxiv_2102_00506.qutritEquilateralVertices`. -/
theorem qutritEquilateralVertices_def :
    qutritEquilateralVertices =
      ![WithLp.toLp 2 ![1, 1 / Real.sqrt 3],
        WithLp.toLp 2 ![-1, 1 / Real.sqrt 3],
        WithLp.toLp 2 ![0, -2 / Real.sqrt 3]] := by rfl

/-- Evaluation of `Papers.arxiv_2102_00506.qutritEquilateralVertices` at index `0`:
$(1, 1/\sqrt{3})$. -/
@[simp, grind =]
theorem qutritEquilateralVertices_zero :
    qutritEquilateralVertices 0 = WithLp.toLp 2 ![1, 1 / Real.sqrt 3] := by rfl

/-- Evaluation of `Papers.arxiv_2102_00506.qutritEquilateralVertices` at index `1`:
$(-1, 1/\sqrt{3})$. -/
@[simp, grind =]
theorem qutritEquilateralVertices_one :
    qutritEquilateralVertices 1 = WithLp.toLp 2 ![-1, 1 / Real.sqrt 3] := by rfl

/-- Evaluation of `Papers.arxiv_2102_00506.qutritEquilateralVertices` at index `2`:
$(0, -2/\sqrt{3})$. -/
@[simp, grind =]
theorem qutritEquilateralVertices_two :
    qutritEquilateralVertices 2 = WithLp.toLp 2 ![0, -2 / Real.sqrt 3] := by rfl

/-- Discrepancy witness for qutrit planar vertices:
1. `qutritCoord` maps the pure vertex $(1, 0, 0)$ to $(1/2, 1/6) \neq (1, \sqrt{3})$.
2. The triangle vertices $(1, \sqrt{3}), (-1, \sqrt{3}), (0, -2/\sqrt{3})$ do not form an
   equilateral triangle
   ($\mathrm{dist}(P_0, P_1) = 2 \neq \mathrm{dist}(P_0, P_2) = \sqrt{28/3}$). -/
theorem exists_qutrit_vertex_and_equilateral_mismatch :
    let P_lit : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, Real.sqrt 3],
        WithLp.toLp 2 ![-1, Real.sqrt 3],
        WithLp.toLp 2 ![0, -2 / Real.sqrt 3]]
    qutritCoord ![1, 0, 0] ≠ P_lit 0 ∧
      dist (P_lit 0) (P_lit 1) ≠ dist (P_lit 0) (P_lit 2) := by
  let P_lit : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, Real.sqrt 3],
      WithLp.toLp 2 ![-1, Real.sqrt 3],
      WithLp.toLp 2 ![0, -2 / Real.sqrt 3]]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [qutritCoord] at h0
  · intro hdist
    have hsq := congrArg (· ^ 2) hdist
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one] at hsq
    change ‖(1 : ℝ) - (-1)‖ ^ 2 + ‖Real.sqrt 3 - Real.sqrt 3‖ ^ 2 =
      ‖(1 : ℝ) - 0‖ ^ 2 + ‖Real.sqrt 3 - (-2 / Real.sqrt 3)‖ ^ 2 at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hright : (1 - 0 : ℝ) ^ 2 + (Real.sqrt 3 - (-2 / Real.sqrt 3)) ^ 2 = 28 / 3 := by
      have hsum : Real.sqrt 3 - (-2 / Real.sqrt 3) = (Real.sqrt 3 ^ 2 + 2) / Real.sqrt 3 := by
        field_simp [hpos3.ne']
        ring
      rw [hsum, hs3]
      norm_num [div_pow, hs3]
    have hleft : ((1 : ℝ) - (-1)) ^ 2 + (Real.sqrt 3 - Real.sqrt 3) ^ 2 = 4 := by norm_num
    rw [hleft, hright] at hsq
    norm_num at hsq

/-- The corrected qutrit vertices `qutritEquilateralVertices` form an equilateral triangle of side
length $2$ centered at the origin, and are affinely independent in $\mathbb{R}^2$. -/
theorem qutritEquilateralVertices_equilateral :
    (∀ i j : Fin 3, i ≠ j →
      dist (qutritEquilateralVertices i) (qutritEquilateralVertices j) = 2) ∧
    Finset.univ.centroid ℝ qutritEquilateralVertices = 0 ∧
    AffineIndependent ℝ qutritEquilateralVertices := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdist : ∀ i j : Fin 3, i ≠ j →
      dist (qutritEquilateralVertices i) (qutritEquilateralVertices j) = 2 := by
    intro i j hij
    have hsq : dist (qutritEquilateralVertices i) (qutritEquilateralVertices j) ^ 2 = 4 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp only [PiLp.sub_apply, qutritEquilateralVertices]
      · exact False.elim (hij rfl)
      · simp; norm_num
      · simp; field_simp [hpos3.ne']; rw [hs3]; norm_num
      · simp; norm_num
      · exact False.elim (hij rfl)
      · simp; field_simp [hpos3.ne']; rw [hs3]; norm_num
      · simp; field_simp [hpos3.ne']; rw [hs3]; norm_num
      · simp; field_simp [hpos3.ne']; rw [hs3]; norm_num
      · exact False.elim (hij rfl)
    nlinarith [dist_nonneg (x := qutritEquilateralVertices i) (y := qutritEquilateralVertices j)]
  have hbar : Finset.univ.centroid ℝ qutritEquilateralVertices = 0 := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
    ext k
    simp only [Finset.centroidWeights_apply,
      Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul,
      qutritEquilateralVertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases k
    · simp
    · simp; ring
  refine ⟨hdist, hbar, ?_⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ qutritEquilateralVertices 0,
    Fintype.linearIndependent_iff]
  intro g hg ⟨k, hk⟩
  have h0 : g ⟨1, by decide⟩ • (qutritEquilateralVertices 1 -ᵥ qutritEquilateralVertices 0) +
      g ⟨2, by decide⟩ • (qutritEquilateralVertices 2 -ᵥ qutritEquilateralVertices 0) = 0 := by
    let extendg (x : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
      if hx : x = 0 then 0
      else g ⟨x, hx⟩ • (qutritEquilateralVertices x -ᵥ qutritEquilateralVertices 0)
    have hsum_all : (∑ x : Fin 3, extendg x) =
        ∑ i : { x : Fin 3 // x ≠ 0 },
          g i • (qutritEquilateralVertices i.1 -ᵥ qutritEquilateralVertices 0) := by
      have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x : Fin 3 ↦ x ≠ 0) extendg
      have hzero : (∑ i : { x : Fin 3 // ¬ (x ≠ 0) }, extendg i.1) = 0 := by
        refine Finset.sum_eq_zero fun ⟨x, hx⟩ _ ↦ ?_
        have hx0 : x = 0 := by simpa using hx
        simp [extendg, hx0]
      rw [hzero, add_zero] at hsplit
      rw [← hsplit]
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
      simp [extendg, hx]
    have hs1 : ∑ x : Fin 3, extendg x =
        g ⟨1, by decide⟩ • (qutritEquilateralVertices 1 -ᵥ qutritEquilateralVertices 0) +
        g ⟨2, by decide⟩ • (qutritEquilateralVertices 2 -ᵥ qutritEquilateralVertices 0) := by
      rw [Fin.sum_univ_three]
      simp [extendg]
    rw [← hs1, hsum_all]
    exact hg
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
    smul_eq_mul, qutritEquilateralVertices, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one] at hc0 hc1
  change g ⟨1, _⟩ * (-1 - 1) + g ⟨2, _⟩ * (0 - 1) = 0 at hc0
  change g ⟨1, _⟩ * (1 / Real.sqrt 3 - 1 / Real.sqrt 3) +
    g ⟨2, _⟩ * (-2 / Real.sqrt 3 - 1 / Real.sqrt 3) = 0 at hc1
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have hcoeff : 1 / Real.sqrt 3 - 1 / Real.sqrt 3 = 0 := sub_self _
    have hdiff : -2 / Real.sqrt 3 - 1 / Real.sqrt 3 = -3 / Real.sqrt 3 := by ring
    rw [hcoeff, mul_zero, zero_add, hdiff] at hc1
    have hne : -3 / Real.sqrt 3 ≠ 0 := div_ne_zero (by norm_num) hpos3.ne'
    exact (mul_eq_zero.mp hc1).resolve_right hne
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    rw [hg2] at hc0
    linarith
  fin_cases k
  · exact absurd rfl hk
  · exact hg1
  · exact hg2

private lemma qutrit_swap_evolution {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (lam : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap b c
    (∀ i, cyclicCycleAverage σ (fun j ↦ (lam j : ℂ)) i =
      if i = a then (lam a : ℂ) else (((lam b + lam c) / 2 : ℝ) : ℂ)) ∧
      (simplexPoint ℝ qutritEquilateralVertices
          (fun i ↦ ∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) -
        simplexPoint ℝ qutritEquilateralVertices lam) ∈
        Submodule.span ℝ {qutritEquilateralVertices b - qutritEquilateralVertices c} := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap b c
  have horb_a : subgroupOrbitFinset (Subgroup.zpowers σ) a = {a} := by
    ext j
    rw [mem_subgroupOrbitFinset_zpowers_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have hfix : σ a = a := Equiv.swap_apply_of_ne_of_ne hab hac
      have hnat : ∀ n : ℕ, (σ ^ n) a = a := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ihn => rw [pow_succ', Equiv.Perm.mul_apply, ihn, hfix]
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, hnat n]
      | negSucc n =>
        rw [zpow_negSucc]
        symm
        apply (σ ^ (n + 1)).injective
        have hcan : (σ ^ (n + 1)) (((σ ^ (n + 1))⁻¹) a) = a := by
          change ((σ ^ (n + 1)) * (σ ^ (n + 1))⁻¹) a = a; simp
        rw [hcan, hnat (n + 1)]
    · rintro rfl; exact Equiv.Perm.SameCycle.rfl
  have horb_bc : subgroupOrbitFinset (Subgroup.zpowers σ) b = {b, c} := by
    ext j
    rw [mem_subgroupOrbitFinset_zpowers_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have hnat : ∀ n : ℕ, (σ ^ n) b = b ∨ (σ ^ n) b = c := fun n ↦ by
        induction n with
        | zero => exact Or.inl rfl
        | succ n ihn =>
          rcases ihn with h | h <;> rw [pow_succ', Equiv.Perm.mul_apply, h]
          · exact Or.inr (Equiv.swap_apply_left b c)
          · exact Or.inl (Equiv.swap_apply_right b c)
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        rcases hnat n with h | h
        · exact Or.inl h
        · exact Or.inr h
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, show σ⁻¹ = σ from Equiv.swap_inv b c]
        rcases hnat (n + 1) with h | h
        · exact Or.inl h
        · exact Or.inr h
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.rfl
      · exact ⟨1, by simp [σ, Equiv.swap_apply_left]⟩
  have havg : ∀ i, cyclicCycleAverage σ (fun j ↦ (lam j : ℂ)) i =
      if i = a then (lam a : ℂ) else (((lam b + lam c) / 2 : ℝ) : ℂ) := by
    intro i
    have htri : i = a ∨ i = b ∨ i = c := by
      fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢
    rcases htri with hia | hib | hic
    · subst hia
      rw [cyclicCycleAverage_def, horb_a, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      simp
    · subst hib
      rw [cyclicCycleAverage_def, horb_bc, ite_eq_right_of_eq_false _ _ (eq_false hab.symm),
        Finset.card_pair hbc, Finset.sum_pair hbc]
      push_cast; ring
    · subst hic
      have hc_eq : subgroupOrbitFinset (Subgroup.zpowers σ) i = {b, i} := by
        have hsame : σ.SameCycle b i := ⟨1, by simp [σ]⟩
        rw [← horb_bc]
        exact orbit_eq_of_mem σ ((mem_subgroupOrbitFinset_zpowers_iff σ b i).mpr hsame)
      rw [cyclicCycleAverage_def, hc_eq, ite_eq_right_of_eq_false _ _ (eq_false hac.symm),
        Finset.card_pair hbc, Finset.sum_pair hbc]
      push_cast; ring
  refine ⟨havg, ?_⟩
  have hw_eq : ∀ i : Fin 3, (∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) =
      Real.exp (-t) * lam i +
        (1 - Real.exp (-t)) * (if i = a then lam a else (lam b + lam c) / 2) := by
    intro i
    have hmat := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M i i).re)
      (cyclicEvolution_diagonal_eq_convexComb σ ht lam)
    rw [cyclicEvolution_diagonal_eq σ ht] at hmat
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      havg i, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hmat
    split_ifs at hmat ⊢ <;> simpa using hmat.symm
  have hsum_w : (∑ i : Fin 3, ∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) =
      ∑ i : Fin 3, lam i := by
    simp_rw [hw_eq]
    have hsum3 : ∀ f : Fin 3 → ℝ, ∑ i : Fin 3, f i = f a + f b + f c := by
      intro f
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
        simp [Fin.sum_univ_three] <;> ring
    rw [hsum3, hsum3]
    simp [hab.symm, hac.symm]
    ring
  have hdiff_pt :
      simplexPoint ℝ qutritEquilateralVertices
          (fun i ↦ ∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) -
        simplexPoint ℝ qutritEquilateralVertices lam =
        ((1 - Real.exp (-t)) * ((lam c - lam b) / 2)) •
          (qutritEquilateralVertices b - qutritEquilateralVertices c) := by
    simp only [simplexPoint_def, Finset.affineCombination_apply,
      Finset.weightedVSubOfPoint_apply, vsub_eq_sub, vadd_eq_add]
    have hp_eq : (∑ x : Fin 3, (∑ h, cyclicEvolutionWeights σ t x h * lam h) •
          (qutritEquilateralVertices x - Classical.choice (AddTorsor.nonempty :
            Nonempty (EuclideanSpace ℝ (Fin 2))))) +
          Classical.choice (AddTorsor.nonempty : Nonempty (EuclideanSpace ℝ (Fin 2))) -
        (∑ x : Fin 3, lam x • (qutritEquilateralVertices x - Classical.choice
          (AddTorsor.nonempty : Nonempty (EuclideanSpace ℝ (Fin 2)))) +
          Classical.choice (AddTorsor.nonempty : Nonempty (EuclideanSpace ℝ (Fin 2)))) =
        ∑ x : Fin 3, ((∑ h, cyclicEvolutionWeights σ t x h * lam h) - lam x) •
          qutritEquilateralVertices x := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w]
      have hsub_smul :
          (∑ x : Fin 3, (∑ h, cyclicEvolutionWeights σ t x h * lam h) •
            qutritEquilateralVertices x) -
            (∑ x : Fin 3, lam x • qutritEquilateralVertices x) =
          ∑ x : Fin 3, ((∑ h, cyclicEvolutionWeights σ t x h * lam h) - lam x) •
            qutritEquilateralVertices x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [sub_smul]
      rw [← hsub_smul]
      abel
    rw [hp_eq]
    have hsum3_v : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin 2), ∑ i : Fin 3, f i = f a + f b + f c := by
      intro f
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
        simp [Fin.sum_univ_three] <;> abel
    rw [hsum3_v]
    simp only [hw_eq, ↓reduceIte, ite_eq_right_of_eq_false _ _ (eq_false hab.symm),
      ite_eq_right_of_eq_false _ _ (eq_false hac.symm)]
    have ha0 : (Real.exp (-t) * lam a + (1 - Real.exp (-t)) * lam a - lam a) = 0 := by ring
    have hb0 : (Real.exp (-t) * lam b + (1 - Real.exp (-t)) * ((lam b + lam c) / 2) - lam b) =
        (1 - Real.exp (-t)) * ((lam c - lam b) / 2) := by ring
    have hc0 : (Real.exp (-t) * lam c + (1 - Real.exp (-t)) * ((lam b + lam c) / 2) - lam c) =
        -((1 - Real.exp (-t)) * ((lam c - lam b) / 2)) := by ring
    rw [ha0, hb0, hc0, zero_smul, zero_add, neg_smul, smul_sub, ← sub_eq_add_neg]
  rw [hdiff_pt]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Qutrit ($n = 3$) evolution under the $2$-cycle subgroup $S_1 = \langle (1\;2) \rangle$:
the diagonal entry $\lambda_0$ is stationary while $(\lambda_1, \lambda_2)$ relax toward
$(\lambda_1 + \lambda_2)/2$, and the simplex orbit moves parallel to side $P_1 P_2$ of
$\Delta^2$. -/
theorem qutrit_swap12_evolution (lam : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal
        ![(lam 0 : ℂ),
          ((Real.exp (-t) * lam 1 + (1 - Real.exp (-t)) * ((lam 1 + lam 2) / 2) : ℝ) : ℂ),
          ((Real.exp (-t) * lam 2 + (1 - Real.exp (-t)) * ((lam 1 + lam 2) / 2) : ℝ) : ℂ)] ∧
      subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal
          ![(lam 0 : ℂ), (((lam 1 + lam 2) / 2 : ℝ) : ℂ),
            (((lam 1 + lam 2) / 2 : ℝ) : ℂ)] ∧
      (simplexPoint ℝ qutritEquilateralVertices
          (fun i ↦ ∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) -
        simplexPoint ℝ qutritEquilateralVertices lam) ∈
        Submodule.span ℝ {qutritEquilateralVertices 1 - qutritEquilateralVertices 2} := by
  have hpair := qutrit_swap_evolution (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) lam ht
  refine ⟨?_, ?_, hpair.2⟩
  · rw [cyclicEvolution_diagonal_eq _ ht, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_add]
    congr 1; ext i; fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
      norm_num
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
      push_cast; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
      push_cast; ring
  · rw [subgroupAverage_zpowers_diagonal]
    congr 1; ext i; fin_cases i <;> simp [hpair.1]

/-- Qutrit ($n = 3$) evolution under the $2$-cycle subgroup $S_2 = \langle (0\;2) \rangle$:
$\lambda_1$ is stationary while $(\lambda_0, \lambda_2)$ relax toward $(\lambda_0 + \lambda_2)/2$,
moving parallel to side $P_0 P_2$. -/
theorem qutrit_swap02_evolution (lam : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal
        ![((Real.exp (-t) * lam 0 + (1 - Real.exp (-t)) * ((lam 0 + lam 2) / 2) : ℝ) : ℂ),
          (lam 1 : ℂ),
          ((Real.exp (-t) * lam 2 + (1 - Real.exp (-t)) * ((lam 0 + lam 2) / 2) : ℝ) : ℂ)] ∧
      (simplexPoint ℝ qutritEquilateralVertices
          (fun i ↦ ∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) -
        simplexPoint ℝ qutritEquilateralVertices lam) ∈
        Submodule.span ℝ {qutritEquilateralVertices 0 - qutritEquilateralVertices 2} := by
  have hpair := qutrit_swap_evolution (a := 1) (b := 0) (c := 2) (by decide) (by decide)
    (by decide) lam ht
  refine ⟨?_, hpair.2⟩
  rw [cyclicEvolution_diagonal_eq _ ht, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_add]
  congr 1; ext i; fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
    push_cast; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
    norm_num
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
    push_cast; ring

/-- Qutrit ($n = 3$) evolution under the $2$-cycle subgroup $S_3 = \langle (0\;1) \rangle$:
$\lambda_2$ is stationary while $(\lambda_0, \lambda_1)$ relax toward $(\lambda_0 + \lambda_1)/2$,
moving parallel to side $P_0 P_1$. -/
theorem qutrit_swap01_evolution (lam : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal
        ![((Real.exp (-t) * lam 0 + (1 - Real.exp (-t)) * ((lam 0 + lam 1) / 2) : ℝ) : ℂ),
          ((Real.exp (-t) * lam 1 + (1 - Real.exp (-t)) * ((lam 0 + lam 1) / 2) : ℝ) : ℂ),
          (lam 2 : ℂ)] ∧
      (simplexPoint ℝ qutritEquilateralVertices
          (fun i ↦ ∑ h : Fin 3, cyclicEvolutionWeights σ t i h * lam h) -
        simplexPoint ℝ qutritEquilateralVertices lam) ∈
        Submodule.span ℝ {qutritEquilateralVertices 0 - qutritEquilateralVertices 1} := by
  have hpair := qutrit_swap_evolution (a := 2) (b := 0) (c := 1) (by decide) (by decide)
    (by decide) lam ht
  refine ⟨?_, hpair.2⟩
  rw [cyclicEvolution_diagonal_eq _ ht, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_add]
  congr 1; ext i; fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
    push_cast; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
    push_cast; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hpair.1]
    norm_num
    ring

/-- Qutrit ($n = 3$) evolution under the maximal cyclic subgroup $S = \langle (0\;1\;2) \rangle$:
for $\lambda_0 + \lambda_1 + \lambda_2 = 1$,
$\rho_F(t) = \mathrm{diag}\bigl(e^{-t}\lambda_i + \frac{1 - e^{-t}}{3}\bigr)$, converging to the
maximally mixed state $\rho_\infty = \mathrm{diag}(1/3, 1/3, 1/3)$ (barycenter of $\Delta^2$). -/
theorem qutrit_threeCycle_evolution {lam : Fin 3 → ℝ} (hsum : lam 0 + lam 1 + lam 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal (fun i : Fin 3 ↦
        ((Real.exp (-t) * lam i + (1 - Real.exp (-t)) / 3 : ℝ) : ℂ)) ∧
      subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal (fun _ : Fin 3 ↦ (1 / 3 : ℂ)) ∧
      simplexCycleLimit ℝ qutritEquilateralVertices σ lam = 0 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have horb : ∀ i : Fin 3, subgroupOrbitFinset (Subgroup.zpowers σ) i = Finset.univ := by
    intro i
    ext j
    rw [mem_subgroupOrbitFinset_zpowers_iff]
    simp only [Finset.mem_univ, iff_true]
    have h0 : σ 0 = 1 := by decide
    have h1 : σ 1 = 2 := by decide
    have h2 : σ 2 = 0 := by decide
    fin_cases i <;> fin_cases j
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨2, by change (σ * (σ * 1)) 0 = 2; simp [h0, h1]⟩
    · exact ⟨2, by change (σ * (σ * 1)) 1 = 0; simp [h1, h2]⟩
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨1, by simp [h2]⟩
    · exact ⟨2, by change (σ * (σ * 1)) 2 = 1; simp [h2, h0]⟩
    · exact Equiv.Perm.SameCycle.rfl
  have havg_entry : ∀ i : Fin 3, cyclicCycleAverage σ (fun j ↦ (lam j : ℂ)) i = (1 / 3 : ℂ) := by
    intro i
    rw [cyclicCycleAverage_def, horb i, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three]
    have hC : (lam 0 : ℂ) + (lam 1 : ℂ) + (lam 2 : ℂ) = 1 := by exact_mod_cast hsum
    rw [hC]
    norm_num
  have havg_eq :
      subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal (fun _ : Fin 3 ↦ (1 / 3 : ℂ)) := by
    rw [subgroupAverage_zpowers_diagonal]
    congr 1; ext i; exact havg_entry i
  refine ⟨?_, havg_eq, ?_⟩
  · rw [cyclicEvolution_diagonal_eq σ ht, ← subgroupAverage_zpowers_diagonal, havg_eq,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1; ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  · rw [simplexCycleLimit_def, simplexPoint_def]
    have hw : (fun i : Fin 3 ↦
        ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)⁻¹ *
          ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h) =
        Finset.univ.centroidWeights ℝ := by
      ext i
      rw [horb i, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, hsum,
        Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, mul_one]
    rw [hw, ← Finset.centroid_def]
    exact qutritEquilateralVertices_equilateral.2.1

end QubitAndQutrit

end Papers.arxiv_2102_00506
