module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, "Kraus operators and
symmetric groups", arXiv:2102.00506, https://arxiv.org/abs/2102.00506 (DOI:
10.1142/S0219887821501425). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2102_00506.SubgroupKraus

/-!
# Cyclic Subgroup Orbits, Limit Sets, and Degenerate Cases

Formalizes Section 3 of Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci,
*Kraus operators and symmetric groups* (`arXiv:2102.00506`,
`Time_orbit_def.tex`):

1. Explicit cyclic Kraus evolution $\rho_\sigma(t) = g^2(t)\rho(0) +
   f^2(t) \sum_{i=1}^{|\sigma|-1} R_\sigma^i \rho(0) R_\sigma^{-i}$
   (`Papers.arxiv_2102_00506.cyclicEvolution_eq_g_add_f_sum`) and the order formula
   $|\sigma| = \mathrm{lcm}(\mu_\sigma)$
   (`Papers.arxiv_2102_00506.orderOf_eq_lcm_partition`).
2. Cycle-block average $B = B_1 \oplus \dots \oplus B_r$
   (`Papers.arxiv_2102_00506.cyclicCycleAverage`,
   `Papers.arxiv_2102_00506.subgroupAverage_zpowers_diagonal`, eq. ``), the analytic
   orbit formula $\rho_\sigma(t) = e^{-t}\rho(0) + (1 - e^{-t})B$
   (`Papers.arxiv_2102_00506.cyclicEvolution_diagonal_eq`, eq. ``), and the
   convex-combination property of the eigenvalues of $\rho_\sigma(t)$
   (`Papers.arxiv_2102_00506.cyclicEvolution_diagonal_eq_convexComb`,
   `Papers.arxiv_2102_00506.eigenvalues_cyclicEvolution_diagonal`).
3. Complete positivity and the Markov semigroup law for cyclic subgroups $\langle \sigma \rangle$
   (Section 3 Theorem, `Papers.arxiv_2102_00506.cyclicEvolution_isCP_and_semigroup`).
4. Asymptotic limit $\lim_{t \to +\infty} \rho_\sigma(t) = B$
   (`Papers.arxiv_2102_00506.tendsto_cyclicEvolution_atTop`, eq. ``), the orbit-sum
   linear system on $\rho(0) - \rho_\sigma(t)$
   (`Papers.arxiv_2102_00506.sum_orbit_diagonal_sub_cyclicEvolution_eq_zero`,
   eq. ``), and the closed limit subspace
   (`Papers.arxiv_2102_00506.cyclicLimitSubspace`,
   `Papers.arxiv_2102_00506.isClosed_cyclicLimitSubspace`,
   `Papers.arxiv_2102_00506.card_distinct_diag_le_of_mem_cyclicLimitSubspace`).
5. Degenerate spectra: the pointwise diagonal stabilizer
   `Papers.arxiv_2102_00506.diagStabilizer`, trivial dynamics for subgroups inside the
   stabilizer, eigenvalue multiplicity partitions
   `Papers.arxiv_2102_00506.eigenMultiplicityPartition`, partition refinement
   `Papers.arxiv_2102_00506.PartitionRefines`, necessity of refinement for stabilizer membership,
   and counterexamples to setwise/pointwise stabilizer confusion, sufficiency, subgroup closure,
   and contiguous-block refinement.

## Main declarations

- `Papers.arxiv_2102_00506.orderOf_eq_lcm_partition`: $|\sigma| = \mathrm{lcm}(\mu_\sigma)$.
- `Papers.arxiv_2102_00506.cyclicEvolution_eq_g_add_f_sum`,
  `Papers.arxiv_2102_00506.cyclicCycleAverage`,
  `Papers.arxiv_2102_00506.subgroupAverage_zpowers_diagonal`,
  `Papers.arxiv_2102_00506.cyclicEvolution_diagonal_eq`: explicit cyclic Kraus formula,
  cycle-block average (``), and $\rho_\sigma(t)$ (``).
- `Papers.arxiv_2102_00506.cyclicEvolutionWeights`,
  `Papers.arxiv_2102_00506.cyclicEvolution_diagonal_eq_convexComb`,
  `Papers.arxiv_2102_00506.eigenvalues_cyclicEvolution_diagonal`: eigenvalue convex-combination
  formula.
- `Papers.arxiv_2102_00506.cyclicEvolution_isCP_and_semigroup`: complete positivity + semigroup
  theorem.
- `Papers.arxiv_2102_00506.tendsto_cyclicEvolution_atTop`,
  `Papers.arxiv_2102_00506.tendsto_cyclicEvolution_diagonal_atTop`,
  `Papers.arxiv_2102_00506.sum_orbit_diagonal_sub_cyclicEvolution_eq_zero`,
  `Papers.arxiv_2102_00506.cyclicLimitSubspace`,
  `Papers.arxiv_2102_00506.isClosed_cyclicLimitSubspace`,
  `Papers.arxiv_2102_00506.card_distinct_diag_le_of_mem_cyclicLimitSubspace`: limit
  (``), linear system (``), and generic limit subspace.
- `Papers.arxiv_2102_00506.diagStabilizer`,
  `Papers.arxiv_2102_00506.eigenMultiplicityPartition`,
  `Papers.arxiv_2102_00506.isDensityMatrix_diagonal_perm_comp`,
  `Papers.arxiv_2102_00506.eq_one_of_forall_density_isoSpectrum_conj`,
  `Papers.arxiv_2102_00506.PartitionRefines`,
  `Papers.arxiv_2102_00506.partitionRefines_of_mem_diagStabilizer`,
  `Papers.arxiv_2102_00506.exists_partitionRefines_not_mem_diagStabilizer`,
  `Papers.arxiv_2102_00506.not_subgroup_partitionRefines`,
  `Papers.arxiv_2102_00506.exists_diagStabilizer_not_contiguous_subpartition`: degenerate case,
  stabilizer, and subpartition analysis.

## Source correspondence

- `Time_orbit_def.tex`, Section 3:
  - Cyclic evolution and $|\sigma| = \mathrm{lcm}(\mu_\sigma)$: `cyclicEvolution_eq_g_add_f_sum`,
    `orderOf_eq_lcm_partition`.
  - Eqs. `` and ``: `cyclicCycleAverage`,
    `cyclicCycleAverage_eq_of_sameCycle`, `subgroupAverage_zpowers_diagonal`,
    `cyclicEvolution_diagonal_eq`.
  - Eigenvalue convex-combination remark: `cyclicEvolutionWeights`,
    `cyclicEvolution_diagonal_eq_convexComb`, `eigenvalues_cyclicEvolution_diagonal`.
  - Section 3 Theorem (CP + semigroup): `cyclicEvolution_isCP_and_semigroup`.
  - Limit eq. `` and linear system eq. ``:
    `tendsto_cyclicEvolution_atTop`, `diagonal_sub_cyclicEvolution_eq`,
    `sum_orbit_diagonal_sub_cyclicEvolution_eq_zero`,
    `sum_orbit_eq_zero_iff_subgroupAverage_eq_zero`.
  - Generic limit subspace: `cyclicLimitSubspace`, `isClosed_cyclicLimitSubspace`,
    `subgroupAverage_diagonal_mem_cyclicLimitSubspace`,
    `card_distinct_diag_le_of_mem_cyclicLimitSubspace`,
    `card_distinct_diag_limit_le_cycleCount`.
  - Degenerate spectrum and stabilizer: `diagStabilizer`,
    `subgroupEvolution_eq_self_of_le_diagStabilizer`,
    `exists_ne_one_mem_diagStabilizer_of_not_injective`,
    `eigenMultiplicityPartition`, `partitionRefines_of_mem_diagStabilizer`.

## Formalization notes

See `Papers/arxiv_2102_00506/README.md` (`## Formalization Notes`,
`eigenMultiplicityPartition_perm_conj`, `eq_one_of_forall_mem_isoSpectrum_conj`,
`eq_one_of_forall_density_isoSpectrum_conj`, `exists_partitionRefines_not_mem_diagStabilizer`,
`not_subgroup_partitionRefines`, and `exists_diagStabilizer_not_contiguous_subpartition`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix Topology

namespace Papers.arxiv_2102_00506

section CyclePartitionOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma multiset_lcm_add_replicate_one (m : Multiset ℕ) (k : ℕ) :
    (m + Multiset.replicate k 1).lcm = m.lcm := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.add_cons, Multiset.lcm_cons]
    simp [ih]

/-- For every permutation $\sigma \in \Sigma_n$, its order $|\sigma|$ equals the least common
multiple of the parts of its cycle-length partition $\mu_\sigma$. -/
theorem orderOf_eq_lcm_partition (σ : Equiv.Perm ι) :
    orderOf σ = σ.partition.parts.lcm := by
  rw [Equiv.Perm.parts_partition, multiset_lcm_add_replicate_one, Equiv.Perm.lcm_cycleType]

end CyclePartitionOrder

section CyclicOrbitAverages

variable {ι : Type*} [Fintype ι]

/-- Membership in the $\langle \sigma \rangle$-orbit finset of $i$ is equivalent to
$\sigma.\mathrm{SameCycle}\,i\,j$. -/
@[grind =]
theorem mem_subgroupOrbitFinset_zpowers_iff (σ : Equiv.Perm ι) (i j : ι) :
    j ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i ↔ σ.SameCycle i j := by
  rw [mem_subgroupOrbitFinset_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨σ ^ k, Subgroup.zpow_mem (Subgroup.zpowers σ) (Subgroup.mem_zpowers σ) k⟩, rfl⟩

/-- The orbit finset of $i$ under any subgroup $S \le \Sigma_n$ is nonempty, so its cardinality
is strictly positive. -/
theorem card_subgroupOrbitFinset_pos (S : Subgroup (Equiv.Perm ι)) (i : ι) :
    0 < (subgroupOrbitFinset S i).card :=
  Finset.card_pos.mpr ⟨i, (mem_subgroupOrbitFinset_iff S i i).mpr (MulAction.mem_orbit_self i)⟩

/-- On each cycle of $\sigma$, the cyclic average assigns to every element in the cycle the
mean $\frac{1}{|c|}\sum_{h \in c} \lambda_h$. -/
def cyclicCycleAverage (σ : Equiv.Perm ι) (lam : ι → ℂ) (i : ι) : ℂ :=
  ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℂ)⁻¹ *
    ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h

/-- Definitional expansion of `Papers.arxiv_2102_00506.cyclicCycleAverage`. -/
theorem cyclicCycleAverage_def (σ : Equiv.Perm ι) (lam : ι → ℂ) (i : ι) :
    cyclicCycleAverage σ lam i =
      ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℂ)⁻¹ *
        ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h := by rfl

/-- `cyclicCycleAverage` is constant on each cycle of $\sigma$: if $i$ and $j$ lie in the same
cycle of $\sigma$, they share the same cycle-block average. -/
theorem cyclicCycleAverage_eq_of_sameCycle {σ : Equiv.Perm ι} {i j : ι}
    (hij : σ.SameCycle i j) (lam : ι → ℂ) :
    cyclicCycleAverage σ lam i = cyclicCycleAverage σ lam j := by
  have horb : subgroupOrbitFinset (Subgroup.zpowers σ) i =
      subgroupOrbitFinset (Subgroup.zpowers σ) j := by
    ext k
    simp only [mem_subgroupOrbitFinset_zpowers_iff]
    exact ⟨fun hik ↦ hij.symm.trans hik, fun hjk ↦ hij.trans hjk⟩
  simp only [cyclicCycleAverage_def, horb]

/-- Explicit real convex-combination weights $w_{i,h}(t)$ expressing the $i$-th diagonal entry
(eigenvalue) of $\rho_\sigma(t)$ as a convex combination $\sum_h w_{i,h}(t)\lambda_h$ of the
initial eigenvalues $\lambda_h$. -/
def cyclicEvolutionWeights (σ : Equiv.Perm ι) (t : ℝ) (i h : ι) : ℝ :=
  @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0 +
    @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
      ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0

/-- Definitional expansion of `Papers.arxiv_2102_00506.cyclicEvolutionWeights`. -/
theorem cyclicEvolutionWeights_def (σ : Equiv.Perm ι) (t : ℝ) (i h : ι) :
    cyclicEvolutionWeights σ t i h =
      @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0 +
        @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
          ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0 := by
  rfl

/-- All weights $w_{i,h}(t)$ are nonnegative for $t \ge 0$. -/
theorem cyclicEvolutionWeights_nonneg (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t) (i h : ι) :
    0 ≤ cyclicEvolutionWeights σ t i h := by
  rw [cyclicEvolutionWeights_def]
  have h1 : 0 ≤ @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0 := by
    split_ifs <;> positivity
  have h2 : 0 ≤ @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
      ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0 := by
    split_ifs
    · have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      exact div_nonneg (sub_nonneg.mpr hexp) (Nat.cast_nonneg _)
    · exact le_rfl
  exact add_nonneg h1 h2

/-- For every $i$ and $t \ge 0$, the diagonal self-weight $w_{i,i}(t)$ is strictly positive. -/
theorem cyclicEvolutionWeights_self_pos (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 < cyclicEvolutionWeights σ t i i := by
  rw [cyclicEvolutionWeights_def, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hself : σ.SameCycle i i := Equiv.Perm.SameCycle.rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hself)]
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hdiv : 0 ≤ (1 - Real.exp (-t)) /
      ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ) :=
    div_nonneg (sub_nonneg.mpr hexp_le) (Nat.cast_nonneg _)
  linarith

/-- The weights $w_{i,h}(t)$ sum to $1$ over $h \in \iota$. -/
theorem sum_cyclicEvolutionWeights (σ : Equiv.Perm ι) (t : ℝ) (i : ι) :
    ∑ h : ι, cyclicEvolutionWeights σ t i h = 1 := by
  classical
  simp_rw [cyclicEvolutionWeights_def, Finset.sum_add_distrib]
  have hsum1 :
      (∑ h : ι, @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0) =
        Real.exp (-t) := by
    have hcongr :
        (∑ h : ι, @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0) =
          ∑ h : ι, if h = i then Real.exp (-t) else 0 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 1
    rw [hcongr]
    simp
  have hsum2 :
      (∑ h : ι, @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
        ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0) =
        1 - Real.exp (-t) := by
    let O := subgroupOrbitFinset (Subgroup.zpowers σ) i
    have hite :
        (∑ h : ι, @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
          ((1 - Real.exp (-t)) / (O.card : ℝ)) 0) =
          ∑ h : ι, if h ∈ O then (1 - Real.exp (-t)) / (O.card : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have heq : σ.SameCycle i h ↔ h ∈ O := (mem_subgroupOrbitFinset_zpowers_iff σ i h).symm
      by_cases hmem : h ∈ O
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.mpr hmem)),
          ite_eq_left_of_eq_true _ _ (eq_true hmem)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hmem (heq.mp h')),
          ite_eq_right_of_eq_false _ _ (eq_false hmem)]
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < O.card := card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) i
    have hne : (O.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hne]
  rw [hsum1, hsum2]
  ring

end CyclicOrbitAverages

section CyclicEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit cyclic Kraus evolution formula for $S = \langle \sigma \rangle$:
$F^{\langle \sigma \rangle}_{(t,0)}(\rho) = g_{|\sigma|}(t)^2 \rho +
f_{|\sigma|}(t)^2 \sum_{i = 1}^{|\sigma| - 1} R_\sigma^i \rho R_\sigma^{-i}$. -/
theorem cyclicEvolution_eq_g_add_f_sum (σ : Equiv.Perm ι) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    subgroupEvolution (Subgroup.zpowers σ) t ρ =
      ((krausG (orderOf σ) t ^ 2 : ℝ) : ℂ) • ρ +
        ((krausF (orderOf σ) t ^ 2 : ℝ) : ℂ) •
          ∑ i ∈ Finset.Ico 1 (orderOf σ),
            Matrix.permMatrixHom (R := ℂ) (σ ^ i) * ρ *
              (Matrix.permMatrixHom (R := ℂ) (σ ^ i))ᴴ := by
  classical
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hcard : Nat.card (Subgroup.zpowers σ) = orderOf σ := Nat.card_zpowers σ
  rw [subgroupEvolution_eq_g_add_f_sum, hcard]
  congr 2
  let e : Fin (orderOf σ) ≃ Subgroup.zpowers σ := finEquivZPowers (isOfFinOrder_of_finite σ)
  let sS : Finset (Equiv.Perm ι) := Finset.univ.filter (· ∈ Subgroup.zpowers σ)
  have hfilter_sum :
      (∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
        @ite _ (τ ∈ Subgroup.zpowers σ) (Classical.propDecidable _)
          (Matrix.permMatrixHom (R := ℂ) τ * ρ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ) 0) =
        ∑ τ ∈ sS.erase 1,
          Matrix.permMatrixHom (R := ℂ) τ * ρ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ := by
    have hcongr :
        (∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
          @ite _ (τ ∈ Subgroup.zpowers σ) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) τ * ρ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ) 0) =
          ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
            if τ ∈ Subgroup.zpowers σ then
              Matrix.permMatrixHom (R := ℂ) τ * ρ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ
            else 0 := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      congr 1
    rw [hcongr, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun τ _ ↦ rfl
    ext τ
    simp [sS, and_comm]
  rw [hfilter_sum]
  refine Finset.sum_bij (fun τ hτ ↦
      (e.symm ⟨τ, (Finset.mem_filter.mp (Finset.mem_erase.mp hτ).2).2⟩ : ℕ))
    ?_ ?_ ?_ ?_
  · intro τ hτ
    have hne : τ ≠ 1 := (Finset.mem_erase.mp hτ).1
    have hmem : τ ∈ Subgroup.zpowers σ := (Finset.mem_filter.mp (Finset.mem_erase.mp hτ).2).2
    let k := e.symm ⟨τ, hmem⟩
    refine Finset.mem_Ico.mpr ⟨?_, k.isLt⟩
    by_contra hk0
    have hk_eq : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0
    have hpow := pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite σ) ⟨τ, hmem⟩
    change σ ^ (k : ℕ) = τ at hpow
    rw [hk_eq, pow_zero] at hpow
    exact hne hpow.symm
  · intro τ₁ hτ₁ τ₂ hτ₂ hkeq
    have hm₁ : τ₁ ∈ Subgroup.zpowers σ := (Finset.mem_filter.mp (Finset.mem_erase.mp hτ₁).2).2
    have hm₂ : τ₂ ∈ Subgroup.zpowers σ := (Finset.mem_filter.mp (Finset.mem_erase.mp hτ₂).2).2
    have hfin : e.symm ⟨τ₁, hm₁⟩ = e.symm ⟨τ₂, hm₂⟩ := Fin.ext hkeq
    exact congrArg Subtype.val (e.symm.injective hfin)
  · intro i hi
    obtain ⟨hi1, hiord⟩ := Finset.mem_Ico.mp hi
    refine ⟨σ ^ i, ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro h1
        exact (Nat.pos_iff_ne_zero.mp hi1)
          (Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_iff_pow_eq_one.mpr h1) hiord)
      · exact ⟨i, zpow_natCast σ i⟩
    · have hsym := finEquivZPowers_symm_apply (isOfFinOrder_of_finite σ) i
      change ((e.symm ⟨σ ^ i, _⟩ : Fin (orderOf σ)) : ℕ) = i
      rw [show (⟨σ ^ i, _⟩ : Subgroup.zpowers σ) = ⟨σ ^ i, ⟨i, by simp⟩⟩ from rfl]
      rw [show e = finEquivZPowers (isOfFinOrder_of_finite σ) from rfl, hsym]
      simp [Nat.mod_eq_of_lt hiord]
  · intro τ hτ
    have hmem : τ ∈ Subgroup.zpowers σ := (Finset.mem_filter.mp (Finset.mem_erase.mp hτ).2).2
    have hpow := pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite σ) ⟨τ, hmem⟩
    change σ ^ ((e.symm ⟨τ, hmem⟩ : Fin (orderOf σ)) : ℕ) = τ at hpow
    rw [hpow]

/-- The subgroup average $B_{\langle \sigma \rangle}(\mathrm{diag}(\lambda))$ equals
$\mathrm{diag}(\mathrm{cyclicCycleAverage}\,\sigma\,\lambda)$, i.e., the cycle-block
diagonal average matrix $B$. -/
theorem subgroupAverage_zpowers_diagonal (σ : Equiv.Perm ι) (lam : ι → ℂ) :
    subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal lam) =
      Matrix.diagonal (cyclicCycleAverage σ lam) :=
  subgroupAverage_diagonal (Subgroup.zpowers σ) lam

/-- Explicit analytic evolution formula:
$\rho_\sigma(t) = e^{-t} \rho(0) + (1 - e^{-t}) B$ for $\rho(0) = \mathrm{diag}(\lambda)$ and
all $t \ge 0$. -/
theorem cyclicEvolution_diagonal_eq (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t) (lam : ι → ℂ) :
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal lam) =
      (Real.exp (-t) : ℂ) • Matrix.diagonal lam +
        ((1 - Real.exp (-t) : ℝ) : ℂ) • Matrix.diagonal (cyclicCycleAverage σ lam) := by
  rw [subgroupEvolution_eq_exp_add_average (Subgroup.zpowers σ) ht,
    subgroupAverage_zpowers_diagonal]

/-- Eigenvalue convex-combination identity: for a diagonal initial matrix
$\rho(0) = \mathrm{diag}(\lambda)$ with real eigenvalues $\lambda_h$ and $t \ge 0$,
$\rho_\sigma(t) = \mathrm{diag}\bigl(i \mapsto \sum_h w_{i,h}(t)\lambda_h\bigr)$. -/
theorem cyclicEvolution_diagonal_eq_convexComb (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t)
    (lam : ι → ℝ) :
    subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
      Matrix.diagonal fun i ↦ ((∑ h : ι, cyclicEvolutionWeights σ t i h * lam h : ℝ) : ℂ) := by
  classical
  rw [cyclicEvolution_diagonal_eq σ ht, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_add]
  congr 1
  ext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, cyclicCycleAverage_def]
  simp_rw [cyclicEvolutionWeights_def, add_mul, Finset.sum_add_distrib]
  rw [Complex.ofReal_add]
  congr 1
  · have hsum_self :
        (∑ h : ι, @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0 * lam h) =
          Real.exp (-t) * lam i := by
      have hcongr :
          (∑ h : ι, @ite _ (h = i) (Classical.propDecidable _) (Real.exp (-t)) 0 * lam h) =
            ∑ h : ι, if h = i then Real.exp (-t) * lam h else 0 := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hi : h = i
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hi),
            ite_eq_right_of_eq_false _ _ (eq_false hi), zero_mul]
      rw [hcongr]
      simp
    rw [hsum_self, Complex.ofReal_mul]
  · have hsum_orb :
        (∑ h : ι, @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
          ((1 - Real.exp (-t)) / ((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)) 0 *
          lam h) =
          (1 - Real.exp (-t)) *
            (((subgroupOrbitFinset (Subgroup.zpowers σ) i).card : ℝ)⁻¹ *
              ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i, lam h) := by
      let O := subgroupOrbitFinset (Subgroup.zpowers σ) i
      have hite :
          (∑ h : ι, @ite _ (σ.SameCycle i h) (Classical.propDecidable _)
            ((1 - Real.exp (-t)) / (O.card : ℝ)) 0 * lam h) =
            ∑ h : ι, if h ∈ O then (1 - Real.exp (-t)) / (O.card : ℝ) * lam h else 0 := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have heq : σ.SameCycle i h ↔ h ∈ O := (mem_subgroupOrbitFinset_zpowers_iff σ i h).symm
        by_cases hmem : h ∈ O
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.mpr hmem)),
            ite_eq_left_of_eq_true _ _ (eq_true hmem)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hmem (heq.mp h')),
            ite_eq_right_of_eq_false _ _ (eq_false hmem), zero_mul]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    rw [hsum_orb]
    push_cast
    rfl

/-- The Hermitian eigenvalue multiset of $\rho_\sigma(t)$ for $\rho(0) = \mathrm{diag}(\lambda)$
coincides with the multiset of convex combinations $\sum_h w_{i,h}(t)\lambda_h$. -/
theorem eigenvalues_cyclicEvolution_diagonal (σ : Equiv.Perm ι) (t : ℝ) (lam : ι → ℝ)
    (hH : (Matrix.diagonal fun i : ι ↦
      ((∑ h : ι, cyclicEvolutionWeights σ t i h * lam h : ℝ) : ℂ)).IsHermitian) :
    Finset.univ.val.map hH.eigenvalues =
      Finset.univ.val.map (fun i : ι ↦ ∑ h : ι, cyclicEvolutionWeights σ t i h * lam h) := by
  apply Multiset.map_injective Complex.ofReal_injective
  have hr := hH.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_eq_complex_ofReal] at hr
  rw [Multiset.map_map, ← hr, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp_rw [Polynomial.roots_X_sub_C]
  simp

/-- For every cyclic subgroup $\langle \sigma \rangle \le \Sigma_n$, the associated Kraus
evolution $F^{\langle \sigma \rangle}_{(t,0)}$ is (1) completely positive for every $t \ge 0$
(both as a `CompletelyPositiveMap` on `CStarMatrix ι ι ℂ` and on every Kronecker extension
$\mathcal{H}_A \otimes \mathcal{H}_B$), and (2) satisfies the semigroup law
$F^{\langle \sigma \rangle}_{(s - t, 0)} \circ F^{\langle \sigma \rangle}_{(t, 0)} =
F^{\langle \sigma \rangle}_{(s, 0)}$ for all $0 \le t \le s$. -/
theorem cyclicEvolution_isCP_and_semigroup (σ : Equiv.Perm ι) :
    (∀ (t : ℝ) (ρ : CStarMatrix ι ι ℂ),
      CStarMatrix.ofMatrix.symm (subgroupKrausCStarMap (Subgroup.zpowers σ) t ρ) =
        subgroupEvolution (Subgroup.zpowers σ) t (CStarMatrix.ofMatrix.symm ρ)) ∧
    (∀ {β : Type*} [Fintype β] [DecidableEq β] (t : ℝ) {M : Matrix (ι × β) (ι × β) ℂ},
      M.PosSemidef →
        (∑ τ : Equiv.Perm ι,
          ((subgroupKrausCoeff (Subgroup.zpowers σ) t τ •
            Matrix.permMatrixHom (R := ℂ) τ) ⊗ₖ (1 : Matrix β β ℂ)) * M *
            ((subgroupKrausCoeff (Subgroup.zpowers σ) t τ •
              Matrix.permMatrixHom (R := ℂ) τ) ⊗ₖ (1 : Matrix β β ℂ))ᴴ).PosSemidef) ∧
    (∀ {s t : ℝ}, 0 ≤ t → t ≤ s → ∀ ρ : Matrix ι ι ℂ,
      subgroupEvolution (Subgroup.zpowers σ) (s - t)
        (subgroupEvolution (Subgroup.zpowers σ) t ρ) =
        subgroupEvolution (Subgroup.zpowers σ) s ρ) :=
  ⟨fun t ρ ↦ subgroupKrausCStarMap_apply (Subgroup.zpowers σ) t ρ,
   fun t _ hM ↦ posSemidef_subgroupEvolution_kronecker (Subgroup.zpowers σ) t hM,
   fun ht hst ρ ↦ subgroupEvolution_semigroup (Subgroup.zpowers σ) ht hst ρ⟩

/-- Asymptotic limit as $t \to +\infty$: the cyclic Kraus evolution converges to the subgroup
average, $\lim_{t \to +\infty} F^{\langle \sigma \rangle}_{(t,0)}(\rho) =
B_{\langle \sigma \rangle}(\rho)$. -/
theorem tendsto_cyclicEvolution_atTop (σ : Equiv.Perm ι) (ρ : Matrix ι ι ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ subgroupEvolution (Subgroup.zpowers σ) t ρ)
      Filter.atTop (nhds (subgroupAverage (Subgroup.zpowers σ) ρ)) := by
  let f : ℝ → Matrix ι ι ℂ := fun t ↦
    (Real.exp (-t) : ℂ) • ρ +
      ((1 - Real.exp (-t) : ℝ) : ℂ) • subgroupAverage (Subgroup.zpowers σ) ρ
  have hf_eq : ∀ᶠ t : ℝ in Filter.atTop,
      f t = subgroupEvolution (Subgroup.zpowers σ) t ρ := by
    refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    exact (subgroupEvolution_eq_exp_add_average (Subgroup.zpowers σ) ht ρ).symm
  refine Filter.Tendsto.congr' hf_eq ?_
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hc1 : Filter.Tendsto (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) Filter.atTop (nhds (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hexp
  have hc2 : Filter.Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-t) : ℝ) : ℂ)) Filter.atTop
      (nhds (1 : ℂ)) := by
    have hsub : Filter.Tendsto (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hexp
    have hc := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hsub
    rw [Complex.ofReal_one] at hc
    exact hc
  have ht1 : Filter.Tendsto (fun t : ℝ ↦ (Real.exp (-t) : ℂ) • ρ) Filter.atTop (nhds 0) := by
    simpa using hc1.smul (tendsto_const_nhds (x := ρ))
  have ht2 : Filter.Tendsto
      (fun t : ℝ ↦ ((1 - Real.exp (-t) : ℝ) : ℂ) • subgroupAverage (Subgroup.zpowers σ) ρ)
      Filter.atTop (nhds (subgroupAverage (Subgroup.zpowers σ) ρ)) := by
    simpa using hc2.smul (tendsto_const_nhds (x := subgroupAverage (Subgroup.zpowers σ) ρ))
  simpa [f] using ht1.add ht2

/-- Diagonal specialization of the asymptotic limit:
$\lim_{t \to +\infty} \rho_\sigma(t) = B =
\mathrm{diag}(\mathrm{cyclicCycleAverage}\,\sigma\,\lambda)$. -/
theorem tendsto_cyclicEvolution_diagonal_atTop (σ : Equiv.Perm ι) (lam : ι → ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal lam))
      Filter.atTop (nhds (Matrix.diagonal (cyclicCycleAverage σ lam))) := by
  rw [← subgroupAverage_zpowers_diagonal]
  exact tendsto_cyclicEvolution_atTop σ (Matrix.diagonal lam)

/-- Difference formula $\rho(0) - \rho_\sigma(t) = (1 - e^{-t})(\rho(0) - B)$ for $t \ge 0$. -/
theorem diagonal_sub_cyclicEvolution_eq (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t) (lam : ι → ℂ) :
    Matrix.diagonal lam - subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal lam) =
      ((1 - Real.exp (-t) : ℝ) : ℂ) •
        (Matrix.diagonal lam - Matrix.diagonal (cyclicCycleAverage σ lam)) := by
  rw [cyclicEvolution_diagonal_eq σ ht]
  have hsplit : Matrix.diagonal lam =
      (Real.exp (-t) : ℂ) • Matrix.diagonal lam +
        ((1 - Real.exp (-t) : ℝ) : ℂ) • Matrix.diagonal lam := by
    rw [← add_smul]
    have h1 : (Real.exp (-t) : ℂ) + ((1 - Real.exp (-t) : ℝ) : ℂ) = 1 := by
      push_cast; ring
    rw [h1, one_smul]
  conv_lhs => enter [1]; rw [hsplit]
  rw [add_sub_add_left_eq_sub, smul_sub]

/-- Orbit-sum linear system: for every cycle orbit $O = \langle \sigma \rangle \cdot k$, the sum
of diagonal entries of $\rho(0) - \rho_\sigma(t)$ over $O$ vanishes. -/
theorem sum_orbit_diagonal_sub_cyclicEvolution_eq_zero (σ : Equiv.Perm ι) {t : ℝ} (ht : 0 ≤ t)
    (lam : ι → ℂ) (k : ι) :
    ∑ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k,
      (Matrix.diagonal lam - subgroupEvolution (Subgroup.zpowers σ) t (Matrix.diagonal lam)) i i =
      0 := by
  rw [diagonal_sub_cyclicEvolution_eq σ ht]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hconst : ∀ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k,
      cyclicCycleAverage σ lam i = cyclicCycleAverage σ lam k := fun i hi ↦ by
    rw [mem_subgroupOrbitFinset_zpowers_iff] at hi
    exact cyclicCycleAverage_eq_of_sameCycle hi.symm lam
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, cyclicCycleAverage_def]
  have hpos : 0 < (subgroupOrbitFinset (Subgroup.zpowers σ) k).card :=
    card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) k
  have hne : ((subgroupOrbitFinset (Subgroup.zpowers σ) k).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have hdiff : ∑ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, lam i -
      ((subgroupOrbitFinset (Subgroup.zpowers σ) k).card : ℂ) *
        (((subgroupOrbitFinset (Subgroup.zpowers σ) k).card : ℂ)⁻¹ *
          ∑ h ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, lam h) = 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
  rw [hdiff, mul_zero]

/-- Kernel characterization for the orbit-sum system: a diagonal matrix $\mathrm{diag}(x)$
satisfies $\sum_{i \in O} x_i = 0$ on every cycle orbit $O$ of $\langle \sigma \rangle$ if and only
if $B_{\langle \sigma \rangle}(\mathrm{diag}(x)) = 0$. -/
theorem sum_orbit_eq_zero_iff_subgroupAverage_eq_zero (σ : Equiv.Perm ι) (x : ι → ℂ) :
    (∀ k : ι, ∑ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k, x i = 0) ↔
      subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal x) = 0 := by
  rw [subgroupAverage_zpowers_diagonal]
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [cyclicCycleAverage_def, h i]
    · simp [hij]
  · intro h k
    have hkk := congrArg (fun M : Matrix ι ι ℂ ↦ M k k) h
    simp only [Matrix.diagonal_apply_eq, cyclicCycleAverage_def, Matrix.zero_apply] at hkk
    have hpos : 0 < (subgroupOrbitFinset (Subgroup.zpowers σ) k).card :=
      card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) k
    have hne : ((subgroupOrbitFinset (Subgroup.zpowers σ) k).card : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')
    exact (mul_eq_zero.mp hkk).resolve_left hne

end CyclicEvolution

section LimitSubspace

/-- The closed linear subspace of diagonal matrices that are constant on every cycle of
$\sigma$. -/
def cyclicLimitSubspace {ι : Type*} (σ : Equiv.Perm ι) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {M : Matrix ι ι ℂ |
    (∀ i j, i ≠ j → M i j = 0) ∧ ∀ i j, σ.SameCycle i j → M i i = M j j}
  add_mem' ha hb := ⟨fun i j hij ↦ by simp [ha.1 i j hij, hb.1 i j hij],
    fun i j hij ↦ by simp [ha.2 i j hij, hb.2 i j hij]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' c _ hx := ⟨fun i j hij ↦ by simp [hx.1 i j hij],
    fun i j hij ↦ by simp [hx.2 i j hij]⟩

/-- Membership characterization for `Papers.arxiv_2102_00506.cyclicLimitSubspace`. -/
@[simp, grind =]
theorem mem_cyclicLimitSubspace_iff {ι : Type*} (σ : Equiv.Perm ι) (M : Matrix ι ι ℂ) :
    M ∈ cyclicLimitSubspace σ ↔
      (∀ i j, i ≠ j → M i j = 0) ∧ ∀ i j, σ.SameCycle i j → M i i = M j j := Iff.rfl

/-- `Papers.arxiv_2102_00506.cyclicLimitSubspace σ` is a closed subspace of
$M_n(\mathbb{C})$. -/
theorem isClosed_cyclicLimitSubspace {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) :
    IsClosed (cyclicLimitSubspace σ : Set (Matrix ι ι ℂ)) :=
  Submodule.isClosed_of_finiteDimensional (cyclicLimitSubspace σ)

/-- The asymptotic limit $B = B_{\langle \sigma \rangle}(\mathrm{diag}(\lambda))$ lies in
`cyclicLimitSubspace σ`. -/
theorem subgroupAverage_diagonal_mem_cyclicLimitSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (lam : ι → ℂ) :
    subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal lam) ∈ cyclicLimitSubspace σ := by
  rw [mem_cyclicLimitSubspace_iff, subgroupAverage_zpowers_diagonal]
  exact ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij,
    fun i j hij ↦ by simp [cyclicCycleAverage_eq_of_sameCycle hij]⟩

private lemma orb_eq_singleton_of_notMem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Equiv.Perm ι} {i : ι} (hi : i ∉ σ.support) :
    subgroupOrbitFinset (Subgroup.zpowers σ) i = {i} := by
  have hfix : σ i = i := Equiv.Perm.notMem_support.mp hi
  ext j
  rw [mem_subgroupOrbitFinset_zpowers_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hz : ∀ m : ℤ, (σ ^ m) i = i := fun m ↦ by
      have hnat : ∀ n : ℕ, (σ ^ n) i = i := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ihn => rw [pow_succ', Equiv.Perm.mul_apply, ihn, hfix]
      cases m with
      | ofNat n => exact hnat n
      | negSucc n =>
        rw [zpow_negSucc]
        apply (σ ^ (n + 1)).injective
        change (σ ^ (n + 1) * (σ ^ (n + 1))⁻¹) i = (σ ^ (n + 1)) i
        rw [mul_inv_cancel, Equiv.Perm.one_apply, hnat (n + 1)]
    exact hz k
  · rintro rfl
    exact Equiv.Perm.SameCycle.rfl

private lemma orb_eq_cycleOf_support_of_mem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Equiv.Perm ι} {i : ι} (hi : i ∈ σ.support) :
    subgroupOrbitFinset (Subgroup.zpowers σ) i = (σ.cycleOf i).support := by
  have hne : σ i ≠ i := Equiv.Perm.mem_support.mp hi
  ext j
  rw [mem_subgroupOrbitFinset_zpowers_iff, Equiv.Perm.mem_support_cycleOf_iff' hne]

private lemma finset_union_val_eq_add {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : _root_.Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hst : _root_.Disjoint s t :=
      Finset.disjoint_of_subset_left (Finset.subset_insert a s) h
    have hat : a ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self a s)
    have hna : a ∉ s ∪ t := fun hm ↦ (Finset.mem_union.mp hm).elim has hat
    rw [Finset.insert_union, Finset.insert_val_of_notMem hna,
      Finset.insert_val_of_notMem has, ih hst, Multiset.cons_add]

/-- The multiset of cardinalities of the $\langle \sigma \rangle$-orbits on $\iota$ coincides with
the cycle-length partition $\mu_\sigma$ (`σ.partition.parts`). -/
theorem orbits_zpowers_map_card_eq_parts_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    (Finset.univ.image (subgroupOrbitFinset (Subgroup.zpowers σ))).val.map Finset.card =
      σ.partition.parts := by
  classical
  let orbits : Finset (Finset ι) := Finset.univ.image (subgroupOrbitFinset (Subgroup.zpowers σ))
  let orbits₁ : Finset (Finset ι) := orbits.filter fun O ↦ O.card = 1
  let orbits₂ : Finset (Finset ι) := orbits.filter fun O ↦ 2 ≤ O.card
  have hdisj : _root_.Disjoint orbits₁ orbits₂ := by
    rw [Finset.disjoint_left]
    intro O h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : orbits = orbits₁ ∪ orbits₂ := by
    ext O
    simp only [Finset.mem_union, Finset.mem_filter, orbits₁, orbits₂]
    constructor
    · intro hO
      have hO' := hO
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hO
      have hpos := card_subgroupOrbitFinset_pos (Subgroup.zpowers σ) i
      rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · exact Or.inl ⟨hO', h1.symm⟩
      · exact Or.inr ⟨hO', h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have horb1_eq : orbits₁ = (Finset.univ \ σ.support).image (fun i : ι ↦ {i}) := by
    ext O
    simp only [orbits₁, orbits, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hcard⟩
      have hnot_supp : i ∉ σ.support := by
        intro hi_supp
        have hne : σ i ≠ i := Equiv.Perm.mem_support.mp hi_supp
        have hmem_si : σ i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i :=
          (mem_subgroupOrbitFinset_zpowers_iff σ i (σ i)).mpr ⟨1, by simp⟩
        have hi_mem : i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i :=
          (mem_subgroupOrbitFinset_zpowers_iff σ i i).mpr Equiv.Perm.SameCycle.rfl
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        rw [ha, Finset.mem_singleton] at hmem_si hi_mem
        exact hne (hmem_si.trans hi_mem.symm)
      exact ⟨i, hnot_supp, (orb_eq_singleton_of_notMem_support hnot_supp).symm⟩
    · rintro ⟨i, hi_notsupp, rfl⟩
      exact ⟨⟨i, orb_eq_singleton_of_notMem_support hi_notsupp⟩, Finset.card_singleton i⟩
  have horb2_eq : orbits₂ = σ.cycleFactorsFinset.image Equiv.Perm.support := by
    ext O
    simp only [orbits₂, orbits, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hcard⟩
      have hi_supp : i ∈ σ.support := by
        by_contra hnot
        rw [orb_eq_singleton_of_notMem_support hnot, Finset.card_singleton] at hcard
        omega
      refine ⟨σ.cycleOf i, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi_supp, ?_⟩
      exact (orb_eq_cycleOf_support_of_mem_support hi_supp).symm
    · rintro ⟨c, hc, rfl⟩
      have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      obtain ⟨i, hi⟩ := hcyc.nonempty_support
      have hc_eq : c = σ.cycleOf i := Equiv.Perm.cycle_is_cycleOf hi hc
      have hi_supp : i ∈ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hi
      refine ⟨⟨i, ?_⟩, ?_⟩
      · rw [orb_eq_cycleOf_support_of_mem_support hi_supp, hc_eq]
      · exact hcyc.two_le_card_support
  have hmap1 : orbits₁.val.map Finset.card =
      Multiset.replicate (Fintype.card ι - σ.support.card) 1 := by
    rw [horb1_eq, Finset.image_val_of_injOn (fun a _ b _ hab ↦ Finset.singleton_injective hab),
      Multiset.map_map]
    have hconst :
        (Finset.univ \ σ.support).val.map (Finset.card ∘ fun i : ι ↦ ({i} : Finset ι)) =
          (Finset.univ \ σ.support).val.map (fun _ ↦ 1) := by
      congr 1
    rw [hconst, Multiset.map_const', Finset.card_val,
      Finset.card_sdiff_of_subset (Finset.subset_univ σ.support), Finset.card_univ]
  have hmap2 : orbits₂.val.map Finset.card = σ.cycleType := by
    rw [horb2_eq, Finset.image_val_of_injOn ?_, Multiset.map_map, Equiv.Perm.cycleType_def]
    intro c₁ hc₁ c₂ hc₂ hsupp
    have hcyc₁ : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1
    obtain ⟨i, hi₁⟩ := hcyc₁.nonempty_support
    have hi₂ : i ∈ c₂.support := hsupp ▸ hi₁
    rw [Equiv.Perm.cycle_is_cycleOf hi₁ hc₁, Equiv.Perm.cycle_is_cycleOf hi₂ hc₂]
  change orbits.val.map Finset.card = σ.partition.parts
  rw [hunion, finset_union_val_eq_add hdisj, Multiset.map_add, hmap1, hmap2,
    Equiv.Perm.parts_partition, add_comm]

/-- Every matrix in `cyclicLimitSubspace σ` has at most $r = |\mu_\sigma|$ (the number of cycles
of $\sigma$, including fixed points) distinct diagonal eigenvalues. -/
theorem card_distinct_diag_le_of_mem_cyclicLimitSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) {M : Matrix ι ι ℂ} (hM : M ∈ cyclicLimitSubspace σ) :
    (Finset.univ.image (fun i : ι ↦ M i i)).card ≤ σ.partition.parts.card := by
  classical
  let orbits : Finset (Finset ι) := Finset.univ.image (subgroupOrbitFinset (Subgroup.zpowers σ))
  have hmap : Finset.univ.image (fun i : ι ↦ M i i) ⊆
      orbits.image (fun O : Finset ι ↦
        if hO : O.Nonempty then M hO.choose hO.choose else 0) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr
      ⟨subgroupOrbitFinset (Subgroup.zpowers σ) i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        ?_⟩
    split_ifs with hne
    · have hmem : hne.choose ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i := hne.choose_spec
      rw [mem_subgroupOrbitFinset_zpowers_iff] at hmem
      exact (mem_cyclicLimitSubspace_iff σ M).mp hM |>.2 hne.choose i hmem.symm
    · exact absurd ⟨i, (mem_subgroupOrbitFinset_iff _ i i).mpr (MulAction.mem_orbit_self i)⟩ hne
  have hle_orbits : (Finset.univ.image (fun i : ι ↦ M i i)).card ≤ orbits.card :=
    (Finset.card_le_card hmap).trans Finset.card_image_le
  have horb_parts : orbits.card = σ.partition.parts.card := by
    have h := congrArg Multiset.card (orbits_zpowers_map_card_eq_parts_partition σ)
    rw [Multiset.card_map, Finset.card_val] at h
    exact h
  exact horb_parts ▸ hle_orbits

/-- For any diagonal initial matrix $\rho(0) = \mathrm{diag}(\lambda)$, the limit
$B = \lim_{t \to +\infty} \rho_\sigma(t)$ lies in the closed subspace `cyclicLimitSubspace σ`
and has at most $r = |\mu_\sigma|$ distinct eigenvalues. -/
theorem card_distinct_diag_limit_le_cycleCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (lam : ι → ℂ) :
    let B := subgroupAverage (Subgroup.zpowers σ) (Matrix.diagonal lam)
    B ∈ cyclicLimitSubspace σ ∧
      (Finset.univ.image (fun i : ι ↦ B i i)).card ≤ σ.partition.parts.card :=
  ⟨subgroupAverage_diagonal_mem_cyclicLimitSubspace σ lam,
   card_distinct_diag_le_of_mem_cyclicLimitSubspace σ
     (subgroupAverage_diagonal_mem_cyclicLimitSubspace σ lam)⟩

end LimitSubspace

section StabilizerBasics

/-- Pointwise stabilizer of a diagonal matrix $\mathrm{diag}(v)$ in $\Sigma_n$:
permutations $\sigma$ satisfying $v(\sigma(i)) = v(i)$ for all $i$. -/
def diagStabilizer {ι : Type*} (v : ι → ℂ) : Subgroup (Equiv.Perm ι) where
  carrier := {σ : Equiv.Perm ι | ∀ i : ι, v (σ i) = v i}
  one_mem' _ := rfl
  mul_mem' {a b} h₁ h₂ i := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    rw [Equiv.Perm.mul_apply, h₁, h₂]
  inv_mem' {σ} h i := by
    simp only [Set.mem_ofPred_eq] at h
    simpa using (h (σ⁻¹ i)).symm

/-- Membership characterization for `Papers.arxiv_2102_00506.diagStabilizer`. -/
@[simp, grind =]
theorem mem_diagStabilizer_iff {ι : Type*} (v : ι → ℂ) (σ : Equiv.Perm ι) :
    σ ∈ diagStabilizer v ↔ ∀ i : ι, v (σ i) = v i := Iff.rfl

/-- For a degenerate diagonal matrix ($\neg \mathrm{Injective}\,v$), there exists a nontrivial
permutation $\sigma \ne 1$ in `diagStabilizer v` (fixing $\mathrm{diag}(v)$). -/
theorem exists_ne_one_mem_diagStabilizer_of_not_injective {ι : Type*}
    {v : ι → ℂ} (hdeg : ¬ Function.Injective v) :
    ∃ σ ∈ diagStabilizer v, σ ≠ 1 := by
  classical
  rw [Function.Injective] at hdeg
  push Not at hdeg
  obtain ⟨a, b, hab_val, hab⟩ := hdeg
  refine ⟨Equiv.swap a b, ?_,
    fun h ↦ hab (by simpa using (congrArg (fun τ : Equiv.Perm ι ↦ τ a) h).symm)⟩
  intro i
  by_cases ha : i = a
  · subst ha; simp [hab_val]
  · by_cases hb : i = b
    · subst hb; simp [hab_val]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb]

end StabilizerBasics

section DegenerateAndStabilizer

variable {ι : Type*} [Fintype ι]

/-- Conjugation characterization: $\sigma \in \mathrm{diagStabilizer}\,v$ if and only if
$R_\sigma \mathrm{diag}(v) R_\sigma^{-1} = \mathrm{diag}(v)$. -/
theorem mem_diagStabilizer_iff_conj_eq [DecidableEq ι] (v : ι → ℂ) (σ : Equiv.Perm ι) :
    σ ∈ diagStabilizer v ↔
      Matrix.permMatrixHom (R := ℂ) σ * Matrix.diagonal v *
          (Matrix.permMatrixHom (R := ℂ) σ)⁻¹ = Matrix.diagonal v := by
  rw [inv_permMatrixHom, permMatrixHom_conj_diagonal, mem_diagStabilizer_iff]
  constructor
  · intro h
    congr 1
    ext i
    simpa using (h (σ⁻¹ i)).symm
  · intro h i
    have hii := congrArg (fun M : Matrix ι ι ℂ ↦ M (σ i) (σ i)) h
    simpa using hii.symm

/-- Every subgroup $S \le \mathrm{diagStabilizer}\,v$ acts trivially on $\mathrm{diag}(v)$:
$B_S(\mathrm{diag}(v)) = \mathrm{diag}(v)$ and $F^S_{(t,0)}(\mathrm{diag}(v)) = \mathrm{diag}(v)$
for all $t \ge 0$. -/
theorem subgroupEvolution_eq_self_of_le_diagStabilizer [DecidableEq ι]
    {v : ι → ℂ} {S : Subgroup (Equiv.Perm ι)} (hS : S ≤ diagStabilizer v)
    {t : ℝ} (ht : 0 ≤ t) :
    subgroupAverage S (Matrix.diagonal v) = Matrix.diagonal v ∧
      subgroupEvolution S t (Matrix.diagonal v) = Matrix.diagonal v := by
  classical
  have havg : subgroupAverage S (Matrix.diagonal v) = Matrix.diagonal v := by
    rw [subgroupAverage_diagonal]
    congr 1
    ext i
    have hconst : ∀ j ∈ subgroupOrbitFinset S i, v j = v i := fun j hj ↦ by
      rw [mem_subgroupOrbitFinset_iff, MulAction.mem_orbit_iff] at hj
      obtain ⟨⟨σ, hσ⟩, rfl⟩ := hj
      have hσ_mem : σ ∈ diagStabilizer v := hS hσ
      exact hσ_mem i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hpos := card_subgroupOrbitFinset_pos S i
    have hne : ((subgroupOrbitFinset S i).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [inv_mul_cancel₀ hne, one_mul]
  refine ⟨havg, ?_⟩
  rw [subgroupEvolution_eq_exp_add_average S ht, havg, ← add_smul]
  have h1 : (Real.exp (-t) : ℂ) + ((1 - Real.exp (-t) : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [h1, one_smul]

/-- Eigenvalue multiplicity partition of $n = |\iota|$ attached to a diagonal spectrum
$v : \iota \to \mathbb{C}$: the multiset of multiplicities $|v^{-1}\{c\}|$ over distinct
eigenvalues $c$. -/
def eigenMultiplicityPartition (v : ι → ℂ) : (Fintype.card ι).Partition where
  parts :=
    (Finset.univ.image v).val.map fun c ↦ (Finset.univ.filter fun i ↦ v i = c).card
  parts_pos := by
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    rw [Finset.mem_val, Finset.mem_image] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  parts_sum := by
    change ∑ c ∈ Finset.univ.image v, (Finset.univ.filter fun i ↦ v i = c).card = Fintype.card ι
    rw [← Finset.card_eq_sum_card_fiberwise (f := v)
      (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i)), Finset.card_univ]

/-- Projection formula for the parts of
`Papers.arxiv_2102_00506.eigenMultiplicityPartition`. -/
@[simp, grind =]
theorem parts_eigenMultiplicityPartition (v : ι → ℂ) :
    (eigenMultiplicityPartition v).parts =
      (Finset.univ.image v).val.map fun c ↦ (Finset.univ.filter fun i ↦ v i = c).card := by
  rfl

/-- The eigenvalue multiplicity partition is preserved by conjugation by every
$\sigma \in \Sigma_n$ (so the setwise stabilizer of an iso-spectral stratum is all of
$\Sigma_n$). -/
theorem eigenMultiplicityPartition_perm_conj (v : ι → ℂ) (σ : Equiv.Perm ι) :
    eigenMultiplicityPartition (v ∘ ⇑σ⁻¹) = eigenMultiplicityPartition v := by
  ext p
  simp only [parts_eigenMultiplicityPartition]
  congr 1
  have himg : Finset.univ.image (v ∘ ⇑σ⁻¹) = Finset.univ.image v := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simp [hi]⟩⟩
  rw [himg]
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  refine Finset.card_bij (fun i _ ↦ σ⁻¹ i) ?_ ?_ ?_
  · intro i hi
    simpa [Finset.mem_filter] using hi
  · intro i₁ _ i₂ _ h
    exact σ⁻¹.injective h
  · intro j hj
    refine ⟨σ j, ?_, by simp⟩
    simpa [Finset.mem_filter] using hj

/-- Permuting the diagonal entries of a diagonal density matrix preserves the density-matrix
property. -/
theorem isDensityMatrix_diagonal_perm_comp [DecidableEq ι] {v : ι → ℂ}
    (hv : (Matrix.diagonal v).IsDensityMatrix) (τ : Equiv.Perm ι) :
    (Matrix.diagonal (v ∘ ⇑τ)).IsDensityMatrix := by
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨Matrix.permMatrixHom (R := ℂ) τ⁻¹, permMatrixHom_mem_unitaryGroup τ⁻¹⟩
  rw [← inv_inv τ, ← permMatrixHom_conj_diagonal,
    ← unitaryEvolution_def U (Matrix.diagonal v)]
  exact isDensityMatrix_unitaryEvolution U hv

private lemma eq_one_of_forall_perm_conj [DecidableEq ι] {v : ι → ℂ}
    (h2 : 2 ≤ (Finset.univ.image v).card)
    {σ : Equiv.Perm ι}
    (hfix : ∀ τ : Equiv.Perm ι,
      Matrix.permMatrixHom (R := ℂ) σ * Matrix.diagonal (v ∘ ⇑τ) *
        (Matrix.permMatrixHom (R := ℂ) σ)⁻¹ = Matrix.diagonal (v ∘ ⇑τ)) :
    σ = 1 := by
  ext i
  by_contra hne
  have hex : ∃ τ : Equiv.Perm ι, v (τ (σ i)) ≠ v (τ i) := by
    obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2)
    rw [Finset.mem_image] at hc₁ hc₂
    obtain ⟨a, _, rfl⟩ := hc₁
    obtain ⟨b, _, rfl⟩ := hc₂
    have hab : a ≠ b := fun h ↦ hc12 (congrArg v h)
    let τ₁ : Equiv.Perm ι := Equiv.swap (σ i) a
    let τ₂ : Equiv.Perm ι := Equiv.swap (τ₁ i) b
    have hτ₁a : τ₁ (σ i) = a := Equiv.swap_apply_left (σ i) a
    have hτ₁i_ne : τ₁ i ≠ a := by rw [← hτ₁a]; exact τ₁.injective.ne (Ne.symm hne)
    let τ : Equiv.Perm ι := τ₂ * τ₁
    refine ⟨τ, ?_⟩
    have h1 : τ (σ i) = a := by
      simp [τ, τ₂, hτ₁a, Equiv.swap_apply_of_ne_of_ne hτ₁i_ne.symm hab]
    have h2' : τ i = b := by
      simp [τ, τ₂, Equiv.swap_apply_left]
    rw [h1, h2']
    exact hc12
  obtain ⟨τ, hτ⟩ := hex
  have hstab := (mem_diagStabilizer_iff_conj_eq (v ∘ ⇑τ) σ).mpr (hfix τ)
  exact hτ (hstab i)

/-- If a diagonal spectrum has at least two distinct eigenvalues ($|\mathrm{im}(v)| \ge 2$), the
only $\sigma \in \Sigma_n$ fixing all diagonal matrices with the same eigenvalue multiplicity
partition as $v$ is the identity $\sigma = 1$. -/
theorem eq_one_of_forall_mem_isoSpectrum_conj [DecidableEq ι] {v : ι → ℂ}
    (h2 : 2 ≤ (Finset.univ.image v).card)
    {σ : Equiv.Perm ι}
    (hfix : ∀ w : ι → ℂ, eigenMultiplicityPartition w = eigenMultiplicityPartition v →
      Matrix.permMatrixHom (R := ℂ) σ * Matrix.diagonal w *
        (Matrix.permMatrixHom (R := ℂ) σ)⁻¹ = Matrix.diagonal w) :
    σ = 1 :=
  eq_one_of_forall_perm_conj h2 fun τ ↦
    hfix (v ∘ ⇑τ) (by simpa [Function.comp_def] using eigenMultiplicityPartition_perm_conj v τ⁻¹)

/-- Density-matrix restriction of `eq_one_of_forall_mem_isoSpectrum_conj`: even when restricted
strictly to diagonal density matrices sharing the eigenvalue multiplicity partition of $v$, only
$\sigma = 1$ stabilizes the entire iso-spectral stratum whenever $|\mathrm{im}(v)| \ge 2$. -/
theorem eq_one_of_forall_density_isoSpectrum_conj [DecidableEq ι] {v : ι → ℂ}
    (hv : (Matrix.diagonal v).IsDensityMatrix)
    (h2 : 2 ≤ (Finset.univ.image v).card)
    {σ : Equiv.Perm ι}
    (hfix : ∀ w : ι → ℂ, (Matrix.diagonal w).IsDensityMatrix →
      eigenMultiplicityPartition w = eigenMultiplicityPartition v →
      Matrix.permMatrixHom (R := ℂ) σ * Matrix.diagonal w *
        (Matrix.permMatrixHom (R := ℂ) σ)⁻¹ = Matrix.diagonal w) :
    σ = 1 :=
  eq_one_of_forall_perm_conj h2 fun τ ↦
    hfix (v ∘ ⇑τ) (isDensityMatrix_diagonal_perm_comp hv τ)
      (by simpa [Function.comp_def] using eigenMultiplicityPartition_perm_conj v τ⁻¹)

/-- Partition refinement $\mu \preceq \lambda$: the parts of $\mu$ can be grouped into multisets
whose sums are the parts of $\lambda$. -/
def PartitionRefines {n : ℕ} (μ lam : n.Partition) : Prop :=
  ∃ k : Multiset (Multiset ℕ), k.sum = μ.parts ∧ k.map Multiset.sum = lam.parts

/-- Definitional expansion of `Papers.arxiv_2102_00506.PartitionRefines`. -/
theorem partitionRefines_def {n : ℕ} (μ lam : n.Partition) :
    PartitionRefines μ lam =
      (∃ k : Multiset (Multiset ℕ), k.sum = μ.parts ∧ k.map Multiset.sum = lam.parts) := by rfl

private lemma finset_biUnion_val_eq_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (hdisj : (s : Set α).PairwiseDisjoint f) :
    (s.biUnion f).val = (s.val.map fun a ↦ (f a).val).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hdisj_s : (s : Set α).PairwiseDisjoint f :=
      hdisj.subset (Finset.subset_insert a s)
    have hdisj_as : _root_.Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hbs
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs)
        (fun h ↦ has (h ▸ hbs))
    rw [Finset.biUnion_insert, finset_union_val_eq_add hdisj_as,
      Finset.insert_val_of_notMem has, Multiset.map_cons, Multiset.sum_cons, ih hdisj_s]

/-- Necessity of partition refinement for diagonal stabilization: if $\sigma$ stabilizes
$\mathrm{diag}(v)$, then its cycle-length partition $\mu_\sigma$ refines the eigenvalue
multiplicity partition $\lambda$ of $v$. -/
theorem partitionRefines_of_mem_diagStabilizer [DecidableEq ι] {v : ι → ℂ} {σ : Equiv.Perm ι}
    (hσ : σ ∈ diagStabilizer v) :
    PartitionRefines σ.partition (eigenMultiplicityPartition v) := by
  classical
  let orbits : Finset (Finset ι) :=
    Finset.univ.image (subgroupOrbitFinset (Subgroup.zpowers σ))
  let vals : Finset ℂ := Finset.univ.image v
  have horb_const : ∀ O ∈ orbits, ∀ i ∈ O, ∀ j ∈ O, v i = v j := by
    intro O hO i hi j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
    rw [mem_subgroupOrbitFinset_zpowers_iff] at hi hj
    have hsame : σ.SameCycle i j := hi.symm.trans hj
    obtain ⟨m, rfl⟩ := hsame
    have hz : ∀ z : ℤ, ∀ x : ι, v ((σ ^ z) x) = v x := by
      intro z
      have hnat : ∀ n : ℕ, ∀ x : ι, v ((σ ^ n) x) = v x := fun n ↦ by
        induction n with
        | zero => intro x; rfl
        | succ n ihn => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ihn x]
      cases z with
      | ofNat n => exact hnat n
      | negSucc n =>
        intro x
        rw [zpow_negSucc]
        have hinv : v ((σ ^ (n + 1)) ((σ ^ (n + 1))⁻¹ x)) = v ((σ ^ (n + 1))⁻¹ x) := hnat (n + 1) _
        have hcancel : (σ ^ (n + 1)) ((σ ^ (n + 1))⁻¹ x) = x := by
          change (σ ^ (n + 1) * (σ ^ (n + 1))⁻¹) x = x
          simp
        rw [hcancel] at hinv
        exact hinv.symm
    exact (hz m i).symm
  let orbitsOfVal (c : ℂ) : Finset (Finset ι) :=
    orbits.filter fun O ↦ ∀ i ∈ O, v i = c
  refine ⟨vals.val.map fun c ↦ (orbitsOfVal c).val.map Finset.card, ?_, ?_⟩
  · have hpart : ∀ O ∈ orbits, ∃ c ∈ vals, O ∈ orbitsOfVal c := by
      intro O hO
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
      have hk_mem : k ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k :=
        (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)
      exact ⟨v k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩,
        Finset.mem_filter.mpr ⟨hO, fun i hi ↦ horb_const _ hO i hi k hk_mem⟩⟩
    have hdisj : (vals : Set ℂ).PairwiseDisjoint orbitsOfVal := by
      intro c₁ _ c₂ _ hne
      change _root_.Disjoint (orbitsOfVal c₁) (orbitsOfVal c₂)
      rw [Finset.disjoint_left]
      intro O h1 h2
      obtain ⟨hO, hv1⟩ := Finset.mem_filter.mp h1
      have hv2 := (Finset.mem_filter.mp h2).2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
      have hk_mem : k ∈ subgroupOrbitFinset (Subgroup.zpowers σ) k :=
        (mem_subgroupOrbitFinset_iff _ k k).mpr (MulAction.mem_orbit_self k)
      exact hne ((hv1 k hk_mem).symm.trans (hv2 k hk_mem))
    have hunion : vals.biUnion orbitsOfVal = orbits := by
      ext O
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨c, _, hc⟩; exact (Finset.mem_filter.mp hc).1
      · intro hO; obtain ⟨c, hc, hmem⟩ := hpart O hO; exact ⟨c, hc, hmem⟩
    have hval_sum : (vals.val.map fun c ↦ (orbitsOfVal c).val).sum = orbits.val := by
      have hbi := finset_biUnion_val_eq_sum vals orbitsOfVal hdisj
      rw [hunion] at hbi
      exact hbi.symm
    have hmap_sum :
        (vals.val.map fun c ↦ (orbitsOfVal c).val.map Finset.card).sum =
          orbits.val.map Finset.card := by
      have hcomm :
          (vals.val.map fun c ↦ (orbitsOfVal c).val.map Finset.card).sum =
            (vals.val.map fun c ↦ (orbitsOfVal c).val).sum.map Finset.card := by
        clear hval_sum hunion hdisj hpart
        induction vals.val using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hcomm, hval_sum]
    rw [hmap_sum]
    exact orbits_zpowers_map_card_eq_parts_partition σ
  · rw [Multiset.map_map]
    simp only [parts_eigenMultiplicityPartition]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    change ((orbitsOfVal c).val.map Finset.card).sum =
      (Finset.univ.filter fun i ↦ v i = c).card
    rw [← Finset.sum_eq_multiset_sum]
    have hdisjO : (orbitsOfVal c : Set (Finset ι)).PairwiseDisjoint id := by
      intro O₁ hO₁ O₂ hO₂ hne
      change _root_.Disjoint O₁ O₂
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO₁).1
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO₂).1
      rw [mem_subgroupOrbitFinset_iff] at hx₁ hx₂
      apply hne
      ext y
      simp only [mem_subgroupOrbitFinset_iff]
      rw [(MulAction.orbit_eq_iff.mpr hx₁).symm, (MulAction.orbit_eq_iff.mpr hx₂).symm]
    have hunionO : (orbitsOfVal c).biUnion id =
        Finset.univ.filter fun i ↦ v i = c := by
      ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        orbitsOfVal]
      constructor
      · rintro ⟨O, ⟨_, hO⟩, hiO⟩
        exact hO i hiO
      · intro hvi
        refine ⟨subgroupOrbitFinset (Subgroup.zpowers σ) i,
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩,
          (mem_subgroupOrbitFinset_iff _ i i).mpr (MulAction.mem_orbit_self i)⟩
        intro j hj
        have hi_mem : i ∈ subgroupOrbitFinset (Subgroup.zpowers σ) i :=
          (mem_subgroupOrbitFinset_iff _ i i).mpr (MulAction.mem_orbit_self i)
        exact (horb_const _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) j hj i
          hi_mem).trans hvi
    have hcard_bi := Finset.card_biUnion hdisjO
    simp only [id_eq] at hcard_bi
    rw [← hcard_bi, hunionO]

private lemma eigenMultiplicityPartition_fin3_half :
    (eigenMultiplicityPartition (![(1 / 2 : ℂ), 1 / 2, 0] : Fin 3 → ℂ)).parts = {2, 1} := by
  let v : Fin 3 → ℂ := ![(1 / 2 : ℂ), 1 / 2, 0]
  have himg : Finset.univ.image v = {1 / 2, 0} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false, Finset.mem_insert, Finset.mem_singleton, v]
    tauto
  have hc1 : (Finset.univ.filter fun i : Fin 3 ↦ v i = 1 / 2).card = 2 := by
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ v i = 1 / 2) = {0, 1} := by
      ext i; fin_cases i <;> simp [v]
    rw [hfilt]; decide
  have hc0 : (Finset.univ.filter fun i : Fin 3 ↦ v i = 0).card = 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ v i = 0) = {2} := by
      ext i; fin_cases i <;> simp [v]
    rw [hfilt]; decide
  rw [parts_eigenMultiplicityPartition, himg, Finset.insert_val_of_notMem (by simp),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton]
  change {(Finset.univ.filter fun i : Fin 3 ↦ v i = 1 / 2).card,
    (Finset.univ.filter fun i : Fin 3 ↦ v i = 0).card} = {2, 1}
  rw [hc1, hc0]

private lemma eigenMultiplicityPartition_fin6_third :
    (eigenMultiplicityPartition (![(1 / 3 : ℂ), 1 / 3, 1 / 3, 0, 0, 0] : Fin 6 → ℂ)).parts =
      {3, 3} := by
  let v : Fin 6 → ℂ := ![(1 / 3 : ℂ), 1 / 3, 1 / 3, 0, 0, 0]
  have himg : Finset.univ.image v = {1 / 3, 0} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff,
      or_false, Finset.mem_insert, Finset.mem_singleton, v]
    tauto
  have hc1 : (Finset.univ.filter fun i : Fin 6 ↦ v i = 1 / 3).card = 3 := by
    have hfilt : Finset.univ.filter (fun i : Fin 6 ↦ v i = 1 / 3) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [v]
    rw [hfilt]; decide
  have hc0 : (Finset.univ.filter fun i : Fin 6 ↦ v i = 0).card = 3 := by
    have hfilt : Finset.univ.filter (fun i : Fin 6 ↦ v i = 0) = {3, 4, 5} := by
      ext i; fin_cases i <;> simp [v]
    rw [hfilt]; decide
  rw [parts_eigenMultiplicityPartition, himg, Finset.insert_val_of_notMem (by simp),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton]
  change {(Finset.univ.filter fun i : Fin 6 ↦ v i = 1 / 3).card,
    (Finset.univ.filter fun i : Fin 6 ↦ v i = 0).card} = {3, 3}
  rw [hc1, hc0]

private lemma partition_swap_fin3 {a b : Fin 3} (hab : a ≠ b) :
    (Equiv.swap a b).partition.parts = {2, 1} := by
  have hsw : (Equiv.swap a b).IsSwap := ⟨a, b, hab, rfl⟩
  have hcyc : (Equiv.swap a b).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp hsw
  have hsupp : (Equiv.swap a b).support.card = 2 := by
    rw [Equiv.Perm.card_support_swap hab]
  rw [Equiv.Perm.parts_partition, hcyc, hsupp, Fintype.card_fin]
  decide

/-- Counterexample showing that partition refinement $\mu_\sigma \preceq \lambda$ is not
sufficient for $\sigma \in \mathrm{diagStabilizer}\,v$: on $n = 3$, the diagonal density matrix
$v = ![1/2, 1/2, 0]$ has eigenvalue multiplicity partition $(2, 1)$ and $\sigma = (1\;2)$ has
cycle partition $(2, 1)$ (refining $(2, 1)$), yet $\sigma \notin \mathrm{diagStabilizer}\,v$. -/
theorem exists_partitionRefines_not_mem_diagStabilizer :
    ∃ (v : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)),
      (Matrix.diagonal v).IsDensityMatrix ∧
      PartitionRefines σ.partition (eigenMultiplicityPartition v) ∧ σ ∉ diagStabilizer v := by
  let lam : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let v : Fin 3 → ℂ := fun i ↦ (lam i : ℂ)
  have hv_eq : v = ![(1 / 2 : ℂ), 1 / 2, 0] := by
    ext i; fin_cases i <;> simp [v, lam]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨v, σ, ?_, ?_, ?_⟩
  · exact isDensityMatrix_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num [lam])
      (by simp [Fin.sum_univ_three, lam]; norm_num)
  · rw [hv_eq]
    refine ⟨{{2}, {1}}, ?_, ?_⟩
    · rw [Multiset.sum_pair, Multiset.singleton_add]
      exact (partition_swap_fin3 (a := (1 : Fin 3)) (b := 2) (by decide)).symm
    · rw [eigenMultiplicityPartition_fin3_half]
      simp
  · intro h
    have h1 := h 1
    simp [v, lam, σ] at h1

/-- Counterexample showing that the set of permutations $\sigma \in \Sigma_3$ whose cycle
partition $\mu_\sigma$ refines $\lambda = (2, 1)$ (the eigenvalue multiplicity partition of
$v = ![1/2, 1/2, 0]$) is not closed under multiplication and hence is not a subgroup of
$\Sigma_3$. -/
theorem not_subgroup_partitionRefines :
    ∃ (v : Fin 3 → ℂ) (σ₁ σ₂ : Equiv.Perm (Fin 3)),
      (Matrix.diagonal v).IsDensityMatrix ∧
      PartitionRefines σ₁.partition (eigenMultiplicityPartition v) ∧
      PartitionRefines σ₂.partition (eigenMultiplicityPartition v) ∧
      ¬ PartitionRefines (σ₁ * σ₂).partition (eigenMultiplicityPartition v) := by
  let lam : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let v : Fin 3 → ℂ := fun i ↦ (lam i : ℂ)
  have hv_eq : v = ![(1 / 2 : ℂ), 1 / 2, 0] := by
    ext i; fin_cases i <;> simp [v, lam]
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨v, σ₁, σ₂, ?_, ?_, ?_, ?_⟩
  · exact isDensityMatrix_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num [lam])
      (by simp [Fin.sum_univ_three, lam]; norm_num)
  · rw [hv_eq]
    refine ⟨{{2}, {1}}, ?_, ?_⟩
    · rw [Multiset.sum_pair, Multiset.singleton_add]
      exact (partition_swap_fin3 (a := (0 : Fin 3)) (b := 1) (by decide)).symm
    · rw [eigenMultiplicityPartition_fin3_half]
      simp
  · rw [hv_eq]
    refine ⟨{{2}, {1}}, ?_, ?_⟩
    · rw [Multiset.sum_pair, Multiset.singleton_add]
      exact (partition_swap_fin3 (a := (1 : Fin 3)) (b := 2) (by decide)).symm
    · rw [eigenMultiplicityPartition_fin3_half]
      simp
  · rw [hv_eq]
    rintro ⟨k, hksum, hkmap⟩
    have h3 : (σ₁ * σ₂).IsThreeCycle := by
      simpa [σ₁, σ₂, Equiv.swap_comm (0 : Fin 3) 1] using
        Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := (1 : Fin 3)) (b := 0) (c := 2)
          (by decide) (by decide) (by decide)
    have hparts3 : (σ₁ * σ₂).partition.parts = {3} := by
      rw [Equiv.Perm.parts_partition, h3.cycleType, h3.card_support, Fintype.card_fin]
      decide
    have hcard_k : k.card = 2 := by
      have hc := congrArg Multiset.card hkmap
      rw [Multiset.card_map, eigenMultiplicityPartition_fin3_half] at hc
      simpa using hc
    have hge1 : ∀ g ∈ k, 1 ≤ g.card := by
      intro g hg
      by_contra hlt
      have hg0 : g = 0 := Multiset.card_eq_zero.mp (by omega)
      have hmem : Multiset.sum g ∈ k.map Multiset.sum := Multiset.mem_map_of_mem _ hg
      rw [hkmap, eigenMultiplicityPartition_fin3_half, hg0, Multiset.sum_zero] at hmem
      simp at hmem
    have hle : k.card ≤ (k.map Multiset.card).sum := by
      have hgen : ∀ m : Multiset (Multiset ℕ), (∀ g ∈ m, 1 ≤ g.card) →
          m.card ≤ (m.map Multiset.card).sum := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          have ha := hs a (Multiset.mem_cons_self a s)
          have ihs := ih fun g hg ↦ hs g (Multiset.mem_cons_of_mem hg)
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          omega
      exact hgen k hge1
    have hsum_card : (k.map Multiset.card).sum = 1 := by
      have hsc : ∀ m : Multiset (Multiset ℕ), (m.map Multiset.card).sum = m.sum.card := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hsc, hksum, hparts3]
      simp
    omega

/-- Counterexample showing that even for sorted partitions of $n = 6$, $\sigma = (0\;1)(3\;4)$
stabilizes the diagonal density matrix $v = ![1/3, 1/3, 1/3, 0, 0, 0]$ (sorted $\lambda = [3, 3]$,
sorted $\mu_\sigma = [2, 2, 1, 1]$), yet no contiguous block split of $[2, 2, 1, 1]$ sums to
$[3, 3]$. -/
theorem exists_diagStabilizer_not_contiguous_subpartition :
    ∃ (v : Fin 6 → ℂ) (σ : Equiv.Perm (Fin 6)),
      (Matrix.diagonal v).IsDensityMatrix ∧
      (eigenMultiplicityPartition v).parts = {3, 3} ∧
      σ ∈ diagStabilizer v ∧
      ∀ l : List ℕ, (l : Multiset ℕ) = σ.partition.parts → l.SortedGE →
        ¬ ∃ k : ℕ, k ≤ l.length ∧ (l.take k).sum = 3 ∧ (l.drop k).sum = 3 := by
  let lam : Fin 6 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0, 0, 0]
  let v : Fin 6 → ℂ := fun i ↦ (lam i : ℂ)
  have hv_eq : v = ![(1 / 3 : ℂ), 1 / 3, 1 / 3, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [v, lam]
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 3 4
  refine ⟨v, σ, ?_, ?_, ?_, ?_⟩
  · exact isDensityMatrix_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num [lam])
      (by simp [Fin.sum_univ_succ, lam]; norm_num)
  · rw [hv_eq]
    exact eigenMultiplicityPartition_fin6_third
  · intro i
    fin_cases i <;> simp [v, lam, σ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  · intro l hperm hsorted ⟨k, hk_le, htake, _⟩
    have hparts : σ.partition.parts = ({2, 2, 1, 1} : Multiset ℕ) := by
      have hd : Equiv.Perm.Disjoint (Equiv.swap (0 : Fin 6) 1) (Equiv.swap 3 4) := by
        rw [Equiv.Perm.disjoint_iff_eq_or_eq]
        intro x; fin_cases x <;> decide
      have hcyc : σ.cycleType = {2, 2} := by
        rw [show σ = Equiv.swap 0 1 * Equiv.swap 3 4 from rfl, hd.cycleType_mul,
          Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩,
          Equiv.Perm.isSwap_iff_cycleType.mp ⟨3, 4, by decide, rfl⟩]
        rfl
      have hsupp : σ.support.card = 4 := by
        rw [← Equiv.Perm.sum_cycleType, hcyc]
        decide
      rw [Equiv.Perm.parts_partition, hcyc, hsupp]
      decide
    have hl_perm : l.Perm [2, 2, 1, 1] := by
      rw [← Multiset.coe_eq_coe]
      exact hperm.trans hparts
    have hl_eq : l = [2, 2, 1, 1] := hl_perm.eq_of_sortedGE hsorted (by decide)
    subst hl_eq
    simp only [List.length_cons, List.length_nil] at hk_le
    interval_cases k <;> simp at htake

end DegenerateAndStabilizer

end Papers.arxiv_2102_00506
