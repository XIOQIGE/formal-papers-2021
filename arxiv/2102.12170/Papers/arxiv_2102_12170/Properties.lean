module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2102_12170.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Super-Recurrent Operators: Algebraic, Topological, and Iterative Properties

This module formalizes Section 3 of Amouch and Benchiheb (`arXiv:2102.12170v1`), covering commutant
and polynomial invariance of super-recurrent vectors, dense range, preservation under
quasi-similarity and similarity, sequential and zero-neighborhood characterizations, direct-sum
factor inheritance, Baire-category density of super-recurrent vectors on Banach spaces, rank-one
and $\ell^2$ basis counterexamples, nonzero scalar invariance, and positive integer powers.

## Main declarations & source correspondence

Corresponds to `main.tex` (`arXiv:2102.12170v1`), Section 3:
- Proposition 3.1 (L311–324): `Commute.isSuperRecurrentVector_apply`,
  `Commute.mapsTo_superRecurrentVectors_sdiff_zero`,
  `Commute.mapsTo_superRecurrentVectors_of_injective` (commutant invariance).
- Theorem 3.2 (L330–340): `aeval_mem_superRecurrentVectors`,
  `exists_invariant_submodule_superRecurrentVectors` (polynomial invariance & invariant subspaces).
- Remark 3.3 (L342–344): `IsSuperRecurrent.denseRange` (dense range).
- Proposition 3.4 (L351–365) & Remark 3.5 (L368–371): `IsQuasiSimilar.isSuperRecurrent`,
  `IsSimilar.isSuperRecurrent_iff` (quasi-similarity & similarity invariance).
- Theorem 3.6 (L390–424): `isSuperRecurrent_iff_tendsto_seq`,
  `isSuperRecurrent_iff_nhds_zero`, `isSuperRecurrent_tfae` (three-way characterization).
- Proposition 3.7 (L429–441): `isSuperRecurrent_prodMap_left`,
  `isSuperRecurrent_prodMap_right` (direct-sum factor inheritance).
- Theorem 3.8 (L460–519): `IsSuperRecurrent.exists_gt`,
  `isSuperRecurrent_iff_dense_superRecurrentVectors` (Baire-category density on Banach spaces).
- Example 3.9 (L524–532): `rankOneCLM`, `isSuperRecurrentVector_rankOneCLM`,
  `not_isSuperRecurrent_rankOneCLM`, `lpSingleBasisCLM`, `isSuperRecurrentVector_lpSingleBasisCLM`,
  `not_isSuperRecurrent_lpSingleBasisCLM` (rank-one and $\ell^2$ basis counterexamples).
- Remark 3.10 (L534–538): `superRecurrentVectors_smul`, `isSuperRecurrent_smul_iff` (nonzero
  scalars).
- Theorem 3.11 (L543–573): `superRecurrentVectors_pow`, `isSuperRecurrent_pow_iff` ($T^p$).
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2102_12170

section CommutantAndAlgebraicStructure

/-- **Proposition 3.1**: if $S$ commutes with $T$, $x$ is a super-recurrent vector for
$T$, and $Sx \ne 0$, then $Sx$ is a super-recurrent vector for $T$. -/
theorem Commute.isSuperRecurrentVector_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T S : X →L[ℂ] X} (hcomm : Commute T S) {x : X}
    (hx : IsSuperRecurrentVector T x) (hSx : S x ≠ 0) :
    IsSuperRecurrentVector T (S x) := by
  obtain ⟨_, k, c, hmono, hk1, hlim⟩ := isSuperRecurrentVector_iff.mp hx
  refine isSuperRecurrentVector_iff.mpr ⟨hSx, k, c, hmono, hk1, ?_⟩
  have heq : (fun n : ℕ ↦ c n • (T ^ k n) (S x)) = fun n : ℕ ↦ S (c n • (T ^ k n) x) := by
    ext n
    have hpow : (T ^ k n) (S x) = S ((T ^ k n) x) :=
      DFunLike.congr_fun (hcomm.pow_left (k n)) x
    rw [hpow, S.map_smul]
  rw [heq]; exact (S.continuous.tendsto x).comp hlim

/-- If $S$ commutes with $T$, then $S$ maps $\mathrm{SRec}(T) \setminus \ker S$ into
$\mathrm{SRec}(T)$ (Proposition 3.1). -/
theorem Commute.mapsTo_superRecurrentVectors_sdiff_zero {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T S : X →L[ℂ] X} (hcomm : Commute T S) :
    Set.MapsTo S (superRecurrentVectors T \ {x : X | S x = 0}) (superRecurrentVectors T) :=
  fun _ hx ↦ Commute.isSuperRecurrentVector_apply hcomm hx.1 hx.2

/-- If $S$ is injective and commutes with $T$, then $\mathrm{SRec}(T)$ is invariant under $S$
(Proposition 3.1). -/
theorem Commute.mapsTo_superRecurrentVectors_of_injective {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T S : X →L[ℂ] X} (hcomm : Commute T S) (hinj : Function.Injective S) :
    Set.MapsTo S (superRecurrentVectors T) (superRecurrentVectors T) := fun _ hx ↦
  Commute.isSuperRecurrentVector_apply hcomm hx
    fun h ↦ hx.ne_zero (hinj (h.trans (map_zero S).symm))

private lemma commute_aeval_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X] (T : X →L[ℂ] X) (p : Polynomial ℂ) :
    Commute T (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add]; exact ihp.add_right ihq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact Commute.mul_right (Algebra.commutes a T).symm ((Commute.refl T).pow_right n)

/-- **Section 3 Theorem (part 1)**: if $x \in \mathrm{SRec}(T)$ and $p \in \mathbb{C}[z]$ satisfies
$p(T)x \ne 0$, then $p(T)x \in \mathrm{SRec}(T)$. -/
theorem aeval_mem_superRecurrentVectors {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
    {T : X →L[ℂ] X} {x : X} (hx : IsSuperRecurrentVector T x)
    (p : Polynomial ℂ) (hp : Polynomial.aeval T p x ≠ 0) :
    Polynomial.aeval T p x ∈ superRecurrentVectors T :=
  Commute.isSuperRecurrentVector_apply (commute_aeval_clm T p) hx hp

/-- **Section 3 Theorem (part 2)**: if $T$ admits a super-recurrent vector, then $T$ admits a
nonzero $T$-invariant subspace $M$ every nonzero element of which is a super-recurrent vector. -/
theorem exists_invariant_submodule_superRecurrentVectors {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
    {T : X →L[ℂ] X} (hex : ∃ x : X, IsSuperRecurrentVector T x) :
    ∃ M : Submodule ℂ X, M ≠ ⊥ ∧ (∀ y ∈ M, T y ∈ M) ∧
      (∀ y ∈ M, y ≠ 0 → IsSuperRecurrentVector T y) := by
  obtain ⟨x, hx⟩ := hex
  let evalX : Polynomial ℂ →ₗ[ℂ] X :=
    { toFun := fun p ↦ Polynomial.aeval T p x
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  refine ⟨LinearMap.range evalX, ?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]; exact ⟨x, ⟨1, by simp [evalX]⟩, hx.ne_zero⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨Polynomial.X * p, by simp [evalX, map_mul, mul_apply_eq_comp]⟩
  · rintro _ ⟨p, rfl⟩ hy; exact aeval_mem_superRecurrentVectors hx p hy

end CommutantAndAlgebraicStructure

section DenseRangeAndSimilarity

/-- **Remark 3.3**: every super-recurrent operator has dense range. -/
theorem IsSuperRecurrent.denseRange {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) :
    DenseRange T := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨n, hn, c, _, ⟨x, _, rfl⟩, hyU⟩ := hT U hU hUne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨c • (T ^ (m + 1)) x, hyU, c • (T ^ m) x, ?_⟩
  rw [pow_succ', mul_apply_eq_comp, T.map_smul]

private lemma semiconj_pow_apply {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y}
    {φ : X →L[ℂ] Y} (hφ : S.comp φ = φ.comp T) (n : ℕ) (x : X) :
    (S ^ n) (φ x) = φ ((T ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    exact DFunLike.congr_fun hφ ((T ^ n) x)

/-- **Section 3 Proposition**: super-recurrence is preserved under quasi-similarity. -/
theorem IsQuasiSimilar.isSuperRecurrent {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (hqs : IsQuasiSimilar T S) (hT : IsSuperRecurrent T) :
    IsSuperRecurrent S := by
  obtain ⟨φ, hφ_dense, hφ_comm⟩ := isQuasiSimilar_iff.mp hqs
  intro U hU hUne
  obtain ⟨_, hyU, x₀, rfl⟩ := hφ_dense.inter_open_nonempty U hU hUne
  obtain ⟨n, hn, c, _, ⟨x, hx_mem, rfl⟩, hTx_mem⟩ :=
    hT (φ ⁻¹' U) (hU.preimage φ.continuous) ⟨x₀, hyU⟩
  refine ⟨n, hn, c, c • (S ^ n) (φ x), ⟨φ x, hx_mem, rfl⟩, ?_⟩
  rw [semiconj_pow_apply hφ_comm n x, ← φ.map_smul]; exact hTx_mem

/-- **Section 3 Remark**: similar operators are simultaneously super-recurrent. -/
theorem IsSimilar.isSuperRecurrent_iff {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (hsim : IsSimilar T S) :
    IsSuperRecurrent T ↔ IsSuperRecurrent S := by
  refine ⟨hsim.isQuasiSimilar.isSuperRecurrent, ?_⟩
  obtain ⟨φ, hφ⟩ := isSimilar_iff.mp hsim
  have hsymm : IsSimilar S T := by
    refine isSimilar_iff.mpr ⟨φ.symm, ?_⟩
    ext y
    have h1 := DFunLike.congr_fun hφ (φ.symm y)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h1 ⊢
    exact (φ.symm_apply_eq.mpr h1).symm
  exact hsymm.isQuasiSimilar.isSuperRecurrent

end DenseRangeAndSimilarity

section EquivalencesAndDirectSums

/-- **Theorem 3.6 `(1) ↔ (2)`**: sequential characterization of super-recurrence with
nonzero scalars. -/
theorem isSuperRecurrent_iff_tendsto_seq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsSuperRecurrent T ↔
      ∀ x : X, ∃ (k : ℕ → ℕ) (y : ℕ → X) (c : ℕ → ℂ),
        (∀ n : ℕ, 1 ≤ k n) ∧ (∀ n : ℕ, c n ≠ 0) ∧
          Tendsto y atTop (nhds x) ∧
          Tendsto (fun n : ℕ ↦ c n • (T ^ k n) (y n)) atTop (nhds x) := by
  constructor
  · intro hT x
    have hstep : ∀ n : ℕ, ∃ (kn : ℕ) (yn : X) (cn : ℂ),
        1 ≤ kn ∧ cn ≠ 0 ∧ dist yn x < 1 / ((n : ℝ) + 1) ∧
          dist (cn • (T ^ kn) yn) x < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨kn, hkn1, c', _, ⟨yn, hyn_ball, rfl⟩, hc'yn_ball⟩ :=
        hT (Metric.ball x (1 / ((n : ℝ) + 1))) Metric.isOpen_ball
          ⟨x, Metric.mem_ball_self (by positivity)⟩
      rw [Metric.mem_ball] at hyn_ball hc'yn_ball
      by_cases hc'0 : c' = 0
      · subst hc'0
        simp only [zero_smul, dist_zero_left] at hc'yn_ball
        let δ : ℝ := 1 / ((n : ℝ) + 1) - ‖x‖
        have hδ_pos : 0 < δ := sub_pos.mpr hc'yn_ball
        let cn : ℂ := ((δ / (2 * (‖(T ^ kn) yn‖ + 1)) : ℝ) : ℂ)
        refine ⟨kn, yn, cn, hkn1, Complex.ofReal_ne_zero.mpr (by positivity), hyn_ball, ?_⟩
        rw [dist_eq_norm]
        have hcn_norm : ‖cn • (T ^ kn) yn‖ < δ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_eq_mul_div]
          have hle : δ * ‖(T ^ kn) yn‖ / (2 * (‖(T ^ kn) yn‖ + 1)) ≤ δ / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg ((T ^ kn) yn)]
          linarith
        linarith [norm_sub_le (cn • (T ^ kn) yn) x, sub_add_cancel (1 / ((n : ℝ) + 1)) ‖x‖]
      · exact ⟨kn, yn, c', hkn1, hc'0, hyn_ball, hc'yn_ball⟩
    choose k y c hk1 hc_ne hy_dist hcy_dist using hstep
    have hlim0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ⟨k, y, c, hk1, hc_ne,
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hy_dist n).le) hlim0),
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hcy_dist n).le) hlim0)⟩
  · intro hseq U hU ⟨x, hxU⟩
    obtain ⟨k, y, c, hk1, _, hy_lim, hcy_lim⟩ := hseq x
    obtain ⟨n, hynU, hcynU⟩ :=
      ((hy_lim.eventually (hU.mem_nhds hxU)).and (hcy_lim.eventually (hU.mem_nhds hxU))).exists
    exact ⟨k n, hk1 n, c n, c n • (T ^ k n) (y n), ⟨y n, hynU, rfl⟩, hcynU⟩

/-- **Theorem 3.6 `(1) ↔ (3)`**: characterization of super-recurrence via neighborhoods of
zero. -/
theorem isSuperRecurrent_iff_nhds_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsSuperRecurrent T ↔
      ∀ (x : X) (W : Set X), W ∈ nhds (0 : X) →
        ∃ (z : X) (c : ℂ) (n : ℕ), 1 ≤ n ∧ c • (T ^ n) z - x ∈ W ∧ z - x ∈ W := by
  constructor
  · intro hT x W hW
    obtain ⟨k, y, c, hk1, _, hy_lim, hcy_lim⟩ := (isSuperRecurrent_iff_tendsto_seq T).mp hT x
    obtain ⟨n, hcyW, hyW⟩ :=
      (((sub_self x ▸ hcy_lim.sub tendsto_const_nhds :
          Tendsto (fun m : ℕ ↦ c m • (T ^ k m) (y m) - x) atTop (nhds 0)).eventually hW).and
        ((sub_self x ▸ hy_lim.sub tendsto_const_nhds :
          Tendsto (fun m : ℕ ↦ y m - x) atTop (nhds 0)).eventually hW)).exists
    exact ⟨y n, c n, k n, hk1 n, hcyW, hyW⟩
  · intro hW U hU ⟨x, hxU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨z, c, n, hn1, hcz, hz⟩ := hW x (Metric.ball (0 : X) r) (Metric.ball_mem_nhds 0 hr)
    rw [Metric.mem_ball, dist_zero_right] at hcz hz
    refine ⟨n, hn1, c, c • (T ^ n) z, ⟨z, hball ?_, rfl⟩, hball ?_⟩ <;>
      rwa [Metric.mem_ball, dist_eq_norm]

/-- **Theorem 3.6**: three-way `TFAE` equivalence characterizing super-recurrent
operators. -/
theorem isSuperRecurrent_tfae {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    List.TFAE
      [ IsSuperRecurrent T,
        ∀ x : X, ∃ (k : ℕ → ℕ) (y : ℕ → X) (c : ℕ → ℂ),
          (∀ n : ℕ, 1 ≤ k n) ∧ (∀ n : ℕ, c n ≠ 0) ∧
            Tendsto y atTop (nhds x) ∧ Tendsto (fun n : ℕ ↦ c n • (T ^ k n) (y n)) atTop (nhds x),
        ∀ (x : X) (W : Set X), W ∈ nhds (0 : X) →
          ∃ (z : X) (c : ℂ) (n : ℕ), 1 ≤ n ∧ c • (T ^ n) z - x ∈ W ∧ z - x ∈ W ] := by
  tfae_have 1 ↔ 2 := isSuperRecurrent_iff_tendsto_seq T
  tfae_have 1 ↔ 3 := isSuperRecurrent_iff_nhds_zero T
  tfae_finish

private lemma prodMap_pow_apply {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] (T : X →L[ℂ] X) (S : Y →L[ℂ] Y)
    (n : ℕ) (p : X × Y) :
    ((T.prodMap S) ^ n) p = ((T ^ n) p.1, (S ^ n) p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', pow_succ',
      mul_apply_eq_comp, mul_apply_eq_comp]; simp

/-- **Proposition 3.7 (left factor)**: if $T \oplus S$ is super-recurrent on $X \times Y$,
then $T$ is super-recurrent on $X$. -/
theorem isSuperRecurrent_prodMap_left {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (hTS : IsSuperRecurrent (T.prodMap S)) :
    IsSuperRecurrent T := by
  intro U₁ hU₁ ⟨x₀, hx₀U₁⟩
  obtain ⟨n, hn, c, _, ⟨p, hp_mem, rfl⟩, hTp_mem⟩ :=
    hTS (U₁ ×ˢ (Set.univ : Set Y)) (hU₁.prod isOpen_univ) ⟨(x₀, 0), hx₀U₁, trivial⟩
  dsimp only at hTp_mem; rw [prodMap_pow_apply] at hTp_mem
  exact ⟨n, hn, c, c • (T ^ n) p.1, ⟨p.1, hp_mem.1, rfl⟩, hTp_mem.1⟩

/-- **Proposition 3.7 (right factor)**: if $T \oplus S$ is super-recurrent on $X \times Y$,
then $S$ is super-recurrent on $Y$. -/
theorem isSuperRecurrent_prodMap_right {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (hTS : IsSuperRecurrent (T.prodMap S)) :
    IsSuperRecurrent S := by
  intro U₂ hU₂ ⟨y₀, hy₀U₂⟩
  obtain ⟨n, hn, c, _, ⟨p, hp_mem, rfl⟩, hTp_mem⟩ :=
    hTS ((Set.univ : Set X) ×ˢ U₂) (isOpen_univ.prod hU₂) ⟨(0, y₀), trivial, hy₀U₂⟩
  dsimp only at hTp_mem; rw [prodMap_pow_apply] at hTp_mem
  exact ⟨n, hn, c, c • (S ^ n) p.2, ⟨p.2, hp_mem.2, rfl⟩, hTp_mem.2⟩

end EquivalencesAndDirectSums

section DensityOfSuperRecurrentVectors

/-- If $T$ is super-recurrent, then for every nonempty open set $U$ and every $K \in \mathbb{N}$
there exists an exponent $k > K$ ($k \ge 1$) and $\lambda \in \mathbb{C}$ such that
$\lambda T^k(U) \cap U \ne \emptyset$. -/
theorem IsSuperRecurrent.exists_gt {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousConstSMul ℂ X] {T : X →L[ℂ] X} (hT : IsSuperRecurrent T)
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ 1 ≤ k ∧ ∃ c : ℂ, ((fun x : X ↦ c • (T ^ k) x) '' U ∩ U).Nonempty := by
  have hind : ∀ m : ℕ, ∃ (V : Set X) (k : ℕ) (c : ℂ),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ m + 1 ≤ k ∧ ∀ x ∈ V, c • (T ^ k) x ∈ U := by
    intro m
    induction m with
    | zero =>
      obtain ⟨k, hk1, c, _, ⟨x, hxU, rfl⟩, hcxU⟩ := hT U hU hUne
      refine ⟨U ∩ ((fun z : X ↦ c • (T ^ k) z) ⁻¹' U), k, c,
        hU.inter (hU.preimage ((T ^ k).continuous.const_smul c)),
        ⟨x, hxU, hcxU⟩, Set.inter_subset_left, hk1, fun _ hz ↦ hz.2⟩
    | succ m ih =>
      obtain ⟨V, k, c, hV, hVne, hVU, hmk, hV_map⟩ := ih
      obtain ⟨d, hd1, a, _, ⟨z, hzV, rfl⟩, hazV⟩ := hT V hV hVne
      refine ⟨V ∩ ((fun w : X ↦ a • (T ^ d) w) ⁻¹' V), k + d, c * a,
        hV.inter (hV.preimage ((T ^ d).continuous.const_smul a)),
        ⟨z, hzV, hazV⟩, Set.inter_subset_left.trans hVU, by omega, fun w hw ↦ ?_⟩
      have heq : (c * a) • (T ^ (k + d)) w = c • (T ^ k) (a • (T ^ d) w) := by
        rw [pow_add, mul_apply_eq_comp, (T ^ k).map_smul, smul_smul]
      rw [heq]; exact hV_map (a • (T ^ d) w) hw.2
  obtain ⟨V, k, c, _, ⟨x, hxV⟩, hVU, hKk, hV_map⟩ := hind K
  exact ⟨k, by omega, by omega, c, c • (T ^ k) x, ⟨x, hVU hxV, rfl⟩, hV_map x hxV⟩

private lemma exists_closedBall_avoiding_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (x₀ : X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (x_init : X) (ε_init : ℝ),
      0 < ε_init ∧ Metric.closedBall x_init ε_init ⊆ Metric.ball x₀ r₀ ∧
        (0 : X) ∉ Metric.closedBall x_init ε_init := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    obtain ⟨w, hw0⟩ := exists_ne (0 : X)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let x_init : X := ((r₀ / (2 * ‖w‖) : ℝ) : ℂ) • w
    have hx_norm : ‖x_init‖ = r₀ / 2 := by
      dsimp [x_init]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
    refine ⟨x_init, r₀ / 4, by positivity, fun z hz ↦ ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [Metric.mem_ball, dist_zero_right]
      linarith [show ‖z‖ ≤ ‖z - x_init‖ + ‖x_init‖ by simpa using norm_add_le (z - x_init) x_init]
    · rw [Metric.mem_closedBall, dist_zero_left, hx_norm]; linarith
  · have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    refine ⟨x₀, min (r₀ / 2) (‖x₀‖ / 2), lt_min (by positivity) (by positivity),
      fun z hz ↦ Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))),
      fun h0 ↦ by simp only [Metric.mem_closedBall, dist_zero_left, le_min_iff] at h0; linarith⟩

/-- **Theorem 3.8**: on a nontrivial complex Banach space, $T$ is super-recurrent if and
only if the set $\mathrm{SRec}(T)$ of super-recurrent vectors is dense in $X$. -/
theorem isSuperRecurrent_iff_dense_superRecurrentVectors {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    IsSuperRecurrent T ↔ Dense (superRecurrentVectors T) := by
  constructor
  · intro hT
    rw [Metric.dense_iff]
    intro x₀ r₀ hr₀
    obtain ⟨x_init, ε_init, hε_init, hball_init, h0_notin⟩ :=
      exists_closedBall_avoiding_zero x₀ hr₀
    let SType := {p : X × ℝ × ℕ × ℂ // 0 < p.2.1}
    let StepProp (s s' : SType) : Prop :=
      s'.1.2.1 < 1 / (2 : ℝ) ^ (s.1.2.2.1 + 2) ∧
      s.1.2.2.1 < s'.1.2.2.1 ∧ 1 ≤ s'.1.2.2.1 ∧
      Metric.closedBall s'.1.1 s'.1.2.1 ⊆ Metric.closedBall s.1.1 s.1.2.1 ∧
      ∀ z ∈ Metric.closedBall s'.1.1 s'.1.2.1,
        s'.1.2.2.2 • (T ^ s'.1.2.2.1) z ∈ Metric.closedBall s.1.1 s.1.2.1
    have hstep : ∀ s : SType, ∃ s' : SType, StepProp s s' := by
      rintro ⟨⟨xc, εc, prevK, _⟩, hεc⟩
      dsimp only at hεc
      obtain ⟨k_next, hK_lt, hk1, c_next, _, ⟨z_next, hz_ball, rfl⟩, hcz_ball⟩ :=
        hT.exists_gt Metric.isOpen_ball (Metric.nonempty_ball.mpr hεc) prevK
      let V : Set X := Metric.ball xc εc ∩
        ((fun z : X ↦ c_next • (T ^ k_next) z) ⁻¹' Metric.ball xc εc)
      have hV_open : IsOpen V :=
        Metric.isOpen_ball.inter
          (Metric.isOpen_ball.preimage ((T ^ k_next).continuous.const_smul c_next))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open z_next ⟨hz_ball, hcz_ball⟩
      let ε_next : ℝ := min (δ / 2) (1 / (2 : ℝ) ^ (prevK + 3))
      have hε_next_lt : ε_next < 1 / (2 : ℝ) ^ (prevK + 2) :=
        lt_of_le_of_lt (min_le_right _ _)
          (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega)))
      have hcb_sub_V : Metric.closedBall z_next ε_next ⊆ V := fun z hz ↦ hδ_sub <|
        lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      exact ⟨⟨(z_next, ε_next, k_next, c_next), lt_min (by positivity) (by positivity)⟩,
        hε_next_lt, hK_lt, hk1,
        fun z hz ↦ Metric.ball_subset_closedBall (hcb_sub_V hz).1,
        fun z hz ↦ Metric.ball_subset_closedBall (hcb_sub_V hz).2⟩
    let seq : ℕ → SType :=
      Nat.rec ⟨(x_init, min ε_init (1 / 4), 0, 1), lt_min hε_init (by norm_num)⟩
        fun _ prev ↦ Classical.choose (hstep prev)
    have hseq : ∀ n : ℕ, StepProp (seq n) (seq (n + 1)) :=
      fun n ↦ Classical.choose_spec (hstep (seq n))
    let x : ℕ → X := fun n ↦ (seq n).1.1
    let ε : ℕ → ℝ := fun n ↦ (seq n).1.2.1
    let k : ℕ → ℕ := fun n ↦ (seq (n + 1)).1.2.2.1
    let c : ℕ → ℂ := fun n ↦ (seq (n + 1)).1.2.2.2
    have hk_ge : ∀ n : ℕ, n ≤ (seq n).1.2.2.1 := by
      intro n; induction n with
      | zero => simp [seq]
      | succ n ih => have := (hseq n).2.1; omega
    have hε_bound : ∀ n : ℕ, ε n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n; rcases n with _ | n
      · exact le_trans (min_le_right _ _) (by norm_num)
      · calc ε (n + 1) ≤ 1 / (2 : ℝ) ^ ((seq n).1.2.2.1 + 2) := (hseq n).1.le
          _ = (1 / (2 : ℝ)) ^ ((seq n).1.2.2.1 + 2) := (one_div_pow (2 : ℝ) _).symm
          _ ≤ (1 / 2 : ℝ) ^ (n + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hk_ge n; omega)
    have hnest : ∀ {m n : ℕ}, m ≤ n →
        Metric.closedBall (x n) (ε n) ⊆ Metric.closedBall (x m) (ε m) := by
      intro m n hmn; induction hmn with
      | refl => exact Subset.rfl
      | @step j _ ih => exact (hseq j).2.2.2.1.trans ih
    have hCauchy : CauchySeq x := by
      refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ ?_
      have hx_mem : dist (x n) (x (n + 1)) ≤ ε n := by
        rw [dist_comm, ← Metric.mem_closedBall]
        exact hnest (Nat.le_succ n) (Metric.mem_closedBall_self (seq (n + 1)).2.le)
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 * (1 / 2 : ℝ) ^ n := by
        rw [one_mul, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      exact le_trans hx_mem (le_trans (hε_bound n) hpow)
    obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hy_in_ball : ∀ m : ℕ, y ∈ Metric.closedBall (x m) (ε m) := fun m ↦
      Metric.isClosed_closedBall.mem_of_tendsto hy_lim <|
        (eventually_ge_atTop m).mono fun n hmn ↦
          hnest hmn (Metric.mem_closedBall_self (seq n).2.le)
    have hy_init : y ∈ Metric.closedBall x_init ε_init :=
      Metric.mem_closedBall.mpr
        (le_trans (Metric.mem_closedBall.mp (hy_in_ball 0)) (min_le_left _ _))
    have hy_sr : y ∈ superRecurrentVectors T := by
      refine ⟨fun h ↦ h0_notin (h ▸ hy_init), k, c,
        strictMono_nat_of_lt_succ fun n ↦ (hseq (n + 1)).2.1, fun n ↦ (hseq n).2.2.1,
        tendsto_iff_dist_tendsto_zero.mpr <|
          squeeze_zero (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))⟩
      calc dist (c n • (T ^ k n) y) y
          ≤ dist (c n • (T ^ k n) y) (x n) + dist (x n) y := dist_triangle _ _ _
        _ ≤ ε n + ε n := add_le_add
            (Metric.mem_closedBall.mp ((hseq n).2.2.2.2 y (hy_in_ball (n + 1))))
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp (hy_in_ball n))
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) :=
            add_le_add (hε_bound n) (hε_bound n)
        _ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    exact ⟨y, hball_init hy_init, hy_sr⟩
  · intro hdense U hU hUne
    obtain ⟨x, hxU, hx_sr⟩ := hdense.inter_open_nonempty U hU hUne
    obtain ⟨_, k, c, _, hk1, hlim⟩ := isSuperRecurrentVector_iff.mp hx_sr
    obtain ⟨n, hnU⟩ := (hlim.eventually (hU.mem_nhds hxU)).exists
    exact ⟨k n, hk1 n, c n, c n • (T ^ k n) x, ⟨x, hxU, rfl⟩, hnU⟩

end DensityOfSuperRecurrentVectors

section RankOneAndLpBasisExample

/-- Rank-one continuous linear operator $x \mapsto (c \cdot \varphi(x)) x_0$ on a complex normed
space (Section 3 Example, generalized to any normed space admitting a bounded linear functional
$\varphi$ with $\varphi(x_0) = 1$). -/
noncomputable def rankOneCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) (x₀ : X) (c : ℂ) : X →L[ℂ] X :=
  (c • φ).smulRight x₀

/-- Pointwise evaluation of `rankOneCLM`. -/
@[simp]
lemma rankOneCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) (x₀ : X) (c : ℂ) (x : X) :
    rankOneCLM φ x₀ c x = (c * φ x) • x₀ := by simp [rankOneCLM]

private lemma rankOneCLM_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) {x₀ : X} (hx₀ : φ x₀ = 1) (c : ℂ) (k : ℕ) (hk : 1 ≤ k) (x : X) :
    (rankOneCLM φ x₀ c ^ k) x = (c ^ k * φ x) • x₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega), rankOneCLM_apply,
      map_smul, smul_eq_mul, hx₀, mul_one, ← mul_assoc, ← pow_succ']

/-- The generator $x_0$ is a super-recurrent vector for `rankOneCLM φ x₀ c` whenever
$\varphi(x_0) = 1$ and $c \ne 0$. -/
theorem isSuperRecurrentVector_rankOneCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {φ : StrongDual ℂ X} {x₀ : X} (hx₀ : φ x₀ = 1) {c : ℂ} (hc : c ≠ 0) :
    IsSuperRecurrentVector (rankOneCLM φ x₀ c) x₀ := by
  refine isSuperRecurrentVector_iff.mpr
    ⟨fun h ↦ by simp [h] at hx₀, fun n ↦ n + 1, fun n ↦ (c⁻¹) ^ (n + 1),
      fun _ _ hmn ↦ Nat.add_lt_add_right hmn 1, fun _ ↦ Nat.succ_pos _, ?_⟩
  have heq : (fun n : ℕ ↦ ((c⁻¹) ^ (n + 1)) • ((rankOneCLM φ x₀ c ^ (n + 1)) x₀)) =
      fun _ : ℕ ↦ x₀ := by
    ext n; rw [rankOneCLM_pow_apply φ hx₀ c (n + 1) (Nat.succ_pos n) x₀, hx₀, mul_one, smul_smul,
      ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_smul]
  rw [heq]; exact tendsto_const_nhds

/-- `rankOneCLM φ x₀ c` is not super-recurrent whenever $\varphi(x_0) = 1$ and $\ker \varphi \ne 0$
(since its range is contained in the closed proper subspace $\mathbb{C} x_0$). -/
theorem not_isSuperRecurrent_rankOneCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {φ : StrongDual ℂ X} {x₀ : X} (hx₀ : φ x₀ = 1) (c : ℂ)
    (hy : ∃ y : X, φ y = 0 ∧ y ≠ 0) :
    ¬ IsSuperRecurrent (rankOneCLM φ x₀ c) := by
  intro hsr
  have huniv : (Submodule.span ℂ {x₀} : Set X) = Set.univ :=
    Subset.antisymm (subset_univ _) <| hsr.denseRange.closure_eq ▸
      (Submodule.span ℂ {x₀}).isClosed_of_finiteDimensional.closure_subset_iff.mpr
        (by rintro _ ⟨x, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨c * φ x, rfl⟩)
  obtain ⟨y, hφy, hy0⟩ := hy
  have hymem : y ∈ (Submodule.span ℂ {x₀} : Set X) := huniv.symm ▸ mem_univ y
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hymem
  have ha0 : a = 0 := by
    have := congrArg φ ha; rw [map_smul, smul_eq_mul, hx₀, mul_one, hφy] at this; exact this
  exact hy0 (by rw [← ha, ha0, zero_smul])

/-- **Section 3 Example (concrete $\ell^2$ basis operator)**: the rank-one operator on
$\ell^2(I)$ mapping $e_{i_0} \mapsto c e_{i_0}$ and $e_i \mapsto 0$ for $i \ne i_0$. -/
noncomputable def lpSingleBasisCLM {I : Type*} [DecidableEq I] (i₀ : I) (c : ℂ) :
    lp (fun _ : I ↦ ℂ) 2 →L[ℂ] lp (fun _ : I ↦ ℂ) 2 :=
  rankOneCLM (lp.evalCLM (𝕜 := ℂ) (p := 2) (E := fun _ : I ↦ ℂ) i₀) (lp.single 2 i₀ 1) c

/-- Pointwise evaluation of `lpSingleBasisCLM`. -/
@[simp]
lemma lpSingleBasisCLM_apply {I : Type*} [DecidableEq I] (i₀ : I) (c : ℂ)
    (x : lp (fun _ : I ↦ ℂ) 2) :
    lpSingleBasisCLM i₀ c x = (c * x i₀) • lp.single 2 i₀ 1 := by
  simp [lpSingleBasisCLM, lp.evalCLM]

/-- Action of `lpSingleBasisCLM i₀ c` on the basis vector $e_{i_0}$. -/
lemma lpSingleBasisCLM_single_self {I : Type*} [DecidableEq I] (i₀ : I) (c : ℂ) :
    lpSingleBasisCLM i₀ c (lp.single 2 i₀ 1) = c • lp.single 2 i₀ 1 := by
  simp [lp.single_apply]

/-- Action of `lpSingleBasisCLM i₀ c` on basis vectors $e_i$ with $i \ne i_0$. -/
lemma lpSingleBasisCLM_single_of_ne {I : Type*} [DecidableEq I] {i₀ i : I} (h : i ≠ i₀) (c : ℂ) :
    lpSingleBasisCLM i₀ c (lp.single 2 i 1) = 0 := by
  simp [lp.single_apply, Ne.symm h]

/-- The standard basis vector $e_{i_0}$ is a super-recurrent vector for `lpSingleBasisCLM i₀ c`
whenever $c \ne 0$ (Section 3 Example). -/
theorem isSuperRecurrentVector_lpSingleBasisCLM {I : Type*} [DecidableEq I] (i₀ : I)
    {c : ℂ} (hc : c ≠ 0) :
    IsSuperRecurrentVector (lpSingleBasisCLM i₀ c) (lp.single 2 i₀ 1) :=
  isSuperRecurrentVector_rankOneCLM (by simp [lp.evalCLM, lp.single_apply]) hc

/-- On $\ell^2(I)$ with $|I| \ge 2$ (`[Nontrivial I]`), `lpSingleBasisCLM i₀ c` is not
super-recurrent, providing an operator with super-recurrent vectors that is not super-recurrent
(Section 3 Example). -/
theorem not_isSuperRecurrent_lpSingleBasisCLM {I : Type*} [DecidableEq I] [Nontrivial I]
    (i₀ : I) (c : ℂ) :
    ¬ IsSuperRecurrent (lpSingleBasisCLM i₀ c) := by
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  refine not_isSuperRecurrent_rankOneCLM
    (by simp [lp.evalCLM, lp.single_apply]) c ⟨lp.single 2 i₁ 1, ?_, fun h0 ↦ ?_⟩
  · simp [lp.evalCLM, lp.single_apply, Ne.symm hi₁]
  · have h1 := congrArg (fun f : lp (fun _ : I ↦ ℂ) 2 ↦ f i₁) h0
    simp [lp.single_apply] at h1

end RankOneAndLpBasisExample

section ScalarMultiplesAndPowers

private lemma smul_clm_pow_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X] (T : X →L[ℂ] X) (c : ℂ) (k : ℕ) (x : X) :
    ((c • T) ^ k) x = (c ^ k) • (T ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    nth_rw 2 [pow_succ']
    rw [mul_apply_eq_comp, smul_apply, T.map_smul, smul_smul]; congr 1; ring

private lemma smul_inv_clm_pow_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X] (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0)
    (a : ℂ) (k : ℕ) (x : X) :
    (a * (c⁻¹) ^ k) • ((c • T) ^ k) x = a • (T ^ k) x := by
  rw [smul_clm_pow_apply, smul_smul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, mul_one]

private lemma superRecurrentVectors_subset_smul {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
    (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) :
    superRecurrentVectors T ⊆ superRecurrentVectors (c • T) := by
  rintro x ⟨hx0, k, a, hmono, hk1, hlim⟩
  refine ⟨hx0, k, fun n ↦ a n * (c⁻¹) ^ k n, hmono, hk1, ?_⟩
  simpa only [smul_inv_clm_pow_apply T hc] using hlim

/-- **Section 3 Remark (part 2)**: for any nonzero $\lambda \in \mathbb{C}^*$, $\lambda T$ and $T$
have the exact same super-recurrent vectors. -/
theorem superRecurrentVectors_smul {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
    (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) :
    superRecurrentVectors (c • T) = superRecurrentVectors T :=
  Subset.antisymm
    (by simpa [inv_smul_smul₀ hc] using superRecurrentVectors_subset_smul (c • T) (inv_ne_zero hc))
    (superRecurrentVectors_subset_smul T hc)

private lemma isSuperRecurrent_smul_of {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
    {T : X →L[ℂ] X} (hT : IsSuperRecurrent T) {c : ℂ} (hc : c ≠ 0) :
    IsSuperRecurrent (c • T) := by
  intro U hU hUne
  obtain ⟨n, hn1, a, _, ⟨x, hxU, rfl⟩, haxU⟩ := hT U hU hUne
  refine ⟨n, hn1, a * (c⁻¹) ^ n, (a * (c⁻¹) ^ n) • ((c • T) ^ n) x, ⟨x, hxU, rfl⟩, ?_⟩
  rwa [smul_inv_clm_pow_apply T hc]

/-- **Section 3 Remark (part 1)**: for any nonzero $\lambda \in \mathbb{C}^*$, $\lambda T$ is
super-recurrent if and only if $T$ is super-recurrent. -/
theorem isSuperRecurrent_smul_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
    (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) :
    IsSuperRecurrent (c • T) ↔ IsSuperRecurrent T :=
  ⟨fun hcT ↦ by simpa [inv_smul_smul₀ hc] using isSuperRecurrent_smul_of hcT (inv_ne_zero hc),
   fun hT ↦ isSuperRecurrent_smul_of hT hc⟩

private lemma exists_strictMono_const_mod (k : ℕ → ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ (v : ℕ) (φ : ℕ → ℕ), v < p ∧ StrictMono φ ∧ ∀ n : ℕ, k (φ n) % p = v := by
  let f : ℕ → Fin p := fun n ↦ ⟨k n % p, Nat.mod_lt (k n) hp⟩
  obtain ⟨v_fin, hv_inf⟩ := Finite.exists_infinite_fiber f
  have hS_inf : (f ⁻¹' {v_fin}).Infinite := Set.infinite_coe_iff.mp hv_inf
  have hS_next : ∀ N : ℕ, ∃ m : ℕ, f m = v_fin ∧ N < m := fun N ↦ by
    obtain ⟨m, hmS, hmN⟩ := (hS_inf.sdiff (Finset.range (N + 1)).finite_toSet).nonempty
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_range,
      not_lt] at hmS hmN
    exact ⟨m, hmS, by omega⟩
  let φ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hS_next 0)) fun _ prev ↦ Classical.choose (hS_next prev)
  refine ⟨v_fin.1, φ, v_fin.2,
    strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hS_next (φ n))).2, fun n ↦ ?_⟩
  rcases n with _ | n
  · exact congrArg Fin.val (Classical.choose_spec (hS_next 0)).1
  · exact congrArg Fin.val (Classical.choose_spec (hS_next (φ n))).1

/-- **Theorem 3.11 (super-recurrent vectors of powers)**: for every integer $p \ge 1$,
$\mathrm{SRec}(T^p) = \mathrm{SRec}(T)$. -/
theorem superRecurrentVectors_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {p : ℕ} (hp : 1 ≤ p) :
    superRecurrentVectors (T ^ p) = superRecurrentVectors T := by
  ext x
  simp only [mem_superRecurrentVectors_iff, isSuperRecurrentVector_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, c, hmono, hk1, hlim⟩
    refine ⟨fun n ↦ p * k n, c, fun _ _ hmn ↦ Nat.mul_lt_mul_of_pos_left (hmono hmn) hp,
      fun n ↦ by nlinarith [hk1 n], ?_⟩
    simpa only [pow_mul] using hlim
  · rintro ⟨k, c, hmono, hk1, hlim⟩
    obtain ⟨v, φ, _, hφ_mono, hφ_mod⟩ := exists_strictMono_const_mod k hp
    let ℓ : ℕ → ℕ := fun n ↦ k (φ n) / p
    let a : ℕ → ℂ := fun n ↦ c (φ n)
    have hk_decomp : ∀ n : ℕ, k (φ n) = p * ℓ n + v := fun n ↦ by
      have hdm := Nat.div_add_mod (k (φ n)) p; rw [hφ_mod n] at hdm; exact hdm.symm
    have hℓ_mono : StrictMono ℓ := fun m n hmn ↦ by
      have hlt := hmono (hφ_mono hmn); rw [hk_decomp m, hk_decomp n] at hlt
      exact (Nat.mul_lt_mul_left hp).mp (by omega)
    have ha_lim : Tendsto (fun n : ℕ ↦ a n • (T ^ (p * ℓ n + v)) x) atTop (nhds x) := by
      have heq : (fun n : ℕ ↦ a n • (T ^ (p * ℓ n + v)) x) =
          fun n : ℕ ↦ c (φ n) • (T ^ k (φ n)) x := by ext n; dsimp [a]; rw [← hk_decomp n]
      rw [heq]; exact hlim.comp hφ_mono.tendsto_atTop
    have hmult : ∀ (prevM : ℕ) (ε : ℝ) (hε : 0 < ε) (r : ℕ),
        ∃ (m : ℕ) (μ : ℂ), prevM < m ∧ 1 ≤ m ∧
          dist (μ • (T ^ (p * m + (r + 1) * v)) x) x < ε := by
      intro prevM ε hε r
      induction r with
      | zero =>
        obtain ⟨n, hgt, h1, hdist⟩ :=
          ((hℓ_mono.tendsto_atTop.eventually (eventually_gt_atTop prevM)).and
            ((hℓ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)).and
              (ha_lim.eventually (Metric.ball_mem_nhds x hε)))).exists
        simp only [zero_add, one_mul]; exact ⟨ℓ n, a n, hgt, h1, hdist⟩
      | succ r ih =>
        obtain ⟨mr, μr, hmr_gt, hmr1, hmr_dist⟩ := ih
        let Sr : X →L[ℂ] X := μr • (T ^ (p * mr + (r + 1) * v))
        obtain ⟨n, hℓ1, hdist⟩ :=
          ((hℓ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)).and
            (((Sr.continuous.tendsto x).comp ha_lim).eventually
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hmr_dist)))).exists
        refine ⟨mr + ℓ n, μr * a n, by omega, by omega, ?_⟩
        have heq : (μr * a n) • (T ^ (p * (mr + ℓ n) + (r + 1 + 1) * v)) x =
            Sr (a n • (T ^ (p * ℓ n + v)) x) := by
          dsimp [Sr]
          rw [smul_apply, (T ^ (p * mr + (r + 1) * v)).map_smul, smul_smul,
            ← mul_apply_eq_comp, ← pow_add]
          congr 2; ring
        rwa [heq]
    have hstep_p : ∀ (s prevM : ℕ), ∃ (m_next : ℕ) (Λ_next : ℂ),
        prevM < m_next ∧ 1 ≤ m_next ∧
          dist (Λ_next • ((T ^ p) ^ m_next) x) x < 1 / ((s : ℝ) + 1) := by
      intro s prevM
      obtain ⟨m, μ, hm_gt, hm1, hdist⟩ :=
        hmult prevM (1 / ((s : ℝ) + 1)) (by positivity) (p - 1)
      rw [Nat.sub_add_cancel hp, ← mul_add, pow_mul] at hdist
      exact ⟨m + v, μ, by omega, by omega, hdist⟩
    let pair : ℕ → ℕ × ℂ :=
      Nat.rec
        (let h := hstep_p 0 0; (Classical.choose h, Classical.choose (Classical.choose_spec h)))
        fun s prev ↦
          let h := hstep_p (s + 1) prev.1
          (Classical.choose h, Classical.choose (Classical.choose_spec h))
    have hpair0 := Classical.choose_spec (Classical.choose_spec (hstep_p 0 0))
    have hpairs (s : ℕ) :=
      Classical.choose_spec (Classical.choose_spec (hstep_p (s + 1) (pair s).1))
    refine ⟨fun s ↦ (pair s).1, fun s ↦ (pair s).2,
      strictMono_nat_of_lt_succ fun s ↦ (hpairs s).1,
      fun s ↦ by rcases s with _ | s; exacts [hpair0.2.1, (hpairs s).2.1], ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun s : ℕ ↦ (1 : ℝ) / ((s : ℝ) + 1)) (fun _ ↦ dist_nonneg)
      (fun s ↦ by rcases s with _ | s; exacts [hpair0.2.2.le, (hpairs s).2.2.le])
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- **Theorem 3.11 (super-recurrence of powers)**: on a complex Banach space, for every
integer $p \ge 1$, $T^p$ is super-recurrent if and only if $T$ is super-recurrent. -/
theorem isSuperRecurrent_pow_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) {p : ℕ} (hp : 1 ≤ p) :
    IsSuperRecurrent (T ^ p) ↔ IsSuperRecurrent T := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact ⟨fun _ ↦ isSuperRecurrent_of_subsingleton T,
      fun _ ↦ isSuperRecurrent_of_subsingleton (T ^ p)⟩
  · rw [isSuperRecurrent_iff_dense_superRecurrentVectors (T ^ p),
      superRecurrentVectors_pow T hp,
      ← isSuperRecurrent_iff_dense_superRecurrentVectors T]

end ScalarMultiplesAndPowers

end Papers.arxiv_2102_12170
