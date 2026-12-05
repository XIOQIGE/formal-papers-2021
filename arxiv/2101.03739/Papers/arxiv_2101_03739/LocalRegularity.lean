module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Danyang Liu, Rong Hu, and Yaping Fang,
"Solvability of a Regular Polynomial Vector Optimization Problem without Convexity",
arXiv:2101.03739 (v1), https://arxiv.org/abs/2101.03739.
Original paper copyright (c) 2021 Danyang Liu, Rong Hu, and Yaping Fang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03739.Regularity

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Properties of Regularity Conditions for Non-Convex PVOP

This module formalizes all results of Section 4 ("Local Properties of Regularity Conditions") of
Danyang Liu, Rong Hu, and Yaping Fang, *Solvability of a Regular Polynomial Vector Optimization
Problem without Convexity* (`arXiv:2101.03739v1`, compiled source
`polynomial-arxiv.tex`, lines 294–387):

- **Nonemptiness of regularity families (§4, Proposition 4.1)**: `nonempty_stronglyRegularFamily`
  and `nonempty_weaklyRegularFamily`.
- **Openness of strong regularity (§4, Proposition 4.2, Remark 4.1)**:
  `isOpen_stronglyRegularFamily`, scalar specialization `isOpen_stronglyRegularFamily_fin_one`,
  `weaklyRegularFamily_fin_one_eq_stronglyRegularFamily`, and
  `isOpen_weaklyRegularFamily_fin_one`.
- **Local stability of asymptotic weak Pareto solution sets (§4, Theorem 4.1)**:
  `eventually_weakParetoSolSet_asymptoticCone_eq_singleton_zero` and
  `eventually_weakParetoSolSet_asymptoticCone_eq_empty`.
- **Stability under lower-degree perturbations (§4, Proposition 4.3, Corollary 4.1)**:
  `paretoSolSet_asymptoticCone_add_eq_singleton_zero`, `paretoSolSet_asymptoticCone_add_eq_empty`,
  `weakParetoSolSet_asymptoticCone_add_eq_singleton_zero`,
  `weakParetoSolSet_asymptoticCone_add_eq_empty`, `IsWeaklyRegular.add_of_totalDegree_lt`, and
  `IsStronglyRegular.add_of_totalDegree_lt`.
- **Non-vacuity witnesses**: `exists_nontrivial_localRegularity_witness`.

## Main declarations

- `Papers.«arxiv-2101.03739».nonempty_stronglyRegularFamily`,
  `Papers.«arxiv-2101.03739».nonempty_weaklyRegularFamily`.
- `Papers.«arxiv-2101.03739».isOpen_stronglyRegularFamily`,
  `Papers.«arxiv-2101.03739».isOpen_stronglyRegularFamily_fin_one`,
  `Papers.«arxiv-2101.03739».weaklyRegularFamily_fin_one_eq_stronglyRegularFamily`,
  `Papers.«arxiv-2101.03739».isOpen_weaklyRegularFamily_fin_one`.
- `Papers.«arxiv-2101.03739».eventually_weakParetoSolSet_asymptoticCone_eq_singleton_zero`,
  `Papers.«arxiv-2101.03739».eventually_weakParetoSolSet_asymptoticCone_eq_empty`.
- `Papers.«arxiv-2101.03739».paretoSolSet_asymptoticCone_add_eq_singleton_zero`,
  `Papers.«arxiv-2101.03739».paretoSolSet_asymptoticCone_add_eq_empty`,
  `Papers.«arxiv-2101.03739».weakParetoSolSet_asymptoticCone_add_eq_singleton_zero`,
  `Papers.«arxiv-2101.03739».weakParetoSolSet_asymptoticCone_add_eq_empty`,
  `Papers.«arxiv-2101.03739».IsWeaklyRegular.add_of_totalDegree_lt`,
  `Papers.«arxiv-2101.03739».IsStronglyRegular.add_of_totalDegree_lt`,
  `Papers.«arxiv-2101.03739».exists_nontrivial_localRegularity_witness`.

## Source correspondence

Anchored to `polynomial-arxiv.tex` (`arXiv:2101.03739v1`,
lines 294–387):

- §4 Proposition 4.1 (lines 302–307): `nonempty_stronglyRegularFamily`,
  `nonempty_weaklyRegularFamily`.
- §4 Proposition 4.2 (`\label{open}`, lines 310–329): `isOpen_stronglyRegularFamily`.
- §4 Remark 4.1 (`\label{questions}`, lines 331–333): `isOpen_stronglyRegularFamily_fin_one`,
  `weaklyRegularFamily_fin_one_eq_stronglyRegularFamily`, `isOpen_weaklyRegularFamily_fin_one`.
- §4 Theorem 4.1 (`\label{local regu}`, lines 336–361):
  `eventually_weakParetoSolSet_asymptoticCone_eq_singleton_zero`,
  `eventually_weakParetoSolSet_asymptoticCone_eq_empty`.
- §4 Proposition 4.3 (`\label{perturb}`, lines 365–375):
  `paretoSolSet_asymptoticCone_add_eq_singleton_zero`, `paretoSolSet_asymptoticCone_add_eq_empty`,
  `weakParetoSolSet_asymptoticCone_add_eq_singleton_zero`,
  `weakParetoSolSet_asymptoticCone_add_eq_empty`.
- §4 Corollary 4.1 (lines 379–386): `IsWeaklyRegular.add_of_totalDegree_lt`,
  `IsStronglyRegular.add_of_totalDegree_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03739

open Filter Topology

/-! ### Nonemptiness and openness of regularity families (§4, Propositions 4.1–4.2) -/

section NonemptinessAndOpenness

/-- For `n ≥ 1`, any nonempty constraint set `K ⊆ ℝ^n`, and any degree vector `d` with
`1 ≤ d i` for all `i`, the strongly regular family `GR^d_s` is nonempty. -/
theorem nonempty_stronglyRegularFamily {n s : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hd : ∀ i, 1 ≤ d i) :
    (stronglyRegularFamily K d).Nonempty := by
  by_cases hKbdd : Bornology.IsBounded K
  · have hKasy : asymptoticCone ℝ K = {0} :=
      (isBounded_iff_asymptoticCone_eq_zero hKne).mp hKbdd
    let f : Fin s → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.X (0 : Fin n) ^ d i
    have hdeg : ∀ i, (f i).totalDegree = d i := fun i ↦ by
      have hhom : (f i).IsHomogeneous (d i) := by
        simpa [f] using MvPolynomial.isHomogeneous_X_pow (0 : Fin n) (d i)
      have hne : f i ≠ 0 := by
        intro h0
        have he := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℝ))) h0
        simp [f] at he
      exact hhom.totalDegree hne
    refine ⟨ofVecPoly f (fun i ↦ (hdeg i).le), ?_⟩
    rw [mem_stronglyRegularFamily_iff, toVecPoly_ofVecPoly]
    refine ⟨hdeg, ?_⟩
    rw [isStronglyRegular_iff_subset_singleton_zero, hKasy]
    exact weakParetoSolSet_subset {0} (vecRecessionPoly f)
  · obtain ⟨_, xStar, _, _, _, hxStar_cone, hxStar_norm, _⟩ :=
      Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded hKbdd
    have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by simp [h0] at hxStar_norm
    have hex : ∃ i₀ : Fin n, xStar i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hxStar_ne (PiLp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let f : Fin s → MvPolynomial (Fin n) ℝ :=
      fun i ↦ -((MvPolynomial.C (xStar i₀) * MvPolynomial.X i₀) ^ d i)
    have hhom : ∀ i, (f i).IsHomogeneous (d i) := fun i ↦ by
      have h1 : (MvPolynomial.C (xStar i₀) * MvPolynomial.X i₀).IsHomogeneous 1 := by
        simpa using
          (MvPolynomial.isHomogeneous_C (Fin n) (xStar i₀)).mul (MvPolynomial.isHomogeneous_X ℝ i₀)
      simpa [f, one_mul] using (h1.pow (d i)).neg
    have hne : ∀ i, f i ≠ 0 := fun i h0 ↦ by
      have he := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℝ))) h0
      simp [f, hi₀] at he
    have hdeg : ∀ i, (f i).totalDegree = d i := fun i ↦ (hhom i).totalDegree (hne i)
    have hrec : ∀ i, vecRecessionPoly f i = f i := fun i ↦ by
      rw [vecRecessionPoly_apply]
      exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous (hhom i) (hne i)
    have hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ := by
      rw [weakParetoSolSet_asymptoticCone_eq_empty_iff hKne (fun i ↦ (hdeg i).symm ▸ hd i)]
      intro h0
      obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp h0).2 xStar hxStar_cone
      rw [evalVecPoly_vecRecessionPoly_zero ((hdeg i).symm ▸ hd i)] at hi
      have hval : evalVecPoly (vecRecessionPoly f) xStar i = -(xStar i₀ ^ 2) ^ d i := by
        rw [evalVecPoly_apply, hrec i]
        simp [f, sq, mul_pow]
      rw [hval] at hi
      have hpos : 0 < (xStar i₀ ^ 2) ^ d i := pow_pos (sq_pos_of_ne_zero hi₀) (d i)
      linarith
    refine ⟨ofVecPoly f (fun i ↦ (hdeg i).le), ?_⟩
    rw [mem_stronglyRegularFamily_iff, toVecPoly_ofVecPoly]
    refine ⟨hdeg, ?_⟩
    rw [isStronglyRegular_iff, hempty]
    exact Bornology.isBounded_empty

/-- For `n ≥ 1`, `s ≥ 1`, any nonempty constraint set `K ⊆ ℝ^n`, and any degree vector `d` with
`1 ≤ d i` for all `i`, the weakly regular family `GR^d_w` is nonempty. -/
theorem nonempty_weaklyRegularFamily {n s : ℕ} [NeZero n] [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hd : ∀ i, 1 ≤ d i) :
    (weaklyRegularFamily K d).Nonempty :=
  (nonempty_stronglyRegularFamily hKne hd).mono
    (stronglyRegularFamily_subset_weaklyRegularFamily K d)

/-- The strongly regular family `GR^d_s` is open in the bounded-degree vector polynomial space
`VecPolySpace n d`. -/
theorem isOpen_stronglyRegularFamily {n s : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (d : Fin s → ℕ) :
    IsOpen (stronglyRegularFamily K d) := by
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro fSeq f hfSeq hf_lim
  by_contra hf_mem
  obtain ⟨hfdeg, hfreg⟩ := mem_stronglyRegularFamily_iff.mp (not_not.mp hf_mem)
  have hev : ∀ᶠ k in atTop, ∀ i, (toVecPoly (fSeq k) i).totalDegree = d i :=
    eventually_totalDegree_eq_of_tendsto hf_lim hfdeg
  rw [eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  let pSeq : ℕ → VecPolySpace n d := fun k ↦ fSeq (k + K₀)
  have hpSeq_lim : Tendsto pSeq atTop (𝓝 f) := hf_lim.comp (tendsto_add_atTop_nat K₀)
  have hpSeq_deg : ∀ k i, (toVecPoly (pSeq k) i).totalDegree = d i :=
    fun k i ↦ hK₀ (k + K₀) (Nat.le_add_left K₀ k) i
  have hpSeq_not_reg : ∀ k, ¬ IsStronglyRegular K (toVecPoly (pSeq k)) := fun k hreg ↦
    hfSeq (k + K₀) (mem_stronglyRegularFamily_iff.mpr ⟨hpSeq_deg k, hreg⟩)
  have hex_x : ∀ k : ℕ, ∃ x ∈ weakParetoSolSet (asymptoticCone ℝ K)
      (vecRecessionPoly (toVecPoly (pSeq k))), (k : ℝ) + 1 ≤ ‖x‖ := by
    intro k
    by_contra hnot
    push Not at hnot
    refine hpSeq_not_reg k (isStronglyRegular_iff.mpr (isBounded_iff_forall_norm_le.mpr ?_))
    exact ⟨(k : ℝ) + 1, fun y hy ↦ (hnot y hy).le⟩
  choose x hx_mem hx_norm using hex_x
  have hx_pos : ∀ k, 0 < ‖x k‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hx_norm k)
  have hx_top : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
    tendsto_atTop_mono hx_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x k‖⁻¹ • x k
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx_pos k)),
      inv_mul_cancel₀ (hx_pos k).ne']
  obtain ⟨xStar, hxStar_sphere, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hu_sphere
  have hxStar_norm : ‖xStar‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxStar_sphere
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by simp [h0] at hxStar_norm
  have hxStar_cone : xStar ∈ asymptoticCone ℝ K := by
    have hxStar_idem : xStar ∈ asymptoticCone ℝ (asymptoticCone ℝ K) :=
      mem_asymptoticCone_iff_seq.mpr
        ⟨fun m ↦ ‖x (φ m)‖, fun m ↦ x (φ m), fun m ↦ hx_pos (φ m),
          hx_top.comp hφ_mono.tendsto_atTop,
          fun m ↦ weakParetoSolSet_subset _ _ (hx_mem (φ m)), hφ_tend⟩
    rwa [asymptoticCone_idem] at hxStar_idem
  have hxStar_weak :
      xStar ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) := by
    rw [mem_weakParetoSolSet_iff]
    refine ⟨hxStar_cone, fun v hv ↦ ?_⟩
    have hex_i : ∀ m : ℕ, ∃ i : Fin s,
        evalVecPoly (vecRecessionPoly (toVecPoly (pSeq (φ m)))) (x (φ m)) i ≤
          evalVecPoly (vecRecessionPoly (toVecPoly (pSeq (φ m)))) (‖x (φ m)‖ • v) i := by
      intro m
      have hmv : ‖x (φ m)‖ • v ∈ asymptoticCone ℝ K :=
        smul_mem_asymptoticCone (hx_pos (φ m)).le hv
      exact (mem_weakParetoSolSet_iff.mp (hx_mem (φ m))).2 (‖x (φ m)‖ • v) hmv
    choose iFun hiFun using hex_i
    obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber iFun
    have hex_next : ∀ k : ℕ, ∃ m > k, iFun m = i₀ := fun k ↦
      let ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hi₀_inf).exists_gt k
      ⟨m, hgt, hm⟩
    choose next hnext_gt hnext_mem using hex_next
    let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦ hnext_gt (ψ r)
    have hψ_mem : ∀ r, iFun (ψ r) = i₀ := fun r ↦ by
      cases r with
      | zero => exact hnext_mem 0
      | succ r => exact hnext_mem (ψ r)
    have hp_sub : Tendsto (fun r ↦ pSeq (φ (ψ r))) atTop (𝓝 f) :=
      hpSeq_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have ht_sub : Tendsto (fun r ↦ ‖x (φ (ψ r))‖) atTop atTop :=
      hx_top.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hx_sub : Tendsto (fun r ↦ ‖x (φ (ψ r))‖⁻¹ • x (φ (ψ r))) atTop (𝓝 xStar) :=
      hφ_tend.comp hψ_mono.tendsto_atTop
    have hv_sub : Tendsto (fun r ↦ ‖x (φ (ψ r))‖⁻¹ • (‖x (φ (ψ r))‖ • v)) atTop (𝓝 v) :=
      tendsto_const_nhds.congr fun r ↦ (inv_smul_smul₀ (hx_pos (φ (ψ r))).ne' v).symm
    have hlim_lhs :=
      tendsto_evalVecPoly_vecRecessionPoly_div_pow_of_tendsto hp_sub hfdeg ht_sub hx_sub i₀
    have hlim_rhs :=
      tendsto_evalVecPoly_vecRecessionPoly_div_pow_of_tendsto hp_sub hfdeg ht_sub hv_sub i₀
    refine ⟨i₀, le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun r ↦ ?_⟩
    have hle := hiFun (ψ r)
    rw [hψ_mem r] at hle
    exact div_le_div_of_nonneg_right hle (pow_nonneg (hx_pos (φ (ψ r))).le _)
  have hxStar_zero : xStar = 0 :=
    Set.mem_singleton_iff.mp ((isStronglyRegular_iff_subset_singleton_zero.mp hfreg) hxStar_weak)
  exact hxStar_ne hxStar_zero

/-- Scalar specialization (`s = 1`) of openness of the regular family: in the bounded-degree
polynomial space `MvPolynomial.BoundedDegreePoly (Fin n) d`, the locus of degree-`d` regular
polynomials is open. -/
theorem isOpen_stronglyRegularFamily_fin_one {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (d : ℕ) :
    IsOpen {p : MvPolynomial.BoundedDegreePoly (Fin n) d |
      p.toPoly.totalDegree = d ∧
        Bornology.IsBounded
          (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly p.toPoly))} := by
  let embed : MvPolynomial.BoundedDegreePoly (Fin n) d → VecPolySpace n (fun _ : Fin 1 ↦ d) :=
    fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ p)
  have hembed_cont : Continuous embed := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨ε, hε, fun {p} hp ↦ ?_⟩
    have hnorm : ‖embed p - embed p₀‖ = ‖p - p₀‖ := by
      have hsub : embed p - embed p₀ = embed (p - p₀) := rfl
      rw [hsub, PiLp.norm_eq_of_L2]
      simp [embed]
    simpa only [dist_eq_norm, hnorm] using hp
  have hpre :
      {p : MvPolynomial.BoundedDegreePoly (Fin n) d |
        p.toPoly.totalDegree = d ∧
          Bornology.IsBounded
            (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly p.toPoly))} =
        embed ⁻¹' stronglyRegularFamily K (fun _ : Fin 1 ↦ d) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_stronglyRegularFamily_iff,
      isStronglyRegular_iff, weakParetoSolSet_fin_one_eq_polyScalarSolSet, vecRecessionPoly_fin_one]
    have h0 : toVecPoly (embed p) 0 = p.toPoly := rfl
    rw [h0]
    exact and_congr_left fun _ ↦
      ⟨fun h _ ↦ h, fun h ↦ h 0⟩
  rw [hpre]
  exact (isOpen_stronglyRegularFamily K (fun _ : Fin 1 ↦ d)).preimage hembed_cont

/-- When `s = 1`, `weaklyRegularFamily K d` coincides with `stronglyRegularFamily K d`. -/
theorem weaklyRegularFamily_fin_one_eq_stronglyRegularFamily {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (d : Fin 1 → ℕ) :
    weaklyRegularFamily K d = stronglyRegularFamily K d := by
  ext p
  simp only [mem_weaklyRegularFamily_iff, mem_stronglyRegularFamily_iff,
    isStronglyRegular_iff_isWeaklyRegular_fin_one]

/-- When `s = 1`, the weakly regular family `GR^d_w` is open in `VecPolySpace n d`. -/
theorem isOpen_weaklyRegularFamily_fin_one {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (d : Fin 1 → ℕ) :
    IsOpen (weaklyRegularFamily K d) := by
  rw [weaklyRegularFamily_fin_one_eq_stronglyRegularFamily]
  exact isOpen_stronglyRegularFamily K d

end NonemptinessAndOpenness

/-! ### Local stability of asymptotic weak Pareto sets (§4, Theorem 4.1) -/

section LocalStability

private lemma tendsto_evalVecPoly_vecRecessionPoly_of_tendsto {n s : ℕ} {d : Fin s → ℕ}
    {pSeq : ℕ → VecPolySpace n d} {p : VecPolySpace n d}
    (hp : Tendsto pSeq atTop (𝓝 p)) (hpdeg : ∀ i, (toVecPoly p i).totalDegree = d i)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 v)) (i : Fin s) :
    Tendsto (fun k ↦ evalVecPoly (vecRecessionPoly (toVecPoly (pSeq k))) (xSeq k) i)
      atTop (𝓝 (evalVecPoly (vecRecessionPoly (toVecPoly p)) v i)) := by
  simp only [evalVecPoly_apply]
  refine MvPolynomial.tendsto_eval_seq (d := d i)
    (fun k ↦ by rw [totalDegree_vecRecessionPoly]; exact totalDegree_toVecPoly_le (pSeq k) i)
    (tendsto_coeff_vecRecessionPoly_of_tendsto hp hpdeg i) ?_
  rw [tendsto_pi_nhds]
  intro j
  exact (EuclideanSpace.proj j :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hx

private lemma exists_seq_ball_tendsto_of_not_eventually_ball {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    {f : VecPolySpace n d} {P : VecPolySpace n d → Prop}
    (hf_mem : f ∈ stronglyRegularFamily K d)
    (hnot : ¬ ∃ ε > 0, ∀ g : VecPolySpace n d, ‖g - f‖ < ε → P g) :
    ∃ g : ℕ → VecPolySpace n d,
      (∀ k, g k ∈ stronglyRegularFamily K d) ∧ Tendsto g atTop (𝓝 f) ∧ ∀ k, ¬ P (g k) := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_stronglyRegularFamily K d) f hf_mem
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ g : VecPolySpace n d, ‖g - f‖ < δ / ((k : ℝ) + 2) ∧ ¬ P g :=
    fun k ↦ hnot (δ / ((k : ℝ) + 2)) (by positivity)
  choose g hg_dist hg_not using hex
  have hg_mem : ∀ k, g k ∈ stronglyRegularFamily K d := fun k ↦ by
    refine hδ_ball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hg_dist k).trans (div_lt_self hδ_pos (by linarith))
  have hg_tend : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hg_dist k).le) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨g, hg_mem, hg_tend, hg_not⟩

/-- Local stability of `SOL^w(K_∞, f^∞) = {0}` in `VecPolySpace n d` for `s ≥ 1` and
componentwise degree bounds `1 ≤ d i`. -/
theorem eventually_weakParetoSolSet_asymptoticCone_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ} (hdeg : ∀ i, 1 ≤ d i)
    {f : VecPolySpace n d} (hfdeg : ∀ i, (toVecPoly f i).totalDegree = d i)
    (hsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) = {0}) :
    ∃ ε > 0, ∀ g : VecPolySpace n d, ‖g - f‖ < ε →
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly g)) = {0} := by
  have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) := hsol ▸ rfl
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
    weakParetoSolSet_subset _ _ h0_weak
  have hKne : K.Nonempty := by
    obtain ⟨_, xSeq, _, _, hxK, _⟩ := mem_asymptoticCone_iff_seq.mp h0K
    exact ⟨xSeq 0, hxK 0⟩
  have hf_reg : IsStronglyRegular K (toVecPoly f) := by
    rw [isStronglyRegular_iff, hsol]
    exact Bornology.isBounded_singleton
  by_contra hnot
  obtain ⟨g, hg_mem, hg_tend, hg_ne⟩ := exists_seq_ball_tendsto_of_not_eventually_ball
    (mem_stronglyRegularFamily_iff.mpr ⟨hfdeg, hf_reg⟩) hnot
  have hg_empty : ∀ k,
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly (g k))) = ∅ := by
    intro k
    obtain ⟨hgk_deg, hgk_reg⟩ := mem_stronglyRegularFamily_iff.mp (hg_mem k)
    exact ((isStronglyRegular_iff_empty_or_singleton_zero hKne
      (fun i ↦ (hgk_deg i).symm ▸ hdeg i)).mp hgk_reg).resolve_right (hg_ne k)
  have hex_x : ∀ k : ℕ, ∃ x ∈ asymptoticCone ℝ K,
      ∀ i : Fin s, evalVecPoly (vecRecessionPoly (toVecPoly (g k))) x i < 0 := by
    intro k
    obtain ⟨hgk_deg, _⟩ := mem_stronglyRegularFamily_iff.mp (hg_mem k)
    have h0_not := (weakParetoSolSet_asymptoticCone_eq_empty_iff hKne
      (fun i ↦ (hgk_deg i).symm ▸ hdeg i)).mp (hg_empty k)
    rw [mem_weakParetoSolSet_iff_sub_not_mem] at h0_not
    push Not at h0_not
    obtain ⟨x, hxK, hxlt⟩ := h0_not h0K
    refine ⟨x, hxK, fun i ↦ ?_⟩
    have hi := hxlt i
    rwa [evalVecPoly_vecRecessionPoly_zero ((hgk_deg i).symm ▸ hdeg i), sub_zero] at hi
  choose x hx_cone hx_lt using hex_x
  have hx_ne : ∀ k, x k ≠ 0 := fun k h0 ↦ by
    obtain ⟨hgk_deg, _⟩ := mem_stronglyRegularFamily_iff.mp (hg_mem k)
    have hlt := hx_lt k 0
    rw [h0, evalVecPoly_vecRecessionPoly_zero ((hgk_deg 0).symm ▸ hdeg 0)] at hlt
    exact lt_irrefl 0 hlt
  have hx_pos : ∀ k, 0 < ‖x k‖ := fun k ↦ norm_pos_iff.mpr (hx_ne k)
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x k‖⁻¹ • x k
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx_pos k)),
      inv_mul_cancel₀ (hx_pos k).ne']
  obtain ⟨xStar, hxStar_sphere, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hu_sphere
  have hxStar_norm : ‖xStar‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxStar_sphere
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by simp [h0] at hxStar_norm
  have hu_cone : ∀ k, u k ∈ asymptoticCone ℝ K :=
    fun k ↦ smul_mem_asymptoticCone (inv_pos.mpr (hx_pos k)).le (hx_cone k)
  have hxStar_cone : xStar ∈ asymptoticCone ℝ K :=
    isClosed_asymptoticCone.mem_of_tendsto hφ_tend (Eventually.of_forall fun m ↦ hu_cone (φ m))
  have hxStar_nonpos : ∀ i : Fin s,
      evalVecPoly (vecRecessionPoly (toVecPoly f)) xStar i ≤ 0 := by
    intro i
    have hlim := tendsto_evalVecPoly_vecRecessionPoly_of_tendsto
      (hg_tend.comp hφ_mono.tendsto_atTop) hfdeg hφ_tend i
    refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have hu_lt : evalVecPoly (vecRecessionPoly (toVecPoly (g (φ m)))) (u (φ m)) i < 0 := by
      rw [show u (φ m) = ‖x (φ m)‖⁻¹ • x (φ m) from rfl, evalVecPoly_vecRecessionPoly_smul]
      exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (hx_pos (φ m))) _) (hx_lt (φ m) i)
    exact hu_lt.le
  have hxStar_weak :
      xStar ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) := by
    rw [mem_weakParetoSolSet_iff]
    refine ⟨hxStar_cone, fun y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp h0_weak).2 y hy
    rw [evalVecPoly_vecRecessionPoly_zero ((hfdeg i).symm ▸ hdeg i)] at hi
    exact ⟨i, (hxStar_nonpos i).trans hi⟩
  rw [hsol, Set.mem_singleton_iff] at hxStar_weak
  exact hxStar_ne hxStar_weak

/-- Local stability of `SOL^w(K_∞, f^∞) = ∅` in `VecPolySpace n d` for `s ≥ 1` and
componentwise degree bounds `1 ≤ d i`. -/
theorem eventually_weakParetoSolSet_asymptoticCone_eq_empty {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ} (hdeg : ∀ i, 1 ≤ d i)
    {f : VecPolySpace n d} (hfdeg : ∀ i, (toVecPoly f i).totalDegree = d i)
    (hsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) = ∅) :
    ∃ ε > 0, ∀ g : VecPolySpace n d, ‖g - f‖ < ε →
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly g)) = ∅ := by
  by_cases hKne : K.Nonempty
  · have hf_reg : IsStronglyRegular K (toVecPoly f) :=
      (isStronglyRegular_iff_empty_or_singleton_zero hKne
        (fun i ↦ (hfdeg i).symm ▸ hdeg i)).mpr (Or.inl hsol)
    by_contra hnot
    obtain ⟨g, hg_mem, hg_tend, hg_ne⟩ := exists_seq_ball_tendsto_of_not_eventually_ball
      (mem_stronglyRegularFamily_iff.mpr ⟨hfdeg, hf_reg⟩) hnot
    have hg_eq_zero : ∀ k,
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly (g k))) = {0} := by
      intro k
      obtain ⟨hgk_deg, hgk_reg⟩ := mem_stronglyRegularFamily_iff.mp (hg_mem k)
      exact ((isStronglyRegular_iff_empty_or_singleton_zero hKne
        (fun i ↦ (hgk_deg i).symm ▸ hdeg i)).mp hgk_reg).resolve_left (hg_ne k)
    have hf_nonneg : ∀ x ∈ asymptoticCone ℝ K, ∀ i : Fin s,
        0 ≤ evalVecPoly (vecRecessionPoly (toVecPoly f)) x i := by
      intro x hx i
      have hlim := tendsto_evalVecPoly_vecRecessionPoly_of_tendsto
        hg_tend hfdeg (tendsto_const_nhds (x := x)) i
      refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨hgk_deg, _⟩ := mem_stronglyRegularFamily_iff.mp (hg_mem k)
      have hsc := (weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff
        (fun j ↦ (hgk_deg j).symm ▸ hdeg j)).mp (hg_eq_zero k) i
      have h0_sc : (0 : EuclideanSpace ℝ (Fin n)) ∈
          polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (toVecPoly (g k) i)) :=
        hsc ▸ rfl
      have h0_le := (mem_polyScalarSolSet_iff_forall_le.mp h0_sc).2 x hx
      rw [← vecRecessionPoly_apply, ← evalVecPoly_apply,
        evalVecPoly_vecRecessionPoly_zero ((hgk_deg i).symm ▸ hdeg i)] at h0_le
      exact h0_le
    have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) := by
      rw [mem_weakParetoSolSet_iff]
      refine ⟨zero_mem_asymptoticCone.mpr hKne, fun x hx ↦ ⟨0, ?_⟩⟩
      rw [evalVecPoly_vecRecessionPoly_zero ((hfdeg 0).symm ▸ hdeg 0)]
      exact hf_nonneg x hx 0
    rw [hsol] at h0_weak
    exact h0_weak
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    have hasy_empty : asymptoticCone ℝ (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨_, x, _, _, hx, _⟩ := mem_asymptoticCone_iff_seq.mp hv
        exact hx 0
    refine ⟨1, zero_lt_one, fun g _ ↦ ?_⟩
    rw [hasy_empty]
    exact Set.eq_empty_of_subset_empty (weakParetoSolSet_subset ∅ _)

end LocalStability

/-! ### Stability under lower-degree perturbations (§4, Proposition 4.3, Corollary 4.1) -/

section LowerDegreePerturbations

/-- Adding a vector polynomial of strictly lower componentwise total degree preserves
`SOL^s(K_∞, f^∞) = {0}`. -/
theorem paretoSolSet_asymptoticCone_add_eq_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (f + g)) = {0} := by
  rwa [vecRecessionPoly_add_of_totalDegree_lt hdeg]

/-- Adding a vector polynomial of strictly lower componentwise total degree preserves
`SOL^s(K_∞, f^∞) = ∅`. -/
theorem paretoSolSet_asymptoticCone_add_eq_empty {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅) :
    paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (f + g)) = ∅ := by
  rwa [vecRecessionPoly_add_of_totalDegree_lt hdeg]

/-- Adding a vector polynomial of strictly lower componentwise total degree preserves
`SOL^w(K_∞, f^∞) = {0}`. -/
theorem weakParetoSolSet_asymptoticCone_add_eq_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (f + g)) = {0} := by
  rwa [vecRecessionPoly_add_of_totalDegree_lt hdeg]

/-- Adding a vector polynomial of strictly lower componentwise total degree preserves
`SOL^w(K_∞, f^∞) = ∅`. -/
theorem weakParetoSolSet_asymptoticCone_add_eq_empty {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, (g i).totalDegree < (f i).totalDegree)
    (hsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅) :
    weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (f + g)) = ∅ := by
  rwa [vecRecessionPoly_add_of_totalDegree_lt hdeg]

/-- Weak regularity is invariant under adding any vector polynomial of strictly lower
componentwise total degree. -/
theorem IsWeaklyRegular.add_of_totalDegree_lt {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hf : IsWeaklyRegular K f) (hdeg : ∀ i, (g i).totalDegree < (f i).totalDegree) :
    IsWeaklyRegular K (f + g) := by
  rwa [isWeaklyRegular_iff, vecRecessionPoly_add_of_totalDegree_lt hdeg]

/-- Strong regularity is invariant under adding any vector polynomial of strictly lower
componentwise total degree. -/
theorem IsStronglyRegular.add_of_totalDegree_lt {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f g : Fin s → MvPolynomial (Fin n) ℝ}
    (hf : IsStronglyRegular K f) (hdeg : ∀ i, (g i).totalDegree < (f i).totalDegree) :
    IsStronglyRegular K (f + g) := by
  rwa [isStronglyRegular_iff, vecRecessionPoly_add_of_totalDegree_lt hdeg]

end LowerDegreePerturbations

/-! ### Non-vacuity witness for Section 4 -/

section NonVacuityWitness

/-- Unconditional non-degenerate `n = 2, s = 2` witness instantiating both branches of Section 4
(`stronglyRegularFamily`, `weaklyRegularFamily`, and Theorem 4.1(i)–(ii)):
- on `K = {(x₁, x₂) : 0 ≤ x₁ ≤ x₂}`, `f = (x₁² + x₂², x₂²)` lies in `GR^{(2,2)}_s ⊆ GR^{(2,2)}_w`
  with `SOL^w(K_∞, f^∞) = {0}` and stays `{0}` on an open ball in `VecPolySpace 2 ![2, 2]`;
- on `K' = {(x₁, x₂) : 0 ≤ x₁, 0 ≤ x₂ - x₁}`, the bivariate cubic/quadratic polynomial from
  Example 3.1 lies in `GR^{(3,2)}_s` with `SOL^w(K'_∞, f'^∞) = ∅` and stays `∅` on an open ball
  in `VecPolySpace 2 ![3, 2]`. -/
theorem exists_nontrivial_localRegularity_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1}
    let K' : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 - x 0}
    (∃ f : VecPolySpace 2 ![2, 2],
      f ∈ stronglyRegularFamily K ![2, 2] ∧
      f ∈ weaklyRegularFamily K ![2, 2] ∧
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) = {0} ∧
      ∃ ε > 0, ∀ g : VecPolySpace 2 ![2, 2], ‖g - f‖ < ε →
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly g)) = {0}) ∧
    (∃ f' : VecPolySpace 2 ![3, 2],
      f' ∈ stronglyRegularFamily K' ![3, 2] ∧
      weakParetoSolSet (asymptoticCone ℝ K') (vecRecessionPoly (toVecPoly f')) = ∅ ∧
      ∃ ε > 0, ∀ g : VecPolySpace 2 ![3, 2], ‖g - f'‖ < ε →
        weakParetoSolSet (asymptoticCone ℝ K') (vecRecessionPoly (toVecPoly g)) = ∅) := by
  intro K K'
  constructor
  · obtain ⟨hK_cone, _, hK_sreg⟩ := example_isWVCPTypeR0_isStronglyRegular
    let fPoly : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 ^ 2]
    have hhom0 : (fPoly 0).IsHomogeneous 2 :=
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).add
        (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2)
    have hne0 : fPoly 0 ≠ 0 := fun h0 ↦ by
      have he := congrArg (MvPolynomial.eval (![(1 : ℝ), 0])) h0
      simp [fPoly] at he
    have hhom1 : (fPoly 1).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2
    have hne1 : fPoly 1 ≠ 0 := fun h0 ↦ by
      have he := congrArg (MvPolynomial.eval (![(0 : ℝ), 1])) h0
      simp [fPoly] at he
    have hdeg : ∀ i : Fin 2, (fPoly i).totalDegree = (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by
      fin_cases i
      · exact hhom0.totalDegree hne0
      · exact hhom1.totalDegree hne1
    have hrec : vecRecessionPoly fPoly = fPoly := by
      funext i
      fin_cases i
      · exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom0 hne0
      · exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom1 hne1
    have h0_weak : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly fPoly) := by
      rw [hK_cone, mem_weakParetoSolSet_iff]
      refine ⟨by simp, fun x _ ↦ ⟨1, ?_⟩⟩
      simp only [evalVecPoly_apply, hrec, fPoly, Matrix.cons_val_one, Matrix.cons_val_zero,
        map_pow, MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg (x 1)
    have hd1 : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by
      fin_cases i <;> decide
    have hsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly fPoly) = {0} :=
      ((isStronglyRegular_iff_empty_or_singleton_zero ⟨0, by simp⟩
        (fun i ↦ (hdeg i).symm ▸ hd1 i)).mp hK_sreg).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, h0_weak⟩)
    let f : VecPolySpace 2 ![2, 2] := ofVecPoly fPoly (fun i ↦ (hdeg i).le)
    have hfdeg : ∀ i : Fin 2, (toVecPoly f i).totalDegree = (![2, 2] : Fin 2 → ℕ) i := by
      simpa only [f, toVecPoly_ofVecPoly] using hdeg
    have hfsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) = {0} := by
      simpa only [f, toVecPoly_ofVecPoly] using hsol
    have hf_sreg : f ∈ stronglyRegularFamily K ![2, 2] :=
      mem_stronglyRegularFamily_iff.mpr
        ⟨hfdeg, by simpa only [f, toVecPoly_ofVecPoly] using hK_sreg⟩
    exact ⟨f, hf_sreg, stronglyRegularFamily_subset_weaklyRegularFamily K ![2, 2] hf_sreg, hfsol,
      eventually_weakParetoSolSet_asymptoticCone_eq_singleton_zero hd1 hfdeg hfsol⟩
  · obtain ⟨_, hrec0, hrec1, _, hempty⟩ := example_emptyex_weakParetoSolSet_eq_empty
    let fPoly' : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.C 3 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 +
        MvPolynomial.C 1,
      -(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 - MvPolynomial.C 1]
    have hdeg' : ∀ i : Fin 2, (fPoly' i).totalDegree = (![3, 2] : Fin 2 → ℕ) i := fun i ↦ by
      rw [← totalDegree_vecRecessionPoly fPoly' i]
      fin_cases i
      · change (vecRecessionPoly fPoly' 0).totalDegree = 3
        rw [show vecRecessionPoly fPoly' 0 = _ from hrec0]
        have hhom : (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) ℝ).IsHomogeneous 3 :=
          (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 3).sub
            ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).mul
              (MvPolynomial.isHomogeneous_X ℝ 1))
        have hne : (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) ℝ) ≠ 0 := fun h0 ↦ by
          have he := congrArg (MvPolynomial.eval (![(1 : ℝ), 2])) h0
          simp at he
          norm_num at he
        exact hhom.totalDegree hne
      · change (vecRecessionPoly fPoly' 1).totalDegree = 2
        rw [show vecRecessionPoly fPoly' 1 = _ from hrec1]
        have hhom : (-(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
          (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2).neg.sub
            ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1))
        have hne : (-(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) ℝ) ≠ 0 := fun h0 ↦ by
          have he := congrArg (MvPolynomial.eval (![(1 : ℝ), 2])) h0
          simp at he
          norm_num at he
        exact hhom.totalDegree hne
    have hd1' : ∀ i : Fin 2, 1 ≤ (![3, 2] : Fin 2 → ℕ) i := fun i ↦ by
      fin_cases i <;> decide
    let f' : VecPolySpace 2 ![3, 2] := ofVecPoly fPoly' (fun i ↦ (hdeg' i).le)
    have hfdeg' : ∀ i : Fin 2, (toVecPoly f' i).totalDegree = (![3, 2] : Fin 2 → ℕ) i := by
      simpa only [f', toVecPoly_ofVecPoly] using hdeg'
    have hfempty' :
        weakParetoSolSet (asymptoticCone ℝ K') (vecRecessionPoly (toVecPoly f')) = ∅ := by
      simpa only [f', toVecPoly_ofVecPoly] using hempty
    have hf_sreg' : f' ∈ stronglyRegularFamily K' ![3, 2] :=
      mem_stronglyRegularFamily_iff.mpr
        ⟨hfdeg', isStronglyRegular_iff.mpr (hfempty'.symm ▸ Bornology.isBounded_empty)⟩
    exact ⟨f', hf_sreg', hfempty',
      eventually_weakParetoSolSet_asymptoticCone_eq_empty hd1' hfdeg' hfempty'⟩

end NonVacuityWitness

end Papers.arxiv_2101_03739
