module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.HalfSlabBounds
public import Papers.arxiv_2108_10025.SlabRenormalization

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Critical Extinction, Half-Slab Convergence, and Full-Space Thresholds (Section 3)

This module formalizes all remaining main results in Section 3 of Pinaki Mandal and Souvik Roy,
*"On percolation in a generalized backbend process"*, `arXiv:2108.10025v1`:
- **Theorem 3.2** (`bccTheta_critProb_halfSpace_eq_zero`): zero survival probability at
  criticality $\theta^{\tilde{\beta}}_{\mathbb{H}}(p^{\tilde{\beta}}_c(\mathbb{H})) = 0$ for any
  $\tilde{\beta}$ that is $k$-cyclic in the limit from below ($d \ge 2$).
- **Claim 3.1** (`bccTheta_halfSpace_pos_of_fullSpace_pos`): under $k$-cyclicity and the unit-step
  bound $\beta_{i+1} \le \beta_i + 1$, full-space percolation $\theta^\beta_{\mathbb{V}}(p) > 0$
  implies half-space percolation $\theta^\beta_{\mathbb{H}}(p) > 0$.
- **Theorem 3.3** (`bccCritProb_eq_of_convergesFromBelowToKCyclic_full_halfSpace`,
  `bccTheta_critProb_fullSpace_eq_zero`): equality of full-space and half-space critical
  thresholds $p^{\tilde{\beta}}_c(\mathbb{V}) = p^{\tilde{\beta}}_c(\mathbb{H})$ and zero
  critical survival $\theta^{\tilde{\beta}}_{\mathbb{V}}(p^{\tilde{\beta}}_c(\mathbb{V})) = 0$.
- **Theorem 3.5** (`tendsto_bccCritProb_halfSlab_halfSpace`): convergence of $e$-dimensional
  half-slab critical probabilities $\lim_{l \to \infty} p^{\tilde{\beta}}_c(\mathbb{Q}_l^e) =
  p^{\tilde{\beta}}_c(\mathbb{H})$ for $d \ge 3$ and $e \ge 2$ (in particular $2 \le e \le d - 1$).
- **Note 3.2 & Example 3.2** (`tendsto_bccCritProb_halfSlab_two_of_convergesToKCyclic`,
  `tendsto_bccCritProb_ex31Seq_halfSlab_two`,
  `not_tendsto_bccCritProb_ex31Seq_halfSlab_two_of_sep`):
  without from-below convergence, $p^{\tilde{\beta}}_c(\mathbb{Q}_l^2) \to p^\beta_c(\mathbb{H})$,
  so convergence to $p^{\tilde{\beta}}_c(\mathbb{H})$ can fail on `ex31Seq`.
- `nonvacuity_witness`: concrete non-vacuity verification of the standing hypotheses.

## Main declarations

- `bccTheta_critProb_halfSpace_eq_zero`: Theorem 3.2.
- `bccTheta_halfSpace_pos_of_fullSpace_pos`: Claim 3.1.
- `bccCritProb_eq_of_convergesFromBelowToKCyclic_full_halfSpace`,
  `bccTheta_critProb_fullSpace_eq_zero`: Theorem 3.3(i)–(ii).
- `tendsto_bccCritProb_halfSlab_halfSpace`: Theorem 3.5.
- `tendsto_bccCritProb_halfSlab_two_of_convergesToKCyclic`: Note 3.2.
- `tendsto_bccCritProb_ex31Seq_halfSlab_two`,
  `not_tendsto_bccCritProb_ex31Seq_halfSlab_two_of_sep`: Example 3.2.
- `nonvacuity_witness`: joint standing-hypothesis witness.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{theorem no percolation at half space}`: `bccTheta_critProb_halfSpace_eq_zero`.
- `\label{claim equalilty of percolation probablity cycle}`:
  `bccTheta_halfSpace_pos_of_fullSpace_pos`.
- `\label{theorem on full space}`:
  `bccCritProb_eq_of_convergesFromBelowToKCyclic_full_halfSpace`,
  `bccTheta_critProb_fullSpace_eq_zero`.
- `\label{theorem limiting value of half slabs}`: `tendsto_bccCritProb_halfSlab_halfSpace`.
- `\label{note counter for not limiting}`:
  `tendsto_bccCritProb_halfSlab_two_of_convergesToKCyclic`.
- `\label{example counter for limiting}`:
  `tendsto_bccCritProb_ex31Seq_halfSlab_two`,
  `not_tendsto_bccCritProb_ex31Seq_halfSlab_two_of_sep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Critical Extinction on the Half-Space (Theorem 3.2) -/

section Theorem32

/-- **Theorem 3.2**: for $d \ge 2$, if
$\tilde{\beta}$ is $k$-cyclic in the limit from below, then
$\theta^{\tilde{\beta}}_{\mathbb{H}}(p^{\tilde{\beta}}_c(\mathbb{H})) = 0$. -/
theorem bccTheta_critProb_halfSpace_eq_zero {d k : ℕ} (hd : 2 ≤ d)
    {βtilde : BackbendSeq} (hlim : IsKCyclicInLimitFromBelow k βtilde) :
    bccTheta d βtilde (bccHalfSpace d)
      ⟨bccCritProb d βtilde (bccHalfSpace d), bccCritProb_mem_Icc _ _ _⟩ = 0 := by
  obtain ⟨β, hconv⟩ := isKCyclicInLimitFromBelow_iff.mp hlim
  have hcyc : IsKCyclic k β :=
    (convergesToKCyclic_iff.mp (convergesFromBelowToKCyclic_iff.mp hconv).1).1
  let pc : unitInterval := ⟨bccCritProb d βtilde (bccHalfSpace d), bccCritProb_mem_Icc _ _ _⟩
  by_contra hne
  have hpos_tilde : 0 < bccTheta d βtilde (bccHalfSpace d) pc :=
    lt_of_le_of_ne (bccTheta_nonneg _ _ _ _) (Ne.symm hne)
  have hpos_beta : 0 < bccTheta d β (bccHalfSpace d) pc :=
    (bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace hd hconv pc).mp hpos_tilde
  have hp_eq : (pc : ℝ) = bccCritProb d β (bccHalfSpace d) :=
    bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSpace hd hconv
  have hp1 : (pc : ℝ) < 1 := hp_eq ▸ bccCritProb_halfSpace_lt_one hd β
  obtain ⟨l, _, δ, hδ0, hδp, hq⟩ := exists_halfSlab_two_theta_pos_lt hd hcyc hp1 hpos_beta
  let q : unitInterval := ⟨(pc : ℝ) - δ, by linarith, by have := pc.2.2; linarith⟩
  have hq_slab : 0 < bccTheta d β (bccHalfSlab d 2 l) q := hq q rfl
  have hq_half : 0 < bccTheta d β (bccHalfSpace d) q :=
    hq_slab.trans_le (bccTheta_mono_set d β (bccHalfSlab_subset_bccHalfSpace d 2 l) q)
  have hq_tilde : 0 < bccTheta d βtilde (bccHalfSpace d) q :=
    (bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace hd hconv q).mpr hq_half
  have hq_lt : (q : ℝ) < bccCritProb d βtilde (bccHalfSpace d) := by
    change (pc : ℝ) - δ < (pc : ℝ)
    linarith
  exact hq_tilde.ne' (bccTheta_eq_zero_of_lt_bccCritProb hq_lt)

end Theorem32

/-! ### 2. Full-Space to Half-Space Reduction and Theorem 3.3 -/

section Claim31AndTheorem33

private lemma bccLastCoord_mem_bccVertZigzagPath_le {d m : ℕ} (hd : 1 ≤ d) {u : BCCVertex d}
    (hu : u ∈ bccVertZigzagPath d m) : bccLastCoord d u ≤ 2 * (m : ℤ) := by
  have hzz := isBackbendPathFromTo_bccVertZigzagPath (e := 1) (l := 1) hd le_rfl le_rfl m
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  by_cases hj_lt : j < (bccVertZigzagPath d m).length - 1
  · exact (hzz.2 j hj_lt).2.le
  · have hne : bccVertZigzagPath d m ≠ [] :=
      (isBCCPath_iff.mp (isBackbendPathFromTo_iff.mp hzz.1).2.1).1
    have hlast_eq : (bccVertZigzagPath d m).getLast hne = bccVertTarget d m := by
      have hgl := (isBackbendPathFromTo_iff.mp hzz.1).2.2.2.1
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hgl
      exact hgl
    have hget_last : (bccVertZigzagPath d m)[j]'hj = (bccVertZigzagPath d m).getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hget_last, hlast_eq, bccLastCoord_bccVertTarget hd m]

/-- **Claim 3.1**: if $\beta$ is
$k$-cyclic and satisfies $\beta_{i+1} \le \beta_i + 1$, then $\theta^\beta_{\mathbb{V}}(p) > 0$
implies $\theta^\beta_{\mathbb{H}}(p) > 0$. -/
theorem bccTheta_halfSpace_pos_of_fullSpace_pos {d k : ℕ} (hd : 1 ≤ d) {β : BackbendSeq}
    (hcyc : IsKCyclic k β) (hstep : HasStepBound k β) {p : unitInterval}
    (hpos : 0 < bccTheta d β Set.univ p) :
    0 < bccTheta d β (bccHalfSpace d) p := by
  classical
  have hp0 : 0 < (p : ℝ) := by
    refine lt_of_le_of_ne p.2.1 fun h ↦ ?_
    have hpz : p = 0 := Subtype.ext h.symm
    rw [hpz, bccTheta_zero] at hpos
    exact lt_irrefl _ hpos
  let μ := (bccGraph d).bondMeasure p
  let m : ℕ := k * (kCyclicMax k β + 1)
  have hm_max : kCyclicMax k β ≤ m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcyc.pos)
  let yStar : BCCVertex d := bccVertTarget d m
  let π₁ : List (BCCVertex d) := bccVertZigzagPath d m
  let E₁ : Set (BCCBondConfig d) := {ω | IsOpenBCCPath ω (bccHalfSpace d) π₁}
  let E₂ : Set (BCCBondConfig d) := {ω | (bccBackbendCluster ω β Set.univ {yStar}).Infinite}
  have hE₁_meas : MeasurableSet E₁ := by
    have hdep : DependsOnEdges (bccInducedEdges π₁.toFinset : Set (bccGraph d).edgeSet) E₁ := by
      rw [dependsOnEdges_def]
      intro ω₁ ω₂ heq
      simp only [E₁, Set.mem_ofPred_eq, isOpenBCCPath_iff, List.isChain_iff_getElem]
      refine and_congr_right fun hpath ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
      have hpath' := isBCCPath_iff.mp hpath
      have hadj : (bccGraph d).Adj π₁[i] π₁[i + 1] := List.IsChain.getElem hpath'.2.2.2 i hi
      have he : (⟨s(π₁[i], π₁[i + 1]), (bccGraph d).mem_edgeSet.mpr hadj⟩ :
          (bccGraph d).edgeSet) ∈ bccInducedEdges π₁.toFinset :=
        (mem_bccInducedEdges_iff hadj).mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem _),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩
      rw [bondOpenGraph_adj, bondOpenGraph_adj]
      exact exists_congr fun _ ↦ by rw [heq _ he]
    exact (continuous_bondMeasure_real_of_dependsOnEdges_finset _ hdep).1
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_infinite_bccBackbendCluster β Set.univ {yStar}
  have hE₁_upper : IsUpperSet E₁ := fun _ _ hle hω ↦ IsOpenBCCPath.mono_config hle hω
  have hE₂_upper : IsUpperSet E₂ := isUpperSet_infinite_bccBackbendCluster β Set.univ {yStar}
  have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet
    (fun _ : (bccGraph d).edgeSet ↦ p) hE₁_upper hE₂_upper hE₁_meas hE₂_meas
  rw [← bernoulliHomMeasure_def, ← bondMeasure_def] at hfkg
  have hE₁_prob : μ.real E₁ = (p : ℝ) ^ (2 * m) := by
    have hE₁_eq : E₁ = {ω | IsOpenBCCPath ω (bccHalfSlab d d 1) π₁} := by
      rw [bccHalfSlab_self d 1]
    rw [hE₁_eq]
    exact bondMeasure_real_isOpenBCCPath_bccVertZigzagPath hd hd le_rfl m p
  have hE₂_prob : μ.real E₂ = bccTheta d β Set.univ p := by
    have htr := bondMeasure_real_infinite_bccBackbendCluster_translate_of_isKCyclic hcyc
      Set.univ ({0} : Set (BCCVertex d)) (fun _ hx ↦ by simp at hx; simp [hx])
      (v := yStar) (by rw [bccLastCoord_bccVertTarget hd m]; omega)
      ⟨2 * ((kCyclicMax k β + 1 : ℕ) : ℤ), by
        rw [bccLastCoord_bccVertTarget hd m]; simp [m]; ring⟩ p
    simpa [E₂, yStar, bccOriginCluster_def, bccTheta_def] using htr
  have hinter_pos : 0 < μ.real (E₁ ∩ E₂) := by
    have hmul : 0 < μ.real E₁ * μ.real E₂ := by
      rw [hE₁_prob, hE₂_prob]
      exact mul_pos (pow_pos hp0 _) hpos
    exact hmul.trans_le hfkg
  have hsub : E₁ ∩ E₂ ⊆ {ω | (bccOriginCluster ω β (bccHalfSpace d)).Infinite} := by
    rintro ω ⟨h₁, h₂⟩
    obtain ⟨v, hv, x, hray⟩ :=
      (infinite_bccBackbendCluster_iff_exists_ray (Set.finite_singleton yStar)).mp h₂
    rw [Set.mem_singleton_iff] at hv
    subst v
    have hzz := (isBackbendPathFromTo_bccVertZigzagPath (e := d) (l := 1) hd hd le_rfl m).1
    rw [bccHalfSlab_self d 1] at hzz
    have hzz' := isBackbendPathFromTo_iff.mp hzz
    have hπ₁_path := isBCCPath_iff.mp hzz'.2.1
    have hx0 : x 0 = yStar := (isInfOpenBackbendRay_iff.mp hray).1
    have hyStar_mem : yStar ∈ π₁ := List.mem_of_getLast? hzz'.2.2.2.1
    let F : Finset ℕ := π₁.toFinset.preimage x fun _ _ _ _ heq ↦ hray.injective heq
    have h0_mem : 0 ∈ F := Finset.mem_preimage.mpr (List.mem_toFinset.mpr (hx0 ▸ hyStar_mem))
    have hF_ne : F.Nonempty := ⟨0, h0_mem⟩
    let j₀ : ℕ := F.max' hF_ne
    have hj₀_mem : x j₀ ∈ π₁ :=
      List.mem_toFinset.mp (Finset.mem_preimage.mp (Finset.max'_mem F hF_ne))
    have hj₀_max : ∀ j : ℕ, x j ∈ π₁ → j ≤ j₀ := fun j hj ↦
      Finset.le_max' F j (Finset.mem_preimage.mpr (List.mem_toFinset.mpr hj))
    obtain ⟨i₀, hi₀, hmatch⟩ := List.getElem_of_mem hj₀_mem
    have hx_nonneg : ∀ r : ℕ, 0 ≤ bccLastCoord d (x r) := fun r ↦ by
      let πr : List (BCCVertex d) := List.ofFn fun i : Fin (r + 1) ↦ x i
      have hπr := (isInfOpenBackbendRay_iff.mp hray).2 r
      change IsOpenBackbendPathFromTo ω β Set.univ yStar (x r) πr at hπr
      have hπr_b := isBackbendPathFromTo_iff.mp (isOpenBackbendPathFromTo_iff.mp hπr).1
      have hπr_ne : πr ≠ [] := (isBCCPath_iff.mp hπr_b.2.1).1
      have hπr_len : πr.length = r + 1 := List.length_ofFn
      have hr_len : r < πr.length := by rw [hπr_len]; exact Nat.lt_succ_self r
      have hrec_ge : 2 * (m : ℤ) ≤ bccRecordLevel πr r := by
        have hx0' : bccVertTarget d m = x 0 := hx0.symm
        rw [← bccLastCoord_bccVertTarget hd m, hx0']
        refine (le_bccRecordLevel_iff hπr_ne).mpr
          ⟨0, by rw [hπr_len]; omega, Nat.zero_le r, ?_⟩
        dsimp only [πr]; rw [List.getElem_ofFn]
      have hret := hπr_b.2.2.2.2 r hr_len
      have hget_r : πr[r]'hr_len = x r := by dsimp only [πr]; rw [List.getElem_ofFn]
      rw [hget_r] at hret
      have htop := hcyc.ne_top (bccRecordLevel πr r).toNat
      rw [← ENat.natCast_toNat htop, Nat.cast_le, Int.toNat_le] at hret
      have hmax := hcyc.toNat_le_kCyclicMax (bccRecordLevel πr r).toNat
      omega
    have htail_mem : Set.range (fun n : ℕ ↦ x (j₀ + n)) ⊆
        bccOriginCluster ω β (bccHalfSpace d) := by
      rintro _ ⟨n, rfl⟩
      rw [mem_bccOriginCluster_iff]
      let L : List (BCCVertex d) := π₁.take (i₀ + 1)
      let R : List (BCCVertex d) := List.ofFn fun t : Fin n ↦ x (j₀ + 1 + t.1)
      let π : List (BCCVertex d) := L ++ R
      have hL_len : L.length = i₀ + 1 := by simp [L, Nat.min_eq_left (Nat.succ_le_of_lt hi₀)]
      have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hL_pre : L <+: π₁ := List.take_prefix _ _
      have hL_last : L.getLast hL_ne = π₁[i₀] := by
        rw [List.getLast_eq_getElem]; simp [L, hL_len]
      have hR_len : R.length = n := List.length_ofFn
      let π₂ : List (BCCVertex d) := List.ofFn fun i : Fin (j₀ + n + 1) ↦ x i
      have hπ₂ := (isInfOpenBackbendRay_iff.mp hray).2 (j₀ + n)
      change IsOpenBackbendPathFromTo ω β Set.univ yStar (x (j₀ + n)) π₂ at hπ₂
      have hπ₂_o := isOpenBackbendPathFromTo_iff.mp hπ₂
      have hπ₂_b := isBackbendPathFromTo_iff.mp hπ₂_o.1
      have hπ₂_c := isOpenBCCPath_iff.mp hπ₂_o.2
      have hπ₂_len : π₂.length = j₀ + n + 1 := List.length_ofFn
      have hπ₂_eq : π₂ = (List.ofFn fun i : Fin (j₀ + 1) ↦ x i) ++ R := by
        refine List.ext_getElem
          (by rw [hπ₂_len, List.length_append, List.length_ofFn, hR_len]; omega)
          fun r hr1 hr2 ↦ ?_
        have hr1' : r < j₀ + n + 1 := hπ₂_len ▸ hr1
        by_cases hrj : r < j₀ + 1
        · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hrj)]
          dsimp only [π₂]; rw [List.getElem_ofFn, List.getElem_ofFn]
        · have hpre_len : (List.ofFn fun i : Fin (j₀ + 1) ↦ x i).length = j₀ + 1 :=
            List.length_ofFn
          rw [List.getElem_append_right (by rw [hpre_len]; omega)]
          dsimp only [π₂, R]; rw [List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg x (by dsimp only; omega)
      have hR_suf : R <:+ π₂ := ⟨_, hπ₂_eq.symm⟩
      have hdisj : ∀ u ∈ L, u ∉ R := fun u huL huR ↦ by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem huR
        have ht' : t < n := hR_len ▸ ht
        have hget : R[t]'ht = x (j₀ + 1 + t) := by
          dsimp only [R]; rw [List.getElem_ofFn]
        have hmem_pi1 : x (j₀ + 1 + t) ∈ π₁ := hget ▸ List.mem_of_mem_take huL
        have := hj₀_max (j₀ + 1 + t) hmem_pi1
        omega
      have hopen_chain : π.IsChain ((bccGraph d).bondOpenGraph ω).Adj := by
        have h1' : π₁.IsChain ((bccGraph d).bondOpenGraph ω).Adj := (isOpenBCCPath_iff.mp h₁).2
        have hL_ch : L.IsChain ((bccGraph d).bondOpenGraph ω).Adj := by
          obtain ⟨L', hL'⟩ := hL_pre
          rw [← hL'] at h1'
          exact (List.isChain_append.mp h1').1
        have hR_ch : R.IsChain ((bccGraph d).bondOpenGraph ω).Adj := by
          obtain ⟨R', hR'⟩ := hR_suf
          have h2' : π₂.IsChain ((bccGraph d).bondOpenGraph ω).Adj := hπ₂_c.2
          rw [← hR'] at h2'
          exact (List.isChain_append.mp h2').2.1
        refine List.isChain_append.mpr ⟨hL_ch, hR_ch, fun a ha b hb ↦ ?_⟩
        simp only [List.getLast?_eq_some_getLast hL_ne, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hR_ne : R ≠ [] := fun h ↦ by simp [h] at hb
        have hn_pos : 0 < n := by rw [← List.length_pos_iff, hR_len] at hR_ne; exact hR_ne
        have hget_R0 : R[0]'(by rw [hR_len]; exact hn_pos) = x (j₀ + 1) := by
          dsimp only [R]; rw [List.getElem_ofFn]; simp
        have hb_eq : b = x (j₀ + 1) := by
          cases hR : R with
          | nil => exact False.elim (hR_ne hR)
          | cons c cs =>
            simp only [hR, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb
            have h0 : R[0]'(by rw [hR]; simp) = c := by simp [hR]
            exact h0.symm.trans hget_R0
        have hπ₂_ch : π₂.IsChain ((bccGraph d).bondOpenGraph ω).Adj := hπ₂_c.2
        have hadj_orig := List.IsChain.getElem hπ₂_ch j₀ (by rw [hπ₂_len]; omega)
        have hget1 : π₂[j₀]'(by rw [hπ₂_len]; omega) = x j₀ := by
          dsimp only [π₂]; rw [List.getElem_ofFn]
        have hget2 : π₂[j₀ + 1]'(by rw [hπ₂_len]; omega) = x (j₀ + 1) := by
          dsimp only [π₂]; rw [List.getElem_ofFn]
        rw [hL_last, hmatch, hb_eq, ← hget1, ← hget2]
        exact hadj_orig
      have hL_nd : L.Nodup := hπ₁_path.2.1.sublist (List.take_sublist _ _)
      have hR_nd : R.Nodup := by
        dsimp only [R]
        rw [List.nodup_ofFn]
        intro a b hab
        exact Fin.ext (by have := hray.injective hab; omega)
      have hpath : IsBCCPath (bccHalfSpace d) π := isBCCPath_iff.mpr
        ⟨List.append_ne_nil_of_left_ne_nil hL_ne R,
          List.nodup_append.mpr ⟨hL_nd, hR_nd, fun a ha b hb hab ↦ hdisj a ha (hab ▸ hb)⟩,
          fun u hu ↦ (List.mem_append.mp hu).elim
            (fun h ↦ hπ₁_path.2.2.1 u (List.mem_of_mem_take h))
            (fun h ↦ by
              obtain ⟨t, _, rfl⟩ := List.mem_ofFn.mp h
              exact mem_bccHalfSpace_iff.mpr (hx_nonneg _)),
          hopen_chain.imp fun _ _ h ↦ ((bondOpenGraph_adj _ _ _ _).mp h).1⟩
      have hhead : π.head? = some 0 := by
        rw [List.head?_append_of_ne_nil L hL_ne]
        obtain ⟨L', hL'⟩ := hL_pre
        have hh : L.head? = π₁.head? := by rw [← hL', List.head?_append_of_ne_nil _ hL_ne]
        rw [hh, hzz'.2.2.1]
      have hlast : π.getLast? = some (x (j₀ + n)) := by
        by_cases hn0 : n = 0
        · subst hn0
          have hR_nil : R = [] := by simp [R]
          simp only [π, hR_nil, List.append_nil, add_zero]
          rw [List.getLast?_eq_some_getLast hL_ne, hL_last, hmatch]
        · have hR_ne : R ≠ [] := List.ne_nil_of_length_pos (by rw [hR_len]; omega)
          rw [List.getLast?_append_of_ne_nil L hR_ne, List.getLast?_eq_some_getLast hR_ne,
            List.getLast_eq_getElem]
          have hget : R[R.length - 1] = x (j₀ + n) := by
            have hR_len' : (List.ofFn fun t : Fin n ↦ x (j₀ + 1 + t.1)).length = n :=
              List.length_ofFn
            dsimp only [R]; rw [List.getElem_ofFn]; exact congrArg x (by dsimp only; omega)
          rw [hget]
      refine ⟨π, isOpenBackbendPathFromTo_iff.mpr
        ⟨isBackbendPathFromTo_iff.mpr ⟨by simp, hpath, hhead, hlast, fun i hi ↦ ?_⟩,
          isOpenBCCPath_iff.mpr ⟨hpath, hopen_chain⟩⟩⟩
      by_cases hiL : i < L.length
      · have hi_pi1 : i < π₁.length := hiL.trans_le hL_pre.length_le
        rw [bccRecordLevel_append_of_lt R hiL, ← bccRecordLevel_of_isPrefix hL_pre hiL,
          List.getElem_append_left hiL, List.getElem_take]
        exact (hzz'.2.2.2.2 i hi_pi1).trans (orientedBackbend_le β _)
      · let t : ℕ := i - L.length
        have ht : t < n := by rw [List.length_append, hR_len] at hi; omega
        have hπi : π[i] = x (j₀ + 1 + t) := by
          rw [List.getElem_append_right (by omega)]
          dsimp only [R]; rw [List.getElem_ofFn]
        have hπ₂_i : π₂[j₀ + 1 + t]'(by rw [hπ₂_len]; omega) = x (j₀ + 1 + t) := by
          dsimp only [π₂]; rw [List.getElem_ofFn]
        have hrec_nonneg : 0 ≤ bccRecordLevel π i :=
          bccRecordLevel_nonneg hhead (by simp) i
        have hrec_le : bccRecordLevel π i ≤ bccRecordLevel π₂ (j₀ + 1 + t) := by
          refine (bccRecordLevel_le_iff (isBCCPath_iff.mp hpath).1).mpr fun r hr hri ↦ ?_
          by_cases hrL : r < L.length
          · have hr_pi1 : r < π₁.length := hrL.trans_le hL_pre.length_le
            rw [List.getElem_append_left hrL, List.getElem_take]
            have hmem_pi1 : π₁[r]'hr_pi1 ∈ π₁ := List.getElem_mem _
            have hle2m := bccLastCoord_mem_bccVertZigzagPath_le hd hmem_pi1
            have h0_rec : 2 * (m : ℤ) ≤ bccRecordLevel π₂ (j₀ + 1 + t) := by
              have hx0' : bccVertTarget d m = x 0 := hx0.symm
              rw [← bccLastCoord_bccVertTarget hd m, hx0']
              refine (le_bccRecordLevel_iff (isBCCPath_iff.mp hπ₂_b.2.1).1).mpr
                ⟨0, by rw [hπ₂_len]; omega, Nat.zero_le _, ?_⟩
              dsimp only [π₂]; rw [List.getElem_ofFn]
            exact hle2m.trans h0_rec
          · have hrR : r - L.length ≤ t := by omega
            have hget_r : π[r] = x (j₀ + 1 + (r - L.length)) := by
              rw [List.getElem_append_right (by omega)]
              dsimp only [R]; rw [List.getElem_ofFn]
            rw [hget_r]
            refine (le_bccRecordLevel_iff (isBCCPath_iff.mp hπ₂_b.2.1).1).mpr
              ⟨j₀ + 1 + (r - L.length), by rw [hπ₂_len]; omega, by omega, ?_⟩
            dsimp only [π₂]; rw [List.getElem_ofFn]
        have h_a_le_b : (bccRecordLevel π i).toNat ≤ (bccRecordLevel π₂ (j₀ + 1 + t)).toNat := by
          omega
        have hmono := hstep.sub_toNat_mono hcyc h_a_le_b
        have hret_b := hπ₂_b.2.2.2.2 (j₀ + 1 + t) (by rw [hπ₂_len]; omega)
        rw [hπ₂_i] at hret_b
        have htop_b := hcyc.ne_top (bccRecordLevel π₂ (j₀ + 1 + t)).toNat
        rw [← ENat.natCast_toNat htop_b, Nat.cast_le, Int.toNat_le] at hret_b
        have htop_a := hcyc.ne_top (bccRecordLevel π i).toNat
        have h0_b : 0 ≤ bccRecordLevel π₂ (j₀ + 1 + t) :=
          bccRecordLevel_nonneg hπ₂_b.2.2.1
            (by rw [bccLastCoord_bccVertTarget hd m]; omega) _
        have hcast_a : ((bccRecordLevel π i).toNat : ℤ) = bccRecordLevel π i :=
          Int.toNat_of_nonneg hrec_nonneg
        have hcast_b : ((bccRecordLevel π₂ (j₀ + 1 + t)).toNat : ℤ) =
            bccRecordLevel π₂ (j₀ + 1 + t) :=
          Int.toNat_of_nonneg h0_b
        have hle_z : bccRecordLevel π i - ((β (bccRecordLevel π i).toNat).toNat : ℤ) ≤
            bccLastCoord d π[i] := by
          rw [hπi]; omega
        rw [← ENat.natCast_toNat htop_a, Nat.cast_le, Int.toNat_le]
        omega
    exact (Set.infinite_range_of_injective
      (fun a b hab ↦ add_right_injective j₀ (hray.injective hab))).mono htail_mem
  rw [bccTheta_def]
  exact hinter_pos.trans_le (measureReal_mono hsub (measure_ne_top _ _))

/-- **Theorem 3.3(i)**: for $d \ge 2$, if
$\tilde{\beta}$ converges from below to a $k$-cyclic backbend sequence $\beta$ satisfying
$\beta_{i+1} \le \beta_i + 1$, then
$p^{\tilde{\beta}}_c(\mathbb{V}) = p^{\tilde{\beta}}_c(\mathbb{H})$. -/
theorem bccCritProb_eq_of_convergesFromBelowToKCyclic_full_halfSpace {d k : ℕ} (hd : 2 ≤ d)
    {βtilde β : BackbendSeq} (hconv : ConvergesFromBelowToKCyclic k βtilde β)
    (hstep : HasStepBound k β) :
    bccCritProb d βtilde Set.univ = bccCritProb d βtilde (bccHalfSpace d) := by
  have hcyc : IsKCyclic k β :=
    (convergesToKCyclic_iff.mp (convergesFromBelowToKCyclic_iff.mp hconv).1).1
  refine le_antisymm (bccCritProb_anti_set d βtilde (Set.subset_univ _)) ?_
  rw [bccCritProb_def, bccCritProb_def]
  refine csSup_le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _))
    ⟨0, ⟨0, bccTheta_zero d βtilde (bccHalfSpace d), rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q, ?_, rfl⟩
  by_contra hne
  have hpos_full : 0 < bccTheta d βtilde Set.univ q :=
    lt_of_le_of_ne (bccTheta_nonneg _ _ _ _) (Ne.symm hne)
  have hpos_beta_full : 0 < bccTheta d β Set.univ q :=
    hpos_full.trans_le (bccTheta_mono_seq d hconv.le Set.univ q)
  have hpos_beta_half : 0 < bccTheta d β (bccHalfSpace d) q :=
    bccTheta_halfSpace_pos_of_fullSpace_pos (by omega) hcyc hstep hpos_beta_full
  have hpos_tilde_half : 0 < bccTheta d βtilde (bccHalfSpace d) q :=
    (bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace hd hconv q).mpr hpos_beta_half
  exact hpos_tilde_half.ne' hq

/-- **Theorem 3.3(ii)**: under the hypotheses of Theorem
3.3(i), full-space percolation vanishes at criticality:
$\theta^{\tilde{\beta}}_{\mathbb{V}}(p^{\tilde{\beta}}_c(\mathbb{V})) = 0$. -/
theorem bccTheta_critProb_fullSpace_eq_zero {d k : ℕ} (hd : 2 ≤ d)
    {βtilde β : BackbendSeq} (hconv : ConvergesFromBelowToKCyclic k βtilde β)
    (hstep : HasStepBound k β) :
    bccTheta d βtilde Set.univ
      ⟨bccCritProb d βtilde Set.univ, bccCritProb_mem_Icc _ _ _⟩ = 0 := by
  have hcyc : IsKCyclic k β :=
    (convergesToKCyclic_iff.mp (convergesFromBelowToKCyclic_iff.mp hconv).1).1
  have hcrit_eq : bccCritProb d βtilde Set.univ = bccCritProb d βtilde (bccHalfSpace d) :=
    bccCritProb_eq_of_convergesFromBelowToKCyclic_full_halfSpace hd hconv hstep
  let pc_full : unitInterval := ⟨bccCritProb d βtilde Set.univ, bccCritProb_mem_Icc _ _ _⟩
  let pc_half : unitInterval :=
    ⟨bccCritProb d βtilde (bccHalfSpace d), bccCritProb_mem_Icc _ _ _⟩
  have hpc : pc_full = pc_half := Subtype.ext hcrit_eq
  by_contra hne
  have hpos_full : 0 < bccTheta d βtilde Set.univ pc_full :=
    lt_of_le_of_ne (bccTheta_nonneg _ _ _ _) (Ne.symm hne)
  have hpos_beta_full : 0 < bccTheta d β Set.univ pc_full :=
    hpos_full.trans_le (bccTheta_mono_seq d hconv.le Set.univ pc_full)
  have hpos_beta_half : 0 < bccTheta d β (bccHalfSpace d) pc_full :=
    bccTheta_halfSpace_pos_of_fullSpace_pos (by omega) hcyc hstep hpos_beta_full
  have hpos_tilde_half : 0 < bccTheta d βtilde (bccHalfSpace d) pc_half := by
    rw [← hpc]
    exact (bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace hd hconv pc_full).mpr
      hpos_beta_half
  exact hpos_tilde_half.ne'
    (bccTheta_critProb_halfSpace_eq_zero hd (isKCyclicInLimitFromBelow_iff.mpr ⟨β, hconv⟩))

end Claim31AndTheorem33

/-! ### 3. Convergence of Half-Slab Critical Probabilities (Theorem 3.5, Note 3.2, Example 3.2) -/

section HalfSlabConvergenceAndExamples

/-- **Theorem 3.5**: for $d \ge 3$
and $e \ge 2$ (in particular $2 \le e \le d - 1$), if $\tilde{\beta}$ is $k$-cyclic in the limit
from below, then $p^{\tilde{\beta}}_c(\mathbb{Q}_l^e) \to p^{\tilde{\beta}}_c(\mathbb{H})$ as
$l \to \infty$. -/
theorem tendsto_bccCritProb_halfSlab_halfSpace {d e k : ℕ} (hd : 3 ≤ d) (he : 2 ≤ e)
    {βtilde : BackbendSeq} (hlim : IsKCyclicInLimitFromBelow k βtilde) :
    Tendsto (fun l : ℕ ↦ bccCritProb d βtilde (bccHalfSlab d e l)) atTop
      (𝓝 (bccCritProb d βtilde (bccHalfSpace d))) := by
  obtain ⟨β, hconv⟩ := isKCyclicInLimitFromBelow_iff.mp hlim
  have hcyc : IsKCyclic k β :=
    (convergesToKCyclic_iff.mp (convergesFromBelowToKCyclic_iff.mp hconv).1).1
  let pH : ℝ := bccCritProb d βtilde (bccHalfSpace d)
  have hpH_eq : pH = bccCritProb d β (bccHalfSpace d) :=
    bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSpace (by omega) hconv
  have hpH0 : 0 ≤ pH := bccCritProb_nonneg _ _ _
  have hpH1 : pH < 1 := hpH_eq ▸ bccCritProb_halfSpace_lt_one (by omega) β
  rw [Metric.tendsto_atTop]
  intro ε hε
  let p' : ℝ := (pH + min 1 (pH + ε)) / 2
  have hpH_lt_min : pH < min 1 (pH + ε) := lt_min hpH1 (by linarith)
  have hp'_gt : pH < p' := by dsimp [p']; linarith
  have hp'_lt1 : p' < 1 := by
    have hle : min 1 (pH + ε) ≤ 1 := min_le_left _ _
    dsimp [p']; linarith
  have hp'_lt_eps : p' < pH + ε := by
    have hle : min 1 (pH + ε) ≤ pH + ε := min_le_right _ _
    dsimp [p']; linarith
  have hp'_pos : 0 < p' := lt_of_le_of_lt hpH0 hp'_gt
  let p'_ui : unitInterval := ⟨p', hp'_pos.le, hp'_lt1.le⟩
  have hpos_beta : 0 < bccTheta d β (bccHalfSpace d) p'_ui :=
    bccTheta_pos_of_bccCritProb_lt (hpH_eq ▸ hp'_gt)
  obtain ⟨l₀, r₀, _, _, δ, hδ0, hδp, hq⟩ :=
    prop_percolation_at_smaller_probability (by omega : 2 ≤ d) hcyc hp'_pos hp'_lt1 hpos_beta
  let q : unitInterval := ⟨p' - δ, by linarith, by linarith⟩
  have hq_slab : 0 < bccTheta d β (bccHalfSlab d e (l₀ + r₀)) q :=
    bccTheta_halfSlab_add_pos_of_seedBox_infinite_pos he β q (hq q rfl)
  refine ⟨max 1 (l₀ + r₀), fun l hl ↦ ?_⟩
  have hl1 : 1 ≤ l := (le_max_left 1 (l₀ + r₀)).trans hl
  have hlr : l₀ + r₀ ≤ l := (le_max_right 1 (l₀ + r₀)).trans hl
  have hq_l : 0 < bccTheta d β (bccHalfSlab d e l) q :=
    hq_slab.trans_le (bccTheta_mono_set d β (bccHalfSlab_mono_width hlr) q)
  have hcrit_le : bccCritProb d β (bccHalfSlab d e l) ≤ (q : ℝ) :=
    bccCritProb_le_of_bccTheta_pos hq_l
  have hcrit_eq : bccCritProb d βtilde (bccHalfSlab d e l) = bccCritProb d β (bccHalfSlab d e l) :=
    bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSlab hd hl1 he hconv
  have hpH_le : pH ≤ bccCritProb d βtilde (bccHalfSlab d e l) :=
    bccCritProb_anti_set d βtilde (bccHalfSlab_subset_bccHalfSpace d e l)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpH_le)]
  have hq_lt : (q : ℝ) < pH + ε := by change p' - δ < pH + ε; linarith
  linarith

/-- **Note 3.2**: for $d \ge 3$, if
$\tilde{\beta}$ converges to a $k$-cyclic backbend sequence $\beta$ satisfying
$\beta_{i+1} \le \beta_i + 1$ (without requiring from-below convergence), then
$p^{\tilde{\beta}}_c(\mathbb{Q}_l^2) \to p^\beta_c(\mathbb{H})$ as $l \to \infty$. -/
theorem tendsto_bccCritProb_halfSlab_two_of_convergesToKCyclic {d k : ℕ} (hd : 3 ≤ d)
    {βtilde β : BackbendSeq} (hconv : ConvergesToKCyclic k βtilde β) (hstep : HasStepBound k β) :
    Tendsto (fun l : ℕ ↦ bccCritProb d βtilde (bccHalfSlab d 2 l)) atTop
      (𝓝 (bccCritProb d β (bccHalfSpace d))) := by
  have hlim : IsKCyclicInLimitFromBelow k β :=
    (convergesToKCyclic_iff.mp hconv).1.isKCyclicInLimitFromBelow
  have htop : Tendsto (fun l : ℕ ↦ bccCritProb d β (bccHalfSlab d 2 l)) atTop
      (𝓝 (bccCritProb d β (bccHalfSpace d))) :=
    tendsto_bccCritProb_halfSlab_halfSpace hd le_rfl hlim
  have h2mul : Tendsto (fun l : ℕ ↦ 2 * l) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hbot : Tendsto (fun l : ℕ ↦ bccCritProb d β (bccHalfSlab d 2 (2 * l))) atTop
      (𝓝 (bccCritProb d β (bccHalfSpace d))) :=
    htop.comp h2mul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (bccCritProb_halfSlab_two_bounds hd hl hconv hstep).1
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact (bccCritProb_halfSlab_two_bounds hd hl hconv hstep).2

private lemma hasStepBound_orientedBackbend : HasStepBound 1 orientedBackbend := by
  rw [hasStepBound_iff]
  intro _ _
  simp

/-- **Example 3.2 (half-slab limit)**: for
`ex31Seq` in dimension $3$, $p^{\tilde{\beta}}_c(\mathbb{Q}_l^2) \to p^0_c(\mathbb{H})$ as
$l \to \infty$. -/
theorem tendsto_bccCritProb_ex31Seq_halfSlab_two :
    Tendsto (fun l : ℕ ↦ bccCritProb 3 ex31Seq (bccHalfSlab 3 2 l)) atTop
      (𝓝 (bccOrientedCritProb 3 (bccHalfSpace 3))) := by
  rw [bccOrientedCritProb_def]
  exact tendsto_bccCritProb_halfSlab_two_of_convergesToKCyclic le_rfl
    convergesToKCyclic_ex31Seq hasStepBound_orientedBackbend

/-- **Example 3.2 (non-convergence to half-space critical point)**: under the cited
slab/oriented threshold
separation $p_c(\mathbb{S}_3) < p^0_c(\mathbb{H})$ in dimension $3$,
$p^{\tilde{\beta}}_c(\mathbb{Q}_l^2)$ does not converge to $p^{\tilde{\beta}}_c(\mathbb{H})$ on
`ex31Seq`. -/
theorem not_tendsto_bccCritProb_ex31Seq_halfSlab_two_of_sep
    (hsep : bccOrdinaryCritProb 3 (bccSlab 3 3) < bccOrientedCritProb 3 (bccHalfSpace 3)) :
    ¬Tendsto (fun l : ℕ ↦ bccCritProb 3 ex31Seq (bccHalfSlab 3 2 l)) atTop
      (𝓝 (bccCritProb 3 ex31Seq (bccHalfSpace 3))) := by
  intro htend
  have heq : bccOrientedCritProb 3 (bccHalfSpace 3) = bccCritProb 3 ex31Seq (bccHalfSpace 3) :=
    tendsto_nhds_unique tendsto_bccCritProb_ex31Seq_halfSlab_two htend
  have hlt := bccCritProb_ex31Seq_lt_orientedCritProb_of_sep hsep
  linarith

end HalfSlabConvergenceAndExamples

/-! ### 4. Joint Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

private def altBackbendSeq : BackbendSeq := fun n : ℕ ↦ ((n % 2 : ℕ) : ℕ∞)

/-- Concrete joint non-vacuity witness confirming consistency of the standing hypotheses
(`2 ≤ d`, `3 ≤ d`, `2 ≤ e`, `IsKCyclic`, `HasStepBound`, `ConvergesFromBelowToKCyclic`,
`IsKCyclicInLimitFromBelow`, and `ConvergesToKCyclic` without from-below convergence). -/
theorem nonvacuity_witness :
    (2 ≤ (3 : ℕ) ∧ 3 ≤ (3 : ℕ) ∧ 2 ≤ (2 : ℕ)) ∧
      (∃ βalt : BackbendSeq, IsKCyclic 2 βalt ∧ HasStepBound 2 βalt ∧
        IsKCyclicInLimitFromBelow 2 βalt) ∧
      (ConvergesFromBelowToKCyclic 1 orientedBackbend orientedBackbend ∧
        HasStepBound 1 orientedBackbend) ∧
      (ConvergesToKCyclic 1 ex31Seq orientedBackbend ∧
        ¬ConvergesFromBelowToKCyclic 1 ex31Seq orientedBackbend) := by
  have halt_cyc : IsKCyclic 2 altBackbendSeq := by
    rw [isKCyclic_iff]
    refine ⟨by decide, fun i _ ↦ ?_, fun i hi n ↦ ?_⟩
    · simp [altBackbendSeq]
    · simp [altBackbendSeq]
  have halt_step : HasStepBound 2 altBackbendSeq := by
    rw [hasStepBound_iff]
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [altBackbendSeq]
  refine ⟨⟨by omega, by omega, by omega⟩,
    ⟨altBackbendSeq, halt_cyc, halt_step, halt_cyc.isKCyclicInLimitFromBelow⟩,
    ⟨(isKCyclic_orientedBackbend Nat.one_pos).convergesFromBelowToKCyclic_self,
      hasStepBound_orientedBackbend⟩,
    ⟨convergesToKCyclic_ex31Seq, not_convergesFromBelowToKCyclic_ex31Seq⟩⟩

end NonVacuity

end Papers.arxiv_2108_10025
