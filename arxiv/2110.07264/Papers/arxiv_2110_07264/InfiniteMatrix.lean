module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic
public import Papers.arxiv_2110_07264.TriangleEstimates
public import Papers.arxiv_2110_07264.CylinderEstimates
public import Papers.arxiv_2110_07264.CoverAndWords
public import Papers.arxiv_2110_07264.InductiveBounds
public import Papers.arxiv_2110_07264.RenewalAndMain
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Full finite-matrix and infinite-matrix dimension bounds (Theorems 6.2 and 2.8)

This module completes the theoretical upper-bound criteria of Pollicott–Sewell
(`arXiv:2110.07264`):

1. **Irreducibility / reachability of $B$**: every state $u \in \mathcal{V} \cup \{m\}$ is
   reachable from $\ostar \in \mathcal{V}_1$ by forward transitions $\underline{w} \mapsto_j
   \underline{w}'$, so $(B^r)_{u, \ostar} > 0$ for some $r \in \mathbb{N}$. Consequently,
   summability of $\sum_{k=1}^\infty (B^k)_{m, \ostar}$ implies summability of
   $\sum_{s=0}^\infty (B^s)_{m, u}$ for all $u \in \mathcal{V} \cup \{m\}$.
2. **Polynomial tail summability**: for $\delta > \frac{1 - \lambda}{3 - \lambda}$,
   $a_k \prod_{i=m}^{k-1} b_i = O(k^{-3\delta - \lambda(1-\delta)})$ is summable.
3. **Theorem 6.2 (`dimH_rauzyGasket_le_of_matrixB`)**: for any $m \ge 2$ and
   $\delta > \frac{1 - \lambda}{3 - \lambda}$, if
   $$\left(\sum_{k=1}^\infty (B^k)_{m, \ostar}\right) \cdot
   \left(\sum_{k=m}^\infty a_k \prod_{i=m}^{k-1} b_i\right) \le 1,$$
   then $\dim_H(\mathcal{G}) \le 1 + \delta$.
4. **Theorem 2.8 (`dimH_rauzyGasket_le_of_matrixD`)**: for any $m \ge 2$ and
   $\delta > \frac{1 - \lambda}{3 - \lambda}$, if
   $\sum_{k=1}^\infty (D^k)_{\ostar, \ostar} \le 1$, then $\dim_H(\mathcal{G}) \le 1 + \delta$.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset Filter Topology
open scoped Matrix NNReal ENNReal

/-! ## Reachability in $\mathcal{V} \cup \{m\}$ and summability of $(B^s)_{m, u}$ -/

private lemma matrixB_pow_pos_of_step {m : ℕ} (δ : ℝ) {r : ℕ} {w : VSet m}
    {u v : VSet m ⊕ Unit} (hpos : 0 < (matrixB m δ ^ r) (Sum.inl w) v)
    (j : Fin 3) (hstep : stepWord m w j = u) :
    0 < (matrixB m δ ^ (r + 1)) u v := by
  rw [pow_succ', Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos ?_ hpos)
    (Finset.single_le_sum (fun z _ ↦ mul_nonneg (matrixB_nonneg m δ u z)
      (matrixB_pow_nonneg m δ r z v)) (Finset.mem_univ (Sum.inl w)))
  simp only [matrixB_def, Matrix.of_apply]
  refine lt_of_lt_of_le (by simp [hstep, maxInvRpow_pos])
    (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ j))
  split_ifs
  · exact (maxInvRpow_pos w.1 i _).le
  · exact le_rfl

private def CanReach {m : ℕ} (hm : 2 ≤ m) (u : VSet m ⊕ Unit) : Prop :=
  ∀ δ : ℝ, ∃ r : ℕ, 0 < (matrixB m δ ^ r) u (Sum.inl (ostarV hm))

private lemma canReach_ostar {m : ℕ} (hm : 2 ≤ m) :
    CanReach hm (Sum.inl (ostarV hm)) := by
  intro δ
  refine ⟨0, ?_⟩
  simp [pow_zero]

private lemma canReach_step {m : ℕ} (hm : 2 ≤ m) {w : VSet m}
    (hw : CanReach hm (Sum.inl w)) (j : Fin 3) :
    CanReach hm (stepWord m w j) := by
  intro δ
  obtain ⟨r, hr⟩ := hw δ
  exact ⟨r + 1, matrixB_pow_pos_of_step δ hr j rfl⟩

private lemma wordEquiv_toVSet_of_eq {m : ℕ} {z : Fin (m + 1) → Fin 3}
    {v : VSet m} (hzv : WordEquiv z v.1) :
    ∀ h : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
      (∀ i : Fin (m + 1), i.val < k → z i = z 0) ∧ z ⟨k, by omega⟩ ≠ z 0,
    toVSet z h = v := by
  intro h
  exact wordEquiv_vSet_eq (wordEquiv_trans (wordEquiv_symm (wordEquiv_toVSet z h)) hzv)

private lemma canReach_of_tail_const {m : ℕ} (hm : 2 ≤ m) :
    ∀ (t : ℕ) (ht : t < m) (z : Fin (m + 1) → Fin 3)
      (_hconst : ∀ i : Fin (m + 1), t < i.val → z i = z ⟨t + 1, by omega⟩)
      (hdiff : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
        (∀ i : Fin (m + 1), i.val < k → z i = z 0) ∧ z ⟨k, by omega⟩ ≠ z 0),
      CanReach hm (Sum.inl (toVSet z hdiff))
  | 0, ht, z, hconst, hdiff => by
    have h01 : z 0 ≠ z ⟨1, by omega⟩ := by
      obtain ⟨k, hk1, hkm, hpref, hk_ne⟩ := hdiff
      by_cases hk_eq : k = 1
      · subst hk_eq; exact hk_ne.symm
      · have h1 : z ⟨1, by omega⟩ = z 0 := hpref ⟨1, by omega⟩ (by dsimp; omega)
        have hk1_val : z ⟨k, by omega⟩ = z ⟨1, by omega⟩ := hconst ⟨k, by omega⟩ (by dsimp; omega)
        exact absurd (hk1_val.trans h1) hk_ne
    let σ : Equiv.Perm (Fin 3) :=
      (Equiv.swap 0 (z 0)).trans (Equiv.swap (Equiv.swap 0 (z 0) (z ⟨1, by omega⟩)) 1)
    have hσ0 : σ (z 0) = 0 := by
      simp only [σ, Equiv.trans_apply, Equiv.swap_apply_right]
      have hne : (0 : Fin 3) ≠ Equiv.swap 0 (z 0) (z ⟨1, by omega⟩) := by
        intro heq
        have h1 := congrArg (Equiv.swap 0 (z 0)) heq
        rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
        exact h01 h1
      exact Equiv.swap_apply_of_ne_of_ne hne (by decide)
    have hσ1 : σ (z ⟨1, by omega⟩) = 1 := by
      simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
    have heq_ostar : WordEquiv z (ostarV hm).1 := by
      refine ⟨σ, fun i ↦ ?_⟩
      by_cases hi0 : i.val = 0
      · have : i = 0 := Fin.ext hi0
        subst this
        simp [ostarV_def, ostarWord_def, hσ0]
      · have hi1 : z i = z ⟨1, by omega⟩ := hconst i (by omega)
        have hi0' : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
        simp [ostarV_def, ostarWord_def, hi0', hi1, hσ1]
    rw [wordEquiv_toVSet_of_eq heq_ostar hdiff]
    exact canReach_ostar hm
  | t + 1, ht, z, hconst, hdiff => by
    let zTail : Fin (m + 1) → Fin 3 := fun i ↦
      if h : i.val < m then z ⟨i.val + 1, by omega⟩ else z ⟨t + 2, by omega⟩
    have htail_const : ∀ i : Fin (m + 1), t < i.val → zTail i = zTail ⟨t + 1, by omega⟩ := by
      intro i hi
      have ht1_lt : t + 1 < m := by omega
      simp only [zTail, ht1_lt, ↓reduceDIte]
      split_ifs with him
      · exact hconst ⟨i.val + 1, by omega⟩ (by dsimp; omega)
      · rfl
    by_cases htail_diff : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
        (∀ i : Fin (m + 1), i.val < k → zTail i = zTail 0) ∧ zTail ⟨k, by omega⟩ ≠ zTail 0
    · have hreach_prev : CanReach hm (Sum.inl (toVSet zTail htail_diff)) :=
        canReach_of_tail_const hm t (by omega) zTail htail_const htail_diff
      set wPrev := toVSet zTail htail_diff
      obtain ⟨σ, hσ⟩ := wordEquiv_toVSet zTail htail_diff
      have hstep_reach := canReach_step hm hreach_prev (σ (z 0))
      have hstep_eq : stepWord m wPrev (σ (z 0)) = Sum.inl (toVSet z hdiff) := by
        let u : Fin (m + 1) → Fin 3 := fun i ↦
          if i.val = 0 then σ (z 0) else wPrev.1 ⟨i.val - 1, by omega⟩
        have huz : WordEquiv z u := by
          refine ⟨σ, fun i ↦ ?_⟩
          by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0
            subst this
            simp [u]
          · simp only [u, hi0, ↓reduceIte]
            rw [← hσ ⟨i.val - 1, by omega⟩]
            have hm1 : i.val - 1 < m := by omega
            simp only [zTail, hm1, ↓reduceDIte]
            have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i :=
              Fin.ext (by dsimp; omega)
            exact congrArg (fun idx ↦ σ (z idx)) hidx.symm
        obtain ⟨k, hk1, hkm, hpref, hk_ne⟩ := hdiff
        have hdiff' : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
            (∀ i : Fin (m + 1), i.val < k → z i = z 0) ∧ z ⟨k, by omega⟩ ≠ z 0 :=
          ⟨k, hk1, hkm, hpref, hk_ne⟩
        obtain ⟨σu, hσu⟩ := huz
        have huz' : WordEquiv z u := ⟨σu, hσu⟩
        have hsp := stepWord_spec m wPrev (σ (z 0))
        cases hsw : stepWord m wPrev (σ (z 0)) with
        | inr _ =>
          rw [hsw] at hsp
          dsimp only at hsp
          exfalso
          have h1 : u ⟨k, by omega⟩ = u 0 := hsp ⟨k, by omega⟩ hkm
          rw [← hσu ⟨k, by omega⟩, ← hσu 0] at h1
          exact hk_ne (σu.injective h1)
        | inl wNext =>
          rw [hsw] at hsp
          dsimp only at hsp
          congr 1
          exact wordEquiv_vSet_eq
            (wordEquiv_trans (wordEquiv_symm hsp)
              (wordEquiv_trans (wordEquiv_symm huz') (wordEquiv_toVSet z hdiff')))
      rw [hstep_eq] at hstep_reach
      exact hstep_reach
    · have htail_all : ∀ i : Fin (m + 1), zTail i = zTail 0 := by
        intro i
        by_contra hne
        have hi0 : i.val ≠ 0 := fun h0 ↦ hne (congrArg zTail (Fin.ext h0))
        let S := Finset.univ.filter fun j : Fin (m + 1) ↦ zTail j ≠ zTail 0
        have hSne : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
        let jMin := S.min' hSne
        have hjMin_ne : zTail jMin ≠ zTail 0 :=
          (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
        have hjMin_pos : 1 ≤ jMin.val := by
          by_contra h0
          exact hjMin_ne (congrArg zTail (Fin.ext (by dsimp; omega)))
        have hjMin_lt : jMin.val < m := by
          by_contra hge
          have hj_eq : jMin.val = m := by omega
          have hcm : zTail jMin = zTail ⟨t + 1, by omega⟩ :=
            htail_const jMin (by omega)
          have hct1 : zTail ⟨t + 1, by omega⟩ = zTail 0 := by
            by_contra hne2
            have hle : jMin ≤ ⟨t + 1, by omega⟩ :=
              Finset.min'_le S _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne2⟩)
            have : jMin.val ≤ t + 1 := hle
            omega
          exact hjMin_ne (hcm.trans hct1)
        apply htail_diff
        refine ⟨jMin.val, hjMin_pos, hjMin_lt, fun r hr ↦ ?_, hjMin_ne⟩
        by_contra hr_ne
        have hle : jMin ≤ r :=
          Finset.min'_le S r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr_ne⟩)
        exact not_lt_of_ge hle hr
      have hz_const1 : ∀ i : Fin (m + 1), 1 ≤ i.val → z i = z ⟨1, by omega⟩ := by
        intro i hi
        have him1 : i.val - 1 < m := by omega
        have h0m : (0 : Fin (m + 1)).val < m := by simp; omega
        have h1 := htail_all ⟨i.val - 1, by omega⟩
        simp only [zTail, him1, h0m, ↓reduceDIte] at h1
        have hidx1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
        have hidx0 : (⟨(0 : Fin (m + 1)).val + 1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
          Fin.ext rfl
        rwa [hidx1, hidx0] at h1
      exact canReach_of_tail_const hm 0 (by omega) z
        (fun i hi ↦ hz_const1 i (by omega)) hdiff

private lemma canReach_all {m : ℕ} (hm : 2 ≤ m) (u : VSet m ⊕ Unit) :
    CanReach hm u := by
  have hv_all : ∀ v : VSet m, CanReach hm (Sum.inl v) := by
    intro v
    obtain ⟨k, hk1, hkm, hpref, hk_ne⟩ := v.2
    have hdiff : ∃ (k' : ℕ) (_hk1 : 1 ≤ k') (hkm' : k' < m),
        (∀ i : Fin (m + 1), i.val < k' → v.1 i = v.1 0) ∧ v.1 ⟨k', by omega⟩ ≠ v.1 0 := by
      refine ⟨k, hk1, hkm, fun i hi ↦ ?_, ?_⟩
      · rw [hpref i hi, hpref 0 hk1]
      · rw [hk_ne, hpref 0 hk1]; decide
    have hrc := canReach_of_tail_const hm (m - 1) (by omega) v.1
      (fun i hi ↦ congrArg v.1 (Fin.ext (by dsimp; have := i.isLt; omega))) hdiff
    have heq : toVSet v.1 hdiff = v :=
      wordEquiv_toVSet_of_eq (wordEquiv_refl v.1) hdiff
    rwa [heq] at hrc
  cases u with
  | inl v => exact hv_all v
  | inr _ =>
    let wLast : Fin (m + 1) → Fin 3 := fun i ↦ if i.val < m - 1 then 0 else 1
    have hwLast_is : IsVWord m wLast :=
      ⟨m - 1, by omega, by omega,
       fun i hi ↦ by simp [wLast, hi],
       by simp [wLast]⟩
    let wL : VSet m := ⟨wLast, hwLast_is⟩
    have hstep_reach := canReach_step hm (hv_all wL) 0
    have hstep_inr : stepWord m wL 0 = Sum.inr () := by
      have hsp := stepWord_spec m wL 0
      cases hsw : stepWord m wL 0 with
      | inr _ => rfl
      | inl v' =>
        rw [hsw] at hsp
        dsimp only at hsp
        obtain ⟨σ, hσ⟩ := hsp
        obtain ⟨k, hk1, hkm, hpref, hk_ne⟩ := v'.2
        have hσ0 : σ 0 = 0 := by
          have := hσ 0
          simpa [wL, wLast, hpref 0 hk1] using this
        have hσk : σ 0 = 1 := by
          have := hσ ⟨k, by omega⟩
          have hkm1 : k - 1 < m - 1 := by omega
          simp only [wL, wLast, show k ≠ 0 by omega, ↓reduceIte, hkm1] at this
          rwa [hk_ne] at this
        exact absurd (hσ0.symm.trans hσk) (by decide)
    rwa [hstep_inr] at hstep_reach

private lemma summable_matrixB_pow_all_of_ostar {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hB_sum : Summable fun j : ℕ ↦
      (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) :
    ∀ u : VSet m ⊕ Unit, Summable fun s : ℕ ↦ (matrixB m δ ^ s) (Sum.inr ()) u := by
  have hB0_sum : Summable fun s : ℕ ↦ (matrixB m δ ^ s) (Sum.inr ()) (Sum.inl (ostarV hm)) := by
    rw [← summable_nat_add_iff 1]
    exact hB_sum
  intro u
  obtain ⟨r, hr_pos⟩ := canReach_all hm u δ
  have hshift : Summable fun s : ℕ ↦
      (matrixB m δ ^ (s + r)) (Sum.inr ()) (Sum.inl (ostarV hm)) :=
    (summable_nat_add_iff r).2 hB0_sum
  have hbound : ∀ s : ℕ,
      (matrixB m δ ^ s) (Sum.inr ()) u * (matrixB m δ ^ r) u (Sum.inl (ostarV hm)) ≤
        (matrixB m δ ^ (s + r)) (Sum.inr ()) (Sum.inl (ostarV hm)) := by
    intro s
    rw [pow_add, Matrix.mul_apply]
    exact Finset.single_le_sum
      (f := fun w : VSet m ⊕ Unit ↦
        (matrixB m δ ^ s) (Sum.inr ()) w * (matrixB m δ ^ r) w (Sum.inl (ostarV hm)))
      (fun w _ ↦ mul_nonneg (matrixB_pow_nonneg m δ s _ _)
        (matrixB_pow_nonneg m δ r _ _)) (Finset.mem_univ u)
  have hmul_sum : Summable fun s : ℕ ↦
      (matrixB m δ ^ s) (Sum.inr ()) u * (matrixB m δ ^ r) u (Sum.inl (ostarV hm)) :=
    Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (matrixB_pow_nonneg m δ s _ _) hr_pos.le)
      hbound hshift
  simpa [mul_inv_cancel_right₀ hr_pos.ne'] using hmul_sum.mul_right
    ((matrixB m δ ^ r) u (Sum.inl (ostarV hm)))⁻¹

/-! ## Polynomial tail summability and monotonicity in $\delta$ -/

private lemma three_sub_lambdaConst_pos : 0 < 3 - lambdaConst := by
  have hlt := lambdaConst_lt_one
  linarith

private lemma one_lt_exp_of_gt_threshold {δ : ℝ}
    (hδ : (1 - lambdaConst) / (3 - lambdaConst) < δ) :
    1 < 3 * δ + lambdaConst * (1 - δ) := by
  have h3l := three_sub_lambdaConst_pos
  have h1 : 1 - lambdaConst < δ * (3 - lambdaConst) := (div_lt_iff₀ h3l).1 hδ
  linarith

lemma prod_seqB_eq (δ : ℝ) (m r : ℕ) :
    (∏ i ∈ Finset.Ico m (m + r), seqB δ i) =
      (((m + 2 : ℝ) / (m + r + 2 : ℝ)) ^ (3 * δ + lambdaConst * (1 - δ))) := by
  induction r with
  | zero =>
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    simp [div_self hm2]
  | succ r ih =>
    have heq : m + (r + 1) = (m + r) + 1 := by omega
    rw [heq, Finset.prod_Ico_succ_top (by omega), ih]
    dsimp only [seqB_def]
    have hm2 : (0 : ℝ) < m + 2 := by positivity
    have hmr2 : (0 : ℝ) < m + r + 2 := by positivity
    have hmr3 : (0 : ℝ) < m + r + 3 := by positivity
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp [hm2.ne', hmr2.ne', hmr3.ne']
    ring

private lemma summable_seqA_prod_seqB {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ : (1 - lambdaConst) / (3 - lambdaConst) < δ) (hδ1 : δ ≤ 1) :
    Summable fun r : ℕ ↦ seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i := by
  set p : ℝ := 3 * δ + lambdaConst * (1 - δ)
  have hp1 : 1 < p := one_lt_exp_of_gt_threshold hδ
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 ≤ lambdaConst * (1 - δ) := mul_nonneg lambdaConst_pos.le (by linarith)
  let C : ℝ := (1 + 1 / (8 : ℝ) ^ δ) * (m + 2 : ℝ) ^ p
  have hC0 : 0 ≤ C := by positivity
  have hbase : Summable fun r : ℕ ↦ (((m + r + 2 : ℕ) : ℝ) ^ p)⁻¹ := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ := Real.summable_nat_rpow_inv.2 hp1
    exact ((summable_nat_add_iff (m + 2)).2 h1).congr fun r ↦ by
      have hcast : ((r + (m + 2) : ℕ) : ℝ) = ((m + r + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
  refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (seqA_pos δ _).le
    (Finset.prod_nonneg fun _ _ ↦ (seqB_pos δ _).le)) (fun r ↦ ?_) (hbase.mul_left C)
  have hratio_le : (((m + r : ℕ) + 1 : ℝ) / (2 * (m + r : ℕ) + 1)) ≤ 1 := by
    have hpos : (0 : ℝ) < 2 * (m + r : ℕ) + 1 := by positivity
    rw [div_le_one hpos]
    have : (0 : ℝ) ≤ (m + r : ℕ) := Nat.cast_nonneg _
    linarith
  have hA_le : seqA δ (m + r) ≤ 1 + 1 / (8 : ℝ) ^ δ := by
    dsimp only [seqA_def]
    have h1 : (((m + r : ℕ) + 1 : ℝ) / (2 * (m + r : ℕ) + 1)) ^ p ≤ 1 :=
      Real.rpow_le_one (by positivity) hratio_le hp0.le
    have h2 : (((m + r : ℕ) + 1 : ℝ) / (2 * (m + r : ℕ) + 1)) ^ (lambdaConst * (1 - δ)) ≤ 1 :=
      Real.rpow_le_one (by positivity) hratio_le hq0
    have h8 : 0 ≤ 1 / (8 : ℝ) ^ δ := by positivity
    nlinarith
  have hB_eq : (∏ i ∈ Finset.Ico m (m + r), seqB δ i) =
      (m + 2 : ℝ) ^ p * (((m + r + 2 : ℕ) : ℝ) ^ p)⁻¹ := by
    rw [prod_seqB_eq, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
    congr 2
    push_cast
    ring
  calc seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i
      ≤ (1 + 1 / (8 : ℝ) ^ δ) * ((m + 2 : ℝ) ^ p * (((m + r + 2 : ℕ) : ℝ) ^ p)⁻¹) := by
        rw [hB_eq]
        exact mul_le_mul_of_nonneg_right hA_le (by positivity)
    _ = C * (((m + r + 2 : ℕ) : ℝ) ^ p)⁻¹ := by dsimp only [C]; ring

private lemma dimH_rauzyGasket_le_of_one_le {δ : ℝ} (hδ : 1 ≤ δ) :
    dimH rauzyGasket ≤ ENNReal.ofReal (1 + δ) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] Vec3 :=
    { toFun := fun t ↦ WithLp.toLp 2 ![t 0, t 1, -(t 0 + t 1)]
      map_add' := fun s t ↦ by
        ext i; fin_cases i <;> simp [Pi.add_apply]; ring
      map_smul' := fun c t ↦ by
        ext i; fin_cases i <;> simp [Pi.smul_apply]; ring }
  let Lc : (Fin 2 → ℝ) →L[ℝ] Vec3 := L.toContinuousLinearMap
  let c0 : Vec3 := WithLp.toLp 2 ![0, 0, 1]
  let φ : (Fin 2 → ℝ) → Vec3 := fun t ↦ c0 + Lc t
  have hlip : LipschitzWith ‖Lc‖₊ φ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    simpa [φ, dist_add_left] using Lc.lipschitzWith.dist_le_mul s t
  have hsub : stdSimplex3 ⊆ φ '' Set.univ := by
    intro x hx
    refine ⟨![x 0, x 1], Set.mem_univ _, ?_⟩
    ext i
    have hsum := hx.2
    rw [Fin.sum_univ_three] at hsum
    fin_cases i
    · simp [φ, Lc, L, c0]
    · simp [φ, Lc, L, c0]
    · simp only [φ, Lc, L, c0, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      change (1 : ℝ) + -(x.ofLp 0 + x.ofLp 1) = x.ofLp 2
      linarith
  have hdim_le2 : dimH rauzyGasket ≤ (2 : ℝ≥0∞) := by
    calc dimH rauzyGasket ≤ dimH stdSimplex3 := dimH_mono rauzyGasket_subset_stdSimplex3
      _ ≤ dimH (φ '' Set.univ) := dimH_mono hsub
      _ ≤ dimH (Set.univ : Set (Fin 2 → ℝ)) := hlip.dimH_image_le Set.univ
      _ = 2 := by simpa using Real.dimH_univ_pi_fin 2
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + δ) := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2eq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hdim_le2.trans h2_le

private lemma maxInvRpow_anti_exp {n : ℕ} (w : Fin n → Fin 3) (j : Fin 3)
    {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    maxInvRpow w j p₂ ≤ maxInvRpow w j p₁ := by
  obtain ⟨x, hx, heq⟩ := exists_eq_maxInvRpow w j p₂
  rw [heq]
  have hxm := wordSimplex_subset_stdSimplex3 w hx
  have h1 : 1 ≤ 2 - x j := one_le_two_sub_coord hxm j
  have hpos : 0 < (2 - x j)⁻¹ := inv_pos.2 (by linarith)
  have hle1 : (2 - x j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  exact (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp).trans (le_maxInvRpow w j p₁ hx)

private lemma matrixB_pow_anti_delta (m : ℕ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (k : ℕ)
    (a b : VSet m ⊕ Unit) :
    (matrixB m δ₂ ^ k) a b ≤ (matrixB m δ₁ ^ k) a b := by
  have hentry : ∀ u v : VSet m ⊕ Unit, matrixB m δ₂ u v ≤ matrixB m δ₁ u v := by
    intro u v
    simp only [matrixB_def, Matrix.of_apply]
    cases v with
    | inr _ => simp
    | inl w₀ =>
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · refine maxInvRpow_anti_exp w₀.1 j ?_
        have hlt := lambdaConst_lt_one
        nlinarith
      · exact le_rfl
  induction k generalizing a b with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    exact mul_le_mul (ih a c) (hentry c b)
      (matrixB_nonneg m δ₂ c b) (matrixB_pow_nonneg m δ₁ k a c)

private lemma seqA_prod_seqB_strict_anti {m : ℕ} (hm : 2 ≤ m) {δ₁ δ₂ : ℝ}
    (_hδ1_pos : 0 < δ₁) (hδ : δ₁ < δ₂) (r : ℕ) :
    seqA δ₂ (m + r) * (∏ i ∈ Finset.Ico m (m + r), seqB δ₂ i) <
      seqA δ₁ (m + r) * (∏ i ∈ Finset.Ico m (m + r), seqB δ₁ i) := by
  have h3l := three_sub_lambdaConst_pos
  have hp_lt : 3 * δ₁ + lambdaConst * (1 - δ₁) < 3 * δ₂ + lambdaConst * (1 - δ₂) := by
    nlinarith
  have hB_le : (∏ i ∈ Finset.Ico m (m + r), seqB δ₂ i) ≤
      ∏ i ∈ Finset.Ico m (m + r), seqB δ₁ i := by
    induction r with
    | zero => simp
    | succ r ihr =>
      have heq : m + (r + 1) = (m + r) + 1 := by omega
      rw [heq, Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
      refine mul_le_mul ihr ?_ (seqB_pos δ₂ _).le
        (Finset.prod_nonneg fun _ _ ↦ (seqB_pos δ₁ _).le)
      dsimp only [seqB_def]
      have hbi_pos : 0 < ((m + r : ℕ) + 2 : ℝ) / ((m + r : ℕ) + 3 : ℝ) := by positivity
      have hbi_lt1 : ((m + r : ℕ) + 2 : ℝ) / ((m + r : ℕ) + 3 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact (Real.rpow_lt_rpow_of_exponent_gt hbi_pos hbi_lt1 hp_lt).le
  set u : ℝ := ((m + r : ℕ) + 1 : ℝ) / (2 * (m + r : ℕ) + 1)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_lt1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) < (m + r : ℕ) := Nat.cast_pos.2 (by omega)
    linarith
  have hu_half : (1 / 2 : ℝ) ≤ u := by
    dsimp [u]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ (m + r : ℕ) := Nat.cast_nonneg _
    linarith
  have hA_lt : seqA δ₂ (m + r) < seqA δ₁ (m + r) := by
    dsimp only [seqA_def]
    change u ^ (3 * δ₂ + lambdaConst * (1 - δ₂)) +
        (1 / (8 : ℝ) ^ δ₂) * u ^ (lambdaConst * (1 - δ₂)) <
      u ^ (3 * δ₁ + lambdaConst * (1 - δ₁)) +
        (1 / (8 : ℝ) ^ δ₁) * u ^ (lambdaConst * (1 - δ₁))
    have h1 : u ^ (3 * δ₂ + lambdaConst * (1 - δ₂)) < u ^ (3 * δ₁ + lambdaConst * (1 - δ₁)) :=
      Real.rpow_lt_rpow_of_exponent_gt hu_pos hu_lt1 hp_lt
    have hrew : ∀ d : ℝ,
        (1 / (8 : ℝ) ^ d) * u ^ (lambdaConst * (1 - d)) =
          u ^ lambdaConst * ((8 * u ^ lambdaConst) ^ d)⁻¹ := by
      intro d
      have hlam_eq : lambdaConst * (1 - d) = lambdaConst - lambdaConst * d := by ring
      rw [hlam_eq, Real.rpow_sub hu_pos, Real.rpow_mul hu_pos.le,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu_pos.le _), mul_inv, div_eq_mul_inv]
      norm_num
      ring
    have hbase_gt1 : 1 < 8 * u ^ lambdaConst := by
      have hulam : (1 / 2 : ℝ) ≤ u ^ lambdaConst := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ lambdaConst :=
            (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) lambdaConst_lt_one).le
          _ ≤ u ^ lambdaConst := Real.rpow_le_rpow (by norm_num) hu_half lambdaConst_pos.le
      linarith
    have h2 : (1 / (8 : ℝ) ^ δ₂) * u ^ (lambdaConst * (1 - δ₂)) <
        (1 / (8 : ℝ) ^ δ₁) * u ^ (lambdaConst * (1 - δ₁)) := by
      rw [hrew δ₂, hrew δ₁]
      refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hu_pos _)
      rw [inv_lt_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (by linarith) _)]
      exact Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 hδ
    linarith
  exact mul_lt_mul_of_nonneg_of_pos hA_lt hB_le (seqA_pos δ₂ _).le
    (Finset.prod_pos fun _ _ ↦ seqB_pos δ₁ _)

/-! ## Theorem 6.2: Full finite-matrix criterion (including equality and $\delta \ge 1$) -/

/-- **Theorem 6.2**: for any $m \ge 2$ and
$\delta > \frac{1 - \lambda}{3 - \lambda}$, if
$$\left(\sum_{k=1}^\infty (B^k)_{m, \ostar}\right) \cdot
\left(\sum_{k=m}^\infty a_k \prod_{i=m}^{k-1} b_i\right) \le 1,$$
then $\dim_H(\mathcal{G}) \le 1 + \delta$. -/
theorem dimH_rauzyGasket_le_of_matrixB {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ : (1 - lambdaConst) / (3 - lambdaConst) < δ)
    (hB_sum : Summable fun j : ℕ ↦
      (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)))
    (hprod_le :
      (∑' j : ℕ, (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) *
        (∑' r : ℕ, seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i) ≤ 1) :
    dimH rauzyGasket ≤ ENNReal.ofReal (1 + δ) := by
  by_cases hδ1 : 1 ≤ δ
  · exact dimH_rauzyGasket_le_of_one_le hδ1
  replace hδ1 : δ < 1 := not_le.1 hδ1
  have hδ0 : 0 < δ := by
    have hpos : 0 < (1 - lambdaConst) / (3 - lambdaConst) :=
      div_pos (by linarith [lambdaConst_lt_one]) three_sub_lambdaConst_pos
    linarith
  have hAB_sum := summable_seqA_prod_seqB hm hδ hδ1.le
  have hdim_gt : ∀ δ' : ℝ, δ < δ' → δ' < 1 →
      dimH rauzyGasket ≤ ENNReal.ofReal (1 + δ') := by
    intro δ' hδ_lt hδ'_lt1
    have hδ'_gt : (1 - lambdaConst) / (3 - lambdaConst) < δ' := hδ.trans hδ_lt
    have hδ'0 : 0 < δ' := hδ0.trans hδ_lt
    have hB'_sum : Summable fun j : ℕ ↦
        (matrixB m δ' ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) :=
      Summable.of_nonneg_of_le (fun j ↦ matrixB_pow_nonneg m δ' (j + 1) _ _)
        (fun j ↦ matrixB_pow_anti_delta m hδ_lt.le (j + 1) _ _) hB_sum
    have hAB'_sum := summable_seqA_prod_seqB hm hδ'_gt hδ'_lt1.le
    have hB_tsum_le :
        (∑' j : ℕ, (matrixB m δ' ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) ≤
          ∑' j : ℕ, (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) :=
      hB'_sum.tsum_le_tsum (fun j ↦ matrixB_pow_anti_delta m hδ_lt.le (j + 1) _ _) hB_sum
    have hAB_tsum_lt :
        (∑' r : ℕ, seqA δ' (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ' i) <
          ∑' r : ℕ, seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i :=
      hAB'_sum.tsum_lt_tsum (fun r ↦ (seqA_prod_seqB_strict_anti hm hδ0 hδ_lt r).le)
        (seqA_prod_seqB_strict_anti hm hδ0 hδ_lt 0) hAB_sum
    have hB_tsum_pos :
        0 < ∑' j : ℕ, (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) := by
      obtain ⟨r, hr⟩ := canReach_all hm (Sum.inr ()) δ
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0
        simp [pow_zero] at hr
      obtain ⟨j₀, rfl⟩ := Nat.exists_eq_add_of_le hr1
      rw [add_comm 1 j₀] at hr
      exact hr.trans_le (hB_sum.le_tsum j₀ fun j _ ↦ matrixB_pow_nonneg m δ (j + 1) _ _)
    have hAB'_nonneg :
        0 ≤ ∑' r : ℕ, seqA δ' (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ' i :=
      tsum_nonneg fun r ↦ mul_nonneg (seqA_pos δ' _).le
        (Finset.prod_nonneg fun _ _ ↦ (seqB_pos δ' _).le)
    have hprod'_lt :
        (∑' j : ℕ, (matrixB m δ' ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) *
          (∑' r : ℕ, seqA δ' (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ' i) < 1 := by
      calc (∑' j : ℕ, (matrixB m δ' ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) *
              (∑' r : ℕ, seqA δ' (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ' i)
          ≤ (∑' j : ℕ, (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) *
              (∑' r : ℕ, seqA δ' (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ' i) :=
            mul_le_mul_of_nonneg_right hB_tsum_le hAB'_nonneg
        _ < (∑' j : ℕ, (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) *
              (∑' r : ℕ, seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i) :=
            mul_lt_mul_of_pos_left hAB_tsum_lt hB_tsum_pos
        _ ≤ 1 := hprod_le
    exact dimH_rauzyGasket_le_of_matrixB_strict_aux hm hδ'0 hδ'_lt1 hB'_sum
      (summable_matrixB_pow_all_of_ostar hm hB'_sum) hAB'_sum hprod'_lt
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let η : ℝ := min ((ε : ℝ) / 2) ((1 - δ) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  have hη_le1 : η ≤ (1 - δ) / 2 := min_le_right _ _
  have hη_leε : η ≤ (ε : ℝ) / 2 := min_le_left _ _
  calc dimH rauzyGasket ≤ ENNReal.ofReal (1 + (δ + η)) :=
        hdim_gt (δ + η) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (1 + δ) + (ε : ℝ≥0∞) := by
        rw [show 1 + (δ + η) = (1 + δ) + η by ring,
          ENNReal.ofReal_add (by positivity) hη_pos.le]
        refine add_le_add le_rfl ?_
        have hcoe : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        rw [hcoe]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## Theorem 2.8: Infinite matrix $D$ formulation -/

private lemma matrixD_nonneg {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (i j : VSet m ⊕ ℕ) :
    0 ≤ matrixD hm δ i j := by
  cases i with
  | inl v =>
    cases j with
    | inl w => exact matrixB_nonneg m δ _ _
    | inr r =>
      rw [matrixD_def]
      dsimp only
      split_ifs
      · exact (seqA_pos δ _).le
      · exact le_rfl
  | inr s =>
    cases s with
    | zero =>
      cases j with
      | inl w => exact matrixB_nonneg m δ _ _
      | inr r => simp [matrixD_def]
    | succ s' =>
      cases j with
      | inl w => simp [matrixD_def]
      | inr r =>
        rw [matrixD_def]
        dsimp only
        split_ifs
        · exact (seqB_pos δ _).le
        · exact le_rfl

private lemma matrixDPow_nonneg {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (k : ℕ) (i j : VSet m ⊕ ℕ) :
    0 ≤ matrixDPow hm δ k i j := by
  induction k generalizing i j with
  | zero =>
    rw [(matrixDPow_def hm δ).1]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [(matrixDPow_def hm δ).2]
    refine add_nonneg (Finset.sum_nonneg fun w _ ↦ mul_nonneg (matrixD_nonneg hm δ _ _) (ih _ _))
      (tsum_nonneg fun r ↦ mul_nonneg (matrixD_nonneg hm δ _ _) (ih _ _))

private lemma matrixB_pow_le_matrixDPow_inl_inl {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (k : ℕ)
    (v w : VSet m) :
    (matrixB m δ ^ k) (Sum.inl v) (Sum.inl w) ≤
      matrixDPow hm δ k (Sum.inl v) (Sum.inl w) := by
  induction k generalizing v w with
  | zero =>
    simp [(matrixDPow_def hm δ).1, pow_zero, Matrix.one_apply]
  | succ k ih =>
    simp only [(matrixDPow_def hm δ).2, pow_succ', Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      matrixB_inr_eq_zero, zero_mul, add_zero]
    have htsum_nn : 0 ≤ ∑' r : ℕ, matrixD hm δ (Sum.inl v) (Sum.inr r) *
        matrixDPow hm δ k (Sum.inr r) (Sum.inl w) :=
      tsum_nonneg fun r ↦ mul_nonneg (matrixD_nonneg hm δ _ _) (matrixDPow_nonneg hm δ _ _ _)
    have hsum_le : (∑ z : VSet m, matrixB m δ (Sum.inl v) (Sum.inl z) *
        (matrixB m δ ^ k) (Sum.inl z) (Sum.inl w)) ≤
        ∑ z : VSet m, matrixD hm δ (Sum.inl v) (Sum.inl z) *
          matrixDPow hm δ k (Sum.inl z) (Sum.inl w) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      simp only [matrixD_def]
      exact mul_le_mul_of_nonneg_left (ih z w) (matrixB_nonneg m δ _ _)
    linarith

private lemma matrixB_pow_le_matrixDPow_inr0_inl {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (j : ℕ)
    (w : VSet m) :
    (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl w) ≤
      matrixDPow hm δ (j + 1) (Sum.inr 0) (Sum.inl w) := by
  simp only [(matrixDPow_def hm δ).2, pow_succ', Matrix.mul_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
    matrixB_inr_eq_zero, zero_mul, add_zero]
  have htsum_nn : 0 ≤ ∑' r : ℕ, matrixD hm δ (Sum.inr 0) (Sum.inr r) *
      matrixDPow hm δ j (Sum.inr r) (Sum.inl w) :=
    tsum_nonneg fun r ↦ mul_nonneg (matrixD_nonneg hm δ _ _) (matrixDPow_nonneg hm δ _ _ _)
  have hsum_le : (∑ z : VSet m, matrixB m δ (Sum.inr ()) (Sum.inl z) *
      (matrixB m δ ^ j) (Sum.inl z) (Sum.inl w)) ≤
      ∑ z : VSet m, matrixD hm δ (Sum.inr 0) (Sum.inl z) *
        matrixDPow hm δ j (Sum.inl z) (Sum.inl w) := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    simp only [matrixD_def]
    exact mul_le_mul_of_nonneg_left
      (matrixB_pow_le_matrixDPow_inl_inl hm δ j z w) (matrixB_nonneg m δ _ _)
  linarith

private lemma matrixDPow_inr_inl_eq_zero_of_le {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    ∀ (b r : ℕ) (w : VSet m), b ≤ r →
      matrixDPow hm δ b (Sum.inr r) (Sum.inl w) = 0
  | 0, r, w, _ => by simp [(matrixDPow_def hm δ).1]
  | b + 1, r, w, hbr => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
    rw [add_comm 1 s]
    rw [(matrixDPow_def hm δ).2]
    have hsum0 : (∑ z : VSet m, matrixD hm δ (Sum.inr (s + 1)) (Sum.inl z) *
        matrixDPow hm δ b (Sum.inl z) (Sum.inl w)) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [matrixD_def]
    have htsum0 : (∑' q : ℕ, matrixD hm δ (Sum.inr (s + 1)) (Sum.inr q) *
        matrixDPow hm δ b (Sum.inr q) (Sum.inl w)) = 0 := by
      have hterm : ∀ q : ℕ, matrixD hm δ (Sum.inr (s + 1)) (Sum.inr q) *
          matrixDPow hm δ b (Sum.inr q) (Sum.inl w) = 0 := by
        intro q
        rw [matrixD_def]
        dsimp only
        split_ifs with hsq
        · subst hsq
          rw [matrixDPow_inr_inl_eq_zero_of_le hm δ b s w (by omega), mul_zero]
        · exact zero_mul _
      simp [hterm]
    rw [hsum0, htsum0, add_zero]

private lemma matrixDPow_inr_succ_step {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (b s : ℕ)
    (k : VSet m ⊕ ℕ) :
    matrixDPow hm δ (b + 1) (Sum.inr (s + 1)) k =
      seqB δ (m + s) * matrixDPow hm δ b (Sum.inr s) k := by
  rw [(matrixDPow_def hm δ).2]
  have hsum0 : (∑ z : VSet m, matrixD hm δ (Sum.inr (s + 1)) (Sum.inl z) *
      matrixDPow hm δ b (Sum.inl z) k) = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp [matrixD_def]
  rw [hsum0, zero_add]
  have hsingle : (∑' q : ℕ, matrixD hm δ (Sum.inr (s + 1)) (Sum.inr q) *
      matrixDPow hm δ b (Sum.inr q) k) =
      matrixD hm δ (Sum.inr (s + 1)) (Sum.inr s) * matrixDPow hm δ b (Sum.inr s) k := by
    refine tsum_eq_single s fun q hqs ↦ ?_
    simp [matrixD_def, Ne.symm hqs]
  rw [hsingle]
  simp [matrixD_def]

private lemma matrixDPow_inr_down_ge {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (r j : ℕ) (w : VSet m) :
    (∏ i ∈ Finset.Ico m (m + r), seqB δ i) *
        (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl w) ≤
      matrixDPow hm δ (r + (j + 1)) (Sum.inr r) (Sum.inl w) := by
  induction r with
  | zero =>
    simpa using matrixB_pow_le_matrixDPow_inr0_inl hm δ j w
  | succ r ih =>
    have heq : r + 1 + (j + 1) = (r + (j + 1)) + 1 := by omega
    rw [heq, matrixDPow_inr_succ_step hm δ (r + (j + 1)) r (Sum.inl w)]
    have heq_ico : m + (r + 1) = (m + r) + 1 := by omega
    rw [heq_ico, Finset.prod_Ico_succ_top (by omega), mul_comm _ (seqB δ (m + r)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (seqB_pos δ _).le

private lemma seqA_prod_seqB_mul_matrixB_le_matrixDPow {m : ℕ} (hm : 2 ≤ m) (δ : ℝ)
    (r j : ℕ) :
    (seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i) *
      (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) ≤
      matrixDPow hm δ (r + j + 2) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) := by
  have heq_len : r + j + 2 = (r + (j + 1)) + 1 := by omega
  rw [heq_len, (matrixDPow_def hm δ).2]
  have hsum_nonneg : 0 ≤ ∑ z : VSet m, matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inl z) *
      matrixDPow hm δ (r + (j + 1)) (Sum.inl z) (Sum.inl (ostarV hm)) :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (matrixD_nonneg hm δ _ _) (matrixDPow_nonneg hm δ _ _ _)
  have htsum_eq :
      (∑' q : ℕ, matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr q) *
        matrixDPow hm δ (r + (j + 1)) (Sum.inr q) (Sum.inl (ostarV hm))) =
      ∑ q ∈ Finset.range (r + (j + 1)),
        matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr q) *
          matrixDPow hm δ (r + (j + 1)) (Sum.inr q) (Sum.inl (ostarV hm)) := by
    refine tsum_eq_sum fun q hq ↦ ?_
    rw [Finset.mem_range, not_lt] at hq
    rw [matrixDPow_inr_inl_eq_zero_of_le hm δ (r + (j + 1)) q _ hq, mul_zero]
  rw [htsum_eq]
  have hmem : r ∈ Finset.range (r + (j + 1)) := Finset.mem_range.2 (by omega)
  have hsingle := Finset.single_le_sum (f := fun q ↦
      matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr q) *
        matrixDPow hm δ (r + (j + 1)) (Sum.inr q) (Sum.inl (ostarV hm)))
    (fun q _ ↦ mul_nonneg (matrixD_nonneg hm δ _ _) (matrixDPow_nonneg hm δ _ _ _)) hmem
  have hterm_le :
      (seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i) *
        (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) ≤
      matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr r) *
        matrixDPow hm δ (r + (j + 1)) (Sum.inr r) (Sum.inl (ostarV hm)) := by
    simp only [matrixD_def, ↓reduceIte, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (matrixDPow_inr_down_ge hm δ r j (ostarV hm)) (seqA_pos δ _).le
  linarith

/-- **Theorem 2.8**: for any $m \ge 2$ and
$\delta > \frac{1 - \lambda}{3 - \lambda}$, if the infinite matrix $D$ satisfies
$\sum_{k=1}^\infty (D^k)_{\ostar, \ostar} \le 1$, then $\dim_H(\mathcal{G}) \le 1 + \delta$. -/
theorem dimH_rauzyGasket_le_of_matrixD {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ : (1 - lambdaConst) / (3 - lambdaConst) < δ)
    (hD_sum : Summable fun k : ℕ ↦
      matrixDPow hm δ (k + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)))
    (hD_le : (∑' k : ℕ,
      matrixDPow hm δ (k + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm))) ≤ 1) :
    dimH rauzyGasket ≤ ENNReal.ofReal (1 + δ) := by
  by_cases hδ1 : 1 ≤ δ
  · exact dimH_rauzyGasket_le_of_one_le hδ1
  replace hδ1 : δ < 1 := not_le.1 hδ1
  have hAB_sum := summable_seqA_prod_seqB hm hδ hδ1.le
  let P : ℕ → ℝ := fun r ↦ seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i
  let Q : ℕ → ℝ := fun j ↦ (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))
  have hP0 : ∀ r, 0 ≤ P r := fun r ↦
    mul_nonneg (seqA_pos δ _).le (Finset.prod_nonneg fun _ _ ↦ (seqB_pos δ _).le)
  have hQ0 : ∀ j, 0 ≤ Q j := fun j ↦ matrixB_pow_nonneg m δ (j + 1) _ _
  have hPm_pos : 0 < P 0 := by
    dsimp [P]; simp [seqA_pos]
  have hB_sum : Summable Q := by
    refine summable_of_sum_range_le (c := (P 0)⁻¹) hQ0 fun N ↦ ?_
    have hmul : P 0 * (∑ j ∈ Finset.range N, Q j) ≤
        ∑ k ∈ Finset.range (N + 1),
          matrixDPow hm δ (k + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range N, P 0 * Q j
          ≤ ∑ j ∈ Finset.range N,
              matrixDPow hm δ (j + 1 + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [P, Q] using seqA_prod_seqB_mul_matrixB_le_matrixDPow hm δ 0 j
        _ ≤ ∑ k ∈ Finset.range (N + 1),
              matrixDPow hm δ (k + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) := by
            rw [Finset.sum_range_succ']
            linarith [matrixDPow_nonneg hm δ 1 (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm))]
    have htsum : (∑ k ∈ Finset.range (N + 1),
        matrixDPow hm δ (k + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm))) ≤ 1 :=
      (hD_sum.sum_le_tsum _ fun k _ ↦ matrixDPow_nonneg hm δ (k + 1) _ _).trans hD_le
    rw [← one_div]
    exact (le_div_iff₀' hPm_pos).2 (hmul.trans htsum)
  have hconv_sum : Summable fun t : ℕ ↦ ∑ r ∈ Finset.range (t + 1), P r * Q (t - r) :=
    summable_sum_mul_range_of_summable_norm'
      (hAB_sum.congr fun r ↦ (Real.norm_of_nonneg (hP0 r)).symm) hAB_sum
      (hB_sum.congr fun j ↦ (Real.norm_of_nonneg (hQ0 j)).symm) hB_sum
  have hconv_le : (∑' t : ℕ, ∑ r ∈ Finset.range (t + 1), P r * Q (t - r)) ≤ 1 := by
    have hterm : ∀ t : ℕ, (∑ r ∈ Finset.range (t + 1), P r * Q (t - r)) ≤
        matrixDPow hm δ (t + 2) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) := by
      intro t
      have heq_len : t + 2 = (t + 1) + 1 := by omega
      rw [heq_len, (matrixDPow_def hm δ).2]
      have hsum_nonneg : 0 ≤ ∑ z : VSet m, matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inl z) *
          matrixDPow hm δ (t + 1) (Sum.inl z) (Sum.inl (ostarV hm)) :=
        Finset.sum_nonneg fun z _ ↦
          mul_nonneg (matrixD_nonneg hm δ _ _) (matrixDPow_nonneg hm δ _ _ _)
      have htsum_eq :
          (∑' q : ℕ, matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr q) *
            matrixDPow hm δ (t + 1) (Sum.inr q) (Sum.inl (ostarV hm))) =
          ∑ q ∈ Finset.range (t + 1),
            matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr q) *
              matrixDPow hm δ (t + 1) (Sum.inr q) (Sum.inl (ostarV hm)) := by
        refine tsum_eq_sum fun q hq ↦ ?_
        rw [Finset.mem_range, not_lt] at hq
        rw [matrixDPow_inr_inl_eq_zero_of_le hm δ (t + 1) q _ hq, mul_zero]
      rw [htsum_eq]
      have hsum_le : (∑ r ∈ Finset.range (t + 1), P r * Q (t - r)) ≤
          ∑ r ∈ Finset.range (t + 1),
            matrixD hm δ (Sum.inl (ostarV hm)) (Sum.inr r) *
              matrixDPow hm δ (t + 1) (Sum.inr r) (Sum.inl (ostarV hm)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrt : r ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have hsplit : t + 1 = r + ((t - r) + 1) := by omega
        simp only [matrixD_def, ↓reduceIte, hsplit]
        dsimp only [P, Q]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (matrixDPow_inr_down_ge hm δ r (t - r) (ostarV hm)) (seqA_pos δ (m + r)).le
      linarith
    have hD_shift : Summable fun t : ℕ ↦
        matrixDPow hm δ (t + 2) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) :=
      ((summable_nat_add_iff 1).2 hD_sum).congr fun t ↦ by
        congr 1
    calc (∑' t : ℕ, ∑ r ∈ Finset.range (t + 1), P r * Q (t - r))
        ≤ ∑' t : ℕ, matrixDPow hm δ (t + 2) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) :=
          hconv_sum.tsum_le_tsum hterm hD_shift
      _ ≤ ∑' k : ℕ, matrixDPow hm δ (k + 1) (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) := by
          have h1 := hD_sum.sum_add_tsum_nat_add 1
          have h0_nn : 0 ≤ matrixDPow hm δ 1 (Sum.inl (ostarV hm)) (Sum.inl (ostarV hm)) :=
            matrixDPow_nonneg hm δ 1 _ _
          have hshift_eq : (∑' t : ℕ, matrixDPow hm δ (t + 2) (Sum.inl (ostarV hm))
              (Sum.inl (ostarV hm))) =
              ∑' t : ℕ, matrixDPow hm δ (t + 1 + 1) (Sum.inl (ostarV hm))
                (Sum.inl (ostarV hm)) := by
            refine tsum_congr fun t ↦ ?_
            congr 1
          rw [hshift_eq]
          simp only [Finset.sum_range_one] at h1
          linarith
      _ ≤ 1 := hD_le
  have hprod_eq : (∑' j : ℕ, Q j) * (∑' r : ℕ, P r) ≤ 1 := by
    rw [mul_comm, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (hAB_sum.congr fun r ↦ (Real.norm_of_nonneg (hP0 r)).symm)
      (hB_sum.congr fun j ↦ (Real.norm_of_nonneg (hQ0 j)).symm)]
    exact hconv_le
  exact dimH_rauzyGasket_le_of_matrixB hm hδ hB_sum hprod_eq

end Papers.arxiv_2110_07264
