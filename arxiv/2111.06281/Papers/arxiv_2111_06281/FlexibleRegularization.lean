module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Ghilli, Dirk A. Lorenz,
   and Elena Resmerita, "Nonconvex flexible sparsity regularization: theory and
   monotone numerical schemes", arXiv:2111.06281 (2021-11-11),
   https://arxiv.org/abs/2111.06281. Original paper copyright (c) 2021 Daria Ghilli,
   Dirk A. Lorenz, and Elena Resmerita, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variational Regularization with Flexible Sparsity Functionals

Formalization of Section 2 of Daria Ghilli, Dirk A. Lorenz, and
Elena Resmerita, *"Nonconvex flexible sparsity regularization: theory and monotone
numerical schemes"* (`arXiv:2111.06281`, `Arxiv2.tex`), treating nonconvex
coefficient-dependent sparsity penalties $\phi(u) = \sum_{k \in \mathbb{N}} \phi_k(|u_k|)$
and Tikhonov regularization for $A u = y$ with $A : \ell^2 \to Y$.

## Main declarations

- **Sequence spaces and $\ell^1$-weak* compactness**:
  `Papers.arxiv_2111_06281.l1ToL2`, `TendstoWeakStarL1`,
  `tendsto_coord_of_tendstoWeakStarL1`, `tendstoWeakStarL1_of_bounded_of_tendsto_coord`,
  `exists_subseq_tendstoWeakStarL1_of_bounded`, `IsWeakStarToWeakSeqCont`,
  `isWeakStarToWeakSeqCont_of_continuousLinearMap`.
- **Assumptions `(A1)`–`(A3)`, domain $\ell^{\phi_k}$, and Tikhonov functional**:
  `IsFlexPenaltyA1`, `IsFlexPenaltyA2`, `IsFlexPenaltyA3`, `MemFlexSpace`, `flexPenalty`,
  `tikhonovObj`, `IsTikhonovMin`.
- **Kadec–Klee property (Proposition 2.1)**:
  `concaveOn_subadditive_of_zero`, `kadec_klee_of_uniform_subadditive`,
  `kadec_klee_of_concave`, and counterexample `kadec_klee_counterexample`.
- **Examples (Remark 2.2 (1)–(4))**:
  `rpowPenalty`, `logRpowPenalty`, `logAddRpowPenalty`, `sumRpowPenalty` with `(A1)`–`(A3)` and
  concavity on $[0, \infty)$.
- **Embedding $\ell^{\phi_k} \subseteq \ell^1$ and coercivity (Lemma 2.3 & Corollary 2.4)**:
  `flexPenalty_sublevel_l1_bound`, `memℓp_one_of_memFlexSpace`,
  `exists_pos_mul_tsum_abs_le_flexPenalty`, `inclusion_no_uniform_const`,
  `flexPenalty_sublevel_bounded`, `tendsto_flexPenalty_atTop_of_tendsto_tsum_abs`.
- **Sparsity, existence, and convergence (Propositions 2.5, 2.7, 2.8 & Remark 2.6)**:
  `finite_support_of_isTikhonovMin`, `card_support_le_of_isTikhonovMin`,
  `exists_isTikhonovMin`, `exists_subseq_tendsto_noisy`, `exists_subseq_tendsto`, and
  infinite-dimensional witness `rpow_hilbert_regularization_witness`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:2}`, lines 215–476) of
`Arxiv2.tex`.

## Formalization Notes

1. **Proposition 2.1**: Under `(A1)` alone (and even `(A1)`–`(A3)`), the
   Kadec–Klee conclusion does not hold without a uniform subadditivity / doubling condition
   (such as the standing concavity assumption `∀ k, ConcaveOn ℝ (Ici 0) (φ k)`). Formalized via
   `kadec_klee_counterexample` and repaired in `kadec_klee_of_uniform_subadditive` and
   `kadec_klee_of_concave`.
2. **Lemma 2.3**: Placing $\exists C > 0$ outside $u \in \ell^{\phi_k}$ does
   not hold uniformly across all $u \in \ell^{\phi_k}$, as shown by `inclusion_no_uniform_const`
   with $\phi_k(t) = \sqrt{t}$. The sharp sublevel statement `flexPenalty_sublevel_l1_bound` holds
   for every $M > 0$ and suffices for Corollary 2.4.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProduct

namespace Papers.arxiv_2111_06281

/-! ### 1. Sequence spaces `ℓ¹ ↪ ℓ²`, `ℓ¹`-weak* convergence, and Banach–Alaoglu compactness -/

section SequenceSpaces

/-- The canonical bounded linear embedding `ℓ¹ → ℓ²` on real sequences over `ℕ`. -/
def l1ToL2 : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, u.property.of_exponent_ge (by norm_num)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun u ↦ by
      rw [one_mul]
      exact lp.norm_le_norm_of_exponent_le (p := 1) (q := 2) (by norm_num) (by norm_num)
        fun _ ↦ rfl

@[simp, grind =]
theorem l1ToL2_apply (u : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) : l1ToL2 u k = u k := rfl

/-- The embedding `ℓ¹ → ℓ²` is a contraction (`‖l1ToL2 u‖ ≤ ‖u‖`). -/
theorem norm_l1ToL2_le (u : lp (fun _ : ℕ ↦ ℝ) 1) : ‖l1ToL2 u‖ ≤ ‖u‖ :=
  lp.norm_le_norm_of_exponent_le (p := 1) (q := 2) (by norm_num) (by norm_num) fun _ ↦ rfl

private lemma norm_lp_one_eq_tsum (u : lp (fun _ : ℕ ↦ ℝ) 1) : ‖u‖ = ∑' k, |u k| := by
  simpa only [Real.norm_eq_abs] using (lp.hasSum_norm_one u).tsum_eq.symm

private lemma summable_abs_of_lp_one (u : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k ↦ |u k|) := by
  simpa only [Real.norm_eq_abs] using (lp.hasSum_norm_one u).summable

private lemma memℓp_one_of_summable_abs {u : ℕ → ℝ} (hu : Summable (fun k ↦ |u k|)) : Memℓp u 1 :=
  memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hu)

private lemma tendsto_abs_lp2_coord (z : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun i ↦ |z i|) atTop (𝓝 0) := by
  have hmem := lp.memℓp z
  rw [memℓp_gen_iff (by norm_num)] at hmem
  have hsq0 : Tendsto (fun i ↦ (z i) ^ 2) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
      hmem.tendsto_atTop_zero
  simpa only [Real.sqrt_zero] using (hsq0.sqrt).congr fun i ↦ Real.sqrt_sq_eq_abs (z i)

/-- Genuine weak* convergence in `ℓ¹ = (c₀)*`, tested against all sequences `w ∈ c₀(ℕ, ℝ)`. -/
def TendstoWeakStarL1 (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (u₀ : lp (fun _ : ℕ ↦ ℝ) 1) : Prop :=
  ∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) →
    Tendsto (fun n ↦ ∑' k, w k * u n k) atTop (𝓝 (∑' k, w k * u₀ k))

/-- Definitional unfolding of `TendstoWeakStarL1`. -/
theorem tendstoWeakStarL1_def (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (u₀ : lp (fun _ : ℕ ↦ ℝ) 1) :
    TendstoWeakStarL1 u u₀ ↔
      ∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) →
        Tendsto (fun n ↦ ∑' k, w k * u n k) atTop (𝓝 (∑' k, w k * u₀ k)) :=
  Iff.rfl

private lemma summable_mul_of_tendsto_zero {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (u : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k ↦ w k * u k) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hw 1 zero_lt_one
  let Mfin := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩
    (fun k ↦ |w k|)
  refine Summable.of_norm_bounded ((summable_abs_of_lp_one u).mul_left (Mfin + 1)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hk : k < K + 1
  · exact (Finset.le_sup' (fun j ↦ |w j|) (Finset.mem_range.2 hk)).trans
      (le_add_of_nonneg_right zero_le_one)
  · have h1 : |w k| < 1 := by
      simpa only [Real.dist_eq, sub_zero] using hK k (Nat.le_of_succ_le (not_lt.1 hk))
    have h0 : 0 ≤ Mfin := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |w j|) (Finset.mem_range.2 (Nat.succ_pos K)))
    linarith

/-- `ℓ¹`-weak* convergence implies coordinatewise convergence. -/
theorem tendsto_coord_of_tendstoWeakStarL1 {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    {u₀ : lp (fun _ : ℕ ↦ ℝ) 1} (h : TendstoWeakStarL1 u u₀) (k : ℕ) :
    Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)) := by
  classical
  let w : ℕ → ℝ := Pi.single k 1
  have hw : Tendsto w atTop (𝓝 0) := tendsto_atTop_of_eventually_const (i₀ := k + 1) fun j hj ↦
    Pi.single_eq_of_ne (Nat.ne_of_gt (Nat.lt_of_succ_le hj)) _
  have hn (n : ℕ) : (∑' j, w j * u n j) = u n k := by simp [w, Pi.single_apply]
  have h0 : (∑' j, w j * u₀ j) = u₀ k := by simp [w, Pi.single_apply]
  simpa only [hn, h0] using h w hw

/-- Norm-boundedness in `ℓ¹` plus coordinatewise convergence implies `ℓ¹`-weak* convergence. -/
theorem tendstoWeakStarL1_of_bounded_of_tendsto_coord {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    {u₀ : lp (fun _ : ℕ ↦ ℝ) 1} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M)
    (hcoord : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k))) :
    TendstoWeakStarL1 u u₀ := by
  intro w hw; rw [Metric.tendsto_atTop]; intro ε hε
  let B : ℝ := max M 0 + ‖u₀‖ + 1
  have hB : 0 < B := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hw (ε / (3 * B)) (by positivity)
  have hhead : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, w k * (u n k - u₀ k)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range K) fun k _ ↦
      ((hcoord k).sub_const (u₀ k)).const_mul (w k)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hhead (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsu := summable_mul_of_tendsto_zero hw (u n)
  have hsu₀ := summable_mul_of_tendsto_zero hw u₀
  have hsdiff : Summable (fun k ↦ w k * (u n k - u₀ k)) := by
    simpa only [mul_sub] using hsu.sub hsu₀
  have hdiff_eq : (∑' k, w k * u n k) - (∑' k, w k * u₀ k) = ∑' k, w k * (u n k - u₀ k) := by
    rw [← hsu.tsum_sub hsu₀]; simp_rw [mul_sub]
  have htu : Summable (fun k ↦ |u n (k + K)|) :=
    (summable_abs_of_lp_one (u n)).comp_injective (add_left_injective K)
  have htu₀ : Summable (fun k ↦ |u₀ (k + K)|) :=
    (summable_abs_of_lp_one u₀).comp_injective (add_left_injective K)
  have hwk (k : ℕ) : |w (k + K)| ≤ ε / (3 * B) := by
    simpa only [Real.dist_eq, sub_zero] using (hK (k + K) (Nat.le_add_left K k)).le
  have hts : Summable (fun k ↦ (ε / (3 * B)) * (|u n (k + K)| + |u₀ (k + K)|)) :=
    (htu.add htu₀).mul_left _
  have hta : Summable (fun k ↦ |w (k + K) * (u n (k + K) - u₀ (k + K))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hwk k) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))) hts
  have htail_le : |∑' k, w (k + K) * (u n (k + K) - u₀ (k + K))| ≤ ε / 3 := by
    have h1 : |∑' k, w (k + K) * (u n (k + K) - u₀ (k + K))| ≤
        ∑' k, |w (k + K) * (u n (k + K) - u₀ (k + K))| := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hta)).trans_eq
        (by simp only [Real.norm_eq_abs])
    have h2 : ∑' k, |w (k + K) * (u n (k + K) - u₀ (k + K))| ≤
        (ε / (3 * B)) * ∑' k, (|u n (k + K)| + |u₀ (k + K)|) :=
      (hta.tsum_le_tsum (fun k ↦ by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hwk k) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))) hts).trans_eq tsum_mul_left
    have h3 : ∑' k, (|u n (k + K)| + |u₀ (k + K)|) ≤ ‖u n‖ + ‖u₀‖ := by
      rw [htu.tsum_add htu₀, norm_lp_one_eq_tsum (u n), norm_lp_one_eq_tsum u₀]
      exact add_le_add
        (by linarith [(summable_abs_of_lp_one (u n)).sum_add_tsum_nat_add K,
          Finset.sum_nonneg (s := Finset.range K) (f := fun k ↦ |u n k|) fun _ _ ↦ abs_nonneg _])
        (by linarith [(summable_abs_of_lp_one u₀).sum_add_tsum_nat_add K,
          Finset.sum_nonneg (s := Finset.range K) (f := fun k ↦ |u₀ k|) fun _ _ ↦ abs_nonneg _])
    calc |∑' k, w (k + K) * (u n (k + K) - u₀ (k + K))|
        ≤ (ε / (3 * B)) * (‖u n‖ + ‖u₀‖) := h1.trans (h2.trans (by gcongr))
      _ ≤ (ε / (3 * B)) * B :=
          mul_le_mul_of_nonneg_left (by linarith [hM n, le_max_left M 0]) (by positivity)
      _ = ε / 3 := by field_simp
  have hhead_lt : |∑ k ∈ Finset.range K, w k * (u n k - u₀ k)| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN n hn
  rw [Real.dist_eq, hdiff_eq, ← hsdiff.sum_add_tsum_nat_add K]
  exact (abs_add_le _ _).trans_lt (by linarith)

private noncomputable def diagStep (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (M : ℝ)
    (hmem : ∀ k n, u n k ∈ Icc (-M) M) (k : ℕ) (g : ℕ → ℕ) :
    { p : (ℕ → ℕ) × ℝ // StrictMono p.1 ∧ Tendsto (fun n ↦ u (g (p.1 n)) k) atTop (𝓝 p.2) } :=
  have hex : ∃ p : (ℕ → ℕ) × ℝ, StrictMono p.1 ∧ Tendsto (fun n ↦ u (g (p.1 n)) k) atTop (𝓝 p.2) :=
    let ⟨a, _, φ, hφ, hlim⟩ := isCompact_Icc.isSeqCompact (fun n ↦ hmem k (g n)); ⟨(φ, a), hφ, hlim⟩
  ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩

private noncomputable def diagSeq (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (M : ℝ)
    (hmem : ∀ k n, u n k ∈ Icc (-M) M) : ℕ → ℕ → ℕ
  | 0 => (diagStep u M hmem 0 id).val.1
  | k + 1 => diagSeq u M hmem k ∘ (diagStep u M hmem (k + 1) (diagSeq u M hmem k)).val.1

/-- **Banach–Alaoglu sequential weak* compactness in `ℓ¹`**: every norm-bounded sequence in `ℓ¹`
has a strictly increasing subsequence converging weak* to an element `u₀ ∈ ℓ¹`, with `‖u₀‖ ≤ M`. -/
theorem exists_subseq_tendstoWeakStarL1_of_bounded (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) {M : ℝ}
    (hM : ∀ n, ‖u n‖ ≤ M) : ∃ u₀ : lp (fun _ : ℕ ↦ ℝ) 1, ∃ sub : ℕ → ℕ,
      StrictMono sub ∧ TendstoWeakStarL1 (fun n ↦ u (sub n)) u₀ ∧ ‖u₀‖ ≤ M := by
  have hmem (k n : ℕ) : u n k ∈ Icc (-M) M := by
    have hcoord := lp.norm_apply_le_norm (p := 1) (by norm_num) (u n) k
    rw [Real.norm_eq_abs] at hcoord; exact abs_le.1 (hcoord.trans (hM n))
  let G := diagSeq u M hmem
  have hG_strict : ∀ k, StrictMono (G k) := fun k ↦ by
    induction k with
    | zero => exact (diagStep u M hmem 0 id).property.1
    | succ k ih => exact ih.comp (diagStep u M hmem (k + 1) (G k)).property.1
  let limCoord : ℕ → ℝ
    | 0 => (diagStep u M hmem 0 id).val.2
    | k + 1 => (diagStep u M hmem (k + 1) (G k)).val.2
  have hG_lim (k : ℕ) : Tendsto (fun n ↦ u (G k n) k) atTop (𝓝 (limCoord k)) := by
    cases k <;> [exact (diagStep u M hmem 0 id).property.2;
      exact (diagStep u M hmem _ (G _)).property.2]
  have hG_shift : ∀ k d j, ∃ i ≥ j, G (k + d) j = G k i := fun k d ↦ by
    induction d with
    | zero => intro j; exact ⟨j, le_rfl, rfl⟩
    | succ d ih =>
      intro j; obtain ⟨i, hi, heq⟩ := ih ((diagStep u M hmem (k + d + 1) (G (k + d))).val.1 j)
      exact ⟨i, ((diagStep u M hmem (k + d + 1) (G (k + d))).property.1.id_le j).trans hi, heq⟩
  let sub : ℕ → ℕ := fun n ↦ G n n
  have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun n ↦
    (hG_strict n) (lt_of_lt_of_le (Nat.lt_succ_self n)
      ((diagStep u M hmem (n + 1) (G n)).property.1.id_le (n + 1)))
  have hsub_coord (k : ℕ) : Tendsto (fun n ↦ u (sub n) k) atTop (𝓝 (limCoord k)) := by
    let idx (n : ℕ) : ℕ := Classical.choose (hG_shift k (n - k) n)
    refine ((hG_lim k).comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦
      hn.trans (Classical.choose_spec (hG_shift k (n - k) n)).1⟩)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hkn
    have heq : sub n = G k (idx n) := by
      simpa only [sub, idx, Nat.add_sub_cancel' hkn] using
        (Classical.choose_spec (hG_shift k (n - k) n)).2
    exact congrArg (fun m ↦ u m k) heq.symm
  have hsum_fin : ∀ s : Finset ℕ, ∑ k ∈ s, |limCoord k| ≤ M := fun s ↦
    le_of_tendsto (tendsto_finsetSum s fun k _ ↦ (hsub_coord k).abs) (Eventually.of_forall fun n ↦
      ((summable_abs_of_lp_one (u (sub n))).sum_le_tsum s fun _ _ ↦ abs_nonneg _).trans
        ((norm_lp_one_eq_tsum _).symm.trans_le (hM (sub n))))
  let u₀ : lp (fun _ : ℕ ↦ ℝ) 1 :=
    ⟨limCoord, memℓp_one_of_summable_abs (summable_of_sum_le (fun _ ↦ abs_nonneg _) hsum_fin)⟩
  refine ⟨u₀, sub, hsub_strict,
    tendstoWeakStarL1_of_bounded_of_tendsto_coord (fun n ↦ hM (sub n)) hsub_coord, ?_⟩
  rw [norm_lp_one_eq_tsum u₀]
  exact Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) hsum_fin

/-- `ℓ¹`-weak* to weak sequential continuity of a bounded linear operator `A : ℓ² →L[ℝ] Y`. -/
def IsWeakStarToWeakSeqCont {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) : Prop :=
  ∀ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (u₀ : lp (fun _ : ℕ ↦ ℝ) 1),
    TendstoWeakStarL1 u u₀ →
      Tendsto (fun n ↦ toWeakSpace ℝ Y (A (l1ToL2 (u n)))) atTop
        (𝓝 (toWeakSpace ℝ Y (A (l1ToL2 u₀))))

/-- Definitional unfolding of `IsWeakStarToWeakSeqCont`. -/
theorem isWeakStarToWeakSeqCont_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) :
    IsWeakStarToWeakSeqCont A ↔
      ∀ (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1) (u₀ : lp (fun _ : ℕ ↦ ℝ) 1),
        TendstoWeakStarL1 u u₀ →
          Tendsto (fun n ↦ toWeakSpace ℝ Y (A (l1ToL2 (u n)))) atTop
            (𝓝 (toWeakSpace ℝ Y (A (l1ToL2 u₀)))) :=
  Iff.rfl

/-- Every bounded linear operator `A : ℓ² →L[ℝ] Y` into a real normed space is automatically
`ℓ¹`-weak*-to-weak sequentially continuous. -/
theorem isWeakStarToWeakSeqCont_of_continuousLinearMap {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) :
    IsWeakStarToWeakSeqCont A := by
  intro u u₀ hu
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro g
  let f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := g.comp A
  let w : ℕ → ℝ := fun k ↦ f (lp.single 2 k 1)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  let ha : lp (fun _ : ℕ ↦ ℝ) 2 := (lp.dualEquiv ℝ ℕ 2 2 h2).symm f
  have hw_zero : Tendsto w atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero w).2 <|
      (tendsto_abs_lp2_coord ha).congr fun k ↦ by simp [ha, w]
  have heq (x : lp (fun _ : ℕ ↦ ℝ) 1) : (∑' k, w k * x k) = g (A (l1ToL2 x)) := by
    simp_rw [mul_comm (w _)]
    simpa only [f, w, l1ToL2_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] using
      (f.hasSum_smul_lp_single h2 (l1ToL2 x)).tsum_eq
  simpa only [heq] using hu w hw_zero

end SequenceSpaces

/-! ### 2. Assumptions `(A1)`–`(A3)`, domain `ℓ^{φ_k}`, and Tikhonov functional -/

section Definitions

/-- Assumption `(A1)`: each `φ_k : ℝ → ℝ` is nonnegative, nondecreasing, and continuous on
`[0, ∞)`, with `φ_k(0) = 0` and `φ_k(t) → ∞` as `t → ∞`. -/
def IsFlexPenaltyA1 (φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, (∀ t ≥ 0, 0 ≤ φ k t) ∧ MonotoneOn (φ k) (Ici 0) ∧
    ContinuousOn (φ k) (Ici 0) ∧ φ k 0 = 0 ∧ Tendsto (φ k) atTop atTop

/-- Assumption `(A2)`: uniform lower bound `c * t / (t + 1) ≤ φ_k(t)` for some `c > 0`,
all `k`, and all `t > 0`. -/
def IsFlexPenaltyA2 (φ : ℕ → ℝ → ℝ) : Prop :=
  ∃ c > 0, ∀ k : ℕ, ∀ t > 0, c * t / (t + 1) ≤ φ k t

/-- Assumption `(A3)`: uniform sublevel boundedness — for every `M > 0`, there exists `L > 0`
such that `φ_k(t) ≤ M` and `t ≥ 0` imply `t ≤ L` for all `k`. -/
def IsFlexPenaltyA3 (φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ M > 0, ∃ L > 0, ∀ k : ℕ, ∀ t ≥ 0, φ k t ≤ M → t ≤ L

/-- Membership in the flexible penalty domain `ℓ^{φ_k}`. -/
def MemFlexSpace (φ : ℕ → ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  Summable (fun k ↦ φ k |u k|)

/-- The flexible sparsity functional `φ(u) = ∑' k, φ_k(|u_k|)`. -/
def flexPenalty (φ : ℕ → ℝ → ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑' k, φ k |u k|

/-- The Tikhonov regularization objective `(1 / 2) * ‖A u - y‖ ^ 2 + α * φ(u)` on `ℓ²`. -/
def tikhonovObj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : ℕ → ℝ → ℝ)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  (1 / 2 : ℝ) * ‖A u - y‖ ^ 2 + α * flexPenalty φ u

/-- Predicate characterizing a minimizer of the Tikhonov objective over `ℓ² ∩ ℓ^{φ_k}`. -/
def IsTikhonovMin {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : ℕ → ℝ → ℝ)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  MemFlexSpace φ u ∧
    ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ v →
      tikhonovObj φ A y α u ≤ tikhonovObj φ A y α v

/-- Definitional unfolding of `IsFlexPenaltyA1`. -/
theorem isFlexPenaltyA1_def (φ : ℕ → ℝ → ℝ) :
    IsFlexPenaltyA1 φ ↔ ∀ k : ℕ, (∀ t ≥ 0, 0 ≤ φ k t) ∧ MonotoneOn (φ k) (Ici 0) ∧
      ContinuousOn (φ k) (Ici 0) ∧ φ k 0 = 0 ∧ Tendsto (φ k) atTop atTop := Iff.rfl

/-- Definitional unfolding of `IsFlexPenaltyA2`. -/
theorem isFlexPenaltyA2_def (φ : ℕ → ℝ → ℝ) :
    IsFlexPenaltyA2 φ ↔ ∃ c > 0, ∀ k : ℕ, ∀ t > 0, c * t / (t + 1) ≤ φ k t := Iff.rfl

/-- Definitional unfolding of `IsFlexPenaltyA3`. -/
theorem isFlexPenaltyA3_def (φ : ℕ → ℝ → ℝ) :
    IsFlexPenaltyA3 φ ↔ ∀ M > 0, ∃ L > 0, ∀ k : ℕ, ∀ t ≥ 0, φ k t ≤ M → t ≤ L := Iff.rfl

@[simp, grind =]
theorem memFlexSpace_iff (φ : ℕ → ℝ → ℝ) (u : ℕ → ℝ) :
    MemFlexSpace φ u ↔ Summable (fun k ↦ φ k |u k|) := Iff.rfl

/-- Definitional unfolding of `flexPenalty`. -/
theorem flexPenalty_def (φ : ℕ → ℝ → ℝ) (u : ℕ → ℝ) : flexPenalty φ u = ∑' k, φ k |u k| := rfl

/-- Definitional unfolding of `tikhonovObj`. -/
theorem tikhonovObj_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : ℕ → ℝ → ℝ)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    tikhonovObj φ A y α u = (1 / 2 : ℝ) * ‖A u - y‖ ^ 2 + α * flexPenalty φ u := rfl

/-- Definitional unfolding of `IsTikhonovMin`. -/
theorem isTikhonovMin_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : ℕ → ℝ → ℝ)
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsTikhonovMin φ A y α u ↔ MemFlexSpace φ u ∧
      ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ v →
        tikhonovObj φ A y α u ≤ tikhonovObj φ A y α v := Iff.rfl

/-- Under `(A1)`, `flexPenalty φ u` is nonnegative. -/
theorem flexPenalty_nonneg {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ) (u : ℕ → ℝ) :
    0 ≤ flexPenalty φ u := tsum_nonneg fun k ↦ (h1 k).1 |u k| (abs_nonneg _)

/-- Under `(A1)`, the zero sequence lies in `ℓ^{φ_k}`. -/
theorem memFlexSpace_zero {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ) :
    MemFlexSpace φ (0 : ℕ → ℝ) := by
  simp only [memFlexSpace_iff, Pi.zero_apply, abs_zero, (h1 _).2.2.2.1, summable_zero]

/-- Under `(A1)`, `flexPenalty φ 0 = 0`. -/
@[simp] theorem flexPenalty_zero {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ) :
    flexPenalty φ (0 : ℕ → ℝ) = 0 := by simp [flexPenalty_def, (h1 _).2.2.2.1]

/-- Negation preserves membership in `ℓ^{φ_k}`. -/
theorem memFlexSpace_neg {φ : ℕ → ℝ → ℝ} {u : ℕ → ℝ} :
    MemFlexSpace φ (-u) ↔ MemFlexSpace φ u := by simp [memFlexSpace_iff]

/-- Negation preserves `flexPenalty`. -/
@[simp] theorem flexPenalty_neg {φ : ℕ → ℝ → ℝ} (u : ℕ → ℝ) :
    flexPenalty φ (-u) = flexPenalty φ u := by simp [flexPenalty_def]

private lemma tendsto_finset_flexPenalty {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    {u : ℕ → ℕ → ℝ} {u₀ : ℕ → ℝ} (hcoord : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)))
    (s : Finset ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ s, φ k |u n k|) atTop (𝓝 (∑ k ∈ s, φ k |u₀ k|)) :=
  tendsto_finsetSum s fun k _ ↦ ((h1 k).2.2.1 |u₀ k| (abs_nonneg _)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcoord k).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _))

private lemma flexPenalty_le_of_tendsto_coord_of_bound {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    {u : ℕ → ℕ → ℝ} {u₀ : ℕ → ℝ} (hcoord : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)))
    (hmem : ∀ᶠ n in atTop, MemFlexSpace φ (u n))
    {M : ℝ} (hbound : ∀ᶠ n in atTop, flexPenalty φ (u n) ≤ M) :
    MemFlexSpace φ u₀ ∧ flexPenalty φ u₀ ≤ M := by
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, φ k |u₀ k| ≤ M := fun s ↦
    le_of_tendsto (tendsto_finset_flexPenalty h1 hcoord s) (by
      filter_upwards [hmem, hbound] with n hmn hn
      exact (hmn.sum_le_tsum s fun k _ ↦ (h1 k).1 _ (abs_nonneg _)).trans hn)
  exact ⟨summable_of_sum_le (fun k ↦ (h1 k).1 _ (abs_nonneg _)) hfin,
    Real.tsum_le_of_sum_le (fun k ↦ (h1 k).1 _ (abs_nonneg _)) hfin⟩

end Definitions

/-! ### 3. Kadec–Klee property (Proposition 2.1) and counterexample -/

section KadecKlee

/-- A concave function on `[0, ∞)` vanishing at `0` is subadditive on `[0, ∞)`. -/
theorem concaveOn_subadditive_of_zero {f : ℝ → ℝ} (hconv : ConcaveOn ℝ (Ici 0) f)
    (hf0 : f 0 = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f (s + t) ≤ f s + f t := by
  rcases eq_or_lt_of_le hs with rfl | hs0; · simp [hf0]
  rcases eq_or_lt_of_le ht with rfl | ht0; · simp [hf0]
  have hst : 0 < s + t := add_pos hs0 ht0
  have hhalf (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = s + t) :
      (x / (s + t)) * f (s + t) ≤ f x := by
    have hc := hconv.2 (show s + t ∈ Ici 0 from hst.le) (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (div_nonneg hx hst.le) (div_nonneg hy hst.le) (by rw [← add_div, hxy, div_self hst.ne'])
    have hpt : (x / (s + t)) • (s + t) + (y / (s + t)) • (0 : ℝ) = x := by
      simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
    rw [hpt] at hc; simpa only [smul_eq_mul, hf0, mul_zero, add_zero] using hc
  have hsum := add_le_add (hhalf s t hs ht rfl) (hhalf t s ht hs (add_comm t s))
  rwa [← add_mul, ← add_div, div_self hst.ne', one_mul] at hsum

/-- **Repaired Proposition 2.1 (Kadec–Klee property under uniform subadditivity / doubling)**:
if `φ` satisfies `(A1)` and a uniform doubling condition `φ_k(s + t) ≤ C * (φ_k(s) + φ_k(t))`,
then componentwise convergence `uⁿ → u₀` in `ℓ^{φ_k}` together with `φ(uⁿ) → φ(u₀)` implies
`uⁿ - u₀ ∈ ℓ^{φ_k}` and `φ(uⁿ - u₀) → 0`. -/
theorem kadec_klee_of_uniform_subadditive {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (hsub : ∃ C > 0, ∀ k : ℕ, ∀ s ≥ 0, ∀ t ≥ 0, φ k (s + t) ≤ C * (φ k s + φ k t))
    {u : ℕ → ℕ → ℝ} {u₀ : ℕ → ℝ} (hu : ∀ n, MemFlexSpace φ (u n))
    (hu₀ : MemFlexSpace φ u₀) (hcoord : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)))
    (hpen : Tendsto (fun n ↦ flexPenalty φ (u n)) atTop (𝓝 (flexPenalty φ u₀))) :
    (∀ n, MemFlexSpace φ (fun k ↦ u n k - u₀ k)) ∧
      Tendsto (fun n ↦ flexPenalty φ (fun k ↦ u n k - u₀ k)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsubC⟩ := hsub
  have hdom (n k : ℕ) : φ k |u n k - u₀ k| ≤ C * (φ k |u n k| + φ k |u₀ k|) :=
    ((h1 k).2.1 (abs_nonneg _) (by positivity : 0 ≤ |u n k| + |u₀ k|) (abs_sub _ _)).trans
      (hsubC k _ (abs_nonneg _) _ (abs_nonneg _))
  have hdiff_mem : ∀ n, MemFlexSpace φ (fun k ↦ u n k - u₀ k) := fun n ↦
    Summable.of_nonneg_of_le (fun k ↦ (h1 k).1 _ (abs_nonneg _)) (hdom n)
      (((hu n).add hu₀).mul_left C)
  refine ⟨hdiff_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (6 * C); have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hu₀.hasSum.tendsto_sum_nat δ hδ
  have htail₀ : ∑' k, φ (k + K) |u₀ (k + K)| < δ := by
    linarith [(abs_lt.1 (hK K le_rfl)).1, hu₀.sum_add_tsum_nat_add K]
  have htail_lim : Tendsto (fun n ↦ ∑' k, φ (k + K) |u n (k + K)|) atTop
      (𝓝 (∑' k, φ (k + K) |u₀ (k + K)|)) := by
    have hlim := hpen.sub (tendsto_finset_flexPenalty h1 hcoord (Finset.range K))
    rw [flexPenalty_def, ← hu₀.sum_add_tsum_nat_add K, add_sub_cancel_left] at hlim
    exact hlim.congr fun n ↦ by
      rw [flexPenalty_def, ← (hu n).sum_add_tsum_nat_add K, add_sub_cancel_left]
  have htail_ev : ∀ᶠ n in atTop, ∑' k, φ (k + K) |u n (k + K)| < 2 * δ :=
    htail_lim.eventually (Iio_mem_nhds (by linarith))
  have hhead_diff : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, φ k |u n k - u₀ k|) atTop (𝓝 0) := by
    rw [← show ∑ k ∈ Finset.range K, φ k |u₀ k - u₀ k| = 0 by simp [(h1 _).2.2.2.1]]
    exact tendsto_finset_flexPenalty h1 (fun k ↦ (hcoord k).sub_const (u₀ k)) (Finset.range K)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (htail_ev.and (hhead_diff.eventually (Iio_mem_nhds (half_pos hε))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htail_n, hhead_n⟩ := hN n hn
  have hsn : Summable (fun k ↦ φ (k + K) |u n (k + K)|) :=
    (hu n).comp_injective (add_left_injective K)
  have hs0 : Summable (fun k ↦ φ (k + K) |u₀ (k + K)|) :=
    hu₀.comp_injective (add_left_injective K)
  have htail_bound := (((hdiff_mem n).comp_injective (add_left_injective K)).tsum_le_tsum
    (fun k ↦ hdom n (k + K)) ((hsn.add hs0).mul_left C)).trans_eq
    (by rw [tsum_mul_left, hsn.tsum_add hs0])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (flexPenalty_nonneg h1 _), flexPenalty_def,
    ← (hdiff_mem n).sum_add_tsum_nat_add K]
  have h3 := mul_lt_mul_of_pos_left (add_lt_add htail_n htail₀) hC
  have hdone : ε / 2 + C * (2 * δ + δ) = ε := by simp only [δ]; field_simp; ring
  linarith

private lemma concaveOn_uniform_subadditive {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (hconc : ∀ k : ℕ, ConcaveOn ℝ (Ici 0) (φ k)) :
    ∃ C > 0, ∀ k : ℕ, ∀ s ≥ 0, ∀ t ≥ 0, φ k (s + t) ≤ C * (φ k s + φ k t) :=
  ⟨1, one_pos, fun k _ hs _ ht ↦ by
    simpa only [one_mul] using concaveOn_subadditive_of_zero (hconc k) (h1 k).2.2.2.1 hs ht⟩

/-- **Proposition 2.1 (Kadec–Klee property for concave flexible penalties)**: under `(A1)` and
the standing concavity assumption `∀ k, ConcaveOn ℝ (Ici 0) (φ k)`, componentwise convergence
plus penalty convergence implies `φ(uⁿ - u₀) → 0`. -/
theorem kadec_klee_of_concave {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (hconc : ∀ k : ℕ, ConcaveOn ℝ (Ici 0) (φ k))
    {u : ℕ → ℕ → ℝ} {u₀ : ℕ → ℝ} (hu : ∀ n, MemFlexSpace φ (u n))
    (hu₀ : MemFlexSpace φ u₀) (hcoord : ∀ k, Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)))
    (hpen : Tendsto (fun n ↦ flexPenalty φ (u n)) atTop (𝓝 (flexPenalty φ u₀))) :
    (∀ n, MemFlexSpace φ (fun k ↦ u n k - u₀ k)) ∧
      Tendsto (fun n ↦ flexPenalty φ (fun k ↦ u n k - u₀ k)) atTop (𝓝 0) :=
  kadec_klee_of_uniform_subadditive h1 (concaveOn_uniform_subadditive h1 hconc) hu hu₀ hcoord hpen

private def kadecCounterPhi (k : ℕ) (t : ℝ) : ℝ :=
  let a : ℝ := (2 : ℝ)⁻¹ ^ k
  if t ≤ a then t else if t ≤ 2 * a then a + ((1 - a) / a) * (t - a) else 1 + (t - 2 * a)

private lemma kadecCounterPhi_mid_eq (k : ℕ) :
    (2 : ℝ)⁻¹ ^ k + ((1 - (2 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k) *
      (2 * (2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ k) = 1 := by
  have ha0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
  rw [show 2 * (2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ k by ring,
    div_mul_cancel₀ _ ha0.ne']; ring

private lemma kadecCounterPhi_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kadecCounterPhi k t := by
  dsimp only [kadecCounterPhi]
  have ha0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
  have ha1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs with h1 h2
  · exact ht
  · have hm : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k := div_nonneg (sub_nonneg.2 ha1) ha0.le
    nlinarith [lt_of_not_ge h1]
  · linarith [lt_of_not_ge h2]

private lemma kadecCounterPhi_mono (k : ℕ) : Monotone (kadecCounterPhi k) := by
  intro s t hst; dsimp only [kadecCounterPhi]
  have ha0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
  have ha1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hm : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k := div_nonneg (sub_nonneg.2 ha1) ha0.le
  have hmid := kadecCounterPhi_mid_eq k
  by_cases hs1 : s ≤ (2 : ℝ)⁻¹ ^ k <;> by_cases ht1 : t ≤ (2 : ℝ)⁻¹ ^ k
  · simp only [hs1, ht1, ↓reduceIte, hst]
  · simp only [hs1, ht1, ↓reduceIte]; split_ifs with ht2
    · nlinarith [lt_of_not_ge ht1]
    · linarith [lt_of_not_ge ht2]
  · exact absurd (hst.trans ht1) hs1
  · by_cases hs2 : s ≤ 2 * (2 : ℝ)⁻¹ ^ k <;> by_cases ht2 : t ≤ 2 * (2 : ℝ)⁻¹ ^ k
    · simp only [hs1, ht1, hs2, ht2, ↓reduceIte]; nlinarith
    · simp only [hs1, ht1, hs2, ht2, ↓reduceIte]
      have hup : (2 : ℝ)⁻¹ ^ k + ((1 - (2 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k) * (s - (2 : ℝ)⁻¹ ^ k) ≤ 1 :=
        by nlinarith
      linarith [lt_of_not_ge ht2]
    · exact absurd (hst.trans ht2) hs2
    · simp only [hs1, ht1, hs2, ht2, ↓reduceIte]; linarith

private lemma kadecCounterPhi_cont (k : ℕ) : Continuous (kadecCounterPhi k) := by
  unfold kadecCounterPhi
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ ?_
    rw [hx]; linarith [kadecCounterPhi_mid_eq k]
  · simp [hx]

/-- **Counterexample to Proposition 2.1 without uniform subadditivity**: there exist penalties `φ`
satisfying `(A1)`–`(A3)` and sequences `uⁿ → u` componentwise in `ℓ^{φ_k}` with `φ(uⁿ) = φ(u)`,
such that `φ(uⁿ - u) = 1` for every `n` and hence does not converge to `0`. -/
theorem kadec_klee_counterexample :
    ∃ (φ : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (uSeq : ℕ → ℕ → ℝ),
      IsFlexPenaltyA1 φ ∧ IsFlexPenaltyA2 φ ∧ IsFlexPenaltyA3 φ ∧
      MemFlexSpace φ u ∧ (∀ n, MemFlexSpace φ (uSeq n)) ∧
      (∀ k, Tendsto (fun n ↦ uSeq n k) atTop (𝓝 (u k))) ∧
      Tendsto (fun n ↦ flexPenalty φ (uSeq n)) atTop (𝓝 (flexPenalty φ u)) ∧
      ¬ Tendsto (fun n ↦ flexPenalty φ (fun k ↦ uSeq n k - u k)) atTop (𝓝 0) := by
  let φ := kadecCounterPhi
  let u : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k
  let uSeq : ℕ → ℕ → ℝ := fun n k ↦ if k = n then -((2 : ℝ)⁻¹ ^ n) else (2 : ℝ)⁻¹ ^ k
  have hA1 : IsFlexPenaltyA1 φ := fun k ↦ by
    refine ⟨fun _ ht ↦ kadecCounterPhi_nonneg k ht, (kadecCounterPhi_mono k).monotoneOn _,
      (kadecCounterPhi_cont k).continuousOn, by simp [φ, kadecCounterPhi, pow_nonneg], ?_⟩
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_id : Tendsto id atTop atTop).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_gt_atTop (2 * (2 : ℝ)⁻¹ ^ k)] with t ht
    have h1 : ¬ t ≤ (2 : ℝ)⁻¹ ^ k := by
      have : 0 < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k; linarith
    have ha1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [φ, kadecCounterPhi, h1, ↓reduceIte, not_le.2 ht, id_eq]; linarith
  have hA2 : IsFlexPenaltyA2 φ := ⟨1, one_pos, fun k t ht ↦ by
    rw [one_mul]; have ha0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
    have hdiv : t / (t + 1) ≤ min t 1 :=
      le_min (div_le_self ht.le (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    dsimp only [φ, kadecCounterPhi]; split_ifs with h1 h2
    · exact hdiv.trans (min_le_left _ _)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num; exact hdiv.trans (min_le_right _ _)
      · have ha_half : (2 : ℝ)⁻¹ ^ k ≤ 1 / 2 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
        have hm1 : 1 ≤ (1 - (2 : ℝ)⁻¹ ^ k) / (2 : ℝ)⁻¹ ^ k := by rw [le_div_iff₀ ha0]; linarith
        exact (hdiv.trans (min_le_left _ _)).trans (by nlinarith [lt_of_not_ge h1])
    · exact (hdiv.trans (min_le_right _ _)).trans (by linarith [lt_of_not_ge h2])⟩
  have hA3 : IsFlexPenaltyA3 φ := fun M _ ↦ ⟨M + 2, by positivity, fun k t _ hφ ↦ by
    have ha1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ha0 : 0 ≤ (2 : ℝ)⁻¹ ^ k := pow_nonneg (by norm_num) k
    dsimp only [φ, kadecCounterPhi] at hφ; split_ifs at hφ <;> linarith⟩
  have hphi_u (k : ℕ) : φ k |u k| = (2 : ℝ)⁻¹ ^ k := by simp [φ, kadecCounterPhi, u]
  have hphi_uSeq (n k : ℕ) : φ k |uSeq n k| = (2 : ℝ)⁻¹ ^ k := by
    have heq : |uSeq n k| = |u k| := by by_cases hkn : k = n <;> simp [uSeq, u, hkn, abs_neg]
    rw [heq, hphi_u k]
  have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdiff_one (n : ℕ) : flexPenalty φ (fun k ↦ uSeq n k - u k) = 1 := by
    have hterm (k : ℕ) : φ k |uSeq n k - u k| = if k = n then (1 : ℝ) else 0 := by
      by_cases hkn : k = n
      · subst hkn
        have hsub : |uSeq k k - u k| = 2 * (2 : ℝ)⁻¹ ^ k := by
          simp only [uSeq, ↓reduceIte, u]
          rw [show -((2 : ℝ)⁻¹ ^ k) - (2 : ℝ)⁻¹ ^ k = -(2 * (2 : ℝ)⁻¹ ^ k) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        have hnot : ¬ 2 * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k := by
          have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k; linarith
        rw [hsub]; simpa only [φ, kadecCounterPhi, hnot, ↓reduceIte, le_rfl] using
          kadecCounterPhi_mid_eq k
      · simp [φ, kadecCounterPhi, uSeq, u, hkn, pow_nonneg]
    simp only [flexPenalty_def]; simp_rw [hterm]; simp
  refine ⟨φ, u, uSeq, hA1, hA2, hA3, by rw [memFlexSpace_iff]; simp_rw [hphi_u]; exact hgeom,
    fun n ↦ by rw [memFlexSpace_iff]; simp_rw [hphi_uSeq]; exact hgeom,
    fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ by
      simp [uSeq, u, Nat.ne_of_lt (Nat.lt_of_succ_le hn)],
    by simp_rw [fun n ↦ show flexPenalty φ (uSeq n) = flexPenalty φ u by
      simp only [flexPenalty_def]; simp_rw [hphi_uSeq, hphi_u]]; exact tendsto_const_nhds,
    fun h ↦ by simp_rw [hdiff_one] at h; exact one_ne_zero (tendsto_const_nhds_iff.1 h)⟩

end KadecKlee

/-! ### 4. Examples (Remark 2.2 (1)–(4)) -/

section Examples

private lemma concaveOn_comp_monotoneOn {g h : ℝ → ℝ} {D₁ D₂ : Set ℝ}
    (hg_conc : ConcaveOn ℝ D₂ g) (hg_mono : MonotoneOn g D₂)
    (hh_conc : ConcaveOn ℝ D₁ h) (hmap : MapsTo h D₁ D₂) :
    ConcaveOn ℝ D₁ (fun t ↦ g (h t)) := by
  refine ⟨hh_conc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  exact (hg_conc.2 (hmap hx) (hmap hy) ha hb hab).trans
    (hg_mono (hg_conc.1 (hmap hx) (hmap hy) ha hb hab) (hmap (hh_conc.1 hx hy ha hb hab))
      (hh_conc.2 hx hy ha hb hab))

private lemma concaveOn_log_add_one : ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ Real.log (t + 1)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlin : a • x + b • y + 1 = a • (x + 1) + b • (y + 1) := by
    simp only [smul_eq_mul]; nlinarith [hab]
  dsimp only
  rw [hlin]
  exact strictConcaveOn_log_Ioi.concaveOn.2
    (by dsimp [Ici] at hx; dsimp [Ioi]; linarith)
    (by dsimp [Ici] at hy; dsimp [Ioi]; linarith) ha hb hab

private lemma log_add_one_ge_div {t : ℝ} (ht : 0 ≤ t) : t / (t + 1) ≤ Real.log (t + 1) := by
  have hle := Real.log_le_sub_one_of_pos (show 0 < 1 / (t + 1) by positivity)
  rw [one_div, Real.log_inv] at hle
  have hsub : (t + 1)⁻¹ - 1 = -(t / (t + 1)) := by field_simp; ring
  linarith

private lemma rpow_ge_div_add_one {q t : ℝ} (hq : q ∈ Ioc 0 1) (ht : 0 < t) :
    t / (t + 1) ≤ t ^ q := by
  by_cases h1 : t ≤ 1
  · have hge : t ≤ t ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht h1 hq.2
    exact (div_le_self ht.le (by linarith)).trans hge
  · exact ((div_le_one (by linarith)).2 (by linarith)).trans
      (Real.one_le_rpow (not_le.1 h1).le hq.1.le)

private lemma rpow_a3_bound {q q₀ M t : ℝ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q) (ht : 0 ≤ t)
    (hφ : t ^ q ≤ M) : t ≤ max 1 (M ^ (1 / q₀)) := by
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · have hM0 : t ^ q₀ ≤ M := (Real.rpow_le_rpow_of_exponent_le (not_le.1 h1).le hq).trans hφ
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht _) hM0 (show 0 ≤ 1 / q₀ by positivity)
    rw [← Real.rpow_mul ht, mul_one_div_cancel hq₀.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_max_right _ _)

/-- Example (1) of Remark 2.2: `φ_k(t) = t ^ p_k`. -/
def rpowPenalty (p : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := t ^ p k

@[simp, grind =]
theorem rpowPenalty_apply (p : ℕ → ℝ) (k : ℕ) (t : ℝ) : rpowPenalty p k t = t ^ p k := rfl

/-- Verification of `(A1)` for `rpowPenalty`. -/
theorem isFlexPenaltyA1_rpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioc 0 1) :
    IsFlexPenaltyA1 (rpowPenalty p) := fun k ↦
  ⟨fun _ ht ↦ Real.rpow_nonneg ht _, fun _ hs _ _ hst ↦ Real.rpow_le_rpow hs hst (hp k).1.le,
    (Real.continuous_rpow_const (hp k).1.le).continuousOn,
    Real.zero_rpow (hp k).1.ne', tendsto_rpow_atTop (hp k).1⟩

/-- Verification of `(A2)` with constant `c = 1` for `rpowPenalty`. -/
theorem isFlexPenaltyA2_rpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioc 0 1) :
    IsFlexPenaltyA2 (rpowPenalty p) :=
  ⟨1, one_pos, fun k _ ht ↦ by
    simpa only [one_mul, rpowPenalty_apply] using rpow_ge_div_add_one (hp k) ht⟩

/-- Verification of `(A3)` for `rpowPenalty` when `0 < p₀ ≤ p k`. -/
theorem isFlexPenaltyA3_rpowPenalty {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hinf : ∀ k, p₀ ≤ p k) :
    IsFlexPenaltyA3 (rpowPenalty p) := fun M _ ↦
  ⟨max 1 (M ^ (1 / p₀)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun k _ ht hφ ↦ rpow_a3_bound hp₀ (hinf k) ht hφ⟩

/-- Verification of concavity on `[0, ∞)` for `rpowPenalty`. -/
theorem concaveOn_rpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioc 0 1) (k : ℕ) :
    ConcaveOn ℝ (Ici 0) (rpowPenalty p k) := Real.concaveOn_rpow (hp k).1.le (hp k).2

/-- Example (2) of Remark 2.2: `φ_k(t) = log (t ^ p_k + 1)`. -/
def logRpowPenalty (p : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := Real.log (t ^ p k + 1)

@[simp, grind =]
theorem logRpowPenalty_apply (p : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    logRpowPenalty p k t = Real.log (t ^ p k + 1) := rfl

/-- Verification of `(A1)` for `logRpowPenalty`. -/
theorem isFlexPenaltyA1_logRpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioc 0 1) :
    IsFlexPenaltyA1 (logRpowPenalty p) := fun k ↦ by
  have hp0 : 0 < p k := (hp k).1
  refine ⟨fun t ht ↦ Real.log_nonneg (by linarith [Real.rpow_nonneg ht (p k)]),
    fun s hs t _ hst ↦ Real.log_le_log (by linarith [Real.rpow_nonneg hs (p k)])
      (by linarith [Real.rpow_le_rpow hs hst hp0.le]),
    ContinuousOn.log ((Real.continuous_rpow_const hp0.le).continuousOn.add continuousOn_const)
      fun t ht ↦ by linarith [Real.rpow_nonneg ht (p k)],
    by simp [logRpowPenalty, Real.zero_rpow hp0.ne'],
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop hp0).atTop_add tendsto_const_nhds)⟩

/-- Verification of `(A2)` with constant `c = p₀` for `logRpowPenalty`. -/
theorem isFlexPenaltyA2_logRpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioc 0 1)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hinf : ∀ k, p₀ ≤ p k) :
    IsFlexPenaltyA2 (logRpowPenalty p) := ⟨p₀, hp₀, fun k t ht ↦ by
  have hadd : (t + 1) ^ p k ≤ t ^ p k + 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_add_le_add_rpow ht.le zero_le_one (hp k).1.le (hp k).2
  have hlog : p k * Real.log (t + 1) ≤ Real.log (t ^ p k + 1) := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hadd
  calc p₀ * t / (t + 1) = p₀ * (t / (t + 1)) := by ring
    _ ≤ p k * (t / (t + 1)) := mul_le_mul_of_nonneg_right (hinf k) (by positivity)
    _ ≤ p k * Real.log (t + 1) := mul_le_mul_of_nonneg_left (log_add_one_ge_div ht.le) (hp k).1.le
    _ ≤ logRpowPenalty p k t := hlog⟩

/-- Verification of `(A3)` for `logRpowPenalty` when `0 < p₀ ≤ p k`. -/
theorem isFlexPenaltyA3_logRpowPenalty {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hinf : ∀ k, p₀ ≤ p k) :
    IsFlexPenaltyA3 (logRpowPenalty p) := fun M _ ↦
  ⟨max 1 ((Real.exp M - 1) ^ (1 / p₀)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun k t ht hφ ↦ rpow_a3_bound hp₀ (hinf k) ht (by
      have h1 := Real.exp_le_exp.2 hφ
      rw [logRpowPenalty_apply, Real.exp_log (by linarith [Real.rpow_nonneg ht (p k)])] at h1
      linarith)⟩

/-- Verification of concavity on `[0, ∞)` for `logRpowPenalty`. -/
theorem concaveOn_logRpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioc 0 1) (k : ℕ) :
    ConcaveOn ℝ (Ici 0) (logRpowPenalty p k) := by
  change ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (t ^ p k + 1))
  exact concaveOn_comp_monotoneOn (g := fun s ↦ Real.log (s + 1)) (h := fun t ↦ t ^ p k)
    concaveOn_log_add_one
    (fun _ (hx : 0 ≤ _) _ _ hxy ↦ Real.log_le_log (by linarith) (by linarith))
    (Real.concaveOn_rpow (hp k).1.le (hp k).2) (fun _ (ht : 0 ≤ _) ↦ Real.rpow_nonneg ht _)

/-- Example (3) of Remark 2.2: `φ_k(t) = log (t + 1) + t ^ p_k`. -/
def logAddRpowPenalty (p : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := Real.log (t + 1) + t ^ p k

@[simp, grind =]
theorem logAddRpowPenalty_apply (p : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    logAddRpowPenalty p k t = Real.log (t + 1) + t ^ p k := rfl

/-- Verification of `(A1)` for `logAddRpowPenalty`. -/
theorem isFlexPenaltyA1_logAddRpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioo 0 1) :
    IsFlexPenaltyA1 (logAddRpowPenalty p) := fun k ↦ by
  have hp0 : 0 < p k := (hp k).1
  refine ⟨fun t ht ↦ add_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg ht _),
    fun s (hs : 0 ≤ s) t _ hst ↦ add_le_add (Real.log_le_log (by linarith) (by linarith))
      (Real.rpow_le_rpow hs hst hp0.le),
    ContinuousOn.add (ContinuousOn.log (continuousOn_id.add continuousOn_const)
      fun t (ht : 0 ≤ t) ↦ by linarith) (Real.continuous_rpow_const hp0.le).continuousOn,
    by simp [logAddRpowPenalty, Real.zero_rpow hp0.ne'], ?_⟩
  change Tendsto (fun t ↦ Real.log (t + 1) + t ^ p k) atTop atTop
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop hp0)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  linarith [Real.log_nonneg (by linarith : 1 ≤ t + 1)]

/-- Verification of `(A2)` with constant `c = 2` for `logAddRpowPenalty`. -/
theorem isFlexPenaltyA2_logAddRpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioo 0 1) :
    IsFlexPenaltyA2 (logAddRpowPenalty p) := ⟨2, by norm_num, fun k t ht ↦ by
  have h1 := log_add_one_ge_div ht.le; have h2 := rpow_ge_div_add_one ⟨(hp k).1, (hp k).2.le⟩ ht
  calc 2 * t / (t + 1) = t / (t + 1) + t / (t + 1) := by ring
    _ ≤ Real.log (t + 1) + t ^ p k := add_le_add h1 h2⟩

/-- Verification of `(A3)` for `logAddRpowPenalty`. -/
theorem isFlexPenaltyA3_logAddRpowPenalty (p : ℕ → ℝ) :
    IsFlexPenaltyA3 (logAddRpowPenalty p) := fun M hM ↦
  ⟨Real.exp M - 1, sub_pos.2 (Real.one_lt_exp_iff.2 hM), fun k t ht hφ ↦ by
    rw [logAddRpowPenalty_apply] at hφ
    have h1 := Real.exp_le_exp.2 (show Real.log (t + 1) ≤ M by linarith [Real.rpow_nonneg ht (p k)])
    rw [Real.exp_log (by linarith)] at h1; linarith⟩

/-- Verification of concavity on `[0, ∞)` for `logAddRpowPenalty`. -/
theorem concaveOn_logAddRpowPenalty {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Ioo 0 1) (k : ℕ) :
    ConcaveOn ℝ (Ici 0) (logAddRpowPenalty p k) :=
  concaveOn_log_add_one.add (Real.concaveOn_rpow (hp k).1.le (hp k).2.le)

/-- Example (4) of Remark 2.2: `φ_k(t) = (t + t ^ p_k) ^ q_k`. -/
def sumRpowPenalty (p q : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ := (t + t ^ p k) ^ q k

@[simp, grind =]
theorem sumRpowPenalty_apply (p q : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    sumRpowPenalty p q k t = (t + t ^ p k) ^ q k := rfl

/-- Verification of `(A1)` for `sumRpowPenalty`. -/
theorem isFlexPenaltyA1_sumRpowPenalty {p q : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Ioo 0 1) (hq : ∀ k, q k ∈ Ioo 0 1) :
    IsFlexPenaltyA1 (sumRpowPenalty p q) := fun k ↦ by
  have hp0 : 0 < p k := (hp k).1; have hq0 : 0 < q k := (hq k).1
  refine ⟨fun t ht ↦ Real.rpow_nonneg (add_nonneg ht (Real.rpow_nonneg ht _)) _,
    fun s hs t _ hst ↦ Real.rpow_le_rpow (add_nonneg hs (Real.rpow_nonneg hs _))
      (add_le_add hst (Real.rpow_le_rpow hs hst hp0.le)) hq0.le,
    (Real.continuous_rpow_const hq0.le).continuousOn.comp (s := Ici 0) (t := Ici 0)
      (continuousOn_id.add (Real.continuous_rpow_const hp0.le).continuousOn)
      (fun t (ht : 0 ≤ t) ↦ add_nonneg ht (Real.rpow_nonneg ht _)),
    by simp [sumRpowPenalty, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne'], ?_⟩
  change Tendsto (fun t ↦ (t + t ^ p k) ^ q k) atTop atTop
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop hq0)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Real.rpow_le_rpow ht (le_add_of_nonneg_right (Real.rpow_nonneg ht _)) hq0.le

/-- Verification of `(A2)` with constant `c = 1` for `sumRpowPenalty`. -/
theorem isFlexPenaltyA2_sumRpowPenalty {p q : ℕ → ℝ} (hq : ∀ k, q k ∈ Ioo 0 1) :
    IsFlexPenaltyA2 (sumRpowPenalty p q) := ⟨1, one_pos, fun k t ht ↦ by
  rw [one_mul, sumRpowPenalty_apply]
  exact (rpow_ge_div_add_one ⟨(hq k).1, (hq k).2.le⟩ ht).trans
    (Real.rpow_le_rpow ht.le (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)) (hq k).1.le)⟩

/-- Verification of `(A3)` for `sumRpowPenalty` when `0 < q₀ ≤ q k`. -/
theorem isFlexPenaltyA3_sumRpowPenalty {p q : ℕ → ℝ} (hq : ∀ k, q k ∈ Ioo 0 1)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hinf : ∀ k, q₀ ≤ q k) :
    IsFlexPenaltyA3 (sumRpowPenalty p q) := fun M hM ↦ by
  obtain ⟨L, hL0, hL⟩ := isFlexPenaltyA3_rpowPenalty hq₀ hinf M hM
  refine ⟨L, hL0, fun k t ht hφ ↦ hL k t ht ?_⟩
  exact (Real.rpow_le_rpow ht (le_add_of_nonneg_right (Real.rpow_nonneg ht _))
    (hq k).1.le).trans hφ

/-- Verification of concavity on `[0, ∞)` for `sumRpowPenalty`. -/
theorem concaveOn_sumRpowPenalty {p q : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Ioo 0 1) (hq : ∀ k, q k ∈ Ioo 0 1) (k : ℕ) :
    ConcaveOn ℝ (Ici 0) (sumRpowPenalty p q k) := by
  change ConcaveOn ℝ (Ici 0) (fun t ↦ (t + t ^ p k) ^ q k)
  exact concaveOn_comp_monotoneOn (g := fun s ↦ s ^ q k) (h := fun t ↦ t + t ^ p k)
    (Real.concaveOn_rpow (hq k).1.le (hq k).2.le)
    (fun _ (hs : 0 ≤ _) _ _ hst ↦ Real.rpow_le_rpow hs hst (hq k).1.le)
    ((concaveOn_id (convex_Ici 0)).add (Real.concaveOn_rpow (hp k).1.le (hp k).2.le))
    (fun _ (ht : 0 ≤ _) ↦ add_nonneg ht (Real.rpow_nonneg ht _))

end Examples

/-! ### 5. Inclusion `ℓ^{φ_k} ⊆ ℓ¹` and coercivity (Lemma 2.3 and Corollary 2.4) -/

section InclusionAndCoercivity

/-- **Lemma 2.3 (Sublevel `ℓ¹` bound)**: under `(A1)`–`(A3)`, for every `M > 0`, there is a
constant `C > 0` such that `u ∈ ℓ^{φ_k}` and `φ(u) ≤ M` imply `u ∈ ℓ¹` and
`C * ∑' k, |u_k| ≤ φ(u)`. -/
theorem flexPenalty_sublevel_l1_bound {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ u : ℕ → ℝ, MemFlexSpace φ u → flexPenalty φ u ≤ M →
      Summable (fun k ↦ |u k|) ∧ C * (∑' k, |u k|) ≤ flexPenalty φ u := by
  obtain ⟨c, hc, h2c⟩ := h2; obtain ⟨L, _, h3L⟩ := h3 M hM
  refine ⟨c / (L + 1), by positivity, fun u hu hle ↦ ?_⟩
  have hterm (k : ℕ) : (c / (L + 1)) * |u k| ≤ φ k |u k| := by
    have huk : |u k| ≤ L := h3L k |u k| (abs_nonneg _)
      ((hu.le_tsum k fun j _ ↦ (h1 j).1 _ (abs_nonneg _)).trans hle)
    rcases (abs_nonneg (u k)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, (h1 k).2.2.2.1]
    · exact (by rw [div_mul_eq_mul_div]; gcongr :
        (c / (L + 1)) * |u k| ≤ c * |u k| / (|u k| + 1)).trans (h2c k |u k| hpos)
  have hsum_scaled := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hu
  refine ⟨by simpa only [inv_mul_cancel_left₀ (by positivity : c / (L + 1) ≠ 0)] using
    hsum_scaled.mul_left ((c / (L + 1))⁻¹), ?_⟩
  exact (tsum_mul_left.symm.trans_le (hsum_scaled.tsum_le_tsum hterm hu))

/-- **Lemma 2.3 (`ℓ^{φ_k} ⊆ ℓ¹`)**: under `(A1)`–`(A3)`, every `u ∈ ℓ^{φ_k}` lies in `ℓ¹`. -/
theorem memℓp_one_of_memFlexSpace {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ) {u : ℕ → ℝ} (hu : MemFlexSpace φ u) :
    Memℓp u 1 :=
  memℓp_one_of_summable_abs ((flexPenalty_sublevel_l1_bound h1 h2 h3
    (lt_of_lt_of_le zero_lt_one (le_max_right (flexPenalty φ u) 1))).choose_spec.2 u hu
    (le_max_left _ _)).1

/-- **Lemma 2.3 (pointwise constant)**: for each `u ∈ ℓ^{φ_k}`, there exists `C > 0` such that
`C * ∑' k, |u_k| ≤ φ(u)`. -/
theorem exists_pos_mul_tsum_abs_le_flexPenalty {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ) {u : ℕ → ℝ} (hu : MemFlexSpace φ u) :
    ∃ C > 0, C * (∑' k, |u k|) ≤ flexPenalty φ u := by
  obtain ⟨C, hC, hbound⟩ := flexPenalty_sublevel_l1_bound h1 h2 h3
    (lt_of_lt_of_le zero_lt_one (le_max_right (flexPenalty φ u) 1))
  exact ⟨C, hC, (hbound u hu (le_max_left _ _)).2⟩

/-- **Counterexample to uniform constant in Lemma 2.3**: for `φ_k(t) = √t` (satisfying `(A1)`–
`(A3)`), there is no single `C > 0` satisfying `C * ‖u‖₁ ≤ φ(u)` uniformly for all
`u ∈ ℓ^{φ_k}`. -/
theorem inclusion_no_uniform_const :
    let φ : ℕ → ℝ → ℝ := fun _ t ↦ √t
    IsFlexPenaltyA1 φ ∧ IsFlexPenaltyA2 φ ∧ IsFlexPenaltyA3 φ ∧
      ¬ ∃ C > 0, ∀ u : ℕ → ℝ, MemFlexSpace φ u → C * (∑' k, |u k|) ≤ flexPenalty φ u := by
  let φ : ℕ → ℝ → ℝ := fun _ t ↦ √t
  have hA1 : IsFlexPenaltyA1 φ := fun _ ↦
    ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ _ _ hst ↦ Real.sqrt_le_sqrt hst,
      Real.continuous_sqrt.continuousOn, Real.sqrt_zero,
      show Tendsto (fun t : ℝ ↦ √t) atTop atTop by
        rw [funext Real.sqrt_eq_rpow]; exact tendsto_rpow_atTop (by norm_num)⟩
  have hA2 : IsFlexPenaltyA2 φ := ⟨1, one_pos, fun _ t ht ↦ by
    rw [one_mul, div_le_iff₀ (by linarith)]
    have hsq : t ^ 2 ≤ (√t * (t + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]; nlinarith
    have hnn : 0 ≤ √t * (t + 1) := mul_nonneg (Real.sqrt_nonneg t) (by linarith)
    dsimp only [φ]; nlinarith [hsq, hnn]⟩
  have hA3 : IsFlexPenaltyA3 φ := fun M _ ↦ ⟨M ^ 2 + 1, by positivity, fun _ t ht hφ ↦ by
    have hsq := Real.sq_sqrt ht; dsimp only [φ] at hφ; nlinarith [Real.sqrt_nonneg t]⟩
  refine ⟨hA1, hA2, hA3, ?_⟩
  rintro ⟨C, hC, huni⟩
  let t : ℝ := (2 / C) ^ 2; let u : ℕ → ℝ := fun k ↦ if k = 0 then t else 0
  have hmem : MemFlexSpace φ u := by
    rw [memFlexSpace_iff]; refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [φ, u, show k ≠ 0 by simpa using hk]
  have hsum_abs : ∑' k, |u k| = t := by
    simp [show ∀ k, |u k| = if k = 0 then t else 0 from
      fun k ↦ by by_cases hk : k = 0 <;> simp [u, hk, t]]
  have hpen : flexPenalty φ u = 2 / C := by
    simp [flexPenalty_def, show ∀ k, φ k |u k| = if k = 0 then 2 / C else 0 from fun k ↦ by
      by_cases hk : k = 0
      · simp [φ, u, hk, t, Real.sqrt_sq (by positivity : 0 ≤ 2 / C)]
      · simp [φ, u, hk]]
  have hineq := huni u hmem; rw [hsum_abs, hpen] at hineq
  have h4 : C * t = 4 / C := by simp only [t]; field_simp; ring
  have h2pos : 0 < 2 / C := by positivity
  have h4eq : 4 / C = 2 * (2 / C) := by ring
  linarith

/-- **Corollary 2.4(a) (Sublevel boundedness in `ℓ¹`)**: under `(A1)`–`(A3)`, every sublevel set
`{u ∈ ℓ^{φ_k} | φ(u) ≤ M}` is bounded in `ℓ¹`. -/
theorem flexPenalty_sublevel_bounded {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ) {M : ℝ} (hM : 0 < M) :
    ∃ R > 0, ∀ u : ℕ → ℝ, MemFlexSpace φ u → flexPenalty φ u ≤ M → ∑' k, |u k| ≤ R := by
  obtain ⟨C, hC, hbound⟩ := flexPenalty_sublevel_l1_bound h1 h2 h3 hM
  refine ⟨M / C, by positivity, fun u hu hle ↦ ?_⟩
  rw [le_div_iff₀ hC, mul_comm]; exact (hbound u hu hle).2.trans hle

/-- **Corollary 2.4(b) (Sequential coercivity w.r.t. `ℓ¹`)**: under `(A1)`–`(A3)`,
`∑' k, |uⁿ_k| → ∞` implies `φ(uⁿ) → ∞`. -/
theorem tendsto_flexPenalty_atTop_of_tendsto_tsum_abs {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ) {u : ℕ → ℕ → ℝ}
    (hu : ∀ n, MemFlexSpace φ (u n)) (hnorm : Tendsto (fun n ↦ ∑' k, |u n k|) atTop atTop) :
    Tendsto (fun n ↦ flexPenalty φ (u n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨R, _, hR⟩ := flexPenalty_sublevel_bounded h1 h2 h3
    (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hnorm (R + 1)
  refine ⟨N, fun n hn ↦ ?_⟩; by_contra hlt; push Not at hlt
  linarith [hN n hn, hR (u n) (hu n) (hlt.le.trans (le_max_left M 1))]

end InclusionAndCoercivity

/-! ### 6. Sparsity and existence of Tikhonov minimizers (Propositions 2.5, 2.7 & Remark 2.6) -/

section SparsityAndExistence

/-- **Proposition 2.5 (Sparsity of minimizers)**: under `(A1)`–`(A3)`, any Tikhonov minimizer
for `α > 0` has finite support. -/
theorem finite_support_of_isTikhonovMin {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ) {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y}
    {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hmin : IsTikhonovMin φ A y α x) :
    {k : ℕ | x k ≠ 0}.Finite := by
  obtain ⟨c, hc, h2c⟩ := h2
  obtain ⟨L, _, h3L⟩ := h3 (max (flexPenalty φ x) 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hx_bound (k : ℕ) : |x k| ≤ L := h3L k |x k| (abs_nonneg _)
    ((hmin.1.le_tsum k fun j _ ↦ (h1 j).1 _ (abs_nonneg _)).trans (le_max_left _ _))
  have hsingle_bound (i : ℕ) (hxi : x i ≠ 0) :
      c * α / (L + 1) ≤ (|x i| / 2) * ‖A‖ ^ 2 + |(A.adjoint (A x - y)) i| := by
    let u : lp (fun _ : ℕ ↦ ℝ) 2 := x - lp.single 2 i (x i)
    have hu_coord (k : ℕ) : u k = if k = i then 0 else x k := by
      simp only [u, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_apply]
      split_ifs with h <;> simp [h]
    have hu_mem : MemFlexSpace φ u := by
      rw [memFlexSpace_iff]
      refine Summable.of_nonneg_of_le (fun k ↦ (h1 k).1 _ (abs_nonneg _)) (fun k ↦ ?_) hmin.1
      by_cases h : k = i
      · subst h; simp [hu_coord k, (h1 k).2.2.2.1, (h1 k).1 _ (abs_nonneg _)]
      · simp [hu_coord k, h]
    have hpen_diff : flexPenalty φ x - flexPenalty φ u = φ i |x i| := by
      simp only [flexPenalty_def, ← hmin.1.tsum_sub hu_mem]
      have hd (k : ℕ) : φ k |x k| - φ k |u k| = if k = i then φ i |x i| else 0 := by
        by_cases h : k = i
        · subst h; simp [hu_coord k, (h1 k).2.2.2.1]
        · simp [hu_coord k, h]
      simp_rw [hd]; simp
    have hAu : A u - y = (A x - y) - x i • A (lp.single 2 i 1) := by
      have hu_eq : u = x - x i • lp.single 2 i 1 := by
        ext k; simp only [u, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          lp.coeFn_single, Pi.single_apply, smul_eq_mul]; split_ifs <;> ring
      rw [hu_eq, map_sub, map_smul]; abel
    have hnorm_sq : ‖A u - y‖ ^ 2 - ‖A x - y‖ ^ 2 = x i ^ 2 * ‖A (lp.single 2 i 1)‖ ^ 2 -
        2 * x i * inner ℝ (A x - y) (A (lp.single 2 i 1)) := by
      rw [hAu, norm_sub_sq_real]
      simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hle_pen : α * φ i |x i| ≤ (|x i| ^ 2 / 2) * ‖A (lp.single 2 i 1)‖ ^ 2 -
        x i * inner ℝ (A x - y) (A (lp.single 2 i 1)) := by
      have hobj := hmin.2 u hu_mem
      rw [← hpen_diff]; simp only [tikhonovObj_def] at hobj
      rw [sq_abs (x i)]; linarith [hnorm_sq]
    have hA_single : ‖A (lp.single 2 i 1)‖ ≤ ‖A‖ := by
      simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
        using A.le_opNorm (lp.single 2 i (1 : ℝ))
    have hadj : inner ℝ (A x - y) (A (lp.single 2 i 1)) = (A.adjoint (A x - y)) i := by
      rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right]
      simp [RCLike.inner_apply]
    have hpos : 0 < |x i| := abs_pos.2 hxi
    have hA2_i : c * |x i| / (L + 1) ≤ φ i |x i| :=
      (by gcongr; exact hx_bound i : c * |x i| / (L + 1) ≤ c * |x i| / (|x i| + 1)).trans
        (h2c i |x i| hpos)
    have hupper : α * (c * |x i| / (L + 1)) ≤
        |x i| * ((|x i| / 2) * ‖A‖ ^ 2 + |(A.adjoint (A x - y)) i|) := by
      calc α * (c * |x i| / (L + 1)) ≤ α * φ i |x i| := mul_le_mul_of_nonneg_left hA2_i hα.le
        _ ≤ (|x i| ^ 2 / 2) * ‖A (lp.single 2 i 1)‖ ^ 2 -
              x i * inner ℝ (A x - y) (A (lp.single 2 i 1)) := hle_pen
        _ ≤ (|x i| ^ 2 / 2) * ‖A‖ ^ 2 + |x i| * |(A.adjoint (A x - y)) i| := by
            rw [hadj]
            have h1sq : (|x i| ^ 2 / 2) * ‖A (lp.single 2 i 1)‖ ^ 2 ≤
                (|x i| ^ 2 / 2) * ‖A‖ ^ 2 := by gcongr
            have h2ab : -(x i * (A.adjoint (A x - y)) i) ≤
                |x i| * |(A.adjoint (A x - y)) i| := by rw [← abs_mul]; exact neg_le_abs _
            linarith
        _ = |x i| * ((|x i| / 2) * ‖A‖ ^ 2 + |(A.adjoint (A x - y)) i|) := by ring
    rw [show c * α / (L + 1) = (α * (c * |x i| / (L + 1))) / |x i| by field_simp,
      div_le_iff₀ hpos]
    linarith [hupper]
  have hrhs0 : Tendsto (fun i ↦ (|x i| / 2) * ‖A‖ ^ 2 + |(A.adjoint (A x - y)) i|) atTop (𝓝 0) :=
    by simpa only [zero_div, zero_mul, add_zero] using
      (((tendsto_abs_lp2_coord x).div_const 2).mul_const (‖A‖ ^ 2)).add
        (tendsto_abs_lp2_coord (A.adjoint (A x - y)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrhs0.eventually (Iio_mem_nhds (by positivity :
    0 < c * α / (L + 1))))
  refine (Finset.range N).finite_toSet.subset fun i hi ↦ ?_
  by_contra hnot
  have hge : N ≤ i := not_lt.1 (by simpa only [Finset.coe_range, Set.mem_Iio] using hnot)
  linarith [hsingle_bound i hi, hN i hge]

/-- **Remark 2.6 (Sparsity level bound)**: if a Tikhonov minimizer `x` for `α > 0` has finite
support and all its nonzero entries satisfy `m ≤ φ_k(|x_k|)` for some `m > 0`, then the number
of nonzero entries is at most `‖y‖² / (2 * α * m)`. -/
theorem card_support_le_of_isTikhonovMin {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y}
    {y : Y} {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hmin : IsTikhonovMin φ A y α x) (hfin : {k : ℕ | x k ≠ 0}.Finite)
    {m : ℝ} (hm : 0 < m) (hlb : ∀ k, x k ≠ 0 → m ≤ φ k |x k|) :
    α * m * (hfin.toFinset.card : ℝ) ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 ∧
      (hfin.toFinset.card : ℝ) ≤ ‖y‖ ^ 2 / (2 * α * m) := by
  have hobj0 := hmin.2 0 (by simpa only [lp.coeFn_zero] using memFlexSpace_zero h1)
  have hJ0 : tikhonovObj φ A y α 0 = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    simp only [tikhonovObj_def, map_zero, zero_sub, norm_neg, lp.coeFn_zero, flexPenalty_zero h1,
      mul_zero, add_zero]
  rw [hJ0, tikhonovObj_def] at hobj0
  have hpen_le : α * flexPenalty φ x ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    by linarith [show 0 ≤ (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 by positivity]
  have hcard_le : m * (hfin.toFinset.card : ℝ) ≤ flexPenalty φ x :=
    calc m * (hfin.toFinset.card : ℝ) = ∑ _ ∈ hfin.toFinset, m := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ hfin.toFinset, φ k |x k| := Finset.sum_le_sum fun k hk ↦
          hlb k (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hk)
      _ ≤ flexPenalty φ x := hmin.1.sum_le_tsum hfin.toFinset fun k _ ↦ (h1 k).1 _ (abs_nonneg _)
  have hmain : α * m * (hfin.toFinset.card : ℝ) ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    (by ring : α * m * (hfin.toFinset.card : ℝ) = α * (m * (hfin.toFinset.card : ℝ))) ▸
      (mul_le_mul_of_nonneg_left hcard_le hα.le).trans hpen_le
  refine ⟨hmain, by rw [le_div_iff₀ (by positivity)]; linarith⟩

private lemma norm_sq_le_of_tendsto_weak {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {z : ℕ → Y} {z₀ : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (z n)) atTop (𝓝 (toWeakSpace ℝ Y z₀)))
    {L : ℝ} (hL : 0 ≤ L) (hlim : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 L)) :
    (1 / 2 : ℝ) * ‖z₀‖ ^ 2 ≤ L := by
  have hinner : Tendsto (fun n ↦ inner ℝ z₀ (z n)) atTop (𝓝 (‖z₀‖ ^ 2)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using
      hweak (InnerProductSpace.toDual ℝ Y z₀)
  have hnorm_lim : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 √(2 * L)) :=
    ((hlim.const_mul 2).congr fun n ↦ by ring).sqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg (z n))
  have hle : ‖z₀‖ ^ 2 ≤ ‖z₀‖ * √(2 * L) :=
    le_of_tendsto_of_tendsto' hinner (hnorm_lim.const_mul ‖z₀‖) fun n ↦ real_inner_le_norm z₀ (z n)
  rcases (norm_nonneg z₀).eq_or_lt with h0 | hpos
  · rw [← h0]; linarith
  · have hsq' := pow_le_pow_left₀ (norm_nonneg z₀) (show ‖z₀‖ ≤ √(2 * L) by nlinarith) 2
    rw [Real.sq_sqrt (by linarith)] at hsq'; linarith

/-- **Proposition 2.7 (Existence of Tikhonov minimizers)**: under `(A1)`–`(A3)`, if `A : ℓ² →L[ℝ] Y`
is `ℓ¹`-weak*-to-weak sequentially continuous and `α > 0`, then the Tikhonov functional admits a
minimizer `u_α ∈ ℓ² ∩ ℓ^{φ_k}`. -/
theorem exists_isTikhonovMin {φ : ℕ → ℝ → ℝ} (h1 : IsFlexPenaltyA1 φ) (h2 : IsFlexPenaltyA2 φ)
    (h3 : IsFlexPenaltyA3 φ) {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} (hA : IsWeakStarToWeakSeqCont A)
    (y : Y) {α : ℝ} (hα : 0 < α) :
    ∃ u_α : lp (fun _ : ℕ ↦ ℝ) 2, IsTikhonovMin φ A y α u_α := by
  let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {v | MemFlexSpace φ v}
  let J := tikhonovObj φ A y α
  have h0S : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ S := by
    simpa only [S, Set.mem_ofPred_eq, lp.coeFn_zero] using memFlexSpace_zero h1
  have hbdd : BddBelow (J '' S) := ⟨0, by
    rintro _ ⟨v, _, rfl⟩
    exact add_nonneg (by positivity) (mul_nonneg hα.le (flexPenalty_nonneg h1 v))⟩
  let m : ℝ := sInf (J '' S)
  have hmin_seq (n : ℕ) : ∃ v ∈ S, J v < m + 1 / ((n : ℝ) + 1) := by
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image J ⟨0, h0S⟩)
      (lt_add_of_pos_right m (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨v, hv, hw⟩
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ Classical.choose (hmin_seq n)
  have hvS (n : ℕ) : v n ∈ S := (Classical.choose_spec (hmin_seq n)).1
  have hv_bound (n : ℕ) : m ≤ J (v n) ∧ J (v n) < m + 1 / ((n : ℝ) + 1) :=
    ⟨csInf_le hbdd ⟨v n, hvS n, rfl⟩, (Classical.choose_spec (hmin_seq n)).2⟩
  have hJ_lim : Tendsto (fun n ↦ J (v n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hv_bound n).1) (fun n ↦ (hv_bound n).2.le)
  let M₀ : ℝ := max (m + 1) 1
  have hv_Jle (n : ℕ) : J (v n) ≤ M₀ := by
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ((hv_bound n).2.le.trans (by linarith [(hv_bound n).2])).trans (le_max_left _ _)
  obtain ⟨R, _, hR⟩ := flexPenalty_sublevel_bounded h1 h2 h3
    (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right (m + 1) 1)) hα)
  let u₁ : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ ⟨v n, memℓp_one_of_memFlexSpace h1 h2 h3 (hvS n)⟩
  obtain ⟨u_bar₁, sub, hsub_strict, hws, _⟩ := exists_subseq_tendstoWeakStarL1_of_bounded u₁
    fun n ↦ by
      rw [norm_lp_one_eq_tsum (u₁ n)]; refine hR (v n) (hvS n) ?_
      rw [le_div_iff₀ hα, mul_comm]
      have hJv := hv_Jle n; simp only [J, tikhonovObj_def] at hJv
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖A (v n) - y‖ ^ 2 by positivity]
  let u_α : lp (fun _ : ℕ ↦ ℝ) 2 := l1ToL2 u_bar₁
  have hfid (n : ℕ) : (1 / 2 : ℝ) * ‖A (v (sub n)) - y‖ ^ 2 ∈ Icc 0 M₀ := ⟨by positivity, by
    have hJv := hv_Jle (sub n); simp only [J, tikhonovObj_def] at hJv
    linarith [mul_nonneg hα.le (flexPenalty_nonneg h1 (v (sub n)))]⟩
  obtain ⟨L₁, hL₁_mem, sub₂, hsub₂, hfid_lim⟩ := isCompact_Icc.isSeqCompact hfid
  let idx : ℕ → ℕ := fun j ↦ sub (sub₂ j)
  have hpen_lim : Tendsto (fun j ↦ flexPenalty φ (v (idx j))) atTop (𝓝 ((m - L₁) / α)) := by
    have halpha : Tendsto (fun j ↦ α * flexPenalty φ (v (idx j))) atTop (𝓝 (m - L₁)) :=
      ((hJ_lim.comp (hsub_strict.comp hsub₂).tendsto_atTop).sub hfid_lim).congr fun j ↦ by
        simp only [J, tikhonovObj_def, Function.comp_apply, idx]; ring
    simpa only [inv_mul_cancel_left₀ hα.ne', div_eq_inv_mul] using halpha.const_mul α⁻¹
  have hcoord (k : ℕ) : Tendsto (fun j ↦ (v (idx j) : ℕ → ℝ) k) atTop (𝓝 ((u_α : ℕ → ℝ) k)) := by
    have hc := (tendsto_coord_of_tendstoWeakStarL1 hws k).comp hsub₂.tendsto_atTop
    dsimp only [Function.comp_def] at hc; simpa only [u₁, u_α, l1ToL2_apply, idx] using hc
  have hmem_idx : ∀ᶠ j in atTop, MemFlexSpace φ (v (idx j)) :=
    Eventually.of_forall fun j ↦ hvS (idx j)
  have huα_mem : MemFlexSpace φ u_α := (flexPenalty_le_of_tendsto_coord_of_bound h1 hcoord hmem_idx
    ((hpen_lim.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le)).1
  have huα_pen : flexPenalty φ u_α ≤ (m - L₁) / α := le_of_forall_pos_lt_add fun ε hε ↦ by
    have hle := (flexPenalty_le_of_tendsto_coord_of_bound h1 hcoord hmem_idx
      ((hpen_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right ((m - L₁) / α)
        (half_pos hε)))).mono fun _ h ↦ h.le)).2
    linarith
  have hweak_A : Tendsto (fun j ↦ toWeakSpace ℝ Y (A (v (idx j)) - y)) atTop
      (𝓝 (toWeakSpace ℝ Y (A u_α - y))) := by
    have hA_sub := (hA (fun n ↦ u₁ (sub n)) u_bar₁ hws).comp hsub₂.tendsto_atTop
    dsimp only [Function.comp_def] at hA_sub
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hA_sub ⊢
    intro g; have hg := hA_sub g
    have heq (j : ℕ) : l1ToL2 (u₁ (idx j)) = v (idx j) := by ext k; rfl
    simp only [idx, heq] at hg; simpa only [map_sub] using hg.sub_const (g y)
  have hfid_le := norm_sq_le_of_tendsto_weak hweak_A hL₁_mem.1 hfid_lim
  have hJ_le_m : J u_α ≤ m := by
    have h2 : α * flexPenalty φ u_α ≤ m - L₁ := by
      have := mul_le_mul_of_nonneg_left huα_pen hα.le; rwa [mul_div_cancel₀ _ hα.ne'] at this
    simp only [J, tikhonovObj_def]; linarith
  exact ⟨u_α, huα_mem, fun w hw ↦ hJ_le_m.trans (csInf_le hbdd ⟨w, hw, rfl⟩)⟩

end SparsityAndExistence

/-! ### 7. Regularization convergence as `αₙ → 0` (Proposition 2.8) and noisy data -/

section Convergence

/-- **Proposition 2.8 (Noisy-data convergence under uniform subadditivity)**: if `αₙ → 0`,
`0 ≤ δₙ → 0`, `δₙ² / αₙ → 0`, `‖y - yₙ‖ ≤ δₙ`, and `uₙ` minimizes the `(yₙ, αₙ)`-Tikhonov
functional, then a subsequence of `uₙ` converges to a `φ`-minimizing solution `u_bar` of `A u = y`
in the sense `φ(u_{n_j} - u_bar) → 0` and `∑' k, |u_{n_j, k} - u_bar_k| → 0`. -/
theorem exists_subseq_tendsto_noisy_of_uniform_subadditive {φ : ℕ → ℝ → ℝ}
    (h1 : IsFlexPenaltyA1 φ) (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ)
    (hsub : ∃ C > 0, ∀ k : ℕ, ∀ s ≥ 0, ∀ t ≥ 0, φ k (s + t) ≤ C * (φ k s + φ k t))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} (hA : IsWeakStarToWeakSeqCont A) {y : Y}
    (hex : ∃ u_dag : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ u_dag ∧ A u_dag = y)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n) (hα_lim : Tendsto α atTop (𝓝 0))
    {yδ : ℕ → Y} {δ : ℕ → ℝ} (hyδ : ∀ n, ‖y - yδ n‖ ≤ δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hδα_lim : Tendsto (fun n ↦ (δ n) ^ 2 / α n) atTop (𝓝 0))
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} (hu : ∀ n, IsTikhonovMin φ A (yδ n) (α n) (u n)) :
    ∃ (u_bar : lp (fun _ : ℕ ↦ ℝ) 2) (sub : ℕ → ℕ),
      StrictMono sub ∧ MemFlexSpace φ u_bar ∧ A u_bar = y ∧
      (∀ w : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ w → A w = y →
        flexPenalty φ u_bar ≤ flexPenalty φ w) ∧
      Tendsto (fun j ↦ flexPenalty φ (fun k ↦ u (sub j) k - u_bar k)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∑' k, |u (sub j) k - u_bar k|) atTop (𝓝 0) := by
  obtain ⟨u_dag, hu_dag_mem, hAu_dag⟩ := hex
  have hcomp (w : lp (fun _ : ℕ ↦ ℝ) 2) (hw_mem : MemFlexSpace φ w) (hAw : A w = y) (n : ℕ) :
      (1 / 2 : ℝ) * ‖A (u n) - yδ n‖ ^ 2 + α n * flexPenalty φ (u n) ≤
        (1 / 2 : ℝ) * (δ n) ^ 2 + α n * flexPenalty φ w := by
    have hobj := (hu n).2 w hw_mem; simp only [tikhonovObj_def, hAw] at hobj
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hyδ n) 2]
  have hpen_le (w : lp (fun _ : ℕ ↦ ℝ) 2) (hw_mem : MemFlexSpace φ w) (hAw : A w = y) (n : ℕ) :
      flexPenalty φ (u n) ≤ (1 / 2 : ℝ) * ((δ n) ^ 2 / α n) + flexPenalty φ w := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A (u n) - yδ n‖ ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right
      (by linarith [hcomp w hw_mem hAw n] :
        α n * flexPenalty φ (u n) ≤ (1 / 2 : ℝ) * (δ n) ^ 2 + α n * flexPenalty φ w)
      (hα_pos n).le
    rwa [mul_div_cancel_left₀ _ (hα_pos n).ne', add_div, mul_div_assoc,
      mul_div_cancel_left₀ _ (hα_pos n).ne'] at hdiv
  have hres_lim : Tendsto (fun n ↦ A (u n)) atTop (𝓝 y) := by
    have hsq_lim : Tendsto (fun n ↦ ‖A (u n) - yδ n‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_pow (two_ne_zero), mul_zero, zero_mul, add_zero] using
          (hδ_lim.pow 2).add ((hα_lim.const_mul 2).mul_const (flexPenalty φ u_dag)))
        (fun _ ↦ sq_nonneg _) fun n ↦ by
          have hnn : 0 ≤ α n * flexPenalty φ (u n) :=
            mul_nonneg (hα_pos n).le (flexPenalty_nonneg h1 _)
          linarith [hcomp u_dag hu_dag_mem hAu_dag n]
    have hnorm_yδ : Tendsto (fun n ↦ ‖A (u n) - yδ n‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (hsq_lim.sqrt).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [add_zero] using hnorm_yδ.add hδ_lim)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    calc ‖A (u n) - y‖ = ‖(A (u n) - yδ n) - (y - yδ n)‖ := by congr 1; abel
      _ ≤ ‖A (u n) - yδ n‖ + ‖y - yδ n‖ := norm_sub_le _ _
      _ ≤ ‖A (u n) - yδ n‖ + δ n := by gcongr; exact hyδ n
  have hpen_bdd : ∃ M > 0, ∀ n, flexPenalty φ (u n) ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδα_lim 1 zero_lt_one
    let M₁ : ℝ := 1 / 2 + flexPenalty φ u_dag
    let M₂ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      (fun n ↦ flexPenalty φ (u n))
    refine ⟨max (max M₁ M₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun j ↦ flexPenalty φ (u j)) (Finset.mem_range.2 hn)).trans
        ((le_max_right M₁ M₂).trans (le_max_left _ _))
    · have hlt : (δ n) ^ 2 / α n < 1 := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _)
          (hα_pos n).le)] using hN n (Nat.le_of_succ_le (not_lt.1 hn))
      have hM₁ : flexPenalty φ (u n) ≤ M₁ := by
        dsimp only [M₁]; linarith [hpen_le u_dag hu_dag_mem hAu_dag n]
      exact hM₁.trans ((le_max_left M₁ M₂).trans (le_max_left _ _))
  obtain ⟨M, hM, hpen_M⟩ := hpen_bdd
  obtain ⟨R, _, hR⟩ := flexPenalty_sublevel_bounded h1 h2 h3 hM
  let u₁ : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ ⟨u n, memℓp_one_of_memFlexSpace h1 h2 h3 (hu n).1⟩
  obtain ⟨u_bar₁, sub, hsub_strict, hws, _⟩ := exists_subseq_tendstoWeakStarL1_of_bounded u₁
    fun n ↦ by rw [norm_lp_one_eq_tsum (u₁ n)]; exact hR (u n) (hu n).1 (hpen_M n)
  let u_bar : lp (fun _ : ℕ ↦ ℝ) 2 := l1ToL2 u_bar₁
  have hAu_bar : A u_bar = y := by
    have hw1 : Tendsto (fun j ↦ toWeakSpace ℝ Y (A (u (sub j)))) atTop
        (𝓝 (toWeakSpace ℝ Y (A u_bar))) := by
      have heq (j : ℕ) : l1ToL2 (u₁ (sub j)) = u (sub j) := by ext k; rfl
      simpa only [heq, u_bar] using hA (fun j ↦ u₁ (sub j)) u_bar₁ hws
    exact (toWeakSpace ℝ Y).injective (tendsto_nhds_unique hw1
      ((toWeakSpaceCLM ℝ Y).continuous.tendsto y |>.comp (hres_lim.comp hsub_strict.tendsto_atTop)))
  have hcoord (k : ℕ) : Tendsto (fun j ↦ (u (sub j) : ℕ → ℝ) k) atTop (𝓝 ((u_bar : ℕ → ℝ) k)) := by
    simpa only [u₁, u_bar, l1ToL2_apply] using tendsto_coord_of_tendstoWeakStarL1 hws k
  have hu_bar_min (w : lp (fun _ : ℕ ↦ ℝ) 2) (hw_mem : MemFlexSpace φ w) (hAw : A w = y) :
      MemFlexSpace φ u_bar ∧ flexPenalty φ u_bar ≤ flexPenalty φ w := by
    have hεb (ε : ℝ) (hε : 0 < ε) :
        MemFlexSpace φ u_bar ∧ flexPenalty φ u_bar ≤ flexPenalty φ w + ε :=
      flexPenalty_le_of_tendsto_coord_of_bound h1 hcoord
        (Eventually.of_forall fun j ↦ (hu (sub j)).1)
        (by filter_upwards [(hδα_lim.comp hsub_strict.tendsto_atTop).eventually
              (Iio_mem_nhds (by linarith : (0 : ℝ) < 2 * ε))] with j hj
            dsimp only [Function.comp_apply] at hj; linarith [hpen_le w hw_mem hAw (sub j)])
    exact ⟨(hεb 1 zero_lt_one).1,
      le_of_forall_pos_lt_add fun ε hε ↦ by linarith [(hεb (ε / 2) (half_pos hε)).2]⟩
  have hu_bar_mem : MemFlexSpace φ u_bar := (hu_bar_min u_dag hu_dag_mem hAu_dag).1
  have hpen_conv : Tendsto (fun j ↦ flexPenalty φ (u (sub j))) atTop (𝓝 (flexPenalty φ u_bar)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hu_bar_mem.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
    have hK_low : flexPenalty φ u_bar - ε / 2 < ∑ k ∈ Finset.range K, φ k |u_bar k| := by
      rw [flexPenalty_def]; linarith [(abs_lt.1 (hK K le_rfl)).1]
    have hlow_ev : ∀ᶠ j in atTop, flexPenalty φ u_bar - ε < flexPenalty φ (u (sub j)) := by
      filter_upwards [(tendsto_finset_flexPenalty h1 hcoord (Finset.range K)).eventually
        (Ioi_mem_nhds hK_low)] with j hj
      have hsum_le := (hu (sub j)).1.sum_le_tsum (Finset.range K)
        fun k _ ↦ (h1 k).1 _ (abs_nonneg _)
      simp only [flexPenalty_def] at hj ⊢; linarith [hj, hsum_le]
    have hup_ev : ∀ᶠ j in atTop, flexPenalty φ (u (sub j)) < flexPenalty φ u_bar + ε := by
      filter_upwards [(hδα_lim.comp hsub_strict.tendsto_atTop).eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < 2 * ε))] with j hj
      dsimp only [Function.comp_apply] at hj; linarith [hpen_le u_bar hu_bar_mem hAu_bar (sub j)]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlow_ev.and hup_ev)
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN j hj).1], by linarith [(hN j hj).2]⟩
  have hkk := kadec_klee_of_uniform_subadditive h1 hsub (fun j ↦ (hu (sub j)).1)
    hu_bar_mem hcoord hpen_conv
  have hl1_conv : Tendsto (fun j ↦ ∑' k, |u (sub j) k - u_bar k|) atTop (𝓝 0) := by
    obtain ⟨C₁, hC₁, hsub_l1⟩ := flexPenalty_sublevel_l1_bound h1 h2 h3 zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hkk.2.const_mul (1 / C₁))
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hkk.2.eventually (Iio_mem_nhds zero_lt_one)] with j hj
    have hbound := (hsub_l1 (fun k ↦ u (sub j) k - u_bar k) (hkk.1 j) hj.le).2
    calc ∑' k, |u (sub j) k - u_bar k|
        = (1 / C₁) * (C₁ * ∑' k, |u (sub j) k - u_bar k|) := by field_simp
      _ ≤ (1 / C₁) * flexPenalty φ (fun k ↦ u (sub j) k - u_bar k) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
  exact ⟨u_bar, sub, hsub_strict, hu_bar_mem, hAu_bar,
    fun w hw hAw ↦ (hu_bar_min w hw hAw).2, hkk.2, hl1_conv⟩

/-- **Proposition 2.8 (Noisy-data convergence for concave flexible penalties)**: specialization of
`exists_subseq_tendsto_noisy_of_uniform_subadditive` under `∀ k, ConcaveOn ℝ (Ici 0) (φ k)`. -/
theorem exists_subseq_tendsto_noisy {φ : ℕ → ℝ → ℝ}
    (h1 : IsFlexPenaltyA1 φ) (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ)
    (hconc : ∀ k : ℕ, ConcaveOn ℝ (Ici 0) (φ k))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} (hA : IsWeakStarToWeakSeqCont A) {y : Y}
    (hex : ∃ u_dag : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ u_dag ∧ A u_dag = y)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n) (hα_lim : Tendsto α atTop (𝓝 0))
    {yδ : ℕ → Y} {δ : ℕ → ℝ} (hyδ : ∀ n, ‖y - yδ n‖ ≤ δ n) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hδα_lim : Tendsto (fun n ↦ (δ n) ^ 2 / α n) atTop (𝓝 0))
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} (hu : ∀ n, IsTikhonovMin φ A (yδ n) (α n) (u n)) :
    ∃ (u_bar : lp (fun _ : ℕ ↦ ℝ) 2) (sub : ℕ → ℕ), StrictMono sub ∧ MemFlexSpace φ u_bar ∧
      A u_bar = y ∧ (∀ w : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ w → A w = y →
        flexPenalty φ u_bar ≤ flexPenalty φ w) ∧
      Tendsto (fun j ↦ flexPenalty φ (fun k ↦ u (sub j) k - u_bar k)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∑' k, |u (sub j) k - u_bar k|) atTop (𝓝 0) :=
  exists_subseq_tendsto_noisy_of_uniform_subadditive h1 h2 h3
    (concaveOn_uniform_subadditive h1 hconc) hA hex hα_pos hα_lim hyδ hδ_lim hδα_lim hu

/-- **Proposition 2.8 (Exact-data convergence under uniform subadditivity)**. -/
theorem exists_subseq_tendsto_of_uniform_subadditive {φ : ℕ → ℝ → ℝ}
    (h1 : IsFlexPenaltyA1 φ) (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ)
    (hsub : ∃ C > 0, ∀ k : ℕ, ∀ s ≥ 0, ∀ t ≥ 0, φ k (s + t) ≤ C * (φ k s + φ k t))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} (hA : IsWeakStarToWeakSeqCont A) {y : Y}
    (hex : ∃ u_dag : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ u_dag ∧ A u_dag = y)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n) (hα_lim : Tendsto α atTop (𝓝 0))
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} (hu : ∀ n, IsTikhonovMin φ A y (α n) (u n)) :
    ∃ (u_bar : lp (fun _ : ℕ ↦ ℝ) 2) (sub : ℕ → ℕ), StrictMono sub ∧ MemFlexSpace φ u_bar ∧
      A u_bar = y ∧ (∀ w : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ w → A w = y →
        flexPenalty φ u_bar ≤ flexPenalty φ w) ∧
      Tendsto (fun j ↦ flexPenalty φ (fun k ↦ u (sub j) k - u_bar k)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∑' k, |u (sub j) k - u_bar k|) atTop (𝓝 0) :=
  exists_subseq_tendsto_noisy_of_uniform_subadditive h1 h2 h3 hsub hA hex hα_pos hα_lim
    (yδ := fun _ ↦ y) (δ := fun _ ↦ 0) (fun _ ↦ by simp) tendsto_const_nhds (by simp) hu

/-- **Proposition 2.8 (Exact-data convergence for concave flexible penalties)**: if `αₙ → 0` and
`uₙ` minimizes the `(y, αₙ)`-Tikhonov functional for a solvable equation `A u = y`, then a
subsequence of `uₙ` converges to a `φ`-minimizing solution `u_bar` in `φ` and `ℓ¹`. -/
theorem exists_subseq_tendsto {φ : ℕ → ℝ → ℝ}
    (h1 : IsFlexPenaltyA1 φ) (h2 : IsFlexPenaltyA2 φ) (h3 : IsFlexPenaltyA3 φ)
    (hconc : ∀ k : ℕ, ConcaveOn ℝ (Ici 0) (φ k))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} (hA : IsWeakStarToWeakSeqCont A) {y : Y}
    (hex : ∃ u_dag : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ u_dag ∧ A u_dag = y)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n) (hα_lim : Tendsto α atTop (𝓝 0))
    {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} (hu : ∀ n, IsTikhonovMin φ A y (α n) (u n)) :
    ∃ (u_bar : lp (fun _ : ℕ ↦ ℝ) 2) (sub : ℕ → ℕ), StrictMono sub ∧ MemFlexSpace φ u_bar ∧
      A u_bar = y ∧ (∀ w : lp (fun _ : ℕ ↦ ℝ) 2, MemFlexSpace φ w → A w = y →
        flexPenalty φ u_bar ≤ flexPenalty φ w) ∧
      Tendsto (fun j ↦ flexPenalty φ (fun k ↦ u (sub j) k - u_bar k)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∑' k, |u (sub j) k - u_bar k|) atTop (𝓝 0) :=
  exists_subseq_tendsto_noisy h1 h2 h3 hconc hA hex hα_pos hα_lim (yδ := fun _ ↦ y) (δ := fun _ ↦ 0)
    (fun _ ↦ by simp) tendsto_const_nhds (by simp) hu

/-- Intended-domain consistency witness on the infinite-dimensional Hilbert space `ℓ²`: for
variable exponents `p_k = 1 / 2 + 1 / (k + 4)` and `A = id : ℓ² →L[ℝ] ℓ²`, Tikhonov minimizers
exist, have finite support, and converge along a subsequence as `αₙ = 1 / (n + 1) → 0`. -/
theorem rpow_hilbert_regularization_witness (y₀ : lp (fun _ : ℕ ↦ ℝ) 2)
    (hy₀ : MemFlexSpace (rpowPenalty fun k ↦ (1 / 2 : ℝ) + 1 / ((k : ℝ) + 4)) y₀) :
    let φ := rpowPenalty fun k ↦ (1 / 2 : ℝ) + 1 / ((k : ℝ) + 4)
    let A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    ∃ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ n, IsTikhonovMin φ A y₀ (α n) (u n) ∧ {k : ℕ | u n k ≠ 0}.Finite) ∧
      ∃ (u_bar : lp (fun _ : ℕ ↦ ℝ) 2) (sub : ℕ → ℕ), StrictMono sub ∧ A u_bar = y₀ ∧
        Tendsto (fun j ↦ flexPenalty φ (fun k ↦ u (sub j) k - u_bar k)) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ ∑' k, |u (sub j) k - u_bar k|) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) + 1 / ((k : ℝ) + 4)
  have hp : ∀ k, p k ∈ Ioc 0 1 := fun k ↦ ⟨by positivity, by
    have hdiv : (1 : ℝ) / ((k : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [p]; linarith⟩
  have hinf : ∀ k, (1 / 2 : ℝ) ≤ p k := fun k ↦ by
    dsimp only [p]; linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 4) by positivity]
  let A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  have h1 := isFlexPenaltyA1_rpowPenalty hp; have h2 := isFlexPenaltyA2_rpowPenalty hp
  have h3 := isFlexPenaltyA3_rpowPenalty (by norm_num) hinf
  have hA := isWeakStarToWeakSeqCont_of_continuousLinearMap A
  let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα_pos (n : ℕ) : 0 < α n := by dsimp only [α]; positivity
  have hex_u (n : ℕ) : ∃ w, IsTikhonovMin (rpowPenalty p) A y₀ (α n) w :=
    exists_isTikhonovMin h1 h2 h3 hA y₀ (hα_pos n)
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ Classical.choose (hex_u n)
  have hu (n : ℕ) : IsTikhonovMin (rpowPenalty p) A y₀ (α n) (u n) :=
    Classical.choose_spec (hex_u n)
  obtain ⟨u_bar, sub, hsub, _, hAu_bar, _, hpen, hl1⟩ := exists_subseq_tendsto h1 h2 h3
    (concaveOn_rpowPenalty hp) hA ⟨y₀, hy₀, rfl⟩ hα_pos tendsto_one_div_add_atTop_nhds_zero_nat hu
  exact ⟨u, fun n ↦ ⟨hu n, finite_support_of_isTikhonovMin h1 h2 h3 (hα_pos n) (hu n)⟩,
    u_bar, sub, hsub, hAu_bar, hpen, hl1⟩

end Convergence

end Papers.arxiv_2111_06281
