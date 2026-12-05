module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11813.Definitions
public import Papers.arxiv_2112_11813.EquidistributionAndSmallScales
public import Papers.arxiv_2112_11813.ProbabilisticPPC

/-!
# Strict $\beta$-Threshold Separation for Weak Poissonian Pair Correlations

This module formalizes Section 7 of Hauke and Zafeiropoulos, *Weak Poissonian Correlations*
(`arXiv:2112.11813`), proving that the hierarchy of weak Poissonian pair correlations is strictly
nested for every $0 < \beta < 1$: given any $0 < \beta < 1$, we construct a sequence
$x : \mathbb{N} \to [0, 1]$ built from an injective PPC sequence $y$ along block lengths
$A_M = M \lfloor M^{1 / \beta - 1} \rfloor$, establish the equal-multiplicity count of each value
$y_k$ ($1 \le k \le M$) in $\{x_1, \dots, x_{A_M}\}$, and prove that $x$ has $\alpha$-PPC for all
$0 \le \alpha < \beta$ while failing $\alpha$-PPC for all $\beta \le \alpha \le 1$.

## Main declarations

- `Papers.arxiv_2112_11813.thresholdBlock`, `thresholdBlock_def`, `thresholdBlock_zero`,
  `thresholdBlock_one`, `le_thresholdBlock`, `strictMono_thresholdBlock`,
  `tendsto_thresholdBlock_rpow_div`, `tendsto_thresholdBlock_succ_div`: block lengths
  $A_M = M \lfloor M^{1 / \beta - 1} \rfloor$ and their power and ratio asymptotics.
- `Papers.arxiv_2112_11813.thresholdM`, `thresholdM_def`, `thresholdM_spec`,
  `thresholdM_eq_of_mem_Ioc`: unique block index $M_N$ with $A_{M_N} < N \le A_{M_N + 1}$.
- `Papers.arxiv_2112_11813.thresholdIndex`, `thresholdIndex_def`, `thresholdSeq`,
  `thresholdSeq_def`, `thresholdSeq_apply`, `thresholdSeq_mem_Icc`: block-expansion index map
  and threshold sequence $x_N = y_{\mathrm{thresholdIndex}(\beta, N)}$.
- `Papers.arxiv_2112_11813.card_filter_thresholdSeq_eq`: equal-multiplicity count showing every
  $y_k$ ($1 \le k \le M$) occurs exactly $\lfloor M^{1 / \beta - 1} \rfloor$ times among
  $x_1, \dots, x_{A_M}$.
- `Papers.arxiv_2112_11813.tendsto_pairCorr_thresholdSeq_beta`: convergence of
  $R_2(\beta; s, A_M)$ to $2s + 1$.
- `Papers.arxiv_2112_11813.not_hasBetaPPC_thresholdSeq_of_ge`: failure of $\alpha$-PPC for all
  $\beta \le \alpha \le 1$.
- `Papers.arxiv_2112_11813.hasBetaPPC_thresholdSeq_of_lt`: validity of $\alpha$-PPC for all
  $0 \le \alpha < \beta$.
- `Papers.arxiv_2112_11813.exists_seq_beta_threshold`: existence of a $[0, 1]$-valued sequence
  with sharp threshold at any $0 < \beta < 1$.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`), under standard
Lean axioms:

- Section 1.1 (Theorem 5) and Section 7 (block expansion and Lemma 12):
  `thresholdBlock`, `thresholdM`, `thresholdIndex`, `thresholdSeq`,
  `card_filter_thresholdSeq_eq`, `tendsto_pairCorr_thresholdSeq_beta`,
  `not_hasBetaPPC_thresholdSeq_of_ge`, `hasBetaPPC_thresholdSeq_of_lt`,
  `exists_seq_beta_threshold`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2112_11813

/-! ### 1. Threshold Block Sequence $A_M = M \lfloor M^{1 / \beta - 1} \rfloor$ and Asymptotics -/

/-- Block lengths $A_M = M \lfloor M^{1 / \beta - 1} \rfloor$ governing the threshold sequence. -/
noncomputable def thresholdBlock (β : ℝ) (M : ℕ) : ℕ :=
  M * ⌊(M : ℝ) ^ (1 / β - 1)⌋₊

/-- Definitional equality for `Papers.arxiv_2112_11813.thresholdBlock`. -/
theorem thresholdBlock_def (β : ℝ) :
    thresholdBlock β = fun M : ℕ ↦ M * ⌊(M : ℝ) ^ (1 / β - 1)⌋₊ := by
  rfl

@[simp, grind =]
theorem thresholdBlock_zero (β : ℝ) : thresholdBlock β 0 = 0 := by
  simp [thresholdBlock_def]

@[simp, grind =]
theorem thresholdBlock_one (β : ℝ) : thresholdBlock β 1 = 1 := by
  simp [thresholdBlock_def]

private lemma one_le_floor_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ ⌊(M : ℝ) ^ (1 / β - 1)⌋₊ := by
  have hγ : 0 ≤ 1 / β - 1 := sub_nonneg.mpr ((one_le_div hβ0).mpr hβ1.le)
  have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / β - 1) :=
    Real.one_le_rpow (by exact_mod_cast hM) hγ
  exact Nat.le_floor (by simpa using h1)

private lemma mono_floor_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Monotone (fun M : ℕ ↦ ⌊(M : ℝ) ^ (1 / β - 1)⌋₊) := by
  intro m n hmn
  have hγ : 0 ≤ 1 / β - 1 := sub_nonneg.mpr ((one_le_div hβ0).mpr hβ1.le)
  exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) hγ)

/-- For $0 < \beta < 1$, every integer $M$ satisfies $M \le A_M$. -/
theorem le_thresholdBlock {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (M : ℕ) :
    M ≤ thresholdBlock β M := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · rw [thresholdBlock_def]
    exact Nat.le_mul_of_pos_right M (one_le_floor_rpow hβ0 hβ1 (Nat.pos_of_ne_zero hM0))

/-- For $0 < \beta < 1$, the block sequence $M \mapsto A_M$ is strictly increasing. -/
theorem strictMono_thresholdBlock {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMono (thresholdBlock β) := by
  refine strictMono_nat_of_lt_succ fun M ↦ ?_
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hc1 : 1 ≤ ⌊(M : ℝ) ^ (1 / β - 1)⌋₊ := one_le_floor_rpow hβ0 hβ1 hM1
    have hcle : ⌊(M : ℝ) ^ (1 / β - 1)⌋₊ ≤ ⌊((M + 1 : ℕ) : ℝ) ^ (1 / β - 1)⌋₊ :=
      mono_floor_rpow hβ0 hβ1 (Nat.le_succ M)
    rw [thresholdBlock_def]
    nlinarith

private lemma tendsto_floor_rpow_div {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Filter.Tendsto (fun M : ℕ ↦ (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) / (M : ℝ) ^ (1 / β - 1))
      Filter.atTop (nhds 1) := by
  have hγ : 0 < 1 / β - 1 := sub_pos.mpr ((one_lt_div hβ0).mpr hβ1)
  have hrpow : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / β - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ (1 / β - 1))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hrpow
  have hlo : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) - ((M : ℝ) ^ (1 / β - 1))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hpos : 0 < (M : ℝ) ^ (1 / β - 1) := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
    have hsub : (M : ℝ) ^ (1 / β - 1) - 1 < (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    rw [show (1 : ℝ) - ((M : ℝ) ^ (1 / β - 1))⁻¹ =
        ((M : ℝ) ^ (1 / β - 1) - 1) / (M : ℝ) ^ (1 / β - 1) by field_simp [hpos.ne']]
    exact div_le_div_of_nonneg_right hsub.le hpos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hpos : 0 < (M : ℝ) ^ (1 / β - 1) := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
    exact (div_le_one hpos).mpr (Nat.floor_le hpos.le)

private lemma tendsto_thresholdBlock_div_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Filter.Tendsto (fun M : ℕ ↦ (thresholdBlock β M : ℝ) / (M : ℝ) ^ (1 / β))
      Filter.atTop (nhds 1) := by
  refine (tendsto_floor_rpow_div hβ0 hβ1).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpow : (M : ℝ) * (M : ℝ) ^ (1 / β - 1) = (M : ℝ) ^ (1 / β) := by
    calc (M : ℝ) * (M : ℝ) ^ (1 / β - 1)
        = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (1 / β - 1) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ (1 + (1 / β - 1)) := (Real.rpow_add hM_pos _ _).symm
      _ = (M : ℝ) ^ (1 / β) := by rw [add_sub_cancel]
  rw [thresholdBlock_def, Nat.cast_mul, ← hpow, mul_div_mul_left _ _ hM_pos.ne']

/-- Power asymptotic for the threshold blocks: for $0 < \beta < 1$ and any $\alpha \in \mathbb{R}$,
$A_M^\alpha / M^{\alpha / \beta} \to 1$ as $M \to \infty$. -/
theorem tendsto_thresholdBlock_rpow_div {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ (thresholdBlock β M : ℝ) ^ α / (M : ℝ) ^ (α / β))
      Filter.atTop (nhds 1) := by
  have h := (tendsto_thresholdBlock_div_rpow hβ0 hβ1).rpow_const (p := α) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn,
    show 1 / β * α = α / β by ring]

/-- Consecutive block ratio asymptotic: for $0 < \beta < 1$, $A_{M + 1} / A_M \to 1$ as
$M \to \infty$. -/
theorem tendsto_thresholdBlock_succ_div {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Filter.Tendsto (fun M : ℕ ↦ (thresholdBlock β (M + 1) : ℝ) / (thresholdBlock β M : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 := (tendsto_thresholdBlock_div_rpow hβ0 hβ1).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (1 / β))
      Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) + 1 / (M : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    have hbase' : Filter.Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (M : ℝ))
        Filter.atTop (nhds 1) := by
      refine hbase.congr' ((Filter.eventually_ge_atTop 1).mono fun M hM ↦ ?_)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      push_cast; field_simp [hM_pos.ne']
    simpa [Real.one_rpow] using hbase'.rpow_const (p := 1 / β) (Or.inl one_ne_zero)
  have h3 := (tendsto_thresholdBlock_div_rpow hβ0 hβ1).inv₀ one_ne_zero
  have hprod : Filter.Tendsto
      (fun M : ℕ ↦ ((thresholdBlock β (M + 1) : ℝ) / ((M + 1 : ℕ) : ℝ) ^ (1 / β)) *
        (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (1 / β) *
        ((thresholdBlock β M : ℝ) / (M : ℝ) ^ (1 / β))⁻¹) Filter.atTop (nhds 1) := by
    simpa using (h1.mul h2).mul h3
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hAM_pos : (0 : ℝ) < (thresholdBlock β M : ℝ) := by
    exact_mod_cast (hM.trans (le_thresholdBlock hβ0 hβ1 M))
  rw [Real.div_rpow hM1_pos.le hM_pos.le]
  have hr1 : ((M + 1 : ℕ) : ℝ) ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos hM1_pos _).ne'
  have hr2 : (M : ℝ) ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  field_simp [hAM_pos.ne', hr1, hr2]

/-! ### 2. Block Expansion, Index Map, and Equal-Multiplicity Lemma -/

/-- Unique block index $M_N$ such that $A_{M_N} < N \le A_{M_N + 1}$ for $N \ge 2$. -/
noncomputable def thresholdM (β : ℝ) (N : ℕ) : ℕ :=
  if h : ∃ k : ℕ, k ≤ N ∧ N ≤ thresholdBlock β k then Nat.find h - 1 else 0

/-- Definitional equality for `Papers.arxiv_2112_11813.thresholdM`. -/
theorem thresholdM_def (β : ℝ) (N : ℕ) :
    thresholdM β N =
      if h : ∃ k : ℕ, k ≤ N ∧ N ≤ thresholdBlock β k then Nat.find h - 1 else 0 := by
  rfl

/-- Characterization of `thresholdM`: for $0 < \beta < 1$ and $N \ge 2$,
$M = \mathrm{thresholdM}(\beta, N)$ satisfies $1 \le M$ and $A_M < N \le A_{M + 1}$. -/
theorem thresholdM_spec {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ thresholdM β N ∧
      thresholdBlock β (thresholdM β N) < N ∧
      N ≤ thresholdBlock β (thresholdM β N + 1) := by
  have hex : ∃ k : ℕ, k ≤ N ∧ N ≤ thresholdBlock β k :=
    ⟨N, le_rfl, le_thresholdBlock hβ0 hβ1 N⟩
  have hM_eq : thresholdM β N = Nat.find hex - 1 := by
    rw [thresholdM_def]
    simp only [hex, ↓reduceDIte]
  set K := Nat.find hex
  have hK_spec : K ≤ N ∧ N ≤ thresholdBlock β K := Nat.find_spec hex
  have hK2 : 2 ≤ K := by
    by_contra hlt
    have hcases : K = 0 ∨ K = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, thresholdBlock_zero] at hK_spec; omega
    · rw [h1, thresholdBlock_one] at hK_spec; omega
  have hK_pred : ¬ (K - 1 ≤ N ∧ N ≤ thresholdBlock β (K - 1)) := Nat.find_min hex (by omega)
  have hlt_prev : thresholdBlock β (K - 1) < N := by omega
  rw [hM_eq]
  refine ⟨by omega, hlt_prev, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
  exact hK_spec.2

/-- Uniqueness of `thresholdM`: if $A_M < N \le A_{M + 1}$, then
$\mathrm{thresholdM}(\beta, N) = M$. -/
theorem thresholdM_eq_of_mem_Ioc {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {M N : ℕ}
    (hlo : thresholdBlock β M < N) (hhi : N ≤ thresholdBlock β (M + 1)) :
    thresholdM β N = M := by
  have hM_lt : M < N := lt_of_le_of_lt (le_thresholdBlock hβ0 hβ1 M) hlo
  have hex : ∃ k : ℕ, k ≤ N ∧ N ≤ thresholdBlock β k := ⟨M + 1, by omega, hhi⟩
  rw [thresholdM_def]
  simp only [hex, ↓reduceDIte]
  have hfind : Nat.find hex = M + 1 := by
    refine le_antisymm (Nat.find_min' hex ⟨by omega, hhi⟩) ?_
    by_contra hlt
    have hle : Nat.find hex ≤ M := by omega
    have h1 := (strictMono_thresholdBlock hβ0 hβ1).monotone hle
    have h2 := (Nat.find_spec hex).2
    omega
  rw [hfind]
  omega

/-- Index map $N \mapsto r_N$ (or $M_N + 1$ in the initial block segment) from the expansion of $N$
relative to the block sequence $(A_M)$. -/
noncomputable def thresholdIndex (β : ℝ) (N : ℕ) : ℕ :=
  if N ≤ 1 then 1
  else
    let M := thresholdM β N
    let c := ⌊(M : ℝ) ^ (1 / β - 1)⌋₊
    if N ≤ thresholdBlock β M + c then M + 1
    else (N - thresholdBlock β M - c - 1) % (M + 1) + 1

/-- Definitional equality for `Papers.arxiv_2112_11813.thresholdIndex`. -/
theorem thresholdIndex_def (β : ℝ) (N : ℕ) :
    thresholdIndex β N =
      if N ≤ 1 then 1
      else
        let M := thresholdM β N
        let c := ⌊(M : ℝ) ^ (1 / β - 1)⌋₊
        if N ≤ thresholdBlock β M + c then M + 1
        else (N - thresholdBlock β M - c - 1) % (M + 1) + 1 := by
  rfl

/-- Threshold sequence $x_N = y_{\mathrm{thresholdIndex}(\beta, N)}$ built from a base sequence
$y$. -/
noncomputable def thresholdSeq (y : ℕ → ℝ) (β : ℝ) (N : ℕ) : ℝ :=
  y (thresholdIndex β N)

/-- Definitional equality for `Papers.arxiv_2112_11813.thresholdSeq`. -/
theorem thresholdSeq_def (y : ℕ → ℝ) (β : ℝ) :
    thresholdSeq y β = fun N ↦ y (thresholdIndex β N) := by
  rfl

@[simp, grind =]
theorem thresholdSeq_apply (y : ℕ → ℝ) (β : ℝ) (N : ℕ) :
    thresholdSeq y β N = y (thresholdIndex β N) := by
  rfl

/-- If $y$ takes values in $[0, 1]$, then so does `thresholdSeq y β`. -/
theorem thresholdSeq_mem_Icc {y : ℕ → ℝ} (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (N : ℕ) :
    thresholdSeq y β N ∈ Set.Icc (0 : ℝ) 1 := hy _

private lemma card_filter_thresholdIndex_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ k : ℕ,
      ((Finset.Icc 1 (thresholdBlock β M)).filter fun n ↦ thresholdIndex β n = k).card =
        if 1 ≤ k ∧ k ≤ M then ⌊(M : ℝ) ^ (1 / β - 1)⌋₊ else 0 := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro k
    have h1 : thresholdBlock β 1 = 1 := thresholdBlock_one β
    have hc1 : ⌊((1 : ℕ) : ℝ) ^ (1 / β - 1)⌋₊ = 1 := by simp
    have hidx : thresholdIndex β 1 = 1 := by simp [thresholdIndex_def]
    rw [h1, hc1]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.filter_singleton, hidx]
    by_cases hk : k = 1
    · subst hk; simp
    · have hnot : ¬ (1 ≤ k ∧ k ≤ 1) := by omega
      simp [hnot, Ne.symm hk]
  | succ M hM ih =>
    intro k
    set A := thresholdBlock β M
    set A' := thresholdBlock β (M + 1)
    set c := ⌊(M : ℝ) ^ (1 / β - 1)⌋₊
    set c' := ⌊((M + 1 : ℕ) : ℝ) ^ (1 / β - 1)⌋₊
    have hc1 : 1 ≤ c := one_le_floor_rpow hβ0 hβ1 hM
    have hcc' : c ≤ c' := mono_floor_rpow hβ0 hβ1 (Nat.le_succ M)
    have hA_eq : A = M * c := rfl
    have hA'_eq : A' = (M + 1) * c' := rfl
    have hA_ge : 1 ≤ A := hM.trans (le_thresholdBlock hβ0 hβ1 M)
    have hAc_eq : A + c = (M + 1) * c := by rw [hA_eq]; ring
    have hAc_le : A + c ≤ A' := by
      rw [hAc_eq, hA'_eq]; exact Nat.mul_le_mul_left (M + 1) hcc'
    let I₁ := Finset.Icc 1 A
    let I₂ := Finset.Icc (A + 1) (A + c)
    let I₃ := Finset.Icc (A + c + 1) A'
    have hpart : Finset.Icc 1 A' = I₁ ∪ I₂ ∪ I₃ := by
      ext n
      simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj12 : Disjoint I₁ I₂ := by
      refine Finset.disjoint_left.mpr fun n h1 h2 ↦ ?_
      simp only [I₁, I₂, Finset.mem_Icc] at h1 h2; omega
    have hdisj123 : Disjoint (I₁ ∪ I₂) I₃ := by
      refine Finset.disjoint_left.mpr fun n h1 h2 ↦ ?_
      simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj123),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj12)]
    have h1 : (I₁.filter fun n ↦ thresholdIndex β n = k).card =
        if 1 ≤ k ∧ k ≤ M then c else 0 := ih k
    have h2 : (I₂.filter fun n ↦ thresholdIndex β n = k).card =
        if k = M + 1 then c else 0 := by
      have hidx2 : ∀ n ∈ I₂, thresholdIndex β n = M + 1 := by
        intro n hn
        simp only [I₂, Finset.mem_Icc] at hn
        have hM_eq : thresholdM β n = M :=
          thresholdM_eq_of_mem_Ioc hβ0 hβ1 (by omega) (by omega)
        rw [thresholdIndex_def]
        dsimp only
        rw [hM_eq]
        split_ifs <;> omega
      have hfilt2 : (I₂.filter fun n ↦ thresholdIndex β n = k) =
          I₂.filter fun _ ↦ M + 1 = k :=
        Finset.filter_congr fun n hn ↦ by rw [hidx2 n hn]
      rw [hfilt2]
      by_cases hk : k = M + 1
      · subst hk; simp [I₂, Nat.card_Icc]
      · simp [hk, Ne.symm hk]
    have h3 : (I₃.filter fun n ↦ thresholdIndex β n = k).card =
        if 1 ≤ k ∧ k ≤ M + 1 then c' - c else 0 := by
      have hidx3 : ∀ n ∈ I₃, thresholdIndex β n = (n - A - c - 1) % (M + 1) + 1 := by
        intro n hn
        simp only [I₃, Finset.mem_Icc] at hn
        have hM_eq : thresholdM β n = M :=
          thresholdM_eq_of_mem_Ioc hβ0 hβ1 (by omega) hn.2
        rw [thresholdIndex_def]
        dsimp only
        rw [hM_eq]
        split_ifs
        · omega
        · omega
        · rfl
      have hfilt3 : (I₃.filter fun n ↦ thresholdIndex β n = k) =
          I₃.filter fun n ↦ (n - A - c - 1) % (M + 1) + 1 = k :=
        Finset.filter_congr fun n hn ↦ by rw [hidx3 n hn]
      rw [hfilt3]
      set d := c' - c
      have hdiff : A' = A + c + d * (M + 1) := by
        rw [hA'_eq, hAc_eq]
        have : c + d = c' := Nat.add_sub_of_le hcc'
        calc (M + 1) * c' = (M + 1) * (c + d) := by rw [this]
          _ = (M + 1) * c + d * (M + 1) := by ring
      split_ifs with hk
      · symm
        calc d = (Finset.range d).card := (Finset.card_range d).symm
          _ = (I₃.filter fun n ↦ (n - A - c - 1) % (M + 1) + 1 = k).card := by
            refine Finset.card_bij (fun q _ ↦ A + c + q * (M + 1) + k) ?_ ?_ ?_
            · intro q hq
              rw [Finset.mem_range] at hq
              simp only [I₃, Finset.mem_filter, Finset.mem_Icc]
              have hq1 : q + 1 ≤ d := hq
              have hmul : (q + 1) * (M + 1) ≤ d * (M + 1) := Nat.mul_le_mul_right (M + 1) hq1
              rw [Nat.add_mul, one_mul] at hmul
              have hsub : A + c + q * (M + 1) + k - A - c - 1 = q * (M + 1) + (k - 1) := by omega
              have hmod : (q * (M + 1) + (k - 1)) % (M + 1) = k - 1 := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [hsub, hmod]; omega
            · intro q₁ _ q₂ _ hEq
              have : q₁ * (M + 1) = q₂ * (M + 1) := by omega
              exact Nat.eq_of_mul_eq_mul_right (by omega) this
            · intro n hn
              simp only [I₃, Finset.mem_filter, Finset.mem_Icc] at hn
              set t := n - A - c - 1
              have ht_lt : t < d * (M + 1) := by omega
              have hq_lt : t / (M + 1) < d := by
                by_contra hge
                have hge' : d ≤ t / (M + 1) := Nat.le_of_not_lt hge
                have hmul : d * (M + 1) ≤ (t / (M + 1)) * (M + 1) :=
                  Nat.mul_le_mul_right (M + 1) hge'
                have hdm := Nat.div_add_mod t (M + 1)
                have hcomm : (t / (M + 1)) * (M + 1) = (M + 1) * (t / (M + 1)) := Nat.mul_comm _ _
                omega
              refine ⟨t / (M + 1), Finset.mem_range.mpr hq_lt, ?_⟩
              have hdm := Nat.div_add_mod t (M + 1)
              have hcomm : (t / (M + 1)) * (M + 1) = (M + 1) * (t / (M + 1)) := Nat.mul_comm _ _
              omega
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun n _ hEq ↦ ?_)
        have hlt := Nat.mod_lt (n - A - c - 1) (show 0 < M + 1 by omega)
        omega
    rw [h1, h2, h3]
    split_ifs <;> omega

/-- Equal-multiplicity count along threshold blocks: for $0 < \beta < 1$, an injective base
sequence $y : \mathbb{N} \to \mathbb{R}$, and $M \ge 1$, every $y_k$ ($1 \le k \le M$) appears
exactly $\lfloor M^{1 / \beta - 1} \rfloor$ times among $x_1, \dots, x_{A_M}$. -/
theorem card_filter_thresholdSeq_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy : Function.Injective y) {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    ((Finset.Icc 1 (thresholdBlock β M)).filter fun n ↦ thresholdSeq y β n = y k).card =
      ⌊(M : ℝ) ^ (1 / β - 1)⌋₊ := by
  classical
  have hfilt : ((Finset.Icc 1 (thresholdBlock β M)).filter fun n ↦ thresholdSeq y β n = y k) =
      (Finset.Icc 1 (thresholdBlock β M)).filter fun n ↦ thresholdIndex β n = k :=
    Finset.filter_congr fun n _ ↦ hy.eq_iff
  rw [hfilt, card_filter_thresholdIndex_eq hβ0 hβ1 hM k]
  simp only [hk1, hkM, and_self, ↓reduceIte]

private lemma thresholdIndex_mem_Icc {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℕ} (hM : 1 ≤ M)
    {n : ℕ} (hn1 : 1 ≤ n) (hnA : n ≤ thresholdBlock β M) :
    1 ≤ thresholdIndex β n ∧ thresholdIndex β n ≤ M := by
  set k := thresholdIndex β n
  have hpos :
      0 < ((Finset.Icc 1 (thresholdBlock β M)).filter fun m ↦ thresholdIndex β m = k).card :=
    Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnA⟩, rfl⟩⟩
  rw [card_filter_thresholdIndex_eq hβ0 hβ1 hM k] at hpos
  by_contra hnot
  simp only [hnot, ↓reduceIte] at hpos
  omega

/-! ### 3. Block-Level Pair Correlation Decomposition and Rescaled Comparison -/

private lemma pairCorr_thresholdSeq_block {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy : Function.Injective y) {M : ℕ} (hM : 1 ≤ M) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    pairCorr (thresholdSeq y β) α s (thresholdBlock β M) =
      ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) ^ 2 / (thresholdBlock β M : ℝ) ^ (2 - α)) *
        (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
          q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ s / (thresholdBlock β M : ℝ) ^ α).card : ℝ) +
      ((M : ℝ) * (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) * ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) - 1)) /
        (thresholdBlock β M : ℝ) ^ (2 - α) := by
  classical
  set A := thresholdBlock β M
  set c := ⌊(M : ℝ) ^ (1 / β - 1)⌋₊
  set r : ℝ := s / (A : ℝ) ^ α
  have hA1 : 1 ≤ A := hM.trans (le_thresholdBlock hβ0 hβ1 M)
  have hc1 : 1 ≤ c := one_le_floor_rpow hβ0 hβ1 hM
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
  have hr_nn : 0 ≤ r := div_nonneg hs (Real.rpow_pos_of_pos hA_pos α).le
  rw [pairCorr_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  let F : ℕ → Finset ℕ := fun k ↦ (Finset.Icc 1 A).filter fun n ↦ thresholdSeq y β n = y k
  have hF_card : ∀ k ∈ Finset.Icc 1 M, (F k).card = c := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact card_filter_thresholdSeq_eq hβ0 hβ1 hy hM hk.1 hk.2
  let S := (Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun p ↦
    p.1 ≠ p.2 ∧ Real.distInt (thresholdSeq y β p.1 - thresholdSeq y β p.2) ≤ r
  let S_off := S.filter fun p ↦ thresholdSeq y β p.1 ≠ thresholdSeq y β p.2
  let S_diag := S.filter fun p ↦ thresholdSeq y β p.1 = thresholdSeq y β p.2
  have hdisj : Disjoint S_off S_diag :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : S_off ∪ S_diag = S := by
    ext p; simp only [S_off, S_diag, Finset.mem_union, Finset.mem_filter]; tauto
  let Q := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
    q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ r
  have hS_off_eq : S_off = Q.biUnion fun q ↦ F q.1 ×ˢ F q.2 := by
    ext p
    simp only [S_off, S, Q, F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, _, hd⟩, hne⟩
      have hi1 := thresholdIndex_mem_Icc hβ0 hβ1 hM h1a h1b
      have hi2 := thresholdIndex_mem_Icc hβ0 hβ1 hM h2a h2b
      refine ⟨(thresholdIndex β p.1, thresholdIndex β p.2), ⟨⟨hi1, hi2⟩, ?_, hd⟩,
        ⟨⟨h1a, h1b⟩, rfl⟩, ⟨⟨h2a, h2b⟩, rfl⟩⟩
      exact fun heq ↦ hne (congrArg y heq)
    · rintro ⟨q, ⟨⟨_, _⟩, hqne, hqd⟩, ⟨⟨h1a, h1b⟩, he1⟩, ⟨⟨h2a, h2b⟩, he2⟩⟩
      have hne_val : thresholdSeq y β p.1 ≠ thresholdSeq y β p.2 := by
        rw [he1, he2]; exact fun h ↦ hqne (hy h)
      refine ⟨⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, fun h ↦ hne_val (congrArg (thresholdSeq y β) h), ?_⟩,
        hne_val⟩
      rwa [he1, he2]
  have hS_off_disj : Set.PairwiseDisjoint (Q : Set (ℕ × ℕ)) fun q ↦ F q.1 ×ˢ F q.2 := by
    intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
    simp only [F, Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact Prod.ext (hy (hp1.1.2.symm.trans hp2.1.2)) (hy (hp1.2.2.symm.trans hp2.2.2))
  have hS_off_card : S_off.card = Q.card * (c * c) := by
    rw [hS_off_eq, Finset.card_biUnion hS_off_disj]
    have hsum : ∑ q ∈ Q, (F q.1 ×ˢ F q.2).card = ∑ _q ∈ Q, (c * c) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [Q, Finset.mem_filter, Finset.mem_product] at hq
      rw [Finset.card_product, hF_card q.1 hq.1.1, hF_card q.2 hq.1.2]
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hS_diag_eq : S_diag = (Finset.Icc 1 M).biUnion fun k ↦
      (F k ×ˢ F k).filter fun p ↦ p.1 ≠ p.2 := by
    ext p
    simp only [S_diag, S, F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hpne, _⟩, heq⟩
      refine ⟨thresholdIndex β p.1, thresholdIndex_mem_Icc hβ0 hβ1 hM h1a h1b,
        ⟨⟨⟨h1a, h1b⟩, rfl⟩, ⟨⟨h2a, h2b⟩, heq.symm⟩⟩, hpne⟩
    · rintro ⟨k, _, ⟨⟨⟨h1a, h1b⟩, he1⟩, ⟨⟨h2a, h2b⟩, he2⟩⟩, hpne⟩
      have heq : thresholdSeq y β p.1 = thresholdSeq y β p.2 := he1.trans he2.symm
      refine ⟨⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hpne, ?_⟩, heq⟩
      rw [heq, sub_self, Real.distInt_zero]; exact hr_nn
  have hS_diag_disj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) fun k ↦
      (F k ×ˢ F k).filter fun p ↦ p.1 ≠ p.2 := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
    simp only [F, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact hy (hp1.1.1.2.symm.trans hp2.1.1.2)
  have hS_diag_card : (S_diag.card : ℝ) = (M : ℝ) * (c : ℝ) * ((c : ℝ) - 1) := by
    rw [hS_diag_eq, Finset.card_biUnion hS_diag_disj, Nat.cast_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        ((((F k ×ˢ F k).filter fun p ↦ p.1 ≠ p.2).card : ℝ)) = (c : ℝ) * ((c : ℝ) - 1) := by
      intro k hk
      let D := (F k ×ˢ F k).filter fun p ↦ p.1 = p.2
      let O := (F k ×ˢ F k).filter fun p ↦ p.1 ≠ p.2
      have hdisjDO : Disjoint O D := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
      have hunionDO : O ∪ D = F k ×ˢ F k := by
        ext p; simp only [O, D, Finset.mem_union, Finset.mem_filter]; tauto
      have hD_card : D.card = (F k).card := by
        symm
        refine Finset.card_bij (fun a _ ↦ (a, a)) ?_ ?_ ?_
        · intro a ha; simp [D, ha]
        · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
        · intro p hp
          simp only [D, Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
      have hsum : O.card + D.card = (F k).card * (F k).card := by
        rw [← Finset.card_union_of_disjoint hdisjDO, hunionDO, Finset.card_product]
      rw [hD_card, hF_card k hk] at hsum
      have hsum_r : (O.card : ℝ) + (c : ℝ) = (c : ℝ) * (c : ℝ) := by exact_mod_cast hsum
      dsimp [O] at hsum_r
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega,
      nsmul_eq_mul]
    ring
  have hS_card : (S.card : ℝ) = (c : ℝ) ^ 2 * (Q.card : ℝ) + (M : ℝ) * (c : ℝ) * ((c : ℝ) - 1) := by
    have h1 : S.card = S_off.card + S_diag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h2 : (S.card : ℝ) = (S_off.card : ℝ) + (S_diag.card : ℝ) := by exact_mod_cast h1
    rw [h2, hS_off_card, hS_diag_card]
    push_cast; ring
  rw [show (((((Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun p ↦
      p.1 ≠ p.2 ∧ Real.distInt (thresholdSeq y β p.1 - thresholdSeq y β p.2) ≤ r).card : ℝ))) =
      (S.card : ℝ) from rfl, hS_card, add_div]
  congr 1
  dsimp [Q, r]; ring

private lemma tendsto_pairCorr_rescaled_threshold {y : ℕ → ℝ} {γ s : ℝ} (hγ : 0 < γ)
    (hy_ppc : HasBetaPPC y γ) (hs : 0 < s) {r : ℕ → ℝ}
    (hr : Filter.Tendsto (fun M : ℕ ↦ r M / (M : ℝ) ^ γ) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun M : ℕ ↦
      ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
        q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ s / r M).card : ℝ)) / (M : ℝ) ^ (2 - γ))
      Filter.atTop (nhds (2 * s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (4 * s))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : 2 * δ * s ≤ ε / 2 := by
    have hle : δ ≤ ε / (4 * s) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
      hs.le
    have hsimp : 2 * (ε / (4 * s)) * s = ε / 2 := by field_simp [hs.ne']; ring
    linarith
  have hlo_lim := (hasBetaPPC_of_ne_zero_iff y hγ.ne').mp hy_ppc ((1 - δ) * s) (by nlinarith)
  have hhi_lim := (hasBetaPPC_of_ne_zero_iff y hγ.ne').mp hy_ppc ((1 + δ) * s) (by nlinarith)
  have hinv_lim : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ γ / r M) Filter.atTop (nhds 1) := by
    have hinv := hr.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    exact hinv.congr fun M ↦ inv_div (r M) ((M : ℝ) ^ γ)
  have hM_ev : ∀ᶠ M : ℕ in Filter.atTop,
      1 ≤ M ∧ 0 < r M ∧ 1 - δ ≤ (M : ℝ) ^ γ / r M ∧ (M : ℝ) ^ γ / r M ≤ 1 + δ ∧
        2 * s - ε < pairCorr y γ ((1 - δ) * s) M ∧
        pairCorr y γ ((1 + δ) * s) M < 2 * s + ε := by
    have hr_pos : ∀ᶠ M : ℕ in Filter.atTop, 0 < r M := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hr.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with M hM hgt
      have hMγ : 0 < (M : ℝ) ^ γ := Real.rpow_pos_of_pos (by exact_mod_cast hM) γ
      exact (div_pos_iff_of_pos_right hMγ).mp hgt
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos,
      hinv_lim.eventually (Ici_mem_nhds (show 1 - δ < 1 by linarith)),
      hinv_lim.eventually (Iic_mem_nhds (show 1 < 1 + δ by linarith)),
      hlo_lim.eventually (Ioi_mem_nhds (show 2 * s - ε < 2 * ((1 - δ) * s) by linarith)),
      hhi_lim.eventually (Iio_mem_nhds (show 2 * ((1 + δ) * s) < 2 * s + ε by linarith))]
      with M h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hM_ev
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hM1, hrM, hrat_lo, hrat_hi, hpc_lo, hpc_hi⟩ := hM₀ M hM
  have hMγ : 0 < (M : ℝ) ^ γ := Real.rpow_pos_of_pos (by exact_mod_cast hM1) γ
  have hM2γ : 0 < (M : ℝ) ^ (2 - γ) := Real.rpow_pos_of_pos (by exact_mod_cast hM1) (2 - γ)
  have ht_lo : (1 - δ) * s / (M : ℝ) ^ γ ≤ s / r M := by
    have hmul := mul_le_mul_of_nonneg_right hrat_lo (div_nonneg hs.le hMγ.le)
    rwa [show (M : ℝ) ^ γ / r M * (s / (M : ℝ) ^ γ) = s / r M by field_simp [hMγ.ne', hrM.ne'],
      show (1 - δ) * (s / (M : ℝ) ^ γ) = (1 - δ) * s / (M : ℝ) ^ γ by ring] at hmul
  have ht_hi : s / r M ≤ (1 + δ) * s / (M : ℝ) ^ γ := by
    have hmul := mul_le_mul_of_nonneg_right hrat_hi (div_nonneg hs.le hMγ.le)
    rwa [show (M : ℝ) ^ γ / r M * (s / (M : ℝ) ^ γ) = s / r M by field_simp [hMγ.ne', hrM.ne'],
      show (1 + δ) * (s / (M : ℝ) ^ γ) = (1 + δ) * s / (M : ℝ) ^ γ by ring] at hmul
  have hcard_mono : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
        q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ t₁).card : ℝ)) / (M : ℝ) ^ (2 - γ) ≤
      ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
        q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ t₂).card : ℝ)) / (M : ℝ) ^ (2 - γ) :=
    fun ht ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ by
      rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1, hq.2.2.trans ht⟩)) hM2γ.le
  have hlo_eq : pairCorr y γ ((1 - δ) * s) M =
      ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
        q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ (1 - δ) * s / (M : ℝ) ^ γ).card : ℝ)) /
        (M : ℝ) ^ (2 - γ) := by
    rw [pairCorr_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hhi_eq : pairCorr y γ ((1 + δ) * s) M =
      ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
        q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ (1 + δ) * s / (M : ℝ) ^ γ).card : ℝ)) /
        (M : ℝ) ^ (2 - γ) := by
    rw [pairCorr_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hle1 := hlo_eq ▸ hcard_mono ht_lo
  have hle2 := hhi_eq ▸ hcard_mono ht_hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_prefactor_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (α : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦
      ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) ^ 2 * (M : ℝ) ^ (2 - α / β)) /
        (thresholdBlock β M : ℝ) ^ (2 - α)) Filter.atTop (nhds 1) := by
  have h1 := (tendsto_floor_rpow_div hβ0 hβ1).pow 2
  have h2 := (tendsto_thresholdBlock_rpow_div hβ0 hβ1 (2 - α)).inv₀ one_ne_zero
  have hprod : Filter.Tendsto (fun M : ℕ ↦
      ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) / (M : ℝ) ^ (1 / β - 1)) ^ 2 *
        ((thresholdBlock β M : ℝ) ^ (2 - α) / (M : ℝ) ^ ((2 - α) / β))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hA_pos : (0 : ℝ) < (thresholdBlock β M : ℝ) := by
    exact_mod_cast (hM.trans (le_thresholdBlock hβ0 hβ1 M))
  have hpow : ((M : ℝ) ^ (1 / β - 1)) ^ 2 * (M : ℝ) ^ (2 - α / β) =
      (M : ℝ) ^ ((2 - α) / β) := by
    rw [sq, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
    congr 1; field_simp [hβ0.ne']; ring
  have hr1 : ((M : ℝ) ^ (1 / β - 1)) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  have hr2 : (M : ℝ) ^ ((2 - α) / β) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  have hr3 : (thresholdBlock β M : ℝ) ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
  rw [div_pow, inv_div, ← hpow]
  field_simp [hr1, hr2, hr3]

private lemma tendsto_diag_term {β α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α ≤ β) :
    Filter.Tendsto (fun M : ℕ ↦
      ((M : ℝ) * (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) * ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) - 1)) /
        (thresholdBlock β M : ℝ) ^ (2 - α))
      Filter.atTop (nhds (if α = β then 1 else 0)) := by
  have hγ : 0 < 1 / β - 1 := sub_pos.mpr ((one_lt_div hβ0).mpr hβ1)
  have hrpow : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / β - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ (1 / β - 1))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hrpow
  have h1 := tendsto_floor_rpow_div hβ0 hβ1
  have h2 : Filter.Tendsto (fun M : ℕ ↦
      ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) - 1) / (M : ℝ) ^ (1 / β - 1))
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun M : ℕ ↦
        (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) / (M : ℝ) ^ (1 / β - 1) - ((M : ℝ) ^ (1 / β - 1))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using h1.sub hinv
    refine hsub.congr' ((Filter.eventually_ge_atTop 1).mono fun M hM ↦ ?_)
    have hpos : 0 < (M : ℝ) ^ (1 / β - 1) := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
    field_simp [hpos.ne']
  have h3 := (tendsto_thresholdBlock_rpow_div hβ0 hβ1 (2 - α)).inv₀ one_ne_zero
  have h4 : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ (1 - α / β))⁻¹)
      Filter.atTop (nhds (if α = β then 1 else 0)) := by
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · simp only [↓reduceIte, div_self hβ0.ne', sub_self]
      exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun M : ℕ ↦ by simp [Real.rpow_zero]
    · simp only [hlt.ne, ↓reduceIte]
      have hexp : 0 < 1 - α / β := sub_pos.mpr ((div_lt_one hβ0).mpr hlt)
      exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop)
  have hprod : Filter.Tendsto (fun M : ℕ ↦
      ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) / (M : ℝ) ^ (1 / β - 1)) *
      (((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) - 1) / (M : ℝ) ^ (1 / β - 1)) *
      ((thresholdBlock β M : ℝ) ^ (2 - α) / (M : ℝ) ^ ((2 - α) / β))⁻¹ *
      ((M : ℝ) ^ (1 - α / β))⁻¹) Filter.atTop (nhds (if α = β then 1 else 0)) := by
    simpa using ((h1.mul h2).mul h3).mul h4
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hA_pos : (0 : ℝ) < (thresholdBlock β M : ℝ) := by
    exact_mod_cast (hM.trans (le_thresholdBlock hβ0 hβ1 M))
  have hpow : (M : ℝ) * ((M : ℝ) ^ (1 / β - 1)) * ((M : ℝ) ^ (1 / β - 1)) *
      ((M : ℝ) ^ (1 - α / β)) = (M : ℝ) ^ ((2 - α) / β) := by
    calc (M : ℝ) * ((M : ℝ) ^ (1 / β - 1)) * ((M : ℝ) ^ (1 / β - 1)) * ((M : ℝ) ^ (1 - α / β))
        = (M : ℝ) ^ (1 : ℝ) * ((M : ℝ) ^ (1 / β - 1)) * ((M : ℝ) ^ (1 / β - 1)) *
            ((M : ℝ) ^ (1 - α / β)) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ (1 + (1 / β - 1) + (1 / β - 1) + (1 - α / β)) := by
            rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
      _ = (M : ℝ) ^ ((2 - α) / β) := by congr 1; field_simp [hβ0.ne']; ring
  have hr1 : (M : ℝ) ^ (1 / β - 1) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  have hr2 : (M : ℝ) ^ ((2 - α) / β) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  have hr3 : (M : ℝ) ^ (1 - α / β) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  have hr4 : (thresholdBlock β M : ℝ) ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
  rw [inv_div, ← hpow]
  field_simp [hM_pos.ne', hr1, hr2, hr3, hr4]

/-! ### 4. Failure at $\alpha \ge \beta$, Validity at $\alpha < \beta$, and Main Theorem -/

/-- Along the block subsequence $(A_M)$, the $\beta$-pair correlation of `thresholdSeq y β` tends
to $2s + 1$ for every $s > 0$. -/
theorem tendsto_pairCorr_thresholdSeq_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy : Function.Injective y) (hy_ppc : HasPPC y) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun M ↦ pairCorr (thresholdSeq y β) β s (thresholdBlock β M))
      Filter.atTop (nhds (2 * s + 1)) := by
  have hpre := tendsto_prefactor_one hβ0 hβ1 β
  have hr : Filter.Tendsto (fun M : ℕ ↦ (thresholdBlock β M : ℝ) ^ β / (M : ℝ) ^ (1 : ℝ))
      Filter.atTop (nhds 1) := by
    simpa [div_self hβ0.ne'] using tendsto_thresholdBlock_rpow_div hβ0 hβ1 β
  have hres := tendsto_pairCorr_rescaled_threshold zero_lt_one hy_ppc hs hr
  have hdiag := tendsto_diag_term hβ0 hβ1 le_rfl
  simp only [↓reduceIte] at hdiag
  have hcomb : Filter.Tendsto (fun M : ℕ ↦
      (((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) ^ 2 * (M : ℝ) ^ (2 - β / β)) /
        (thresholdBlock β M : ℝ) ^ (2 - β)) *
      (((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
        q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ s / (thresholdBlock β M : ℝ) ^ β).card : ℝ)) /
        (M : ℝ) ^ (2 - (1 : ℝ))) +
      ((M : ℝ) * (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) * ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) - 1)) /
        (thresholdBlock β M : ℝ) ^ (2 - β)) Filter.atTop (nhds (2 * s + 1)) := by
    simpa using (hpre.mul hres).add hdiag
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  rw [pairCorr_thresholdSeq_block hβ0 hβ1 hy hM β hs.le]
  set C : ℝ := ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
    q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ s / (thresholdBlock β M : ℝ) ^ β).card : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hA_pos : (0 : ℝ) < (thresholdBlock β M : ℝ) := by
    exact_mod_cast (hM.trans (le_thresholdBlock hβ0 hβ1 M))
  rw [div_self hβ0.ne', show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hA_pos (2 - β)).ne']

/-- For $0 < \beta < 1$ and an injective PPC sequence $y$, `thresholdSeq y β` fails $\alpha$-PPC
for every $\beta \le \alpha \le 1$. -/
theorem not_hasBetaPPC_thresholdSeq_of_ge {β α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) (hα1 : α ≤ 1) {y : ℕ → ℝ} (hy : Function.Injective y) (hy_ppc : HasPPC y) :
    ¬ HasBetaPPC (thresholdSeq y β) α := by
  have hnot_beta : ¬ HasBetaPPC (thresholdSeq y β) β := by
    intro hppc
    have hlim := (hasBetaPPC_of_ne_zero_iff _ hβ0.ne').mp hppc 1 zero_lt_one
    have hsub := hlim.comp (strictMono_thresholdBlock hβ0 hβ1).tendsto_atTop
    have hsub' := tendsto_pairCorr_thresholdSeq_beta hβ0 hβ1 hy hy_ppc zero_lt_one
    have heq : 2 * (1 : ℝ) = 2 * 1 + 1 := tendsto_nhds_unique hsub hsub'
    norm_num at heq
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hnot_beta
  · intro hα
    exact hnot_beta (hasBetaPPC_of_lt _ hβ0.le hlt hα1 hα)

private lemma pairCorr_subseq_sandwich_bt (x : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {B₁ B₂ N : ℕ} (hB₁ : 1 ≤ B₁) (hB₁N : B₁ ≤ N) (hNB₂ : N ≤ B₂) {s : ℝ} (hs : 0 < s) :
    ((B₁ : ℝ) / (B₂ : ℝ)) ^ (2 - α) *
        pairCorr x α (s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ α) B₁ ≤ pairCorr x α s N ∧
      pairCorr x α s N ≤ ((B₂ : ℝ) / (B₁ : ℝ)) ^ (2 - α) *
        pairCorr x α (s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ α) B₂ := by
  have hN1 : 1 ≤ N := hB₁.trans hB₁N
  have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast hB₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hB₂_pos : (0 : ℝ) < (B₂ : ℝ) := by exact_mod_cast hN1.trans hNB₂
  rw [pairCorr_def, pairCorr_def, pairCorr_def]
  simp only [show B₁ ≠ 0 by omega, show N ≠ 0 by omega, show B₂ ≠ 0 by omega, ↓reduceIte]
  have hle_card : ∀ {A C : ℕ} {t₁ t₂ : ℝ}, A ≤ C → t₁ ≤ t₂ →
      (((Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ t₁).card : ℝ) ≤
      (((Finset.Icc 1 C ×ˢ Finset.Icc 1 C).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ t₂).card : ℝ) := fun hAC ht ↦
    Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hAC⟩, ⟨hp.1.2.1, hp.1.2.2.trans hAC⟩⟩, hp.2.1,
        hp.2.2.trans ht⟩)
  constructor
  · set c₁ : ℝ := (((Finset.Icc 1 B₁ ×ˢ Finset.Icc 1 B₁).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ α / (B₁ : ℝ) ^ α).card : ℝ)
    rw [Real.div_rpow hB₁_pos.le hB₂_pos.le,
      show (B₁ : ℝ) ^ (2 - α) / (B₂ : ℝ) ^ (2 - α) * (c₁ / (B₁ : ℝ) ^ (2 - α)) =
          c₁ / (B₂ : ℝ) ^ (2 - α) by field_simp [(Real.rpow_pos_of_pos hB₁_pos (2 - α)).ne']]
    refine div_le_div₀ (Nat.cast_nonneg _) (hle_card hB₁N ?_)
      (Real.rpow_pos_of_pos hN_pos (2 - α))
      (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNB₂) (by linarith))
    rw [Real.div_rpow hB₁_pos.le hB₂_pos.le,
      show s * ((B₁ : ℝ) ^ α / (B₂ : ℝ) ^ α) / (B₁ : ℝ) ^ α = s / (B₂ : ℝ) ^ α by
        field_simp [(Real.rpow_pos_of_pos hB₁_pos α).ne']]
    exact div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hN_pos α)
      (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNB₂) hα0)
  · set c₂ : ℝ := (((Finset.Icc 1 B₂ ×ˢ Finset.Icc 1 B₂).filter fun p ↦ p.1 ≠ p.2 ∧
        Real.distInt (x p.1 - x p.2) ≤ s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ α / (B₂ : ℝ) ^ α).card : ℝ)
    rw [Real.div_rpow hB₂_pos.le hB₁_pos.le,
      show (B₂ : ℝ) ^ (2 - α) / (B₁ : ℝ) ^ (2 - α) * (c₂ / (B₂ : ℝ) ^ (2 - α)) =
          c₂ / (B₁ : ℝ) ^ (2 - α) by field_simp [(Real.rpow_pos_of_pos hB₂_pos (2 - α)).ne']]
    refine div_le_div₀ (Nat.cast_nonneg _) (hle_card hNB₂ ?_)
      (Real.rpow_pos_of_pos hB₁_pos (2 - α))
      (Real.rpow_le_rpow hB₁_pos.le (by exact_mod_cast hB₁N) (by linarith))
    rw [Real.div_rpow hB₂_pos.le hB₁_pos.le,
      show s * ((B₂ : ℝ) ^ α / (B₁ : ℝ) ^ α) / (B₂ : ℝ) ^ α = s / (B₁ : ℝ) ^ α by
        field_simp [(Real.rpow_pos_of_pos hB₂_pos α).ne']]
    exact div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hB₁_pos α)
      (Real.rpow_le_rpow hB₁_pos.le (by exact_mod_cast hB₁N) hα0)

private lemma hasBetaPPC_thresholdSeq_of_pos_lt {β α : ℝ} (hα0 : 0 < α) (hαβ : α < β)
    (hβ1 : β < 1) {y : ℕ → ℝ} (hy : Function.Injective y) (hy_ppc : HasPPC y) :
    HasBetaPPC (thresholdSeq y β) α := by
  have hβ0 : 0 < β := hα0.trans hαβ
  have hγ_pos : 0 < α / β := div_pos hα0 hβ0
  have hγ_lt : α / β < 1 := (div_lt_one hβ0).mpr hαβ
  have hy_γ : HasBetaPPC y (α / β) := hasBetaPPC_of_lt y hγ_pos.le hγ_lt le_rfl hy_ppc
  have hsub : ∀ s : ℝ, 0 < s →
      Filter.Tendsto (fun M ↦ pairCorr (thresholdSeq y β) α s (thresholdBlock β M))
        Filter.atTop (nhds (2 * s)) := by
    intro s hs
    have hpre := tendsto_prefactor_one hβ0 hβ1 α
    have hr := tendsto_thresholdBlock_rpow_div hβ0 hβ1 α
    have hres := tendsto_pairCorr_rescaled_threshold hγ_pos hy_γ hs hr
    have hdiag := tendsto_diag_term hβ0 hβ1 hαβ.le
    simp only [hαβ.ne, ↓reduceIte] at hdiag
    have hcomb : Filter.Tendsto (fun M : ℕ ↦
        (((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) ^ 2 * (M : ℝ) ^ (2 - α / β)) /
          (thresholdBlock β M : ℝ) ^ (2 - α)) *
        (((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
          q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ s / (thresholdBlock β M : ℝ) ^ α).card : ℝ)) /
          (M : ℝ) ^ (2 - α / β)) +
        ((M : ℝ) * (⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) * ((⌊(M : ℝ) ^ (1 / β - 1)⌋₊ : ℝ) - 1)) /
          (thresholdBlock β M : ℝ) ^ (2 - α)) Filter.atTop (nhds (2 * s)) := by
      simpa using (hpre.mul hres).add hdiag
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [pairCorr_thresholdSeq_block hβ0 hβ1 hy hM α hs.le]
    set C : ℝ := ((((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun q ↦
      q.1 ≠ q.2 ∧ Real.distInt (y q.1 - y q.2) ≤ s / (thresholdBlock β M : ℝ) ^ α).card : ℝ))
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hA_pos : (0 : ℝ) < (thresholdBlock β M : ℝ) := by
      exact_mod_cast (hM.trans (le_thresholdBlock hβ0 hβ1 M))
    field_simp [(Real.rpow_pos_of_pos hM_pos (2 - α / β)).ne',
      (Real.rpow_pos_of_pos hA_pos (2 - α)).ne']
  rw [hasBetaPPC_of_ne_zero_iff _ hα0.ne']
  refine tendsto_of_subseq_sandwich (B := thresholdBlock β)
    (f := fun s N ↦ pairCorr (thresholdSeq y β) α s N) (p := 2 - α) (q := α) (c := 2)
    (strictMono_thresholdBlock hβ0 hβ1).monotone
    (fun K hK ↦ hK.trans (le_thresholdBlock hβ0 hβ1 K))
    (strictMono_thresholdBlock hβ0 hβ1).tendsto_atTop
    (tendsto_thresholdBlock_succ_div hβ0 hβ1)
    (fun K _ _ _ _ h12 ↦ pairCorr_mono_s _ α h12 _)
    (fun K hK N hBK hNK s hs ↦
      pairCorr_subseq_sandwich_bt _ hα0.le (by linarith)
        (hK.trans (le_thresholdBlock hβ0 hβ1 K)) hBK hNK.le hs)
    (by norm_num)
    (fun r hr ↦ hsub (r : ℝ) (by exact_mod_cast hr))

/-- For $0 \le \alpha < \beta < 1$ and an injective PPC sequence $y$, `thresholdSeq y β` has
$\alpha$-PPC. -/
theorem hasBetaPPC_thresholdSeq_of_lt {β α : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β < 1)
    {y : ℕ → ℝ} (hy : Function.Injective y) (hy_ppc : HasPPC y) :
    HasBetaPPC (thresholdSeq y β) α := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hhalf := hasBetaPPC_thresholdSeq_of_pos_lt (α := β / 2) (by linarith) (by linarith) hβ1
      hy hy_ppc
    exact hasBetaPPC_of_lt _ le_rfl (by linarith) (by linarith) hhalf
  · exact hasBetaPPC_thresholdSeq_of_pos_lt hα_pos hαβ hβ1 hy hy_ppc

/-- Strict $\beta$-threshold separation: for every $0 < \beta < 1$, there exists a sequence
$x : \mathbb{N} \to [0, 1]$ that has $\alpha$-PPC for all $0 \le \alpha < \beta$ and fails
$\alpha$-PPC for all $\beta \le \alpha \le 1$. -/
theorem exists_seq_beta_threshold {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ x : ℕ → ℝ,
      (∀ n, x n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ α : ℝ, 0 ≤ α → α < β → HasBetaPPC x α) ∧
      (∀ α : ℝ, β ≤ α → α ≤ 1 → ¬ HasBetaPPC x α) := by
  obtain ⟨y, hy_mem, hy_inj, hy_ppc_raw, _, _⟩ := exists_seq_ppc_vdc_error_distinct (M := 1) le_rfl
  have hy_ppc : HasPPC y := (hasPPC_iff y).mpr fun s hs ↦
    (hy_ppc_raw s hs).congr fun N ↦ by
      rw [pairCorr_def, rawPairCorrOne_def]
      split_ifs
      · rfl
      · simp [show (2 : ℝ) - 1 = 1 by norm_num]
  exact ⟨thresholdSeq y β, thresholdSeq_mem_Icc hy_mem β,
    fun α hα0 hαβ ↦ hasBetaPPC_thresholdSeq_of_lt hα0 hαβ hβ1 hy_inj hy_ppc,
    fun α hβα hα1 ↦ not_hasBetaPPC_thresholdSeq_of_ge hβ0 hβ1 hβα hα1 hy_inj hy_ppc⟩

end Papers.arxiv_2112_11813
