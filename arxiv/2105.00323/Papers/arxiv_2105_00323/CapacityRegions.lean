module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.Converse
public import Papers.arxiv_2105_00323.NoCSITCapacity
public import Papers.arxiv_2105_00323.DelayedCSITCaseA
public import Papers.arxiv_2105_00323.DelayedCSITCaseB
public import Papers.arxiv_2105_00323.DelayedCSITCaseC

/-!
# Operational Capacity Region Equalities for Broadcast Erasure Channels with Distributed Cache

This module assembles the converse bounds (`Converse`) and operational achievability theorems
(`NoCSITCapacity`, `DelayedCSITCaseA`, `DelayedCSITCaseB`, `DelayedCSITCaseC`) to establish every
headline capacity characterization, inner bound, remark, and corollary of Alireza Vahid,
Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai, *"Content Delivery over Broadcast Erasure Channels
with Distributed Random Cache"* (`arXiv:2105.00323v1`), under standard Lean axioms.

## Main declarations

- **Theorem 1**: `theorem_1_nonBlindNN_capacity`.
- **Remark 1**: `remark_1_simplified_nonBlindNN_capacity`,
  `remark_1_weaker_receiver_higher_rate`.
- **Remark 2**: `remark_2_no_side_info_at_weaker`,
  `remark_2_strict_enlargement_iff`, `remark_2_boundary_counterexample_operational`.
- **Corollary 1**: `corollary_1_semiBlindNN_capacity_rx2_weaker`,
  `corollary_1_semiBlindNN_capacity_rx1_weaker`.
- **Lemma 1**: `lemma_1_delayedCSIT_outer_bound`,
  `delayedCSITNonBlind_capacity`.
- **Theorem 2**:
  - Case A (symmetric blind DD): `theorem_2_caseA_symmetric_blindDD_capacity`.
  - Case B (full side-info $\epsilon_1 = 0$, DN/DD):
    `theorem_2_caseB_oneSided_semiBlindDN_capacity`,
    `theorem_2_caseB_global_semiBlindDD_capacity`,
    `theorem_2_caseB_oneSided_blindDN_capacity`.
  - Case C (non-blind DN): `theorem_2_caseC_oneSided_nonBlindDN_capacity`.
- **Theorem 3**: `theorem_3_case1_blindNN_capacity`,
  `theorem_3_case2_symmetric_blindNN_capacity`.
- **Theorem 4**: `theorem_4_blindNN_inner_bound`,
  `theorem_4_delta1_zero_tight`.
- **Non-vacuity witnesses**: `nonvacuity_theorem_1_weaker_higher_rate`,
  `nonvacuity_theorem_2_caseA`, `nonvacuity_theorem_2_caseB_caseC`,
  `nonvacuity_theorem_4_blind_inner`.

## Source correspondence

In `main.tex` and `Hetro_BIC.tex`:
- Theorem 1 (`\label{THM:Capacity_Out_BIC_No}`, `main.tex:326-342`):
  `theorem_1_nonBlindNN_capacity`.
- Remark 1 (`\label{remark:degraded}`, `main.tex:347-362`):
  `remark_1_simplified_nonBlindNN_capacity`, `remark_1_weaker_receiver_higher_rate`.
- Remark 2 (`\label{remark:weakvsstrong}`, `main.tex:364-367`):
  `remark_2_no_side_info_at_weaker`, `remark_2_strict_enlargement_iff`,
  `remark_2_boundary_counterexample_operational`.
- Corollary 1 (`\label{remark:semiblind}`, `main.tex:374-376`):
  `corollary_1_semiBlindNN_capacity_rx2_weaker`, `corollary_1_semiBlindNN_capacity_rx1_weaker`.
- Lemma 1 (`\label{LEM:Capacity_Out_BIC_Delayed}`, `main.tex:381-397`):
  `lemma_1_delayedCSIT_outer_bound`, `delayedCSITNonBlind_capacity`.
- Theorem 2 (`\label{THM:Capacity_Out_BIC_Delayed}`, `main.tex:402-415`):
  `theorem_2_caseA_symmetric_blindDD_capacity`,
  `theorem_2_caseB_oneSided_semiBlindDN_capacity`,
  `theorem_2_caseB_global_semiBlindDD_capacity`,
  `theorem_2_caseB_oneSided_blindDN_capacity`,
  `theorem_2_caseC_oneSided_nonBlindDN_capacity`.
- Theorem 3 (`\label{THM:Blind}`, `main.tex:431-441`):
  `theorem_3_case1_blindNN_capacity`, `theorem_3_case2_symmetric_blindNN_capacity`.
- Theorem 4 (`\label{THM:Blind-Ach}`, `main.tex:443-458`):
  `theorem_4_blindNN_inner_bound`, `theorem_4_delta1_zero_tight`.
- Lemma 2 (`\label{Lemma:Leakage_BIC_No}`, `main.tex:586-593`):
  `leakage_lemma_noCSIT` (in `Converse.lean`).

For Remark 2 (`\label{remark:weakvsstrong}`, `main.tex:366`), under $0 \le \delta_1 \le \delta_2
< 1$
and $\epsilon_2 \in [0, 1)$, strict enlargement of the capacity region over
`noSideInfoNNRegion δ₁ δ₂` holds if and only if $\delta_1 < \delta_2 \lor \epsilon_1 < 1$
(`remark_2_strict_enlargement_iff`), while at the equal-channel boundary $\delta_1 = \delta_2$ with
$\epsilon_1 = 1$ both receivers are equally weak and no strict enlargement occurs
(`remark2_boundary_counterexample`, `remark_2_boundary_counterexample_operational`).
-/

public section

namespace Papers.arxiv_2105_00323

/-! ### 1. Theorem 1, Remark 1, Remark 2, and Corollary 1 (No-CSIT Capacity) -/

section NoCSITHeadline

/-- **Theorem 1 (`\label{THM:Capacity_Out_BIC_No}`, `main.tex:326-342`)**: for the two-user
broadcast erasure channel with a non-blind transmitter and no CSIT ($0 \le \delta_1, \delta_2 < 1$,
$\epsilon_1, \epsilon_2 \in [0, 1]$), the operational capacity region equals
`nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂`:
$$\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}} =
  \bigl\{(R_1, R_2) \ge 0 : \beta_1^{\mathrm{no}} R_1 + R_2 \le 1 - \delta_2,\;
    R_1 + \beta_2^{\mathrm{no}} R_2 \le 1 - \delta_1\bigr\}.$$ -/
theorem theorem_1_nonBlindNN_capacity {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 =
      nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ :=
  Set.Subset.antisymm
    (converse_operationalCapacityNoCSITNonBlind hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
    (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITNonBlind
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

/-- **Remark 1 (`\label{remark:degraded}`, `main.tex:347-356`)**: when $0 \le \delta_1 \le
\delta_2 < 1$, the operational capacity region
$\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}$ coincides with the simplified region
`nonBlindNNSimplifiedRegion δ₁ δ₂ ε₁ ε₂`. -/
theorem remark_1_simplified_nonBlindNN_capacity {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 =
      nonBlindNNSimplifiedRegion δ₁ δ₂ ε₁ ε₂ :=
  (theorem_1_nonBlindNN_capacity hδ₁0 (h12.trans_lt hδ₂1) (hδ₁0.trans h12) hδ₂1
    hε₁0 hε₁1 hε₂0 hε₂1).trans (nonBlindNNCapacityRegion_eq_simplified_of_le h12 hδ₂1 ε₁ ε₂)

/-- **Remark 1 numerical example (`\label{Eq:weakerhashigherrate}`, `main.tex:357-361`)**: at
$(\delta_1, \delta_2, \epsilon_1, \epsilon_2) = (1/3, 1/2, 2/3, 1/6)$, $(4/11, 5/11)$ belongs to
the operational capacity region $\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}$, gives the
weaker receiver a strictly higher rate ($4/11 < 5/11$), and achieves the maximum sum-rate $9/11$. -/
theorem remark_1_weaker_receiver_higher_rate :
    ((4 / 11 : ℝ), (5 / 11 : ℝ)) ∈
        operationalCapacityNoCSITNonBlind (1 / 3) (1 / 2) (2 / 3) (1 / 6)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∧
      (4 / 11 : ℝ) < 5 / 11 ∧
      ∀ R ∈ operationalCapacityNoCSITNonBlind (1 / 3) (1 / 2) (2 / 3) (1 / 6)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        R.1 + R.2 ≤ 9 / 11 := by
  rw [theorem_1_nonBlindNN_capacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact weaker_receiver_higher_rate_benchmark

/-- **Remark 2 (`\label{remark:weakvsstrong}`, `main.tex:364-367`), part 1**: when
$0 \le \delta_1 \le \delta_2 < 1$ and the weaker receiver has no side-information
($\epsilon_2 = 1$), the operational capacity region equals `noSideInfoNNRegion δ₁ δ₂` regardless
of $\epsilon_1 \in [0, 1]$. -/
theorem remark_2_no_side_info_at_weaker {δ₁ δ₂ ε₁ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ 1
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 zero_le_one le_rfl =
      noSideInfoNNRegion δ₁ δ₂ :=
  (theorem_1_nonBlindNN_capacity hδ₁0 (h12.trans_lt hδ₂1) (hδ₁0.trans h12) hδ₂1
    hε₁0 hε₁1 zero_le_one le_rfl).trans
    (nonBlindNNCapacityRegion_eq_noSideInfoNNRegion_of_eps2_eq_one h12 hδ₂1 hε₁1)

/-- **Remark 2 (`\label{remark:weakvsstrong}`, `main.tex:366`), sharp strict-enlargement
characterization**: when $0 \le \delta_1 \le \delta_2 < 1$, $\epsilon_1 \in [0, 1]$, and
$\epsilon_2 \in [0, 1)$, the operational capacity region strictly contains
`noSideInfoNNRegion δ₁ δ₂` if and only if $\delta_1 < \delta_2 \lor \epsilon_1 < 1$. -/
theorem remark_2_strict_enlargement_iff {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ < 1) :
    noSideInfoNNRegion δ₁ δ₂ ⊂
        operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1.le ↔
      δ₁ < δ₂ ∨ ε₁ < 1 := by
  rw [theorem_1_nonBlindNN_capacity hδ₁0 (h12.trans_lt hδ₂1) (hδ₁0.trans h12) hδ₂1
    hε₁0 hε₁1 hε₂0 hε₂1.le]
  exact noSideInfoNNRegion_ssubset_nonBlindNNCapacityRegion_iff h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- **Operational counterexample to the literal boundary wording of Remark 2
(`\label{remark:weakvsstrong}`, `main.tex:366`)**: at $\delta_1 = \delta_2 = 1/2$, $\epsilon_1 = 1$,
$\epsilon_2 = 0 < 1$, the weaker receiver has full side-information ($\epsilon_2 = 0$), yet the
operational capacity region coincides with `noSideInfoNNRegion (1/2) (1/2)`. -/
theorem remark_2_boundary_counterexample_operational :
    operationalCapacityNoCSITNonBlind (1 / 2) (1 / 2) 1 0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) =
      noSideInfoNNRegion (1 / 2) (1 / 2) := by
  rw [theorem_1_nonBlindNN_capacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact remark2_boundary_counterexample

/-- **Corollary 1 (`\label{remark:semiblind}`, `main.tex:374-376`), $\delta_1 \le \delta_2$**:
when $\mathsf{Rx}_2$ is the weaker receiver and the transmitter knows its cache index $E_2$,
$\mathcal{C}_{\mathrm{NN}}^{\mathrm{semi\text{-}blind}} =
  \mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}} =
  \mathrm{nonBlindNNCapacityRegion}\;\delta_1\;\delta_2\;\epsilon_1\;\epsilon_2$. -/
theorem corollary_1_semiBlindNN_capacity_rx2_weaker {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 =
      nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ :=
  Set.Subset.antisymm
    ((operationalCapacityNoCSITSemiBlindRx2_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _).trans
      (converse_operationalCapacityNoCSITNonBlind
        hδ₁0 (h12.trans_lt hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1))
    (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx2
      hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

/-- **Corollary 1 (`\label{remark:semiblind}`, `main.tex:374-376`), $\delta_2 \le \delta_1$**:
when $\mathsf{Rx}_1$ is the weaker receiver and the transmitter knows its cache index $E_1$,
$\mathcal{C}_{\mathrm{NN}}^{\mathrm{semi\text{-}blind}} =
  \mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}} =
  \mathrm{nonBlindNNCapacityRegion}\;\delta_1\;\delta_2\;\epsilon_1\;\epsilon_2$. -/
theorem corollary_1_semiBlindNN_capacity_rx1_weaker {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₂0 : 0 ≤ δ₂) (h21 : δ₂ ≤ δ₁) (hδ₁1 : δ₁ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂
        (hδ₂0.trans h21) hδ₁1.le hδ₂0 (h21.trans hδ₁1.le) hε₁0 hε₁1 hε₂0 hε₂1 =
      nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ :=
  Set.Subset.antisymm
    ((operationalCapacityNoCSITSemiBlindRx1_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _).trans
      (converse_operationalCapacityNoCSITNonBlind
        (hδ₂0.trans h21) hδ₁1 hδ₂0 (h21.trans_lt hδ₁1) hε₁0 hε₁1 hε₂0 hε₂1))
    (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx1
      hδ₂0 h21 hδ₁1 hε₁0 hε₁1 hε₂0 hε₂1)

end NoCSITHeadline

/-! ### 2. Lemma 1 and Theorem 2 (Delayed-CSIT Outer Bound and Cases A, B, C) -/

section DelayedCSITHeadline

/-- **Lemma 1 (`\label{LEM:Capacity_Out_BIC_Delayed}`, `main.tex:381-397`)**: outer bound on
the delayed-CSIT non-blind capacity region $\mathcal{C}_{\mathrm{DD}}^{\mathrm{non\text{-}blind}}$.
-/
theorem lemma_1_delayedCSIT_outer_bound {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ :=
  converse_operationalCapacityDelayedCSITNonBlind hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- **Global delayed-CSIT non-blind capacity characterization**
($\mathcal{C}_{\mathrm{DD}}^{\mathrm{non\text{-}blind}} = \mathrm{delayedCSITOuterRegion}$):
follows from Lemma 1 (converse) and Theorem 2 Case C (achievability). -/
theorem delayedCSITNonBlind_capacity {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 =
      delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ :=
  Set.Subset.antisymm
    (lemma_1_delayedCSIT_outer_bound hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
    (delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITNonBlind
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

/-- **Theorem 2, Case A (`\label{THM:Capacity_Out_BIC_Delayed}`, `main.tex:405`)**: in the
symmetric setting ($\delta_1 = \delta_2 = \delta \in [0, 1)$, $\epsilon_1 = \epsilon_2 = \epsilon
\in [0, 1]$), the blind global delayed-CSIT capacity region equals `delayedCSITOuterRegion δ δ ε ε`.
-/
theorem theorem_2_caseA_symmetric_blindDD_capacity {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    operationalCapacityDelayedCSITBlind δ δ ε ε
        hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1 =
      delayedCSITOuterRegion δ δ ε ε :=
  Set.Subset.antisymm
    ((operationalCapacityDelayedCSITBlind_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _).trans
      (lemma_1_delayedCSIT_outer_bound hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1))
    (delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITBlind hδ0 hδ1 hε0 hε1)

/-- **Theorem 2, Case B — blind DN note (`\label{THM:Capacity_Out_BIC_Delayed}`,
`main.tex:407-414`)**: when $\mathsf{Rx}_1$ has full side-information ($\epsilon_1 = 0$) and the
transmitter receives delayed CSI from $\mathsf{Rx}_1$, even the blind one-sided delayed-CSIT
capacity region $\mathcal{C}_{\mathrm{DN}}^{\mathrm{blind}}$ equals
`delayedCSITOuterRegion δ₁ δ₂ 0 ε₂`. -/
theorem theorem_2_caseB_oneSided_blindDN_capacity {δ₁ δ₂ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 =
      delayedCSITOuterRegion δ₁ δ₂ 0 ε₂ :=
  Set.Subset.antisymm
    (((operationalCapacityOneSidedBlind_subset_oneSidedSemiBlind
        _ _ _ _ _ _ _ _ _ _ _ _).trans
      ((operationalCapacityOneSidedSemiBlind_subset_oneSidedNonBlind
          _ _ _ _ _ _ _ _ _ _ _ _).trans
        (operationalCapacityOneSidedNonBlind_subset_delayedCSITNonBlind
          _ _ _ _ _ _ _ _ _ _ _ _))).trans
      (lemma_1_delayedCSIT_outer_bound hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1))
    (delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITBlind_of_eps1_zero
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1)

/-- **Theorem 2, Case B — semi-blind DN (`\label{THM:Capacity_Out_BIC_Delayed}`,
`main.tex:407-408`)**: when $\epsilon_1 = 0$, the one-sided semi-blind delayed-CSIT capacity region
$\mathcal{C}_{\mathrm{DN}}^{\mathrm{semi\text{-}blind}}$ equals `delayedCSITOuterRegion δ₁ δ₂ 0 ε₂`.
-/
theorem theorem_2_caseB_oneSided_semiBlindDN_capacity {δ₁ δ₂ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 =
      delayedCSITOuterRegion δ₁ δ₂ 0 ε₂ :=
  Set.Subset.antisymm
    (((operationalCapacityOneSidedSemiBlind_subset_oneSidedNonBlind
        _ _ _ _ _ _ _ _ _ _ _ _).trans
      (operationalCapacityOneSidedNonBlind_subset_delayedCSITNonBlind
        _ _ _ _ _ _ _ _ _ _ _ _)).trans
      (lemma_1_delayedCSIT_outer_bound hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1))
    (delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITSemiBlind_of_eps1_zero
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1)

/-- **Theorem 2, Case B — semi-blind DD (`\label{THM:Capacity_Out_BIC_Delayed}`,
`main.tex:407-408`)**: when $\epsilon_1 = 0$, the global semi-blind delayed-CSIT capacity region
$\mathcal{C}_{\mathrm{DD}}^{\mathrm{semi\text{-}blind}}$ equals `delayedCSITOuterRegion δ₁ δ₂ 0 ε₂`.
-/
theorem theorem_2_caseB_global_semiBlindDD_capacity {δ₁ δ₂ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITSemiBlindRx2 δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 =
      delayedCSITOuterRegion δ₁ δ₂ 0 ε₂ :=
  Set.Subset.antisymm
    ((operationalCapacityDelayedCSITSemiBlindRx2_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _).trans
      (lemma_1_delayedCSIT_outer_bound hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1))
    (delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITSemiBlindRx2_of_eps1_zero
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1)

/-- **Theorem 2, Case C (`\label{THM:Capacity_Out_BIC_Delayed}`, `main.tex:410`)**: with a
non-blind transmitter and one-sided delayed CSI (DN), the operational capacity region
$\mathcal{C}_{\mathrm{DN}}^{\mathrm{non\text{-}blind}}$ equals
`delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂` for all $\delta_1, \delta_2 \in [0, 1)$ and
$\epsilon_1, \epsilon_2 \in [0, 1]$. -/
theorem theorem_2_caseC_oneSided_nonBlindDN_capacity {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 =
      delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ :=
  Set.Subset.antisymm
    ((operationalCapacityOneSidedNonBlind_subset_delayedCSITNonBlind _ _ _ _ _ _ _ _ _ _ _ _).trans
      (lemma_1_delayedCSIT_outer_bound hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1))
    (delayedCSITOuterRegion_subset_operationalCapacityOneSidedDelayedCSITNonBlind
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

end DelayedCSITHeadline

/-! ### 3. Theorem 3 and Theorem 4 (No-CSIT Blind Capacity & Inner Bound) -/

section BlindNNHeadline

/-- **Theorem 3, Case 1 (`\label{THM:Blind}`, `main.tex:431-436`)**: when
$0 \le \delta_1 \le \delta_2 < 1$ and $\epsilon_2 \in \{0, 1\}$, the blind no-CSIT capacity region
equals the non-blind no-CSIT capacity region `nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂`. -/
theorem theorem_3_case1_blindNN_capacity {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hε₂ : ε₂ = 0 ∨ ε₂ = 1) :
    operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 =
      nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ :=
  Set.Subset.antisymm
    (((operationalCapacityNoCSITBlind_subset_semiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _).trans
      (operationalCapacityNoCSITSemiBlindRx2_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _)).trans
      (converse_operationalCapacityNoCSITNonBlind
        hδ₁0 (h12.trans_lt hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1))
    (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_of_eps2_zero_or_one
      hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 hε₂)

/-- **Theorem 3, Case 2 (`\label{THM:Blind}`, `main.tex:431-439`)**: in the symmetric setting
($\delta_1 = \delta_2 = \delta \in [0, 1)$, $\epsilon_1 = \epsilon_2 = \epsilon \in [0, 1]$), the
blind no-CSIT capacity region equals `nonBlindNNCapacityRegion δ δ ε ε`. -/
theorem theorem_3_case2_symmetric_blindNN_capacity {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    operationalCapacityNoCSITBlind δ δ ε ε
        hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1 =
      nonBlindNNCapacityRegion δ δ ε ε :=
  Set.Subset.antisymm
    (((operationalCapacityNoCSITBlind_subset_semiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _).trans
      (operationalCapacityNoCSITSemiBlindRx2_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _)).trans
      (converse_operationalCapacityNoCSITNonBlind hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1))
    (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_symmetric hδ0 hδ1 hε0 hε1)

/-- **Theorem 4 (`\label{THM:Blind-Ach}`, `main.tex:443-454`)**: when
$0 \le \delta_1 \le \delta_2 < 1$ and $\epsilon_1 = 0$ (full side-information at the stronger
receiver), the inner bound region `blindNNInnerRegion δ₁ δ₂ ε₂` is operationally achievable under
a blind no-CSIT transmitter. -/
theorem theorem_4_blindNN_inner_bound {δ₁ δ₂ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    blindNNInnerRegion δ₁ δ₂ ε₂ ⊆
      operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 :=
  blindNNInnerRegion_subset_operationalCapacityNoCSITBlind hδ₁0 h12 hδ₂1 hε₂0 hε₂1

/-- **Tightness of Theorem 4 when $\delta_1 = 0$ (`main.tex:457`)**: when $\delta_1 = 0$,
$\epsilon_1 = 0$, $0 \le \delta_2 < 1$, and $\epsilon_2 \in [0, 1]$, the blind inner bound matches
both the blind no-CSIT capacity region and the non-blind outer region. -/
theorem theorem_4_delta1_zero_tight {δ₂ ε₂ : ℝ}
    (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITBlind 0 δ₂ 0 ε₂
        le_rfl zero_le_one hδ₂0 hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 =
      blindNNInnerRegion 0 δ₂ ε₂ ∧
      blindNNInnerRegion 0 δ₂ ε₂ = nonBlindNNCapacityRegion 0 δ₂ 0 ε₂ := by
  have heq : blindNNInnerRegion 0 δ₂ ε₂ = nonBlindNNCapacityRegion 0 δ₂ 0 ε₂ := by
    rw [nonBlindNNCapacityRegion_eq_simplified_of_le hδ₂0 hδ₂1]
    exact blindNNInnerRegion_eq_nonBlindNNSimplifiedRegion_of_delta1_eq_zero δ₂ ε₂
  refine ⟨Set.Subset.antisymm ?_ (theorem_4_blindNN_inner_bound le_rfl hδ₂0 hδ₂1 hε₂0 hε₂1), heq⟩
  rw [heq]
  exact ((operationalCapacityNoCSITBlind_subset_semiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _).trans
    (operationalCapacityNoCSITSemiBlindRx2_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _)).trans
    (converse_operationalCapacityNoCSITNonBlind le_rfl zero_lt_one hδ₂0 hδ₂1
      le_rfl zero_le_one hε₂0 hε₂1)

end BlindNNHeadline

/-! ### 4. Joint Non-Vacuity Witnesses on Concrete Non-Degenerate Channels -/

section NonVacuity

/-- Non-degenerate joint witness for Theorem 1, Corollary 1, and Remark 1:
at $(\delta_1, \delta_2, \epsilon_1, \epsilon_2) = (1/3, 1/2, 2/3, 1/6)$, the interior corner
$(4/11, 5/11)$ belongs to `operationalCapacityNoCSITSemiBlindRx2` (and hence
`operationalCapacityNoCSITNonBlind`), with both rates strictly positive. -/
theorem nonvacuity_theorem_1_weaker_higher_rate :
    ((4 / 11 : ℝ), (5 / 11 : ℝ)) ∈
      operationalCapacityNoCSITSemiBlindRx2 (1 / 3) (1 / 2) (2 / 3) (1 / 6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∧
      (0 : ℝ) < 4 / 11 ∧ (0 : ℝ) < 5 / 11 := by
  rw [corollary_1_semiBlindNN_capacity_rx2_weaker (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact ⟨weaker_receiver_higher_rate_benchmark.1, by norm_num, by norm_num⟩

/-- Non-degenerate joint witness for Theorem 2, Case A (Figure 2 benchmark at $\delta = 1/2,
\epsilon = 1/2$): $(3/8, 3/8)$ belongs to `operationalCapacityDelayedCSITBlind (1/2) (1/2) (1/2)
(1/2)` and strictly beats the no-CSIT symmetric corner $(1/3, 1/3)$. -/
theorem nonvacuity_theorem_2_caseA :
    ((3 / 8 : ℝ), (3 / 8 : ℝ)) ∈
      operationalCapacityDelayedCSITBlind (1 / 2) (1 / 2) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∧
      ((3 / 8 : ℝ), (3 / 8 : ℝ)) ∉
        operationalCapacityNoCSITNonBlind (1 / 2) (1 / 2) (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rw [theorem_2_caseA_symmetric_blindDD_capacity (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    theorem_1_nonBlindNN_capacity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    nonBlindNNCapacityRegion_eq_simplified_of_le le_rfl (by norm_num)]
  constructor
  · rw [mem_delayedCSITOuterRegion_iff, betaDelayed1_def, betaDelayed2_def]; norm_num
  · rw [mem_nonBlindNNSimplifiedRegion_iff]; norm_num

/-- Non-degenerate joint witness for Theorem 2, Cases B and C: at $(\delta_1, \delta_2, \epsilon_2)
= (1/2, 1/2, 1/2)$ with $\epsilon_1 = 0$, the Case B corner $(1/2, 1/3)$ belongs to
`operationalCapacityOneSidedDelayedCSITBlind`, and at $(\delta_1, \delta_2, \epsilon_1, \epsilon_2)
= (1/3, 1/2, 1/2, 1/2)$, $(1/2, 1/3)$ belongs to
`operationalCapacityOneSidedDelayedCSITNonBlind`. -/
theorem nonvacuity_theorem_2_caseB_caseC :
    ((1 / 2 : ℝ), (1 / 3 : ℝ)) ∈
      operationalCapacityOneSidedDelayedCSITBlind (1 / 2) (1 / 2) 0 (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∧
      ((1 / 2 : ℝ), (1 / 3 : ℝ)) ∈
        operationalCapacityOneSidedDelayedCSITNonBlind (1 / 3) (1 / 2) (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rw [theorem_2_caseB_oneSided_blindDN_capacity (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    theorem_2_caseC_oneSided_nonBlindDN_capacity (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> rw [mem_delayedCSITOuterRegion_iff, betaDelayed1_def, betaDelayed2_def] <;>
    norm_num

/-- Non-degenerate joint witness for Theorem 3 and Theorem 4: at $(\delta_1, \delta_2, \epsilon_1,
\epsilon_2) = (1/4, 1/2, 0, 1/2)$, the blind inner corner $(3/4, 3/16)$ belongs to
`operationalCapacityNoCSITBlind`, while the non-blind outer corner $(3/4, 1/4)$ lies strictly
outside `blindNNInnerRegion (1/4) (1/2) (1/2)`. -/
theorem nonvacuity_theorem_4_blind_inner :
    ((3 / 4 : ℝ), (3 / 16 : ℝ)) ∈
      operationalCapacityNoCSITBlind (1 / 4) (1 / 2) 0 (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∧
      ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∉ blindNNInnerRegion (1 / 4) (1 / 2) (1 / 2) := by
  refine ⟨theorem_4_blindNN_inner_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_, ?_⟩
  · rw [mem_blindNNInnerRegion_iff]; norm_num
  · rw [mem_blindNNInnerRegion_iff]; norm_num

end NonVacuity

end Papers.arxiv_2105_00323

end
