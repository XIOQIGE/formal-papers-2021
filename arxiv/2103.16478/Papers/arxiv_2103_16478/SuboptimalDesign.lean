module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Deepak Mishra, and Ravikant Saini, "Decoding Orders for Securing Untrusted NOMA",
arXiv:2103.16478 (v1), https://arxiv.org/abs/2103.16478, published in IEEE Networking Letters,
Vol. 3, Issue 1, pp. 27-30 (January 2021), https://doi.org/10.1109/LNET.2021.3051757. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2103_16478.FavourableOrders

/-!
# Low-Complexity Suboptimal Decoding Order Policy (`arXiv:2103.16478v1`)

Formalization of Sections 4.2 and 5 (including Algorithm 1) of Sapna Thapar, Deepak Mishra, and
Ravikant Saini, *Decoding Orders for Securing Untrusted NOMA* (`arXiv:2103.16478v1`,
`Letter_Round3.tex`), covering the LPWU (`W-S`) and LPSU (`S-W`) suboptimal decoding orders, the
Algorithm 1 sorting and last-stage properties, eavesdropping SINR and secrecy-rate comparisons at
the weakest and strongest users, the exact `N = 2` coincidence of `Benchmark`, `LPWU`, `LPSU`, and
`Optimal`, and joint `C1`-feasibility on concrete physical three-user NOMA instances using the
Section 5 parameters.

## Main declarations

- **Suboptimal decoding order policy (Section 4.2, Algorithm 1)**:
  `Papers.arxiv_2103_16478.lpsuOrder`, `Papers.arxiv_2103_16478.lpwuOrder`,
  `Papers.arxiv_2103_16478.suboptimalOrder`,
  `Papers.arxiv_2103_16478.lpsuOrder_apply_last`,
  `Papers.arxiv_2103_16478.lpsuOrder_strictMonoOn`,
  `Papers.arxiv_2103_16478.lpwuOrder_apply_last`,
  `Papers.arxiv_2103_16478.lpwuOrder_strictAntiOn`,
  `Papers.arxiv_2103_16478.isLastStageDecodingOrder_lpsuOrder`,
  `Papers.arxiv_2103_16478.isLastStageDecodingOrder_lpwuOrder`,
  `Papers.arxiv_2103_16478.isLastStageDecodingOrder_suboptimalOrder`,
  `Papers.arxiv_2103_16478.decodedAfter_lpsuOrder_of_ne`,
  `Papers.arxiv_2103_16478.decodedAfter_lpwuOrder_of_ne`,
  `Papers.arxiv_2103_16478.sinr_lpwuOrder_last_lt_lpsuOrder`,
  `Papers.arxiv_2103_16478.secrecyRate_lpsuOrder_last_le_lpwuOrder`,
  `Papers.arxiv_2103_16478.DownlinkNoma.secrecyRate_lpsuOrder_last_le_lpwuOrder`,
  `Papers.arxiv_2103_16478.sinr_lpsuOrder_zero_lt_lpwuOrder`,
  `Papers.arxiv_2103_16478.secrecyRate_lpwuOrder_zero_le_lpsuOrder`,
  `Papers.arxiv_2103_16478.DownlinkNoma.secrecyRate_lpwuOrder_zero_le_lpsuOrder`,
  `Papers.arxiv_2103_16478.minSecrecyRate_lpsuOrder_le_optimal`,
  `Papers.arxiv_2103_16478.minSecrecyRate_lpwuOrder_le_optimal`,
  `Papers.arxiv_2103_16478.minSecrecyRate_suboptimalOrder_le_optimal`,
  `Papers.arxiv_2103_16478.isPhysicalNoma_of_paCoeff`.
- **Section 5 invariants and concrete physical witnesses**:
  `Papers.arxiv_2103_16478.lpsuOrder_two_eq_secureTwoUserOrder`,
  `Papers.arxiv_2103_16478.lpwuOrder_two_eq_secureTwoUserOrder`,
  `Papers.arxiv_2103_16478.suboptimalOrder_two_eq_secureTwoUserOrder`,
  `Papers.arxiv_2103_16478.benchmarkMinSecrecyRate_two`,
  `Papers.arxiv_2103_16478.two_user_schemes_eq`,
  `Papers.arxiv_2103_16478.two_user_schemes_eq_optimal`,
  `Papers.arxiv_2103_16478.section5SampleThreeUserNoma`,
  `Papers.arxiv_2103_16478.section5SampleThreeUserNoma_minSecrecyRate_lpsu_pos`,
  `Papers.arxiv_2103_16478.section5SampleThreeUserNoma_minSecrecyRate_lpwu_pos`,
  `Papers.arxiv_2103_16478.section5SampleThreeUserNoma_optimalMinSecrecyRateOn_pos`,
  `Papers.arxiv_2103_16478.sampleThreeUserNoma_minSecrecyRate_lpsu_pos`.

## Source correspondence

All references are to `Letter_Round3.tex` (`arXiv:2103.16478v1`):
- Section 4.2 (Algorithm ``, Steps 1–2): `lpsuOrder`, `lpwuOrder`,
  `suboptimalOrder`, `lpsuOrder_apply_last`, `lpsuOrder_strictMonoOn`, `lpwuOrder_apply_last`,
  `lpwuOrder_strictAntiOn`, `isLastStageDecodingOrder_lpsuOrder`,
  `isLastStageDecodingOrder_lpwuOrder`, `decodedAfter_lpsuOrder_of_ne`,
  `decodedAfter_lpwuOrder_of_ne`, `secrecyRate_lpsuOrder_last_le_lpwuOrder`,
  `DownlinkNoma.secrecyRate_lpsuOrder_last_le_lpwuOrder`,
  `secrecyRate_lpwuOrder_zero_le_lpsuOrder`,
  `DownlinkNoma.secrecyRate_lpwuOrder_zero_le_lpsuOrder`,
  `minSecrecyRate_suboptimalOrder_le_optimal`, `isPhysicalNoma_of_paCoeff`.
- Section 5 (``, ``, simulation parameters): `two_user_schemes_eq`,
  `two_user_schemes_eq_optimal`, `section5SampleThreeUserNoma`,
  `section5SampleThreeUserNoma_minSecrecyRate_lpsu_pos`,
  `section5SampleThreeUserNoma_minSecrecyRate_lpwu_pos`,
  `section5SampleThreeUserNoma_optimalMinSecrecyRateOn_pos`,
  `sampleThreeUserNoma_minSecrecyRate_lpsu_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16478

open scoped BigOperators

/-! ### Suboptimal Decoding Order Policy (Section 4.2 and Algorithm 1) -/

section SuboptimalPolicy

/-- Forward column map for the LPSU (`S-W`) decoding order of user `m`. -/
def lpsuColFun {N : ℕ} (m k : Fin N) : Fin N :=
  if h₁ : k.1 = N - 1 then m
  else if h₂ : k.1 < m.1 then ⟨k.1, lt_trans h₂ m.isLt⟩
  else ⟨k.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
    (lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) h₁)) (Nat.sub_lt (Fin.pos k) zero_lt_one)⟩

/-- Inverse column map for the LPSU (`S-W`) decoding order of user `m`. -/
def lpsuColInv {N : ℕ} (m j : Fin N) : Fin N :=
  if j = m then ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩
  else if h₂ : j.1 < m.1 then ⟨j.1, lt_trans h₂ m.isLt⟩
  else ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

private lemma lpsuColFun_last {n : ℕ} (m : Fin (n + 1)) :
    lpsuColFun m (Fin.last n) = m := by
  simp [lpsuColFun]

private lemma lpsuColFun_lt {N : ℕ} {m k : Fin N} (h₁ : k.1 ≠ N - 1) (h₂ : k.1 < m.1) :
    lpsuColFun m k = ⟨k.1, lt_trans h₂ m.isLt⟩ := by
  simp [lpsuColFun, h₁, h₂]

private lemma lpsuColFun_ge {N : ℕ} {m k : Fin N} (h₁ : k.1 ≠ N - 1) (h₂ : m.1 ≤ k.1) :
    lpsuColFun m k = ⟨k.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
      (lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) h₁)) (Nat.sub_lt (Fin.pos k) zero_lt_one)⟩ := by
  simp [lpsuColFun, h₁, Nat.not_lt_of_ge h₂]

private lemma lpsuColInv_self {N : ℕ} (m : Fin N) :
    lpsuColInv m m = ⟨N - 1, Nat.sub_lt (Fin.pos m) zero_lt_one⟩ := by
  simp [lpsuColInv]

private lemma lpsuColInv_lt {N : ℕ} {m j : Fin N} (h₂ : j.1 < m.1) :
    lpsuColInv m j = ⟨j.1, lt_trans h₂ m.isLt⟩ := by
  have hne : j ≠ m := fun h ↦ absurd (congrArg Fin.val h) h₂.ne
  simp [lpsuColInv, hne, h₂]

private lemma lpsuColInv_gt {N : ℕ} {m j : Fin N} (h₂ : m.1 < j.1) :
    lpsuColInv m j = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
  have hne : j ≠ m := fun h ↦ absurd (congrArg Fin.val h) h₂.ne'
  simp [lpsuColInv, hne, Nat.not_lt_of_gt h₂]

/-- Column permutation for the LPSU (`S-W`) decoding order of user `m`: all other users are
decoded in ascending index order across stages `0, ..., N - 2`, and user `m` decodes itself at
stage `N - 1`. -/
def lpsuCol {N : ℕ} (m : Fin N) : Equiv.Perm (Fin N) where
  toFun := lpsuColFun m
  invFun := lpsuColInv m
  left_inv k := by
    have hk := k.isLt
    have hm := m.isLt
    by_cases h₁ : k.1 = N - 1
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
      subst hn
      have hkeq : k = Fin.last n := Fin.ext h₁
      rw [hkeq, lpsuColFun_last, lpsuColInv_self]
      exact Fin.ext rfl
    · by_cases h₂ : k.1 < m.1
      · rw [lpsuColFun_lt h₁ h₂, lpsuColInv_lt (by dsimp only; exact h₂)]
      · have hmle : m.1 ≤ k.1 := Nat.le_of_not_lt h₂
        rw [lpsuColFun_ge h₁ hmle, lpsuColInv_gt (by dsimp only; omega)]
        exact Fin.ext (by dsimp only; omega)
  right_inv j := by
    have hj := j.isLt
    have hm := m.isLt
    rcases lt_trichotomy j.1 m.1 with hlt | heq | hgt
    · rw [lpsuColInv_lt hlt, lpsuColFun_lt (by dsimp only; omega) (by dsimp only; exact hlt)]
    · have hjeq : j = m := Fin.ext heq
      rw [hjeq, lpsuColInv_self]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos m).ne'
      subst hn
      exact lpsuColFun_last m
    · rw [lpsuColInv_gt hgt, lpsuColFun_ge (by dsimp only; omega) (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)

/-- Stage involution map reversing the first `N - 1` stages while fixing the last stage `N - 1`. -/
def revPrefixFun (N : ℕ) (k : Fin N) : Fin N :=
  if k.1 < N - 1 then
    ⟨N - 2 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Fin.pos k) (by decide))⟩
  else k

private lemma revPrefixFun_lt {N : ℕ} {k : Fin N} (h : k.1 < N - 1) :
    revPrefixFun N k =
      ⟨N - 2 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Fin.pos k) (by decide))⟩ := by
  simp [revPrefixFun, h]

private lemma revPrefixFun_ge {N : ℕ} {k : Fin N} (h : N - 1 ≤ k.1) :
    revPrefixFun N k = k := by
  simp [revPrefixFun, Nat.not_lt_of_ge h]

/-- Stage involution reversing the order of the first `N - 1` stages while fixing the last stage
`N - 1`. -/
def revPrefix (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := revPrefixFun N
  invFun := revPrefixFun N
  left_inv k := by
    have hk := k.isLt
    by_cases h : k.1 < N - 1
    · rw [revPrefixFun_lt h, revPrefixFun_lt (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
    · rw [revPrefixFun_ge (Nat.le_of_not_lt h), revPrefixFun_ge (Nat.le_of_not_lt h)]
  right_inv k := by
    have hk := k.isLt
    by_cases h : k.1 < N - 1
    · rw [revPrefixFun_lt h, revPrefixFun_lt (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)
    · rw [revPrefixFun_ge (Nat.le_of_not_lt h), revPrefixFun_ge (Nat.le_of_not_lt h)]

private lemma revPrefix_symm (N : ℕ) : (revPrefix N).symm = revPrefix N := rfl

private lemma lpsuCol_apply_last {n : ℕ} (m : Fin (n + 1)) :
    lpsuCol m (Fin.last n) = m :=
  lpsuColFun_last m

private lemma lpsuCol_strictMonoOn {N : ℕ} (m : Fin N) {k₁ k₂ : Fin N} (hk : k₁ < k₂)
    (hk₂ : k₂.1 < N - 1) :
    lpsuCol m k₁ < lpsuCol m k₂ := by
  have hk₁ : k₁.1 < N - 1 := lt_trans hk hk₂
  have h1 : k₁.1 ≠ N - 1 := hk₁.ne
  have h2 : k₂.1 ≠ N - 1 := hk₂.ne
  have hlt : k₁.1 < k₂.1 := hk
  change lpsuColFun m k₁ < lpsuColFun m k₂
  rw [Fin.lt_def]
  by_cases hm₁ : k₁.1 < m.1
  · rw [lpsuColFun_lt h1 hm₁]
    by_cases hm₂ : k₂.1 < m.1
    · rw [lpsuColFun_lt h2 hm₂]
      exact hlt
    · rw [lpsuColFun_ge h2 (Nat.le_of_not_lt hm₂)]
      dsimp only
      omega
  · have hm₁le : m.1 ≤ k₁.1 := Nat.le_of_not_lt hm₁
    have hm₂le : m.1 ≤ k₂.1 := le_trans hm₁le hlt.le
    rw [lpsuColFun_ge h1 hm₁le, lpsuColFun_ge h2 hm₂le]
    dsimp only
    omega

private lemma lpsuCol_symm_apply_ne_lt {N : ℕ} {m n : Fin N} (hnm : n ≠ m) :
    ((lpsuCol m).symm n).1 < N - 1 := by
  change (lpsuColInv m n).1 < N - 1
  have hm := m.isLt
  have hn := n.isLt
  have hne : n.1 ≠ m.1 := fun h ↦ hnm (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [lpsuColInv_lt hlt]
    dsimp only
    omega
  · rw [lpsuColInv_gt hgt]
    dsimp only
    omega

private lemma lpsuCol_symm_lt_iff_of_ne {N : ℕ} {m n j : Fin N} (hnm : n ≠ m) (hjm : j ≠ m) :
    (lpsuCol m).symm n < (lpsuCol m).symm j ↔ n < j := by
  change lpsuColInv m n < lpsuColInv m j ↔ n < j
  rw [Fin.lt_def, Fin.lt_def]
  have hnv : n.1 ≠ m.1 := fun h ↦ hnm (Fin.ext h)
  have hjv : j.1 ≠ m.1 := fun h ↦ hjm (Fin.ext h)
  rcases lt_or_gt_of_ne hnv with hn_lt | hn_gt <;> rcases lt_or_gt_of_ne hjv with hj_lt | hj_gt
  · rw [lpsuColInv_lt hn_lt, lpsuColInv_lt hj_lt]
  · rw [lpsuColInv_lt hn_lt, lpsuColInv_gt hj_gt]
    dsimp only
    omega
  · rw [lpsuColInv_gt hn_gt, lpsuColInv_lt hj_lt]
    dsimp only
    omega
  · rw [lpsuColInv_gt hn_gt, lpsuColInv_gt hj_gt]
    dsimp only
    omega

private lemma lpsuCol_symm_lt_self {N : ℕ} {m n : Fin N} (hnm : n ≠ m) :
    (lpsuCol m).symm n < (lpsuCol m).symm m := by
  have hm : ((lpsuCol m).symm m).1 = N - 1 := by
    change (lpsuColInv m m).1 = N - 1
    rw [lpsuColInv_self]
  rw [Fin.lt_def, hm]
  exact lpsuCol_symm_apply_ne_lt hnm

/-- Suboptimal decoding order `D̂` for the LPSU (`0 < β`) scheme: each user `m` decodes all other
users in ascending index order (strongest to weakest, `S-W`) across the first `N - 1` stages and
decodes its own signal at stage `N - 1`. -/
def lpsuOrder (N : ℕ) : DecodingOrder N := fun m ↦ lpsuCol m

/-- Definitional unfolding of `lpsuOrder`. -/
theorem lpsuOrder_def (N : ℕ) : lpsuOrder N = fun m ↦ lpsuCol m := rfl

/-- Under `lpsuOrder`, every user `m` decodes itself at the final stage `Fin.last n`. -/
@[simp, grind =]
theorem lpsuOrder_apply_last {n : ℕ} (m : Fin (n + 1)) :
    lpsuOrder (n + 1) m (Fin.last n) = m :=
  lpsuCol_apply_last m

/-- Across the first `N - 1` stages, `lpsuOrder N m` is strictly increasing (strongest to
weakest, `S-W`). -/
theorem lpsuOrder_strictMonoOn {N : ℕ} (m : Fin N) {k₁ k₂ : Fin N} (hk : k₁ < k₂)
    (hk₂ : k₂.1 < N - 1) :
    lpsuOrder N m k₁ < lpsuOrder N m k₂ :=
  lpsuCol_strictMonoOn m hk hk₂

/-- Suboptimal decoding order `D̃` for the LPWU (`β < 0`) scheme: each user `m` decodes all other
users in descending index order (weakest to strongest, `W-S`) across the first `N - 1` stages and
decodes its own signal at stage `N - 1`. -/
def lpwuOrder (N : ℕ) : DecodingOrder N := fun m ↦ lpsuCol m * revPrefix N

/-- Definitional unfolding of `lpwuOrder`. -/
theorem lpwuOrder_def (N : ℕ) : lpwuOrder N = fun m ↦ lpsuCol m * revPrefix N := rfl

/-- Under `lpwuOrder`, every user `m` decodes itself at the final stage `Fin.last n`. -/
@[simp, grind =]
theorem lpwuOrder_apply_last {n : ℕ} (m : Fin (n + 1)) :
    lpwuOrder (n + 1) m (Fin.last n) = m := by
  change (lpsuCol m * revPrefix (n + 1)) (Fin.last n) = m
  rw [Equiv.Perm.mul_apply]
  have hfix : revPrefix (n + 1) (Fin.last n) = Fin.last n :=
    revPrefixFun_ge (by simp)
  rw [hfix, lpsuCol_apply_last]

/-- Across the first `N - 1` stages, `lpwuOrder N m` is strictly decreasing (weakest to
strongest, `W-S`). -/
theorem lpwuOrder_strictAntiOn {N : ℕ} (m : Fin N) {k₁ k₂ : Fin N} (hk : k₁ < k₂)
    (hk₂ : k₂.1 < N - 1) :
    lpwuOrder N m k₂ < lpwuOrder N m k₁ := by
  have hk₁ : k₁.1 < N - 1 := lt_trans hk hk₂
  have hrev_lt : revPrefix N k₂ < revPrefix N k₁ := by
    change revPrefixFun N k₂ < revPrefixFun N k₁
    rw [Fin.lt_def, revPrefixFun_lt hk₂, revPrefixFun_lt hk₁]
    dsimp only
    have hlt : k₁.1 < k₂.1 := hk
    omega
  have hrev₁_lt : (revPrefix N k₁).1 < N - 1 := by
    change (revPrefixFun N k₁).1 < N - 1
    rw [revPrefixFun_lt hk₁]
    dsimp only
    omega
  change lpsuCol m (revPrefix N k₂) < lpsuCol m (revPrefix N k₁)
  exact lpsuCol_strictMonoOn m hrev_lt hrev₁_lt

/-- Algorithm 1 suboptimal decoding order policy as a function of `N` and power-allocation exponent
`β`: `lpwuOrder N` for `β < 0`, and `lpsuOrder N` otherwise. -/
noncomputable def suboptimalOrder (N : ℕ) (β : ℝ) : DecodingOrder N :=
  if β < 0 then lpwuOrder N else lpsuOrder N

/-- Definitional unfolding of `suboptimalOrder`. -/
theorem suboptimalOrder_def (N : ℕ) (β : ℝ) :
    suboptimalOrder N β = if β < 0 then lpwuOrder N else lpsuOrder N := rfl

/-- For `β < 0` (LPWU), `suboptimalOrder N β` equals `lpwuOrder N`. -/
theorem suboptimalOrder_of_neg {N : ℕ} {β : ℝ} (hβ : β < 0) :
    suboptimalOrder N β = lpwuOrder N := by
  simp [suboptimalOrder_def, hβ]

/-- For `0 < β` (LPSU), `suboptimalOrder N β` equals `lpsuOrder N`. -/
theorem suboptimalOrder_of_pos {N : ℕ} {β : ℝ} (hβ : 0 < β) :
    suboptimalOrder N β = lpsuOrder N := by
  simp [suboptimalOrder_def, not_lt_of_gt hβ]

/-- Under `lpsuOrder`, every user decodes itself at the last stage. -/
theorem isLastStageDecodingOrder_lpsuOrder (N : ℕ) :
    IsLastStageDecodingOrder (lpsuOrder N) := by
  rcases N with _ | n
  · intro m
    exact Fin.elim0 m
  · rw [isLastStageDecodingOrder_iff_apply_last]
    exact lpsuOrder_apply_last

/-- `lpsuOrder N` belongs to `favourableDecodingOrderSet N`. -/
theorem lpsuOrder_mem_favourableDecodingOrderSet (N : ℕ) :
    lpsuOrder N ∈ favourableDecodingOrderSet N :=
  (mem_favourableDecodingOrderSet_iff _).mpr (isLastStageDecodingOrder_lpsuOrder N)

/-- `lpsuOrder N` belongs to `secureDecodingOrderSet N`. -/
theorem lpsuOrder_mem_secureDecodingOrderSet (N : ℕ) :
    lpsuOrder N ∈ secureDecodingOrderSet N :=
  favourableDecodingOrderSet_subset_secureDecodingOrderSet N
    (lpsuOrder_mem_favourableDecodingOrderSet N)

/-- Under `lpwuOrder`, every user decodes itself at the last stage. -/
theorem isLastStageDecodingOrder_lpwuOrder (N : ℕ) :
    IsLastStageDecodingOrder (lpwuOrder N) := by
  rcases N with _ | n
  · intro m
    exact Fin.elim0 m
  · rw [isLastStageDecodingOrder_iff_apply_last]
    exact lpwuOrder_apply_last

/-- `lpwuOrder N` belongs to `favourableDecodingOrderSet N`. -/
theorem lpwuOrder_mem_favourableDecodingOrderSet (N : ℕ) :
    lpwuOrder N ∈ favourableDecodingOrderSet N :=
  (mem_favourableDecodingOrderSet_iff _).mpr (isLastStageDecodingOrder_lpwuOrder N)

/-- `lpwuOrder N` belongs to `secureDecodingOrderSet N`. -/
theorem lpwuOrder_mem_secureDecodingOrderSet (N : ℕ) :
    lpwuOrder N ∈ secureDecodingOrderSet N :=
  favourableDecodingOrderSet_subset_secureDecodingOrderSet N
    (lpwuOrder_mem_favourableDecodingOrderSet N)

/-- `suboptimalOrder N β` is always a last-stage decoding order. -/
theorem isLastStageDecodingOrder_suboptimalOrder (N : ℕ) (β : ℝ) :
    IsLastStageDecodingOrder (suboptimalOrder N β) := by
  rw [suboptimalOrder_def]
  split_ifs
  · exact isLastStageDecodingOrder_lpwuOrder N
  · exact isLastStageDecodingOrder_lpsuOrder N

/-- `suboptimalOrder N β` always belongs to `favourableDecodingOrderSet N`. -/
theorem suboptimalOrder_mem_favourableDecodingOrderSet (N : ℕ) (β : ℝ) :
    suboptimalOrder N β ∈ favourableDecodingOrderSet N :=
  (mem_favourableDecodingOrderSet_iff _).mpr (isLastStageDecodingOrder_suboptimalOrder N β)

/-- `suboptimalOrder N β` always belongs to `secureDecodingOrderSet N`. -/
theorem suboptimalOrder_mem_secureDecodingOrderSet (N : ℕ) (β : ℝ) :
    suboptimalOrder N β ∈ secureDecodingOrderSet N :=
  favourableDecodingOrderSet_subset_secureDecodingOrderSet N
    (suboptimalOrder_mem_favourableDecodingOrderSet N β)

/-- Exact characterization of `decodedAfter` for an eavesdropper `m ≠ n` under `lpsuOrder`: user `m`
decodes `m` and every user weaker than `n` (`n < j`) after `n`. -/
theorem decodedAfter_lpsuOrder_of_ne {N : ℕ} {m n : Fin N} (hnm : n ≠ m) :
    decodedAfter (lpsuOrder N m) n = insert m (Finset.Ioi n) := by
  ext j
  rw [mem_decodedAfter_iff, Finset.mem_insert, Finset.mem_Ioi, lpsuOrder_def]
  by_cases hjm : j = m
  · subst hjm
    simp [lpsuCol_symm_lt_self hnm]
  · simp [hjm, lpsuCol_symm_lt_iff_of_ne hnm hjm]

/-- Exact characterization of `decodedAfter` for an eavesdropper `m ≠ n` under `lpwuOrder`: user `m`
decodes `m` and every user stronger than `n` (`j < n`) after `n`. -/
theorem decodedAfter_lpwuOrder_of_ne {N : ℕ} {m n : Fin N} (hnm : n ≠ m) :
    decodedAfter (lpwuOrder N m) n = insert m (Finset.Iio n) := by
  have hsymm : ∀ x, (lpwuOrder N m).symm x = revPrefix N ((lpsuCol m).symm x) := by
    intro x
    have hlp : lpwuOrder N m = lpsuCol m * revPrefix N := rfl
    rw [hlp, Equiv.Perm.mul_def, Equiv.symm_trans_apply, revPrefix_symm]
  ext j
  rw [mem_decodedAfter_iff, Finset.mem_insert, Finset.mem_Iio, hsymm n, hsymm j]
  have hn_lt : ((lpsuCol m).symm n).1 < N - 1 := lpsuCol_symm_apply_ne_lt hnm
  by_cases hjm : j = m
  · have hm_val : (lpsuCol m).symm m = ⟨N - 1, Nat.sub_lt (Fin.pos m) zero_lt_one⟩ := by
      change lpsuColInv m m = _
      exact lpsuColInv_self m
    have hfix :
        revPrefix N ((lpsuCol m).symm m) = ⟨N - 1, Nat.sub_lt (Fin.pos m) zero_lt_one⟩ := by
      rw [hm_val]
      exact revPrefixFun_ge (le_refl (N - 1))
    have hlt_last :
        revPrefix N ((lpsuCol m).symm n) < ⟨N - 1, Nat.sub_lt (Fin.pos m) zero_lt_one⟩ := by
      change (revPrefixFun N ((lpsuCol m).symm n)).1 < N - 1
      rw [revPrefixFun_lt hn_lt]
      dsimp only
      omega
    simp [hjm, hfix, hlt_last]
  · have hj_lt : ((lpsuCol m).symm j).1 < N - 1 := lpsuCol_symm_apply_ne_lt hjm
    have hrev : revPrefix N ((lpsuCol m).symm n) < revPrefix N ((lpsuCol m).symm j) ↔
        (lpsuCol m).symm j < (lpsuCol m).symm n := by
      change (revPrefixFun N ((lpsuCol m).symm n)).1 < (revPrefixFun N ((lpsuCol m).symm j)).1 ↔
        ((lpsuCol m).symm j).1 < ((lpsuCol m).symm n).1
      rw [revPrefixFun_lt hn_lt, revPrefixFun_lt hj_lt]
      dsimp only
      omega
    rw [hrev, lpsuCol_symm_lt_iff_of_ne hjm hnm]
    simp [hjm]

private lemma interferenceFactor_eq_sic_sum_add_sub {N : ℕ} (α : Fin N → ℝ) (ζ : ℝ)
    (d : Equiv.Perm (Fin N)) (n : Fin N) :
    interferenceFactor α ζ d n =
      ζ * (∑ i ∈ Finset.univ.erase n, α i) + (1 - ζ) * (∑ j ∈ decodedAfter d n, α j) := by
  rw [interferenceFactor_def]
  have hunion :
      ∑ i ∈ Finset.univ.erase n, α i =
        (∑ i ∈ decodedBefore d n, α i) + ∑ j ∈ decodedAfter d n, α j := by
    rw [← decodedBefore_union_decodedAfter d n,
      Finset.sum_union (disjoint_decodedBefore_decodedAfter d n)]
  rw [hunion]
  ring

private lemma sinr_lt_of_interference_lt_local {N : ℕ} {g α : Fin N → ℝ} {ζ ρₜ : ℝ}
    {d₁ d₂ : Equiv.Perm (Fin N)} {n m : Fin N} (hgm : 0 < g m) (hαn : 0 < α n)
    (hI₁ : 0 ≤ interferenceFactor α ζ d₁ n)
    (hI : interferenceFactor α ζ d₁ n < interferenceFactor α ζ d₂ n) (hρ : 0 < ρₜ) :
    (α n * g m) / (interferenceFactor α ζ d₂ n * g m + 1 / ρₜ) <
      (α n * g m) / (interferenceFactor α ζ d₁ n * g m + 1 / ρₜ) := by
  have hden₁ : 0 < interferenceFactor α ζ d₁ n * g m + 1 / ρₜ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hI₁ hgm.le) (one_div_pos.mpr hρ)
  have hlt : interferenceFactor α ζ d₁ n * g m + 1 / ρₜ <
      interferenceFactor α ζ d₂ n * g m + 1 / ρₜ := by
    nlinarith
  exact div_lt_div_of_pos_left (mul_pos hαn hgm) hden₁ hlt

/-- For the weakest user `Fin.last (n + 2)` when `3 ≤ n + 3` and `ζ < 1`, `lpwuOrder` places
every other user after `Fin.last (n + 2)` at eavesdropper `m < Fin.last (n + 2)`, yielding
strictly smaller eavesdropping SINR than `lpsuOrder`. -/
theorem sinr_lpwuOrder_last_lt_lpsuOrder {n : ℕ} {g α : Fin (n + 3) → ℝ} {ζ ρₜ : ℝ}
    {m : Fin (n + 3)} (hm : m < Fin.last (n + 2)) (hg : ∀ k, 0 < g k) (hα : ∀ k, 0 < α k)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ (lpwuOrder (n + 3)) (Fin.last (n + 2)) m <
      sinr g α ζ ρₜ (lpsuOrder (n + 3)) (Fin.last (n + 2)) m := by
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα k).le
  let w : Fin (n + 3) := Fin.last (n + 2)
  have hwm : w ≠ m := hm.ne'
  have hsub_lpsu : decodedAfter (lpsuOrder (n + 3) m) w = {m} := by
    rw [decodedAfter_lpsuOrder_of_ne hwm]
    ext x
    simp [w, Fin.le_last, not_lt_of_ge]
  have hsub_lpwu : decodedAfter (lpwuOrder (n + 3) m) w = Finset.univ.erase w := by
    rw [decodedAfter_lpwuOrder_of_ne hwm]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | hx)
      · exact hm.ne
      · exact hx.ne
    · intro hxw
      exact Or.inr (Fin.lt_last_iff_ne_last.mpr hxw)
  have hI_lt : interferenceFactor α ζ (lpsuOrder (n + 3) m) w <
      interferenceFactor α ζ (lpwuOrder (n + 3) m) w := by
    rw [interferenceFactor_eq_sic_sum_add_sub, interferenceFactor_eq_sic_sum_add_sub,
      hsub_lpsu, hsub_lpwu]
    let k₀ : Fin (n + 3) := if m.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk₀_val : k₀.1 = if m.1 = 0 then 1 else 0 := by
      dsimp [k₀]
      split_ifs <;> rfl
    have hk₀_mem : k₀ ∈ (Finset.univ.erase w).erase m := by
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ k₀⟩
      · intro heq
        have hv : k₀.1 = m.1 := congrArg Fin.val heq
        rw [hk₀_val] at hv
        split_ifs at hv <;> omega
      · intro heq
        have hv : k₀.1 = w.1 := congrArg Fin.val heq
        rw [hk₀_val] at hv
        change (if m.1 = 0 then 1 else 0) = (Fin.last (n + 2)).1 at hv
        rw [Fin.val_last] at hv
        by_cases hm0 : m.1 = 0 <;> simp [hm0] at hv
    have hm_mem : m ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hm.ne, Finset.mem_univ m⟩
    have hsum_lt :
        ∑ j ∈ ({m} : Finset (Fin (n + 3))), α j < ∑ j ∈ Finset.univ.erase w, α j := by
      rw [Finset.sum_singleton, ← Finset.add_sum_erase (Finset.univ.erase w) α hm_mem]
      have hrem : 0 < ∑ j ∈ (Finset.univ.erase w).erase m, α j :=
        Finset.sum_pos (fun j _ ↦ hα j) ⟨k₀, hk₀_mem⟩
      linarith
    have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
    nlinarith
  rw [sinr_def, sinr_def]
  exact sinr_lt_of_interference_lt_local (hg m) (hα w)
    (interferenceFactor_nonneg hα0 hζ0 _ w) hI_lt hρ

/-- For `3 ≤ n + 3` and `ζ < 1`, the weakest user achieves at least as high a secrecy rate under
`lpwuOrder` as under `lpsuOrder`. -/
theorem secrecyRate_lpsuOrder_last_le_lpwuOrder {n : ℕ} {g α : Fin (n + 3) → ℝ} {ζ ρₜ : ℝ}
    (hg : ∀ k, 0 < g k) (hα : ∀ k, 0 < α k) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hρ : 0 < ρₜ) :
    secrecyRate g α ζ ρₜ (lpsuOrder (n + 3)) (Fin.last (n + 2)) ≤
      secrecyRate g α ζ ρₜ (lpwuOrder (n + 3)) (Fin.last (n + 2)) := by
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ (hg k).le
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα k).le
  have hself : dataRate g α ζ ρₜ (lpsuOrder (n + 3)) (Fin.last (n + 2)) (Fin.last (n + 2)) =
      dataRate g α ζ ρₜ (lpwuOrder (n + 3)) (Fin.last (n + 2)) (Fin.last (n + 2)) := by
    rw [dataRate_def, dataRate_def, sinr_def, sinr_def,
      interferenceFactor_eq_of_isLastStage (isLastStageDecodingOrder_lpsuOrder (n + 3)),
      interferenceFactor_eq_of_isLastStage (isLastStageDecodingOrder_lpwuOrder (n + 3))]
  have hmax : maxEavesdropperRate g α ζ ρₜ (lpwuOrder (n + 3)) (Fin.last (n + 2)) <
      maxEavesdropperRate g α ζ ρₜ (lpsuOrder (n + 3)) (Fin.last (n + 2)) := by
    rw [maxEavesdropperRate_eq_sup' (by omega), maxEavesdropperRate_eq_sup' (by omega),
      Finset.sup'_lt_iff]
    intro m hm
    have hlt_last : m < Fin.last (n + 2) :=
      Fin.lt_last_iff_ne_last.mpr (Finset.mem_erase.mp hm).1
    have hrate :
        dataRate g α ζ ρₜ (lpwuOrder (n + 3)) (Fin.last (n + 2)) m <
          dataRate g α ζ ρₜ (lpsuOrder (n + 3)) (Fin.last (n + 2)) m := by
      rw [dataRate_lt_dataRate_iff (sinr_nonneg hg0 hα0 hζ0 hρ.le _ _ _)
        (sinr_nonneg hg0 hα0 hζ0 hρ.le _ _ _)]
      exact sinr_lpwuOrder_last_lt_lpsuOrder hlt_last hg hα hζ0 hζ1 hρ
    exact hrate.trans_le (Finset.le_sup'
      (fun k ↦ dataRate g α ζ ρₜ (lpsuOrder (n + 3)) (Fin.last (n + 2)) k) hm)
  rw [secrecyRate_def, secrecyRate_def, hself]
  exact max_le_max_left 0 (sub_le_sub_left hmax.le _)

/-- In any physical `DownlinkNoma` configuration with `3 ≤ n + 3` and `ζ < 1`, the weakest user
achieves at least as high a secrecy rate under `lpwuOrder` as under `lpsuOrder`. -/
theorem DownlinkNoma.secrecyRate_lpsuOrder_last_le_lpwuOrder {n : ℕ} (C : DownlinkNoma (n + 3))
    [IsPhysicalNoma C] (hζ : C.sicFactor < 1) :
    C.secrecyRate (lpsuOrder (n + 3)) (Fin.last (n + 2)) ≤
      C.secrecyRate (lpwuOrder (n + 3)) (Fin.last (n + 2)) := by
  rw [DownlinkNoma.secrecyRate_def, DownlinkNoma.secrecyRate_def]
  exact Papers.arxiv_2103_16478.secrecyRate_lpsuOrder_last_le_lpwuOrder
    (IsPhysicalNoma.gainSq_pos C) (IsPhysicalNoma.powerAlloc_pos (C := C))
    IsPhysicalNoma.sicFactor_nonneg hζ (IsPhysicalNoma.snr_pos C)

/-- Symmetrically, for the strongest user `0` when `3 ≤ n + 3` and `ζ < 1`, `lpsuOrder` yields
strictly smaller eavesdropping SINR than `lpwuOrder`. -/
theorem sinr_lpsuOrder_zero_lt_lpwuOrder {n : ℕ} {g α : Fin (n + 3) → ℝ} {ζ ρₜ : ℝ}
    {m : Fin (n + 3)} (hm : (0 : Fin (n + 3)) < m) (hg : ∀ k, 0 < g k) (hα : ∀ k, 0 < α k)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hρ : 0 < ρₜ) :
    sinr g α ζ ρₜ (lpsuOrder (n + 3)) 0 m < sinr g α ζ ρₜ (lpwuOrder (n + 3)) 0 m := by
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα k).le
  have h0m : (0 : Fin (n + 3)) ≠ m := hm.ne
  have hsub_lpwu : decodedAfter (lpwuOrder (n + 3) m) 0 = {m} := by
    rw [decodedAfter_lpwuOrder_of_ne h0m]
    ext x
    simp
  have hsub_lpsu : decodedAfter (lpsuOrder (n + 3) m) 0 = Finset.univ.erase 0 := by
    rw [decodedAfter_lpsuOrder_of_ne h0m]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | hx)
      · exact hm.ne'
      · exact hx.ne'
    · intro hx0
      exact Or.inr (Fin.pos_iff_ne_zero.mpr hx0)
  have hI_lt : interferenceFactor α ζ (lpwuOrder (n + 3) m) 0 <
      interferenceFactor α ζ (lpsuOrder (n + 3) m) 0 := by
    rw [interferenceFactor_eq_sic_sum_add_sub, interferenceFactor_eq_sic_sum_add_sub,
      hsub_lpwu, hsub_lpsu]
    let k₀ : Fin (n + 3) := if m.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hk₀_val : k₀.1 = if m.1 = 1 then 2 else 1 := by
      dsimp [k₀]
      split_ifs <;> rfl
    have hk₀_mem : k₀ ∈ (Finset.univ.erase (0 : Fin (n + 3))).erase m := by
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ k₀⟩
      · intro heq
        have hv : k₀.1 = m.1 := congrArg Fin.val heq
        rw [hk₀_val] at hv
        split_ifs at hv <;> omega
      · intro heq
        have hv : k₀.1 = 0 := congrArg Fin.val heq
        rw [hk₀_val] at hv
        split_ifs at hv
    have hm_mem : m ∈ Finset.univ.erase (0 : Fin (n + 3)) :=
      Finset.mem_erase.mpr ⟨hm.ne', Finset.mem_univ m⟩
    have hsum_lt :
        ∑ j ∈ ({m} : Finset (Fin (n + 3))), α j <
          ∑ j ∈ Finset.univ.erase (0 : Fin (n + 3)), α j := by
      rw [Finset.sum_singleton,
        ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (n + 3))) α hm_mem]
      have hrem : 0 < ∑ j ∈ (Finset.univ.erase (0 : Fin (n + 3))).erase m, α j :=
        Finset.sum_pos (fun j _ ↦ hα j) ⟨k₀, hk₀_mem⟩
      linarith
    have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
    nlinarith
  rw [sinr_def, sinr_def]
  exact sinr_lt_of_interference_lt_local (hg m) (hα 0)
    (interferenceFactor_nonneg hα0 hζ0 _ 0) hI_lt hρ

/-- Symmetrically, for `3 ≤ n + 3` and `ζ < 1`, the strongest user achieves at least as high a
secrecy rate under `lpsuOrder` as under `lpwuOrder`. -/
theorem secrecyRate_lpwuOrder_zero_le_lpsuOrder {n : ℕ} {g α : Fin (n + 3) → ℝ} {ζ ρₜ : ℝ}
    (hg : ∀ k, 0 < g k) (hα : ∀ k, 0 < α k) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hρ : 0 < ρₜ) :
    secrecyRate g α ζ ρₜ (lpwuOrder (n + 3)) 0 ≤
      secrecyRate g α ζ ρₜ (lpsuOrder (n + 3)) 0 := by
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ (hg k).le
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ (hα k).le
  have hself : dataRate g α ζ ρₜ (lpwuOrder (n + 3)) 0 0 =
      dataRate g α ζ ρₜ (lpsuOrder (n + 3)) 0 0 := by
    rw [dataRate_def, dataRate_def, sinr_def, sinr_def,
      interferenceFactor_eq_of_isLastStage (isLastStageDecodingOrder_lpwuOrder (n + 3)),
      interferenceFactor_eq_of_isLastStage (isLastStageDecodingOrder_lpsuOrder (n + 3))]
  have hmax : maxEavesdropperRate g α ζ ρₜ (lpsuOrder (n + 3)) 0 <
      maxEavesdropperRate g α ζ ρₜ (lpwuOrder (n + 3)) 0 := by
    rw [maxEavesdropperRate_eq_sup' (by omega), maxEavesdropperRate_eq_sup' (by omega),
      Finset.sup'_lt_iff]
    intro m hm
    have h0lt : (0 : Fin (n + 3)) < m :=
      Fin.pos_iff_ne_zero.mpr (Finset.mem_erase.mp hm).1
    have hrate :
        dataRate g α ζ ρₜ (lpsuOrder (n + 3)) 0 m <
          dataRate g α ζ ρₜ (lpwuOrder (n + 3)) 0 m := by
      rw [dataRate_lt_dataRate_iff (sinr_nonneg hg0 hα0 hζ0 hρ.le _ _ _)
        (sinr_nonneg hg0 hα0 hζ0 hρ.le _ _ _)]
      exact sinr_lpsuOrder_zero_lt_lpwuOrder h0lt hg hα hζ0 hζ1 hρ
    exact hrate.trans_le (Finset.le_sup'
      (fun k ↦ dataRate g α ζ ρₜ (lpwuOrder (n + 3)) 0 k) hm)
  rw [secrecyRate_def, secrecyRate_def, hself]
  exact max_le_max_left 0 (sub_le_sub_left hmax.le _)

/-- In any physical `DownlinkNoma` configuration with `3 ≤ n + 3` and `ζ < 1`, the strongest user
achieves at least as high a secrecy rate under `lpsuOrder` as under `lpwuOrder`. -/
theorem DownlinkNoma.secrecyRate_lpwuOrder_zero_le_lpsuOrder {n : ℕ} (C : DownlinkNoma (n + 3))
    [IsPhysicalNoma C] (hζ : C.sicFactor < 1) :
    C.secrecyRate (lpwuOrder (n + 3)) 0 ≤ C.secrecyRate (lpsuOrder (n + 3)) 0 := by
  rw [DownlinkNoma.secrecyRate_def, DownlinkNoma.secrecyRate_def]
  exact Papers.arxiv_2103_16478.secrecyRate_lpwuOrder_zero_le_lpsuOrder
    (IsPhysicalNoma.gainSq_pos C) (IsPhysicalNoma.powerAlloc_pos (C := C))
    IsPhysicalNoma.sicFactor_nonneg hζ (IsPhysicalNoma.snr_pos C)

/-- Whenever `lpsuOrder N` is `C1`-feasible, its minimum secrecy rate is bounded above by the
optimal minimum secrecy rate over `favourableDecodingOrderSet N`. -/
theorem minSecrecyRate_lpsuOrder_le_optimal {N : ℕ} (C : DownlinkNoma N)
    (hC1 : ∀ n, 0 < C.secrecyRate (lpsuOrder N) n) :
    C.minSecrecyRate (lpsuOrder N) ≤
      optimalMinSecrecyRateOn C (favourableDecodingOrderSet N) :=
  minSecrecyRate_le_optimalMinSecrecyRateOn C (lpsuOrder_mem_favourableDecodingOrderSet N) hC1

/-- Whenever `lpwuOrder N` is `C1`-feasible, its minimum secrecy rate is bounded above by the
optimal minimum secrecy rate over `favourableDecodingOrderSet N`. -/
theorem minSecrecyRate_lpwuOrder_le_optimal {N : ℕ} (C : DownlinkNoma N)
    (hC1 : ∀ n, 0 < C.secrecyRate (lpwuOrder N) n) :
    C.minSecrecyRate (lpwuOrder N) ≤
      optimalMinSecrecyRateOn C (favourableDecodingOrderSet N) :=
  minSecrecyRate_le_optimalMinSecrecyRateOn C (lpwuOrder_mem_favourableDecodingOrderSet N) hC1

/-- Whenever `suboptimalOrder N β` is `C1`-feasible, its minimum secrecy rate is bounded above by
the optimal minimum secrecy rate over `favourableDecodingOrderSet N`. -/
theorem minSecrecyRate_suboptimalOrder_le_optimal {N : ℕ} (C : DownlinkNoma N) (β : ℝ)
    (hC1 : ∀ n, 0 < C.secrecyRate (suboptimalOrder N β) n) :
    C.minSecrecyRate (suboptimalOrder N β) ≤
      optimalMinSecrecyRateOn C (favourableDecodingOrderSet N) :=
  minSecrecyRate_le_optimalMinSecrecyRateOn C
    (suboptimalOrder_mem_favourableDecodingOrderSet N β) hC1

/-- Any `N`-user (`0 < N`) downlink NOMA system with strictly positive, strictly antitone channel
power gains `‖h n‖ ^ 2`, positive transmit power `Pₜ`, positive noise variance `σ²`, residual SIC
factor `0 ≤ ζ ≤ 1`, and Section 4.2 parametric power allocation `paCoeff (fun n ↦ ‖h n‖ ^ 2) β`
satisfies `IsPhysicalNoma`. -/
theorem isPhysicalNoma_of_paCoeff {N : ℕ} (hN : 0 < N) (h : Fin N → ℂ)
    (hh_pos : ∀ n, 0 < ‖h n‖ ^ 2) (hh_anti : StrictAnti (fun n ↦ ‖h n‖ ^ 2))
    {Pₜ σSq ζ : ℝ} (hP : 0 < Pₜ) (hσ : 0 < σSq) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (β : ℝ) :
    IsPhysicalNoma
      { channelGain := h
        powerAlloc := paCoeff (fun n ↦ ‖h n‖ ^ 2) β
        txPower := Pₜ
        noiseVar := σSq
        sicFactor := ζ } where
  channelGain_gainSq_strictAnti := hh_anti
  channelGain_ne_zero n hz := by
    change h n = 0 at hz
    have hpos := hh_pos n
    rw [hz, norm_zero] at hpos
    norm_num at hpos
  powerAlloc_pos n := paCoeff_pos hh_pos β n
  powerAlloc_sum := sum_paCoeff_eq_one hN hh_pos β
  txPower_pos := hP
  noiseVar_pos := hσ
  sicFactor_nonneg := hζ0
  sicFactor_le_one := hζ1

end SuboptimalPolicy

/-! ### Section 5 Invariants and Concrete Physical Witnesses -/

section Section5

/-- For two users, `lpsuOrder 2` coincides with `secureTwoUserOrder`. -/
theorem lpsuOrder_two_eq_secureTwoUserOrder : lpsuOrder 2 = secureTwoUserOrder := by
  ext m k
  fin_cases m <;> fin_cases k <;> rfl

/-- For two users, `lpwuOrder 2` coincides with `secureTwoUserOrder`. -/
theorem lpwuOrder_two_eq_secureTwoUserOrder : lpwuOrder 2 = secureTwoUserOrder := by
  ext m k
  fin_cases m <;> fin_cases k <;> rfl

/-- For two users and any power-allocation exponent `β`, `suboptimalOrder 2 β` coincides with
`secureTwoUserOrder`. -/
theorem suboptimalOrder_two_eq_secureTwoUserOrder (β : ℝ) :
    suboptimalOrder 2 β = secureTwoUserOrder := by
  rw [suboptimalOrder_def]
  split_ifs
  · exact lpwuOrder_two_eq_secureTwoUserOrder
  · exact lpsuOrder_two_eq_secureTwoUserOrder

/-- For any two-user configuration `C`, the benchmark average over `secureDecodingOrderSet 2`
equals `C.minSecrecyRate secureTwoUserOrder`. -/
theorem benchmarkMinSecrecyRate_two (C : DownlinkNoma 2) :
    benchmarkMinSecrecyRate C = C.minSecrecyRate secureTwoUserOrder := by
  rw [benchmarkMinSecrecyRate_def, secureDecodingOrderSet_two_eq]
  simp

/-- Section 5 invariance for `N = 2`: for every `DownlinkNoma 2` configuration `C` and every
`β : ℝ`, `Benchmark`, `LPWU`, `LPSU`, and `suboptimalOrder 2 β` yield identical minimum secrecy
rates. -/
theorem two_user_schemes_eq (C : DownlinkNoma 2) (β : ℝ) :
    benchmarkMinSecrecyRate C = C.minSecrecyRate (lpwuOrder 2) ∧
      C.minSecrecyRate (lpwuOrder 2) = C.minSecrecyRate (lpsuOrder 2) ∧
      C.minSecrecyRate (lpsuOrder 2) = C.minSecrecyRate (suboptimalOrder 2 β) := by
  rw [benchmarkMinSecrecyRate_two, lpwuOrder_two_eq_secureTwoUserOrder,
    lpsuOrder_two_eq_secureTwoUserOrder, suboptimalOrder_two_eq_secureTwoUserOrder]
  exact ⟨rfl, rfl, rfl⟩

/-- When `secureTwoUserOrder` satisfies `C1` (`∀ n, 0 < C.secrecyRate secureTwoUserOrder n`), all
plotted schemes (`Benchmark`, `LPWU`, `LPSU`, `Optimal`) coincide identically for `N = 2`. -/
theorem two_user_schemes_eq_optimal (C : DownlinkNoma 2)
    (hC1 : ∀ n, 0 < C.secrecyRate secureTwoUserOrder n) (β : ℝ) :
    benchmarkMinSecrecyRate C = C.minSecrecyRate (lpwuOrder 2) ∧
      C.minSecrecyRate (lpwuOrder 2) = C.minSecrecyRate (lpsuOrder 2) ∧
      C.minSecrecyRate (lpsuOrder 2) = C.minSecrecyRate (suboptimalOrder 2 β) ∧
      C.minSecrecyRate (suboptimalOrder 2 β) =
        optimalMinSecrecyRateOn C (secureDecodingOrderSet 2) ∧
      optimalMinSecrecyRateOn C (secureDecodingOrderSet 2) =
        optimalMinSecrecyRateOn C (favourableDecodingOrderSet 2) := by
  have hopt_S : optimalMinSecrecyRateOn C (secureDecodingOrderSet 2) =
      C.minSecrecyRate secureTwoUserOrder := by
    have hmem : secureTwoUserOrder ∈ feasibleOrderSet C (secureDecodingOrderSet 2) :=
      mem_feasibleOrderSet_iff.mpr
        ⟨(mem_secureDecodingOrderSet_iff _).mpr isSecureDecodingOrder_secureTwoUserOrder, hC1⟩
    have hne : (feasibleOrderSet C (secureDecodingOrderSet 2)).Nonempty :=
      ⟨secureTwoUserOrder, hmem⟩
    have hsub : feasibleOrderSet C (secureDecodingOrderSet 2) = {secureTwoUserOrder} := by
      ext D
      rw [mem_feasibleOrderSet_iff, secureDecodingOrderSet_two_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hC1⟩⟩
    rw [optimalMinSecrecyRateOn_def, dite_eq_left_of_eq_true (eq_true hne)]
    simp [hsub]
  have hopt_L : optimalMinSecrecyRateOn C (favourableDecodingOrderSet 2) =
      optimalMinSecrecyRateOn C (secureDecodingOrderSet 2) := by
    rw [favourableDecodingOrderSet_eq_secureDecodingOrderSet_two]
  rw [benchmarkMinSecrecyRate_two, lpwuOrder_two_eq_secureTwoUserOrder,
    lpsuOrder_two_eq_secureTwoUserOrder, suboptimalOrder_two_eq_secureTwoUserOrder, hopt_S,
    hopt_L, hopt_S]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete three-user `DownlinkNoma` instance using the Section 5 parameters (`Lc = 1`, `e = 3`,
`ζ = 0.1`, `Pt = 0.01` W (`10` dBm), `σ² = 10 ^ (-12)` W (`-90` dBm), `β = 1` LPSU) and user
distances `10`, `20`, `40` m inside the `500` m × `500` m square field. -/
noncomputable def section5SampleThreeUserNoma : DownlinkNoma 3 where
  channelGain n :=
    (Real.sqrt (pathLossMean 1 3 (if n.1 = 0 then 10 else if n.1 = 1 then 20 else 40)) : ℂ)
  powerAlloc := paCoeff
    (fun n : Fin 3 ↦ pathLossMean 1 3 (if n.1 = 0 then 10 else if n.1 = 1 then 20 else 40)) 1
  txPower := 1 / 100
  noiseVar := (10 : ℝ) ^ (-12 : ℤ)
  sicFactor := 1 / 10

private lemma section5Sample_dist_pos (n : Fin 3) :
    0 < (if n.1 = 0 then (10 : ℝ) else if n.1 = 1 then 20 else 40) := by
  fin_cases n <;> norm_num

private lemma section5Sample_pathLoss_val (n : Fin 3) :
    pathLossMean 1 3 (if n.1 = 0 then 10 else if n.1 = 1 then 20 else 40) =
      if n.1 = 0 then 1 / 1000 else if n.1 = 1 then 1 / 8000 else 1 / 64000 := by
  rw [pathLossMean_def]
  fin_cases n <;> norm_num

private lemma section5Sample_gainSq (n : Fin 3) :
    section5SampleThreeUserNoma.gainSq n =
      if n.1 = 0 then 1 / 1000 else if n.1 = 1 then 1 / 8000 else 1 / 64000 := by
  rw [DownlinkNoma.gainSq_def]
  change ‖(Real.sqrt (pathLossMean 1 3
    (if n.1 = 0 then 10 else if n.1 = 1 then 20 else 40)) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (pathLossMean_pos (by norm_num) (section5Sample_dist_pos n)).le,
    section5Sample_pathLoss_val]

private lemma section5Sample_powerAlloc (n : Fin 3) :
    section5SampleThreeUserNoma.powerAlloc n =
      if n.1 = 0 then 1 / 73 else if n.1 = 1 then 8 / 73 else 64 / 73 := by
  change paCoeff
    (fun k : Fin 3 ↦ pathLossMean 1 3
      (if k.1 = 0 then 10 else if k.1 = 1 then 20 else 40)) 1 n = _
  rw [paCoeff_def]
  simp_rw [section5Sample_pathLoss_val, Real.rpow_one]
  fin_cases n <;> simp [Fin.sum_univ_three] <;> norm_num

private lemma section5Sample_snr : section5SampleThreeUserNoma.snr = (10 : ℝ) ^ 10 := by
  rw [DownlinkNoma.snr_def]
  change (1 / 100 : ℝ) / ((10 : ℝ) ^ (-12 : ℤ)) = (10 : ℝ) ^ 10
  norm_num

private lemma section5Sample_sic : section5SampleThreeUserNoma.sicFactor = 1 / 10 := rfl

/-- Physical validity witness for `section5SampleThreeUserNoma`. -/
instance instIsPhysicalNomaSection5SampleThreeUserNoma :
    IsPhysicalNoma section5SampleThreeUserNoma where
  channelGain_gainSq_strictAnti a b hab := by
    change section5SampleThreeUserNoma.gainSq b < section5SampleThreeUserNoma.gainSq a
    rw [section5Sample_gainSq a, section5Sample_gainSq b]
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  channelGain_ne_zero n := by
    have hpos := section5Sample_gainSq n
    change section5SampleThreeUserNoma.gainSq n = _ at hpos
    rw [DownlinkNoma.gainSq_def] at hpos
    intro hz
    rw [hz, norm_zero] at hpos
    fin_cases n <;> norm_num at hpos
  powerAlloc_pos n := by
    rw [section5Sample_powerAlloc]
    fin_cases n <;> norm_num
  powerAlloc_sum := by
    simp_rw [section5Sample_powerAlloc, Fin.sum_univ_three]
    norm_num
  txPower_pos := by norm_num [section5SampleThreeUserNoma]
  noiseVar_pos := by norm_num [section5SampleThreeUserNoma]
  sicFactor_nonneg := by norm_num [section5SampleThreeUserNoma]
  sicFactor_le_one := by norm_num [section5SampleThreeUserNoma]

private lemma sinr_lt_of_three_user_eval (C : DownlinkNoma 3) [IsPhysicalNoma C]
    {D : DecodingOrder 3} {n m : Fin 3}
    (hI : interferenceFactor C.powerAlloc C.sicFactor (D n) n + 1 / (C.snr * C.gainSq n) <
      interferenceFactor C.powerAlloc C.sicFactor (D m) n + 1 / (C.snr * C.gainSq m)) :
    C.sinr D n m < C.sinr D n n := by
  rw [DownlinkNoma.sinr_def, DownlinkNoma.sinr_def,
    sinr_lt_sinr_iff_interferenceFactor (IsPhysicalNoma.gainSq_pos C m)
      (IsPhysicalNoma.gainSq_pos C n) (IsPhysicalNoma.powerAlloc_nonneg C)
      (IsPhysicalNoma.powerAlloc_pos n) IsPhysicalNoma.sicFactor_nonneg
      (IsPhysicalNoma.snr_pos C)]
  exact hI

private lemma three_user_all_C1_of_decodedAfter (C : DownlinkNoma 3) [IsPhysicalNoma C]
    {D : DecodingOrder 3} (hD : IsLastStageDecodingOrder D)
    (hI : ∀ n m : Fin 3, m ≠ n →
      1 / (C.snr * C.gainSq n) <
        (1 - C.sicFactor) * (∑ j ∈ decodedAfter (D m) n, C.powerAlloc j) +
          1 / (C.snr * C.gainSq m)) :
    ∀ n : Fin 3, 0 < C.secrecyRate D n := by
  intro n
  rw [DownlinkNoma.secrecyRate_def,
    secrecyRate_pos_iff_forall_sinr_lt (by decide)
      (fun k ↦ IsPhysicalNoma.sinr_nonneg C D n k)]
  intro m hm
  refine sinr_lt_of_three_user_eval C ?_
  rw [interferenceFactor_eq_of_isLastStage hD n, interferenceFactor_eq_sic_sum_add_sub]
  linarith [hI n m hm]

private lemma sum_finset_fin3 (S : Finset (Fin 3)) (f : Fin 3 → ℝ) :
    ∑ j ∈ S, f j = (if (0 : Fin 3) ∈ S then f 0 else 0) +
      (if (1 : Fin 3) ∈ S then f 1 else 0) + (if (2 : Fin 3) ∈ S then f 2 else 0) := by
  calc
    ∑ j ∈ S, f j = ∑ j ∈ Finset.univ ∩ S, f j := by rw [Finset.univ_inter]
    _ = ∑ j : Fin 3, if j ∈ S then f j else 0 := (Finset.sum_ite_mem _ _ _).symm
    _ = (if (0 : Fin 3) ∈ S then f 0 else 0) +
        (if (1 : Fin 3) ∈ S then f 1 else 0) + (if (2 : Fin 3) ∈ S then f 2 else 0) := by
      rw [Fin.sum_univ_three]

private lemma section5Sample_C1_lpsu :
    ∀ n : Fin 3, 0 < section5SampleThreeUserNoma.secrecyRate (lpsuOrder 3) n := by
  refine three_user_all_C1_of_decodedAfter section5SampleThreeUserNoma
    (isLastStageDecodingOrder_lpsuOrder 3) fun n m hm ↦ ?_
  rw [decodedAfter_lpsuOrder_of_ne hm.symm, sum_finset_fin3, section5Sample_sic,
    section5Sample_snr, section5Sample_gainSq, section5Sample_gainSq]
  simp only [section5Sample_powerAlloc, Finset.mem_insert, Finset.mem_Ioi, Fin.ext_iff, Fin.lt_def]
  fin_cases n <;> fin_cases m <;> simp at hm ⊢ <;> norm_num

/-- Joint `C1`-feasibility of `lpsuOrder 3` on `section5SampleThreeUserNoma` (simultaneously
securing all three users). -/
theorem section5SampleThreeUserNoma_minSecrecyRate_lpsu_pos :
    0 < section5SampleThreeUserNoma.minSecrecyRate (lpsuOrder 3) := by
  rw [DownlinkNoma.minSecrecyRate_def, minSecrecyRate_pos_iff (by decide)]
  exact section5Sample_C1_lpsu

/-- Joint `C1`-feasibility of `lpwuOrder 3` on `section5SampleThreeUserNoma`. -/
theorem section5SampleThreeUserNoma_minSecrecyRate_lpwu_pos :
    0 < section5SampleThreeUserNoma.minSecrecyRate (lpwuOrder 3) := by
  rw [DownlinkNoma.minSecrecyRate_def, minSecrecyRate_pos_iff (by decide)]
  refine three_user_all_C1_of_decodedAfter section5SampleThreeUserNoma
    (isLastStageDecodingOrder_lpwuOrder 3) fun n m hm ↦ ?_
  rw [decodedAfter_lpwuOrder_of_ne hm.symm, sum_finset_fin3, section5Sample_sic,
    section5Sample_snr, section5Sample_gainSq, section5Sample_gainSq]
  simp only [section5Sample_powerAlloc, Finset.mem_insert, Finset.mem_Iio, Fin.ext_iff, Fin.lt_def]
  fin_cases n <;> fin_cases m <;> simp at hm ⊢ <;> norm_num

/-- On `section5SampleThreeUserNoma`, the optimal minimum secrecy rate of `OP` over both `L` and
`S` is strictly positive. -/
theorem section5SampleThreeUserNoma_optimalMinSecrecyRateOn_pos :
    0 < optimalMinSecrecyRateOn section5SampleThreeUserNoma (favourableDecodingOrderSet 3) ∧
      optimalMinSecrecyRateOn section5SampleThreeUserNoma (favourableDecodingOrderSet 3) =
        optimalMinSecrecyRateOn section5SampleThreeUserNoma (secureDecodingOrderSet 3) := by
  have hle :
      section5SampleThreeUserNoma.minSecrecyRate (lpsuOrder 3) ≤
        optimalMinSecrecyRateOn section5SampleThreeUserNoma (favourableDecodingOrderSet 3) :=
    minSecrecyRate_lpsuOrder_le_optimal section5SampleThreeUserNoma section5Sample_C1_lpsu
  exact ⟨lt_of_lt_of_le section5SampleThreeUserNoma_minSecrecyRate_lpsu_pos hle,
    optimalMinSecrecyRateOn_favourable_eq_secure section5SampleThreeUserNoma⟩

private lemma sampleThreeUserNoma_gainSq (n : Fin 3) :
    sampleThreeUserNoma.gainSq n = if n.1 = 0 then 9 else if n.1 = 1 then 4 else 1 := by
  rw [DownlinkNoma.gainSq_def]
  have hch : ∀ k : Fin 3, sampleThreeUserNoma.channelGain k = ((3 - k.1 : ℕ) : ℂ) := fun _ ↦ rfl
  rw [hch]
  fin_cases n <;> norm_num

private lemma sampleThreeUserNoma_powerAlloc (n : Fin 3) :
    sampleThreeUserNoma.powerAlloc n =
      if n.1 = 0 then 2 / 11 else if n.1 = 1 then 3 / 11 else 6 / 11 := by
  have hpa : sampleThreeUserNoma.powerAlloc n =
      paCoeff (fun k : Fin 3 ↦ ‖((3 - k.1 : ℕ) : ℂ)‖ ^ 2) (1 / 2) n := rfl
  rw [hpa, paCoeff_def]
  have hrp : ∀ k : Fin 3, (‖((3 - k.1 : ℕ) : ℂ)‖ ^ 2) ^ (1 / 2 : ℝ) =
      if k.1 = 0 then 3 else if k.1 = 1 then 2 else 1 := by
    intro k
    fin_cases k
    · norm_num [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.rpow_natCast]
    · norm_num [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.rpow_natCast]
    · norm_num
  simp_rw [hrp]
  fin_cases n <;> simp [Fin.sum_univ_three] <;> norm_num

private lemma sampleThreeUserNoma_snr : sampleThreeUserNoma.snr = 10 := by
  rw [DownlinkNoma.snr_def]
  have htx : sampleThreeUserNoma.txPower = 10 := rfl
  have hnv : sampleThreeUserNoma.noiseVar = 1 := rfl
  rw [htx, hnv]
  norm_num

private lemma sampleThreeUserNoma_sic : sampleThreeUserNoma.sicFactor = 1 / 10 := rfl

/-- Joint `C1`-feasibility witness on `sampleThreeUserNoma` (`0 < minSecrecyRate` under
`lpsuOrder 3`), showing `feasibleOrderSet sampleThreeUserNoma (favourableDecodingOrderSet 3)` is
nonempty. -/
theorem sampleThreeUserNoma_minSecrecyRate_lpsu_pos :
    0 < sampleThreeUserNoma.minSecrecyRate (lpsuOrder 3) := by
  rw [DownlinkNoma.minSecrecyRate_def, minSecrecyRate_pos_iff (by decide)]
  refine three_user_all_C1_of_decodedAfter sampleThreeUserNoma
    (isLastStageDecodingOrder_lpsuOrder 3) fun n m hm ↦ ?_
  rw [decodedAfter_lpsuOrder_of_ne hm.symm, sum_finset_fin3, sampleThreeUserNoma_sic,
    sampleThreeUserNoma_snr, sampleThreeUserNoma_gainSq, sampleThreeUserNoma_gainSq]
  simp only [sampleThreeUserNoma_powerAlloc, Finset.mem_insert, Finset.mem_Ioi, Fin.ext_iff,
    Fin.lt_def]
  fin_cases n <;> fin_cases m <;> simp at hm ⊢ <;> norm_num

end Section5

end Papers.arxiv_2103_16478
