module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hiroki Takahasi, "Hausdorff dimension of sets with restricted, slowly growing partial quotients",
arXiv:2111.02694v1, https://arxiv.org/abs/2111.02694v1, Proc. Amer. Math. Soc. (2023),
DOI: https://doi.org/10.1090/proc/15579. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2111_02694.Basic
public import Papers.arxiv_2111_02694.Measures

/-!
# Moran Fractal Construction Inside $G(B, f)$

Formalizes the Moran set construction in Section 4 of Takahasi (`arXiv:2111.02694v1`): given an
infinite set $B \subseteq \mathbb{N}$ with $\tau(B) > 0$, a slow-growth function
$f \colon \mathbb{N} \to [\min(B \cap \mathbb{N}_+), \infty)$ with
$\lim_{n \to \infty} f(n) = \infty$, and $\varepsilon \in (0, \tau(B)/2)$, constructs the
typical-cylinder alphabets $A_m^{\ell_m}$ (Eqs. (4.3)–(4.4)), inductively chosen
block multiplicities $\{t_m\}_{m \in \mathbb{N}}$ (Eq. (4.5)), finite level-$M$ symbolic
codes $\Omega_M$ (Eq. (4.6)), and compact limit fractal $\Lambda \subseteq G(B, f)$.

## Main declarations

- `blockPrefixCount`, `blockIndex`, `cumLen`, `stepIndex`:
  two-level hierarchical indexing decomposing step $k$ into block $m$ and word length $\ell_m$.
- `moranWordLen`, `moranWordSet`, `moranMult`:
  typical-cylinder alphabets $A_m^{\ell_m}$ satisfying Eqs. (4.3)–(4.4) and inductively
  chosen multiplicities $t_m$ satisfying Eqs. (4.5) and (4.8).
- `MoranCode`, `moranCodeFinset`, `restrictMoranCode`, `moranDigitSeq`,
  `moranLevelSet`, `moranLimitSet`, `moranLimitSet_subset_slowlyGrowingPartialQuotientSet`:
  finite Moran cylinder codes $\Omega_M$ and compact limit set $\Lambda \subseteq G(B, f)$.

## Source correspondence

In `main.tex` (`arXiv:2111.02694v1`):
- Section 4 (*Proof of Theorem 1*, Eqs. (4.2)–(4.6)): `moranWordLen`, `moranWordSet`,
  `moranMult`, `moranCodeFinset`, `moranLimitSet`,
  `moranLimitSet_subset_slowlyGrowingPartialQuotientSet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2111_02694

open GenContFract PaperLib.GenContFract

/-! ### Two-Level Block and Step Indexing -/

section Indexing

/-- Cumulative block multiplicity $T_m = \sum_{j < m} t_j$. -/
def blockPrefixCount (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, t j

@[simp]
lemma blockPrefixCount_zero (t : ℕ → ℕ) : blockPrefixCount t 0 = 0 := by
  simp [blockPrefixCount]

@[simp]
lemma blockPrefixCount_succ (t : ℕ → ℕ) (m : ℕ) :
    blockPrefixCount t (m + 1) = blockPrefixCount t m + t m := by
  simp [blockPrefixCount, Finset.sum_range_succ]

lemma strictMono_blockPrefixCount {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) :
    StrictMono (blockPrefixCount t) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have := ht m
    rw [blockPrefixCount_succ]
    omega

lemma id_le_blockPrefixCount {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (m : ℕ) :
    m ≤ blockPrefixCount t m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ht m
    rw [blockPrefixCount_succ]
    omega

/-- Block index $m$ of step $k$, uniquely characterized by $T_m \le k < T_{m+1}$. -/
noncomputable def blockIndex (t : ℕ → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, k < blockPrefixCount t (m + 1) then Nat.find h else 0

lemma lt_blockPrefixCount_blockIndex_succ {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (k : ℕ) :
    k < blockPrefixCount t (blockIndex t k + 1) := by
  classical
  have hex : ∃ m : ℕ, k < blockPrefixCount t (m + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (id_le_blockPrefixCount ht (k + 1))⟩
  dsimp only [blockIndex]
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma blockPrefixCount_le_blockIndex {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (k : ℕ) :
    blockPrefixCount t (blockIndex t k) ≤ k := by
  classical
  have hex : ∃ m : ℕ, k < blockPrefixCount t (m + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (id_le_blockPrefixCount ht (k + 1))⟩
  have hdef : blockIndex t k = Nat.find hex := by
    dsimp only [blockIndex]; exact dite_eq_left hex
  cases h : Nat.find hex with
  | zero =>
    rw [hdef, h]
    simp
  | succ m =>
    rw [hdef, h]
    by_contra! hlt
    exact Nat.find_min hex (m := m) (by omega) hlt

lemma blockIndex_eq_of_mem_Ico {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) {m k : ℕ}
    (h1 : blockPrefixCount t m ≤ k) (h2 : k < blockPrefixCount t (m + 1)) :
    blockIndex t k = m := by
  have hmono := strictMono_blockPrefixCount ht
  have hlo := blockPrefixCount_le_blockIndex ht k
  have hhi := lt_blockPrefixCount_blockIndex_succ ht k
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : blockPrefixCount t (blockIndex t k + 1) ≤ blockPrefixCount t m :=
      hmono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have : blockPrefixCount t (m + 1) ≤ blockPrefixCount t (blockIndex t k) :=
      hmono.monotone (Nat.succ_le_of_lt hgt)
    omega

lemma blockIndex_add_of_lt {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) {m s : ℕ} (hs : s < t m) :
    blockIndex t (blockPrefixCount t m + s) = m :=
  blockIndex_eq_of_mem_Ico ht (Nat.le_add_right _ _) (by rw [blockPrefixCount_succ]; omega)

lemma blockIndex_mono {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) : Monotone (blockIndex t) := by
  intro a b hab
  by_contra! hgt
  have h1 := blockPrefixCount_le_blockIndex ht a
  have h2 := lt_blockPrefixCount_blockIndex_succ ht b
  have h3 : blockPrefixCount t (blockIndex t b + 1) ≤ blockPrefixCount t (blockIndex t a) :=
    (strictMono_blockPrefixCount ht).monotone (Nat.succ_le_of_lt hgt)
  omega

lemma one_le_blockIndex_of_t_zero_le {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) {M : ℕ}
    (hM : t 0 ≤ M) : 1 ≤ blockIndex t M := by
  by_contra! h0
  have hlt := lt_blockPrefixCount_blockIndex_succ ht M
  rw [Nat.lt_one_iff.mp h0, blockPrefixCount_succ, blockPrefixCount_zero, zero_add] at hlt
  omega

lemma tendsto_blockIndex {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) :
    Tendsto (blockIndex t) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun m ↦ ⟨blockPrefixCount t m, fun k hk ↦ ?_⟩
  by_contra! hlt
  have h1 := lt_blockPrefixCount_blockIndex_succ ht k
  have h2 : blockPrefixCount t (blockIndex t k + 1) ≤ blockPrefixCount t m :=
    (strictMono_blockPrefixCount ht).monotone (Nat.succ_le_of_lt hlt)
  omega

lemma sum_range_blockPrefixCount {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (blockPrefixCount t m), g (blockIndex t k) =
      ∑ j ∈ Finset.range m, (t j : ℝ) * g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockPrefixCount_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have hconst : ∑ i ∈ Finset.range (t m), g (blockIndex t (blockPrefixCount t m + i)) =
        ∑ _i ∈ Finset.range (t m), g m :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [blockIndex_add_of_lt ht (Finset.mem_range.mp hi)]
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma sum_range_blockPrefixCount_add {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (g : ℕ → ℝ)
    (m s : ℕ) (hs : s < t m) :
    ∑ k ∈ Finset.range (blockPrefixCount t m + s), g (blockIndex t k) =
      (∑ j ∈ Finset.range m, (t j : ℝ) * g j) + (s : ℝ) * g m := by
  rw [Finset.sum_range_add, sum_range_blockPrefixCount ht g m]
  congr 1
  have hconst : ∑ i ∈ Finset.range s, g (blockIndex t (blockPrefixCount t m + i)) =
      ∑ _i ∈ Finset.range s, g m :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [blockIndex_add_of_lt ht ((Finset.mem_range.mp hi).trans hs)]
  rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma prod_range_blockPrefixCount {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (g : ℕ → ℕ) (m : ℕ) :
    ∏ k ∈ Finset.range (blockPrefixCount t m), g (blockIndex t k) =
      ∏ j ∈ Finset.range m, g j ^ t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockPrefixCount_succ, Finset.prod_range_add, ih, Finset.prod_range_succ]
    congr 1
    have hconst : ∏ i ∈ Finset.range (t m), g (blockIndex t (blockPrefixCount t m + i)) =
        ∏ _i ∈ Finset.range (t m), g m :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [blockIndex_add_of_lt ht (Finset.mem_range.mp hi)]
    rw [hconst, Finset.prod_const, Finset.card_range]

lemma prod_range_blockPrefixCount_add {t : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (g : ℕ → ℕ)
    (m s : ℕ) (hs : s < t m) :
    ∏ k ∈ Finset.range (blockPrefixCount t m + s), g (blockIndex t k) =
      (∏ j ∈ Finset.range m, g j ^ t j) * g m ^ s := by
  rw [Finset.prod_range_add, prod_range_blockPrefixCount ht g m]
  congr 1
  have hconst : ∏ i ∈ Finset.range s, g (blockIndex t (blockPrefixCount t m + i)) =
      ∏ _i ∈ Finset.range s, g m :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [blockIndex_add_of_lt ht ((Finset.mem_range.mp hi).trans hs)]
  rw [hconst, Finset.prod_const, Finset.card_range]

/-- Cumulative continued-fraction digit length $\sum_{i < k} \ell_{m(i)}$ after $k$ blocks. -/
noncomputable def cumLen (t ℓ : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, ℓ (blockIndex t i)

@[simp]
lemma cumLen_zero (t ℓ : ℕ → ℕ) : cumLen t ℓ 0 = 0 := by
  simp [cumLen]

@[simp]
lemma cumLen_succ (t ℓ : ℕ → ℕ) (k : ℕ) :
    cumLen t ℓ (k + 1) = cumLen t ℓ k + ℓ (blockIndex t k) := by
  simp [cumLen, Finset.sum_range_succ]

lemma strictMono_cumLen {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) : StrictMono (cumLen t ℓ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have := hℓ (blockIndex t k)
    rw [cumLen_succ]
    omega

lemma id_le_cumLen {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) (k : ℕ) : k ≤ cumLen t ℓ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hℓ (blockIndex t k)
    rw [cumLen_succ]
    omega

lemma cumLen_blockPrefixCount {t ℓ : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j) (m : ℕ) :
    cumLen t ℓ (blockPrefixCount t m) = ∑ j ∈ Finset.range m, t j * ℓ j := by
  have hreal : (cumLen t ℓ (blockPrefixCount t m) : ℝ) =
      ((∑ j ∈ Finset.range m, t j * ℓ j : ℕ) : ℝ) := by
    simp only [cumLen, Nat.cast_sum, Nat.cast_mul]
    exact sum_range_blockPrefixCount ht (fun j ↦ (ℓ j : ℝ)) m
  exact Nat.cast_injective hreal

lemma cumLen_blockPrefixCount_add {t ℓ : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j)
    (m s : ℕ) (hs : s < t m) :
    cumLen t ℓ (blockPrefixCount t m + s) =
      (∑ j ∈ Finset.range m, t j * ℓ j) + s * ℓ m := by
  have hreal : (cumLen t ℓ (blockPrefixCount t m + s) : ℝ) =
      (((∑ j ∈ Finset.range m, t j * ℓ j) + s * ℓ m : ℕ) : ℝ) := by
    simp only [cumLen, Nat.cast_sum, Nat.cast_add, Nat.cast_mul]
    exact sum_range_blockPrefixCount_add ht (fun j ↦ (ℓ j : ℝ)) m s hs
  exact Nat.cast_injective hreal

/-- Step index $k$ of a `1`-indexed digit position $n \ge 1$, characterized by
$\mathrm{cumLen}\,k < n \le \mathrm{cumLen}\,(k + 1)$. -/
noncomputable def stepIndex (t ℓ : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, n ≤ cumLen t ℓ (k + 1) then Nat.find h else 0

lemma le_cumLen_stepIndex_succ {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) (n : ℕ) :
    n ≤ cumLen t ℓ (stepIndex t ℓ n + 1) := by
  classical
  let hex : ∃ k : ℕ, n ≤ cumLen t ℓ (k + 1) :=
    ⟨n, le_trans (Nat.le_succ n) (id_le_cumLen hℓ (n + 1))⟩
  change n ≤ cumLen t ℓ ((if h : ∃ k : ℕ, n ≤ cumLen t ℓ (k + 1)
    then Nat.find h else 0) + 1)
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma cumLen_stepIndex_lt {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {n : ℕ} (hn : 1 ≤ n) :
    cumLen t ℓ (stepIndex t ℓ n) < n := by
  classical
  let hex : ∃ k : ℕ, n ≤ cumLen t ℓ (k + 1) :=
    ⟨n, le_trans (Nat.le_succ n) (id_le_cumLen hℓ (n + 1))⟩
  have hdef : stepIndex t ℓ n = Nat.find hex := by
    change (if h : ∃ k : ℕ, n ≤ cumLen t ℓ (k + 1) then Nat.find h else 0) = _
    rw [dite_eq_left hex]
  rw [hdef]
  cases h : Nat.find hex with
  | zero => simp; omega
  | succ k =>
    by_contra! hle
    exact Nat.find_min hex (m := k) (by omega) hle

lemma stepIndex_eq_of_mem_Ioc {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {k n : ℕ}
    (h1 : cumLen t ℓ k < n) (h2 : n ≤ cumLen t ℓ (k + 1)) :
    stepIndex t ℓ n = k := by
  have hmono := strictMono_cumLen (t := t) hℓ
  have hlo := cumLen_stepIndex_lt (t := t) hℓ (by omega : 1 ≤ n)
  have hhi := le_cumLen_stepIndex_succ (t := t) hℓ n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : cumLen t ℓ (stepIndex t ℓ n + 1) ≤ cumLen t ℓ k :=
      hmono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have : cumLen t ℓ (k + 1) ≤ cumLen t ℓ (stepIndex t ℓ n) :=
      hmono.monotone (Nat.succ_le_of_lt hgt)
    omega

lemma stepIndex_offset_lt {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {n : ℕ} (hn : 1 ≤ n) :
    n - 1 - cumLen t ℓ (stepIndex t ℓ n) < ℓ (blockIndex t (stepIndex t ℓ n)) := by
  have hlo := cumLen_stepIndex_lt (t := t) hℓ hn
  have hhi := le_cumLen_stepIndex_succ (t := t) hℓ n
  rw [cumLen_succ] at hhi
  omega

lemma stepIndex_lt_of_le_cumLen {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {M n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ cumLen t ℓ M) : stepIndex t ℓ n < M := by
  by_contra! hge
  have h1 := cumLen_stepIndex_lt (t := t) hℓ hn1
  have h2 : cumLen t ℓ M ≤ cumLen t ℓ (stepIndex t ℓ n) :=
    (strictMono_cumLen hℓ).monotone hge
  omega

lemma cumLen_add_lt_le_cumLen {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {M k i : ℕ}
    (hk : k < M) (hi : i < ℓ (blockIndex t k)) :
    cumLen t ℓ k + i + 1 ≤ cumLen t ℓ M := by
  have h1 : cumLen t ℓ k + i + 1 ≤ cumLen t ℓ (k + 1) := by
    rw [cumLen_succ]; omega
  exact h1.trans ((strictMono_cumLen hℓ).monotone (Nat.succ_le_of_lt hk))

lemma stepIndex_cumLen_add {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {k i : ℕ}
    (hi : i < ℓ (blockIndex t k)) :
    stepIndex t ℓ (cumLen t ℓ k + i + 1) = k :=
  stepIndex_eq_of_mem_Ioc hℓ (by omega) (by rw [cumLen_succ]; omega)

lemma blockIndex_stepIndex_ge_of_gt_cumLen {t ℓ : ℕ → ℕ} (ht : ∀ j : ℕ, 1 ≤ t j)
    (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {m n : ℕ} (hn : cumLen t ℓ (blockPrefixCount t m) < n) :
    m ≤ blockIndex t (stepIndex t ℓ n) := by
  have hn1 : 1 ≤ n := by omega
  have hstep_gt : blockPrefixCount t m ≤ stepIndex t ℓ n := by
    by_contra! hlt
    have : cumLen t ℓ (stepIndex t ℓ n + 1) ≤ cumLen t ℓ (blockPrefixCount t m) :=
      (strictMono_cumLen hℓ).monotone (Nat.succ_le_of_lt hlt)
    have hle := le_cumLen_stepIndex_succ (t := t) hℓ n
    omega
  by_contra! hlt
  have : blockPrefixCount t (blockIndex t (stepIndex t ℓ n) + 1) ≤ blockPrefixCount t m :=
    (strictMono_blockPrefixCount ht).monotone (Nat.succ_le_of_lt hlt)
  have hhi := lt_blockPrefixCount_blockIndex_succ ht (stepIndex t ℓ n)
  omega

end Indexing

/-! ### Typical Cylinder Alphabets and Block Multiplicities -/

section MoranAlphabet

private noncomputable def typicalWordPair (B : Set ℕ) (ε : ℝ) :
    ℕ → Σ ℓ : ℕ, Finset (Fin ℓ → ℕ)
  | 0 => ⟨1, {fun _ ↦ blockBoundarySeq B ε 0}⟩
  | m + 1 => by
    classical
    exact if h : ∃ (ℓ : ℕ) (A : Finset (Fin ℓ → ℕ)),
        1 ≤ ℓ ∧ A.Nonempty ∧
        (∀ w ∈ A, ∀ i : Fin ℓ, w i ∈ measureBlockFinset B ε (m + 1)) ∧
        |(1 / (ℓ : ℝ)) * Real.log (A.card : ℝ) -
          (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
            1 / ((m : ℝ) + 2) ∧
        (∀ w ∈ A, ∀ x ∈ openCylinder (extendFinWord w) ℓ,
          |(1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) x| -
            (gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
              1 / ((m : ℝ) + 2))
      then ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
      else ⟨1, {fun _ ↦ blockBoundarySeq B ε (m + 1)}⟩

/-- Typical word length $\ell_m$ at block $m$ ($\ell_0 = 1$ and $\ell_m \ge 1$ from
`exists_typical_cylinders_of_ergodic` for $m \ge 1$). -/
noncomputable def moranWordLen (B : Set ℕ) (ε : ℝ) (m : ℕ) : ℕ :=
  (typicalWordPair B ε m).1

/-- Typical word alphabet $A_m^{\ell_m}$ at block $m$ (Eqs. (4.3)–(4.4)). -/
noncomputable def moranWordSet (B : Set ℕ) (ε : ℝ) (m : ℕ) :
    Finset (Fin (moranWordLen B ε m) → ℕ) :=
  (typicalWordPair B ε m).2

private lemma typicalWordPair_succ_exists {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    ∃ (ℓ : ℕ) (A : Finset (Fin ℓ → ℕ)),
      1 ≤ ℓ ∧ A.Nonempty ∧
      (∀ w ∈ A, ∀ i : Fin ℓ, w i ∈ measureBlockFinset B ε (m + 1)) ∧
      |(1 / (ℓ : ℝ)) * Real.log (A.card : ℝ) -
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
          1 / ((m : ℝ) + 2) ∧
      (∀ w ∈ A, ∀ x ∈ openCylinder (extendFinWord w) ℓ,
        |(1 / (ℓ : ℝ)) * Real.log |deriv (gaussMap^[ℓ]) x| -
          (gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
            1 / ((m : ℝ) + 2)) := by
  have := isProbabilityMeasure_blockBernoulliMeasure hτ hε0 hε (m + 1)
  exact exists_typical_cylinders_of_ergodic
    (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk)
    (ergodic_blockBernoulliMeasure hτ hε0 hε (m + 1))
    (blockBernoulliMeasure_supp_eq_one hτ hε0 hε (m + 1))
    (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))

private lemma typicalWordPair_prop_of_eq {B : Set ℕ} {ε : ℝ} {m : ℕ}
    {p q : Σ ℓ : ℕ, Finset (Fin ℓ → ℕ)} (hpq : p = q)
    (hp : 1 ≤ p.1 ∧ p.2.Nonempty ∧
      (∀ w ∈ p.2, ∀ i : Fin p.1, w i ∈ measureBlockFinset B ε (m + 1)) ∧
      |(1 / (p.1 : ℝ)) * Real.log (p.2.card : ℝ) -
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
          1 / ((m : ℝ) + 2) ∧
      (∀ w ∈ p.2, ∀ x ∈ openCylinder (extendFinWord w) p.1,
        |(1 / (p.1 : ℝ)) * Real.log |deriv (gaussMap^[p.1]) x| -
          (gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
            1 / ((m : ℝ) + 2))) :
    1 ≤ q.1 ∧ q.2.Nonempty ∧
      (∀ w ∈ q.2, ∀ i : Fin q.1, w i ∈ measureBlockFinset B ε (m + 1)) ∧
      |(1 / (q.1 : ℝ)) * Real.log (q.2.card : ℝ) -
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
          1 / ((m : ℝ) + 2) ∧
      (∀ w ∈ q.2, ∀ x ∈ openCylinder (extendFinWord w) q.1,
        |(1 / (q.1 : ℝ)) * Real.log |deriv (gaussMap^[q.1]) x| -
          (gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
            1 / ((m : ℝ) + 2)) := by
  subst hpq; exact hp

private lemma typicalWordPair_succ_spec {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    1 ≤ moranWordLen B ε (m + 1) ∧ (moranWordSet B ε (m + 1)).Nonempty ∧
      (∀ w ∈ moranWordSet B ε (m + 1), ∀ i : Fin (moranWordLen B ε (m + 1)),
        w i ∈ measureBlockFinset B ε (m + 1)) ∧
      |(1 / (moranWordLen B ε (m + 1) : ℝ)) * Real.log ((moranWordSet B ε (m + 1)).card : ℝ) -
        (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
          1 / ((m : ℝ) + 2) ∧
      (∀ w ∈ moranWordSet B ε (m + 1),
        ∀ x ∈ openCylinder (extendFinWord w) (moranWordLen B ε (m + 1)),
          |(1 / (moranWordLen B ε (m + 1) : ℝ)) *
              Real.log |deriv (gaussMap^[moranWordLen B ε (m + 1)]) x| -
            (gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
              1 / ((m : ℝ) + 2)) := by
  have hex := typicalWordPair_succ_exists hτ hε0 hε m
  have hpair : typicalWordPair B ε (m + 1) =
      ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩ := by
    dsimp only [typicalWordPair]
    exact dite_eq_left hex
  exact typicalWordPair_prop_of_eq hpair.symm (Classical.choose_spec (Classical.choose_spec hex))

lemma moranWordLen_zero (B : Set ℕ) (ε : ℝ) : moranWordLen B ε 0 = 1 := by rfl

lemma one_le_moranWordLen {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    1 ≤ moranWordLen B ε m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact (typicalWordPair_succ_spec hτ hε0 hε m).1

lemma nonempty_moranWordSet {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (moranWordSet B ε m).Nonempty := by
  cases m with
  | zero => exact Finset.singleton_nonempty _
  | succ m => exact (typicalWordPair_succ_spec hτ hε0 hε m).2.1

lemma one_le_card_moranWordSet {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    1 ≤ (moranWordSet B ε m).card :=
  (nonempty_moranWordSet hτ hε0 hε m).card_pos

lemma moranWordSet_zero_spec {B : Set ℕ} {ε : ℝ} {w : Fin (moranWordLen B ε 0) → ℕ}
    (hw : w ∈ moranWordSet B ε 0) (i : Fin (moranWordLen B ε 0)) :
    w i = blockBoundarySeq B ε 0 := by
  have hw' : w = fun _ ↦ blockBoundarySeq B ε 0 := Finset.mem_singleton.mp hw
  simp [hw']

lemma moranWordSet_succ_mem_block {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ)
    {w : Fin (moranWordLen B ε (m + 1)) → ℕ} (hw : w ∈ moranWordSet B ε (m + 1))
    (i : Fin (moranWordLen B ε (m + 1))) :
    w i ∈ measureBlockFinset B ε (m + 1) :=
  (typicalWordPair_succ_spec hτ hε0 hε m).2.2.1 w hw i

lemma moranWordSet_digit_mem_B_pos {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ)
    {w : Fin (moranWordLen B ε m) → ℕ} (hw : w ∈ moranWordSet B ε m)
    (i : Fin (moranWordLen B ε m)) :
    w i ∈ B ∧ 1 ≤ w i := by
  cases m with
  | zero =>
    rw [moranWordSet_zero_spec hw i]
    exact ⟨(blockBoundarySeq_mem hτ hε0 hε 0).1, one_le_blockBoundarySeq hτ hε0 hε 0⟩
  | succ m =>
    have hmem := moranWordSet_succ_mem_block hτ hε0 hε m hw i
    exact ⟨(mem_measureBlockFinset_iff.mp hmem).2.2,
      one_le_of_mem_measureBlockFinset hτ hε0 hε hmem⟩

lemma moranWordSet_digit_lt_boundary {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ)
    {w : Fin (moranWordLen B ε (m + 1)) → ℕ} (hw : w ∈ moranWordSet B ε (m + 1))
    (i : Fin (moranWordLen B ε (m + 1))) :
    w i < blockBoundarySeq B ε (m + 2) :=
  (mem_measureBlockFinset_iff.mp (moranWordSet_succ_mem_block hτ hε0 hε m hw i)).2.1

/-- Typicality cardinality rate (Eq. (4.3)) for $m \ge 1$. -/
lemma moranWordSet_card_rate {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    |(1 / (moranWordLen B ε (m + 1) : ℝ)) * Real.log ((moranWordSet B ε (m + 1)).card : ℝ) -
      (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
        1 / ((m : ℝ) + 2) :=
  (typicalWordPair_succ_spec hτ hε0 hε m).2.2.2.1

/-- Typicality iterated derivative rate (Eq. (4.4)) for $m \ge 1$. -/
lemma moranWordSet_deriv_rate {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ)
    {w : Fin (moranWordLen B ε (m + 1)) → ℕ} (hw : w ∈ moranWordSet B ε (m + 1))
    {x : ℝ} (hx : x ∈ openCylinder (extendFinWord w) (moranWordLen B ε (m + 1))) :
    |(1 / (moranWordLen B ε (m + 1) : ℝ)) *
        Real.log |deriv (gaussMap^[moranWordLen B ε (m + 1)]) x| -
      (gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal| ≤
        1 / ((m : ℝ) + 2) :=
  (typicalWordPair_succ_spec hτ hε0 hε m).2.2.2.2 w hw x hx

private noncomputable def moranNextMult (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ)
    (m : ℕ) (prev : Fin (m + 1) → ℕ) : ℕ := by
  classical
  let tprev : ℕ → ℕ := fun j ↦ if hj : j < m + 1 then prev ⟨j, hj⟩ else 1
  let tm := prev (Fin.last m)
  let ℓ := moranWordLen B ε
  let χ : ℕ → ℝ := fun j ↦ (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal
  let N_f : ℕ := if h : ∃ N : ℕ, ∀ n ≥ N, (blockBoundarySeq B ε (m + 3) : ℝ) ≤ f n
    then Nat.find h else 0
  let num_r : ℝ :=
    (tm * ℓ m : ℝ) * (χ m + 3 / ((m : ℝ) + 1)) +
      (tm * ℓ (m + 1) : ℝ) * (χ (m + 1) + 2 / ((m : ℝ) + 2)) + 1
  let den_r : ℝ := (ℓ (m + 1) : ℝ) * (χ (m + 1) + 3 / ((m : ℝ) + 2))
  let pref_sum : ℝ :=
    ∑ j ∈ Finset.range (m + 1), (tprev j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1))
  let small_s_req : ℝ :=
    ((m : ℝ) + 1) * (ℓ (m + 2) : ℝ) * (χ (m + 2) + 2 / ((m : ℝ) + 3))
  exact max (max (m + 3) ((m + 2) ^ 2))
    (max (max tm (N_f + 1))
      (max (Nat.ceil (num_r / den_r))
        (max (Nat.ceil (((m : ℝ) + 2) * pref_sum / (ℓ (m + 1) : ℝ)))
          (Nat.ceil (((m : ℝ) + 2) * small_s_req / (ℓ (m + 1) : ℝ))))))

private noncomputable def moranMultPrefix (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) :
    ∀ m : ℕ, Fin (m + 1) → ℕ
  | 0 => by
    classical
    let N₀ : ℕ := if h : ∃ N : ℕ, ∀ n ≥ N, (blockBoundarySeq B ε 2 : ℝ) ≤ f n
      then Nat.find h else 0
    exact ![max 2 (N₀ + 1)]
  | m + 1 => Fin.snoc (moranMultPrefix B f ε m)
      (moranNextMult B f ε m (moranMultPrefix B f ε m))

/-- Inductively chosen block multiplicities $\{t_m\}_{m \in \mathbb{N}}$ satisfying
Eq. (4.5), strict decrease of $r_M$ in Eq. (4.8), and denominator dominance. -/
noncomputable def moranMult (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (m : ℕ) : ℕ :=
  moranMultPrefix B f ε m (Fin.last m)

private lemma moranMultPrefix_eq (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) :
    ∀ (m : ℕ) (j : Fin (m + 1)), moranMultPrefix B f ε m j = moranMult B f ε j.1
  | 0, ⟨0, _⟩ => rfl
  | m + 1, ⟨j, hj⟩ => by
    dsimp only [moranMultPrefix]
    by_cases hjm : j < m + 1
    · have hfin : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castSucc (⟨j, hjm⟩ : Fin (m + 1)) := rfl
      rw [hfin, Fin.snoc_castSucc]
      exact moranMultPrefix_eq B f ε m ⟨j, hjm⟩
    · have hjeq : j = m + 1 := by omega
      subst hjeq
      have hfin : (⟨m + 1, hj⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      rw [hfin, Fin.snoc_last]
      simp [moranMult, moranMultPrefix]

private lemma moranMult_succ_eq (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    moranMult B f ε (m + 1) = moranNextMult B f ε m (moranMultPrefix B f ε m) := by
  dsimp only [moranMult, moranMultPrefix]
  exact Fin.snoc_last _ _

lemma two_le_moranMult (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    2 ≤ moranMult B f ε m := by
  cases m with
  | zero =>
    dsimp only [moranMult, moranMultPrefix]
    exact le_max_left _ _
  | succ m =>
    rw [moranMult_succ_eq]
    dsimp only [moranNextMult]
    exact le_trans (by omega) ((le_max_left _ _).trans (le_max_left _ _))

lemma one_le_moranMult (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    1 ≤ moranMult B f ε m :=
  le_trans (by omega) (two_le_moranMult B f ε m)

lemma sq_succ_le_moranMult_succ (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    (m + 2) ^ 2 ≤ moranMult B f ε (m + 1) := by
  rw [moranMult_succ_eq]
  dsimp only [moranNextMult]
  exact (le_max_right _ _).trans (le_max_left _ _)

lemma add_three_le_moranMult_succ (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    m + 3 ≤ moranMult B f ε (m + 1) := by
  rw [moranMult_succ_eq]
  dsimp only [moranNextMult]
  exact (le_max_left _ _).trans (le_max_left _ _)

lemma moranMult_mono (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) : Monotone (moranMult B f ε) :=
  monotone_nat_of_le_succ fun m ↦ by
    rw [moranMult_succ_eq]
    dsimp only [moranNextMult, moranMult]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)

lemma blockBoundarySeq_le_f_of_ge_cumLen (B : Set ℕ) {f : ℕ → ℝ}
    (hf_tendsto : Tendsto f atTop atTop) (ε : ℝ) (m n : ℕ)
    (hn : cumLen (moranMult B f ε) (moranWordLen B ε)
      (blockPrefixCount (moranMult B f ε) (m + 1)) + 1 ≤ n) :
    (blockBoundarySeq B ε (m + 2) : ℝ) ≤ f n := by
  classical
  cases m with
  | zero =>
    have hex : ∃ N : ℕ, ∀ k ≥ N, (blockBoundarySeq B ε 2 : ℝ) ≤ f k :=
      eventually_atTop.mp (hf_tendsto.eventually_ge_atTop _)
    have hL : cumLen (moranMult B f ε) (moranWordLen B ε)
        (blockPrefixCount (moranMult B f ε) 1) = moranMult B f ε 0 := by
      rw [cumLen_blockPrefixCount (one_le_moranMult B f ε) 1]
      simp [moranWordLen, typicalWordPair]
    have ht0 : Nat.find hex + 1 ≤ moranMult B f ε 0 := by
      dsimp only [moranMult, moranMultPrefix]
      rw [dite_eq_left hex]
      exact le_max_right _ _
    rw [hL] at hn
    exact Nat.find_spec hex n (by omega)
  | succ m =>
    have hex : ∃ N : ℕ, ∀ k ≥ N, (blockBoundarySeq B ε (m + 3) : ℝ) ≤ f k :=
      eventually_atTop.mp (hf_tendsto.eventually_ge_atTop _)
    have htm1 : Nat.find hex + 1 ≤ moranMult B f ε (m + 1) := by
      rw [moranMult_succ_eq]
      dsimp only [moranNextMult]
      rw [dite_eq_left hex]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hL_ge : moranMult B f ε (m + 1) ≤ cumLen (moranMult B f ε) (moranWordLen B ε)
        (blockPrefixCount (moranMult B f ε) (m + 2)) := by
      rw [cumLen_blockPrefixCount (one_le_moranMult B f ε) (m + 2), Finset.sum_range_succ]
      have hℓ : 1 ≤ moranWordLen B ε (m + 1) := by
        dsimp only [moranWordLen, typicalWordPair]
        split_ifs with hex'
        · exact (Classical.choose_spec (Classical.choose_spec hex')).1
        · exact le_rfl
      have hprod : moranMult B f ε (m + 1) ≤
          moranMult B f ε (m + 1) * moranWordLen B ε (m + 1) :=
        Nat.le_mul_of_pos_right _ hℓ
      omega
    change cumLen (moranMult B f ε) (moranWordLen B ε)
      (blockPrefixCount (moranMult B f ε) (m + 2)) + 1 ≤ n at hn
    exact Nat.find_spec hex n (by omega)

lemma moran_step_radius_ineq {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (moranMult B f ε m * moranWordLen B ε m : ℝ) *
        ((gaussLyapunovExponent (blockBernoulliMeasure B ε m)).toReal + 3 / ((m : ℝ) + 1)) +
      ((moranMult B f ε m - 1 : ℕ) : ℝ) * (moranWordLen B ε (m + 1) : ℝ) *
        ((gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal +
          2 / ((m : ℝ) + 2)) <
      (moranMult B f ε (m + 1) * moranWordLen B ε (m + 1) : ℝ) *
        ((gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 1))).toReal +
          3 / ((m : ℝ) + 2)) := by
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ : ℕ → ℝ := fun j ↦ (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal
  have hℓ1 : (1 : ℝ) ≤ ℓ (m + 1) := by exact_mod_cast one_le_moranWordLen hτ hε0 hε (m + 1)
  have hχ1 : 0 ≤ χ (m + 1) := ENNReal.toReal_nonneg
  have hden_pos : 0 < (ℓ (m + 1) : ℝ) * (χ (m + 1) + 3 / ((m : ℝ) + 2)) := by positivity
  have hceil : Nat.ceil
      (((t m * ℓ m : ℝ) * (χ m + 3 / ((m : ℝ) + 1)) +
        (t m * ℓ (m + 1) : ℝ) * (χ (m + 1) + 2 / ((m : ℝ) + 2)) + 1) /
        ((ℓ (m + 1) : ℝ) * (χ (m + 1) + 3 / ((m : ℝ) + 2)))) ≤ t (m + 1) := by
    have heq := moranMult_succ_eq B f ε m
    dsimp only [moranNextMult] at heq
    have htm_eq : moranMultPrefix B f ε m (Fin.last m) = t m := rfl
    dsimp only [t]
    rw [heq, htm_eq]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hreal_le : ((t m * ℓ m : ℝ) * (χ m + 3 / ((m : ℝ) + 1)) +
      (t m * ℓ (m + 1) : ℝ) * (χ (m + 1) + 2 / ((m : ℝ) + 2)) + 1) /
      ((ℓ (m + 1) : ℝ) * (χ (m + 1) + 3 / ((m : ℝ) + 2))) ≤ (t (m + 1) : ℝ) :=
    (Nat.ceil_le).mp hceil
  rw [div_le_iff₀ hden_pos] at hreal_le
  have hsub_le : ((t m - 1 : ℕ) : ℝ) ≤ (t m : ℝ) := by
    exact_mod_cast Nat.sub_le (t m) 1
  have hmul : ((t m - 1 : ℕ) : ℝ) * (ℓ (m + 1) : ℝ) ≤ (t m : ℝ) * (ℓ (m + 1) : ℝ) :=
    mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg _)
  have hterm_le : ((t m - 1 : ℕ) : ℝ) * (ℓ (m + 1) : ℝ) * (χ (m + 1) + 2 / ((m : ℝ) + 2)) ≤
      (t m * ℓ (m + 1) : ℝ) * (χ (m + 1) + 2 / ((m : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_right hmul (by positivity)
  change (t m * ℓ m : ℝ) * (χ m + 3 / ((m : ℝ) + 1)) +
      ((t m - 1 : ℕ) : ℝ) * (ℓ (m + 1) : ℝ) * (χ (m + 1) + 2 / ((m : ℝ) + 2)) <
    (t (m + 1) * ℓ (m + 1) : ℝ) * (χ (m + 1) + 3 / ((m : ℝ) + 2))
  nlinarith

lemma moran_prefix_deriv_dom {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (moranMult B f ε j * moranWordLen B ε j : ℝ) *
      ((gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal + 3 / ((j : ℝ) + 1))) ≤
      (moranMult B f ε (m + 1) * moranWordLen B ε (m + 1) : ℝ) / ((m : ℝ) + 2) := by
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ : ℕ → ℝ := fun j ↦ (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal
  have hℓ1 : (0 : ℝ) < ℓ (m + 1) := by exact_mod_cast one_le_moranWordLen hτ hε0 hε (m + 1)
  have hceil : Nat.ceil
      (((m : ℝ) + 2) *
        (∑ j ∈ Finset.range (m + 1), (t j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1))) /
        (ℓ (m + 1) : ℝ)) ≤ t (m + 1) := by
    have heq := moranMult_succ_eq B f ε m
    dsimp only [moranNextMult] at heq
    have hsum_eq : (∑ j ∈ Finset.range (m + 1),
        ((if hj : j < m + 1 then moranMultPrefix B f ε m ⟨j, hj⟩ else 1) * ℓ j : ℝ) *
          (χ j + 3 / ((j : ℝ) + 1))) =
        ∑ j ∈ Finset.range (m + 1), (t j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      rw [dite_eq_left hjm, moranMultPrefix_eq]
    dsimp only [t, ℓ, χ] at hsum_eq ⊢
    rw [heq, hsum_eq]
    exact (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hreal_le : ((m : ℝ) + 2) *
      (∑ j ∈ Finset.range (m + 1), (t j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1))) /
      (ℓ (m + 1) : ℝ) ≤ (t (m + 1) : ℝ) :=
    (Nat.ceil_le).mp hceil
  rw [div_le_iff₀ hℓ1] at hreal_le
  change (∑ j ∈ Finset.range (m + 1), (t j * ℓ j : ℝ) * (χ j + 3 / ((j : ℝ) + 1))) ≤
    (t (m + 1) * ℓ (m + 1) : ℝ) / ((m : ℝ) + 2)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  nlinarith

lemma moran_small_s_dom {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    ((m : ℝ) + 1) * (moranWordLen B ε (m + 2) : ℝ) *
      ((gaussLyapunovExponent (blockBernoulliMeasure B ε (m + 2))).toReal +
        2 / ((m : ℝ) + 3)) ≤
      (moranMult B f ε (m + 1) * moranWordLen B ε (m + 1) : ℝ) / ((m : ℝ) + 2) := by
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let χ : ℕ → ℝ := fun j ↦ (gaussLyapunovExponent (blockBernoulliMeasure B ε j)).toReal
  have hℓ1 : (0 : ℝ) < ℓ (m + 1) := by exact_mod_cast one_le_moranWordLen hτ hε0 hε (m + 1)
  have hceil : Nat.ceil
      (((m : ℝ) + 2) *
        (((m : ℝ) + 1) * (ℓ (m + 2) : ℝ) * (χ (m + 2) + 2 / ((m : ℝ) + 3))) /
        (ℓ (m + 1) : ℝ)) ≤ t (m + 1) := by
    have heq := moranMult_succ_eq B f ε m
    dsimp only [moranNextMult] at heq
    dsimp only [t]
    rw [heq]
    exact (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hreal_le : ((m : ℝ) + 2) *
      (((m : ℝ) + 1) * (ℓ (m + 2) : ℝ) * (χ (m + 2) + 2 / ((m : ℝ) + 3))) /
      (ℓ (m + 1) : ℝ) ≤ (t (m + 1) : ℝ) :=
    (Nat.ceil_le).mp hceil
  rw [div_le_iff₀ hℓ1] at hreal_le
  change ((m : ℝ) + 1) * (ℓ (m + 2) : ℝ) * (χ (m + 2) + 2 / ((m : ℝ) + 3)) ≤
    (t (m + 1) * ℓ (m + 1) : ℝ) / ((m : ℝ) + 2)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  nlinarith

end MoranAlphabet

/-! ### Finite Moran Codes and the Compact Limit Set $\Lambda$ -/

section MoranCodes

/-- A level-$M$ symbolic code assigning a typical word $w_k \in A_{m(k)}^{\ell_{m(k)}}$ to
each step $k < M$. -/
abbrev MoranCode (t ℓ : ℕ → ℕ) (M : ℕ) : Type :=
  ∀ k : Fin M, Fin (ℓ (blockIndex t k.1)) → ℕ

/-- The finite set $\Omega_M$ of admissible level-$M$ Moran codes (Eq. (4.6)). -/
noncomputable def moranCodeFinset (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (M : ℕ) :
    Finset (MoranCode (moranMult B f ε) (moranWordLen B ε) M) :=
  Fintype.piFinset fun k : Fin M ↦ moranWordSet B ε (blockIndex (moranMult B f ε) k.1)

lemma mem_moranCodeFinset_iff {B : Set ℕ} {f : ℕ → ℝ} {ε : ℝ} {M : ℕ}
    {ω : MoranCode (moranMult B f ε) (moranWordLen B ε) M} :
    ω ∈ moranCodeFinset B f ε M ↔
      ∀ k : Fin M, ω k ∈ moranWordSet B ε (blockIndex (moranMult B f ε) k.1) := by
  rw [moranCodeFinset, Fintype.mem_piFinset]

lemma nonempty_moranCodeFinset {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (M : ℕ) :
    (moranCodeFinset B f ε M).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun k ↦
    nonempty_moranWordSet hτ hε0 hε (blockIndex (moranMult B f ε) k.1)

lemma card_moranCodeFinset (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (M : ℕ) :
    (moranCodeFinset B f ε M).card =
      ∏ k ∈ Finset.range M, (moranWordSet B ε (blockIndex (moranMult B f ε) k)).card := by
  rw [moranCodeFinset, Fintype.card_piFinset, Finset.prod_fin_eq_prod_range]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hk)]

lemma card_moranCodeFinset_blockPrefixCount_add (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ)
    (m s : ℕ) (hs : s < moranMult B f ε m) :
    (moranCodeFinset B f ε (blockPrefixCount (moranMult B f ε) m + s)).card =
      (∏ j ∈ Finset.range m, (moranWordSet B ε j).card ^ moranMult B f ε j) *
        (moranWordSet B ε m).card ^ s := by
  rw [card_moranCodeFinset]
  exact prod_range_blockPrefixCount_add (one_le_moranMult B f ε)
    (fun j ↦ (moranWordSet B ε j).card) m s hs

/-- Prefix restriction of a level-$M_2$ Moran code to level $M_1 \le M_2$. -/
def restrictMoranCode {t ℓ : ℕ → ℕ} {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (ω : MoranCode t ℓ M₂) : MoranCode t ℓ M₁ :=
  fun k ↦ ω ⟨k.1, lt_of_lt_of_le k.2 h⟩

lemma restrictMoranCode_mem {B : Set ℕ} {f : ℕ → ℝ} {ε : ℝ} {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {ω : MoranCode (moranMult B f ε) (moranWordLen B ε) M₂}
    (hω : ω ∈ moranCodeFinset B f ε M₂) :
    restrictMoranCode h ω ∈ moranCodeFinset B f ε M₁ := by
  rw [moranCodeFinset, Fintype.mem_piFinset] at hω ⊢
  exact fun k ↦ hω ⟨k.1, lt_of_lt_of_le k.2 h⟩

private lemma eqRec_mem_of_mem {α : Type*} (P : α → Type*) (S : ∀ a, Finset (P a))
    {a b : α} (h : a = b) {x : P a} (hx : x ∈ S a) : (h ▸ x) ∈ S b := by
  subst h; exact hx

private lemma eqRec_apply_eq {α β : Type*} (P : β → Type*) (g : α → β) (τ : ∀ i : α, P (g i))
    {i₁ i₂ : α} (hi : i₁ = i₂) (hb : g i₁ = g i₂) : (hb ▸ τ i₁) = τ i₂ := by
  subst hi; rfl

lemma card_filter_restrictMoranCode (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) {M q : ℕ} (hMq : M ≤ q)
    {ω₀ : MoranCode (moranMult B f ε) (moranWordLen B ε) M}
    (hω₀ : ω₀ ∈ moranCodeFinset B f ε M) :
    ((moranCodeFinset B f ε q).filter fun ω ↦ restrictMoranCode hMq ω = ω₀).card *
      (moranCodeFinset B f ε M).card = (moranCodeFinset B f ε q).card := by
  classical
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let A := moranWordSet B ε
  let TailType := ∀ i : Fin (q - M), Fin (ℓ (blockIndex t (M + i.1))) → ℕ
  let tailFinset : Finset TailType :=
    Fintype.piFinset fun i : Fin (q - M) ↦ A (blockIndex t (M + i.1))
  let F := (moranCodeFinset B f ε q).filter fun ω ↦ restrictMoranCode hMq ω = ω₀
  have hcard_bij : F.card = tailFinset.card := by
    refine Finset.card_bij
      (fun ω _ (i : Fin (q - M)) ↦ ω ⟨M + i.1, by omega⟩)
      (fun ω hω ↦ ?_)
      (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_)
      (fun τ hτ ↦ ?_)
    · rw [Fintype.mem_piFinset]
      have hωq := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hω).1
      exact fun i ↦ hωq ⟨M + i.1, by omega⟩
    · have h1 := (Finset.mem_filter.mp hω₁).2
      have h2 := (Finset.mem_filter.mp hω₂).2
      funext k
      by_cases hkM : k.1 < M
      · exact congrFun (h1.trans h2.symm) ⟨k.1, hkM⟩
      · have hsub : k.1 - M < q - M := by omega
        have hk_eq : (⟨M + (k.1 - M), by omega⟩ : Fin q) = k := by
          ext; dsimp only; omega
        have hkeq : ω₁ ⟨M + (k.1 - M), by omega⟩ = ω₂ ⟨M + (k.1 - M), by omega⟩ :=
          congrFun heq ⟨k.1 - M, hsub⟩
        rwa [hk_eq] at hkeq
    · let ω : MoranCode t ℓ q := fun k ↦
        if hk : k.1 < M then ω₀ ⟨k.1, hk⟩ else
          have hk_eq : (⟨M + (k.1 - M), by omega⟩ : Fin q) = k := by
            ext; dsimp only; omega
          hk_eq ▸ τ ⟨k.1 - M, by omega⟩
      have hω_mem : ω ∈ moranCodeFinset B f ε q := by
        rw [moranCodeFinset, Fintype.mem_piFinset]
        intro k
        dsimp only [ω]
        split_ifs with hk
        · exact Fintype.mem_piFinset.mp hω₀ ⟨k.1, hk⟩
        · exact eqRec_mem_of_mem (fun x : Fin q ↦ Fin (ℓ (blockIndex t x.1)) → ℕ)
            (fun x : Fin q ↦ A (blockIndex t x.1)) _
            (Fintype.mem_piFinset.mp hτ ⟨k.1 - M, by omega⟩)
      have hω_rest : restrictMoranCode hMq ω = ω₀ := by
        funext k
        simp [restrictMoranCode, ω, k.2]
      refine ⟨ω, Finset.mem_filter.mpr ⟨hω_mem, hω_rest⟩, ?_⟩
      funext i
      have hnot : ¬ (M + i.1 < M) := by omega
      dsimp only [ω]
      rw [dite_eq_right hnot]
      exact eqRec_apply_eq (fun x : Fin q ↦ Fin (ℓ (blockIndex t x.1)) → ℕ)
        (fun j : Fin (q - M) ↦ (⟨M + j.1, by omega⟩ : Fin q)) τ
        (Fin.ext (by dsimp only; omega)) (by ext; dsimp only; omega)
  have htail_prod : tailFinset.card =
      ∏ i ∈ Finset.range (q - M), (A (blockIndex t (M + i))).card := by
    rw [Fintype.card_piFinset, Finset.prod_fin_eq_prod_range]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  rw [hcard_bij, htail_prod, card_moranCodeFinset, card_moranCodeFinset]
  dsimp only [A, t]
  rw [mul_comm,
    ← Finset.prod_range_add (fun k ↦ (moranWordSet B ε (blockIndex (moranMult B f ε) k)).card)
      M (q - M), Nat.add_sub_of_le hMq]

/-- Flattens a level-$M$ Moran code $\omega \in \Omega_M$ to a `1`-indexed continued-fraction
digit sequence (`1` outside $1 \le n \le \mathrm{cumLen}\,M$). -/
noncomputable def moranDigitSeq (t ℓ : ℕ → ℕ) {M : ℕ} (ω : MoranCode t ℓ M) (n : ℕ) : ℕ :=
  let k := stepIndex t ℓ n
  if hk : k < M ∧ 1 ≤ n then
    if hoff : n - 1 - cumLen t ℓ k < ℓ (blockIndex t k) then
      ω ⟨k, hk.1⟩ ⟨n - 1 - cumLen t ℓ k, hoff⟩
    else 1
  else 1

private lemma moranCode_apply_congr {t ℓ : ℕ → ℕ} {M : ℕ} (ω : MoranCode t ℓ M)
    {r k : ℕ} (hrk : r = k) (hr : r < M) (hk : k < M)
    {j i : ℕ} (hji : j = i) (hj : j < ℓ (blockIndex t r)) (hi : i < ℓ (blockIndex t k)) :
    ω ⟨r, hr⟩ ⟨j, hj⟩ = ω ⟨k, hk⟩ ⟨i, hi⟩ := by
  subst hrk; subst hji; rfl

lemma moranDigitSeq_cumLen_add {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {M k i : ℕ}
    (ω : MoranCode t ℓ M) (hk : k < M) (hi : i < ℓ (blockIndex t k)) :
    moranDigitSeq t ℓ ω (cumLen t ℓ k + i + 1) = ω ⟨k, hk⟩ ⟨i, hi⟩ := by
  have hstep : stepIndex t ℓ (cumLen t ℓ k + i + 1) = k := stepIndex_cumLen_add hℓ hi
  dsimp only [moranDigitSeq]
  rw [dite_eq_left ⟨hstep.symm ▸ hk, by omega⟩, dite_eq_left (by rw [hstep]; omega)]
  exact moranCode_apply_congr ω hstep _ hk (by rw [hstep]; omega) _ hi

lemma moranDigitSeq_congr_restrict {t ℓ : ℕ → ℕ} (hℓ : ∀ j : ℕ, 1 ≤ ℓ j) {M₁ M₂ : ℕ}
    (h : M₁ ≤ M₂) (ω : MoranCode t ℓ M₂) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ cumLen t ℓ M₁) :
    moranDigitSeq t ℓ (restrictMoranCode h ω) n = moranDigitSeq t ℓ ω n := by
  have hk₁ : stepIndex t ℓ n < M₁ := stepIndex_lt_of_le_cumLen hℓ hn1 hn
  have hk₂ : stepIndex t ℓ n < M₂ := lt_of_lt_of_le hk₁ h
  have hoff : n - 1 - cumLen t ℓ (stepIndex t ℓ n) < ℓ (blockIndex t (stepIndex t ℓ n)) :=
    stepIndex_offset_lt hℓ hn1
  dsimp only [moranDigitSeq, restrictMoranCode]
  rw [dite_eq_left ⟨hk₁, hn1⟩, dite_eq_left hoff, dite_eq_left ⟨hk₂, hn1⟩, dite_eq_left hoff]

lemma moranDigitSeq_pos {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} {ω : MoranCode (moranMult B f ε) (moranWordLen B ε) M}
    (hω : ω ∈ moranCodeFinset B f ε M) (n : ℕ) :
    1 ≤ moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω n := by
  dsimp only [moranDigitSeq]
  split_ifs with hk hoff
  · exact (moranWordSet_digit_mem_B_pos hτ hε0 hε _
      (Fintype.mem_piFinset.mp hω ⟨stepIndex _ _ n, hk.1⟩) _).2
  · exact le_rfl
  · exact le_rfl

/-- The $M$-th finite union of closed cylinders
$F_M = \bigcup_{\omega \in \Omega_M} \overline{I(\omega)}$ approximating $\Lambda$. -/
noncomputable def moranLevelSet (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (M : ℕ) : Set ℝ :=
  ⋃ ω ∈ moranCodeFinset B f ε M,
    closedCylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω)
      (cumLen (moranMult B f ε) (moranWordLen B ε) M)

/-- The compact Moran fractal $\Lambda = \bigcap_{M \ge t_0} F_M$. -/
noncomputable def moranLimitSet (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) : Set ℝ :=
  ⋂ (M : ℕ) (_ : moranMult B f ε 0 ≤ M), moranLevelSet B f ε M

lemma mem_moranLevelSet_iff {B : Set ℕ} {f : ℕ → ℝ} {ε : ℝ} {M : ℕ} {x : ℝ} :
    x ∈ moranLevelSet B f ε M ↔
      ∃ ω ∈ moranCodeFinset B f ε M,
        x ∈ closedCylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω)
          (cumLen (moranMult B f ε) (moranWordLen B ε) M) := by
  rw [moranLevelSet, Set.mem_iUnion₂]
  simp only [exists_prop]

lemma mem_moranLimitSet_iff {B : Set ℕ} {f : ℕ → ℝ} {ε : ℝ} {x : ℝ} :
    x ∈ moranLimitSet B f ε ↔
      ∀ M : ℕ, moranMult B f ε 0 ≤ M → x ∈ moranLevelSet B f ε M := by
  rw [moranLimitSet, Set.mem_iInter₂]

lemma isCompact_moranLevelSet (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) (M : ℕ) :
    IsCompact (moranLevelSet B f ε M) :=
  (moranCodeFinset B f ε M).isCompact_biUnion fun _ _ ↦ isCompact_closedCylinder _ _

lemma moranLevelSet_subset_Icc {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (M : ℕ) :
    moranLevelSet B f ε M ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.iUnion₂_subset fun _ hω ↦
    closedCylinder_subset_Icc_zero_one fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω j

lemma moranLevelSet_anti {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    Antitone (moranLevelSet B f ε) := by
  refine antitone_nat_of_succ_le fun M x hx ↦ ?_
  obtain ⟨ω, hω, hxω⟩ := Set.mem_iUnion₂.mp hx
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  have hle : cumLen t ℓ M ≤ cumLen t ℓ (M + 1) :=
    (strictMono_cumLen (one_le_moranWordLen hτ hε0 hε)).monotone (Nat.le_succ M)
  have hcongr :
      closedCylinder (moranDigitSeq t ℓ (restrictMoranCode (Nat.le_succ M) ω)) (cumLen t ℓ M) =
        closedCylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M) :=
    closedCylinder_congr fun j hj1 hjM ↦
      moranDigitSeq_congr_restrict (one_le_moranWordLen hτ hε0 hε)
        (Nat.le_succ M) ω hj1 hjM
  have hsub : closedCylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ (M + 1)) ⊆
      closedCylinder (moranDigitSeq t ℓ (restrictMoranCode (Nat.le_succ M) ω)) (cumLen t ℓ M) := by
    rw [hcongr]
    exact closedCylinder_mono_subset hle
      (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω j)
  exact Set.mem_iUnion₂.mpr
    ⟨restrictMoranCode (Nat.le_succ M) ω, restrictMoranCode_mem (Nat.le_succ M) hω, hsub hxω⟩

lemma isCompact_moranLimitSet (B : Set ℕ) (f : ℕ → ℝ) (ε : ℝ) :
    IsCompact (moranLimitSet B f ε) := by
  have hclosed : IsClosed (moranLimitSet B f ε) :=
    isClosed_iInter fun M ↦ isClosed_iInter fun _ ↦ (isCompact_moranLevelSet B f ε M).isClosed
  exact (isCompact_moranLevelSet B f ε (moranMult B f ε 0)).of_isClosed_subset hclosed
    (Set.iInter₂_subset (moranMult B f ε 0) le_rfl)

lemma moranLimitSet_subset_Icc {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    moranLimitSet B f ε ⊆ Set.Icc (0 : ℝ) 1 :=
  (Set.iInter₂_subset (moranMult B f ε 0) le_rfl).trans
    (moranLevelSet_subset_Icc hτ hε0 hε (moranMult B f ε 0))

lemma exists_mem_closedCylinder_inter_moranLimitSet {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M : ℕ} (hM : moranMult B f ε 0 ≤ M)
    {ω : MoranCode (moranMult B f ε) (moranWordLen B ε) M}
    (hω : ω ∈ moranCodeFinset B f ε M) :
    ∃ x : ℝ, x ∈ closedCylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω)
      (cumLen (moranMult B f ε) (moranWordLen B ε) M) ∩ moranLimitSet B f ε := by
  have _ := hM
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  let K : Set ℝ := closedCylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M)
  let F : ℕ → Set ℝ := fun n ↦ K ∩ moranLevelSet B f ε (M + n)
  have hK_comp : IsCompact K := isCompact_closedCylinder _ _
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    hK_comp.isClosed.inter (isCompact_moranLevelSet B f ε (M + n)).isClosed
  have hF_anti : Antitone F := fun a b hab ↦
    Set.inter_subset_inter_right K (moranLevelSet_anti hτ hε0 hε (Nat.add_le_add_left hab M))
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := by
    intro n
    let ωn : MoranCode t ℓ (M + n) := fun k ↦
      if hk : k.1 < M then ω ⟨k.1, hk⟩ else (nonempty_moranWordSet hτ hε0 hε _).choose
    have hωn_mem : ωn ∈ moranCodeFinset B f ε (M + n) := by
      rw [moranCodeFinset, Fintype.mem_piFinset]
      intro k
      dsimp only [ωn]
      split_ifs with hk
      · exact Fintype.mem_piFinset.mp hω ⟨k.1, hk⟩
      · exact (nonempty_moranWordSet hτ hε0 hε _).choose_spec
    have hωn_rest : restrictMoranCode (Nat.le_add_right M n) ωn = ω := by
      funext k
      simp [restrictMoranCode, ωn, k.2]
    let y : ℝ := infEvalInt 0 (moranDigitSeq t ℓ ωn)
    have hy : y ∈ closedCylinder (moranDigitSeq t ℓ ωn) (cumLen t ℓ (M + n)) :=
      openCylinder_subset_closedCylinder _ _
        (infEvalInt_zero_mem_openCylinder
          (fun j _ ↦ moranDigitSeq_pos hτ hε0 hε hωn_mem j) _)
    have hle : cumLen t ℓ M ≤ cumLen t ℓ (M + n) :=
      (strictMono_cumLen (one_le_moranWordLen hτ hε0 hε)).monotone (Nat.le_add_right M n)
    have hyK : y ∈ K := by
      have hcongr :
          closedCylinder (moranDigitSeq t ℓ (restrictMoranCode (Nat.le_add_right M n) ωn))
            (cumLen t ℓ M) =
          closedCylinder (moranDigitSeq t ℓ ωn) (cumLen t ℓ M) :=
        closedCylinder_congr fun j hj1 hjM ↦
          moranDigitSeq_congr_restrict (one_le_moranWordLen hτ hε0 hε)
            (Nat.le_add_right M n) ωn hj1 hjM
      have hsub : closedCylinder (moranDigitSeq t ℓ ωn) (cumLen t ℓ (M + n)) ⊆ K := by
        dsimp only [K]
        rw [← hωn_rest, hcongr]
        exact closedCylinder_mono_subset hle
          (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hωn_mem j)
      exact hsub hy
    have hyL : y ∈ moranLevelSet B f ε (M + n) :=
      Set.mem_iUnion₂.mpr ⟨ωn, hωn_mem, hy⟩
    exact ⟨y, hyK, hyL⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun n ↦ hF_anti (Nat.le_succ n)) hF_ne
    (hK_comp.inter (isCompact_moranLevelSet B f ε (M + 0))) hF_closed
  refine ⟨x, (Set.mem_iInter.mp hx 0).1, Set.mem_iInter₂.mpr fun q hqM ↦ ?_⟩
  by_cases hMq : M ≤ q
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hMq
    exact (Set.mem_iInter.mp hx n).2
  · exact moranLevelSet_anti hτ hε0 hε (by omega : q ≤ M) (Set.mem_iInter.mp hx 0).2

lemma nonempty_moranLimitSet {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    (moranLimitSet B f ε).Nonempty := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_moranCodeFinset hτ hε0 hε (moranMult B f ε 0)
  obtain ⟨x, hx⟩ := exists_mem_closedCylinder_inter_moranLimitSet hτ hε0 hε le_rfl hω₀
  exact ⟨x, hx.2⟩

lemma disjoint_closedCylinder_moranCode {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {f : ℕ → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2)
    {M₁ M₂ : ℕ} (hM : M₁ + 2 ≤ M₂)
    {ω₁ : MoranCode (moranMult B f ε) (moranWordLen B ε) M₁}
    (hω₁ : ω₁ ∈ moranCodeFinset B f ε M₁)
    {ω₂ : MoranCode (moranMult B f ε) (moranWordLen B ε) M₂}
    (hω₂ : ω₂ ∈ moranCodeFinset B f ε M₂)
    (hne : restrictMoranCode (by omega : M₁ ≤ M₂) ω₂ ≠ ω₁) :
    Disjoint (closedCylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω₁)
      (cumLen (moranMult B f ε) (moranWordLen B ε) M₁))
      (closedCylinder (moranDigitSeq (moranMult B f ε) (moranWordLen B ε) ω₂)
        (cumLen (moranMult B f ε) (moranWordLen B ε) M₂)) := by
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  have hℓ : ∀ j : ℕ, 1 ≤ ℓ j := one_le_moranWordLen hτ hε0 hε
  have hlen : cumLen t ℓ M₁ + 2 ≤ cumLen t ℓ M₂ := by
    have h3 : cumLen t ℓ (M₁ + 2) ≤ cumLen t ℓ M₂ := (strictMono_cumLen hℓ).monotone hM
    rw [cumLen_succ, cumLen_succ] at h3
    have := hℓ (blockIndex t M₁)
    have := hℓ (blockIndex t (M₁ + 1))
    omega
  have hex_diff : ∃ j : ℕ, 1 ≤ j ∧ j ≤ cumLen t ℓ M₁ ∧
      moranDigitSeq t ℓ ω₁ j ≠ moranDigitSeq t ℓ ω₂ j := by
    by_contra! hall
    apply hne
    funext k i
    have hkM₂ : k.1 < M₂ := lt_of_lt_of_le k.2 (by omega)
    have hj_le := cumLen_add_lt_le_cumLen hℓ k.2 i.2
    have heq := hall (cumLen t ℓ k.1 + i.1 + 1) (by omega) hj_le
    rw [moranDigitSeq_cumLen_add hℓ ω₁ k.2 i.2, moranDigitSeq_cumLen_add hℓ ω₂ hkM₂ i.2] at heq
    exact heq.symm
  exact disjoint_closedCylinder_of_exists_le_ne_of_add_two_le hlen
    (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω₁ j)
    (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε hω₂ j) hex_diff

private lemma moranWord_apply_eq_of_index_zero {B : Set ℕ} {ε : ℝ} {j : ℕ} (hj : j = 0)
    {w : Fin (moranWordLen B ε j) → ℕ} (hw : w ∈ moranWordSet B ε j)
    (i : Fin (moranWordLen B ε j)) :
    w i = blockBoundarySeq B ε 0 := by
  subst hj; exact moranWordSet_zero_spec hw i

private lemma moranWord_apply_lt_of_index_succ {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) {j m : ℕ} (hj : j = m + 1)
    {w : Fin (moranWordLen B ε j) → ℕ} (hw : w ∈ moranWordSet B ε j)
    (i : Fin (moranWordLen B ε j)) :
    w i < blockBoundarySeq B ε (m + 2) := by
  subst hj; exact moranWordSet_digit_lt_boundary hτ hε0 hε m hw i

private lemma blockBoundarySeq_le_moranWord_apply_of_index_succ {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) {j m : ℕ} (hj : j = m + 1)
    {w : Fin (moranWordLen B ε j) → ℕ} (hw : w ∈ moranWordSet B ε j)
    (i : Fin (moranWordLen B ε j)) :
    blockBoundarySeq B ε (m + 1) ≤ w i := by
  subst hj; exact (mem_measureBlockFinset_iff.mp (moranWordSet_succ_mem_block hτ hε0 hε m hw i)).1

/-- Inclusion $\Lambda \subseteq G(B, f)$ (using Eq. (4.5)). -/
theorem moranLimitSet_subset_slowlyGrowingPartialQuotientSet {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {f : ℕ → ℝ}
    (hf_ge : ∀ n : ℕ, 1 ≤ n → ((sInf (B ∩ Set.Ici 1) : ℕ) : ℝ) ≤ f n)
    (hf_tendsto : Tendsto f atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    moranLimitSet B f ε ⊆ slowlyGrowingPartialQuotientSet B f := by
  intro x hx
  let t := moranMult B f ε
  let ℓ := moranWordLen B ε
  have hℓ : ∀ j : ℕ, 1 ≤ ℓ j := one_le_moranWordLen hτ hε0 hε
  have ht : ∀ j : ℕ, 1 ≤ t j := one_le_moranMult B f ε
  have hex_code : ∀ M : ℕ, t 0 ≤ M →
      ∃ ω ∈ moranCodeFinset B f ε M,
        x ∈ closedCylinder (moranDigitSeq t ℓ ω) (cumLen t ℓ M) := by
    intro M hM
    dsimp only [t, ℓ]
    obtain ⟨ω, hω, hxω⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter₂.mp hx M hM)
    exact ⟨ω, hω, hxω⟩
  choose ω_of hω_mem hx_cyl using hex_code
  have hω_compat_step : ∀ {M : ℕ} (hM : t 0 ≤ M),
      restrictMoranCode (Nat.le_succ M) (ω_of (M + 1) (le_trans hM (Nat.le_succ M))) =
        ω_of M hM := by
    intro M hM
    have hM3 : t 0 ≤ M + 3 := by omega
    have h1 : restrictMoranCode (by omega : M ≤ M + 3) (ω_of (M + 3) hM3) = ω_of M hM := by
      by_contra hne
      exact Set.disjoint_left.mp
        (disjoint_closedCylinder_moranCode hτ hε0 hε (by omega : M + 2 ≤ M + 3)
          (hω_mem M hM) (hω_mem (M + 3) hM3) hne)
        (hx_cyl M hM) (hx_cyl (M + 3) hM3)
    have h2 : restrictMoranCode (by omega : M + 1 ≤ M + 3) (ω_of (M + 3) hM3) =
        ω_of (M + 1) (le_trans hM (Nat.le_succ M)) := by
      by_contra hne
      exact Set.disjoint_left.mp
        (disjoint_closedCylinder_moranCode hτ hε0 hε (by omega : (M + 1) + 2 ≤ M + 3)
          (hω_mem (M + 1) (le_trans hM (Nat.le_succ M))) (hω_mem (M + 3) hM3) hne)
        (hx_cyl (M + 1) (le_trans hM (Nat.le_succ M))) (hx_cyl (M + 3) hM3)
    rw [← h2, ← h1]
    rfl
  have hω_compat : ∀ {M₁ M₂ : ℕ} (h₁ : t 0 ≤ M₁) (h : M₁ ≤ M₂),
      restrictMoranCode h (ω_of M₂ (h₁.trans h)) = ω_of M₁ h₁ := by
    intro M₁ M₂ h₁ h
    induction h with
    | refl => rfl
    | @step M hM ih =>
      have htrans : restrictMoranCode (Nat.le_succ_of_le hM)
          (ω_of (M + 1) (le_trans (h₁.trans hM) (Nat.le_succ M))) =
          restrictMoranCode hM (restrictMoranCode (Nat.le_succ M)
            (ω_of (M + 1) (le_trans (h₁.trans hM) (Nat.le_succ M)))) := rfl
      rw [htrans, hω_compat_step (h₁.trans hM), ih]
  let a_x : ℕ → ℕ := fun n ↦
    if hn : 1 ≤ n then
      let M := max (t 0) (stepIndex t ℓ n + 1)
      moranDigitSeq t ℓ (ω_of M (le_max_left _ _)) n
    else 1
  have ha_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ a_x n := by
    intro n hn
    dsimp only [a_x]
    rw [dite_eq_left hn]
    exact moranDigitSeq_pos hτ hε0 hε (hω_mem _ _) n
  have ha_congr : ∀ {M : ℕ} (hM : t 0 ≤ M) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ cumLen t ℓ M),
      a_x n = moranDigitSeq t ℓ (ω_of M hM) n := by
    intro M hM n hn1 hn
    have hstep : stepIndex t ℓ n + 1 ≤ M := stepIndex_lt_of_le_cumLen hℓ hn1 hn
    let M₀ := max (t 0) (stepIndex t ℓ n + 1)
    have hM₀_le : M₀ ≤ M := max_le hM hstep
    have hn_le0 : n ≤ cumLen t ℓ M₀ :=
      (le_cumLen_stepIndex_succ hℓ n).trans ((strictMono_cumLen hℓ).monotone (le_max_right _ _))
    dsimp only [a_x]
    rw [dite_eq_left hn1, ← hω_compat (le_max_left (t 0) (stepIndex t ℓ n + 1)) hM₀_le]
    exact moranDigitSeq_congr_restrict hℓ hM₀_le (ω_of M hM) hn1 hn_le0
  let y : ℝ := infEvalInt 0 a_x
  have hy_irr : y ∈ irrationalUnitInterval := infEvalInt_zero_mem_irrationalUnitInterval ha_pos
  have hy_eq_x : y = x := by
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ)
    let M := max (t 0) M₀
    have hM_t0 : t 0 ≤ M := le_max_left _ _
    have hy_cyl : y ∈ closedCylinder (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M) := by
      have hcongr :
          closedCylinder (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M) =
            closedCylinder a_x (cumLen t ℓ M) :=
        closedCylinder_congr fun j hj1 hjM ↦ (ha_congr hM_t0 hj1 hjM).symm
      rw [hcongr]
      exact cylinder_subset_closedCylinder _ _ (infEvalInt_zero_mem_cylinder ha_pos _)
    have hdist_le : dist y x ≤
        Metric.diam (closedCylinder (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M)) :=
      Metric.dist_le_diam_of_mem (isCompact_closedCylinder _ _).isBounded hy_cyl (hx_cyl M hM_t0)
    have hdiam_le :
        Metric.diam (closedCylinder (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M)) ≤ δ := by
      have ha_pos_M : ∀ j : ℕ, 1 ≤ j → j ≤ cumLen t ℓ M →
          1 ≤ moranDigitSeq t ℓ (ω_of M hM_t0) j :=
        fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε (hω_mem M hM_t0) j
      have h1 : Metric.diam (closedCylinder (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M)) ≤
          1 / ((cfDenSeq (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M) : ℝ) ^ 2) := by
        rw [diam_closedCylinder, ← diam_cylinder ha_pos_M]
        · exact diam_cylinder_le_one_div_sq ha_pos_M
        · exact ha_pos_M
      have hden : (M : ℝ) ≤
          (cfDenSeq (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M) : ℝ) := by
        have hle1 : M ≤ cumLen t ℓ M := id_le_cumLen hℓ M
        have hle2 : cumLen t ℓ M ≤ cfDenSeq (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M) :=
          le_cfDenSeq (fun j _ _ ↦ moranDigitSeq_pos hτ hε0 hε (hω_mem M hM_t0) j)
        exact_mod_cast hle1.trans hle2
      have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity)
        (le_trans hM₀.le (by exact_mod_cast le_max_right (t 0) M₀))
      have hsq : 1 / ((cfDenSeq (moranDigitSeq t ℓ (ω_of M hM_t0)) (cumLen t ℓ M) : ℝ) ^ 2) ≤
          1 / (M : ℝ) := by
        refine one_div_le_one_div_of_le hM_pos ?_
        have hM1 : (1 : ℝ) ≤ M := by
          exact_mod_cast le_trans (one_le_moranMult B f ε 0) hM_t0
        nlinarith
      have hinv_δ : 1 / (M : ℝ) ≤ δ := by
        rw [div_le_iff₀ hM_pos]
        have h1δ : 1 ≤ (M₀ : ℝ) * δ := (div_le_iff₀ hδ).mp hM₀.le
        have hM0_M : (M₀ : ℝ) ≤ M := by exact_mod_cast le_max_right (t 0) M₀
        nlinarith
      exact h1.trans (hsq.trans hinv_δ)
    exact hdist_le.trans hdiam_le
  have hx_irr : x ∈ irrationalUnitInterval := hy_eq_x ▸ hy_irr
  have hcf_eq : ∀ n : ℕ, 1 ≤ n → cfDigit x n = a_x n := fun n hn ↦ by
    rw [← hy_eq_x]
    exact cfDigit_infEvalInt_zero ha_pos hn
  refine mem_slowlyGrowingPartialQuotientSet_iff.mpr ⟨hx_irr, ?_, ?_, ?_⟩
  · intro n hn
    rw [hcf_eq n hn]
    let M := max (t 0) (stepIndex t ℓ n + 1)
    have hstep : stepIndex t ℓ n < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hoff := stepIndex_offset_lt (t := t) hℓ hn
    dsimp only [a_x, moranDigitSeq]
    rw [dite_eq_left hn, dite_eq_left ⟨hstep, hn⟩, dite_eq_left hoff]
    exact (moranWordSet_digit_mem_B_pos hτ hε0 hε _
      (Fintype.mem_piFinset.mp (hω_mem M (le_max_left _ _)) ⟨stepIndex t ℓ n, hstep⟩) _).1
  · intro n hn
    rw [hcf_eq n hn]
    let M := max (t 0) (stepIndex t ℓ n + 1)
    have hstep : stepIndex t ℓ n < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hoff := stepIndex_offset_lt (t := t) hℓ hn
    have hdig_eq : a_x n =
        (ω_of M (le_max_left _ _) ⟨stepIndex t ℓ n, hstep⟩)
          ⟨n - 1 - cumLen t ℓ (stepIndex t ℓ n), hoff⟩ := by
      dsimp only [a_x, moranDigitSeq]
      rw [dite_eq_left hn, dite_eq_left ⟨hstep, hn⟩, dite_eq_left hoff]
    rw [hdig_eq]
    by_cases hm0 : blockIndex t (stepIndex t ℓ n) = 0
    · rw [moranWord_apply_eq_of_index_zero hm0
        (Fintype.mem_piFinset.mp (hω_mem M (le_max_left _ _)) ⟨stepIndex t ℓ n, hstep⟩) _,
        blockBoundarySeq_zero]
      exact hf_ge n hn
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hlt_b : (((ω_of M (le_max_left _ _) ⟨stepIndex t ℓ n, hstep⟩)
          ⟨n - 1 - cumLen t ℓ (stepIndex t ℓ n), hoff⟩ : ℕ) : ℝ) ≤
          (blockBoundarySeq B ε (m + 2) : ℝ) := by
        exact_mod_cast (moranWord_apply_lt_of_index_succ hτ hε0 hε hm
          (Fintype.mem_piFinset.mp (hω_mem M (le_max_left _ _)) ⟨stepIndex t ℓ n, hstep⟩) _).le
      have hn_ge : cumLen t ℓ (blockPrefixCount t (m + 1)) + 1 ≤ n := by
        have h1 : blockPrefixCount t (m + 1) ≤ stepIndex t ℓ n := by
          rw [Nat.succ_eq_add_one] at hm
          rw [← hm]
          exact blockPrefixCount_le_blockIndex ht (stepIndex t ℓ n)
        have h2 : cumLen t ℓ (blockPrefixCount t (m + 1)) ≤ cumLen t ℓ (stepIndex t ℓ n) :=
          (strictMono_cumLen hℓ).monotone h1
        have h3 := cumLen_stepIndex_lt (t := t) hℓ hn
        omega
      exact hlt_b.trans (blockBoundarySeq_le_f_of_ge_cumLen B hf_tendsto ε m n hn_ge)
  · rw [tendsto_atTop_atTop]
    intro K
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
      ((tendsto_blockBoundarySeq hτ hε0 hε).eventually_ge_atTop K)
    refine ⟨cumLen t ℓ (blockPrefixCount t (m₀ + 1)) + 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    rw [hcf_eq n hn1]
    have hm_ge : m₀ + 1 ≤ blockIndex t (stepIndex t ℓ n) :=
      blockIndex_stepIndex_ge_of_gt_cumLen ht hℓ (by omega)
    let M := max (t 0) (stepIndex t ℓ n + 1)
    have hstep : stepIndex t ℓ n < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hoff := stepIndex_offset_lt (t := t) hℓ hn1
    have hdig_eq : a_x n =
        (ω_of M (le_max_left _ _) ⟨stepIndex t ℓ n, hstep⟩)
          ⟨n - 1 - cumLen t ℓ (stepIndex t ℓ n), hoff⟩ := by
      dsimp only [a_x, moranDigitSeq]
      rw [dite_eq_left hn1, dite_eq_left ⟨hstep, hn1⟩, dite_eq_left hoff]
    rw [hdig_eq]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : blockIndex t (stepIndex t ℓ n) ≠ 0)
    exact le_trans (hm₀ (m + 1) (by omega))
      (blockBoundarySeq_le_moranWord_apply_of_index_succ hτ hε0 hε hm
        (Fintype.mem_piFinset.mp (hω_mem M (le_max_left _ _)) ⟨stepIndex t ℓ n, hstep⟩) _)

end MoranCodes

end Papers.arxiv_2111_02694
