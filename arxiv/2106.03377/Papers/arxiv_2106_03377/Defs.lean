module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Dimitrov, "On the Skew-Symmetric
   Binary Sequences and the Merit Factor Problem", arXiv:2106.03377 (v1),
   https://arxiv.org/abs/2106.03377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric Binary Sequences, Aperiodic Autocorrelation, and Merit Factor

Foundational definitions and structural lemmas for binary sequences `b : Fin n → ℤ` taking values
in `{-1, 1}`, their aperiodic autocorrelation sidelobes, peak sidelobe level, energy, merit
factor, skew-symmetry for odd lengths `n = 2 * l + 1`, symmetric bit-pair flips, and bitwise
negation.

## Main declarations

- `Papers.arxiv_2106_03377.IsBinarySeq`: predicate that every entry lies in `{-1, 1}`.
- `Papers.arxiv_2106_03377.IsSkewSymmetric`: Golay skew-symmetry `b (l - i) = (-1)^i * b (l + i)`.
- `Papers.arxiv_2106_03377.aperiodicAutoCorr`: aperiodic autocorrelation `C_u(b)`.
- `Papers.arxiv_2106_03377.revAperiodicAutoCorr`: reversed sidelobe array `\hat{C}_i(b)`.
- `Papers.arxiv_2106_03377.sidelobeOneBased`: 1-based sidelobe indexing `S_r = \hat{C}_{r-1}(b)`.
- `Papers.arxiv_2106_03377.peakSidelobeLevel`: peak sidelobe level `B_{\mathrm{PSL}}`.
- `Papers.arxiv_2106_03377.energy`: sidelobe energy `\mathbb{E}(b)`.
- `Papers.arxiv_2106_03377.meritFactor`: merit factor `\mathbb{MF}(b) = n^2 / (2 \mathbb{E}(b))`.
- `Papers.arxiv_2106_03377.flipPair`: symmetric pair flip `L^q` at indices `q` and `2 * l - q`.
- `Papers.arxiv_2106_03377.negSeq`: bitwise negation `\overline{b}`.

## Source correspondence

- `bare_jrnl.tex:109` (`sec:prelims`): `IsBinarySeq`, `aperiodicAutoCorr`, `peakSidelobeLevel`,
  `energy`, `meritFactor`, `revAperiodicAutoCorr`, and PSL invariance under reversal.
- `bare_jrnl.tex:114-142` (`sec:problemRevisited`): `sidelobeOneBased`, `IsSkewSymmetric`,
  vanishing of odd-lag autocorrelations and even 1-based sidelobes, and `flipPair` preservation.
- `bare_jrnl.tex:697-698` (`sec:fitness`): `negSeq` invariance of autocorrelations and merit factor.

## Formalization Notes

- In `bare_jrnl.tex:87` (Introduction prose), the paper states that even-indexed aperiodic
  autocorrelations `C_u` of a skew-symmetric sequence vanish; in fact, odd-indexed autocorrelations
  `C_u` (`u` odd) vanish, corresponding to odd 0-based indices `i = 2 * l - u` in `S[i]` and even
  1-based indices `r = i + 1` in `S_r` (as correctly stated in `bare_jrnl.tex:127, 151`).
-/

namespace Papers.arxiv_2106_03377

@[expose] public section

/-- A finite sequence `b : Fin n → ℤ` is binary if every coordinate belongs to `{-1, 1}`. -/
def IsBinarySeq {n : ℕ} (b : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, b i = 1 ∨ b i = -1

theorem isBinarySeq_def {n : ℕ} (b : Fin n → ℤ) :
    IsBinarySeq b = ∀ i : Fin n, b i = 1 ∨ b i = -1 := rfl

@[simp]
theorem isBinarySeq_iff {n : ℕ} {b : Fin n → ℤ} :
    IsBinarySeq b ↔ ∀ i : Fin n, b i = 1 ∨ b i = -1 := Iff.rfl

theorem IsBinarySeq.sq_eq_one {n : ℕ} {b : Fin n → ℤ} (hb : IsBinarySeq b) (i : Fin n) :
    b i ^ 2 = 1 := by
  rcases hb i with h | h <;> simp [h]

theorem IsBinarySeq.mul_self {n : ℕ} {b : Fin n → ℤ} (hb : IsBinarySeq b) (i : Fin n) :
    b i * b i = 1 := by
  rcases hb i with h | h <;> simp [h]

theorem isBinarySeq_iff_sq_eq_one {n : ℕ} {b : Fin n → ℤ} :
    IsBinarySeq b ↔ ∀ i : Fin n, b i ^ 2 = 1 := by
  refine ⟨fun hb i ↦ hb.sq_eq_one i, fun h i ↦ ?_⟩
  have h1 : (b i - 1) * (b i + 1) = 0 := by
    calc
      (b i - 1) * (b i + 1) = b i ^ 2 - 1 := by ring
      _ = 0 := by rw [h i, sub_self]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Aperiodic autocorrelation `C_u(b) = ∑_{j=0}^{n-u-1} b_j b_{j+u}` for lag `u : ℕ`. -/
def aperiodicAutoCorr {n : ℕ} (b : Fin n → ℤ) (u : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n - u),
    if h : j + u < n then b ⟨j, by omega⟩ * b ⟨j + u, h⟩ else 0

theorem aperiodicAutoCorr_def {n : ℕ} (b : Fin n → ℤ) (u : ℕ) :
    aperiodicAutoCorr b u =
      ∑ j ∈ Finset.range (n - u),
        if h : j + u < n then b ⟨j, by omega⟩ * b ⟨j + u, h⟩ else 0 := rfl

theorem aperiodicAutoCorr_zero_of_isBinarySeq {n : ℕ} {b : Fin n → ℤ} (hb : IsBinarySeq b) :
    aperiodicAutoCorr b 0 = (n : ℤ) := by
  rw [aperiodicAutoCorr_def]
  simp only [Nat.sub_zero, add_zero]
  have hterm : ∀ j ∈ Finset.range n,
      (if h : j < n then b ⟨j, by omega⟩ * b ⟨j, h⟩ else 0) = 1 := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    rw [dite_eq_left_of_eq_true (eq_true hjn)]
    exact hb.mul_self ⟨j, hjn⟩
  rw [Finset.sum_congr rfl hterm]
  simp

theorem aperiodicAutoCorr_eq_zero_of_le {n : ℕ} (b : Fin n → ℤ) {u : ℕ} (hu : n ≤ u) :
    aperiodicAutoCorr b u = 0 := by
  rw [aperiodicAutoCorr_def]
  have h0 : n - u = 0 := by omega
  rw [h0, Finset.range_zero, Finset.sum_empty]

theorem aperiodicAutoCorr_sub_one {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℤ) :
    aperiodicAutoCorr b (n - 1) = b ⟨0, by omega⟩ * b ⟨n - 1, by omega⟩ := by
  rw [aperiodicAutoCorr_def]
  have h1 : n - (n - 1) = 1 := by omega
  rw [h1, Finset.range_one, Finset.sum_singleton,
    dite_eq_left_of_eq_true (eq_true (by omega : 0 + (n - 1) < n))]
  congr 2
  ext
  dsimp
  omega

/-- Reversed sidelobe indexing `\hat{C}_i(b) = C_{n-i-1}(b)` for `i < n` (and `0` for `n ≤ i`). -/
def revAperiodicAutoCorr {n : ℕ} (b : Fin n → ℤ) (i : ℕ) : ℤ :=
  if _ : i < n then aperiodicAutoCorr b (n - i - 1) else 0

theorem revAperiodicAutoCorr_def {n : ℕ} (b : Fin n → ℤ) (i : ℕ) :
    revAperiodicAutoCorr b i = if _ : i < n then aperiodicAutoCorr b (n - i - 1) else 0 := rfl

@[simp]
theorem revAperiodicAutoCorr_of_lt {n : ℕ} (b : Fin n → ℤ) {i : ℕ} (hi : i < n) :
    revAperiodicAutoCorr b i = aperiodicAutoCorr b (n - i - 1) :=
  dite_eq_left_of_eq_true (eq_true hi)

@[simp]
theorem revAperiodicAutoCorr_of_ge {n : ℕ} (b : Fin n → ℤ) {i : ℕ} (hi : n ≤ i) :
    revAperiodicAutoCorr b i = 0 :=
  dite_eq_right_of_eq_false (eq_false (by omega))

theorem revAperiodicAutoCorr_eq_sum {n : ℕ} (b : Fin n → ℤ) {i : ℕ} (hi : i < n) :
    revAperiodicAutoCorr b i =
      ∑ j ∈ Finset.range (i + 1),
        if h : j + n - i - 1 < n then b ⟨j, by omega⟩ * b ⟨j + n - i - 1, h⟩ else 0 := by
  rw [revAperiodicAutoCorr_of_lt b hi, aperiodicAutoCorr_def]
  have hlen : n - (n - i - 1) = i + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < i + 1 := Finset.mem_range.mp hj
  have h1 : j + (n - i - 1) < n := by omega
  have h2 : j + n - i - 1 < n := by omega
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 2
  ext
  dsimp
  omega

/-- 1-based sidelobe array entry `S_r = S[r - 1] = \hat{C}_{r - 1}(b)` for `1 ≤ r ≤ n`. -/
def sidelobeOneBased {n : ℕ} (b : Fin n → ℤ) (r : ℕ) : ℤ :=
  if _ : 1 ≤ r ∧ r ≤ n then revAperiodicAutoCorr b (r - 1) else 0

theorem sidelobeOneBased_def {n : ℕ} (b : Fin n → ℤ) (r : ℕ) :
    sidelobeOneBased b r =
      if _ : 1 ≤ r ∧ r ≤ n then revAperiodicAutoCorr b (r - 1) else 0 := rfl

@[simp]
theorem sidelobeOneBased_of_mem {n : ℕ} (b : Fin n → ℤ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    sidelobeOneBased b r = revAperiodicAutoCorr b (r - 1) :=
  dite_eq_left_of_eq_true (eq_true ⟨hr1, hr2⟩)

@[simp]
theorem sidelobeOneBased_zero {n : ℕ} (b : Fin n → ℤ) :
    sidelobeOneBased b 0 = 0 :=
  dite_eq_right_of_eq_false (eq_false (by omega))

@[simp]
theorem sidelobeOneBased_of_gt {n : ℕ} (b : Fin n → ℤ) {r : ℕ} (hr : n < r) :
    sidelobeOneBased b r = 0 :=
  dite_eq_right_of_eq_false (eq_false (by omega))

theorem sidelobeOneBased_eq_sum_range {n : ℕ} (b : Fin n → ℤ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    sidelobeOneBased b r =
      ∑ j ∈ Finset.range r,
        if h : n + j - r < n then b ⟨j, by omega⟩ * b ⟨n + j - r, h⟩ else 0 := by
  rw [sidelobeOneBased_of_mem b hr1 hr2, revAperiodicAutoCorr_eq_sum b (by omega)]
  have hlen : r - 1 + 1 = r := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < r := Finset.mem_range.mp hj
  have h1 : j + n - (r - 1) - 1 < n := by omega
  have h2 : n + j - r < n := by omega
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 2
  ext
  dsimp
  omega

theorem sidelobeOneBased_eq_sum_icc {n : ℕ} (b : Fin n → ℤ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    sidelobeOneBased b r =
      ∑ i ∈ Finset.Icc 1 r,
        if h : 1 ≤ i ∧ n + i - r - 1 < n then
          b ⟨i - 1, by omega⟩ * b ⟨n + i - r - 1, h.2⟩
        else 0 := by
  rw [sidelobeOneBased_eq_sum_range b hr1 hr2]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < r := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hj' : j < r := Finset.mem_range.mp hj
    have h1 : n + j - r < n := by omega
    have h2 : 1 ≤ j + 1 ∧ n + (j + 1) - r - 1 < n := by omega
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    congr 2
    ext
    dsimp
    omega

/-- Peak sidelobe level `B_{\mathrm{PSL}} = \max_{0 < u < n} |C_u(b)|` in `ℕ`. -/
def peakSidelobeLevel {n : ℕ} (b : Fin n → ℤ) : ℕ :=
  (Finset.Icc 1 (n - 1)).sup fun u ↦ (aperiodicAutoCorr b u).natAbs

theorem peakSidelobeLevel_def {n : ℕ} (b : Fin n → ℤ) :
    peakSidelobeLevel b =
      (Finset.Icc 1 (n - 1)).sup fun u ↦ (aperiodicAutoCorr b u).natAbs := rfl

theorem peakSidelobeLevel_eq_sup_rev {n : ℕ} (b : Fin n → ℤ) :
    peakSidelobeLevel b =
      (Finset.range (n - 1)).sup fun i ↦ (revAperiodicAutoCorr b i).natAbs := by
  rw [peakSidelobeLevel_def]
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
    have hi : n - u - 1 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
    have heq : revAperiodicAutoCorr b (n - u - 1) = aperiodicAutoCorr b u := by
      rw [revAperiodicAutoCorr_of_lt b (by omega)]
      congr 1
      omega
    rw [← heq]
    exact Finset.le_sup (f := fun i ↦ (revAperiodicAutoCorr b i).natAbs) hi
  · refine Finset.sup_le fun i hi ↦ ?_
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    have hu : n - i - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [revAperiodicAutoCorr_of_lt b (by omega)]
    exact Finset.le_sup (f := fun u ↦ (aperiodicAutoCorr b u).natAbs) hu

/-- Sidelobe energy `\mathbb{E}(b) = \sum_{u=1}^{n-1} C_u(b)^2`. -/
def energy {n : ℕ} (b : Fin n → ℤ) : ℤ :=
  ∑ u ∈ Finset.Icc 1 (n - 1), aperiodicAutoCorr b u ^ 2

theorem energy_def {n : ℕ} (b : Fin n → ℤ) :
    energy b = ∑ u ∈ Finset.Icc 1 (n - 1), aperiodicAutoCorr b u ^ 2 := rfl

theorem energy_nonneg {n : ℕ} (b : Fin n → ℤ) : 0 ≤ energy b := by
  rw [energy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_eq_sum_sidelobeOneBased {n : ℕ} (b : Fin n → ℤ) :
    energy b = ∑ r ∈ Finset.Icc 1 (n - 1), sidelobeOneBased b r ^ 2 := by
  rw [energy_def]
  refine Finset.sum_bij (fun u _ ↦ n - u) ?_ ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro u₁ hu₁ u₂ hu₂ h
    rcases Finset.mem_Icc.mp hu₁ with ⟨_, h12⟩
    rcases Finset.mem_Icc.mp hu₂ with ⟨_, h22⟩
    omega
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
    exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
    rw [sidelobeOneBased_of_mem b (by omega) (by omega), revAperiodicAutoCorr_of_lt b (by omega)]
    congr 2
    omega

theorem one_le_energy_of_isBinarySeq {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℤ} (hb : IsBinarySeq b) :
    1 ≤ energy b := by
  rw [energy_def]
  have hmem : n - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hle : aperiodicAutoCorr b (n - 1) ^ 2 ≤
      ∑ u ∈ Finset.Icc 1 (n - 1), aperiodicAutoCorr b u ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem
  have hval : aperiodicAutoCorr b (n - 1) ^ 2 = 1 := by
    rw [aperiodicAutoCorr_sub_one (by omega) b, mul_pow, hb.sq_eq_one, hb.sq_eq_one, one_mul]
  linarith

/-- Merit factor `\mathbb{MF}(b) = n^2 / (2 \mathbb{E}(b))`. -/
noncomputable def meritFactor {n : ℕ} (b : Fin n → ℤ) : ℝ :=
  ((n : ℝ) ^ 2) / (2 * (energy b : ℝ))

theorem meritFactor_def {n : ℕ} (b : Fin n → ℤ) :
    meritFactor b = ((n : ℝ) ^ 2) / (2 * (energy b : ℝ)) := rfl

theorem meritFactor_pos_of_isBinarySeq {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℤ} (hb : IsBinarySeq b) :
    0 < meritFactor b := by
  rw [meritFactor_def]
  have he : (1 : ℝ) ≤ (energy b : ℝ) := by exact_mod_cast one_le_energy_of_isBinarySeq hn hb
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- A sequence `b : Fin (2 * l + 1) → ℤ` is skew-symmetric if
`b (l - i) = (-1)^i * b (l + i)` for all `0 ≤ i ≤ l`. -/
def IsSkewSymmetric (l : ℕ) (b : Fin (2 * l + 1) → ℤ) : Prop :=
  ∀ i : ℕ, (hi : i ≤ l) → b ⟨l - i, by omega⟩ = (-1 : ℤ) ^ i * b ⟨l + i, by omega⟩

theorem isSkewSymmetric_def (l : ℕ) (b : Fin (2 * l + 1) → ℤ) :
    IsSkewSymmetric l b =
      ∀ i : ℕ, (hi : i ≤ l) → b ⟨l - i, by omega⟩ = (-1 : ℤ) ^ i * b ⟨l + i, by omega⟩ := rfl

theorem neg_one_pow_eq_of_mod_two {a c : ℕ} (h : a % 2 = c % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ c := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have hc : c % 2 = 0 := by omega
    obtain ⟨ka, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
    obtain ⟨kc, rfl⟩ := Nat.dvd_of_mod_eq_zero hc
    simp [pow_mul]
  · have hc : c % 2 = 1 := by omega
    have ha' : a = 2 * (a / 2) + 1 := by omega
    have hc' : c = 2 * (c / 2) + 1 := by omega
    rw [ha', hc']
    simp [pow_add, pow_mul]

theorem IsSkewSymmetric.reflected {l : ℕ} {b : Fin (2 * l + 1) → ℤ}
    (hb : IsSkewSymmetric l b) (q : ℕ) (hq : q < 2 * l + 1) :
    b ⟨q, hq⟩ = (-1 : ℤ) ^ (l + q) * b ⟨2 * l - q, by omega⟩ := by
  by_cases hql : q ≤ l
  · have h := hb (l - q) (by omega)
    have hidx1 : (⟨l - (l - q), by omega⟩ : Fin (2 * l + 1)) = ⟨q, hq⟩ := by
      ext; dsimp; omega
    have hidx2 : (⟨l + (l - q), by omega⟩ : Fin (2 * l + 1)) = ⟨2 * l - q, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx1, hidx2] at h
    rw [h, neg_one_pow_eq_of_mod_two (by omega : (l - q) % 2 = (l + q) % 2)]
  · have h := hb (q - l) (by omega)
    have hidx1 : (⟨l - (q - l), by omega⟩ : Fin (2 * l + 1)) = ⟨2 * l - q, by omega⟩ := by
      ext; dsimp; omega
    have hidx2 : (⟨l + (q - l), by omega⟩ : Fin (2 * l + 1)) = ⟨q, hq⟩ := by
      ext; dsimp; omega
    rw [hidx1, hidx2] at h
    have hpow : (-1 : ℤ) ^ (q - l) = (-1 : ℤ) ^ (l + q) :=
      neg_one_pow_eq_of_mod_two (by omega : (q - l) % 2 = (l + q) % 2)
    rw [h, hpow, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (l + q) 2, pow_mul, neg_one_sq,
      one_pow, one_mul]

/-- Odd-lag aperiodic autocorrelations of a skew-symmetric sequence vanish. -/
theorem IsSkewSymmetric.aperiodicAutoCorr_eq_zero_of_odd {l : ℕ} {b : Fin (2 * l + 1) → ℤ}
    (hb : IsSkewSymmetric l b) {u : ℕ} (hu : Odd u) :
    aperiodicAutoCorr b u = 0 := by
  by_cases hun : 2 * l + 1 ≤ u
  · exact aperiodicAutoCorr_eq_zero_of_le b hun
  · rw [aperiodicAutoCorr_def]
    obtain ⟨k, hk⟩ := hu
    have hinv : ∀ j ∈ Finset.range (2 * l + 1 - u),
        (if h : (2 * l - u - j) + u < 2 * l + 1 then
          b ⟨2 * l - u - j, by omega⟩ * b ⟨(2 * l - u - j) + u, h⟩ else 0) =
          -(if h : j + u < 2 * l + 1 then b ⟨j, by omega⟩ * b ⟨j + u, h⟩ else 0) := by
      intro j hj
      have hj' : j < 2 * l + 1 - u := Finset.mem_range.mp hj
      have ha : (2 * l - u - j) + u < 2 * l + 1 := by omega
      have hb' : j + u < 2 * l + 1 := by omega
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb')]
      have h1 := hb.reflected (2 * l - u - j) (by omega)
      have h2 := hb.reflected ((2 * l - u - j) + u) ha
      have hidx1 : (⟨2 * l - (2 * l - u - j), by omega⟩ : Fin (2 * l + 1)) =
          ⟨j + u, hb'⟩ := by ext; dsimp; omega
      have hidx2 : (⟨2 * l - ((2 * l - u - j) + u), by omega⟩ : Fin (2 * l + 1)) =
          ⟨j, by omega⟩ := by ext; dsimp; omega
      rw [hidx1] at h1
      rw [hidx2] at h2
      rw [h1, h2]
      have hpow : (-1 : ℤ) ^ (l + (2 * l - u - j)) * (-1 : ℤ) ^ (l + (2 * l - u - j + u)) =
          -1 := by
        rw [← pow_add]
        have hmod : (l + (2 * l - u - j) + (l + (2 * l - u - j + u))) % 2 = 1 % 2 := by
          omega
        rw [neg_one_pow_eq_of_mod_two hmod]
        norm_num
      calc
        (-1 : ℤ) ^ (l + (2 * l - u - j)) * b ⟨j + u, hb'⟩ *
            ((-1 : ℤ) ^ (l + (2 * l - u - j + u)) * b ⟨j, by omega⟩) =
          ((-1 : ℤ) ^ (l + (2 * l - u - j)) * (-1 : ℤ) ^ (l + (2 * l - u - j + u))) *
            (b ⟨j, by omega⟩ * b ⟨j + u, hb'⟩) := by ring
        _ = -(b ⟨j, by omega⟩ * b ⟨j + u, hb'⟩) := by rw [hpow]; ring
    have hsum : ∑ j ∈ Finset.range (2 * l + 1 - u),
          (if h : (2 * l - u - j) + u < 2 * l + 1 then
            b ⟨2 * l - u - j, by omega⟩ * b ⟨(2 * l - u - j) + u, h⟩ else 0) =
        ∑ j ∈ Finset.range (2 * l + 1 - u),
          (if h : j + u < 2 * l + 1 then b ⟨j, by omega⟩ * b ⟨j + u, h⟩ else 0) := by
      refine Finset.sum_bij (fun j _ ↦ 2 * l - u - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : j < 2 * l + 1 - u := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have hj₁' : j₁ < 2 * l + 1 - u := Finset.mem_range.mp hj₁
        have hj₂' : j₂ < 2 * l + 1 - u := Finset.mem_range.mp hj₂
        omega
      · intro j hj
        have hj' : j < 2 * l + 1 - u := Finset.mem_range.mp hj
        exact ⟨2 * l - u - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rfl
    have hneg : ∑ j ∈ Finset.range (2 * l + 1 - u),
          (if h : (2 * l - u - j) + u < 2 * l + 1 then
            b ⟨2 * l - u - j, by omega⟩ * b ⟨(2 * l - u - j) + u, h⟩ else 0) =
        -(∑ j ∈ Finset.range (2 * l + 1 - u),
          (if h : j + u < 2 * l + 1 then b ⟨j, by omega⟩ * b ⟨j + u, h⟩ else 0)) := by
      rw [Finset.sum_congr rfl hinv, Finset.sum_neg_distrib]
    linarith

/-- Odd-indexed entries of `S[i] = \hat{C}_i(b)` vanish for skew-symmetric sequences. -/
theorem IsSkewSymmetric.revAperiodicAutoCorr_eq_zero_of_odd {l : ℕ} {b : Fin (2 * l + 1) → ℤ}
    (hb : IsSkewSymmetric l b) {i : ℕ} (hi : Odd i) :
    revAperiodicAutoCorr b i = 0 := by
  by_cases hin : i < 2 * l + 1
  · rw [revAperiodicAutoCorr_of_lt b hin]
    obtain ⟨k, hk⟩ := hi
    exact hb.aperiodicAutoCorr_eq_zero_of_odd ⟨l - k - 1, by omega⟩
  · exact revAperiodicAutoCorr_of_ge b (by omega)

/-- Even 1-based sidelobes `S_e` vanish for skew-symmetric sequences. -/
theorem IsSkewSymmetric.sidelobeOneBased_eq_zero_of_even {l : ℕ} {b : Fin (2 * l + 1) → ℤ}
    (hb : IsSkewSymmetric l b) {e : ℕ} (he : Even e) :
    sidelobeOneBased b e = 0 := by
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · exact sidelobeOneBased_zero b
  · by_cases hen : e ≤ 2 * l + 1
    · rw [sidelobeOneBased_of_mem b hepos hen]
      obtain ⟨k, hk⟩ := he
      exact hb.revAperiodicAutoCorr_eq_zero_of_odd ⟨k - 1, by omega⟩
    · exact sidelobeOneBased_of_gt b (by omega)

/-- Symmetric bit-pair flip `L^q` flipping entries `q` and `2 * l - q` of a length-`2 * l + 1`
sequence. -/
def flipPair (l q : ℕ) (b : Fin (2 * l + 1) → ℤ) : Fin (2 * l + 1) → ℤ :=
  fun x ↦ if x.1 = q ∨ x.1 = 2 * l - q then -b x else b x

theorem flipPair_def (l q : ℕ) (b : Fin (2 * l + 1) → ℤ) :
    flipPair l q b = fun x ↦ if x.1 = q ∨ x.1 = 2 * l - q then -b x else b x := rfl

@[simp]
theorem flipPair_apply (l q : ℕ) (b : Fin (2 * l + 1) → ℤ) (x : Fin (2 * l + 1)) :
    flipPair l q b x = if x.1 = q ∨ x.1 = 2 * l - q then -b x else b x := rfl

theorem flipPair_eq_neg_left {l q : ℕ} (hq : q < 2 * l + 1) (b : Fin (2 * l + 1) → ℤ) :
    flipPair l q b ⟨q, hq⟩ = -b ⟨q, hq⟩ := by
  simp

theorem flipPair_eq_neg_right {l q : ℕ} (hq : q < 2 * l + 1) (b : Fin (2 * l + 1) → ℤ) :
    flipPair l q b ⟨2 * l - q, by omega⟩ = -b ⟨2 * l - q, by omega⟩ := by
  simp

theorem flipPair_eq_of_ne {l q : ℕ} (b : Fin (2 * l + 1) → ℤ) {x : Fin (2 * l + 1)}
    (hx1 : x.1 ≠ q) (hx2 : x.1 ≠ 2 * l - q) :
    flipPair l q b x = b x := by
  simp [hx1, hx2]

theorem flipPair_flipPair (l q : ℕ) (b : Fin (2 * l + 1) → ℤ) :
    flipPair l q (flipPair l q b) = b := by
  ext x
  by_cases hx : x.1 = q ∨ x.1 = 2 * l - q
  · simp [hx]
  · simp [hx]

theorem IsBinarySeq.flipPair {l : ℕ} (q : ℕ) {b : Fin (2 * l + 1) → ℤ} (hb : IsBinarySeq b) :
    IsBinarySeq (Papers.arxiv_2106_03377.flipPair l q b) := by
  intro x
  by_cases hx : x.1 = q ∨ x.1 = 2 * l - q
  · rcases hb x with h | h <;> simp [hx, h]
  · simp only [flipPair_apply, hx, ↓reduceIte]
    exact hb x

theorem IsSkewSymmetric.flipPair {l q : ℕ} (hq : q < l) {b : Fin (2 * l + 1) → ℤ}
    (hb : IsSkewSymmetric l b) :
    IsSkewSymmetric l (Papers.arxiv_2106_03377.flipPair l q b) := by
  intro i hi
  by_cases hiq : l - i = q
  · have hli : l + i = 2 * l - q := by omega
    simp only [flipPair_apply, hiq, true_or, ↓reduceIte, hli, or_true]
    have horig := hb i hi
    simp only [hiq, hli] at horig
    rw [horig]
    ring
  · have hne1 : ¬(l - i = q ∨ l - i = 2 * l - q) := by omega
    have hne2 : ¬(l + i = q ∨ l + i = 2 * l - q) := by omega
    simp only [flipPair_apply, hne1, ↓reduceIte, hne2]
    exact hb i hi

/-- Bitwise negation `\overline{b}` flipping every sign of `b`. -/
def negSeq {n : ℕ} (b : Fin n → ℤ) : Fin n → ℤ :=
  fun x ↦ -b x

theorem negSeq_def {n : ℕ} (b : Fin n → ℤ) :
    negSeq b = fun x ↦ -b x := rfl

@[simp]
theorem negSeq_apply {n : ℕ} (b : Fin n → ℤ) (x : Fin n) :
    negSeq b x = -b x := rfl

theorem IsBinarySeq.negSeq {n : ℕ} {b : Fin n → ℤ} (hb : IsBinarySeq b) :
    IsBinarySeq (Papers.arxiv_2106_03377.negSeq b) := by
  intro x
  rcases hb x with h | h <;> simp [h]

theorem IsSkewSymmetric.negSeq {l : ℕ} {b : Fin (2 * l + 1) → ℤ} (hb : IsSkewSymmetric l b) :
    IsSkewSymmetric l (Papers.arxiv_2106_03377.negSeq b) := by
  intro i hi
  simp only [negSeq_apply]
  rw [hb i hi]
  ring

@[simp]
theorem aperiodicAutoCorr_negSeq {n : ℕ} (b : Fin n → ℤ) (u : ℕ) :
    aperiodicAutoCorr (negSeq b) u = aperiodicAutoCorr b u := by
  simp [aperiodicAutoCorr_def]

@[simp]
theorem revAperiodicAutoCorr_negSeq {n : ℕ} (b : Fin n → ℤ) (i : ℕ) :
    revAperiodicAutoCorr (negSeq b) i = revAperiodicAutoCorr b i := by
  by_cases hi : i < n
  · simp [hi]
  · rw [revAperiodicAutoCorr_def, revAperiodicAutoCorr_def,
      dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]

@[simp]
theorem sidelobeOneBased_negSeq {n : ℕ} (b : Fin n → ℤ) (r : ℕ) :
    sidelobeOneBased (negSeq b) r = sidelobeOneBased b r := by
  by_cases hr : 1 ≤ r ∧ r ≤ n
  · simp [hr.1, hr.2]
  · rw [sidelobeOneBased_def, sidelobeOneBased_def,
      dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr)]

@[simp]
theorem energy_negSeq {n : ℕ} (b : Fin n → ℤ) :
    energy (negSeq b) = energy b := by
  simp [energy_def]

@[simp]
theorem meritFactor_negSeq {n : ℕ} (b : Fin n → ℤ) :
    meritFactor (negSeq b) = meritFactor b := by
  simp [meritFactor_def]

end

end Papers.arxiv_2106_03377
