module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Size of local finite
   field Kakeya sets", arXiv:2108.07652 (v1), https://arxiv.org/abs/2108.07652. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Papers.arxiv_2108_07652.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Finite Field Kakeya Sets: Incidence Lower Bounds and Counterexamples

This module establishes the high-incidence and concurrent-fan lower bounds on the cardinality of
local Kakeya sets in `Fin n → F` over a finite field `F`, derives sharp square-root lower bounds
for `minKakeyaSize T` (including proportional-direction `q^{n/2}` growth), and constructs explicit
finite-field counterexamples over `ZMod 2` demonstrating the sharpness of the repaired hypotheses,
formalized under standard Lean axioms:

* **High-incidence double counting**: if `K` contains an affine line of size `q = Fintype.card F`
  for every `x ∈ N` (with `0 ∉ N`) and every point of `K` lies on at most `t` of these lines, then
  `N.ncard * q ≤ t * K.ncard`, and over `ℝ` with `0 < t`, `(N.ncard : ℝ) * q / t ≤ K.ncard`.
* **Concurrent-lines fan bound**: because affine lines in pairwise scalar-inequivalent directions
  intersect in at most one point, any nonempty family `S` of nonzero pairwise non-equivalent
  directions whose chosen lines all pass through a common point `v` spans a union of exact
  cardinality `(q - 1) * S.ncard + 1`.
* **Positive-integer threshold dichotomy**: for any positive integer threshold `t ≥ 1`, combining
  the low-multiplicity incidence bound with extraction of `t + 1` concurrent lines at a high-degree
  point yields `min (M * q / t) ((q - 1) * (t + 1) + 1) ≤ K.ncard`.
* **Square-root lower bounds and proportional growth**: when `M = T.ncard / (q - 1)` is a perfect
  square (under `(q - 1) ∣ T.ncard` and `0 ∉ T ∨ 3 ≤ q`), substituting `t = √M` yields the paper's
  exact formula `q * √M + min 0 (q - √M) ≤ minKakeyaSize T`. For arbitrary `M`, choosing
  `t = Nat.sqrt M` gives both the sharp integer-threshold bound and the smooth universal bound
  `q * √M + min 0 (1 - √M) ≤ minKakeyaSize T`, which implies quantitative `√(ε / 2) * q^{n/2} + 1`
  growth when `M = ε * (q^n - 1) / (q - 1)`.
* **Finite-field counterexamples**: over `F = ZMod 2` and `n = 2`, a 3-point set in `𝔽₂²` covers
  every affine direction, showing `minKakeyaSize (Set.univ \ {0}) = 3 < 2 * √3` (`M = 3` non-square)
  and `minKakeyaSize Set.univ = 3 < 4` (`M = 4` square with `0 ∈ T` over `𝔽₂`).

## Main declarations

* `Papers.arxiv_2108_07652.mul_card_le_mul_ncard_of_line_multiplicity_le`: natural-number
  double-counting bound `N.ncard * Fintype.card F ≤ t * K.ncard`.
* `Papers.arxiv_2108_07652.div_le_ncard_of_line_multiplicity_le_real`: real-parameter
  high-incidence lower bound `(N.ncard : ℝ) * Fintype.card F / t ≤ K.ncard`.
* `Papers.arxiv_2108_07652.ncard_biUnion_concurrent_kakeyaLines`: exact cardinality
  `(Fintype.card F - 1) * S.ncard + 1` of a concurrent fan of lines in non-equivalent directions.
* `Papers.arxiv_2108_07652.ncard_ge_fan_of_concurrent_lines`: subset cardinality lower bound from
  concurrent lines contained in `K`.
* `Papers.arxiv_2108_07652.ncard_kakeya_ge_min_nat_threshold`: dichotomy lower bound for any
  Kakeya set `K` with respect to pairwise non-equivalent nonzero directions `N` and `1 ≤ t`.
* `Papers.arxiv_2108_07652.minKakeyaSize_ge_min_directionCount` and
  `Papers.arxiv_2108_07652.minKakeyaSize_ge_min_nat_threshold`: integer-threshold dichotomy
  bounds on `minKakeyaSize T` in terms of `directionCount T` and `T.ncard / (q - 1)`.
* `Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_of_isSquare`: exact paper lower bound when
  `IsSquare (T.ncard / (Fintype.card F - 1))`.
* `Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_floor_sqrt`: sharp `Nat.sqrt M` threshold
  lower bound for nonempty `T`.
* `Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_directionCount_sqrt` and
  `Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_sqrt`: smooth universal square-root lower
  bounds valid for all `T` (including non-square `M` and `M = 0`).
* `Papers.arxiv_2108_07652.minKakeyaSize_lower_bound_proportional_directions`: quantitative
  `Real.sqrt (ε / 2) * Real.sqrt (q ^ n) + 1` lower bound for proportional direction sets.
* `Papers.arxiv_2108_07652.counterexample_lower_bound_non_square` and
  `Papers.arxiv_2108_07652.counterexample_lower_bound_zero_mem_square`: concrete counterexamples
  over `ZMod 2` in dimension `2` to the unrepaired lower-bound formula.

## Source correspondence

* High-incidence lower bound (`` in `paper_1.tex`,
  `arXiv:2108.07652v1`, lines 118–121): `mul_card_le_mul_ncard_of_line_multiplicity_le`,
  `div_le_ncard_of_line_multiplicity_le_real`.
* Concurrent-lines fan bound and threshold dichotomy (lines 123–130):
  `ncard_biUnion_concurrent_kakeyaLines`, `ncard_ge_fan_of_concurrent_lines`,
  `ncard_kakeya_ge_min_nat_threshold`, `minKakeyaSize_ge_min_directionCount`,
  `minKakeyaSize_ge_min_nat_threshold`.
* Main lower bound (``, ``, lines 89–94 and 130–131) and
  proportional-direction growth example (line 95): `minKakeyaSize_lower_bound_of_isSquare`,
  `minKakeyaSize_lower_bound_floor_sqrt`, `minKakeyaSize_lower_bound_directionCount_sqrt`,
  `minKakeyaSize_lower_bound_sqrt`, `minKakeyaSize_lower_bound_proportional_directions`.

## Formalization Notes

* In `` / `` (`arXiv:2108.07652v1`, lines 89–93 and 128–131), selecting
  `t + 1` distinct concurrent lines requires an integer threshold `t : ℕ`, whereas substituting the
  real value `t = √M` directly into `min(Mq / t, (q - 1)(t + 1) + 1)` can overestimate
  `minKakeyaSize T` when `M = #T / (q - 1)` is not a square: over `𝔽₂²` with `T = 𝔽₂² \ {0}`,
  `M = 3` and `minKakeyaSize T = 3 < 2√3` (`counterexample_lower_bound_non_square`). The exact
  expression `q√M + min(0, q - √M)` holds whenever `IsSquare M` (under `0 ∉ T ∨ 3 ≤ q`, proved in
  `minKakeyaSize_lower_bound_of_isSquare`), while `t = ⌊√M⌋` gives the universal smooth bound
  `q√M + min(0, 1 - √M) ≤ minKakeyaSize T` (`minKakeyaSize_lower_bound_sqrt`).
* Over `𝔽₂` (`q = 2`), when `0 ∈ T`, the class `{0}` has size `1 = q - 1` and its line has size
  `1 < q`, so the lower bound fails even for square `M`: for `T = 𝔽₂²`, `M = 4 = 2²` yet
  `minKakeyaSize T = 3 < 4` (`counterexample_lower_bound_zero_mem_square`). Assuming
  `0 ∉ T ∨ 3 ≤ q` resolves this case. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_07652

/-! ### High-incidence double-counting lower bounds -/

section HighIncidence

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Double-counting incidence bound: if `N` avoids `0`, every `x ∈ N` has an affine line
`kakeyaLine x (y x) ⊆ K`, and every point `v ∈ K` belongs to `kakeyaLine x (y x)` for at most
`t` directions `x ∈ N`, then `N.ncard * Fintype.card F ≤ t * K.ncard`. -/
theorem mul_card_le_mul_ncard_of_line_multiplicity_le
    {N K : Set (Fin n → F)} {y : (Fin n → F) → (Fin n → F)} {t : ℕ}
    (h0 : (0 : Fin n → F) ∉ N)
    (hsub : ∀ x ∈ N, kakeyaLine x (y x) ⊆ K)
    (hmult : ∀ v ∈ K, {x ∈ N | v ∈ kakeyaLine x (y x)}.ncard ≤ t) :
    N.ncard * Fintype.card F ≤ t * K.ncard := by
  classical
  let NF : Finset (Fin n → F) := N.toFinite.toFinset
  let KF : Finset (Fin n → F) := K.toFinite.toFinset
  have hrow : ∀ x ∈ NF,
      (∑ v ∈ KF, if v ∈ kakeyaLine x (y x) then (1 : ℕ) else 0) = Fintype.card F := by
    intro x hxNF
    have hxN : x ∈ N := (Set.Finite.mem_toFinset N.toFinite).mp hxNF
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxN)
    let LF : Finset (Fin n → F) := (kakeyaLine x (y x)).toFinite.toFinset
    have hfilter : KF.filter (fun v ↦ v ∈ kakeyaLine x (y x)) = LF := by
      ext v
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, KF, LF]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hsub x hxN hv, hv⟩⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilter,
      ← Set.ncard_eq_toFinset_card _ (kakeyaLine x (y x)).toFinite]
    exact ncard_kakeyaLine_of_ne_zero hx0 (y x)
  have hcol : ∀ v ∈ KF,
      (∑ x ∈ NF, if v ∈ kakeyaLine x (y x) then (1 : ℕ) else 0) ≤ t := by
    intro v hvKF
    have hvK : v ∈ K := (Set.Finite.mem_toFinset K.toFinite).mp hvKF
    let MF : Finset (Fin n → F) := {x ∈ N | v ∈ kakeyaLine x (y x)}.toFinite.toFinset
    have hfilter : NF.filter (fun x ↦ v ∈ kakeyaLine x (y x)) = MF := by
      ext x
      simp [NF, MF]
    rw [Finset.sum_boole, Nat.cast_id, hfilter, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact hmult v hvK
  have hLHS : (∑ x ∈ NF, ∑ v ∈ KF, if v ∈ kakeyaLine x (y x) then (1 : ℕ) else 0) =
      N.ncard * Fintype.card F := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card N N.toFinite]
  have hRHS : (∑ v ∈ KF, ∑ x ∈ NF, if v ∈ kakeyaLine x (y x) then (1 : ℕ) else 0) ≤
      t * K.ncard := by
    calc
      (∑ v ∈ KF, ∑ x ∈ NF, if v ∈ kakeyaLine x (y x) then (1 : ℕ) else 0)
        ≤ ∑ _ ∈ KF, t := Finset.sum_le_sum hcol
      _ = K.ncard * t := by
        rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card K K.toFinite]
      _ = t * K.ncard := Nat.mul_comm _ _
  rw [← hLHS, Finset.sum_comm]
  exact hRHS

/-- Real-parameter high-incidence bound: if `N` avoids `0`, every `x ∈ N` has an affine line
`kakeyaLine x (y x) ⊆ K`, `0 < t`, and every `v ∈ K` belongs to `kakeyaLine x (y x)` for at most
`t` directions `x ∈ N`, then `(N.ncard : ℝ) * (Fintype.card F : ℝ) / t ≤ (K.ncard : ℝ)`. -/
theorem div_le_ncard_of_line_multiplicity_le_real
    {N K : Set (Fin n → F)} {y : (Fin n → F) → (Fin n → F)} {t : ℝ}
    (h0 : (0 : Fin n → F) ∉ N)
    (hsub : ∀ x ∈ N, kakeyaLine x (y x) ⊆ K)
    (ht : 0 < t)
    (hmult : ∀ v ∈ K, ({x ∈ N | v ∈ kakeyaLine x (y x)}.ncard : ℝ) ≤ t) :
    (N.ncard : ℝ) * (Fintype.card F : ℝ) / t ≤ (K.ncard : ℝ) := by
  have hmult_floor : ∀ v ∈ K, {x ∈ N | v ∈ kakeyaLine x (y x)}.ncard ≤ ⌊t⌋₊ :=
    fun v hv ↦ Nat.le_floor (hmult v hv)
  have hnat : N.ncard * Fintype.card F ≤ ⌊t⌋₊ * K.ncard :=
    mul_card_le_mul_ncard_of_line_multiplicity_le h0 hsub hmult_floor
  have hcast : (N.ncard : ℝ) * (Fintype.card F : ℝ) ≤ (⌊t⌋₊ : ℝ) * (K.ncard : ℝ) := by
    exact_mod_cast hnat
  have hfloor : (⌊t⌋₊ : ℝ) * (K.ncard : ℝ) ≤ t * (K.ncard : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) (Nat.cast_nonneg _)
  rw [div_le_iff₀ ht, mul_comm (K.ncard : ℝ) t]
  exact hcast.trans hfloor

end HighIncidence

/-! ### Concurrent-lines fan cardinality bounds -/

section ConcurrentFan

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

private lemma finsum_const_nat_card {α : Type*} (s : Set α) (hs : s.Finite) (c : ℕ) :
    (∑ᶠ _ ∈ s, c) = c * s.ncard := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, smul_eq_mul,
    Set.ncard_eq_toFinset_card s hs, Nat.mul_comm]

/-- A nonempty family of affine lines in `Fin n → F` whose direction vectors `S` are nonzero and
pairwise non-equivalent under `VecEquiv`, all passing through a common point `v`, has union of
exact cardinality `(Fintype.card F - 1) * S.ncard + 1`. -/
theorem ncard_biUnion_concurrent_kakeyaLines
    {S : Set (Fin n → F)} {y : (Fin n → F) → (Fin n → F)} {v : Fin n → F}
    (hSne : S.Nonempty)
    (h0 : (0 : Fin n → F) ∉ S)
    (hPair : S.Pairwise (fun x₁ x₂ ↦ ¬ VecEquiv x₁ x₂))
    (hv : ∀ x ∈ S, v ∈ kakeyaLine x (y x)) :
    (⋃ x ∈ S, kakeyaLine x (y x)).ncard = (Fintype.card F - 1) * S.ncard + 1 := by
  obtain ⟨x₀, hx₀S⟩ := hSne
  have hv_mem : v ∈ ⋃ x ∈ S, kakeyaLine x (y x) := Set.mem_biUnion hx₀S (hv x₀ hx₀S)
  have hdecomp : (⋃ x ∈ S, kakeyaLine x (y x)) =
      insert v (⋃ x ∈ S, (kakeyaLine x (y x) \ {v})) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxS, hz⟩
      by_cases hzv : z = v
      · exact Or.inl hzv
      · exact Or.inr ⟨x, hxS, hz, hzv⟩
    · rintro (rfl | ⟨x, hxS, hz, -⟩)
      · exact ⟨x₀, hx₀S, hv x₀ hx₀S⟩
      · exact ⟨x, hxS, hz⟩
  have hv_notMem : v ∉ ⋃ x ∈ S, (kakeyaLine x (y x) \ {v}) := by
    simp
  have hdisj : S.PairwiseDisjoint (fun x ↦ kakeyaLine x (y x) \ {v}) :=
    fun x₁ hx₁ x₂ hx₂ hne ↦
      disjoint_kakeyaLine_sdiff_singleton_of_not_vecEquiv
        (hPair hx₁ hx₂ hne) (hv x₁ hx₁) (hv x₂ hx₂)
  have hcongr : (∑ᶠ x ∈ S, (kakeyaLine x (y x) \ {v}).ncard) =
      ∑ᶠ _ ∈ S, (Fintype.card F - 1) := by
    refine finsum_mem_congr rfl (fun x hxS ↦ ?_)
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxS)
    exact ncard_kakeyaLine_sdiff_singleton_of_ne_zero hx0 (hv x hxS)
  rw [hdecomp, Set.ncard_insert_of_notMem hv_notMem,
    S.toFinite.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj, hcongr,
    finsum_const_nat_card S S.toFinite]

/-- If `v ∈ K`, `S` is a (possibly empty) set of nonzero pairwise non-equivalent directions, and
for every `x ∈ S` the line `kakeyaLine x (y x)` passes through `v` and is contained in `K`, then
`(Fintype.card F - 1) * S.ncard + 1 ≤ K.ncard`. -/
theorem ncard_ge_fan_of_concurrent_lines
    {S K : Set (Fin n → F)} {y : (Fin n → F) → (Fin n → F)} {v : Fin n → F}
    (hvK : v ∈ K)
    (h0 : (0 : Fin n → F) ∉ S)
    (hPair : S.Pairwise (fun x₁ x₂ ↦ ¬ VecEquiv x₁ x₂))
    (hlines : ∀ x ∈ S, v ∈ kakeyaLine x (y x) ∧ kakeyaLine x (y x) ⊆ K) :
    (Fintype.card F - 1) * S.ncard + 1 ≤ K.ncard := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [Set.ncard_empty, Nat.mul_zero, Nat.zero_add]
    exact (Set.ncard_pos K.toFinite).mpr ⟨v, hvK⟩
  · have hsub : (⋃ x ∈ S, kakeyaLine x (y x)) ⊆ K :=
      Set.iUnion₂_subset (fun x hxS ↦ (hlines x hxS).2)
    rw [← ncard_biUnion_concurrent_kakeyaLines hSne h0 hPair (fun x hxS ↦ (hlines x hxS).1)]
    exact Set.ncard_le_ncard hsub

end ConcurrentFan

/-! ### Positive-integer threshold dichotomy lower bounds -/

section DichotomyThreshold

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Positive-integer threshold dichotomy: for any Kakeya set `K` with respect to a set `N` of
nonzero pairwise non-equivalent directions and any threshold `t : ℕ` with `1 ≤ t`, either every
point of `K` lies on at most `t` chosen lines or some point of `K` lies on at least `t + 1`
concurrent lines, yielding
`min ((N.ncard : ℝ) * Fintype.card F / t) ((Fintype.card F - 1) * (t + 1) + 1) ≤ K.ncard`. -/
theorem ncard_kakeya_ge_min_nat_threshold
    {N K : Set (Fin n → F)} {t : ℕ}
    (h0 : (0 : Fin n → F) ∉ N)
    (hPair : N.Pairwise (fun x₁ x₂ ↦ ¬ VecEquiv x₁ x₂))
    (hKN : IsKakeyaSetWRT K N)
    (ht : 1 ≤ t) :
    min ((N.ncard : ℝ) * (Fintype.card F : ℝ) / (t : ℝ))
      (((Fintype.card F - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤ (K.ncard : ℝ) := by
  classical
  have hKN' : ∀ x ∈ N, ∃ y : Fin n → F, kakeyaLine x y ⊆ K :=
    fun x hx ↦ isKakeyaSetWRTVec_iff.mp (isKakeyaSetWRT_iff.mp hKN x hx)
  let y : (Fin n → F) → (Fin n → F) := fun x ↦ if hx : x ∈ N then (hKN' x hx).choose else 0
  have hy_sub : ∀ x ∈ N, kakeyaLine x (y x) ⊆ K := by
    intro x hx
    simp only [y, hx, ↓reduceDIte]
    exact (hKN' x hx).choose_spec
  by_cases hmult : ∀ v ∈ K, {x ∈ N | v ∈ kakeyaLine x (y x)}.ncard ≤ t
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    have hmult_real : ∀ v ∈ K, ({x ∈ N | v ∈ kakeyaLine x (y x)}.ncard : ℝ) ≤ (t : ℝ) :=
      fun v hv ↦ Nat.cast_le.mpr (hmult v hv)
    exact (min_le_left _ _).trans
      (div_le_ncard_of_line_multiplicity_le_real h0 hy_sub ht_pos hmult_real)
  · push Not at hmult
    obtain ⟨v, hvK, hlt⟩ := hmult
    have hcard_ge : t + 1 ≤ {x ∈ N | v ∈ kakeyaLine x (y x)}.ncard := hlt
    obtain ⟨S, hSM, hScard⟩ := Set.exists_subset_card_eq hcard_ge
    have hSN : S ⊆ N := fun x hxS ↦ (hSM hxS).1
    have h0S : (0 : Fin n → F) ∉ S := fun h0_mem ↦ h0 (hSN h0_mem)
    have hPairS : S.Pairwise (fun x₁ x₂ ↦ ¬ VecEquiv x₁ x₂) := hPair.mono hSN
    have hlines : ∀ x ∈ S, v ∈ kakeyaLine x (y x) ∧ kakeyaLine x (y x) ⊆ K :=
      fun x hxS ↦ ⟨(hSM hxS).2, hy_sub x (hSN hxS)⟩
    have hfan : (Fintype.card F - 1) * (t + 1) + 1 ≤ K.ncard := by
      rw [← hScard]
      exact ncard_ge_fan_of_concurrent_lines hvK h0S hPairS hlines
    have hfan_real : (((Fintype.card F - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤ (K.ncard : ℝ) :=
      Nat.cast_le.mpr hfan
    exact (min_le_right _ _).trans hfan_real

/-- For any direction set `T ⊆ (Fin n → F)` and any positive integer threshold `t : ℕ` (`1 ≤ t`),
`minKakeyaSize T` satisfies the incidence-fan dichotomy bound in terms of `directionCount T`. -/
theorem minKakeyaSize_ge_min_directionCount (T : Set (Fin n → F)) {t : ℕ} (ht : 1 ≤ t) :
    min ((directionCount T : ℝ) * (Fintype.card F : ℝ) / (t : ℝ))
      (((Fintype.card F - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤ (minKakeyaSize T : ℝ) := by
  obtain ⟨K, hKT, hKcard⟩ := exists_isKakeyaSetWRT_ncard_eq_minKakeyaSize T
  obtain ⟨N, hNT, h0N, hPair, hNcard, -⟩ := exists_representatives_eq_directionCount T
  have hKN : IsKakeyaSetWRT K N := hKT.anti_right (hNT.trans Set.sdiff_subset)
  rw [← hNcard, ← hKcard]
  exact ncard_kakeya_ge_min_nat_threshold h0N hPair hKN ht

/-- For any subset `T ⊆ (Fin n → F)` with `(Fintype.card F - 1) ∣ T.ncard` and either `0 ∉ T` or
`3 ≤ Fintype.card F`, and any positive integer `t : ℕ` (`1 ≤ t`), setting
`M = T.ncard / (Fintype.card F - 1)` gives
`min (M * q / t) ((q - 1) * (t + 1) + 1) ≤ minKakeyaSize T`. -/
theorem minKakeyaSize_ge_min_nat_threshold {T : Set (Fin n → F)}
    (hdvd : (Fintype.card F - 1) ∣ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F)
    {t : ℕ} (ht : 1 ≤ t) :
    min (((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) / (t : ℝ))
      (((Fintype.card F - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤ (minKakeyaSize T : ℝ) := by
  have hmul : (T.ncard / (Fintype.card F - 1)) * (Fintype.card F - 1) ≤ T.ncard :=
    (Nat.div_mul_cancel hdvd).le
  have hM_le : T.ncard / (Fintype.card F - 1) ≤ directionCount T :=
    le_directionCount_of_mul_le_ncard hmul h0
  have hleft :
      ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) / (t : ℝ) ≤
        (directionCount T : ℝ) * (Fintype.card F : ℝ) / (t : ℝ) := by
    have hM_real : ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) ≤ (directionCount T : ℝ) :=
      Nat.cast_le.mpr hM_le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM_real (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact (min_le_min_right _ hleft).trans (minKakeyaSize_ge_min_directionCount T ht)

/-- Sharp integer-threshold lower bound at `t = Nat.sqrt M` for any nonempty `T ⊆ (Fin n → F)`
satisfying `(Fintype.card F - 1) ∣ T.ncard` and `0 ∉ T ∨ 3 ≤ Fintype.card F`. -/
theorem minKakeyaSize_lower_bound_floor_sqrt {T : Set (Fin n → F)}
    (hTne : T.Nonempty)
    (hdvd : (Fintype.card F - 1) ∣ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F) :
    let q := Fintype.card F
    let M := T.ncard / (q - 1)
    let t := Nat.sqrt M
    min ((M : ℝ) * (q : ℝ) / (t : ℝ)) (((q - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤
      (minKakeyaSize T : ℝ) := by
  dsimp only
  have hq_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hT_pos : 0 < T.ncard := hTne.ncard_pos
  have hle : Fintype.card F - 1 ≤ T.ncard := Nat.le_of_dvd hT_pos hdvd
  have hM_pos : 0 < T.ncard / (Fintype.card F - 1) := Nat.div_pos hle hq_pos
  have ht : 1 ≤ Nat.sqrt (T.ncard / (Fintype.card F - 1)) := Nat.sqrt_pos.mpr hM_pos
  exact minKakeyaSize_ge_min_nat_threshold hdvd h0 ht

end DichotomyThreshold

/-! ### Square-root lower bounds and proportional-direction growth -/

section SquareRootLowerBounds

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Exact lower-bound formula when `M = T.ncard / (Fintype.card F - 1)` is a perfect square:
under `(Fintype.card F - 1) ∣ T.ncard` and `0 ∉ T ∨ 3 ≤ Fintype.card F`,
`q * √M + min 0 (q - √M) ≤ minKakeyaSize T`. -/
theorem minKakeyaSize_lower_bound_of_isSquare {T : Set (Fin n → F)}
    (hdvd : (Fintype.card F - 1) ∣ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F)
    (hsq : IsSquare (T.ncard / (Fintype.card F - 1))) :
    (Fintype.card F : ℝ) * Real.sqrt ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) +
        min 0 ((Fintype.card F : ℝ) -
          Real.sqrt ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ)) ≤
      (minKakeyaSize T : ℝ) := by
  obtain ⟨m, hm⟩ := hsq
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [hm, Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero, zero_add]
    have hmin : min (0 : ℝ) (Fintype.card F : ℝ) = 0 := min_eq_left (Nat.cast_nonneg _)
    rw [hmin]
    exact Nat.cast_nonneg _
  · have hstep := minKakeyaSize_ge_min_nat_threshold hdvd h0 hm_pos
    have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hsqrt : Real.sqrt ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) = (m : ℝ) := by
      rw [hm, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    have hbranch1 :
        ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) / (m : ℝ) =
          (Fintype.card F : ℝ) * (m : ℝ) := by
      rw [hm, Nat.cast_mul]
      field_simp [hm_cast_pos.ne']
    have hq_ge_one : 1 ≤ Fintype.card F := Fintype.card_pos
    have hbranch2 :
        (((Fintype.card F - 1) * (m + 1) + 1 : ℕ) : ℝ) =
          (Fintype.card F : ℝ) * (m : ℝ) + ((Fintype.card F : ℝ) - (m : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_ge_one, Nat.cast_add, Nat.cast_one]
      ring
    have hmin_eq :
        (Fintype.card F : ℝ) * (m : ℝ) + min 0 ((Fintype.card F : ℝ) - (m : ℝ)) =
          min ((Fintype.card F : ℝ) * (m : ℝ))
            ((Fintype.card F : ℝ) * (m : ℝ) + ((Fintype.card F : ℝ) - (m : ℝ))) := by
      rcases le_total (0 : ℝ) ((Fintype.card F : ℝ) - (m : ℝ)) with hle | hle
      · rw [min_eq_left hle, add_zero, min_eq_left (by linarith)]
      · rw [min_eq_right hle, min_eq_right (by linarith)]
    rw [hbranch1, hbranch2] at hstep
    rw [hsqrt, hmin_eq]
    exact hstep

/-- Universal smooth square-root lower bound in terms of `directionCount T` for any completely
arbitrary subset `T ⊆ (Fin n → F)`:
`q * √(directionCount T) + min 0 (1 - √(directionCount T)) ≤ minKakeyaSize T`. -/
theorem minKakeyaSize_lower_bound_directionCount_sqrt (T : Set (Fin n → F)) :
    (Fintype.card F : ℝ) * Real.sqrt (directionCount T : ℝ) +
        min 0 (1 - Real.sqrt (directionCount T : ℝ)) ≤
      (minKakeyaSize T : ℝ) := by
  set D := directionCount T
  rcases Nat.eq_zero_or_pos D with hD0 | hD_pos
  · simp only [hD0, Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero, zero_add]
    have hmin : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
    rw [hmin]
    exact Nat.cast_nonneg _
  · set k := Nat.sqrt D
    have hk_pos : 1 ≤ k := Nat.sqrt_pos.mpr hD_pos
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hstep := minKakeyaSize_ge_min_directionCount T hk_pos
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
      have h1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
      simpa using Real.sqrt_le_sqrt h1
    have hmin_eq : min (0 : ℝ) (1 - Real.sqrt (D : ℝ)) = 1 - Real.sqrt (D : ℝ) :=
      min_eq_right (by linarith)
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (D : ℝ) := by
      have hsq : ((k : ℝ) ^ 2) ≤ (D : ℝ) := by
        have hnat : k * k ≤ D := Nat.sqrt_le D
        have hcast : (k : ℝ) * (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
        linarith [sq (k : ℝ)]
      calc
        (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg k)).symm
        _ ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt hsq
    have hsqrt_le_succ : Real.sqrt (D : ℝ) ≤ (k : ℝ) + 1 := by
      have hlt : D ≤ (k + 1) * (k + 1) := (Nat.lt_succ_sqrt D).le
      have hcast : (D : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have hmul : (D : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) := by exact_mod_cast hlt
        linarith [sq ((k : ℝ) + 1)]
      calc
        Real.sqrt (D : ℝ) ≤ Real.sqrt (((k : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hcast
        _ = (k : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hleft :
        (Fintype.card F : ℝ) * Real.sqrt (D : ℝ) + min 0 (1 - Real.sqrt (D : ℝ)) ≤
          (D : ℝ) * (Fintype.card F : ℝ) / (k : ℝ) := by
      have hmul_sqrt : (k : ℝ) * Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
        calc
          (k : ℝ) * Real.sqrt (D : ℝ) ≤ Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) :=
            mul_le_mul_of_nonneg_right hk_le_sqrt (Real.sqrt_nonneg _)
          _ = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
      have hdiv : Real.sqrt (D : ℝ) ≤ (D : ℝ) / (k : ℝ) :=
        (le_div_iff₀' hk_real_pos).mpr hmul_sqrt
      have hq_mul : (Fintype.card F : ℝ) * Real.sqrt (D : ℝ) ≤
          (D : ℝ) * (Fintype.card F : ℝ) / (k : ℝ) := by
        calc
          (Fintype.card F : ℝ) * Real.sqrt (D : ℝ)
            ≤ (Fintype.card F : ℝ) * ((D : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
          _ = (D : ℝ) * (Fintype.card F : ℝ) / (k : ℝ) := by ring
      have hmin_nonpos : min (0 : ℝ) (1 - Real.sqrt (D : ℝ)) ≤ 0 := min_le_left _ _
      linarith
    have hright :
        (Fintype.card F : ℝ) * Real.sqrt (D : ℝ) + min 0 (1 - Real.sqrt (D : ℝ)) ≤
          (((Fintype.card F - 1) * (k + 1) + 1 : ℕ) : ℝ) := by
      have hq_ge_one : 1 ≤ Fintype.card F := Fintype.card_pos
      have hcast_fan :
          (((Fintype.card F - 1) * (k + 1) + 1 : ℕ) : ℝ) =
            ((Fintype.card F : ℝ) - 1) * ((k : ℝ) + 1) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq_ge_one, Nat.cast_add, Nat.cast_one]
      have hq_sub_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr hq_ge_one
        linarith
      have hmul_le :
          ((Fintype.card F : ℝ) - 1) * Real.sqrt (D : ℝ) ≤
            ((Fintype.card F : ℝ) - 1) * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsqrt_le_succ hq_sub_nonneg
      rw [hmin_eq, hcast_fan]
      linarith
    exact (le_min hleft hright).trans hstep

/-- Smooth universal square-root lower bound valid for all `M = T.ncard / (Fintype.card F - 1)`
(including non-square `M` and `M = 0`): under `(Fintype.card F - 1) ∣ T.ncard` and
`0 ∉ T ∨ 3 ≤ Fintype.card F`, `q * √M + min 0 (1 - √M) ≤ minKakeyaSize T`. -/
theorem minKakeyaSize_lower_bound_sqrt {T : Set (Fin n → F)}
    (hdvd : (Fintype.card F - 1) ∣ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * Real.sqrt ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) +
        min 0 (1 - Real.sqrt ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ)) ≤
      (minKakeyaSize T : ℝ) := by
  set M := T.ncard / (Fintype.card F - 1)
  have hmul : M * (Fintype.card F - 1) ≤ T.ncard := (Nat.div_mul_cancel hdvd).le
  have hM_le : M ≤ directionCount T := le_directionCount_of_mul_le_ncard hmul h0
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (directionCount T : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hM_le)
  have hq_ge_two : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hmono :
      (Fintype.card F : ℝ) * Real.sqrt (M : ℝ) + min 0 (1 - Real.sqrt (M : ℝ)) ≤
        (Fintype.card F : ℝ) * Real.sqrt (directionCount T : ℝ) +
          min 0 (1 - Real.sqrt (directionCount T : ℝ)) := by
    rcases Nat.eq_zero_or_pos M with hM0 | hM_pos
    · have h0_lhs :
          (Fintype.card F : ℝ) * Real.sqrt (M : ℝ) + min 0 (1 - Real.sqrt (M : ℝ)) = 0 := by
        simp [hM0]
      rw [h0_lhs]
      rcases Nat.eq_zero_or_pos (directionCount T) with hD0 | hD_pos
      · simp [hD0]
      · have hD1 : (1 : ℝ) ≤ Real.sqrt (directionCount T : ℝ) := by
          simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hD_pos)
        rw [min_eq_right (by linarith)]
        nlinarith
    · have hM1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hM_pos)
      have hD1 : (1 : ℝ) ≤ Real.sqrt (directionCount T : ℝ) := hM1.trans hsqrt_le
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      nlinarith
  exact hmono.trans (minKakeyaSize_lower_bound_directionCount_sqrt T)

/-- Quantitative `q^{n/2}` growth lower bound when `T` spans a positive proportion `ε` of the
projective directions `(q^n - 1) / (q - 1)` in `Fin n → F` (`1 ≤ n`, `0 < ε`):
`√(ε / 2) * √(q^n) + 1 ≤ minKakeyaSize T`. -/
theorem minKakeyaSize_lower_bound_proportional_directions
    (hn : 1 ≤ n) {T : Set (Fin n → F)} {ε : ℝ}
    (hdvd : (Fintype.card F - 1) ∣ T.ncard)
    (h0 : (0 : Fin n → F) ∉ T ∨ 3 ≤ Fintype.card F)
    (hε : 0 < ε)
    (hM : ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) =
      ε * (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1))) :
    Real.sqrt (ε / 2) * Real.sqrt ((Fintype.card F : ℝ) ^ n) + 1 ≤
      (minKakeyaSize T : ℝ) := by
  set q : ℕ := Fintype.card F
  set M : ℕ := T.ncard / (q - 1)
  have hq_ge_two_nat : 2 ≤ q := Fintype.one_lt_card
  have hq_ge_two : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_two_nat
  have hq_sub_ge_one : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  have hqn_ge_two_nat : 2 ≤ q ^ n := by
    calc
      2 ≤ q ^ 1 := by simpa using hq_ge_two_nat
      _ ≤ q ^ n := Nat.pow_le_pow_right (by positivity) hn
  have hqn_ge_two : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hqn_ge_two_nat
  have hqn_sub_pos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by linarith
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by
    rw [hM]
    exact mul_pos hε (div_pos hqn_sub_pos hq_sub_pos)
  have hM_pos : 1 ≤ M := Nat.cast_pos.mp hM_real_pos
  have hsqrtM_ge_one : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hM_pos)
  have hsq_bound :
      (ε / 2) * (q : ℝ) ^ n ≤ (((q : ℝ) - 1) * Real.sqrt (M : ℝ)) ^ 2 := by
    have hmul_M : ((q : ℝ) - 1) ^ 2 * (M : ℝ) = ε * ((q : ℝ) - 1) * ((q : ℝ) ^ n - 1) := by
      rw [hM]
      field_simp [hq_sub_pos.ne']
    have hsqrt_sq : (((q : ℝ) - 1) * Real.sqrt (M : ℝ)) ^ 2 = ((q : ℝ) - 1) ^ 2 * (M : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    have hqn_ineq : (q : ℝ) ^ n ≤ 2 * ((q : ℝ) - 1) * ((q : ℝ) ^ n - 1) := by
      nlinarith
    rw [hsqrt_sq, hmul_M]
    nlinarith
  have hprod_sqrt :
      Real.sqrt (ε / 2) * Real.sqrt ((q : ℝ) ^ n) ≤ ((q : ℝ) - 1) * Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      Real.sqrt ((ε / 2) * (q : ℝ) ^ n)
        ≤ Real.sqrt ((((q : ℝ) - 1) * Real.sqrt (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = ((q : ℝ) - 1) * Real.sqrt (M : ℝ) := Real.sqrt_sq (by positivity)
  have hbase := minKakeyaSize_lower_bound_sqrt hdvd h0
  have hmin_eq : min (0 : ℝ) (1 - Real.sqrt (M : ℝ)) = 1 - Real.sqrt (M : ℝ) :=
    min_eq_right (by linarith)
  change Real.sqrt (ε / 2) * Real.sqrt ((q : ℝ) ^ n) + 1 ≤ (minKakeyaSize T : ℝ)
  change (q : ℝ) * Real.sqrt (M : ℝ) + min 0 (1 - Real.sqrt (M : ℝ)) ≤
    (minKakeyaSize T : ℝ) at hbase
  rw [hmin_eq] at hbase
  linarith

end SquareRootLowerBounds

/-! ### Finite-field counterexamples to the unrepaired lower bound -/

section Counterexamples

private def e0ZMod2 : Fin 2 → ZMod 2 := Pi.single 0 1

private def e1ZMod2 : Fin 2 → ZMod 2 := Pi.single 1 1

private def kakeyaWitnessZMod2 : Set (Fin 2 → ZMod 2) :=
  {0, e0ZMod2, e1ZMod2}

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma kakeyaLine_zmod2_eq_pair (x y : Fin 2 → ZMod 2) :
    kakeyaLine x y = {y, y + x} := by
  ext z
  simp only [mem_kakeyaLine_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · left
      simp
    · right
      simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma ncard_kakeyaWitnessZMod2 : kakeyaWitnessZMod2.ncard = 3 := by
  have h01 : (0 : Fin 2 → ZMod 2) ≠ e0ZMod2 := by
    intro h
    have hval := congrFun h 0
    simp [e0ZMod2] at hval
  have h02 : (0 : Fin 2 → ZMod 2) ≠ e1ZMod2 := by
    intro h
    have hval := congrFun h 1
    simp [e1ZMod2] at hval
  have h12 : e0ZMod2 ≠ e1ZMod2 := by
    intro h
    have hval := congrFun h 0
    simp [e0ZMod2, e1ZMod2] at hval
  have hnot0 : (0 : Fin 2 → ZMod 2) ∉ ({e0ZMod2, e1ZMod2} : Set (Fin 2 → ZMod 2)) := by
    simp [h01, h02]
  have hnot1 : e0ZMod2 ∉ ({e1ZMod2} : Set (Fin 2 → ZMod 2)) := by
    simp [h12]
  dsimp only [kakeyaWitnessZMod2]
  rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_singleton]

private lemma isKakeyaSetWRT_kakeyaWitnessZMod2_univ_diff_zero :
    IsKakeyaSetWRT kakeyaWitnessZMod2 (Set.univ \ {(0 : Fin 2 → ZMod 2)}) := by
  rw [isKakeyaSetWRT_iff]
  intro x hx
  rw [isKakeyaSetWRTVec_iff]
  rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with h1 | h1
  · exfalso
    apply hx.2
    ext i
    fin_cases i <;> simp [h0, h1]
  · have hx_eq : x = e1ZMod2 := by
      ext i
      fin_cases i <;> simp [e1ZMod2, h0, h1]
    refine ⟨0, ?_⟩
    rw [hx_eq, kakeyaLine_zmod2_eq_pair, zero_add]
    rintro z (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · have hx_eq : x = e0ZMod2 := by
      ext i
      fin_cases i <;> simp [e0ZMod2, h0, h1]
    refine ⟨0, ?_⟩
    rw [hx_eq, kakeyaLine_zmod2_eq_pair, zero_add]
    rintro z (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · refine ⟨e0ZMod2, ?_⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hsum : e0ZMod2 + x = e1ZMod2 := by
      ext i
      fin_cases i <;> simp [e0ZMod2, e1ZMod2, h0, h1, h11]
    rw [kakeyaLine_zmod2_eq_pair, hsum]
    rintro z (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma ncard_univ_fin2_zmod2 :
    (Set.univ : Set (Fin 2 → ZMod 2)).ncard = 4 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

private lemma ncard_univ_diff_zero_fin2_zmod2 :
    (Set.univ \ {(0 : Fin 2 → ZMod 2)}).ncard = 3 := by
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), ncard_univ_fin2_zmod2]

private lemma minKakeyaSize_univ_diff_zero_zmod2 :
    minKakeyaSize (Set.univ \ {(0 : Fin 2 → ZMod 2)}) = 3 := by
  apply le_antisymm
  · exact (minKakeyaSize_le_ncard_of_isKakeyaSetWRT
      isKakeyaSetWRT_kakeyaWitnessZMod2_univ_diff_zero).trans_eq ncard_kakeyaWitnessZMod2
  · have hdvd : (Fintype.card (ZMod 2) - 1) ∣ (Set.univ \ {(0 : Fin 2 → ZMod 2)}).ncard := by
      rw [ZMod.card, ncard_univ_diff_zero_fin2_zmod2]
      norm_num
    have h0 : (0 : Fin 2 → ZMod 2) ∉ (Set.univ \ {(0 : Fin 2 → ZMod 2)}) ∨
        3 ≤ Fintype.card (ZMod 2) :=
      Or.inl (fun h ↦ h.2 rfl)
    have hstep := minKakeyaSize_ge_min_nat_threshold hdvd h0 (le_refl 1)
    rw [ZMod.card, ncard_univ_diff_zero_fin2_zmod2] at hstep
    norm_num at hstep
    exact_mod_cast hstep

/-- Counterexample for non-square `M`: over `F = ZMod 2` in dimension `n = 2`, the scale-closed
nonzero direction set `T = Set.univ \ {0}` satisfies `(q - 1) ∣ T.ncard` and `0 ∉ T` with
`M = T.ncard / (q - 1) = 3` and `minKakeyaSize T = 3`, strictly below the unrepaired formula
`q * √M + min 0 (q - √M) = 2 * √3`. -/
theorem counterexample_lower_bound_non_square :
    let T : Set (Fin 2 → ZMod 2) := Set.univ \ {(0 : Fin 2 → ZMod 2)}
    1 ≤ (2 : ℕ) ∧
      T.Nonempty ∧
      (0 : Fin 2 → ZMod 2) ∉ T ∧
      IsScaleClosed T ∧
      (Fintype.card (ZMod 2) - 1) ∣ T.ncard ∧
      T.ncard / (Fintype.card (ZMod 2) - 1) = 3 ∧
      minKakeyaSize T = 3 ∧
      (minKakeyaSize T : ℝ) <
        (Fintype.card (ZMod 2) : ℝ) *
            Real.sqrt ((T.ncard / (Fintype.card (ZMod 2) - 1) : ℕ) : ℝ) +
          min 0 ((Fintype.card (ZMod 2) : ℝ) -
            Real.sqrt ((T.ncard / (Fintype.card (ZMod 2) - 1) : ℕ) : ℝ)) := by
  dsimp only
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hTcard : (Set.univ \ {(0 : Fin 2 → ZMod 2)}).ncard = 3 := ncard_univ_diff_zero_fin2_zmod2
  have hTne : (Set.univ \ {(0 : Fin 2 → ZMod 2)}).Nonempty := by
    refine ⟨e0ZMod2, Set.mem_univ _, ?_⟩
    intro h
    have hval := congrFun (Set.mem_singleton_iff.mp h) 0
    simp [e0ZMod2] at hval
  have h0 : (0 : Fin 2 → ZMod 2) ∉ (Set.univ \ {(0 : Fin 2 → ZMod 2)}) := fun h ↦ h.2 rfl
  have hdvd : (Fintype.card (ZMod 2) - 1) ∣ (Set.univ \ {(0 : Fin 2 → ZMod 2)}).ncard := by
    rw [hcard, hTcard]
    norm_num
  have hM : (Set.univ \ {(0 : Fin 2 → ZMod 2)}).ncard / (Fintype.card (ZMod 2) - 1) = 3 := by
    rw [hcard, hTcard]
  refine ⟨by norm_num, hTne, h0, isScaleClosed_univ_diff_zero, hdvd, hM,
    minKakeyaSize_univ_diff_zero_zmod2, ?_⟩
  rw [minKakeyaSize_univ_diff_zero_zmod2, hM, hcard]
  simp only [Nat.cast_ofNat]
  have hsqrt_lt_two : Real.sqrt 3 < 2 := by
    have hlt : (3 : ℝ) < 2 ^ 2 := by norm_num
    calc
      Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 2 := Real.sqrt_sq (by positivity)
  have hmin : min (0 : ℝ) (2 - Real.sqrt 3) = 0 := min_eq_left (by linarith)
  rw [hmin, add_zero]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Counterexample for `0 ∈ T` over `ZMod 2` even when `M` is a square: in dimension `n = 2`, the
full space `T = Set.univ` is nonempty and scale-closed with `(q - 1) ∣ T.ncard` and
`M = T.ncard / (q - 1) = 4 = 2 * 2` (`IsSquare M`), yet `minKakeyaSize T = 3 < 4`. -/
theorem counterexample_lower_bound_zero_mem_square :
    let T : Set (Fin 2 → ZMod 2) := Set.univ
    1 ≤ (2 : ℕ) ∧
      T.Nonempty ∧
      IsScaleClosed T ∧
      (Fintype.card (ZMod 2) - 1) ∣ T.ncard ∧
      IsSquare (T.ncard / (Fintype.card (ZMod 2) - 1)) ∧
      minKakeyaSize T = 3 ∧
      (minKakeyaSize T : ℝ) <
        (Fintype.card (ZMod 2) : ℝ) *
            Real.sqrt ((T.ncard / (Fintype.card (ZMod 2) - 1) : ℕ) : ℝ) +
          min 0 ((Fintype.card (ZMod 2) : ℝ) -
            Real.sqrt ((T.ncard / (Fintype.card (ZMod 2) - 1) : ℕ) : ℝ)) := by
  dsimp only
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hTcard : (Set.univ : Set (Fin 2 → ZMod 2)).ncard = 4 := ncard_univ_fin2_zmod2
  have hS_ne : (Set.univ \ {(0 : Fin 2 → ZMod 2)}).Nonempty := by
    refine ⟨e0ZMod2, Set.mem_univ _, ?_⟩
    intro h
    have hval := congrFun (Set.mem_singleton_iff.mp h) 0
    simp [e0ZMod2] at hval
  have huniv_eq : (Set.univ : Set (Fin 2 → ZMod 2)) =
      insert (0 : Fin 2 → ZMod 2) (Set.univ \ {(0 : Fin 2 → ZMod 2)}) := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  have hmin_size : minKakeyaSize (Set.univ : Set (Fin 2 → ZMod 2)) = 3 := by
    rw [huniv_eq, minKakeyaSize_insert_zero_of_nonempty hS_ne, minKakeyaSize_univ_diff_zero_zmod2]
  have hdvd : (Fintype.card (ZMod 2) - 1) ∣ (Set.univ : Set (Fin 2 → ZMod 2)).ncard := by
    rw [hcard, hTcard]
    norm_num
  have hM : (Set.univ : Set (Fin 2 → ZMod 2)).ncard / (Fintype.card (ZMod 2) - 1) = 4 := by
    rw [hcard, hTcard]
  have hsq : IsSquare ((Set.univ : Set (Fin 2 → ZMod 2)).ncard / (Fintype.card (ZMod 2) - 1)) := by
    rw [hM]
    exact ⟨2, by norm_num⟩
  refine ⟨by norm_num, Set.univ_nonempty, isScaleClosed_univ, hdvd, hsq, hmin_size, ?_⟩
  rw [hmin_size, hM, hcard]
  simp only [Nat.cast_ofNat]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
  rw [hsqrt4]
  norm_num

end Counterexamples

end Papers.arxiv_2108_07652

end
