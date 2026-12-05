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

public import Papers.arxiv_2108_07652.LowerBound
public import Papers.arxiv_2108_07652.UpperBound

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Local Finite Field Kakeya Sets: Main Two-Sided Bounds and Inhabitation Witnesses

This module assembles the incidence lower bounds (`LowerBound.lean`) and probabilistic upper bounds
(`UpperBound.lean`) into complete two-sided estimates for the minimum cardinality `minKakeyaSize T`
of a local Kakeya set in `Fin n → F` over a finite field `F` (`1 ≤ n`), together with dense-regime
exponential corollaries and explicit non-degenerate intended-domain witnesses over `ZMod 3`,
formalized under standard Lean axioms:

* **Universal two-sided bounds in projective direction count**: for any subset
  `T ⊆ (Fin n → F)` containing at least one nonzero vector (`(T \ {0}).Nonempty`), setting
  `q = Fintype.card F` and `r = directionCount T` yields both the smooth square-root bound
  `q * √r + min 0 (1 - √r) ≤ minKakeyaSize T ≤ q + q^n * (1 - (1 - 1 / q^{n-1})^{r - 1})`
  and the sharper integer-threshold bound at `t = Nat.sqrt r`.
* **Repaired two-sided bounds in `M = T.ncard / (q - 1)`**: for any nonempty scale-closed subset
  `T` avoiding `0`, `directionCount T = M`, giving the smooth universal two-sided bound, the
  integer-threshold `Nat.sqrt M` bound, and—when `IsSquare M`—the paper's exact two-sided formula
  `q * √M + min 0 (q - √M) ≤ minKakeyaSize T ≤ q + q^n * (1 - (1 - 1 / q^{n-1})^{M - 1})`.
* **Dense-regime proportional growth and exponential upper bound**: when `T` is nonempty,
  scale-closed, avoids `0`, and spans a fraction `ε ∈ (0, 1]` of all `(q^n - 1) / (q - 1)`
  projective directions, `minKakeyaSize T` satisfies both the `√(ε / 2) * q^{n/2} + 1` lower bound
  and the exponential upper bound `q + q^n * (1 - exp(-Δ))` with
  `Δ = (q * ε / (q - 1)) * (1 + 1 / q^{n-1})`.
* **Non-degenerate intended-domain witnesses**: explicit joint inhabitation and bound instantiation
  both on the global nonzero plane `Set.univ \ {0}` in `Fin 2 → ZMod 3` and on a genuine proper
  local coordinate-plane direction set `localPlaneDirectionsZMod3 ⊂ Set.univ \ {0}` in
  `Fin 3 → ZMod 3` (`ε = 4 / 13`).

## Main declarations

* `Papers.arxiv_2108_07652.kakeya_bounds_directionCount`: smooth universal two-sided bounds on
  `minKakeyaSize T` in terms of `directionCount T`.
* `Papers.arxiv_2108_07652.kakeya_bounds_directionCount_floor_sqrt`: sharp `Nat.sqrt`-threshold
  two-sided bounds on `minKakeyaSize T` in terms of `directionCount T`.
* `Papers.arxiv_2108_07652.kakeya_bounds_repaired`: smooth repaired two-sided bounds in
  `M = T.ncard / (Fintype.card F - 1)` for nonempty scale-closed `T` avoiding `0`.
* `Papers.arxiv_2108_07652.kakeya_bounds_repaired_floor_sqrt`: sharp `Nat.sqrt M` two-sided
  bounds for nonempty scale-closed `T` avoiding `0`.
* `Papers.arxiv_2108_07652.kakeya_bounds_of_isSquare`: exact paper two-sided formula when
  `IsSquare (T.ncard / (Fintype.card F - 1))`.
* `Papers.arxiv_2108_07652.kakeya_bounds_proportional_directions`: combined `q^{n/2}` lower bound
  and `1 - exp(-Δ)` upper bound for proportional direction sets (`0 < ε ≤ 1`).
* `Papers.arxiv_2108_07652.witness_global_kakeya_zmod3_dim2`: non-degenerate global direction
  witness on `Fin 2 → ZMod 3` instantiating `kakeya_bounds_of_isSquare`.
* `Papers.arxiv_2108_07652.localPlaneDirectionsZMod3`: proper local direction set
  `{x : Fin 3 → ZMod 3 | x 2 = 0 ∧ x ≠ 0}` in 3-space over `ZMod 3`.
* `Papers.arxiv_2108_07652.witness_local_kakeya_zmod3_dim3`: proper local witness in
  `Fin 3 → ZMod 3` simultaneously satisfying and instantiating `kakeya_bounds_repaired`,
  `kakeya_bounds_of_isSquare`, and `kakeya_bounds_proportional_directions`.

## Source correspondence

* Main two-sided local Kakeya bound (``, ``, lines 88–94 of
  `paper_1.tex`, `arXiv:2108.07652v1`):
  `kakeya_bounds_directionCount`, `kakeya_bounds_directionCount_floor_sqrt`,
  `kakeya_bounds_repaired`, `kakeya_bounds_repaired_floor_sqrt`, `kakeya_bounds_of_isSquare`.
* Dense-regime `q^{n/2}` growth and exponential upper bound example (lines 95–98):
  `kakeya_bounds_proportional_directions`.

## Formalization Notes

* In `` / `` (`arXiv:2108.07652v1`, lines 89–94), three adjustments are
  needed for unconditional validity across all finite fields and subsets `T ⊆ (Fin n → F)` whose
  cardinality is a multiple `M * (q - 1)` of `q - 1`: (1) `IsScaleClosed T` with `0 ∉ T` (or
  formulating the bounds directly in `r = directionCount T`) is needed so `M` pairwise
  non-equivalent representatives cover all direction classes of `T` in the upper bound;
  (2) `0 ∉ T` (when `q = 2`) is needed so extracted lines have cardinality `q` rather than `1` in
  the lower bound; and (3) when `M` is not a perfect square, replacing `q - √M` by `1 - √M` (or
  evaluating at `t = Nat.sqrt M`) avoids non-integer threshold overshoot. All three edge cases are
  witnessed by counterexamples in `LowerBound.lean` and `UpperBound.lean`; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_07652

/-! ### Universal two-sided bounds in projective direction count -/

section DirectionCountBounds

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Universal smooth two-sided bounds on `minKakeyaSize T` in terms of `r = directionCount T` for
any subset `T ⊆ (Fin n → F)` containing at least one nonzero vector (`1 ≤ n`). -/
theorem kakeya_bounds_directionCount (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hT : (T \ {(0 : Fin n → F)}).Nonempty) :
    let q := Fintype.card F
    let r := directionCount T
    (q : ℝ) * Real.sqrt (r : ℝ) + min 0 (1 - Real.sqrt (r : ℝ)) ≤ (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤
        (q : ℝ) + (q : ℝ) ^ n * (1 - (1 - 1 / ((q : ℝ) ^ (n - 1))) ^ (r - 1)) :=
  ⟨minKakeyaSize_lower_bound_directionCount_sqrt T,
    minKakeyaSize_upper_bound_directionCount hn hT⟩

/-- Sharp `Nat.sqrt`-threshold two-sided bounds on `minKakeyaSize T` in terms of
`r = directionCount T` and `t = Nat.sqrt r` for any subset `T ⊆ (Fin n → F)` containing at least
one nonzero vector (`1 ≤ n`). -/
theorem kakeya_bounds_directionCount_floor_sqrt (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hT : (T \ {(0 : Fin n → F)}).Nonempty) :
    let q := Fintype.card F
    let r := directionCount T
    let t := Nat.sqrt r
    min ((r : ℝ) * (q : ℝ) / (t : ℝ)) (((q - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤
        (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤
        (q : ℝ) + (q : ℝ) ^ n * (1 - (1 - 1 / ((q : ℝ) ^ (n - 1))) ^ (r - 1)) := by
  dsimp only
  have ht : 1 ≤ Nat.sqrt (directionCount T) :=
    Nat.sqrt_pos.mpr (directionCount_pos_iff.mpr hT)
  exact ⟨minKakeyaSize_ge_min_directionCount T ht,
    minKakeyaSize_upper_bound_directionCount hn hT⟩

end DirectionCountBounds

/-! ### Repaired two-sided bounds for scale-closed direction sets -/

section RepairedBounds

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Repaired smooth two-sided bounds on `minKakeyaSize T` in terms of
`M = T.ncard / (Fintype.card F - 1)` for any nonempty scale-closed subset `T ⊆ (Fin n → F)`
avoiding `0` (`1 ≤ n`). -/
theorem kakeya_bounds_repaired (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hTne : T.Nonempty) (h0 : (0 : Fin n → F) ∉ T)
    (hScale : IsScaleClosed T) :
    let q := Fintype.card F
    let M := T.ncard / (q - 1)
    (q : ℝ) * Real.sqrt (M : ℝ) + min 0 (1 - Real.sqrt (M : ℝ)) ≤ (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤
        (q : ℝ) + (q : ℝ) ^ n * (1 - (1 - 1 / ((q : ℝ) ^ (n - 1))) ^ (M - 1)) := by
  dsimp only
  have hdvd : (Fintype.card F - 1) ∣ T.ncard :=
    card_sub_one_dvd_ncard_of_isScaleClosed hScale h0
  exact ⟨minKakeyaSize_lower_bound_sqrt hdvd (Or.inl h0),
    minKakeyaSize_upper_bound_of_isScaleClosed hn hTne h0 hScale⟩

/-- Repaired integer-threshold two-sided bounds at `t = Nat.sqrt M` (`M = T.ncard / (q - 1)`) for
any nonempty scale-closed subset `T ⊆ (Fin n → F)` avoiding `0` (`1 ≤ n`). -/
theorem kakeya_bounds_repaired_floor_sqrt (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hTne : T.Nonempty) (h0 : (0 : Fin n → F) ∉ T)
    (hScale : IsScaleClosed T) :
    let q := Fintype.card F
    let M := T.ncard / (q - 1)
    let t := Nat.sqrt M
    min ((M : ℝ) * (q : ℝ) / (t : ℝ)) (((q - 1) * (t + 1) + 1 : ℕ) : ℝ) ≤
        (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤
        (q : ℝ) + (q : ℝ) ^ n * (1 - (1 - 1 / ((q : ℝ) ^ (n - 1))) ^ (M - 1)) := by
  dsimp only
  have hdvd : (Fintype.card F - 1) ∣ T.ncard :=
    card_sub_one_dvd_ncard_of_isScaleClosed hScale h0
  exact ⟨minKakeyaSize_lower_bound_floor_sqrt hTne hdvd (Or.inl h0),
    minKakeyaSize_upper_bound_of_isScaleClosed hn hTne h0 hScale⟩

/-- Exact two-sided local Kakeya bounds when `M = T.ncard / (Fintype.card F - 1)` is a perfect
square, for any nonempty scale-closed subset `T ⊆ (Fin n → F)` avoiding `0` (`1 ≤ n`). -/
theorem kakeya_bounds_of_isSquare (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hTne : T.Nonempty) (h0 : (0 : Fin n → F) ∉ T)
    (hScale : IsScaleClosed T) (hsq : IsSquare (T.ncard / (Fintype.card F - 1))) :
    let q := Fintype.card F
    let M := T.ncard / (q - 1)
    (q : ℝ) * Real.sqrt (M : ℝ) + min 0 ((q : ℝ) - Real.sqrt (M : ℝ)) ≤ (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤
        (q : ℝ) + (q : ℝ) ^ n * (1 - (1 - 1 / ((q : ℝ) ^ (n - 1))) ^ (M - 1)) := by
  dsimp only
  have hdvd : (Fintype.card F - 1) ∣ T.ncard :=
    card_sub_one_dvd_ncard_of_isScaleClosed hScale h0
  exact ⟨minKakeyaSize_lower_bound_of_isSquare hdvd (Or.inl h0) hsq,
    minKakeyaSize_upper_bound_of_isScaleClosed hn hTne h0 hScale⟩

end RepairedBounds

/-! ### Dense-regime proportional growth and exponential upper bound -/

section ProportionalDirections

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Two-sided quantitative bounds in the dense proportional-direction regime: when a nonempty
scale-closed subset `T ⊆ (Fin n → F)` avoiding `0` satisfies
`M = T.ncard / (q - 1) = ε * ((q^n - 1) / (q - 1))` with `0 < ε ≤ 1` (`1 ≤ n`), `minKakeyaSize T`
is bounded below by `√(ε / 2) * √(q^n) + 1` and above by `q + q^n * (1 - exp(-Δ))` where
`Δ = (q * ε / (q - 1)) * (1 + 1 / q^{n-1})`. -/
theorem kakeya_bounds_proportional_directions (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hTne : T.Nonempty) (h0 : (0 : Fin n → F) ∉ T)
    (hScale : IsScaleClosed T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) =
      ε * (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1))) :
    let q : ℝ := (Fintype.card F : ℝ)
    let Δ : ℝ := (q * ε / (q - 1)) * (1 + 1 / (q ^ (n - 1)))
    Real.sqrt (ε / 2) * Real.sqrt (q ^ n) + 1 ≤ (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤ q + q ^ n * (1 - Real.exp (-Δ)) := by
  dsimp only
  have hdvd : (Fintype.card F - 1) ∣ T.ncard :=
    card_sub_one_dvd_ncard_of_isScaleClosed hScale h0
  have hlow :=
    minKakeyaSize_lower_bound_proportional_directions hn hdvd (Or.inl h0) hε0 hM
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_ne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by
    have hq2_real : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  have hdiv_eq :
      (T.ncard : ℝ) / ((Fintype.card F : ℝ) - 1) =
        ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) := by
    have hmul : T.ncard = (T.ncard / (Fintype.card F - 1)) * (Fintype.card F - 1) :=
      (Nat.div_mul_cancel hdvd).symm
    have hcast :
        (T.ncard : ℝ) =
          ((T.ncard / (Fintype.card F - 1) : ℕ) : ℝ) * ((Fintype.card F : ℝ) - 1) := by
      have h := congrArg (Nat.cast (R := ℝ)) hmul
      rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h
      exact h
    rw [hcast, mul_div_cancel_right₀ _ hq1_ne]
  have hup :=
    minKakeyaSize_le_exponential_bound hn hTne h0 hScale hε0 hε1 (hdiv_eq.trans hM)
  exact ⟨hlow, hup⟩

end ProportionalDirections

/-! ### Non-degenerate intended-domain witnesses over `ZMod 3` -/

section Witnesses

private lemma ncard_univ_diff_zero_fin2_zmod3 :
    (Set.univ \ {(0 : Fin 2 → ZMod 3)}).ncard = 8 := by
  have huniv : (Set.univ : Set (Fin 2 → ZMod 3)).ncard = 9 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), huniv]

private lemma nonempty_univ_diff_zero_fin2_zmod3 :
    (Set.univ \ {(0 : Fin 2 → ZMod 3)}).Nonempty := by
  refine ⟨Pi.single 0 1, Set.mem_univ _, ?_⟩
  intro h
  have h0 : (Pi.single 0 1 : Fin 2 → ZMod 3) 0 = 0 :=
    congrFun (Set.mem_singleton_iff.mp h) 0
  simp at h0

/-- Joint inhabitation and explicit bound instantiation on the global nonzero direction set
`T = Set.univ \ {0}` in `Fin 2 → ZMod 3` (`q = 3`, `n = 2`, `#T = 8`, `M = 4 = 2^2`), directly
applying `kakeya_bounds_of_isSquare`. -/
theorem witness_global_kakeya_zmod3_dim2 :
    let T : Set (Fin 2 → ZMod 3) := Set.univ \ {(0 : Fin 2 → ZMod 3)}
    T.Nonempty ∧
      (0 : Fin 2 → ZMod 3) ∉ T ∧
      IsScaleClosed T ∧
      T.ncard = 8 ∧
      IsSquare (T.ncard / (Fintype.card (ZMod 3) - 1)) ∧
      (6 : ℝ) ≤ (minKakeyaSize T : ℝ) ∧
      (minKakeyaSize T : ℝ) ≤ 3 + 9 * (1 - (2 / 3 : ℝ) ^ 3) := by
  dsimp only
  set T : Set (Fin 2 → ZMod 3) := Set.univ \ {(0 : Fin 2 → ZMod 3)}
  have hTne : T.Nonempty := nonempty_univ_diff_zero_fin2_zmod3
  have h0 : (0 : Fin 2 → ZMod 3) ∉ T := fun h ↦ h.2 rfl
  have hScale : IsScaleClosed T := isScaleClosed_univ_diff_zero
  have hcard : T.ncard = 8 := ncard_univ_diff_zero_fin2_zmod3
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hM : T.ncard / (Fintype.card (ZMod 3) - 1) = 4 := by
    rw [hcard, hq]
  have hsq : IsSquare (T.ncard / (Fintype.card (ZMod 3) - 1)) := by
    rw [hM]
    exact ⟨2, by norm_num⟩
  have hbounds := kakeya_bounds_of_isSquare (by norm_num : 1 ≤ 2) hTne h0 hScale hsq
  dsimp only at hbounds
  rw [hM, hq] at hbounds
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    have h4 : ((4 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
  rw [hsqrt4] at hbounds
  refine ⟨hTne, h0, hScale, hcard, hsq, ?_, ?_⟩
  · have hlow := hbounds.1
    norm_num at hlow
    exact_mod_cast hlow
  · have hup := hbounds.2
    norm_num at hup ⊢
    exact hup

/-- Nonzero direction vectors lying in the coordinate plane `x 2 = 0` inside `Fin 3 → ZMod 3`,
forming a genuine proper local direction set in 3-space over `ZMod 3`. -/
def localPlaneDirectionsZMod3 : Set (Fin 3 → ZMod 3) :=
  {x | x 2 = 0 ∧ x ≠ 0}

/-- Definitional unfolding of `localPlaneDirectionsZMod3`. -/
theorem localPlaneDirectionsZMod3_def :
    localPlaneDirectionsZMod3 = {x : Fin 3 → ZMod 3 | x 2 = 0 ∧ x ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_localPlaneDirectionsZMod3_iff {x : Fin 3 → ZMod 3} :
    x ∈ localPlaneDirectionsZMod3 ↔ x 2 = 0 ∧ x ≠ 0 := by
  rfl

private lemma nonempty_localPlaneDirectionsZMod3 :
    localPlaneDirectionsZMod3.Nonempty := by
  refine ⟨Pi.single 0 1, ?_⟩
  rw [mem_localPlaneDirectionsZMod3_iff]
  refine ⟨Pi.single_eq_of_ne (by decide) 1, ?_⟩
  intro h
  have h0 : (Pi.single 0 1 : Fin 3 → ZMod 3) 0 = 0 := congrFun h 0
  simp at h0

private lemma zero_notMem_localPlaneDirectionsZMod3 :
    (0 : Fin 3 → ZMod 3) ∉ localPlaneDirectionsZMod3 := by
  rw [mem_localPlaneDirectionsZMod3_iff]
  exact fun h ↦ h.2 rfl

private lemma isScaleClosed_localPlaneDirectionsZMod3 :
    IsScaleClosed localPlaneDirectionsZMod3 := by
  rw [isScaleClosed_iff]
  intro x hx a ha
  rw [mem_localPlaneDirectionsZMod3_iff] at hx ⊢
  refine ⟨by simp [hx.1], fun hax ↦ hx.2 ?_⟩
  rw [← inv_smul_smul₀ ha x, hax, smul_zero]

private lemma localPlaneDirectionsZMod3_ssubset_univ_diff_zero :
    localPlaneDirectionsZMod3 ⊂ Set.univ \ {(0 : Fin 3 → ZMod 3)} := by
  refine ⟨fun x hx ↦ ⟨Set.mem_univ x, ?_⟩, fun hsub ↦ ?_⟩
  · rw [mem_localPlaneDirectionsZMod3_iff] at hx
    exact Set.mem_singleton_iff.not.mpr hx.2
  · have he2_ne : (Pi.single 2 1 : Fin 3 → ZMod 3) ≠ 0 := by
      intro h
      have h2 : (Pi.single 2 1 : Fin 3 → ZMod 3) 2 = 0 := congrFun h 2
      simp at h2
    have he2_mem : (Pi.single 2 1 : Fin 3 → ZMod 3) ∈ localPlaneDirectionsZMod3 :=
      hsub ⟨Set.mem_univ _, Set.mem_singleton_iff.not.mpr he2_ne⟩
    rw [mem_localPlaneDirectionsZMod3_iff] at he2_mem
    have h2 := he2_mem.1
    simp at h2

private lemma ncard_localPlaneDirectionsZMod3 :
    localPlaneDirectionsZMod3.ncard = 8 := by
  let embed : (Fin 2 → ZMod 3) → (Fin 3 → ZMod 3) :=
    fun v i ↦ if h : i.1 < 2 then v ⟨i.1, h⟩ else 0
  have hinj : Function.Injective embed := by
    intro u v huv
    ext j
    fin_cases j
    · exact congrFun huv 0
    · exact congrFun huv 1
  have himg : embed '' (Set.univ \ {(0 : Fin 2 → ZMod 3)}) = localPlaneDirectionsZMod3 := by
    ext x
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      mem_localPlaneDirectionsZMod3_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨rfl, fun h0 ↦ hv ?_⟩
      apply hinj
      refine h0.trans ?_
      ext i
      fin_cases i <;> rfl
    · rintro ⟨hx2, hx0⟩
      let v : Fin 2 → ZMod 3 := fun j ↦ x j.castSucc
      have hv_eq : embed v = x := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hx2.symm
      refine ⟨v, fun hv0 ↦ hx0 ?_, hv_eq⟩
      rw [← hv_eq, hv0]
      ext i
      fin_cases i <;> rfl
  rw [← himg, Set.ncard_image_of_injective _ hinj, ncard_univ_diff_zero_fin2_zmod3]

/-- Joint intended-domain inhabitation witness on a genuine proper local direction set
`T = localPlaneDirectionsZMod3 ⊂ Set.univ \ {0}` in `Fin 3 → ZMod 3` (`q = 3`, `n = 3`, `#T = 8`,
`M = 4`, `ε = 4 / 13`), simultaneously verifying all hypotheses of `kakeya_bounds_repaired`,
`kakeya_bounds_of_isSquare`, and `kakeya_bounds_proportional_directions` and instantiating both
two-sided conclusions on `T`. -/
theorem witness_local_kakeya_zmod3_dim3 :
    let T : Set (Fin 3 → ZMod 3) := localPlaneDirectionsZMod3
    let q : ℕ := Fintype.card (ZMod 3)
    let ε : ℝ := 4 / 13
    let Δ : ℝ := ((q : ℝ) * ε / ((q : ℝ) - 1)) * (1 + 1 / ((q : ℝ) ^ (3 - 1)))
    T.Nonempty ∧
      (0 : Fin 3 → ZMod 3) ∉ T ∧
      IsScaleClosed T ∧
      T ⊂ Set.univ \ {(0 : Fin 3 → ZMod 3)} ∧
      T.ncard = 8 ∧
      T.ncard / (q - 1) = 4 ∧
      IsSquare (T.ncard / (q - 1)) ∧
      0 < ε ∧
      ε < 1 ∧
      ε ≤ 1 ∧
      ((T.ncard / (q - 1) : ℕ) : ℝ) = ε * (((q : ℝ) ^ 3 - 1) / ((q : ℝ) - 1)) ∧
      ((6 : ℝ) ≤ (minKakeyaSize T : ℝ) ∧
        (minKakeyaSize T : ℝ) ≤ 3 + 27 * (1 - (8 / 9 : ℝ) ^ 3)) ∧
      (Real.sqrt (ε / 2) * Real.sqrt ((q : ℝ) ^ 3) + 1 ≤ (minKakeyaSize T : ℝ) ∧
        (minKakeyaSize T : ℝ) ≤ (q : ℝ) + (q : ℝ) ^ 3 * (1 - Real.exp (-Δ))) := by
  dsimp only
  have hTne : localPlaneDirectionsZMod3.Nonempty := nonempty_localPlaneDirectionsZMod3
  have h0 : (0 : Fin 3 → ZMod 3) ∉ localPlaneDirectionsZMod3 :=
    zero_notMem_localPlaneDirectionsZMod3
  have hScale : IsScaleClosed localPlaneDirectionsZMod3 :=
    isScaleClosed_localPlaneDirectionsZMod3
  have hssub : localPlaneDirectionsZMod3 ⊂ Set.univ \ {(0 : Fin 3 → ZMod 3)} :=
    localPlaneDirectionsZMod3_ssubset_univ_diff_zero
  have hcard : localPlaneDirectionsZMod3.ncard = 8 := ncard_localPlaneDirectionsZMod3
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hM : localPlaneDirectionsZMod3.ncard / (Fintype.card (ZMod 3) - 1) = 4 := by
    rw [hcard, hq]
  have hsq : IsSquare (localPlaneDirectionsZMod3.ncard / (Fintype.card (ZMod 3) - 1)) := by
    rw [hM]
    exact ⟨2, by norm_num⟩
  have hε0 : (0 : ℝ) < (4 / 13 : ℝ) := by norm_num
  have hε_lt : (4 / 13 : ℝ) < 1 := by norm_num
  have hε1 : (4 / 13 : ℝ) ≤ 1 := hε_lt.le
  have hM_prop :
      ((localPlaneDirectionsZMod3.ncard / (Fintype.card (ZMod 3) - 1) : ℕ) : ℝ) =
        (4 / 13 : ℝ) *
          (((Fintype.card (ZMod 3) : ℝ) ^ 3 - 1) / ((Fintype.card (ZMod 3) : ℝ) - 1)) := by
    rw [hM, hq]
    norm_num
  have hsq_bounds := kakeya_bounds_of_isSquare (by norm_num : 1 ≤ 3) hTne h0 hScale hsq
  dsimp only at hsq_bounds
  rw [hM, hq] at hsq_bounds
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    have h4 : ((4 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
  rw [hsqrt4] at hsq_bounds
  have hsq_pair :
      (6 : ℝ) ≤ (minKakeyaSize localPlaneDirectionsZMod3 : ℝ) ∧
        (minKakeyaSize localPlaneDirectionsZMod3 : ℝ) ≤ 3 + 27 * (1 - (8 / 9 : ℝ) ^ 3) := by
    refine ⟨?_, ?_⟩
    · have hlow := hsq_bounds.1
      norm_num at hlow
      exact_mod_cast hlow
    · have hup := hsq_bounds.2
      norm_num at hup ⊢
      exact hup
  have hprop_bounds :=
    kakeya_bounds_proportional_directions (by norm_num : 1 ≤ 3) hTne h0 hScale hε0 hε1 hM_prop
  dsimp only at hprop_bounds
  exact ⟨hTne, h0, hScale, hssub, hcard, hM, hsq, hε0, hε_lt, hε1, hM_prop, hsq_pair,
    hprop_bounds⟩

end Witnesses

end Papers.arxiv_2108_07652

end
