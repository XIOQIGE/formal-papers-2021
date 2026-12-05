module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.StripRepresentations
public import Papers.arxiv_2105_07808.ChordedCycles
public import Papers.arxiv_2105_07808.HexagonalStrip

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hexagonal Rotationally Symmetric Resolving-Count & Affine Linear Engine

Provides the exact small-$m$ and asymptotic linear resolving-neighborhood cardinality formulas
(`smallCard`, `edgeLinSlope`, `edgeLinConst`) and master reduction theorem
(`minLocalResolvingCard_rotSymm_hex_of_table`) from certified `HexAffineTable` distance tables
for Section 4.2 of Shahbaz Ali, Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local fractional
metric dimension of rotationally symmetric planar graphs arisen from planar chorded cycles"*,
`arXiv:2105.07808v1`, formalized in Lean with standard Lean axioms.

## Main declarations

* **Small-$m$ resolving counts**: `smallCard`, `hexStrip_resolvingCard_eq_small`.
* **Asymptotic linear resolving counts**: `interiorEqSlope`, `interiorEqConst`,
  `edgeLinSlope`, `bdyResCard`, `edgeLinConst`, `hexStrip_resolvingCard_eq_lin`.
* **Master reduction & upper bound**: `minLocalResolvingCard_rotSymm_hex_of_table`,
  `localFracMetricDim_rotSymm_hex_le_of_minCard`.

## Source correspondence

Supports Section 4.2 (``, ``, and Appendices ``--``)
of `main.tex` (`arXiv:2105.07808v1`).

## Formalization Notes

None in this engine module; per-family errata are recorded in downstream Section 4.2 modules.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Small-$m$ Resolving-Neighborhood Cardinality -/

section HexAffineCounting

/-- Computable cardinality of `localResolvingFinset` for a base edge `(0, a) — (δ, b)` at
`m ≥ 2`. -/
@[expose] def smallCard (T : HexAffineTable) (a b : Fin 4) (δ : Fin 2) (m : ℕ) : ℕ :=
  (List.finRange 4).foldl (fun acc c ↦
    acc + (List.range m).countP fun k ↦
      let k' : ℕ := if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val
      decide (min (evalHexDist T a c k) (evalHexDist T a c ((k : ℤ) - m)) ≠
        min (evalHexDist T b c k') (evalHexDist T b c ((k' : ℤ) - m)))) 0

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

private lemma fin4_sum_eq_list_sum (f : Fin 4 → ℕ) :
    (∑ c : Fin 4, f c) = ((List.finRange 4).map f).sum := by
  rw [Fin.sum_univ_four]; simp [List.finRange_succ, List.finRange_zero]; ring

private lemma intModFin_sub_delta {m : ℕ} (hm : 2 ≤ m) (k : Fin m) (δ : Fin 2) :
    (intModFin (by omega : 0 < m) ((k.val : ℤ) - (δ.val : ℤ))).val =
      if k.val = 0 ∧ δ.val = 1 then m - 1 else k.val - δ.val := by
  have hk := k.isLt; have hδ := δ.isLt
  have hc := coe_intModFin (by omega : 0 < m) ((k.val : ℤ) - (δ.val : ℤ))
  split_ifs with h
  · have hmod : ((k.val : ℤ) - (δ.val : ℤ)) % (m : ℤ) = (m : ℤ) - 1 := by
      rw [h.1, h.2]; simp only [Nat.cast_zero, Nat.cast_one, zero_sub]
      rw [show (-1 : ℤ) = ((m : ℤ) - 1) + (-1) * (m : ℤ) by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod] at hc; omega
  · have hmod : ((k.val : ℤ) - (δ.val : ℤ)) % (m : ℤ) = ((k.val - δ.val : ℕ) : ℤ) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [hmod] at hc; omega

/-- Proves `(localResolvingFinset ...).card = smallCard T a b δ m` for all `2 ≤ m`. -/
theorem hexStrip_resolvingCard_eq_small {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true) {m : ℕ} (hm : 2 ≤ m)
    (a b : Fin 4) (δ : Fin 2) :
    ((periodicStripGraph (hexStep G) m).localResolvingFinset
      s((⟨0, by omega⟩, a), (⟨δ.val, by omega⟩, b))).card = smallCard T a b δ m := by
  have hdist := hexStrip_dist_eq_min_of_isValidFor h hm
  have hshift := fun (k : Fin m) (c : Fin 4) ↦
    periodicStripGraph_dist_shift (r := 4) (step := hexStep G) (by omega : 0 < m)
      (⟨δ.val, by omega⟩, b) (k, c)
  rw [card_localResolvingFinset_periodicStrip_eq_sum (connected_periodicStrip_of_isValidFor h hm)]
  have hcnt : ∀ c : Fin 4,
      ((Finset.univ : Finset (Fin m)).filter fun k ↦
        (periodicStripGraph (hexStep G) m).dist (⟨0, by omega⟩, a) (k, c) ≠
          (periodicStripGraph (hexStep G) m).dist (⟨δ.val, by omega⟩, b) (k, c)).card =
      ((List.range m).countP fun k ↦
        let k' : ℕ := if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val
        decide (min (evalHexDist T a c k) (evalHexDist T a c ((k : ℤ) - m)) ≠
          min (evalHexDist T b c k') (evalHexDist T b c ((k' : ℤ) - m)))) := fun c ↦ by
    let P : ℕ → Prop := fun k ↦
      min (evalHexDist T a c (k : ℤ)) (evalHexDist T a c ((k : ℤ) - (m : ℤ))) ≠
        min (evalHexDist T b c ((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ))
          (evalHexDist T b c
            (((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ) - (m : ℤ)))
    have hfilt : ((Finset.univ : Finset (Fin m)).filter fun k ↦
        (periodicStripGraph (hexStep G) m).dist (⟨0, by omega⟩, a) (k, c) ≠
          (periodicStripGraph (hexStep G) m).dist (⟨δ.val, by omega⟩, b) (k, c)).card =
        ((Finset.range m).filter P).card :=
      (congrArg Finset.card (Finset.filter_congr fun k _ ↦ by
        rw [hshift k c, hdist a c k, hdist b c _, intModFin_sub_delta hm])).trans
        (card_filter_fin_eq_range m P)
    rw [hfilt]
    have hnd : ((List.range m).filter fun k ↦ decide (P k)).Nodup :=
      (List.nodup_range (n := m)).filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
    congr 1; ext k; simp [P]
  simp_rw [hcnt]
  rw [fin4_sum_eq_list_sum, smallCard, foldl_add_eq_sum, zero_add]

/-! ### 2. Asymptotic Linear Resolving-Neighborhood Formula -/

/-- Linear interior equality slope coefficient (`0`, `1`, or `2`) per fiber for
`m = 2 * q₀ + 14 + r`. -/
@[expose] def interiorEqSlope (A₁ B₁ A₂ B₂ : ℤ) : ℕ :=
  if A₁ = A₂ ∧ B₁ = B₂ then 2 else if A₁ = A₂ ∨ B₁ = B₂ then 1 else 0

/-- Linear interior equality constant offset per fiber at `m = 2 * q₀ + 14 + r`. -/
@[expose] def interiorEqConst (s r : ℕ) (A₁ B₁ A₂ B₂ : ℤ) : ℕ :=
  if A₁ = A₂ ∧ B₁ = B₂ then 7 + r
  else if A₁ = A₂ then
    ((s : ℤ) * ((14 + r : ℕ) : ℤ) + (min B₁ B₂ - A₁)).toNat / (2 * s) + 1 - 4
  else if B₁ = B₂ then
    (11 + r) - (((s : ℤ) * ((14 + r : ℕ) : ℤ) + (B₁ - min A₁ A₂)).toNat + 2 * s - 1) / (2 * s)
  else if (A₁ < A₂ ∧ B₁ < B₂) ∨ (A₂ < A₁ ∧ B₂ < B₁) then 0
  else
    let D := if A₁ < A₂ then B₂ - A₁ else B₁ - A₂
    if ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat % (2 * s) = 0 then 1 else 0

/-- Asymptotic resolving slope coefficient (coefficient of `q₀` at `m = 2 * q₀ + 14 + r`) for edge
`(a, b, δ)`. -/
@[expose] def edgeLinSlope (T : HexAffineTable) (a b : Fin 4) (δ : Fin 2) : ℕ :=
  (List.finRange 4).foldl (fun acc c ↦
    acc + (2 - interiorEqSlope (cPosAt T a c) (cNegAt T a c)
      (cPosAt T b c - (T.1 : ℤ) * (δ.val : ℤ))
      (cNegAt T b c + (T.1 : ℤ) * (δ.val : ℤ)))) 0

/-- Boundary resolving count (`k ∈ {0,1,2,3}` and `m - 3, m - 2, m - 1`) for `m ≥ 10`. -/
@[expose] def bdyResCard (T : HexAffineTable) (a b c : Fin 4) (δ : Fin 2) : ℕ :=
  ([0, 1, 2, 3] : List ℤ).countP
      (fun k ↦ decide (evalHexDist T a c k ≠ evalHexDist T b c (k - (δ.val : ℤ)))) +
  ([1, 2, 3] : List ℤ).countP
      (fun j ↦ decide (evalHexDist T a c (-j) ≠ evalHexDist T b c (-j - (δ.val : ℤ))))

/-- Asymptotic resolving constant term (at `m = 2 * q₀ + 14 + r`, `r ∈ {0, 1}`) for edge
`(a, b, δ)`. -/
@[expose] def edgeLinConst (T : HexAffineTable) (a b : Fin 4) (δ : Fin 2) (r : ℕ) : ℕ :=
  (List.finRange 4).foldl (fun acc c ↦
    acc + (bdyResCard T a b c δ +
      (7 + r - interiorEqConst T.1 r (cPosAt T a c) (cNegAt T a c)
        (cPosAt T b c - (T.1 : ℤ) * (δ.val : ℤ))
        (cNegAt T b c + (T.1 : ℤ) * (δ.val : ℤ))))) 0

private lemma nat_le_div_iff {n k d : ℕ} (hd : 0 < d) : k ≤ n / d ↔ d * k ≤ n := by
  rw [mul_comm]; exact Nat.le_div_iff_mul_le hd

private lemma nat_div_add_pred_le_iff {n k d : ℕ} (hd : 0 < d) :
    (n + d - 1) / d ≤ k ↔ n ≤ d * k := by
  have h : ¬ ((n + d - 1) / d ≤ k) ↔ ¬ (n ≤ d * k) := by
    have h1 : ¬ ((n + d - 1) / d ≤ k) ↔ k + 1 ≤ (n + d - 1) / d := by omega
    have h2 : ¬ (n ≤ d * k) ↔ d * k + 1 ≤ n := by omega
    rw [h1, h2, nat_le_div_iff hd, show d * (k + 1) = d * k + d by ring]; omega
  exact not_iff_not.mp h

private lemma card_Ico_crossing_eq {s q₀ r : ℕ} (hs : 0 < s) (A B A' B' : ℤ) (D : ℤ)
    (hiff_k : ∀ k ∈ Finset.Ico 4 (2 * q₀ + 11 + r),
      (min ((s : ℤ) * (k : ℤ) + A)
          ((s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) + B) =
        min ((s : ℤ) * (k : ℤ) + A')
          ((s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) + B')) ↔
      2 * (s : ℤ) * (k : ℤ) = (s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) + D)
    (hm_int : (s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) + D =
      ((2 * s * q₀ + ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat : ℕ) : ℤ))
    (h4 : 4 ≤ ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat / (2 * s))
    (hU : ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat / (2 * s) + 1 ≤ 11 + r) :
    ((Finset.Ico 4 (2 * q₀ + 11 + r)).filter fun k : ℕ ↦
      min ((s : ℤ) * (k : ℤ) + A)
          ((s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) + B) =
        min ((s : ℤ) * (k : ℤ) + A')
          ((s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) + B')).card =
      if ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat % (2 * s) = 0 then 1 else 0 := by
  have hd_pos : 0 < 2 * s := by omega
  set n₀ := ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat
  have hdiv : (2 * s * q₀ + n₀) / (2 * s) = q₀ + n₀ / (2 * s) := Nat.mul_add_div hd_pos q₀ n₀
  have hmod : (2 * s * q₀ + n₀) % (2 * s) = n₀ % (2 * s) := Nat.mul_add_mod _ _ _
  have hcongr : ∀ k ∈ Finset.Ico 4 (2 * q₀ + 11 + r),
      (min ((s : ℤ) * (k : ℤ) + A)
          ((s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) + B) =
        min ((s : ℤ) * (k : ℤ) + A')
          ((s : ℤ) * ((2 * q₀ + 14 + r : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) + B')) ↔
      (n₀ % (2 * s) = 0 ∧ k = q₀ + n₀ / (2 * s)) := fun k hk ↦ by
    rw [hiff_k k hk, hm_int]
    have hcast : (2 * (s : ℤ) * (k : ℤ) = ((2 * s * q₀ + n₀ : ℕ) : ℤ)) ↔
        2 * s * k = 2 * s * q₀ + n₀ := by exact_mod_cast Iff.rfl
    rw [hcast]
    refine ⟨fun heq ↦ ?_, fun ⟨hm0, hkq⟩ ↦ ?_⟩
    · have hm_eq := congrArg (· % (2 * s)) heq; rw [Nat.mul_mod_right, hmod] at hm_eq
      have hd_eq := congrArg (· / (2 * s)) heq
      rw [mul_comm (2 * s) k, Nat.mul_div_cancel k hd_pos, hdiv] at hd_eq
      exact ⟨hm_eq.symm, hd_eq⟩
    · rw [hkq, ← hdiv]; have hdm := Nat.div_add_mod (2 * s * q₀ + n₀) (2 * s)
      rw [hmod, hm0, add_zero] at hdm; exact hdm
  rw [Finset.filter_congr hcongr]
  by_cases hm0 : n₀ % (2 * s) = 0
  · simp only [hm0, true_and, ↓reduceIte, card_Ico_filter_eq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]
  · simp only [hm0, false_and, ↓reduceIte]
    rw [Finset.filter_false_of_mem (fun _ _ h ↦ h.elim), Finset.card_empty]

private lemma interior_eq_card_formula {s q₀ r : ℕ} (hs : 0 < s) (hr : r ≤ 1)
    {A₁ B₁ A₂ B₂ : ℤ}
    (hbd : ∀ D ∈ ([B₁ - A₁, B₂ - A₁, B₁ - A₂, B₂ - A₂] : List ℤ),
      let n0z := (s : ℤ) * ((14 + r : ℕ) : ℤ) + D
      0 ≤ n0z ∧ 4 ≤ n0z.toNat / (2 * s) ∧ n0z.toNat / (2 * s) + 1 ≤ 11 + r ∧
        (n0z.toNat + 2 * s - 1) / (2 * s) ≤ 11 + r) :
    ((Finset.Ico 4 (2 * q₀ + 14 + r - 3)).filter fun k : ℕ ↦
      min ((s : ℤ) * (k : ℤ) + A₁)
          ((s : ℤ) * (((2 * q₀ + 14 + r : ℕ) - k : ℕ) : ℤ) + B₁) =
        min ((s : ℤ) * (k : ℤ) + A₂)
          ((s : ℤ) * (((2 * q₀ + 14 + r : ℕ) - k : ℕ) : ℤ) + B₂)).card =
      interiorEqSlope A₁ B₁ A₂ B₂ * q₀ + interiorEqConst s r A₁ B₁ A₂ B₂ ∧
    interiorEqConst s r A₁ B₁ A₂ B₂ ≤ 7 + r := by
  set m : ℕ := 2 * q₀ + 14 + r; set hi : ℕ := m - 3
  have hhi_eq : hi = 2 * q₀ + 11 + r := by omega
  have hd_pos : 0 < 2 * s := by omega
  have hrew : ∀ k ∈ Finset.Ico 4 hi,
      ((s : ℤ) * ((m - k : ℕ) : ℤ)) = (s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) := fun k hk ↦ by
    rw [Nat.cast_sub (by rw [Finset.mem_Ico] at hk; omega)]; ring
  have hm_int_fn : ∀ D ∈ ([B₁ - A₁, B₂ - A₁, B₁ - A₂, B₂ - A₂] : List ℤ),
      (s : ℤ) * (m : ℤ) + D =
        ((2 * s * q₀ + ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat : ℕ) : ℤ) := fun D hD ↦ by
    obtain ⟨hn0, _⟩ := hbd D hD
    have hm_nat : m = 2 * q₀ + (14 + r) := by omega
    rw [hm_nat]; push_cast; have hto := Int.toNat_of_nonneg hn0
    calc (s : ℤ) * (2 * (q₀ : ℤ) + ((14 : ℤ) + (r : ℤ))) + D
        = 2 * (s : ℤ) * (q₀ : ℤ) + ((s : ℤ) * ((14 + r : ℕ) : ℤ) + D) := by push_cast; ring
      _ = 2 * (s : ℤ) * (q₀ : ℤ) + (((s : ℤ) * ((14 + r : ℕ) : ℤ) + D).toNat : ℤ) := by rw [hto]
  have hfilt_eq :
      ((Finset.Ico 4 hi).filter fun k : ℕ ↦
        min ((s : ℤ) * (k : ℤ) + A₁) ((s : ℤ) * ((m - k : ℕ) : ℤ) + B₁) =
          min ((s : ℤ) * (k : ℤ) + A₂) ((s : ℤ) * ((m - k : ℕ) : ℤ) + B₂)) =
      (Finset.Ico 4 (2 * q₀ + 11 + r)).filter fun k : ℕ ↦
        min ((s : ℤ) * (k : ℤ) + A₁) ((s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) + B₁) =
          min ((s : ℤ) * (k : ℤ) + A₂) ((s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) + B₂) := by
    rw [← hhi_eq]; exact Finset.filter_congr fun k hk ↦ by rw [hrew k hk]
  change ((Finset.Ico 4 hi).filter fun k : ℕ ↦
      min ((s : ℤ) * (k : ℤ) + A₁) ((s : ℤ) * ((m - k : ℕ) : ℤ) + B₁) =
        min ((s : ℤ) * (k : ℤ) + A₂) ((s : ℤ) * ((m - k : ℕ) : ℤ) + B₂)).card = _ ∧ _
  rw [hfilt_eq]; dsimp [interiorEqSlope, interiorEqConst]
  by_cases hA : A₁ = A₂ <;> by_cases hB : B₁ = B₂
  · simp only [hA, hB, and_self, ↓reduceIte, Finset.filter_true, Nat.card_Ico]
    constructor <;> omega
  · simp only [hA, hB, true_and, ↓reduceIte, true_or]
    have hD_mem : min B₁ B₂ - A₁ ∈ ([B₁ - A₁, B₂ - A₁, B₁ - A₂, B₂ - A₂] : List ℤ) := by
      rcases min_cases B₁ B₂ with ⟨hB', _⟩ | ⟨hB', _⟩ <;> simp [hB']
    obtain ⟨hn0, h4, hU, _⟩ := hbd (min B₁ B₂ - A₁) hD_mem
    let n₀ := ((s : ℤ) * ((14 + r : ℕ) : ℤ) + (min B₁ B₂ - A₁)).toNat
    have hdiv : (2 * s * q₀ + n₀) / (2 * s) = q₀ + n₀ / (2 * s) := Nat.mul_add_div hd_pos q₀ n₀
    have hiff : ∀ k ∈ Finset.Ico 4 (2 * q₀ + 11 + r),
        (min ((s : ℤ) * (k : ℤ) + A₁) ((s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) + B₁) =
          min ((s : ℤ) * (k : ℤ) + A₂) ((s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) + B₂)) ↔
        k ≤ q₀ + n₀ / (2 * s) := fun k _ ↦ by
      have hcast : (2 * (s : ℤ) * (k : ℤ) ≤ ((2 * s * q₀ + n₀ : ℕ) : ℤ)) ↔
          2 * s * k ≤ 2 * s * q₀ + n₀ := by exact_mod_cast Iff.rfl
      have h2sk : 2 * (s : ℤ) * (k : ℤ) = (s : ℤ) * (k : ℤ) + (s : ℤ) * (k : ℤ) := by ring
      rw [← hdiv, nat_le_div_iff hd_pos, ← hcast, ← hm_int_fn (min B₁ B₂ - A₁) hD_mem, ← hA, h2sk]
      rcases lt_trichotomy B₁ B₂ with hlt | heq | hgt
      · rw [min_eq_left hlt.le]; omega
      · exact (hB heq).elim
      · rw [min_eq_right hgt.le]; omega
    have h14 : ((14 + r : ℕ) : ℤ) = 14 + (r : ℤ) := by push_cast; rfl
    have hfc := Finset.filter_congr hiff
    simp only [← hA] at hfc ⊢
    rw [hfc, card_Ico_filter_le, ← h14]
    have hn0_div : n₀ / (2 * s) =
        ((s : ℤ) * ((14 + r : ℕ) : ℤ) + (min B₁ B₂ - A₁)).toNat / (2 * s) := rfl
    rw [hn0_div] at h4 hU
    constructor <;> omega
  · simp only [hA, hB, false_and, ↓reduceIte, or_true]
    have hD_mem : B₁ - min A₁ A₂ ∈ ([B₁ - A₁, B₂ - A₁, B₁ - A₂, B₂ - A₂] : List ℤ) := by
      rcases min_cases A₁ A₂ with ⟨hA', _⟩ | ⟨hA', _⟩ <;> simp [hA']
    obtain ⟨hn0, h4, _, hL⟩ := hbd (B₁ - min A₁ A₂) hD_mem
    let n₀ := ((s : ℤ) * ((14 + r : ℕ) : ℤ) + (B₁ - min A₁ A₂)).toNat
    have hdiv_up : (2 * s * q₀ + n₀ + 2 * s - 1) / (2 * s) = q₀ + (n₀ + 2 * s - 1) / (2 * s) := by
      rw [show 2 * s * q₀ + n₀ + 2 * s - 1 = 2 * s * q₀ + (n₀ + 2 * s - 1) by omega,
        Nat.mul_add_div hd_pos]
    have hiff : ∀ k ∈ Finset.Ico 4 (2 * q₀ + 11 + r),
        (min ((s : ℤ) * (k : ℤ) + A₁) ((s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) + B₁) =
          min ((s : ℤ) * (k : ℤ) + A₂) ((s : ℤ) * (m : ℤ) - (s : ℤ) * (k : ℤ) + B₂)) ↔
        q₀ + (n₀ + 2 * s - 1) / (2 * s) ≤ k := fun k _ ↦ by
      have hcast : (((2 * s * q₀ + n₀ : ℕ) : ℤ) ≤ 2 * (s : ℤ) * (k : ℤ)) ↔
          2 * s * q₀ + n₀ ≤ 2 * s * k := by exact_mod_cast Iff.rfl
      have h2sk : 2 * (s : ℤ) * (k : ℤ) = (s : ℤ) * (k : ℤ) + (s : ℤ) * (k : ℤ) := by ring
      rw [← hdiv_up, nat_div_add_pred_le_iff hd_pos, ← hcast,
        ← hm_int_fn (B₁ - min A₁ A₂) hD_mem, ← hB, h2sk]
      rcases lt_trichotomy A₁ A₂ with hlt | heq | hgt
      · rw [min_eq_left hlt.le]; omega
      · exact (hA heq).elim
      · rw [min_eq_right hgt.le]; omega
    have h4L : 4 ≤ (n₀ + 2 * s - 1) / (2 * s) :=
      h4.trans (Nat.div_le_div_right (by omega))
    have h14 : ((14 + r : ℕ) : ℤ) = 14 + (r : ℤ) := by push_cast; rfl
    have hfc := Finset.filter_congr hiff
    simp only [← hB] at hfc ⊢
    rw [hfc, card_Ico_filter_ge, ← h14]
    have hn0_div : (n₀ + 2 * s - 1) / (2 * s) =
        (((s : ℤ) * ((14 + r : ℕ) : ℤ) + (B₁ - min A₁ A₂)).toNat + 2 * s - 1) / (2 * s) := rfl
    rw [hn0_div] at h4L hL
    constructor <;> omega
  · simp only [hA, hB, false_and, ↓reduceIte, or_self]
    have h14 : ((14 + r : ℕ) : ℤ) = 14 + (r : ℤ) := by push_cast; rfl
    rcases lt_or_gt_of_ne hA with hAlt | hAgt <;> rcases lt_or_gt_of_ne hB with hBlt | hBgt
    · simp only [hAlt, hBlt, and_self, true_or, ↓reduceIte]
      rw [Finset.filter_false_of_mem (fun _ _ ↦ by omega), Finset.card_empty]; constructor <;> omega
    · simp only [hAlt, hBgt, show ¬ (B₁ < B₂) by omega, show ¬ (A₂ < A₁) by omega,
        true_and, false_and, or_self, ↓reduceIte]
      obtain ⟨_, h4, hU, _⟩ := hbd (B₂ - A₁) (by simp)
      have hcr := card_Ico_crossing_eq hs A₁ B₁ A₂ B₂ (B₂ - A₁)
        (fun k _ ↦ by
          rw [show 2 * (s : ℤ) * (k : ℤ) = (s : ℤ) * (k : ℤ) + (s : ℤ) * (k : ℤ) by ring]; omega)
        (hm_int_fn _ (by simp)) h4 hU
      rw [hcr, ← h14]; constructor <;> split_ifs <;> omega
    · simp only [hAgt, hBlt, show ¬ (A₁ < A₂) by omega, show ¬ (B₂ < B₁) by omega,
        true_and, false_and, or_self, ↓reduceIte]
      obtain ⟨_, h4, hU, _⟩ := hbd (B₁ - A₂) (by simp)
      have hcr := card_Ico_crossing_eq hs A₁ B₁ A₂ B₂ (B₁ - A₂)
        (fun k _ ↦ by
          rw [show 2 * (s : ℤ) * (k : ℤ) = (s : ℤ) * (k : ℤ) + (s : ℤ) * (k : ℤ) by ring]; omega)
        (hm_int_fn _ (by simp)) h4 hU
      rw [hcr, ← h14]; constructor <;> split_ifs <;> omega
    · simp only [hAgt, hBgt, and_self, or_true, ↓reduceIte]
      rw [Finset.filter_false_of_mem (fun _ _ ↦ by omega), Finset.card_empty]; constructor <;> omega

private lemma filter_toFinset_card {l : List ℕ} (hnd : l.Nodup) (P : ℕ → Prop)
    [DecidablePred P] :
    (l.toFinset.filter P).card = l.countP (fun k ↦ decide (P k)) := by
  have heq : l.toFinset.filter P = (l.filter fun k ↦ decide (P k)).toFinset := by
    ext k; simp [List.mem_toFinset, decide_eq_true_eq]
  rw [heq, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]

private lemma bdy_left_right_eq {T : HexAffineTable} {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (h : isValidFor T G = true) {m : ℕ} (hm : 10 ≤ m) (a b c : Fin 4) (δ : Fin 2) :
    ((Finset.range 4).filter fun k : ℕ ↦
      min (evalHexDist T a c (k : ℤ)) (evalHexDist T a c ((k : ℤ) - (m : ℤ))) ≠
        min (evalHexDist T b c ((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ))
          (evalHexDist T b c
            (((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ) - (m : ℤ)))).card +
    ((Finset.Ico (m - 3) m).filter fun k : ℕ ↦
      min (evalHexDist T a c (k : ℤ)) (evalHexDist T a c ((k : ℤ) - (m : ℤ))) ≠
        min (evalHexDist T b c ((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ))
          (evalHexDist T b c
            (((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ) - (m : ℤ)))).card =
      bdyResCard T a b c δ := by
  obtain ⟨_, _, hnonneg, _, _, _, hbdy, _⟩ := isValidFor_parts h
  have hk_min : ∀ (x : Fin 4) (k : ℕ), k ≤ 3 →
      min (evalHexDist T x c (k : ℤ)) (evalHexDist T x c ((k : ℤ) - (m : ℤ))) =
        evalHexDist T x c (k : ℤ) := fun x k hk ↦ by
    apply min_eq_left
    have h10 := (hbdy x c).1 (k : ℤ) (by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp)
    rw [evalHexDist_neg_eq (z := (k : ℤ) - (m : ℤ)) (by omega)]
    have hn := (hnonneg x c).2
    have hnn : 0 ≤ (T.1 : ℤ) * (-((k : ℤ) - (m : ℤ))) + cNegAt T x c := by nlinarith
    have hle : (T.1 : ℤ) * (10 - (k : ℤ)) + cNegAt T x c ≤
        (T.1 : ℤ) * (-((k : ℤ) - (m : ℤ))) + cNegAt T x c := by nlinarith
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hnn]; exact h10.trans hle
  have hj_min : ∀ (x : Fin 4) (j : ℕ), 1 ≤ j → j ≤ 4 →
      min (evalHexDist T x c ((m - j : ℕ) : ℤ)) (evalHexDist T x c (-(j : ℤ))) =
        evalHexDist T x c (-(j : ℤ)) := fun x j hj1 hj4 ↦ by
    apply min_eq_right
    have h10 := (hbdy x c).2 (j : ℤ) (by
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;> simp)
    rw [evalHexDist_pos_eq (z := ((m - j : ℕ) : ℤ)) (by omega)]
    have hp := (hnonneg x c).1
    have hnn : 0 ≤ (T.1 : ℤ) * ((m - j : ℕ) : ℤ) + cPosAt T x c := by
      rw [Nat.cast_sub (by omega)]; nlinarith
    have hle : (T.1 : ℤ) * (10 - (j : ℤ)) + cPosAt T x c ≤
        (T.1 : ℤ) * ((m - j : ℕ) : ℤ) + cPosAt T x c := by
      rw [Nat.cast_sub (by omega)]; nlinarith
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hnn]; exact h10.trans hle
  have hleft_eq : ∀ k ∈ Finset.range 4,
      (min (evalHexDist T a c (k : ℤ)) (evalHexDist T a c ((k : ℤ) - (m : ℤ))) ≠
        min (evalHexDist T b c ((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ))
          (evalHexDist T b c
            (((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ) - (m : ℤ)))) ↔
      (evalHexDist T a c (k : ℤ) ≠ evalHexDist T b c ((k : ℤ) - (δ.val : ℤ))) := fun k hk ↦ by
    have hk4 : k < 4 := Finset.mem_range.mp hk
    rw [hk_min a k (by omega)]
    split_ifs with h01
    · have hz1 : ((m - 1 : ℕ) : ℤ) - (m : ℤ) = -((1 : ℕ) : ℤ) := by omega
      rw [hz1, hj_min b 1 le_rfl (by omega), h01.1, h01.2]; simp
    · rw [hk_min b (k - δ.val) (by omega),
        show ((k - δ.val : ℕ) : ℤ) = (k : ℤ) - (δ.val : ℤ) by have := δ.isLt; omega]
  have hright_eq : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ((min (evalHexDist T a c ((m - j : ℕ) : ℤ))
          (evalHexDist T a c (((m - j : ℕ) : ℤ) - (m : ℤ))) ≠
        min (evalHexDist T b c
            ((if m - j = 0 ∧ δ.val = 1 then m - 1 else m - j - δ.val : ℕ) : ℤ))
          (evalHexDist T b c
            (((if m - j = 0 ∧ δ.val = 1 then m - 1 else m - j - δ.val : ℕ) : ℤ) - (m : ℤ)))) ↔
      (evalHexDist T a c (-(j : ℤ)) ≠ evalHexDist T b c (-(j : ℤ) - (δ.val : ℤ)))) :=
    fun j hj1 hj3 ↦ by
      have hcond : ¬ (m - j = 0 ∧ δ.val = 1) := by omega
      have ha_sub : ((m - j : ℕ) : ℤ) - (m : ℤ) = -(j : ℤ) := by omega
      rw [ha_sub, hj_min a j hj1 (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        show m - j - δ.val = m - (j + δ.val) by omega]
      have h1 := hj_min b (j + δ.val) (by omega) (by have := δ.isLt; omega)
      have hz1 : -((j + δ.val : ℕ) : ℤ) = -(j : ℤ) - (δ.val : ℤ) := by push_cast; ring
      have hz2 : ((m - (j + δ.val) : ℕ) : ℤ) - (m : ℤ) = -(j : ℤ) - (δ.val : ℤ) := by
        have := δ.isLt; omega
      rw [hz1] at h1; rw [hz2, h1]
  have hr4 : Finset.range 4 = ([0, 1, 2, 3] : List ℕ).toFinset := by decide
  have hico : Finset.Ico (m - 3) m = ([m - 1, m - 2, m - 3] : List ℕ).toFinset := by
    ext k; simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hnd3 : ([m - 1, m - 2, m - 3] : List ℕ).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, and_true]; omega
  rw [Finset.filter_congr hleft_eq, hr4, filter_toFinset_card (by decide),
    hico, filter_toFinset_card hnd3]
  have hd_eq : ∀ {P Q : Prop} [Decidable P] [Decidable Q],
      (P ↔ Q) → decide P = decide Q := fun h ↦ by simp [h]
  simp only [List.countP_cons, List.countP_nil, bdyResCard,
    hd_eq (hright_eq 1 le_rfl (by omega)), hd_eq (hright_eq 2 (by omega) (by omega)),
    hd_eq (hright_eq 3 (by omega) le_rfl)]
  norm_num

/-- Exact linear cardinality formula `(localResolvingFinset ...).card = edgeLinSlope * q₀ +
edgeLinConst` for all `m = 2 * q₀ + 14 + r` (`r ≤ 1`). -/
theorem hexStrip_resolvingCard_eq_lin {T : HexAffineTable} {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (h : isValidFor T G = true)
    (a b : Fin 4) (δ : Fin 2) (q₀ r : ℕ) (hr : r ≤ 1) :
    ((periodicStripGraph (hexStep G) (2 * q₀ + 14 + r)).localResolvingFinset
      s((⟨0, by omega⟩, a), (⟨δ.val, by omega⟩, b))).card =
      edgeLinSlope T a b δ * q₀ + edgeLinConst T a b δ r := by
  set m := 2 * q₀ + 14 + r
  have hm10 : 10 ≤ m := by omega
  obtain ⟨hs, _, hnonneg, _, _, _, _, hlin⟩ := isValidFor_parts h
  have hdist := hexStrip_dist_eq_min_of_isValidFor h (by omega : 2 ≤ m)
  have hshift := fun (k : Fin m) (c : Fin 4) ↦
    periodicStripGraph_dist_shift (r := 4) (step := hexStep G) (by omega : 0 < m)
      (⟨δ.val, by omega⟩, b) (k, c)
  rw [card_localResolvingFinset_periodicStrip_eq_sum
    (connected_periodicStrip_of_isValidFor h (by omega : 2 ≤ m))]
  have hfiber : ∀ c : Fin 4,
      ((Finset.univ : Finset (Fin m)).filter fun k ↦
        (periodicStripGraph (hexStep G) m).dist (⟨0, by omega⟩, a) (k, c) ≠
          (periodicStripGraph (hexStep G) m).dist (⟨δ.val, by omega⟩, b) (k, c)).card =
      (2 - interiorEqSlope (cPosAt T a c) (cNegAt T a c)
          (cPosAt T b c - (T.1 : ℤ) * (δ.val : ℤ))
          (cNegAt T b c + (T.1 : ℤ) * (δ.val : ℤ))) * q₀ +
        (bdyResCard T a b c δ +
          (7 + r - interiorEqConst T.1 r (cPosAt T a c) (cNegAt T a c)
            (cPosAt T b c - (T.1 : ℤ) * (δ.val : ℤ))
            (cNegAt T b c + (T.1 : ℤ) * (δ.val : ℤ)))) := fun c ↦ by
    let A₁ := cPosAt T a c; let B₁ := cNegAt T a c
    let A₂ := cPosAt T b c - (T.1 : ℤ) * (δ.val : ℤ)
    let B₂ := cNegAt T b c + (T.1 : ℤ) * (δ.val : ℤ)
    let P : ℕ → Prop := fun k ↦
      min (evalHexDist T a c (k : ℤ)) (evalHexDist T a c ((k : ℤ) - (m : ℤ))) ≠
        min (evalHexDist T b c ((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ))
          (evalHexDist T b c
            (((if k = 0 ∧ δ.val = 1 then m - 1 else k - δ.val : ℕ) : ℤ) - (m : ℤ)))
    have hfilt : ((Finset.univ : Finset (Fin m)).filter fun k ↦
        (periodicStripGraph (hexStep G) m).dist (⟨0, by omega⟩, a) (k, c) ≠
          (periodicStripGraph (hexStep G) m).dist (⟨δ.val, by omega⟩, b) (k, c)).card =
        ((Finset.range m).filter P).card :=
      (congrArg Finset.card (Finset.filter_congr fun k _ ↦ by
        rw [hshift k c, hdist a c k, hdist b c _, intModFin_sub_delta (by omega : 2 ≤ m)])).trans
        (card_filter_fin_eq_range m P)
    rw [hfilt, card_range_filter_split hm10]
    have hbdy := bdy_left_right_eq h hm10 a b c δ
    have hIco_congr : ∀ k ∈ Finset.Ico 4 (m - 3),
        P k ↔ (min ((T.1 : ℤ) * (k : ℤ) + A₁) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁) ≠
          min ((T.1 : ℤ) * (k : ℤ) + A₂) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂)) :=
      fun k hk ↦ by
        dsimp only [P]; rw [Finset.mem_Ico] at hk; rw [ite_eq_right_iff.mpr fun h01 ↦ by omega]
        have hδle : δ.val ≤ k := by have := δ.isLt; omega
        rw [evalHexDist_pos_eq (by omega), evalHexDist_neg_eq (by omega),
          evalHexDist_pos_eq (by omega), evalHexDist_neg_eq (by omega)]
        have haP : 0 ≤ (T.1 : ℤ) * (k : ℤ) + A₁ := by have := (hnonneg a c).1; nlinarith
        have haN : 0 ≤ (T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁ := by
          have := (hnonneg a c).2; have hmk3 : (3 : ℤ) ≤ ((m - k : ℕ) : ℤ) := by omega
          nlinarith
        have hbP : 0 ≤ (T.1 : ℤ) * (k : ℤ) + A₂ := by
          have := (hnonneg b c).1; have hkd3 : (3 : ℤ) ≤ (k : ℤ) - (δ.val : ℤ) := by omega
          dsimp [A₂]; nlinarith
        have hbN : 0 ≤ (T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂ := by
          have := (hnonneg b c).2
          have hmkd3 : (3 : ℤ) ≤ ((m - k : ℕ) : ℤ) + (δ.val : ℤ) := by omega
          dsimp [B₂]; nlinarith
        rw [show -((k : ℤ) - (m : ℤ)) = ((m - k : ℕ) : ℤ) by omega,
          show (T.1 : ℤ) * ((k - δ.val : ℕ) : ℤ) + cPosAt T b c =
            (T.1 : ℤ) * (k : ℤ) + A₂ by rw [Nat.cast_sub hδle]; dsimp [A₂]; ring,
          show (T.1 : ℤ) * (-(((k - δ.val : ℕ) : ℤ) - (m : ℤ))) + cNegAt T b c =
            (T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂ by
            rw [Nat.cast_sub hδle, Nat.cast_sub (by omega)]; dsimp [B₂]; ring]
        have hmin1 : ((min ((T.1 : ℤ) * (k : ℤ) + A₁).toNat
            ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁).toNat : ℕ) : ℤ) =
            min ((T.1 : ℤ) * (k : ℤ) + A₁) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁) := by
          rw [Nat.cast_min, Int.toNat_of_nonneg haP, Int.toNat_of_nonneg haN]
        have hmin2 : ((min ((T.1 : ℤ) * (k : ℤ) + A₂).toNat
            ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂).toNat : ℕ) : ℤ) =
            min ((T.1 : ℤ) * (k : ℤ) + A₂) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂) := by
          rw [Nat.cast_min, Int.toNat_of_nonneg hbP, Int.toNat_of_nonneg hbN]
        change _ ≠ _ ↔ _
        rw [not_iff_not, ← Int.ofNat.injEq]; exact (congrArg₂ (· = ·) hmin1 hmin2).to_iff
    rw [Finset.filter_congr hIco_congr]
    have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.Ico 4 (m - 3))
      (fun k : ℕ ↦ min ((T.1 : ℤ) * (k : ℤ) + A₁) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁) =
        min ((T.1 : ℤ) * (k : ℤ) + A₂) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂))
    rw [Nat.card_Ico, show m - 3 - 4 = 2 * q₀ + 7 + r by omega] at hcomp
    have hbd_c : ∀ D ∈ ([B₁ - A₁, B₂ - A₁, B₁ - A₂, B₂ - A₂] : List ℤ),
        let n0z := (T.1 : ℤ) * ((14 + r : ℕ) : ℤ) + D
        0 ≤ n0z ∧ 4 ≤ n0z.toNat / (2 * T.1) ∧ n0z.toNat / (2 * T.1) + 1 ≤ 11 + r ∧
          (n0z.toNat + 2 * T.1 - 1) / (2 * T.1) ≤ 11 + r := fun D hD ↦
      hlin a b c δ.val (by fin_cases δ <;> simp) D hD r
        (by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp)
    obtain ⟨heq_card, hconst_le⟩ := interior_eq_card_formula hs hr hbd_c
    have hslope_le : interiorEqSlope A₁ B₁ A₂ B₂ ≤ 2 := by
      dsimp [interiorEqSlope]; split_ifs <;> omega
    have hmul : (2 - interiorEqSlope A₁ B₁ A₂ B₂) * q₀ + interiorEqSlope A₁ B₁ A₂ B₂ * q₀ =
        2 * q₀ := by rw [← Nat.add_mul, Nat.sub_add_cancel hslope_le]
    have hcomp' : (interiorEqSlope A₁ B₁ A₂ B₂ * q₀ + interiorEqConst T.1 r A₁ B₁ A₂ B₂) +
        ((Finset.Ico 4 (m - 3)).filter fun k : ℕ ↦
          min ((T.1 : ℤ) * (k : ℤ) + A₁) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁) ≠
            min ((T.1 : ℤ) * (k : ℤ) + A₂) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂)).card =
        2 * q₀ + 7 + r := by
      change ((Finset.Ico 4 (2 * q₀ + 14 + r - 3)).filter _).card = _ at heq_card
      simpa only [m, heq_card] using hcomp
    have hneq_card : ((Finset.Ico 4 (m - 3)).filter fun k : ℕ ↦
        min ((T.1 : ℤ) * (k : ℤ) + A₁) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₁) ≠
          min ((T.1 : ℤ) * (k : ℤ) + A₂) ((T.1 : ℤ) * ((m - k : ℕ) : ℤ) + B₂)).card =
        (2 - interiorEqSlope A₁ B₁ A₂ B₂) * q₀ + (7 + r - interiorEqConst T.1 r A₁ B₁ A₂ B₂) :=
      by omega
    rw [hneq_card, show ((Finset.range 4).filter P).card +
        ((2 - interiorEqSlope A₁ B₁ A₂ B₂) * q₀ +
          (7 + r - interiorEqConst T.1 r A₁ B₁ A₂ B₂)) +
        ((Finset.Ico (m - 3) m).filter P).card =
        (2 - interiorEqSlope A₁ B₁ A₂ B₂) * q₀ +
          ((((Finset.range 4).filter P).card + ((Finset.Ico (m - 3) m).filter P).card) +
            (7 + r - interiorEqConst T.1 r A₁ B₁ A₂ B₂)) by ring, hbdy]
  rw [Finset.sum_congr rfl fun c _ ↦ hfiber c, fin4_sum_eq_list_sum, edgeLinSlope,
    edgeLinConst, foldl_add_eq_sum, foldl_add_eq_sum, zero_add, zero_add]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

/-! ### 3. Master Reduction and Upper-Bound Theorems -/

/-- Master theorem proving `(rotSymmGraph G m).minLocalResolvingCard = L m` for all `2 ≤ m`
from `isValidFor T G = true`, small-`m` checks on `2 ≤ m ≤ 13`, and asymptotic linear slope/const
checks for `m ≥ 14`. -/
theorem minLocalResolvingCard_rotSymm_hex_of_table (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (T : HexAffineTable) (L : ℕ → ℕ) (L_slope L_const0 L_const1 : ℕ)
    (hL_large : ∀ q₀ r : ℕ, r ≤ 1 →
      L (2 * q₀ + 14 + r) = L_slope * q₀ + (if r = 0 then L_const0 else L_const1))
    (hval : isValidFor T G = true)
    (hsmall : (List.range' 2 12).all (fun m ↦
      (hexBaseEdges G).all (fun e ↦ decide (L m ≤ smallCard T e.1 e.2.1 e.2.2 m)) &&
      (hexBaseEdges G).any (fun e ↦ decide (smallCard T e.1 e.2.1 e.2.2 m == L m))) = true)
    (hlin : ([0, 1] : List ℕ).all (fun r ↦
      let lc := if r = 0 then L_const0 else L_const1
      (hexBaseEdges G).all (fun e ↦
        decide (L_slope ≤ edgeLinSlope T e.1 e.2.1 e.2.2 ∧
          lc ≤ edgeLinConst T e.1 e.2.1 e.2.2 r)) &&
      (hexBaseEdges G).any (fun e ↦
        decide (edgeLinSlope T e.1 e.2.1 e.2.2 = L_slope ∧
          edgeLinConst T e.1 e.2.1 e.2.2 r = lc))) = true)
    {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph G m).minLocalResolvingCard = L m := by
  by_cases hm14 : m < 14
  · have hm_mem : m ∈ List.range' 2 12 := List.mem_range'.mpr ⟨m - 2, by omega, by omega⟩
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hsmall
    obtain ⟨hge, e₀, he₀, hcard₀⟩ := hsmall m hm_mem
    refine hexStrip_minLocalResolvingCard_eq G hm (fun e he ↦ ?_) ⟨e₀, he₀, ?_⟩
    · rw [hexStrip_resolvingCard_eq_small hval hm]; exact hge e he
    · rw [hexStrip_resolvingCard_eq_small hval hm]; exact hcard₀
  · have hm_ge14 : 14 ≤ m := by omega
    obtain ⟨q₀, r, hr, hm_eq⟩ : ∃ q₀ r : ℕ, r ≤ 1 ∧ m = 2 * q₀ + 14 + r :=
      ⟨(m - 14) / 2, (m - 14) % 2, by omega, by omega⟩
    subst hm_eq; rw [hL_large q₀ r hr]
    have hrm : r ∈ ([0, 1] : List ℕ) := by
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hlin
    obtain ⟨hge, e₀, he₀, hs₀, hc₀⟩ := hlin r hrm
    refine hexStrip_minLocalResolvingCard_eq G hm (fun e he ↦ ?_) ⟨e₀, he₀, ?_⟩
    · rw [hexStrip_resolvingCard_eq_lin hval e.1 e.2.1 e.2.2 q₀ r hr]
      obtain ⟨hs, hc⟩ := hge e he; exact add_le_add (Nat.mul_le_mul_right q₀ hs) hc
    · rw [hexStrip_resolvingCard_eq_lin hval e₀.1 e₀.2.1 e₀.2.2 q₀ r hr, hs₀, hc₀]

/-- Upper bound `localFracMetricDim (rotSymmGraph (hexChordedCycle i) m) ≤ 4 * m / ℓ` from
`minLocalResolvingCard`. -/
theorem localFracMetricDim_rotSymm_hex_le_of_minCard (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤
      (4 * (m : ℝ)) / ((rotSymmGraph (hexChordedCycle i) m).minLocalResolvingCard : ℝ) := by
  have hle := SimpleGraph.localFracMetricDim_le_card_div_minLocalResolvingCard
    (exists_adj_rotSymm_hex i hm)
  rw [card_rotSymm_hex hm, Nat.cast_mul, Nat.cast_ofNat] at hle; linarith

end HexAffineCounting

end Papers.arxiv_2105_07808
