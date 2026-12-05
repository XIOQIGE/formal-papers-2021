module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.CircleMeasureMaps
public import PaperLib.Topology.PL.Interval

import Mathlib.Tactic.FinCases

/-!
# Special Interval Maps $\beta[2n+1,\bar x]$ and $\Psi[\varepsilon,a',d,e,h']$ (`arXiv:2104.03999`)

Explicit piecewise affine Lebesgue measure-preserving interval maps $\beta[2n+1, \bar x]$
(`Eq. e:4`) and five-part bump maps $\Psi[\varepsilon, a', d, e, h']$ (`Eq. e:5`,
`Fig. fig:dendritemap1`), Lemma 17 ($\Psi \in C_\lambda(I)$), interval covering and image
identities, and rational-parameter builders preserving $\mathbb{Q}_\pi$ under affine rescaling,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03999.betaNodeVals`, `Papers.arxiv_2104_03999.betaLapsReal`,
  `Papers.arxiv_2104_03999.betaLapsMap`,
  `Papers.arxiv_2104_03999.measurePreserving_betaLapsMap`,
  `Papers.arxiv_2104_03999.betaLapsLMP`: odd full-lap maps $\beta[2n+1, \bar x]$.
- `Papers.arxiv_2104_03999.PsiParams`, `Papers.arxiv_2104_03999.psiNodes`,
  `Papers.arxiv_2104_03999.psiVals`, `Papers.arxiv_2104_03999.psiReal`,
  `Papers.arxiv_2104_03999.psiMap`, `Papers.arxiv_2104_03999.measurePreserving_psiMap`,
  `Papers.arxiv_2104_03999.psiLMP`: 5-part maps $\Psi[\varepsilon, a', d, e, h']$ and Lemma 17.
- `Papers.arxiv_2104_03999.psiReal_image_L1`, `Papers.arxiv_2104_03999.psiReal_image_R1`,
  `Papers.arxiv_2104_03999.psiReal_image_mid`, `Papers.arxiv_2104_03999.psiReal_image_Icc`,
  `Papers.arxiv_2104_03999.psiReal_mem_Icc_mid`: covering and middle-range identities for $\Psi$.
- `Papers.arxiv_2104_03999.psiParams_of_rat_margin`,
  `Papers.arxiv_2104_03999.exists_rat_psiParams_within`,
  `Papers.arxiv_2104_03999.posAffineMap_psiNodes_mem_qPiSet`: rational-parameter builders
  keeping all interior breakpoints inside $\mathbb{Q}_\pi$.

## Source correspondence

- `main.tex`:
  - Section 3.2: `betaNodeVals`, `betaLapsReal`, `betaLapsMap`,
    `measurePreserving_betaLapsMap`, `betaLapsLMP`.
  - Section 3.2 (Lemma 17): `PsiParams`,
    `psiNodes`, `psiVals`, `psiReal`, `psiMap`, `measurePreserving_psiMap`, `psiLMP`.
  - Section 3.3 (`(C4)`, `(C5)`): `psiReal_image_L1`,
    `psiReal_image_R1`, `psiReal_image_mid`, `psiReal_image_Icc`, `psiReal_mem_Icc_mid`,
    `psiParams_of_rat_margin`, `exists_rat_psiParams_within`, `posAffineMap_psiNodes_mem_qPiSet`.
-/

public section

namespace Papers.arxiv_2104_03999

open MeasureTheory Set
open scoped unitInterval

section PolygonalHelpers

private theorem polygonalInterp_mem_Icc {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    {v : Fin (N + 2) → ℝ} (hv : ∀ j : Fin (N + 2), v j ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    TauCeti.polygonalInterp s v t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt t (s 0) with ht0 | ht0
  · rw [TauCeti.polygonalInterp_of_le_first v ht0]
    exact hv 0
  · rcases le_or_gt (s (Fin.last (N + 1))) t with htl | htl
    · rw [TauCeti.polygonalInterp_of_last_le hs v htl]
      exact hv (Fin.last (N + 1))
    · have hsub : Order.IsIntervalSubdivision s (s 0) (s (Fin.last (N + 1))) :=
        Order.isIntervalSubdivision_iff.mpr ⟨hs.monotone, rfl, rfl⟩
      obtain ⟨k, hk, _⟩ := hsub.existsUnique_mem_Ico ⟨ht0.le, htl⟩
      have hmem : TauCeti.polygonalInterp s v t ∈
          TauCeti.polygonalInterp s v '' Set.Icc (s k.castSucc) (s k.succ) :=
        ⟨t, ⟨hk.1, hk.2.le⟩, rfl⟩
      rw [TauCeti.image_polygonalInterp_Icc hs v k, affineSegment_eq_segment] at hmem
      exact (convex_Icc (0 : ℝ) 1).segment_subset (hv k.castSucc) (hv k.succ) hmem

private theorem intervalMapReal_polygonalInterp_eq {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1) {v : Fin (N + 2) → ℝ}
    (F : IntervalMap) (hF : ∀ t : I, (F t : ℝ) = TauCeti.polygonalInterp s v t.1) (t : ℝ) :
    intervalMapReal F t = TauCeti.polygonalInterp s v t := by
  rw [intervalMapReal_def, hF]
  rcases le_total t 0 with ht0 | ht0
  · have h0 : (0 : ℝ) ≤ s 0 := hs.isIntervalSubdivision.apply_zero.ge
    rw [Set.projIcc_of_le_left zero_le_one ht0, Subtype.coe_mk,
      TauCeti.polygonalInterp_of_le_first v (ht0.trans h0),
      TauCeti.polygonalInterp_of_le_first v h0]
  · rcases le_total 1 t with ht1 | ht1
    · have h1 : s (Fin.last (N + 1)) ≤ 1 := hs.isIntervalSubdivision.apply_last.le
      rw [Set.projIcc_of_right_le zero_le_one ht1, Subtype.coe_mk,
        TauCeti.polygonalInterp_of_last_le hs.strictMono v (h1.trans ht1),
        TauCeti.polygonalInterp_of_last_le hs.strictMono v h1]
    · rw [Set.projIcc_of_mem zero_le_one ⟨ht0, ht1⟩]

private theorem polygonalInterp_piece_slope {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (v : Fin (N + 2) → ℝ) (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (s k.castSucc) (s k.succ)) :
    TauCeti.polygonalInterp s v t =
      TauCeti.polygonalInterp s v (s k.castSucc) +
        ((v k.succ - v k.castSucc) / (s k.succ - s k.castSucc)) * (t - s k.castSucc) := by
  rw [TauCeti.polygonalInterp_eq_secantAffineMap hs v k ht,
    TauCeti.polygonalInterp_node hs v k.castSucc, TauCeti.secantAffineMap_apply, smul_eq_mul]
  ring

private theorem image_polygonalInterp_Icc_eq_Icc_of_le {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs : StrictMono s) {v : Fin (N + 2) → ℝ} (k : Fin (N + 1))
    (hle : v k.castSucc ≤ v k.succ) :
    TauCeti.polygonalInterp s v '' Set.Icc (s k.castSucc) (s k.succ) =
      Set.Icc (v k.castSucc) (v k.succ) := by
  rw [TauCeti.image_polygonalInterp_Icc hs v k, affineSegment_eq_segment, segment_eq_Icc hle]

private theorem image_polygonalInterp_Icc_eq_Icc_of_ge {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs : StrictMono s) {v : Fin (N + 2) → ℝ} (k : Fin (N + 1))
    (hle : v k.succ ≤ v k.castSucc) :
    TauCeti.polygonalInterp s v '' Set.Icc (s k.castSucc) (s k.succ) =
      Set.Icc (v k.succ) (v k.castSucc) := by
  rw [TauCeti.image_polygonalInterp_Icc hs v k, affineSegment_eq_segment, segment_symm,
    segment_eq_Icc hle]

end PolygonalHelpers

section BetaFullLapMaps

/-- Nodal values for the odd full-lap map $\beta[2n+1, \bar x]$ (`Eq. e:4`): `0` at even indices
and `1` at odd indices. -/
def betaNodeVals (n : ℕ) (i : Fin (2 * n + 2)) : ℝ :=
  if i.val % 2 = 0 then 0 else 1

/-- Definitional equality for `betaNodeVals`. -/
theorem betaNodeVals_def (n : ℕ) :
    betaNodeVals n = fun i : Fin (2 * n + 2) ↦ if i.val % 2 = 0 then 0 else 1 := by
  rfl

/-- Pointwise evaluation of `betaNodeVals`. -/
theorem betaNodeVals_apply (n : ℕ) (i : Fin (2 * n + 2)) :
    betaNodeVals n i = if i.val % 2 = 0 then 0 else 1 := by
  rfl

/-- At index `0`, `betaNodeVals n 0 = 0`. -/
@[simp]
theorem betaNodeVals_zero (n : ℕ) : betaNodeVals n 0 = 0 := by
  simp [betaNodeVals]

/-- At the last index `2 * n + 1`, `betaNodeVals n (Fin.last (2 * n + 1)) = 1`. -/
@[simp]
theorem betaNodeVals_last (n : ℕ) : betaNodeVals n (Fin.last (2 * n + 1)) = 1 := by
  simp [betaNodeVals]

/-- At any even index, `betaNodeVals` evaluates to `0`. -/
theorem betaNodeVals_of_even {n : ℕ} {i : Fin (2 * n + 2)} (hi : i.val % 2 = 0) :
    betaNodeVals n i = 0 := by
  simp [betaNodeVals, hi]

/-- At any odd index, `betaNodeVals` evaluates to `1`. -/
theorem betaNodeVals_of_odd {n : ℕ} {i : Fin (2 * n + 2)} (hi : i.val % 2 = 1) :
    betaNodeVals n i = 1 := by
  simp [betaNodeVals, hi]

/-- Every nodal value of `betaNodeVals` lies in `[0, 1]`. -/
theorem betaNodeVals_mem_Icc (n : ℕ) (i : Fin (2 * n + 2)) :
    betaNodeVals n i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [betaNodeVals_apply]
  split_ifs <;> simp

private theorem betaNodeVals_succ_sub_castSucc_abs (n : ℕ) (k : Fin (2 * n + 1)) :
    |betaNodeVals n k.succ - betaNodeVals n k.castSucc| = 1 := by
  rw [betaNodeVals_apply, betaNodeVals_apply, Fin.val_succ, Fin.val_castSucc]
  rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · have hk1 : (k.val + 1) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (k.val + 1) % 2 = 0 := by omega
    simp [hk, hk1]

private theorem betaNodeVals_uIoo (n : ℕ) (k : Fin (2 * n + 1)) :
    Set.uIoo (betaNodeVals n k.castSucc) (betaNodeVals n k.succ) = Set.Ioo (0 : ℝ) 1 := by
  rw [betaNodeVals_apply, betaNodeVals_apply, Fin.val_succ, Fin.val_castSucc]
  rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · have hk1 : (k.val + 1) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (k.val + 1) % 2 = 0 := by omega
    simp [hk, hk1]

/-- Real-line piecewise affine interpolant for $\beta[2n+1, \bar x]$ (`Eq. e:4`). -/
noncomputable def betaLapsReal (n : ℕ) (x : Fin (2 * n + 2) → ℝ) : ℝ → ℝ :=
  TauCeti.polygonalInterp x (betaNodeVals n)

/-- Definitional equality for `betaLapsReal`. -/
theorem betaLapsReal_def (n : ℕ) (x : Fin (2 * n + 2) → ℝ) :
    betaLapsReal n x = TauCeti.polygonalInterp x (betaNodeVals n) := by
  rfl

/-- Pointwise evaluation of `betaLapsReal`. -/
theorem betaLapsReal_apply (n : ℕ) (x : Fin (2 * n + 2) → ℝ) (t : ℝ) :
    betaLapsReal n x t = TauCeti.polygonalInterp x (betaNodeVals n) t := by
  rfl

/-- Continuity of `betaLapsReal n x` for any strict interval subdivision `x` of `[0, 1]`. -/
theorem continuous_betaLapsReal {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : Continuous (betaLapsReal n x) :=
  TauCeti.continuous_polygonalInterp hx.strictMono (betaNodeVals n)

/-- `betaLapsReal n x` interpolates `betaNodeVals n` at every node `x j`. -/
theorem betaLapsReal_node {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (j : Fin (2 * n + 2)) :
    betaLapsReal n x (x j) = betaNodeVals n j :=
  TauCeti.polygonalInterp_node hx.strictMono (betaNodeVals n) j

/-- At `0`, `betaLapsReal n x 0 = 0`. -/
theorem betaLapsReal_zero {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : betaLapsReal n x 0 = 0 := by
  have h0 := betaLapsReal_node hx 0
  rwa [hx.isIntervalSubdivision.apply_zero, betaNodeVals_zero] at h0

/-- At `1`, `betaLapsReal n x 1 = 1`. -/
theorem betaLapsReal_one {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : betaLapsReal n x 1 = 1 := by
  have h1 := betaLapsReal_node hx (Fin.last (2 * n + 1))
  rwa [hx.isIntervalSubdivision.apply_last, betaNodeVals_last] at h1

/-- For every `t : ℝ`, `betaLapsReal n x t ∈ [0, 1]`. -/
theorem betaLapsReal_mem_Icc {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (t : ℝ) :
    betaLapsReal n x t ∈ Set.Icc (0 : ℝ) 1 :=
  polygonalInterp_mem_Icc hx.strictMono (betaNodeVals_mem_Icc n) t

/-- On each subinterval `[x k.castSucc, x k.succ]`, `betaLapsReal n x` agrees with the `k`-th
secant affine map `TauCeti.secantAffineMap x (betaNodeVals n) k`. -/
theorem betaLapsReal_piece_eq_secantAffineMap {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin (2 * n + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    betaLapsReal n x t = TauCeti.secantAffineMap x (betaNodeVals n) k t :=
  TauCeti.polygonalInterp_eq_secantAffineMap hx.strictMono (betaNodeVals n) k ht

/-- Each lap `[x k.castSucc, x k.succ]` maps surjectively onto `[0, 1]` under `betaLapsReal`. -/
theorem betaLapsReal_image_piece {n : ℕ} {x : Fin (2 * n + 2) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin (2 * n + 1)) :
    betaLapsReal n x '' Set.Icc (x k.castSucc) (x k.succ) = Set.Icc (0 : ℝ) 1 := by
  rw [betaLapsReal_def]
  rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · have hk1 : (k.val + 1) % 2 = 1 := by omega
    have h0 : betaNodeVals n k.castSucc = 0 := betaNodeVals_of_even (by simpa using hk)
    have h1 : betaNodeVals n k.succ = 1 := betaNodeVals_of_odd (by simpa using hk1)
    rw [image_polygonalInterp_Icc_eq_Icc_of_le hx.strictMono k (by rw [h0, h1]; norm_num), h0, h1]
  · have hk1 : (k.val + 1) % 2 = 0 := by omega
    have h0 : betaNodeVals n k.castSucc = 1 := betaNodeVals_of_odd (by simpa using hk)
    have h1 : betaNodeVals n k.succ = 0 := betaNodeVals_of_even (by simpa using hk1)
    rw [image_polygonalInterp_Icc_eq_Icc_of_ge hx.strictMono k (by rw [h0, h1]; norm_num), h0, h1]

/-- Bundled continuous interval map $\beta[2n+1, \bar x] : I \to I$ (`Eq. e:4`). -/
noncomputable def betaLapsMap (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : IntervalMap :=
  ⟨fun t ↦ ⟨betaLapsReal n x t.1, betaLapsReal_mem_Icc hx t.1⟩,
    Continuous.subtype_mk ((continuous_betaLapsReal hx).comp continuous_subtype_val) _⟩

/-- Pointwise evaluation of `betaLapsMap` coerced to `ℝ`. -/
@[simp]
theorem betaLapsMap_apply (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (t : I) :
    (betaLapsMap n x hx t : ℝ) = betaLapsReal n x t := by
  rfl

/-- `intervalMapReal (betaLapsMap n x hx)` equals `betaLapsReal n x` everywhere on `ℝ`. -/
@[simp]
theorem intervalMapReal_betaLapsMap (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (t : ℝ) :
    intervalMapReal (betaLapsMap n x hx) t = betaLapsReal n x t :=
  intervalMapReal_polygonalInterp_eq hx (betaLapsMap n x hx) (betaLapsMap_apply n x hx) t

/-- `betaLapsMap` interpolates `betaNodeVals` at every subdivision node `x j`. -/
theorem betaLapsMap_node (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (j : Fin (2 * n + 2)) :
    (betaLapsMap n x hx ⟨x j, hx.isIntervalSubdivision.mem_Icc j⟩ : ℝ) = betaNodeVals n j := by
  simp [betaLapsReal_node hx j]

/-- At `0`, `betaLapsMap n x hx 0 = 0`. -/
@[simp]
theorem betaLapsMap_zero (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : betaLapsMap n x hx 0 = 0 :=
  Subtype.ext (by change betaLapsReal n x 0 = 0; exact betaLapsReal_zero hx)

/-- At `1`, `betaLapsMap n x hx 1 = 1`. -/
@[simp]
theorem betaLapsMap_one (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : betaLapsMap n x hx 1 = 1 :=
  Subtype.ext (by change betaLapsReal n x 1 = 1; exact betaLapsReal_one hx)

/-- On each subinterval `[x k.castSucc, x k.succ]`, `intervalMapReal (betaLapsMap n x hx)` agrees
with `TauCeti.secantAffineMap x (betaNodeVals n) k`. -/
theorem betaLapsMap_piece_eq_secantAffineMap (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin (2 * n + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    intervalMapReal (betaLapsMap n x hx) t = TauCeti.secantAffineMap x (betaNodeVals n) k t := by
  rw [intervalMapReal_betaLapsMap, betaLapsReal_piece_eq_secantAffineMap hx k ht]

/-- Every odd full-lap map $\beta[2n+1, \bar x]$ preserves Lebesgue measure on `[0, 1]`
(`Eq. e:4`). -/
theorem measurePreserving_betaLapsMap (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    MeasurePreserving (betaLapsMap n x hx) volume volume := by
  let m : Fin (2 * n + 1) → ℝ := fun k ↦
    (betaNodeVals n k.succ - betaNodeVals n k.castSucc) / (x k.succ - x k.castSucc)
  have hm_abs (k : Fin (2 * n + 1)) : |m k| = (x k.succ - x k.castSucc)⁻¹ := by
    have hpos : 0 < x k.succ - x k.castSucc := sub_pos.mpr (hx.apply_castSucc_lt_succ k)
    dsimp only [m]
    rw [abs_div, betaNodeVals_succ_sub_castSucc_abs, abs_of_pos hpos, one_div]
  have haff : ∀ k : Fin (2 * n + 1), m k ≠ 0 ∧
      ∀ t ∈ Set.Icc (x k.castSucc) (x k.succ),
        intervalMapReal (betaLapsMap n x hx) t =
          intervalMapReal (betaLapsMap n x hx) (x k.castSucc) + m k * (t - x k.castSucc) := by
    intro k
    refine ⟨?_, fun t ht ↦ ?_⟩
    · intro hm0
      have hpos : 0 < (x k.succ - x k.castSucc)⁻¹ :=
        inv_pos.mpr (sub_pos.mpr (hx.apply_castSucc_lt_succ k))
      have := hm_abs k
      rw [hm0, abs_zero] at this
      linarith
    · rw [intervalMapReal_betaLapsMap, intervalMapReal_betaLapsMap, betaLapsReal_def]
      exact polygonalInterp_piece_slope hx.strictMono (betaNodeVals n) k ht
  rw [measurePreserving_intervalMap_iff_slope_sum_eq_one (betaLapsMap n x hx) hx haff]
  intro y hy
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := hy.1
  have hterm (k : Fin (2 * n + 1)) :
      (Set.uIoo (intervalMapReal (betaLapsMap n x hx) (x k.castSucc))
          (intervalMapReal (betaLapsMap n x hx) (x k.succ))).indicator (fun _ ↦ |m k|⁻¹) y =
        x k.succ - x k.castSucc := by
    rw [intervalMapReal_betaLapsMap, intervalMapReal_betaLapsMap,
      betaLapsReal_node hx, betaLapsReal_node hx, betaNodeVals_uIoo,
      Set.indicator_of_mem hyIoo, hm_abs, inv_inv]
  simp_rw [hterm]
  have hsum := Order.sum_sub_apply_of_endpoints (id : ℝ → ℝ)
    hx.isIntervalSubdivision.apply_zero hx.isIntervalSubdivision.apply_last
  simpa only [id_eq] using hsum.trans (by norm_num)

/-- Bundled `IntervalLMP` for $\beta[2n+1, \bar x]$. -/
noncomputable def betaLapsLMP (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : IntervalLMP :=
  ⟨betaLapsMap n x hx, measurePreserving_betaLapsMap n x hx⟩

@[simp]
theorem betaLapsLMP_coe (n : ℕ) (x : Fin (2 * n + 2) → ℝ)
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    (betaLapsLMP n x hx : IntervalMap) = betaLapsMap n x hx := by
  rfl

end BetaFullLapMaps

section PsiFivePartMaps

/-- Admissibility predicate (`Eq. e:5`) for parameters `ε, a', d, e, h'` defining
$\Psi[\varepsilon, a', d, e, h']$. -/
def PsiParams (ε a' d e h' : ℝ) : Prop :=
  0 < ε / 3 ∧ ε / 3 < a' ∧ a' + 2 * ε / 3 < d ∧ d < e ∧ e < h' - 2 * ε / 3 ∧ h' < 1 - ε / 3

/-- Definitional equality for `PsiParams`. -/
theorem psiParams_def (ε a' d e h' : ℝ) :
    PsiParams ε a' d e h' =
      (0 < ε / 3 ∧ ε / 3 < a' ∧ a' + 2 * ε / 3 < d ∧ d < e ∧ e < h' - 2 * ε / 3 ∧
        h' < 1 - ε / 3) := by
  rfl

/-- Characterization of `PsiParams`. -/
@[simp, grind =]
theorem psiParams_iff {ε a' d e h' : ℝ} :
    PsiParams ε a' d e h' ↔
      0 < ε / 3 ∧ ε / 3 < a' ∧ a' + 2 * ε / 3 < d ∧ d < e ∧ e < h' - 2 * ε / 3 ∧
        h' < 1 - ε / 3 :=
  Iff.rfl

/-- Any admissible parameter `ε` for $\Psi$ is positive. -/
theorem PsiParams.eps_pos {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') : 0 < ε := by
  linarith [hp.1]

/-- Any admissible parameter `ε` for $\Psi$ satisfies `ε < 1 / 2` (derived from `Eq. e:5`). -/
theorem PsiParams.eps_lt_half {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') : ε < 1 / 2 := by
  linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]

/-- Any admissible parameter `ε` for $\Psi$ satisfies `ε < 1 - ε`. -/
theorem PsiParams.eps_lt_one_sub_eps {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    ε < 1 - ε := by
  linarith [hp.eps_lt_half]

/-- The 12 breakpoint nodes `(0, a, a', b', c', d, e, f', g', h', h, 1)` of
$\Psi[\varepsilon, a', d, e, h']$ (`Fig. fig:dendritemap1`). -/
noncomputable def psiNodes (ε a' d e h' : ℝ) (i : Fin 12) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => ε / 3
  | 2 => a'
  | 3 => a' + ε / 3
  | 4 => a' + 2 * ε / 3
  | 5 => d
  | 6 => e
  | 7 => h' - 2 * ε / 3
  | 8 => h' - ε / 3
  | 9 => h'
  | 10 => 1 - ε / 3
  | _ => 1

/-- Definitional equality for `psiNodes`. -/
theorem psiNodes_def (ε a' d e h' : ℝ) (i : Fin 12) :
    psiNodes ε a' d e h' i =
      match i.val with
      | 0 => 0
      | 1 => ε / 3
      | 2 => a'
      | 3 => a' + ε / 3
      | 4 => a' + 2 * ε / 3
      | 5 => d
      | 6 => e
      | 7 => h' - 2 * ε / 3
      | 8 => h' - ε / 3
      | 9 => h'
      | 10 => 1 - ε / 3
      | _ => 1 := by
  rfl

/-- The 12 nodal values `(0, ε, 1 - ε, 1, 1 - ε, ε, 1 - ε, ε, 0, ε, 1 - ε, 1)` of
$\Psi[\varepsilon, a', d, e, h']$ (`Fig. fig:dendritemap1`). -/
noncomputable def psiVals (ε : ℝ) (i : Fin 12) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => ε
  | 2 => 1 - ε
  | 3 => 1
  | 4 => 1 - ε
  | 5 => ε
  | 6 => 1 - ε
  | 7 => ε
  | 8 => 0
  | 9 => ε
  | 10 => 1 - ε
  | _ => 1

/-- Definitional equality for `psiVals`. -/
theorem psiVals_def (ε : ℝ) (i : Fin 12) :
    psiVals ε i =
      match i.val with
      | 0 => 0
      | 1 => ε
      | 2 => 1 - ε
      | 3 => 1
      | 4 => 1 - ε
      | 5 => ε
      | 6 => 1 - ε
      | 7 => ε
      | 8 => 0
      | 9 => ε
      | 10 => 1 - ε
      | _ => 1 := by
  rfl

/-- Every nodal value `psiVals ε j` lies in `[0, 1]` when `PsiParams ε a' d e h'` holds. -/
theorem psiVals_mem_Icc {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (j : Fin 12) :
    psiVals ε j ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ε := hp.eps_pos.le
  have h1 : ε ≤ 1 := by linarith [hp.eps_lt_half]
  fin_cases j <;> simp only [psiVals] <;> exact ⟨by linarith, by linarith⟩

/-- Under `PsiParams ε a' d e h'`, `psiNodes ε a' d e h'` is a strict interval subdivision of
`[0, 1]`. -/
theorem isStrictIntervalSubdivision_psiNodes {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    Order.IsStrictIntervalSubdivision (psiNodes ε a' d e h') 0 1 := by
  have h1 : 0 < ε / 3 := hp.1
  have h2 : ε / 3 < a' := hp.2.1
  have h3 : a' + 2 * ε / 3 < d := hp.2.2.1
  have h4 : d < e := hp.2.2.2.1
  have h5 : e < h' - 2 * ε / 3 := hp.2.2.2.2.1
  have h6 : h' < 1 - ε / 3 := hp.2.2.2.2.2
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, rfl, rfl⟩
  intro k
  fin_cases k <;> simp only [psiNodes, Fin.val_castSucc, Fin.val_succ, Nat.reduceAdd] <;> linarith

/-- Real-line piecewise affine map $\Psi[\varepsilon, a', d, e, h'] : \mathbb{R} \to \mathbb{R}$
(`Eq. e:5`, `Fig. fig:dendritemap1`). -/
noncomputable def psiReal (ε a' d e h' : ℝ) : ℝ → ℝ :=
  TauCeti.polygonalInterp (psiNodes ε a' d e h') (psiVals ε)

/-- Definitional equality for `psiReal`. -/
theorem psiReal_def (ε a' d e h' : ℝ) :
    psiReal ε a' d e h' = TauCeti.polygonalInterp (psiNodes ε a' d e h') (psiVals ε) := by
  rfl

/-- Pointwise evaluation of `psiReal`. -/
theorem psiReal_apply (ε a' d e h' t : ℝ) :
    psiReal ε a' d e h' t = TauCeti.polygonalInterp (psiNodes ε a' d e h') (psiVals ε) t := by
  rfl

/-- Continuity of `psiReal ε a' d e h'` under `PsiParams`. -/
theorem continuous_psiReal {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    Continuous (psiReal ε a' d e h') :=
  TauCeti.continuous_polygonalInterp (isStrictIntervalSubdivision_psiNodes hp).strictMono
    (psiVals ε)

/-- `psiReal` interpolates `psiVals ε` at every node `psiNodes ε a' d e h' j`. -/
theorem psiReal_node {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (j : Fin 12) :
    psiReal ε a' d e h' (psiNodes ε a' d e h' j) = psiVals ε j :=
  TauCeti.polygonalInterp_node (isStrictIntervalSubdivision_psiNodes hp).strictMono
    (psiVals ε) j

/-- `psiReal` fixes `0`. -/
theorem psiReal_zero {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    psiReal ε a' d e h' 0 = 0 := by
  have h0 : (0 : ℝ) = psiNodes ε a' d e h' 0 := rfl
  rw [h0, psiReal_node hp 0]
  rfl

/-- `psiReal` fixes `1`. -/
theorem psiReal_one {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    psiReal ε a' d e h' 1 = 1 := by
  have h1 : (1 : ℝ) = psiNodes ε a' d e h' (Fin.last 11) := rfl
  rw [h1, psiReal_node hp (Fin.last 11)]
  rfl

/-- For every `t : ℝ`, `psiReal ε a' d e h' t ∈ [0, 1]`. -/
theorem psiReal_mem_Icc {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (t : ℝ) :
    psiReal ε a' d e h' t ∈ Set.Icc (0 : ℝ) 1 :=
  polygonalInterp_mem_Icc (isStrictIntervalSubdivision_psiNodes hp).strictMono
    (psiVals_mem_Icc hp) t

/-- On each subinterval `[psiNodes ... k.castSucc, psiNodes ... k.succ]`, `psiReal` agrees with
the `k`-th secant affine map. -/
theorem psiReal_piece_eq_secantAffineMap {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h')
    (k : Fin 11) {t : ℝ}
    (ht : t ∈ Set.Icc (psiNodes ε a' d e h' k.castSucc) (psiNodes ε a' d e h' k.succ)) :
    psiReal ε a' d e h' t = TauCeti.secantAffineMap (psiNodes ε a' d e h') (psiVals ε) k t :=
  TauCeti.polygonalInterp_eq_secantAffineMap (isStrictIntervalSubdivision_psiNodes hp).strictMono
    (psiVals ε) k ht

/-- Bundled continuous interval map $\Psi[\varepsilon, a', d, e, h'] : I \to I$. -/
noncomputable def psiMap {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') : IntervalMap :=
  ⟨fun t ↦ ⟨psiReal ε a' d e h' t.1, psiReal_mem_Icc hp t.1⟩,
    Continuous.subtype_mk ((continuous_psiReal hp).comp continuous_subtype_val) _⟩

/-- Pointwise evaluation of `psiMap` coerced to `ℝ`. -/
@[simp]
theorem psiMap_apply {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (t : I) :
    (psiMap hp t : ℝ) = psiReal ε a' d e h' t := by
  rfl

/-- `intervalMapReal (psiMap hp)` agrees with `psiReal ε a' d e h'` everywhere on `ℝ`. -/
@[simp]
theorem intervalMapReal_psiMap {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (t : ℝ) :
    intervalMapReal (psiMap hp) t = psiReal ε a' d e h' t :=
  intervalMapReal_polygonalInterp_eq (isStrictIntervalSubdivision_psiNodes hp)
    (psiMap hp) (psiMap_apply hp) t

/-- `psiMap hp` interpolates `psiVals ε` at every subdivision node `psiNodes ε a' d e h' j`. -/
theorem psiMap_node {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (j : Fin 12) :
    (psiMap hp ⟨psiNodes ε a' d e h' j,
        (isStrictIntervalSubdivision_psiNodes hp).isIntervalSubdivision.mem_Icc j⟩ : ℝ) =
      psiVals ε j := by
  simp [psiReal_node hp j]

/-- `psiMap hp` fixes `0`. -/
@[simp]
theorem psiMap_zero {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') : psiMap hp 0 = 0 :=
  Subtype.ext (by change psiReal ε a' d e h' 0 = 0; exact psiReal_zero hp)

/-- `psiMap hp` fixes `1`. -/
@[simp]
theorem psiMap_one {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') : psiMap hp 1 = 1 :=
  Subtype.ext (by change psiReal ε a' d e h' 1 = 1; exact psiReal_one hp)

private lemma sum_fin_eleven (f : Fin 11 → ℝ) :
    (∑ k : Fin 11, f k) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
  rfl

private theorem psi_piece_abs_slope_inv {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h')
    (k : Fin 11) :
    |(psiVals ε k.succ - psiVals ε k.castSucc) /
        (psiNodes ε a' d e h' k.succ - psiNodes ε a' d e h' k.castSucc)|⁻¹ =
      match k.val with
      | 0 => 1 / 3
      | 1 => (a' - ε / 3) / (1 - 2 * ε)
      | 2 => 1 / 3
      | 3 => 1 / 3
      | 4 => (d - (a' + 2 * ε / 3)) / (1 - 2 * ε)
      | 5 => (e - d) / (1 - 2 * ε)
      | 6 => (h' - 2 * ε / 3 - e) / (1 - 2 * ε)
      | 7 => 1 / 3
      | 8 => 1 / 3
      | 9 => (1 - ε / 3 - h') / (1 - 2 * ε)
      | _ => 1 / 3 := by
  have h1 : 0 < ε / 3 := hp.1
  have h2 : ε / 3 < a' := hp.2.1
  have h3 : a' + 2 * ε / 3 < d := hp.2.2.1
  have h4 : d < e := hp.2.2.2.1
  have h5 : e < h' - 2 * ε / 3 := hp.2.2.2.2.1
  have h6 : h' < 1 - ε / 3 := hp.2.2.2.2.2
  have h0 : 0 < ε := hp.eps_pos
  have hhalf : ε < 1 / 2 := hp.eps_lt_half
  have hthird_pos {u v : ℝ} (hu : 0 < u) (hv : v = u / 3) : |u / v|⁻¹ = 1 / 3 := by
    have hv0 : 0 < v := by linarith
    rw [abs_div, abs_of_pos hu, abs_of_pos hv0, inv_div, hv, div_div_cancel_left₀ hu.ne']
    norm_num
  have hthird_neg {u v : ℝ} (hu : u < 0) (hv : v = (-u) / 3) : |u / v|⁻¹ = 1 / 3 := by
    have hv0 : 0 < v := by linarith
    rw [abs_div, abs_of_neg hu, abs_of_pos hv0, inv_div, hv,
      div_div_cancel_left₀ (neg_pos.mpr hu).ne']
    norm_num
  have hmid_pos {u v w : ℝ} (hv : 0 < v) (hu : u = 1 - 2 * ε) (hw : v = w) :
      |u / v|⁻¹ = w / (1 - 2 * ε) := by
    have hpos : 0 < 1 - 2 * ε := by linarith
    subst hu hw
    rw [abs_div, abs_of_pos hpos, abs_of_pos hv, inv_div]
  have hmid_neg {u v w : ℝ} (hv : 0 < v) (hu : u = -(1 - 2 * ε)) (hw : v = w) :
      |u / v|⁻¹ = w / (1 - 2 * ε) := by
    have hpos : 0 < 1 - 2 * ε := by linarith
    have hneg : -(1 - 2 * ε) < 0 := by linarith
    subst hu hw
    rw [abs_div, abs_of_neg hneg, neg_neg, abs_of_pos hv, inv_div]
  fin_cases k <;> simp only [psiVals, psiNodes, Fin.val_castSucc, Fin.val_succ, Nat.reduceAdd]
  · exact hthird_pos (by linarith) (by ring)
  · exact hmid_pos (by linarith) (by ring) (by ring)
  · exact hthird_pos (by linarith) (by ring)
  · exact hthird_neg (by linarith) (by ring)
  · exact hmid_neg (by linarith) (by ring) (by ring)
  · exact hmid_pos (by linarith) (by ring) (by ring)
  · exact hmid_neg (by linarith) (by ring) (by ring)
  · exact hthird_neg (by linarith) (by ring)
  · exact hthird_pos (by linarith) (by ring)
  · exact hmid_pos (by linarith) (by ring) (by ring)
  · exact hthird_pos (by linarith) (by ring)

private theorem psi_piece_uIoo {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') (k : Fin 11) :
    Set.uIoo (psiVals ε k.castSucc) (psiVals ε k.succ) =
      match k.val with
      | 0 => Set.Ioo 0 ε
      | 1 => Set.Ioo ε (1 - ε)
      | 2 => Set.Ioo (1 - ε) 1
      | 3 => Set.Ioo (1 - ε) 1
      | 4 => Set.Ioo ε (1 - ε)
      | 5 => Set.Ioo ε (1 - ε)
      | 6 => Set.Ioo ε (1 - ε)
      | 7 => Set.Ioo 0 ε
      | 8 => Set.Ioo 0 ε
      | 9 => Set.Ioo ε (1 - ε)
      | _ => Set.Ioo (1 - ε) 1 := by
  have h0 : 0 < ε := hp.eps_pos
  have hmid : ε < 1 - ε := hp.eps_lt_one_sub_eps
  have h1 : 1 - ε < 1 := by linarith
  fin_cases k <;> simp only [psiVals, Fin.val_castSucc, Fin.val_succ, Nat.reduceAdd] <;>
    first
    | exact Set.uIoo_of_lt h0 | exact Set.uIoo_of_gt h0
    | exact Set.uIoo_of_lt hmid | exact Set.uIoo_of_gt hmid
    | exact Set.uIoo_of_lt h1 | exact Set.uIoo_of_gt h1

/-- Lemma 17: for every admissible parameter tuple `(ε, a', d, e, h')` satisfying `Eq. e:5`,
$\Psi[\varepsilon, a', d, e, h'] \in C_\lambda(I)$. -/
theorem measurePreserving_psiMap {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    MeasurePreserving (psiMap hp) volume volume := by
  have hs := isStrictIntervalSubdivision_psiNodes hp
  let m : Fin 11 → ℝ := fun k ↦
    (psiVals ε k.succ - psiVals ε k.castSucc) /
      (psiNodes ε a' d e h' k.succ - psiNodes ε a' d e h' k.castSucc)
  have hm_ne (k : Fin 11) : m k ≠ 0 := by
    have hdx : psiNodes ε a' d e h' k.succ - psiNodes ε a' d e h' k.castSucc ≠ 0 :=
      (sub_pos.mpr (hs.apply_castSucc_lt_succ k)).ne'
    refine div_ne_zero ?_ hdx
    have h0 : 0 < ε := hp.eps_pos
    have hhalf : ε < 1 / 2 := hp.eps_lt_half
    fin_cases k <;> simp only [psiVals, Fin.val_castSucc, Fin.val_succ, Nat.reduceAdd] <;>
      intro h <;> linarith
  have haff : ∀ k : Fin 11, m k ≠ 0 ∧
      ∀ t ∈ Set.Icc (psiNodes ε a' d e h' k.castSucc) (psiNodes ε a' d e h' k.succ),
        intervalMapReal (psiMap hp) t =
          intervalMapReal (psiMap hp) (psiNodes ε a' d e h' k.castSucc) +
            m k * (t - psiNodes ε a' d e h' k.castSucc) := by
    intro k
    refine ⟨hm_ne k, fun t ht ↦ ?_⟩
    rw [intervalMapReal_psiMap, intervalMapReal_psiMap, psiReal_def]
    exact polygonalInterp_piece_slope hs.strictMono (psiVals ε) k ht
  rw [measurePreserving_intervalMap_iff_slope_sum_eq_one (psiMap hp) hs haff]
  intro y hy
  have hy_ne_eps : y ≠ ε := fun heq ↦ hy.2 ⟨1, by
    dsimp only
    rw [intervalMapReal_psiMap, psiReal_node hp 1]
    exact heq.symm⟩
  have hy_ne_one_sub : y ≠ 1 - ε := fun heq ↦ hy.2 ⟨2, by
    dsimp only
    rw [intervalMapReal_psiMap, psiReal_node hp 2]
    exact heq.symm⟩
  have hsum_expand :
      (∑ k : Fin 11,
        (Set.uIoo (intervalMapReal (psiMap hp) (psiNodes ε a' d e h' k.castSucc))
          (intervalMapReal (psiMap hp) (psiNodes ε a' d e h' k.succ))).indicator
          (fun _ ↦ |m k|⁻¹) y) =
      ∑ k : Fin 11,
        (Set.uIoo (psiVals ε k.castSucc) (psiVals ε k.succ)).indicator
          (fun _ ↦ |(psiVals ε k.succ - psiVals ε k.castSucc) /
            (psiNodes ε a' d e h' k.succ - psiNodes ε a' d e h' k.castSucc)|⁻¹) y := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalMapReal_psiMap, intervalMapReal_psiMap, psiReal_node hp, psiReal_node hp]
  rw [hsum_expand]
  simp_rw [psi_piece_uIoo hp, psi_piece_abs_slope_inv hp]
  rw [sum_fin_eleven]
  dsimp only
  have h12 : 1 - 2 * ε ≠ 0 := by linarith [hp.eps_lt_half]
  rcases lt_or_gt_of_ne hy_ne_eps with hy1 | hy1
  · have hyIoo : y ∈ Set.Ioo 0 ε := ⟨hy.1.1, hy1⟩
    have hnot1 : y ∉ Set.Ioo ε (1 - ε) := fun h ↦ by linarith [h.1]
    have hnot2 : y ∉ Set.Ioo (1 - ε) 1 := fun h ↦ by linarith [h.1, hp.eps_lt_one_sub_eps]
    simp only [Set.indicator_of_mem hyIoo, Set.indicator_of_notMem hnot1,
      Set.indicator_of_notMem hnot2]
    norm_num
  · rcases lt_or_gt_of_ne hy_ne_one_sub with hy2 | hy2
    · have hyIoo : y ∈ Set.Ioo ε (1 - ε) := ⟨hy1, hy2⟩
      have hnot0 : y ∉ Set.Ioo 0 ε := fun h ↦ by linarith [h.2]
      have hnot2 : y ∉ Set.Ioo (1 - ε) 1 := fun h ↦ by linarith [h.1]
      simp only [Set.indicator_of_mem hyIoo, Set.indicator_of_notMem hnot0,
        Set.indicator_of_notMem hnot2, add_zero, zero_add]
      have htot : (a' - ε / 3) / (1 - 2 * ε) + (d - (a' + 2 * ε / 3)) / (1 - 2 * ε) +
          (e - d) / (1 - 2 * ε) + (h' - 2 * ε / 3 - e) / (1 - 2 * ε) +
          (1 - ε / 3 - h') / (1 - 2 * ε) = (1 - 2 * ε) / (1 - 2 * ε) := by ring
      rw [htot, div_self h12]
    · have hyIoo : y ∈ Set.Ioo (1 - ε) 1 := ⟨hy2, hy.1.2⟩
      have hnot0 : y ∉ Set.Ioo 0 ε := fun h ↦ by linarith [h.2, hp.eps_lt_one_sub_eps]
      have hnot1 : y ∉ Set.Ioo ε (1 - ε) := fun h ↦ by linarith [h.2]
      simp only [Set.indicator_of_mem hyIoo, Set.indicator_of_notMem hnot0,
        Set.indicator_of_notMem hnot1]
      norm_num

/-- Bundled `IntervalLMP` for $\Psi[\varepsilon, a', d, e, h']$ (`Lemma l:2`). -/
noncomputable def psiLMP {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') : IntervalLMP :=
  ⟨psiMap hp, measurePreserving_psiMap hp⟩

@[simp]
theorem psiLMP_coe {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    (psiLMP hp : IntervalMap) = psiMap hp := by
  rfl

private lemma psiReal_image_cell_le {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h')
    (k : Fin 11) (i j : Fin 12) (hi : k.castSucc = i) (hj : k.succ = j)
    (hle : psiVals ε i ≤ psiVals ε j) :
    psiReal ε a' d e h' '' Set.Icc (psiNodes ε a' d e h' i) (psiNodes ε a' d e h' j) =
      Set.Icc (psiVals ε i) (psiVals ε j) := by
  subst hi hj
  rw [psiReal_def]
  exact image_polygonalInterp_Icc_eq_Icc_of_le
    (isStrictIntervalSubdivision_psiNodes hp).strictMono k hle

private lemma psiReal_image_cell_ge {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h')
    (k : Fin 11) (i j : Fin 12) (hi : k.castSucc = i) (hj : k.succ = j)
    (hle : psiVals ε j ≤ psiVals ε i) :
    psiReal ε a' d e h' '' Set.Icc (psiNodes ε a' d e h' i) (psiNodes ε a' d e h' j) =
      Set.Icc (psiVals ε j) (psiVals ε i) := by
  subst hi hj
  rw [psiReal_def]
  exact image_polygonalInterp_Icc_eq_Icc_of_ge
    (isStrictIntervalSubdivision_psiNodes hp).strictMono k hle

/-- Covering image of the left end `L_1 = [0, a' + 2ε/3]` under `psiReal` equals `[0, 1]`. -/
theorem psiReal_image_L1 {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    psiReal ε a' d e h' '' Set.Icc 0 (a' + 2 * ε / 3) = Set.Icc (0 : ℝ) 1 := by
  have hle : ∀ i j : Fin 12, i ≤ j → psiNodes ε a' d e h' i ≤ psiNodes ε a' d e h' j :=
    fun _ _ h ↦ (isStrictIntervalSubdivision_psiNodes hp).strictMono.monotone h
  have h0 : 0 ≤ ε := hp.eps_pos.le
  have hmid : ε ≤ 1 - ε := hp.eps_lt_one_sub_eps.le
  have h1 : 1 - ε ≤ 1 := by linarith
  let s := psiNodes ε a' d e h'
  have hdom : Set.Icc 0 (a' + 2 * ε / 3) =
      Set.Icc (s ⟨0, by decide⟩) (s ⟨1, by decide⟩) ∪
      Set.Icc (s ⟨1, by decide⟩) (s ⟨2, by decide⟩) ∪
      Set.Icc (s ⟨2, by decide⟩) (s ⟨3, by decide⟩) ∪
      Set.Icc (s ⟨3, by decide⟩) (s ⟨4, by decide⟩) := by
    dsimp only [s]
    rw [Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide)),
      Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide)),
      Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide))]
    rfl
  rw [hdom, Set.image_union, Set.image_union, Set.image_union]
  dsimp only [s]
  rw [psiReal_image_cell_le hp ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl
        (by dsimp only [psiVals]; exact h0),
    psiReal_image_cell_le hp ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact hmid),
    psiReal_image_cell_le hp ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact h1),
    psiReal_image_cell_ge hp ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact h1)]
  simp only [psiVals]
  rw [Set.Icc_union_Icc_eq_Icc h0 hmid, Set.Icc_union_Icc_eq_Icc (h0.trans hmid) h1,
    Set.union_eq_left.mpr (Set.Icc_subset_Icc_left (h0.trans hmid))]

/-- Covering image of the right end `R_1 = [h' - 2ε/3, 1]` under `psiReal` equals `[0, 1]`. -/
theorem psiReal_image_R1 {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    psiReal ε a' d e h' '' Set.Icc (h' - 2 * ε / 3) 1 = Set.Icc (0 : ℝ) 1 := by
  have hle : ∀ i j : Fin 12, i ≤ j → psiNodes ε a' d e h' i ≤ psiNodes ε a' d e h' j :=
    fun _ _ h ↦ (isStrictIntervalSubdivision_psiNodes hp).strictMono.monotone h
  have h0 : 0 ≤ ε := hp.eps_pos.le
  have hmid : ε ≤ 1 - ε := hp.eps_lt_one_sub_eps.le
  have h1 : 1 - ε ≤ 1 := by linarith
  let s := psiNodes ε a' d e h'
  have hdom : Set.Icc (h' - 2 * ε / 3) 1 =
      Set.Icc (s ⟨7, by decide⟩) (s ⟨8, by decide⟩) ∪
      Set.Icc (s ⟨8, by decide⟩) (s ⟨9, by decide⟩) ∪
      Set.Icc (s ⟨9, by decide⟩) (s ⟨10, by decide⟩) ∪
      Set.Icc (s ⟨10, by decide⟩) (s ⟨11, by decide⟩) := by
    dsimp only [s]
    rw [Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide)),
      Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide)),
      Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide))]
    rfl
  rw [hdom, Set.image_union, Set.image_union, Set.image_union]
  dsimp only [s]
  rw [psiReal_image_cell_ge hp ⟨7, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ rfl rfl
        (by dsimp only [psiVals]; exact h0),
    psiReal_image_cell_le hp ⟨8, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact h0),
    psiReal_image_cell_le hp ⟨9, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact hmid),
    psiReal_image_cell_le hp ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact h1)]
  simp only [psiVals]
  rw [Set.union_self, Set.Icc_union_Icc_eq_Icc h0 hmid,
    Set.Icc_union_Icc_eq_Icc (h0.trans hmid) h1]

/-- Image of the middle region `[a' + 2ε/3, h' - 2ε/3]` under `psiReal` equals `[ε, 1 - ε]`. -/
theorem psiReal_image_mid {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    psiReal ε a' d e h' '' Set.Icc (a' + 2 * ε / 3) (h' - 2 * ε / 3) = Set.Icc ε (1 - ε) := by
  have hle : ∀ i j : Fin 12, i ≤ j → psiNodes ε a' d e h' i ≤ psiNodes ε a' d e h' j :=
    fun _ _ h ↦ (isStrictIntervalSubdivision_psiNodes hp).strictMono.monotone h
  have hmid : ε ≤ 1 - ε := hp.eps_lt_one_sub_eps.le
  let s := psiNodes ε a' d e h'
  have hdom : Set.Icc (a' + 2 * ε / 3) (h' - 2 * ε / 3) =
      Set.Icc (s ⟨4, by decide⟩) (s ⟨5, by decide⟩) ∪
      Set.Icc (s ⟨5, by decide⟩) (s ⟨6, by decide⟩) ∪
      Set.Icc (s ⟨6, by decide⟩) (s ⟨7, by decide⟩) := by
    dsimp only [s]
    rw [Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide)),
      Set.Icc_union_Icc_eq_Icc (hle _ _ (by decide)) (hle _ _ (by decide))]
    rfl
  rw [hdom, Set.image_union, Set.image_union]
  dsimp only [s]
  rw [psiReal_image_cell_ge hp ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ rfl rfl
        (by dsimp only [psiVals]; exact hmid),
    psiReal_image_cell_le hp ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact hmid),
    psiReal_image_cell_ge hp ⟨6, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ rfl rfl
      (by dsimp only [psiVals]; exact hmid)]
  simp only [psiVals]
  rw [Set.union_self, Set.union_self]

/-- `psiReal` maps `[0, 1]` surjectively onto `[0, 1]`. -/
theorem psiReal_image_Icc {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') :
    psiReal ε a' d e h' '' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (fun y ⟨x, _, hy⟩ ↦ hy ▸ psiReal_mem_Icc hp x) ?_
  conv_lhs => rw [← psiReal_image_L1 hp]
  refine Set.image_mono (Set.Icc_subset_Icc_right ?_)
  linarith [hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hp.1]

/-- Every point in `[a' + 2ε/3, h' - 2ε/3]` is mapped by `psiReal` into `[ε, 1 - ε]`. -/
theorem psiReal_mem_Icc_mid {ε a' d e h' : ℝ} (hp : PsiParams ε a' d e h') {x : ℝ}
    (hx : x ∈ Set.Icc (a' + 2 * ε / 3) (h' - 2 * ε / 3)) :
    psiReal ε a' d e h' x ∈ Set.Icc ε (1 - ε) := by
  rw [← psiReal_image_mid hp]
  exact Set.mem_image_of_mem _ hx

/-- Margin-based parameter constructor for `PsiParams` on `ℝ` (`0 < r < 1 / 4`). -/
theorem psiParams_of_margin {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    PsiParams (r / 2) (r / 3) (5 * r / 6) (1 - 5 * r / 6) (1 - r / 3) := by
  rw [psiParams_iff]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Rational margin-based parameter constructor for `PsiParams` (`0 < r < 1 / 4`). -/
theorem psiParams_of_rat_margin {r : ℚ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    PsiParams ((r / 2 : ℚ) : ℝ) ((r / 3 : ℚ) : ℝ) ((5 * r / 6 : ℚ) : ℝ)
      ((1 - 5 * r / 6 : ℚ) : ℝ) ((1 - r / 3 : ℚ) : ℝ) := by
  have hr0' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hr4' : (r : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hr4
    simpa using h
  push_cast
  exact psiParams_of_margin hr0' hr4'

/-- When all 5 parameters `ε, a', d, e, h'` are rational, all 12 nodes of `psiNodes` are rational.
-/
theorem psiNodes_rat_mem_rat (ε a' d e h' : ℚ) (j : Fin 12) :
    ∃ q : ℚ, psiNodes (ε : ℝ) a' d e h' j = (q : ℝ) := by
  fin_cases j <;> dsimp only [psiNodes]
  · exact ⟨0, by push_cast; rfl⟩
  · exact ⟨ε / 3, by push_cast; rfl⟩
  · exact ⟨a', by push_cast; rfl⟩
  · exact ⟨a' + ε / 3, by push_cast; rfl⟩
  · exact ⟨a' + 2 * ε / 3, by push_cast; rfl⟩
  · exact ⟨d, by push_cast; rfl⟩
  · exact ⟨e, by push_cast; rfl⟩
  · exact ⟨h' - 2 * ε / 3, by push_cast; rfl⟩
  · exact ⟨h' - ε / 3, by push_cast; rfl⟩
  · exact ⟨h', by push_cast; rfl⟩
  · exact ⟨1 - ε / 3, by push_cast; rfl⟩
  · exact ⟨1, by push_cast; rfl⟩

/-- `posAffineMap 0 1 p q` maps every rational `r : ℚ` into `qPiSet` whenever `p, q ∈ qPiSet`. -/
theorem posAffineMap_rat_mem_qPiSet {p q : ℝ} (hp : p ∈ qPiSet) (hq : q ∈ qPiSet) (r : ℚ) :
    posAffineMap 0 1 p q (r : ℝ) ∈ qPiSet := by
  obtain ⟨s, hs⟩ := sub_mem_rat_of_mem_qPiSet hq hp
  have heq : posAffineMap 0 1 p q (r : ℝ) = p + ((s * r : ℚ) : ℝ) := by
    rw [posAffineMap_def, sub_zero, div_one, sub_zero, hs]
    push_cast
    ring
  rw [heq]
  exact add_rat_mem_qPiSet hp (s * r)

/-- For rational parameters `(ε, a', d, e, h' : ℚ)` and `q_i, q_{i+1} ∈ qPiSet`, all 12 mapped
nodes `posAffineMap 0 1 q_i q_{i+1} (psiNodes ... j)` (in particular all 10 interior breakpoints
`{a, a', b', c', d, e, f', g', h', h}`) lie in `qPiSet` (`Eq. e:23`). -/
theorem posAffineMap_psiNodes_mem_qPiSet {p q : ℝ} (hp : p ∈ qPiSet) (hq : q ∈ qPiSet)
    (ε a' d e h' : ℚ) (j : Fin 12) :
    posAffineMap 0 1 p q (psiNodes (ε : ℝ) a' d e h' j) ∈ qPiSet := by
  obtain ⟨r, hr⟩ := psiNodes_rat_mem_rat ε a' d e h' j
  rw [hr]
  exact posAffineMap_rat_mem_qPiSet hp hq r

/-- Rational-parameter builder for `PsiParams` within an arbitrary margin `0 < μ`: produces
`r, ε, a', d, e, h' : ℚ` with `0 < r < μ`, `r < 1 / 4`, `PsiParams (ε : ℝ) a' d e h'`,
`d < μ`, `1 - μ < e`, and every node of `psiNodes` rational (`Eq. e:23`, `Eq. a:3`). -/
theorem exists_rat_psiParams_within {μ : ℝ} (hμ : 0 < μ) :
    ∃ (r ε a' d e h' : ℚ),
      0 < r ∧ (r : ℝ) < μ ∧ r < 1 / 4 ∧
      ε = r / 2 ∧ a' = r / 3 ∧ d = 5 * r / 6 ∧ e = 1 - 5 * r / 6 ∧ h' = 1 - r / 3 ∧
      PsiParams (ε : ℝ) a' d e h' ∧ (d : ℝ) < μ ∧ 1 - μ < (e : ℝ) ∧
      ∀ j : Fin 12, ∃ q : ℚ, psiNodes (ε : ℝ) a' d e h' j = (q : ℝ) := by
  have hm : 0 < min μ (1 / 4 : ℝ) := lt_min hμ (by norm_num)
  obtain ⟨r, hr0, hrm⟩ := exists_rat_btwn hm
  have hr0q : 0 < r := by exact_mod_cast hr0
  have hr4q : r < 1 / 4 := (Rat.cast_lt (K := ℝ)).mp
    (by simpa using hrm.trans_le (min_le_right _ _))
  have hrμ : (r : ℝ) < μ := hrm.trans_le (min_le_left _ _)
  refine ⟨r, r / 2, r / 3, 5 * r / 6, 1 - 5 * r / 6, 1 - r / 3,
    hr0q, hrμ, hr4q, rfl, rfl, rfl, rfl, rfl,
    psiParams_of_rat_margin hr0q hr4q, ?_, ?_, psiNodes_rat_mem_rat _ _ _ _ _⟩
  · push_cast; linarith
  · push_cast; linarith

end PsiFivePartMaps

end Papers.arxiv_2104_03999
