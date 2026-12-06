module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.Combinatorics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Pattern Geometry (`d = 1`)

This module supplies the pure-math 1D pattern offset representation and scaled-copy
characterization used by `GeneralPattern1DProg.lean` and `GeneralPattern1D.lean` to prove the
`d = 1` case of Theorem 3.2 (`main.tex:99–101, 294–296`).

## Main definitions

* `Pattern1D`, `scaledCopy1D`: integer offset representation `0 = offs[0] < … < offs[s-1] = span`
  for any full-dimensional 1D rational pattern `Q`.

## Main results

* `exists_pattern1D`, `scaledCopy1D_injective`, `mem_scaledCopiesIn_1d_iff`.
-/

public section

namespace Papers.arxiv_2112_14980

/-! ### Pure-Math 1D Pattern Representation and Uniqueness -/

/-- Cast `(a - b).toNat` to `ℝ` as `(a : ℝ) - (b : ℝ)` when `b ≤ a`. -/
theorem toNat_sub_cast_real {a b : ℤ} (h : b ≤ a) :
    (((a - b).toNat : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
  have h1 : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
  have h2 : (((a - b).toNat : ℤ) : ℝ) = ((a - b : ℤ) : ℝ) := congrArg Int.cast h1
  push_cast at h2 ⊢
  exact h2

/-- Canonical integer offset representation of a full-dimensional 1D rational pattern `Q`:
`s = Q.card ≥ 2`, strictly increasing offsets `0 = offs[0] < … < offs[s - 1] = span`. -/
structure Pattern1D (Q : Finset (Fin 1 → ℚ)) where
  /-- Common positive denominator clearing all rational pattern coordinates. -/
  denomQ : ℕ
  denomQ_pos : 0 < denomQ
  /-- Strictly increasing sorted integer coordinates of `denomQ • Q`. -/
  xs : List ℤ
  xs_pairwise : xs.Pairwise (· < ·)
  xs_len_eq : xs.length = Q.card
  xs_len_ge : 2 ≤ xs.length
  xs_spec :
    (xs.map (fun a ↦ embedInt (fun _ : Fin 1 ↦ a))).toFinset =
      (embedRatSet Q).image (fun q ↦ (denomQ : ℝ) • q)

/-- Integer offsets `offs[m] = (xs[m] - xs[0]).toNat` for `0 ≤ m < xs.length`. -/
@[expose] def Pattern1D.offs {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q) : List ℕ :=
  match F.xs with
  | [] => []
  | x0 :: rest => (x0 :: rest).map (fun a ↦ (a - x0).toNat)

/-- Span `(xs[s - 1] - xs[0]).toNat > 0`. -/
@[expose] def Pattern1D.span {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q) : ℕ :=
  (F.xs[F.xs.length - 1]'(by have := F.xs_len_ge; omega) -
    F.xs[0]'(by have := F.xs_len_ge; omega)).toNat

theorem Pattern1D.offs_length {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q) :
    F.offs.length = F.xs.length := by
  unfold Pattern1D.offs
  cases h : F.xs with
  | nil => simp
  | cons x0 rest => simp

theorem Pattern1D.offs_getElem {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {m : ℕ} (hm : m < F.offs.length) :
    F.offs[m] =
      (F.xs[m]'(F.offs_length ▸ hm) - F.xs[0]'(by have := F.xs_len_ge; omega)).toNat := by
  have hne : F.xs ≠ [] := by
    intro h0; have := F.xs_len_ge; rw [h0] at this; simp at this
  obtain ⟨x0, rest, h⟩ := List.exists_cons_of_ne_nil hne
  simp only [Pattern1D.offs, h, List.getElem_map, List.getElem_cons_zero]

theorem Pattern1D.offs_zero {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q) :
    F.offs[0]'(by rw [F.offs_length]; have := F.xs_len_ge; omega) = 0 := by
  rw [F.offs_getElem]; simp

theorem Pattern1D.offs_last {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q) :
    F.offs[F.xs.length - 1]'(by rw [F.offs_length]; have := F.xs_len_ge; omega) = F.span := by
  rw [F.offs_getElem]; rfl

theorem Pattern1D.offs_strictMono {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {a b : ℕ} (hab : a < b) (hb : b < F.offs.length) :
    F.offs[a] < F.offs[b] := by
  have hb' : b < F.xs.length := F.offs_length ▸ hb
  have ha' : a < F.xs.length := lt_trans hab hb'
  have hlt : F.xs[a] < F.xs[b] := List.pairwise_iff_getElem.mp F.xs_pairwise a b ha' hb' hab
  have hge0 : F.xs[0]'(by have := F.xs_len_ge; omega) ≤ F.xs[a] := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp F.xs_pairwise 0 a
        (by have := F.xs_len_ge; omega) ha' ha0)
  rw [F.offs_getElem, F.offs_getElem]
  omega

theorem Pattern1D.offs_le_span {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {m : ℕ} (hm : m < F.offs.length) :
    F.offs[m] ≤ F.span := by
  have hm' : m < F.xs.length := F.offs_length ▸ hm
  rcases eq_or_lt_of_le (show m ≤ F.xs.length - 1 by omega) with rfl | hlt
  · exact le_of_eq F.offs_last
  · rw [← F.offs_last]
    exact le_of_lt (F.offs_strictMono hlt (by rw [F.offs_length]; have := F.xs_len_ge; omega))

theorem Pattern1D.span_pos {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q) : 0 < F.span := by
  rw [← F.offs_last, ← F.offs_zero]
  exact F.offs_strictMono (by have := F.xs_len_ge; omega)
    (by rw [F.offs_length]; have := F.xs_len_ge; omega)

/-- Extract a `Pattern1D` from any full-dimensional finite rational pattern `Q ⊂ ℝ¹`. -/
theorem exists_pattern1D {Q : Finset (Fin 1 → ℚ)}
    (hQ : IsFullDimensional (embedRatSet Q)) : Nonempty (Pattern1D Q) := by
  classical
  obtain ⟨F⟩ := exists_patternFrame hQ
  let coordSet : Finset ℤ := F.pointsZ.image (fun q ↦ q 0)
  let xs : List ℤ := coordSet.sort (· ≤ ·)
  have hnd_xs : xs.Nodup := coordSet.sort_nodup (· ≤ ·)
  have hsorted : xs.Pairwise (· ≤ ·) := coordSet.pairwise_sort (· ≤ ·)
  have hpw_lt : xs.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro i j hi hj hij
    have hle := hsorted i j hi hj hij
    have hne : xs[i] ≠ xs[j] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hnd_xs).mp h
      omega
    exact lt_of_le_of_ne hle hne
  have hcoord_inj : Function.Injective (fun q : Fin 1 → ℤ ↦ q 0) := fun a b h ↦ by
    funext i; fin_cases i; exact h
  have hcard_ptsZ : F.pointsZ.card = Q.card := by
    have h1 := congrArg Finset.card F.pointsZ_spec
    rw [card_embedIntSet, Finset.card_image_of_injective _ (fun a b h ↦ by
      have hD : (F.denomQ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr F.denomQ_pos.ne'
      exact smul_right_injective (EuclideanSpace ℝ (Fin 1)) hD h), card_embedRatSet] at h1
    exact h1
  have hlen_eq : xs.length = Q.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ hcoord_inj, hcard_ptsZ]
  have hne_0v : F.qVert 0 0 ≠ F.q₀ 0 := by
    intro h
    have hmv := congrFun (F.mat_mulVec_basis 0) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h, sub_self, mul_zero,
      ↓reduceIte] at hmv
    have := F.scaleDenom_pos
    omega
  have hcard_ge : 2 ≤ coordSet.card := by
    have h1 : F.q₀ 0 ∈ coordSet := Finset.mem_image_of_mem _ F.q₀_mem
    have h2 : F.qVert 0 0 ∈ coordSet := Finset.mem_image_of_mem _ (F.qVert_mem 0)
    have hsub : ({F.q₀ 0, F.qVert 0 0} : Finset ℤ) ⊆ coordSet := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({F.q₀ 0, F.qVert 0 0} : Finset ℤ).card = 2 :=
      Finset.card_pair (Ne.symm hne_0v)
    exact hc2 ▸ Finset.card_le_card hsub
  have hlen_ge : 2 ≤ xs.length := by rw [Finset.length_sort]; exact hcard_ge
  have hspec : (xs.map (fun a ↦ embedInt (fun _ : Fin 1 ↦ a))).toFinset =
      (embedRatSet Q).image (fun q ↦ (F.denomQ : ℝ) • q) := by
    rw [← F.pointsZ_spec]
    ext v
    dsimp only [xs, coordSet]
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_image,
      mem_embedIntSet_iff]
    constructor
    · rintro ⟨a, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      ext i; fin_cases i; simp
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q 0, ⟨q, hq, rfl⟩, ?_⟩
      ext i; fin_cases i; simp
  exact ⟨⟨F.denomQ, F.denomQ_pos, xs, hpw_lt, hlen_eq, hlen_ge, hspec⟩⟩

/-- Scaled copy of `Q` in `ℝ¹` determined by endpoints `x0 < x1` in integer coordinates. -/
@[expose] noncomputable def scaledCopy1D {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    (x0 x1 : ℤ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  let c : ℝ := ((x1 - x0 : ℤ) : ℝ) / (F.span : ℝ)
  let xStart : ℤ := F.xs[0]'(by have := F.xs_len_ge; omega)
  let t : EuclideanSpace ℝ (Fin 1) :=
    embedInt (fun _ : Fin 1 ↦ x0) - c • embedInt (fun _ : Fin 1 ↦ xStart)
  ((F.xs.map (fun a ↦ embedInt (fun _ : Fin 1 ↦ a))).toFinset).image (fun q ↦ c • q + t)

theorem scaledCopy1D_mem_iff {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {x0 x1 : ℤ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ scaledCopy1D F x0 x1 ↔
      ∃ m, ∃ hm : m < F.offs.length,
        v 0 = (x0 : ℝ) + ((x1 - x0 : ℤ) : ℝ) / (F.span : ℝ) * (F.offs[m] : ℝ) := by
  classical
  have hxs0 : 0 < F.xs.length := by have := F.xs_len_ge; omega
  simp only [scaledCopy1D, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
    have hm_off : m < F.offs.length := F.offs_length.symm ▸ hm
    refine ⟨m, hm_off, ?_⟩
    have hge : F.xs[0] ≤ F.xs[m] := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp F.xs_pairwise 0 m hxs0 hm hm0)
    rw [F.offs_getElem hm_off, toNat_sub_cast_real hge]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, embedInt_apply]
    ring
  · rintro ⟨m, hm, hv⟩
    have hm' : m < F.xs.length := F.offs_length ▸ hm
    refine ⟨embedInt (fun _ ↦ F.xs[m]), ⟨F.xs[m], List.getElem_mem hm', rfl⟩, ?_⟩
    have hge : F.xs[0] ≤ F.xs[m] := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp F.xs_pairwise 0 m hxs0 hm' hm0)
    ext i
    fin_cases i
    change (((((x1 - x0 : ℤ) : ℝ) / (F.span : ℝ)) • embedInt (fun _ ↦ F.xs[m]) +
      (embedInt (fun _ ↦ x0) -
        (((x1 - x0 : ℤ) : ℝ) / (F.span : ℝ)) • embedInt (fun _ ↦ F.xs[0]))) :
      EuclideanSpace ℝ (Fin 1)) 0 = v 0
    rw [hv, F.offs_getElem hm, toNat_sub_cast_real hge]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, embedInt_apply]
    ring

theorem scaledCopy1D_injective {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {x0 x1 y0 y1 : ℤ} (hx : x0 < x1) (hy : y0 < y1)
    (heq : scaledCopy1D F x0 x1 = scaledCopy1D F y0 y1) :
    x0 = y0 ∧ x1 = y1 := by
  have hsp : (0 : ℝ) < (F.span : ℝ) := Nat.cast_pos.mpr F.span_pos
  have hmin : ∀ (a b : ℤ), a < b → ∀ v ∈ scaledCopy1D F a b, (a : ℝ) ≤ v 0 ∧ v 0 ≤ (b : ℝ) := by
    intro a b hab v hv
    obtain ⟨m, hm, hv0⟩ := (scaledCopy1D_mem_iff F).mp hv
    have hba : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b - a)
    have hm_le : (F.offs[m] : ℝ) ≤ (F.span : ℝ) := by exact_mod_cast F.offs_le_span hm
    have hm_nn : (0 : ℝ) ≤ (F.offs[m] : ℝ) := Nat.cast_nonneg _
    have hrat_nn : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) / (F.span : ℝ) := div_nonneg hba.le hsp.le
    have h1 : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) / (F.span : ℝ) * (F.offs[m] : ℝ) :=
      mul_nonneg hrat_nn hm_nn
    have h2 : ((b - a : ℤ) : ℝ) / (F.span : ℝ) * (F.offs[m] : ℝ) ≤ ((b - a : ℤ) : ℝ) := by
      calc ((b - a : ℤ) : ℝ) / (F.span : ℝ) * (F.offs[m] : ℝ)
          ≤ ((b - a : ℤ) : ℝ) / (F.span : ℝ) * (F.span : ℝ) :=
            mul_le_mul_of_nonneg_left hm_le hrat_nn
        _ = ((b - a : ℤ) : ℝ) := div_mul_cancel₀ _ hsp.ne'
    rw [Int.cast_sub] at h1 h2 hv0
    exact ⟨by linarith, by linarith⟩
  have hmem0 : ∀ (a b : ℤ), embedInt (fun _ : Fin 1 ↦ a) ∈ scaledCopy1D F a b := fun a b ↦ by
    rw [scaledCopy1D_mem_iff]
    exact ⟨0, by rw [F.offs_length]; have := F.xs_len_ge; omega, by
      simp [F.offs_zero]⟩
  have hmem1 : ∀ (a b : ℤ), embedInt (fun _ : Fin 1 ↦ b) ∈ scaledCopy1D F a b := fun a b ↦ by
    rw [scaledCopy1D_mem_iff]
    refine ⟨F.xs.length - 1, by rw [F.offs_length]; have := F.xs_len_ge; omega, ?_⟩
    rw [F.offs_last, div_mul_cancel₀ _ hsp.ne']
    simp only [embedInt_apply, Int.cast_sub]
    ring
  have hx0_in : embedInt (fun _ : Fin 1 ↦ x0) ∈ scaledCopy1D F y0 y1 := heq ▸ hmem0 x0 x1
  have hy0_in : embedInt (fun _ : Fin 1 ↦ y0) ∈ scaledCopy1D F x0 x1 := heq.symm ▸ hmem0 y0 y1
  have hx1_in : embedInt (fun _ : Fin 1 ↦ x1) ∈ scaledCopy1D F y0 y1 := heq ▸ hmem1 x0 x1
  have hy1_in : embedInt (fun _ : Fin 1 ↦ y1) ∈ scaledCopy1D F x0 x1 := heq.symm ▸ hmem1 y0 y1
  have h1 := (hmin y0 y1 hy _ hx0_in).1
  have h2 := (hmin x0 x1 hx _ hy0_in).1
  have h3 := (hmin y0 y1 hy _ hx1_in).2
  have h4 := (hmin x0 x1 hx _ hy1_in).2
  simp only [embedInt_apply] at h1 h2 h3 h4
  exact ⟨@Int.cast_injective ℝ _ _ _ _ (le_antisymm h2 h1),
    @Int.cast_injective ℝ _ _ _ _ (le_antisymm h3 h4)⟩

/-- Exact characterization of `S ∈ scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset)`
for a 1D pattern `F : Pattern1D Q` and strictly ascending sorted permutation `ord` of `P`. -/
theorem mem_scaledCopiesIn_1d_iff {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {P : List (Fin 1 → ℤ)} {ord : ℕ → ℕ}
    (hord_lt : ∀ i < P.length, ord i < P.length)
    (hord_surj : ∀ p < P.length, ∃ i < P.length, ord i = p)
    (hord_mono : ∀ i j (hij : i < j) (hj : j < P.length),
      (P[ord i]'(hord_lt i (lt_trans hij hj))) 0 < (P[ord j]'(hord_lt j hj)) 0)
    (S : Finset (EuclideanSpace ℝ (Fin 1))) :
    S ∈ scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) ↔
      ∃ i, ∃ hi : i < P.length, ∃ j, ∃ hj : j < P.length, i < j ∧
        S = scaledCopy1D F ((P[ord i]'(hord_lt i hi)) 0) ((P[ord j]'(hord_lt j hj)) 0) ∧
        ∀ m (hm : m < F.offs.length), ∃ p, ∃ hp : p < P.length,
          F.span * ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat =
            F.offs[m] * ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
  classical
  have hD : (0 : ℝ) < (F.denomQ : ℝ) := Nat.cast_pos.mpr F.denomQ_pos
  have hsp : (0 : ℝ) < (F.span : ℝ) := Nat.cast_pos.mpr F.span_pos
  have hxs0 : 0 < F.xs.length := by have := F.xs_len_ge; omega
  have hxsL : F.xs.length - 1 < F.xs.length := by have := F.xs_len_ge; omega
  rw [mem_scaledCopiesIn_iff]
  constructor
  · rintro ⟨hsub, c, t, hc, rfl⟩
    let c' : ℝ := c / (F.denomQ : ℝ)
    have hc' : 0 < c' := div_pos hc hD
    have hS_eq : (embedRatSet Q).image (fun q ↦ c • q + t) =
        ((F.xs.map (fun a ↦ embedInt (fun _ : Fin 1 ↦ a))).toFinset).image
          (fun q ↦ c' • q + t) := by
      rw [F.xs_spec, Finset.image_image]
      apply Finset.image_congr
      intro q _
      change c • q + t = (c / (F.denomQ : ℝ)) • ((F.denomQ : ℝ) • q) + t
      rw [smul_smul, div_mul_cancel₀ _ hD.ne']
    have hmemP : ∀ m (hm : m < F.xs.length),
        ∃ p, ∃ hp : p < P.length,
          ((P[ord p]'(hord_lt p hp)) 0 : ℝ) = c' * (F.xs[m] : ℝ) + t 0 := by
      intro m hm
      have hv_in : c' • embedInt (fun _ : Fin 1 ↦ F.xs[m]) + t ∈ embedIntSet P.toFinset := by
        apply hsub
        rw [hS_eq]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨F.xs[m], List.getElem_mem hm, rfl⟩))
      rcases Finset.mem_image.mp hv_in with ⟨q, hq, hv_eq⟩
      rw [List.mem_toFinset] at hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨p, hp, hordp⟩ := hord_surj idx hidx
      refine ⟨p, hp, ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hv_eq
      simp only [embedInt_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      have hget : P[ord p]'(hord_lt p hp) = P[idx]'hidx := by congr 1
      rw [hget]; exact h0
    obtain ⟨i, hi, hi_eq⟩ := hmemP 0 hxs0
    obtain ⟨j, hj, hj_eq⟩ := hmemP (F.xs.length - 1) hxsL
    have hlt_xs : F.xs[0] < F.xs[F.xs.length - 1] :=
      List.pairwise_iff_getElem.mp F.xs_pairwise 0 (F.xs.length - 1) hxs0 hxsL
        (by have := F.xs_len_ge; omega)
    have hx_lt : ((P[ord i]'(hord_lt i hi)) 0 : ℝ) < ((P[ord j]'(hord_lt j hj)) 0 : ℝ) := by
      rw [hi_eq, hj_eq]
      have hlt_r : (F.xs[0] : ℝ) < (F.xs[F.xs.length - 1] : ℝ) := by exact_mod_cast hlt_xs
      nlinarith
    have hij : i < j := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hji
      · exact lt_irrefl _ hx_lt
      · have : ((P[ord j]'(hord_lt j hj)) 0 : ℝ) < ((P[ord i]'(hord_lt i hi)) 0 : ℝ) := by
          exact_mod_cast hord_mono j i hji hi
        linarith
    have hsp_r : (F.span : ℝ) = (F.xs[F.xs.length - 1] : ℝ) - (F.xs[0] : ℝ) := by
      unfold Pattern1D.span
      exact toNat_sub_cast_real (le_of_lt hlt_xs)
    have hc'_eq : c' = (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0 : ℤ) : ℝ) /
        (F.span : ℝ) := by
      rw [eq_div_iff hsp.ne', hsp_r]; push_cast; linarith
    have ht_eq : t = embedInt (fun _ : Fin 1 ↦ (P[ord i]'(hord_lt i hi)) 0) -
        c' • embedInt (fun _ : Fin 1 ↦ F.xs[0]) := by
      ext k; fin_cases k
      change t 0 = (embedInt (fun _ : Fin 1 ↦ (P[ord i]'(hord_lt i hi)) 0) -
        c' • embedInt (fun _ : Fin 1 ↦ F.xs[0])) 0
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, embedInt_apply]
      linarith
    refine ⟨i, hi, j, hj, hij, ?_, ?_⟩
    · rw [hS_eq]; unfold scaledCopy1D; dsimp only; rw [← hc'_eq, ← ht_eq]
    · intro m hm
      have hm' : m < F.xs.length := F.offs_length ▸ hm
      obtain ⟨p, hp, hp_eq⟩ := hmemP m hm'
      refine ⟨p, hp, ?_⟩
      have hge_m : F.xs[0] ≤ F.xs[m] := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp F.xs_pairwise 0 m hxs0 hm' hm0)
      have hoff_r : (F.offs[m] : ℝ) = (F.xs[m] : ℝ) - (F.xs[0] : ℝ) := by
        rw [F.offs_getElem hm]; exact toNat_sub_cast_real hge_m
      have hp_ge : (P[ord i]'(hord_lt i hi)) 0 ≤ (P[ord p]'(hord_lt p hp)) 0 := by
        have hge_r : ((P[ord i]'(hord_lt i hi)) 0 : ℝ) ≤ ((P[ord p]'(hord_lt p hp)) 0 : ℝ) := by
          rw [hi_eq, hp_eq]
          nlinarith [show (F.xs[0] : ℝ) ≤ (F.xs[m] : ℝ) by exact_mod_cast hge_m]
        exact_mod_cast hge_r
      have hj_gt : (P[ord i]'(hord_lt i hi)) 0 < (P[ord j]'(hord_lt j hj)) 0 :=
        hord_mono i j hij hj
      have hmul_r :
          ((F.span * ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat : ℕ) : ℝ) =
          ((F.offs[m] * ((P[ord j]'(hord_lt j hj)) 0 -
            (P[ord i]'(hord_lt i hi)) 0).toNat : ℕ) : ℝ) := by
        push_cast
        rw [toNat_sub_cast_real hp_ge, toNat_sub_cast_real (le_of_lt hj_gt),
          hp_eq, hi_eq, hj_eq, hoff_r, hsp_r]
        ring
      exact_mod_cast hmul_r
  · rintro ⟨i, hi, j, hj, hij, rfl, hall⟩
    have hj_gt : (P[ord i]'(hord_lt i hi)) 0 < (P[ord j]'(hord_lt j hj)) 0 := hord_mono i j hij hj
    have hdiff_pos : (0 : ℝ) <
        (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0 : ℤ) : ℝ) := by
      exact_mod_cast (by omega :
        (0 : ℤ) < (P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0)
    let c' : ℝ :=
      (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0 : ℤ) : ℝ) / (F.span : ℝ)
    let t : EuclideanSpace ℝ (Fin 1) :=
      embedInt (fun _ : Fin 1 ↦ (P[ord i]'(hord_lt i hi)) 0) -
        c' • embedInt (fun _ : Fin 1 ↦ F.xs[0])
    refine ⟨?_, (F.denomQ : ℝ) * c', t, mul_pos hD (div_pos hdiff_pos hsp), ?_⟩
    · intro v hv
      obtain ⟨m, hm, hv0⟩ := (scaledCopy1D_mem_iff F).mp hv
      obtain ⟨p, hp, hmul⟩ := hall m hm
      by_cases hm0 : m = 0
      · subst hm0
        refine Finset.mem_image.mpr ⟨P[ord i]'(hord_lt i hi),
          List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        ext k; fin_cases k
        change (embedInt (P[ord i]'(hord_lt i hi))) 0 = v 0
        rw [hv0]; simp [F.offs_zero]
      · have hp_ge : (P[ord i]'(hord_lt i hi)) 0 ≤ (P[ord p]'(hord_lt p hp)) 0 := by
          by_contra hlt
          have h0 : ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat = 0 :=
            Int.toNat_of_nonpos (by omega)
          rw [h0, mul_zero] at hmul
          have hj_tn_pos : 0 <
              ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by omega
          have hoff_pos : 0 < F.offs[m] := by
            rw [← F.offs_zero]; exact F.offs_strictMono (Nat.pos_of_ne_zero hm0) hm
          have : 0 < F.offs[m] *
              ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat :=
            Nat.mul_pos hoff_pos hj_tn_pos
          omega
        have hmul_r : (F.span : ℝ) *
            (((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat : ℝ) =
            (F.offs[m] : ℝ) *
            (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat : ℝ) := by
          exact_mod_cast hmul
        rw [toNat_sub_cast_real hp_ge, toNat_sub_cast_real (le_of_lt hj_gt)] at hmul_r
        have hdiv : (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0 : ℤ) : ℝ) /
            (F.span : ℝ) * (F.offs[m] : ℝ) =
            ((P[ord p]'(hord_lt p hp)) 0 : ℝ) - ((P[ord i]'(hord_lt i hi)) 0 : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hsp.ne']; push_cast; linarith
        refine Finset.mem_image.mpr ⟨P[ord p]'(hord_lt p hp),
          List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        ext k; fin_cases k
        change (embedInt (P[ord p]'(hord_lt p hp))) 0 = v 0
        rw [hv0]; simp only [embedInt_apply]; linarith
    · unfold scaledCopy1D; dsimp only
      rw [F.xs_spec, Finset.image_image]
      apply Finset.image_congr
      intro q _
      change c' • ((F.denomQ : ℝ) • q) + t = ((F.denomQ : ℝ) * c') • q + t
      rw [smul_smul, mul_comm]


end Papers.arxiv_2112_14980
