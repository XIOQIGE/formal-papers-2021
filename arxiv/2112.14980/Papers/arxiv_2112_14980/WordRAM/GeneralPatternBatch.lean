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

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternStageSetup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Batch-Step Semantic Specification

This module certifies the exact functional correctness, state-invariant preservation, decoded-copy
equality, and `O_Q(n)` cost bound for `patBatchProg` (`needSetup = 0`): running `genHeavyPairsProg`,
the four batched `d`-key lookups (`p₁`, `p₀`, simplex vertices `p_2, …, p_d`, and extra points
`q_0, …, q_{e - 1}`), and `emitPatBatchProg`, and proving that the decoded emitted tuples equal
`batchPairs.flatMap (fun uw ↦ decodedPairCopy S P ord stage uw.1 uw.2)`.

## Main results

* `patBatchProg_spec`: full correctness, decoded-copy equality, and `O_Q(n)` cost certificate for
  `patBatchProg`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Algebraic Tuple-Decoding Bridge (`decodePointTuple = scaledCopyOfFrame`) -/

private theorem embedInt_of_offsetZ {d : ℕ} {Q : Finset (Fin d → ℚ)} (F : PatternFrame d Q)
    {p₀ p q : Fin d → ℤ} {δ : ℤ}
    (hZ : ∀ j : Fin d, (F.scaleDenom : ℤ) * (F.transform p j - F.transform p₀ j) =
      δ * F.offsetZ q j) :
    embedInt p = ((δ : ℝ) / (F.scaleDenom : ℝ)) • (embedInt q - embedInt F.q₀) + embedInt p₀ := by
  have hΔ_pos : (0 : ℝ) < (F.scaleDenom : ℝ) := Nat.cast_pos.mpr F.scaleDenom_pos
  have hA_detR : (F.mat.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have hmap : (F.mat.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) F.mat.det := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) F.mat).symm
    rw [hmap]; exact Int.cast_ne_zero.mpr F.mat_det_ne_zero
  have hA_unitR : IsUnit (F.mat.map (Int.castRingHom ℝ)) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hA_detR)
  have hlin : ∀ v : Fin d → ℤ,
      (F.mat.map (Int.castRingHom ℝ)).mulVec (fun i ↦ (v i : ℝ)) =
        fun j ↦ ((F.mat.mulVec v j : ℤ) : ℝ) := fun v ↦ by
    funext j; simp [Matrix.mulVec, dotProduct]
  have hR : (F.mat.map (Int.castRingHom ℝ)).mulVec (fun i ↦ (p i : ℝ) - (p₀ i : ℝ)) =
      (F.mat.map (Int.castRingHom ℝ)).mulVec
        (fun i ↦ ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ))) := by
    have h1 : (fun i ↦ (p i : ℝ) - (p₀ i : ℝ)) = fun i ↦ ((p i - p₀ i : ℤ) : ℝ) := by
      funext i; simp
    have h2 : (fun i ↦ ((δ : ℝ) / (F.scaleDenom : ℝ)) * ((q i : ℝ) - (F.q₀ i : ℝ))) =
        ((δ : ℝ) / (F.scaleDenom : ℝ)) • (fun i ↦ ((q i - F.q₀ i : ℤ) : ℝ)) := by
      funext i; simp
    rw [h1, h2, Matrix.mulVec_smul, hlin, hlin]
    funext j
    have hj : ((F.scaleDenom : ℤ) : ℝ) * (((F.transform p j - F.transform p₀ j : ℤ) : ℝ)) =
        (δ : ℝ) * (F.offsetZ q j : ℝ) := by exact_mod_cast hZ j
    have hdiff : F.mat.mulVec (fun i ↦ p i - p₀ i) j = F.transform p j - F.transform p₀ j := by
      simp only [PatternFrame.transform_apply, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib]
    rw [hdiff]
    simp only [Pi.smul_apply, smul_eq_mul]
    change ((F.transform p j - F.transform p₀ j : ℤ) : ℝ) =
      ((δ : ℝ) / (F.scaleDenom : ℝ)) * (F.offsetZ q j : ℝ)
    rw [div_mul_eq_mul_div, eq_div_iff hΔ_pos.ne']
    simpa [mul_comm] using hj
  have hinj := Matrix.mulVec_injective_of_isUnit hA_unitR hR
  ext i
  have hi := congrFun hinj i
  simp only [embedInt_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
  linarith

private theorem scaledCopyOfFrame_eq_image_pointsZ {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (p₀ : Fin d → ℤ) (δ : ℤ) :
    scaledCopyOfFrame S p₀ δ =
      (embedIntSet S.frame.pointsZ).image (fun q ↦
        ((δ : ℝ) / (S.frame.scaleDenom : ℝ)) • (q - embedInt S.frame.q₀) + embedInt p₀) := by
  have hD_pos : (0 : ℝ) < (S.frame.denomQ : ℝ) := Nat.cast_pos.mpr S.frame.denomQ_pos
  have hΔ_pos : (0 : ℝ) < (S.frame.scaleDenom : ℝ) := Nat.cast_pos.mpr S.frame.scaleDenom_pos
  rw [scaledCopyOfFrame_eq]
  rw [S.frame.pointsZ_spec, Finset.image_image]
  refine Finset.image_congr (fun q _ ↦ ?_)
  simp only [Function.comp_def]
  ext i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hD_pos.ne', hΔ_pos.ne']
  ring

private theorem decodePointTuple_eq_scaledCopyOfFrame {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ))
    (idxFn : Fin (patCardOf d S.extras.length) → ℕ)
    (hlt : ∀ m, idxFn m < P.length)
    {p₀ : ℕ} (hp₀ : p₀ < P.length) (δ : ℤ)
    (h0 : idxFn ⟨0, by simp only [patCardOf_val]; omega⟩ = p₀)
    (hverts : ∀ v : Fin d, ∀ j : Fin d,
      S.frame.transform (P[idxFn ⟨v.val + 1, by simp only [patCardOf_val]; omega⟩]'(hlt _)) j =
        if j = v then S.frame.transform (P[p₀]'hp₀) j + δ else S.frame.transform (P[p₀]'hp₀) j)
    (hextras : ∀ l : Fin S.extras.length, ∀ j : Fin d,
      (S.frame.scaleDenom : ℤ) *
        (S.frame.transform
          (P[idxFn ⟨d + 1 + l.val, by simp only [patCardOf_val]; omega⟩]'(hlt _)) j -
          S.frame.transform (P[p₀]'hp₀) j) =
        δ * S.frame.offsetZ (S.extras[l.val]'l.isLt).1 j) :
    decodePointTuple P (List.ofFn idxFn) = scaledCopyOfFrame S (P[p₀]'hp₀) δ := by
  have hget : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length), a = b → P[a]'ha = P[b]'hb :=
    fun _ _ h ↦ by subst h; rfl
  have hmem_dec : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ decodePointTuple P (List.ofFn idxFn) ↔
        ∃ m : Fin (patCardOf d S.extras.length), embedInt (P[idxFn m]'(hlt m)) = y := by
    intro y
    rw [decodePointTuple_of_lt P (fun i hi ↦ by
      rw [List.mem_ofFn] at hi; rcases hi with ⟨m, rfl⟩; exact hlt m)]
    simp only [List.mem_toFinset, List.mem_pmap, List.mem_ofFn]
    constructor
    · rintro ⟨i, ⟨m, rfl⟩, hy⟩; exact ⟨m, hy⟩
    · rintro ⟨m, rfl⟩; exact ⟨idxFn m, ⟨m, rfl⟩, rfl⟩
  rw [scaledCopyOfFrame_eq_image_pointsZ]
  ext y
  rw [hmem_dec, Finset.mem_image]
  constructor
  · rintro ⟨m, rfl⟩
    by_cases hm0 : m.val = 0
    · have hm_eq : m = ⟨0, by simp only [patCardOf_val]; omega⟩ := Fin.ext hm0
      rw [hm_eq, hget (hlt _) hp₀ h0]
      exact ⟨embedInt S.frame.q₀, Finset.mem_image_of_mem _ S.frame.q₀_mem, by simp⟩
    · by_cases hmv : m.val ≤ d
      · let v : Fin d := ⟨m.val - 1, by omega⟩
        have hm_eq : m = ⟨v.val + 1, by simp only [patCardOf_val]; omega⟩ :=
          Fin.ext (by dsimp only [v]; omega)
        rw [hm_eq]
        refine ⟨embedInt (S.frame.qVert v), Finset.mem_image_of_mem _ (S.frame.qVert_mem v), ?_⟩
        symm
        exact embedInt_of_offsetZ S.frame (fun j ↦ by
          have hoff : S.frame.offsetZ (S.frame.qVert v) j =
              if j = v then (S.frame.scaleDenom : ℤ) else 0 :=
            congrFun (S.frame.mat_mulVec_basis v) j
          rw [hverts v j, hoff]; split_ifs <;> ring)
      · let l : Fin S.extras.length := ⟨m.val - (d + 1), by
          have := m.isLt; simp only [patCardOf_val] at this; omega⟩
        have hm_eq : m = ⟨d + 1 + l.val, by simp only [patCardOf_val]; omega⟩ :=
          Fin.ext (by dsimp only [l]; omega)
        rw [hm_eq]
        refine ⟨embedInt (S.extras[l.val]'l.isLt).1,
          Finset.mem_image_of_mem _ (S.extras_mem _ (List.getElem_mem l.isLt)), ?_⟩
        symm
        exact embedInt_of_offsetZ S.frame (hextras l)
  · rintro ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
    rcases S.pointsZ_cover q hq with rfl | ⟨v, rfl⟩ | hmem_e
    · refine ⟨⟨0, by simp only [patCardOf_val]; omega⟩, ?_⟩
      rw [hget (hlt _) hp₀ h0]; simp
    · refine ⟨⟨v.val + 1, by simp only [patCardOf_val]; omega⟩, ?_⟩
      exact embedInt_of_offsetZ S.frame (fun j ↦ by
        have hoff : S.frame.offsetZ (S.frame.qVert v) j =
            if j = v then (S.frame.scaleDenom : ℤ) else 0 :=
          congrFun (S.frame.mat_mulVec_basis v) j
        rw [hverts v j, hoff]; split_ifs <;> ring)
    · rcases List.mem_map.mp hmem_e with ⟨x, hx, rfl⟩
      rcases List.mem_iff_getElem.mp hx with ⟨l, hl, rfl⟩
      refine ⟨⟨d + 1 + l, by simp only [patCardOf_val]; omega⟩, ?_⟩
      exact embedInt_of_offsetZ S.frame (hextras ⟨l, hl⟩)

/-! ### Batch-Step Specification (`patBatchProg_spec`) -/

/-- Stage-`stage` validity property of a generated heavy pair `(u, wH)`: both indices lie in `P`,
the `stage`-th prefix sum strictly increases, and all higher prefix sums agree. -/
@[expose] def StagePairProps {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q)
    (P : List (Fin d → ℤ)) (stage : ℕ) (uw : ℕ × ℕ) : Prop :=
  ∃ (hu : uw.1 < P.length) (hw : uw.2 < P.length),
    0 < prefixSum stage (S.frame.transform (P[uw.2]'hw)) -
      prefixSum stage (S.frame.transform (P[uw.1]'hu)) ∧
    (∀ m, stage + 1 ≤ m → m ≤ d →
      prefixSum m (S.frame.transform (P[uw.1]'hu)) =
        prefixSum m (S.frame.transform (P[uw.2]'hw)))

private theorem patBatch_hext_char {d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b t : ℕ}
    {s4 : Memory.State} (hs4_inv : PatStateInv S P ord b s4)
    {x0 : Fin d → ℤ} {δ : ℤ}
    {p₀ : ℕ} (hp₀ : p₀ < P.length) {p₁ : ℕ} (hp₁ : p₁ < P.length) {p₂ : ℕ} (hp₂ : p₂ < P.length)
    (hm0_e : s4.mem (patMatch b d S.extras.length P.length 0 + t) = p₀ + 1)
    (hm1_e : s4.mem (patMatch b d S.extras.length P.length 1 + t) = p₁ + 1)
    (hm2_e : s4.mem (patMatch b d S.extras.length P.length 2 + t) = p₂ + 1)
    (hp0_tr : S.frame.transform (P[p₀]'hp₀) = x0)
    (hp1_tr : ∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j =
      if j = ⟨0, by omega⟩ then x0 j + δ else x0 j)
    (hp2_tr : ∀ j : Fin d, S.frame.transform (P[p₂]'hp₂) j =
      if j = ⟨1, by omega⟩ then x0 j + δ else x0 j)
    (l : ℕ) (hl : l < S.extras.length) (p : ℕ) (hp : p < P.length) :
    let e := S.extras.length
    let n := P.length
    let x := S.extras[l]'hl
    let ar := S.extraAR[l]'(by rw [S.extraAR_length]; exact hl)
    (∀ c' < d,
      let src := pivotSrcSlot ar.2 (ar.1 + 1) c'
      s4.mem (patLbl b n (2 * d + (0 + l) * d + c') + p) =
        if s4.mem (patMatch b d e n src + t) = 0 then 0
        else s4.mem (patLbl b n (2 * d + (0 + l) * d + c') +
          (s4.mem (patMatch b d e n src + t) - 1))) ↔
    (∀ j : Fin d, (S.frame.scaleDenom : ℤ) * (S.frame.transform (P[p]'hp) j - x0 j) =
      δ * S.frame.offsetZ x.1 j) := by
  intro e n x ar
  dsimp only [e, n] at hm0_e hm1_e hm2_e ⊢
  have har_eq : ar = (x.2.1.val, x.2.2.val) := by
    simp [ar, PatternSetup.extraAR_eq, x]
  have ha_lt2 : x.2.1.val < 2 := S.extras_anchor_lt x (List.getElem_mem hl)
  have hpa_exists : ∃ pa, ∃ hpa : pa < n,
      s4.mem (patMatch b d e n (x.2.1.val + 1) + t) = pa + 1 ∧
      ∀ j : Fin d, S.frame.transform (P[pa]'hpa) j =
        if j = x.2.1 then S.frame.transform (P[p₀]'hp₀) j + δ
        else S.frame.transform (P[p₀]'hp₀) j := by
    rcases (by omega : x.2.1.val = 0 ∨ x.2.1.val = 1) with ha0 | ha1
    · refine ⟨p₁, hp₁, by rw [ha0]; exact hm1_e, fun j ↦ ?_⟩
      rw [hp0_tr, hp1_tr j, show x.2.1 = ⟨0, by omega⟩ from Fin.ext ha0]
    · refine ⟨p₂, hp₂, by rw [ha1]; exact hm2_e, fun j ↦ ?_⟩
      rw [hp0_tr, hp2_tr j, show x.2.1 = ⟨1, by omega⟩ from Fin.ext ha1]
  obtain ⟨pa, hpa, hma_e, hpa_tr⟩ := hpa_exists
  dsimp only [e, n] at hma_e
  rw [har_eq, Nat.zero_add, ← hp0_tr]
  rw [extra_point_query_iff x.2.1 x.2.2 (S.extras_ne x (List.getElem_mem hl))
    S.frame.scaleDenom S.frame.scaleDenom_pos (S.frame.offsetZ x.1)
    (S.extras_pivot_nz x (List.getElem_mem hl)) _ _ _ δ hpa_tr]
  have hfl_lt : ∀ c' < d, 2 * d + l * d + c' < patNumFuncs d e := fun c' hc' ↦ by
    have hmul : (l + 1) * d ≤ e * d := Nat.mul_le_mul_right d hl
    simp only [patNumFuncs_val]; nlinarith
  constructor
  · intro hall
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have hr' := hall x.2.2.val x.2.2.isLt
      simp only [pivotSrcSlot_eq, ↓reduceIte, hma_e, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel] at hr'
      have hev := (hs4_inv.lbl_eq_iff _ (hfl_lt _ x.2.2.isLt) p hp pa hpa).mp hr'
      rw [S.funcs_getElem_extra ⟨l, hl⟩ x.2.2, S.evalLinComb_extraFunc_eq,
        S.evalLinComb_extraFunc_eq] at hev
      exact hev
    · have hne : j.val ≠ x.2.2.val := fun h ↦ hj (Fin.ext h)
      have hj' := hall j.val j.isLt
      simp only [pivotSrcSlot_eq, hne, ↓reduceIte, hm0_e, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel] at hj'
      have hev := (hs4_inv.lbl_eq_iff _ (hfl_lt _ j.isLt) p hp p₀ hp₀).mp hj'
      rw [S.funcs_getElem_extra ⟨l, hl⟩ j, S.evalLinComb_extraFunc_ne x hj,
        S.evalLinComb_extraFunc_ne x hj] at hev
      exact hev
  · rintro ⟨hpsi, hphi⟩ c' hc'
    by_cases hcr : c' = x.2.2.val
    · subst hcr
      simp only [pivotSrcSlot_eq, ↓reduceIte, hma_e, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      apply (hs4_inv.lbl_eq_iff _ (hfl_lt _ x.2.2.isLt) p hp pa hpa).mpr
      rw [S.funcs_getElem_extra ⟨l, hl⟩ x.2.2, S.evalLinComb_extraFunc_eq,
        S.evalLinComb_extraFunc_eq]
      exact hpsi
    · have hjne : (⟨c', hc'⟩ : Fin d) ≠ x.2.2 := fun h ↦ hcr (congrArg Fin.val h)
      simp only [pivotSrcSlot_eq, hcr, ↓reduceIte, hm0_e, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      apply (hs4_inv.lbl_eq_iff _ (hfl_lt _ hc') p hp p₀ hp₀).mpr
      rw [S.funcs_getElem_extra ⟨l, hl⟩ ⟨c', hc'⟩, S.evalLinComb_extraFunc_ne x hjne,
        S.evalLinComb_extraFunc_ne x hjne]
      exact hphi ⟨c', hc'⟩ hjne

private theorem patBatch_pair_decoded {d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b stage t : ℕ}
    (hst1 : 1 ≤ stage) (hstd : stage ≤ d)
    {s1' s2 s3 s4 s5 : Memory.State}
    (hs1_inv : PatStateInv S P ord b s1') (hs2_inv : PatStateInv S P ord b s2)
    (hs3_inv : PatStateInv S P ord b s3) (hs4_inv : PatStateInv S P ord b s4)
    (hs5_inv : PatStateInv S P ord b s5)
    (hpair_prop : StagePairProps S P stage
      (s1'.mem (patQU b d S.extras.length P.length + t),
       s1'.mem (patQW b d S.extras.length P.length + t)))
    (hs2_qu : s2.mem (patQU b d S.extras.length P.length + t) =
      s1'.mem (patQU b d S.extras.length P.length + t))
    (hs3_m1_eq : s3.mem (patMatch b d S.extras.length P.length 1 + t) =
      s2.mem (patMatch b d S.extras.length P.length 1 + t))
    (hs4_m0_eq : s4.mem (patMatch b d S.extras.length P.length 0 + t) =
      s3.mem (patMatch b d S.extras.length P.length 0 + t))
    (hs4_m1_eq : s4.mem (patMatch b d S.extras.length P.length 1 + t) =
      s2.mem (patMatch b d S.extras.length P.length 1 + t))
    (hs5_m_lt_d1 : ∀ m < d + 1,
      s5.mem (patMatch b d S.extras.length P.length m + t) =
        s4.mem (patMatch b d S.extras.length P.length m + t))
    (hm1_t :
      (s2.mem (patMatch b d S.extras.length P.length 1 + t) = 0 →
        ∀ p < P.length, ¬ ∀ c' < d,
          s1'.mem (patLbl b P.length (p1KeyFunc d stage c') + p) =
            s1'.mem (patLbl b P.length (p1KeyFunc d stage c') +
              s1'.mem ((if c' = 0 then patQW b d S.extras.length P.length
                else if c' < stage then patQU b d S.extras.length P.length
                else patQW b d S.extras.length P.length) + t))) ∧
      (∀ p, s2.mem (patMatch b d S.extras.length P.length 1 + t) = p + 1 →
        p < P.length ∧ ∀ c' < d,
          s1'.mem (patLbl b P.length (p1KeyFunc d stage c') + p) =
            s1'.mem (patLbl b P.length (p1KeyFunc d stage c') +
              s1'.mem ((if c' = 0 then patQW b d S.extras.length P.length
                else if c' < stage then patQU b d S.extras.length P.length
                else patQW b d S.extras.length P.length) + t))))
    (hm0_t :
      (s3.mem (patMatch b d S.extras.length P.length 0 + t) = 0 →
        ∀ p < P.length, ¬ ∀ c' < d,
          s2.mem (patLbl b P.length c' + p) =
            if c' = 0 then
              s2.mem (patLbl b P.length 0 + s2.mem (patQU b d S.extras.length P.length + t))
            else if s2.mem (patMatch b d S.extras.length P.length 1 + t) = 0 then 0
            else s2.mem (patLbl b P.length c' +
              (s2.mem (patMatch b d S.extras.length P.length 1 + t) - 1))) ∧
      (∀ p, s3.mem (patMatch b d S.extras.length P.length 0 + t) = p + 1 →
        p < P.length ∧ ∀ c' < d,
          s2.mem (patLbl b P.length c' + p) =
            if c' = 0 then
              s2.mem (patLbl b P.length 0 + s2.mem (patQU b d S.extras.length P.length + t))
            else if s2.mem (patMatch b d S.extras.length P.length 1 + t) = 0 then 0
            else s2.mem (patLbl b P.length c' +
              (s2.mem (patMatch b d S.extras.length P.length 1 + t) - 1))))
    (hmsv_t : ∀ v, 1 ≤ v → v ≤ d - 1 →
      s4.mem (patMatch b d S.extras.length P.length (v + 1) + t) ≤ P.length ∧
      (s4.mem (patMatch b d S.extras.length P.length (v + 1) + t) = 0 →
        ∀ p < P.length, ¬ ∀ c' < d,
          let l := pivotKeyFunc 0 (2 * d - 1) v c'
          let src := pivotSrcSlot v 1 c'
          s3.mem (patLbl b P.length l + p) =
            if s3.mem (patMatch b d S.extras.length P.length src + t) = 0 then 0
            else s3.mem (patLbl b P.length l +
              (s3.mem (patMatch b d S.extras.length P.length src + t) - 1))) ∧
      (∀ p, s4.mem (patMatch b d S.extras.length P.length (v + 1) + t) = p + 1 →
        p < P.length ∧ ∀ c' < d,
          let l := pivotKeyFunc 0 (2 * d - 1) v c'
          let src := pivotSrcSlot v 1 c'
          s3.mem (patLbl b P.length l + p) =
            if s3.mem (patMatch b d S.extras.length P.length src + t) = 0 then 0
            else s3.mem (patLbl b P.length l +
              (s3.mem (patMatch b d S.extras.length P.length src + t) - 1))))
    (hmext_t : ∀ (l : ℕ) (hl : l < S.extraAR.length),
      let ar := S.extraAR[l]'hl
      s5.mem (patMatch b d S.extras.length P.length (d + 1 + 0 + l) + t) ≤ P.length ∧
      (s5.mem (patMatch b d S.extras.length P.length (d + 1 + 0 + l) + t) = 0 →
        ∀ p < P.length, ¬ ∀ c' < d,
          let src := pivotSrcSlot ar.2 (ar.1 + 1) c'
          s4.mem (patLbl b P.length (2 * d + (0 + l) * d + c') + p) =
            if s4.mem (patMatch b d S.extras.length P.length src + t) = 0 then 0
            else s4.mem (patLbl b P.length (2 * d + (0 + l) * d + c') +
              (s4.mem (patMatch b d S.extras.length P.length src + t) - 1))) ∧
      (∀ p, s5.mem (patMatch b d S.extras.length P.length (d + 1 + 0 + l) + t) = p + 1 →
        p < P.length ∧ ∀ c' < d,
          let src := pivotSrcSlot ar.2 (ar.1 + 1) c'
          s4.mem (patLbl b P.length (2 * d + (0 + l) * d + c') + p) =
            if s4.mem (patMatch b d S.extras.length P.length src + t) = 0 then 0
            else s4.mem (patLbl b P.length (2 * d + (0 + l) * d + c') +
              (s4.mem (patMatch b d S.extras.length P.length src + t) - 1))))
    [Decidable (patEmitPasses d S.extras.length b P.length stage s5 t)] :
    let e := S.extras.length
    let n := P.length
    (if patEmitPasses d e b n stage s5 t then
      [decodePointTuple P (List.ofFn (fun m : Fin (patCardOf d e) ↦
        s5.mem (patMatch b d e n m.1 + t) - 1))]
    else []) =
    decodedPairCopy S P ord stage (s1'.mem (patQU b d e n + t))
      (s1'.mem (patQW b d e n + t)) := by
  classical
  intro e n
  let u := s1'.mem (patQU b d e n + t)
  let wH := s1'.mem (patQW b d e n + t)
  obtain ⟨hu, hw, hδ_pos, hflat⟩ := hpair_prop
  let yU := S.frame.transform (P[u]'hu)
  let yW := S.frame.transform (P[wH]'hw)
  let δ := prefixSum stage yW - prefixSum stage yU
  let x0 : Fin d → ℤ := fun j ↦ if j.val < stage then yU j else yW j
  -- Step A: exact `p₁` characterization
  have hp1_char : ∀ p (hp : p < n),
      (∀ c' < d,
        s1'.mem (patLbl b n (p1KeyFunc d stage c') + p) =
          s1'.mem (patLbl b n (p1KeyFunc d stage c') +
            s1'.mem ((if c' = 0 then patQW b d e n else if c' < stage then patQU b d e n
              else patQW b d e n) + t))) ↔
      (∀ j : Fin d, S.frame.transform (P[p]'hp) j = if j.val = 0 then x0 j + δ else x0 j) := by
    intro p hp
    have hl_iff : ∀ (c' : ℕ) (hc' : c' < d),
        (s1'.mem (patLbl b n (p1KeyFunc d stage c') + p) =
          s1'.mem (patLbl b n (p1KeyFunc d stage c') +
            s1'.mem ((if c' = 0 then patQW b d e n else if c' < stage then patQU b d e n
              else patQW b d e n) + t))) ↔
        (if c' = 0 then prefixSum stage (S.frame.transform (P[p]'hp)) = prefixSum stage yW
          else S.frame.transform (P[p]'hp) ⟨c', hc'⟩ =
            if c' < stage then yU ⟨c', hc'⟩ else yW ⟨c', hc'⟩) := by
      intro c' hc'
      have hl_lt : p1KeyFunc d stage c' < patNumFuncs d e := by
        have := two_mul_le_patNumFuncs d e; simp only [p1KeyFunc_eq]; split_ifs <;> omega
      by_cases hc0 : c' = 0
      · subst hc0
        simp only [↓reduceIte]
        have hidx : p1KeyFunc d stage 0 = d + (stage - 1) := by simp [p1KeyFunc_eq]; omega
        rw [hs1_inv.lbl_eq_iff _ hl_lt p hp wH hw]
        have hget : S.funcs[p1KeyFunc d stage 0]'(by rw [S.funcs_length]; exact hl_lt) =
            S.prefixFunc ⟨stage - 1, by omega⟩ := by
          simpa only [hidx] using S.funcs_getElem_prefix ⟨stage - 1, by omega⟩
        rw [hget, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc,
          show stage - 1 + 1 = stage by omega]
      · simp only [hc0, ↓reduceIte]
        have hidx : p1KeyFunc d stage c' = c' := by simp [p1KeyFunc_eq, hc0]
        have hget : S.funcs[p1KeyFunc d stage c']'(by rw [S.funcs_length]; exact hl_lt) =
            S.coordFunc ⟨c', hc'⟩ := by
          simpa only [hidx] using S.funcs_getElem_coord ⟨c', hc'⟩
        by_cases hcs : c' < stage
        · simp only [hcs, ↓reduceIte]
          rw [hs1_inv.lbl_eq_iff _ hl_lt p hp u hu, hget, S.evalLinComb_coordFunc,
            S.evalLinComb_coordFunc]
        · simp only [hcs, ↓reduceIte]
          rw [hs1_inv.lbl_eq_iff _ hl_lt p hp wH hw, hget, S.evalLinComb_coordFunc,
            S.evalLinComb_coordFunc]
    have hnf := nestedFlat_p1_query_iff (by omega) hst1 yU yW (S.frame.transform (P[p]'hp))
    dsimp only at hnf
    rw [hnf]
    constructor
    · intro hall
      refine ⟨by have h0 := (hl_iff 0 (by omega)).mp (hall 0 (by omega)); simpa using h0, ?_⟩
      intro j hj
      have hj' := (hl_iff j.val j.isLt).mp (hall j.val j.isLt)
      simpa [hj] using hj'
    · rintro ⟨hpk, hrest⟩ c' hc'
      apply (hl_iff c' hc').mpr
      by_cases hc0 : c' = 0
      · simp only [hc0, ↓reduceIte]; exact hpk
      · simp only [hc0, ↓reduceIte]; exact hrest ⟨c', hc'⟩ hc0
  -- Step B: exact `p₀` characterization
  have hp0_char : ∀ p₁ (hp₁ : p₁ < n), s2.mem (patMatch b d e n 1 + t) = p₁ + 1 →
      (∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j = if j.val = 0 then x0 j + δ else x0 j) →
      ∀ p (hp : p < n),
        (∀ c' < d,
          s2.mem (patLbl b n c' + p) =
            if c' = 0 then s2.mem (patLbl b n 0 + s2.mem (patQU b d e n + t))
            else if s2.mem (patMatch b d e n 1 + t) = 0 then 0
            else s2.mem (patLbl b n c' + (s2.mem (patMatch b d e n 1 + t) - 1))) ↔
        S.frame.transform (P[p]'hp) = x0 := by
    intro p₁ hp₁ hm1_eq hp1_tr p hp
    have hs2_qu' : s2.mem (patQU b d e n + t) = u := hs2_qu
    constructor
    · intro hall; funext j
      have hc := hall j.val j.isLt
      have hl_lt : j.val < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
      have hget : S.funcs[j.val]'(by rw [S.funcs_length]; exact hl_lt) = S.coordFunc j :=
        S.funcs_getElem_coord j
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, hs2_qu'] at hc
        have h0_eq : s2.mem (patLbl b n j.val + p) = s2.mem (patLbl b n j.val + u) := by
          simpa only [hj0] using hc
        have hev := (hs2_inv.lbl_eq_iff j.val hl_lt p hp u hu).mp h0_eq
        rw [hget, S.evalLinComb_coordFunc, S.evalLinComb_coordFunc] at hev
        simp only [x0, show j.val < stage by omega, ↓reduceIte]; exact hev
      · simp only [hj0, ↓reduceIte, hm1_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at hc
        have hev := (hs2_inv.lbl_eq_iff j.val hl_lt p hp p₁ hp₁).mp hc
        rw [hget, S.evalLinComb_coordFunc, S.evalLinComb_coordFunc, hp1_tr j] at hev
        simpa [hj0] using hev
    · intro htr c' hc'
      have hl_lt : c' < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
      have hget : S.funcs[c']'(by rw [S.funcs_length]; exact hl_lt) = S.coordFunc ⟨c', hc'⟩ :=
        S.funcs_getElem_coord ⟨c', hc'⟩
      by_cases hc0 : c' = 0
      · subst hc0; simp only [↓reduceIte, hs2_qu']
        apply (hs2_inv.lbl_eq_iff 0 hl_lt p hp u hu).mpr
        rw [hget, S.evalLinComb_coordFunc, S.evalLinComb_coordFunc, htr]
        simp [x0, show 0 < stage by omega, yU]
      · simp only [hc0, ↓reduceIte, hm1_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        apply (hs2_inv.lbl_eq_iff c' hl_lt p hp p₁ hp₁).mpr
        rw [hget, S.evalLinComb_coordFunc, S.evalLinComb_coordFunc, htr, hp1_tr ⟨c', hc'⟩]
        simp [hc0]
  -- Step C: exact simplex-vertex `v ∈ [1, d - 1]` characterization
  have hsv_char : ∀ p₀ (hp₀ : p₀ < n) p₁ (hp₁ : p₁ < n),
      s3.mem (patMatch b d e n 0 + t) = p₀ + 1 → s3.mem (patMatch b d e n 1 + t) = p₁ + 1 →
      S.frame.transform (P[p₀]'hp₀) = x0 →
      (∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j = if j.val = 0 then x0 j + δ else x0 j) →
      ∀ v (hv1 : 1 ≤ v) (hvd : v ≤ d - 1) p (hp : p < n),
        (∀ c' < d,
          let l := pivotKeyFunc 0 (2 * d - 1) v c'
          let src := pivotSrcSlot v 1 c'
          s3.mem (patLbl b n l + p) =
            if s3.mem (patMatch b d e n src + t) = 0 then 0
            else s3.mem (patLbl b n l + (s3.mem (patMatch b d e n src + t) - 1))) ↔
        (∀ j : Fin d, S.frame.transform (P[p]'hp) j =
          if j = ⟨v, by omega⟩ then x0 j + δ else x0 j) := by
    intro p₀ hp₀ p₁ hp₁ hm0_e hm1_e hp0_tr hp1_tr v hv1 hvd p hp
    have hp1_sum : prefixSum d (S.frame.transform (P[p₁]'hp₁)) =
        prefixSum d (S.frame.transform (P[p₀]'hp₀)) + δ := by
      rw [hp0_tr, prefixSum_eq_sum, prefixSum_eq_sum]
      have h1 : ∀ j : Fin d, (if j.val < d then S.frame.transform (P[p₁]'hp₁) j else 0) =
          x0 j + if j = ⟨0, by omega⟩ then δ else 0 := fun j ↦ by
        simp only [j.isLt, ↓reduceIte, hp1_tr j]
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0; simp [this]
        · have : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h); simp [hj0, this]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
    rw [← hp0_tr, simplex_vertex_query_iff ⟨v, by omega⟩ _ _ _ δ hp1_sum]
    constructor
    · intro hall
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have hv' := hall v (by omega)
        simp only [pivotKeyFunc_eq, pivotSrcSlot_eq, ↓reduceIte, hm1_e, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel] at hv'
        have hl_lt : 2 * d - 1 < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
        have hev := (hs3_inv.lbl_eq_iff _ hl_lt p hp p₁ hp₁).mp hv'
        have hget : S.funcs[2 * d - 1]'(by rw [S.funcs_length]; exact hl_lt) =
            S.prefixFunc ⟨d - 1, by omega⟩ := by
          simpa only [show d + (d - 1) = 2 * d - 1 by omega] using
            S.funcs_getElem_prefix ⟨d - 1, by omega⟩
        rw [hget, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc,
          show d - 1 + 1 = d by omega] at hev
        exact hev
      · have hne : j.val ≠ v := fun h ↦ hj (Fin.ext h)
        have hj' := hall j.val j.isLt
        simp only [pivotKeyFunc_eq, pivotSrcSlot_eq, hne, ↓reduceIte, Nat.zero_add, hm0_e,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel] at hj'
        have hl_lt : j.val < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
        have hev := (hs3_inv.lbl_eq_iff _ hl_lt p hp p₀ hp₀).mp hj'
        rw [S.funcs_getElem_coord j, S.evalLinComb_coordFunc, S.evalLinComb_coordFunc] at hev
        exact hev
    · rintro ⟨hsum, hrest⟩ c' hc'
      by_cases hcv : c' = v
      · subst hcv
        simp only [pivotKeyFunc_eq, pivotSrcSlot_eq, ↓reduceIte, hm1_e, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel]
        have hl_lt : 2 * d - 1 < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
        apply (hs3_inv.lbl_eq_iff _ hl_lt p hp p₁ hp₁).mpr
        have hget : S.funcs[2 * d - 1]'(by rw [S.funcs_length]; exact hl_lt) =
            S.prefixFunc ⟨d - 1, by omega⟩ := by
          simpa only [show d + (d - 1) = 2 * d - 1 by omega] using
            S.funcs_getElem_prefix ⟨d - 1, by omega⟩
        rw [hget, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc,
          show d - 1 + 1 = d by omega]
        exact hsum
      · simp only [pivotKeyFunc_eq, pivotSrcSlot_eq, hcv, ↓reduceIte, Nat.zero_add, hm0_e,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hl_lt : c' < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
        apply (hs3_inv.lbl_eq_iff _ hl_lt p hp p₀ hp₀).mpr
        rw [S.funcs_getElem_coord ⟨c', hc'⟩, S.evalLinComb_coordFunc, S.evalLinComb_coordFunc]
        exact hrest ⟨c', hc'⟩ (fun h ↦ hcv (congrArg Fin.val h))
  -- Step E: combine Steps A–D to prove the exact list equality for pair `t`
  by_cases hpass : patEmitPasses d e b n stage s5 t
  · simp only [hpass, ↓reduceIte]
    have hm_nz : ∀ m < patCardOf d e, s5.mem (patMatch b d e n m + t) ≠ 0 := hpass.1
    have hm1_nz : s2.mem (patMatch b d e n 1 + t) ≠ 0 := by
      rw [← hs4_m1_eq, ← hs5_m_lt_d1 1 (by omega)]
      exact hm_nz 1 (by simp only [patCardOf_val]; omega)
    obtain ⟨p₁, hp1_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm1_nz
    obtain ⟨hp₁, hp1_raw⟩ := hm1_t.2 p₁ hp1_eq
    have hp1_tr := (hp1_char p₁ hp₁).mp hp1_raw
    have hm0_nz : s3.mem (patMatch b d e n 0 + t) ≠ 0 := by
      rw [← hs4_m0_eq, ← hs5_m_lt_d1 0 (by omega)]
      exact hm_nz 0 (by simp only [patCardOf_val]; omega)
    obtain ⟨p₀, hp0_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0_nz
    obtain ⟨hp₀, hp0_raw⟩ := hm0_t.2 p₀ hp0_eq
    have hp0_tr := (hp0_char p₁ hp₁ hp1_eq hp1_tr p₀ hp₀).mp hp0_raw
    have hp1_m : s5.mem (patMatch b d e n 1 + t) = p₁ + 1 := by
      rw [hs5_m_lt_d1 1 (by omega), hs4_m1_eq, hp1_eq]
    have hp0_m : s5.mem (patMatch b d e n 0 + t) = p₀ + 1 := by
      rw [hs5_m_lt_d1 0 (by omega), hs4_m0_eq, hp0_eq]
    have hnh : ∀ m, stage < m → m ≤ d → isHeavyPt S P ord m p₁ = false := by
      intro m hm1 hmd
      have hzero := hpass.2 (m - 1) (by omega) (by omega)
      rw [hp1_m, Nat.add_sub_cancel, hs5_inv.isHeavy_mem (m - 1) (by omega) p₁ hp₁,
        show m - 1 + 1 = m by omega] at hzero
      cases hh : isHeavyPt S P ord m p₁
      · rfl
      · simp [hh] at hzero
    have hverts_m : ∀ v : Fin d,
        ∃ pv, ∃ hpv : pv < n,
          s5.mem (patMatch b d e n (v.val + 1) + t) = pv + 1 ∧
          ∀ j : Fin d, S.frame.transform (P[pv]'hpv) j =
            if j = v then x0 j + δ else x0 j := by
      intro v
      by_cases hv0 : v.val = 0
      · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
        refine ⟨p₁, hp₁, by rw [hv0]; exact hp1_m, fun j ↦ ?_⟩
        rw [hp1_tr j, hv_eq]
        by_cases hj0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0; simp [this]
        · have : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h); simp [hj0, this]
      · have hmv_nz : s4.mem (patMatch b d e n (v.val + 1) + t) ≠ 0 := by
          rw [← hs5_m_lt_d1 (v.val + 1) (by omega)]
          exact hm_nz (v.val + 1) (by simp only [patCardOf_val]; omega)
        obtain ⟨pv, hpv_eq⟩ := Nat.exists_eq_succ_of_ne_zero hmv_nz
        obtain ⟨hpv, hpv_raw⟩ := (hmsv_t v.val (by omega) (by omega)).2.2 pv hpv_eq
        refine ⟨pv, hpv, by rw [hs5_m_lt_d1 (v.val + 1) (by omega), hpv_eq], ?_⟩
        have htr := (hsv_char p₀ hp₀ p₁ hp₁ hp0_eq (by rw [hs3_m1_eq, hp1_eq]) hp0_tr hp1_tr
          v.val (by omega) (by omega) pv hpv).mp hpv_raw
        simpa only [Fin.eta] using htr
    obtain ⟨p₂, hp₂, hp2_m, hp2_tr⟩ := hverts_m ⟨1, by omega⟩
    have hp2_s4 : s4.mem (patMatch b d e n 2 + t) = p₂ + 1 := by
      rw [← hs5_m_lt_d1 2 (by omega)]; exact hp2_m
    have hp1_tr_fin : ∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j =
        if j = ⟨0, by omega⟩ then x0 j + δ else x0 j := by
      intro j; rw [hp1_tr j]
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0; simp [this]
      · have : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h); simp [hj0, this]
    have hextras_m : ∀ l : Fin e,
        ∃ px, ∃ hpx : px < n,
          s5.mem (patMatch b d e n (d + 1 + l.val) + t) = px + 1 ∧
          ∀ j : Fin d, (S.frame.scaleDenom : ℤ) *
            (S.frame.transform (P[px]'hpx) j - x0 j) =
            δ * S.frame.offsetZ (S.extras[l.val]'l.isLt).1 j := by
      intro l
      have hmx_nz : s5.mem (patMatch b d e n (d + 1 + l.val) + t) ≠ 0 :=
        hm_nz (d + 1 + l.val) (by simp only [patCardOf_val]; omega)
      obtain ⟨px, hpx_eq⟩ := Nat.exists_eq_succ_of_ne_zero hmx_nz
      have hpx_eq' : s5.mem (patMatch b d e n (d + 1 + 0 + l.val) + t) = px + 1 := by
        simpa using hpx_eq
      obtain ⟨hpx, hpx_raw⟩ :=
        (hmext_t l.val (by rw [S.extraAR_length]; exact l.isLt)).2.2 px hpx_eq'
      exact ⟨px, hpx, hpx_eq, (patBatch_hext_char hd2 S hs4_inv hp₀ hp₁ hp₂
        (by rw [hs4_m0_eq, hp0_eq]) (by rw [hs4_m1_eq, hp1_eq]) hp2_s4 hp0_tr hp1_tr_fin hp2_tr
        l.val l.isLt px hpx).mp hpx_raw⟩
    have hidx_lt : ∀ m : Fin (patCardOf d e), s5.mem (patMatch b d e n m.1 + t) - 1 < n := by
      intro m
      by_cases hm0 : m.val = 0
      · rw [hm0, hp0_m]; omega
      · by_cases hmv : m.val ≤ d
        · obtain ⟨pv, hpv, hpv_m, _⟩ := hverts_m ⟨m.val - 1, by omega⟩
          rw [show m.val = m.val - 1 + 1 by omega, hpv_m]; omega
        · obtain ⟨px, hpx, hpx_m, _⟩ := hextras_m ⟨m.val - (d + 1), by
            have := m.isLt; simp only [patCardOf_val] at this; omega⟩
          rw [show m.val = d + 1 + (m.val - (d + 1)) by omega, hpx_m]; omega
    have hdec_eq : decodePointTuple P (List.ofFn (fun m : Fin (patCardOf d e) ↦
          s5.mem (patMatch b d e n m.1 + t) - 1)) = scaledCopyOfFrame S (P[p₀]'hp₀) δ := by
      have hgetP : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a = b → P[a]'ha = P[b]'hb :=
        fun _ _ h ↦ by subst h; rfl
      refine decodePointTuple_eq_scaledCopyOfFrame S P _ hidx_lt hp₀ δ
        (by rw [hp0_m]; omega) ?_ ?_
      · intro v j
        obtain ⟨pv, hpv, hpv_m, hpv_tr⟩ := hverts_m v
        have hget : P[s5.mem (patMatch b d e n (v.val + 1) + t) - 1]'(hidx_lt
            ⟨v.val + 1, by simp only [patCardOf_val]; omega⟩) = P[pv]'hpv :=
          hgetP _ hpv (by rw [hpv_m]; omega)
        rw [hget, hpv_tr j, hp0_tr]
      · intro l j
        obtain ⟨px, hpx, hpx_m, hpx_tr⟩ := hextras_m l
        have hget : P[s5.mem (patMatch b d e n (d + 1 + l.val) + t) - 1]'(hidx_lt
            ⟨d + 1 + l.val, by simp only [patCardOf_val]; omega⟩) = P[px]'hpx :=
          hgetP _ hpx (by rw [hpx_m]; omega)
        rw [hget, hp0_tr]; exact hpx_tr j
    have hmem_dec : scaledCopyOfFrame S (P[p₀]'hp₀) δ ∈ decodedPairCopy S P ord stage u wH := by
      rw [mem_decodedPairCopy_iff]
      refine ⟨hu, hw, hst1, hstd, hδ_pos, hflat, ⟨p₁, hp₁, hp1_tr, hnh⟩,
        ⟨p₀, hp₀, hp0_tr, rfl⟩, fun v ↦ let ⟨pv, hpv, _, htr⟩ := hverts_m v; ⟨pv, hpv, htr⟩,
        fun x hx ↦ by
          rcases List.mem_iff_getElem.mp hx with ⟨l, hl, rfl⟩
          obtain ⟨px, hpx, _, htr⟩ := hextras_m ⟨l, hl⟩
          exact ⟨px, hpx, htr⟩⟩
    rcases decodedPairCopy_eq_empty_or_singleton S P ord stage u wH with hdl | ⟨C, hdl⟩
    · rw [hdl] at hmem_dec; simp at hmem_dec
    · rw [hdl] at hmem_dec ⊢
      simp only [List.mem_singleton] at hmem_dec
      rw [hdec_eq, hmem_dec]
  · simp only [hpass, ↓reduceIte]
    symm
    rw [List.eq_nil_iff_forall_not_mem]
    intro C hC
    rw [mem_decodedPairCopy_iff] at hC
    rcases hC with ⟨_, _, _, _, _, _, ⟨p₁', hp₁', hp1'_tr, hnh'⟩, ⟨p₀', hp₀', hp0'_tr, _⟩,
      hverts', hextras'⟩
    have hm1_nz : s2.mem (patMatch b d e n 1 + t) ≠ 0 := fun h0 ↦
      hm1_t.1 h0 p₁' hp₁' ((hp1_char p₁' hp₁').mpr hp1'_tr)
    obtain ⟨p₁, hp1_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm1_nz
    obtain ⟨hp₁, hp1_raw⟩ := hm1_t.2 p₁ hp1_eq
    have hp1_tr := (hp1_char p₁ hp₁).mp hp1_raw
    have hp1_same_heavy : ∀ m, stage < m → m ≤ d → isHeavyPt S P ord m p₁ = false := by
      intro m hm1 hmd
      obtain ⟨i1, hi1, hord1⟩ := hs1_inv.sorted.2.2.1 p₁ hp₁
      obtain ⟨i1', hi1', hord1'⟩ := hs1_inv.sorted.2.2.1 p₁' hp₁'
      have hf1 := hnh' m hm1 hmd
      rw [← hord1', isHeavyPt_eq_at_ord hs1_inv.sorted hi1'] at hf1
      rw [← hord1, isHeavyPt_eq_at_ord hs1_inv.sorted hi1]
      have htr_eq : S.frame.transform (P[p₁]'hp₁) = S.frame.transform (P[p₁']'hp₁') := by
        funext j; rw [hp1_tr j, hp1'_tr j]
      have hsame_ps : ∀ c' < d - m + 1,
          prefixSum (d - c') (S.frame.transform (P.getD (ord i1) 0)) =
            prefixSum (d - c') (S.frame.transform (P.getD (ord i1') 0)) := fun c' _ ↦ by
        rw [hord1, hord1', list_getD_eq_getElem' P 0 hp₁, list_getD_eq_getElem' P 0 hp₁', htr_eq]
      have hsb := flatRun_same_bounds hs1_inv.sorted (p := d - m + 1) (by omega) hi1 hi1' hsame_ps
      rw [isHeavyFlat_eq, decide_eq_false_iff_not] at hf1 ⊢
      rw [flatEndOf_eq, flatStartOf_eq] at hf1 ⊢
      rwa [hsb.1, hsb.2]
    have hm0_nz : s3.mem (patMatch b d e n 0 + t) ≠ 0 := fun h0 ↦
      hm0_t.1 h0 p₀' hp₀' ((hp0_char p₁ hp₁ hp1_eq hp1_tr p₀' hp₀').mpr hp0'_tr)
    obtain ⟨p₀, hp0_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0_nz
    obtain ⟨hp₀, hp0_raw⟩ := hm0_t.2 p₀ hp0_eq
    have hp0_tr := (hp0_char p₁ hp₁ hp1_eq hp1_tr p₀ hp₀).mp hp0_raw
    have hmv_nz : ∀ v, 1 ≤ v → v ≤ d - 1 → s4.mem (patMatch b d e n (v + 1) + t) ≠ 0 := by
      intro v hv1 hvd h0
      obtain ⟨pv', hpv', hpv'_tr⟩ := hverts' ⟨v, by omega⟩
      exact (hmsv_t v hv1 hvd).2.1 h0 pv' hpv'
        ((hsv_char p₀ hp₀ p₁ hp₁ hp0_eq (by rw [hs3_m1_eq, hp1_eq]) hp0_tr hp1_tr
          v hv1 hvd pv' hpv').mpr hpv'_tr)
    obtain ⟨p₂, hp2_s4⟩ := Nat.exists_eq_succ_of_ne_zero (hmv_nz 1 le_rfl (by omega))
    obtain ⟨hp₂, hp2_raw⟩ := (hmsv_t 1 le_rfl (by omega)).2.2 p₂ hp2_s4
    have hp2_tr := (hsv_char p₀ hp₀ p₁ hp₁ hp0_eq (by rw [hs3_m1_eq, hp1_eq]) hp0_tr hp1_tr
      1 le_rfl (by omega) p₂ hp₂).mp hp2_raw
    have hp1_tr_fin : ∀ j : Fin d, S.frame.transform (P[p₁]'hp₁) j =
        if j = ⟨0, by omega⟩ then x0 j + δ else x0 j := by
      intro j; rw [hp1_tr j]
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0; simp [this]
      · have : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h); simp [hj0, this]
    have hmx_nz : ∀ l < e, s5.mem (patMatch b d e n (d + 1 + l) + t) ≠ 0 := by
      intro l hl h0
      obtain ⟨px', hpx', hpx'_tr⟩ := hextras' (S.extras[l]'hl) (List.getElem_mem hl)
      have h0' : s5.mem (patMatch b d e n (d + 1 + 0 + l) + t) = 0 := by simpa using h0
      exact (hmext_t l (by rw [S.extraAR_length]; exact hl)).2.1 h0' px' hpx'
        ((patBatch_hext_char hd2 S hs4_inv hp₀ hp₁ hp₂ (by rw [hs4_m0_eq, hp0_eq])
          (by rw [hs4_m1_eq, hp1_eq]) hp2_s4 hp0_tr hp1_tr_fin hp2_tr l hl px' hpx').mpr hpx'_tr)
    apply hpass
    refine ⟨fun m hm ↦ ?_, fun k0 hk01 hk02 ↦ ?_⟩
    · by_cases hm0 : m = 0
      · rw [hm0, hs5_m_lt_d1 0 (by omega), hs4_m0_eq]; exact hm0_nz
      · by_cases hm1 : m = 1
        · rw [hm1, hs5_m_lt_d1 1 (by omega), hs4_m1_eq]; exact hm1_nz
        · by_cases hmv : m ≤ d
          · rw [hs5_m_lt_d1 m (by omega)]
            simpa only [show m - 1 + 1 = m by omega] using hmv_nz (m - 1) (by omega) (by omega)
          · simpa only [show d + 1 + (m - (d + 1)) = m by omega] using
              hmx_nz (m - (d + 1)) (by simp only [patCardOf_val] at hm; omega)
    · rw [hs5_m_lt_d1 1 (by omega), hs4_m1_eq, hp1_eq, Nat.succ_sub_one,
        hs5_inv.isHeavy_mem k0 hk02 p₁ hp₁, hp1_same_heavy (k0 + 1) (by omega) (by omega)]
      rfl

/-- Full semantic specification of `patBatchProg` (`needSetup = 0`): preserves `PatStateInv` and
`PatStageArraysInv`, advances the heavy-pair cursor by `batchPairs` (up to `n` pairs), emits the
exact decoded copies for `batchPairs`, and costs `O_Q(n)` Word-RAM operations. -/
theorem patBatchProg_spec {w d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b : ℕ}
    (c : PatCursor) {s : Memory.State}
    (hst1 : 1 ≤ c.stage) (hstd : c.stage ≤ d)
    (hb_c : c.base = b) (hn_c : c.n = P.length)
    (hi_le : c.idxI ≤ P.length) (hj_le : c.idxJ ≤ P.length)
    (hj_rep : c.idxJ < P.length → isHeavyRepOf S P ord c.stage c.idxJ = 1)
    (hj_props : ∀ uw ∈ allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
      (isHeavyRepOf S P ord c.stage) P.length c.idxI c.idxJ, StagePairProps S P c.stage uw)
    (hinv : PatStateInv S P ord b s)
    (harr : PatStageArraysInv S P ord b c.stage s)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (b + patAllocSz d S.extras.length P.length + 40)) :
    let e := S.extras.length
    let n := P.length
    let c' := (Memory.spec 0).clientResult s (patBatchProg d e S.extraAR c)
    let s' := (Memory.spec 0).clientState s (patBatchProg d e S.extraAR c)
    let gpArgs : GenHeavyPairsArgs :=
      ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
       patQU b d e n, patQW b d e n, n, n, c.idxI, c.idxJ⟩
    let gen := (Memory.spec 0).clientResult s (genHeavyPairsProg gpArgs)
    let nextI := gen.1
    let nextJ := gen.2.1
    let q := gen.2.2
    let s1 := (Memory.spec 0).clientState s (genHeavyPairsProg gpArgs)
    let batchPairs := List.ofFn (fun t : Fin q ↦ (s1.mem (patQU b d e n + t.1),
      s1.mem (patQW b d e n + t.1)))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (patBatchProg d e S.extraAR c)) ∧
    c' = (if nextI < n then ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩
      else if c.stage < d then
        ⟨0, patOut b d e n, b, n, c.root, c.stage + 1, c.thresh * (c.root + 1), 1, 0, 0⟩
      else ⟨1, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩) ∧
    PatStateInv S P ord b s' ∧
    PatStageArraysInv S P ord b c.stage s' ∧
    Memory.WellFormed w s' ∧
    nextI ≤ n ∧ nextJ ≤ n ∧
    (nextJ < n → isHeavyRepOf S P ord c.stage nextJ = 1) ∧
    (∀ uw ∈ allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
      (isHeavyRepOf S P ord c.stage) n nextI nextJ, StagePairProps S P c.stage uw) ∧
    q ≤ n ∧ (nextI = n ∨ q = n) ∧
    allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
        (isHeavyRepOf S P ord c.stage) n c.idxI c.idxJ =
      batchPairs ++ allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
        (isHeavyRepOf S P ord c.stage) n nextI nextJ ∧
    patCardOf d e ∣ (outputList s'.mem (patOut b d e n)).length ∧
    (chunkList (patCardOf d e) (outputList s'.mem (patOut b d e n))).map (decodePointTuple P) =
      batchPairs.flatMap (fun uw ↦ decodedPairCopy S P ord c.stage uw.1 uw.2) ∧
    memoryCost (patBatchProg d e S.extraAR c) s ≤
      ((35 * d + 12) * patCardOf d e + 2 * d + 16) * n + 3 * d * patCardOf d e + 2 := by
  classical
  intro e n c' s' gpArgs gen nextI nextJ q s1 batchPairs
  have hfit_a : Fits w (b + patAllocSz d e n) := hfit.of_le (by dsimp only [e, n]; omega)
  have hgv := mk_genHeavyPairsValid hst1 hstd hi_le hj_le hj_rep hinv harr
  -- Step 1: `genHeavyPairsProg`
  obtain ⟨hv1, hm1, hni_le, hnj_le, hnj_rep, hq_le, hterm, hpairs_raw, hc1⟩ :=
    genHeavyPairsProg_spec (w := w) gpArgs hgv hwf
  have hq_le' : q ≤ n := hq_le
  obtain ⟨s1', hs1'_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s (genHeavyPairsProg gpArgs) := ⟨_, rfl⟩
  rw [← hs1'_def] at hm1 hpairs_raw
  dsimp only [gpArgs] at hm1 hni_le hnj_le hnj_rep hterm hc1
  have hs1_wf : Memory.WellFormed w s1' := by rw [hs1'_def]; exact wellFormed_clientState _ hwf hv1
  have hs1_inv : PatStateInv S P ord b s1' := hinv.of_agree_lt_flatEnd hm1.1 (fun a ha ↦
    hm1.2 a (Or.inl (by simp only [e, n, patFlatEnd_addr, patQU_addr] at ha ⊢; omega))
      (Or.inl (by simp only [e, n, patFlatEnd_addr, patQW_addr] at ha ⊢; omega)))
  have hs1_arr : PatStageArraysInv S P ord b c.stage s1' := patStageArrays_of_agree harr
    (fun a _ ha2 ↦ hm1.2 a (Or.inl (by dsimp only [e, n, gpArgs] at ha2 ⊢; exact ha2))
      (Or.inl (by simp only [e, n, patQU_addr, patQW_addr] at ha2 ⊢; omega)))
  have hpairs_congr :
      allHeavyPairsFrom (fun i ↦ s.mem (patOrd b n + i))
        (fun i ↦ s.mem (patFlatEnd b d e n + i)) (fun i ↦ s.mem (patGEnd b d e n + i))
        (isHeavyRepOf S P ord c.stage) n =
      allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
        (isHeavyRepOf S P ord c.stage) n := by
    funext i0 j0
    have hrow_eq : ∀ r s0, r < n →
        heavyPairsFromRow (fun i ↦ s.mem (patOrd b n + i)) (isHeavyRepOf S P ord c.stage)
          (fun i ↦ s.mem (patGEnd b d e n + i)) r s0 =
        heavyPairsFromRow ord (isHeavyRepOf S P ord c.stage) (gEndOf S P ord c.stage) r s0 := by
      intro r s0 hr; rw [heavyPairsFromRow_eq_map, heavyPairsFromRow_eq_map]
      dsimp only [e, n] at hr ⊢
      rw [harr.2.1 r hr, hinv.ord_mem r hr]
      apply List.map_congr_left; intro u hu
      rw [List.mem_filter, List.mem_map] at hu
      rcases hu.1 with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
      have hge_le : gEndOf S P ord c.stage r ≤ P.length := by
        rw [gEndOf_eq]; dsimp only
        have h1 := (flatEndFn_spec (patFlatEqAdj S P ord (d - c.stage)) P.length (P.length - r) r
          hr (Nat.le_succ _)).2.1
        split_ifs <;> omega
      rw [hinv.ord_mem (s0 + t) (by omega)]
    rw [allHeavyPairsFrom_eq_ite, allHeavyPairsFrom_eq_ite]
    split_ifs with hi
    · rw [hrow_eq i0 j0 hi]; congr 1
      apply List.flatMap_congr; intro t ht; rw [List.mem_range] at ht
      dsimp only [e, n] at hi ht ⊢
      rw [harr.1 (i0 + 1 + t) (by omega)]
      exact hrow_eq (i0 + 1 + t) _ (by omega)
    · rfl
  have hpairs : allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
        (isHeavyRepOf S P ord c.stage) n c.idxI c.idxJ =
      batchPairs ++ allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
        (isHeavyRepOf S P ord c.stage) n nextI nextJ := by
    have h1 := hpairs_raw
    dsimp only [gpArgs] at h1
    rw [hpairs_congr] at h1
    simpa only [batchPairs, hs1'_def] using h1
  have hnext_props : ∀ uw ∈ allHeavyPairsFrom ord (flatEndOf S P ord c.stage)
      (gEndOf S P ord c.stage) (isHeavyRepOf S P ord c.stage) n nextI nextJ,
      StagePairProps S P c.stage uw :=
    fun uw huw ↦ hj_props uw (by rw [hpairs]; exact List.mem_append_right _ huw)
  have hpair_props : ∀ t (ht : t < q),
      StagePairProps S P c.stage (s1'.mem (patQU b d e n + t), s1'.mem (patQW b d e n + t)) := by
    intro t ht
    have hmem : (s1'.mem (patQU b d e n + t), s1'.mem (patQW b d e n + t)) ∈
        allHeavyPairsFrom ord (flatEndOf S P ord c.stage) (gEndOf S P ord c.stage)
          (isHeavyRepOf S P ord c.stage) n c.idxI c.idxJ := by
      rw [hpairs]; apply List.mem_append_left
      dsimp only [batchPairs, s1]; rw [← hs1'_def, List.mem_ofFn]; exact ⟨⟨t, ht⟩, rfl⟩
    exact hj_props _ hmem
  have hs1_qu : ∀ t < q, s1'.mem (patQU b d e n + t) < n := fun t ht ↦ (hpair_props t ht).1
  have hs1_qw : ∀ t < q, s1'.mem (patQW b d e n + t) < n := fun t ht ↦ (hpair_props t ht).2.1
  -- Step 2: `lookupP1Prog`
  obtain ⟨hv2, hp2, hm1_spec, hc2⟩ := lookupP1Prog_spec (w := w) hd2 ⟨b, n, q, c.stage⟩ (s := s1')
    hst1 hstd hq_le' hs1_inv.lblsBounded hs1_wf hfit_a hs1_qu hs1_qw
  obtain ⟨s2, hs2_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s1' (lookupP1Prog d e ⟨b, n, q, c.stage⟩) := ⟨_, rfl⟩
  rw [← hs2_def] at hp2 hm1_spec
  have hs2_wf : Memory.WellFormed w s2 := by rw [hs2_def]; exact wellFormed_clientState _ hs1_wf hv2
  have hs2_inv : PatStateInv S P ord b s2 := hs1_inv.of_patPreserveExcept hp2
  have hs2_arr : PatStageArraysInv S P ord b c.stage s2 := patStageArrays_of_agree hs1_arr
    (fun a ha1 ha2 ↦ hp2.2.2.2.1 a
      (by simp only [n, patIsHeavyBase_addr, patFlatEnd_addr] at ha1 ⊢; omega)
      (by simp only [n, patQU_addr, patArr_addr] at ha2 ⊢; omega))
  have hs2_qu : ∀ t < q, s2.mem (patQU b d e n + t) = s1'.mem (patQU b d e n + t) := fun t ht ↦
    hp2.2.2.2.1 _ (by simp only [e, n, patIsHeavyBase_addr, patQU_addr]; omega)
      (by simp only [e, n, patQU_addr, patArr_addr] at ht hq_le' ⊢; omega)
  have hs2_m1_le : ∀ t < q, s2.mem (patMatch b d e n 1 + t) ≤ n := fun t ht ↦ by
    cases hval : s2.mem (patMatch b d e n 1 + t) with
    | zero => omega
    | succ p => exact ((hm1_spec t ht).2 p hval).1
  -- Step 3: `lookupP0Prog`
  obtain ⟨hv3, hp3, hm0_spec, hc3⟩ := lookupP0Prog_spec (w := w) hd2 ⟨b, n, q⟩ (s := s2)
    hq_le' hs2_inv.lblsBounded hs2_wf hfit_a (fun t ht ↦ by rw [hs2_qu t ht]; exact hs1_qu t ht)
    hs2_m1_le
  obtain ⟨s3, hs3_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s2 (lookupP0Prog d e ⟨b, n, q⟩) := ⟨_, rfl⟩
  rw [← hs3_def] at hp3 hm0_spec
  have hs3_wf : Memory.WellFormed w s3 := by rw [hs3_def]; exact wellFormed_clientState _ hs2_wf hv3
  have hs3_inv : PatStateInv S P ord b s3 := hs2_inv.of_patPreserveExcept hp3
  have hs3_arr : PatStageArraysInv S P ord b c.stage s3 := patStageArrays_of_agree hs2_arr
    (fun a ha1 ha2 ↦ hp3.2.2.2.1 a
      (by simp only [n, patIsHeavyBase_addr, patFlatEnd_addr] at ha1 ⊢; omega)
      (by simp only [n, patQU_addr, patArr_addr] at ha2 ⊢; omega))
  have hs3_m0_le : ∀ t < q, s3.mem (patMatch b d e n 0 + t) ≤ n := fun t ht ↦ by
    cases hval : s3.mem (patMatch b d e n 0 + t) with
    | zero => omega
    | succ p => exact ((hm0_spec t ht).2 p hval).1
  have hs3_m1_eq : ∀ t < q, s3.mem (patMatch b d e n 1 + t) = s2.mem (patMatch b d e n 1 + t) :=
    fun t ht ↦ hp3.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (by omega) t
      (by dsimp only [n] at ht hq_le' ⊢; omega)
  -- Step 4: `lookupSimplexVertsProg`
  obtain ⟨hv4, hp4, hmsv_spec, hc4⟩ := lookupSimplexVertsAux_spec (w := w) hd2 (d - 1) le_rfl
    ⟨b, n, q⟩ (s := s3) hq_le' hs3_inv.lblsBounded hs3_wf hfit_a hs3_m0_le
    (fun t ht ↦ by rw [hs3_m1_eq t ht]; exact hs2_m1_le t ht)
  obtain ⟨s4, hs4_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s3 (lookupSimplexVertsProg d e ⟨b, n, q⟩) := ⟨_, rfl⟩
  rw [show lookupSimplexVertsAux d e (d - 1) ⟨b, n, q⟩ = lookupSimplexVertsProg d e ⟨b, n, q⟩
    from rfl, ← hs4_def] at hp4 hmsv_spec
  have hs4_wf : Memory.WellFormed w s4 := by rw [hs4_def]; exact wellFormed_clientState _ hs3_wf hv4
  have hs4_inv : PatStateInv S P ord b s4 := hs3_inv.of_patPreserveExceptRange hp4
  have hs4_arr : PatStageArraysInv S P ord b c.stage s4 := patStageArrays_of_agree hs3_arr
    (fun a ha1 ha2 ↦ hp4.2.2.2.1 a
      (by simp only [n, patIsHeavyBase_addr, patFlatEnd_addr] at ha1 ⊢; omega)
      (by simp only [n, patQU_addr, patArr_addr] at ha2 ⊢; omega))
  have hs4_m0_eq : ∀ t < q, s4.mem (patMatch b d e n 0 + t) = s3.mem (patMatch b d e n 0 + t) :=
    fun t ht ↦ hp4.2.2.2.2.1 0 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t
      (by dsimp only [n] at ht hq_le' ⊢; omega)
  have hs4_m1_eq : ∀ t < q, s4.mem (patMatch b d e n 1 + t) = s2.mem (patMatch b d e n 1 + t) :=
    fun t ht ↦ by
      rw [hp4.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t
        (by dsimp only [n] at ht hq_le' ⊢; omega)]
      exact hs3_m1_eq t ht
  have hs4_m012 : ∀ m < 3, ∀ t < q, s4.mem (patMatch b d e n m + t) ≤ n := by
    intro m hm t ht; interval_cases m
    · rw [hs4_m0_eq t ht]; exact hs3_m0_le t ht
    · rw [hs4_m1_eq t ht]; exact hs2_m1_le t ht
    · exact (hmsv_spec 1 le_rfl (by omega) t ht).1
  -- Step 5: `lookupExtrasProg`
  obtain ⟨hv5, hp5, hmext_spec, hc5⟩ := lookupExtrasAux_spec (w := w) hd2 S.extraAR 0
    (by rw [S.extraAR_length]; omega) S.extraAR_valid ⟨b, n, q⟩ (s := s4) hq_le'
    hs4_inv.lblsBounded hs4_wf hfit_a hs4_m012
  obtain ⟨s5, hs5_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s4 (lookupExtrasProg d e S.extraAR ⟨b, n, q⟩) := ⟨_, rfl⟩
  rw [show lookupExtrasAux d e 0 S.extraAR ⟨b, n, q⟩ = lookupExtrasProg d e S.extraAR ⟨b, n, q⟩
    from rfl, ← hs5_def] at hp5 hmext_spec
  have hs5_wf : Memory.WellFormed w s5 := by rw [hs5_def]; exact wellFormed_clientState _ hs4_wf hv5
  have hs5_inv : PatStateInv S P ord b s5 := hs4_inv.of_patPreserveExceptRange hp5
  have hs5_arr : PatStageArraysInv S P ord b c.stage s5 := patStageArrays_of_agree hs4_arr
    (fun a ha1 ha2 ↦ hp5.2.2.2.1 a
      (by simp only [n, patIsHeavyBase_addr, patFlatEnd_addr] at ha1 ⊢; omega)
      (by simp only [n, patQU_addr, patArr_addr] at ha2 ⊢; omega))
  have hs5_m_lt_d1 : ∀ m < d + 1, ∀ t < q,
      s5.mem (patMatch b d e n m + t) = s4.mem (patMatch b d e n m + t) := fun m hm t ht ↦
    hp5.2.2.2.2.1 m (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t
      (by dsimp only [n] at ht hq_le' ⊢; omega)
  -- Step 6: `emitPatBatchProg`
  have hs5_m1_le : ∀ t < q, s5.mem (patMatch b d e n 1 + t) ≤ n := fun t ht ↦ by
    rw [hs5_m_lt_d1 1 (by omega) t ht, hs4_m1_eq t ht]; exact hs2_m1_le t ht
  obtain ⟨hv6, hm6, hdvd6, hchunk6, hc6⟩ := emitPatBatchProg_spec (w := w) hd2
    ⟨b, n, q, c.stage⟩ (s := s5) hstd hq_le' hs5_inv.fr_pos (le_of_eq hs5_inv.fr_eq.symm)
    hs5_wf hfit_a hs5_m1_le
  obtain ⟨s6, hs6_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s5 (emitPatBatchProg d e ⟨b, n, q, c.stage⟩) := ⟨_, rfl⟩
  rw [← hs6_def] at hm6 hdvd6 hchunk6
  have hs6_wf : Memory.WellFormed w s6 := by rw [hs6_def]; exact wellFormed_clientState _ hs5_wf hv6
  have hs6_inv : PatStateInv S P ord b s6 := hs5_inv.of_agree_lt_flatEnd hm6.1 (fun a ha ↦
    hm6.2 a (Or.inl (by simp only [n, patFlatEnd_addr, patOut_addr] at ha ⊢; omega)))
  have hs6_arr : PatStageArraysInv S P ord b c.stage s6 := patStageArrays_of_agree hs5_arr
    (fun a _ ha2 ↦ hm6.2 a (Or.inl (by simp only [n, patQU_addr, patOut_addr] at ha2 ⊢; omega)))
  -- Exact per-pair equivalence between `emittedPatTuples` at `s5` and `decodedPairCopy`
  have hpair_dec : ∀ t (ht : t < q),
      (if patEmitPasses d e b n c.stage s5 t then
        [decodePointTuple P (List.ofFn (fun m : Fin (patCardOf d e) ↦
          s5.mem (patMatch b d e n m.1 + t) - 1))]
      else []) =
      decodedPairCopy S P ord c.stage (s1'.mem (patQU b d e n + t))
        (s1'.mem (patQW b d e n + t)) := fun t ht ↦
    patBatch_pair_decoded hd2 S hst1 hstd hs1_inv hs2_inv hs3_inv hs4_inv hs5_inv
      (hpair_props t ht) (hs2_qu t ht) (hs3_m1_eq t ht) (hs4_m0_eq t ht) (hs4_m1_eq t ht)
      (fun m hm ↦ hs5_m_lt_d1 m hm t ht) (hm1_spec t ht) (hm0_spec t ht)
      (fun v hv1 hvd ↦ hmsv_spec v hv1 hvd t ht) (fun l hl ↦ hmext_spec l hl t ht)
  -- Assemble final state, result, decoded list equality, valid history, and cost bound
  have hwork_st : (Memory.spec 0).clientState s1'
      (patBatchWorkProg d e S.extraAR ⟨b, n, q, c.stage⟩) = s6 := by
    rw [patBatchWorkProg_eq]
    rw [StateTransitionSpec.clientState_bind, ← hs2_def, StateTransitionSpec.clientState_bind,
      ← hs3_def, StateTransitionSpec.clientState_bind, ← hs4_def,
      StateTransitionSpec.clientState_bind, ← hs5_def, ← hs6_def]
  have hwork_val : (Memory.spec w).ValidHistory s1'
      ((Memory.spec w).clientHistory s1' (patBatchWorkProg d e S.extraAR ⟨b, n, q, c.stage⟩)) := by
    rw [patBatchWorkProg_eq]
    refine validHistory_bind_step hv2 ?_; rw [clientState_width, ← hs2_def]
    refine validHistory_bind_step hv3 ?_; rw [clientState_width, ← hs3_def]
    refine validHistory_bind_step hv4 ?_; rw [clientState_width, ← hs4_def]
    refine validHistory_bind_step hv5 ?_; rw [clientState_width, ← hs5_def]
    exact hv6
  have hwork_cost : memoryCost (patBatchWorkProg d e S.extraAR ⟨b, n, q, c.stage⟩) s1' ≤
      patCardOf d e * ((35 * d + 6) * n + 3 * d) + (5 * patCardOf d e + 2 * d + 2) * n + 1 := by
    rw [patBatchWorkProg_eq]
    rw [memoryCost_bind', ← hs2_def, memoryCost_bind', ← hs3_def, memoryCost_bind', ← hs4_def,
      memoryCost_bind', ← hs5_def]
    rw [S.extraAR_length] at hc5
    have hq_em : (5 * patCardOf d e + 2 * d + 2) * q ≤ (5 * patCardOf d e + 2 * d + 2) * n :=
      Nat.mul_le_mul_left _ hq_le
    have hcard_eq : patCardOf d e = 2 + (d - 1) + e := by simp only [patCardOf_val]; omega
    have hsum_lu :
        (35 * d + 6) * n + 3 * d + ((35 * d + 6) * n + 3 * d) +
          (d - 1) * ((35 * d + 6) * n + 3 * d) + e * ((35 * d + 6) * n + 3 * d) =
        patCardOf d e * ((35 * d + 6) * n + 3 * d) := by
      rw [hcard_eq]; ring
    simp only [lookupSimplexVertsProg_eq, lookupExtrasProg_eq, e, n] at *
    omega
  have hst_all : s' = s6 := by
    dsimp only [s']; rw [patBatchProg_eq, hb_c, hn_c]
    rw [StateTransitionSpec.clientState_bind, ← hs1'_def, StateTransitionSpec.clientState_bind]
    have hw' : (Memory.spec 0).clientState s1'
        (patBatchWorkProg d e S.extraAR ⟨b, P.length, q, c.stage⟩) = s6 := hwork_st
    dsimp only [gpArgs, gen, q] at hw' ⊢
    rw [hw']
    split_ifs <;> rfl
  have hres_all : c' = (if nextI < n then
      ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩
    else if c.stage < d then
      ⟨0, patOut b d e n, b, n, c.root, c.stage + 1, c.thresh * (c.root + 1), 1, 0, 0⟩
    else ⟨1, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩) := by
    dsimp only [c']; rw [patBatchProg_eq, hb_c, hn_c]
    rw [StateTransitionSpec.clientResult_bind, ← hs1'_def, StateTransitionSpec.clientResult_bind]
    split_ifs <;> rfl
  have hdec_batch : (chunkList (patCardOf d e) (outputList s6.mem (patOut b d e n))).map
      (decodePointTuple P) =
      batchPairs.flatMap (fun uw ↦ decodedPairCopy S P ord c.stage uw.1 uw.2) := by
    rw [hchunk6]
    rw [emittedPatTuples_eq]
    rw [List.map_flatMap]
    have hbp_range : batchPairs = (List.range q).map (fun t ↦
        (s1'.mem (patQU b d e n + t), s1'.mem (patQW b d e n + t))) := by
      dsimp only [batchPairs, s1]; rw [← hs1'_def]
      apply List.ext_getElem (by simp); intro t ht1 _; simp
    rw [hbp_range, List.flatMap_map]
    apply List.flatMap_congr
    intro t ht; rw [List.mem_range] at ht
    by_cases hp : patEmitPasses d e b n c.stage s5 t
    · have hpd := hpair_dec t ht
      dsimp only [e] at hp hpd ⊢
      simp only [hp, ↓reduceIte, List.map_cons, List.map_nil] at hpd ⊢
      exact hpd
    · have hpd := hpair_dec t ht
      dsimp only [e] at hp hpd ⊢
      simp only [hp, ↓reduceIte, List.map_nil] at hpd ⊢
      exact hpd
  refine ⟨?_, hres_all, by rw [hst_all]; exact hs6_inv, by rw [hst_all]; exact hs6_arr,
    by rw [hst_all]; exact hs6_wf, hni_le, hnj_le, hnj_rep, hnext_props, hq_le, hterm, hpairs,
    by rw [hst_all]; exact hdvd6, by rw [hst_all]; exact hdec_batch, ?_⟩
  · rw [patBatchProg_eq, hb_c, hn_c]
    refine validHistory_bind_step hv1 ?_; rw [clientState_width, clientResult_width, ← hs1'_def]
    refine validHistory_bind_step hwork_val ?_; rw [clientState_width]
    split_ifs <;> exact validHistory_pure w _ _
  · rw [patBatchProg_eq, hb_c, hn_c]
    rw [memoryCost_bind', ← hs1'_def, memoryCost_bind']
    have hw_st' : (Memory.spec 0).clientState s1'
        (patBatchWorkProg d e S.extraAR ⟨b, P.length, q, c.stage⟩) = s6 := hwork_st
    dsimp only [gpArgs, gen, nextI, nextJ, q] at hw_st' hwork_cost hc1 ⊢
    rw [hw_st']
    have hc_pure : memoryCost (if nextI < n then
          pure (⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩ : PatCursor)
        else if c.stage < d then
          pure (⟨0, patOut b d e n, b, n, c.root, c.stage + 1, c.thresh * (c.root + 1), 1, 0, 0⟩ :
            PatCursor)
        else
          pure (⟨1, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, nextI, nextJ⟩ :
            PatCursor)) s6 = 0 := by
      split_ifs <;> rfl
    dsimp only [gpArgs, gen, nextI, nextJ, n] at hc_pure
    rw [hc_pure, Nat.add_zero]
    have hexpand : patCardOf d e * ((35 * d + 6) * n + 3 * d) +
        (5 * patCardOf d e + 2 * d + 2) * n + 7 * (n + n) + 1 ≤
        ((35 * d + 12) * patCardOf d e + 2 * d + 16) * n + 3 * d * patCardOf d e + 2 := by
      have h1 : patCardOf d e * ((35 * d + 6) * n + 3 * d) +
          (5 * patCardOf d e + 2 * d + 2) * n + 7 * (n + n) + 1 =
          ((35 * d + 11) * patCardOf d e + 2 * d + 16) * n + 3 * d * patCardOf d e + 1 := by ring
      have h2 : (35 * d + 11) * patCardOf d e + 2 * d + 16 ≤
          (35 * d + 12) * patCardOf d e + 2 * d + 16 := by
        have := Nat.mul_le_mul_right (patCardOf d e) (show 35 * d + 11 ≤ 35 * d + 12 by omega)
        omega
      have h3 := Nat.mul_le_mul_right n h2
      omega
    dsimp only [e, n] at hwork_cost hc1 hexpand ⊢
    omega

end Papers.arxiv_2112_14980
