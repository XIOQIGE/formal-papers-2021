module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_10943.MonotoneProjection

/-!
# Jump-Partition Representation for Finite-Particle Elements of `L₂↑`

This module constructs the canonical ordered jump partition `0 = q₀ < q₁ < ... < qₙ = 1` and
strictly increasing value list `x₀ < x₁ < ... < xₙ₋₁` of `rightContVersion f` for any `f ∈ L₂↑`
with finite distinct-values count `♯f = n`, together with gap-constancy and interval-jump helpers
used in Section 2 (`lem:coalescing`) and Section 3 of `arXiv:2102.10943`.

## Main declarations

* `Papers.«arxiv-2102.10943».exists_jump_partition_of_distinctValuesCount_eq`
* `Papers.«arxiv-2102.10943».constOn_gaps_of_strict_jumps`
* `Papers.«arxiv-2102.10943».exists_jump_in_interval`

## Source correspondence

* `Konarovskyi.tex`, Section 2 (proof of `lem:coalescing`) and
  Section 3 (partition of `[0, 1)` for `♯ξ < ∞`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

/-- Canonical finite jump partition `0 = q₀ < q₁ < ... < qₙ = 1` and strictly increasing values
`x₀ < x₁ < ... < xₙ₋₁` of `rightContVersion f` when `f ∈ L₂↑` has `distinctValuesCount f = n`. -/
theorem exists_jump_partition_of_distinctValuesCount_eq {f : L2Unit} (hf : InL2Monotone f)
    {n : ℕ} (hn : distinctValuesCount f = n) :
    ∃ (_ : 0 < n) (x : Fin n → ℝ) (q : Fin (n + 1) → ℝ),
      StrictMono x ∧ StrictMono q ∧ q 0 = 0 ∧ q ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      (∀ k : Fin n, ∀ u ∈ Set.Ico (q k.castSucc) (q k.succ) ∩ Set.Ioo 0 1,
        rightContVersion f u = x k) ∧
      (∀ (k : Fin n) (_ : 0 < k.1),
        q k.castSucc ∈ Set.Ioo (0 : ℝ) 1 ∧
        rightContVersion f (q k.castSucc) = x k ∧
        ∀ u ∈ Set.Ioo (0 : ℝ) (q k.castSucc),
          rightContVersion f u < rightContVersion f (q k.castSucc)) := by
  classical
  have hn_pos : 0 < n := by
    have h1 := distinctValuesCount_pos f
    rw [hn] at h1
    exact Nat.one_le_cast.mp h1
  let φ := rightContVersion f
  let S : Set ℝ := φ '' Set.Ioo 0 1
  have hS_fin : S.Finite := by
    rw [← distinctValuesCount_ne_top_iff_finite, hn]
    exact ENat.natCast_ne_top n
  have hS_card : hS_fin.toFinset.card = n := by
    have henc : S.encard = n := by simpa [distinctValuesCount_def, S] using hn
    rw [hS_fin.encard_eq_coe_toFinset_card] at henc
    exact Nat.cast_injective henc
  let eFin : Fin n ≃o hS_fin.toFinset := hS_fin.toFinset.orderIsoOfFin hS_card
  let x : Fin n → ℝ := fun k ↦ (eFin k).1
  have hx_mono : StrictMono x := fun _ _ hk ↦ eFin.strictMono hk
  have hx_mem (k : Fin n) : x k ∈ S := hS_fin.mem_toFinset.mp (eFin k).2
  have hx_range : Set.range x = S := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩; exact hx_mem k
    · intro hy
      obtain ⟨k, hk⟩ := eFin.surjective ⟨y, hS_fin.mem_toFinset.mpr hy⟩
      exact ⟨k, congrArg Subtype.val hk⟩
  have hex_w (k : Fin n) : ∃ w ∈ Set.Ioo (0 : ℝ) 1, φ w = x k := hx_mem k
  choose w hw_mem hw_eq using hex_w
  let qFun (k : ℕ) : ℝ :=
    if k = 0 then 0
    else if hkn : k < n then sInf {u ∈ Set.Ioo (0 : ℝ) 1 | x ⟨k, hkn⟩ ≤ φ u}
    else 1
  let q : Fin (n + 1) → ℝ := fun k ↦ qFun k.1
  have hq_0 : q 0 = 0 := by simp [q, qFun]
  have hq_n : q ⟨n, Nat.lt_succ_self n⟩ = 1 := by simp [q, qFun, hn_pos.ne']
  have hq_mid {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
      qFun k = sInf {u ∈ Set.Ioo (0 : ℝ) 1 | x ⟨k, hkn⟩ ≤ φ u} := by
    simp [qFun, hk0.ne', hkn]
  have hq_prop {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
      qFun k ∈ Set.Ioo (0 : ℝ) 1 ∧ φ (qFun k) = x ⟨k, hkn⟩ := by
    let kprev : Fin n := ⟨k - 1, by omega⟩
    let kcur : Fin n := ⟨k, hkn⟩
    have hlt_x : x kprev < x kcur := hx_mono (by simp [kprev, kcur]; omega)
    let E := {u ∈ Set.Ioo (0 : ℝ) 1 | x kcur ≤ φ u}
    have hE_ne : E.Nonempty := ⟨w kcur, hw_mem kcur, (hw_eq kcur).ge⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ hu ↦ hu.1.1.le⟩
    have hcont := rightContinuousWithinAt_rightContVersion hf (hw_mem kprev)
    obtain ⟨δ, _, hball⟩ :=
      Metric.continuousWithinAt_iff.mp hcont ((x kcur - x kprev) / 2) (half_pos (sub_pos.mpr hlt_x))
    have hE_ge (u : ℝ) (hu : u ∈ E) : min (w kprev + δ) 1 ≤ u := by
      have hw_lt : w kprev < u := by
        by_contra hle
        have hu_le : u ≤ w kprev := not_lt.mp hle
        have hφ_le := monotoneOn_rightContVersion hf hu.1 (hw_mem kprev) hu_le
        have hwp : rightContVersion f (w kprev) = x kprev := hw_eq kprev
        rw [hwp] at hφ_le
        linarith [hu.2, hφ_le]
      rcases le_or_gt (min (w kprev + δ) 1) u with hge | hlt
      · exact hge
      · exfalso
        have hud : u < w kprev + δ := hlt.trans_le (min_le_left _ _)
        have hdist : dist u (w kprev) < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_lt)]; linarith
        have hdiff := hball hw_lt.le hdist
        have hwp : rightContVersion f (w kprev) = x kprev := hw_eq kprev
        rw [hwp, Real.dist_eq, abs_lt] at hdiff
        linarith [hu.2, hdiff.2]
    have hq_ge : min (w kprev + δ) 1 ≤ qFun k := by
      rw [hq_mid hk0 hkn]
      exact le_csInf hE_ne hE_ge
    have hq_pos : 0 < qFun k := by
      have h1 : 0 < min (w kprev + δ) 1 := lt_min (by linarith [(hw_mem kprev).1]) zero_lt_one
      exact h1.trans_le hq_ge
    have hq_le_w : qFun k ≤ w kcur := by
      rw [hq_mid hk0 hkn]
      exact csInf_le hE_bdd ⟨hw_mem kcur, (hw_eq kcur).ge⟩
    have hq_lt1 : qFun k < 1 := hq_le_w.trans_lt (hw_mem kcur).2
    have hq01 : qFun k ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_lt1⟩
    have hle1 : φ (qFun k) ≤ x kcur := by
      have h := monotoneOn_rightContVersion hf hq01 (hw_mem kcur) hq_le_w
      have hwc : rightContVersion f (w kcur) = x kcur := hw_eq kcur
      rwa [hwc] at h
    have hle2 : x kcur ≤ φ (qFun k) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont_q := rightContinuousWithinAt_rightContVersion hf hq01
      obtain ⟨η, _, hqball⟩ := Metric.continuousWithinAt_iff.mp hcont_q ε hε
      have hq_eq : qFun k = sInf E := hq_mid hk0 hkn
      have hlt_inf : sInf E < qFun k + η := by rw [← hq_eq]; linarith
      obtain ⟨u, huE, _⟩ := (csInf_lt_iff hE_bdd hE_ne).mp hlt_inf
      have hq_le_u : qFun k ≤ u := by rw [hq_eq]; exact csInf_le hE_bdd huE
      have hdist : dist u (qFun k) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq_le_u)]; linarith
      have hdiff := hqball hq_le_u hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [huE.2, hdiff.1]
    exact ⟨hq01, le_antisymm hle1 hle2⟩
  have hq_mono : StrictMono q := by
    intro i j hij
    change qFun i.1 < qFun j.1
    have hj0 : 0 < j.1 := Nat.zero_lt_of_lt hij
    by_cases hi0 : i.1 = 0
    · rw [hi0]; simp only [qFun, ↓reduceIte]
      by_cases hjn : j.1 < n
      · exact (hq_prop hj0 hjn).1.1
      · simp [hj0.ne', hjn]
    · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hin : i.1 < n := lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.2)
      by_cases hjn : j.1 < n
      · have hpi := hq_prop hi0' hin
        have hpj := hq_prop hj0 hjn
        have hx_lt : φ (qFun i.1) < φ (qFun j.1) := by
          rw [hpi.2, hpj.2]; exact hx_mono hij
        by_contra hge
        have hle := monotoneOn_rightContVersion hf hpj.1 hpi.1 (not_lt.mp hge)
        linarith
      · have hpi := hq_prop hi0' hin
        simp only [qFun, hj0.ne', hjn, ↓reduceDIte]
        exact hpi.1.2
  refine ⟨hn_pos, x, q, hx_mono, hq_mono, hq_0, hq_n, fun k u ⟨hu1, hu2⟩ ↦ ?_, fun k hk0 ↦ ?_⟩
  · have hu_mem : φ u ∈ S := ⟨u, hu2, rfl⟩
    rw [← hx_range] at hu_mem
    obtain ⟨m, hm⟩ := hu_mem
    have hm' : rightContVersion f u = x m := hm.symm
    rw [hm']
    congr 1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hkn : k.1 < n := k.2
      by_cases hk0 : k.1 = 0
      · exact absurd hlt (by simp [Fin.lt_def, hk0])
      · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        have hp := hq_prop hkpos hkn
        have hle := monotoneOn_rightContVersion hf hp.1 hu2 hu1.1
        have hp' : rightContVersion f (qFun k.1) = x k := hp.2
        rw [hp', hm'] at hle
        exact absurd (hx_mono hlt) (not_lt.mpr hle)
    · have hsucc_pos : 0 < k.1 + 1 := Nat.succ_pos k.1
      have hm_lt : k.1 + 1 ≤ m.1 := hgt
      have hsucc_lt : k.1 + 1 < n := lt_of_le_of_lt hm_lt m.2
      have hq_succ : q k.succ = sInf {v ∈ Set.Ioo (0 : ℝ) 1 | x ⟨k.1 + 1, hsucc_lt⟩ ≤ φ v} :=
        hq_mid hsucc_pos hsucc_lt
      have hle_x : x ⟨k.1 + 1, hsucc_lt⟩ ≤ φ u := by
        rw [← hm]; exact hx_mono.monotone hm_lt
      have hq_le_u : q k.succ ≤ u := by
        rw [hq_succ]
        exact csInf_le ⟨0, fun _ hv ↦ hv.1.1.le⟩ ⟨hu2, hle_x⟩
      exact absurd hu1.2 (not_lt.mpr hq_le_u)
  · have hkn : k.1 < n := k.2
    have hp := hq_prop hk0 hkn
    refine ⟨hp.1, hp.2, fun u hu ↦ ?_⟩
    have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hp.1.2⟩
    have hu_not : u ∉ {v ∈ Set.Ioo (0 : ℝ) 1 | x k ≤ φ v} := by
      intro hmem
      have hle : q k.castSucc ≤ u := by
        change qFun k.1 ≤ u
        rw [hq_mid hk0 hkn]
        exact csInf_le ⟨0, fun _ hv ↦ hv.1.1.le⟩ hmem
      linarith [hu.2]
    have hlt : φ u < x k := by
      by_contra hge
      exact hu_not ⟨hu01, not_lt.mp hge⟩
    exact hlt.trans_eq hp.2.symm

private lemma strictMono_eq_of_encard_eq {ψ : ℝ → ℝ} {n : ℕ}
    (hcard : (ψ '' Set.Ioo 0 1).encard = n) {z₁ z₂ : Fin n → ℝ} (hz₁ : StrictMono z₁)
    (hz₂ : StrictMono z₂) (hr₁ : Set.range z₁ ⊆ ψ '' Set.Ioo 0 1)
    (hr₂ : Set.range z₂ ⊆ ψ '' Set.Ioo 0 1) :
    z₁ = z₂ := by
  classical
  have hfin : (ψ '' Set.Ioo 0 1).Finite := by
    rw [← Set.encard_ne_top_iff, hcard]; exact ENat.natCast_ne_top n
  have hfc : hfin.toFinset.card = n := by
    have h1 := hfin.encard_eq_coe_toFinset_card
    rw [hcard] at h1
    exact Nat.cast_injective h1.symm
  let s := hfin.toFinset
  have hs_eq (z : Fin n → ℝ) (hz : StrictMono z) (hr : Set.range z ⊆ ψ '' Set.Ioo 0 1) :
      Finset.univ.image z = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact hfin.mem_toFinset.mpr (hr ⟨k, rfl⟩)
    · rw [Finset.card_image_of_injective Finset.univ hz.injective, Finset.card_fin, hfc]
  have hsub (z : Fin n → ℝ) (hz : StrictMono z) (hr : Set.range z ⊆ ψ '' Set.Ioo 0 1) (i : Fin n) :
      z i = (s.orderIsoOfFin hfc i).1 := by
    have hs1 : Finset.univ.image z = s := hs_eq z hz hr
    have h1 : StrictMono (fun k ↦ (s.orderIsoOfFin hfc k).1) :=
      fun _ _ hab ↦ (s.orderIsoOfFin hfc).strictMono hab
    have h2 : Set.range z = Set.range (fun k ↦ (s.orderIsoOfFin hfc k).1) := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        have hy : z k ∈ s := hs1 ▸ Finset.mem_image_of_mem z (Finset.mem_univ k)
        obtain ⟨m, hm⟩ := (s.orderIsoOfFin hfc).surjective ⟨z k, hy⟩
        exact ⟨m, congrArg Subtype.val hm⟩
      · rintro ⟨m, rfl⟩
        have hm : (s.orderIsoOfFin hfc m).1 ∈ Finset.univ.image z := by
          rw [hs1]; exact (s.orderIsoOfFin hfc m).2
        simpa using hm
    exact congrFun ((hz.range_inj_of_wellFoundedLT h1).mp h2) i
  ext i
  exact (hsub z₁ hz₁ hr₁ i).trans (hsub z₂ hz₂ hr₂ i).symm

/-- Given `m` separated jump intervals `(u j, v j)` for a monotone function `ψ` taking `m + 1`
distinct values on `(0, 1)`, `ψ` is constant between consecutive jumps and on the two outer
intervals `(0, u₀)` and `[v_{m-1}, 1)`. -/
theorem constOn_gaps_of_strict_jumps {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Set.Ioo 0 1))
    {n m : ℕ} (hm_pos : 0 < m) (hmn : m + 1 = n)
    (hcard : (ψ '' Set.Ioo 0 1).encard = n)
    (u v : Fin m → ℝ) (h0 : ∀ j, 0 < u j) (h1 : ∀ j, v j < 1)
    (huv : ∀ j, u j < v j) (hord : ∀ {j₁ j₂ : Fin m}, j₁ < j₂ → v j₁ < u j₂)
    (hjump : ∀ j, ψ (u j) < ψ (v j)) :
    (∀ j : Fin m, ∀ hsucc : j.1 + 1 < m,
      ψ (v j) = ψ (u ⟨j.1 + 1, hsucc⟩)) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ψ (u ⟨0, hm_pos⟩) ≤ ψ x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (u ⟨0, hm_pos⟩), ψ x = ψ (u ⟨0, hm_pos⟩)) ∧
    (∀ x ∈ Set.Ico (v ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩) 1,
      ψ x = ψ (v ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)) := by
  subst hmn
  have hu01 (j : Fin m) : u j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨h0 j, (huv j).trans (h1 j)⟩
  have hv01 (j : Fin m) : v j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(h0 j).trans (huv j), h1 j⟩
  let zR : Fin (m + 1) → ℝ := fun k ↦
    if hk : k.1 = 0 then ψ (u ⟨0, hm_pos⟩)
    else ψ (v ⟨k.1 - 1, by omega⟩)
  let zL : Fin (m + 1) → ℝ := fun k ↦
    if hk : k.1 < m then ψ (u ⟨k.1, hk⟩)
    else ψ (v ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)
  have hzR_mono : StrictMono zR := by
    intro a b hab
    have hb0 : b.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hab)
    have hbp : 0 < b.1 := Nat.pos_of_ne_zero hb0
    let jb : Fin m := ⟨b.1 - 1, by omega⟩
    have hbz : zR b = ψ (v jb) := dite_eq_right hb0
    rw [hbz]
    by_cases ha0 : a.1 = 0
    · have haz : zR a = ψ (u ⟨0, hm_pos⟩) := dite_eq_left ha0
      rw [haz]
      by_cases hjb0 : jb.1 = 0
      · have : jb = ⟨0, hm_pos⟩ := Fin.ext hjb0
        rw [this]; exact hjump _
      · have h0lt : (⟨0, hm_pos⟩ : Fin m) < jb := Nat.pos_of_ne_zero hjb0
        exact (hjump _).trans_le
          (hmono (hv01 _) (hv01 _) ((hord h0lt).trans (huv jb)).le)
    · have hap : 0 < a.1 := Nat.pos_of_ne_zero ha0
      let ja : Fin m := ⟨a.1 - 1, by omega⟩
      have haz : zR a = ψ (v ja) := dite_eq_right ha0
      rw [haz]
      have hja_jb : ja < jb := by
        simp only [Fin.lt_def, ja, jb]
        exact Nat.sub_lt_sub_right (Nat.succ_le_of_lt hap) hab
      exact (hmono (hv01 ja) (hu01 jb) (hord hja_jb).le).trans_lt (hjump jb)
  have hzL_mono : StrictMono zL := by
    intro a b hab
    have ham : a.1 < m := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)
    let ja : Fin m := ⟨a.1, ham⟩
    have haz : zL a = ψ (u ja) := dite_eq_left ham
    rw [haz]
    by_cases hbm : b.1 < m
    · let jb : Fin m := ⟨b.1, hbm⟩
      have hbz : zL b = ψ (u jb) := dite_eq_left hbm
      rw [hbz]
      exact (hjump ja).trans_le (hmono (hv01 ja) (hu01 jb) (hord hab).le)
    · let jl : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
      have hbz : zL b = ψ (v jl) := dite_eq_right hbm
      rw [hbz]
      rcases eq_or_lt_of_le (show a.1 ≤ m - 1 by omega) with ha_eq | ha_lt
      · have : ja = jl := Fin.ext ha_eq
        rw [this]; exact hjump jl
      · have hja_jl : ja < jl := ha_lt
        exact (hmono (hu01 ja) (hu01 jl)
          ((huv ja).trans (hord hja_jl)).le).trans_lt (hjump jl)
  have hzR_range : Set.range zR ⊆ ψ '' Set.Ioo 0 1 := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.1 = 0
    · simp only [zR, hk, ↓reduceDIte]; exact ⟨u ⟨0, hm_pos⟩, hu01 _, rfl⟩
    · simp only [zR, hk, ↓reduceDIte]; exact ⟨v _, hv01 _, rfl⟩
  have hzL_range : Set.range zL ⊆ ψ '' Set.Ioo 0 1 := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.1 < m
    · simp only [zL, hk, ↓reduceDIte]; exact ⟨u _, hu01 _, rfl⟩
    · simp only [zL, hk, ↓reduceDIte]; exact ⟨v _, hv01 _, rfl⟩
  have hz_eq : zR = zL := strictMono_eq_of_encard_eq hcard hzR_mono hzL_mono hzR_range hzL_range
  have hS_sub : ψ '' Set.Ioo 0 1 ⊆ Set.range zR := by
    have hfin : (ψ '' Set.Ioo 0 1).Finite := by
      rw [← Set.encard_ne_top_iff, hcard]; exact ENat.natCast_ne_top (m + 1)
    have hfc : hfin.toFinset.card = m + 1 := by
      have h1 := hfin.encard_eq_coe_toFinset_card
      rw [hcard] at h1
      exact Nat.cast_injective h1.symm
    have himg : Finset.univ.image zR = hfin.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact hfin.mem_toFinset.mpr (hzR_range ⟨k, rfl⟩)
      · rw [Finset.card_image_of_injective Finset.univ hzR_mono.injective, Finset.card_fin, hfc]
    intro y hy
    have hy' : y ∈ Finset.univ.image zR := himg ▸ hfin.mem_toFinset.mpr hy
    simpa using hy'
  refine ⟨fun j hsucc ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hk := congrFun hz_eq ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩
    have hk0 : (⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ : Fin (m + 1)).1 ≠ 0 := by simp
    simpa [zR, zL, hk0, hsucc] using hk
  · obtain ⟨k, hk⟩ := hS_sub ⟨x, hx, rfl⟩
    have h0eq : zR 0 = ψ (u ⟨0, hm_pos⟩) := by simp [zR]
    rw [← hk, ← h0eq]
    exact hzR_mono.monotone (Fin.zero_le k)
  · have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ((huv _).trans (h1 _))⟩
    obtain ⟨k, hk⟩ := hS_sub ⟨x, hx01, rfl⟩
    have hle_u : ψ x ≤ zR 0 := by
      have h0eq : zR 0 = ψ (u ⟨0, hm_pos⟩) := by simp [zR]
      rw [h0eq]
      exact hmono hx01 (hu01 _) hx.2.le
    have hk0 : k = 0 := by
      by_contra hne
      have hlt : zR 0 < zR k := hzR_mono (Fin.pos_of_ne_zero hne)
      rw [hk] at hlt
      linarith
    rw [← hk, hk0]
    simp [zR]
  · have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(h0 _).trans ((huv _).trans_le hx.1), hx.2⟩
    obtain ⟨k, hk⟩ := hS_sub ⟨x, hx01, rfl⟩
    have hge_v : zR ⟨m, Nat.lt_succ_self m⟩ ≤ ψ x := by
      have hmeq : zR ⟨m, Nat.lt_succ_self m⟩ = ψ (v ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩) := by
        simp [zR, hm_pos.ne']
      rw [hmeq]
      exact hmono (hv01 _) hx01 hx.1
    have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := by
      by_contra hne
      have hlt_k : k < ⟨m, Nat.lt_succ_self m⟩ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
        (fun h ↦ hne (Fin.ext h))
      have hlt : zR k < zR ⟨m, Nat.lt_succ_self m⟩ := hzR_mono hlt_k
      rw [hk] at hlt
      linarith
    rw [← hk, hkm]
    simp [zR, hm_pos.ne']

/-- If `⟪f, testStep a b⟫_ℝ > 0` for `f ∈ L₂↑`, then `rightContVersion f` has a strict jump
inside `(a, b)`. -/
theorem exists_jump_in_interval {f : L2Monotone} {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb1 : b < 1) (hpos : 0 < ⟪f.1, testStep a b⟫_ℝ) :
    ∃ u v : ℝ, u ∈ Set.Ioo a b ∧ v ∈ Set.Ioo a b ∧ u < v ∧
      rightContVersion f.1 u < rightContVersion f.1 v := by
  let m := (a + b) / 2
  have hm_mem : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm01 : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hm_mem.1, hm_mem.2.trans hb1⟩
  have hnot_const : ¬ ∀ x ∈ Set.Ioo a b, rightContVersion f.1 x = rightContVersion f.1 m := by
    intro hc
    have hzero : projCLM f.1 (testStep a b) = 0 :=
      projCLM_testStep_eq_zero_of_constOn ha0.le hab.le hb1.le ⟨_, hc⟩
    have hinner0 : ⟪f.1, testStep a b⟫_ℝ = 0 := by
      rw [← projCLM_self f.2, inner_projCLM_left, hzero, inner_zero_right]
    exact hpos.ne' hinner0
  push Not at hnot_const
  obtain ⟨x, hx, hne⟩ := hnot_const
  have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans hx.1, hx.2.trans hb1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hxm : x < m := by
      by_contra hge
      have hle := monotoneOn_rightContVersion f.2 hm01 hx01 (not_lt.mp hge)
      linarith
    exact ⟨x, m, hx, hm_mem, hxm, hlt⟩
  · have hmx : m < x := by
      by_contra hge
      have hle := monotoneOn_rightContVersion f.2 hx01 hm01 (not_lt.mp hge)
      linarith
    exact ⟨m, x, hm_mem, hx, hmx, hgt⟩

end Papers.arxiv_2102_10943
