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

public import Papers.arxiv_2104_03999.ZigzagChain

import PaperLib.Topology.PL.Interval
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Density of $\tilde{\mathcal{F}}_0(\mathbb{R})$ (`arXiv:2104.03999`)

Proof of Lemma 12: every continuous lift `Fhat` of a surjective circle map can be uniformly
approximated with the same degree by a lift `Ftilde ∈ InTildeF0`.

## Main declarations

- `Papers.arxiv_2104_03999.dense_inTildeF0`: Lemma 12 ($\tilde{\mathcal{F}}_0(\mathbb{R})$
  is dense in $\tilde{\mathcal{F}}(\mathbb{R})$, preserving lift degree).

## Source correspondence

- `main.tex`:
  - Section 3.2 (Lemma 12).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped unitInterval ENNReal Topology

section LemmaL7DenseInTildeF0

private noncomputable def l7Skel {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ)
    (v₀ t₁ v₁ t₂ v₂ : ℝ) (d : ℤ) (k : ℕ) : ℝ × ℝ :=
  if k = 0 then (0, v₀)
  else if k = 1 then (t₁, v₁)
  else if h : k < 2 * N + 4 then (p ⟨k - 2, by omega⟩, v_p ⟨k - 2, by omega⟩)
  else if k = 2 * N + 4 then (t₂, v₂)
  else (1, v₀ + d)

private lemma l7Skel_zero {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ) (v₀ t₁ v₁ t₂ v₂ : ℝ) (d : ℤ) :
    l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d 0 = (0, v₀) := rfl

private lemma l7Skel_one {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ) (v₀ t₁ v₁ t₂ v₂ : ℝ) (d : ℤ) :
    l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d 1 = (t₁, v₁) := rfl

private lemma l7Skel_mid {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ) (v₀ t₁ v₁ t₂ v₂ : ℝ) (d : ℤ)
    {k : ℕ} (hk2 : 2 ≤ k) (hklt : k < 2 * N + 4) :
    l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d k = (p ⟨k - 2, by omega⟩, v_p ⟨k - 2, by omega⟩) := by
  dsimp only [l7Skel]
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, hklt, ↓reduceIte, ↓reduceDIte]

private lemma l7Skel_penult {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ) (v₀ t₁ v₁ t₂ v₂ : ℝ) (d : ℤ) :
    l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d (2 * N + 4) = (t₂, v₂) := by
  dsimp only [l7Skel]
  simp only [show 2 * N + 4 ≠ 0 by omega, show 2 * N + 4 ≠ 1 by omega,
    show ¬ 2 * N + 4 < 2 * N + 4 by omega, ↓reduceIte, ↓reduceDIte]

private lemma l7Skel_last {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ) (v₀ t₁ v₁ t₂ v₂ : ℝ) (d : ℤ) :
    l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d (2 * N + 5) = (1, v₀ + d) := by
  dsimp only [l7Skel]
  simp only [show 2 * N + 5 ≠ 0 by omega, show 2 * N + 5 ≠ 1 by omega,
    show ¬ 2 * N + 5 < 2 * N + 4 by omega, show 2 * N + 5 ≠ 2 * N + 4 by omega,
    ↓reduceIte, ↓reduceDIte]

private lemma l7_choose_v0 (y₀ ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (Z_bad : Finset UnitAddCircle) :
    ∃ v₀ : ℝ, (v₀ : UnitAddCircle) ∉ Z_bad ∧ |v₀ - y₀| < ε₀ / 32 := by
  let K₀ : ℕ := Z_bad.card + 1
  let step₀ : ℝ := (ε₀ / 16) / K₀
  have hstep₀ : 0 < step₀ := by positivity
  let u₀ : Fin K₀ → ℝ := fun k ↦ y₀ - ε₀ / 32 + ((k.val : ℝ) + 1 / 2) * step₀
  have hu₀_mem (k : Fin K₀) : u₀ k ∈ Set.Ioo (y₀ - ε₀ / 32) (y₀ + ε₀ / 32) := by
    dsimp only [u₀]; constructor
    · nlinarith [show (0 : ℝ) ≤ (k.val : ℝ) by positivity]
    · have h1 : (k.val : ℝ) + 1 ≤ (K₀ : ℝ) := by exact_mod_cast k.isLt
      have h2 : ((k.val : ℝ) + 1 / 2) * step₀ < ε₀ / 16 := by
        dsimp only [step₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
  have hu₀_inj : Function.Injective (fun k : Fin K₀ ↦ (u₀ k : UnitAddCircle)) := by
    intro i j hij
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (u₀ i) (u₀ j)).mp hij
    have habs : |u₀ i - u₀ j| < ε₀ / 16 := abs_lt.mpr
      ⟨by linarith [(hu₀_mem i).1, (hu₀_mem j).2], by linarith [(hu₀_mem i).2, (hu₀_mem j).1]⟩
    have hlt1 : |u₀ i - u₀ j| < (1 : ℝ) := by linarith
    have hm0 : m = 0 := by
      have : (-1 : ℤ) < m := by exact_mod_cast (by linarith [(abs_lt.mp hlt1).1] : (-1 : ℝ) < m)
      have : m < (1 : ℤ) := by exact_mod_cast (by linarith [(abs_lt.mp hlt1).2] : (m : ℝ) < 1)
      omega
    subst hm0
    have hcast := mul_right_cancel₀ hstep₀.ne' (by
      dsimp [u₀] at hm; linarith : ((i.val : ℝ) + 1 / 2) * step₀ = ((j.val : ℝ) + 1 / 2) * step₀)
    exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = j.val))
  have hcard : Z_bad.card < (Finset.univ.image fun k : Fin K₀ ↦ (u₀ k : UnitAddCircle)).card := by
    rw [Finset.card_image_of_injective _ hu₀_inj, Finset.card_fin]; omega
  obtain ⟨z₀, hz₀_im, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hz₀_im
  exact ⟨u₀ k₀, hz₀_not, abs_lt.mpr ⟨by linarith [(hu₀_mem k₀).1], by linarith [(hu₀_mem k₀).2]⟩⟩

private lemma l7_near_avoid {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ)
    (v₀ t₁ t₂ m₀ r₀ : ℝ) (d : ℤ) (Z_bad : Finset UnitAddCircle)
    (hZ_def : Z_bad = insert 0 (Finset.univ.image fun i ↦ (v_p i : UnitAddCircle)))
    (hr₀_le : ∀ z ∈ Z_bad, r₀ ≤ dist (v₀ : UnitAddCircle) z)
    (ht₁_pos : 0 < t₁ * m₀) (ht₁_r0 : t₁ * m₀ < r₀ / 2) (ht₁_18 : t₁ * m₀ < 1 / 8)
    (ht₂_pos : 0 < (1 - t₂) * m₀) (ht₂_r0 : (1 - t₂) * m₀ < r₀ / 2) (ht₂_18 : (1 - t₂) * m₀ < 1 / 8)
    (y : ℝ)
    (hy : (0 ≤ y - v₀ ∧ y - v₀ < t₁ * m₀) ∨ (0 < (v₀ + d) - y ∧ (v₀ + d) - y < (1 - t₂) * m₀)) :
    let v₁ := v₀ + t₁ * m₀; let v₂ := v₀ + d - (1 - t₂) * m₀
    let sk := l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d
    let S₀ : Finset ℝ := insert 0
      ((Finset.univ.image fun k : Fin (2 * N + 4) ↦ (sk (k.val + 1)).2).image Int.fract)
    Int.fract y ∉ (S₀ : Set ℝ) := by
  intro v₁ v₂ sk S₀ hyS
  have hdist_r0 : dist (v₀ : UnitAddCircle) (y : UnitAddCircle) < r₀ := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [dist_eq_norm, ← AddCircle.coe_sub]
      refine (UnitAddCircle.norm_coe_le_abs_add_int (v₀ - y) 0).trans_lt ?_
      rw [Int.cast_zero, add_zero, abs_sub_comm, abs_of_nonneg h1]; linarith
    · rw [← UnitAddCircle.coe_add_int v₀ d, dist_eq_norm, ← AddCircle.coe_sub]
      refine (UnitAddCircle.norm_coe_le_abs_add_int (v₀ + d - y) 0).trans_lt ?_
      rw [Int.cast_zero, add_zero, abs_of_pos h1]; linarith
  have hcoe_fract (a : ℝ) : ((Int.fract a : ℝ) : UnitAddCircle) = (a : UnitAddCircle) :=
    UnitAddCircle.coe_sub_int a ⌊a⌋
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hyS) with hy0 | hy'
  · have hyz : (y : UnitAddCircle) = 0 := by rw [← hcoe_fract y, hy0]; simp
    exact (hr₀_le 0 (hZ_def ▸ Finset.mem_insert_self _ _)).not_gt (hyz ▸ hdist_r0)
  · obtain ⟨u, hu_mem, hufr⟩ := Finset.mem_image.mp hy'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu_mem
    have hyeq : (y : UnitAddCircle) = ((sk (k.val + 1)).2 : UnitAddCircle) := by
      rw [← hcoe_fract y, ← hufr, hcoe_fract]
    dsimp only [sk] at hyeq
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [show k.val + 1 = 1 by omega, l7Skel_one] at hyeq
      obtain ⟨n, hn⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y v₁).mp hyeq
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (-1 : ℤ) < n ∧ n < 0 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n),
          by exact_mod_cast (by linarith : (n : ℝ) < 0)⟩; omega
      · have : (d - 1 : ℤ) < n ∧ n < d :=
          ⟨by exact_mod_cast (by push_cast; linarith : ((d - 1 : ℤ) : ℝ) < n),
           by exact_mod_cast (by linarith : (n : ℝ) < d)⟩; omega
    · rcases eq_or_ne k.val (2 * N + 3) with hk3 | hk3
      · rw [show k.val + 1 = 2 * N + 4 by omega, l7Skel_penult] at hyeq
        obtain ⟨n, hn⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y v₂).mp hyeq
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : (-d : ℤ) < n ∧ n < -d + 1 :=
            ⟨by exact_mod_cast (by push_cast; linarith : ((-d : ℤ) : ℝ) < n),
             by exact_mod_cast (by push_cast; linarith : (n : ℝ) < (-d + 1 : ℤ))⟩; omega
        · have : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n),
            by exact_mod_cast (by linarith : (n : ℝ) < 1)⟩; omega
      · rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := k.val + 1) (by omega) (by omega)] at hyeq
        have hzbad : (y : UnitAddCircle) ∈ Z_bad :=
          hyeq ▸ hZ_def ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact (hr₀_le _ hzbad).not_gt hdist_r0

private lemma affine_mem_uIoo {a b x ya yb m : ℝ} (hx : x ∈ Set.Ioo a b) (hm : m ≠ 0)
    (hyb : yb = ya + m * (b - a)) {y : ℝ} (hy : y = ya + m * (x - a)) :
    y ∈ Set.uIoo ya yb := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · rw [Set.uIoo_of_gt (by nlinarith [hx.1, hx.2])]
    exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
  · rw [Set.uIoo_of_lt (by nlinarith [hx.1, hx.2])]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

private lemma l7_build_model {S₀_fin : Finset ℝ} (h0_S0 : (0 : ℝ) ∈ (S₀_fin : Set ℝ))
    {L : List (ℝ × ℝ)} {v₀ t₁ v₁ t₂ v₂ m₀ : ℝ} {d : ℤ}
    (hL3 : 3 ≤ L.length) (hL0 : L[0] = (0, v₀)) (hL1 : L[1] = (t₁, v₁))
    (hLm2 : L[L.length - 2] = (t₂, v₂)) (hLm1 : L[L.length - 1] = (1, v₀ + d))
    (hv1 : v₁ = v₀ + t₁ * m₀) (hv2 : v₂ = v₀ + d - (1 - t₂) * m₀) (hm₀ : 0 < m₀)
    (ht1_Ioo : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht2_Ioo : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hv₀_avoid : Int.fract v₀ ∉ (S₀_fin : Set ℝ))
    (hLch : L.IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ p.2 ≠ q.2))
    (hLedge : ∀ i (hi : i + 1 < L.length),
      ∀ y ∈ Set.uIoo L[i].2 L[i + 1].2, Int.fract y ∉ (S₀_fin : Set ℝ))
    (hLtrip : ∀ i (hi : i + 2 < L.length),
      L[i + 1].1 ∈ qPiSet ∧ Int.fract L[i + 1].2 ∈ (S₀_fin : Set ℝ) ∧
        segSlope L[i] L[i + 1] ≠ segSlope L[i + 1] L[i + 2])
    (hS0_hit : ∀ y ∈ (S₀_fin : Set ℝ), y = 0 ∨ ∃ i, ∃ hi : i + 2 < L.length,
        Int.fract L[i + 1].2 = y ∧ segSlope L[i] L[i + 1] * segSlope L[i + 1] L[i + 2] < 0) :
    ∃ (M : ℕ) (w z : Fin (M + 2) → ℝ) (hMlen : L.length = M + 2),
      Order.IsStrictIntervalSubdivision w 0 1 ∧
      (∀ j : Fin (M + 2), w j = (L[j.val]'(by omega)).1 ∧ z j = (L[j.val]'(by omega)).2) ∧
      let Ftilde := periodicLiftExt (TauCeti.polygonalInterp w z) d
      IsPiecewiseAffineLift Ftilde ∧
      nonDiffSet Ftilde ∩ Set.Icc (0 : ℝ) 1 =
        {x ∈ Set.Ico (0 : ℝ) 1 | liftRep Ftilde x ∈
          {0} ∪ liftRep Ftilde '' (turningSet Ftilde ∩ Set.Icc (0 : ℝ) 1)} ∧
      nonDiffSet Ftilde ∩ Set.Icc (0 : ℝ) 1 ⊆ qPiSet := by
  obtain ⟨M, hMlen⟩ : ∃ M : ℕ, L.length = M + 2 := ⟨L.length - 2, by omega⟩
  let nd (j : Fin (M + 2)) : ℝ × ℝ := L[j.val]'(by omega)
  let w : Fin (M + 2) → ℝ := fun j ↦ (nd j).1
  let z : Fin (M + 2) → ℝ := fun j ↦ (nd j).2
  have hLpair : L.Pairwise (fun p q : ℝ × ℝ ↦ p.1 < q.1) :=
    (hLch.imp fun {_ _} h ↦ h.1).pairwise
  have hw_strict : StrictMono w := fun i j hij ↦
    (List.pairwise_iff_getElem.mp hLpair) i.val j.val (by omega) (by omega) hij
  have hnd0 : nd 0 = (0, v₀) := hL0
  have hnd1 : nd ⟨1, by omega⟩ = (t₁, v₁) := hL1
  have hndM : nd (Fin.last M).castSucc = (t₂, v₂) := by simpa [nd, hMlen] using hLm2
  have hndlast : nd (Fin.last (M + 1)) = (1, v₀ + d) := by simpa [nd, hMlen] using hLm1
  have hw0 : w 0 = 0 := by dsimp [w]; rw [hnd0]
  have hw1 : w 1 = t₁ := by
    have h1 : (1 : Fin (M + 2)) = ⟨1, by omega⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < M + 2)])
    dsimp [w]; rw [h1, hnd1]
  have hwM : w (Fin.last M).castSucc = t₂ := by dsimp [w]; rw [hndM]
  have hwlast : w (Fin.last (M + 1)) = 1 := by dsimp [w]; rw [hndlast]
  have hw_sub : Order.IsStrictIntervalSubdivision w 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hw_strict, hw0, hwlast⟩
  let g : ℝ → ℝ := TauCeti.polygonalInterp w z
  let Ftilde : ℝ → ℝ := periodicLiftExt g d
  have hg0 : g 0 = v₀ := by
    dsimp only [g]; rw [← hw0, TauCeti.polygonalInterp_node hw_strict z 0]; dsimp [z]; rw [hnd0]
  have hg1 : g 1 = v₀ + d := by
    dsimp only [g]; rw [← hwlast, TauCeti.polygonalInterp_node hw_strict z (Fin.last (M + 1))]
    dsimp [z]; rw [hndlast]
  have hg_deg : g 1 = g 0 + d := by rw [hg0, hg1]
  let m : Fin (M + 1) → ℝ := fun k ↦ segSlope (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))
  have hm_ne : ∀ k : Fin (M + 1), m k ≠ 0 := fun k ↦ by
    have hk := hLch.getElem k.val (by omega)
    dsimp only [m]; rw [segSlope_def]
    exact div_ne_zero (sub_ne_zero.mpr hk.2.symm) (sub_ne_zero.mpr hk.1.ne')
  have hg_aff : ∀ k : Fin (M + 1), ∀ x ∈ Set.Icc (w k.castSucc) (w k.succ),
      g x = g (w k.castSucc) + m k * (x - w k.castSucc) := fun k x hx ↦ by
    dsimp only [g]
    rw [TauCeti.polygonalInterp_eq_secantAffineMap hw_strict z k hx,
      TauCeti.polygonalInterp_node hw_strict z k.castSucc,
      TauCeti.secantAffineMap_apply, smul_eq_mul]
    dsimp only [w, z, nd, m]; rw [segSlope_def]; simp only [Fin.val_castSucc, Fin.val_succ]; ring
  have hFt_aff : ∀ k : Fin (M + 1), ∀ x ∈ Set.Icc (w k.castSucc) (w k.succ),
      Ftilde x = Ftilde (w k.castSucc) + m k * (x - w k.castSucc) := fun k x hx ↦ by
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hw_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hx.1,
       hx.2.trans (hw_sub.isIntervalSubdivision.mem_Icc k.succ).2⟩
    dsimp only [Ftilde]
    rw [periodicLiftExt_eq_of_mem_Icc hg_deg hx01,
      periodicLiftExt_eq_of_mem_Icc hg_deg (hw_sub.isIntervalSubdivision.mem_Icc k.castSucc)]
    exact hg_aff k x hx
  have hFt_pa : IsPiecewiseAffineLift Ftilde :=
    isPiecewiseAffineLift_periodicLiftExt hw_sub hm_ne
      (TauCeti.continuous_polygonalInterp hw_strict z).continuousOn hg_deg hg_aff
  have hm0_eq : m 0 = m₀ := by
    dsimp only [m]; simp only [Fin.val_zero, zero_add]; rw [hL0, hL1, segSlope_def, hv1]
    field_simp [ht1_Ioo.1.ne']; ring
  have hmM_eq : m (Fin.last M) = m₀ := by
    dsimp only [m]; simp only [Fin.val_last]
    rw [show L[M]'(by omega) = (t₂, v₂) by simpa [show M = L.length - 2 by omega] using hLm2,
      show L[M + 1]'(by omega) = (1, v₀ + d) by
        simpa [show M + 1 = L.length - 1 by omega] using hLm1, segSlope_def, hv2]
    field_simp [sub_ne_zero.mpr ht2_Ioo.2.ne']; ring
  have h01_diff := differentiableAt_periodicLiftExt_zero_one ht1_Ioo.1 ht1_Ioo.2 ht2_Ioo.1 ht2_Ioo.2
    hg_deg (fun t ht ↦ by simpa [hw0, hm0_eq] using hg_aff 0 t (by simpa [hw0, hw1] using ht))
    (fun t ht ↦ by
      have h := hg_aff (Fin.last M) t (by rwa [hwM, Fin.succ_last, hwlast])
      have hgt2 : g t₂ = g 1 + m₀ * (t₂ - 1) := by
        rw [hg1]; dsimp only [g]
        nth_rw 1 [← hwM]; rw [TauCeti.polygonalInterp_node hw_strict z (Fin.last M).castSucc]
        dsimp only [z]; rw [hndM, hv2]; ring
      rw [hwM, hmM_eq, hgt2] at h; linarith)
  have hopen_diff : ∀ k : Fin (M + 1), ∀ x ∈ Set.Ioo (w k.castSucc) (w k.succ),
      DifferentiableAt ℝ Ftilde x ∧ deriv Ftilde x = m k := fun k x hx ↦
    differentiableAt_and_deriv_of_affine_Ioo hx fun t ht ↦ hFt_aff k t (Ioo_subset_Icc_self ht)
  have hnode_prop : ∀ i (hi : i + 2 < L.length),
      let x₀ := L[i + 1].1
      x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ∈ qPiSet ∧ ¬ DifferentiableAt ℝ Ftilde x₀ := fun i hi ↦ by
    dsimp only; let kL : Fin (M + 1) := ⟨i, by omega⟩; let kR : Fin (M + 1) := ⟨i + 1, by omega⟩
    have hwx : w kL.succ = L[i + 1].1 := rfl
    have hwx2 : w kR.castSucc = L[i + 1].1 := rfl
    obtain ⟨hqPi, _, hms_ne⟩ := hLtrip i hi
    have hx01 : L[i + 1].1 ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [w, nd, hw0, hwlast] using (⟨hw_strict (Fin.lt_def.mpr (by simp)),
        hw_strict (Fin.lt_def.mpr (by simp; omega))⟩ :
        w ⟨i + 1, by omega⟩ ∈ Set.Ioo (w 0) (w (Fin.last (M + 1))))
    exact ⟨hx01, hqPi, not_differentiableAt_of_two_slopes (hwx ▸ hw_strict kL.castSucc_lt_succ)
      (hwx2 ▸ hw_strict kR.castSucc_lt_succ) hms_ne (fun t ht ↦ hFt_aff kL t (hwx ▸ ht))
      (fun t ht ↦ hFt_aff kR t (hwx2 ▸ ht))⟩
  have hnd_char : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (¬ DifferentiableAt ℝ Ftilde x) ↔ ∃ i, ∃ (_ : i + 2 < L.length), x = L[i + 1].1 := by
    intro x hx01; constructor
    · intro hxnd
      have hx0 : x ≠ 0 := fun h0 ↦ hxnd (h0 ▸ h01_diff.1.1)
      have hx1 : x ≠ 1 := fun h1 ↦ hxnd (h1 ▸ h01_diff.2.1)
      obtain ⟨k, hkx, _⟩ :=
        hw_sub.isIntervalSubdivision.existsUnique_mem_Ico ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1⟩
      have hxk : x = w k.castSucc := by
        by_contra hne; exact hxnd (hopen_diff k x ⟨lt_of_le_of_ne hkx.1 (Ne.symm hne), hkx.2⟩).1
      have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦
        hx0 (by rw [hxk, h0, Fin.castSucc_zero, hw0])
      exact ⟨k.val - 1, by omega, by rw [hxk]; dsimp [w, nd]; congr 2; omega⟩
    · rintro ⟨i, hi, rfl⟩; exact (hnode_prop i hi).2.2
  have hlrep_node : ∀ i (hi : i + 2 < L.length),
      liftRep Ftilde L[i + 1].1 = Int.fract L[i + 1].2 := fun i hi ↦ by
    let jj : Fin (M + 2) := ⟨i + 1, by omega⟩
    rw [liftRep_def]; change Int.fract (Ftilde (w jj)) = Int.fract (z jj)
    dsimp only [Ftilde]
    rw [periodicLiftExt_eq_of_mem_Icc hg_deg (Ioo_subset_Icc_self (hnode_prop i hi).1)]
    dsimp only [g]; rw [TauCeti.polygonalInterp_node hw_strict z jj]
  have hS_eq :
      ({0} ∪ liftRep Ftilde '' (turningSet Ftilde ∩ Set.Icc (0 : ℝ) 1)) = (S₀_fin : Set ℝ) := by
    ext y; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_inter_iff,
      mem_turningSet_iff, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨x, ⟨hxextr, hx01⟩, rfl⟩)
      · exact h0_S0
      · have hxnd : ¬ DifferentiableAt ℝ Ftilde x := fun hdiff ↦ by
          by_cases hx0 : x = 0
          · exact hm₀.ne' ((hx0 ▸ h01_diff.1.2).symm.trans hxextr.deriv_eq_zero)
          · by_cases hx1 : x = 1
            · exact hm₀.ne' ((hx1 ▸ h01_diff.2.2).symm.trans hxextr.deriv_eq_zero)
            · obtain ⟨k, hkx, _⟩ := hw_sub.isIntervalSubdivision.existsUnique_mem_Ico
                ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1⟩
              by_cases hxk : x = w k.castSucc
              · have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦
                  hx0 (by rw [hxk, h0, Fin.castSucc_zero, hw0])
                exact (hnode_prop (k.val - 1) (by omega)).2.2
                  ((show L[k.val - 1 + 1].1 = x by rw [hxk]; dsimp [w, nd]; congr 2; omega) ▸ hdiff)
              · exact hm_ne k ((hopen_diff k x
                  ⟨lt_of_le_of_ne hkx.1 (Ne.symm hxk), hkx.2⟩).2.symm.trans hxextr.deriv_eq_zero)
        obtain ⟨i, hi, rfl⟩ := (hnd_char x hx01).mp hxnd
        rw [hlrep_node i hi]; exact (hLtrip i hi).2.1
    · intro hyS
      rcases hS0_hit y hyS with rfl | ⟨i, hi, hy_eq, hneg⟩
      · exact Or.inl rfl
      · let kL : Fin (M + 1) := ⟨i, by omega⟩; let kR : Fin (M + 1) := ⟨i + 1, by omega⟩
        have hwx : w kL.succ = L[i + 1].1 := rfl
        have hwx2 : w kR.castSucc = L[i + 1].1 := rfl
        exact Or.inr ⟨L[i + 1].1,
          ⟨isLocalExtr_of_opposite_slopes (hwx ▸ hw_strict kL.castSucc_lt_succ)
            (hwx2 ▸ hw_strict kR.castSucc_lt_succ) hneg
            (fun t ht ↦ hFt_aff kL t (hwx ▸ ht)) (fun t ht ↦ hFt_aff kR t (hwx2 ▸ ht)),
            Ioo_subset_Icc_self (hnode_prop i hi).1⟩, (hlrep_node i hi).trans hy_eq⟩
  have hnd_eq : nonDiffSet Ftilde ∩ Set.Icc (0 : ℝ) 1 =
      {x ∈ Set.Ico (0 : ℝ) 1 | liftRep Ftilde x ∈ {0} ∪
        liftRep Ftilde '' (turningSet Ftilde ∩ Set.Icc (0 : ℝ) 1)} := by
    ext x; simp only [Set.mem_inter_iff, mem_nonDiffSet_iff, Set.mem_ofPred_eq, hS_eq]
    constructor
    · rintro ⟨hxnd, hx01⟩; obtain ⟨i, hi, rfl⟩ := (hnd_char x hx01).mp hxnd
      exact ⟨Ioo_subset_Ico_self (hnode_prop i hi).1, (hlrep_node i hi) ▸ (hLtrip i hi).2.1⟩
    · rintro ⟨hx01, hxS⟩
      obtain ⟨k, hkx, _⟩ := hw_sub.isIntervalSubdivision.existsUnique_mem_Ico hx01
      have hnot_open : ¬ x ∈ Set.Ioo (w k.castSucc) (w k.succ) := fun hxIoo ↦ by
        have hz0 : z k.castSucc = L[k.val].2 := rfl
        have hz1 : z k.succ = L[k.val + 1].2 := by simp [z, nd]
        have h1 : g x = L[k.val].2 + m k * (x - w k.castSucc) := by
          have haff := hg_aff k x (Ioo_subset_Icc_self hxIoo)
          dsimp only [g] at haff ⊢
          rwa [TauCeti.polygonalInterp_node hw_strict z k.castSucc, hz0] at haff
        have h2 : L[k.val + 1].2 = L[k.val].2 + m k * (w k.succ - w k.castSucc) := by
          have haff := hg_aff k (w k.succ) ⟨(hw_sub.apply_castSucc_lt_succ k).le, le_rfl⟩
          dsimp only [g] at haff
          rwa [TauCeti.polygonalInterp_node hw_strict z k.succ,
            TauCeti.polygonalInterp_node hw_strict z k.castSucc, hz1, hz0] at haff
        have hgx : g x ∈ Set.uIoo L[k.val].2 L[k.val + 1].2 :=
          affine_mem_uIoo hxIoo (hm_ne k) h2 h1
        have hlrep : liftRep Ftilde x = Int.fract (g x) := by
          rw [liftRep_def]; dsimp only [Ftilde]
          rw [periodicLiftExt_eq_of_mem_Icc hg_deg (Ico_subset_Icc_self hx01)]
        exact hLedge k.val (by omega) (g x) hgx (hlrep ▸ hxS)
      have hxk : x = w k.castSucc := le_antisymm (not_lt.mp fun hlt ↦ hnot_open ⟨hlt, hkx.2⟩) hkx.1
      have hkpos : 0 < k.val := by
        by_contra h0
        have hk0 : k.val = 0 := by omega
        have hx0 : x = 0 := by
          rw [hxk, show k = 0 from Fin.ext (by simp [hk0]), Fin.castSucc_zero, hw0]
        rw [hx0, liftRep_def] at hxS; dsimp only [Ftilde] at hxS
        rw [periodicLiftExt_eq_of_mem_Ico g d ⟨le_rfl, zero_lt_one⟩, hg0] at hxS
        exact hv₀_avoid hxS
      exact ⟨(hnd_char x (Ico_subset_Icc_self hx01)).mpr
        ⟨k.val - 1, by omega, by rw [hxk]; dsimp [w, nd]; congr 2; omega⟩, Ico_subset_Icc_self hx01⟩
  exact ⟨M, w, z, hMlen, hw_sub, fun _ ↦ ⟨rfl, rfl⟩, hFt_pa, hnd_eq,
    fun x ⟨hxnd, hx01⟩ ↦
      let ⟨i, hi, hx⟩ := (hnd_char x hx01).mp (mem_nonDiffSet_iff.mp hxnd)
      hx ▸ (hnode_prop i hi).2.1⟩

private lemma l7_parity_grid {N : ℕ} {p : Fin (2 * N + 2) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hp_strict : StrictMono p) (hp0_d : p 0 < δ / 2)
    (hplast_d : 1 - p (Fin.last (2 * N + 1)) < δ / 2)
    (hp_mesh : ∀ i : Fin (2 * N + 1), p i.succ - p i.castSucc < δ / 2)
    (b : ℕ) (hb : b < 2) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i : Fin (2 * N + 2), i.val % 2 = b ∧ |u - p i| < δ := by
  have hp1_d : p ⟨1, by omega⟩ < δ := by
    have h := hp_mesh 0
    rw [Fin.castSucc_zero] at h
    rw [show (⟨1, by omega⟩ : Fin (2 * N + 2)) = (0 : Fin (2 * N + 1)).succ from Fin.ext (by simp)]
    linarith [hp0_d]
  have hp2N_d : 1 - p ⟨2 * N, by omega⟩ < δ := by
    have h := hp_mesh (Fin.last (2 * N)); rw [Fin.succ_last] at h
    rw [show (⟨2 * N, by omega⟩ : Fin (2 * N + 2)) = (Fin.last (2 * N)).castSucc from
      Fin.ext (by simp)]
    linarith [hplast_d]
  rcases le_or_gt u (p 0) with hu0 | hu0
  · rcases Nat.eq_zero_or_pos b with rfl | hb1
    · exact ⟨0, by simp, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [hu.1, hp0_d]⟩
    · obtain rfl : b = 1 := by omega
      have hlt := hp_strict (Fin.lt_def.mpr (by simp) : (0 : Fin (2 * N + 2)) < ⟨1, by omega⟩)
      exact ⟨⟨1, by omega⟩, by simp, by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [hu.1, hp1_d]⟩
  · rcases le_or_gt (p (Fin.last (2 * N + 1))) u with hul | hul
    · rcases Nat.eq_zero_or_pos b with rfl | hb1
      · have hle := hp_strict.monotone (Fin.le_iff_val_le_val.mpr (by simp : 2 * N ≤ 2 * N + 1) :
          (⟨2 * N, by omega⟩ : Fin (2 * N + 2)) ≤ Fin.last (2 * N + 1))
        exact ⟨⟨2 * N, by omega⟩, by simp, by
          rw [abs_of_nonneg (by linarith)]; linarith [hu.2, hp2N_d]⟩
      · obtain rfl : b = 1 := by omega
        exact ⟨Fin.last (2 * N + 1), by simp, by
          rw [abs_of_nonneg (sub_nonneg.mpr hul)]; linarith [hu.2, hplast_d]⟩
    · have hsub : Order.IsStrictIntervalSubdivision p (p 0) (p (Fin.last (2 * N + 1))) :=
        Order.isStrictIntervalSubdivision_iff.mpr ⟨hp_strict, rfl, rfl⟩
      obtain ⟨i, hi, _⟩ := hsub.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hu0, hul.le⟩
      by_cases hmod : i.val % 2 = b
      · exact ⟨i.castSucc, by simpa using hmod,
          by rw [abs_of_pos (sub_pos.mpr hi.1)]; linarith [hi.2, hp_mesh i]⟩
      · exact ⟨i.succ, by simp; omega,
          by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi.2)]; linarith [hi.1, hp_mesh i]⟩

private lemma l7_sk_step {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ)
    (v₀ t₁ v₁ t₂ v₂ m₀ : ℝ) (d : ℤ) (hp_strict : StrictMono p)
    (ht₁_Ioo : t₁ ∈ Set.Ioo 0 (p 0)) (ht₂_Ioo : t₂ ∈ Set.Ioo (p (Fin.last (2 * N + 1))) 1)
    (hv1 : v₁ = v₀ + t₁ * m₀) (hv2 : v₂ = v₀ + d - (1 - t₂) * m₀)
    (ht₁m₀_pos : 0 < t₁ * m₀) (ht₂m₀_pos : 0 < (1 - t₂) * m₀)
    (hvp_step : ∀ i : Fin (2 * N + 1),
      if i.val % 2 = 0 then v_p i.castSucc < v_p i.succ else v_p i.succ < v_p i.castSucc)
    (hvp0_lt : v_p 0 < v₀) (hvd_lt : v₀ + d < v_p (Fin.last (2 * N + 1)))
    (k : ℕ) (hk : k ≤ 2 * N + 4) :
    let skel := l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d
    let pos : ℕ → Bool := fun j ↦ decide (j % 2 = 0)
    (skel k).1 < (skel (k + 1)).1 ∧
      if pos k then (skel k).2 < (skel (k + 1)).2 else (skel (k + 1)).2 < (skel k).2 := by
  dsimp only
  rcases eq_or_ne k 0 with rfl | hk0; · simp [l7Skel_zero, l7Skel_one, ht₁_Ioo.1, hv1, ht₁m₀_pos]
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [l7Skel_one, l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := 2) (by omega) (by omega)]
    simp only [show ¬ 1 % 2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (⟨2 - 2, by omega⟩ : Fin (2 * N + 2)) = 0 from rfl]
    exact ⟨ht₁_Ioo.2, by linarith⟩
  rcases Nat.lt_trichotomy k (2 * N + 3) with hklt | rfl | hkgt
  · rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := k + 1) (by omega) (by omega),
      l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := k) (by omega) (by omega)]
    have hst := hvp_step ⟨k - 2, by omega⟩
    have hfi : (⟨k + 1 - 2, by omega⟩ : Fin (2 * N + 2)) =
        (⟨k - 2, by omega⟩ : Fin (2 * N + 1)).succ := Fin.ext (by simp; omega)
    refine ⟨hp_strict (Fin.mk_lt_mk.mpr (by omega)), ?_⟩; rw [hfi]
    by_cases hke : k % 2 = 0
    · simpa [hke, show (k - 2) % 2 = 0 by omega] using hst
    · simpa [hke, show (k - 2) % 2 ≠ 0 by omega] using hst
  · rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := 2 * N + 3) (by omega) (by omega),
      show l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d (2 * N + 3 + 1) = (t₂, v₂) from l7Skel_penult ..,
      show (⟨2 * N + 3 - 2, by omega⟩ : Fin (2 * N + 2)) = Fin.last (2 * N + 1) from
        Fin.ext (by simp)]
    simp only [show ¬ (2 * N + 3) % 2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ht₂_Ioo.1, by linarith⟩
  · obtain rfl : k = 2 * N + 4 := by omega
    rw [l7Skel_penult, l7Skel_last]
    simp only [show (2 * N + 4) % 2 = 0 by omega, decide_true, ↓reduceIte]
    exact ⟨ht₂_Ioo.2, by linarith⟩

private lemma l7_sk_val {N : ℕ} (Fhat : ℝ → ℝ) {ε₀ δ : ℝ} (hδpos : 0 < δ)
    (hδ_bound : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → |u - v| < δ →
      |Fhat u - Fhat v| < ε₀ / 16)
    {p : Fin (2 * N + 2) → ℝ} (hp0_d : p 0 < δ / 2)
    (hplast_d : 1 - p (Fin.last (2 * N + 1)) < δ / 2)
    (hp_Icc : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {v₀ t₁ v₁ t₂ v₂ m₀ : ℝ} {d : ℤ}
    (hFhat1 : Fhat 1 = Fhat 0 + d) (hv₀_near : |v₀ - Fhat 0| < ε₀ / 32)
    (ht₁_Ioo : t₁ ∈ Set.Ioo 0 (p 0)) (ht₁_1 : t₁ < 1)
    (ht₂_0 : 0 < t₂) (ht₂_Ioo : t₂ ∈ Set.Ioo (p (Fin.last (2 * N + 1))) 1)
    (hv1 : v₁ = v₀ + t₁ * m₀) (hv2 : v₂ = v₀ + d - (1 - t₂) * m₀)
    (ht₁m₀_pos : 0 < t₁ * m₀) (ht₂m₀_pos : 0 < (1 - t₂) * m₀)
    (hm₀_eps : m₀ ≤ ε₀ / 32) (hε₀_pos : 0 < ε₀) (q : ℕ) (hq : q ≤ 2 * N + 5) :
    let v_p : Fin (2 * N + 2) → ℝ :=
      fun i ↦ Fhat (p i) + if i.val % 2 = 0 then -(ε₀ / 8) else ε₀ / 8
    let sk := l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d
    (sk q).1 ∈ Set.Icc (0 : ℝ) 1 ∧ |(sk q).2 - Fhat (sk q).1| ≤ ε₀ / 8 := by
  dsimp only
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨⟨le_rfl, zero_le_one⟩, hv₀_near.le.trans (by linarith)⟩
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [l7Skel_one]
    have hF01 := hδ_bound t₁ 0 ⟨ht₁_Ioo.1.le, ht₁_1.le⟩ ⟨le_rfl, zero_le_one⟩ (by
      rw [sub_zero, abs_of_pos ht₁_Ioo.1]; exact (ht₁_Ioo.2.trans hp0_d).trans (half_lt_self hδpos))
    have hv10 : |v₁ - v₀| < ε₀ / 32 := by
      rw [hv1, add_sub_cancel_left, abs_of_pos ht₁m₀_pos]; nlinarith [ht₁_Ioo.1]
    exact ⟨⟨ht₁_Ioo.1.le, ht₁_1.le⟩, by
      linarith [abs_sub_le v₁ v₀ (Fhat 0), abs_sub_le v₁ (Fhat 0) (Fhat t₁),
        abs_sub_comm (Fhat t₁) (Fhat 0)]⟩
  rcases Nat.lt_trichotomy q (2 * N + 4) with hqlt | rfl | hqgt
  · rw [l7Skel_mid p _ v₀ t₁ v₁ t₂ v₂ d (k := q) (by omega) hqlt]
    exact ⟨hp_Icc _, by split_ifs <;> simp [abs_of_pos (by positivity : 0 < ε₀ / 8)]⟩
  · rw [l7Skel_penult]
    have hF21 := hδ_bound t₂ 1 ⟨ht₂_0.le, ht₂_Ioo.2.le⟩ ⟨zero_le_one, le_rfl⟩ (by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₂_Ioo.2)]
      exact (show 1 - t₂ < δ / 2 by linarith [ht₂_Ioo.1]).trans (half_lt_self hδpos))
    have hv2d : |v₂ - (v₀ + d)| < ε₀ / 32 := by
      rw [hv2, sub_sub_cancel_left, abs_neg, abs_of_pos ht₂m₀_pos]; nlinarith [ht₂_Ioo.2]
    have hv0d : |(v₀ + d) - Fhat 1| < ε₀ / 32 := by
      simpa [hFhat1, add_sub_add_right_eq_sub] using hv₀_near
    exact ⟨⟨ht₂_0.le, ht₂_Ioo.2.le⟩, by
      linarith [abs_sub_le v₂ (v₀ + d) (Fhat 1), abs_sub_le v₂ (Fhat 1) (Fhat t₂),
        abs_sub_comm (Fhat t₂) (Fhat 1)]⟩
  · obtain rfl : q = 2 * N + 5 := by omega
    rw [l7Skel_last]
    exact ⟨⟨zero_le_one, le_rfl⟩,
      by rw [hFhat1, add_sub_add_right_eq_sub]; exact hv₀_near.le.trans (by linarith)⟩

private lemma l7_sk_mesh {N : ℕ} (p v_p : Fin (2 * N + 2) → ℝ) {δ v₀ t₁ v₁ t₂ v₂ : ℝ} {d : ℤ}
    (hp0_d : p 0 < δ / 2) (hplast_d : 1 - p (Fin.last (2 * N + 1)) < δ / 2)
    (hp_mesh : ∀ i : Fin (2 * N + 1), p i.succ - p i.castSucc < δ / 2)
    (ht₁_Ioo : t₁ ∈ Set.Ioo 0 (p 0)) (ht₂_Ioo : t₂ ∈ Set.Ioo (p (Fin.last (2 * N + 1))) 1)
    (r : ℕ) (hr : r ≤ 2 * N + 4) :
    (l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d (r + 1)).1 - (l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d r).1 < δ / 2 := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp [l7Skel_zero, l7Skel_one, ht₁_Ioo.2.trans hp0_d]
  rcases eq_or_ne r 1 with rfl | hr1
  · rw [l7Skel_one, l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := 2) (by omega) (by omega),
      show (⟨1 + 1 - 2, by omega⟩ : Fin (2 * N + 2)) = 0 from Fin.ext (by simp)]
    linarith [ht₁_Ioo.1, hp0_d]
  rcases Nat.lt_trichotomy r (2 * N + 3) with hrlt | rfl | hrgt
  · rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := r + 1) (by omega) (by omega),
      l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := r) (by omega) (by omega),
      show (⟨r + 1 - 2, by omega⟩ : Fin (2 * N + 2)) =
        (⟨r - 2, by omega⟩ : Fin (2 * N + 1)).succ from Fin.ext (by simp; omega),
      show (⟨r - 2, by omega⟩ : Fin (2 * N + 2)) =
        (⟨r - 2, by omega⟩ : Fin (2 * N + 1)).castSucc from rfl]
    exact hp_mesh ⟨r - 2, by omega⟩
  · rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := 2 * N + 3) (by omega) (by omega),
      show l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d (2 * N + 3 + 1) = (t₂, v₂) from l7Skel_penult ..,
      show (⟨2 * N + 3 - 2, by omega⟩ : Fin (2 * N + 2)) = Fin.last (2 * N + 1) from
        Fin.ext (by simp)]
    linarith [ht₂_Ioo.2, hplast_d]
  · obtain rfl : r = 2 * N + 4 := by omega
    rw [l7Skel_penult, l7Skel_last]; linarith [ht₂_Ioo.1, hplast_d]

private lemma l7_approx_Icc {N M : ℕ} (Fhat : ℝ → ℝ) {ε₀ δ : ℝ}
    (hε₀_pos : 0 < ε₀) (hδpos : 0 < δ)
    (hδ_bound : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → |u - v| < δ →
      |Fhat u - Fhat v| < ε₀ / 16)
    (sk : ℕ → ℝ × ℝ) (hsk_val : ∀ q ≤ 2 * N + 5, (sk q).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      |(sk q).2 - Fhat (sk q).1| ≤ ε₀ / 8)
    (hsk_mesh : ∀ r ≤ 2 * N + 4, (sk (r + 1)).1 - (sk r).1 < δ / 2)
    {L : List (ℝ × ℝ)} {w z : Fin (M + 2) → ℝ} {d : ℤ}
    (hMlen : L.length = M + 2) (hw_sub : Order.IsStrictIntervalSubdivision w 0 1)
    (hwz : ∀ j : Fin (M + 2), w j = (L[j.val]'(by omega)).1 ∧ z j = (L[j.val]'(by omega)).2)
    (hLedge : ∀ i (hi : i + 1 < L.length), ∃ r ≤ 2 * N + 4,
      L[i].1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧ L[i + 1].1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
      L[i].2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2 ∧ L[i + 1].2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2)
    (hg_deg : TauCeti.polygonalInterp w z 1 = TauCeti.polygonalInterp w z 0 + d)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Fhat x - periodicLiftExt (TauCeti.polygonalInterp w z) d x| < ε₀ / 2 := by
  have hx_cov := hx
  rw [← hw_sub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos M)] at hx_cov
  obtain ⟨k, hkx⟩ := Set.mem_iUnion.mp hx_cov
  obtain ⟨r, hr, hL1x, hL2x, hL1y, hL2y⟩ := hLedge k.val (by omega)
  have hx_sk : x ∈ Set.Icc (sk r).1 (sk (r + 1)).1 := by
    rw [(hwz k.castSucc).1, (hwz k.succ).1] at hkx
    exact ⟨hL1x.1.trans hkx.1, hkx.2.trans hL2x.2⟩
  have hm := (hsk_mesh r hr).trans (half_lt_self hδpos)
  have h1 := hsk_val r (by omega); have h2 := hsk_val (r + 1) (by omega)
  have hF1 := hδ_bound x (sk r).1 hx h1.1
    (by rw [abs_of_nonneg (sub_nonneg.mpr hx_sk.1)]; linarith [hx_sk.2])
  have hF2 := hδ_bound x (sk (r + 1)).1 hx h2.1
    (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx_sk.2)]; linarith [hx_sk.1])
  have hFx_a : |Fhat x - (sk r).2| < ε₀ / 4 := by
    linarith [abs_sub_le (Fhat x) (Fhat (sk r).1) (sk r).2, abs_sub_comm (sk r).2 (Fhat (sk r).1)]
  have hFx_b : |Fhat x - (sk (r + 1)).2| < ε₀ / 4 := by
    linarith [abs_sub_le (Fhat x) (Fhat (sk (r + 1)).1) (sk (r + 1)).2,
      abs_sub_comm (sk (r + 1)).2 (Fhat (sk (r + 1)).1)]
  have hFt_val : periodicLiftExt (TauCeti.polygonalInterp w z) d x ∈
      Set.uIcc (sk r).2 (sk (r + 1)).2 := by
    rw [periodicLiftExt_eq_of_mem_Icc hg_deg hx]
    have him : TauCeti.polygonalInterp w z x ∈
        TauCeti.polygonalInterp w z '' Set.Icc (w k.castSucc) (w k.succ) := ⟨x, hkx, rfl⟩
    rw [TauCeti.image_polygonalInterp_Icc hw_sub.strictMono z k, affineSegment_eq_segment,
      segment_eq_uIcc, (hwz k.castSucc).2, (hwz k.succ).2] at him
    exact Set.uIcc_subset_uIcc hL1y hL2y him
  rcases Set.mem_uIcc.mp hFt_val with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
    · rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hFx_a).1, (abs_lt.mp hFx_a).2,
        (abs_lt.mp hFx_b).1, (abs_lt.mp hFx_b).2]

/-- Lemma 12: $\tilde{\mathcal{F}}_0(\mathbb{R})$ is dense in $\tilde{\mathcal{F}}(\mathbb{R})$,
preserving the lift degree (`Ftilde (x + 1) - Ftilde x = Fhat (x + 1) - Fhat x`). -/
theorem dense_inTildeF0 (Fhat : ℝ → ℝ) (hFhat : IsOntoCircleLift Fhat) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ftilde : ℝ → ℝ, InTildeF0 Ftilde ∧ (∀ x : ℝ, |Fhat x - Ftilde x| < ε) ∧
      (∀ x : ℝ, Ftilde (x + 1) - Ftilde x = Fhat (x + 1) - Fhat x) := by
  classical
  obtain ⟨fhat, hlift, hsurj⟩ := isOntoCircleLift_iff.mp hFhat
  have hcont : Continuous Fhat := hlift.continuous_lift
  let d : ℤ := circleLiftDegree Fhat
  have hdeg : ∀ x : ℝ, Fhat (x + 1) = Fhat x + d := hlift.map_add_one_eq_add_degree
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε one_pos
  obtain ⟨x_min, hx_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
  obtain ⟨x_max, hx_max, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
  have hspan : 1 ≤ Fhat x_max - Fhat x_min := by
    by_contra! hlt
    let y : ℝ := (Fhat x_max + Fhat x_min + 1) / 2
    obtain ⟨z, hz⟩ := hsurj (y : UnitAddCircle)
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      let h := (AddCircle.equivIco (1 : ℝ) 0 z).2; ⟨h.1, (by simpa using h.2 : x < 1).le⟩
    have hcoe : (Fhat x : UnitAddCircle) = (y : UnitAddCircle) := by
      rw [hlift.semiconj x]; simpa [x, AddCircle.coe_equivIco] using hz
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (Fhat x) y).mp hcoe
    have hlo : Fhat x_min ≤ Fhat x := hmin hx01
    have hhi : Fhat x ≤ Fhat x_max := hmax hx01
    have : (-1 : ℤ) < k ∧ k < 0 := ⟨by exact_mod_cast (by dsimp [y] at hk; linarith : (-1 : ℝ) < k),
      by exact_mod_cast (by dsimp [y] at hk; linarith : (k : ℝ) < 0)⟩
    omega
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn) (ε₀ / 16) (by positivity)
  have hδ_bound : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 → |u - v| < δ →
      |Fhat u - Fhat v| < ε₀ / 16 := fun u v hu hv huv ↦
    Real.dist_eq (Fhat u) (Fhat v) ▸ hδ u hu v hv (by rwa [Real.dist_eq])
  obtain ⟨N, p, _, hp_strict, hp_qPi, hp0, hplast, hp0_d, hplast_d, hp_mesh⟩ :=
    exists_qPiSet_grid δ hδpos
  let v_p : Fin (2 * N + 2) → ℝ :=
    fun i ↦ Fhat (p i) + if i.val % 2 = 0 then -(ε₀ / 8) else ε₀ / 8
  let Z_bad : Finset UnitAddCircle := insert 0 (Finset.univ.image fun i ↦ (v_p i : UnitAddCircle))
  obtain ⟨v₀, hv₀_coe, hv₀_near⟩ := l7_choose_v0 (Fhat 0) ε₀ hε₀_pos (min_le_right _ _) Z_bad
  have hZne : Z_bad.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let r₀ : ℝ := Z_bad.inf' hZne fun z ↦ dist (v₀ : UnitAddCircle) z
  have hr₀_pos : 0 < r₀ :=
    (Finset.lt_inf'_iff hZne).mpr fun z hz ↦ dist_pos.mpr fun heq ↦ hv₀_coe (heq ▸ hz)
  have hr₀_le : ∀ z ∈ Z_bad, r₀ ≤ dist (v₀ : UnitAddCircle) z := fun z hz ↦ Finset.inf'_le _ hz
  let m₀ : ℝ := min (r₀ / 2) (min (ε₀ / 32) (1 / 8))
  have hm₀_pos : 0 < m₀ := lt_min (half_pos hr₀_pos) (lt_min (by positivity) (by norm_num))
  obtain ⟨t₁, ht₁_Ioo, ht₁_q, _⟩ := exists_qPiSet_mem_Ioo_avoiding hp0 ∅
  obtain ⟨t₂, ht₂_Ioo, ht₂_q, _⟩ := exists_qPiSet_mem_Ioo_avoiding hplast ∅
  let v₁ : ℝ := v₀ + t₁ * m₀
  let v₂ : ℝ := v₀ + d - (1 - t₂) * m₀
  have hp_Icc (i : Fin (2 * N + 2)) : p i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp0.le.trans (hp_strict.monotone (Fin.zero_le i)),
     (hp_strict.monotone (Fin.le_last i)).trans hplast.le⟩
  have ht₁_1 : t₁ < 1 := ht₁_Ioo.2.trans ((hp_strict.monotone (Fin.zero_le _)).trans_lt hplast)
  have ht₂_0 : 0 < t₂ := (hp0.trans_le (hp_strict.monotone (Fin.zero_le _))).trans ht₂_Ioo.1
  have ht₁m₀_pos : 0 < t₁ * m₀ := mul_pos ht₁_Ioo.1 hm₀_pos
  have ht₂m₀_pos : 0 < (1 - t₂) * m₀ := mul_pos (sub_pos.mpr ht₂_Ioo.2) hm₀_pos
  have hm₀_r0 : m₀ ≤ r₀ / 2 := min_le_left _ _
  have hm₀_eps : m₀ ≤ ε₀ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hm₀_18 : m₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let skel := l7Skel p v_p v₀ t₁ v₁ t₂ v₂ d
  let S₀_fin : Finset ℝ := insert 0
    ((Finset.univ.image fun k : Fin (2 * N + 4) ↦ (skel (k.val + 1)).2).image Int.fract)
  have hS₀_Ico : ∀ s ∈ S₀_fin, s ∈ Set.Ico (0 : ℝ) 1 := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    exacts [⟨le_rfl, zero_lt_one⟩, let ⟨y, _, hy⟩ := Finset.mem_image.mp hs'
      hy ▸ ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
  have hvp_step (i : Fin (2 * N + 1)) :
      if i.val % 2 = 0 then v_p i.castSucc < v_p i.succ else v_p i.succ < v_p i.castSucc := by
    have hF_d := abs_lt.mp (hδ_bound _ _ (hp_Icc _) (hp_Icc _) (by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hp_strict i.castSucc_lt_succ))]
      exact (hp_mesh i).trans (half_lt_self hδpos)))
    dsimp only [v_p]
    by_cases hev : i.val % 2 = 0
    · have hodd : i.succ.val % 2 = 1 := by simp; omega
      simp only [hev, ↓reduceIte, show i.castSucc.val % 2 = 0 from hev, hodd, Nat.one_ne_zero]
      linarith [hF_d.1]
    · have hev' : i.succ.val % 2 = 0 := by simp; omega
      simp only [hev, ↓reduceIte, show i.castSucc.val % 2 ≠ 0 from hev, hev']; linarith [hF_d.2]
  have hvp0_lt : v_p 0 < v₀ := by
    have hF0 := abs_lt.mp (hδ_bound (p 0) 0 (hp_Icc 0) ⟨le_rfl, zero_le_one⟩
      (by rw [sub_zero, abs_of_pos hp0]; exact hp0_d.trans (half_lt_self hδpos)))
    simp only [v_p, Fin.val_zero, Nat.zero_mod, ↓reduceIte]; linarith [(abs_lt.mp hv₀_near).1]
  have hFhat1 : Fhat 1 = Fhat 0 + d := by simpa using hdeg 0
  have hvd_lt : v₀ + d < v_p (Fin.last (2 * N + 1)) := by
    have hF1 := abs_lt.mp (hδ_bound (p (Fin.last (2 * N + 1))) 1 (hp_Icc _) ⟨zero_le_one, le_rfl⟩
      (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hplast)]
          exact hplast_d.trans (half_lt_self hδpos)))
    simp only [v_p, Fin.val_last, show (2 * N + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    linarith [(abs_lt.mp hv₀_near).2]
  let pos : ℕ → Bool := fun k ↦ decide (k % 2 = 0)
  have hsk_step : ∀ k ≤ 2 * N + 4, (skel k).1 < (skel (k + 1)).1 ∧
      if pos k then (skel k).2 < (skel (k + 1)).2 else (skel (k + 1)).2 < (skel k).2 :=
    l7_sk_step p v_p v₀ t₁ v₁ t₂ v₂ m₀ d hp_strict ht₁_Ioo ht₂_Ioo rfl rfl ht₁m₀_pos ht₂m₀_pos
      hvp_step hvp0_lt hvd_lt
  have hnear_avoid : ∀ y : ℝ, ((0 ≤ y - v₀ ∧ y - v₀ < t₁ * m₀) ∨
      (0 < (v₀ + d) - y ∧ (v₀ + d) - y < (1 - t₂) * m₀)) → Int.fract y ∉ (S₀_fin : Set ℝ) :=
    fun y hy ↦ l7_near_avoid p v_p v₀ t₁ t₂ m₀ r₀ d Z_bad rfl hr₀_le ht₁m₀_pos
      (by nlinarith [ht₁_Ioo.1]) (by nlinarith [ht₁_Ioo.1]) ht₂m₀_pos
      (by nlinarith [ht₂_Ioo.2]) (by nlinarith [ht₂_Ioo.2]) y hy
  have havoid_first :
      ∀ y ∈ Set.uIoo (skel 0).2 (skel 1).2, Int.fract y ∉ (S₀_fin : Set ℝ) := fun y hy ↦ by
    dsimp only [skel] at hy
    rw [l7Skel_zero, l7Skel_one, Set.uIoo_of_lt (by dsimp [v₁]; linarith), Set.mem_Ioo] at hy
    exact hnear_avoid y (Or.inl ⟨by linarith [hy.1], by dsimp [v₁] at hy; linarith [hy.2]⟩)
  have havoid_last : ∀ y ∈ Set.uIoo (skel (2 * N + 4)).2 (skel (2 * N + 5)).2,
      Int.fract y ∉ (S₀_fin : Set ℝ) := fun y hy ↦ by
    dsimp only [skel] at hy
    rw [l7Skel_penult, l7Skel_last, Set.uIoo_of_lt (by dsimp [v₂]; linarith), Set.mem_Ioo] at hy
    exact hnear_avoid y (Or.inr ⟨by linarith [hy.2], by dsimp [v₂] at hy; linarith [hy.1]⟩)
  have hsk_qPi : ∀ k < 2 * N + 4, (skel (k + 1)).1 ∈ qPiSet := fun k hk ↦ by
    dsimp only [skel]
    rcases eq_or_ne k 0 with rfl | hk0; · exact ht₁_q
    rcases eq_or_ne k (2 * N + 3) with rfl | hk3
    · rw [show 2 * N + 3 + 1 = 2 * N + 4 by omega, l7Skel_penult]; exact ht₂_q
    · rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := k + 1) (by omega) (by omega)]; exact hp_qPi _
  obtain ⟨L, hL3, hL0, hL1, hLm2, hLm1, hLch, hLedge, hLtrip, hLbnd⟩ :=
    l7_build_chain S₀_fin hS₀_Ico (by omega : 1 ≤ 2 * N + 4) skel pos hsk_step
      (fun k _ ↦ by dsimp [pos]; simp; omega) hsk_qPi
      (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin (2 * N + 4)))))))
      havoid_first havoid_last
  have hS0_hit : ∀ y ∈ (S₀_fin : Set ℝ), y = 0 ∨ ∃ i, ∃ hi : i + 2 < L.length,
      Int.fract L[i + 1].2 = y ∧ segSlope L[i] L[i + 1] * segSlope L[i + 1] L[i + 2] < 0 := by
    intro y hy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
    · exact Or.inl rfl
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i, hi, heq, hneg⟩ := hLbnd (k.val + 1) (by omega) (by omega)
      exact Or.inr ⟨i, hi, by rw [heq], hneg⟩
  obtain ⟨M, w, z, hMlen, hw_sub, hwz, hFt_pa, hnd_eq, hnd_qPi⟩ :=
    l7_build_model (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hL3
      (hL0.trans (l7Skel_zero ..)) (hL1.trans (l7Skel_one ..)) (hLm2.trans (l7Skel_penult ..))
      (hLm1.trans (l7Skel_last ..)) rfl rfl hm₀_pos ⟨ht₁_Ioo.1, ht₁_1⟩ ⟨ht₂_0, ht₂_Ioo.2⟩
      (hnear_avoid v₀ (Or.inl ⟨by linarith, by simpa using ht₁m₀_pos⟩)) hLch
      (fun i hi ↦ (hLedge i hi).1) hLtrip hS0_hit
  let g := TauCeti.polygonalInterp w z
  let Ftilde := periodicLiftExt g d
  change IsPiecewiseAffineLift Ftilde at hFt_pa
  have hg_deg : g 1 = g 0 + d := by
    have h0 := (hwz 0).2; have h1 := (hwz (Fin.last (M + 1))).2
    dsimp only [skel] at hL0 hLm1
    rw [show L[(0 : Fin (M + 2)).val]'(by omega) = L[0] by rfl, hL0, l7Skel_zero] at h0
    rw [show L[(Fin.last (M + 1)).val]'(by omega) = L[L.length - 1] by congr 1; simp [hMlen],
      hLm1, l7Skel_last] at h1
    dsimp only [g]
    rw [← hw_sub.isIntervalSubdivision.apply_zero, ← hw_sub.isIntervalSubdivision.apply_last,
      TauCeti.polygonalInterp_node hw_sub.strictMono z 0,
      TauCeti.polygonalInterp_node hw_sub.strictMono z (Fin.last (M + 1)), h0, h1]
  have hsk_val := l7_sk_val Fhat hδpos hδ_bound hp0_d hplast_d hp_Icc hFhat1 hv₀_near ht₁_Ioo
    ht₁_1 ht₂_0 ht₂_Ioo rfl rfl ht₁m₀_pos ht₂m₀_pos hm₀_eps hε₀_pos
  have hsk_mesh := l7_sk_mesh p v_p (v₀ := v₀) (t₁ := t₁) (v₁ := v₁) (t₂ := t₂) (v₂ := v₂) (d := d)
    hp0_d hplast_d hp_mesh ht₁_Ioo ht₂_Ioo
  have h_approx : ∀ x : ℝ, |Fhat x - Ftilde x| < ε := fun x ↦ by
    have hF1 := hlift.map_add_int_eq_add_mul_degree (Int.fract x) ⌊x⌋
    have hF2 := periodicLiftExt_add_int g d (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor x] at hF1 hF2
    rw [show Fhat x - Ftilde x = Fhat (Int.fract x) - Ftilde (Int.fract x) by linarith]
    exact (l7_approx_Icc Fhat hε₀_pos hδpos hδ_bound skel hsk_val hsk_mesh hMlen hw_sub hwz
      (fun i hi ↦ (hLedge i hi).2) hg_deg _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      ).trans_le (by linarith [min_le_left ε 1])
  have hFt_onto : IsOntoCircleLift Ftilde := by
    obtain ⟨i₀, hi₀_ev, hi₀_d⟩ :=
      l7_parity_grid hδpos hp_strict hp0_d hplast_d hp_mesh 0 (by omega) hx_min
    obtain ⟨i₁, hi₁_od, hi₁_d⟩ :=
      l7_parity_grid hδpos hp_strict hp0_d hplast_d hp_mesh 1 (by omega) hx_max
    have hnode_in (i : Fin (2 * N + 2)) : Ftilde (p i) = v_p i := by
      obtain ⟨j, hj, hjeq, _⟩ := hLbnd (i.val + 2) (by omega) (by have := i.isLt; omega)
      have hsk_eq : skel (i.val + 2) = (p i, v_p i) := by
        dsimp only [skel]
        rw [l7Skel_mid p v_p v₀ t₁ v₁ t₂ v₂ d (k := i.val + 2) (by omega) (by omega),
          show (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * N + 2)) = i from Fin.ext (by simp)]
      let jj : Fin (M + 2) := ⟨j + 1, by omega⟩
      have hwj : w jj = p i := by rw [(hwz jj).1, hjeq, hsk_eq]
      dsimp only [Ftilde]
      rw [← hwj, periodicLiftExt_eq_of_mem_Icc hg_deg (hw_sub.isIntervalSubdivision.mem_Icc jj)]
      dsimp only [g]
      rw [TauCeti.polygonalInterp_node hw_sub.strictMono z jj, (hwz jj).2, hjeq, hsk_eq]
    have hF0 := abs_lt.mp (hδ_bound x_min (p i₀) hx_min (hp_Icc i₀) hi₀_d)
    have hF1 := abs_lt.mp (hδ_bound x_max (p i₁) hx_max (hp_Icc i₁) hi₁_d)
    have hvp0 : v_p i₀ = Fhat (p i₀) - ε₀ / 8 := by
      dsimp only [v_p]; simp only [hi₀_ev, ↓reduceIte]; ring
    have hvp1 : v_p i₁ = Fhat (p i₁) + ε₀ / 8 := by
      dsimp only [v_p]; simp only [hi₁_od, one_ne_zero, ↓reduceIte]
    refine isOntoCircleLift_of_span_ge_one (isPiecewiseAffineLift_iff.mp hFt_pa).1
      (periodicLiftExt_add_one g d) (a := p i₀) (b := p i₁) ?_
    rw [hnode_in i₀, hnode_in i₁, hvp0, hvp1]; linarith [hF0.1, hF1.2, hspan]
  refine ⟨Ftilde, inTildeF0_iff.mpr ⟨hFt_onto, hFt_pa, hnd_eq, hnd_qPi⟩, h_approx, fun x ↦ ?_⟩
  dsimp only [Ftilde]; rw [periodicLiftExt_add_one g d x, hdeg x]; ring

end LemmaL7DenseInTildeF0

end Papers.arxiv_2104_03999
