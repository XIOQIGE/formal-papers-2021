module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09047.LinearSep

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Set.Card

/-!
# Section 2 / Appendix C: Lemma 2 (`lem:not_all_labels`, `arXiv:2105.09047`)

This module formalizes Lemma 2 (`lem:not_all_labels`) from *Obstructing Classification via
Projection* (`arXiv:2105.09047`), including general position via
`EuclideanSpace.exists_inGeneralPosition_dist_lt` from
`PaperLib.Topology.Dimension.GeneralPosition`.

## Main results

- `lem_not_all_labels`: for all `k > 1` and `d ≥ k`, there exists a finite point set `P ⊆ ℝ^d` in
  general position with `k` strictly linearly separable properties using `2^k - 1` labels such that
  every separability-preserving projection keeps `a_1` strictly linearly separable.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section Helpers

/-- Perturbation containment of an axis-aligned box: if every corner `v_σ` (`σ : Fin d → Bool`) of
`∏ i, [a i, b i]` is perturbed by strictly less than `δ` to `ṽ_σ`, then every point in the
shrunken box `∏ i, [a i + δ, b i - δ]` lies in `CH({ṽ_σ})`. -/
private lemma mem_convexHull_perturbed_box {d : ℕ} (a b : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (v : (Fin d → Bool) → EuclideanSpace ℝ (Fin d))
    (hv : ∀ σ : Fin d → Bool,
      dist (v σ) (WithLp.toLp 2 (fun i : Fin d ↦ if σ i then b i else a i)) < δ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, a i + δ ≤ x.ofLp i ∧ x.ofLp i ≤ b i - δ) :
    x ∈ convexHull ℝ (range v) := by
  by_contra hxnot
  have hcl : IsClosed (convexHull ℝ (range v)) :=
    ((Set.finite_range v).isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hfu, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range v)) hcl
    hxnot
  let z : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hz : ∀ y, inner ℝ z y = f y := fun y ↦ InnerProductSpace.toDual_symm_apply
  have hz_ne : z ≠ 0 := by
    intro h0
    let σ0 : Fin d → Bool := fun _ ↦ false
    have h1 : f (v σ0) = 0 := by rw [← hz, h0, inner_zero_left]
    have h2 : f x = 0 := by rw [← hz, h0, inner_zero_left]
    linarith [hfu (v σ0) (subset_convexHull ℝ _ ⟨σ0, rfl⟩)]
  let w : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hw1 : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
  let σ : Fin d → Bool := fun i ↦ decide (0 ≤ w.ofLp i)
  let corner : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if σ i then b i else a i)
  have hgap : δ * ∑ i : Fin d, |w.ofLp i| ≤ inner ℝ w (corner - x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [star_trivial, WithLp.ofLp_sub, Pi.sub_apply, corner]
    by_cases hwi : 0 ≤ w.ofLp i
    · have hσ : σ i = true := by simp [σ, hwi]
      simp only [hσ, ↓reduceIte, abs_of_nonneg hwi]
      nlinarith [(hx i).2]
    · push Not at hwi
      have hσ : σ i = false := by simp [σ, not_le.mpr hwi]
      simp only [hσ, Bool.false_eq_true, ↓reduceIte, abs_of_neg hwi]
      nlinarith [(hx i).1]
  have hl1_ge_l2 : (1 : ℝ) ≤ ∑ i : Fin d, |w.ofLp i| := by
    have hsq : ∑ i : Fin d, (w.ofLp i) ^ 2 ≤ (∑ i : Fin d, |w.ofLp i|) ^ 2 := by
      have hle : ∑ i : Fin d, |w.ofLp i| ^ 2 ≤ (∑ i : Fin d, |w.ofLp i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg _)
      simpa only [sq_abs] using hle
    have hnorm_sq : ∑ i : Fin d, (w.ofLp i) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq w
      rw [hw1, one_pow] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hsum_nn : 0 ≤ ∑ i : Fin d, |w.ofLp i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    nlinarith
  have hcorner_ge : δ ≤ inner ℝ w (corner - x) := by nlinarith
  have hpert_lt : |inner ℝ w (v σ - corner)| < δ := by
    calc |inner ℝ w (v σ - corner)|
        ≤ ‖w‖ * ‖v σ - corner‖ := abs_real_inner_le_norm w (v σ - corner)
      _ = dist (v σ) corner := by rw [hw1, one_mul, dist_eq_norm]
      _ < δ := hv σ
  have hinner_pos : 0 < inner ℝ w (v σ - x) := by
    have hsplit : inner ℝ w (v σ - x) =
        inner ℝ w (corner - x) + inner ℝ w (v σ - corner) := by
      rw [← inner_add_right]
      congr 1
      abel
    rw [hsplit]
    linarith [(abs_lt.mp hpert_lt).1]
  have hinner_neg : inner ℝ w (v σ - x) < 0 := by
    simp only [w, real_inner_smul_left, inner_sub_right, hz]
    rw [← mul_sub]
    have hlt : f (v σ) < f x := lt_trans (hfu (v σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)) hfx
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm_pos) (sub_neg.mpr hlt)
  linarith

private abbrev NalQIdx (m d : ℕ) := (Fin m → Bool) × (Fin d → Bool)
private abbrev NalRIdx (m : ℕ) := {s : Fin m → Bool // ∃ j : Fin m, s j = true}
private abbrev NalIdx (m d : ℕ) := NalQIdx m d ⊕ NalRIdx m

private noncomputable def nalQPoint {m d : ℕ} (ε : ℝ) (q : NalQIdx m d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if hj : j.1 < m then
      if q.1 ⟨j.1, hj⟩ then (if q.2 j then 2 * ε else ε)
      else (if q.2 j then -ε else -2 * ε)
    else
      if q.2 j then 2 else -2

private noncomputable def nalRPoint {m d : ℕ} (k : ℕ) (r : NalRIdx m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if hj : j.1 < m then
      if (⟨j.1, hj⟩ : Fin m) = r.2.choose then 2 * (k : ℝ)
      else if r.1 ⟨j.1, hj⟩ then 1 else -1
    else 0

private noncomputable def nalBase {m d : ℕ} (k : ℕ) (ε : ℝ) :
    NalIdx m d → EuclideanSpace ℝ (Fin d) :=
  Sum.elim (nalQPoint ε) (nalRPoint k)

private noncomputable def nalUnitVec {m d : ℕ} : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if j.1 < m then (Real.sqrt m)⁻¹ else 0

private lemma nalUnitVec_norm {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) :
    ‖(nalUnitVec (m := m) (d := d))‖ = 1 := by
  have hsq : ‖(nalUnitVec (m := m) (d := d))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin d, ‖(nalUnitVec (m := m) (d := d)).ofLp j‖ ^ 2 =
        ∑ j : Fin d, if j.1 < m then ((Real.sqrt m)⁻¹) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [nalUnitVec]
      split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    let emb : Fin m ↪ Fin d :=
      ⟨fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin d),
        fun x y h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩
    have hbi : (Finset.univ.filter fun j : Fin d ↦ j.1 < m) = Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
    have hcard : (Finset.univ.filter fun j : Fin d ↦ j.1 < m).card = m := by
      rw [hbi, Finset.card_map, Finset.card_fin]
    rw [hcard, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  nlinarith [norm_nonneg (nalUnitVec (m := m) (d := d))]

private lemma inner_nalUnitVec {m d : ℕ} (hmd : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (nalUnitVec (m := m) (d := d)) x =
      (Real.sqrt m)⁻¹ * ∑ j : Fin m, x.ofLp ⟨j.1, by omega⟩ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  have hsum : ∑ j : Fin d, x.ofLp j * star ((nalUnitVec (m := m) (d := d)).ofLp j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < m), (Real.sqrt m)⁻¹ * x.ofLp j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [nalUnitVec, star_trivial]
    split_ifs
    · ring
    · simp
  simp only [Pi.star_apply]
  rw [hsum]
  symm
  refine Finset.sum_nbij (fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro j hj
    have hjm := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, hjm⟩, Finset.mem_univ _, rfl⟩
  · intro j _; rfl

private lemma nalBase_norm_le {m d k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmd : m ≤ d) (idx : NalIdx m d) :
    ‖nalBase (m := m) (d := d) k ε idx‖ ≤ 2 * (k : ℝ) + 4 * (d : ℝ) + 2 := by
  have hle_sum : ‖nalBase (m := m) (d := d) k ε idx‖ ≤
      ∑ j : Fin d, |(nalBase (m := m) (d := d) k ε idx).ofLp j| := by
    have hsq : ‖nalBase (m := m) (d := d) k ε idx‖ ^ 2 =
        ∑ j : Fin d, |(nalBase (m := m) (d := d) k ε idx).ofLp j| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j : Fin d ↦ |(nalBase (m := m) (d := d) k ε idx).ofLp j|)
      (fun j _ ↦ abs_nonneg _)
    have hnn : 0 ≤ ∑ j : Fin d, |(nalBase (m := m) (d := d) k ε idx).ofLp j| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (nalBase (m := m) (d := d) k ε idx)]
  cases idx with
  | inl q =>
    have hle2 : ∑ j : Fin d, |(nalQPoint ε q).ofLp j| ≤ ∑ _j : Fin d, (2 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [nalQPoint]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle2
    have h0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    exact hle_sum.trans (by simpa [nalBase] using hle2.trans (by linarith))
  | inr r =>
    let j₀ : Fin d := ⟨r.2.choose.1, by omega⟩
    have hsplit : ∑ j : Fin d, |(nalRPoint (d := d) k r).ofLp j| =
        |(nalRPoint (d := d) k r).ofLp j₀| +
          ∑ j ∈ Finset.univ.erase j₀, |(nalRPoint (d := d) k r).ofLp j| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj0 : |(nalRPoint (d := d) k r).ofLp j₀| = 2 * (k : ℝ) := by
      have hjlt : j₀.1 < m := r.2.choose.2
      simp only [nalRPoint, hjlt, ↓reduceDIte, j₀, ↓reduceIte]
      exact abs_of_nonneg (by positivity)
    have hrest : ∑ j ∈ Finset.univ.erase j₀, |(nalRPoint (d := d) k r).ofLp j| ≤
        ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp only [nalRPoint]
      split_ifs with h1 h2
      · exfalso; exact hne (Fin.ext (by simpa [j₀] using congr_arg Fin.val h2))
      · norm_num
      · norm_num
      · norm_num
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hrest
    have hcard_le : ((Finset.univ.erase j₀).card : ℝ) ≤ (d : ℝ) := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := j₀)
      rw [Finset.card_fin] at this
      exact_mod_cast this
    have hle3 : ∑ j : Fin d, |(nalRPoint (d := d) k r).ofLp j| ≤
        2 * (k : ℝ) + 4 * (d : ℝ) + 2 := by
      linarith
    exact hle_sum.trans (by simpa [nalBase] using hle3)

private lemma nal_box_mem_convexHull {m d k : ℕ} {ε δ : ℝ} (hδ : 0 < δ) (hδ_eq : δ = ε / 8)
    (hε_lt : ε < 1) (hmd : m < d)
    {p : NalIdx m d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (j₀ : Fin m) (signPos : Bool)
    {w : EuclideanSpace ℝ (Fin d)} (hw1 : ‖w‖ = 1)
    (hj₀_max : ∀ j : Fin m, |w.ofLp ⟨j.1, by omega⟩| ≤ |w.ofLp ⟨j₀.1, by omega⟩|)
    (hj₀_gt : 2 * ε < |w.ofLp ⟨j₀.1, by omega⟩|) :
    let tPos : ℝ := (3 / 2 * ε) / w.ofLp ⟨j₀.1, by omega⟩
    let x : EuclideanSpace ℝ (Fin d) := (if signPos then tPos else -tPos) • w
    x ∈ convexHull ℝ (range fun τ : Fin d → Bool ↦
      p (Sum.inl (fun j ↦ if j = j₀ then signPos else τ ⟨j.1, by omega⟩, τ))) := by
  intro tPos x
  have hε : 0 < ε := by linarith
  have hwj0_ne : w.ofLp ⟨j₀.1, by omega⟩ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hj₀_gt; linarith
  let aBox : Fin d → ℝ := fun j ↦
    if j.1 = j₀.1 then (if signPos then ε else -2 * ε)
    else if j.1 < m then -2 * ε else -2
  let bBox : Fin d → ℝ := fun j ↦
    if j.1 = j₀.1 then (if signPos then 2 * ε else -ε)
    else if j.1 < m then 2 * ε else 2
  refine mem_convexHull_perturbed_box aBox bBox hδ _ (fun τ ↦ ?_) (fun j ↦ ?_)
  · have hEq : nalBase (m := m) (d := d) k ε
        (Sum.inl (fun j ↦ if j = j₀ then signPos else τ ⟨j.1, by omega⟩, τ)) =
        WithLp.toLp 2 (fun j : Fin d ↦ if τ j then bBox j else aBox j) := by
      ext j
      dsimp only [nalBase, Sum.elim_inl, nalQPoint, aBox, bBox]
      by_cases hjm : j.1 < m
      · by_cases hj0 : j.1 = j₀.1
        · simp only [hj0, j₀.2, ↓reduceDIte, Fin.eta, ↓reduceIte]
          cases signPos <;> by_cases hτ : τ j = true <;> simp [hτ]
        · have hjne : (⟨j.1, hjm⟩ : Fin m) ≠ j₀ := fun h ↦ hj0 (congr_arg Fin.val h)
          have hj_eta : (⟨j.1, by omega⟩ : Fin d) = j := Fin.ext rfl
          simp only [hjm, ↓reduceDIte, hjne, hj0, ↓reduceIte, hj_eta]
          by_cases hτ : τ j = true <;> simp [hτ]
      · have hjne : j.1 ≠ j₀.1 := fun h ↦ hjm (h ▸ j₀.2)
        simp only [hjm, ↓reduceDIte, hjne, ↓reduceIte]
    rw [← hEq]
    exact hp_dist _
  · have hxval : x.ofLp j =
        (if signPos then (3 / 2 * ε) else -(3 / 2 * ε)) *
          (w.ofLp j / w.ofLp ⟨j₀.1, by omega⟩) := by
      simp only [x, tPos, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      cases signPos <;> simp <;> ring
    rw [hxval]
    by_cases hj0 : j.1 = j₀.1
    · have hj_eq : j = ⟨j₀.1, by omega⟩ := Fin.ext hj0
      rw [hj_eq, div_self hwj0_ne, mul_one]
      simp only [aBox, bBox, ↓reduceIte]
      cases signPos <;> simp <;> constructor <;> linarith
    · by_cases hjm : j.1 < m
      · simp only [aBox, bBox, hj0, hjm, ↓reduceIte]
        have hle1 : |w.ofLp j / w.ofLp ⟨j₀.1, by omega⟩| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.mpr hwj0_ne)]
          exact hj₀_max ⟨j.1, hjm⟩
        have habs : |(if signPos then 3 / 2 * ε else -(3 / 2 * ε)) *
            (w.ofLp j / w.ofLp ⟨j₀.1, by omega⟩)| ≤ 3 / 2 * ε := by
          rw [abs_mul]
          have hcoef : |if signPos then 3 / 2 * ε else -(3 / 2 * ε)| = 3 / 2 * ε := by
            cases signPos <;> simp [abs_of_pos (show 0 < 3 / 2 * ε by positivity)]
          rw [hcoef]
          nlinarith
        rw [abs_le] at habs
        constructor <;> linarith
      · simp only [aBox, bBox, hj0, hjm, ↓reduceIte]
        have hwj_le : |w.ofLp j| ≤ 1 := by
          calc |w.ofLp j| = ‖w.ofLp j‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖w‖ := PiLp.norm_apply_le w j
            _ = 1 := hw1
        have hdiv : |w.ofLp j| / |w.ofLp ⟨j₀.1, by omega⟩| ≤ 1 / (2 * ε) := by
          rw [div_le_div_iff₀ (abs_pos.mpr hwj0_ne) (by positivity)]
          nlinarith
        have habs : |(if signPos then 3 / 2 * ε else -(3 / 2 * ε)) *
            (w.ofLp j / w.ofLp ⟨j₀.1, by omega⟩)| ≤ 3 / 4 := by
          rw [abs_mul, abs_div]
          have hcoef : |if signPos then 3 / 2 * ε else -(3 / 2 * ε)| = 3 / 2 * ε := by
            cases signPos <;> simp [abs_of_pos (show 0 < 3 / 2 * ε by positivity)]
          rw [hcoef]
          have hmul : (3 / 2 * ε) * (|w.ofLp j| / |w.ofLp ⟨j₀.1, by omega⟩|) ≤
              (3 / 2 * ε) * (1 / (2 * ε)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
          have hsimp : (3 / 2 * ε) * (1 / (2 * ε)) = 3 / 4 := by field_simp; ring
          linarith
        rw [abs_le] at habs
        constructor <;> linarith

private noncomputable def nalAttr {k d : ℕ} (hk : 1 < k) (hdk : k ≤ d) :
    Fin k → EuclideanSpace ℝ (Fin d) → Bool :=
  fun i x ↦
    if hi : i.1 = 0 then
      decide (∑ j : Fin (k - 1), x.ofLp ⟨j.1, by omega⟩ < 1)
    else
      decide (0 < x.ofLp ⟨i.1 - 1, by omega⟩)

private lemma nal_coord_dist {m d k : ℕ} {ε δ : ℝ}
    {p : NalIdx m d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (idx : NalIdx m d) (j : Fin d) :
    |(p idx).ofLp j - (nalBase k ε idx).ofLp j| < δ := by
  calc |(p idx).ofLp j - (nalBase k ε idx).ofLp j|
      = ‖(p idx - nalBase k ε idx).ofLp j‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖p idx - nalBase k ε idx‖ := PiLp.norm_apply_le _ j
    _ = dist (p idx) (nalBase k ε idx) := (dist_eq_norm _ _).symm
    _ < δ := hp_dist idx

private lemma nal_Q_coord {m d k : ℕ} {ε δ : ℝ} (hmd : m ≤ d) (hε : 0 < ε)
    {p : NalIdx m d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (s : Fin m → Bool) (τ : Fin d → Bool) (j : Fin m) :
    if s j then ε - δ < (p (Sum.inl (s, τ))).ofLp ⟨j.1, by omega⟩ ∧
        (p (Sum.inl (s, τ))).ofLp ⟨j.1, by omega⟩ < 2 * ε + δ
    else -2 * ε - δ < (p (Sum.inl (s, τ))).ofLp ⟨j.1, by omega⟩ ∧
        (p (Sum.inl (s, τ))).ofLp ⟨j.1, by omega⟩ < -ε + δ := by
  have hcd := nal_coord_dist hp_dist (Sum.inl (s, τ)) ⟨j.1, by omega⟩
  have hjlt : (⟨j.1, by omega⟩ : Fin d).1 < m := j.2
  simp only [nalBase, Sum.elim_inl, nalQPoint, hjlt, ↓reduceDIte] at hcd
  rw [abs_lt] at hcd
  cases hs : s j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcd ⊢ <;>
    cases hτ : τ ⟨j.1, by omega⟩ <;> simp only [hτ, Bool.false_eq_true, ↓reduceIte] at hcd <;>
    constructor <;> linarith

private lemma nal_Q_sum_lt {m d k : ℕ} {ε δ : ℝ} (hm : 0 < m) (hmd : m ≤ d)
    (hε : 0 < ε) (hδ_eq : δ = ε / 8)
    {p : NalIdx m d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (s : Fin m → Bool) (τ : Fin d → Bool) :
    ∑ j : Fin m, (p (Sum.inl (s, τ))).ofLp ⟨j.1, by omega⟩ < 3 * (m : ℝ) * ε := by
  have hle : ∑ j : Fin m, (p (Sum.inl (s, τ))).ofLp ⟨j.1, by omega⟩ <
      ∑ _j : Fin m, (3 * ε) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j _ ↦ ?_
    have hs := nal_Q_coord hmd hε hp_dist s τ j
    cases h : s j <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hs <;> linarith
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
    hle

private lemma nal_R_coord {m d k : ℕ} {ε δ : ℝ} (hk : 1 < k) (hmd : m ≤ d)
    {p : NalIdx m d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (r : NalRIdx m) (j : Fin m) :
    if r.1 j then 1 - δ < (p (Sum.inr r)).ofLp ⟨j.1, by omega⟩
    else (p (Sum.inr r)).ofLp ⟨j.1, by omega⟩ < -1 + δ := by
  rcases r with ⟨s, hs⟩
  have hcd := nal_coord_dist hp_dist (Sum.inr ⟨s, hs⟩) ⟨j.1, by omega⟩
  have hjlt : (⟨j.1, by omega⟩ : Fin d).1 < m := j.2
  simp only [nalBase, Sum.elim_inr, nalRPoint, hjlt, ↓reduceDIte] at hcd
  rw [abs_lt] at hcd
  by_cases hjeq : j = hs.choose
  · subst hjeq
    have hst : s hs.choose = true := hs.choose_spec
    simp only [↓reduceIte] at hcd
    simp only [hst, ↓reduceIte]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · simp only [hjeq, ↓reduceIte] at hcd
    cases hsj : s j <;> simp only [hsj, Bool.false_eq_true, ↓reduceIte] at hcd ⊢ <;> linarith

private lemma nal_R_sum_gt {d k : ℕ} {ε δ : ℝ} (hk : 1 < k) (hdk : k ≤ d)
    (hδ_eq : δ = ε / 8) (h3mε : 3 * ((k - 1 : ℕ) : ℝ) * ε < 1 / 2)
    {p : NalIdx (k - 1) d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (r : NalRIdx (k - 1)) :
    (k : ℝ) + 1 / 2 < ∑ j : Fin (k - 1), (p (Sum.inr r)).ofLp ⟨j.1, by omega⟩ := by
  rcases r with ⟨s, hs⟩
  let j₀ := hs.choose
  have hsplit : ∑ j : Fin (k - 1), (p (Sum.inr ⟨s, hs⟩)).ofLp ⟨j.1, by omega⟩ =
      (p (Sum.inr ⟨s, hs⟩)).ofLp ⟨j₀.1, by omega⟩ +
        ∑ j ∈ Finset.univ.erase j₀, (p (Sum.inr ⟨s, hs⟩)).ofLp ⟨j.1, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  rw [hsplit]
  have hj₀ : 2 * (k : ℝ) - δ < (p (Sum.inr ⟨s, hs⟩)).ofLp ⟨j₀.1, by omega⟩ := by
    have hcd := nal_coord_dist hp_dist (Sum.inr ⟨s, hs⟩) ⟨j₀.1, by omega⟩
    have hjlt : (⟨j₀.1, by omega⟩ : Fin d).1 < k - 1 := j₀.2
    simp only [nalBase, Sum.elim_inr, nalRPoint, hjlt, ↓reduceDIte, j₀, ↓reduceIte] at hcd
    linarith [(abs_lt.mp hcd).1]
  have hrest : ∑ _j ∈ Finset.univ.erase j₀, (-1 - δ) ≤
      ∑ j ∈ Finset.univ.erase j₀, (p (Sum.inr ⟨s, hs⟩)).ofLp ⟨j.1, by omega⟩ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hcd := nal_coord_dist hp_dist (Sum.inr ⟨s, hs⟩) ⟨j.1, by omega⟩
    have hjlt : (⟨j.1, by omega⟩ : Fin d).1 < k - 1 := j.2
    have hne' : (⟨j.1, hjlt⟩ : Fin (k - 1)) ≠ hs.choose := by simpa [j₀] using hne
    simp only [nalBase, Sum.elim_inr, nalRPoint, hjlt, ↓reduceDIte, hne', ↓reduceIte] at hcd
    cases hsj : s j <;> simp only [hsj, Bool.false_eq_true, ↓reduceIte] at hcd <;>
      linarith [(abs_lt.mp hcd).1]
  have hcard_er : ((Finset.univ : Finset (Fin (k - 1))).erase j₀).card = k - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hrest
  have hm1_le : ((k - 1 - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
    have : k - 1 - 1 + 1 ≤ k := by omega
    have hcast : ((k - 1 - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hδm : ((k - 1 : ℕ) : ℝ) * δ < 1 / 4 := by
    rw [hδ_eq]
    linarith [h3mε]
  have hsub_add : ((k - 1 - 1 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k - 1 by omega)
  nlinarith

private lemma nal_Q_label {d k : ℕ} {ε δ : ℝ} (hk : 1 < k) (hdk : k ≤ d)
    (hε : 0 < ε) (hδ_eq : δ = ε / 8) (h3mε : 3 * ((k - 1 : ℕ) : ℝ) * ε < 1 / 2)
    {p : NalIdx (k - 1) d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (s : Fin (k - 1) → Bool) (τ : Fin d → Bool) :
    labelOf (nalAttr hk hdk) (p (Sum.inl (s, τ))) =
      fun i : Fin k ↦ if i.1 = 0 then true else s ⟨i.1 - 1, by omega⟩ := by
  funext i
  rw [labelOf_apply]
  simp only [nalAttr]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceDIte, ↓reduceIte, decide_eq_true_iff]
    linarith [nal_Q_sum_lt (by omega) (by omega) hε hδ_eq hp_dist s τ, h3mε]
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hs := nal_Q_coord (by omega) hε hp_dist s τ ⟨i.1 - 1, by omega⟩
    cases h : s ⟨i.1 - 1, by omega⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · exact decide_eq_false (by linarith)
    · exact decide_eq_true (by linarith)

private lemma nal_R_label {d k : ℕ} {ε δ : ℝ} (hk : 1 < k) (hdk : k ≤ d)
    (hε_lt : ε < 1) (hδ_eq : δ = ε / 8)
    (h3mε : 3 * ((k - 1 : ℕ) : ℝ) * ε < 1 / 2)
    {p : NalIdx (k - 1) d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    (r : NalRIdx (k - 1)) :
    labelOf (nalAttr hk hdk) (p (Sum.inr r)) =
      fun i : Fin k ↦ if i.1 = 0 then false else r.1 ⟨i.1 - 1, by omega⟩ := by
  funext i
  rw [labelOf_apply]
  simp only [nalAttr]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceDIte, ↓reduceIte, decide_eq_false_iff_not, not_lt]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [nal_R_sum_gt hk hdk hδ_eq h3mε hp_dist r]
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hr := nal_R_coord hk (by omega) hp_dist r ⟨i.1 - 1, by omega⟩
    cases h : r.1 ⟨i.1 - 1, by omega⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · exact decide_eq_false (by linarith)
    · exact decide_eq_true (by linarith)

private lemma nal_sep_all {d k : ℕ} {ε δ : ℝ} (hk : 1 < k) (hdk : k ≤ d)
    (hε : 0 < ε) (hε_lt : ε < 1) (hδ_eq : δ = ε / 8)
    (h3mε : 3 * ((k - 1 : ℕ) : ℝ) * ε < 1 / 2)
    {p : NalIdx (k - 1) d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ) :
    ∀ i : Fin k, StrictlyLinearlySeparable
      (negSet (range p) (nalAttr hk hdk i)) (posSet (range p) (nalAttr hk hdk i)) := by
  let m : ℕ := k - 1
  have hm : 0 < m := by omega
  have hmd : m ≤ d := by omega
  let v : EuclideanSpace ℝ (Fin d) := nalUnitVec (m := m) (d := d)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hv1 : ‖v‖ = 1 := nalUnitVec_norm hm hmd
  have hinner_v : ∀ x : EuclideanSpace ℝ (Fin d),
      inner ℝ v x = (Real.sqrt m)⁻¹ * ∑ j : Fin m, x.ofLp ⟨j.1, by omega⟩ :=
    inner_nalUnitVec hmd
  intro i
  rw [strictlyLinearlySeparable_iff]
  by_cases hi : i.1 = 0
  · refine ⟨-v, -(Real.sqrt m)⁻¹, by simpa using hv1, ?_, ?_⟩
    · intro x hx
      rw [mem_negSet] at hx
      obtain ⟨⟨idx, rfl⟩, ha_false⟩ := hx
      rw [inner_neg_left, hinner_v]
      simp only [nalAttr, hi, ↓reduceDIte, decide_eq_false_iff_not, not_lt] at ha_false
      cases idx with
      | inl q =>
        exfalso
        linarith [nal_Q_sum_lt hm hmd hε hδ_eq hp_dist q.1 q.2, h3mε]
      | inr r =>
        have hgt := nal_R_sum_gt hk hdk hδ_eq h3mε hp_dist r
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hmul : (Real.sqrt m)⁻¹ * 1 <
            (Real.sqrt m)⁻¹ * ∑ j : Fin m, (p (Sum.inr r)).ofLp ⟨j.1, by omega⟩ :=
          mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hsqrt_pos)
        linarith
    · intro x hx
      rw [mem_posSet] at hx
      obtain ⟨⟨idx, rfl⟩, ha_true⟩ := hx
      rw [inner_neg_left, hinner_v]
      simp only [nalAttr, hi, ↓reduceDIte, decide_eq_true_iff] at ha_true
      have hmul : (Real.sqrt m)⁻¹ * ∑ j : Fin m, (p idx).ofLp ⟨j.1, by omega⟩ <
          (Real.sqrt m)⁻¹ * 1 :=
        mul_lt_mul_of_pos_left ha_true (inv_pos.mpr hsqrt_pos)
      linarith
  · let j₀ : Fin d := ⟨i.1 - 1, by omega⟩
    refine ⟨EuclideanSpace.basisFun (Fin d) ℝ j₀, 0,
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j₀, ?_, ?_⟩
    · intro x hx
      rw [mem_negSet] at hx
      obtain ⟨⟨idx, rfl⟩, ha_false⟩ := hx
      rw [EuclideanSpace.basisFun_inner]
      have hnot : ¬ (0 < (p idx).ofLp j₀) := by simpa [nalAttr, hi] using ha_false
      cases idx with
      | inl q =>
        have hs := nal_Q_coord hmd hε hp_dist q.1 q.2 ⟨i.1 - 1, by omega⟩
        cases h : q.1 ⟨i.1 - 1, by omega⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hs
        · exact lt_trans hs.2 (by linarith)
        · exfalso; exact hnot (lt_trans (by linarith) hs.1)
      | inr r =>
        have hr := nal_R_coord hk hmd hp_dist r ⟨i.1 - 1, by omega⟩
        cases h : r.1 ⟨i.1 - 1, by omega⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hr
        · exact lt_trans hr (by linarith)
        · exfalso; exact hnot (lt_trans (by linarith) hr)
    · intro x hx
      rw [mem_posSet] at hx
      obtain ⟨⟨idx, rfl⟩, ha_true⟩ := hx
      rw [EuclideanSpace.basisFun_inner]
      simpa [nalAttr, hi] using ha_true

private lemma nal_label_card {d k : ℕ} {ε δ : ℝ} (hk : 1 < k) (hdk : k ≤ d)
    (hε : 0 < ε) (hε_lt : ε < 1) (hδ_eq : δ = ε / 8)
    (h3mε : 3 * ((k - 1 : ℕ) : ℝ) * ε < 1 / 2)
    {p : NalIdx (k - 1) d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ) :
    (labelOf (nalAttr hk hdk) '' range p).ncard = 2 ^ k - 1 := by
  let m : ℕ := k - 1
  let allFalse : Fin k → Bool := fun _ ↦ false
  have hQ_label := nal_Q_label hk hdk hε hδ_eq h3mε hp_dist
  have hR_label := nal_R_label hk hdk hε_lt hδ_eq h3mε hp_dist
  have himg : labelOf (nalAttr hk hdk) '' range p = {allFalse}ᶜ := by
    ext σ
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mem_compl_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨idx, hσ⟩
      cases idx with
      | inl q =>
        intro heq
        have h0 := congr_fun (hσ.trans heq) ⟨0, by omega⟩
        rw [hQ_label q.1 q.2] at h0
        simp [allFalse] at h0
      | inr r =>
        intro heq
        obtain ⟨j, hj⟩ := r.2
        have h0 := congr_fun (hσ.trans heq) ⟨j.1 + 1, by omega⟩
        rw [hR_label r] at h0
        simp [allFalse, hj] at h0
    · intro hne
      by_cases h0 : σ ⟨0, by omega⟩ = true
      · let s : Fin m → Bool := fun j ↦ σ ⟨j.1 + 1, by omega⟩
        refine ⟨Sum.inl (s, fun _ ↦ false), ?_⟩
        rw [hQ_label]
        funext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          simp [hi0, h0]
        · have hsub : i.1 - 1 + 1 = i.1 := by omega
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext hsub
          simp [hi, s, hidx]
      · have h0f : σ ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr h0
        have hex : ∃ j : Fin m, σ ⟨j.1 + 1, by omega⟩ = true := by
          by_contra hnone
          push Not at hnone
          apply hne
          funext i
          by_cases hi : i.1 = 0
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
            simp [hi0, h0f, allFalse]
          · have hsub : i.1 - 1 + 1 = i.1 := by omega
            have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext hsub
            have hf := Bool.eq_false_iff.mpr (hnone ⟨i.1 - 1, by omega⟩)
            simpa [hidx, allFalse] using hf
        let s : Fin m → Bool := fun j ↦ σ ⟨j.1 + 1, by omega⟩
        refine ⟨Sum.inr ⟨s, hex⟩, ?_⟩
        rw [hR_label]
        funext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          simp [hi0, h0f]
        · have hsub : i.1 - 1 + 1 = i.1 := by omega
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext hsub
          simp [hi, s, hidx]
  rw [himg]
  have hunion : ({allFalse}ᶜ : Set (Fin k → Bool)) ∪ {allFalse} = Set.univ := by
    ext x; simp
  have hdisj : Disjoint ({allFalse}ᶜ : Set (Fin k → Bool)) {allFalse} := disjoint_compl_left
  have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.finite_singleton _)
  rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Set.ncard_singleton] at hadd
  omega

private lemma nal_proj_preserves_a0 {d k : ℕ} {M ε δ : ℝ} (hk : 1 < k) (hdk : k ≤ d)
    (hM_eq : M = 2 * (k : ℝ) + 4 * (d : ℝ) + 4)
    (hε_eq : ε = 1 / (64 * ((k : ℝ) + 1) * (M + 1)))
    (hδ_eq : δ = ε / 8)
    {p : NalIdx (k - 1) d → EuclideanSpace ℝ (Fin d)}
    (hp_dist : ∀ idx, dist (p idx) (nalBase k ε idx) < δ)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : IsSeparabilityPreserving (range p) (nalAttr hk hdk) w) :
    StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ
      (projAlong w '' negSet (range p) (nalAttr hk hdk ⟨0, by omega⟩))
      (projAlong w '' posSet (range p) (nalAttr hk hdk ⟨0, by omega⟩)) := by
  let m : ℕ := k - 1
  have hm : 0 < m := by omega
  have hmd : m < d := by omega
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_lt_one : ε < 1 := by
    rw [hε_eq]
    have hden : (1 : ℝ) < 64 * ((k : ℝ) + 1) * (M + 1) := by nlinarith
    exact (div_lt_one (by positivity)).mpr hden
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hm_le_k1 : (m : ℝ) ≤ (k : ℝ) + 1 := by
    have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    linarith
  have h3mε_lt_half : 3 * (m : ℝ) * ε < 1 / 2 := by
    have hden : 6 * (m : ℝ) < 64 * ((k : ℝ) + 1) * (M + 1) := by nlinarith
    rw [hε_eq, mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hQ_label := nal_Q_label hk hdk hε_pos hδ_eq h3mε_lt_half hp_dist
  have hR_label := nal_R_label hk hdk hε_lt_one hδ_eq h3mε_lt_half hp_dist
  obtain ⟨hw1, hw_sep⟩ := isSeparabilityPreserving_iff.mp hw
  have hw_small : ∀ j : Fin m, |w.ofLp ⟨j.1, by omega⟩| ≤ 2 * ε := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, -, hj₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun j ↦ |w.ofLp ⟨j.1, by omega⟩|) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    obtain ⟨j₁, hj₁_gt⟩ := hnot
    have hj₀_gt : 2 * ε < |w.ofLp ⟨j₀.1, by omega⟩| :=
      lt_of_lt_of_le hj₁_gt (hj₀_max j₁ (Finset.mem_univ _))
    have hpos_hull := nal_box_mem_convexHull hδ_pos hδ_eq hε_lt_one hmd hp_dist j₀ true hw1
      (fun j ↦ hj₀_max j (Finset.mem_univ _)) hj₀_gt
    have hneg_hull := nal_box_mem_convexHull hδ_pos hδ_eq hε_lt_one hmd hp_dist j₀ false hw1
      (fun j ↦ hj₀_max j (Finset.mem_univ _)) hj₀_gt
    have hvPos_mem :
        (range fun τ : Fin d → Bool ↦
          p (Sum.inl (fun j ↦ if j = j₀ then true else τ ⟨j.1, by omega⟩, τ))) ⊆
        posSet (range p) (nalAttr hk hdk ⟨j₀.1 + 1, by omega⟩) := by
      rintro _ ⟨τ, rfl⟩
      rw [mem_posSet]
      refine ⟨⟨_, rfl⟩, ?_⟩
      have hlbl := congr_fun (hQ_label (fun j ↦ if j = j₀ then true else τ ⟨j.1, by omega⟩) τ)
        ⟨j₀.1 + 1, by omega⟩
      rw [labelOf_apply] at hlbl
      rw [hlbl]
      simp
    have hvNeg_mem :
        (range fun τ : Fin d → Bool ↦
          p (Sum.inl (fun j ↦ if j = j₀ then false else τ ⟨j.1, by omega⟩, τ))) ⊆
        negSet (range p) (nalAttr hk hdk ⟨j₀.1 + 1, by omega⟩) := by
      rintro _ ⟨τ, rfl⟩
      rw [mem_negSet]
      refine ⟨⟨_, rfl⟩, ?_⟩
      have hlbl := congr_fun (hQ_label (fun j ↦ if j = j₀ then false else τ ⟨j.1, by omega⟩) τ)
        ⟨j₀.1 + 1, by omega⟩
      rw [labelOf_apply] at hlbl
      rw [hlbl]
      simp
    let tPos : ℝ := (3 / 2 * ε) / w.ofLp ⟨j₀.1, by omega⟩
    have hnot_sep := (lem_sepafterproj_strict (by omega) hw1
      ((Set.finite_range p).subset fun _ h ↦ (mem_negSet.mp h).1)
      ((Set.finite_range p).subset fun _ h ↦ (mem_posSet.mp h).1)).mpr
      ⟨0,
        ⟨-tPos, by simpa using convexHull_mono hvNeg_mem hneg_hull⟩,
        ⟨tPos, by simpa using convexHull_mono hvPos_mem hpos_hull⟩⟩
    exact hnot_sep (hw_sep ⟨j₀.1 + 1, by omega⟩ (by simp))
  let v : EuclideanSpace ℝ (Fin d) := nalUnitVec (m := m) (d := d)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hv1 : ‖v‖ = 1 := nalUnitVec_norm hm hmd.le
  have hinner_v : ∀ x : EuclideanSpace ℝ (Fin d),
      inner ℝ v x = (Real.sqrt m)⁻¹ * ∑ j : Fin m, x.ofLp ⟨j.1, by omega⟩ :=
    inner_nalUnitVec hmd.le
  have hvw_small : |inner ℝ w v| ≤ 2 * Real.sqrt m * ε := by
    rw [real_inner_comm, hinner_v, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have hsum : |∑ j : Fin m, w.ofLp ⟨j.1, by omega⟩| ≤ (m : ℝ) * (2 * ε) := by
      calc |∑ j : Fin m, w.ofLp ⟨j.1, by omega⟩|
          ≤ ∑ j : Fin m, |w.ofLp ⟨j.1, by omega⟩| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (2 * ε) := Finset.sum_le_sum fun j _ ↦ hw_small j
        _ = (m : ℝ) * (2 * ε) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hmul : (Real.sqrt m)⁻¹ * |∑ j : Fin m, w.ofLp ⟨j.1, by omega⟩| ≤
        (Real.sqrt m)⁻¹ * ((m : ℝ) * (2 * ε)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsqrt_pos.le)
    have hsimp : (Real.sqrt m)⁻¹ * ((m : ℝ) * (2 * ε)) = 2 * Real.sqrt m * ε := by
      have hm_sq : (Real.sqrt m)⁻¹ * (m : ℝ) = Real.sqrt m := by
        rw [inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne', Real.mul_self_sqrt (by positivity)]
      calc (Real.sqrt m)⁻¹ * ((m : ℝ) * (2 * ε))
          = ((Real.sqrt m)⁻¹ * (m : ℝ)) * (2 * ε) := by ring
        _ = Real.sqrt m * (2 * ε) := by rw [hm_sq]
        _ = 2 * Real.sqrt m * ε := by ring
    linarith
  have hpert_bound : M * (2 * Real.sqrt m * ε) < (Real.sqrt m)⁻¹ / 4 := by
    have h8 : 8 * M * (m : ℝ) * ε < 1 := by
      have hden : 8 * M * (m : ℝ) < 64 * ((k : ℝ) + 1) * (M + 1) := by nlinarith
      rw [hε_eq, mul_one_div, div_lt_one (by positivity)]
      exact hden
    have hmul : 4 * Real.sqrt m * (M * (2 * Real.sqrt m * ε)) = 8 * M * (m : ℝ) * ε := by
      have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (by positivity)
      calc 4 * Real.sqrt m * (M * (2 * Real.sqrt m * ε))
          = 8 * M * (Real.sqrt m * Real.sqrt m) * ε := by ring
        _ = 8 * M * (m : ℝ) * ε := by rw [hsq]
    have hpos4 : 0 < 4 * Real.sqrt m := by positivity
    have : (Real.sqrt m)⁻¹ / 4 = 1 / (4 * Real.sqrt m) := by field_simp
    rw [this, lt_div_iff₀ hpos4]
    linarith
  let v' : EuclideanSpace ℝ (Fin d) := projAlong w v
  have hv'_orth : v' ∈ (ℝ ∙ w)ᗮ := projAlong_mem_orth hw1 v
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hsq := norm_projAlong_sq hw1 v
    rw [show projAlong w v = v' from rfl, h0, norm_zero, zero_pow two_ne_zero, hv1,
      one_pow] at hsq
    have hvw_lt1 : |inner ℝ w v| < 1 := by
      have h1 : (Real.sqrt m)⁻¹ / 4 < 1 := by
        have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)]
        have : (Real.sqrt m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
        linarith
      have hM1 : (1 : ℝ) ≤ M := by linarith [hM_eq]
      nlinarith
    nlinarith [sq_abs (inner ℝ w v), abs_nonneg (inner ℝ w v)]
  have hnorm_v'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖v'‖⁻¹ • (-v')
  have hu_orth : u ∈ (ℝ ∙ w)ᗮ := Submodule.smul_mem _ _ (Submodule.neg_mem _ hv'_orth)
  have hu1 : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_v'_pos.ne']
  have hinner_u : ∀ x : EuclideanSpace ℝ (Fin d),
      inner ℝ u (projAlong w x) = -‖v'‖⁻¹ * inner ℝ v (projAlong w x) := by
    intro x
    simp only [u, real_inner_smul_left, inner_neg_left, v', inner_projAlong_left,
      projAlong_idem hw1]
    ring
  have hp_norm_le : ∀ idx : NalIdx m d, ‖p idx‖ ≤ M := by
    intro idx
    have h1 : ‖p idx‖ ≤ ‖nalBase k ε idx‖ + δ := by
      calc ‖p idx‖ = ‖(p idx - nalBase k ε idx) + nalBase k ε idx‖ := by congr 1; abel
        _ ≤ ‖p idx - nalBase k ε idx‖ + ‖nalBase k ε idx‖ := norm_add_le _ _
        _ ≤ δ + ‖nalBase k ε idx‖ := by
          linarith [dist_eq_norm (p idx) (nalBase k ε idx) ▸ hp_dist idx]
        _ = ‖nalBase k ε idx‖ + δ := add_comm _ _
    have h0 := nalBase_norm_le (k := k) hε_pos hε_lt_one hmd.le idx
    linarith [hM_eq]
  have hshift : ∀ idx : NalIdx m d,
      |inner ℝ v (projAlong w (p idx)) - inner ℝ v (p idx)| ≤
        M * (2 * Real.sqrt m * ε) := by
    intro idx
    have heq : inner ℝ v (projAlong w (p idx)) - inner ℝ v (p idx) =
        -(inner ℝ w (p idx) * inner ℝ v w) := by
      simp only [projAlong_eq, inner_sub_right, real_inner_smul_right]
      ring
    rw [heq, abs_neg, abs_mul, real_inner_comm w v]
    have h1 : |inner ℝ w (p idx)| ≤ M := by
      calc |inner ℝ w (p idx)| ≤ ‖w‖ * ‖p idx‖ := abs_real_inner_le_norm w (p idx)
        _ = ‖p idx‖ := by rw [hw1, one_mul]
        _ ≤ M := hp_norm_le idx
    exact mul_le_mul h1 hvw_small (abs_nonneg _) hM_pos.le
  rw [strictlyLinearlySeparableIn_iff]
  refine ⟨u, -‖v'‖⁻¹ * (3 / 4 * (Real.sqrt m)⁻¹), hu_orth, hu1, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_negSet] at hx
    obtain ⟨⟨idx, rfl⟩, ha_false⟩ := hx
    rw [hinner_u]
    cases idx with
    | inl q =>
      exfalso
      have h0 := congr_fun (hQ_label q.1 q.2) ⟨0, by omega⟩
      rw [labelOf_apply] at h0
      simp only [↓reduceIte] at h0
      rw [h0] at ha_false
      exact Bool.noConfusion ha_false
    | inr r =>
      have hvp : (Real.sqrt m)⁻¹ < inner ℝ v (p (Sum.inr r)) := by
        rw [hinner_v]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hgt := nal_R_sum_gt hk hdk hδ_eq h3mε_lt_half hp_dist r
        have hmul := mul_lt_mul_of_pos_left (show (1 : ℝ) < _ by linarith)
          (inv_pos.mpr hsqrt_pos)
        linarith
      have hvp' : 3 / 4 * (Real.sqrt m)⁻¹ < inner ℝ v (projAlong w (p (Sum.inr r))) := by
        linarith [(abs_le.mp (hshift (Sum.inr r))).1]
      nlinarith [inv_pos.mpr hnorm_v'_pos]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_posSet] at hx
    obtain ⟨⟨idx, rfl⟩, ha_true⟩ := hx
    rw [hinner_u]
    cases idx with
    | inl q =>
      have hvp : inner ℝ v (p (Sum.inl q)) < 1 / 2 * (Real.sqrt m)⁻¹ := by
        rw [hinner_v]
        have hlt := lt_trans (nal_Q_sum_lt hm hmd.le hε_pos hδ_eq hp_dist q.1 q.2) h3mε_lt_half
        have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hsqrt_pos)
        linarith
      have hvp' : inner ℝ v (projAlong w (p (Sum.inl q))) < 3 / 4 * (Real.sqrt m)⁻¹ := by
        linarith [(abs_le.mp (hshift (Sum.inl q))).2]
      nlinarith [inv_pos.mpr hnorm_v'_pos]
    | inr r =>
      exfalso
      have h0 := congr_fun (hR_label r) ⟨0, by omega⟩
      rw [labelOf_apply] at h0
      simp only [↓reduceIte] at h0
      rw [h0] at ha_true
      exact Bool.noConfusion ha_true

end Helpers

/-- **Lemma 2** (`lem:not_all_labels`): for all `k > 1` and `d ≥ k`, there exists a finite point
set `P ⊆ ℝ^d` in general position with `k` strictly linearly separable properties `a_1, ..., a_k`
using exactly `2^k - 1` labels such that every separability-preserving projection along a unit
vector `w` keeps `a_1` strictly linearly separable after projection. -/
theorem lem_not_all_labels {k d : ℕ} (hk : 1 < k) (hdk : k ≤ d) :
    ∃ (n : ℕ) (pts : Fin n → EuclideanSpace ℝ (Fin d))
      (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool),
      EuclideanSpace.InGeneralPosition pts ∧
      let P : Set (EuclideanSpace ℝ (Fin d)) := range pts
      (∀ i : Fin k, StrictlyLinearlySeparable (negSet P (a i)) (posSet P (a i))) ∧
      (labelOf a '' P).ncard = 2 ^ k - 1 ∧
      ∀ w : EuclideanSpace ℝ (Fin d), IsSeparabilityPreserving P a w →
        StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ
          (projAlong w '' negSet P (a ⟨0, by omega⟩))
          (projAlong w '' posSet P (a ⟨0, by omega⟩)) := by
  classical
  let m : ℕ := k - 1
  let M : ℝ := 2 * (k : ℝ) + 4 * (d : ℝ) + 4
  let ε : ℝ := 1 / (64 * ((k : ℝ) + 1) * (M + 1))
  let δ : ℝ := ε / 8
  have hM_pos : 0 < M := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := by
    have hden : (1 : ℝ) < 64 * ((k : ℝ) + 1) * (M + 1) := by nlinarith
    exact (div_lt_one (by positivity)).mpr hden
  have hδ_pos : 0 < δ := by positivity
  have h3mε : 3 * ((k - 1 : ℕ) : ℝ) * ε < 1 / 2 := by
    have hmle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      linarith
    have hden : 6 * ((k - 1 : ℕ) : ℝ) < 64 * ((k : ℝ) + 1) * (M + 1) := by nlinarith
    rw [show ε = 1 / (64 * ((k : ℝ) + 1) * (M + 1)) from rfl, mul_one_div,
      div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨p, hp_gp, hp_dist⟩ :=
    EuclideanSpace.exists_inGeneralPosition_dist_lt (nalBase (m := m) (d := d) k ε) hδ_pos
  let e : NalIdx m d ≃ Fin (Fintype.card (NalIdx m d)) := Fintype.equivFin (NalIdx m d)
  let pts : Fin (Fintype.card (NalIdx m d)) → EuclideanSpace ℝ (Fin d) := p ∘ e.symm
  have hpts_gp : EuclideanSpace.InGeneralPosition pts := hp_gp.comp_injective e.symm.injective
  have hrange_eq : range pts = range p := by
    ext x; simp only [Set.mem_range, pts, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨idx, hidx⟩ ↦ ⟨e idx, by simpa using hidx⟩⟩
  refine ⟨Fintype.card (NalIdx m d), pts, nalAttr hk hdk, hpts_gp, ?_, ?_, ?_⟩
  · rw [hrange_eq]
    exact nal_sep_all hk hdk hε_pos hε_lt_one rfl h3mε hp_dist
  · rw [hrange_eq]
    exact nal_label_card hk hdk hε_pos hε_lt_one rfl h3mε hp_dist
  · intro w hw
    rw [hrange_eq] at hw ⊢
    exact nal_proj_preserves_a0 hk hdk rfl rfl rfl hp_dist hw

end Papers.arxiv_2105_09047

end
