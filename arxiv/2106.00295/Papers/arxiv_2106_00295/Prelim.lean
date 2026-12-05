module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2106_00295.Defs

import PaperLib.Algebra.AffineMonoid.Gordan
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.WellQuasiOrder

/-!
# Lineality, Conical Convergence, Motzkin Decompositions, and Combinatorial Lemmas

Lineality spaces, pointedness, extreme rays, conical convergence, Motzkin-decomposable sets,
supporting faces, Dickson's antichain lemma, Gordan's Hilbert basis lemma, and infinite chain
extraction with fractional inner product congruence for `arXiv:2106.00295v1`.

## Main declarations

- `linealitySpace`, `coneLinealitySubspace`, `IsPointedCone`: lineality spaces and pointed cones.
- `posRayHull`, `SameRayPos`, `IsExtremeRay`, `ConicallyConverges`, `IsMotzkinDecomposable`,
  `piFace`, `IsSupportingFace`: rays, conical limits, Motzkin decompositions, and faces.
- `dickson_finite_of_isAntichain`, `dickson_no_infinite_antichain`,
  `exists_strictMono_and_monotone_comp_nat_vec`, `conicallyConverges_unique_ray`,
  `gordan_hilbert_basis`, `exists_infinite_chain_sub_mem_cone_fract_eq`.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`):
Section 2 (Lemmas 1–2), Section 3 (Lemmas 6–7), and Section 4 (``).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 4. Lineality, pointedness, extreme rays, conical convergence, Motzkin sets, and faces -/

/-- The lineality space $\mathrm{lin}(S) = S \cap (-S)$ of `S ⊆ EuclideanSpace ℝ (Fin m)`. -/
def linealitySpace {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin m)) := S ∩ -S
/-- Definitional unfolding of `linealitySpace`. -/
lemma linealitySpace_def {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    linealitySpace S = S ∩ -S := rfl
/-- Membership characterization for `linealitySpace`. -/
@[simp, grind =] lemma mem_linealitySpace_iff {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} : x ∈ linealitySpace S ↔ x ∈ S ∧ -x ∈ S := Iff.rfl

/-- The lineality subspace of a pointed cone `C` as an `ℝ`-submodule. -/
def coneLinealitySubspace {m : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := linealitySpace (C : Set (EuclideanSpace ℝ (Fin m)))
  zero_mem' := ⟨C.zero_mem, by simp⟩
  add_mem' {x y} hx hy := ⟨C.add_mem hx.1 hy.1, by
    change -(x + y) ∈ C; rw [neg_add, add_comm]; exact C.add_mem hy.2 hx.2⟩
  smul_mem' r {x} hx := by
    rcases le_or_gt 0 r with hr | hr
    · exact ⟨C.smul_mem hr hx.1, by change -(r • x) ∈ C; rw [← smul_neg]; exact C.smul_mem hr hx.2⟩
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
      refine ⟨?_, ?_⟩
      · change r • x ∈ C; rw [show r • x = (-r) • (-x) by rw [neg_smul, smul_neg, neg_neg]]
        exact C.smul_mem hnr hx.2
      · change -(r • x) ∈ C; rw [← neg_smul]; exact C.smul_mem hnr hx.1

/-- Definitional carrier equality for `coneLinealitySubspace`. -/
@[simp] lemma coe_coneLinealitySubspace {m : ℕ}
    (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))) :
    (coneLinealitySubspace C : Set (EuclideanSpace ℝ (Fin m))) = linealitySpace (C : Set _) := rfl
/-- Membership in `coneLinealitySubspace C` holds iff both `x ∈ C` and `-x ∈ C`. -/
@[simp, grind =] lemma mem_coneLinealitySubspace_iff {m : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ coneLinealitySubspace C ↔ x ∈ C ∧ -x ∈ C := Iff.rfl

/-- A pointed cone `C` is pointed (salient) if its lineality space is `{0}`. -/
def IsPointedCone {m : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))) : Prop :=
  coneLinealitySubspace C = ⊥
/-- Definitional unfolding of `IsPointedCone`. -/
lemma isPointedCone_def {m : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))) :
    IsPointedCone C = (coneLinealitySubspace C = ⊥) := rfl

/-- `IsPointedCone C` holds iff `C` is salient (`∀ x ∈ C, x ≠ 0 → -x ∉ C`). -/
theorem isPointedCone_iff_salient {m : ℕ} {C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))} :
    IsPointedCone C ↔ (C : ConvexCone ℝ (EuclideanSpace ℝ (Fin m))).Salient := by
  rw [IsPointedCone, Submodule.eq_bot_iff]
  exact ⟨fun h x hx hne hnx ↦ hne (h x ⟨hx, hnx⟩),
    fun h x ⟨hx, hnx⟩ ↦ by by_contra hne; exact h x hx hne hnx⟩

/-- The positive ray hull $(S)_+ = \{t s \mid 0 \le t,\ s \in S\}$ of a set `S`. -/
def posRayHull {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∃ (t : ℝ) (s : EuclideanSpace ℝ (Fin m)), 0 ≤ t ∧ s ∈ S ∧ y = t • s}
/-- Definitional unfolding of `posRayHull`. -/
lemma posRayHull_def {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    posRayHull S = {y | ∃ (t : ℝ) (s : EuclideanSpace ℝ (Fin m)), 0 ≤ t ∧ s ∈ S ∧ y = t • s} := rfl
/-- Membership characterization for `posRayHull`. -/
@[simp, grind =] lemma mem_posRayHull_iff {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ posRayHull S ↔
      ∃ (t : ℝ) (s : EuclideanSpace ℝ (Fin m)), 0 ≤ t ∧ s ∈ S ∧ y = t • s := Iff.rfl
/-- `posRayHull S` is contained in `PointedCone.hull ℝ S`. -/
lemma posRayHull_subset_hull {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    posRayHull S ⊆ PointedCone.hull ℝ S := by
  rintro _ ⟨t, s, ht, hs, rfl⟩; exact PointedCone.smul_mem _ ht (PointedCone.subset_hull hs)

/-- Equivalence of positive rays up to positive scalar multiplication (`u = t • v`, `t > 0`). -/
def SameRayPos {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : Prop := ∃ t : ℝ, 0 < t ∧ u = t • v
/-- Definitional unfolding of `SameRayPos`. -/
lemma sameRayPos_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    SameRayPos u v = (∃ t : ℝ, 0 < t ∧ u = t • v) := rfl
/-- `SameRayPos` is reflexive. -/
lemma SameRayPos.refl {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : SameRayPos u u :=
  ⟨1, zero_lt_one, (one_smul ℝ u).symm⟩
/-- `SameRayPos` is symmetric. -/
lemma SameRayPos.symm {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)} (h : SameRayPos u v) :
    SameRayPos v u := by
  obtain ⟨t, ht, rfl⟩ := h; exact ⟨t⁻¹, inv_pos.mpr ht, (inv_smul_smul₀ ht.ne' v).symm⟩
/-- `SameRayPos` is transitive. -/
lemma SameRayPos.trans {m : ℕ} {u v w : EuclideanSpace ℝ (Fin m)}
    (h₁ : SameRayPos u v) (h₂ : SameRayPos v w) : SameRayPos u w := by
  obtain ⟨t₁, ht₁, rfl⟩ := h₁; obtain ⟨t₂, ht₂, rfl⟩ := h₂
  exact ⟨t₁ * t₂, mul_pos ht₁ ht₂, smul_smul t₁ t₂ w⟩

/-- A nonzero vector `r` generates an extreme ray of `C` if `r ≠ 0` and
`ℝ ∙₊ r` is a face of `C`. -/
def IsExtremeRay {m : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m)))
    (r : EuclideanSpace ℝ (Fin m)) : Prop := r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf C
/-- Definitional unfolding of `IsExtremeRay`. -/
lemma isExtremeRay_def {m : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m)))
    (r : EuclideanSpace ℝ (Fin m)) : IsExtremeRay C r = (r ≠ 0 ∧ (ℝ ∙₊ r).IsFaceOf C) := rfl

/-- Positive scaling preserves `IsExtremeRay`. -/
lemma IsExtremeRay.smul_pos {m : ℕ} {C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    {r : EuclideanSpace ℝ (Fin m)} (hr : IsExtremeRay C r) {t : ℝ} (ht : 0 < t) :
    IsExtremeRay C (t • r) := by
  refine ⟨smul_ne_zero ht.ne' hr.1, ?_⟩
  have hcone : (ℝ ∙₊ (t • r)) = (ℝ ∙₊ r) := by
    ext x; simp only [PointedCone.mem_hull_singleton]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a * t, mul_nonneg ha ht.le, by rw [← h, smul_smul]⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a * t⁻¹, mul_nonneg ha (inv_nonneg.mpr ht.le), by
        rw [← h, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]⟩⟩
  simpa [hcone] using hr.2

/-- A sequence `α` conically converges to `α_star ≠ 0` if `l i • α i → α_star`
for some `l i > 0`. -/
def ConicallyConverges {m : ℕ} (α : ℕ → EuclideanSpace ℝ (Fin m))
    (α_star : EuclideanSpace ℝ (Fin m)) : Prop :=
  α_star ≠ 0 ∧ ∃ l : ℕ → ℝ, (∀ i, 0 < l i) ∧ Tendsto (fun i ↦ l i • α i) atTop (𝓝 α_star)
/-- Definitional unfolding of `ConicallyConverges`. -/
lemma conicallyConverges_def {m : ℕ} (α : ℕ → EuclideanSpace ℝ (Fin m))
    (α_star : EuclideanSpace ℝ (Fin m)) :
    ConicallyConverges α α_star =
      (α_star ≠ 0 ∧ ∃ l : ℕ → ℝ, (∀ i, 0 < l i) ∧
        Tendsto (fun i ↦ l i • α i) atTop (𝓝 α_star)) := rfl

/-- A set `K` is Motzkin-decomposable if `K = C + D` for compact convex `C` and closed cone `D`. -/
def IsMotzkinDecomposable {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (C : Set (EuclideanSpace ℝ (Fin n))) (D : PointedCone ℝ (EuclideanSpace ℝ (Fin n))),
    IsCompact C ∧ Convex ℝ C ∧ IsClosed (D : Set (EuclideanSpace ℝ (Fin n))) ∧
      K = C + (D : Set (EuclideanSpace ℝ (Fin n)))
/-- Definitional unfolding of `IsMotzkinDecomposable`. -/
lemma isMotzkinDecomposable_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsMotzkinDecomposable K =
      (∃ (C : Set (EuclideanSpace ℝ (Fin n))) (D : PointedCone ℝ (EuclideanSpace ℝ (Fin n))),
        IsCompact C ∧ Convex ℝ C ∧ IsClosed (D : Set (EuclideanSpace ℝ (Fin n))) ∧
          K = C + (D : Set (EuclideanSpace ℝ (Fin n)))) := rfl

/-- Every Motzkin-decomposable set is closed. -/
theorem IsMotzkinDecomposable.isClosed {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsMotzkinDecomposable K) : IsClosed K := by
  obtain ⟨C, D, hCcomp, _, hDclosed, rfl⟩ := hK
  rw [← closure_eq_iff_isClosed, ← seqClosure_eq_closure]
  refine Set.Subset.antisymm (fun x ⟨u, hu, hux⟩ ↦ ?_) subset_seqClosure
  choose c hc d hd hsum using fun k ↦ Set.mem_add.mp (hu k)
  obtain ⟨c_star, hc_star, φ, hφ, hφ_lim⟩ := hCcomp.isSeqCompact hc
  have hd_lim : Tendsto (fun k ↦ d (φ k)) atTop (𝓝 (x - c_star)) := by
    refine ((hux.comp hφ.tendsto_atTop).sub hφ_lim).congr fun k ↦ ?_
    change u (φ k) - c (φ k) = d (φ k); rw [← hsum (φ k)]; abel
  exact Set.mem_add.mpr ⟨c_star, hc_star, x - c_star,
    hDclosed.mem_of_tendsto hd_lim (Eventually.of_forall fun k ↦ hd (φ k)), by abel⟩

/-- Every Motzkin-decomposable set is convex. -/
theorem IsMotzkinDecomposable.convex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsMotzkinDecomposable K) : Convex ℝ K := by
  obtain ⟨C, D, _, hCconv, _, rfl⟩ := hK; exact hCconv.add D.convex

/-- If `C` is compact and nonempty and `D` is a closed pointed cone, then
`Set.recessionCone ℝ (C + (D : Set _)) = D`. -/
theorem recessionCone_compact_add_closedCone {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {D : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hCcomp : IsCompact C) (hCne : C.Nonempty)
    (hDclosed : IsClosed (D : Set (EuclideanSpace ℝ (Fin n)))) :
    (Set.recessionCone ℝ (C + (D : Set (EuclideanSpace ℝ (Fin n)))) :
      Set (EuclideanSpace ℝ (Fin n))) = D := by
  ext v; constructor
  · intro hv; obtain ⟨c₀, hc₀⟩ := hCne
    have hmem (k : ℕ) : c₀ + (k : ℝ) • v ∈ C + (D : Set (EuclideanSpace ℝ (Fin n))) :=
      Set.mem_recessionCone.mp hv c₀ (Set.mem_add.mpr ⟨c₀, hc₀, 0, D.zero_mem, add_zero c₀⟩)
        (k : ℝ) (Nat.cast_nonneg k)
    choose c hc d hd hsum using hmem
    obtain ⟨M, hM⟩ := hCcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hdist (k : ℕ) : ‖c k‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM (hc k)
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) • (c₀ - c k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun k : ℕ ↦ (‖c₀‖ + M) / k)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right
          ((norm_sub_le c₀ (c k)).trans (add_le_add (le_refl ‖c₀‖) (hdist k))) (Nat.cast_nonneg k)
      · exact (tendsto_const_nhds (x := ‖c₀‖ + M)).div_atTop tendsto_natCast_atTop_atTop
    have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) • d k) atTop (𝓝 v) := by
      have hev : ∀ᶠ k : ℕ in atTop, ((k : ℝ)⁻¹) • d k = v + ((k : ℝ)⁻¹) • (c₀ - c k) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hsum_k : c k + d k = c₀ + (k : ℝ) • v := hsum k
        have hd_eq : d k = (k : ℝ) • v + (c₀ - c k) := calc
          d k = (c k + d k) - c k := by abel
          _ = (c₀ + (k : ℝ) • v) - c k := by rw [hsum_k]
          _ = (k : ℝ) • v + (c₀ - c k) := by abel
        rw [hd_eq, smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.mpr hk).ne', one_smul]
      have hseq_lim : Tendsto (fun k : ℕ ↦ v + ((k : ℝ)⁻¹) • (c₀ - c k)) atTop (𝓝 v) := by
        simpa using (tendsto_const_nhds (x := v)).add htend
      exact hseq_lim.congr' (hev.mono fun _ h ↦ h.symm)
    exact hDclosed.mem_of_tendsto hseq
      (Eventually.of_forall fun k ↦ D.smul_mem (inv_nonneg.mpr (Nat.cast_nonneg k)) (hd k))
  · intro hv; rw [SetLike.mem_coe, Set.mem_recessionCone]
    intro x hx t ht; obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_add.mpr ⟨c, hc, d + t • v, D.add_mem hd (D.smul_mem ht hv), by abel⟩

/-- The $\pi$-face $\{x \in K \mid (\langle \pi, x \rangle : \mathrm{EReal}) = \sigma_K(\pi)\}$. -/
def piFace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (π : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {x ∈ K | (⟪π, x⟫_ℝ : EReal) = supportFun K π}
/-- Definitional unfolding of `piFace`. -/
lemma piFace_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (π : EuclideanSpace ℝ (Fin n)) :
    piFace K π = {x ∈ K | (⟪π, x⟫_ℝ : EReal) = supportFun K π} := rfl
/-- Membership characterization for `piFace`. -/
@[simp, grind =] lemma mem_piFace_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ piFace K π ↔ x ∈ K ∧ (⟪π, x⟫_ℝ : EReal) = supportFun K π := Iff.rfl
/-- `piFace K π` is a subset of `K`. -/
lemma piFace_subset {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (π : EuclideanSpace ℝ (Fin n)) :
    piFace K π ⊆ K := fun _ hx ↦ hx.1

/-- `piFace K π` is a nonempty supporting face of `K`. -/
def IsSupportingFace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n)) : Prop := π ≠ 0 ∧ supportFun K π < ⊤ ∧ (piFace K π).Nonempty
/-- Definitional unfolding of `IsSupportingFace`. -/
lemma isSupportingFace_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n)) :
    IsSupportingFace K π = (π ≠ 0 ∧ supportFun K π < ⊤ ∧ (piFace K π).Nonempty) := rfl

/-- When `K` is closed, `piFace K π` is closed. -/
lemma isClosed_piFace {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (π : EuclideanSpace ℝ (Fin n)) : IsClosed (piFace K π) := by
  cases hs : supportFun K π with
  | bot => rw [show piFace K π = ∅ by ext x; simp [piFace, hs]]; exact isClosed_empty
  | coe r =>
    rw [show piFace K π = K ∩ {x | ⟪π, x⟫_ℝ = r} by ext x; simp [piFace, hs]]
    exact hK.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  | top => rw [show piFace K π = ∅ by ext x; simp [piFace, hs]]; exact isClosed_empty

/-- When `K` is convex, `piFace K π` is convex. -/
lemma convex_piFace {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (π : EuclideanSpace ℝ (Fin n)) : Convex ℝ (piFace K π) := by
  cases hs : supportFun K π with
  | bot => rw [show piFace K π = ∅ by ext x; simp [piFace, hs]]; exact convex_empty
  | coe r =>
    rw [show piFace K π = K ∩ (innerSL ℝ π) ⁻¹' {r} by ext x; simp [piFace, hs]]
    exact hK.inter ((convex_singleton r).linear_preimage (innerSL ℝ π).toLinearMap)
  | top => rw [show piFace K π = ∅ by ext x; simp [piFace, hs]]; exact convex_empty

/-! ### 5. Preliminary and Section 3 combinatorial lemmas -/

/-- **Dickson's lemma (antichain form)**: every antichain in `Fin n → ℕ` under `≤` is finite. -/
theorem dickson_finite_of_isAntichain {n : ℕ} {A : Set (Fin n → ℕ)}
    (hA : IsAntichain (· ≤ ·) A) : A.Finite := WellQuasiOrderedLE.finite_of_isAntichain hA
/-- **Dickson's lemma on `↥X`**: every antichain in `↥X` under componentwise `≤` is finite. -/
theorem dickson_subtype_finite_of_isAntichain {n : ℕ} (X : Set (Fin n → ℕ))
    {A : Set X} (hA : IsAntichain (· ≤ ·) A) : A.Finite := by
  have hA' : IsAntichain (· ≤ ·) (Subtype.val '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
    exact hA hx hy (fun h ↦ hne (congrArg Subtype.val h)) hle
  exact (dickson_finite_of_isAntichain hA').of_finite_image Subtype.val_injective.injOn

/-- **Dickson's lemma**: for any `X ⊆ Fin n → ℕ`, the poset `(X, ≤)` has no infinite
antichain. -/
theorem dickson_no_infinite_antichain {n : ℕ} (X : Set (Fin n → ℕ))
    {A : Set X} (hA : IsAntichain (· ≤ ·) A) : ¬ A.Infinite :=
  (dickson_subtype_finite_of_isAntichain X hA).not_infinite

/-- **Folklore monotone-subsequence lemma**: every `f : ℕ → Fin m → ℕ` has a strictly monotone
subsequence `φ` with `f ∘ φ` monotone. -/
theorem exists_strictMono_and_monotone_comp_nat_vec {m : ℕ} (f : ℕ → Fin m → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (f ∘ φ) := by
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Fin m → ℕ)).exists_monotone_subseq f
  exact ⟨g, g.strictMono, fun a b hab ↦ hg a b hab⟩

/-- **Uniqueness of conical limits up to positive scaling**: if `α` conically converges to both
`α_star` and `β_star`, then `α_star = l • β_star` for `l = ‖α_star‖ / ‖β_star‖ > 0`. -/
theorem conicallyConverges_unique_ray {m : ℕ} {α : ℕ → EuclideanSpace ℝ (Fin m)}
    {α_star β_star : EuclideanSpace ℝ (Fin m)}
    (hα : ConicallyConverges α α_star) (hβ : ConicallyConverges α β_star) :
    ∃ l : ℝ, 0 < l ∧ α_star = l • β_star := by
  rcases hα with ⟨hα_ne, γ, hγ_pos, hγ_tend⟩
  rcases hβ with ⟨hβ_ne, μ, hμ_pos, hμ_tend⟩
  have hnorm_α : 0 < ‖α_star‖ := norm_pos_iff.mpr hα_ne
  have hnorm_β : 0 < ‖β_star‖ := norm_pos_iff.mpr hβ_ne
  have hratio : Tendsto (fun i ↦ γ i / μ i) atTop (𝓝 (‖α_star‖ / ‖β_star‖)) := by
    have hev : ∀ᶠ i in atTop, γ i / μ i = ‖γ i • α i‖ / ‖μ i • α i‖ := by
      filter_upwards [hμ_tend.norm.eventually_ne hnorm_β.ne'] with i hi
      have hα_nz : ‖α i‖ ≠ 0 := fun h0 ↦ hi (by rw [norm_smul, h0, mul_zero])
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hγ_pos i).le,
        Real.norm_of_nonneg (hμ_pos i).le, mul_div_mul_right _ _ hα_nz]
    exact (hγ_tend.norm.div hμ_tend.norm hnorm_β.ne').congr' (hev.mono fun _ h ↦ h.symm)
  have hsmul : Tendsto (fun i ↦ (γ i / μ i) • (μ i • α i)) atTop
      (𝓝 ((‖α_star‖ / ‖β_star‖) • β_star)) := hratio.smul hμ_tend
  have hsame : (fun i ↦ (γ i / μ i) • (μ i • α i)) = fun i ↦ γ i • α i := by
    ext i; rw [smul_smul, div_mul_cancel₀ _ (hμ_pos i).ne']
  rw [hsame] at hsmul
  exact ⟨‖α_star‖ / ‖β_star‖, div_pos hnorm_α hnorm_β, tendsto_nhds_unique hγ_tend hsmul⟩

private instance instAddMonoidFGIntSubgroupFin {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) :
    AddMonoid.FG L := by
  have hgroup : AddGroup.FG L := by
    rw [AddGroup.fg_iff_addSubgroup_fg, AddSubgroup.fg_iff]
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule L)
    refine ⟨(s : Set (Fin n → ℤ)), le_antisymm ?_ ?_, s.finite_toSet⟩
    · rw [AddSubgroup.closure_le]; intro x hx
      change x ∈ AddSubgroup.toIntSubmodule L; rw [← hs]; exact Submodule.subset_span hx
    · intro x hx; have hx' : x ∈ AddSubgroup.toIntSubmodule L := hx; rw [← hs] at hx'
      refine Submodule.span_induction (fun _ hy ↦ AddSubgroup.subset_closure hy)
        (AddSubgroup.zero_mem _) (fun _ _ _ _ ↦ AddSubgroup.add_mem _)
        (fun a _ _ hy ↦ by simpa using AddSubgroup.zsmul_mem _ hy a) hx'
  exact hgroup

/-- **Gordan's lemma / Hilbert basis**: for `L : AddSubgroup (Fin n → ℤ)` and a rational
polyhedral cone `C`, there exists a finite `G ⊆ L ∩ {z | intVec z ∈ C}` generating all of
`L ∩ {z | intVec z ∈ C}` over `ℕ`. -/
theorem gordan_hilbert_basis {n : ℕ} (L : AddSubgroup (Fin n → ℤ))
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hC : IsRationalPolyhedralCone C) :
    ∃ G : Finset (Fin n → ℤ),
      (∀ g ∈ G, g ∈ L ∧ intVec g ∈ C) ∧
      ∀ x ∈ L, intVec x ∈ C → ∃ c : (Fin n → ℤ) → ℕ, x = ∑ g ∈ G, c g • g := by
  classical
  obtain ⟨k, A, hC_eq⟩ := isRationalPolyhedralCone_iff_exists_int_halfspaces.mp hC
  let ℓ : Fin k → (L →+ ℤ) := fun i ↦
    { toFun := fun x ↦ -(∑ j : Fin n, A i j * x.1 j)
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [AddSubgroup.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add] }
  have hmem_iff (x : L) : intVec x.1 ∈ C ↔ x ∈ AddMonoidHom.nonnegSubmonoid ℓ := by
    have hxC : intVec x.1 ∈ C ↔ ∀ i, ⟪intVec (A i), intVec x.1⟫_ℝ ≤ 0 := by
      simpa using congrArg (intVec x.1 ∈ ·) hC_eq
    rw [hxC, AddMonoidHom.mem_nonnegSubmonoid_iff]
    refine forall_congr' fun i ↦ ?_
    have hinner : ⟪intVec (A i), intVec x.1⟫_ℝ = ((∑ j : Fin n, A i j * x.1 j : ℤ) : ℝ) := by
      rw [inner_intVec_left]; push_cast; exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hinner]
    exact (Int.cast_nonpos (R := ℝ)).trans
      (show (∑ j : Fin n, A i j * x.1 j : ℤ) ≤ 0 ↔ 0 ≤ -(∑ j : Fin n, A i j * x.1 j) by omega)
  obtain ⟨S_set, hS_eq⟩ := (AddSubmonoid.exists_finite_of_isAddFG (AddMonoidHom.nonnegSubmonoid ℓ))
  let S : Finset L := hS_eq.1.toFinset
  let G : Finset (Fin n → ℤ) := S.image Subtype.val
  refine ⟨G, ?_, ?_⟩
  · intro g hg; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨s.2, (hmem_iff s).mpr
      (hS_eq.2 ▸ AddSubmonoid.subset_closure (hS_eq.1.mem_toFinset.mp hs))⟩
  · intro x hxL hxC
    have hx_cl : (⟨x, hxL⟩ : L) ∈ AddSubmonoid.closure (S_set : Set L) :=
      hS_eq.2.symm ▸ (hmem_iff ⟨x, hxL⟩).mp hxC
    have hind : ∀ y : L, y ∈ AddSubmonoid.closure (S_set : Set L) →
        ∃ c : (Fin n → ℤ) → ℕ, y.1 = ∑ g ∈ G, c g • g := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem s hs =>
        refine ⟨Pi.single s.1 1, ?_⟩
        have hsG : s.1 ∈ G := Finset.mem_image.mpr ⟨s, hS_eq.1.mem_toFinset.mpr hs, rfl⟩
        rw [Finset.sum_eq_single s.1
          (fun b _ hb ↦ by simp [hb])
          (fun h ↦ False.elim (h hsG))]
        simp
      | zero => exact ⟨0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨cy, hcy⟩ := hy; obtain ⟨cz, hcz⟩ := hz
        refine ⟨cy + cz, ?_⟩
        have hadd := congrArg₂ (· + ·) hcy hcz
        simpa [add_smul, Finset.sum_add_distrib] using hadd
    exact hind ⟨x, hxL⟩ hx_cl

/-- **Infinite chain extraction with equal fractional inner product**: given a rational polyhedral
cone `C`, `v : ℕ → Fin n → ℤ` in `C`, and `q_star : Fin n → ℚ`, there exist infinite `I : Set ℕ`
and `i_star ∈ I` such that for all `i ∈ I`, `intVec (v i) - intVec (v i_star) ∈ C` and
`Int.fract ⟪intVec (v i), ratVec q_star⟫_ℝ = Int.fract ⟪intVec (v i_star), ratVec q_star⟫_ℝ`. -/
theorem exists_infinite_chain_sub_mem_cone_fract_eq {n : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hC : IsRationalPolyhedralCone C)
    (v : ℕ → Fin n → ℤ) (hv : ∀ i, intVec (v i) ∈ C) (q_star : Fin n → ℚ) :
    ∃ (I : Set ℕ) (i_star : ℕ), I.Infinite ∧ i_star ∈ I ∧
      ∀ i ∈ I, intVec (v i) - intVec (v i_star) ∈ C ∧
        Int.fract ⟪intVec (v i), ratVec q_star⟫_ℝ =
          Int.fract ⟪intVec (v i_star), ratVec q_star⟫_ℝ := by
  classical
  obtain ⟨G, hG_mem, hG_gen⟩ := gordan_hilbert_basis (⊤ : AddSubgroup (Fin n → ℤ)) hC
  let e : Fin G.card ≃ G := G.equivFin.symm
  have hrep (i : ℕ) : ∃ μv : Fin G.card → ℕ, v i = ∑ j : Fin G.card, μv j • (e j).1 := by
    obtain ⟨c, hc⟩ := hG_gen (v i) trivial (hv i); refine ⟨fun j ↦ c (e j).1, ?_⟩
    rw [hc, ← Finset.sum_attach (s := G) (f := fun g ↦ c g • g)]
    exact (Fintype.sum_equiv e _ (fun g : G ↦ c g.1 • g.1) fun _ ↦ rfl).symm
  choose μ hμ using hrep
  obtain ⟨φ, hφ_strict, hφ_mono⟩ := exists_strictMono_and_monotone_comp_nat_vec μ
  let D : ℕ := ∏ k : Fin n, (q_star k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (q_star k).den_pos
  let q_num : Fin n → ℤ := fun k ↦ (q_star k).num * ((D / (q_star k).den : ℕ) : ℤ)
  have hq_eq (k : Fin n) : (q_star k : ℝ) = (q_num k : ℝ) / (D : ℝ) := by
    have hmul : (q_star k).den * (D / (q_star k).den) = D :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    have hq : ((q_star k).num : ℝ) = (q_star k : ℝ) * ((q_star k).den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (q_star k).den_ne_zero)]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hD_pos.ne')]
    calc (q_star k : ℝ) * (D : ℝ)
        = (q_star k : ℝ) * ((q_star k).den * (D / (q_star k).den) : ℕ) := by rw [hmul]
      _ = ((q_star k).num : ℝ) * ((D / (q_star k).den : ℕ) : ℝ) := by push_cast; rw [hq, mul_assoc]
      _ = (q_num k : ℝ) := by dsimp only [q_num]; push_cast; rfl
  have hinner_eq (i : ℕ) :
      ⟪intVec (v i), ratVec q_star⟫_ℝ = ((∑ k : Fin n, v i k * q_num k : ℤ) : ℝ) / (D : ℝ) := by
    rw [inner_intVec_left]; simp only [ratVec_ofLp, hq_eq, mul_div_assoc', ← Finset.sum_div]
    congr 1; push_cast; rfl
  let rem : ℕ → Fin D := fun i ↦
    ⟨((∑ k : Fin n, v (φ i) k * q_num k) % (D : ℤ)).toNat, by
      have hDZ : (0 : ℤ) < D := Int.natCast_pos.mpr hD_pos
      have h1 := Int.emod_nonneg (∑ k : Fin n, v (φ i) k * q_num k) hDZ.ne'
      have h2 := Int.emod_lt_of_pos (∑ k : Fin n, v (φ i) k * q_num k) hDZ; omega⟩
  obtain ⟨r, hr_coe⟩ := Finite.exists_infinite_fiber rem
  let J : Set ℕ := rem ⁻¹' {r}
  have hr_inf : J.Infinite := Set.infinite_coe_iff.mp hr_coe
  let a_star : ℕ := Nat.find hr_inf.nonempty
  have ha_star_mem : a_star ∈ J := Nat.find_spec hr_inf.nonempty
  refine ⟨φ '' J, φ a_star, hr_inf.image hφ_strict.injective.injOn, ⟨a_star, ha_star_mem, rfl⟩, ?_⟩
  rintro _ ⟨a, haJ, rfl⟩
  have hale : a_star ≤ a := Nat.find_min' hr_inf.nonempty haJ
  have hsub : v (φ a) - v (φ a_star) =
      ∑ j : Fin G.card, (μ (φ a) j - μ (φ a_star) j) • (e j).1 := by
    rw [hμ (φ a), hμ (φ a_star), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : μ (φ a_star) j ≤ μ (φ a) j := hφ_mono hale j
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, ← sub_smul]
    have hnat : ((μ (φ a) j : ℤ) - (μ (φ a_star) j : ℤ)) =
        ((μ (φ a) j - μ (φ a_star) j : ℕ) : ℤ) := by omega
    rw [hnat, Nat.cast_smul_eq_nsmul]
  have hmemC : intVec (v (φ a)) - intVec (v (φ a_star)) ∈ C := by
    rw [← intVec_sub, hsub, intVec_sum]
    exact C.sum_mem fun j _ ↦ by
      rw [intVec_nsmul]; exact C.smul_mem (Nat.cast_nonneg _) (hG_mem (e j).1 (e j).2).2
  have hmod_eq :
      (∑ k : Fin n, v (φ a) k * q_num k) % (D : ℤ) =
        (∑ k : Fin n, v (φ a_star) k * q_num k) % (D : ℤ) := by
    have hDZ : (0 : ℤ) < D := Int.natCast_pos.mpr hD_pos
    have h1 := Int.emod_nonneg (∑ k : Fin n, v (φ a) k * q_num k) hDZ.ne'
    have h2 := Int.emod_nonneg (∑ k : Fin n, v (φ a_star) k * q_num k) hDZ.ne'
    have hval := congrArg Fin.val (show rem a = rem a_star from Eq.trans haJ (Eq.symm ha_star_mem))
    dsimp only [rem] at hval; omega
  have hdiv_fract (z : ℤ) : Int.fract ((z : ℝ) / (D : ℝ)) = ((z % (D : ℤ) : ℤ) : ℝ) / (D : ℝ) := by
    have hDZ : (0 : ℤ) < D := Int.natCast_pos.mpr hD_pos
    have hDreal : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    have hdiv_eq : z = (D : ℤ) * (z / (D : ℤ)) + z % (D : ℤ) := (Int.mul_ediv_add_emod z D).symm
    have hfloor : ⌊(z : ℝ) / (D : ℝ)⌋ = z / (D : ℤ) := by
      rw [Int.floor_eq_iff, le_div_iff₀ hDreal, div_lt_iff₀ hDreal]
      have h1 := Int.emod_nonneg z hDZ.ne'; have h2 := Int.emod_lt_of_pos z hDZ
      exact ⟨by exact_mod_cast (by nlinarith : (z / (D : ℤ)) * (D : ℤ) ≤ z),
        by exact_mod_cast (by nlinarith : z < (z / (D : ℤ) + 1) * (D : ℤ))⟩
    rw [Int.fract, hfloor]
    have hz_real : (z : ℝ) = (D : ℝ) * (z / (D : ℤ) : ℤ) + (z % (D : ℤ) : ℤ) := by
      exact_mod_cast hdiv_eq
    field_simp [hDreal.ne']; linarith
  exact ⟨hmemC, by rw [hinner_eq (φ a), hinner_eq (φ a_star), hdiv_fract, hdiv_fract, hmod_eq]⟩

end Papers.arxiv_2106_00295
