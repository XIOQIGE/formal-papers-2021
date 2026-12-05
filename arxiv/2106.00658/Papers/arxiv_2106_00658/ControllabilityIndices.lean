module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schönlein, "Feedback equivalence
   and uniform ensemble reachability", arXiv:2106.00658, https://arxiv.org/abs/2106.00658, DOI:
   https://doi.org/10.1016/j.laa.2022.03.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00658.FeedbackEnsemble

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Sort
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Controllability Indices and Remark 1

Formalization of controllability indices and the full-feedback continuation theorem (Section 4,
``, lines 1168–1177 of `main.tex`,
`arXiv:2106.00658`) under standard Lean axioms:

1. **Controllability indices and full feedback invariance (lines 1168–1171)**:
   `controllabilityIndices` (conjugate partition of step-by-step reachability rank increments),
   monotonicity `controllabilityIndices_antitone`, full-feedback invariance
   `controllabilityIndices_smul_fullFeedback` and `controllabilityIndices_eq_of_fullFeedbackEquiv`,
   decreasing merge-sort identity `controllabilityIndices_eq_mergeSort_kroneckerIndices`,
   permutation existence `exists_perm_controllabilityIndices_eq_kroneckerIndices_comp`, nonzero
   equivalence `controllabilityIndices_pos_of_forall_pos`
   (`\cite[p.~301]{fuhrmann2015mathematics}`), and controllability characterization
   `sum_controllabilityIndices_eq_iff_isControllable`.
2. **Remark 1 (lines 1175–1177, full Sontag input-mixing continuation proof)**:
   `fullFeedbackEquiv_brunovskyBlock_of_controllabilityIndices_eq_homeomorph_unitInterval`,
   `fullFeedbackEquiv_brunovskyBlock_of_controllabilityIndices_eq_isJordanArc`,
   `multi_uer_fullFeedback_of_homeomorph_unitInterval`, and
   `multi_uer_fullFeedback_of_isJordanArc`, showing that every continuous complex pair `(A, B)` over
   a planar Jordan arc `K ⊆ ℂ` (or `P ≃ₜ unitInterval`) whose controllability indices are constant
   and sum to `n` admits a full feedback transformation `(T, F, S) : FullFeedback` rendering
   `(T, F, S) • (A, B)` Brunovsky-canonical and uniformly ensemble reachable.

See `Papers.arxiv_2106_00658.HermiteKroneckerExample` for the strict-extension witness
`remark1_strict_extension_witness` and Example 1 (``, lines 1188–1342).
-/

public section

namespace Papers.arxiv_2106_00658

open Matrix Polynomial
open scoped unitInterval

/-! ### 1. Controllability indices and full feedback invariance -/

section ControllabilityIndices

private lemma finrank_reachableSubmoduleUpTo_eq_sum_min {K : Type*} [Field K] (n : ℕ) {m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) {k : ℕ} (hk : k ≤ n) :
    Module.finrank K (reachableSubmoduleUpTo A B k) =
      ∑ j : Fin m, min k (kroneckerIndices A B j) := by
  let κ := kroneckerIndices A B
  let v : (Σ j : Fin m, Fin (min k (κ j))) → (Fin n → K) := fun p ↦ A ^ (p.2 : ℕ) *ᵥ B.col p.1
  let ι : (Σ j : Fin m, Fin (min k (κ j))) → (Σ j : Fin m, Fin (κ j)) :=
    fun p ↦ ⟨p.1, Fin.castLE (min_le_right k (κ p.1)) p.2⟩
  have hι_inj : Function.Injective ι := by
    rintro ⟨j₁, l₁⟩ ⟨j₂, l₂⟩ h; have hj : j₁ = j₂ := congrArg Sigma.fst h; subst hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun p : Σ j : Fin m, Fin (κ j) ↦
      (p.2 : ℕ)) h)))
  have hli : LinearIndependent K v := (linearIndependent_kroneckerBasis A B).comp ι hι_inj
  have hsp : Submodule.span K (Set.range v) = reachableSubmoduleUpTo A B k := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨⟨j, l⟩, rfl⟩; dsimp only [v]
      rw [show A ^ (l : ℕ) *ᵥ B.col j = (A ^ (l : ℕ) * B) *ᵥ Pi.single j 1 by
        rw [← mulVec_mulVec, mulVec_single_one]]
      exact pow_mul_mulVec_mem_reachableSubmoduleUpTo
        (lt_of_lt_of_le l.isLt (min_le_left k (κ j))) _
    · rcases eq_or_lt_of_le hk with rfl | hklt
      · have heq : reachableSubmoduleUpTo A B k = controllabilitySubspace A B := by
          simpa [Fintype.card_fin] using (reachableSubmoduleUpTo_card A B).trans
            (controllabilitySubspace_eq_reachableSubmodule A B).symm
        rw [heq, ← span_kroneckerBasis A B, Submodule.span_le]; rintro _ ⟨⟨j, l⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨j, ⟨(l : ℕ),
          lt_min (lt_of_lt_of_le l.isLt (kroneckerIndices_le A B j)) l.isLt⟩⟩, rfl⟩
      · rw [reachableSubmoduleUpTo_def]; refine iSup₂_le fun r hr ↦ ?_; rintro _ ⟨w, rfl⟩
        have hsum : (A ^ r * B) *ᵥ w = ∑ j : Fin m, w j • (A ^ r *ᵥ B.col j) := by
          ext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, col_apply]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        change (A ^ r * B) *ᵥ w ∈ Submodule.span K (Set.range v); rw [hsum]
        refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        let p₀ : Lex (Fin n × Fin m) := toLex (⟨k, hklt⟩, ⟨0, Fin.pos j⟩)
        have hmem : A ^ r *ᵥ B.col j ∈ Submodule.span K ((fun p : Lex (Fin n × Fin m) ↦
            A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) '' {q | q < p₀}) :=
          Submodule.subset_span ⟨toLex (⟨r, lt_trans (Finset.mem_range.mp hr) hklt⟩, j),
            Prod.Lex.lt_iff.mpr (Or.inl (Fin.lt_def.mpr (Finset.mem_range.mp hr))), rfl⟩
        rw [← Submodule.span_greedyPivotSet_Iio] at hmem
        exact Submodule.span_le.mpr (by
          rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩; change q < p₀ at hq2; rw [Prod.Lex.lt_iff] at hq2
          have hq_lt_k : ((ofLex q).1 : ℕ) < k :=
            hq2.elim id fun ⟨_, hj⟩ ↦ absurd hj (Nat.not_lt_zero _)
          exact Submodule.subset_span ⟨⟨(ofLex q).2, ⟨((ofLex q).1 : ℕ), lt_min hq_lt_k
            ((isKroneckerPivot_iff_val_lt A B (ofLex q).1 (ofLex q).2).mp
              (Submodule.mem_greedyPivotSet.mp hq1))⟩⟩, rfl⟩) hmem
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_sigma]; dsimp only [κ]; simp

private lemma finrank_reachableSubmoduleUpTo_diff {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (k : Fin n) :
    Module.finrank K (reachableSubmoduleUpTo A B ((k : ℕ) + 1)) -
        Module.finrank K (reachableSubmoduleUpTo A B (k : ℕ)) =
      (Finset.filter (fun j : Fin m ↦ (k : ℕ) < kroneckerIndices A B j) Finset.univ).card := by
  rw [finrank_reachableSubmoduleUpTo_eq_sum_min n A B k.isLt,
    finrank_reachableSubmoduleUpTo_eq_sum_min n A B (Nat.le_of_lt k.isLt)]
  have hsub : ∑ j : Fin m, min ((k : ℕ) + 1) (kroneckerIndices A B j) -
      ∑ j : Fin m, min (k : ℕ) (kroneckerIndices A B j) =
      ∑ j : Fin m, (min ((k : ℕ) + 1) (kroneckerIndices A B j) -
        min (k : ℕ) (kroneckerIndices A B j)) := by
    refine Nat.sub_eq_of_eq_add ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (Nat.sub_add_cancel (min_le_min (Nat.le_succ _) le_rfl)).symm
  rw [hsub, Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkj : (k : ℕ) < kroneckerIndices A B j
  · simp [hkj, Nat.min_eq_left hkj.le]
  · have hk' : kroneckerIndices A B j ≤ (k : ℕ) := not_lt.mp hkj
    simp [hkj, Nat.min_eq_right hk', Nat.min_eq_right (hk'.trans (Nat.le_succ _))]

/-- The $i$-th **controllability index** (`controllabilityIndices A B i`) of `(A, B)` over `K`,
defined via the conjugate partition of `dim ℛ_{k+1}(A, B) - dim ℛ_k(A, B)`. -/
@[expose] noncomputable def controllabilityIndices {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (i : Fin m) : ℕ :=
  (Finset.filter (fun k : Fin n ↦
    (i : ℕ) < Module.finrank K (reachableSubmoduleUpTo A B ((k : ℕ) + 1)) -
      Module.finrank K (reachableSubmoduleUpTo A B (k : ℕ))) Finset.univ).card

/-- Definitional unfolding of `controllabilityIndices`. -/
theorem controllabilityIndices_def {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (i : Fin m) :
    controllabilityIndices A B i =
      (Finset.filter (fun k : Fin n ↦
        (i : ℕ) < Module.finrank K (reachableSubmoduleUpTo A B ((k : ℕ) + 1)) -
          Module.finrank K (reachableSubmoduleUpTo A B (k : ℕ))) Finset.univ).card := rfl

/-- The controllability indices `controllabilityIndices A B` are decreasing (`Antitone`). -/
theorem controllabilityIndices_antitone {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Antitone (controllabilityIndices A B) := fun _ _ hij ↦
  Finset.card_le_card fun _ hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hij (Finset.mem_filter.mp hk).2⟩

/-- Every controllability index is at most the state dimension `n`. -/
theorem controllabilityIndices_le {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (i : Fin m) :
    controllabilityIndices A B i ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma reachableSubmoduleUpTo_add_mul {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (F : Matrix (Fin m) (Fin n) R)
    (N : ℕ) :
    reachableSubmoduleUpTo (A + B * F) B N = reachableSubmoduleUpTo A B N := by
  have hle : ∀ (M : Matrix (Fin n) (Fin n) R) (G : Matrix (Fin m) (Fin n) R) (k : ℕ),
      reachableSubmoduleUpTo (M + B * G) B k ≤ reachableSubmoduleUpTo M B k := fun M G k ↦ by
    have hmapM : ∀ r : ℕ, Submodule.map M.mulVecLin (reachableSubmoduleUpTo M B r) ≤
        reachableSubmoduleUpTo M B (r + 1) := fun r ↦ by
      rw [reachableSubmoduleUpTo_def, Submodule.map_iSup]; refine iSup_le fun s ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hs ↦ ?_; rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      change M *ᵥ ((M ^ s * B) *ᵥ v) ∈ reachableSubmoduleUpTo M B (r + 1)
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (Nat.succ_lt_succ (Finset.mem_range.mp hs)) v
    have hpow : ∀ r : ℕ, ∀ v : Fin m → R,
        ((M + B * G) ^ r * B) *ᵥ v ∈ reachableSubmoduleUpTo M B (r + 1) := fun r ↦ by
      induction r with
      | zero => intro v; simpa using pow_mul_mulVec_mem_reachableSubmoduleUpTo Nat.zero_lt_one v
      | succ r ih =>
        intro v; rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec v (M + B * G) _, add_mulVec]
        refine add_mem (hmapM (r + 1) (Submodule.mem_map_of_mem (ih v))) ?_
        rw [show (B * G) *ᵥ (((M + B * G) ^ r * B) *ᵥ v) =
            (M ^ 0 * B) *ᵥ (G *ᵥ (((M + B * G) ^ r * B) *ᵥ v)) by
          rw [pow_zero, Matrix.one_mul, ← mulVec_mulVec]]
        exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (Nat.succ_pos (r + 1)) _
    rw [reachableSubmoduleUpTo_def]; refine iSup₂_le fun r hr ↦ ?_; rintro _ ⟨v, rfl⟩
    exact reachableSubmoduleUpTo_mono M B (Nat.succ_le_of_lt (Finset.mem_range.mp hr)) (hpow r v)
  refine le_antisymm (hle A F N) ?_
  simpa [Matrix.mul_neg] using hle (A + B * F) (-F) N

private lemma reachableSubmoduleUpTo_mul_right_of_isUnit {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) {S : Matrix (Fin m) (Fin m) R}
    (hS : IsUnit S.det) (N : ℕ) :
    reachableSubmoduleUpTo A (B * S) N = reachableSubmoduleUpTo A B N := by
  have hle : ∀ (M : Matrix (Fin n) (Fin m) R) (W : Matrix (Fin m) (Fin m) R),
      reachableSubmoduleUpTo A (M * W) N ≤ reachableSubmoduleUpTo A M N := fun M W ↦ by
    rw [reachableSubmoduleUpTo_def]; refine iSup₂_le fun k hk ↦ ?_; rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (Finset.mem_range.mp hk) _
  refine le_antisymm (hle B S) ?_
  have hback := hle (B * S) S⁻¹
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS, Matrix.mul_one] at hback

private lemma reachableSubmoduleUpTo_conj_of_isUnit {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) {T : Matrix (Fin n) (Fin n) R}
    (hT : IsUnit T.det) (N : ℕ) :
    reachableSubmoduleUpTo (T * A * T⁻¹) (T * B) N =
      Submodule.map T.mulVecLin (reachableSubmoduleUpTo A B N) := by
  have hpow : ∀ k : ℕ, (T * A * T⁻¹) ^ k * (T * B) = T * (A ^ k * B) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc (T * A * T⁻¹) T (A ^ k * B),
        Matrix.mul_assoc (T * A) T⁻¹ T, Matrix.nonsing_inv_mul T hT, Matrix.mul_one,
        Matrix.mul_assoc T A (A ^ k * B), ← Matrix.mul_assoc A (A ^ k) B, ← pow_succ']
  rw [reachableSubmoduleUpTo_def, reachableSubmoduleUpTo_def, Submodule.map_iSup]
  refine iSup_congr fun k ↦ ?_; rw [Submodule.map_iSup]
  refine iSup_congr fun _ ↦ ?_; rw [hpow k]; ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
  · rintro ⟨u, rfl⟩; exact ⟨(A ^ k * B) *ᵥ u, ⟨u, rfl⟩, mulVec_mulVec u T (A ^ k * B)⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, (mulVec_mulVec u T (A ^ k * B)).symm⟩

/-- Pointwise invariance of `controllabilityIndices` under the `FullFeedback` group action. -/
theorem controllabilityIndices_smul_fullFeedback
    {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    (g : FullFeedback P n m 𝕜) (A : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    controllabilityIndices ((g • (A, B)).1 θ) ((g • (A, B)).2 θ) =
      controllabilityIndices (A θ) (B θ) := by
  have hrank : ∀ N : ℕ,
      Module.finrank 𝕜 (reachableSubmoduleUpTo ((g • (A, B)).1 θ) ((g • (A, B)).2 θ) N) =
        Module.finrank 𝕜 (reachableSubmoduleUpTo (A θ) (B θ) N) := fun N ↦ by
    rw [FullFeedback.smul_fst_apply, FullFeedback.smul_snd_apply]
    have hT := g.isUnit_det_toT θ
    have hSinv := Matrix.isUnit_nonsing_inv_det _ (g.isUnit_det_toS θ)
    have hinj : Function.Injective (g.toT θ).mulVecLin :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hT)
    rw [Matrix.mul_assoc (g.toT θ) (B θ) (g.toS θ)⁻¹,
      reachableSubmoduleUpTo_conj_of_isUnit _ _ hT N,
      ((reachableSubmoduleUpTo _ _ N).equivMapOfInjective (g.toT θ).mulVecLin hinj).finrank_eq,
      show A θ - B θ * (g.toS θ)⁻¹ * g.toF θ = A θ + (B θ * (g.toS θ)⁻¹) * (-g.toF θ) by
        rw [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc],
      reachableSubmoduleUpTo_add_mul, reachableSubmoduleUpTo_mul_right_of_isUnit _ _ hSinv]
  ext i; simp only [controllabilityIndices_def, hrank]

/-- Full feedback equivalent continuous pairs share identical pointwise controllability indices. -/
theorem controllabilityIndices_eq_of_fullFeedbackEquiv
    {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)} {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)}
    (h : FullFeedbackEquiv A₁ B₁ A₂ B₂) (θ : P) :
    controllabilityIndices (A₁ θ) (B₁ θ) = controllabilityIndices (A₂ θ) (B₂ θ) := by
  obtain ⟨g, hg⟩ := h; rw [← controllabilityIndices_smul_fullFeedback g A₁ B₁ θ, hg]

private lemma card_lt_controllabilityIndices_eq {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (r : ℕ) :
    (Finset.filter (fun i : Fin m ↦ r < controllabilityIndices A B i) Finset.univ).card =
      (Finset.filter (fun j : Fin m ↦ r < kroneckerIndices A B j) Finset.univ).card := by
  let d : Fin n → ℕ := fun k ↦
    (Finset.filter (fun j : Fin m ↦ (k : ℕ) < kroneckerIndices A B j) Finset.univ).card
  have hd_ant : Antitone d := fun _ _ hle ↦ Finset.card_le_card fun _ hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hle (Finset.mem_filter.mp hj).2⟩
  have hμ : ∀ i : Fin m, controllabilityIndices A B i =
      (Finset.filter (fun k : Fin n ↦ (i : ℕ) < d k) Finset.univ).card := fun i ↦ by
    simp only [controllabilityIndices_def, finrank_reachableSubmoduleUpTo_diff, d]
  by_cases hrn : r < n
  · have hiff : ∀ i : Fin m, r < controllabilityIndices A B i ↔ (i : ℕ) < d ⟨r, hrn⟩ := fun i ↦ by
      rw [hμ i]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · by_contra hle
        have hcard := Finset.card_le_card (s := Finset.filter (fun k : Fin n ↦ (i : ℕ) < d k)
          Finset.univ) (t := Finset.Iio ⟨r, hrn⟩) fun k hk ↦ Finset.mem_Iio.mpr <| by
            by_contra hkge
            exact hle (lt_of_lt_of_le (Finset.mem_filter.mp hk).2 (hd_ant (not_lt.mp hkge)))
        rw [Fin.card_Iio] at hcard; dsimp only at hcard; omega
      · have hcard := Finset.card_le_card (s := Finset.Iic ⟨r, hrn⟩)
          (t := Finset.filter (fun k : Fin n ↦ (i : ℕ) < d k) Finset.univ) fun k hk ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le hlt (hd_ant (Finset.mem_Iic.mp hk))⟩
        rw [Fin.card_Iic] at hcard; dsimp only at hcard; omega
    simp_rw [hiff]
    have hc : d ⟨r, hrn⟩ ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have himg : (Finset.filter (fun i : Fin m ↦ (i : ℕ) < d ⟨r, hrn⟩) Finset.univ).image Fin.val =
        Finset.range (d ⟨r, hrn⟩) := by
      ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, hia⟩ ↦ hia ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hc⟩, ha, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt.mpr
          ((controllabilityIndices_le A B i).trans (not_lt.mp hrn)),
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_lt.mpr
          ((kroneckerIndices_le A B j).trans (not_lt.mp hrn))]

private lemma card_eq_controllabilityIndices_eq {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (v : ℕ) :
    (Finset.filter (fun i : Fin m ↦ controllabilityIndices A B i = v) Finset.univ).card =
      (Finset.filter (fun j : Fin m ↦ kroneckerIndices A B j = v) Finset.univ).card := by
  have hsplit : ∀ (f : Fin m → ℕ) (w : ℕ),
      (Finset.filter (fun i : Fin m ↦ w < f i) Finset.univ).card =
        (Finset.filter (fun i : Fin m ↦ f i = w + 1) Finset.univ).card +
          (Finset.filter (fun i : Fin m ↦ w + 1 < f i) Finset.univ).card := fun f w ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    omega
  have hsplit0 : ∀ (f : Fin m → ℕ),
      m = (Finset.filter (fun i : Fin m ↦ f i = 0) Finset.univ).card +
        (Finset.filter (fun i : Fin m ↦ 0 < f i) Finset.univ).card := fun f ↦ by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
      show Finset.filter (fun i : Fin m ↦ f i = 0) Finset.univ ∪
        Finset.filter (fun i : Fin m ↦ 0 < f i) Finset.univ = Finset.univ from by
          ext i; simp [Nat.eq_zero_or_pos], Finset.card_univ, Fintype.card_fin]
  cases v with
  | zero =>
    have := hsplit0 (controllabilityIndices A B); have := hsplit0 (kroneckerIndices A B)
    have := card_lt_controllabilityIndices_eq A B 0; omega
  | succ w =>
    have := hsplit (controllabilityIndices A B) w; have := hsplit (kroneckerIndices A B) w
    have := card_lt_controllabilityIndices_eq A B w
    have := card_lt_controllabilityIndices_eq A B (w + 1); omega

private lemma count_list_ofFn_eq {m : ℕ} (f : Fin m → ℕ) (v : ℕ) :
    (List.ofFn f).count v = (Finset.filter (fun i : Fin m ↦ f i = v) Finset.univ).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter, ih (fun i ↦ f i.succ)]
    simp only [beq_iff_eq]; split_ifs <;> omega

/-- `List.ofFn (controllabilityIndices A B)` equals the decreasing merge-sort of
`kroneckerIndices A B`. -/
theorem controllabilityIndices_eq_mergeSort_kroneckerIndices {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    List.ofFn (controllabilityIndices A B) =
      (List.ofFn (kroneckerIndices A B)).mergeSort (fun a b ↦ b ≤ a) := by
  have hperm : List.Perm (List.ofFn (controllabilityIndices A B))
      (List.ofFn (kroneckerIndices A B)) := by
    rw [List.perm_iff_count]; intro v
    rw [count_list_ofFn_eq, count_list_ofFn_eq, card_eq_controllabilityIndices_eq]
  have hp1 : (List.ofFn (controllabilityIndices A B)).Pairwise (fun a b ↦ b ≤ a) := by
    rw [List.pairwise_ofFn]; intro _ _ hij; exact controllabilityIndices_antitone A B hij.le
  have hp2 : ((List.ofFn (kroneckerIndices A B)).mergeSort (fun a b ↦ b ≤ a)).Pairwise
      (fun a b ↦ b ≤ a) := by
    simpa using List.pairwise_mergeSort' (r := fun a b ↦ b ≤ a) (List.ofFn (kroneckerIndices A B))
  exact (hperm.trans (List.mergeSort_perm _ _).symm).eq_of_pairwise' hp1 hp2

/-- Permutation reordering `kroneckerIndices A B` into `controllabilityIndices A B`. -/
theorem exists_perm_controllabilityIndices_eq_kroneckerIndices_comp {K : Type*} [Field K]
    {n m : ℕ} (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    ∃ perm : Equiv.Perm (Fin m), controllabilityIndices A B = kroneckerIndices A B ∘ perm := by
  let e : ∀ v : ℕ, {i : Fin m // controllabilityIndices A B i = v} ≃
      {j : Fin m // kroneckerIndices A B j = v} := fun v ↦ Classical.choice
    ⟨Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]; exact card_eq_controllabilityIndices_eq A B v)⟩
  exact ⟨((Equiv.sigmaFiberEquiv (controllabilityIndices A B)).symm.trans
      (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv (kroneckerIndices A B)),
    funext fun i ↦ (e (controllabilityIndices A B i) ⟨i, rfl⟩).2.symm⟩

/-- **Positivity and decreasing-reordering equivalence**: if all Kronecker indices are positive,
every controllability index is positive and `controllabilityIndices A B` is the decreasing
reordering of `kroneckerIndices A B`. -/
theorem controllabilityIndices_pos_of_forall_pos {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hpos : ∀ j, 0 < kroneckerIndices A B j) :
    (∀ i, 0 < controllabilityIndices A B i) ∧
      List.ofFn (controllabilityIndices A B) =
        (List.ofFn (kroneckerIndices A B)).mergeSort (fun a b ↦ b ≤ a) := by
  obtain ⟨perm, hperm⟩ := exists_perm_controllabilityIndices_eq_kroneckerIndices_comp A B
  exact ⟨fun i ↦ by rw [hperm]; exact hpos (perm i),
    controllabilityIndices_eq_mergeSort_kroneckerIndices A B⟩

/-- The controllability indices sum to `controllabilityRank A B`. -/
theorem sum_controllabilityIndices_eq_controllabilityRank {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    ∑ i : Fin m, controllabilityIndices A B i = controllabilityRank A B := by
  obtain ⟨perm, hperm⟩ := exists_perm_controllabilityIndices_eq_kroneckerIndices_comp A B
  rw [hperm]; exact (Equiv.sum_comp perm (kroneckerIndices A B)).trans
    (sum_kroneckerIndices_eq_controllabilityRank A B)

/-- `(A, B)` is controllable if and only if its controllability indices sum to `n`. -/
theorem sum_controllabilityIndices_eq_iff_isControllable {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    ∑ i : Fin m, controllabilityIndices A B i = n ↔ IsControllable A B := by
  rw [sum_controllabilityIndices_eq_controllabilityRank]
  simpa [Fintype.card_fin] using controllabilityRank_eq_card_iff_isControllable A B

end ControllabilityIndices

/-! ### 2. Continuous input-mixing continuation and Remark 1 (lines 1175–1177) -/

section RemarkOne

private def frameMat {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (c : Fin m → ℕ) (hsum : ∑ i, c i = n) : Matrix (Fin n) (Fin n) R :=
  let e := blockFinEquiv c hsum
  Matrix.of fun r col ↦ (A ^ ((e.symm col).2 : ℕ) *ᵥ B.col (e.symm col).1) r

private lemma map_pow_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (l : ℕ) : (A ^ l).map f = (A.map f) ^ l := by
  simpa only [RingHom.mapMatrix_apply] using f.mapMatrix.map_pow A l

private lemma map_frameMat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (c : Fin m → ℕ) (hsum : ∑ i, c i = n) :
    (frameMat A B c hsum).map f = frameMat (A.map f) (B.map f) c hsum := by
  ext r col
  change f ((frameMat A B c hsum) r col) = (frameMat (A.map f) (B.map f) c hsum) r col
  dsimp only [frameMat, of_apply, Matrix.mulVec, dotProduct, col_apply]
  rw [map_sum, ← map_pow_ringHom f A]
  exact Finset.sum_congr rfl fun s _ ↦ map_mul f _ _

private lemma card_fin_lt_eq_min (c r : ℕ) :
    (Finset.filter (fun l : Fin c ↦ (l : ℕ) < r) Finset.univ).card = min r c := by
  by_cases hrc : r ≤ c
  · have himg : (Finset.filter (fun l : Fin c ↦ (l : ℕ) < r) Finset.univ).image Fin.val =
        Finset.range r := by
      ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨l, hl, hla⟩ ↦ hla ▸ hl, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hrc⟩, ha, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range,
      Nat.min_eq_left hrc]
  · have hall : Finset.filter (fun l : Fin c ↦ (l : ℕ) < r) Finset.univ = Finset.univ :=
      Finset.filter_eq_self.mpr fun l _ ↦ lt_trans l.isLt (not_le.mp hrc)
    rw [hall, Finset.card_univ, Fintype.card_fin, Nat.min_eq_right (not_le.mp hrc).le]

private lemma card_sigma_lt_eq_sum_min {m : ℕ} (c : Fin m → ℕ) (r : ℕ) :
    (Finset.filter (fun p : Σ j : Fin m, Fin (c j) ↦ (p.2 : ℕ) < r) Finset.univ).card =
      ∑ j : Fin m, min r (c j) := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.card_filter, card_fin_lt_eq_min]

private lemma linearIndependent_of_det_frameMat_ne_zero {K : Type*} [Field K] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {c : Fin m → ℕ} (hsum : ∑ i, c i = n) (hdet : (frameMat A B c hsum).det ≠ 0) :
    LinearIndependent K (fun p : Σ j : Fin m, Fin (c j) ↦ A ^ (p.2 : ℕ) *ᵥ B.col p.1) := by
  let e := blockFinEquiv c hsum
  let W := frameMat A B c hsum
  refine Fintype.linearIndependent_iff.mpr fun g hg p ↦ ?_
  have hmul : W *ᵥ (g ∘ e.symm) = 0 := by
    ext r; change ∑ col : Fin n, W r col * g (e.symm col) = 0
    rw [← e.sum_comp]
    have h0 := congrFun hg r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [W, frameMat, e, of_apply, Function.comp_apply]
    rw [(blockFinEquiv c hsum).symm_apply_apply, mul_comm]
  have hsol : W⁻¹ *ᵥ (W *ᵥ (g ∘ e.symm)) = 0 := by rw [hmul, mulVec_zero]
  rw [mulVec_mulVec, nonsing_inv_mul W hdet.isUnit, one_mulVec] at hsol
  simpa [Function.comp_apply] using congrFun hsol (e p)

private lemma kroneckerIndices_eq_of_det_frameMat_ne_zero {K : Type*} [Field K] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {c : Fin m → ℕ} (hc : controllabilityIndices A B = c) (hsum : ∑ i, c i = n)
    (hdet : (frameMat A B c hsum).det ≠ 0) :
    kroneckerIndices A B = c := by
  let v : (Σ j : Fin m, Fin (c j)) → (Fin n → K) := fun p ↦ A ^ (p.2 : ℕ) *ᵥ B.col p.1
  have hli : LinearIndependent K v := linearIndependent_of_det_frameMat_ne_zero hsum hdet
  obtain ⟨perm, hperm⟩ := exists_perm_controllabilityIndices_eq_kroneckerIndices_comp A B
  have hslice : ∀ r ≤ n, Submodule.span K (v '' {p | (p.2 : ℕ) < r}) =
      reachableSubmoduleUpTo A B r := fun r hr ↦ by
    let S : Finset (Σ j : Fin m, Fin (c j)) := Finset.univ.filter fun p ↦ (p.2 : ℕ) < r
    have hset : ({p : Σ j : Fin m, Fin (c j) | (p.2 : ℕ) < r}) = (S : Set _) := by
      ext p; simp [S]
    have hle : Submodule.span K (v '' (S : Set _)) ≤ reachableSubmoduleUpTo A B r := by
      rw [Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
      have hpr : (p.2 : ℕ) < r := (Finset.mem_filter.mp hp).2
      dsimp only [v]
      rw [show A ^ (p.2 : ℕ) *ᵥ B.col p.1 = (A ^ (p.2 : ℕ) * B) *ᵥ Pi.single p.1 1 by
        rw [← mulVec_mulVec, mulVec_single_one]]
      exact pow_mul_mulVec_mem_reachableSubmoduleUpTo hpr _
    have hrng : v '' (S : Set _) = Set.range (v ∘ (Subtype.val : S → _)) := by
      ext x; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists,
        Function.comp_apply]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax⟩, fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax⟩⟩
    have hfin1 : Module.finrank K (Submodule.span K (v '' (S : Set _))) =
        ∑ j : Fin m, min r (c j) := by
      rw [hrng, finrank_span_eq_card (hli.comp Subtype.val Subtype.val_injective),
        Fintype.card_coe, card_sigma_lt_eq_sum_min]
    have hfin2 : Module.finrank K (reachableSubmoduleUpTo A B r) =
        ∑ j : Fin m, min r (c j) := by
      rw [finrank_reachableSubmoduleUpTo_eq_sum_min n A B hr, ← hc, hperm]
      exact (Equiv.sum_comp perm (fun j ↦ min r (kroneckerIndices A B j))).symm
    rw [hset]; exact Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hfin2.symm)
  have hge : ∀ j : Fin m, c j ≤ kroneckerIndices A B j := fun j ↦ by
    by_contra hlt_neg
    have hlt : kroneckerIndices A B j < c j := not_le.mp hlt_neg
    let l : Fin (c j) := ⟨kroneckerIndices A B j, hlt⟩
    have hln : (l : ℕ) < n := lt_of_lt_of_le l.isLt (hc ▸ controllabilityIndices_le A B j)
    let k : Fin n := ⟨(l : ℕ), hln⟩
    have hpiv : IsKroneckerPivot A B k j := by
      rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]
      intro hmem
      have hsub : Submodule.span K ((fun q : Lex (Fin n × Fin m) ↦
          A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2) '' {q | q < toLex (k, j)}) ≤
          Submodule.span K (v '' {p | p ≠ ⟨j, l⟩}) := by
        rw [Submodule.span_le]; rintro _ ⟨q, hq, rfl⟩
        rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
        rcases hq with hq1 | ⟨hq1, hq2⟩
        · have hmem_r : A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2 ∈
              reachableSubmoduleUpTo A B (l : ℕ) := by
            rw [show A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2 =
                (A ^ ((ofLex q).1 : ℕ) * B) *ᵥ Pi.single (ofLex q).2 1 by
              rw [← mulVec_mulVec, mulVec_single_one]]
            exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (Fin.lt_def.mp hq1) _
          rw [← hslice (l : ℕ) hln.le] at hmem_r
          refine Submodule.span_mono (Set.image_mono fun p hp ↦ ?_) hmem_r
          intro heq; subst heq; exact lt_irrefl (l : ℕ) hp
        · have hcj : c j ≤ c (ofLex q).2 := by
            rw [← hc]; exact controllabilityIndices_antitone A B hq2.le
          let p' : Σ j' : Fin m, Fin (c j') := ⟨(ofLex q).2, ⟨(l : ℕ), lt_of_lt_of_le l.isLt hcj⟩⟩
          have hpne : p' ≠ ⟨j, l⟩ := fun heq ↦ ne_of_lt hq2 (congrArg Sigma.fst heq)
          have hveq : v p' = A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2 := by rw [hq1]
          change A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2 ∈ _
          rw [← hveq]; exact Submodule.subset_span ⟨p', hpne, rfl⟩
      have hv_mem : v ⟨j, l⟩ ∈ Submodule.span K (v '' {p | p ≠ ⟨j, l⟩}) := hsub hmem
      exact hli.notMem_span_image (s := {p | p ≠ ⟨j, l⟩}) (x := ⟨j, l⟩) (by simp) hv_mem
    exact lt_irrefl (kroneckerIndices A B j) ((isKroneckerPivot_iff_val_lt A B k j).mp hpiv)
  have hsum_eq : ∑ j : Fin m, c j = ∑ j : Fin m, kroneckerIndices A B j := by
    rw [← hc, sum_controllabilityIndices_eq_controllabilityRank,
      sum_kroneckerIndices_eq_controllabilityRank]
  ext j
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hge i).mp hsum_eq j (Finset.mem_univ j)).symm

private def permMatrixOfEquiv {R : Type*} [Zero R] [One R] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r j ↦ if r = π j then 1 else 0

private lemma permMatrixOfEquiv_mul_symm {R : Type*} [Semiring R] {k : ℕ}
    (π : Equiv.Perm (Fin k)) :
    permMatrixOfEquiv (R := R) π * permMatrixOfEquiv (R := R) π.symm = 1 := by
  ext r j; dsimp only [Matrix.mul_apply, permMatrixOfEquiv, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π.symm j)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_matrix_det_frameMat_ne_zero {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {c : Fin m → ℕ} (hc : controllabilityIndices A B = c) (hsum : ∑ i, c i = n) :
    ∃ M : Matrix (Fin m) (Fin m) K, (frameMat A (B * M) c hsum).det * M.det ≠ 0 := by
  obtain ⟨perm, hperm⟩ := exists_perm_controllabilityIndices_eq_kroneckerIndices_comp A B
  have hc_perm : ∀ j, c j = kroneckerIndices A B (perm j) := fun j ↦
    (hc.symm.trans hperm ▸ rfl)
  have hM_det : (permMatrixOfEquiv (R := K) perm).det ≠ 0 := fun h0 ↦ by
    have := congrArg Matrix.det (permMatrixOfEquiv_mul_symm (R := K) perm)
    rw [Matrix.det_mul, h0, zero_mul, det_one] at this; exact zero_ne_one this
  have hBM_col : ∀ j : Fin m, (B * permMatrixOfEquiv (R := K) perm).col j = B.col (perm j) :=
    fun j ↦ by
      ext i; dsimp only [col_apply, Matrix.mul_apply, permMatrixOfEquiv, of_apply]
      rw [Finset.sum_eq_single (perm j)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_κ : ∑ j : Fin m, kroneckerIndices A B j = n := by
    rw [sum_kroneckerIndices_eq_controllabilityRank,
      ← sum_controllabilityIndices_eq_controllabilityRank, hc, hsum]
  let κ := kroneckerIndices A B
  let f : Fin n → Fin n := fun c₂ ↦
    let q := (blockFinEquiv κ hsum_κ).symm c₂
    blockFinEquiv c hsum ⟨perm.symm q.1, Fin.cast (by rw [hc_perm, perm.apply_symm_apply]) q.2⟩
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun r c₂ ↦ if r = f c₂ then 1 else 0
  have hWQ : frameMat A (B * permMatrixOfEquiv (R := K) perm) c hsum * Q =
      kroneckerBasisMatrix A B hsum_κ := by
    ext r c₂
    dsimp only [Matrix.mul_apply, Q, of_apply]
    rw [Finset.sum_eq_single (f c₂)]
    · rw [ite_eq_left rfl, mul_one, kroneckerBasisMatrix_def]
      dsimp only [frameMat, of_apply, f]
      rw [(blockFinEquiv c hsum).symm_apply_apply]
      generalize (blockFinEquiv κ hsum_κ).symm c₂ = q
      rcases q with ⟨j', l'⟩
      dsimp only [Fin.val_cast]
      rw [hBM_col, perm.apply_symm_apply]
    · intro b _ hb; rw [ite_eq_right hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW_det : (frameMat A (B * permMatrixOfEquiv (R := K) perm) c hsum).det ≠ 0 := fun h0 ↦ by
    have := congrArg Matrix.det hWQ; rw [Matrix.det_mul, h0, zero_mul] at this
    exact (isUnit_det_kroneckerBasisMatrix A B hsum_κ).ne_zero this.symm
  exact ⟨permMatrixOfEquiv (R := K) perm, mul_ne_zero hW_det hM_det⟩

private noncomputable def quadArc (k : ℕ) (u : ℝ) : ℂ :=
  (u : ℂ) + Complex.I * (k : ℂ) * (u : ℂ) * (1 - (u : ℂ))

private lemma continuous_quadArc (k : ℕ) : Continuous (quadArc k) := by
  unfold quadArc; fun_prop

private lemma quadArc_zero (k : ℕ) : quadArc k 0 = 0 := by simp [quadArc]

private lemma quadArc_one (k : ℕ) : quadArc k 1 = 1 := by simp [quadArc]

private lemma quadArc_re (k : ℕ) (u : ℝ) : (quadArc k u).re = u := by
  simp [quadArc, mul_assoc]

private lemma quadArc_im (k : ℕ) (u : ℝ) : (quadArc k u).im = (k : ℝ) * u * (1 - u) := by
  simp [quadArc, mul_assoc]

private lemma quadArc_disjoint {k₁ k₂ : ℕ} {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : quadArc k₁ u₁ = quadArc k₂ u₂) : k₁ = k₂ := by
  have hre : u₁ = u₂ := by simpa [quadArc_re] using congrArg Complex.re heq
  subst hre
  have him : (k₁ : ℝ) * (u₁ * (1 - u₁)) = (k₂ : ℝ) * (u₁ * (1 - u₁)) := by
    have h := congrArg Complex.im heq; rw [quadArc_im, quadArc_im] at h; linarith only [h]
  have hpos : 0 < u₁ * (1 - u₁) := mul_pos hu₁.1 (sub_pos.mpr hu₁.2)
  exact Nat.cast_injective (mul_right_cancel₀ hpos.ne' him)

private noncomputable def frameProdDet {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ)
    (c : Fin m → ℕ) (hsum : ∑ i, c i = n) (M : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (frameMat A (B * M) c hsum).det * M.det

private lemma continuous_frameProdDet {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {A : X → Matrix (Fin n) (Fin n) ℂ} {B : X → Matrix (Fin n) (Fin m) ℂ}
    {M : X → Matrix (Fin m) (Fin m) ℂ}
    (hA : Continuous A) (hB : Continuous B) (hM : Continuous M)
    (c : Fin m → ℕ) (hsum : ∑ i, c i = n) :
    Continuous fun x ↦ frameProdDet (A x) (B x) c hsum (M x) := by
  have hBM : Continuous fun x ↦ B x * M x := hB.matrix_mul hM
  have hfr : Continuous fun x ↦ frameMat (A x) (B x * M x) c hsum := by
    refine continuous_matrix fun r col ↦ ?_
    let q := (blockFinEquiv c hsum).symm col
    have hcol : Continuous fun x ↦ (B x * M x).col q.1 :=
      continuous_pi fun i ↦ (continuous_apply_apply i q.1).comp hBM
    exact (continuous_apply r).comp ((hA.pow (q.2 : ℕ)).matrix_mulVec hcol)
  exact hfr.matrix_det.mul hM.matrix_det

private lemma exists_poly_bridge {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℂ) (B₀ : Matrix (Fin n) (Fin m) ℂ)
    (c : Fin m → ℕ) (hsum : ∑ i, c i = n)
    {M₁ M₂ : Matrix (Fin m) (Fin m) ℂ}
    (h₁ : frameProdDet A₀ B₀ c hsum M₁ ≠ 0)
    (h₂ : frameProdDet A₀ B₀ c hsum M₂ ≠ 0) :
    ∃ H : C(unitInterval, Matrix (Fin m) (Fin m) ℂ),
      H 0 = M₁ ∧ H 1 = M₂ ∧
      ∀ u : unitInterval, frameProdDet A₀ B₀ c hsum (H u) ≠ 0 := by
  let Mpoly : Matrix (Fin m) (Fin m) ℂ[X] :=
    Matrix.of fun r j ↦ C (M₁ r j) + C (M₂ r j - M₁ r j) * X
  let P : ℂ[X] :=
    (frameMat (A₀.map Polynomial.C) (B₀.map Polynomial.C * Mpoly) c hsum).det * Mpoly.det
  have hevalM : ∀ z : ℂ, Mpoly.map (evalRingHom z) = (1 - z) • M₁ + z • M₂ := fun z ↦ by
    ext r j; simp only [Matrix.map_apply, Mpoly, of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X]; ring
  have hevalC_A : ∀ z : ℂ, (A₀.map Polynomial.C).map (evalRingHom z) = A₀ :=
    fun z ↦ by ext i j; simp
  have hevalBM : ∀ z : ℂ, (B₀.map Polynomial.C * Mpoly).map (evalRingHom z) =
      B₀ * ((1 - z) • M₁ + z • M₂) := fun z ↦ by
    rw [Matrix.map_mul, show (B₀.map Polynomial.C).map (evalRingHom z) = B₀ by ext i j; simp,
      hevalM]
  have hevalP : ∀ z : ℂ, P.eval z = frameProdDet A₀ B₀ c hsum ((1 - z) • M₁ + z • M₂) := fun z ↦ by
    change evalRingHom z P = _
    dsimp only [P, frameProdDet]
    rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, map_frameMat, hevalC_A, hevalBM, hevalM]
  have hP0 : P.eval 0 ≠ 0 := by simpa [hevalP] using h₁
  have hP_ne : P ≠ 0 := fun h0 ↦ hP0 (by simp [h0])
  have hex_k : ∃ k ∈ Finset.range (P.roots.toFinset.card + 1),
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, P.eval (quadArc k u) ≠ 0 := by
    by_contra hall
    let R := Finset.range (P.roots.toFinset.card + 1)
    have hall' : ∀ k : R, ∃ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 ∧ P.eval (quadArc k.1 u) = 0 := by
      intro k; by_contra hnk; exact hall ⟨k.1, k.2, fun u hu h0 ↦ hnk ⟨u, hu, h0⟩⟩
    choose u hu_mem hu_root using hall'
    let f : R → P.roots.toFinset := fun k ↦
      ⟨quadArc k.1 (u k), Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hP_ne).mpr (hu_root k))⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ Subtype.ext <|
      quadArc_disjoint (hu_mem k₁) (hu_mem k₂) (congrArg Subtype.val heq)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, R, Finset.card_range] at hcard; omega
  obtain ⟨k, _, hk⟩ := hex_k
  let H : C(unitInterval, Matrix (Fin m) (Fin m) ℂ) :=
    ⟨fun u ↦ (1 - quadArc k (u : ℝ)) • M₁ + quadArc k (u : ℝ) • M₂, by
      have hq : Continuous fun u : unitInterval ↦ quadArc k (u : ℝ) :=
        (continuous_quadArc k).comp continuous_subtype_val
      exact ((continuous_const.sub hq).smul continuous_const).add (hq.smul continuous_const)⟩
  refine ⟨H, ?_, ?_, fun u ↦ ?_⟩
  · change (1 - quadArc k 0) • M₁ + quadArc k 0 • M₂ = M₁; simp [quadArc_zero]
  · change (1 - quadArc k 1) • M₁ + quadArc k 1 • M₂ = M₂; simp [quadArc_one]
  · rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
    · have hu_eq : u = 0 := Subtype.ext hu0.symm
      rw [hu_eq]; simpa [H, quadArc_zero] using h₁
    · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
      · have hu_eq : u = 1 := Subtype.ext hu1
        rw [hu_eq]; simpa [H, quadArc_one] using h₂
      · dsimp only [H, ContinuousMap.coe_mk]
        rw [← hevalP (quadArc k (u : ℝ))]; exact hk (u : ℝ) ⟨hu0, hu1⟩

private lemma exists_uniform_margin_on_bridge {P : Type*} [MetricSpace P] [CompactSpace P]
    {F : P → unitInterval → ℂ} (hF : Continuous (Function.uncurry F))
    (t₁ : P) (hpos : ∀ u : unitInterval, F t₁ u ≠ 0) :
    ∃ r > (0 : ℝ), ∀ s : P, dist s t₁ ≤ r → ∀ u : unitInterval, F s u ≠ 0 := by
  have hnorm_cont : Continuous fun u : unitInterval ↦ ‖F t₁ u‖ :=
    (hF.comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hnorm_cont.continuousOn
  let m₀ : ℝ := ‖F t₁ u₀‖
  have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr (hpos u₀)
  have hmin : ∀ u : unitInterval, m₀ ≤ ‖F t₁ u‖ := fun u ↦ hu₀ (Set.mem_univ u)
  have hunif : UniformContinuous (Function.uncurry F) :=
    CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (m₀ / 2) (half_pos hm₀_pos)
  refine ⟨δ / 2, half_pos hδ_pos, fun s hs u hzero ↦ ?_⟩
  have hdist_prod : dist (s, u) (t₁, u) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_le_of_lt hs (half_lt_self hδ_pos)
  have hlt : dist (F s u) (F t₁ u) < m₀ / 2 := hδ hdist_prod
  rw [hzero, dist_zero_left] at hlt
  have hmu := hmin u
  linarith only [hlt, hmu, hm₀_pos]

private def HasInputMixingUpTo {n m : ℕ}
    (A : C(unitInterval, Matrix (Fin n) (Fin n) ℂ))
    (B : C(unitInterval, Matrix (Fin n) (Fin m) ℂ))
    (c : Fin m → ℕ) (hsum : ∑ i, c i = n) (b : ℝ) : Prop :=
  b ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ S : C(unitInterval, Matrix (Fin m) (Fin m) ℂ),
    ∀ s : unitInterval, (s : ℝ) ≤ b → frameProdDet (A s) (B s) c hsum (S s) ≠ 0

private noncomputable def glueInputMixing {m : ℕ}
    (S₁ H : C(unitInterval, Matrix (Fin m) (Fin m) ℂ))
    (b₁ : ℝ) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    C(unitInterval, Matrix (Fin m) (Fin m) ℂ) :=
  let sLeft : unitInterval → unitInterval := fun s ↦
    ⟨min (s : ℝ) b₁, le_min s.2.1 hb₁.1, le_trans (min_le_left _ _) s.2.2⟩
  let uClamp : unitInterval → unitInterval := fun s ↦
    ⟨max 0 (min 1 (((s : ℝ) - b₁) / r)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩
  ⟨fun s ↦ S₁ (sLeft s) + (H (uClamp s) - H 0),
    (S₁.continuous.comp ((continuous_subtype_val.min continuous_const).subtype_mk _)).add
      ((H.continuous.comp ((continuous_const.max (continuous_const.min
        ((continuous_subtype_val.sub continuous_const).div_const r))).subtype_mk _)).sub
        continuous_const)⟩

private lemma glueInputMixing_of_le {m : ℕ}
    (S₁ H : C(unitInterval, Matrix (Fin m) (Fin m) ℂ))
    {b₁ : ℝ} (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    {s : unitInterval} (hs : (s : ℝ) ≤ b₁) :
    glueInputMixing S₁ H b₁ hb₁ r s = S₁ s := by
  dsimp only [glueInputMixing, ContinuousMap.coe_mk]
  have hsl : (⟨min (s : ℝ) b₁, le_min s.2.1 hb₁.1, le_trans (min_le_left _ _) s.2.2⟩ :
      unitInterval) = s := Subtype.ext (min_eq_left hs)
  have huc : (⟨max 0 (min 1 (((s : ℝ) - b₁) / r)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 0 :=
    Subtype.ext <| max_eq_left <|
      le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hr.le)
  rw [hsl, huc, sub_self, add_zero]

private lemma glueInputMixing_of_mem_Icc {m : ℕ}
    (S₁ H : C(unitInterval, Matrix (Fin m) (Fin m) ℂ))
    {b₁ : ℝ} (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hH0 : H 0 = S₁ ⟨b₁, hb₁⟩) {s : unitInterval} (hs : b₁ ≤ (s : ℝ)) :
    ∃ u : unitInterval, glueInputMixing S₁ H b₁ hb₁ r s = H u := by
  refine ⟨⟨max 0 (min 1 (((s : ℝ) - b₁) / r)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  dsimp only [glueInputMixing, ContinuousMap.coe_mk]
  have hsl : (⟨min (s : ℝ) b₁, le_min s.2.1 hb₁.1, le_trans (min_le_left _ _) s.2.2⟩ :
      unitInterval) = ⟨b₁, hb₁⟩ := Subtype.ext (min_eq_right hs)
  rw [hsl, hH0, add_sub_cancel]

private lemma glueInputMixing_of_ge_add {m : ℕ}
    (S₁ H : C(unitInterval, Matrix (Fin m) (Fin m) ℂ))
    {b₁ : ℝ} (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    (hH0 : H 0 = S₁ ⟨b₁, hb₁⟩) {s : unitInterval} (hs : b₁ + r ≤ (s : ℝ)) :
    glueInputMixing S₁ H b₁ hb₁ r s = H 1 := by
  dsimp only [glueInputMixing, ContinuousMap.coe_mk]
  have hb₁_le : b₁ ≤ (s : ℝ) := by linarith only [hr, hs]
  have hsl : (⟨min (s : ℝ) b₁, le_min s.2.1 hb₁.1, le_trans (min_le_left _ _) s.2.2⟩ :
      unitInterval) = ⟨b₁, hb₁⟩ := Subtype.ext (min_eq_right hb₁_le)
  have hdiv : 1 ≤ ((s : ℝ) - b₁) / r := (le_div_iff₀ hr).mpr (by linarith only [hs])
  have huc : (⟨max 0 (min 1 (((s : ℝ) - b₁) / r)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 1 := Subtype.ext <| by
    dsimp only; rw [min_eq_left hdiv, max_eq_right zero_le_one]; rfl
  rw [hsl, huc, hH0, add_sub_cancel]

private lemma exists_continuous_input_mixing_unitInterval {n m : ℕ}
    (A : C(unitInterval, Matrix (Fin n) (Fin n) ℂ))
    (B : C(unitInterval, Matrix (Fin n) (Fin m) ℂ))
    {c : Fin m → ℕ} (hc : ∀ t, controllabilityIndices (A t) (B t) = c) (hsum : ∑ i, c i = n) :
    ∃ S : C(unitInterval, Matrix (Fin m) (Fin m) ℂ),
      (∀ t, (S t).det ≠ 0) ∧ ∀ t, kroneckerIndices (A t) (B t * S t) = c := by
  have h0G : HasInputMixingUpTo A B c hsum 0 := by
    obtain ⟨M₀, hM₀⟩ := exists_matrix_det_frameMat_ne_zero (A 0) (B 0) (hc 0) hsum
    refine ⟨⟨le_rfl, zero_le_one⟩, ContinuousMap.const unitInterval M₀, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := Subtype.ext (le_antisymm hs s.2.1)
    simpa [frameProdDet, hs0] using hM₀
  have hG_bdd : BddAbove {b | HasInputMixingUpTo A B c hsum b} := ⟨1, fun _ hb ↦ hb.1.2⟩
  let bstar : ℝ := sSup {b | HasInputMixingUpTo A B c hsum b}
  have hbstar_mem_Icc : bstar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hG_bdd h0G, csSup_le ⟨0, h0G⟩ fun _ hb ↦ hb.1.2⟩
  have hbstar_in_G : HasInputMixingUpTo A B c hsum bstar := by
    rcases eq_or_lt_of_le hbstar_mem_Icc.1 with hb0 | hbpos
    · rwa [← hb0]
    · let tstar : unitInterval := ⟨bstar, hbstar_mem_Icc⟩
      obtain ⟨Mstar, hMstar⟩ :=
        exists_matrix_det_frameMat_ne_zero (A tstar) (B tstar) (hc tstar) hsum
      have hΦ_Mstar : Continuous fun s : unitInterval ↦
          frameProdDet (A s) (B s) c hsum Mstar :=
        continuous_frameProdDet A.continuous B.continuous continuous_const c hsum
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage hΦ_Mstar) tstar hMstar
      let δ₁ : ℝ := min (δ / 2) (bstar / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) (half_pos hbpos)
      obtain ⟨b₁, hb₁G, hb₁_gt⟩ :=
        exists_lt_of_lt_csSup ⟨0, h0G⟩ (sub_lt_self bstar hδ₁_pos : bstar - δ₁ < bstar)
      have hb₁_le : b₁ ≤ bstar := le_csSup hG_bdd hb₁G
      obtain ⟨hb₁_Icc, S₁, hS₁⟩ := hb₁G
      rcases eq_or_lt_of_le hb₁_le with rfl | hb₁_lt
      · exact ⟨hb₁_Icc, S₁, hS₁⟩
      · let t₁ : unitInterval := ⟨b₁, hb₁_Icc⟩
        have hS₁_t₁ : frameProdDet (A t₁) (B t₁) c hsum (S₁ t₁) ≠ 0 := hS₁ t₁ le_rfl
        have hδ₁_le : δ₁ ≤ δ / 2 := min_le_left _ _
        have ht₁_ball : dist t₁ tstar < δ := by
          change |b₁ - bstar| < δ; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb₁_lt.le)]
          linarith only [hb₁_gt, hδ₁_le, hδ_pos]
        have hMstar_t₁ : frameProdDet (A t₁) (B t₁) c hsum Mstar ≠ 0 := hδ_ball ht₁_ball
        obtain ⟨H, hH0, hH1, hH⟩ := exists_poly_bridge (A t₁) (B t₁) c hsum hS₁_t₁ hMstar_t₁
        obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_uniform_margin_on_bridge
          (F := fun s u ↦ frameProdDet (A s) (B s) c hsum (H u))
          (continuous_frameProdDet (A.continuous.comp continuous_fst)
            (B.continuous.comp continuous_fst) (H.continuous.comp continuous_snd) c hsum)
          t₁ hH
        let r : ℝ := min r₀ ((bstar - b₁) / 2)
        have hr_pos : 0 < r := lt_min hr₀_pos (half_pos (sub_pos.mpr hb₁_lt))
        have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
        refine ⟨hbstar_mem_Icc, glueInputMixing S₁ H b₁ hb₁_Icc r, fun s hs ↦ ?_⟩
        by_cases hs₁ : (s : ℝ) ≤ b₁
        · rw [glueInputMixing_of_le S₁ H hb₁_Icc hr_pos hs₁]; exact hS₁ s hs₁
        · have hs₁_gt : b₁ < (s : ℝ) := not_le.mp hs₁
          by_cases hsr : (s : ℝ) ≤ b₁ + r
          · obtain ⟨u, hu⟩ := glueInputMixing_of_mem_Icc S₁ H hb₁_Icc hH0 hs₁_gt.le
            rw [hu]
            have hdist : dist s t₁ ≤ r₀ := by
              change |(s : ℝ) - b₁| ≤ r₀; rw [abs_of_nonneg (sub_nonneg.mpr hs₁_gt.le)]
              linarith only [hsr, hr_le_r₀]
            exact hr₀ s hdist u
          · have hsr_gt : b₁ + r < (s : ℝ) := not_le.mp hsr
            rw [glueInputMixing_of_ge_add S₁ H hb₁_Icc hr_pos hH0 hsr_gt.le, hH1]
            have hs_ball : dist s tstar < δ := by
              change |(s : ℝ) - bstar| < δ; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs)]
              linarith only [hs₁_gt, hb₁_gt, hδ₁_le, hδ_pos]
            exact hδ_ball hs_ball
  obtain ⟨_, S₀, hS₀⟩ := hbstar_in_G
  have hbstar_eq_one : bstar = 1 := by
    by_contra hne
    have hlt1 : bstar < 1 := lt_of_le_of_ne hbstar_mem_Icc.2 hne
    let tstar : unitInterval := ⟨bstar, hbstar_mem_Icc⟩
    let Sext : C(unitInterval, Matrix (Fin m) (Fin m) ℂ) :=
      ⟨fun s ↦ S₀ ⟨min (s : ℝ) bstar, le_min s.2.1 hbstar_mem_Icc.1,
        le_trans (min_le_left _ _) s.2.2⟩,
        S₀.continuous.comp ((continuous_subtype_val.min continuous_const).subtype_mk _)⟩
    have hSext_cont : Continuous fun s : unitInterval ↦
        frameProdDet (A s) (B s) c hsum (Sext s) :=
      continuous_frameProdDet A.continuous B.continuous Sext.continuous c hsum
    have hSext_tstar : frameProdDet (A tstar) (B tstar) c hsum (Sext tstar) ≠ 0 := by
      have heq : Sext tstar = S₀ tstar := congrArg S₀ (Subtype.ext (min_self bstar))
      rw [heq]; exact hS₀ tstar le_rfl
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage hSext_cont) tstar hSext_tstar
    let b₂ : ℝ := min 1 (bstar + δ / 2)
    have hb₂_gt : bstar < b₂ := lt_min hlt1 (by linarith only [hδ_pos])
    have hb₂_G : HasInputMixingUpTo A B c hsum b₂ := by
      refine ⟨⟨le_trans hbstar_mem_Icc.1 hb₂_gt.le, min_le_left _ _⟩, Sext, fun s hs ↦ ?_⟩
      by_cases hs_le : (s : ℝ) ≤ bstar
      · have heq : Sext s = S₀ s := congrArg S₀ (Subtype.ext (min_eq_left hs_le))
        rw [heq]; exact hS₀ s hs_le
      · have hs_gt : bstar < (s : ℝ) := not_le.mp hs_le
        have hs_le' : (s : ℝ) ≤ bstar + δ / 2 := le_trans hs (min_le_right _ _)
        refine hδ_ball ?_
        change |(s : ℝ) - bstar| < δ; rw [abs_of_nonneg (sub_nonneg.mpr hs_gt.le)]
        linarith only [hs_le', hδ_pos]
    exact not_lt_of_ge (le_csSup hG_bdd hb₂_G) hb₂_gt
  refine ⟨S₀, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hne := hS₀ t (hbstar_eq_one ▸ t.2.2)
    exact right_ne_zero_of_mul hne
  · have hne := hS₀ t (hbstar_eq_one ▸ t.2.2)
    have hS_det : IsUnit (S₀ t).det := (right_ne_zero_of_mul hne).isUnit
    have hc_BS : controllabilityIndices (A t) (B t * S₀ t) = c := by
      have hrank : ∀ N, Module.finrank ℂ (reachableSubmoduleUpTo (A t) (B t * S₀ t) N) =
          Module.finrank ℂ (reachableSubmoduleUpTo (A t) (B t) N) := fun N ↦ by
        rw [reachableSubmoduleUpTo_mul_right_of_isUnit (A t) (B t) hS_det]
      rw [← hc t]; ext i; simp only [controllabilityIndices_def, hrank]
    exact kroneckerIndices_eq_of_det_frameMat_ne_zero hc_BS hsum (left_ne_zero_of_mul hne)

private lemma exists_fullFeedback_kroneckerIndices_eq_of_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n m : ℕ}
    (A : C(P, Matrix (Fin n) (Fin n) ℂ)) (B : C(P, Matrix (Fin n) (Fin m) ℂ))
    {c : Fin m → ℕ} (hc : ∀ θ, controllabilityIndices (A θ) (B θ) = c) (hsum : ∑ i, c i = n) :
    ∃ g₁ : FullFeedback P n m ℂ,
      ∀ θ, kroneckerIndices ((g₁ • (A, B)).1 θ) ((g₁ • (A, B)).2 θ) = c := by
  let A_I : C(unitInterval, Matrix (Fin n) (Fin n) ℂ) := A.comp ⟨e, e.continuous⟩
  let B_I : C(unitInterval, Matrix (Fin n) (Fin m) ℂ) := B.comp ⟨e, e.continuous⟩
  obtain ⟨S_I, hS_det, hS_kron⟩ :=
    exists_continuous_input_mixing_unitInterval A_I B_I (fun t ↦ hc (e t)) hsum
  let SP : C(P, Matrix (Fin m) (Fin m) ℂ) := S_I.comp ⟨e.symm, e.continuous_symm⟩
  have hSP_det : ∀ θ, (SP θ).det ≠ 0 := fun θ ↦ hS_det (e.symm θ)
  let Sinv : C(P, Matrix (Fin m) (Fin m) ℂ) := continuousMapInv SP hSP_det
  have hSinv_det : ∀ θ, (Sinv θ).det ≠ 0 := fun θ ↦ by
    rw [continuousMapInv_apply, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (hSP_det θ)
  have hg₁_full : IsFullFeedback (fun _ : P ↦ (1 : Matrix (Fin n) (Fin n) ℂ))
      (fun _ : P ↦ (0 : Matrix (Fin m) (Fin n) ℂ)) Sinv :=
    ⟨continuous_const, continuous_const, Sinv.continuous, fun _ ↦ by simp, hSinv_det⟩
  let g₁ : FullFeedback P n m ℂ := FullFeedback.ofIsFullFeedback hg₁_full
  refine ⟨g₁, fun θ ↦ ?_⟩
  have h1 : (g₁ • (A, B)).1 θ = A θ := by
    rw [FullFeedback.smul_fst_apply]
    dsimp only [g₁]
    rw [FullFeedback.toT_ofIsFullFeedback, FullFeedback.toF_ofIsFullFeedback]
    simp
  have h2 : (g₁ • (A, B)).2 θ = B θ * SP θ := by
    rw [FullFeedback.smul_snd_apply]
    dsimp only [g₁]
    rw [FullFeedback.toT_ofIsFullFeedback, FullFeedback.toS_ofIsFullFeedback, Matrix.one_mul]
    dsimp only [Sinv]
    rw [continuousMapInv_apply, Matrix.nonsing_inv_nonsing_inv (SP θ) (hSP_det θ).isUnit]
  rw [h1, h2]
  simpa [A_I, B_I, SP] using hS_kron (e.symm θ)

/-- **Full-feedback Brunovsky canonical form under constant controllability indices (on
`unitInterval` homeomorphs)**: if `(A, B)` has constant controllability indices `c` summing to `n`
over `P ≃ₜ unitInterval`, then `(A, B)` is full feedback equivalent on `P` to the constant
Brunovsky canonical pair `(brunovskyBlockA c hsum, brunovskyBlockB c hsum)`. -/
theorem fullFeedbackEquiv_brunovskyBlock_of_controllabilityIndices_eq_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n m : ℕ}
    (A : C(P, Matrix (Fin n) (Fin n) ℂ)) (B : C(P, Matrix (Fin n) (Fin m) ℂ))
    {c : Fin m → ℕ} (hc : ∀ θ, controllabilityIndices (A θ) (B θ) = c) (hsum : ∑ i, c i = n) :
    FullFeedbackEquiv A B
      (ContinuousMap.const P (brunovskyBlockA (𝕜 := ℂ) c hsum))
      (ContinuousMap.const P (brunovskyBlockB (𝕜 := ℂ) c hsum)) := by
  obtain ⟨g₁, hg₁⟩ :=
    exists_fullFeedback_kroneckerIndices_eq_of_homeomorph_unitInterval e A B hc hsum
  have hB := (restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq
    (g₁ • (A, B)).1 (g₁ • (A, B)).2 hg₁ hsum).fullFeedbackEquiv
  exact fullFeedbackEquiv_trans ⟨g₁, rfl⟩ hB

/-- **Full-feedback Brunovsky canonical form under constant controllability indices on a planar
Jordan arc `K ⊆ ℂ`**. -/
theorem fullFeedbackEquiv_brunovskyBlock_of_controllabilityIndices_eq_isJordanArc
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n m : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (B : C(K, Matrix (Fin n) (Fin m) ℂ))
    {c : Fin m → ℕ} (hc : ∀ θ, controllabilityIndices (A θ) (B θ) = c) (hsum : ∑ i, c i = n) :
    FullFeedbackEquiv A B
      (ContinuousMap.const K (brunovskyBlockA (𝕜 := ℂ) c hsum))
      (ContinuousMap.const K (brunovskyBlockB (𝕜 := ℂ) c hsum)) := by
  obtain ⟨e⟩ := hK.exists_homeomorph_unitInterval
  exact fullFeedbackEquiv_brunovskyBlock_of_controllabilityIndices_eq_homeomorph_unitInterval
    e A B hc hsum

/-- **Full-feedback uniform ensemble reachability under constant controllability indices (on
`unitInterval` homeomorphs)**: for every continuous complex pair `(A, B)` over `P ≃ₜ unitInterval`
with constant controllability indices summing to `n`, there exists a full feedback transformation
`g : FullFeedback P n m ℂ` such that `g • (A, B)` satisfies all four uniform ensemble reachability
properties. -/
theorem multi_uer_fullFeedback_of_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n m : ℕ}
    (A : C(P, Matrix (Fin n) (Fin n) ℂ)) (B : C(P, Matrix (Fin n) (Fin m) ℂ))
    {c : Fin m → ℕ} (hc : ∀ θ, controllabilityIndices (A θ) (B θ) = c) (hsum : ∑ i, c i = n) :
    ∃ g : FullFeedback P n m ℂ,
      IsPolynomialEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) := by
  obtain ⟨g₁, hg₁⟩ :=
    exists_fullFeedback_kroneckerIndices_eq_of_homeomorph_unitInterval e A B hc hsum
  have hctrl₁ : ∀ θ, IsControllable ((g₁ • (A, B)).1 θ) ((g₁ • (A, B)).2 θ) := fun θ ↦
    (sum_kroneckerIndices_eq_iff_isControllable _ _).mp (by rw [hg₁ θ, hsum])
  obtain ⟨g₂, hg₂⟩ := multi_uer_restrictedFeedback_of_homeomorph_unitInterval e
    (g₁ • (A, B)).1 (g₁ • (A, B)).2 hctrl₁ (fun θ₁ θ₂ ↦ by rw [hg₁ θ₁, hg₁ θ₂])
  refine ⟨(g₂ : FullFeedback P n m ℂ) * g₁, ?_⟩
  have hmul : ((g₂ : FullFeedback P n m ℂ) * g₁) • (A, B) = g₂ • (g₁ • (A, B)) := mul_smul _ _ _
  simpa only [hmul] using hg₂

/-- **Full-feedback uniform ensemble reachability under constant controllability indices** on a
planar Jordan arc `K ⊆ ℂ`: for every `(A, B) ∈ C_{n,n}(K) × C_{n,m}(K)` whose controllability
indices are constant and sum to `n`, there exists `g : FullFeedback K n m ℂ` such that `g • (A, B)`
satisfies all four uniform ensemble reachability properties. -/
theorem multi_uer_fullFeedback_of_isJordanArc
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n m : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (B : C(K, Matrix (Fin n) (Fin m) ℂ))
    {c : Fin m → ℕ} (hc : ∀ θ, controllabilityIndices (A θ) (B θ) = c) (hsum : ∑ i, c i = n) :
    ∃ g : FullFeedback K n m ℂ,
      IsPolynomialEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) := by
  obtain ⟨e⟩ := hK.exists_homeomorph_unitInterval
  exact multi_uer_fullFeedback_of_homeomorph_unitInterval e A B hc hsum

end RemarkOne

end Papers.arxiv_2106_00658
