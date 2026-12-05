module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.SymmetricReconstruction
public import Papers.arxiv_2109_01635.SymmetricNisan

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Indyk–Woodruff Level-Count Recovery and `Estimate` (`lem:iw:sketch`, `lem:hh:to:out`)

Formalizes the level-set recovery subroutine of Section 4 and Appendix B of Braverman–Wei–Zhou
(`arXiv:2109.01635`):

- Shifted frequency vectors `shiftedVec` and boundary strips `boundaryStrip` covering each
  coordinate at most `2` times across `Fin Q` (`card_boundaryStrip_shift_le_two`), yielding
  high-probability norm preservation of the boundary-stripped vector via
  `dens_bad_boundary_shift_le`;
- Acceptance filtering `acceptLevelBucket` sandwiching safe level hits between `B_safe ∩ H` and
  `B_full ∩ S` whenever heavy-hitter frequency estimates satisfy `est j ≤ f j ≤ (1 + ν) * est j`
  with `1 + ν ≤ γ ^ (1 / 2)`;
- **Lemma `lem:iw:sketch` (`main.tex:983-987`, `iw_sketch_level_counts`)**: Indyk–Woodruff
  subsampling level-count estimator `iwCountEst` using `R` Nisan-subsampled `1 / 2`-heavy-hitter
  instances per level `h ≤ L_max`;
- **Lemma `lem:hh:to:out` (`main.tex:753-781`, `estimateFromHH`, `estimateFromHH_approx`)**:
  recovering a `(1 ± ε)`-approximation to `ℓ(f)` from subsampled `ν`-approximate heavy hitters
  via `levelVector_reconstruction`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Crypto.PRG.Nisan Finset
open scoped BigOperators

/-! ### Shifted vectors, boundary strips, and `c = 2` shift coverage -/

/-- Scale a vector `f ∈ ℝⁿ` by `γ ^ u.val` (`γ = α ^ (1 / Q)`), shifting all level boundaries by
a multiplicative factor `γ ^ (-u)` while keeping all nonzero integer coordinates in
`[1, α ^ (K + 1))`. -/
noncomputable def shiftedVec {n Q : ℕ} (α : ℝ) (u : Fin Q) (f : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((α ^ (1 / (Q : ℝ))) ^ u.val) • f

theorem shiftedVec_apply {n Q : ℕ} (α : ℝ) (u : Fin Q) (f : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    shiftedVec α u f j = (α ^ (1 / (Q : ℝ))) ^ u.val * f j := by
  rfl

theorem norm_shiftedVec {n Q : ℕ} (ℓ : SymmetricNorm n) {α : ℝ} (hα : 1 < α) (u : Fin Q)
    (f : EuclideanSpace ℝ (Fin n)) :
    ℓ (shiftedVec α u f) = (α ^ (1 / (Q : ℝ))) ^ u.val * ℓ f := by
  rw [shiftedVec, ℓ.map_smul_eq_mul,
    abs_of_pos (pow_pos (Real.rpow_pos_of_pos (by linarith) _) _)]

/-- Boundary strip `E₂(u)` of coordinates of `f` whose shifted magnitude `γ ^ u * |f j|` lies
within a factor `γ` of some level boundary `α ^ (i - 1)` or `α ^ i` (`i ∈ Icc 1 K'`). -/
noncomputable def boundaryStrip {n : ℕ} (α : ℝ) (Q K' : ℕ) (f : EuclideanSpace ℝ (Fin n))
    (u : Fin Q) : Finset (Fin n) := by
  classical
  let γ := α ^ (1 / (Q : ℝ))
  exact Finset.univ.filter fun j : Fin n ↦
    ∃ i ∈ Finset.Icc 1 K',
      (α ^ (i - 1) ≤ γ ^ u.val * |f j| ∧ γ ^ u.val * |f j| < γ * α ^ (i - 1)) ∨
      (α ^ i / γ ≤ γ ^ u.val * |f j| ∧ γ ^ u.val * |f j| < α ^ i)

/-- Every coordinate `j : Fin n` falls in the boundary strip `boundaryStrip α Q K' f u` for at most
`2` shift indices `u : Fin Q`. -/
theorem card_boundaryStrip_shift_le_two {n Q K' : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : 1 < α)
    (f : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (Finset.univ.filter fun u : Fin Q ↦ j ∈ boundaryStrip α Q K' f u).card ≤ 2 := by
  classical
  set γ : ℝ := α ^ (1 / (Q : ℝ))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hα_pos : 0 < α := by linarith
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hα_pos _
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hα (by positivity)
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ_gt1
  have hlogα_eq : Real.log α = (Q : ℝ) * Real.log γ := by
    have h1 : Real.log γ = (1 / (Q : ℝ)) * Real.log α := Real.log_rpow hα_pos (1 / (Q : ℝ))
    rw [h1]; field_simp [hQ_pos.ne']
  by_cases hfj0 : f j = 0
  · have hempty : (Finset.univ.filter fun u : Fin Q ↦ j ∈ boundaryStrip α Q K' f u) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        boundaryStrip, hfj0, abs_zero, mul_zero, not_exists, not_and, not_or]
      intro i hi
      have h1 : 0 < α ^ (i - 1) := pow_pos hα_pos _
      have h2 : 0 < α ^ i / γ := div_pos (pow_pos hα_pos _) hγ_pos
      exact ⟨fun h _ ↦ by linarith, fun h _ ↦ by linarith⟩
    rw [hempty, Finset.card_empty]
    omega
  · have hfj_pos : 0 < |f j| := abs_pos.mpr hfj0
    set t : ℝ := Real.log |f j| / Real.log γ
    let U₁ : Finset (Fin Q) := Finset.univ.filter fun u : Fin Q ↦
      ∃ i ∈ Finset.Icc 1 K', α ^ (i - 1) ≤ γ ^ u.val * |f j| ∧ γ ^ u.val * |f j| < γ * α ^ (i - 1)
    let U₂ : Finset (Fin Q) := Finset.univ.filter fun u : Fin Q ↦
      ∃ i ∈ Finset.Icc 1 K', α ^ i / γ ≤ γ ^ u.val * |f j| ∧ γ ^ u.val * |f j| < α ^ i
    have hsub : (Finset.univ.filter fun u : Fin Q ↦ j ∈ boundaryStrip α Q K' f u) ⊆ U₁ ∪ U₂ := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, boundaryStrip] at hu
      obtain ⟨i, hi, hlo | hhi⟩ := hu
      · refine Finset.mem_union_left _ ?_
        simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hi, hlo⟩
      · refine Finset.mem_union_right _ ?_
        simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hi, hhi⟩
    have hlog_shift : ∀ (u : Fin Q),
        Real.log (γ ^ u.val * |f j|) / Real.log γ = (u.val : ℝ) + t := by
      intro u
      rw [Real.log_mul (pow_pos hγ_pos _).ne' hfj_pos.ne', Real.log_pow, add_div,
        mul_div_cancel_right₀ _ hlogγ_pos.ne']
    have hlog_pow : ∀ (k : ℕ), Real.log (α ^ k) / Real.log γ = (k : ℝ) * (Q : ℝ) := by
      intro k
      rw [Real.log_pow, hlogα_eq, ← mul_assoc, mul_div_cancel_right₀ _ hlogγ_pos.ne']
    have hU1_le1 : U₁.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      have hord : ∀ a b : Fin Q, a ∈ U₁ → b ∈ U₁ → a.val ≤ b.val → a = b := by
        intro a b ha hb hab
        simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        obtain ⟨i₁, -, ha1, ha2⟩ := ha
        obtain ⟨i₂, -, hb1, hb2⟩ := hb
        have hla1 : ((i₁ - 1 : ℕ) : ℝ) * (Q : ℝ) ≤ (a.val : ℝ) + t := by
          rw [← hlog_pow, ← hlog_shift]
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (pow_pos hα_pos _) ha1) hlogγ_pos.le
        have hla2 : (a.val : ℝ) + t < ((i₁ - 1 : ℕ) : ℝ) * (Q : ℝ) + 1 := by
          have h1 := Real.log_lt_log (mul_pos (pow_pos hγ_pos _) hfj_pos) ha2
          rw [Real.log_mul hγ_pos.ne' (pow_pos hα_pos _).ne'] at h1
          have h2 := div_lt_div_of_pos_right h1 hlogγ_pos
          rw [hlog_shift, add_div, div_self hlogγ_pos.ne', hlog_pow] at h2
          linarith
        have hlb1 : ((i₂ - 1 : ℕ) : ℝ) * (Q : ℝ) ≤ (b.val : ℝ) + t := by
          rw [← hlog_pow, ← hlog_shift]
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (pow_pos hα_pos _) hb1) hlogγ_pos.le
        have hlb2 : (b.val : ℝ) + t < ((i₂ - 1 : ℕ) : ℝ) * (Q : ℝ) + 1 := by
          have h1 := Real.log_lt_log (mul_pos (pow_pos hγ_pos _) hfj_pos) hb2
          rw [Real.log_mul hγ_pos.ne' (pow_pos hα_pos _).ne'] at h1
          have h2 := div_lt_div_of_pos_right h1 hlogγ_pos
          rw [hlog_shift, add_div, div_self hlogγ_pos.ne', hlog_pow] at h2
          linarith
        have hdiff_lt : (b.val : ℝ) - (a.val : ℝ) ≤ (Q : ℝ) - 1 := by
          have hbQ : b.val + 1 ≤ Q := b.isLt
          have h1 : (b.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hbQ
          have h2 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
          linarith
        have hdiff_nn : (0 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
          have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
          linarith
        have hi_eq : i₁ - 1 = i₂ - 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : ((i₁ - 1 : ℕ) : ℝ) + 1 ≤ ((i₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have h1 : ((i₂ - 1 : ℕ) : ℝ) + 1 ≤ ((i₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hgt
            nlinarith
        rw [hi_eq] at hla1 hla2
        have hba_lt1 : (b.val : ℝ) - (a.val : ℝ) < 1 := by linarith
        have hba_nat : b.val < a.val + 1 := by
          have : (b.val : ℝ) < ((a.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact Fin.ext (by omega)
      rcases le_total u₁.val u₂.val with hle | hle
      · exact hord u₁ u₂ hu₁ hu₂ hle
      · exact (hord u₂ u₁ hu₂ hu₁ hle).symm
    have hU2_le1 : U₂.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      have hord : ∀ a b : Fin Q, a ∈ U₂ → b ∈ U₂ → a.val ≤ b.val → a = b := by
        intro a b ha hb hab
        simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        obtain ⟨i₁, -, ha1, ha2⟩ := ha
        obtain ⟨i₂, -, hb1, hb2⟩ := hb
        have hla1 : (i₁ : ℝ) * (Q : ℝ) - 1 ≤ (a.val : ℝ) + t := by
          have h1 := Real.log_le_log (div_pos (pow_pos hα_pos _) hγ_pos) ha1
          rw [Real.log_div (pow_pos hα_pos _).ne' hγ_pos.ne'] at h1
          have h2 := div_le_div_of_nonneg_right h1 hlogγ_pos.le
          rw [hlog_shift, sub_div, div_self hlogγ_pos.ne', hlog_pow] at h2
          exact h2
        have hla2 : (a.val : ℝ) + t < (i₁ : ℝ) * (Q : ℝ) := by
          rw [← hlog_pow, ← hlog_shift]
          exact div_lt_div_of_pos_right
            (Real.log_lt_log (mul_pos (pow_pos hγ_pos _) hfj_pos) ha2) hlogγ_pos
        have hlb1 : (i₂ : ℝ) * (Q : ℝ) - 1 ≤ (b.val : ℝ) + t := by
          have h1 := Real.log_le_log (div_pos (pow_pos hα_pos _) hγ_pos) hb1
          rw [Real.log_div (pow_pos hα_pos _).ne' hγ_pos.ne'] at h1
          have h2 := div_le_div_of_nonneg_right h1 hlogγ_pos.le
          rw [hlog_shift, sub_div, div_self hlogγ_pos.ne', hlog_pow] at h2
          exact h2
        have hlb2 : (b.val : ℝ) + t < (i₂ : ℝ) * (Q : ℝ) := by
          rw [← hlog_pow, ← hlog_shift]
          exact div_lt_div_of_pos_right
            (Real.log_lt_log (mul_pos (pow_pos hγ_pos _) hfj_pos) hb2) hlogγ_pos
        have hdiff_lt : (b.val : ℝ) - (a.val : ℝ) ≤ (Q : ℝ) - 1 := by
          have hbQ : b.val + 1 ≤ Q := b.isLt
          have h1 : (b.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hbQ
          have h2 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
          linarith
        have hdiff_nn : (0 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
          have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
          linarith
        have hi_eq : i₁ = i₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have h1 : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hgt
            nlinarith
        rw [hi_eq] at hla1 hla2
        have hba_lt1 : (b.val : ℝ) - (a.val : ℝ) < 1 := by linarith
        have hba_nat : b.val < a.val + 1 := by
          have : (b.val : ℝ) < ((a.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact Fin.ext (by omega)
      rcases le_total u₁.val u₂.val with hle | hle
      · exact hord u₁ u₂ hu₁ hu₂ hle
      · exact (hord u₂ u₁ hu₂ hu₁ hle).symm
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le U₁ U₂).trans (by omega))

/-- **Boundary-shift norm preservation**: for any `ε ∈ (0, 1)` and `Q ≥ 96 / ε`, at most `1 / 12`
of shift indices `u : Fin Q` fail to preserve `(1 - ε / 4) * ℓ(x_u) ≤ ℓ(zeroOutCoords (E₂ u) x_u)`.
-/
theorem dens_bad_boundaryStrip_le {n Q K' : ℕ} (hQ : 1 ≤ Q) (ℓ : SymmetricNorm n) {α ε : ℝ}
    (hα : 1 < α) (hε : 0 < ε) (hQε : 96 / ε ≤ (Q : ℝ)) (f : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun u : Fin Q ↦
      ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) <
        (1 - ε / 4) * ℓ (shiftedVec α u f)] :
    (dens (Finset.univ.filter fun u : Fin Q ↦
        ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) <
          (1 - ε / 4) * ℓ (shiftedVec α u f)) : ℝ) ≤ 1 / 12 := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsub :
      (Finset.univ.filter fun u : Fin Q ↦
          ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) <
            (1 - ε / 4) * ℓ (shiftedVec α u f)) ⊆
        Finset.univ.filter fun u : Fin Q ↦
          ℓ (zeroOutCoords (boundaryStrip α Q K' f u) f) <
            (1 - (2 : ℝ) / ((1 / 12 : ℝ) * (Q : ℝ))) * ℓ f := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hsc : zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f) =
        ((α ^ (1 / (Q : ℝ))) ^ u.val) • zeroOutCoords (boundaryStrip α Q K' f u) f := by
      ext j
      simp only [zeroOutCoords_apply, shiftedVec_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hγu_pos : 0 < (α ^ (1 / (Q : ℝ))) ^ u.val :=
      pow_pos (Real.rpow_pos_of_pos (by linarith) _) _
    rw [hsc, ℓ.map_smul_eq_mul, abs_of_pos hγu_pos, norm_shiftedVec ℓ hα] at hu
    have h1 : ℓ (zeroOutCoords (boundaryStrip α Q K' f u) f) < (1 - ε / 4) * ℓ f := by nlinarith
    have h2 : (2 : ℝ) / ((1 / 12 : ℝ) * (Q : ℝ)) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 96 ≤ (Q : ℝ) * ε := (div_le_iff₀ hε).mp hQε
      linarith
    have h3 : (1 - ε / 4) * ℓ f ≤ (1 - (2 : ℝ) / ((1 / 12 : ℝ) * (Q : ℝ))) * ℓ f :=
      mul_le_mul_of_nonneg_right (by linarith) (ℓ.apply_nonneg f)
    linarith
  exact (NNRat.cast_le.mpr (Finset.dens_mono hsub)).trans
    (dens_bad_boundary_shift_le hQ ℓ (boundaryStrip α Q K' f)
      (card_boundaryStrip_shift_le_two hQ hα f) f (by norm_num : (0 : ℝ) < 1 / 12))

/-! ### Acceptance filter and deterministic level-set sandwich -/

/-- Acceptance filter for bucket `i` at shift `u : Fin Q`: keeps reported heavy hitters `j ∈ H`
whose estimated shifted frequency `γ ^ u * est j` lies in `[γ^(1/2) * α^(i-1), α^i / γ^(1/2))`. -/
@[expose]
noncomputable def acceptLevelBucket {n Q : ℕ} (α : ℝ) (u : Fin Q) (i : ℕ)
    (H : Finset (Fin n)) (est : Fin n → ℝ) : Finset (Fin n) := by
  classical
  let γ := α ^ (1 / (Q : ℝ))
  let sγ := γ ^ (1 / 2 : ℝ)
  exact H.filter fun j ↦
    sγ * α ^ (i - 1) ≤ γ ^ u.val * est j ∧ γ ^ u.val * est j < α ^ i / sγ

theorem acceptLevelBucket_empty {n Q : ℕ} (α : ℝ) (u : Fin Q) (i : ℕ) (est : Fin n → ℝ) :
    acceptLevelBucket α u i ∅ est = ∅ := by
  classical
  simp [acceptLevelBucket]

/-- Deterministic sandwich for `acceptLevelBucket`: whenever every reported `j ∈ H` satisfies
`est j ≤ f j ≤ (1 + ν) * est j` (`f j ≥ 0`) with `1 + ν ≤ γ ^ (1 / 2)`, every safe level-`i`
coordinate in `H` is accepted, and every accepted coordinate lies in the full level-`i` set of
`shiftedVec α u f`. -/
theorem acceptLevelBucket_sandwich {n Q K' : ℕ} (hQ : 1 ≤ Q) {α ν : ℝ} (hα : 1 < α)
    (hν0 : 0 ≤ ν) (hν : 1 + ν ≤ (α ^ (1 / (Q : ℝ))) ^ (1 / 2 : ℝ))
    (u : Fin Q) {i : ℕ} (hi : i ∈ Finset.Icc 1 K')
    {f : EuclideanSpace ℝ (Fin n)} (hf_nn : ∀ j, 0 ≤ f j)
    {H : Finset (Fin n)} {est : Fin n → ℝ}
    (hacc : ∀ j ∈ H, est j ≤ f j ∧ f j ≤ (1 + ν) * est j) :
    (∀ j ∈ levelSet α (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i,
      j ∈ H → j ∈ acceptLevelBucket α u i H est) ∧
    (∀ j ∈ acceptLevelBucket α u i H est, j ∈ levelSet α (shiftedVec α u f) i) := by
  classical
  set γ : ℝ := α ^ (1 / (Q : ℝ))
  set sγ : ℝ := γ ^ (1 / 2 : ℝ)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hα_pos : 0 < α := by linarith
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hα_pos _
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hα (by positivity)
  have hsγ_pos : 0 < sγ := Real.rpow_pos_of_pos hγ_pos _
  have hsγ_gt1 : 1 < sγ := Real.one_lt_rpow hγ_gt1 (by norm_num)
  have hsγ_sq : sγ * sγ = γ := by
    dsimp only [sγ]
    rw [← Real.rpow_add hγ_pos]
    norm_num
  have hγu_pos : 0 < γ ^ u.val := pow_pos hγ_pos _
  have hhi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  constructor
  · intro j hj_safe hjH
    rw [mem_levelSet_iff (by omega)] at hj_safe
    simp only [zeroOutCoords_apply, shiftedVec_apply] at hj_safe
    have hj_notE : j ∉ boundaryStrip α Q K' f u := by
      intro hmem
      simp only [hmem, ↓reduceIte, abs_zero] at hj_safe
      linarith [pow_pos hα_pos (i - 1)]
    simp only [hj_notE, ↓reduceIte, abs_mul, abs_of_nonneg (hf_nn j)] at hj_safe
    rw [show |(α ^ (1 / (Q : ℝ))) ^ u.val| = γ ^ u.val from abs_of_pos hγu_pos] at hj_safe
    have hnot_strip : ¬((α ^ (i - 1) ≤ γ ^ u.val * f j ∧ γ ^ u.val * f j < γ * α ^ (i - 1)) ∨
        (α ^ i / γ ≤ γ ^ u.val * f j ∧ γ ^ u.val * f j < α ^ i)) := by
      intro hbad
      apply hj_notE
      simp only [boundaryStrip, Finset.mem_filter, Finset.mem_univ, true_and,
        abs_of_nonneg (hf_nn j)]
      exact ⟨i, hi, hbad⟩
    have hlo_safe : γ * α ^ (i - 1) ≤ γ ^ u.val * f j := by
      by_contra hlt; push Not at hlt; exact hnot_strip (Or.inl ⟨hj_safe.1, hlt⟩)
    have hhi_safe : γ ^ u.val * f j < α ^ i / γ := by
      by_contra hge; push Not at hge; exact hnot_strip (Or.inr ⟨hge, hj_safe.2⟩)
    obtain ⟨hest_le, hfj_le⟩ := hacc j hjH
    have hest_nn : 0 ≤ est j := by
      by_contra hneg; push Not at hneg
      have h1 : (1 + ν) * est j < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      linarith [hf_nn j]
    simp only [acceptLevelBucket, Finset.mem_filter]
    refine ⟨hjH, ?_, ?_⟩
    · have h1 : sγ * (sγ * α ^ (i - 1)) ≤ sγ * (γ ^ u.val * est j) := by
        calc sγ * (sγ * α ^ (i - 1)) = (sγ * sγ) * α ^ (i - 1) := by ring
          _ = γ * α ^ (i - 1) := by rw [hsγ_sq]
          _ ≤ γ ^ u.val * f j := hlo_safe
          _ ≤ γ ^ u.val * ((1 + ν) * est j) := mul_le_mul_of_nonneg_left hfj_le hγu_pos.le
          _ = (1 + ν) * (γ ^ u.val * est j) := by ring
          _ ≤ sγ * (γ ^ u.val * est j) :=
              mul_le_mul_of_nonneg_right hν (mul_nonneg hγu_pos.le hest_nn)
      exact le_of_mul_le_mul_left h1 hsγ_pos
    · have h1 : α ^ i / γ < α ^ i / sγ := by
        rw [div_lt_div_iff₀ hγ_pos hsγ_pos]
        have : sγ < γ := by
          have := mul_lt_mul_of_pos_left hsγ_gt1 hsγ_pos
          linarith [hsγ_sq]
        exact mul_lt_mul_of_pos_left this (pow_pos hα_pos i)
      have h2 : γ ^ u.val * est j ≤ γ ^ u.val * f j := mul_le_mul_of_nonneg_left hest_le hγu_pos.le
      linarith
  · intro j hj
    simp only [acceptLevelBucket, Finset.mem_filter] at hj
    obtain ⟨hjH, hlo, hhi⟩ := hj
    obtain ⟨hest_le, hfj_le⟩ := hacc j hjH
    rw [mem_levelSet_iff (by omega), shiftedVec_apply, abs_mul, abs_of_pos hγu_pos,
      abs_of_nonneg (hf_nn j)]
    have hest_pos : 0 < γ ^ u.val * est j :=
      lt_of_lt_of_le (mul_pos hsγ_pos (pow_pos hα_pos _)) hlo
    constructor
    · have h1 : α ^ (i - 1) ≤ sγ * α ^ (i - 1) :=
        le_mul_of_one_le_left (pow_nonneg hα_pos.le _) hsγ_gt1.le
      have h2 : γ ^ u.val * est j ≤ γ ^ u.val * f j := mul_le_mul_of_nonneg_left hest_le hγu_pos.le
      linarith
    · calc γ ^ u.val * f j ≤ γ ^ u.val * ((1 + ν) * est j) :=
            mul_le_mul_of_nonneg_left hfj_le hγu_pos.le
        _ = (1 + ν) * (γ ^ u.val * est j) := by ring
        _ ≤ sγ * (γ ^ u.val * est j) := mul_le_mul_of_nonneg_right hν hest_pos.le
        _ < sγ * (α ^ i / sγ) := mul_lt_mul_of_pos_left hhi hsγ_pos
        _ = α ^ i := mul_div_cancel₀ _ hsγ_pos.ne'

/-! ### Safe contributing levels vs. full frequency counts and weights -/

private theorem safe_contributing_setup {n Q K' : ℕ} (ℓ : SymmetricNorm n)
    {α ε β₀ : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 1 + ε / 16) (hε1 : ε < 1)
    (hβ0 : 0 < β₀) (u : Fin Q) {f : EuclideanSpace ℝ (Fin n)}
    (hf_bound : ∀ j, f j ≠ 0 → 1 ≤ |shiftedVec α u f j| ∧ |shiftedVec α u f j| < α ^ K')
    (hgood_u : (1 - ε / 4) * ℓ (shiftedVec α u f) ≤
      ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 K')
    (hpos_safe : 0 < ℓ (levelVector α K' (zeroOutCoords (boundaryStrip α Q K' f u)
      (shiftedVec α u f))))
    (hcontrib : IsContributingLevel ℓ α β₀ K'
      (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i) :
    let x_u := shiftedVec α u f
    let x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
    1 ≤ levelCount α x_safe i ∧
    (β₀ / 2) * ℓ (levelVector α K' x_u) ≤ ℓ (levelBucket α x_safe i) ∧
    β₀ ≤ 1 := by
  classical
  set x_u := shiftedVec α u f
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiK : i ≤ K' := (Finset.mem_Icc.mp hi).2
  have hα_pos : 0 < α := by linarith
  have hfit_safe := sum_levelCount_le hα1 K' x_safe
  have hfit_safe_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x_safe r ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hiK)).trans hfit_safe
  have hbi_pos : 1 ≤ levelCount α x_safe i := by
    by_contra h0
    have hbi0 : levelCount α x_safe i = 0 := by omega
    have hVi0 : ℓ (levelBucket α x_safe i) = 0 := by
      rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_safe_i, hbi0]
      have hz : prefixOnesVec n 0 = 0 := by ext idx; simp [prefixOnesVec_apply]
      simp [hz]
    rw [isContributingLevel_iff, hVi0] at hcontrib
    nlinarith
  have hx_safe_bound : ∀ j : Fin n, x_safe j ≠ 0 → 1 ≤ |x_safe j| ∧ |x_safe j| < α ^ K' := by
    intro j hj
    simp only [x_safe, zeroOutCoords_apply] at hj ⊢
    by_cases hmem : j ∈ boundaryStrip α Q K' f u
    · simp [hmem] at hj
    · simp only [hmem, ↓reduceIte] at hj ⊢
      exact hf_bound j fun h0 ↦ hj (by simp [x_u, shiftedVec_apply, h0])
  have hsand_safe := norm_levelVector_sandwich ℓ hα1 (x := x_safe) hx_safe_bound
  have hsand_full := norm_levelVector_sandwich ℓ hα1 (x := x_u) fun j hj ↦
    hf_bound j fun h0 ↦ hj (by simp [x_u, shiftedVec_apply, h0])
  have hV_safe_ge : (1 / 2 : ℝ) * ℓ (levelVector α K' x_u) ≤ ℓ (levelVector α K' x_safe) := by
    have h1 : (3 / 4 : ℝ) * ℓ x_u ≤ ℓ x_safe := by
      have : (3 / 4 : ℝ) ≤ 1 - ε / 4 := by linarith
      exact (mul_le_mul_of_nonneg_right this (ℓ.apply_nonneg _)).trans hgood_u
    have h2 : (1 / 2 : ℝ) * α ≤ 3 / 4 := by linarith
    have h3 : (1 / 2 : ℝ) * ℓ (levelVector α K' x_u) ≤ (1 / 2 : ℝ) * (α * ℓ x_u) :=
      mul_le_mul_of_nonneg_left hsand_full.2 (by norm_num)
    have h4 : (1 / 2 : ℝ) * (α * ℓ x_u) ≤ (3 / 4 : ℝ) * ℓ x_u := by
      have := mul_le_mul_of_nonneg_right h2 (ℓ.apply_nonneg x_u)
      linarith
    exact (h3.trans h4).trans (h1.trans hsand_safe.1)
  have hbuck_ge_full :
      (β₀ / 2) * ℓ (levelVector α K' x_u) ≤ ℓ (levelBucket α x_safe i) := by
    have hc := isContributingLevel_iff.mp hcontrib
    have h1 : β₀ * ((1 / 2 : ℝ) * ℓ (levelVector α K' x_u)) ≤ β₀ * ℓ (levelVector α K' x_safe) :=
      mul_le_mul_of_nonneg_left hV_safe_ge hβ0.le
    linarith
  have hβ0_le1 : β₀ ≤ 1 := by
    have hleV : ℓ (levelBucket α x_safe i) ≤ ℓ (levelVector α K' x_safe) := by
      rw [levelVector_eq, levelVectorOfCounts_eq_sum_buckets]
      refine ℓ.le_of_abs_le fun idx ↦ ?_
      have hcoord : (∑ j ∈ Finset.Icc 1 K', levelBucketOfCounts n α (levelCount α x_safe) j) idx =
          ∑ j ∈ Finset.Icc 1 K', levelBucketOfCounts n α (levelCount α x_safe) j idx := by
        have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
          (fun j ↦ levelBucketOfCounts n α (levelCount α x_safe) j) (Finset.Icc 1 K')
        exact (congrFun h1 idx).trans (Finset.sum_apply idx (Finset.Icc 1 K') _)
      rw [hcoord, levelBucket_eq]
      have hnn : ∀ j, 0 ≤ levelBucketOfCounts n α (levelCount α x_safe) j idx := fun j ↦ by
        rw [levelBucketOfCounts_apply]; split_ifs
        · exact pow_nonneg hα_pos.le j
        · exact le_rfl
      rw [abs_of_nonneg (hnn i), abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnn j)]
      exact Finset.single_le_sum (fun j _ ↦ hnn j) hi
    rw [isContributingLevel_iff] at hcontrib
    nlinarith
  exact ⟨hbi_pos, hbuck_ge_full, hβ0_le1⟩

/-- For a good boundary shift `u` (`(1 - ε / 4) * ℓ(x_u) ≤ ℓ(x_safe u)`), any `β₀`-contributing
level `i` of `x_safe u` has `levelCount α x_safe i ≥ 1` and dominates the total full count of
higher levels `B_hi = {j : α ^ i ≤ |x_u j|}`. -/
theorem safe_contributing_count_full {n Q K' : ℕ} (ℓ : SymmetricNorm n)
    {α ε β₀ S : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 1 + ε / 16) (hε1 : ε < 1)
    (hβ0 : 0 < β₀) (hS : (mmc ℓ) ^ 2 ≤ S) (hK' : 1 ≤ K')
    (u : Fin Q) {f : EuclideanSpace ℝ (Fin n)}
    (hf_bound : ∀ j, f j ≠ 0 → 1 ≤ |shiftedVec α u f j| ∧ |shiftedVec α u f j| < α ^ K')
    (hgood_u : (1 - ε / 4) * ℓ (shiftedVec α u f) ≤
      ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 K')
    (hpos_safe : 0 < ℓ (levelVector α K' (zeroOutCoords (boundaryStrip α Q K' f u)
      (shiftedVec α u f))))
    (hcontrib : IsContributingLevel ℓ α β₀ K'
      (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i) :
    let x_u := shiftedVec α u f
    let x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
    let β_eff := (β₀ / 2) ^ 2 / (144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)))
    let B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
    1 ≤ levelCount α x_safe i ∧
    β_eff * (B_hi.card : ℝ) ≤ (levelCount α x_safe i : ℝ) := by
  classical
  set x_u := shiftedVec α u f
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
  set β_eff : ℝ := (β₀ / 2) ^ 2 / (144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)))
  set B_hi : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiK : i ≤ K' := (Finset.mem_Icc.mp hi).2
  have hα_pos : 0 < α := by linarith
  have hfit_safe := sum_levelCount_le hα1 K' x_safe
  have hfit_full := sum_levelCount_le hα1 K' x_u
  have hfit_safe_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x_safe r ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hiK)).trans hfit_safe
  obtain ⟨hbi_pos, hbuck_ge_full, hβ0_le1⟩ :=
    safe_contributing_setup ℓ hα1 hα2 hε1 hβ0 u hf_bound hgood_u hi hpos_safe hcontrib
  have hn1 : 1 ≤ n := hbi_pos.trans ((Finset.single_le_sum (f := levelCount α x_safe)
    (fun _ _ ↦ Nat.zero_le _) hi).trans hfit_safe)
  have hlog2 : (2 : ℝ) < Real.log (9 * (n : ℝ)) := two_lt_log_nine_mul hn1
  have hlog_pos : 0 < Real.log (9 * (n : ℝ)) := lt_trans (by norm_num) hlog2
  have hmmc_ge1 : 1 ≤ mmc ℓ := one_le_mmc ℓ
  have hS_ge1 : 1 ≤ S := le_trans (by nlinarith) hS
  have hK'_ge1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'
  have hVi_eq : ℓ (levelBucket α x_safe i) =
      α ^ i * ℓ (prefixOnesVec n (levelCount α x_safe i)) := by
    rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_safe_i, abs_of_pos (pow_pos hα_pos i)]
  refine ⟨hbi_pos, ?_⟩
  have hBhi_eq : B_hi = (Finset.Ioc i K').biUnion (levelSet α x_u) := by
    ext j
    simp only [B_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ioc]
    constructor
    · intro hge
      have hne : x_u j ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hge; linarith [pow_pos hα_pos i]
      have hfj_ne : f j ≠ 0 := by intro h0; apply hne; simp [x_u, shiftedVec_apply, h0]
      obtain ⟨_, hltK⟩ := hf_bound j hfj_ne
      have hex : ∃ r : ℕ, |x_u j| < α ^ r := ⟨K', hltK⟩
      set r₀ := Nat.find hex
      have hr0_lt : |x_u j| < α ^ r₀ := Nat.find_spec hex
      have hr0_leK : r₀ ≤ K' := Nat.find_min' hex hltK
      have hr0_gt_i : i < r₀ := by
        by_contra hle; push Not at hle
        have hpow : α ^ r₀ ≤ α ^ i := pow_le_pow_right₀ hα1.le hle
        linarith
      refine ⟨r₀, ⟨hr0_gt_i, hr0_leK⟩, ?_⟩
      rw [mem_levelSet_iff (by omega)]
      refine ⟨?_, hr0_lt⟩
      have hmin := Nat.find_min hex (show r₀ - 1 < r₀ by omega)
      push Not at hmin
      exact hmin
    · rintro ⟨r, ⟨hir, _⟩, hjr⟩
      rw [mem_levelSet_iff (by omega)] at hjr
      exact (pow_le_pow_right₀ hα1.le (by omega : i ≤ r - 1)).trans hjr.1
  have hBhi_card : B_hi.card = ∑ j ∈ Finset.Ioc i K', levelCount α x_u j := by
    rw [hBhi_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ (levelCount_eq α x_u j).symm
    · intro j₁ _ j₂ _ hne
      exact levelSet_disjoint hα1 hne
  set S_hi := B_hi.card
  have hShi_le_n : S_hi ≤ n := by simpa [S_hi] using Finset.card_le_univ B_hi
  by_cases hle : S_hi ≤ levelCount α x_safe i
  · have hcoef_le1 : β_eff ≤ 1 := by
      dsimp only [β_eff]
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ S * (K' : ℝ) := by nlinarith
      have h2 : (β₀ / 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hle_r : (S_hi : ℝ) ≤ (levelCount α x_safe i : ℝ) := by exact_mod_cast hle
    nlinarith [Nat.cast_nonneg (α := ℝ) S_hi]
  · push Not at hle
    set off : ℕ := ∑ j ∈ Finset.Icc 1 i, levelCount α x_u j
    have hoff_S : off + S_hi = ∑ j ∈ Finset.Icc 1 K', levelCount α x_u j := by
      rw [hBhi_card]
      have hunion : Finset.Icc 1 i ∪ Finset.Ioc i K' = Finset.Icc 1 K' := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i K') :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [← Finset.sum_union hdisj, hunion]
    have hoff_le_n : off + S_hi ≤ n := hoff_S ▸ hfit_full
    have : NeZero n := ⟨by omega⟩
    let σ : Equiv.Perm (Fin n) :=
      Equiv.addRight (⟨off % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩ : Fin n)
    have halpha_S_le_V : α ^ i * ℓ (prefixOnesVec n S_hi) ≤ ℓ (levelVector α K' x_u) := by
      rw [← ℓ.map_perm' σ (levelVector α K' x_u), ← abs_of_pos (pow_pos hα_pos i),
        ← ℓ.map_smul_eq_mul]
      refine ℓ.le_of_abs_le fun idx ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, prefixOnesVec_apply, permVec_apply,
        levelVector_eq, levelVectorOfCounts_apply, σ, Equiv.coe_addRight, Fin.val_add]
      by_cases hlt : idx.val < S_hi
      · simp only [hlt, ↓reduceIte, mul_one, abs_of_pos (pow_pos hα_pos i)]
        have hoff_lt_n : off < n := by omega
        have hsum_lt_n : idx.val + off < n := by omega
        have hmod : (idx.val + off % n) % n = idx.val + off := by
          rw [Nat.mod_eq_of_lt hoff_lt_n, Nat.mod_eq_of_lt hsum_lt_n]
        simp only [hmod]
        have hpos_in : ∃ j ∈ Finset.Ioc i K',
            (∑ r ∈ Finset.Ico 1 j, levelCount α x_u r) ≤ idx.val + off ∧
            idx.val + off < ∑ r ∈ Finset.Icc 1 j, levelCount α x_u r := by
          have hex : ∃ j : ℕ, i < j ∧
              idx.val + off < ∑ r ∈ Finset.Icc 1 j, levelCount α x_u r :=
            ⟨K', by
              by_contra hle'; have hS0 : S_hi = 0 := by
                rw [hBhi_card]; simp only [Finset.sum_eq_zero_iff, Finset.mem_Ioc]; omega
              omega, by omega⟩
          set j₀ := Nat.find hex
          obtain ⟨hj0_gt, hj0_lt⟩ := Nat.find_spec hex
          have hj0_leK : j₀ ≤ K' := Nat.find_min' hex ⟨by
            by_contra hle'; have hS0 : S_hi = 0 := by
              rw [hBhi_card]; simp only [Finset.sum_eq_zero_iff, Finset.mem_Ioc]; omega
            omega, by omega⟩
          refine ⟨j₀, Finset.mem_Ioc.mpr ⟨hj0_gt, hj0_leK⟩, ?_, hj0_lt⟩
          have hIco : Finset.Ico 1 j₀ = Finset.Icc 1 (j₀ - 1) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [hIco]
          by_cases hprev : j₀ - 1 = i
          · rw [hprev]; omega
          · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
            push Not at hmin; exact hmin (by omega)
        obtain ⟨j, hj, hj_lo, hj_hi⟩ := hpos_in
        have hj_icc : j ∈ Finset.Icc 1 K' :=
          Finset.Icc_subset_Icc_left (by omega : 1 ≤ i) (Finset.Ioc_subset_Icc_self hj)
        have hne : ((Finset.Icc 1 K').filter (fun r ↦
            (∑ q ∈ Finset.Ico 1 r, levelCount α x_u q) ≤ idx.val + off ∧
            idx.val + off < ∑ q ∈ Finset.Icc 1 r, levelCount α x_u q)).Nonempty :=
          ⟨j, Finset.mem_filter.mpr ⟨hj_icc, hj_lo, hj_hi⟩⟩
        simp only [hne, ↓reduceDIte, abs_of_pos (pow_pos hα_pos _)]
        set m₀ := ((Finset.Icc 1 K').filter (fun r ↦
            (∑ q ∈ Finset.Ico 1 r, levelCount α x_u q) ≤ idx.val + off ∧
            idx.val + off < ∑ q ∈ Finset.Icc 1 r, levelCount α x_u q)).min' hne
        obtain ⟨_, _, hm_hi⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        change idx.val + off < ∑ q ∈ Finset.Icc 1 m₀, levelCount α x_u q at hm_hi
        have hm_gt : i < m₀ := by
          by_contra hle'
          have hsub : Finset.Icc 1 m₀ ⊆ Finset.Icc 1 i := Finset.Icc_subset_Icc_right (by omega)
          have hsum_le : ∑ q ∈ Finset.Icc 1 m₀, levelCount α x_u q ≤ off :=
            Finset.sum_le_sum_of_subset hsub (f := levelCount α x_u)
          omega
        exact pow_le_pow_right₀ hα1.le hm_gt.le
      · simp only [hlt, ↓reduceIte, mul_zero, abs_zero]; exact abs_nonneg _
    have hones_le : (β₀ / 2) * ℓ (prefixOnesVec n S_hi) ≤
        ℓ (prefixOnesVec n (levelCount α x_safe i)) := by
      have h1 : (β₀ / 2) * (α ^ i * ℓ (prefixOnesVec n S_hi)) ≤
          α ^ i * ℓ (prefixOnesVec n (levelCount α x_safe i)) := by
        rw [← hVi_eq]
        exact (mul_le_mul_of_nonneg_left halpha_S_le_V (by positivity)).trans hbuck_ge_full
      have hαi_pos : 0 < α ^ i := pow_pos hα_pos i
      nlinarith
    have hscale := norm_prefixOnesVec_ratio_le hbi_pos hle.le hShi_le_n ℓ
    have hS_pos : 0 < ℓ (prefixOnesVec n S_hi) := by
      refine ℓ.apply_pos_of_ne_zero fun h0 ↦ ?_
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn1⟩) h0
      simp only [prefixOnesVec_apply, PiLp.zero_apply] at hval
      have h0lt : 0 < S_hi := by omega
      simp [h0lt] at hval
    have hstep : (β₀ / 2) * Real.sqrt S_hi ≤
        6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ * Real.sqrt (levelCount α x_safe i) := by
      have h1 := mul_le_mul_of_nonneg_right hones_le (Real.sqrt_nonneg S_hi)
      have h2 := h1.trans hscale
      exact le_of_mul_le_mul_right (by linarith) hS_pos
    have hsq : ((β₀ / 2) * Real.sqrt S_hi) ^ 2 ≤
        (6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ *
          Real.sqrt (levelCount α x_safe i)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have h36_le : 36 * Real.log (9 * (n : ℝ)) * (mmc ℓ) ^ 2 ≤
        144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)) := by
      have h1 : (mmc ℓ) ^ 2 ≤ S * (K' : ℝ) := by
        have := mul_le_mul_of_nonneg_left hK'_ge1 (show 0 ≤ S by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlog_pos.le
      have h3 : 0 ≤ Real.log (9 * (n : ℝ)) * (S * (K' : ℝ)) := by positivity
      linarith
    dsimp only [β_eff]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h36_le (Nat.cast_nonneg (α := ℝ) (levelCount α x_safe i))
    linarith

/-- For a good boundary shift `u` (`(1 - ε / 4) * ℓ(x_u) ≤ ℓ(x_safe u)`), any `β₀`-contributing
level `i` of `x_safe u` dominates the total squared integer frequency weight of all coordinates
outside `B_hi` relative to `W_max`. -/
theorem safe_contributing_weight_full {n Q K' : ℕ} (ℓ : SymmetricNorm n)
    {α ε β₀ S : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 1 + ε / 16) (hε1 : ε < 1)
    (hβ0 : 0 < β₀) (hS : (mmc ℓ) ^ 2 ≤ S) (hK' : 1 ≤ K')
    (u : Fin Q) {f : EuclideanSpace ℝ (Fin n)}
    (hf_nn : ∀ j, 0 ≤ f j)
    (hf_bound : ∀ j, f j ≠ 0 → 1 ≤ |shiftedVec α u f j| ∧ |shiftedVec α u f j| < α ^ K')
    (hgood_u : (1 - ε / 4) * ℓ (shiftedVec α u f) ≤
      ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 K')
    (hpos_safe : 0 < ℓ (levelVector α K' (zeroOutCoords (boundaryStrip α Q K' f u)
      (shiftedVec α u f))))
    (hcontrib : IsContributingLevel ℓ α β₀ K'
      (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i) :
    let x_u := shiftedVec α u f
    let x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
    let γ := α ^ (1 / (Q : ℝ))
    let β_eff := (β₀ / 2) ^ 2 / (144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)))
    let B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
    let W_max : ℕ := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ u.val) ^ 2))
    β_eff * (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2) ≤
      (levelCount α x_safe i : ℝ) * (W_max : ℝ) := by
  classical
  set x_u := shiftedVec α u f
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
  set γ : ℝ := α ^ (1 / (Q : ℝ))
  set β_eff : ℝ := (β₀ / 2) ^ 2 / (144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)))
  set B_hi : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
  set W_max : ℕ := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ u.val) ^ 2))
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiK : i ≤ K' := (Finset.mem_Icc.mp hi).2
  have hα_pos : 0 < α := by linarith
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hα_pos _
  have hγu_pos : 0 < γ ^ u.val := pow_pos hγ_pos _
  have hfit_safe := sum_levelCount_le hα1 K' x_safe
  have hfit_full := sum_levelCount_le hα1 K' x_u
  have hfit_safe_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x_safe r ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hiK)).trans hfit_safe
  obtain ⟨hbi_pos, hbuck_ge_full, hβ0_le1⟩ :=
    safe_contributing_setup ℓ hα1 hα2 hε1 hβ0 u hf_bound hgood_u hi hpos_safe hcontrib
  have hn1 : 1 ≤ n := hbi_pos.trans ((Finset.single_le_sum (f := levelCount α x_safe)
    (fun _ _ ↦ Nat.zero_le _) hi).trans hfit_safe)
  have hlog2 : (2 : ℝ) < Real.log (9 * (n : ℝ)) := two_lt_log_nine_mul hn1
  have hlog_pos : 0 < Real.log (9 * (n : ℝ)) := lt_trans (by norm_num) hlog2
  have hmmc_ge1 : 1 ≤ mmc ℓ := one_le_mmc ℓ
  have hS_ge1 : 1 ≤ S := le_trans (by nlinarith) hS
  have hK'_ge1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'
  have hVi_eq : ℓ (levelBucket α x_safe i) =
      α ^ i * ℓ (prefixOnesVec n (levelCount α x_safe i)) := by
    rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_safe_i, abs_of_pos (pow_pos hα_pos i)]
  have hbucket_le_V : ∀ r ∈ Finset.Icc 1 K',
      ℓ (levelBucket α x_u r) ≤ ℓ (levelVector α K' x_u) := by
    intro r hr
    rw [levelVector_eq, levelVectorOfCounts_eq_sum_buckets]
    refine ℓ.le_of_abs_le fun idx ↦ ?_
    have hcoord : (∑ q ∈ Finset.Icc 1 K', levelBucketOfCounts n α (levelCount α x_u) q) idx =
        ∑ q ∈ Finset.Icc 1 K', levelBucketOfCounts n α (levelCount α x_u) q idx := by
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun q ↦ levelBucketOfCounts n α (levelCount α x_u) q) (Finset.Icc 1 K')
      exact (congrFun h1 idx).trans (Finset.sum_apply idx (Finset.Icc 1 K') _)
    rw [hcoord, levelBucket_eq]
    have hnn : ∀ q, 0 ≤ levelBucketOfCounts n α (levelCount α x_u) q idx := fun q ↦ by
      rw [levelBucketOfCounts_apply]; split_ifs
      · exact pow_nonneg hα_pos.le q
      · exact le_rfl
    rw [abs_of_nonneg (hnn r), abs_of_nonneg (Finset.sum_nonneg fun q _ ↦ hnn q)]
    exact Finset.single_le_sum (fun q _ ↦ hnn q) hr
  have hterm : ∀ r ∈ Finset.Icc 1 i,
      (β₀ / 2) ^ 2 * ((levelCount α x_u r : ℝ) * α ^ (2 * r)) ≤
        36 * S * Real.log (9 * (n : ℝ)) * ((levelCount α x_safe i : ℝ) * α ^ (2 * i)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hri : r ≤ i := (Finset.mem_Icc.mp hr).2
    have hr_icc : r ∈ Finset.Icc 1 K' := Finset.mem_Icc.mpr ⟨hr1, hri.trans hiK⟩
    by_cases hbr_le : levelCount α x_u r ≤ levelCount α x_safe i
    · have hbr_r : (levelCount α x_u r : ℝ) ≤ (levelCount α x_safe i : ℝ) := by
        exact_mod_cast hbr_le
      have hpow_le : α ^ (2 * r) ≤ α ^ (2 * i) := pow_le_pow_right₀ hα1.le (by omega)
      have hprod : (levelCount α x_u r : ℝ) * α ^ (2 * r) ≤
          (levelCount α x_safe i : ℝ) * α ^ (2 * i) :=
        mul_le_mul hbr_r hpow_le (pow_nonneg hα_pos.le _) (Nat.cast_nonneg _)
      have hcoef : (β₀ / 2) ^ 2 ≤ 36 * S * Real.log (9 * (n : ℝ)) := by nlinarith
      exact mul_le_mul hcoef hprod (by positivity) (by positivity)
    · push Not at hbr_le
      have hbr_le_n : levelCount α x_u r ≤ n :=
        (Finset.single_le_sum (f := levelCount α x_u) (fun _ _ ↦ Nat.zero_le _) hr_icc).trans
          hfit_full
      have hfit_r : ∑ q ∈ Finset.Icc 1 r, levelCount α x_u q ≤ n :=
        (Finset.sum_le_sum_of_subset
          (Finset.Icc_subset_Icc_right (hri.trans hiK))).trans hfit_full
      have hVr : ℓ (levelBucket α x_u r) = α ^ r * ℓ (prefixOnesVec n (levelCount α x_u r)) := by
        rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hr1 hfit_r, abs_of_pos (pow_pos hα_pos r)]
      have hle_b : (β₀ / 2) * (α ^ r * ℓ (prefixOnesVec n (levelCount α x_u r))) ≤
          α ^ i * ℓ (prefixOnesVec n (levelCount α x_safe i)) := by
        rw [← hVr, ← hVi_eq]
        exact (mul_le_mul_of_nonneg_left (hbucket_le_V r hr_icc) (by positivity)).trans
          hbuck_ge_full
      have hscale := norm_prefixOnesVec_ratio_le hbi_pos hbr_le.le hbr_le_n ℓ
      have hbr_pos_norm : 0 < ℓ (prefixOnesVec n (levelCount α x_u r)) := by
        refine ℓ.apply_pos_of_ne_zero fun h0 ↦ ?_
        have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn1⟩) h0
        simp only [prefixOnesVec_apply, PiLp.zero_apply] at hval
        have h0lt : 0 < levelCount α x_u r := by omega
        simp [h0lt] at hval
      have hstep : (β₀ / 2) * α ^ r * Real.sqrt (levelCount α x_u r) ≤
          6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ * α ^ i *
            Real.sqrt (levelCount α x_safe i) := by
        have h1 := mul_le_mul_of_nonneg_right hle_b (Real.sqrt_nonneg (levelCount α x_u r))
        have h2 := mul_le_mul_of_nonneg_left hscale (pow_nonneg hα_pos.le i)
        exact le_of_mul_le_mul_right (by linarith) hbr_pos_norm
      have hsq := pow_le_pow_left₀ (by positivity) hstep 2
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlog_pos.le,
        Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul,
        show r * 2 = 2 * r by ring, show i * 2 = 2 * i by ring] at hsq
      have hS_step : 36 * Real.log (9 * (n : ℝ)) * (mmc ℓ) ^ 2 ≤
          36 * S * Real.log (9 * (n : ℝ)) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hS_step
        (show 0 ≤ (levelCount α x_safe i : ℝ) * α ^ (2 * i) by positivity)
      linarith
  have hsum_levels :
      (β₀ / 2) ^ 2 * (∑ r ∈ Finset.Icc 1 i, (levelCount α x_u r : ℝ) * α ^ (2 * r)) ≤
      36 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)) * ((levelCount α x_safe i : ℝ) * α ^ (2 * i)) := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Finset.Icc 1 i, (β₀ / 2) ^ 2 * ((levelCount α x_u r : ℝ) * α ^ (2 * r))
        ≤ ∑ _r ∈ Finset.Icc 1 i,
            36 * S * Real.log (9 * (n : ℝ)) * ((levelCount α x_safe i : ℝ) * α ^ (2 * i)) :=
          Finset.sum_le_sum hterm
      _ = (i : ℝ) * (36 * S * Real.log (9 * (n : ℝ)) *
            ((levelCount α x_safe i : ℝ) * α ^ (2 * i))) := by
          simp [Finset.sum_const]
      _ ≤ (K' : ℝ) * (36 * S * Real.log (9 * (n : ℝ)) *
            ((levelCount α x_safe i : ℝ) * α ^ (2 * i))) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hiK) (by positivity)
      _ = _ := by ring
  have hlo_le_sum : (γ ^ u.val) ^ 2 *
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2) ≤
      ∑ r ∈ Finset.Icc 1 i, (levelCount α x_u r : ℝ) * α ^ (2 * r) := by
    have hsub_lo : (Finset.univ.filter fun j : Fin n ↦ j ∉ B_hi ∧ f j ≠ 0) ⊆
        (Finset.Icc 1 i).biUnion (levelSet α x_u) := by
      intro j hj
      obtain ⟨hj_notHi, hfj_ne⟩ := (Finset.mem_filter.mp hj).2
      have hlt_i : |x_u j| < α ^ i := by
        simp only [B_hi, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_notHi
        exact hj_notHi
      obtain ⟨h1, _⟩ := hf_bound j hfj_ne
      have hex : ∃ r : ℕ, |x_u j| < α ^ r := ⟨i, hlt_i⟩
      set r₀ := Nat.find hex
      have hr0_lt : |x_u j| < α ^ r₀ := Nat.find_spec hex
      have hr0_lei : r₀ ≤ i := Nat.find_min' hex hlt_i
      have hr0_ge1 : 1 ≤ r₀ := by
        by_contra h0; have : r₀ = 0 := by omega
        rw [this, pow_zero] at hr0_lt; linarith
      refine Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_Icc.mpr ⟨hr0_ge1, hr0_lei⟩, ?_⟩
      rw [mem_levelSet_iff (by omega)]
      have hmin := Nat.find_min hex (show r₀ - 1 < r₀ by omega)
      push Not at hmin
      exact ⟨hmin, hr0_lt⟩
    have hnz_eq : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi ∧ f j ≠ 0), (f j) ^ 2 := by
      symm
      refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hj hnot
        rw [hnot hj, zero_pow two_ne_zero]
    rw [hnz_eq, Finset.mul_sum]
    calc ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi ∧ f j ≠ 0), (γ ^ u.val) ^ 2 * (f j) ^ 2
        ≤ ∑ j ∈ (Finset.Icc 1 i).biUnion (levelSet α x_u), (γ ^ u.val) ^ 2 * (f j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_lo fun _ _ _ ↦ by positivity
      _ = ∑ r ∈ Finset.Icc 1 i, ∑ j ∈ levelSet α x_u r, (γ ^ u.val) ^ 2 * (f j) ^ 2 :=
          Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ levelSet_disjoint hα1 hne
      _ ≤ ∑ r ∈ Finset.Icc 1 i, ∑ _j ∈ levelSet α x_u r, α ^ (2 * r) := by
          refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hlt := ((mem_levelSet_iff (by omega)).mp hj).2
          rw [shiftedVec_apply, abs_mul, abs_of_pos hγu_pos, abs_of_nonneg (hf_nn j)] at hlt
          have hsq := pow_le_pow_left₀ (mul_nonneg hγu_pos.le (hf_nn j)) hlt.le 2
          rw [mul_pow] at hsq
          have hrhs : (α ^ r) ^ 2 = α ^ (2 * r) := by rw [← pow_mul, mul_comm]
          linarith
      _ = ∑ r ∈ Finset.Icc 1 i, (levelCount α x_u r : ℝ) * α ^ (2 * r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, levelCount_eq]
  have hW_bound : α ^ (2 * i) ≤ 4 * (γ ^ u.val) ^ 2 * (W_max : ℝ) := by
    have hαsq_le2 : α ^ 2 ≤ 2 := by nlinarith
    have hpow_split : α ^ (2 * i) = α ^ 2 * (α ^ (i - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    set t := (α ^ (i - 1) / γ ^ u.val) ^ 2
    have ht_nn : 0 ≤ t := sq_nonneg _
    have hpow_t : α ^ (2 * i) = α ^ 2 * (γ ^ u.val) ^ 2 * t := by
      rw [hpow_split]; dsimp only [t]; rw [div_pow]; field_simp [hγu_pos.ne']
    by_cases ht1 : 1 ≤ t
    · have hfl_ge : t / 2 ≤ (Nat.floor t : ℝ) := by
        have hlt := Nat.lt_floor_add_one t
        have h1nat : 1 ≤ Nat.floor t := Nat.le_floor (by simpa using ht1)
        have h1 : (1 : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast h1nat
        linarith
      have hW_ge : (Nat.floor t : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast le_max_right 1 (Nat.floor t)
      have h2t : t ≤ 2 * (W_max : ℝ) := by linarith
      rw [hpow_t]
      calc α ^ 2 * (γ ^ u.val) ^ 2 * t ≤ 2 * (γ ^ u.val) ^ 2 * (2 * (W_max : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hαsq_le2 (sq_nonneg _)) h2t ht_nn
              (by positivity)
        _ = 4 * (γ ^ u.val) ^ 2 * (W_max : ℝ) := by ring
    · push Not at ht1
      have hW_ge1 : (1 : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast le_max_left 1 (Nat.floor t)
      rw [hpow_t]
      calc α ^ 2 * (γ ^ u.val) ^ 2 * t ≤ 2 * (γ ^ u.val) ^ 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hαsq_le2 (sq_nonneg _)) ht1.le ht_nn
              (by positivity)
        _ ≤ 4 * (γ ^ u.val) ^ 2 * (W_max : ℝ) := by nlinarith [sq_nonneg (γ ^ u.val)]
  have hcomb : (β₀ / 2) ^ 2 * ((γ ^ u.val) ^ 2 *
        (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2)) ≤
      144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)) *
        ((γ ^ u.val) ^ 2 * ((levelCount α x_safe i : ℝ) * (W_max : ℝ))) := by
    have h1 := (mul_le_mul_of_nonneg_left hlo_le_sum (sq_nonneg (β₀ / 2))).trans hsum_levels
    have h2 : (levelCount α x_safe i : ℝ) * α ^ (2 * i) ≤
        (levelCount α x_safe i : ℝ) * (4 * (γ ^ u.val) ^ 2 * (W_max : ℝ)) :=
      mul_le_mul_of_nonneg_left hW_bound (Nat.cast_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 36 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)) by positivity)
    linarith
  have hγu2_pos : 0 < (γ ^ u.val) ^ 2 := sq_pos_of_pos hγu_pos
  have hcancel : (β₀ / 2) ^ 2 * (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2) ≤
      144 * S * (K' : ℝ) * Real.log (9 * (n : ℝ)) *
        ((levelCount α x_safe i : ℝ) * (W_max : ℝ)) := by
    exact le_of_mul_le_mul_left (by linarith) hγu2_pos
  dsimp only [β_eff]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-! ### Lemma `lem:iw:sketch` (`main.tex:983-987`) and Lemma `lem:hh:to:out` (`main.tex:753-781`) -/

/-- Empirical hit rate across `R` repetitions at subsampling level `h` for level bucket `i`. -/
@[expose]
noncomputable def iwHitAvg {n Q L_max R : ℕ} (α : ℝ) (u : Fin Q) (i : ℕ)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ) (h : Fin (L_max + 1)) : ℝ :=
  (∑ r : Fin R,
    if (acceptLevelBucket α u i (H h r) (est h r)).Nonempty then (1 : ℝ) else 0) / (R : ℝ)

theorem iwHitAvg_eq {n Q L_max R : ℕ} (α : ℝ) (u : Fin Q) (i : ℕ)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ) (h : Fin (L_max + 1)) :
    iwHitAvg α u i H est h =
      (∑ r : Fin R,
        if (acceptLevelBucket α u i (H h r) (est h r)).Nonempty then (1 : ℝ) else 0) / (R : ℝ) :=
  rfl

/-- **Indyk–Woodruff level-count estimator (`lem:iw:sketch`, `main.tex:983-987`)**:
takes the ceiling of the maximum rescaled empirical hit rate across all active subsampling levels
`h ≤ L_max` (`iwHitAvg ≥ θ / 3`). -/
@[expose]
noncomputable def iwCountEst {n Q L_max R : ℕ} (α θ ε' : ℝ) (u : Fin Q)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ) (i : ℕ) : ℕ := by
  classical
  let active : Finset (Fin (L_max + 1)) := Finset.univ.filter fun h ↦
    θ / 3 ≤ iwHitAvg α u i H est h
  let raw : ℝ :=
    if hne : active.Nonempty then
      active.sup' hne fun h ↦
        iwHitAvg α u i H est h / ((1 + ε' / 4) * (1 / 2 : ℝ) ^ h.val)
    else 0
  exact Nat.ceil raw

theorem iwCountEst_eq_zero_of_empty {n Q L_max R : ℕ} {α θ ε' : ℝ} (hθ : 0 < θ) (u : Fin Q)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ) (hH : ∀ h r, H h r = ∅) (i : ℕ) :
    iwCountEst α θ ε' u H est i = 0 := by
  classical
  have havg0 : ∀ h, iwHitAvg α u i H est h = 0 := by
    intro h
    simp [iwHitAvg, hH, acceptLevelBucket_empty]
  have hact_empty : (Finset.univ.filter fun h : Fin (L_max + 1) ↦
      θ / 3 ≤ iwHitAvg α u i H est h) = ∅ := by
    ext h
    simp [havg0, show ¬(θ / 3 ≤ 0) by linarith]
  simp [iwCountEst, hact_empty]

/-- **`Estimate` recovery function (`lem:hh:to:out`, `main.tex:753-781`)**:
reconstructs `VHat = levelVectorOfCounts n α K' (iwCountEst ...)` from the subsampled heavy-hitter
outputs `(H, est)` and returns `(1 / (α * γ ^ u)) * ℓ(VHat)`. -/
@[expose]
noncomputable def estimateFromHH {n Q K' L_max R : ℕ} (ℓ : SymmetricNorm n)
    (α θ ε' : ℝ) (u : Fin Q)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ) : ℝ :=
  let bHat := iwCountEst α θ ε' u H est
  let γ := α ^ (1 / (Q : ℝ))
  (1 / (α * γ ^ u.val)) * ℓ (levelVectorOfCounts n α K' bHat)

theorem estimateFromHH_eq {n Q K' L_max R : ℕ} (ℓ : SymmetricNorm n) (α θ ε' : ℝ) (u : Fin Q)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ) :
    estimateFromHH (K' := K') ℓ α θ ε' u H est =
      (1 / (α * (α ^ (1 / (Q : ℝ))) ^ u.val)) *
        ℓ (levelVectorOfCounts n α K' (iwCountEst α θ ε' u H est)) :=
  rfl

/-- **Lemma `lem:iw:sketch` (`main.tex:983-987`)**:
If at every subsampling level `h ≤ L_max` the empirical hit rate `iwHitAvg` is bounded above by
`(1 + ε' / 4) * b_full * 2 ^ (-h)` whenever `iwHitAvg ≥ θ / 3`, then `iwCountEst ≤ b_full`; and
if at some level `h*` both `θ / 3 ≤ iwHitAvg h*` and
`(1 - ε') * (1 + ε' / 4) * b_safe * 2 ^ (-h*) ≤ iwHitAvg h*`, then
`(1 - ε') * b_safe ≤ iwCountEst`. -/
theorem iw_sketch_level_counts {n Q L_max R : ℕ} {α θ ε' : ℝ} (hε'0 : 0 < ε')
    (u : Fin Q) (i : ℕ)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ)
    {b_full b_safe : ℕ}
    (hupper : ∀ h : Fin (L_max + 1), θ / 3 ≤ iwHitAvg α u i H est h →
      iwHitAvg α u i H est h ≤ (1 + ε' / 4) * (b_full : ℝ) * (1 / 2 : ℝ) ^ h.val)
    (hlower : ∃ h : Fin (L_max + 1), θ / 3 ≤ iwHitAvg α u i H est h ∧
      (1 - ε') * (1 + ε' / 4) * (b_safe : ℝ) * (1 / 2 : ℝ) ^ h.val ≤ iwHitAvg α u i H est h) :
    iwCountEst α θ ε' u H est i ≤ b_full ∧
      (1 - ε') * (b_safe : ℝ) ≤ (iwCountEst α θ ε' u H est i : ℝ) := by
  classical
  set active : Finset (Fin (L_max + 1)) := Finset.univ.filter fun h ↦
    θ / 3 ≤ iwHitAvg α u i H est h
  have hden_pos : ∀ h : Fin (L_max + 1), 0 < (1 + ε' / 4) * (1 / 2 : ℝ) ^ h.val := fun h ↦ by
    positivity
  obtain ⟨hstar, hstar_act, hstar_lo⟩ := hlower
  have hstar_mem : hstar ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstar_act⟩
  have hne : active.Nonempty := ⟨hstar, hstar_mem⟩
  have hraw_eq : iwCountEst α θ ε' u H est i =
      Nat.ceil (active.sup' hne fun h ↦
        iwHitAvg α u i H est h / ((1 + ε' / 4) * (1 / 2 : ℝ) ^ h.val)) := by
    simp only [iwCountEst, active, hne, ↓reduceDIte]
  rw [hraw_eq]
  constructor
  · refine Nat.ceil_le.mpr ?_
    refine Finset.sup'_le hne _ fun h hh ↦ ?_
    have hact := (Finset.mem_filter.mp hh).2
    rw [div_le_iff₀ (hden_pos h)]
    have hu := hupper h hact
    linarith
  · refine le_trans ?_ (Nat.le_ceil _)
    refine le_trans ?_ (Finset.le_sup' (f := fun h : Fin (L_max + 1) ↦
      iwHitAvg α u i H est h / ((1 + ε' / 4) * (1 / 2 : ℝ) ^ h.val)) hstar_mem)
    rw [le_div_iff₀ (hden_pos hstar)]
    linarith

/-- Upper-only version of `iw_sketch_level_counts` (valid for ALL levels `i`, even non-contributing
or empty ones!). -/
theorem iwCountEst_le {n Q L_max R : ℕ} {α θ ε' : ℝ} (hε'0 : 0 < ε')
    (u : Fin Q) (i : ℕ)
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ)
    {b_full : ℕ}
    (hupper : ∀ h : Fin (L_max + 1), θ / 3 ≤ iwHitAvg α u i H est h →
      iwHitAvg α u i H est h ≤ (1 + ε' / 4) * (b_full : ℝ) * (1 / 2 : ℝ) ^ h.val) :
    iwCountEst α θ ε' u H est i ≤ b_full := by
  classical
  set active : Finset (Fin (L_max + 1)) := Finset.univ.filter fun h ↦
    θ / 3 ≤ iwHitAvg α u i H est h
  by_cases hne : active.Nonempty
  · have hraw_eq : iwCountEst α θ ε' u H est i =
        Nat.ceil (active.sup' hne fun h ↦
          iwHitAvg α u i H est h / ((1 + ε' / 4) * (1 / 2 : ℝ) ^ h.val)) := by
      simp only [iwCountEst, active, hne, ↓reduceDIte]
    rw [hraw_eq]
    refine Nat.ceil_le.mpr (Finset.sup'_le hne _ fun h hh ↦ ?_)
    have hact := (Finset.mem_filter.mp hh).2
    rw [div_le_iff₀ (by positivity)]
    linarith [hupper h hact]
  · have hraw_eq : iwCountEst α θ ε' u H est i = Nat.ceil (0 : ℝ) := by
      simp only [iwCountEst, active, hne, ↓reduceDIte]
    rw [hraw_eq, Nat.ceil_zero]
    exact Nat.zero_le _

/-- **Lemma `lem:hh:to:out` (`main.tex:753-781`)**:
Given a good boundary shift `u` and level-count estimates `bHat = iwCountEst α θ ε' u H est`
satisfying `bHat i ≤ levelCount α x_u i` for all `i ∈ Icc 1 K'` and
`(1 - ε') * levelCount α x_safe i ≤ bHat i` for all `(ε / (8 * K'))`-contributing levels `i` of
`x_safe`, `estimateFromHH ℓ α θ ε' u H est` recovers `(1 - ε) * ℓ(f) ≤ out ≤ ℓ(f)`. -/
theorem estimateFromHH_approx {n Q K' L_max R : ℕ} (hK' : 1 ≤ K')
    (ℓ : SymmetricNorm n) {ε α θ ε' : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα1 : 1 < α) (hα2 : α ≤ 1 + ε / 8)
    (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ ε / 8) (u : Fin Q) {f : EuclideanSpace ℝ (Fin n)}
    (hf_bound : ∀ j : Fin n, f j ≠ 0 → 1 ≤ |shiftedVec α u f j| ∧ |shiftedVec α u f j| < α ^ K')
    (hgood_u : (1 - ε / 4) * ℓ (shiftedVec α u f) ≤
      ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)))
    (H : Fin (L_max + 1) → Fin R → Finset (Fin n))
    (est : Fin (L_max + 1) → Fin R → Fin n → ℝ)
    (hb_le : ∀ i ∈ Finset.Icc 1 K', iwCountEst α θ ε' u H est i ≤ levelCount α (shiftedVec α u f) i)
    (hb_ge : ∀ i ∈ Finset.Icc 1 K',
      IsContributingLevel ℓ α (ε / (8 * (K' : ℝ))) K'
        (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i →
      (1 - ε') *
          (levelCount α (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i : ℝ) ≤
        (iwCountEst α θ ε' u H est i : ℝ)) :
    (1 - ε) * ℓ f ≤ estimateFromHH (K' := K') ℓ α θ ε' u H est ∧
      estimateFromHH (K' := K') ℓ α θ ε' u H est ≤ ℓ f := by
  classical
  set x_u := shiftedVec α u f
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
  set bHat := iwCountEst α θ ε' u H est
  set β₀ : ℝ := ε / (8 * (K' : ℝ))
  set C₀ : Finset ℕ := (Finset.Icc 1 K').filter (IsContributingLevel ℓ α β₀ K' x_safe)
  set bCap : ℕ → ℕ := fun i ↦ if i ∈ C₀ then min (bHat i) (levelCount α x_safe i) else 0
  set γ : ℝ := α ^ (1 / (Q : ℝ))
  have hα_pos : 0 < α := by linarith
  have hγu_pos : 0 < γ ^ u.val := pow_pos (Real.rpow_pos_of_pos hα_pos _) _
  have hx_u_bound : ∀ j : Fin n, x_u j ≠ 0 → 1 ≤ |x_u j| ∧ |x_u j| < α ^ K' := fun j hj ↦
    hf_bound j (fun h0 ↦ hj (by simp [x_u, shiftedVec_apply, h0]))
  have hx_safe_bound : ∀ j : Fin n, x_safe j ≠ 0 → 1 ≤ |x_safe j| ∧ |x_safe j| < α ^ K' := by
    intro j hj
    simp only [x_safe, zeroOutCoords_apply] at hj ⊢
    by_cases hmem : j ∈ boundaryStrip α Q K' f u
    · simp [hmem] at hj
    · simp only [hmem, ↓reduceIte] at hj ⊢; exact hx_u_bound j hj
  have hfit_full := sum_levelCount_le hα1 K' x_u
  have hfit_safe := sum_levelCount_le hα1 K' x_safe
  have hfit_hat : ∑ i ∈ Finset.Icc 1 K', bHat i ≤ n :=
    (Finset.sum_le_sum hb_le).trans hfit_full
  have hsand_full := norm_levelVector_sandwich ℓ hα1 (x := x_u) hx_u_bound
  have hsand_safe := norm_levelVector_sandwich ℓ hα1 (x := x_safe) hx_safe_bound
  have hVHat_le_V : ℓ (levelVectorOfCounts n α K' bHat) ≤ ℓ (levelVector α K' x_u) := by
    rw [levelVector_eq]
    exact norm_levelVectorOfCounts_mono ℓ hfit_full hb_le
  have hbCap_le_hat : ∀ i ∈ Finset.Icc 1 K', bCap i ≤ bHat i := fun i _ ↦ by
    dsimp only [bCap]; split_ifs
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  have hbCap_le_safe : ∀ i ∈ Finset.Icc 1 K', bCap i ≤ levelCount α x_safe i := fun i _ ↦ by
    dsimp only [bCap]; split_ifs
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _
  have hVCap_le_VHat : ℓ (levelVectorOfCounts n α K' bCap) ≤ ℓ (levelVectorOfCounts n α K' bHat) :=
    norm_levelVectorOfCounts_mono ℓ hfit_hat hbCap_le_hat
  -- Block shrinkage on contributing levels `C₀` of `x_safe`:
  let S_blk (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun idx ↦
    (∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) ≤ idx.val ∧
      idx.val < ∑ j ∈ Finset.Icc 1 i, levelCount α x_safe j
  let T_blk (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun idx ↦
    (∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) ≤ idx.val ∧
      idx.val < (∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) + bCap i
  have hsum_split : ∀ (g : ℕ → ℕ) (i : ℕ), 1 ≤ i →
      ∑ j ∈ Finset.Icc 1 i, g j = (∑ j ∈ Finset.Ico 1 i, g j) + g i := by
    intro g i hi
    have hins : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hins, Finset.sum_insert (by simp), add_comm]
  have hS_disj : Set.PairwiseDisjoint (↑C₀ : Set ℕ) S_blk := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    simp only [S_blk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Finset.Icc 1 i₁ ⊆ Finset.Ico 1 i₂ := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have := Finset.sum_le_sum_of_subset hsub (f := levelCount α x_safe); omega
    · have hsub : Finset.Icc 1 i₂ ⊆ Finset.Ico 1 i₁ := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have := Finset.sum_le_sum_of_subset hsub (f := levelCount α x_safe); omega
  have hT_sub_S : ∀ i ∈ C₀, T_blk i ⊆ S_blk i := by
    intro i hi idx hidx
    have hi_icc := (Finset.mem_filter.mp hi).1
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
    have hle := hbCap_le_safe i hi_icc
    simp only [T_blk, S_blk, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    rw [hsum_split (levelCount α x_safe) i hi1]; omega
  have hcard_blk : ∀ (a b : ℕ), a + b ≤ n →
      (Finset.univ.filter fun idx : Fin n ↦ a ≤ idx.val ∧ idx.val < a + b).card = b := by
    intro a b hab
    calc (Finset.univ.filter fun idx : Fin n ↦ a ≤ idx.val ∧ idx.val < a + b).card
        = (Finset.univ : Finset (Fin b)).card :=
          Finset.card_bij (fun idx hidx ↦ ⟨idx.val - a, by
              have := (Finset.mem_filter.mp hidx).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun idx₁ h₁ idx₂ h₂ heq ↦ by
              have h1 := (Finset.mem_filter.mp h₁).2
              have h2 := (Finset.mem_filter.mp h₂).2
              have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
            (fun r _ ↦ ⟨⟨a + r.val, by omega⟩, by simp [r.isLt], Fin.ext (by simp)⟩)
      _ = b := Finset.card_fin b
  have hshrink := norm_blocks_shrink_ge ℓ hS_disj hT_sub_S (fun i ↦ α ^ i)
    (fun i _ ↦ pow_nonneg hα_pos.le i) (by linarith : ε' ≤ 1) (fun i hi ↦ by
      have hi_icc := (Finset.mem_filter.mp hi).1
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
      have hiK : i ≤ K' := (Finset.mem_Icc.mp hi_icc).2
      have hfit_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x_safe r ≤ n :=
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hiK)).trans hfit_safe
      have hle_b := hbCap_le_safe i hi_icc
      have hS_card : (S_blk i).card = levelCount α x_safe i := by
        have h1 := hcard_blk (∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) (levelCount α x_safe i)
          (by rw [← hsum_split (levelCount α x_safe) i hi1]; exact hfit_i)
        simpa only [S_blk, hsum_split (levelCount α x_safe) i hi1] using h1
      have hT_card : (T_blk i).card = bCap i :=
        hcard_blk (∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) (bCap i)
          (by rw [hsum_split (levelCount α x_safe) i hi1] at hfit_i; omega)
      rw [hS_card, hT_card]
      have hge := hb_ge i hi_icc (Finset.mem_filter.mp hi).2
      have h2 : (1 - ε') * (levelCount α x_safe i : ℝ) ≤ (levelCount α x_safe i : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
      simp only [bCap, hi, ↓reduceIte, Nat.cast_min, le_min_iff]
      exact ⟨hge, h2⟩)
  -- Identify `vFull` with the contributing-level sum `∑ i ∈ C₀, levelBucket α x_safe i`.
  have hvFull_eq :
      (∑ i ∈ C₀, WithLp.toLp 2 (fun idx : Fin n ↦ if idx ∈ S_blk i then α ^ i else 0)) =
      ∑ i ∈ C₀, levelBucket α x_safe i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext idx
    simp only [S_blk, Finset.mem_filter, Finset.mem_univ, true_and, levelBucket_eq,
      levelBucketOfCounts_apply]
  -- Embed `vSub` into `levelVectorOfCounts n α K' bCap` by a permutation!
  have hvSub_le_VCap :
      ℓ (∑ i ∈ C₀, WithLp.toLp 2 (fun idx : Fin n ↦ if idx ∈ T_blk i then α ^ i else 0)) ≤
      ℓ (levelVectorOfCounts n α K' bCap) := by
    let U : Finset (Fin n) := C₀.biUnion T_blk
    have hT_disj : Set.PairwiseDisjoint (↑C₀ : Set ℕ) T_blk := fun i₁ h₁ i₂ h₂ hne ↦
      (hS_disj h₁ h₂ hne).mono (hT_sub_S i₁ h₁) (hT_sub_S i₂ h₂)
    have hmem_T : ∀ idx ∈ U, ∃! i, i ∈ C₀ ∧ idx ∈ T_blk i := by
      intro idx hidx
      obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.mp hidx
      exact ⟨i, ⟨hi, ht⟩, fun j ⟨hj, htj⟩ ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hT_disj hj hi hne) htj ht⟩
    let bOf (a : U) : ℕ := Classical.choose (hmem_T a.val a.property).exists
    have hbOf_spec : ∀ a : U, bOf a ∈ C₀ ∧ a.val ∈ T_blk (bOf a) :=
      fun a ↦ Classical.choose_spec (hmem_T a.val a.property).exists
    let gFun (a : U) : Fin n :=
      let i := bOf a
      let r := a.val.val - ∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j
      ⟨(∑ j ∈ Finset.Ico 1 i, bCap j) + r, by
        have hi_icc := (Finset.mem_filter.mp (hbOf_spec a).1).1
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
        have hiK : i ≤ K' := (Finset.mem_Icc.mp hi_icc).2
        have ht := (hbOf_spec a).2
        simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hfit_c : ∑ j ∈ Finset.Icc 1 i, bCap j ≤ n :=
          (Finset.sum_le_sum fun j hj ↦ hbCap_le_safe j
            (Finset.Icc_subset_Icc_right hiK hj)).trans
            ((Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hiK)).trans hfit_safe)
        rw [hsum_split bCap i hi1] at hfit_c
        dsimp only [i, r] at hfit_c ⊢
        omega⟩
    have hg_inj : Function.Injective gFun := by
      intro a₁ a₂ heq
      have hval := congrArg Fin.val heq
      dsimp only [gFun] at hval
      set i₁ := bOf a₁
      set i₂ := bOf a₂
      have h1_icc := (Finset.mem_filter.mp (hbOf_spec a₁).1).1
      have h2_icc := (Finset.mem_filter.mp (hbOf_spec a₂).1).1
      have h1_1 : 1 ≤ i₁ := (Finset.mem_Icc.mp h1_icc).1
      have h2_1 : 1 ≤ i₂ := (Finset.mem_Icc.mp h2_icc).1
      have ht1 := (hbOf_spec a₁).2
      have ht2 := (hbOf_spec a₂).2
      simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      change (∑ j ∈ Finset.Ico 1 i₁, levelCount α x_safe j) ≤ a₁.val.val ∧
        a₁.val.val < (∑ j ∈ Finset.Ico 1 i₁, levelCount α x_safe j) + bCap i₁ at ht1
      change (∑ j ∈ Finset.Ico 1 i₂, levelCount α x_safe j) ≤ a₂.val.val ∧
        a₂.val.val < (∑ j ∈ Finset.Ico 1 i₂, levelCount α x_safe j) + bCap i₂ at ht2
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : Finset.Icc 1 i₁ ⊆ Finset.Ico 1 i₂ := fun j hj ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
          have hs := Finset.sum_le_sum_of_subset hsub (f := bCap)
          rw [hsum_split bCap i₁ h1_1] at hs; omega
        · have hsub : Finset.Icc 1 i₂ ⊆ Finset.Ico 1 i₁ := fun j hj ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
          have hs := Finset.sum_le_sum_of_subset hsub (f := bCap)
          rw [hsum_split bCap i₂ h2_1] at hs; omega
      rw [hi_eq] at hval ht1
      exact Subtype.ext (Fin.ext (by omega))
    obtain ⟨σ, hσ⟩ := exists_perm_extending ⟨gFun, hg_inj⟩
    rw [← ℓ.map_perm' σ (levelVectorOfCounts n α K' bCap)]
    refine ℓ.le_of_abs_le fun idx ↦ ?_
    have hcoord_sub :
        (∑ i ∈ C₀, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T_blk i then α ^ i else 0)) idx =
        ∑ i ∈ C₀, if idx ∈ T_blk i then α ^ i else 0 := by
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun i ↦ WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T_blk i then α ^ i else 0)) C₀
      exact (congrFun h1 idx).trans (Finset.sum_apply idx C₀ _)
    rw [hcoord_sub, permVec_apply, levelVectorOfCounts_eq_sum_buckets]
    have hcoord_V : (∑ i ∈ Finset.Icc 1 K', levelBucketOfCounts n α bCap i) (σ idx) =
        ∑ i ∈ Finset.Icc 1 K', levelBucketOfCounts n α bCap i (σ idx) := by
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun i ↦ levelBucketOfCounts n α bCap i) (Finset.Icc 1 K')
      exact (congrFun h1 (σ idx)).trans (Finset.sum_apply (σ idx) (Finset.Icc 1 K') _)
    rw [hcoord_V]
    by_cases hidx : idx ∈ U
    · set a : U := ⟨idx, hidx⟩
      set i := bOf a
      have hiC0 : i ∈ C₀ := (hbOf_spec a).1
      have hi_icc : i ∈ Finset.Icc 1 K' := (Finset.mem_filter.mp hiC0).1
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
      have hti : idx ∈ T_blk i := (hbOf_spec a).2
      have hlhs : (∑ r ∈ C₀, if idx ∈ T_blk r then α ^ r else 0) = α ^ i := by
        rw [Finset.sum_eq_single i]
        · simp [hti]
        · intro r hr hne
          have hnot : idx ∉ T_blk r := Finset.disjoint_right.mp (hT_disj hr hiC0 hne) hti
          simp [hnot]
        · intro hnot; exact absurd hiC0 hnot
      have hσ_eq : σ idx = gFun a := hσ a
      have hV_term : levelBucketOfCounts n α bCap i (σ idx) = α ^ i := by
        rw [hσ_eq, levelBucketOfCounts_apply]
        have ht := hti
        simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hcond : (∑ j ∈ Finset.Ico 1 i, bCap j) ≤ (gFun a).val ∧
            (gFun a).val < ∑ j ∈ Finset.Icc 1 i, bCap j := by
          dsimp only [gFun]; rw [hsum_split bCap i hi1]
          change (∑ j ∈ Finset.Ico 1 i, bCap j) ≤
            (∑ j ∈ Finset.Ico 1 i, bCap j) +
              (idx.val - ∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) ∧
            (∑ j ∈ Finset.Ico 1 i, bCap j) +
              (idx.val - ∑ j ∈ Finset.Ico 1 i, levelCount α x_safe j) <
            (∑ j ∈ Finset.Ico 1 i, bCap j) + bCap i
          omega
        simp [hcond]
      have hnn : ∀ r, 0 ≤ levelBucketOfCounts n α bCap r (σ idx) := fun r ↦ by
        rw [levelBucketOfCounts_apply]; split_ifs
        · exact pow_nonneg hα_pos.le r
        · exact le_rfl
      rw [hlhs, abs_of_nonneg (pow_nonneg hα_pos.le i),
        abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ hnn r), ← hV_term]
      exact Finset.single_le_sum (fun r _ ↦ hnn r) hi_icc
    · have hlhs : (∑ r ∈ C₀, if idx ∈ T_blk r then α ^ r else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot : idx ∉ T_blk r := fun ht ↦ hidx (Finset.mem_biUnion.mpr ⟨r, hr, ht⟩)
        simp [hnot]
      rw [hlhs, abs_zero]
      exact abs_nonneg _
  -- Combine `norm_levelVector_contributing_sandwich`, `hshrink`, `hvSub_le_VCap`, `hVCap_le_VHat`.
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'
  have hβ0_nn : 0 ≤ β₀ := by positivity
  have hcontrib_sand := norm_levelVector_contributing_sandwich ℓ hα1 hβ0_nn K' x_safe
  have hlow_xu : (1 - ε) * ℓ x_u ≤ (1 / α) * ℓ (levelVectorOfCounts n α K' bHat) := by
    have hV_safe_le_C0 : (1 - ε / 8) * ℓ (levelVector α K' x_safe) ≤
        ℓ (∑ i ∈ C₀, levelBucket α x_safe i) := by
      have h1 := hcontrib_sand.1
      have hKβ : (K' : ℝ) * β₀ = ε / 8 := by dsimp only [β₀]; field_simp [hK'_pos.ne']
      rw [hKβ] at h1
      exact h1
    have h1 : (1 - ε') * ((1 - ε / 8) * ℓ x_safe) ≤ ℓ (levelVectorOfCounts n α K' bHat) := by
      have ha : (1 - ε / 8) * ℓ x_safe ≤ ℓ (∑ i ∈ C₀, levelBucket α x_safe i) :=
        (mul_le_mul_of_nonneg_left hsand_safe.1 (by linarith)).trans hV_safe_le_C0
      have hb : (1 - ε') * ((1 - ε / 8) * ℓ x_safe) ≤
          (1 - ε') * ℓ (∑ i ∈ C₀, levelBucket α x_safe i) :=
        mul_le_mul_of_nonneg_left ha (by linarith)
      rw [hvFull_eq] at hshrink
      exact hb.trans (hshrink.trans (hvSub_le_VCap.trans hVCap_le_VHat))
    have h2 : (1 - ε') * ((1 - ε / 8) * ((1 - ε / 4) * ℓ x_u)) ≤
        ℓ (levelVectorOfCounts n α K' bHat) := by
      have ha := mul_le_mul_of_nonneg_left hgood_u (by linarith : 0 ≤ 1 - ε / 8)
      have hb := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - ε')
      exact hb.trans h1
    have hpoly : α * (1 - ε) ≤ (1 - ε') * (1 - ε / 8) * (1 - ε / 4) := by
      have h1 : (1 - ε / 8) * (1 - ε / 8) * (1 - ε / 4) ≤
          (1 - ε') * (1 - ε / 8) * (1 - ε / 4) := by
        have ha : (1 - ε / 8) * (1 - ε / 8) ≤ (1 - ε') * (1 - ε / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right ha (by linarith)
      have h2a : 1 - ε / 4 ≤ (1 - ε / 8) * (1 - ε / 8) := by nlinarith [sq_nonneg ε]
      have h2b : 1 - ε / 2 ≤ (1 - ε / 4) * (1 - ε / 4) := by nlinarith [sq_nonneg ε]
      have h2c : (1 - ε / 4) * (1 - ε / 4) ≤ (1 - ε / 8) * (1 - ε / 8) * (1 - ε / 4) :=
        mul_le_mul_of_nonneg_right h2a (by linarith)
      have h2d : (1 + ε / 8) * (1 - ε) ≤ 1 - ε / 2 := by nlinarith [sq_nonneg ε]
      have h3 : α * (1 - ε) ≤ (1 + ε / 8) * (1 - ε) := by nlinarith
      linarith
    have h3 : α * ((1 - ε) * ℓ x_u) ≤ ℓ (levelVectorOfCounts n α K' bHat) := by
      have := mul_le_mul_of_nonneg_right hpoly (ℓ.apply_nonneg x_u)
      linarith
    rw [one_div, le_inv_mul_iff₀ hα_pos]
    exact h3
  have hhi_xu : (1 / α) * ℓ (levelVectorOfCounts n α K' bHat) ≤ ℓ x_u := by
    rw [one_div, inv_mul_le_iff₀ hα_pos]
    exact hVHat_le_V.trans hsand_full.2
  have hnorm_xu : ℓ x_u = γ ^ u.val * ℓ f := norm_shiftedVec ℓ hα1 u f
  have hest_eq : estimateFromHH (K' := K') ℓ α θ ε' u H est =
      (γ ^ u.val)⁻¹ * ((1 / α) * ℓ (levelVectorOfCounts n α K' bHat)) := by
    simp only [estimateFromHH, bHat, γ]
    field_simp [hα_pos.ne', hγu_pos.ne']
  rw [hest_eq]
  rw [hnorm_xu] at hlow_xu hhi_xu
  constructor
  · rw [le_inv_mul_iff₀ hγu_pos]; linarith
  · rw [inv_mul_le_iff₀ hγu_pos]; linarith

end Papers.arxiv_2109_01635
