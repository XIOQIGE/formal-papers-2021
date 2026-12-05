module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.UnrestrictedEnergySplit
public import Papers.arxiv_2106_06470.UnrestrictedRecoveryGlue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unrestricted (`K = ∞`) `Γ`-Limsup Bound and Recovery Sequence (`arXiv:2106.06470v2`)

Recovery sequences and sequential `Γ`-upper limit inequalities for unrestricted displacements
(`K = ∞`) in `L⁰((a, b); EReal) × 𝓜(a, b)` under `TendstoL0FlatLoc`, both for the strict
limiting energy `limitEnergyKInfty` and for its finite-set-relaxed counterpart
`limitEnergyKInftyRelaxed`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».seqGammaLimsupKInfty`: sequential `Γ`-upper limit on
  `L⁰((a, b); EReal) × 𝓜(a, b)` with respect to `TendstoL0FlatLoc`.
- `Papers.«arxiv-2106.06470».exists_recovery_seq_kInfty`: unconditional existence of a
  `TendstoL0FlatLoc` recovery sequence for `limitEnergyKInfty` (`Corollary 6.5`).
- `Papers.«arxiv-2106.06470».exists_recovery_seq_kInftyRelaxed`: unconditional existence of a
  `TendstoL0FlatLoc` recovery sequence for `limitEnergyKInftyRelaxed`.
- `Papers.«arxiv-2106.06470».seqGammaLimsupKInfty_le_limitEnergyKInfty`,
  `Papers.«arxiv-2106.06470».seqGammaLimsupKInfty_le_limitEnergyKInftyRelaxed`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Corollary 6.5 (`main.tex:1515–1549`).

## Formalization notes

See `README.md#formalization-notes` regarding finite-atomic perturbations in `𝓕(u)` under
`TendstoL0FlatLoc`; formalized via `limitEnergyKInftyRelaxed` and
`exists_recovery_seq_kInftyRelaxed`.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Sequential `Γ`-limsup for `K = ∞` and constant recovery when `E = ⊤` -/

/-- Sequential `Γ`-upper limit `E''(u, γ)` on `L⁰((a, b); EReal) × 𝓜(a, b)` with respect to
`TendstoL0FlatLoc` along `ε_n → 0⁺`. -/
noncomputable def seqGammaLimsupKInfty (a b c₀ : ℝ) (ε : ℕ → ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal :=
  ⨅ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (_ : TendstoL0FlatLoc a b uSeq γSeq u γ),
    limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop

/-- Unfolding identity for `seqGammaLimsupKInfty`. -/
theorem seqGammaLimsupKInfty_def (a b c₀ : ℝ) (ε : ℕ → ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsupKInfty a b c₀ ε u γ =
      ⨅ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
        (_ : TendstoL0FlatLoc a b uSeq γSeq u γ),
        limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop := by
  rw [seqGammaLimsupKInfty]

private lemma tendstoL0FlatLoc_const {a b : ℝ} (hab : a < b) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : TendstoL0FlatLoc a b (fun _ ↦ u) (fun _ ↦ γ) u γ := by
  refine ⟨Eventually.of_forall fun _ ↦ tendsto_const_nhds, IntervalPartition.trivial hab,
    fun A _ _ _ ↦ ?_⟩
  have hfn0 : flatNormOnOpen a b A (0 : SignedMeasure (Ioo a b)) = 0 := le_antisymm
    ((flatNormOnOpen_nonneg_and_le_radonNorm A 0).2.trans_eq SignedMeasure.radonNorm_zero)
    (flatNormOnOpen_nonneg_and_le_radonNorm A 0).1
  dsimp only; rw [sub_self, hfn0]; exact tendsto_const_nhds

/-! ### 2. Global recovery sequence for `IsLimitAdmissibleKInfty` -/

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_recovery_seq_of_isLimitAdmissibleKInfty {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 ≤ c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (hadm : IsLimitAdmissibleKInfty a b u γ) :
    ∃ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
      TendstoL0FlatLoc a b uSeq γSeq u γ ∧
      limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop ≤
        limitEnergyKInfty a b c₀ u γ := by
  classical
  obtain ⟨⟨rep₀⟩, g, hg_F, hγ_res, hl2_F⟩ := hadm
  let rep := rep₀.coarsen hab; let P := rep.part
  let goodIdx := Finset.univ.filter fun i : Fin P.m ↦ rep.α i = 0
  let intIdx : Finset (Fin P.m) := Finset.univ.filter fun i : Fin P.m ↦ 0 < i.1
  let J_int : Finset ℝ := intIdx.image fun i ↦ P.pts i.castSucc
  obtain ⟨hF_eq, wSub, KSub, γSub, hsub_props, hE_lim_eq⟩ :=
    limitEnergyKInfty_eq_coarsen_sum hab hc₀ rep₀ hg_F hγ_res hl2_F
  obtain ⟨wR, hwR_bv, -, -, hwR_rlim, hwR_rc, hwR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab rep.memBV_w
  have hsub_rec (i : Fin P.m) :
      ∃ (φ : ℕ → ℝ → ℝ) (F : ℕ → Finset ℝ) (c gHat : ℕ → ℝ → ℝ) (err M B_en : ℕ → ℝ)
        (γHat : ℕ → SignedMeasure (Ioo (P.pts i.castSucc) (P.pts i.succ))),
        i ∈ goodIdx →
        (∀ k, ContDiff ℝ 1 (φ k)) ∧
        (∀ k, ∀ x ∈ Icc (P.pts i.castSucc) (P.pts i.succ), |deriv (φ k) x| ≤ M k) ∧
        (∀ k, 0 ≤ M k) ∧
        (∀ k, ∀ y ∈ F k, y ∈ Ioo (P.pts i.castSucc) (P.pts i.succ)) ∧
        (∀ k, ∀ x ∈ Ioo (P.pts i.castSucc) (P.pts i.succ),
          |φ k x + stepSum (F k) (c k) x| ≤ KSub i) ∧
        (∀ k, ∀ x ∈ Ioo (P.pts i.castSucc) (P.pts i.succ),
          |φ k x + stepSum (F k) (c k) x - wR x| ≤ err k) ∧
        Tendsto err atTop (𝓝 0) ∧
        (∀ k, IntegrableOn (gHat k) (Ioo (P.pts i.castSucc) (P.pts i.succ)) volume) ∧
        (∀ k, MemLp (fun x ↦ deriv (φ k) x - gHat k x) 2
          (volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ)))) ∧
        Tendsto B_en atTop (𝓝
          ((∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ),
              (bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) ^ 2) +
            c₀ * (∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ), |g x|) +
            2 * (∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
              cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)) +
            c₀ * (bvCantorPart (P.pts i.castSucc) (P.pts i.succ) (wSub i)).radonNorm)) ∧
        (∀ k, (∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ),
              (deriv (φ k) x - gHat k x) ^ 2) +
            c₀ * (∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ), |gHat k x|) +
            2 * (∑ y ∈ F k, cohesiveF c₀ (|c k y| / 2)) ≤ B_en k) ∧
        (∀ k (hF : ∀ y ∈ F k, y ∈ Ioo (P.pts i.castSucc) (P.pts i.succ)),
          γHat k = (∑ y ∈ (F k).attach,
            c k y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) +
            lebesgueDensityMeasure (P.pts i.castSucc) (P.pts i.succ) (gHat k)) ∧
        Tendsto (fun k ↦ flatNormIoo (P.pts i.castSucc) (P.pts i.succ) (γHat k - γSub i))
          atTop (𝓝 0) := by
    by_cases hi : i ∈ goodIdx
    · obtain ⟨hae_rep, hbv_i, _, hK_i, hg_i, _, hγ_i, hl2_i⟩ := hsub_props i hi
      have hwR_ae_i : wR =ᵐ[volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ))] wSub i := by
        have htmp := Filter.EventuallyEq.trans
          (ae_restrict_of_ae_restrict_of_subset (P.subinterval_props i).2 hwR_ae) hae_rep.symm
        rw [P.subinterval_def i] at htmp; exact htmp
      rw [P.subinterval_def i] at hg_i hl2_i
      obtain ⟨φ, F, c, gHat, err, M, B_en, γHat, h⟩ := exists_subinterval_recovery
        (P.subinterval_props i).1 hc₀ hbv_i hK_i hg_i hγ_i hl2_i
        hwR_bv hwR_rlim hwR_rc hwR_ae_i
      exact ⟨φ, F, c, gHat, err, M, B_en, γHat, fun _ ↦ h⟩
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ ∅, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
        fun _ ↦ 0, fun _ ↦ 0, fun h ↦ (hi h).elim⟩
  choose φSub FSub cSub gHatSub errSub MSub B_en γHatSub hSubProps using hsub_rec
  let J_all : ℕ → Finset ℝ := fun k ↦ J_int ∪ goodIdx.biUnion (fun i ↦ FSub i k)
  let rRad : ℕ → ℝ := fun k ↦ 2⁻¹ ^ (k + 2) / (((J_all k).card : ℝ) + 1)
  have hrRad_pos (k : ℕ) : 0 < rRad k := by positivity
  have hJ_int_ioo : ∀ y ∈ J_int, y ∈ Ioo a b := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have h0 : (0 : Fin (P.m + 1)) < i.castSucc := (Finset.mem_filter.mp hi).2
    have hl : i.castSucc < Fin.last P.m := Fin.castSucc_lt_last i
    have ha_lt : a < P.pts i.castSucc :=
      calc a = P.pts 0 := P.pts_zero.symm
        _ < P.pts i.castSucc := P.strictMono h0
    have hb_lt : P.pts i.castSucc < b :=
      calc P.pts i.castSucc < P.pts (Fin.last P.m) := P.strictMono hl
        _ = b := P.pts_last
    exact ⟨ha_lt, hb_lt⟩
  have hJ_all_ioo (k : ℕ) : ∀ y ∈ J_all k, y ∈ Ioo a b := fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact hJ_int_ioo y hy1
    · obtain ⟨i, hi, hyF⟩ := Finset.mem_biUnion.mp hy2
      exact (P.subinterval_props i).2 (P.subinterval_def i ▸ (hSubProps i hi).2.2.2.1 k y hyF)
  let G' : ℕ → ℝ → ℝ := fun k ↦ gluedG' P goodIdx (fun i ↦ φSub i k)
  let C_val : ℕ → ℝ → Fin P.m → ℝ := fun k r_esc ↦
    gluedCVal rep goodIdx (fun i ↦ φSub i k) r_esc
  let jumpFn : ℕ → ℝ → ℝ → ℝ := fun k r_esc ↦
    gluedJumpFn rep goodIdx intIdx (fun i ↦ FSub i k) (fun i ↦ φSub i k) (fun i ↦ cSub i k) r_esc
  let i₀ : Fin P.m := ⟨0, P.one_le_m hab⟩
  let uTil : ℕ → ℝ → ℝ → ℝ := fun k r_esc ↦
    gluedUTil a b hab rep goodIdx intIdx (fun i ↦ FSub i k) (fun i ↦ φSub i k)
      (fun i ↦ cSub i k) (J_all k) r_esc
  let G_glob : ℕ → ℝ → ℝ := fun k x ↦ ∑ i ∈ goodIdx, (P.subinterval i).indicator (gHatSub i k) x
  have hG'_int (k : ℕ) : IntegrableOn (G' k) (Ioo a b) volume :=
    gluedG'_integrableOn P goodIdx (fun i ↦ φSub i k) fun i hi ↦ (hSubProps i hi).1 k
  have hG_glob_int (k : ℕ) : IntegrableOn (G_glob k) (Ioo a b) volume :=
    (integrable_sum_finset goodIdx fun i hi ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
      (P.subinterval_def i ▸ (hSubProps i hi).2.2.2.2.2.2.2.1 k)).integrableOn
  have huTil_eq (k : ℕ) (r_esc : ℝ) (i : Fin P.m) {x : ℝ} (hx : x ∈ P.subinterval i) :
      uTil k r_esc x =
        if rep.α i = 0 then φSub i k x + stepSum (FSub i k) (cSub i k) x
        else if rep.α i = ⊤ then r_esc else -r_esc :=
    gluedUTil_eq hab rep goodIdx intIdx rfl rfl (fun j ↦ FSub j k) (fun j ↦ φSub j k)
      (fun j ↦ cSub j k) (J_all k) rfl
      (fun j hj y hy ↦ P.subinterval_def j ▸ (hSubProps j hj).2.2.2.1 k y hy)
      (fun j hj ↦ (hSubProps j hj).1 k) r_esc i hx
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall hε_pos⟩
  have hε_inv : Tendsto (fun n ↦ (ε n)⁻¹) atTop atTop := hε_gt.inv_tendsto_nhdsGT_zero
  have ht_rad : Tendsto (fun n ↦ ε n ^ 2 + 2 * ε n) atTop (𝓝 0) := by
    have h := (hε_lim.pow 2).add (hε_lim.const_mul 2)
    simpa using h
  have hex_N0 (k : ℕ) : ∃ N0 : ℕ, ∀ n ≥ N0,
      ε n < 1 ∧ ε n ^ 2 + 2 * ε n < rRad k ∧ IsJumpSeparated (J_all k) a b (ε n) ∧
      (∀ i ∈ goodIdx, ∀ y ∈ FSub i k,
        P.pts i.castSucc < y - ε n ^ 2 - 2 * ε n ∧ y + ε n ^ 2 + 2 * ε n < P.pts i.succ) ∧
      (∀ i ∈ goodIdx,
        2 * (ε n + 1) * c₀ * MSub i k * (ε n ^ 2 + 2 * ε n) * ((FSub i k).card : ℝ) <
          2⁻¹ ^ k / ((P.m : ℝ) + 1) ∧
        c₀ * |(∫ x in P.subinterval i,
            nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) -
            (∫ x in P.subinterval i, |gHatSub i k x|)| < 2⁻¹ ^ k / ((P.m : ℝ) + 1) ∧
        2 * ε n * (∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)) <
          2⁻¹ ^ k / ((P.m : ℝ) + 1)) ∧
      (∀ i ∈ goodIdx, ∑ y ∈ FSub i k, (2 * KSub i * (ε n) ^ 2 +
        MSub i k * (2 * (ε n) ^ 2 + 4 * ε n) + ∫ t in outerWin (ε n) y, |gHatSub i k t|) <
          2⁻¹ ^ k) := by
    have h1 : ∀ᶠ n in atTop, ε n < 1 := (tendsto_order.mp hε_lim).2 1 zero_lt_one
    have h2 : ∀ᶠ n in atTop, ε n ^ 2 + 2 * ε n < rRad k :=
      (tendsto_order.mp ht_rad).2 _ (hrRad_pos k)
    have h3 : ∀ᶠ n in atTop, IsJumpSeparated (J_all k) a b (ε n) :=
      (eventually_isJumpSeparated (J_all k) (hJ_all_ioo k)).filter_mono hε_gt
    have h4 : ∀ᶠ n in atTop, ∀ i ∈ goodIdx, ∀ y ∈ FSub i k,
        P.pts i.castSucc < y - ε n ^ 2 - 2 * ε n ∧ y + ε n ^ 2 + 2 * ε n < P.pts i.succ := by
      rw [eventually_all_finset]; intro i hi
      rw [eventually_all_finset]; intro y hy
      have hyP := (hSubProps i hi).2.2.2.1 k y hy
      have hmin : 0 < min (y - P.pts i.castSucc) (P.pts i.succ - y) :=
        lt_min (sub_pos.mpr hyP.1) (sub_pos.mpr hyP.2)
      filter_upwards [(tendsto_order.mp ht_rad).2 _ hmin] with n hn
      have hlt := lt_min_iff.mp hn
      exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    have h5 : ∀ᶠ n in atTop, ∀ i ∈ goodIdx,
        2 * (ε n + 1) * c₀ * MSub i k * (ε n ^ 2 + 2 * ε n) * ((FSub i k).card : ℝ) <
          2⁻¹ ^ k / ((P.m : ℝ) + 1) ∧
        c₀ * |(∫ x in P.subinterval i,
            nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) -
            (∫ x in P.subinterval i, |gHatSub i k x|)| < 2⁻¹ ^ k / ((P.m : ℝ) + 1) ∧
        2 * ε n * (∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)) <
          2⁻¹ ^ k / ((P.m : ℝ) + 1) := by
      rw [eventually_all_finset]; intro i hi
      have hpos_r : (0 : ℝ) < 2⁻¹ ^ k / ((P.m : ℝ) + 1) := by positivity
      have ha : Tendsto (fun n ↦ 2 * (ε n + 1) * c₀ * MSub i k * (ε n ^ 2 + 2 * ε n) *
          ((FSub i k).card : ℝ)) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun n ↦ 2 * (ε n + 1) * c₀ * MSub i k * (ε n ^ 2 + 2 * ε n) *
            ((FSub i k).card : ℝ)) atTop
            (𝓝 (2 * (0 + 1) * c₀ * MSub i k * 0 * ((FSub i k).card : ℝ))) :=
          (((((tendsto_const_nhds.mul (hε_lim.add tendsto_const_nhds)).mul
            tendsto_const_nhds).mul tendsto_const_nhds).mul ht_rad).mul tendsto_const_nhds)
        simpa using ht0
      have hb : Tendsto (fun n ↦ c₀ * |(∫ x in P.subinterval i,
            nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) -
            (∫ x in P.subinterval i, |gHatSub i k x|)|) atTop (𝓝 0) := by
        have hnav := (tendsto_integral_nonlocalAvg (P.subinterval_props i).1
          ((hSubProps i hi).2.2.2.2.2.2.2.1 k)).comp hε_gt
        rw [P.subinterval_def i]
        have hsub := (hnav.sub_const (∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ),
          |gHatSub i k x|)).abs.const_mul c₀
        simpa [sub_self, abs_zero, mul_zero] using hsub
      have hc : Tendsto (fun n ↦ 2 * ε n * (∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)))
          atTop (𝓝 0) := by
        simpa using
          ((hε_lim.const_mul 2).mul_const (∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)))
      exact ((tendsto_order.mp ha).2 _ hpos_r).and
        (((tendsto_order.mp hb).2 _ hpos_r).and ((tendsto_order.mp hc).2 _ hpos_r))
    have h6 : ∀ᶠ n in atTop, ∀ i ∈ goodIdx, ∑ y ∈ FSub i k, (2 * KSub i * (ε n) ^ 2 +
        MSub i k * (2 * (ε n) ^ 2 + 4 * ε n) + ∫ t in outerWin (ε n) y, |gHatSub i k t|) <
          2⁻¹ ^ k := by
      rw [eventually_all_finset]; intro i hi
      have hsum_t : Tendsto (fun n ↦ ∑ y ∈ FSub i k, (2 * KSub i * (ε n) ^ 2 +
          MSub i k * (2 * (ε n) ^ 2 + 4 * ε n) + ∫ t in outerWin (ε n) y, |gHatSub i k t|))
          atTop (𝓝 (∑ _ ∈ FSub i k, (0 : ℝ))) := by
        refine tendsto_finset_sum_real (FSub i k) fun y hy ↦ ?_
        have h1 : Tendsto (fun n ↦ 2 * KSub i * (ε n) ^ 2) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (hε_lim.pow 2)
        have h2 : Tendsto (fun n ↦ MSub i k * (2 * (ε n) ^ 2 + 4 * ε n)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            ((tendsto_const_nhds.mul (hε_lim.pow 2)).add (tendsto_const_nhds.mul hε_lim))
        have h3 := tendsto_setIntegral_outerWin_zero
          ((hSubProps i hi).2.2.2.2.2.2.2.1 k) hε_lim ((hSubProps i hi).2.2.2.1 k y hy)
        simpa using (h1.add h2).add h3
      rw [Finset.sum_const_zero] at hsum_t
      exact (tendsto_order.mp hsum_t).2 _ (by positivity)
    exact eventually_atTop.mp ((h1.and h2).and (h3.and (h4.and (h5.and h6)))) |>.imp
      fun N0 hN0 n hn ↦ ⟨(hN0 n hn).1.1, (hN0 n hn).1.2, (hN0 n hn).2.1, (hN0 n hn).2.2.1,
        (hN0 n hn).2.2.2.1, (hN0 n hn).2.2.2.2⟩
  choose N₀ hN₀ using hex_N0
  let N : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hN_sm : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k, N₀ k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let kOf : ℕ → ℕ := fun n ↦ @Nat.findGreatest (fun k ↦ N k ≤ n) (fun k ↦ Nat.decLe (N k) n) n
  have hkOf_spec {n : ℕ} (hn : N 0 ≤ n) : N₀ (kOf n) ≤ n :=
    (hN_ge (kOf n)).trans (@Nat.findGreatest_spec _ (fun k ↦ N k ≤ n)
      (fun k ↦ Nat.decLe (N k) n) n (Nat.zero_le n) hn)
  have hkOf_le {k n : ℕ} (hn : N k ≤ n) : k ≤ kOf n :=
    @Nat.le_findGreatest k (fun k ↦ N k ≤ n) (fun k ↦ Nat.decLe (N k) n) n
      ((hN_sm.id_le k).trans hn) hn
  have hkOf_tend : Tendsto kOf atTop atTop :=
    tendsto_atTop_atTop.mpr fun k₀ ↦ ⟨N k₀, fun _ hn ↦ hkOf_le hn⟩
  let wFun : ℕ → ℝ → ℝ := fun n x ↦
    (Ioo a b \ sbvJumpUnion (J_all (kOf n)) (ε n)).indicator (G' (kOf n)) x +
      ∑ y ∈ J_all (kOf n),
        (innerWin (ε n) y).indicator (fun _ ↦ rampSlope (uTil (kOf n) (ε n)⁻¹) (ε n) y) x
  let uRaw : ℕ → ℝ → ℝ := fun n x ↦ C_val (kOf n) (ε n)⁻¹ i₀ + ∫ t in a..x, wFun n t
  let gFun : ℕ → ℝ → ℝ := fun n x ↦
    (Ioo a b \ sbvJumpUnion (J_all (kOf n)) (ε n)).indicator (G_glob (kOf n)) x +
      ∑ y ∈ J_all (kOf n),
        (innerWin (ε n) y).indicator (fun _ ↦ rampSlope (uTil (kOf n) (ε n)⁻¹) (ε n) y) x
  have huRaw_props (n : ℕ) :
      Integrable (wFun n) volume ∧ AbsolutelyContinuousOnInterval (uRaw n) a b ∧
        IntegrableOn (uRaw n) (Ioo a b) volume ∧ MemW11Ioo a b (uRaw n) ∧
        bvACDeriv a b (uRaw n) =ᵐ[volume.restrict (Ioo a b)] wFun n := by
    have hw_int : Integrable (wFun n) volume :=
      ((integrable_indicator_iff (measurableSet_Ioo.diff
        (Finset.measurableSet_biUnion (J_all (kOf n)) fun _ _ ↦ measurableSet_Ioo))).mpr
          ((hG'_int (kOf n)).mono_set sdiff_subset)).add
        (integrable_sum_finset (J_all (kOf n)) fun y _ ↦
          (integrable_indicator_iff measurableSet_Ioo).mpr
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))
    have hu_ac : AbsolutelyContinuousOnInterval (uRaw n) a b :=
      ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (hw_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    have hcont : ContinuousOn (uRaw n) (Icc a b) := by
      simpa [uIcc_of_le hab.le] using hu_ac.continuousOn
    have hu_int : IntegrableOn (uRaw n) (Ioo a b) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hderiv_ae : deriv (uRaw n) =ᵐ[volume.restrict (Ioo a b)] wFun n := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hw_int.locallyIntegrable]
        with x hx _
      have hd : HasDerivAt (uRaw n) (0 + wFun n x) x := (hasDerivAt_const x _).add (hx a)
      rw [zero_add] at hd; exact hd.deriv
    have hu_w11 : MemW11Ioo a b (uRaw n) :=
      (memW11Ioo_iff_exists_absolutelyContinuous hab).mpr
        ⟨uRaw n, hu_ac, hw_int.integrableOn.congr_fun_ae hderiv_ae.symm, Filter.EventuallyEq.rfl⟩
    have hbv : bvACDeriv a b (uRaw n) =ᵐ[volume.restrict (Ioo a b)] wFun n :=
      (MemW11Ioo.deriv_ae_eq_bvACDeriv hab hu_ac Filter.EventuallyEq.rfl).symm.trans hderiv_ae
    exact ⟨hw_int, hu_ac, hu_int, hu_w11, hbv⟩
  let u₀Seq : ℕ → L1Ioo a b := fun n ↦
    (memLp_one_iff_integrable.mpr (huRaw_props n).2.2.1).toLp (uRaw n)
  let uSeq : ℕ → L0ERealIoo a b := fun n ↦ L1Ioo.toL0EReal (u₀Seq n)
  let γSeq : ℕ → SignedMeasure (Ioo a b) := fun n ↦ lebesgueDensityMeasure a b (gFun n)
  have huSeq_ae (n : ℕ) : (uSeq n : ℝ → EReal) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (uRaw n x : EReal) :=
    (L1Ioo.coeFn_toL0EReal (u₀Seq n)).trans
      (((memLp_one_iff_integrable.mpr (huRaw_props n).2.2.1).coeFn_toLp).mono
        fun x hx ↦ congrArg Real.toEReal hx)
  have hu_ae : TendstoAEL0 a b uSeq u := by
    let E_bc : ℕ → Set ℝ := fun k ↦ ⋃ y ∈ J_all k, Ioo (y - rRad k) (y + rRad k)
    have hbc_sum : ∑' k : ℕ, (volume.restrict (Ioo a b)) (E_bc k) ≠ ∞ := by
      have hterm (k : ℕ) : (volume.restrict (Ioo a b)) (E_bc k) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        calc (volume.restrict (Ioo a b)) (E_bc k)
            ≤ volume (E_bc k) := Measure.restrict_le_self _
          _ ≤ ∑ y ∈ J_all k, volume (Ioo (y - rRad k) (y + rRad k)) :=
              measure_biUnion_finset_le _ _
          _ = ((J_all k).card : ℝ≥0∞) * ENNReal.ofReal (2 * rRad k) := by
              have h1 (y : ℝ) : volume (Ioo (y - rRad k) (y + rRad k)) =
                  ENNReal.ofReal (2 * rRad k) := by
                rw [Real.volume_Ioo]; congr 1; ring
              simp_rw [h1, Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (((J_all k).card : ℝ) * (2 * rRad k)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (2⁻¹ ^ (k + 1)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [rRad]
              have hc_nn : (0 : ℝ) ≤ (J_all k).card := Nat.cast_nonneg _
              have hc1 : ((J_all k).card : ℝ) / (((J_all k).card : ℝ) + 1) ≤ 1 :=
                (div_le_one (by positivity)).mpr (by linarith)
              calc ((J_all k).card : ℝ) * (2 * (2⁻¹ ^ (k + 2) / (((J_all k).card : ℝ) + 1)))
                  = (2 * 2⁻¹ ^ (k + 2)) *
                      (((J_all k).card : ℝ) / (((J_all k).card : ℝ) + 1)) := by ring
                _ ≤ (2 * 2⁻¹ ^ (k + 2)) * 1 := mul_le_mul_of_nonneg_left hc1 (by positivity)
                _ = 2⁻¹ ^ (k + 1) := by rw [pow_succ']; ring
          _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
                ENNReal.ofReal_ofNat]
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hterm) ?_)
      simp_rw [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.mpr (by norm_num))
    have hbc_ae := MeasureTheory.ae_eventually_notMem hbc_sum
    have hall_uSeq : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ n,
        (uSeq n : ℝ → EReal) x = (uRaw n x : EReal) := ae_all_iff.mpr huSeq_ae
    have hnot_int : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∉ P.interiorPts := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null (fun x hx ↦ by simpa using hx.1) P.volume_interiorPts
    have hall_rep : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ i : Fin P.m,
        x ∈ P.subinterval i → (u : ℝ → EReal) x = (wR x : EReal) + rep.α i := by
      rw [ae_all_iff]; intro i
      have hi1 := (ae_restrict_iff' measurableSet_Ioo).mp (rep.ae_eq i)
      have hi2 := (ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (P.subinterval_props i).2 hwR_ae)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hi1, hi2] with x hx1 hx2 _ hxi
      rw [hx1 hxi, hx2 hxi]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbc_ae, hall_uSeq, hnot_int, hall_rep]
      with x hx_ioo hbc_x huSeq_x hnot_x hrep_x
    have hx_un : x ∈ ⋃ i : Fin P.m, P.subinterval i :=
      P.sdiff_interiorPts_eq_iUnion ▸ ⟨hx_ioo, hnot_x⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_un
    rw [hrep_x i hxi]
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp hbc_x
    have hev_eq : ∀ᶠ n in atTop, uRaw n x = uTil (kOf n) (ε n)⁻¹ x := by
      filter_upwards [eventually_ge_atTop (N (max K0 0))] with n hn
      have hn0 : N 0 ≤ n := (hN_sm.monotone (Nat.zero_le _)).trans hn
      have hk_ge : K0 ≤ kOf n := (le_max_left K0 0).trans (hkOf_le hn)
      have hx_not_E : x ∉ E_bc (kOf n) := hK0 (kOf n) hk_ge
      have hprop := hN₀ (kOf n) n (hkOf_spec hn0)
      have hx_not_U : x ∉ sbvJumpUnion (J_all (kOf n)) (ε n) := fun hm ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hm
        exact hx_not_E (mem_biUnion hy ⟨by linarith [hxy.1, hprop.2.1],
          by linarith [hxy.2, hprop.2.1]⟩)
      exact (smear_w11_and_outside_eq hab (hG'_int (kOf n)) (J_all (kOf n))
        (jumpFn (kOf n) (ε n)⁻¹) hprop.2.2.1).2.2.2.2 x ⟨hx_ioo, hx_not_U⟩
    have hcongr_E : (fun n ↦ (uSeq n : ℝ → EReal) x) =ᶠ[atTop]
        fun n ↦ (uTil (kOf n) (ε n)⁻¹ x : EReal) :=
      hev_eq.mono fun n hn ↦ by dsimp only; rw [huSeq_x n, hn]
    refine Filter.Tendsto.congr' hcongr_E.symm ?_
    rcases rep.α_mem i with hα | hα | hα
    · have hcongr2 : (fun n ↦ (uTil (kOf n) (ε n)⁻¹ x : EReal)) =
          fun n ↦ ((-(ε n)⁻¹ : ℝ) : EReal) := by
        ext n; rw [huTil_eq (kOf n) (ε n)⁻¹ i hxi, ite_eq_right (by rw [hα]; simp),
          ite_eq_right (by rw [hα]; simp)]
      rw [hcongr2, hα, EReal.add_bot]
      exact EReal.tendsto_coe_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr hε_inv)
    · have hi : i ∈ goodIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
      have hcongr2 : (fun n ↦ (uTil (kOf n) (ε n)⁻¹ x : EReal)) =
          fun n ↦ ((φSub i (kOf n) x + stepSum (FSub i (kOf n)) (cSub i (kOf n)) x : ℝ) :
            EReal) := by
        ext n; rw [huTil_eq (kOf n) (ε n)⁻¹ i hxi, ite_eq_left hα]
      rw [hcongr2, hα, add_zero]
      refine EReal.tendsto_coe.mpr (Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_)
      filter_upwards [(tendsto_order.mp ((hSubProps i hi).2.2.2.2.2.2.1.comp hkOf_tend)).2 δ
        hδ] with n hn
      rw [Real.dist_eq]
      exact ((hSubProps i hi).2.2.2.2.2.1 (kOf n) x (P.subinterval_def i ▸ hxi)).trans_lt hn
    · have hα' : rep.α i = ⊤ := by simpa using hα
      have hcongr2 : (fun n ↦ (uTil (kOf n) (ε n)⁻¹ x : EReal)) =
          fun n ↦ (((ε n)⁻¹ : ℝ) : EReal) := by
        ext n; rw [huTil_eq (kOf n) (ε n)⁻¹ i hxi, ite_eq_right (by simp [hα']), ite_eq_left hα']
      rw [hcongr2, hα', EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact EReal.tendsto_coe_atTop.comp hε_inv
  have hflat : ∃ P' : IntervalPartition a b, ∀ A : Set ℝ, IsOpen A → IsCompact (closure A) →
      closure A ⊆ finiteLocus a b u \ P'.interiorPts →
      Tendsto (fun n ↦ flatNormOnOpen a b A (γSeq n - γ)) atTop (𝓝 0) := by
    refine ⟨P, fun A _ hA_comp hA_sub ↦ ?_⟩
    have hF_subint : ∀ i : Fin P.m, (P.subinterval i ∩ finiteLocus a b u).Nonempty →
        P.subinterval i ⊆ finiteLocus a b u := fun i ⟨z, hzi, hzF⟩ ↦ by
      by_contra hnot
      have hαne : rep.α i ≠ 0 := fun h0 ↦ hnot ((rep.subinterval_finiteLocus_dichotomy i).1 h0)
      exact Set.disjoint_left.mp ((rep.subinterval_finiteLocus_dichotomy i).2 hαne) hzi hzF
    refine tendsto_flatNormOnOpen_of_subintervals P finiteLocus_subset_Ioo hF_subint ?_
      hA_comp hA_sub
    intro c d hcd hcd_sub
    obtain ⟨i, hcd_P⟩ := P.exists_Icc_subset_subinterval hcd.le
      (fun x hx ↦ ⟨finiteLocus_subset_Ioo (hcd_sub hx).1, (hcd_sub hx).2⟩)
    let m_cd := (c + d) / 2
    have hm_cd : m_cd ∈ P.subinterval i ∩ finiteLocus a b u :=
      ⟨hcd_P ⟨by dsimp [m_cd]; linarith [hcd], by dsimp [m_cd]; linarith [hcd]⟩,
        (hcd_sub ⟨by dsimp [m_cd]; linarith [hcd], by dsimp [m_cd]; linarith [hcd]⟩).1⟩
    have hsub_F := hF_subint i ⟨m_cd, hm_cd⟩
    have hi : i ∈ goodIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hne ↦
      Set.disjoint_left.mp ((rep.subinterval_finiteLocus_dichotomy i).2 hne) hm_cd.1 hm_cd.2⟩
    let a_i := P.pts i.castSucc; let b_i := P.pts i.succ
    have hcd_ioo : Ioo c d ⊆ P.subinterval i := Ioo_subset_Icc_self.trans hcd_P
    have hcd_ab : Ioo c d ⊆ Ioo a b := hcd_ioo.trans (P.subinterval_props i).2
    let δ_cd := min (c - a_i) (b_i - d)
    have hδ_pos : 0 < δ_cd := by
      have hcP := hcd_P ⟨le_rfl, hcd.le⟩; have hdP := hcd_P ⟨hcd.le, le_rfl⟩
      exact lt_min (sub_pos.mpr hcP.1) (sub_pos.mpr hdP.2)
    have hrRad_lim : Tendsto rRad atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hrRad_pos k).le) (fun k ↦ ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2))
      dsimp only [rRad]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (J_all k).card])
    have hev_n : ∀ᶠ n in atTop, N 0 ≤ n ∧ rRad (kOf n) < δ_cd :=
      (eventually_ge_atTop (N 0)).and ((tendsto_order.mp (hrRad_lim.comp hkOf_tend)).2 _ hδ_pos)
    have hbd_ev : ∀ᶠ n in atTop,
        flatNormOnOpen a b (Ioo c d) (γSeq n - γ) ≤
          2⁻¹ ^ (kOf n) + flatNormIoo a_i b_i (γHatSub i (kOf n) - γSub i) := by
      filter_upwards [hev_n] with n ⟨hn0, hr_lt⟩
      let k := kOf n
      have hprop := hN₀ k n (hkOf_spec hn0)
      let g_sub : ℝ → ℝ := fun x ↦
        (Ioo a_i b_i \ sbvJumpUnion (FSub i k) (ε n)).indicator (gHatSub i k) x +
          ∑ y ∈ FSub i k, (innerWin (ε n) y).indicator (fun _ ↦
            rampSlope (fun z ↦ φSub i k z + stepSum (FSub i k) (cSub i k) z) (ε n) y) x
      have hg_sub_int : IntegrableOn g_sub (Ioo a_i b_i) volume :=
        (((integrable_indicator_iff (measurableSet_Ioo.diff
          (Finset.measurableSet_biUnion (FSub i k) fun _ _ ↦ measurableSet_Ioo))).mpr
            (((hSubProps i hi).2.2.2.2.2.2.2.1 k).mono_set sdiff_subset)).add
          (integrable_sum_finset (FSub i k) fun y _ ↦
            (integrableOn_const (by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
                measurableSet_Ioo)).integrableOn
      have hg_ab_int : IntegrableOn (gFun n) (Ioo a b) volume :=
        (((integrable_indicator_iff (measurableSet_Ioo.diff
          (Finset.measurableSet_biUnion (J_all k) fun _ _ ↦ measurableSet_Ioo))).mpr
            ((hG_glob_int k).mono_set sdiff_subset)).add
          (integrable_sum_finset (J_all k) fun y _ ↦
            (integrableOn_const (by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
                measurableSet_Ioo)).integrableOn
      have hagree : gFun n =ᵐ[volume.restrict (Ioo c d)] g_sub := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
        have hxi : x ∈ P.subinterval i := hcd_ioo hx
        have hnot_other : ∀ y ∈ J_all k, y ∉ FSub i k → x ∉ outerWin (ε n) y := by
          intro y hy hy_not hm
          have hy_not_Pi : y ∉ P.subinterval i := fun hyi ↦ by
            rcases Finset.mem_union.mp hy with hy_int | hy_bi
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy_int
              rcases le_or_gt j.1 i.1 with hle | hgt
              · exact (P.strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)).not_gt hyi.1
              · exact (P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)).not_gt hyi.2
            · obtain ⟨j, hj, hyF⟩ := Finset.mem_biUnion.mp hy_bi
              have hne : j ≠ i := fun heq ↦ hy_not (heq ▸ hyF)
              exact Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne)
                (P.subinterval_def j ▸ (hSubProps j hj).2.2.2.1 k y hyF) hyi
          have hrad : ε n ^ 2 + 2 * ε n < δ_cd := hprop.2.1.trans hr_lt
          have h1 : y ≤ a_i ∨ b_i ≤ y := by
            by_contra hnot; push Not at hnot; exact hy_not_Pi ⟨hnot.1, hnot.2⟩
          rcases h1 with hle | hge
          · have hlt_c := hrad.trans_le (min_le_left (c - a_i) (b_i - d))
            linarith [hx.1, hm.2]
          · have hlt_d := hrad.trans_le (min_le_right (c - a_i) (b_i - d))
            linarith [hx.2, hm.1]
        have hU_iff : x ∈ sbvJumpUnion (J_all k) (ε n) ↔ x ∈ sbvJumpUnion (FSub i k) (ε n) := by
          constructor
          · intro hm
            obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hm
            by_cases hyF : y ∈ FSub i k
            · exact mem_biUnion hyF hxy
            · exact (hnot_other y hy hyF hxy).elim
          · intro hm
            obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hm
            exact mem_biUnion (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hy⟩)) hxy
        have hind_eq : (Ioo a b \ sbvJumpUnion (J_all k) (ε n)).indicator (G_glob k) x =
            (Ioo a_i b_i \ sbvJumpUnion (FSub i k) (ε n)).indicator (gHatSub i k) x := by
          by_cases hxU : x ∈ sbvJumpUnion (J_all k) (ε n)
          · have hx1 : x ∉ Ioo a b \ sbvJumpUnion (J_all k) (ε n) := fun hm ↦ hm.2 hxU
            have hx2 : x ∉ Ioo a_i b_i \ sbvJumpUnion (FSub i k) (ε n) :=
              fun hm ↦ hm.2 (hU_iff.mp hxU)
            rw [indicator_of_notMem hx1, indicator_of_notMem hx2]
          · have hx1' : x ∈ Ioo a b \ sbvJumpUnion (J_all k) (ε n) := ⟨hcd_ab hx, hxU⟩
            have hx2' : x ∈ Ioo a_i b_i \ sbvJumpUnion (FSub i k) (ε n) :=
              ⟨P.subinterval_def i ▸ hxi, fun hm ↦ hxU (hU_iff.mpr hm)⟩
            rw [indicator_of_mem hx1', indicator_of_mem hx2']
            dsimp only [G_glob]
            rw [Finset.sum_eq_single i (fun j _ hne ↦ indicator_of_notMem (fun hxj ↦
                Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hxj hxi) _)
              (fun hm ↦ (hm hi).elim), indicator_of_mem hxi]
        have hsum_eq : (∑ y ∈ J_all k, (innerWin (ε n) y).indicator
              (fun _ ↦ rampSlope (uTil k (ε n)⁻¹) (ε n) y) x) =
            ∑ y ∈ FSub i k, (innerWin (ε n) y).indicator (fun _ ↦
              rampSlope (fun z ↦ φSub i k z + stepSum (FSub i k) (cSub i k) z) (ε n) y) x := by
          have hsub_F : FSub i k ⊆ J_all k := Finset.Subset.trans
            (Finset.subset_biUnion_of_mem (fun m ↦ FSub m k) hi) Finset.subset_union_right
          rw [← Finset.sum_subset hsub_F]
          · refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hly_sub : y - ε n ^ 2 - 2 * ε n ∈ P.subinterval i := P.subinterval_def i ▸
              ⟨(hprop.2.2.2.1 i hi y hy).1,
                by linarith [(hprop.2.2.2.1 i hi y hy).2, sq_nonneg (ε n), hε_pos n]⟩
            have hry_sub : y + ε n ^ 2 + 2 * ε n ∈ P.subinterval i := P.subinterval_def i ▸
              ⟨by linarith [(hprop.2.2.2.1 i hi y hy).1, sq_nonneg (ε n), hε_pos n],
                (hprop.2.2.2.1 i hi y hy).2⟩
            have hramp_eq : rampSlope (uTil k (ε n)⁻¹) (ε n) y =
                rampSlope (fun z ↦ φSub i k z + stepSum (FSub i k) (cSub i k) z) (ε n) y := by
              rw [rampSlope_def, rampSlope_def]
              rw [huTil_eq k (ε n)⁻¹ i hry_sub, huTil_eq k (ε n)⁻¹ i hly_sub,
                ite_eq_left (Finset.mem_filter.mp hi).2,
                ite_eq_left (Finset.mem_filter.mp hi).2]
            rw [hramp_eq]
          · intro y hy hy_not
            exact indicator_of_notMem (fun hm ↦ hnot_other y hy hy_not
              ⟨by linarith [hm.1, hε_pos n], by linarith [hm.2, hε_pos n]⟩) _
        dsimp only [gFun, g_sub]; rw [hind_eq, hsum_eq]
      have hres_eq : restrictSignedMeasureIoo a b c d (γSeq n - γ) =
          restrictSignedMeasureIoo a_i b_i c d
            (lebesgueDensityMeasure a_i b_i g_sub - γSub i) := by
        rw [restrictSignedMeasureIoo_sub, restrictSignedMeasureIoo_sub,
          (hsub_props i hi).2.2.2.2.2.1, restrictSignedMeasureIoo_trans hcd_ioo γ,
          show γSeq n = lebesgueDensityMeasure a b (gFun n) from rfl,
          restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ab hg_ab_int,
          lebesgueDensityMeasure_congr_ae hagree,
          restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ioo hg_sub_int]
      have hflat_rec : flatNormIoo a_i b_i (lebesgueDensityMeasure a_i b_i g_sub - γHatSub i k) ≤
          2⁻¹ ^ k := by
        have hsep_i : IsJumpSeparated (FSub i k) a_i b_i (ε n) :=
          ⟨hε_pos n, hprop.2.2.2.1 i hi, fun y₁ hy₁ y₂ hy₂ hne ↦ hprop.2.2.1.2.2 y₁
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hy₁⟩)) y₂
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hy₂⟩)) hne⟩
        have hγ_k := (hSubProps i hi).2.2.2.2.2.2.2.2.2.2.2.1 k ((hSubProps i hi).2.2.2.1 k)
        rw [hγ_k]
        refine (flatNormIoo_ac_step_recovery_le ((hSubProps i hi).1 k)
          ((hSubProps i hi).2.1 k) (FSub i k) ((hSubProps i hi).2.2.2.1 k) (cSub i k)
          ((hSubProps i hi).2.2.2.2.1 k) ((hSubProps i hi).2.2.2.2.2.2.2.1 k) hsep_i).trans ?_
        exact (hprop.2.2.2.2.2 i hi).le
      calc flatNormOnOpen a b (Ioo c d) (γSeq n - γ)
          = flatNormIoo c d (restrictSignedMeasureIoo a b c d (γSeq n - γ)) :=
            flatNormOnOpen_Ioo_sub_eq hcd_ab _
        _ = flatNormIoo c d (restrictSignedMeasureIoo a_i b_i c d
              (lebesgueDensityMeasure a_i b_i g_sub - γSub i)) := by rw [hres_eq]
        _ ≤ flatNormIoo a_i b_i (lebesgueDensityMeasure a_i b_i g_sub - γSub i) :=
            flatNormIoo_restrict_le hcd_ioo _
        _ ≤ flatNormIoo a_i b_i (lebesgueDensityMeasure a_i b_i g_sub - γHatSub i k) +
              flatNormIoo a_i b_i (γHatSub i k - γSub i) := by
            rw [show lebesgueDensityMeasure a_i b_i g_sub - γSub i =
                (lebesgueDensityMeasure a_i b_i g_sub - γHatSub i k) +
                  (γHatSub i k - γSub i) by abel]
            exact flatNormIoo_add_le _ _
        _ ≤ 2⁻¹ ^ (kOf n) + flatNormIoo a_i b_i (γHatSub i (kOf n) - γSub i) :=
            add_le_add_left hflat_rec _
    have hpow_lim : Tendsto (fun n ↦ (2⁻¹ : ℝ) ^ kOf n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hkOf_tend
    have hgam_lim := ((hSubProps i hi).2.2.2.2.2.2.2.2.2.2.2.2).comp hkOf_tend
    refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ (flatNormOnOpen_nonneg_and_le_radonNorm _ _).1)
      hbd_ev (by simpa using hpow_lim.add hgam_lim)
  have henergy : limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop ≤
      limitEnergyKInfty a b c₀ u γ := by
    let E_tot : ℝ := 2 * c₀ * ((P.m : ℝ) - 1) + ∑ i ∈ goodIdx,
      ((∫ x in P.subinterval i,
          (bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) ^ 2) +
        c₀ * (∫ x in P.subinterval i, |g x|) +
        2 * (∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
          cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)) +
        c₀ * (bvCantorPart (P.pts i.castSucc) (P.pts i.succ) (wSub i)).radonNorm)
    let B_tot : ℕ → ℝ := fun n ↦
      (2 * c₀ * ((P.m : ℝ) - 1) + ∑ i ∈ goodIdx, B_en i (kOf n)) +
        3 * (2⁻¹ ^ (kOf n)) + 2 * (ε n) * c₀ * ((P.m : ℝ) - 1)
    have hB_lim : Tendsto B_tot atTop (𝓝 E_tot) := by
      have h1 : Tendsto (fun n ↦ ∑ i ∈ goodIdx, B_en i (kOf n)) atTop
          (𝓝 (∑ i ∈ goodIdx,
            ((∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ),
                (bvACDeriv (P.pts i.castSucc) (P.pts i.succ) (wSub i) x - g x) ^ 2) +
              c₀ * (∫ x in Ioo (P.pts i.castSucc) (P.pts i.succ), |g x|) +
              2 * (∑' x : approxJumpSet (P.pts i.castSucc) (P.pts i.succ) (wSub i),
                cohesiveF c₀ (|approxJump (wSub i) x.1| / 2)) +
              c₀ * (bvCantorPart (P.pts i.castSucc) (P.pts i.succ) (wSub i)).radonNorm))) :=
        tendsto_finset_sum_real goodIdx fun i hi ↦
          ((hSubProps i hi).2.2.2.2.2.2.2.2.2.1).comp hkOf_tend
      have h2 : Tendsto (fun n ↦ 3 * (2⁻¹ : ℝ) ^ kOf n) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
          (by norm_num)).comp hkOf_tend).const_mul 3
      have h3 : Tendsto (fun n ↦ 2 * ε n * c₀ * ((P.m : ℝ) - 1)) atTop (𝓝 0) := by
        simpa using (((hε_lim.const_mul 2).mul_const c₀).mul_const ((P.m : ℝ) - 1))
      simpa [B_tot, E_tot, IntervalPartition.subinterval_def] using
        ((tendsto_const_nhds.add h1).add h2).add h3
    have hev_en : ∀ᶠ n in atTop,
        approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n) ≤ (B_tot n : EReal) := by
      filter_upwards [eventually_ge_atTop (N 0)] with n hn0
      let k := kOf n
      have hprop := hN₀ k n (hkOf_spec hn0)
      have hcont_u : ContinuousOn (uRaw n) (Icc a b) := by
        simpa [uIcc_of_le hab.le] using (huRaw_props n).2.1.continuousOn
      obtain ⟨K_n, hK_n⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_u
      have hu₀_ae : (u₀Seq n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] uRaw n :=
        (memLp_one_iff_integrable.mpr (huRaw_props n).2.2.1).coeFn_toLp
      have hK_bd : MemLinftyLe a b K_n (u₀Seq n) :=
        (memLinftyLe_iff _).mpr <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hu₀_ae] with x hx hxeq
          rw [hxeq]; exact hK_n x (Ioo_subset_Icc_self hx)
      have hu₀_w11 : MemW11Ioo a b (u₀Seq n) := (huRaw_props n).2.2.2.1.congr_ae hu₀_ae.symm
      have hg_n_int : IntegrableOn (gFun n) (Ioo a b) volume :=
        (((integrable_indicator_iff (measurableSet_Ioo.diff
          (Finset.measurableSet_biUnion (J_all k) fun _ _ ↦ measurableSet_Ioo))).mpr
            ((hG_glob_int k).mono_set sdiff_subset)).add
          (integrable_sum_finset (J_all k) fun y _ ↦
            (integrableOn_const (by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
                measurableSet_Ioo)).integrableOn
      let S_n := Ioo a b \ sbvJumpUnion (J_all k) (ε n)
      have hS_n_meas : MeasurableSet S_n := measurableSet_Ioo.diff
        (Finset.measurableSet_biUnion (J_all k) fun _ _ ↦ measurableSet_Ioo)
      have hdiff_ae : (fun x ↦ bvACDeriv a b (u₀Seq n) x - gFun n x)
          =ᵐ[volume.restrict (Ioo a b)] S_n.indicator (fun x ↦ G' k x - G_glob k x) := by
        have hbv_eq : bvACDeriv a b (u₀Seq n) =ᵐ[volume.restrict (Ioo a b)] wFun n := by
          rw [bvACDeriv_congr_ae hu₀_ae]; exact (huRaw_props n).2.2.2.2
        filter_upwards [hbv_eq] with x hx
        rw [hx]; dsimp only [wFun, gFun, S_n]; rw [add_sub_add_right_eq_sub]
        by_cases hxS : x ∈ Ioo a b \ sbvJumpUnion (J_all k) (ε n)
        · rw [indicator_of_mem hxS, indicator_of_mem hxS, indicator_of_mem hxS]
        · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, indicator_of_notMem hxS, sub_zero]
      have hG_diff_l2 : MemLp (fun x ↦ G' k x - G_glob k x) 2 (volume.restrict (Ioo a b)) := by
        have hind_sum : ∀ x, G' k x - G_glob k x = ∑ i ∈ goodIdx,
            (P.subinterval i).indicator (fun z ↦ deriv (φSub i k) z - gHatSub i k z) x := by
          intro x; dsimp only [G', G_glob]; rw [gluedG'_def, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [indicator_apply]; split_ifs <;> ring
        rw [funext hind_sum]
        have hrec : ∀ s : Finset (Fin P.m), s ⊆ goodIdx →
            MemLp (fun x ↦ ∑ i ∈ s, (P.subinterval i).indicator
              (fun z ↦ deriv (φSub i k) z - gHatSub i k z) x) 2 (volume.restrict (Ioo a b)) :=
          Finset.induction (fun _ ↦ by simp) fun i s hi ih hsub ↦ by
            have hi_g : i ∈ goodIdx := hsub (Finset.mem_insert_self i s)
            have hi_l2 : MemLp ((P.subinterval i).indicator
                (fun z ↦ deriv (φSub i k) z - gHatSub i k z)) 2 (volume.restrict (Ioo a b)) :=
              ((memLp_indicator_iff_restrict
                (P.subinterval_def i ▸ measurableSet_Ioo.nullMeasurableSet)).mpr
                ((hSubProps i hi_g).2.2.2.2.2.2.2.2.1 k)).mono_measure
                Measure.restrict_le_self
            have heq : (fun x ↦ ∑ j ∈ insert i s, (P.subinterval j).indicator
                (fun z ↦ deriv (φSub j k) z - gHatSub j k z) x) =
                (P.subinterval i).indicator (fun z ↦ deriv (φSub i k) z - gHatSub i k z) +
                fun x ↦ ∑ j ∈ s, (P.subinterval j).indicator
                  (fun z ↦ deriv (φSub j k) z - gHatSub j k z) x :=
              funext fun x ↦ Finset.sum_insert hi
            rw [heq]
            exact hi_l2.add (ih fun j hj ↦ hsub (Finset.mem_insert_of_mem hj))
        exact hrec goodIdx Subset.rfl
      have hl2_ind : MemLp (S_n.indicator (fun x ↦ G' k x - G_glob k x)) 2
          (volume.restrict (Ioo a b)) :=
        hG_diff_l2.indicator hS_n_meas.nullMeasurableSet
      have hdiff_l2 : MemLp (fun x ↦ bvACDeriv a b (u₀Seq n) x - gFun n x) 2
          (volume.restrict (Ioo a b)) := hl2_ind.ae_eq hdiff_ae.symm
      rw [approxEnergyKInfty_toL0EReal_eq_of_memLinftyLe hK_bd,
        approxEnergy_eq_of_admissible hc₀ (hε_pos n) hu₀_w11 hK_bd hg_n_int hdiff_l2,
        EReal.coe_le_coe_iff]
      have hsq_le : ∫ x in Ioo a b, (bvACDeriv a b (u₀Seq n) x - gFun n x) ^ 2 ≤
          ∑ i ∈ goodIdx, ∫ x in P.subinterval i, (deriv (φSub i k) x - gHatSub i k x) ^ 2 := by
        have h1 : ∫ x in Ioo a b, (bvACDeriv a b (u₀Seq n) x - gFun n x) ^ 2 ≤
            ∫ x in Ioo a b, (G' k x - G_glob k x) ^ 2 := by
          rw [integral_congr_ae (hdiff_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)]
          refine setIntegral_mono_on hl2_ind.integrable_sq hG_diff_l2.integrable_sq
            measurableSet_Ioo fun x _ ↦ ?_
          by_cases hxS : x ∈ S_n
          · rw [indicator_of_mem hxS]
          · rw [indicator_of_notMem hxS, zero_pow two_ne_zero]; exact sq_nonneg _
        let U_good : Set ℝ := ⋃ i ∈ goodIdx, P.subinterval i
        have hU_sub : U_good ⊆ Ioo a b := iUnion₂_subset fun i _ ↦ (P.subinterval_props i).2
        have hU_meas : MeasurableSet U_good := Finset.measurableSet_biUnion goodIdx
          fun _ _ ↦ measurableSet_Ioo
        have hcongr_out : ∫ x in Ioo a b, (G' k x - G_glob k x) ^ 2 =
            ∫ x in U_good, (G' k x - G_glob k x) ^ 2 := by
          rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hU_meas]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          by_cases hxU : x ∈ U_good
          · rw [indicator_of_mem (hU_sub hxU), indicator_of_mem hxU]
          · rw [indicator_of_notMem hxU]
            by_cases hx_ab : x ∈ Ioo a b
            · rw [indicator_of_mem hx_ab]
              have h0G : G' k x = 0 := Finset.sum_eq_zero fun i hi ↦
                indicator_of_notMem (fun hm ↦ hxU (mem_biUnion hi hm)) _
              have h0g : G_glob k x = 0 := Finset.sum_eq_zero fun i hi ↦
                indicator_of_notMem (fun hm ↦ hxU (mem_biUnion hi hm)) _
              rw [h0G, h0g, sub_self, zero_pow two_ne_zero]
            · rw [indicator_of_notMem hx_ab]
        have hU_split : ∫ x in U_good, (G' k x - G_glob k x) ^ 2 =
            ∑ i ∈ goodIdx, ∫ x in P.subinterval i, (G' k x - G_glob k x) ^ 2 :=
          integral_biUnion_finset goodIdx (fun _ _ ↦ measurableSet_Ioo)
            (fun _ _ _ _ hne ↦ P.pairwise_disjoint_subinterval hne)
            (fun i _ ↦ IntegrableOn.mono_set hG_diff_l2.integrable_sq (P.subinterval_props i).2)
        have hsub_eq : ∑ i ∈ goodIdx, ∫ x in P.subinterval i, (G' k x - G_glob k x) ^ 2 =
            ∑ i ∈ goodIdx, ∫ x in P.subinterval i, (deriv (φSub i k) x - gHatSub i k x) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦
            setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          have hG1 : G' k x = deriv (φSub i k) x := by
            dsimp only [G']; rw [gluedG'_def]
            rw [Finset.sum_eq_single i (fun j _ hne ↦ indicator_of_notMem (fun hm ↦
                Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hm hx) _)
              (fun hm ↦ (hm hi).elim), indicator_of_mem hx]
          have hG2 : G_glob k x = gHatSub i k x := by
            dsimp only [G_glob]
            rw [Finset.sum_eq_single i (fun j _ hne ↦ indicator_of_notMem (fun hm ↦
                Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hm hx) _)
              (fun hm ↦ (hm hi).elim), indicator_of_mem hx]
          rw [hG1, hG2]
        exact h1.trans (hcongr_out.trans (hU_split.trans hsub_eq)).le
      have hnonloc := global_nonlocal_cohesive_le hab hc₀ P goodIdx (fun i ↦ FSub i k)
        (fun i ↦ gHatSub i k)
        (fun i hi ↦ P.subinterval_def i ▸ (hSubProps i hi).2.2.2.2.2.2.2.1 k)
        (uTil k (ε n)⁻¹) (fun i ↦ φSub i k) (fun i ↦ cSub i k) (fun i ↦ MSub i k)
        (J_all k) hprop.2.2.1 rfl hprop.2.2.2.1 (fun i hi ↦ (hSubProps i hi).1 k)
        (fun i hi ↦ (hSubProps i hi).2.1 k)
        (fun i hi x hx ↦ (huTil_eq k (ε n)⁻¹ i hx).trans
          (ite_eq_left (Finset.mem_filter.mp hi).2))
      dsimp only at hnonloc
      have herr_sum : (∑ i ∈ goodIdx, c₀ * ∫ x in P.subinterval i,
            nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) +
          (∑ i ∈ goodIdx, ∑ y ∈ FSub i k, 2 * (ε n + 1) *
            (cohesiveF c₀ (|cSub i k y| / 2) + c₀ * MSub i k * (ε n ^ 2 + 2 * ε n))) ≤
          (∑ i ∈ goodIdx, ((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
            2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2))) + 3 * (2⁻¹ ^ k) := by
        have hstep_i (i : Fin P.m) (hi : i ∈ goodIdx) :
            (c₀ * ∫ x in P.subinterval i,
              nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) +
            (∑ y ∈ FSub i k, 2 * (ε n + 1) *
              (cohesiveF c₀ (|cSub i k y| / 2) + c₀ * MSub i k * (ε n ^ 2 + 2 * ε n))) ≤
            ((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
              2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)) +
              3 * (2⁻¹ ^ k / ((P.m : ℝ) + 1)) := by
          have hp := hprop.2.2.2.2.1 i hi
          have hnav_le : c₀ * ∫ x in P.subinterval i,
              nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x ≤
              c₀ * (∫ x in P.subinterval i, |gHatSub i k x|) +
                2⁻¹ ^ k / ((P.m : ℝ) + 1) := by
            have h1 := le_abs_self ((∫ x in P.subinterval i,
              nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) -
              ∫ x in P.subinterval i, |gHatSub i k x|)
            have h2 := mul_le_mul_of_nonneg_left h1 hc₀
            linarith [hp.2.1]
          have hsum_y : ∑ y ∈ FSub i k, 2 * (ε n + 1) *
              (cohesiveF c₀ (|cSub i k y| / 2) + c₀ * MSub i k * (ε n ^ 2 + 2 * ε n)) =
              2 * (∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)) +
              2 * ε n * (∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)) +
              2 * (ε n + 1) * c₀ * MSub i k * (ε n ^ 2 + 2 * ε n) * ((FSub i k).card : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
          linarith [hp.1, hp.2.2]
        calc (∑ i ∈ goodIdx, c₀ * ∫ x in P.subinterval i,
                nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) +
              (∑ i ∈ goodIdx, ∑ y ∈ FSub i k, 2 * (ε n + 1) *
                (cohesiveF c₀ (|cSub i k y| / 2) + c₀ * MSub i k * (ε n ^ 2 + 2 * ε n)))
            = ∑ i ∈ goodIdx, ((c₀ * ∫ x in P.subinterval i,
                nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) (ε n) (gHatSub i k) x) +
                ∑ y ∈ FSub i k, 2 * (ε n + 1) *
                  (cohesiveF c₀ (|cSub i k y| / 2) + c₀ * MSub i k * (ε n ^ 2 + 2 * ε n))) := by
              rw [← Finset.sum_add_distrib]
          _ ≤ ∑ i ∈ goodIdx, (((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
                2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2)) +
                3 * (2⁻¹ ^ k / ((P.m : ℝ) + 1))) := Finset.sum_le_sum hstep_i
          _ = (∑ i ∈ goodIdx, ((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
                2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2))) +
                (goodIdx.card : ℝ) * (3 * (2⁻¹ ^ k / ((P.m : ℝ) + 1))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (∑ i ∈ goodIdx, ((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
                2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2))) + 3 * (2⁻¹ ^ k) := by
              refine add_le_add_right ?_ _
              have hcard_le : (goodIdx.card : ℝ) / ((P.m : ℝ) + 1) ≤ 1 := by
                have h1 : (goodIdx.card : ℝ) ≤ P.m := by
                  exact_mod_cast (Finset.card_le_univ goodIdx).trans_eq (Fintype.card_fin P.m)
                exact (div_le_one (by positivity)).mpr (by linarith)
              calc (goodIdx.card : ℝ) * (3 * (2⁻¹ ^ k / ((P.m : ℝ) + 1)))
                  = 3 * (2⁻¹ ^ k) * ((goodIdx.card : ℝ) / ((P.m : ℝ) + 1)) := by ring
                _ ≤ 3 * (2⁻¹ ^ k) * 1 := mul_le_mul_of_nonneg_left hcard_le (by positivity)
                _ = 3 * (2⁻¹ ^ k) := mul_one _
      have hBen_sum : ∑ i ∈ goodIdx, ((∫ x in P.subinterval i,
            (deriv (φSub i k) x - gHatSub i k x) ^ 2) +
            ((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
              2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2))) ≤
          ∑ i ∈ goodIdx, B_en i k :=
        Finset.sum_le_sum fun i hi ↦
          P.subinterval_def i ▸ ((hSubProps i hi).2.2.2.2.2.2.2.2.2.2.1 k).trans_eq' (by ring)
      have hsum_combine : (∑ i ∈ goodIdx, ∫ x in P.subinterval i,
            (deriv (φSub i k) x - gHatSub i k x) ^ 2) +
          (∑ i ∈ goodIdx, ((c₀ * ∫ x in P.subinterval i, |gHatSub i k x|) +
            2 * ∑ y ∈ FSub i k, cohesiveF c₀ (|cSub i k y| / 2))) ≤
          ∑ i ∈ goodIdx, B_en i k := by
        rwa [← Finset.sum_add_distrib]
      dsimp only [B_tot, gFun]
      have h2m : 2 * (ε n + 1) * c₀ * ((P.m : ℝ) - 1) =
          2 * c₀ * ((P.m : ℝ) - 1) + 2 * ε n * c₀ * ((P.m : ℝ) - 1) := by ring
      rw [h2m] at hnonloc
      linarith [hsq_le, hnonloc, herr_sum, hsum_combine]
    have hB_ereal : Tendsto (fun n ↦ (B_tot n : EReal)) atTop (𝓝 (E_tot : EReal)) :=
      (continuous_coe_real_ereal.tendsto E_tot).comp hB_lim
    rw [hE_lim_eq, ← hB_ereal.limsup_eq]
    exact limsup_le_limsup hev_en
  exact ⟨uSeq, γSeq, ⟨hu_ae, hflat⟩, henergy⟩

/-! ### 3. Corollary 6.5 and sequential `Γ`-limsup inequalities (`K = ∞`) -/

/-- Unconditional existence of a `TendstoL0FlatLoc` recovery sequence for `limitEnergyKInfty`
along any positive sequence `ε_n → 0` (`arXiv:2106.06470v2`, Corollary 6.5). -/
theorem exists_recovery_seq_kInfty {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    ∃ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
      TendstoL0FlatLoc a b uSeq γSeq u γ ∧
      limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop ≤
        limitEnergyKInfty a b c₀ u γ := by
  classical
  by_cases hadm : IsLimitAdmissibleKInfty a b u γ
  · exact exists_recovery_seq_of_isLimitAdmissibleKInfty hab hc₀ hε_pos hε_lim hadm
  · refine ⟨fun _ ↦ u, fun _ ↦ γ, tendstoL0FlatLoc_const hab u γ, ?_⟩
    rw [limitEnergyKInfty_of_not_admissible hadm]
    exact le_top

/-- Unconditional existence of a `TendstoL0FlatLoc` recovery sequence for the finite-set-relaxed
limiting energy `limitEnergyKInftyRelaxed` along any positive sequence `ε_n → 0`. -/
theorem exists_recovery_seq_kInftyRelaxed {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    ∃ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
      TendstoL0FlatLoc a b uSeq γSeq u γ ∧
      limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop ≤
        limitEnergyKInftyRelaxed a b c₀ u γ := by
  classical
  by_cases hadm : IsLimitAdmissibleKInftyRelaxed a b u γ
  · obtain ⟨_, _, _, _, hadm_clean, hen_eq, hconv_lift⟩ :=
      relaxed_to_strict_admissible_clean (c₀ := c₀) hab hadm
    obtain ⟨uSeq, γSeq, hconv, hsup⟩ :=
      exists_recovery_seq_of_isLimitAdmissibleKInfty hab hc₀ hε_pos hε_lim hadm_clean
    exact ⟨uSeq, γSeq, hconv_lift uSeq γSeq hconv, hen_eq ▸ hsup⟩
  · refine ⟨fun _ ↦ u, fun _ ↦ γ, tendstoL0FlatLoc_const hab u γ, ?_⟩
    rw [limitEnergyKInftyRelaxed_of_not_admissible hadm]
    exact le_top

/-- Sequential `Γ`-limsup upper bound `seqGammaLimsupKInfty ≤ limitEnergyKInfty` everywhere on
`L⁰((a, b); EReal) × 𝓜(a, b)` along any positive sequence `ε_n → 0` (Corollary 6.5). -/
theorem seqGammaLimsupKInfty_le_limitEnergyKInfty {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsupKInfty a b c₀ ε u γ ≤ limitEnergyKInfty a b c₀ u γ := by
  obtain ⟨uSeq, γSeq, hconv, hsup⟩ := exists_recovery_seq_kInfty hab hc₀ hε_pos hε_lim u γ
  rw [seqGammaLimsupKInfty_def]
  exact iInf_le_of_le uSeq (iInf_le_of_le γSeq (iInf_le_of_le hconv hsup))

/-- Sequential `Γ`-limsup upper bound `seqGammaLimsupKInfty ≤ limitEnergyKInftyRelaxed`
everywhere on `L⁰((a, b); EReal) × 𝓜(a, b)` along any positive sequence `ε_n → 0`. -/
theorem seqGammaLimsupKInfty_le_limitEnergyKInftyRelaxed {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 ≤ c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsupKInfty a b c₀ ε u γ ≤ limitEnergyKInftyRelaxed a b c₀ u γ := by
  obtain ⟨uSeq, γSeq, hconv, hsup⟩ := exists_recovery_seq_kInftyRelaxed hab hc₀ hε_pos hε_lim u γ
  rw [seqGammaLimsupKInfty_def]
  exact iInf_le_of_le uSeq (iInf_le_of_le γSeq (iInf_le_of_le hconv hsup))

end Papers.arxiv_2106_06470
