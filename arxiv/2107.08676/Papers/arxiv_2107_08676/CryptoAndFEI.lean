module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Influence
   of a Set of Variables on a Boolean Function", arXiv:2107.08676,
   https://arxiv.org/abs/2107.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08676.TotalInfluence

/-!
# Cryptographic Properties and the Fourier Entropy–Influence Conjecture

Influence characterizations of bent functions (`thm-bent-inf`, including the source exponent-sign
erratum and its sharp repair) and propagation characteristics $\mathrm{PC}(k)$, together with
base-$2$ Walsh–Fourier entropy $H(f)$, the generalized FEI ratio $\rho_t(f)$, antitonicity in $t$,
conditional generalized FEI/FMEI bounds from canonical `PaperLib` conjectures, non-converse
fixed-constant separation on `andTwoZMod`, and the min-entropy variants of Remark
`\label{rem-FEI-variant}`.

## Main declarations

- `Papers.arxiv_2107_08676.SatisfiesPC.setInf_eq`,
  `Papers.arxiv_2107_08676.SatisfiesPC.tInf_eq`: exact set-variable and $t$-influence evaluations
  $1 - 2^{-t}$ for functions satisfying $\mathrm{PC}(k)$.
- `Papers.arxiv_2107_08676.isZModBent_iff_forall_nonempty_setInf_eq`,
  `Papers.arxiv_2107_08676.IsZModBent.tInf_eq`,
  `Papers.arxiv_2107_08676.forall_nonempty_setInf_andTwoZMod`: repaired bent-function influence
  characterization via $1 - 2^{-|T|}$ and `andTwoZMod` witness.
- `Papers.arxiv_2107_08676.erratum_bent_setInf_exponent_sign_witness`,
  `Papers.arxiv_2107_08676.not_isZModBent_iff_forall_nonempty_setInf_exponent_sign`: disproof of
  the literal source exponent-sign claim $1 - 2^{|T|}$ on `andTwoZMod` at $T = \{0\}$.
- `Papers.arxiv_2107_08676.zmodFourierEntropy`, `Papers.arxiv_2107_08676.zmodFourierEntropy_def`,
  `Papers.arxiv_2107_08676.zmodFourierEntropy_eq_fourierShannonEntropy`,
  `Papers.arxiv_2107_08676.zmodFourierEntropy_nonneg`,
  `Papers.arxiv_2107_08676.zmodFourierEntropy_le_card`,
  `Papers.arxiv_2107_08676.zmodFourierEntropy_const`,
  `Papers.arxiv_2107_08676.zmodFourierEntropy_add_const`: base-$2$ Walsh–Fourier Shannon entropy
  $H(f)$ and its canonical bridge to `BooleanFunction.fourierShannonEntropy`.
- `Papers.arxiv_2107_08676.zmodRho`, `Papers.arxiv_2107_08676.zmodRho_def`,
  `Papers.arxiv_2107_08676.zmodRho_nonneg`, `Papers.arxiv_2107_08676.zmodRho_const`,
  `Papers.arxiv_2107_08676.zmodRho_zero`, `Papers.arxiv_2107_08676.zmodRho_antitone`,
  `Papers.arxiv_2107_08676.hasFourierEntropyInfluenceBound_boolSignOfZMod_iff_zmodRho_one_le`:
  generalized FEI ratio $\rho_t(f) = (H(f)/|\iota|) / t\text{-}\mathrm{inf}(f)$, antitonicity
  in $t$, and equivalence with `BooleanFunction.HasFourierEntropyInfluenceBound` at $t = 1$.
- `Papers.arxiv_2107_08676.forall_fintype_zmodRho_le_of_fourierEntropyInfluenceConjecture`,
  `Papers.arxiv_2107_08676.forall_zmodRho_le_of_fourierEntropyInfluenceConjecture`: conditional
  generalized FEI bounds derived from canonical `BooleanFunction.FourierEntropyInfluenceConjecture`.
- `zmodRho_one_andTwoZMod`, `zmodRho_two_andTwoZMod`,
  `Papers.arxiv_2107_08676.zmodRho_andTwoZMod_separation`: exact $\rho_1 = 2$, $\rho_2 = 4/3$
  values and fixed-constant non-converse separation at $C = 3/2$ on `andTwoZMod`.
- `Papers.arxiv_2107_08676.zmodFourierMinEntropy`, `Papers.arxiv_2107_08676.zmodLevelMaxWeight`,
  `Papers.arxiv_2107_08676.zmodLevelMinEntropy`, `Papers.arxiv_2107_08676.zmodMinEntropyRho`,
  `Papers.arxiv_2107_08676.zmodLevelMinEntropyRho`,
  `Papers.arxiv_2107_08676.zmodLevelMinEntropy_le_zmodFourierMinEntropy`,
  `Papers.arxiv_2107_08676.zmodFourierMinEntropy_le_zmodFourierEntropy`,
  `Papers.arxiv_2107_08676.zmodLevelMinEntropyRho_le_zmodMinEntropyRho`,
  `Papers.arxiv_2107_08676.zmodMinEntropyRho_le_zmodRho`,
  `Papers.arxiv_2107_08676.zmodMinEntropyRho_antitone`,
  `Papers.arxiv_2107_08676.zmodLevelMinEntropyRho_antitone`,
  `Papers.arxiv_2107_08676.forall_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture`,
  `Papers.arxiv_2107_08676.forall_zmodMinEntropyRho_le_of_fourierEntropyInfluenceConjecture`,
  `forall_zmodLevelMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture`,
  `Papers.arxiv_2107_08676.forall_zmodLevelMinEntropyRho_le_of_fourierEntropyInfluenceConjecture`,
  `Papers.arxiv_2107_08676.zmodLevelMinEntropy_andTwoZMod_lt_zmodFourierMinEntropy`:
  coefficient and level-weight Fourier min-entropy variants, chain of inequalities, antitonicity,
  conditional FMEI/FEI bounds, and strict separation witness on `andTwoZMod`.

## Source correspondence

- `output.tex`:
  - Subsection `\label{subsec-crypto}` (lines 934–961):
    - Theorem `\label{thm-bent-inf}` (repaired):
      `Papers.arxiv_2107_08676.isZModBent_iff_forall_nonempty_setInf_eq`,
      `Papers.arxiv_2107_08676.forall_nonempty_setInf_andTwoZMod`.
    - Lines 959–961 ($\mathrm{PC}(k)$): `Papers.arxiv_2107_08676.SatisfiesPC.setInf_eq`,
      `Papers.arxiv_2107_08676.SatisfiesPC.tInf_eq`.
  - Subsection `\label{subsec-FEI}` (lines 968–986):
    - `\eqref{eqn-H}`: `Papers.arxiv_2107_08676.zmodFourierEntropy`,
      `Papers.arxiv_2107_08676.zmodFourierEntropy_eq_fourierShannonEntropy`.
    - `\eqref{eqn-rho}`: `zmodRho`, `zmodRho_antitone`,
      `Papers.arxiv_2107_08676.hasFourierEntropyInfluenceBound_boolSignOfZMod_iff_zmodRho_one_le`.
    - Lines 977–981:
      `Papers.arxiv_2107_08676.forall_zmodRho_le_of_fourierEntropyInfluenceConjecture`,
      `Papers.arxiv_2107_08676.forall_fintype_zmodRho_le_of_fourierEntropyInfluenceConjecture`,
      `Papers.arxiv_2107_08676.zmodRho_one_andTwoZMod`,
      `Papers.arxiv_2107_08676.zmodRho_two_andTwoZMod`,
      `Papers.arxiv_2107_08676.zmodRho_andTwoZMod_separation`.
    - Remark `\label{rem-FEI-variant}`: `Papers.arxiv_2107_08676.zmodFourierMinEntropy`,
      `Papers.arxiv_2107_08676.zmodLevelMaxWeight`, `Papers.arxiv_2107_08676.zmodLevelMinEntropy`,
      `Papers.arxiv_2107_08676.zmodMinEntropyRho`, `Papers.arxiv_2107_08676.zmodLevelMinEntropyRho`,
      `Papers.arxiv_2107_08676.zmodLevelMinEntropy_le_zmodFourierMinEntropy`,
      `Papers.arxiv_2107_08676.zmodFourierMinEntropy_le_zmodFourierEntropy`,
      `Papers.arxiv_2107_08676.zmodLevelMinEntropyRho_le_zmodMinEntropyRho`,
      `Papers.arxiv_2107_08676.zmodMinEntropyRho_le_zmodRho`,
      `Papers.arxiv_2107_08676.zmodMinEntropyRho_antitone`,
      `Papers.arxiv_2107_08676.zmodLevelMinEntropyRho_antitone`,
      `Papers.arxiv_2107_08676.forall_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture`,
      `Papers.arxiv_2107_08676.forall_zmodMinEntropyRho_le_of_fourierEntropyInfluenceConjecture`.

## Formalization Notes

- `output.tex:936` (and lines 941, 944): Theorem `\label{thm-bent-inf}` states
  $\mathrm{inf}_f(T) = 1 - 2^{\#T}$ instead of $1 - 2^{-\#T}$. For `#T ≥ 1`, `1 - 2^|T| ≤ -1 < 0`,
  contradicting `0 ≤ setInf f T`. Falsified by `erratum_bent_setInf_exponent_sign_witness` on
  `andTwoZMod` at `T = {0}` and repaired in `isZModBent_iff_forall_nonempty_setInf_eq`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private def chiVecEquiv {ι : Type*} [Fintype ι] : Finset ι ≃ (ι → ZMod 2) where
  toFun := chiVec
  invFun := zmodVecSupport
  left_inv := zmodVecSupport_chiVec
  right_inv := chiVec_zmodVecSupport

private lemma two_zpow_neg_natCast (t : ℕ) :
    (2 : ℝ) ^ (-(t : ℤ)) = ((2 : ℝ) ^ t)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma sum_coordLE_chiVec_eq_sum_powerset {ι : Type*} [Fintype ι]
    (T : Finset ι) (g : (ι → ZMod 2) → ℝ) :
    (∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)), g α) =
      ∑ S ∈ T.powerset, g (chiVec S) := by
  refine (Finset.sum_bij (fun S _ ↦ chiVec S) ?_ ?_ ?_ ?_).symm
  · intro S hS
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, chiVec_coordLE_chiVec_iff.mpr (Finset.mem_powerset.mp hS)⟩
  · intro _ _ _ _ h
    exact chiVec_inj h
  · intro α hα
    refine ⟨zmodVecSupport α, Finset.mem_powerset.mpr ?_, chiVec_zmodVecSupport α⟩
    exact coordLE_chiVec_iff_subset.mp (Finset.mem_filter.mp hα).2
  · intro _ _
    rfl

private lemma boolSignOfZMod_const {ι : Type*} (c : ZMod 2) :
    boolSignOfZMod (fun _ : ι → ZMod 2 ↦ c) = fun _ ↦ zmod2Sign c := by
  ext x
  rw [boolSignOfZMod_apply]

/-! ### Bent Functions and Propagation Characteristics -/

section CryptographicProperties

variable {ι : Type*} [Fintype ι]

/-- If $f$ satisfies propagation characteristic $\mathrm{PC}(k)$, then every nonempty subset
$T \subseteq \iota$ with $|T| \le k$ satisfies $\mathrm{inf}_f(T) = 1 - 2^{-|T|}$. -/
theorem SatisfiesPC.setInf_eq {k : ℕ} {f : (ι → ZMod 2) → ZMod 2}
    (hf : SatisfiesPC k f) {T : Finset ι} (hT : T.Nonempty) (hTk : T.card ≤ k) :
    setInf f T = 1 - (2 : ℝ) ^ (-(T.card : ℤ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Finset.card_pos.mpr hT)
  have hsum_pow : ∑ S ∈ T.powerset, zmodAutoCorr f (chiVec S) = 1 := by
    classical
    have hempty_mem : (∅ : Finset ι) ∈ T.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset T)
    rw [← Finset.add_sum_erase T.powerset (fun S ↦ zmodAutoCorr f (chiVec S)) hempty_mem,
      chiVec_empty, zmodAutoCorr_zero]
    have herase0 : ∑ S ∈ T.powerset.erase ∅, zmodAutoCorr f (chiVec S) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hS1 := Finset.mem_erase.mp hS
      have hST : S ⊆ T := Finset.mem_powerset.mp hS1.2
      have hne0 : chiVec S ≠ 0 := by
        intro h0
        apply hS1.1
        rw [← chiVec_empty] at h0
        exact chiVec_inj h0
      have hdist1 : 1 ≤ hammingDist (chiVec S) 0 := hammingDist_pos.mpr hne0
      have hdist2 : hammingDist (chiVec S) 0 ≤ k := by
        rw [hammingDist_zero_eq_hammingNorm, hammingNorm_chiVec]
        exact (Finset.card_le_card hST).trans hTk
      exact (satisfiesPC_iff.mp hf) (chiVec S) hdist1 hdist2
    rw [herase0, add_zero]
  rw [setInf_def, sum_coordLE_chiVec_eq_sum_powerset, hsum_pow, mul_one, hm,
    two_zpow_neg_natCast]

/-- If $f$ satisfies propagation characteristic $\mathrm{PC}(k)$, then for every $1 \le t \le k$
with $t \le |\iota|$, $t\text{-}\mathrm{inf}(f) = 1 - 2^{-t}$. -/
theorem SatisfiesPC.tInf_eq {k : ℕ} {f : (ι → ZMod 2) → ZMod 2}
    (hf : SatisfiesPC k f) {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k)
    (htn : t ≤ Fintype.card ι) :
    tInf f t = 1 - (2 : ℝ) ^ (-(t : ℤ)) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) := by
    exact_mod_cast Nat.choose_pos htn
  have hsum :
      (∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T) =
        (Nat.choose (Fintype.card ι) t : ℝ) * (1 - (2 : ℝ) ^ (-(t : ℤ))) := by
    have hterm : ∀ T ∈ (Finset.univ : Finset ι).powersetCard t,
        setInf f T = 1 - (2 : ℝ) ^ (-(t : ℤ)) := by
      intro T hT
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
      have hTne : T.Nonempty := Finset.card_pos.mp (hTcard.symm ▸ ht1)
      rw [SatisfiesPC.setInf_eq hf hTne (hTcard.symm ▸ htk), hTcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul]
  rw [tInf_def, hsum, mul_div_cancel_left₀ _ hchoose_pos.ne']

/-- Influence characterization of bent Boolean functions:
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ is bent if and only if
$\mathrm{inf}_f(T) = 1 - 2^{-|T|}$ for every nonempty $T \subseteq \iota$. -/
theorem isZModBent_iff_forall_nonempty_setInf_eq (f : (ι → ZMod 2) → ZMod 2) :
    IsZModBent f ↔
      ∀ T : Finset ι, T.Nonempty → setInf f T = 1 - (2 : ℝ) ^ (-(T.card : ℤ)) := by
  constructor
  · intro hbent T hT
    exact SatisfiesPC.setInf_eq (hbent.satisfiesPC (Fintype.card ι)) hT (Finset.card_le_univ T)
  · intro hinf
    classical
    have hcard_ac : ∀ k : ℕ, 1 ≤ k → ∀ T : Finset ι, T.card = k →
        zmodAutoCorr f (chiVec T) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk1 T hTcard
        have hTne : T.Nonempty := Finset.card_pos.mp (hTcard.symm ▸ hk1)
        have hT_eq := hinf T hTne
        rw [setInf_def, two_zpow_neg_natCast] at hT_eq
        have hpow_ne : ((2 : ℝ) ^ T.card)⁻¹ ≠ 0 := by positivity
        have hsum_one :
            (∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
              zmodAutoCorr f α) = 1 := by
          have hmul : ((2 : ℝ) ^ T.card)⁻¹ *
              (∑ α ∈ Finset.univ.filter (fun α : ι → ZMod 2 ↦ coordLE α (chiVec T)),
                zmodAutoCorr f α) = ((2 : ℝ) ^ T.card)⁻¹ * 1 := by
            linarith [hT_eq]
          exact mul_left_cancel₀ hpow_ne hmul
        rw [sum_coordLE_chiVec_eq_sum_powerset] at hsum_one
        have hempty_mem : (∅ : Finset ι) ∈ T.powerset :=
          Finset.mem_powerset.mpr (Finset.empty_subset T)
        have hsplit_empty := Finset.add_sum_erase T.powerset
          (fun S ↦ zmodAutoCorr f (chiVec S)) hempty_mem
        rw [chiVec_empty, zmodAutoCorr_zero, hsum_one] at hsplit_empty
        have herase_zero : ∑ S ∈ T.powerset.erase ∅, zmodAutoCorr f (chiVec S) = 0 := by
          linarith
        have hT_mem : T ∈ T.powerset.erase ∅ :=
          Finset.mem_erase.mpr ⟨hTne.ne_empty, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
        have hsplit_T := Finset.add_sum_erase (T.powerset.erase ∅)
          (fun S ↦ zmodAutoCorr f (chiVec S)) hT_mem
        have hsub_zero :
            ∑ S ∈ (T.powerset.erase ∅).erase T, zmodAutoCorr f (chiVec S) = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          have hS1 := Finset.mem_erase.mp hS
          have hS2 := Finset.mem_erase.mp hS1.2
          have hST : S ⊂ T := (Finset.mem_powerset.mp hS2.2).ssubset_of_ne hS1.1
          have hSlt : S.card < k := hTcard ▸ Finset.card_lt_card hST
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2.1
          exact ih S.card hSlt (Finset.card_pos.mpr hSne) S rfl
        linarith
    rw [isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
    intro u hu
    have hSne : (zmodVecSupport u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hu
      rw [← chiVec_zmodVecSupport u, h0, chiVec_empty]
    have hres := hcard_ac (zmodVecSupport u).card (Finset.card_pos.mpr hSne)
      (zmodVecSupport u) rfl
    rwa [chiVec_zmodVecSupport] at hres

/-- Every bent function has $t$-influence $t\text{-}\mathrm{inf}(f) = 1 - 2^{-t}$ for
$1 \le t \le |\iota|$. -/
theorem IsZModBent.tInf_eq {f : (ι → ZMod 2) → ZMod 2} (hf : IsZModBent f)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card ι) :
    tInf f t = 1 - (2 : ℝ) ^ (-(t : ℤ)) :=
  SatisfiesPC.tInf_eq (hf.satisfiesPC (Fintype.card ι)) ht1 htn htn

end CryptographicProperties

section BentWitnessAndErratum

/-- Bentness witness on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$: every nonempty subset $T$ has
$\mathrm{inf}_{\mathrm{andTwoZMod}}(T) = 1 - 2^{-|T|}$. -/
theorem forall_nonempty_setInf_andTwoZMod :
    ∀ T : Finset (Fin 2), T.Nonempty →
      setInf andTwoZMod T = 1 - (2 : ℝ) ^ (-(T.card : ℤ)) :=
  (isZModBent_iff_forall_nonempty_setInf_eq andTwoZMod).mp isZModBent_andTwoZMod

/-- Counterexample witness to the positive-exponent formula $1 - 2^{|T|}$: `andTwoZMod` is bent
and `{0}` is nonempty, yet
$\mathrm{inf}_{\mathrm{andTwoZMod}}(\{0\}) = 1/2 \ne -1 = 1 - 2^{|\{0\}|}$. -/
theorem erratum_bent_setInf_exponent_sign_witness :
    IsZModBent andTwoZMod ∧
      ({0} : Finset (Fin 2)).Nonempty ∧
      setInf andTwoZMod {0} ≠ 1 - (2 : ℝ) ^ ({0} : Finset (Fin 2)).card := by
  refine ⟨isZModBent_andTwoZMod, Finset.singleton_nonempty 0, ?_⟩
  have hval := forall_nonempty_setInf_andTwoZMod {0} (Finset.singleton_nonempty 0)
  rw [Finset.card_singleton] at hval ⊢
  rw [hval]
  norm_num

/-- Refutation of the positive-exponent biconditional
`IsZModBent f ↔ ∀ T, T.Nonempty → setInf f T = 1 - 2 ^ T.card` at `andTwoZMod`. -/
theorem not_isZModBent_iff_forall_nonempty_setInf_exponent_sign :
    ¬ (IsZModBent andTwoZMod ↔
      ∀ T : Finset (Fin 2), T.Nonempty → setInf andTwoZMod T = 1 - (2 : ℝ) ^ T.card) := by
  intro hiff
  obtain ⟨hbent, hne, hneq⟩ := erratum_bent_setInf_exponent_sign_witness
  exact hneq (hiff.mp hbent {0} hne)

end BentWitnessAndErratum

/-! ### Base-2 Fourier Entropy, Generalized Ratio $\rho_t(f)$, and FEI Conjecture -/

section FourierEntropyAndRho

variable {ι : Type*} [Fintype ι]

private lemma entropy_div_tInf_antitone {f : (ι → ZMod 2) → ZMod 2} {H : ℝ}
    (hH_nn : 0 ≤ H) (hH_const : ∀ c : ZMod 2, f = (fun _ ↦ c) → H = 0)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card ι) :
    (H / (Fintype.card ι : ℝ)) / tInf f t₂ ≤ (H / (Fintype.card ι : ℝ)) / tInf f t₁ := by
  rcases (tInf_nonneg f t₁).eq_or_lt with h0 | hpos
  · obtain ⟨c, hc⟩ := (tInf_eq_zero_iff_const f ht₁ (ht₁₂.trans ht₂)).mp h0.symm
    rw [hH_const c (funext hc), zero_div, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left (div_nonneg hH_nn (Nat.cast_nonneg _)) hpos
      (tInf_mono f ht₁₂ ht₂)

private lemma entropy_le_mul_totalInf_iff_div_tInf_one_le {f : (ι → ZMod 2) → ZMod 2}
    {H C : ℝ} (hcard : 0 < Fintype.card ι) (hC : 0 ≤ C)
    (hH_const : ∀ c : ZMod 2, f = (fun _ ↦ c) → H = 0) :
    H ≤ C * totalInf (boolSignOfZMod f) ↔
      (H / (Fintype.card ι : ℝ)) / tInf f 1 ≤ C := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have ht1 : tInf f 1 = totalInf (boolSignOfZMod f) / (Fintype.card ι : ℝ) := by
    rw [tInf_one_eq_totalVarInf_div_card, totalInf_boolSignOfZMod]
  rcases (tInf_nonneg f 1).eq_or_lt with h0 | hpos
  · obtain ⟨c, hc⟩ := (tInf_eq_zero_iff_const f le_rfl hcard).mp h0.symm
    have hI0 : totalInf (boolSignOfZMod f) = 0 := by
      rw [← h0] at ht1
      exact (div_eq_zero_iff.mp ht1.symm).resolve_right hn_pos.ne'
    rw [hH_const c (funext hc), hI0, mul_zero, zero_div, zero_div]
    exact ⟨fun _ ↦ hC, fun _ ↦ le_rfl⟩
  · have hI_pos : 0 < totalInf (boolSignOfZMod f) := by
      rw [ht1] at hpos
      have hmul := (lt_div_iff₀ hn_pos).mp (by simpa using hpos)
      rwa [zero_mul] at hmul
    have hdiv : (H / (Fintype.card ι : ℝ)) / tInf f 1 = H / totalInf (boolSignOfZMod f) := by
      rw [ht1]
      field_simp [hn_pos.ne', hI_pos.ne']
    rw [hdiv, div_le_iff₀ hI_pos]

/-- Base-$2$ Fourier Shannon entropy $H(f) = -\sum_{\alpha} W_f(\alpha)^2 \log_2(W_f(\alpha)^2)$
of a Boolean function $f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$. -/
def zmodFourierEntropy (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  - ∑ α : ι → ZMod 2, zmodWalshTransform f α ^ 2 * Real.logb 2 (zmodWalshTransform f α ^ 2)

/-- Definitional unfolding of `BooleanFunction.zmodFourierEntropy`. -/
lemma zmodFourierEntropy_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierEntropy f =
      - ∑ α : ι → ZMod 2,
        zmodWalshTransform f α ^ 2 * Real.logb 2 (zmodWalshTransform f α ^ 2) := rfl

/-- Bridge identifying `BooleanFunction.zmodFourierEntropy` with
`BooleanFunction.fourierShannonEntropy` of `BooleanFunction.boolSignOfZMod`. -/
theorem zmodFourierEntropy_eq_fourierShannonEntropy (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierEntropy f = fourierShannonEntropy (boolSignOfZMod f) := by
  rw [zmodFourierEntropy_def, fourierShannonEntropy_def]
  congr 1
  refine (Fintype.sum_equiv (chiVecEquiv (ι := ι)) _ _ fun S ↦ ?_).symm
  rw [fourierCoeff_boolSignOfZMod]
  rfl

/-- Nonnegativity of `BooleanFunction.zmodFourierEntropy`. -/
theorem zmodFourierEntropy_nonneg (f : (ι → ZMod 2) → ZMod 2) :
    0 ≤ zmodFourierEntropy f := by
  rw [zmodFourierEntropy_eq_fourierShannonEntropy]
  exact (isBoolValued_boolSignOfZMod f).fourierShannonEntropy_nonneg

/-- Dimension upper bound $H(f) \le |\iota|$ for `BooleanFunction.zmodFourierEntropy`. -/
theorem zmodFourierEntropy_le_card (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierEntropy f ≤ Fintype.card ι := by
  rw [zmodFourierEntropy_eq_fourierShannonEntropy]
  exact (isBoolValued_boolSignOfZMod f).fourierShannonEntropy_le_card

/-- Every constant function has vanishing `BooleanFunction.zmodFourierEntropy`. -/
@[simp] theorem zmodFourierEntropy_const (c : ZMod 2) :
    zmodFourierEntropy (fun _ : ι → ZMod 2 ↦ c) = 0 := by
  rw [zmodFourierEntropy_eq_fourierShannonEntropy, boolSignOfZMod_const]
  exact fourierShannonEntropy_const (zmod2Sign c) (zmod2Sign_eq_one_or_neg_one c)

/-- Adding a constant in $\mathrm{ZMod}\,2$ leaves `BooleanFunction.zmodFourierEntropy`
invariant. -/
theorem zmodFourierEntropy_add_const (f : (ι → ZMod 2) → ZMod 2) (c : ZMod 2) :
    zmodFourierEntropy (fun x ↦ f x + c) = zmodFourierEntropy f := by
  simp_rw [zmodFourierEntropy_def, zmodWalshTransform_add_const, mul_pow,
    ← sq_abs (zmod2Sign c), abs_zmod2Sign, one_pow, one_mul]

/-- Generalized Fourier Entropy/Influence ratio
$\rho_t(f) = \frac{H(f) / |\iota|}{t\text{-}\mathrm{inf}(f)}$. -/
def zmodRho (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (zmodFourierEntropy f / (Fintype.card ι : ℝ)) / tInf f t

/-- Definitional unfolding of `BooleanFunction.zmodRho`. -/
lemma zmodRho_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    zmodRho f t = (zmodFourierEntropy f / (Fintype.card ι : ℝ)) / tInf f t := rfl

/-- Nonnegativity of `BooleanFunction.zmodRho`. -/
theorem zmodRho_nonneg (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    0 ≤ zmodRho f t :=
  div_nonneg (div_nonneg (zmodFourierEntropy_nonneg f) (Nat.cast_nonneg _)) (tInf_nonneg f t)

/-- Every constant function has vanishing `BooleanFunction.zmodRho`. -/
@[simp] theorem zmodRho_const (c : ZMod 2) (t : ℕ) :
    zmodRho (fun _ : ι → ZMod 2 ↦ c) t = 0 := by
  rw [zmodRho_def, zmodFourierEntropy_const, zero_div, zero_div]

/-- At $t = 0$, `BooleanFunction.zmodRho` vanishes by division by $0\text{-}\mathrm{inf}(f) = 0$. -/
@[simp] theorem zmodRho_zero (f : (ι → ZMod 2) → ZMod 2) :
    zmodRho f 0 = 0 := by
  rw [zmodRho_def, tInf_zero, div_zero]

/-- Antitonicity of `BooleanFunction.zmodRho` in $t$: for $1 \le t_1 \le t_2 \le |\iota|$,
$\rho_{t_2}(f) \le \rho_{t_1}(f)$. -/
theorem zmodRho_antitone (f : (ι → ZMod 2) → ZMod 2) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card ι) :
    zmodRho f t₂ ≤ zmodRho f t₁ := by
  rw [zmodRho_def, zmodRho_def]
  exact entropy_div_tInf_antitone (zmodFourierEntropy_nonneg f)
    (fun c hc ↦ by rw [hc, zmodFourierEntropy_const]) ht₁ ht₁₂ ht₂

/-- Equivalence between `BooleanFunction.HasFourierEntropyInfluenceBound` on
`BooleanFunction.boolSignOfZMod` and $\rho_1(f) \le C$ whenever $|\iota| > 0$ and $C \ge 0$. -/
theorem hasFourierEntropyInfluenceBound_boolSignOfZMod_iff_zmodRho_one_le
    (f : (ι → ZMod 2) → ZMod 2) (hcard : 0 < Fintype.card ι) {C : ℝ} (hC : 0 ≤ C) :
    HasFourierEntropyInfluenceBound C (boolSignOfZMod f) ↔ zmodRho f 1 ≤ C := by
  rw [hasFourierEntropyInfluenceBound_iff, ← zmodFourierEntropy_eq_fourierShannonEntropy,
    zmodRho_def]
  exact entropy_le_mul_totalInf_iff_div_tInf_one_le hcard hC
    (fun c hc ↦ by rw [hc, zmodFourierEntropy_const])

end FourierEntropyAndRho

section ConditionalFEI

/-- Conditional generalized FEI bound across all finite coordinate types $\iota : \mathrm{Type}\,u$:
assuming `BooleanFunction.FourierEntropyInfluenceConjecture`, there is a universal constant $C > 0$
such that $\rho_t(f) \le C$ for every $1 \le t \le |\iota|$ and every
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$. -/
theorem forall_fintype_zmodRho_le_of_fourierEntropyInfluenceConjecture.{u}
    (hFEI : FourierEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] (f : (ι → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ Fintype.card ι → zmodRho f t ≤ C := by
  obtain ⟨C, hC, hall⟩ := fourierEntropyInfluenceConjecture_iff_forall_fintype.{u}.mp hFEI
  refine ⟨C, hC, fun {ι} _ f t ht1 ht2 ↦ ?_⟩
  have hbound := hall (boolSignOfZMod f) (isBoolValued_boolSignOfZMod f)
  have hrho1 := (hasFourierEntropyInfluenceBound_boolSignOfZMod_iff_zmodRho_one_le
    f (ht1.trans ht2) hC.le).mp hbound
  exact (zmodRho_antitone f le_rfl ht1 ht2).trans hrho1

/-- Conditional generalized FEI bound on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$: assuming
`BooleanFunction.FourierEntropyInfluenceConjecture`, there exists $C > 0$ such that
$\rho_t(f) \le C$ for all $n$, $f$, and $1 \le t \le n$. -/
theorem forall_zmodRho_le_of_fourierEntropyInfluenceConjecture
    (hFEI : FourierEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ n → zmodRho f t ≤ C := by
  obtain ⟨C, hC, hall⟩ :=
    forall_fintype_zmodRho_le_of_fourierEntropyInfluenceConjecture.{0} hFEI
  exact ⟨C, hC, fun n f t ht1 ht2 ↦ hall f t ht1 (by simpa [Fintype.card_fin] using ht2)⟩

end ConditionalFEI

section NonConverseWitness

private lemma boolSignOfZMod_andTwoZMod : boolSignOfZMod andTwoZMod = andTwo := by
  ext x
  rw [boolSignOfZMod_apply, andTwoZMod_def, andTwo_def,
    zmodToBoolCubeEquiv_symm_apply, zmodToBoolCubeEquiv_symm_apply]
  cases x 0 <;> cases x 1 <;> simp

/-- Exact Fourier Shannon entropy of `BooleanFunction.andTwoZMod`:
$H(\mathrm{andTwoZMod}) = 2$. -/
theorem zmodFourierEntropy_andTwoZMod : zmodFourierEntropy andTwoZMod = 2 := by
  rw [zmodFourierEntropy_eq_fourierShannonEntropy, boolSignOfZMod_andTwoZMod,
    fourierShannonEntropy_andTwo]

/-- Exact $t = 1$ FEI ratio of `BooleanFunction.andTwoZMod`:
$\rho_1(\mathrm{andTwoZMod}) = 2$. -/
theorem zmodRho_one_andTwoZMod : zmodRho andTwoZMod 1 = 2 := by
  rw [zmodRho_def, zmodFourierEntropy_andTwoZMod, Fintype.card_fin, tInf_andTwoZMod_one]
  norm_num

/-- Exact $t = 2$ FEI ratio of `BooleanFunction.andTwoZMod`:
$\rho_2(\mathrm{andTwoZMod}) = 4 / 3$. -/
theorem zmodRho_two_andTwoZMod : zmodRho andTwoZMod 2 = 4 / 3 := by
  rw [zmodRho_def, zmodFourierEntropy_andTwoZMod, Fintype.card_fin, tInf_andTwoZMod_two]
  norm_num

/-- Non-converse fixed-constant separation at $C = 3/2$: `andTwoZMod` satisfies
$\rho_2(\mathrm{andTwoZMod}) \le 3/2$ while $\neg(\rho_1(\mathrm{andTwoZMod}) \le 3/2)$. -/
theorem zmodRho_andTwoZMod_separation :
    zmodRho andTwoZMod 2 ≤ 3 / 2 ∧ ¬ zmodRho andTwoZMod 1 ≤ 3 / 2 := by
  rw [zmodRho_two_andTwoZMod, zmodRho_one_andTwoZMod]
  constructor <;> norm_num

end NonConverseWitness

/-! ### Min-Entropy Variants of the FEI Conjecture (`\label{rem-FEI-variant}`) -/

section MinEntropyVariants

variable {ι : Type*} [Fintype ι]

/-- Base-$2$ Fourier min-entropy $H_\infty(W_f^2) = -\log_2 \max_{\alpha} W_f(\alpha)^2$
of $f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$. -/
def zmodFourierMinEntropy (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  fourierMinEntropy (boolSignOfZMod f)

/-- Definitional unfolding of `BooleanFunction.zmodFourierMinEntropy`. -/
lemma zmodFourierMinEntropy_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierMinEntropy f = fourierMinEntropy (boolSignOfZMod f) := rfl

/-- Nonnegativity of `BooleanFunction.zmodFourierMinEntropy`. -/
theorem zmodFourierMinEntropy_nonneg (f : (ι → ZMod 2) → ZMod 2) :
    0 ≤ zmodFourierMinEntropy f := by
  rw [zmodFourierMinEntropy_def]
  exact (isBoolValued_boolSignOfZMod f).fourierMinEntropy_nonneg

/-- Every constant function has vanishing `BooleanFunction.zmodFourierMinEntropy`. -/
@[simp] theorem zmodFourierMinEntropy_const (c : ZMod 2) :
    zmodFourierMinEntropy (fun _ : ι → ZMod 2 ↦ c) = 0 := by
  rw [zmodFourierMinEntropy_def, boolSignOfZMod_const]
  exact fourierMinEntropy_const (zmod2Sign c) (zmod2Sign_eq_one_or_neg_one c)

/-- Maximal level weight $\max_{0 \le k \le |\iota|} \widehat{p}_f(k)$ of the Fourier level
distribution `BooleanFunction.zmodFourierLevelWeight`. -/
def zmodLevelMaxWeight (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  (Finset.range (Fintype.card ι + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (zmodFourierLevelWeight f)

/-- Definitional unfolding of `BooleanFunction.zmodLevelMaxWeight`. -/
lemma zmodLevelMaxWeight_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodLevelMaxWeight f =
      (Finset.range (Fintype.card ι + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (zmodFourierLevelWeight f) := rfl

/-- Every coefficient squared Walsh–Fourier weight is bounded by the maximal level weight:
$\max_S \widehat{f}(S)^2 \le \max_k \widehat{p}_f(k)$. -/
theorem maxFourierWeight_le_zmodLevelMaxWeight (f : (ι → ZMod 2) → ZMod 2) :
    maxFourierWeight (boolSignOfZMod f) ≤ zmodLevelMaxWeight f := by
  rw [maxFourierWeight_def, zmodLevelMaxWeight_def]
  refine Finset.sup'_le _ _ fun S _ ↦ ?_
  rw [fourierCoeff_boolSignOfZMod]
  have hmem : S.card ∈ Finset.range (Fintype.card ι + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  have hle_lvl : zmodWalshTransform f (chiVec S) ^ 2 ≤ zmodFourierLevelWeight f S.card := by
    rw [zmodFourierLevelWeight_eq_sum_powersetCard]
    exact Finset.single_le_sum (fun T _ ↦ sq_nonneg (zmodWalshTransform f (chiVec T)))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)
  exact hle_lvl.trans (Finset.le_sup' (zmodFourierLevelWeight f) hmem)

/-- Strict positivity of `BooleanFunction.zmodLevelMaxWeight`. -/
theorem zmodLevelMaxWeight_pos (f : (ι → ZMod 2) → ZMod 2) :
    0 < zmodLevelMaxWeight f :=
  lt_of_lt_of_le (maxFourierWeight_pos (isBoolValued_boolSignOfZMod f).cubeExpect_sq)
    (maxFourierWeight_le_zmodLevelMaxWeight f)

/-- Upper bound $\max_k \widehat{p}_f(k) \le 1$ on `BooleanFunction.zmodLevelMaxWeight`. -/
theorem zmodLevelMaxWeight_le_one (f : (ι → ZMod 2) → ZMod 2) :
    zmodLevelMaxWeight f ≤ 1 := by
  rw [zmodLevelMaxWeight_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hle := Finset.single_le_sum (fun j _ ↦ zmodFourierLevelWeight_nonneg f j) hk
  exact hle.trans_eq (sum_zmodFourierLevelWeight_eq_one f)

/-- Every constant function has maximal Fourier level weight equal to $1$. -/
@[simp] theorem zmodLevelMaxWeight_const (c : ZMod 2) :
    zmodLevelMaxWeight (fun _ : ι → ZMod 2 ↦ c) = 1 := by
  refine le_antisymm (zmodLevelMaxWeight_le_one _) ?_
  rw [zmodLevelMaxWeight_def]
  have h0 : zmodFourierLevelWeight (fun _ : ι → ZMod 2 ↦ c) 0 = 1 :=
    (zmodFourierLevelWeight_zero_eq_one_iff_const _).mpr ⟨c, fun _ ↦ rfl⟩
  rw [← h0]
  exact Finset.le_sup' (zmodFourierLevelWeight (fun _ : ι → ZMod 2 ↦ c))
    (Finset.mem_range.mpr (Nat.succ_pos (Fintype.card ι)))

/-- Base-$2$ min-entropy $H_\infty(\widehat{p}_f) = -\log_2 \max_{0 \le k \le |\iota|}
\widehat{p}_f(k)$ of the Fourier level-weight distribution. -/
def zmodLevelMinEntropy (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  -Real.logb 2 (zmodLevelMaxWeight f)

/-- Definitional unfolding of `BooleanFunction.zmodLevelMinEntropy`. -/
lemma zmodLevelMinEntropy_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodLevelMinEntropy f = -Real.logb 2 (zmodLevelMaxWeight f) := rfl

/-- Nonnegativity of `BooleanFunction.zmodLevelMinEntropy`. -/
theorem zmodLevelMinEntropy_nonneg (f : (ι → ZMod 2) → ZMod 2) :
    0 ≤ zmodLevelMinEntropy f := by
  rw [zmodLevelMinEntropy_def, neg_nonneg, Real.logb]
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (zmodLevelMaxWeight_pos f).le (zmodLevelMaxWeight_le_one f))
    (Real.log_nonneg one_le_two)

/-- Every constant function has vanishing `BooleanFunction.zmodLevelMinEntropy`. -/
@[simp] theorem zmodLevelMinEntropy_const (c : ZMod 2) :
    zmodLevelMinEntropy (fun _ : ι → ZMod 2 ↦ c) = 0 := by
  rw [zmodLevelMinEntropy_def, zmodLevelMaxWeight_const, Real.logb_one, neg_zero]

/-- Level-weight min-entropy is bounded above by coefficient Fourier min-entropy:
$H_\infty(\widehat{p}_f) \le H_\infty(W_f^2)$. -/
theorem zmodLevelMinEntropy_le_zmodFourierMinEntropy (f : (ι → ZMod 2) → ZMod 2) :
    zmodLevelMinEntropy f ≤ zmodFourierMinEntropy f := by
  rw [zmodLevelMinEntropy_def, zmodFourierMinEntropy_def, fourierMinEntropy_def, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le one_lt_two
    (maxFourierWeight_pos (isBoolValued_boolSignOfZMod f).cubeExpect_sq)
    (maxFourierWeight_le_zmodLevelMaxWeight f)

/-- Coefficient Fourier min-entropy is bounded above by Fourier Shannon entropy:
$H_\infty(W_f^2) \le H(f)$. -/
theorem zmodFourierMinEntropy_le_zmodFourierEntropy (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierMinEntropy f ≤ zmodFourierEntropy f := by
  rw [zmodFourierMinEntropy_def, zmodFourierEntropy_eq_fourierShannonEntropy]
  exact (isBoolValued_boolSignOfZMod f).fourierMinEntropy_le_fourierShannonEntropy

/-- Coefficient min-entropy FEI ratio
$\rho_t^{\infty}(f) = \frac{H_\infty(W_f^2) / |\iota|}{t\text{-}\mathrm{inf}(f)}$. -/
def zmodMinEntropyRho (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (zmodFourierMinEntropy f / (Fintype.card ι : ℝ)) / tInf f t

/-- Definitional unfolding of `BooleanFunction.zmodMinEntropyRho`. -/
lemma zmodMinEntropyRho_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    zmodMinEntropyRho f t =
      (zmodFourierMinEntropy f / (Fintype.card ι : ℝ)) / tInf f t := rfl

/-- Nonnegativity of `BooleanFunction.zmodMinEntropyRho`. -/
theorem zmodMinEntropyRho_nonneg (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    0 ≤ zmodMinEntropyRho f t :=
  div_nonneg (div_nonneg (zmodFourierMinEntropy_nonneg f) (Nat.cast_nonneg _)) (tInf_nonneg f t)

/-- Every constant function has vanishing `BooleanFunction.zmodMinEntropyRho`. -/
@[simp] theorem zmodMinEntropyRho_const (c : ZMod 2) (t : ℕ) :
    zmodMinEntropyRho (fun _ : ι → ZMod 2 ↦ c) t = 0 := by
  rw [zmodMinEntropyRho_def, zmodFourierMinEntropy_const, zero_div, zero_div]

/-- Level-weight min-entropy FEI ratio
$\rho_t^{\mathrm{lvl},\infty}(f) =
\frac{H_\infty(\widehat{p}_f) / |\iota|}{t\text{-}\mathrm{inf}(f)}$. -/
def zmodLevelMinEntropyRho (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) : ℝ :=
  (zmodLevelMinEntropy f / (Fintype.card ι : ℝ)) / tInf f t

/-- Definitional unfolding of `BooleanFunction.zmodLevelMinEntropyRho`. -/
lemma zmodLevelMinEntropyRho_def (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    zmodLevelMinEntropyRho f t =
      (zmodLevelMinEntropy f / (Fintype.card ι : ℝ)) / tInf f t := rfl

/-- Nonnegativity of `BooleanFunction.zmodLevelMinEntropyRho`. -/
theorem zmodLevelMinEntropyRho_nonneg (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    0 ≤ zmodLevelMinEntropyRho f t :=
  div_nonneg (div_nonneg (zmodLevelMinEntropy_nonneg f) (Nat.cast_nonneg _)) (tInf_nonneg f t)

/-- Every constant function has vanishing `BooleanFunction.zmodLevelMinEntropyRho`. -/
@[simp] theorem zmodLevelMinEntropyRho_const (c : ZMod 2) (t : ℕ) :
    zmodLevelMinEntropyRho (fun _ : ι → ZMod 2 ↦ c) t = 0 := by
  rw [zmodLevelMinEntropyRho_def, zmodLevelMinEntropy_const, zero_div, zero_div]

/-- Level-weight min-entropy FEI ratio is bounded above by coefficient min-entropy FEI ratio:
$\rho_t^{\mathrm{lvl},\infty}(f) \le \rho_t^{\infty}(f)$. -/
theorem zmodLevelMinEntropyRho_le_zmodMinEntropyRho (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    zmodLevelMinEntropyRho f t ≤ zmodMinEntropyRho f t :=
  div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (zmodLevelMinEntropy_le_zmodFourierMinEntropy f)
      (Nat.cast_nonneg _))
    (tInf_nonneg f t)

/-- Coefficient min-entropy FEI ratio is bounded above by Shannon FEI ratio:
$\rho_t^{\infty}(f) \le \rho_t(f)$. -/
theorem zmodMinEntropyRho_le_zmodRho (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    zmodMinEntropyRho f t ≤ zmodRho f t :=
  div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (zmodFourierMinEntropy_le_zmodFourierEntropy f)
      (Nat.cast_nonneg _))
    (tInf_nonneg f t)

/-- Antitonicity of `BooleanFunction.zmodMinEntropyRho` in $t$: for $1 \le t_1 \le t_2 \le |\iota|$,
$\rho_{t_2}^{\infty}(f) \le \rho_{t_1}^{\infty}(f)$. -/
theorem zmodMinEntropyRho_antitone (f : (ι → ZMod 2) → ZMod 2) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card ι) :
    zmodMinEntropyRho f t₂ ≤ zmodMinEntropyRho f t₁ := by
  rw [zmodMinEntropyRho_def, zmodMinEntropyRho_def]
  exact entropy_div_tInf_antitone (zmodFourierMinEntropy_nonneg f)
    (fun c hc ↦ by rw [hc, zmodFourierMinEntropy_const]) ht₁ ht₁₂ ht₂

/-- Antitonicity of `BooleanFunction.zmodLevelMinEntropyRho` in $t$: for
$1 \le t_1 \le t_2 \le |\iota|$,
$\rho_{t_2}^{\mathrm{lvl},\infty}(f) \le \rho_{t_1}^{\mathrm{lvl},\infty}(f)$. -/
theorem zmodLevelMinEntropyRho_antitone (f : (ι → ZMod 2) → ZMod 2) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card ι) :
    zmodLevelMinEntropyRho f t₂ ≤ zmodLevelMinEntropyRho f t₁ := by
  rw [zmodLevelMinEntropyRho_def, zmodLevelMinEntropyRho_def]
  exact entropy_div_tInf_antitone (zmodLevelMinEntropy_nonneg f)
    (fun c hc ↦ by rw [hc, zmodLevelMinEntropy_const]) ht₁ ht₁₂ ht₂

/-- Equivalence between `BooleanFunction.HasFourierMinEntropyInfluenceBound` on
`BooleanFunction.boolSignOfZMod` and $\rho_1^{\infty}(f) \le C$ whenever $|\iota| > 0$ and
$C \ge 0$. -/
theorem hasFourierMinEntropyInfluenceBound_boolSignOfZMod_iff_zmodMinEntropyRho_one_le
    (f : (ι → ZMod 2) → ZMod 2) (hcard : 0 < Fintype.card ι) {C : ℝ} (hC : 0 ≤ C) :
    HasFourierMinEntropyInfluenceBound C (boolSignOfZMod f) ↔ zmodMinEntropyRho f 1 ≤ C := by
  rw [hasFourierMinEntropyInfluenceBound_iff, ← zmodFourierMinEntropy_def, zmodMinEntropyRho_def]
  exact entropy_le_mul_totalInf_iff_div_tInf_one_le hcard hC
    (fun c hc ↦ by rw [hc, zmodFourierMinEntropy_const])

end MinEntropyVariants

section ConditionalFMEI

/-- Conditional generalized FMEI bound across all finite coordinate types
$\iota : \mathrm{Type}\,u$: assuming `BooleanFunction.FourierMinEntropyInfluenceConjecture`, there
is a universal constant $C > 0$ such that $\rho_t^{\infty}(f) \le C$ for every
$1 \le t \le |\iota|$. -/
theorem forall_fintype_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture.{u}
    (hFMEI : FourierMinEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] (f : (ι → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ Fintype.card ι → zmodMinEntropyRho f t ≤ C := by
  obtain ⟨C, hC, hall⟩ := fourierMinEntropyInfluenceConjecture_iff_forall_fintype.{u}.mp hFMEI
  refine ⟨C, hC, fun {ι} _ f t ht1 ht2 ↦ ?_⟩
  have hbound := hall (boolSignOfZMod f) (isBoolValued_boolSignOfZMod f)
  have hrho1 := (hasFourierMinEntropyInfluenceBound_boolSignOfZMod_iff_zmodMinEntropyRho_one_le
    f (ht1.trans ht2) hC.le).mp hbound
  exact (zmodMinEntropyRho_antitone f le_rfl ht1 ht2).trans hrho1

/-- Conditional generalized FMEI bound on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$: assuming
`BooleanFunction.FourierMinEntropyInfluenceConjecture`, there exists $C > 0$ such that
$\rho_t^{\infty}(f) \le C$ for all $n$, $f$, and $1 \le t \le n$. -/
theorem forall_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture
    (hFMEI : FourierMinEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ n → zmodMinEntropyRho f t ≤ C := by
  obtain ⟨C, hC, hall⟩ :=
    forall_fintype_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture.{0} hFMEI
  exact ⟨C, hC, fun n f t ht1 ht2 ↦ hall f t ht1 (by simpa [Fintype.card_fin] using ht2)⟩

/-- Conditional generalized FMEI bound across all finite coordinate types derived from the full
`BooleanFunction.FourierEntropyInfluenceConjecture` via
`BooleanFunction.FourierEntropyInfluenceConjecture.to_minEntropy`. -/
theorem forall_fintype_zmodMinEntropyRho_le_of_fourierEntropyInfluenceConjecture.{u}
    (hFEI : FourierEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] (f : (ι → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ Fintype.card ι → zmodMinEntropyRho f t ≤ C :=
  forall_fintype_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture.{u} hFEI.to_minEntropy

/-- Conditional generalized FMEI bound on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$ derived from
`BooleanFunction.FourierEntropyInfluenceConjecture` via
`BooleanFunction.FourierEntropyInfluenceConjecture.to_minEntropy`. -/
theorem forall_zmodMinEntropyRho_le_of_fourierEntropyInfluenceConjecture
    (hFEI : FourierEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ n → zmodMinEntropyRho f t ≤ C :=
  forall_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture hFEI.to_minEntropy

/-- Conditional generalized level-weight FMEI bound on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$
derived from `BooleanFunction.FourierMinEntropyInfluenceConjecture`. -/
theorem forall_zmodLevelMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture
    (hFMEI : FourierMinEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ n → zmodLevelMinEntropyRho f t ≤ C := by
  obtain ⟨C, hC, hall⟩ :=
    forall_zmodMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture hFMEI
  exact ⟨C, hC, fun n f t ht1 ht2 ↦
    (zmodLevelMinEntropyRho_le_zmodMinEntropyRho f t).trans (hall n f t ht1 ht2)⟩

/-- Conditional generalized level-weight FMEI bound on $\mathrm{Fin}\,n \to \mathrm{ZMod}\,2$
derived from `BooleanFunction.FourierEntropyInfluenceConjecture` via `.to_minEntropy`. -/
theorem forall_zmodLevelMinEntropyRho_le_of_fourierEntropyInfluenceConjecture
    (hFEI : FourierEntropyInfluenceConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (t : ℕ),
      1 ≤ t → t ≤ n → zmodLevelMinEntropyRho f t ≤ C :=
  forall_zmodLevelMinEntropyRho_le_of_fourierMinEntropyInfluenceConjecture hFEI.to_minEntropy

end ConditionalFMEI

section MinEntropyWitness

/-- Exact coefficient Fourier min-entropy of `BooleanFunction.andTwoZMod`:
$H_\infty(W_{\mathrm{andTwoZMod}}^2) = 2$. -/
theorem zmodFourierMinEntropy_andTwoZMod : zmodFourierMinEntropy andTwoZMod = 2 := by
  rw [zmodFourierMinEntropy_def, boolSignOfZMod_andTwoZMod, fourierMinEntropy_andTwo]

/-- Exact level-weight Fourier min-entropy of `BooleanFunction.andTwoZMod`:
$H_\infty(\widehat{p}_{\mathrm{andTwoZMod}}) = 1$. -/
theorem zmodLevelMinEntropy_andTwoZMod : zmodLevelMinEntropy andTwoZMod = 1 := by
  have hwt : ∀ k : ℕ, zmodFourierLevelWeight andTwoZMod k = (Nat.choose 2 k : ℝ) / 4 := by
    intro k
    rw [zmodFourierLevelWeight_eq_sum_powersetCard]
    have hsq : ∀ S : Finset (Fin 2), zmodWalshTransform andTwoZMod (chiVec S) ^ 2 = 1 / 4 := by
      intro S
      rw [← fourierCoeff_boolSignOfZMod, boolSignOfZMod_andTwoZMod, fourierCoeff_andTwo_sq]
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hmax : zmodLevelMaxWeight andTwoZMod = 1 / 2 := by
    rw [zmodLevelMaxWeight_def, Fintype.card_fin]
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · rw [Finset.mem_range] at hk
      rw [hwt]
      interval_cases k <;> norm_num
    · have h1 := Finset.le_sup' (zmodFourierLevelWeight andTwoZMod)
        (Finset.mem_range.mpr (by norm_num : 1 < 2 + 1))
      have hval : zmodFourierLevelWeight andTwoZMod 1 = 1 / 2 := by
        rw [hwt]
        norm_num
      linarith
  rw [zmodLevelMinEntropy_def, hmax, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  ring

/-- Strict separation on `andTwoZMod` between level-weight min-entropy ($1$) and coefficient
Fourier min-entropy ($2$). -/
theorem zmodLevelMinEntropy_andTwoZMod_lt_zmodFourierMinEntropy :
    zmodLevelMinEntropy andTwoZMod < zmodFourierMinEntropy andTwoZMod := by
  rw [zmodLevelMinEntropy_andTwoZMod, zmodFourierMinEntropy_andTwoZMod]
  norm_num

/-- Exact $t = 1$ level-weight min-entropy FEI ratio of `andTwoZMod`:
$\rho_1^{\mathrm{lvl},\infty}(\mathrm{andTwoZMod}) = 1$. -/
theorem zmodLevelMinEntropyRho_one_andTwoZMod : zmodLevelMinEntropyRho andTwoZMod 1 = 1 := by
  rw [zmodLevelMinEntropyRho_def, zmodLevelMinEntropy_andTwoZMod, Fintype.card_fin,
    tInf_andTwoZMod_one]
  norm_num

end MinEntropyWitness

end Papers.arxiv_2107_08676
