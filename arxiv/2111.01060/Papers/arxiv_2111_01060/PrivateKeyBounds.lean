module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.DeletionMap
public import Papers.arxiv_2111_01060.ErrorDistInstances
public import Papers.arxiv_2111_01060.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import all Papers.arxiv_2111_01060.Defs
import all Papers.arxiv_2111_01060.ErrorDistInstances
import Papers.arxiv_2111_01060.GeneralErrorDist
import Papers.arxiv_2111_01060.KatzTrevisan
import Papers.arxiv_2111_01060.TwoQueryAdaptive
import Papers.arxiv_2111_01060.TwoQueryGeneral

/-!
# Private-Key and Oblivious-Channel $q$-Query Insdel LDC Lower Bounds (Section 5 & Theorem 5)

This module formalizes Section 5 (Claims 8–9 and Theorem 3, Part 2) and Section 1.1.4 (Theorem 5)
of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable
and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2111_01060.genGapConst`, `Papers.arxiv_2111_01060.genNumStrips`,
  `Papers.arxiv_2111_01060.gapSubcube`, `Papers.arxiv_2111_01060.stdGoodGapTuples`,
  `Papers.arxiv_2111_01060.oblGamma`: Geometric gap subcubes $P_{j_1, \dots, j_{q-1}}$.
* `Papers.arxiv_2111_01060.oblBadProbThresh`,
  `Papers.arxiv_2111_01060.badDelProb_oblDelPMF_le_of_ge`: Codeword-length failure threshold.
* `Papers.arxiv_2111_01060.claim_fraction_generalized_of_delHitProb`,
  `Papers.arxiv_2111_01060.claim_fraction_generalized_of_isNonAdaptiveInsdelLDC`,
  `Papers.arxiv_2111_01060.claim_fraction_generalized_of_privKey`,
  `Papers.arxiv_2111_01060.claim_fraction_generalized_of_channel`: Claim 8.
* `Papers.arxiv_2111_01060.claim_GJ_ub`: Claim 9 double-counting bound on $|G_{\mathbf{J}}|$.
* `Papers.arxiv_2111_01060.oblPolyConst`, `Papers.arxiv_2111_01060.oblExpConst`,
  `Papers.arxiv_2111_01060.obliviousLB_publicKey_upper_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_publicKey_exp_lower_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_publicKey_adaptive_upper_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_publicKey_adaptive_exp_lower_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_privKey_upper_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_privKey_exp_lower_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_privKey_adaptive_upper_bound`,
  `Papers.arxiv_2111_01060.obliviousLB_privKey_adaptive_exp_lower_bound`: Theorem 3, Part 2.
* `Papers.arxiv_2111_01060.strongLBChannel`,
  `Papers.arxiv_2111_01060.strongLBChannel_insdelDist_gt_le`,
  `Papers.arxiv_2111_01060.strongLBChannel_insdelDist_gt_isNegligible`,
  `Papers.arxiv_2111_01060.strongLBChannel_nonAdaptive_upper_bound`,
  `Papers.arxiv_2111_01060.strongLBChannel_nonAdaptive_exp_lower_bound`,
  `Papers.arxiv_2111_01060.strongLBChannel_adaptive_upper_bound`,
  `Papers.arxiv_2111_01060.strongLBChannel_adaptive_exp_lower_bound`: Theorem 5.

## Source correspondence

* Subcubes $P_{j_1, \dots, j_{q-1}}$ (`nonlinear-general.tex:6-9`) ↔ `genGapConst`,
  `genNumStrips`, `gapSubcube`, `stdGoodGapTuples`.
* Claim 8 (`\label{clm:fraction-generalized}`, `nonlinear-general.tex:11-44`) ↔
  `oblGamma`, `claim_fraction_generalized_*`.
* Claim 9 (`\label{clm:GJ-ub}`, `nonlinear-general.tex:55-72`) ↔ `claim_GJ_ub`.
* Theorem 3 Part 2 (`\label{thm:obliviousLBcombined}`, `intro.tex:104-108`,
  `nonlinear-general.tex:76-92`) ↔ `obliviousLB_*`.
* Theorem 5 (`\label{thm:lb-channel}`, `intro.tex:228-234`) ↔ `strongLBChannel`,
  `strongLBChannel_*`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Private finiteness, cardinality, and arithmetic helpers -/

private theorem nonAdaptiveRule_finite_pk {m q : ℕ} :
    Finite (NonAdaptiveRule Bool Bool m q) :=
  Finite.of_injective
    (fun r : NonAdaptiveRule Bool Bool m q ↦
      (r.queries, fun f : Fin m → Bool ↦ r.combine (fun j ↦ f j.1)))
    (fun ⟨Q₁, _, _⟩ ⟨Q₂, _, _⟩ h ↦ by
      have hq : Q₁ = Q₂ := congrArg Prod.fst h
      dsimp only at hq h; subst hq; congr; funext v
      have hf := congrArg
        (fun p ↦ p.2 fun j ↦ if hj : j ∈ Q₁ then v ⟨j, hj⟩ else false) h
      have h1 : (fun j : Q₁ ↦ if hj : j.1 ∈ Q₁ then v ⟨j.1, hj⟩ else false) = v := by
        ext j; simp [j.2]
      dsimp only at hf; rwa [h1] at hf)

private theorem card_ico_one_ceil_lt_pk {B : ℝ} (hB : 0 < B) :
    ((Finset.Ico 1 (Nat.ceil B)).card : ℝ) < B := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_pos.mpr hB), Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hB.le]

private theorem exists_strip_index_of_lt_pow_pk {c x : ℝ} {t : ℕ}
    (hx1 : 1 ≤ x) (hxt : x < c ^ t) :
    ∃ j : ℕ, j < t ∧ c ^ j ≤ x ∧ x < c ^ (j + 1) := by
  induction t with
  | zero => simp at hxt; linarith
  | succ t ih =>
    by_cases hlt : x < c ^ t
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨t, Nat.lt_succ_self t, not_lt.mp hlt, hxt⟩

/-! ### Multi-dimensional gap subcubes $P_{j_1, \dots, j_{q-1}}$ and failure thresholds -/

/-- Generalized gap-expansion factor $c = 4 \ln(q / \varepsilon)$ (`nonlinear-general.tex:6`). -/
noncomputable def genGapConst (q : ℕ) (ε : ℝ) : ℝ :=
  4 * Real.log ((q : ℝ) / ε)

theorem genGapConst_def (q : ℕ) (ε : ℝ) :
    genGapConst q ε = 4 * Real.log ((q : ℝ) / ε) := by
  rfl

theorem four_lt_genGapConst {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    4 < genGapConst q ε := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqε : (6 : ℝ) ≤ (q : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have h16 : 1 < Real.log 6 := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog : 1 < Real.log ((q : ℝ) / ε) :=
    h16.trans_le (Real.log_le_log (by norm_num) hqε)
  rw [genGapConst_def]; linarith

theorem two_lt_genGapConst {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 < genGapConst q ε :=
  (by norm_num : (2 : ℝ) < 4).trans (four_lt_genGapConst hq hε0 hε1)

theorem one_lt_genGapConst {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 < genGapConst q ε :=
  (by norm_num : (1 : ℝ) < 2).trans (two_lt_genGapConst hq hε0 hε1)

/-- Number of geometric gap strips $t = \lceil \log_c(2m) \rceil$ (`nonlinear-general.tex:6`). -/
noncomputable def genNumStrips (m : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil (Real.logb c (2 * (m : ℝ)))

theorem genNumStrips_def (m : ℕ) (c : ℝ) :
    genNumStrips m c = Nat.ceil (Real.logb c (2 * (m : ℝ))) := by
  rfl

theorem genNumStrips_pos {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 < c) :
    1 ≤ genNumStrips m c := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [genNumStrips_def, Nat.succ_le_iff, Nat.ceil_pos, Real.logb]
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos hc)

theorem two_mul_le_pow_genNumStrips {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 < c) :
    2 * (m : ℝ) ≤ c ^ genNumStrips m c := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hceil : Real.logb c (2 * (m : ℝ)) ≤ (genNumStrips m c : ℝ) := Nat.le_ceil _
  rw [Real.logb, div_le_iff₀ (Real.log_pos hc), ← Real.log_pow] at hceil
  exact (Real.log_le_log_iff (by linarith) (pow_pos (by linarith) _)).mp hceil

theorem genNumStrips_lt_logb_add_two {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 2 < c) :
    (genNumStrips m c : ℝ) < Real.logb 2 (m : ℝ) + 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : Real.log 2 < Real.log c := Real.log_lt_log (by norm_num) hc
  have hlog2m_nn : 0 ≤ Real.log (2 * (m : ℝ)) := (Real.log_pos (by linarith)).le
  have hlt : (genNumStrips m c : ℝ) < Real.logb c (2 * (m : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by rw [Real.logb]; exact div_nonneg hlog2m_nn (hlog2.trans hlogc).le)
  have hdiv : Real.logb c (2 * (m : ℝ)) ≤ Real.logb 2 (2 * (m : ℝ)) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_left hlog2m_nn hlog2 hlogc.le
  have hmul : Real.logb 2 (2 * (m : ℝ)) = 1 + Real.logb 2 (m : ℝ) := by
    rw [Real.logb, Real.log_mul (by norm_num) (by linarith), add_div, div_self hlog2.ne',
      ← Real.logb]
  linarith

theorem genNumStrips_le_logb_add_two {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 2 < c) :
    (genNumStrips m c : ℝ) ≤ Real.logb 2 (m : ℝ) + 2 :=
  (genNumStrips_lt_logb_add_two hm hc).le

/-- Multi-dimensional gap subcube $P_{j_1, \dots, j_{q-1}} \subseteq \mathrm{GapTuple}\,(2m, q)$
(`nonlinear-general.tex:6-9`). -/
noncomputable def gapSubcube (m q : ℕ) (c : ℝ)
    (J : Fin (q - 1) → Fin (genNumStrips m c)) : Finset (GapTuple (2 * m) q) := by
  classical
  exact Finset.univ.filter fun T' : GapTuple (2 * m) q ↦
    ∀ ℓ : Fin (q - 1), c ^ (J ℓ).1 ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) < c ^ ((J ℓ).1 + 1)

theorem mem_gapSubcube_iff {m q : ℕ} {c : ℝ}
    {J : Fin (q - 1) → Fin (genNumStrips m c)} {T' : GapTuple (2 * m) q} :
    T' ∈ gapSubcube m q c J ↔
      ∀ ℓ : Fin (q - 1), c ^ (J ℓ).1 ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) < c ^ ((J ℓ).1 + 1) := by
  classical
  simp [gapSubcube]

/-- Cardinality upper bound on a subcube:
$|P_{j_1, \dots, j_{q-1}}| \le 2m \prod_{\ell} c^{j_\ell + 1}$ (in 0-indexed coordinates). -/
theorem card_gapSubcube_le {m q : ℕ} {c : ℝ} (hc : 0 < c)
    (J : Fin (q - 1) → Fin (genNumStrips m c)) :
    ((gapSubcube m q c J).card : ℝ) ≤
      2 * (m : ℝ) * ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) := by
  classical
  let box : Finset (Fin (2 * m) × (Fin (q - 1) → ℕ)) :=
    Finset.univ ×ˢ
      (Fintype.piFinset fun ℓ : Fin (q - 1) ↦ Finset.Ico 1 (Nat.ceil (c ^ ((J ℓ).1 + 1))))
  let enc (T' : GapTuple (2 * m) q) : Fin (2 * m) × (Fin (q - 1) → ℕ) :=
    (⟨T'.start, lt_of_le_of_lt (Nat.le_add_right _ _) T'.last_lt⟩, T'.gaps)
  have hinj : Function.Injective enc := fun T₁ T₂ h ↦
    GapTuple.ext (congrArg (fun p ↦ p.1.1) h) (congrArg Prod.snd h)
  have hmem : ∀ T' ∈ gapSubcube m q c J, enc T' ∈ box := fun T' hT' ↦ by
    rw [mem_gapSubcube_iff] at hT'; rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun ℓ ↦
      Finset.mem_Ico.mpr ⟨T'.gaps_pos ℓ, Nat.lt_ceil.mpr (hT' ℓ).2⟩⟩
  have hcard_le : (gapSubcube m q c J).card ≤ box.card :=
    (Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hinj h)).symm.trans_le
      (Finset.card_le_card (Finset.image_subset_iff.mpr hmem))
  have hbox_card : (box.card : ℝ) =
      2 * (m : ℝ) *
        ∏ ℓ : Fin (q - 1), ((Finset.Ico 1 (Nat.ceil (c ^ ((J ℓ).1 + 1)))).card : ℝ) := by
    dsimp only [box]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset,
      Nat.cast_mul, Nat.cast_prod]
    push_cast; rfl
  have hprod_le : (∏ ℓ : Fin (q - 1), ((Finset.Ico 1 (Nat.ceil (c ^ ((J ℓ).1 + 1)))).card : ℝ)) ≤
      ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      fun ℓ _ ↦ (card_ico_one_ceil_lt_pk (pow_pos hc _)).le
  exact (Nat.cast_le.mpr hcard_le).trans (hbox_card.trans_le
    (mul_le_mul_of_nonneg_left hprod_le (by positivity)))

/-- Gap-tuple view of the good $q$-query set $\mathsf{Good}_i$. -/
noncomputable def stdGoodGapTuples {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) : Finset (GapTuple (2 * m) q) := by
  classical
  exact Finset.univ.filter fun T' : GapTuple (2 * m) q ↦
    (⟨T'.toFinset, T'.card_toFinset⟩ : {Q : Finset (Fin (2 * m)) // Q.card = q}) ∈
      stdGoodSet C q ε i

theorem mem_stdGoodGapTuples_iff {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (T' : GapTuple (2 * m) q) :
    T' ∈ stdGoodGapTuples C q ε i ↔
      (⟨T'.toFinset, T'.card_toFinset⟩ : {Q : Finset (Fin (2 * m)) // Q.card = q}) ∈
        stdGoodSet C q ε i := by
  classical
  simp [stdGoodGapTuples]

/-- Subcube density constant $\gamma = \varepsilon / (256 c^2 / \delta)^q$
(`nonlinear-general.tex:12`). -/
noncomputable def oblGamma (q : ℕ) (δ ε : ℝ) : ℝ :=
  ε / (256 * (genGapConst q ε) ^ 2 / δ) ^ q

theorem oblGamma_def (q : ℕ) (δ ε : ℝ) :
    oblGamma q δ ε = ε / (256 * (genGapConst q ε) ^ 2 / δ) ^ q := by
  rfl

theorem oblGamma_pos {q : ℕ} (hq : 3 ≤ q) {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    0 < oblGamma q δ ε := by
  have hc : 1 < genGapConst q ε := one_lt_genGapConst hq hε0 hε1
  rw [oblGamma_def]; positivity

/-- Codeword-length threshold guaranteeing `badDelProb m δ (oblDelPMF m δ _ _) ≤ η` for
`0 < δ ≤ 1 / 2` (completely independent of `q`). -/
noncomputable def oblBadProbThresh (δ η : ℝ) : ℕ :=
  Nat.ceil (8 * Real.log (2 / η) / δ ^ 2)

theorem oblBadProbThresh_def (δ η : ℝ) :
    oblBadProbThresh δ η = Nat.ceil (8 * Real.log (2 / η) / δ ^ 2) := by
  rfl

theorem oblBadProbThresh_anti {δ η₁ η₂ : ℝ} (hη1 : 0 < η₁) (hη : η₁ ≤ η₂) :
    oblBadProbThresh δ η₂ ≤ oblBadProbThresh δ η₁ := by
  have hη2 : 0 < η₂ := hη1.trans_le hη
  have hlog : Real.log (2 / η₂) ≤ Real.log (2 / η₁) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hη1 hη)
  rw [oblBadProbThresh_def, oblBadProbThresh_def]
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ))

theorem badDelProb_oblDelPMF_le_of_ge {m : ℕ} {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hη : 0 < η) (hm : oblBadProbThresh δ η ≤ m) :
    badDelProb m δ (oblDelPMF m δ hδ0.le (by linarith)) ≤ η := by
  have hbad := badDelProb_oblDelPMF_le (m := m) hδ0.le (by linarith : δ ≤ 4 / 5)
  have hexp_cmp : -(1 - 5 * δ / 4) ^ 2 * (m : ℝ) ≤ -δ ^ 2 * (m : ℝ) / 8 := by
    have h38 : (3 / 8 : ℝ) ≤ 1 - 5 * δ / 4 := by linarith
    have hsq1 : (9 / 64 : ℝ) ≤ (1 - 5 * δ / 4) ^ 2 := by nlinarith
    have hsq2 : δ ^ 2 / 8 ≤ 1 / 32 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hbad2 : badDelProb m δ (oblDelPMF m δ hδ0.le (by linarith)) ≤
      2 * Real.exp (-δ ^ 2 * (m : ℝ) / 8) := by
    linarith [Real.exp_le_exp.mpr hexp_cmp]
  by_cases hη2 : 2 ≤ η
  · have hexp1 : Real.exp (-δ ^ 2 * (m : ℝ) / 8) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg δ, show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    linarith
  · have hm_le : 8 * Real.log (2 / η) / δ ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have hm_mul : 8 * Real.log (2 / η) ≤ δ ^ 2 * (m : ℝ) := by
      rwa [div_le_iff₀ (sq_pos_of_pos hδ0), mul_comm (m : ℝ) (δ ^ 2)] at hm_le
    have hlog_eq : -Real.log (2 / η) = Real.log (η / 2) := by
      rw [Real.log_div (by norm_num) hη.ne', Real.log_div hη.ne' (by norm_num)]; ring
    have hexp_le : Real.exp (-δ ^ 2 * (m : ℝ) / 8) ≤ η / 2 :=
      (Real.exp_le_exp.mpr (by rw [← hlog_eq]; linarith)).trans_eq (Real.exp_log (by positivity))
    linarith

/-! ### Claim 8 (`clm:fraction-generalized`) and Claim 9 (`clm:GJ-ub`) -/

private theorem filter_ge_one_card_pk (q : ℕ) :
    (Finset.univ.filter fun ℓ : Fin (q - 1) ↦ 1 ≤ ℓ.1).card = q - 2 :=
  (Finset.card_bij (fun ℓ _ ↦ ℓ.1 - 1)
    (fun ℓ hℓ ↦ Finset.mem_range.mpr (by
      have h1 := (Finset.mem_filter.mp hℓ).2; have h2 := ℓ.2; omega))
    (fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2; omega))
    (fun r hr ↦ ⟨⟨r + 1, by have := Finset.mem_range.mp hr; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_succ (Nat.zero_le r)⟩,
      Nat.add_sub_cancel r 1⟩)).trans
    (Finset.card_range (q - 2))

private theorem exists_rule_hit_ge_pk {n m q : ℕ} {hqm : q ≤ m} {ε : ℝ}
    (C : (Fin n → Bool) → (Fin m → Bool)) (i : Fin n)
    (Ddist : PMF (Finset (Fin (2 * m)))) (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    (hhit : 5 * ε / 4 ≤ delHitProb C hqm ε i Ddist μDec) :
    ∃ r : NonAdaptiveRule Bool Bool m q, 5 * ε / 4 ≤ ∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
      else 0 := by
  classical
  let instFin : Fintype (NonAdaptiveRule Bool Bool m q) :=
    @Fintype.ofFinite _ nonAdaptiveRule_finite_pk
  have hsum_mu : (∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal) = 1 := by
    have hts := μDec.tsum_coe; rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ ↦ μDec.apply_ne_top r), hts, ENNReal.toReal_one]
  let ruleHit (r : NonAdaptiveRule Bool Bool m q) : ℝ :=
    ∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
      if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0 else 0
  have hdel_rew : delHitProb C hqm ε i Ddist μDec =
      ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal * ruleHit r := by
    rw [delHitProb_eq_sum_rule]
    have hterm : ∀ D : Finset (Fin (2 * m)),
        (Ddist D).toReal * (if hD : D.card ≤ m then
          ∑' r : NonAdaptiveRule Bool Bool m q,
            if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0
          else 0) =
        ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal * if hD : D.card ≤ m then
          if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
          else 0 := fun D ↦ by
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
      · simp [hD]
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  by_contra hnot; push Not at hnot
  rcases μDec.support_nonempty with ⟨r₀, hr₀⟩
  have hlt := Finset.sum_lt_sum
    (fun r _ ↦ mul_le_mul_of_nonneg_left (hnot r).le ENNReal.toReal_nonneg)
    ⟨r₀, Finset.mem_univ r₀,
      mul_lt_mul_of_pos_left (hnot r₀) (ENNReal.toReal_pos hr₀ (μDec.apply_ne_top r₀))⟩
  rw [← Finset.sum_mul, hsum_mu, one_mul, ← hdel_rew] at hlt
  linarith

/-- **Claim 8** (`\label{clm:fraction-generalized}`, `nonlinear-general.tex:11-44`):
whenever `dec` hits `stdGoodSet C q ε i` under `oblDelPMF` with probability at least `5 * ε / 4`,
there exists a non-empty subcube `gapSubcube m q (genGapConst q ε) J` whose intersection with
`stdGoodGapTuples C q ε i` has size at least
`oblGamma q δ ε * |P_J| / (Real.logb 2 m + 2) ^ (q - 2)`. -/
theorem claim_fraction_generalized_of_delHitProb {n m q : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hqm : q ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool)) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    (hhit : 5 * ε / 4 ≤ delHitProb C hqm ε i (oblDelPMF m δ hδ0.le hδ1) μDec) :
    ∃ J : Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε)),
      (gapSubcube m q (genGapConst q ε) J).Nonempty ∧
      oblGamma q δ ε * ((gapSubcube m q (genGapConst q ε) J).card : ℝ) /
          (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
        ((gapSubcube m q (genGapConst q ε) J ∩ stdGoodGapTuples C q ε i).card : ℝ) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := by omega
  let Ddist := oblDelPMF m δ hδ0.le hδ1
  let c := genGapConst q ε
  have hc4 : 4 < c := four_lt_genGapConst hq hε0 hε1
  have hc1 : 1 < c := one_lt_genGapConst hq hε0 hε1
  have hlog2m_pos : 0 < Real.logb 2 (m : ℝ) + 2 :=
    by have : 0 ≤ Real.logb 2 (m : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm1)) (Real.log_pos (by norm_num)).le; linarith
  obtain ⟨r, hr⟩ := exists_rule_hit_ge_pk C i Ddist μDec hhit
  let T : GapTuple m q :=
    (gapTupleEquivFinset hq1).symm
      ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩
  have hgood_iff : ∀ (D : Finset (Fin (2 * m))) (hD : D.card ≤ m),
      liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i ↔
        liftGapTuple hq1 D hD T ∈ stdGoodGapTuples C q ε i := fun D hD ↦ by
    rw [mem_stdGoodGapTuples_iff]
    have hset : (liftRuleQueries hqm D hD r).1 = (liftGapTuple hq1 D hD T).toFinset :=
      (liftRuleQueries_eq_iff_mapsToGapTuple hq1 hqm D hD r (liftGapTuple hq1 D hD T)).mpr
        (mapsToGapTuple_liftGapTuple hq1 D hD T)
    have hsub : liftRuleQueries hqm D hD r =
        ⟨(liftGapTuple hq1 D hD T).toFinset, (liftGapTuple hq1 D hD T).card_toFinset⟩ :=
      Subtype.ext hset
    rw [hsub]
  let A : Finset (GapTuple (2 * m) q) :=
    (stdGoodGapTuples C q ε i).filter fun T' : GapTuple (2 * m) q ↦
      ∀ ℓ : Fin (q - 1), (T.gaps ℓ : ℝ) ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) ≤ c * (T.gaps ℓ : ℝ)
  have hgap_ge : ∀ (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (ℓ : Fin (q - 1)),
      T.gaps ℓ ≤ (liftGapTuple hq1 D hD T).gaps ℓ := fun D hD ℓ ↦ by
    rw [liftGapTuple_gaps hq1 D hD T ℓ]; exact Nat.le_add_right _ _
  have hgap_tail : (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then if ∃ ℓ : Fin (q - 1),
          c * (T.gaps ℓ : ℝ) < ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) then (Ddist D).toReal else 0
      else 0) ≤ ε :=
    genDelPMF_prob_exists_gap_gt_le (oblBlockSizes m) (oblHeights m) (oblHeights_nonneg m)
      (sum_oblHeights_le m) hδ0.le hδ1 hq hε0 hε1 T
  have hA_prob : ε / 4 ≤ ∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftGapTuple hq1 D hD T ∈ A then (Ddist D).toReal else 0 else 0 := by
    have hsplit : (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
          if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
          else 0) ≤
        (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
          if liftGapTuple hq1 D hD T ∈ A then (Ddist D).toReal else 0 else 0) +
        (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then if ∃ ℓ : Fin (q - 1),
          c * (T.gaps ℓ : ℝ) < ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) then (Ddist D).toReal else 0
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D _ ↦ ?_
      have hnn : 0 ≤ (Ddist D).toReal := ENNReal.toReal_nonneg
      by_cases hD : D.card ≤ m
      · have hg := hgood_iff D hD
        by_cases hA : liftGapTuple hq1 D hD T ∈ A
        · have hrg : liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i :=
            hg.mpr (Finset.mem_filter.mp hA).1
          simp only [hD, ↓reduceDIte, hrg, ↓reduceIte, hA]
          exact le_add_of_nonneg_right (by split_ifs <;> [exact hnn; exact le_rfl])
        · by_cases hrg : liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i
          · have hex : ∃ ℓ : Fin (q - 1),
                c * (T.gaps ℓ : ℝ) < ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) := by
              by_contra hnot; push Not at hnot
              exact hA (Finset.mem_filter.mpr
                ⟨hg.mp hrg, fun ℓ ↦ ⟨by exact_mod_cast hgap_ge D hD ℓ, hnot ℓ⟩⟩)
            simp only [hD, ↓reduceDIte, hrg, ↓reduceIte, hA, hex, zero_add, le_rfl]
          · simp only [hD, ↓reduceDIte, hrg, ↓reduceIte]
            exact add_nonneg (by split_ifs <;> [exact hnn; exact le_rfl])
              (by split_ifs <;> [exact hnn; exact le_rfl])
      · simp [hD]
    linarith
  let F1 : Finset (Fin (q - 1)) := Finset.univ.filter fun ℓ : Fin (q - 1) ↦ 1 ≤ ℓ.1
  let Dprod : ℝ := ∏ ℓ : Fin (q - 1), (T.gaps ℓ : ℝ)
  have hDprod_pos : 0 < Dprod := Finset.prod_pos fun ℓ _ ↦ Nat.cast_pos.mpr (T.gaps_pos ℓ)
  have hprod_eq :
      ((32 / δ) ^ q / ((m : ℝ) * (T.gaps ⟨0, by omega⟩ : ℝ))) *
          ∏ ℓ ∈ F1, (4 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps ℓ : ℝ)) =
        (32 / δ) ^ q * 4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) / ((m : ℝ) * Dprod) := by
    have hF1 : (∏ ℓ ∈ F1, (4 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps ℓ : ℝ))) =
        (4 * (Real.logb 2 (m : ℝ) + 2)) ^ (q - 2) * ∏ ℓ ∈ F1, (T.gaps ℓ : ℝ)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, filter_ge_one_card_pk]
    have h0_not : (⟨0, by omega⟩ : Fin (q - 1)) ∉ F1 := by simp [F1]
    have hun : insert (⟨0, by omega⟩ : Fin (q - 1)) F1 = Finset.univ := by
      ext ℓ; simp only [Finset.mem_insert, F1, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, iff_true]; omega
    have hinv : (T.gaps ⟨0, by omega⟩ : ℝ)⁻¹ * ∏ ℓ ∈ F1, (T.gaps ℓ : ℝ)⁻¹ = Dprod⁻¹ := by
      dsimp only [Dprod]
      rw [← hun, Finset.prod_insert h0_not, mul_inv, Finset.prod_inv_distrib]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
    have hD_ne : Dprod ≠ 0 := hDprod_pos.ne'
    rw [hF1, mul_pow, div_eq_mul_inv, mul_inv]
    calc ((32 / δ) ^ q * ((m : ℝ)⁻¹ * (T.gaps ⟨0, by omega⟩ : ℝ)⁻¹)) *
          ((4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)) * ∏ ℓ ∈ F1, (T.gaps ℓ : ℝ)⁻¹)
        = (32 / δ) ^ q * 4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) *
            ((m : ℝ)⁻¹ * ((T.gaps ⟨0, by omega⟩ : ℝ)⁻¹ * ∏ ℓ ∈ F1, (T.gaps ℓ : ℝ)⁻¹)) := by ring
      _ = _ := by rw [hinv]; field_simp [hm_ne, hD_ne]
  have hA_sum : (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
        if liftGapTuple hq1 D hD T ∈ A then (Ddist D).toReal else 0 else 0) ≤
      (A.card : ℝ) * ((32 / δ) ^ q * 4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) /
        ((m : ℝ) * Dprod)) := by
    have heq : (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
          if liftGapTuple hq1 D hD T ∈ A then (Ddist D).toReal else 0 else 0) =
        ∑ T' ∈ A, ∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
          if liftGapTuple hq1 D hD T = T' then (Ddist D).toReal else 0 else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun D _ ↦ ?_
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte]
        by_cases hmem : liftGapTuple hq1 D hD T ∈ A
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
            Finset.sum_eq_single (liftGapTuple hq1 D hD T)
              (fun _ _ hne ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm)))
              (fun hn ↦ False.elim (hn hmem)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))]
          exact (Finset.sum_eq_zero fun T' hT' ↦
            ite_eq_right_iff.mpr fun (h : liftGapTuple hq1 D hD T = T') ↦
              False.elim (hmem (h ▸ hT'))).symm
      · simp [hD]
    rw [heq]
    calc ∑ T' ∈ A, ∑ D : Finset (Fin (2 * m)), (if hD : D.card ≤ m then
            if liftGapTuple hq1 D hD T = T' then (Ddist D).toReal else 0 else 0)
        ≤ ∑ T' ∈ A, ∑ D : Finset (Fin (2 * m)),
            if MapsToGapTuple D T T' then (Ddist D).toReal else 0 := by
          refine Finset.sum_le_sum fun T' _ ↦ Finset.sum_le_sum fun D _ ↦ ?_
          by_cases hD : D.card ≤ m
          · simp only [hD, ↓reduceDIte]
            by_cases hT' : liftGapTuple hq1 D hD T = T'
            · simp [hT', hT' ▸ mapsToGapTuple_liftGapTuple hq1 D hD T]
            · simp only [hT', ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          · simp only [hD, ↓reduceDIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      _ ≤ ∑ _T' ∈ A, ((32 / δ) ^ q / ((m : ℝ) * (T.gaps ⟨0, by omega⟩ : ℝ))) *
            ∏ ℓ ∈ F1, (4 * (Real.logb 2 (m : ℝ) + 2) / (T.gaps ℓ : ℝ)) :=
          Finset.sum_le_sum fun T' _ ↦ oblDelPMF_mapsToGapTuple_le hm1 (by omega) hδ0 hδ1 T T'
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hprod_eq]
  have hA_card :
      ε * (m : ℝ) * Dprod /
          (4 * (32 / δ) ^ q * 4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)) ≤
        (A.card : ℝ) := by
    have hden_pos : 0 < 4 * (32 / δ) ^ q * 4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) := by
      positivity
    rw [div_le_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_right (hA_prob.trans hA_sum)
      (by positivity : 0 ≤ 4 * ((m : ℝ) * Dprod))
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
    have hD_ne : Dprod ≠ 0 := hDprod_pos.ne'
    field_simp [hm_ne, hD_ne] at h1; linarith
  have hA_pos : 0 < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA_card
  let t := genNumStrips m c
  have h2m_pow : 2 * (m : ℝ) ≤ c ^ t := two_mul_le_pow_genNumStrips hm1 hc1
  have hj'_ex : ∀ ℓ : Fin (q - 1),
      ∃ j : ℕ, j < t ∧ c ^ j ≤ (T.gaps ℓ : ℝ) ∧ (T.gaps ℓ : ℝ) < c ^ (j + 1) := fun ℓ ↦ by
    have hlt_m : T.gaps ℓ < m := lt_of_le_of_lt
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans
        (Nat.le_add_left _ T.start)) T.last_lt
    have hlt_pow : (T.gaps ℓ : ℝ) < c ^ t :=
      (by exact_mod_cast hlt_m : (T.gaps ℓ : ℝ) < (m : ℝ)).trans_le
        (by linarith [show (0 : ℝ) < (m : ℝ) by positivity]) |>.trans_le h2m_pow
    exact exists_strip_index_of_lt_pow_pk (by exact_mod_cast T.gaps_pos ℓ) hlt_pow
  let j' (ℓ : Fin (q - 1)) : ℕ := Classical.choose (hj'_ex ℓ)
  have hj'_spec (ℓ : Fin (q - 1)) := Classical.choose_spec (hj'_ex ℓ)
  let S_idx : Finset (Fin (q - 1) → Fin t) :=
    Finset.univ.filter fun J ↦ ∀ ℓ : Fin (q - 1), (J ℓ).1 = j' ℓ ∨ (J ℓ).1 = j' ℓ + 1
  have hS_ne : S_idx.Nonempty :=
    ⟨fun ℓ ↦ ⟨j' ℓ, (hj'_spec ℓ).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Or.inl rfl⟩⟩
  have hS_card : S_idx.card ≤ 2 ^ (q - 1) := by
    let enc (J : Fin (q - 1) → Fin t) : Fin (q - 1) → Bool := fun ℓ ↦ decide ((J ℓ).1 = j' ℓ)
    have hinj : Set.InjOn enc (S_idx : Set (Fin (q - 1) → Fin t)) := fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hJ₁ hJ₂
      funext ℓ; apply Fin.ext
      have hℓ := congrArg (fun f ↦ f ℓ) heq; dsimp only [enc] at hℓ
      rcases hJ₁.2 ℓ with h1 | h1 <;> rcases hJ₂.2 ℓ with h2 | h2 <;>
        [exact h1.trans h2.symm; (rw [h1, h2] at hℓ; simp at hℓ);
         (rw [h1, h2] at hℓ; simp at hℓ); exact h1.trans h2.symm]
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (by simp))
  have hA_cov : ∀ T' ∈ A, ∃ J ∈ S_idx, T' ∈ gapSubcube m q c J ∩ stdGoodGapTuples C q ε i :=
    fun T' hT' ↦ by
      rw [Finset.mem_filter] at hT'
      have hcoord : ∀ ℓ : Fin (q - 1), ∃ j : Fin t, (j.1 = j' ℓ ∨ j.1 = j' ℓ + 1) ∧
          c ^ j.1 ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) < c ^ (j.1 + 1) := fun ℓ ↦ by
        have hgap_lt_2m : (T'.gaps ℓ : ℝ) < 2 * (m : ℝ) := by
          exact_mod_cast lt_of_le_of_lt
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans
              (Nat.le_add_left _ T'.start)) T'.last_lt
        by_cases hsmall : (T'.gaps ℓ : ℝ) < c ^ (j' ℓ + 1)
        · exact ⟨⟨j' ℓ, (hj'_spec ℓ).1⟩, Or.inl rfl, (hj'_spec ℓ).2.1.trans (hT'.2 ℓ).1, hsmall⟩
        · have hge := not_lt.mp hsmall
          have hj1 := (pow_lt_pow_iff_right₀ hc1).mp (hge.trans_lt (hgap_lt_2m.trans_le h2m_pow))
          have hlt2 : (T'.gaps ℓ : ℝ) < c ^ (j' ℓ + 1 + 1) :=
            (hT'.2 ℓ).2.trans_lt
              ((mul_lt_mul_of_pos_left (hj'_spec ℓ).2.2 (by linarith)).trans_eq (by ring))
          exact ⟨⟨j' ℓ + 1, hj1⟩, Or.inr rfl, hge, hlt2⟩
      refine ⟨fun ℓ ↦ Classical.choose (hcoord ℓ), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun ℓ ↦ (Classical.choose_spec (hcoord ℓ)).1⟩,
        Finset.mem_inter.mpr ⟨(mem_gapSubcube_iff).mpr fun ℓ ↦
          (Classical.choose_spec (hcoord ℓ)).2, hT'.1⟩⟩
  have hsum_A : (A.card : ℝ) ≤
      ∑ J ∈ S_idx, ((gapSubcube m q c J ∩ stdGoodGapTuples C q ε i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (fun T' hT' ↦
      Finset.mem_biUnion.mpr (hA_cov T' hT'))).trans Finset.card_biUnion_le
  have hex_J : ∃ J ∈ S_idx, (A.card : ℝ) / (2 : ℝ) ^ (q - 1) ≤
      ((gapSubcube m q c J ∩ stdGoodGapTuples C q ε i).card : ℝ) := by
    by_contra hnot; push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hS_ne hnot; rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle2 : (S_idx.card : ℝ) * ((A.card : ℝ) / (2 : ℝ) ^ (q - 1)) ≤ (A.card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    linarith
  obtain ⟨J, hJS, hJ_card⟩ := hex_J
  have hJ_ne : (gapSubcube m q c J).Nonempty := by
    have hpos : 0 < (gapSubcube m q c J ∩ stdGoodGapTuples C q ε i).card := by
      exact_mod_cast lt_of_lt_of_le (div_pos hA_pos (by positivity)) hJ_card
    exact (Finset.card_pos.mp hpos).mono Finset.inter_subset_left
  have hPJ_ub : ((gapSubcube m q c J).card : ℝ) ≤ 2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * Dprod := by
    have hprod_le : (∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1)) ≤ (c ^ 2) ^ (q - 1) * Dprod := by
      have hpt : ∀ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) ≤ c ^ 2 * (T.gaps ℓ : ℝ) := fun ℓ ↦ by
        have hle : (J ℓ).1 + 1 ≤ j' ℓ + 2 := by
          rcases (Finset.mem_filter.mp hJS).2 ℓ with h | h <;> omega
        exact (pow_le_pow_right₀ hc1.le hle).trans_eq (by ring) |>.trans
          (mul_le_mul_of_nonneg_left (hj'_spec ℓ).2.1 (by positivity))
      calc ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1)
          ≤ ∏ ℓ : Fin (q - 1), (c ^ 2 * (T.gaps ℓ : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ℓ _ ↦ hpt ℓ
        _ = (c ^ 2) ^ (q - 1) * Dprod := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (card_gapSubcube_le (by linarith) J).trans
      (mul_le_mul_of_nonneg_left hprod_le (by positivity)) |>.trans_eq (by ring)
  have hconst_cmp :
      2 * (4 * (32 / δ) ^ q * 4 ^ (q - 2) * (2 : ℝ) ^ (q - 1)) ≤ (256 / δ) ^ q * c ^ 2 := by
    have h1 : (4 : ℝ) ^ (q - 2) ≤ 4 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 4 * (32 / δ) ^ q * 4 ^ (q - 2) * (2 : ℝ) ^ (q - 1) ≤ 4 * (256 / δ) ^ q := by
      calc 4 * (32 / δ) ^ q * 4 ^ (q - 2) * (2 : ℝ) ^ (q - 1)
          ≤ 4 * (32 / δ) ^ q * (4 : ℝ) ^ q * (2 : ℝ) ^ q :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (by positivity) (by positivity)
        _ = 4 * ((32 / δ) * 4 * 2) ^ q := by rw [mul_pow, mul_pow]; ring
        _ = 4 * (256 / δ) ^ q := by ring_nf
    have hcsq : (16 : ℝ) ≤ c ^ 2 := by nlinarith only [hc4]
    calc 2 * (4 * (32 / δ) ^ q * 4 ^ (q - 2) * (2 : ℝ) ^ (q - 1)) ≤ 16 * (256 / δ) ^ q := by
          linarith [show (0 : ℝ) ≤ (256 / δ) ^ q by positivity]
      _ ≤ c ^ 2 * (256 / δ) ^ q := mul_le_mul_of_nonneg_right hcsq (by positivity)
      _ = (256 / δ) ^ q * c ^ 2 := mul_comm _ _
  have hgamma_le :
      oblGamma q δ ε * ((gapSubcube m q c J).card : ℝ) / (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
        (A.card : ℝ) / (2 : ℝ) ^ (q - 1) := by
    have hγ_nn : 0 ≤ oblGamma q δ ε := (oblGamma_pos hq hδ0 hε0 hε1).le
    have hLpow_pos : 0 < (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) := by positivity
    have hc2 : (c ^ 2) ^ q = c ^ 2 * (c ^ 2) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by omega]
      rw [pow_add, pow_one]
    have hsplit : (256 * c ^ 2 / δ) ^ q = ((256 / δ) ^ q * c ^ 2) * (c ^ 2) ^ (q - 1) := by
      rw [show 256 * c ^ 2 / δ = (256 / δ) * c ^ 2 by ring, mul_pow, hc2]; ring
    have hfrac : 2 / ((256 / δ) ^ q * c ^ 2) ≤
        1 / (4 * (32 / δ) ^ q * 4 ^ (q - 2) * (2 : ℝ) ^ (q - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hL_ne : (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≠ 0 := hLpow_pos.ne'
    have hc2q_ne : (c ^ 2) ^ (q - 1) ≠ 0 := by positivity
    have h32_ne : (32 / δ) ^ q ≠ 0 := by positivity
    have h4_ne : (4 : ℝ) ^ (q - 2) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ (q - 1) ≠ 0 := by positivity
    calc oblGamma q δ ε * ((gapSubcube m q c J).card : ℝ) / (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)
        ≤ oblGamma q δ ε * (2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * Dprod) /
            (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPJ_ub hγ_nn) hLpow_pos.le
      _ = (ε * (m : ℝ) * Dprod / (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)) *
            (2 / ((256 / δ) ^ q * c ^ 2)) := by
          dsimp only [oblGamma]
          rw [hsplit]
          simp_rw [div_eq_mul_inv]
          rw [mul_inv]
          calc (ε * (((256 / δ) ^ q * c ^ 2)⁻¹ * ((c ^ 2) ^ (q - 1))⁻¹)) *
                (2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * Dprod) *
                ((Real.logb 2 (m : ℝ) + 2) ^ (q - 2))⁻¹
              = (ε * (m : ℝ) * Dprod * ((Real.logb 2 (m : ℝ) + 2) ^ (q - 2))⁻¹) *
                  (2 * ((256 / δ) ^ q * c ^ 2)⁻¹) *
                  ((c ^ 2) ^ (q - 1) * ((c ^ 2) ^ (q - 1))⁻¹) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hc2q_ne, mul_one, div_eq_mul_inv]
      _ ≤ (ε * (m : ℝ) * Dprod / (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)) *
            (1 / (4 * (32 / δ) ^ q * 4 ^ (q - 2) * (2 : ℝ) ^ (q - 1))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (ε * (m : ℝ) * Dprod /
            (4 * (32 / δ) ^ q * 4 ^ (q - 2) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2))) /
            (2 : ℝ) ^ (q - 1) := by field_simp [hL_ne, h32_ne, h4_ne, h2_ne]
      _ ≤ (A.card : ℝ) / (2 : ℝ) ^ (q - 1) := div_le_div_of_nonneg_right hA_card (by positivity)
  exact ⟨J, hJ_ne, hgamma_le.trans hJ_card⟩

/-- **Claim 8** instantiated for non-adaptive public-key `(q, δ, ε)` insdel LDCs when
`oblBadProbThresh δ (ε / 4) ≤ m`. -/
theorem claim_fraction_generalized_of_isNonAdaptiveInsdelLDC {n m q : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hqm : q ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : oblBadProbThresh δ (ε / 4) ≤ m)
    {C : (Fin n → Bool) → (Fin m → Bool)} {Dec : NonAdaptiveDecoder Bool Bool n q}
    (hDec : ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → Bool),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε)
    (i : Fin n) :
    ∃ J : Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε)),
      (gapSubcube m q (genGapConst q ε) J).Nonempty ∧
      oblGamma q δ ε * ((gapSubcube m q (genGapConst q ε) J).card : ℝ) /
          (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
        ((gapSubcube m q (genGapConst q ε) J ∩ stdGoodGapTuples C q ε i).card : ℝ) := by
  have hbad := badDelProb_oblDelPMF_le_of_ge hδ0 hδ1 (by linarith : 0 < ε / 4) hm_bad
  have hgood : 1 - ε / 4 ≤ goodDelProb m δ (oblDelPMF m δ hδ0.le (by linarith)) := by
    rw [← one_sub_badDelProb_eq_goodDelProb]; linarith
  have hhit := prob_hit_goodSet_of_isNonAdaptiveInsdelLDC hDec hqm hε0
    (oblDelPMF m δ hδ0.le (by linarith)) hgood i
  exact claim_fraction_generalized_of_delHitProb hq hqm hδ0 (by linarith) hε0 hε1 C i (Dec m i)
    ((by nlinarith only [hε0, hε1] : 5 * ε / 4 ≤ (3 * ε / 2) * (1 - ε / 4)).trans hhit)

/-- **Claim 8** instantiated for non-adaptive private-key `(q, δ, ε)` insdel LDCs when
`μ_err ≤ ε / 16` and `oblBadProbThresh δ (ε / 32) ≤ m`. -/
theorem claim_fraction_generalized_of_privKey {Key : Type*} {n m q : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hqm : q ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / 16) (hm_bad : oblBadProbThresh δ (ε / 32) ≤ m)
    {S : NonAdaptivePrivKeyScheme Key Bool n m q}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    ∃ R : Key, ∀ i : Fin n,
      ∃ J : Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε)),
        (gapSubcube m q (genGapConst q ε) J).Nonempty ∧
        oblGamma q δ ε * ((gapSubcube m q (genGapConst q ε) J).card : ℝ) /
            (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
          ((gapSubcube m q (genGapConst q ε) J ∩ stdGoodGapTuples (S.enc R) q ε i).card : ℝ) := by
  have hbad := badDelProb_oblDelPMF_le_of_ge hδ0 hδ1 (by linarith : 0 < ε / 32) hm_bad
  obtain ⟨R, hR⟩ := exists_key_hit_goodSet_of_privKey hS hqm hε0 hε1
    (oblDelPMF m δ hδ0.le (by linarith)) hbad
  exact ⟨R, fun i ↦ claim_fraction_generalized_of_delHitProb hq hqm hδ0 (by linarith) hε0 hε1
    (S.enc R) i (S.dec R m i) (by linarith [hR i])⟩

/-- **Claim 8** instantiated for non-adaptive `(q, ε)` channel-on-average LDCs under
`obliviousDelChannel (oblDelPMF m δ _ _)` when `oblBadProbThresh δ (ε / 8) ≤ m`. -/
theorem claim_fraction_generalized_of_channel {n m q : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hqm : q ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : oblBadProbThresh δ (ε / 8) ≤ m)
    {C : (Fin n → Bool) → (Fin m → Bool)} {Dec : NonAdaptiveDecoder Bool Bool n q}
    (hDec : ∀ i : Fin n,
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (obliviousDelChannel (oblDelPMF m δ hδ0.le (by linarith)) (C x) y).toReal *
          nonAdaptiveDecProb (Dec m i) y (x i) ≥ 1 / 2 + ε)
    (i : Fin n) :
    ∃ J : Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε)),
      (gapSubcube m q (genGapConst q ε) J).Nonempty ∧
      oblGamma q δ ε * ((gapSubcube m q (genGapConst q ε) J).card : ℝ) /
          (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
        ((gapSubcube m q (genGapConst q ε) J ∩ stdGoodGapTuples C q ε i).card : ℝ) := by
  have hbad := badDelProb_oblDelPMF_le_of_ge hδ0 hδ1 (by linarith : 0 < ε / 8) hm_bad
  have hhit := prob_hit_goodSet_of_channel (oblDelPMF m δ hδ0.le (by linarith)) hDec hqm hε0 hbad i
  exact claim_fraction_generalized_of_delHitProb hq hqm hδ0 (by linarith) hε0 hε1 C i (Dec m i)
    ((by linarith : 5 * ε / 4 ≤ 3 * ε / 2 - 2 * (ε / 8)).trans hhit)

/-- **Claim 9** (`\label{clm:GJ-ub}`, `nonlinear-general.tex:55-72`):
for any assignment `JOf : Fin n → Fin (q - 1) → Fin t` satisfying Claim 8's density condition,
each fiber `G_J = {i | JOf i = J}` satisfies
`|G_J| ≤ q * (log₂ m + 2) ^ (q - 2) / (oblGamma q δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)))`. -/
theorem claim_GJ_ub {n m q : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool))
    (JOf : Fin n → (Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε))))
    (hJOf : ∀ i : Fin n,
      (gapSubcube m q (genGapConst q ε) (JOf i)).Nonempty ∧
      oblGamma q δ ε * ((gapSubcube m q (genGapConst q ε) (JOf i)).card : ℝ) /
          (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
        ((gapSubcube m q (genGapConst q ε) (JOf i) ∩ stdGoodGapTuples C q ε i).card : ℝ))
    (J : Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε))) :
    ((Finset.univ.filter fun i : Fin n ↦ JOf i = J).card : ℝ) ≤
      (q : ℝ) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) /
        (oblGamma q δ ε * (1 - binEntropy2 (1 / 2 + ε / 4))) := by
  classical
  let P_J := gapSubcube m q (genGapConst q ε) J
  let G_J := Finset.univ.filter fun i : Fin n ↦ JOf i = J
  have hγ_pos : 0 < oblGamma q δ ε := oblGamma_pos hq hδ0 hε0 hε1
  let H4 := 1 - binEntropy2 (1 / 2 + ε / 4)
  have hH4_pos : 0 < H4 :=
    one_sub_binEntropy2_half_add_pos (by linarith : 0 < ε / 4) (by linarith : ε / 4 ≤ 1 / 2)
  have hL_pos : 0 < Real.logb 2 (m : ℝ) + 2 := by
    have : 0 ≤ Real.logb 2 (m : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
    linarith
  by_cases hG_ne : G_J.Nonempty
  · rcases hG_ne with ⟨i₀, hi₀⟩
    have hPJ_ne : P_J.Nonempty := by
      have hne := (hJOf i₀).1; rwa [(Finset.mem_filter.mp hi₀).2] at hne
    have hPJ_pos : (0 : ℝ) < (P_J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hPJ_ne)
    have hlow : (G_J.card : ℝ) * (oblGamma q δ ε * (P_J.card : ℝ) /
        (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)) ≤
        ∑ i ∈ G_J, ((P_J ∩ stdGoodGapTuples C q ε i).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hs := (hJOf i).2; rwa [(Finset.mem_filter.mp hi).2] at hs
    have hswap : (∑ i ∈ G_J, ((P_J ∩ stdGoodGapTuples C q ε i).card : ℝ)) ≤
        ∑ T' ∈ P_J, ((stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩).card : ℝ) := by
      have hnat : ∑ i ∈ G_J, (P_J ∩ stdGoodGapTuples C q ε i).card ≤
          ∑ T' ∈ P_J, (stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩).card := by
        have h1 : ∀ i ∈ G_J, (P_J ∩ stdGoodGapTuples C q ε i).card =
            ∑ T' ∈ P_J, if T' ∈ stdGoodGapTuples C q ε i then 1 else 0 := fun i _ ↦ by
          rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_le_sum fun T' _ ↦ ?_
        have hsub : (∑ i ∈ G_J, if T' ∈ stdGoodGapTuples C q ε i then 1 else 0) =
            ∑ i ∈ G_J, if i ∈ stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩
              then 1 else 0 := Finset.sum_congr rfl fun i _ ↦ by
          by_cases h : T' ∈ stdGoodGapTuples C q ε i <;>
            [have h' := h; have h' := h] <;>
            (rw [mem_stdGoodGapTuples_iff, ← mem_heavyBitSet_iff] at h'; simp [h, h'])
        rw [hsub]
        exact (Finset.sum_le_sum_of_subset (Finset.subset_univ G_J)).trans_eq
          (by rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter])
      exact_mod_cast hnat
    have hup : (∑ T' ∈ P_J, ((stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩).card : ℝ)) ≤
        (P_J.card : ℝ) * ((q : ℝ) / H4) := by
      calc ∑ T' ∈ P_J, ((stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩).card : ℝ)
          ≤ ∑ _T' ∈ P_J, (q : ℝ) / H4 := Finset.sum_le_sum fun T' _ ↦ by
            simpa [H4] using card_stdHeavyBitSet_le C q hε0 ⟨T'.toFinset, T'.card_toFinset⟩
        _ = (P_J.card : ℝ) * ((q : ℝ) / H4) := by simp [nsmul_eq_mul]
    have hcomb : ((G_J.card : ℝ) * (oblGamma q δ ε / (Real.logb 2 (m : ℝ) + 2) ^ (q - 2))) *
        (P_J.card : ℝ) ≤ ((q : ℝ) / H4) * (P_J.card : ℝ) := by
      have hle := hlow.trans (hswap.trans hup)
      have hlhs : ((G_J.card : ℝ) * (oblGamma q δ ε / (Real.logb 2 (m : ℝ) + 2) ^ (q - 2))) *
          (P_J.card : ℝ) = (G_J.card : ℝ) * (oblGamma q δ ε * (P_J.card : ℝ) /
          (Real.logb 2 (m : ℝ) + 2) ^ (q - 2)) := by ring
      have hrhs : ((q : ℝ) / H4) * (P_J.card : ℝ) = (P_J.card : ℝ) * ((q : ℝ) / H4) := by ring
      linarith
    have hcancel := le_of_mul_le_mul_right hcomb hPJ_pos
    have hmul := mul_le_mul_of_nonneg_right hcancel
      (mul_nonneg hH4_pos.le (pow_pos hL_pos (q - 2)).le)
    have hH4_ne : H4 ≠ 0 := hH4_pos.ne'
    have hL_ne : (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≠ 0 := (pow_pos hL_pos (q - 2)).ne'
    change (G_J.card : ℝ) ≤ (q : ℝ) * (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) / (oblGamma q δ ε * H4)
    rw [le_div_iff₀ (mul_pos hγ_pos hH4_pos)]
    field_simp [hL_ne, hH4_ne] at hmul; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hG_ne
    change (G_J.card : ℝ) ≤ _
    rw [hG_ne, Finset.card_empty, Nat.cast_zero]; positivity

/-! ### Theorem 3, Part 2 (`thm:obliviousLBcombined`) -/

/-- Universal polynomial constant `C_obl = 32768` for Theorem 3 Part 2. -/
def oblPolyConst : ℝ :=
  32768

theorem oblPolyConst_def : oblPolyConst = 32768 := by
  rfl

theorem oblPolyConst_pos : 0 < oblPolyConst := by rw [oblPolyConst_def]; norm_num

/-- Universal exponential rate constant `c_obl = Real.log 2 / 32768` for Theorem 3 Part 2. -/
noncomputable def oblExpConst : ℝ :=
  Real.log 2 / 32768

theorem oblExpConst_def : oblExpConst = Real.log 2 / 32768 := by
  rfl

theorem oblExpConst_pos : 0 < oblExpConst :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

private theorem nat_le_two_pow_two_mul_sub_three {q : ℕ} (hq : 3 ≤ q) :
    (q : ℝ) ≤ (2 : ℝ) ^ (2 * q - 3) := by
  exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem two_mul_le_two_pow_two_mul_sub_three {q : ℕ} (hq : 3 ≤ q) :
    2 * (q : ℝ) ≤ (2 : ℝ) ^ (2 * q - 3) := by
  rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | hq4
  · norm_num
  · exact_mod_cast (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans_eq
      (pow_succ' 2 q).symm |>.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem three_eighths_le_log_two_sq : (3 / 8 : ℝ) ≤ (Real.log 2) ^ 2 := by
  have h := Real.log_two_gt_d9; nlinarith

private theorem one_sub_binEntropy2_quarter_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ 2 / 64 ≤ 1 - binEntropy2 (1 / 2 + ε / 4) := by
  have h := one_sub_binEntropy2_half_add_ge
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |ε / 4| ≤ 1 / 2)
  have h38 := three_eighths_le_log_two_sq; nlinarith [sq_nonneg ε]

private theorem one_sub_binEntropy2_ge_quarter_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ 2 / 4 ≤ 1 - binEntropy2 (1 / 2 + ε) := by
  have h := one_sub_binEntropy2_half_add_ge (abs_le.mpr ⟨by linarith, hε1⟩ : |ε| ≤ 1 / 2)
  have h38 := three_eighths_le_log_two_sq; nlinarith [sq_nonneg ε]

private theorem one_sub_binEntropy2_mul_le_self {n m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hnm : n ≤ m) :
    (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ) := by
  have hb2 : 0 ≤ binEntropy2 (1 / 2 + ε) := by
    rw [binEntropy2_def]
    exact div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith))
      (Real.log_pos (by norm_num)).le
  have hden1 : 1 - binEntropy2 (1 / 2 + ε) ≤ 1 := by linarith
  exact (mul_le_mul_of_nonneg_right hden1 (Nat.cast_nonneg n)).trans_eq (one_mul _) |>.trans
    (by exact_mod_cast hnm)

private theorem logb_two_add_two_ge_two (m : ℕ) : 2 ≤ Real.logb 2 (m : ℝ) + 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hnn : 0 ≤ Real.logb 2 (m : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
    linarith

private theorem one_lt_log_div_pk {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 < Real.log ((q : ℝ) / ε) := by
  have hc := four_lt_genGapConst hq hε0 hε1; rw [genGapConst_def] at hc; linarith

private theorem obliviousLB_of_claim {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool))
    (hclaim : ∀ i : Fin n,
      ∃ J : Fin (q - 1) → Fin (genNumStrips m (genGapConst q ε)),
        (gapSubcube m q (genGapConst q ε) J).Nonempty ∧
        oblGamma q δ ε * ((gapSubcube m q (genGapConst q ε) J).card : ℝ) /
            (Real.logb 2 (m : ℝ) + 2) ^ (q - 2) ≤
          ((gapSubcube m q (genGapConst q ε) J ∩ stdGoodGapTuples C q ε i).card : ℝ)) :
    (n : ℝ) ≤ (1 / ε ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)) ^
        (2 * q - 3) := by
  classical
  let c := genGapConst q ε
  let t := genNumStrips m c
  let L := Real.logb 2 (m : ℝ) + 2
  have hc2 : 2 < c := two_lt_genGapConst hq hε0 hε1
  have hlog_ge : 1 < Real.log ((q : ℝ) / ε) := one_lt_log_div_pk hq hε0 hε1
  have hL_ge2 : 2 ≤ L := logb_two_add_two_ge_two m
  have hγ_pos : 0 < oblGamma q δ ε := oblGamma_pos hq hδ0 hε0 hε1
  have hH4_pos : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) :=
    one_sub_binEntropy2_half_add_pos (by linarith : 0 < ε / 4) (by linarith : ε / 4 ≤ 1 / 2)
  let JOf : Fin n → (Fin (q - 1) → Fin t) := fun i ↦ Classical.choose (hclaim i)
  have hJOf := fun i ↦ Classical.choose_spec (hclaim i)
  have hsum_fib : (n : ℝ) =
      ∑ J : Fin (q - 1) → Fin t, ((Finset.univ.filter fun i : Fin n ↦ JOf i = J).card : ℝ) := by
    have hnat : (Finset.univ : Finset (Fin n)).card =
        ∑ J ∈ (Finset.univ : Finset (Fin (q - 1) → Fin t)),
          ((Finset.univ : Finset (Fin n)).filter fun i ↦ JOf i = J).card :=
      Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ (JOf i))
    simp only [Finset.card_univ, Fintype.card_fin] at hnat; exact_mod_cast hnat
  have hGJ_sum : (n : ℝ) ≤
      (t : ℝ) ^ (q - 1) * ((q : ℝ) * L ^ (q - 2) /
        (oblGamma q δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)))) := by
    calc (n : ℝ) = ∑ J, ((Finset.univ.filter fun i : Fin n ↦ JOf i = J).card : ℝ) := hsum_fib
      _ ≤ ∑ _J : Fin (q - 1) → Fin t,
            (q : ℝ) * L ^ (q - 2) / (oblGamma q δ ε * (1 - binEntropy2 (1 / 2 + ε / 4))) :=
          Finset.sum_le_sum fun J _ ↦ claim_GJ_ub hq hm hδ0 hε0 hε1 C JOf hJOf J
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have ht_le : (t : ℝ) ^ (q - 1) ≤ L ^ (q - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg t) (genNumStrips_le_logb_add_two hm hc2) _
  have hL_pow : L ^ (q - 1) * L ^ (q - 2) = L ^ (2 * q - 3) := by
    rw [← pow_add, show (q - 1) + (q - 2) = 2 * q - 3 by omega]
  let B0 : ℝ := 4096 * (Real.log ((q : ℝ) / ε)) ^ 2 / δ
  have hB0_ge1 : 1 ≤ B0 := by
    have hlog_sq : 1 ≤ (Real.log ((q : ℝ) / ε)) ^ 2 := by nlinarith
    have h1_le_invδ : 1 ≤ δ⁻¹ := by rw [← one_div, one_le_div hδ0]; linarith
    dsimp only [B0]; rw [div_eq_mul_inv]; nlinarith
  have hγ_inv : (oblGamma q δ ε)⁻¹ = B0 ^ q / ε := by
    rw [oblGamma_def, inv_div, genGapConst_def]
    rw [show 256 * (4 * Real.log ((q : ℝ) / ε)) ^ 2 / δ = B0 by dsimp only [B0]; ring]
  have hH4_inv : (1 - binEntropy2 (1 / 2 + ε / 4))⁻¹ ≤ 64 / ε ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hH4_pos]
    have hmul := mul_le_mul_of_nonneg_right (one_sub_binEntropy2_quarter_ge hε0 hε1)
      (by positivity : 0 ≤ 64 / ε ^ 2)
    have hεne : ε ≠ 0 := hε0.ne'
    exact (by field_simp [hεne]; exact le_rfl : 1 ≤ (ε ^ 2 / 64) * (64 / ε ^ 2)).trans hmul
  have hq_le_2p : (q : ℝ) ≤ (2 : ℝ) ^ (2 * q - 3) := nat_le_two_pow_two_mul_sub_three hq
  have h64_le_4p : (64 : ℝ) ≤ (4 : ℝ) ^ (2 * q - 3) :=
    (by norm_num : (64 : ℝ) = (4 : ℝ) ^ 3).le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ 2 * q - 3))
  have hB0_le : B0 ^ q ≤ B0 ^ (2 * q - 3) := pow_le_pow_right₀ hB0_ge1 (by omega : q ≤ 2 * q - 3)
  calc (n : ℝ)
      ≤ (t : ℝ) ^ (q - 1) * ((q : ℝ) * L ^ (q - 2) /
          (oblGamma q δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)))) := hGJ_sum
    _ ≤ L ^ (q - 1) * ((q : ℝ) * L ^ (q - 2) /
          (oblGamma q δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)))) :=
        mul_le_mul_of_nonneg_right ht_le (by positivity)
    _ = (q : ℝ) * (oblGamma q δ ε)⁻¹ * (1 - binEntropy2 (1 / 2 + ε / 4))⁻¹ * L ^ (2 * q - 3) := by
        rw [← hL_pow, div_eq_mul_inv, mul_inv]; ring
    _ ≤ (q : ℝ) * (B0 ^ q / ε) * (64 / ε ^ 2) * L ^ (2 * q - 3) := by
        rw [hγ_inv]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH4_inv (by positivity))
          (by positivity)
    _ = (1 / ε ^ 3) * ((q : ℝ) * 64 * B0 ^ q * L ^ (2 * q - 3)) := by ring
    _ ≤ (1 / ε ^ 3) *
          ((2 : ℝ) ^ (2 * q - 3) * (4 : ℝ) ^ (2 * q - 3) * B0 ^ (2 * q - 3) *
            L ^ (2 * q - 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hq_le_2p h64_le_4p (by positivity) (by positivity))
            hB0_le (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
        rw [← mul_pow, ← mul_pow, ← mul_pow, oblPolyConst_def]; dsimp only [B0, L]; ring_nf

private theorem obliviousLB_small_m {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q)
    (hm_lt : m < max q (oblBadProbThresh δ (ε / 32)))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hnm : (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ)) :
    (n : ℝ) ≤ (1 / ε ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)) ^
        (2 * q - 3) := by
  have hlog_ge : 1 < Real.log ((q : ℝ) / ε) := one_lt_log_div_pk hq hε0 hε1
  have hlog_sq : 1 ≤ (Real.log ((q : ℝ) / ε)) ^ 2 := by nlinarith
  have hL_ge2 : 2 ≤ Real.logb 2 (m : ℝ) + 2 := logb_two_add_two_ge_two m
  let B := (oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)
  have hB_ge_32768 : oblPolyConst / δ ≤ B := by
    have hmul1 : 1 ≤ (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2) := by nlinarith
    have hpos : 0 ≤ oblPolyConst / δ := by rw [oblPolyConst_def]; positivity
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hmul1 hpos) |>.trans_eq
      (by dsimp only [B]; ring)
  have hB_ge2 : 2 ≤ B :=
    (by rw [oblPolyConst_def, le_div_iff₀ hδ0]; linarith : (2 : ℝ) ≤ oblPolyConst / δ).trans
      hB_ge_32768
  have hε2n : ε ^ 2 * (n : ℝ) ≤ 4 * (m : ℝ) := by
    have h1 := (mul_le_mul_of_nonneg_right (one_sub_binEntropy2_ge_quarter_sq hε0 hε1)
      (Nat.cast_nonneg n)).trans hnm
    linarith
  have hε3n : ε ^ 3 * (n : ℝ) ≤ 4 * ε * (m : ℝ) :=
    (by ring : ε ^ 3 * (n : ℝ) = ε * (ε ^ 2 * (n : ℝ))).trans_le
      ((mul_le_mul_of_nonneg_left hε2n hε0.le).trans_eq (by ring))
  have hmain : ε ^ 3 * (n : ℝ) ≤ B ^ (2 * q - 3) := by
    rcases lt_max_iff.mp hm_lt with hm_q | hm_bad
    · have hm_qR : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_q.le
      exact (by nlinarith : ε ^ 3 * (n : ℝ) ≤ 2 * (q : ℝ)).trans
        ((two_mul_le_two_pow_two_mul_sub_three hq).trans (pow_le_pow_left₀ (by norm_num) hB_ge2 _))
    · have hm_real : (m : ℝ) < 8 * Real.log (2 / (ε / 32)) / δ ^ 2 := by
        by_contra hge; push Not at hge; exact Nat.not_lt.mpr (Nat.ceil_le.mpr hge) hm_bad
      have hlog_ub : Real.log (64 / ε) ≤ 64 / ε := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 64 / ε)]
      have hεlog : ε * Real.log (64 / ε) ≤ 64 :=
        (mul_le_mul_of_nonneg_left hlog_ub hε0.le).trans_eq (by field_simp [hε0.ne'])
      have hm_64 : (m : ℝ) < 8 * Real.log (64 / ε) / δ ^ 2 := by
        simpa [show (2 : ℝ) / (ε / 32) = 64 / ε by ring] using hm_real
      have h2048 : ε ^ 3 * (n : ℝ) ≤ 2048 / δ ^ 2 := by
        calc ε ^ 3 * (n : ℝ) ≤ 4 * ε * (m : ℝ) := hε3n
          _ ≤ 4 * ε * (8 * Real.log (64 / ε) / δ ^ 2) :=
              mul_le_mul_of_nonneg_left hm_64.le (by positivity)
          _ = 32 * (ε * Real.log (64 / ε)) / δ ^ 2 := by ring
          _ ≤ 2048 / δ ^ 2 :=
              (div_le_div_of_nonneg_right
                (show 32 * (ε * Real.log (64 / ε)) ≤ 2048 by linarith) (sq_nonneg δ)).trans_eq
                (by norm_num)
      have hinvδ_pow : (1 / δ) ^ 2 ≤ (1 / δ) ^ (2 * q - 3) :=
        pow_le_pow_right₀ (by rw [one_le_div hδ0]; linarith) (by omega : 2 ≤ 2 * q - 3)
      have h32768_pow : (2048 : ℝ) ≤ oblPolyConst ^ (2 * q - 3) := by
        rw [oblPolyConst_def]
        exact (by norm_num : (2048 : ℝ) ≤ 32768 ^ 3).trans
          (pow_le_pow_right₀ (by norm_num) (by omega : 3 ≤ 2 * q - 3))
      calc ε ^ 3 * (n : ℝ) ≤ 2048 * (1 / δ) ^ 2 := h2048.trans_eq (by ring)
        _ ≤ oblPolyConst ^ (2 * q - 3) * (1 / δ) ^ (2 * q - 3) :=
            mul_le_mul h32768_pow hinvδ_pow (by positivity) (by positivity)
        _ = (oblPolyConst / δ) ^ (2 * q - 3) := by rw [← mul_pow, mul_one_div]
        _ ≤ B ^ (2 * q - 3) :=
            pow_le_pow_left₀ (by rw [oblPolyConst_def]; positivity) hB_ge_32768 _
  have hε3_ne : ε ^ 3 ≠ 0 := (pow_pos hε0 3).ne'
  exact (by field_simp [hε3_ne] : (n : ℝ) = (1 / ε ^ 3) * (ε ^ 3 * (n : ℝ))).trans_le
    (mul_le_mul_of_nonneg_left hmain (by positivity))

private theorem obliviousLB_exp_of_poly {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hpoly : (n : ℝ) ≤ (1 / ε ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)) ^
        (2 * q - 3)) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hlog_ge : 1 < Real.log ((q : ℝ) / ε) := one_lt_log_div_pk hq hε0 hε1
  have hL_ge2 : 2 ≤ Real.logb 2 (m : ℝ) + 2 := logb_two_add_two_ge_two m
  let B := (oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)
  have hB_pos : 0 < B := by have := oblPolyConst_pos; positivity
  have hpow : ε ^ 3 * (n : ℝ) ≤ B ^ (2 * q - 3) := by
    have hεne : ε ^ 3 ≠ 0 := (pow_pos hε0 3).ne'
    have hcancel : ε ^ 3 * ((1 / ε ^ 3) * B ^ (2 * q - 3)) = B ^ (2 * q - 3) := by
      field_simp [hεne]
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ ε ^ 3)).trans_eq hcancel
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2q3_pos : 0 < 2 * (q : ℝ) - 3 := by linarith
  have hroot : (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) ≤ B := by
    have hq_cast : ((2 * q - 3 : ℕ) : ℝ) = 2 * (q : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * q)]; norm_cast
    exact (Real.rpow_le_rpow (by positivity) hpow (inv_pos.mpr h2q3_pos).le).trans_eq (by
      rw [← Real.rpow_natCast B (2 * q - 3), hq_cast, ← Real.rpow_mul hB_pos.le,
        mul_inv_cancel₀ h2q3_pos.ne', Real.rpow_one])
  have hlog4m : Real.log (4 * (m : ℝ)) = Real.log 2 * (Real.logb 2 (m : ℝ) + 2) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.log_mul (by norm_num) hm_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      Real.logb, mul_add, mul_div_cancel₀ _ hlog2]
    ring
  have hcoeff_pos : 0 ≤ oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) := by
    have := oblExpConst_pos; positivity
  have hlog_le : oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) ≤ Real.log (4 * (m : ℝ)) := by
    calc oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)
        ≤ oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) * B :=
          mul_le_mul_of_nonneg_left hroot hcoeff_pos
      _ = Real.log 2 * (Real.logb 2 (m : ℝ) + 2) := by
          rw [oblExpConst_def]; dsimp only [B]; rw [oblPolyConst_def]
          have hlog_ne : (Real.log ((q : ℝ) / ε)) ^ 2 ≠ 0 := by positivity
          field_simp [hδ0.ne', hlog_ne]
      _ = Real.log (4 * (m : ℝ)) := hlog4m.symm
  exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (by positivity))

/-- **Theorem 3, Part 2 (non-adaptive public-key, polynomial upper bound)**
(`thm:obliviousLBcombined`, `intro.tex:92-108`, `nonlinear-general.tex:76-92`):
every non-adaptive `(q, δ, ε)` binary insdel LDC (`3 ≤ q`, `0 < δ`, `0 < ε`) satisfies
`n ≤ (1 / ε ^ 3) * ((oblPolyConst / δ) * (Real.log (q / ε)) ^ 2 * (log₂ m + 2)) ^ (2 * q - 3)`. -/
theorem obliviousLB_publicKey_upper_bound {q n m : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    (n : ℝ) ≤ (1 / ε ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)) ^
        (2 * q - 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]
    have hL := logb_two_add_two_ge_two m; have := oblPolyConst_pos; positivity
  · have hC_ad := hC.isInsdelLDC
    have hδ_lt : δ < 1 / 2 := hC_ad.delta_lt_half hn_pos hε0
    have hε1 : ε ≤ 1 / 2 := hC_ad.eps_le_half hn_pos hδ0.le
    have hn_le_m : n ≤ m := hC_ad.le_length hδ0.le hε0
    have hm1 : 1 ≤ m := le_trans hn_pos hn_le_m
    by_cases hm_big : max q (oblBadProbThresh δ (ε / 4)) ≤ m
    · obtain ⟨Dec, hDec⟩ := hC
      exact obliviousLB_of_claim hq hm1 hδ0 hδ_lt.le hε0 hε1 C
        (claim_fraction_generalized_of_isNonAdaptiveInsdelLDC hq ((le_max_left _ _).trans hm_big)
          hδ0 hδ_lt.le hε0 hε1 ((le_max_right _ _).trans hm_big) hDec)
    · have hm_lt : m < max q (oblBadProbThresh δ (ε / 32)) :=
        (Nat.lt_of_not_ge hm_big).trans_le
          (max_le_max le_rfl (oblBadProbThresh_anti (by positivity) (by linarith)))
      exact obliviousLB_small_m hq hm_lt hδ0 hδ_lt.le hε0 hε1
        (one_sub_binEntropy2_mul_le_self hε0 hε1 hn_le_m)

/-- **Theorem 3, Part 2 (non-adaptive public-key, exponential lower bound)**
(`thm:obliviousLBcombined`, `intro.tex:92-108`, `nonlinear-general.tex:87-90`): for `1 ≤ n`,
`4 * m ≥ Real.exp (oblExpConst * (δ / (Real.log (q / ε)) ^ 2) * (ε ^ 3 * n) ^ ((2 * q - 3)⁻¹))`. -/
theorem obliviousLB_publicKey_exp_lower_bound {q n m : ℕ} {δ ε : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hC_ad := hC.isInsdelLDC
  exact obliviousLB_exp_of_poly hq (hn.trans (hC_ad.le_length hδ0.le hε0)) hδ0 hε0
    (hC_ad.eps_le_half hn hδ0.le) (obliviousLB_publicKey_upper_bound hq hδ0 hε0 hC)

/-- **Theorem 3, Part 2 (adaptive public-key, polynomial upper bound)** via Katz--Trevisan
reduction (`ε ↦ ε / 2 ^ (q - 1)`). -/
theorem obliviousLB_publicKey_adaptive_upper_bound {q n m : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC q δ ε C) :
    (n : ℝ) ≤ (1 / (ε / (2 : ℝ) ^ (q - 1)) ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2 *
        (Real.logb 2 (m : ℝ) + 2)) ^ (2 * q - 3) := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using obliviousLB_publicKey_upper_bound hq hδ0
    (by positivity) (isNonAdaptiveInsdelLDC_of_isInsdelLDC (by omega : 1 ≤ q) hC)

/-- **Theorem 3, Part 2 (adaptive public-key, exponential lower bound)** via Katz--Trevisan
reduction (`ε ↦ ε / 2 ^ (q - 1)`). -/
theorem obliviousLB_publicKey_adaptive_exp_lower_bound {q n m : ℕ} {δ ε : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC q δ ε C) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2) *
      ((ε / (2 : ℝ) ^ (q - 1)) ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using obliviousLB_publicKey_exp_lower_bound hn hq
    hδ0 (by positivity) (isNonAdaptiveInsdelLDC_of_isInsdelLDC (by omega : 1 ≤ q) hC)

/-- **Theorem 3, Part 2 (non-adaptive private-key, polynomial upper bound)**
(`thm:obliviousLBcombined`, `intro.tex:104-108`, `nonlinear-general.tex:76-92`):
every non-adaptive `(q, δ, ε)` private-key insdel LDC (`3 ≤ q`, `0 < δ`, `0 < ε ≤ 1 / 2`,
`μ_err ≤ ε / 16`) satisfies
`n ≤ (1 / ε ^ 3) * ((oblPolyConst / δ) * (Real.log (q / ε)) ^ 2 * (log₂ m + 2)) ^ (2 * q - 3)`. -/
theorem obliviousLB_privKey_upper_bound {Key : Type*} {q n m : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    {S : NonAdaptivePrivKeyScheme Key Bool n m q}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    (n : ℝ) ≤ (1 / ε ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)) ^
        (2 * q - 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]
    have hL := logb_two_add_two_ge_two m; have := oblPolyConst_pos; positivity
  · have hμ_half : μ_err < 1 / 2 := by linarith
    have hδ_lt : δ < 1 / 2 := privKey_delta_lt_half hn_pos hε0 hμ_half hS
    have hn_le_m : n ≤ m := privKey_le_length_of_lt_half hδ0.le hε0 hμ_half hS
    have hm1 : 1 ≤ m := le_trans hn_pos hn_le_m
    by_cases hm_big : max q (oblBadProbThresh δ (ε / 32)) ≤ m
    · obtain ⟨R, hR⟩ := claim_fraction_generalized_of_privKey hq ((le_max_left _ _).trans hm_big)
        hδ0 hδ_lt.le hε0 hε1 hμ ((le_max_right _ _).trans hm_big) hS
      exact obliviousLB_of_claim hq hm1 hδ0 hδ_lt.le hε0 hε1 (S.enc R) hR
    · exact obliviousLB_small_m hq (Nat.lt_of_not_ge hm_big) hδ0 hδ_lt.le hε0 hε1
        (one_sub_binEntropy2_mul_le_self hε0 hε1 hn_le_m)

/-- **Theorem 3, Part 2 (non-adaptive private-key, exponential lower bound)**
(`thm:obliviousLBcombined`, `intro.tex:104-108`, `nonlinear-general.tex:87-92`): for `1 ≤ n`,
`4 * m ≥ Real.exp (oblExpConst * (δ / (Real.log (q / ε)) ^ 2) * (ε ^ 3 * n) ^ ((2 * q - 3)⁻¹))`. -/
theorem obliviousLB_privKey_exp_lower_bound {Key : Type*} {q n m : ℕ} {δ ε μ_err : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / 16) {S : NonAdaptivePrivKeyScheme Key Bool n m q}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) :=
  obliviousLB_exp_of_poly hq (hn.trans (privKey_le_length_of_lt_half hδ0.le hε0 (by linarith) hS))
    hδ0 hε0 hε1 (obliviousLB_privKey_upper_bound hq hδ0 hε0 hε1 hμ hS)

/-- **Theorem 3, Part 2 (adaptive private-key, polynomial upper bound)** via Katz--Trevisan
reduction (`ε ↦ ε / 2 ^ (q - 1)`). -/
theorem obliviousLB_privKey_adaptive_upper_bound {Key : Type*} {q n m : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / (16 * (2 : ℝ) ^ (q - 1))) {S : PrivKeyScheme Key Bool n m q}
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    (n : ℝ) ≤ (1 / (ε / (2 : ℝ) ^ (q - 1)) ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2 *
        (Real.logb 2 (m : ℝ) + 2)) ^ (2 * q - 3) := by
  obtain ⟨S_na, _, _, hS_na⟩ := isNonAdaptivePrivKey_of_privKey (by omega : 1 ≤ q) hS
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hS_na
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
  have hε' : ε / (2 : ℝ) ^ (q - 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hμ' : μ_err ≤ (ε / (2 : ℝ) ^ (q - 1)) / 16 := by
    simpa only [div_div, mul_comm (16 : ℝ) _] using hμ
  exact obliviousLB_privKey_upper_bound hq hδ0 (by positivity) hε' hμ' hS_na

/-- **Theorem 3, Part 2 (adaptive private-key, exponential lower bound)** via Katz--Trevisan
reduction (`ε ↦ ε / 2 ^ (q - 1)`). -/
theorem obliviousLB_privKey_adaptive_exp_lower_bound {Key : Type*} {q n m : ℕ} {δ ε μ_err : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / (16 * (2 : ℝ) ^ (q - 1))) {S : PrivKeyScheme Key Bool n m q}
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2) *
      ((ε / (2 : ℝ) ^ (q - 1)) ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨S_na, _, _, hS_na⟩ := isNonAdaptivePrivKey_of_privKey (by omega : 1 ≤ q) hS
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hS_na
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
  have hε' : ε / (2 : ℝ) ^ (q - 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hμ' : μ_err ≤ (ε / (2 : ℝ) ^ (q - 1)) / 16 := by
    simpa only [div_div, mul_comm (16 : ℝ) _] using hμ
  exact obliviousLB_privKey_exp_lower_bound hn hq hδ0 (by positivity) hε' hμ' hS_na

/-! ### Theorem 5 (`thm:lb-channel`): Strong channel-on-average lower bound -/

/-- Strong oblivious insdel channel $\mathfrak{D}$ for $m$-bit strings
(`thm:lb-channel`, `intro.tex:228-234`): instantiates `obliviousDelChannel` with `oblDelPMF`. -/
noncomputable def strongLBChannel (m : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    BoolChannel m :=
  obliviousDelChannel (oblDelPMF m δ hδ0 hδ1)

theorem strongLBChannel_def (m : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    strongLBChannel m δ hδ0 hδ1 = obliviousDelChannel (oblDelPMF m δ hδ0 hδ1) := by
  rfl

/-- **Theorem 5, Property 1 (tail bound)**: for every `s : Fin m → Bool` and `0 ≤ δ ≤ 4 / 5`,
`Pr_{s' ~ strongLBChannel m δ s}[insdelDist s' s > δ * (2 * m)]` is at most
`exp(-δ ^ 2 * m / 8) + exp(-(1 - 5 * δ / 4) ^ 2 * m)`. -/
theorem strongLBChannel_insdelDist_gt_le {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ45 : δ ≤ 4 / 5)
    (s : Fin m → Bool) :
    (∑ s' : Fin m → Bool,
      if δ * (2 * (m : ℝ)) < (insdelDist (List.ofFn s') (List.ofFn s) : ℝ)
        then (strongLBChannel m δ hδ0 (by linarith) s s').toReal else 0) ≤
      Real.exp (-δ ^ 2 * (m : ℝ) / 8) + Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) := by
  have h1 := obliviousDelChannel_insdelDist_gt_le δ (oblDelPMF m δ hδ0 (by linarith)) s
  have h2 := badDelProb_oblDelPMF_le (m := m) hδ0 hδ45
  have hrew : (∑ s' : Fin m → Bool,
      if δ * (2 * (m : ℝ)) < (insdelDist (List.ofFn s') (List.ofFn s) : ℝ)
        then (strongLBChannel m δ hδ0 (by linarith) s s').toReal else 0) =
      ∑ s' : Fin m → Bool,
        if δ * (2 * (m : ℝ)) < (insdelDist (List.ofFn s) (List.ofFn s') : ℝ)
          then (obliviousDelChannel (oblDelPMF m δ hδ0 (by linarith)) s s').toReal else 0 :=
    Finset.sum_congr rfl fun s' _ ↦ by rw [insdelDist_comm, strongLBChannel_def]
  rw [hrew]; exact h1.trans h2

private theorem isNegligible_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IsNegligible fun m : ℕ ↦ Real.exp (-a * (m : ℝ)) := by
  intro c
  refine ⟨max 1 (Nat.ceil (((c + 1).factorial : ℝ) / a ^ (c + 1))), fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (le_max_left _ _).trans hm
  have hm_ceil : ((c + 1).factorial : ℝ) / a ^ (c + 1) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  rw [div_le_iff₀ (pow_pos ha (c + 1)), mul_comm (m : ℝ) _] at hm_ceil
  have hterm : (a * (m : ℝ)) ^ (c + 1) / ((c + 1).factorial : ℝ) ≤ Real.exp (a * (m : ℝ)) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (a * (m : ℝ)) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (c + 1)))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (c + 2))
  have hpow_le : (m : ℝ) ^ c ≤ Real.exp (a * (m : ℝ)) := by
    calc (m : ℝ) ^ c = (m : ℝ) ^ c * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) ^ c * (a ^ (c + 1) * (m : ℝ) / ((c + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ((one_le_div (by positivity)).mpr hm_ceil) (by positivity)
      _ = (a * (m : ℝ)) ^ (c + 1) / ((c + 1).factorial : ℝ) := by rw [mul_pow, pow_succ]; ring
      _ ≤ Real.exp (a * (m : ℝ)) := hterm
  rw [abs_of_pos (Real.exp_pos _), show -a * (m : ℝ) = -(a * (m : ℝ)) by ring, Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos hm_pos c)).mpr hpow_le

/-- **Theorem 5, Property 1 (negligibility)**: for any `0 < δ < 4 / 5`, the tail failure bound
`fun m ↦ Real.exp (-δ ^ 2 * m / 8) + Real.exp (-(1 - 5 * δ / 4) ^ 2 * m)` is negligible
in `m`. -/
theorem strongLBChannel_insdelDist_gt_isNegligible {δ : ℝ} (hδ0 : 0 < δ) (hδ45 : δ < 4 / 5) :
    IsNegligible fun m : ℕ ↦
      Real.exp (-δ ^ 2 * (m : ℝ) / 8) + Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) := by
  intro c
  obtain ⟨N₁, hN₁⟩ := isNegligible_exp_neg_mul (by positivity : 0 < δ ^ 2 / 8) (c + 1)
  obtain ⟨N₂, hN₂⟩ :=
    isNegligible_exp_neg_mul (sq_pos_of_pos (by linarith : 0 < 1 - 5 * δ / 4)) (c + 1)
  refine ⟨max 2 (max N₁ N₂), fun m hm ↦ ?_⟩
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left _ _).trans hm
  have hhalf : ((m : ℝ) ^ (c + 1))⁻¹ ≤ (1 / 2 : ℝ) * ((m : ℝ) ^ c)⁻¹ := by
    rw [pow_succ]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left hmR (by positivity)) |>.trans_eq (by ring)
  have hb1 : Real.exp (-δ ^ 2 * (m : ℝ) / 8) ≤ (1 / 2 : ℝ) * ((m : ℝ) ^ c)⁻¹ := by
    have h := hN₁ m (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
    rw [abs_of_pos (Real.exp_pos _),
      show -(δ ^ 2 / 8) * (m : ℝ) = -δ ^ 2 * (m : ℝ) / 8 by ring] at h
    exact h.trans hhalf
  have hb2 : Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) ≤ (1 / 2 : ℝ) * ((m : ℝ) ^ c)⁻¹ := by
    have h := hN₂ m (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
    rw [abs_of_pos (Real.exp_pos _)] at h
    exact h.trans hhalf
  rw [abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  linarith

private theorem channel_one_le_length_pk {n m q : ℕ} {ε : ℝ} {Ch : BoolChannel m}
    {C : (Fin n → Bool) → (Fin m → Bool)} (hn : 1 ≤ n) (hε0 : 0 < ε)
    (hC : IsChannelLDCOnAverage q ε Ch C) :
    1 ≤ m ∧ ε ≤ 1 / 2 ∧ (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ) := by
  have hε1 : ε ≤ 1 / 2 := channel_eps_le_half hn hC
  have hlen := channel_le_length hε0 hC
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le
    (mul_pos (one_sub_binEntropy2_half_add_pos hε0 hε1) (by exact_mod_cast hn)) hlen
  exact ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm_pos, hε1, hlen⟩

/-- **Theorem 5, Property 2 (non-adaptive polynomial upper bound)**
(`thm:lb-channel`, `intro.tex:228-234`): any code `C` that is non-adaptively `(q, ε)`-locally
decodable on average for `strongLBChannel m δ` (`3 ≤ q`, `0 < δ ≤ 1 / 2`, `0 < ε`) satisfies
`n ≤ (1 / ε ^ 3) * ((oblPolyConst / δ) * (Real.log (q / ε)) ^ 2 * (log₂ m + 2)) ^ (2 * q - 3)`. -/
theorem strongLBChannel_nonAdaptive_upper_bound {q n m : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveChannelLDCOnAverage q ε (strongLBChannel m δ hδ0.le (by linarith)) C) :
    (n : ℝ) ≤ (1 / ε ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / ε)) ^ 2 * (Real.logb 2 (m : ℝ) + 2)) ^
        (2 * q - 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]
    have hL := logb_two_add_two_ge_two m; have := oblPolyConst_pos; positivity
  · obtain ⟨hm1, hε1, hlen⟩ := channel_one_le_length_pk hn_pos hε0 hC.isChannelLDCOnAverage
    by_cases hm_big : max q (oblBadProbThresh δ (ε / 8)) ≤ m
    · obtain ⟨Dec, hDec⟩ := hC
      exact obliviousLB_of_claim hq hm1 hδ0 hδ1 hε0 hε1 C
        (claim_fraction_generalized_of_channel hq ((le_max_left _ _).trans hm_big) hδ0 hδ1 hε0 hε1
          ((le_max_right _ _).trans hm_big) hDec)
    · have hm_lt : m < max q (oblBadProbThresh δ (ε / 32)) :=
        (Nat.lt_of_not_ge hm_big).trans_le
          (max_le_max le_rfl (oblBadProbThresh_anti (by positivity) (by linarith)))
      exact obliviousLB_small_m hq hm_lt hδ0 hδ1 hε0 hε1 hlen

/-- **Theorem 5, Property 2 (non-adaptive exponential lower bound)**
(`thm:lb-channel`, `intro.tex:228-234`). -/
theorem strongLBChannel_nonAdaptive_exp_lower_bound {q n m : ℕ} {δ ε : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveChannelLDCOnAverage q ε (strongLBChannel m δ hδ0.le (by linarith)) C) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨hm1, hε1, _⟩ := channel_one_le_length_pk hn hε0 hC.isChannelLDCOnAverage
  exact obliviousLB_exp_of_poly hq hm1 hδ0 hε0 hε1
    (strongLBChannel_nonAdaptive_upper_bound hq hδ0 hδ1 hε0 hC)

/-- **Theorem 5, Property 2 (adaptive polynomial upper bound)**
(`thm:lb-channel`, `intro.tex:228-234`) via Katz--Trevisan reduction (`ε ↦ ε / 2 ^ (q - 1)`). -/
theorem strongLBChannel_adaptive_upper_bound {q n m : ℕ} {δ ε : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsChannelLDCOnAverage q ε (strongLBChannel m δ hδ0.le (by linarith)) C) :
    (n : ℝ) ≤ (1 / (ε / (2 : ℝ) ^ (q - 1)) ^ 3) *
      ((oblPolyConst / δ) * (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2 *
        (Real.logb 2 (m : ℝ) + 2)) ^ (2 * q - 3) :=
  strongLBChannel_nonAdaptive_upper_bound hq hδ0 hδ1 (by positivity)
    (isNonAdaptiveChannel_of_channel (by omega : 1 ≤ q) hC)

/-- **Theorem 5, Property 2 (adaptive exponential lower bound)**
(`thm:lb-channel`, `intro.tex:228-234`) via Katz--Trevisan reduction (`ε ↦ ε / 2 ^ (q - 1)`). -/
theorem strongLBChannel_adaptive_exp_lower_bound {q n m : ℕ} {δ ε : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsChannelLDCOnAverage q ε (strongLBChannel m δ hδ0.le (by linarith)) C) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2) *
      ((ε / (2 : ℝ) ^ (q - 1)) ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) :=
  strongLBChannel_nonAdaptive_exp_lower_bound hn hq hδ0 hδ1 (by positivity)
    (isNonAdaptiveChannel_of_channel (by omega : 1 ≤ q) hC)

end Papers.arxiv_2111_01060
