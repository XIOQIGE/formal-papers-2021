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
public import Papers.arxiv_2111_01060.GeneralErrorDist
public import Papers.arxiv_2111_01060.KatzTrevisan
public import Papers.arxiv_2111_01060.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import all Papers.arxiv_2111_01060.ErrorDistInstances

/-!
# Stronger Lower Bounds for $q \ge 3$ Query Insdel LDCs (Section 6, Theorem 3 Part 1)

This module formalizes Section 6 and the adversarial-channel half of Theorem 3 and Corollary 3 from
Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and
Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean
axioms:

1. **Geometric Gap Subcubes, Dyadic Bands $I_\tau$, and $\beta_{\tau, i}$**:
   Defines `advGapConst`, `advNumStrips`, `advSubcube`, `advGoodGapTuples`, `advSubcubeBand`,
   `advSubcubeDensity`, and `advBetaMax`.
2. **Claim 10 (Full Dyadic Range, `clm:beta_lb`)**: Lower bound on
   $\sum_{\tau} \beta_{\tau, i}$ using the decoder-dependent distribution `advDelPMF`.
3. **Claim 11 (`clm:beta_ub`)**: Information-theoretic upper bound on
   $\sum_{i=1}^n \sum_{\tau} \beta_{\tau, i}$ via `card_stdHeavyBitSet_le`.
4. **Theorem 3 Part 1 (`thm:obliviousLBcombined`) and Corollary 3 Part 1 (`cor:adaptive`)**:
   Explicit polynomial-in-$\log m$ upper bounds and exponential lower bounds on $m$ for
   non-adaptive and adaptive $q \ge 3$ binary insdel LDCs against arbitrary adversarial channels.

## Main declarations

* `Papers.arxiv_2111_01060.advGapConst`, `Papers.arxiv_2111_01060.advNumStrips`,
  `Papers.arxiv_2111_01060.advSubcube`, `Papers.arxiv_2111_01060.advGoodGapTuples`,
  `Papers.arxiv_2111_01060.advSubcubeBand`, `Papers.arxiv_2111_01060.advSubcubeDensity`,
  `Papers.arxiv_2111_01060.advBetaMax`: Gap-subcube partition, dyadic bands, and densities.
* `Papers.arxiv_2111_01060.claim_beta_lb_of_delHitProb`,
  `Papers.arxiv_2111_01060.claim_beta_lb_of_isNonAdaptiveInsdelLDC`: Claim 10 (full dyadic
  range).
* `Papers.arxiv_2111_01060.claim_beta_ub`: Claim 11.
* `Papers.arxiv_2111_01060.obliviousLB_adv_poly`,
  `Papers.arxiv_2111_01060.obliviousLB_adv_exp`,
  `Papers.arxiv_2111_01060.obliviousLB_adv_exp_q3`,
  `Papers.arxiv_2111_01060.obliviousLB_adv_exp_qge4`: Theorem 3 Part 1.
* `Papers.arxiv_2111_01060.adaptiveLB_adv_exp`,
  `Papers.arxiv_2111_01060.adaptiveLB_adv_exp_q3`,
  `Papers.arxiv_2111_01060.adaptiveLB_adv_exp_qge4`: Corollary 3 Part 1.

## Source correspondence

* Subcubes, dyadic bands $I_\tau$, and $\beta_{\tau, i}$ (`nonlinear-general_adversarial.tex:4-14`)
  ↔ `advGapConst`, `advNumStrips`, `advSubcube`, `advGoodGapTuples`, `advSubcubeBand`,
  `advSubcubeDensity`, `advBetaMax`.
* Claim 10 (`\label{clm:beta_lb}`, `nonlinear-general_adversarial.tex:16-63`) ↔
  `claim_beta_lb_of_delHitProb`, `claim_beta_lb_of_isNonAdaptiveInsdelLDC`.
* Claim 11 (`\label{clm:beta_ub}`, `nonlinear-general_adversarial.tex:65-86`) ↔ `claim_beta_ub`.
* Theorem 3 Part 1 (`\label{thm:obliviousLBcombined}`, `intro.tex:92-101`,
  `nonlinear-general_adversarial.tex:96-120`) ↔ `obliviousLB_adv_*`.
* Corollary 3 Part 1 (`\label{cor:adaptive}`, `intro.tex:123-133`) ↔ `adaptiveLB_adv_*`.

-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Private arithmetic and finiteness helpers -/

private theorem adv_nonAdaptiveRule_finite {m q : ℕ} :
    Finite (NonAdaptiveRule Bool Bool m q) :=
  Finite.of_injective
    (fun r : NonAdaptiveRule Bool Bool m q ↦
      (r.queries, fun f : Fin m → Bool ↦ r.combine (fun j ↦ f j.1)))
    (fun r₁ r₂ h ↦ by
      have hq : r₁.queries = r₂.queries := congrArg Prod.fst h
      cases r₁; cases r₂; dsimp only at hq h; subst hq; congr; funext v
      let f : Fin m → Bool := fun j ↦ if hj : j ∈ _ then v ⟨j, hj⟩ else false
      have hf := congrArg (fun p ↦ p.2 f) h
      dsimp only at hf
      have h1 : (fun j : _ ↦ f j.1) = v := by ext j; simp [f, j.2]
      rwa [h1] at hf)

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    by_contra hnot; push Not at hnot
    linarith [Real.exp_one_lt_d9, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hnot 2]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem seven_quarters_lt_log_div {q : ℕ} (hq : 3 ≤ q) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (7 / 4 : ℝ) < Real.log ((q : ℝ) / ε) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqε_ge6 : (6 : ℝ) ≤ (q : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have hexp74 : Real.exp (7 / 4 : ℝ) < 6 := by
    have he : Real.exp 1 < 2.75 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (7 / 4 : ℝ) ^ 4 < (6 : ℝ) ^ 4 := by
      have hexp7 : Real.exp (7 / 4 : ℝ) ^ 4 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [hexp7]
      exact (pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    by_contra hnot; push Not at hnot
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hnot 4]
  have h1 := Real.log_lt_log (Real.exp_pos _) hexp74
  rw [Real.log_exp] at h1
  exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hqε_ge6)

private theorem card_ico_one_ceil_lt {B : ℝ} (hB : 0 < B) :
    ((Finset.Ico 1 (Nat.ceil B)).card : ℝ) < B := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_pos.mpr hB), Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hB.le]

private theorem exists_strip_idx_of_lt_pow {c x : ℝ} (_hc : 1 < c) {t : ℕ}
    (hx1 : 1 ≤ x) (hxt : x < c ^ t) :
    ∃ j : ℕ, j < t ∧ c ^ j ≤ x ∧ x < c ^ (j + 1) := by
  induction t with
  | zero => simp at hxt; linarith
  | succ t ih =>
    by_cases hlt : x < c ^ t
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨t, Nat.lt_succ_self t, not_lt.mp hlt, hxt⟩

private theorem adv_qge4_rpow_le {q : ℕ} (hq : 4 ≤ q) {δ D : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hD1 : 1 ≤ D) :
    δ / D ^ 2 ≤ (δ / D ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) := by
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2q4 : 0 < 2 * (q : ℝ) - 4 := by linarith
  have hr_le1 : (q : ℝ) / (2 * (q : ℝ) - 4) ≤ 1 := (div_le_one h2q4).mpr (by linarith)
  have hD2 : 1 ≤ D ^ 2 := by nlinarith
  have hrat1 : δ / D ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (hδ1.trans hD2)
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity) hrat1 hr_le1

/-! ### Subcubes, dyadic bands $I_\tau$, and $\beta_{\tau, i}$ -/

/-- Gap-expansion constant $c = 4 \ln(q / \varepsilon)$ (`nonlinear-general_adversarial.tex:4`). -/
noncomputable def advGapConst (q : ℕ) (ε : ℝ) : ℝ :=
  4 * Real.log ((q : ℝ) / ε)

theorem advGapConst_def (q : ℕ) (ε : ℝ) :
    advGapConst q ε = 4 * Real.log ((q : ℝ) / ε) := by rfl

theorem seven_lt_advGapConst {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    7 < advGapConst q ε := by
  rw [advGapConst_def]; linarith [seven_quarters_lt_log_div hq hε0 hε1]

theorem four_lt_advGapConst {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    4 < advGapConst q ε := by
  linarith [seven_lt_advGapConst hq hε0 hε1]

theorem two_le_advGapConst {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 ≤ advGapConst q ε := by
  linarith [seven_lt_advGapConst hq hε0 hε1]

/-- Number of geometric gap strips $t = \lceil \log_c(2m) \rceil$. -/
noncomputable def advNumStrips (m : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil (Real.logb c (2 * (m : ℝ)))

theorem advNumStrips_def (m : ℕ) (c : ℝ) :
    advNumStrips m c = Nat.ceil (Real.logb c (2 * (m : ℝ))) := by rfl

theorem advNumStrips_pos {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 < c) :
    1 ≤ advNumStrips m c := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2m : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlogc : 0 < Real.log c := Real.log_pos hc
  rw [advNumStrips_def]
  exact Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (by rw [Real.logb]; exact div_pos hlog2m hlogc))

theorem two_mul_le_pow_advNumStrips {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 < c) :
    2 * (m : ℝ) ≤ c ^ advNumStrips m c := by
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have h2m : 0 < 2 * (m : ℝ) := by positivity
  have hle : Real.log (2 * (m : ℝ)) ≤ (advNumStrips m c : ℝ) * Real.log c := by
    have h1 : Real.log (2 * (m : ℝ)) / Real.log c ≤ (advNumStrips m c : ℝ) := by
      rw [advNumStrips_def]; exact Nat.le_ceil _
    rwa [div_le_iff₀ hlogc] at h1
  rw [← Real.log_pow] at hle
  exact (Real.log_le_log_iff h2m (pow_pos (by linarith) _)).mp hle

theorem advNumStrips_le_logb_add_two {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 2 ≤ c) :
    (advNumStrips m c : ℝ) ≤ Real.logb 2 (m : ℝ) + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlogc : Real.log 2 ≤ Real.log c := Real.log_le_log (by norm_num) hc
  have hceil : (advNumStrips m c : ℝ) < Real.logb c (2 * (m : ℝ)) + 1 := by
    rw [advNumStrips_def]
    exact Nat.ceil_lt_add_one (div_nonneg h2m_pos.le (hlog2.le.trans hlogc))
  have hdiv : Real.logb c (2 * (m : ℝ)) ≤ Real.logb 2 (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_left h2m_pos.le hlog2 hlogc
  have hlogb_2m : Real.logb 2 (2 * (m : ℝ)) = Real.logb 2 (m : ℝ) + 1 := by
    rw [Real.logb, Real.logb, Real.log_mul (by norm_num) (by positivity), add_div,
      div_self hlog2.ne', add_comm]
  linarith

/-- Gap subcube $P_{\mathbf{J}} = \{T' \in \mathrm{GapTuple}(2m, q) :
c^{j_\ell} \le d'_\ell < c^{j_\ell + 1}\ \forall \ell\}$ (0-indexed strip indices). -/
noncomputable def advSubcube (m q : ℕ) (c : ℝ)
    (J : Fin (q - 1) → Fin (advNumStrips m c)) : Finset (GapTuple (2 * m) q) := by
  classical
  exact Finset.univ.filter fun T' : GapTuple (2 * m) q ↦
    ∀ ℓ : Fin (q - 1), c ^ (J ℓ).1 ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) < c ^ ((J ℓ).1 + 1)

theorem mem_advSubcube_iff {m q : ℕ} {c : ℝ}
    {J : Fin (q - 1) → Fin (advNumStrips m c)} {T' : GapTuple (2 * m) q} :
    T' ∈ advSubcube m q c J ↔
      ∀ ℓ : Fin (q - 1), c ^ (J ℓ).1 ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) < c ^ ((J ℓ).1 + 1) := by
  classical simp [advSubcube]

theorem card_advSubcube_le (m q : ℕ) {c : ℝ} (hc : 0 < c)
    (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    ((advSubcube m q c J).card : ℝ) ≤
      2 * (m : ℝ) * ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) := by
  let box : Finset (Fin (2 * m) × (Fin (q - 1) → ℕ)) :=
    Finset.univ ×ˢ Fintype.piFinset fun ℓ : Fin (q - 1) ↦
      Finset.Ico 1 (Nat.ceil (c ^ ((J ℓ).1 + 1)))
  let f : GapTuple (2 * m) q → Fin (2 * m) × (Fin (q - 1) → ℕ) := fun T' ↦
    (⟨T'.start, lt_of_le_of_lt (Nat.le_add_right _ _) T'.last_lt⟩, T'.gaps)
  have hinj : Function.Injective f := fun T₁ T₂ h ↦
    GapTuple.ext (congrArg (fun p ↦ p.1.1) h) (congrArg Prod.snd h)
  have hsub : (advSubcube m q c J).image f ⊆ box := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨T', hT', rfl⟩
    rw [mem_advSubcube_iff] at hT'
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨Finset.mem_univ _, fun ℓ ↦
      Finset.mem_Ico.mpr ⟨T'.gaps_pos ℓ, Nat.lt_ceil.mpr (hT' ℓ).2⟩⟩
  have hcard : (advSubcube m q c J).card ≤ box.card :=
    (Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card hsub)
  have hbox : (box.card : ℝ) =
      2 * (m : ℝ) *
        ∏ ℓ : Fin (q - 1), ((Finset.Ico 1 (Nat.ceil (c ^ ((J ℓ).1 + 1)))).card : ℝ) := by
    dsimp only [box]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset]
    push_cast; rfl
  have hprod : (∏ ℓ : Fin (q - 1), ((Finset.Ico 1 (Nat.ceil (c ^ ((J ℓ).1 + 1)))).card : ℝ)) ≤
      ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      fun ℓ _ ↦ (card_ico_one_ceil_lt (pow_pos hc _)).le
  calc
    ((advSubcube m q c J).card : ℝ) ≤ (box.card : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * (m : ℝ) * ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) := by
        rw [hbox]; exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Gap tuples in `GapTuple (2 * m) q` whose underlying `q`-element subset lies in
`stdGoodSet C q ε i`. -/
noncomputable def advGoodGapTuples {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) : Finset (GapTuple (2 * m) q) := by
  classical
  exact Finset.univ.filter fun T' : GapTuple (2 * m) q ↦
    ⟨T'.toFinset, T'.card_toFinset⟩ ∈ stdGoodSet C q ε i

theorem mem_advGoodGapTuples_iff {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (T' : GapTuple (2 * m) q) :
    T' ∈ advGoodGapTuples C q ε i ↔ ⟨T'.toFinset, T'.card_toFinset⟩ ∈ stdGoodSet C q ε i := by
  classical simp [advGoodGapTuples]

/-- Dyadic band $I_\tau$ of gap-subcube indices whose second gap strip satisfies
$2^\tau \le c^{(J_1) + 1} \le c^2 \cdot 2^{\tau + 1}$ (0-indexed $\tau$). -/
noncomputable def advSubcubeBand (m q : ℕ) (hq : 3 ≤ q) (c : ℝ)
    (τ : Fin (oblNumLayers m)) : Finset (Fin (q - 1) → Fin (advNumStrips m c)) := by
  classical
  exact Finset.univ.filter fun J ↦
    (2 : ℝ) ^ τ.1 ≤ c ^ ((J ⟨1, by omega⟩).1 + 1) ∧
      c ^ ((J ⟨1, by omega⟩).1 + 1) ≤ c ^ 2 * (2 : ℝ) ^ (τ.1 + 1)

theorem mem_advSubcubeBand_iff {m q : ℕ} (hq : 3 ≤ q) {c : ℝ}
    {τ : Fin (oblNumLayers m)} {J : Fin (q - 1) → Fin (advNumStrips m c)} :
    J ∈ advSubcubeBand m q hq c τ ↔
      (2 : ℝ) ^ τ.1 ≤ c ^ ((J ⟨1, by omega⟩).1 + 1) ∧
        c ^ ((J ⟨1, by omega⟩).1 + 1) ≤ c ^ 2 * (2 : ℝ) ^ (τ.1 + 1) := by
  classical simp [advSubcubeBand]

/-- Good-tuple fraction $|P_{\mathbf{J}} \cap \mathsf{Good}_i| / |P_{\mathbf{J}}|$ of subcube
`J`, defined to be `0` if `advSubcube m q c J` is empty. -/
noncomputable def advSubcubeDensity {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (c : ℝ) (J : Fin (q - 1) → Fin (advNumStrips m c)) : ℝ :=
  if (advSubcube m q c J).card = 0 then 0
  else ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ) /
    ((advSubcube m q c J).card : ℝ)

theorem advSubcubeDensity_def {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (c : ℝ) (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    advSubcubeDensity C q ε i c J =
      if (advSubcube m q c J).card = 0 then 0
      else ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ) /
        ((advSubcube m q c J).card : ℝ) := by rfl

theorem advSubcubeDensity_nonneg {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (c : ℝ) (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    0 ≤ advSubcubeDensity C q ε i c J := by
  rw [advSubcubeDensity_def]; split_ifs <;> positivity

theorem advSubcubeDensity_le_one {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (c : ℝ) (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    advSubcubeDensity C q ε i c J ≤ 1 := by
  rw [advSubcubeDensity_def]; split_ifs with h0
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left

theorem advSubcubeDensity_mul_card {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    (ε : ℝ) (i : Fin n) (c : ℝ) (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ) =
      advSubcubeDensity C q ε i c J * ((advSubcube m q c J).card : ℝ) := by
  rw [advSubcubeDensity_def]; split_ifs with h0
  · have hc0 : (advSubcube m q c J ∩ advGoodGapTuples C q ε i).card = 0 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := advSubcube m q c J)
        (s₂ := advGoodGapTuples C q ε i)); omega
    simp [h0, hc0]
  · field_simp [Nat.cast_ne_zero.mpr h0]

/-- Maximum subcube density $\beta_{\tau, i} = \max_{\mathbf{J} \in I_\tau}
|P_{\mathbf{J}} \cap \mathsf{Good}_i| / |P_{\mathbf{J}}|$ (0 if $I_\tau$ is empty). -/
noncomputable def advBetaMax {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) {q : ℕ}
    (hq : 3 ≤ q) (ε : ℝ) (i : Fin n) (τ : Fin (oblNumLayers m)) : ℝ :=
  let band := advSubcubeBand m q hq (advGapConst q ε) τ
  if hne : band.Nonempty then
    band.sup' hne fun J ↦ advSubcubeDensity C q ε i (advGapConst q ε) J
  else 0

theorem advBetaMax_nonneg {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) {q : ℕ}
    (hq : 3 ≤ q) (ε : ℝ) (i : Fin n) (τ : Fin (oblNumLayers m)) :
    0 ≤ advBetaMax C hq ε i τ := by
  dsimp only [advBetaMax]; split_ifs with hne
  · obtain ⟨J, hJ⟩ := hne
    exact (advSubcubeDensity_nonneg C q ε i (advGapConst q ε) J).trans
      (Finset.le_sup' (fun J ↦ advSubcubeDensity C q ε i (advGapConst q ε) J) hJ)
  · exact le_rfl

theorem advSubcubeDensity_le_advBetaMax {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) {q : ℕ}
    (hq : 3 ≤ q) (ε : ℝ) (i : Fin n) {τ : Fin (oblNumLayers m)}
    {J : Fin (q - 1) → Fin (advNumStrips m (advGapConst q ε))}
    (hJ : J ∈ advSubcubeBand m q hq (advGapConst q ε) τ) :
    advSubcubeDensity C q ε i (advGapConst q ε) J ≤ advBetaMax C hq ε i τ := by
  dsimp only [advBetaMax]
  have hne : (advSubcubeBand m q hq (advGapConst q ε) τ).Nonempty := ⟨J, hJ⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun J ↦ advSubcubeDensity C q ε i (advGapConst q ε) J) hJ

theorem advBetaMax_le_sum {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) {q : ℕ}
    (hq : 3 ≤ q) (ε : ℝ) (i : Fin n) (τ : Fin (oblNumLayers m)) :
    advBetaMax C hq ε i τ ≤
      ∑ J ∈ advSubcubeBand m q hq (advGapConst q ε) τ,
        advSubcubeDensity C q ε i (advGapConst q ε) J := by
  dsimp only [advBetaMax]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun J hJ ↦ Finset.single_le_sum
      (fun J' _ ↦ advSubcubeDensity_nonneg C q ε i (advGapConst q ε) J') hJ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-! ### Claim 10 (`clm:beta_lb`, full dyadic range) -/

/-- Anti-concentration parameter $\eta = (256 / \delta)^q$. -/
noncomputable def advEta (q : ℕ) (δ : ℝ) : ℝ :=
  (256 / δ) ^ q

theorem advEta_def (q : ℕ) (δ : ℝ) : advEta q δ = (256 / δ) ^ q := by rfl

theorem advEta_pos (q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) : 0 < advEta q δ := by
  rw [advEta_def]; positivity

private theorem advDelPMF_rule_hit_le {n m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool)) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    (r : NonAdaptiveRule Bool Bool m q) (hr : μDec r ≠ 0) :
    let c := advGapConst q ε
    let τ₀ : Fin (oblNumLayers m) := ⟨Nat.log 2 (ruleGap2 hq hqm r), ruleGap2_log_lt hq hqm r⟩
    (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then
          (advDelPMF hq hqm μDec δ hδ0.le hδ1 D).toReal
        else 0
      else 0) ≤
      ε + 2 * advBetaMax C hq ε i τ₀ *
        ((2 * c ^ 2) ^ (q - 1) * advEta q δ * (Real.logb 2 (m : ℝ) + 2) ^ (q - 3)) /
        advBucketProb hq hqm μDec τ₀ := by
  classical
  intro c τ₀
  have hm : 1 ≤ m := by omega
  have hq1 : 1 ≤ q := by omega
  let Ddist := advDelPMF hq hqm μDec δ hδ0.le hδ1
  let T : GapTuple m q := (gapTupleEquivFinset hq1).symm
    ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩
  have hc7 : 7 < c := seven_lt_advGapConst hq hε0 hε1
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  let t : ℕ := advNumStrips m c
  have h2m_pow : 2 * (m : ℝ) ≤ c ^ t := two_mul_le_pow_advNumStrips hm hc1
  have hgap_lt_ct : ∀ ℓ : Fin (q - 1), (T.gaps ℓ : ℝ) < c ^ t := fun ℓ ↦ by
    have hle_m : T.gaps ℓ < m := lt_of_le_of_lt
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans
        (Nat.le_add_left _ T.start)) T.last_lt
    exact (by exact_mod_cast (by omega : T.gaps ℓ < 2 * m) :
      (T.gaps ℓ : ℝ) < 2 * (m : ℝ)).trans_le h2m_pow
  have hstrip_ex : ∀ ℓ : Fin (q - 1),
      ∃ j : ℕ, j < t ∧ c ^ j ≤ (T.gaps ℓ : ℝ) ∧ (T.gaps ℓ : ℝ) < c ^ (j + 1) := fun ℓ ↦
    exists_strip_idx_of_lt_pow hc1 (by exact_mod_cast T.gaps_pos ℓ) (hgap_lt_ct ℓ)
  let j₀ (ℓ : Fin (q - 1)) : ℕ := Classical.choose (hstrip_ex ℓ)
  have hj₀_spec (ℓ : Fin (q - 1)) := Classical.choose_spec (hstrip_ex ℓ)
  let S_idx (ℓ : Fin (q - 1)) : Finset (Fin t) :=
    Finset.univ.filter fun j : Fin t ↦ j.1 = j₀ ℓ ∨ j.1 = j₀ ℓ + 1
  let U_Q : Finset (Fin (q - 1) → Fin t) := Fintype.piFinset S_idx
  have hS_card : ∀ ℓ : Fin (q - 1), (S_idx ℓ).card ≤ 2 := fun ℓ ↦ by
    have hsub : (S_idx ℓ).image Fin.val ⊆ {j₀ ℓ, j₀ ℓ + 1} := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with h | h <;> simp [h]
    exact ((Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
      (Finset.card_le_card hsub)).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hUQ_card : U_Q.card ≤ 2 ^ (q - 1) := by
    calc
      U_Q.card = ∏ ℓ : Fin (q - 1), (S_idx ℓ).card := Fintype.card_piFinset S_idx
      _ ≤ ∏ _ℓ : Fin (q - 1), 2 := Finset.prod_le_prod (fun ℓ _ ↦ hS_card ℓ)
      _ = 2 ^ (q - 1) := by simp
  have hstrip_bounds : ∀ (ℓ : Fin (q - 1)) {j : Fin t}, j ∈ S_idx ℓ →
      c ^ (j₀ ℓ + 1) ≤ c ^ (j.1 + 1) ∧ c ^ (j.1 + 1) ≤ c ^ 2 * c ^ j₀ ℓ := by
    intro ℓ j hj
    rcases (Finset.mem_filter.mp hj).2 with heq | heq <;> rw [heq]
    · refine ⟨le_rfl, ?_⟩
      rw [show c ^ (j₀ ℓ + 1) = c * c ^ j₀ ℓ by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hc0.le _)
    · exact ⟨pow_le_pow_right₀ hc1.le (Nat.le_succ _), by ring_nf; rfl⟩
  have hUQ_band : ∀ J ∈ U_Q, J ∈ advSubcubeBand m q hq c τ₀ := fun J hJ ↦ by
    have hJ1 := (Fintype.mem_piFinset.mp hJ) ⟨1, by omega⟩
    have hb := hstrip_bounds ⟨1, by omega⟩ hJ1
    have hd₂_eq : T.gaps ⟨1, by omega⟩ = ruleGap2 hq hqm r := rfl
    have hd₂_pos : ruleGap2 hq hqm r ≠ 0 := by have := ruleGap2_pos hq hqm r; omega
    have hτ_lo : (2 : ℝ) ^ τ₀.1 ≤ (T.gaps ⟨1, by omega⟩ : ℝ) := by
      rw [hd₂_eq]; exact_mod_cast Nat.pow_log_le_self 2 hd₂_pos
    have hτ_hi : (T.gaps ⟨1, by omega⟩ : ℝ) < (2 : ℝ) ^ (τ₀.1 + 1) := by
      rw [hd₂_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ruleGap2 hq hqm r)
    rw [mem_advSubcubeBand_iff]
    exact ⟨hτ_lo.trans ((hj₀_spec ⟨1, by omega⟩).2.2.le.trans hb.1),
      hb.2.trans (mul_le_mul_of_nonneg_left ((hj₀_spec ⟨1, by omega⟩).2.1.trans hτ_hi.le)
        (by positivity))⟩
  have hsubcube_J_card : ∀ J ∈ U_Q, ((advSubcube m q c J).card : ℝ) ≤
      2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * ∏ ℓ : Fin (q - 1), (T.gaps ℓ : ℝ) := fun J hJ ↦ by
    have hprod : (∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1)) ≤
        ∏ ℓ : Fin (q - 1), (c ^ 2 * (T.gaps ℓ : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hc0.le _) fun ℓ _ ↦
        (hstrip_bounds ℓ ((Fintype.mem_piFinset.mp hJ) ℓ)).2.trans
          (mul_le_mul_of_nonneg_left (hj₀_spec ℓ).2.1 (by positivity))
    calc
      ((advSubcube m q c J).card : ℝ) ≤ 2 * (m : ℝ) * ∏ ℓ : Fin (q - 1), c ^ ((J ℓ).1 + 1) :=
        card_advSubcube_le m q hc0 J
      _ ≤ 2 * (m : ℝ) * ∏ ℓ : Fin (q - 1), (c ^ 2 * (T.gaps ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * ∏ ℓ : Fin (q - 1), (T.gaps ℓ : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have htail := genDelPMF_prob_exists_gap_gt_le (advBlockSizes m) (advHeights hq hqm μDec)
    (advHeights_nonneg hq hqm μDec) (sum_advHeights_le hq hqm μDec)
    hδ0.le hδ1 hq hε0 hε1 T
  change (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if ∃ ℓ : Fin (q - 1),
            c * (T.gaps ℓ : ℝ) < ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) then
          (Ddist D).toReal else 0
      else 0) ≤ ε at htail
  let GoodSub (D : Finset (Fin (2 * m))) : Prop :=
    ∃ hD : D.card ≤ m, liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i ∧
      ∀ ℓ : Fin (q - 1), ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) ≤ c * (T.gaps ℓ : ℝ)
  have hsplit : (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
      else 0) ≤
      (∑ D : Finset (Fin (2 * m)), if GoodSub D then (Ddist D).toReal else 0) + ε := by
    have hsum1 : (∑ D : Finset (Fin (2 * m)),
        if hD : D.card ≤ m then
          if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
        else 0) ≤
        (∑ D : Finset (Fin (2 * m)), if GoodSub D then (Ddist D).toReal else 0) +
        (∑ D : Finset (Fin (2 * m)),
          if hD : D.card ≤ m then
            if ∃ ℓ : Fin (q - 1),
                c * (T.gaps ℓ : ℝ) < ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) then
              (Ddist D).toReal else 0
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D _ ↦ ?_
      have hnn : 0 ≤ (Ddist D).toReal := ENNReal.toReal_nonneg
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte]
        by_cases hgood : liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i
        · by_cases hall : ∀ ℓ : Fin (q - 1),
              ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) ≤ c * (T.gaps ℓ : ℝ)
          · have hG : GoodSub D := ⟨hD, hgood, hall⟩
            simp only [hgood, hG, ↓reduceIte]; split_ifs <;> linarith
          · have hex : ∃ ℓ : Fin (q - 1),
                c * (T.gaps ℓ : ℝ) < ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) := by
              push Not at hall; exact hall
            simp only [hgood, hex, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hgood, ↓reduceIte]; split_ifs <;> linarith
      · have hnG : ¬ GoodSub D := fun ⟨h, _⟩ ↦ hD h
        simp [hD, hnG]
    linarith [htail]
  have hcover : ∀ (D : Finset (Fin (2 * m))) (hD : D.card ≤ m),
      (∀ ℓ : Fin (q - 1), ((liftGapTuple hq1 D hD T).gaps ℓ : ℝ) ≤ c * (T.gaps ℓ : ℝ)) →
      liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i →
      ∃ J ∈ U_Q, liftGapTuple hq1 D hD T ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i := by
    intro D hD hle_c hgood
    let T' := liftGapTuple hq1 D hD T
    have hT'_good : T' ∈ advGoodGapTuples C q ε i := by
      rw [mem_advGoodGapTuples_iff]
      have hlq : (liftRuleQueries hqm D hD r).1 = T'.toFinset :=
        (liftRuleQueries_eq_iff_mapsToGapTuple hq1 hqm D hD r T').mpr
          (mapsToGapTuple_liftGapTuple hq1 D hD T)
      have hsub : liftRuleQueries hqm D hD r = ⟨T'.toFinset, T'.card_toFinset⟩ := Subtype.ext hlq
      rwa [← hsub]
    have hidx : ∀ ℓ : Fin (q - 1), ∃ j ∈ S_idx ℓ,
        c ^ j.1 ≤ (T'.gaps ℓ : ℝ) ∧ (T'.gaps ℓ : ℝ) < c ^ (j.1 + 1) := fun ℓ ↦ by
      have hge_T : T.gaps ℓ ≤ T'.gaps ℓ := by rw [liftGapTuple_gaps hq1 D hD T ℓ]; omega
      have hge_lo : c ^ j₀ ℓ ≤ (T'.gaps ℓ : ℝ) :=
        (hj₀_spec ℓ).2.1.trans (by exact_mod_cast hge_T)
      have hlt_2m : T'.gaps ℓ < 2 * m := lt_of_le_of_lt
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans
          (Nat.le_add_left _ T'.start)) T'.last_lt
      have hlt_ct : (T'.gaps ℓ : ℝ) < c ^ t :=
        (by exact_mod_cast hlt_2m : (T'.gaps ℓ : ℝ) < 2 * (m : ℝ)).trans_le h2m_pow
      by_cases hsmall : (T'.gaps ℓ : ℝ) < c ^ (j₀ ℓ + 1)
      · exact ⟨⟨j₀ ℓ, (hj₀_spec ℓ).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, hge_lo, hsmall⟩
      · have hj1_lt : j₀ ℓ + 1 < t :=
          (pow_lt_pow_iff_right₀ hc1).mp ((not_lt.mp hsmall).trans_lt hlt_ct)
        have hlt_j2 : (T'.gaps ℓ : ℝ) < c ^ (j₀ ℓ + 1 + 1) :=
          (hle_c ℓ).trans_lt ((mul_lt_mul_of_pos_left (hj₀_spec ℓ).2.2 hc0).trans_eq (by ring))
        exact ⟨⟨j₀ ℓ + 1, hj1_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, not_lt.mp hsmall, hlt_j2⟩
    refine ⟨fun ℓ ↦ Classical.choose (hidx ℓ),
      Fintype.mem_piFinset.mpr fun ℓ ↦ (Classical.choose_spec (hidx ℓ)).1,
      Finset.mem_inter.mpr ⟨mem_advSubcube_iff.mpr fun ℓ ↦
        (Classical.choose_spec (hidx ℓ)).2, hT'_good⟩⟩
  have hgood_bound : (∑ D : Finset (Fin (2 * m)), if GoodSub D then (Ddist D).toReal else 0) ≤
      ∑ J ∈ U_Q, ∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
        ∑ D : Finset (Fin (2 * m)), if MapsToGapTuple D T T' then (Ddist D).toReal else 0 := by
    have hnn : ∀ D T', 0 ≤ if MapsToGapTuple D T T' then (Ddist D).toReal else 0 := fun _ _ ↦
      by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    calc
      (∑ D : Finset (Fin (2 * m)), if GoodSub D then (Ddist D).toReal else 0)
        ≤ ∑ D : Finset (Fin (2 * m)), ∑ J ∈ U_Q,
            ∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
              if MapsToGapTuple D T T' then (Ddist D).toReal else 0 := by
          refine Finset.sum_le_sum fun D _ ↦ ?_
          by_cases hG : GoodSub D
          · rcases hG with ⟨hD, hgood, hle_c⟩
            obtain ⟨J, hJ, hT'⟩ := hcover D hD hle_c hgood
            have hmaps := mapsToGapTuple_liftGapTuple hq1 D hD T
            have h1 := Finset.single_le_sum (fun T' _ ↦ hnn D T') hT'
            simp only [hmaps, ↓reduceIte] at h1
            have h2 := Finset.single_le_sum
              (f := fun J ↦ ∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
                if MapsToGapTuple D T T' then (Ddist D).toReal else 0)
              (fun _ _ ↦ Finset.sum_nonneg fun T' _ ↦ hnn D T') hJ
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hD, hgood, hle_c⟩ h)]
            exact h1.trans h2
          · simp only [hG, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hp_pos : 0 < advBucketProb hq hqm μDec τ₀ := advBucketProb_pos_of_ne_zero hq hqm μDec hr
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  let p := advBucketProb hq hqm μDec τ₀
  let M3 := (Real.logb 2 (m : ℝ) + 2) ^ (q - 3)
  let G := ∏ ℓ : Fin (q - 1), (T.gaps ℓ : ℝ)
  let ptBnd := (advEta q δ / (m : ℝ)) * (M3 / p) * ∏ ℓ : Fin (q - 1), (1 / (T.gaps ℓ : ℝ))
  have hpt_le : ∀ T' : GapTuple (2 * m) q,
      (∑ D : Finset (Fin (2 * m)), if MapsToGapTuple D T T' then (Ddist D).toReal else 0) ≤
        ptBnd := fun T' ↦ by
    have hcor := advDelPMF_mapsToGapTuple_le hq hqm μDec hδ0 hδ1 r hr T'
    have h8 : (32 / δ) ^ q * (8 : ℝ) ^ (q - 2) ≤ advEta q δ := by
      have h8p : (8 : ℝ) ^ (q - 2) ≤ (8 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (Nat.sub_le q 2)
      exact (mul_le_mul_of_nonneg_left h8p (by positivity)).trans_eq
        (by rw [← mul_pow, show (32 / δ) * 8 = 256 / δ by ring, ← advEta_def])
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpref : ((32 / δ) ^ q / (m : ℝ)) * ((8 : ℝ) ^ (q - 2) * M3 / p) ≤
        (advEta q δ / (m : ℝ)) * (M3 / p) := by
      rw [show ((32 / δ) ^ q / (m : ℝ)) * ((8 : ℝ) ^ (q - 2) * M3 / p) =
        ((32 / δ) ^ q * (8 : ℝ) ^ (q - 2) / (m : ℝ)) * (M3 / p) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 hm_pos.le) (by positivity)
    exact hcor.trans (mul_le_mul_of_nonneg_right hpref
      (Finset.prod_nonneg fun ℓ _ ↦ by positivity))
  have hprod_inv : G * (∏ ℓ : Fin (q - 1), (1 / (T.gaps ℓ : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun ℓ _ ↦
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by have := T.gaps_pos ℓ; omega))
  have hptBnd_nn : 0 ≤ ptBnd := by
    have := advEta_pos q hδ0
    exact mul_nonneg (mul_nonneg (div_nonneg this.le (Nat.cast_nonneg m)) (by positivity))
      (Finset.prod_nonneg fun ℓ _ ↦ by positivity)
  let BJ := 2 * advBetaMax C hq ε i τ₀ * ((c ^ 2) ^ (q - 1) * advEta q δ * M3) / p
  have hsum_J_le : ∀ J ∈ U_Q,
      (∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
        ∑ D : Finset (Fin (2 * m)), if MapsToGapTuple D T T' then (Ddist D).toReal else 0) ≤
        BJ := fun J hJ ↦ by
    have hsum1 : (∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
        ∑ D : Finset (Fin (2 * m)), if MapsToGapTuple D T T' then (Ddist D).toReal else 0) ≤
        ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ) * ptBnd :=
      (Finset.sum_le_sum fun T' _ ↦ hpt_le T').trans_eq (by simp [nsmul_eq_mul])
    have hcard_le : ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ) ≤
        advBetaMax C hq ε i τ₀ * (2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * G) := by
      rw [advSubcubeDensity_mul_card]
      exact mul_le_mul (advSubcubeDensity_le_advBetaMax C hq ε i (hUQ_band J hJ))
        (hsubcube_J_card J hJ) (Nat.cast_nonneg _) (advBetaMax_nonneg C hq ε i τ₀)
    refine (hsum1.trans (mul_le_mul_of_nonneg_right hcard_le hptBnd_nn)).trans_eq ?_
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [ptBnd, BJ]
    rw [show advBetaMax C hq ε i τ₀ * (2 * (m : ℝ) * (c ^ 2) ^ (q - 1) * G) *
        ((advEta q δ / (m : ℝ)) * (M3 / p) * ∏ ℓ : Fin (q - 1), (1 / (T.gaps ℓ : ℝ))) =
        ((m : ℝ) / (m : ℝ)) * (G * ∏ ℓ : Fin (q - 1), (1 / (T.gaps ℓ : ℝ))) *
          (2 * advBetaMax C hq ε i τ₀ * ((c ^ 2) ^ (q - 1) * advEta q δ * M3) / p) by ring,
      div_self hm_ne, hprod_inv, one_mul, one_mul]
  have hB_nn : 0 ≤ BJ := by
    have := advBetaMax_nonneg C hq ε i τ₀; have := advEta_pos q hδ0; positivity
  have hUQ_sum : (∑ J ∈ U_Q, ∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
      ∑ D : Finset (Fin (2 * m)), if MapsToGapTuple D T T' then (Ddist D).toReal else 0) ≤
      2 * advBetaMax C hq ε i τ₀ * ((2 * c ^ 2) ^ (q - 1) * advEta q δ * M3) / p := by
    calc
      (∑ J ∈ U_Q, ∑ T' ∈ advSubcube m q c J ∩ advGoodGapTuples C q ε i,
          ∑ D : Finset (Fin (2 * m)), if MapsToGapTuple D T T' then (Ddist D).toReal else 0)
        ≤ ∑ _J ∈ U_Q, BJ := Finset.sum_le_sum hsum_J_le
      _ = (U_Q.card : ℝ) * BJ := by simp [nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (q - 1)) * BJ := mul_le_mul_of_nonneg_right (by exact_mod_cast hUQ_card) hB_nn
      _ = _ := by dsimp only [BJ]; rw [mul_pow]; ring
  linarith [hsplit, hgood_bound, hUQ_sum]

/-- Averaged hitting-probability upper bound under `advDelPMF` (`nonlinear-general_adversarial.tex`
lines 46–54). -/
theorem delHitProb_advDelPMF_le {n m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool)) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) :
    delHitProb C (by omega) ε i (advDelPMF hq hqm μDec δ hδ0.le hδ1) μDec ≤
      ε + 2 * advEta q δ * (2 * (advGapConst q ε) ^ 2) ^ (q - 1) *
        (Real.logb 2 (m : ℝ) + 2) ^ (q - 3) *
        ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ := by
  classical
  let instFin : Fintype (NonAdaptiveRule Bool Bool m q) :=
    @Fintype.ofFinite _ adv_nonAdaptiveRule_finite
  let Ddist := advDelPMF hq hqm μDec δ hδ0.le hδ1
  let τOf (r : NonAdaptiveRule Bool Bool m q) : Fin (oblNumLayers m) :=
    ⟨Nat.log 2 (ruleGap2 hq hqm r), ruleGap2_log_lt hq hqm r⟩
  let ruleHit (r : NonAdaptiveRule Bool Bool m q) : ℝ :=
    ∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
      else 0
  have hdel_rew : delHitProb C hqm ε i Ddist μDec =
      ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal * ruleHit r := by
    rw [delHitProb_eq_sum_rule]
    have hterm : ∀ D : Finset (Fin (2 * m)),
        (Ddist D).toReal * (if hD : D.card ≤ m then
          ∑' r : NonAdaptiveRule Bool Bool m q,
            if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (μDec r).toReal else 0
          else 0) =
        ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal *
          if hD : D.card ≤ m then
            if liftRuleQueries hqm D hD r ∈ stdGoodSet C q ε i then (Ddist D).toReal else 0
          else 0 := fun D ↦ by
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte, tsum_fintype, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      · simp [hD]
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum_mu : (∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal) = 1 := by
    have hts := μDec.tsum_coe; rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ ↦ μDec.apply_ne_top r), hts, ENNReal.toReal_one]
  let K : ℝ := 2 * advEta q δ * (2 * (advGapConst q ε) ^ 2) ^ (q - 1) *
    (Real.logb 2 (m : ℝ) + 2) ^ (q - 3)
  have hm : 1 ≤ m := by omega
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  have hK_nn : 0 ≤ K := by have := advEta_pos q hδ0; positivity
  have hrule_le : ∀ r : NonAdaptiveRule Bool Bool m q,
      (μDec r).toReal * ruleHit r ≤ (μDec r).toReal * ε +
        if advBucketProb hq hqm μDec (τOf r) = 0 then 0
        else (μDec r).toReal * (advBetaMax C hq ε i (τOf r) * K /
          advBucketProb hq hqm μDec (τOf r)) := fun r ↦ by
    by_cases hr0 : μDec r = 0
    · simp only [hr0, ENNReal.toReal_zero, zero_mul, zero_add]; split_ifs <;> exact le_rfl
    · have hp_pos : 0 < advBucketProb hq hqm μDec (τOf r) :=
        advBucketProb_pos_of_ne_zero hq hqm μDec hr0
      simp only [hp_pos.ne', ↓reduceIte]
      have hmul := mul_le_mul_of_nonneg_left
        (advDelPMF_rule_hit_le hq hqm hδ0 hδ1 hε0 hε1 C i μDec r hr0)
        (ENNReal.toReal_nonneg : 0 ≤ (μDec r).toReal)
      exact hmul.trans_eq (by dsimp only [K]; ring)
  have hbucket_sum : ∀ τ : Fin (oblNumLayers m),
      (∑ r : NonAdaptiveRule Bool Bool m q, if τOf r = τ then (μDec r).toReal else 0) =
        advBucketProb hq hqm μDec τ := fun τ ↦ by
    change _ = ((μDec.map fun r ↦ decide (2 ^ τ.1 ≤ ruleGap2 hq hqm r ∧
      ruleGap2 hq hqm r < 2 ^ (τ.1 + 1))) true).toReal
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun r _ ↦ by split_ifs <;> simp [μDec.apply_ne_top r])]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hd₂_pos : ruleGap2 hq hqm r ≠ 0 := by have := ruleGap2_pos hq hqm r; omega
    have hiff : τOf r = τ ↔ 2 ^ τ.1 ≤ ruleGap2 hq hqm r ∧ ruleGap2 hq hqm r < 2 ^ (τ.1 + 1) := by
      constructor
      · rintro rfl; exact ⟨Nat.pow_log_le_self 2 hd₂_pos,
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ruleGap2 hq hqm r)⟩
      · rintro ⟨h1, h2⟩; apply Fin.ext; change Nat.log 2 (ruleGap2 hq hqm r) = τ.1
        have hlo := Nat.pow_log_le_self 2 hd₂_pos
        have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ruleGap2 hq hqm r)
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt; omega
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt; omega
    by_cases h : τOf r = τ <;> [simp [h, hiff.mp h]; simp [h, mt hiff.mpr h]]
  have hgroup : (∑ r : NonAdaptiveRule Bool Bool m q,
      if advBucketProb hq hqm μDec (τOf r) = 0 then (0 : ℝ)
      else (μDec r).toReal * (advBetaMax C hq ε i (τOf r) * K /
        advBucketProb hq hqm μDec (τOf r))) ≤
      K * ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ := by
    have hpart : ∀ r, (if advBucketProb hq hqm μDec (τOf r) = 0 then (0 : ℝ)
        else (μDec r).toReal * (advBetaMax C hq ε i (τOf r) * K /
          advBucketProb hq hqm μDec (τOf r))) =
        ∑ τ : Fin (oblNumLayers m), if τOf r = τ then
          if advBucketProb hq hqm μDec τ = 0 then (0 : ℝ)
          else (μDec r).toReal * (advBetaMax C hq ε i τ * K / advBucketProb hq hqm μDec τ)
        else 0 := fun r ↦ by
      rw [Finset.sum_eq_single (τOf r)
        (fun τ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]; simp
    simp_rw [hpart]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    by_cases hp0 : advBucketProb hq hqm μDec τ = 0
    · simp only [hp0, ↓reduceIte, ite_self, Finset.sum_const_zero]
      exact mul_nonneg hK_nn (advBetaMax_nonneg C hq ε i τ)
    · simp only [hp0, ↓reduceIte]
      have heq : (∑ r : NonAdaptiveRule Bool Bool m q, if τOf r = τ then
          (μDec r).toReal * (advBetaMax C hq ε i τ * K / advBucketProb hq hqm μDec τ) else 0) =
          (∑ r : NonAdaptiveRule Bool Bool m q, if τOf r = τ then (μDec r).toReal else 0) *
            (advBetaMax C hq ε i τ * K / advBucketProb hq hqm μDec τ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      rw [heq, hbucket_sum τ]; field_simp [hp0]; rfl
  calc
    delHitProb C hqm ε i Ddist μDec
      = ∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal * ruleHit r := hdel_rew
    _ ≤ (∑ r : NonAdaptiveRule Bool Bool m q, (μDec r).toReal) * ε +
          ∑ r : NonAdaptiveRule Bool Bool m q, if advBucketProb hq hqm μDec (τOf r) = 0 then 0
            else (μDec r).toReal * (advBetaMax C hq ε i (τOf r) * K /
              advBucketProb hq hqm μDec (τOf r)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun r _ ↦ hrule_le r
    _ ≤ ε + K * ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ := by
        rw [hsum_mu, one_mul]; exact add_le_add le_rfl hgroup

/-- **Claim 10** (`clm:beta_lb`, `nonlinear-general_adversarial.tex:16-63`, full dyadic range):
whenever `delHitProb` under `advDelPMF` is at least `5 * ε / 4`, the sum of `advBetaMax` over all
dyadic bands `τ : Fin (oblNumLayers m)` is at least
`ε / (8 * advEta q δ * (2 * (advGapConst q ε) ^ 2) ^ (q - 1) * (Real.logb 2 m + 2) ^ (q - 3))`. -/
theorem claim_beta_lb_of_delHitProb {n m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool)) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q))
    (hhit : 5 * ε / 4 ≤ delHitProb C (by omega) ε i (advDelPMF hq hqm μDec δ hδ0.le hδ1) μDec) :
    ε / (8 * advEta q δ * (2 * (advGapConst q ε) ^ 2) ^ (q - 1) *
        (Real.logb 2 (m : ℝ) + 2) ^ (q - 3)) ≤
      ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ := by
  have hm : 1 ≤ m := by omega
  have hc0 : 0 < advGapConst q ε := by linarith [seven_lt_advGapConst hq hε0 hε1]
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  have hden_pos : 0 < 8 * advEta q δ * (2 * (advGapConst q ε) ^ 2) ^ (q - 1) *
      (Real.logb 2 (m : ℝ) + 2) ^ (q - 3) := by have := advEta_pos q hδ0; positivity
  have hup := delHitProb_advDelPMF_le hq hqm hδ0 hδ1 hε0 hε1 C i μDec
  rw [div_le_iff₀ hden_pos]; linarith

/-- Total bad-deletion probability bound for `advDelPMF` when `0 < δ ≤ 1 / 2`, `0 < ε ≤ 1 / 2`, and
`(8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ)`. -/
theorem badDelProb_advDelPMF_le_quarter_eps {m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (μDec : PMF (NonAdaptiveRule Bool Bool m q)) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε0 : 0 < ε) (hm_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ)) :
    badDelProb m δ (advDelPMF hq hqm μDec δ hδ0.le (by linarith)) ≤ ε / 4 := by
  have hbad := badDelProb_advDelPMF_le hq hqm μDec hδ0.le (by linarith : δ ≤ 4 / 5)
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hlog_eq : -Real.log (64 / ε) = Real.log (ε / 64) := by
    rw [Real.log_div (by norm_num) hε0.ne', Real.log_div hε0.ne' (by norm_num)]; ring
  have hm_mul : 8 * Real.log (64 / ε) ≤ δ ^ 2 * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm_bad hδsq.le
    rw [show δ ^ 2 * ((8 / δ ^ 2) * Real.log (64 / ε)) = 8 * Real.log (64 / ε) by
      field_simp [hδsq.ne']] at hmul; exact hmul
  have hexp1 : Real.exp (-δ ^ 2 * (m : ℝ) / 8) ≤ ε / 64 := by
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by positivity))
    rw [← hlog_eq]; linarith
  have hquad : δ ^ 2 / 8 ≤ (1 - 5 * δ / 4) ^ 2 := by nlinarith
  have hexp2 : Real.exp (-(1 - 5 * δ / 4) ^ 2 * (m : ℝ)) ≤ Real.exp (-δ ^ 2 * (m : ℝ) / 8) :=
    Real.exp_le_exp.mpr (by have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith)
  linarith

/-- **Claim 10** (`clm:beta_lb`) instantiated for any non-adaptive `(q, δ, ε)`-insdel LDC
whenever `(8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ)`. -/
theorem claim_beta_lb_of_isNonAdaptiveInsdelLDC {n m q : ℕ} (hq : 3 ≤ q) (hqm : q ≤ m)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ))
    {C : (Fin n → Bool) → (Fin m → Bool)} {Dec : NonAdaptiveDecoder Bool Bool n q}
    (hDec : ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → Bool),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε)
    (i : Fin n) :
    ε / (8 * advEta q δ * (2 * (advGapConst q ε) ^ 2) ^ (q - 1) *
        (Real.logb 2 (m : ℝ) + 2) ^ (q - 3)) ≤
      ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ := by
  have hbad := badDelProb_advDelPMF_le_quarter_eps hq hqm (Dec m i) hδ0 hδ_half hε0 hm_bad
  have hgood : 1 - ε / 4 ≤ goodDelProb m δ (advDelPMF hq hqm (Dec m i) δ hδ0.le (by linarith)) := by
    rw [← one_sub_badDelProb_eq_goodDelProb]; linarith
  have hhit := prob_hit_goodSet_of_isNonAdaptiveInsdelLDC hDec hqm hε0
    (advDelPMF hq hqm (Dec m i) δ hδ0.le (by linarith)) hgood i
  exact claim_beta_lb_of_delHitProb hq hqm hδ0 (by linarith) hε0 hε1 C i (Dec m i)
    ((by nlinarith only [hε0, hε1] : 5 * ε / 4 ≤ (3 * ε / 2) * (1 - ε / 4)).trans hhit)

/-! ### Claim 11 (`clm:beta_ub`) -/

/-- Each gap subcube `J` belongs to at most `3 * Real.logb 2 c` dyadic bands
`advSubcubeBand m q hq c τ` whenever `4 ≤ c` (`nonlinear-general_adversarial.tex:79`). -/
theorem card_advSubcubeBand_mem_le (m q : ℕ) (hq : 3 ≤ q) {c : ℝ} (hc : 4 ≤ c)
    (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    ((Finset.univ.filter fun τ : Fin (oblNumLayers m) ↦
        J ∈ advSubcubeBand m q hq c τ).card : ℝ) ≤ 3 * Real.logb 2 c := by
  let S := Finset.univ.filter fun τ : Fin (oblNumLayers m) ↦ J ∈ advSubcubeBand m q hq c τ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc_2 : 2 ≤ Real.logb 2 c := by
    rw [Real.logb, le_div_iff₀ hlog2]
    have h4 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log c := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h4; linarith
  by_cases hne : S.Nonempty
  · let τmin := S.min' hne
    let τmax := S.max' hne
    have hmin_le_max : τmin.1 ≤ τmax.1 := Finset.min'_le S τmax (Finset.max'_mem S hne)
    have hsub : S.image Fin.val ⊆ Finset.Icc τmin.1 τmax.1 := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S τ hτ, Finset.le_max' S τ hτ⟩
    have hcard_nat : S.card ≤ τmax.1 - τmin.1 + 1 := by
      have h1 := (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
        (Finset.card_le_card hsub)
      rw [Nat.card_Icc] at h1; omega
    have hmin_band :=
      (mem_advSubcubeBand_iff hq).mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hmax_band :=
      (mem_advSubcubeBand_iff hq).mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hpow_le : (2 : ℝ) ^ τmax.1 ≤ 2 * c ^ 2 * (2 : ℝ) ^ τmin.1 :=
      (hmax_band.1.trans hmin_band.2).trans_eq (by ring)
    have hdiff_pow : (2 : ℝ) ^ (τmax.1 - τmin.1) ≤ 2 * c ^ 2 := by
      have hmul_eq : (2 : ℝ) ^ τmax.1 = (2 : ℝ) ^ (τmax.1 - τmin.1) * (2 : ℝ) ^ τmin.1 := by
        rw [← pow_add, Nat.sub_add_cancel hmin_le_max]
      rw [hmul_eq] at hpow_le
      exact le_of_mul_le_mul_right hpow_le (by positivity)
    have hlog_le : ((τmax.1 - τmin.1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + 2 * Real.log c := by
      have h := Real.log_le_log (by positivity) hdiff_pow
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
      simpa only [Nat.cast_ofNat] using h
    have hlog_diff : ((τmax.1 - τmin.1 : ℕ) : ℝ) ≤ 1 + 2 * Real.logb 2 c := by
      rw [Real.logb, show 1 + 2 * (Real.log c / Real.log 2) =
        (Real.log 2 + 2 * Real.log c) / Real.log 2 by field_simp [hlog2.ne'],
        le_div_iff₀ hlog2]
      exact hlog_le
    have hcard_R : (S.card : ℝ) ≤ ((τmax.1 - τmin.1 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
    linarith
  · dsimp only [S] at hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith

/-- Total number of `(τ, J)` band memberships across all `τ : Fin (oblNumLayers m)` is at most
`3 * Real.logb 2 c * (advNumStrips m c) ^ (q - 1)`. -/
theorem sum_card_advSubcubeBand_le (m q : ℕ) (hq : 3 ≤ q) {c : ℝ} (hc : 4 ≤ c) :
    (∑ τ : Fin (oblNumLayers m), ((advSubcubeBand m q hq c τ).card : ℝ)) ≤
      3 * Real.logb 2 c * (advNumStrips m c : ℝ) ^ (q - 1) := by
  have h1 : ∀ τ : Fin (oblNumLayers m), ((advSubcubeBand m q hq c τ).card : ℝ) =
      ∑ J : Fin (q - 1) → Fin (advNumStrips m c),
        if J ∈ advSubcubeBand m q hq c τ then (1 : ℝ) else 0 := fun τ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have h2 : ∀ J : Fin (q - 1) → Fin (advNumStrips m c),
      ((Finset.univ.filter fun τ : Fin (oblNumLayers m) ↦
          J ∈ advSubcubeBand m q hq c τ).card : ℝ) =
        ∑ τ : Fin (oblNumLayers m), if J ∈ advSubcubeBand m q hq c τ then (1 : ℝ) else 0 :=
    fun J ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    (∑ τ : Fin (oblNumLayers m), ((advSubcubeBand m q hq c τ).card : ℝ))
      = ∑ J : Fin (q - 1) → Fin (advNumStrips m c),
          ((Finset.univ.filter fun τ ↦ J ∈ advSubcubeBand m q hq c τ).card : ℝ) := by
          simp_rw [h1, h2]; exact Finset.sum_comm
    _ ≤ ∑ _J : Fin (q - 1) → Fin (advNumStrips m c), (3 * Real.logb 2 c) :=
        Finset.sum_le_sum fun J _ ↦ card_advSubcubeBand_mem_le m q hq hc J
    _ = 3 * Real.logb 2 c * (advNumStrips m c : ℝ) ^ (q - 1) := by
        simp [nsmul_eq_mul, mul_comm]

/-- Sum of `advSubcubeDensity C q ε i c J` over `i : Fin n` is bounded by
`q / (1 - binEntropy2 (1 / 2 + ε / 4))` via `card_stdHeavyBitSet_le`. -/
theorem sum_advSubcubeDensity_le {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) (q : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (c : ℝ)
    (J : Fin (q - 1) → Fin (advNumStrips m c)) :
    (∑ i : Fin n, advSubcubeDensity C q ε i c J) ≤
      (q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4)) := by
  have hden_pos : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) :=
    one_sub_binEntropy2_half_add_pos (by linarith) (by linarith)
  by_cases h0 : (advSubcube m q c J).card = 0
  · simp only [advSubcubeDensity_def, h0, ↓reduceIte, Finset.sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg q) hden_pos.le
  · have hc_pos : (0 : ℝ) < ((advSubcube m q c J).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have h1 : ∀ i : Fin n, ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ) =
        ∑ T' ∈ advSubcube m q c J, if T' ∈ advGoodGapTuples C q ε i then (1 : ℝ) else 0 :=
      fun i ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
    have h2 : ∀ T' ∈ advSubcube m q c J,
        (∑ i : Fin n, if T' ∈ advGoodGapTuples C q ε i then (1 : ℝ) else 0) =
          ((stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩).card : ℝ) := fun T' _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext i; rw [Finset.mem_filter, mem_heavyBitSet_iff, mem_advGoodGapTuples_iff]
      simp
    have hsum_card : (∑ i : Fin n, ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ)) ≤
        ((advSubcube m q c J).card : ℝ) * ((q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) := by
      simp_rw [h1]; rw [Finset.sum_comm]
      calc
        ∑ T' ∈ advSubcube m q c J,
            (∑ i : Fin n, if T' ∈ advGoodGapTuples C q ε i then (1 : ℝ) else 0)
          = ∑ T' ∈ advSubcube m q c J,
              ((stdHeavyBitSet C q ε ⟨T'.toFinset, T'.card_toFinset⟩).card : ℝ) :=
            Finset.sum_congr rfl h2
        _ ≤ ∑ _T' ∈ advSubcube m q c J, (q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4)) :=
            Finset.sum_le_sum fun T' _ ↦ card_stdHeavyBitSet_le C q hε0 _
        _ = ((advSubcube m q c J).card : ℝ) * ((q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) := by
            simp [nsmul_eq_mul]
    have hrew : (∑ i : Fin n, advSubcubeDensity C q ε i c J) =
        (∑ i : Fin n, ((advSubcube m q c J ∩ advGoodGapTuples C q ε i).card : ℝ)) /
          ((advSubcube m q c J).card : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by simp [advSubcubeDensity_def, h0]
    rw [hrew, div_le_iff₀ hc_pos]
    exact hsum_card.trans_eq (mul_comm _ _)

/-- **Claim 11** (`clm:beta_ub`, `nonlinear-general_adversarial.tex:65-86`):
$\sum_{i=1}^n \sum_{\tau} \beta_{\tau, i} \le
3 q \log_2 c \cdot t^{q - 1} / (1 - \mathcal{H}(1/2 + \varepsilon / 4))$. -/
theorem claim_beta_ub {n m q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool)) :
    (∑ i : Fin n, ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ) ≤
      3 * (q : ℝ) * Real.logb 2 (advGapConst q ε) *
        (advNumStrips m (advGapConst q ε) : ℝ) ^ (q - 1) /
        (1 - binEntropy2 (1 / 2 + ε / 4)) := by
  let c := advGapConst q ε
  have hc4 : 4 ≤ c := (four_lt_advGapConst hq hε0 hε1).le
  have hden_pos : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) :=
    one_sub_binEntropy2_half_add_pos (by linarith) (by linarith)
  have hper_tau : ∀ τ : Fin (oblNumLayers m), (∑ i : Fin n, advBetaMax C hq ε i τ) ≤
      ((advSubcubeBand m q hq c τ).card : ℝ) * ((q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) :=
    fun τ ↦ by
      calc
        ∑ i : Fin n, advBetaMax C hq ε i τ
          ≤ ∑ i : Fin n, ∑ J ∈ advSubcubeBand m q hq c τ, advSubcubeDensity C q ε i c J :=
            Finset.sum_le_sum fun i _ ↦ advBetaMax_le_sum C hq ε i τ
        _ = ∑ J ∈ advSubcubeBand m q hq c τ, ∑ i : Fin n, advSubcubeDensity C q ε i c J :=
            Finset.sum_comm
        _ ≤ ((advSubcubeBand m q hq c τ).card : ℝ) *
              ((q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) :=
            (Finset.sum_le_sum fun J _ ↦ sum_advSubcubeDensity_le C q hε0 hε1 c J).trans_eq
              (by simp [nsmul_eq_mul])
  calc
    (∑ i : Fin n, ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ)
      = ∑ τ : Fin (oblNumLayers m), ∑ i : Fin n, advBetaMax C hq ε i τ := Finset.sum_comm
    _ ≤ (∑ τ : Fin (oblNumLayers m), ((advSubcubeBand m q hq c τ).card : ℝ)) *
          ((q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun τ _ ↦ hper_tau τ
    _ ≤ (3 * Real.logb 2 c * (advNumStrips m c : ℝ) ^ (q - 1)) *
          ((q : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) :=
        mul_le_mul_of_nonneg_right (sum_card_advSubcubeBand_le m q hq hc4) (by positivity)
    _ = 3 * (q : ℝ) * Real.logb 2 c * (advNumStrips m c : ℝ) ^ (q - 1) /
          (1 - binEntropy2 (1 / 2 + ε / 4)) := by ring

/-! ### Theorem 3 Part 1 (`thm:obliviousLBcombined`) and Corollary 3 Part 1 (`cor:adaptive`) -/

/-- Universal polynomial constant `C_adv = 2 ^ 18` in Theorem 3 Part 1. -/
def advPolyConst : ℝ := (2 : ℝ) ^ 18

theorem advPolyConst_def : advPolyConst = (2 : ℝ) ^ 18 := by rfl

/-- Universal exponential rate constant `c_adv = 2 ^ (-28)` in Theorem 3 Part 1. -/
noncomputable def advExpConst : ℝ := ((2 : ℝ) ^ 28)⁻¹

theorem advExpConst_def : advExpConst = ((2 : ℝ) ^ 28)⁻¹ := by rfl

/-- Universal exponential rate constant `c_adv / 8 = 2 ^ (-31)` in Corollary 3 Part 1. -/
noncomputable def advAdaptExpConst : ℝ := ((2 : ℝ) ^ 31)⁻¹

theorem advAdaptExpConst_def : advAdaptExpConst = ((2 : ℝ) ^ 31)⁻¹ := by rfl

/-- Minimum message-length threshold `max q ⌈(8 / δ ^ 2) * Real.log (64 / ε)⌉` for Theorem 3
Part 1. -/
noncomputable def advMinN (q : ℕ) (δ ε : ℝ) : ℕ :=
  max q (Nat.ceil ((8 / δ ^ 2) * Real.log (64 / ε)))

theorem advMinN_def (q : ℕ) (δ ε : ℝ) :
    advMinN q δ ε = max q (Nat.ceil ((8 / δ ^ 2) * Real.log (64 / ε))) := by rfl

theorem advPolyConst_pos : 0 < advPolyConst := by rw [advPolyConst_def]; positivity
theorem advExpConst_pos : 0 < advExpConst := by rw [advExpConst_def]; positivity
theorem advAdaptExpConst_pos : 0 < advAdaptExpConst := by rw [advAdaptExpConst_def]; positivity

/-- Explicit non-adaptive exponential rate function for Theorem 3 Part 1. -/
noncomputable def advExpRate (q : ℕ) (δ ε : ℝ) : ℝ :=
  advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4))

theorem advExpRate_def (q : ℕ) (δ ε : ℝ) :
    advExpRate q δ ε =
      advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) := by rfl

theorem advExpRate_pos {q : ℕ} (hq : 3 ≤ q) {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    0 < advExpRate q δ ε := by
  have hL : (7 / 4 : ℝ) < Real.log ((q : ℝ) / ε) := seven_quarters_lt_log_div hq hε0 hε1
  rw [advExpRate_def]
  exact mul_pos advExpConst_pos (Real.rpow_pos_of_pos (by positivity) _)

/-- **Theorem 3 Part 1 (polynomial-in-`log m` form, explicit `m` hypothesis)**
(`thm:obliviousLBcombined`, `nonlinear-general_adversarial.tex:96-110`). -/
theorem obliviousLB_adv_poly_of_ge {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ))
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    (n : ℝ) ≤ (1 / ε ^ 3) * (advPolyConst * (Real.log ((q : ℝ) / ε)) ^ 2 / δ) ^ q *
      (Real.logb 2 (m : ℝ) + 2) ^ (2 * q - 4) := by
  obtain ⟨Dec, hDec⟩ := (isNonAdaptiveInsdelLDC_def q δ ε C).mp hC
  have hm : 1 ≤ m := by omega
  have hL : (7 / 4 : ℝ) < Real.log ((q : ℝ) / ε) := seven_quarters_lt_log_div hq hε0 hε1
  let c := advGapConst q ε; let L := Real.log ((q : ℝ) / ε); let M := Real.logb 2 (m : ℝ) + 2
  have hc7 : 7 < c := seven_lt_advGapConst hq hε0 hε1
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos (by norm_num)).le
  have ht_le : (advNumStrips m c : ℝ) ≤ M :=
    advNumStrips_le_logb_add_two hm (two_le_advGapConst hq hε0 hε1)
  have hcomb : (n : ℝ) * (ε / (8 * advEta q δ * (2 * c ^ 2) ^ (q - 1) * M ^ (q - 3))) ≤
      3 * (q : ℝ) * Real.logb 2 c * (advNumStrips m c : ℝ) ^ (q - 1) /
        (1 - binEntropy2 (1 / 2 + ε / 4)) := by
    have hlb : (∑ _i : Fin n,
          ε / (8 * advEta q δ * (2 * c ^ 2) ^ (q - 1) * M ^ (q - 3))) ≤
        ∑ i : Fin n, ∑ τ : Fin (oblNumLayers m), advBetaMax C hq ε i τ :=
      Finset.sum_le_sum fun i _ ↦
        claim_beta_lb_of_isNonAdaptiveInsdelLDC hq hqm hδ0 hδ_half.le hε0 hε1 hm_bad hDec i
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlb
    exact hlb.trans (claim_beta_ub hq hε0 hε1 C)
  have hden_pos : 0 < 8 * advEta q δ * (2 * c ^ 2) ^ (q - 1) * M ^ (q - 3) := by
    have := advEta_pos q hδ0; positivity
  have hH_ge : (1 / 96 : ℝ) * ε ^ 2 ≤ 1 - binEntropy2 (1 / 2 + ε / 4) := by
    have h1 := one_sub_binEntropy2_half_add_ge
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |ε / 4| ≤ 1 / 2)
    have hsq : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith [half_lt_log_two]
    nlinarith
  have hH_pos : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) :=
    one_sub_binEntropy2_half_add_pos (by linarith) (by linarith)
  have hpowM : (advNumStrips m c : ℝ) ^ (q - 1) * M ^ (q - 3) ≤ M ^ (2 * q - 4) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le _)
      (by positivity)).trans_eq ?_
    rw [← pow_add, show (q - 1) + (q - 3) = 2 * q - 4 by omega]
  have hlogc_nn : 0 ≤ Real.logb 2 c :=
    div_nonneg (Real.log_nonneg (by linarith : 1 ≤ c)) (Real.log_pos (by norm_num)).le
  have hn_step1 : (n : ℝ) ≤ (1 / (ε * (1 - binEntropy2 (1 / 2 + ε / 4)))) *
      (24 * (q : ℝ) * Real.logb 2 c * advEta q δ * (2 * c ^ 2) ^ (q - 1)) * M ^ (2 * q - 4) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (div_nonneg hden_pos.le hε0.le)
    have heta_ne : advEta q δ ≠ 0 := (advEta_pos q hδ0).ne'
    have hM_ne : M ≠ 0 := by dsimp only [M]; linarith
    have hc_ne : c ≠ 0 := by linarith
    rw [show (n : ℝ) * (ε / (8 * advEta q δ * (2 * c ^ 2) ^ (q - 1) * M ^ (q - 3))) *
        (8 * advEta q δ * (2 * c ^ 2) ^ (q - 1) * M ^ (q - 3) / ε) = (n : ℝ) by
      field_simp [hε0.ne', heta_ne, hM_ne, hc_ne]] at hmul
    have hR : (3 * (q : ℝ) * Real.logb 2 c * (advNumStrips m c : ℝ) ^ (q - 1) /
          (1 - binEntropy2 (1 / 2 + ε / 4))) *
          (8 * advEta q δ * (2 * c ^ 2) ^ (q - 1) * M ^ (q - 3) / ε) =
        (1 / (ε * (1 - binEntropy2 (1 / 2 + ε / 4)))) *
          (24 * (q : ℝ) * Real.logb 2 c * advEta q δ * (2 * c ^ 2) ^ (q - 1)) *
          ((advNumStrips m c : ℝ) ^ (q - 1) * M ^ (q - 3)) := by
      field_simp [hε0.ne', hH_pos.ne']; ring
    have := advEta_pos q hδ0
    exact hmul.trans (hR.symm ▸ mul_le_mul_of_nonneg_left hpowM (by positivity))
  have heps_inv : 1 / (ε * (1 - binEntropy2 (1 / 2 + ε / 4))) ≤ 96 / ε ^ 3 := by
    rw [div_le_div_iff₀ (mul_pos hε0 hH_pos) (by positivity)]; nlinarith
  have hlogb_c_le : Real.logb 2 c ≤ 8 * L ^ 2 := by
    have hlogc_le : Real.log c ≤ c := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < c)]
    have h1 := div_le_div₀ (by linarith) hlogc_le (by norm_num : (0 : ℝ) < 1 / 2) half_lt_log_two.le
    rw [show Real.log c / Real.log 2 = Real.logb 2 c from rfl,
      show c / (1 / 2 : ℝ) = 8 * L by rw [show c = 4 * L from rfl]; ring] at h1
    nlinarith
  have h2c2_eq : (2 * c ^ 2) ^ (q - 1) = (32 : ℝ) ^ (q - 1) * (L ^ 2) ^ (q - 1) := by
    rw [show 2 * c ^ 2 = 32 * L ^ 2 by dsimp only [c, advGapConst, L]; ring, mul_pow]
  have hnum_le : (96 : ℝ) * (24 * (q : ℝ) * (8 * L ^ 2) * advEta q δ *
      ((32 : ℝ) ^ (q - 1) * (L ^ 2) ^ (q - 1))) ≤ (advPolyConst * L ^ 2 / δ) ^ q := by
    have h576 : (576 : ℝ) ≤ (9 : ℝ) ^ q :=
      (by norm_num : (576 : ℝ) ≤ (9 : ℝ) ^ 3).trans (pow_le_pow_right₀ (by norm_num) hq)
    have hq_pow : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
    have h32 : (32 : ℝ) * (32 : ℝ) ^ (q - 1) = (32 : ℝ) ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hLp : L ^ 2 * (L ^ 2) ^ (q - 1) = (L ^ 2) ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    calc
      (96 : ℝ) * (24 * (q : ℝ) * (8 * L ^ 2) * advEta q δ *
          ((32 : ℝ) ^ (q - 1) * (L ^ 2) ^ (q - 1)))
        = 576 * (q : ℝ) * (32 : ℝ) ^ q * ((256 : ℝ) ^ q / δ ^ q) * (L ^ 2) ^ q := by
          rw [advEta_def, div_pow, ← h32, ← hLp]; ring
      _ ≤ (9 : ℝ) ^ q * (2 : ℝ) ^ q * (32 : ℝ) ^ q * ((256 : ℝ) ^ q / δ ^ q) * (L ^ 2) ^ q := by
          have h576q := mul_le_mul h576 hq_pow (Nat.cast_nonneg q) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h576q (by positivity)) (by positivity)) (by positivity)
      _ = ((9 * 2 * 32 * 256 : ℝ) * L ^ 2 / δ) ^ q := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ (advPolyConst * L ^ 2 / δ) ^ q := by
          refine pow_le_pow_left₀ (by positivity) ?_ q
          have hc_le : (9 * 2 * 32 * 256 : ℝ) ≤ advPolyConst := by rw [advPolyConst_def]; norm_num
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity)) hδ0.le
  have := advEta_pos q hδ0
  refine hn_step1.trans ?_
  calc
    (1 / (ε * (1 - binEntropy2 (1 / 2 + ε / 4)))) *
        (24 * (q : ℝ) * Real.logb 2 c * advEta q δ * (2 * c ^ 2) ^ (q - 1)) * M ^ (2 * q - 4)
      ≤ (96 / ε ^ 3) * (24 * (q : ℝ) * (8 * L ^ 2) * advEta q δ *
          ((32 : ℝ) ^ (q - 1) * (L ^ 2) ^ (q - 1))) * M ^ (2 * q - 4) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul heps_inv ?_ (by positivity) (by positivity))
          (by positivity)
        rw [h2c2_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogb_c_le (by positivity)) (by positivity)) (by positivity)
    _ = (1 / ε ^ 3) * ((96 : ℝ) * (24 * (q : ℝ) * (8 * L ^ 2) * advEta q δ *
          ((32 : ℝ) ^ (q - 1) * (L ^ 2) ^ (q - 1)))) * M ^ (2 * q - 4) := by ring
    _ ≤ (1 / ε ^ 3) * (advPolyConst * L ^ 2 / δ) ^ q * M ^ (2 * q - 4) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum_le (by positivity)) (by positivity)

/-- **Theorem 3 Part 1 (exponential form, explicit `m` hypothesis)**
(`thm:obliviousLBcombined`, `nonlinear-general_adversarial.tex:112-115`). -/
theorem obliviousLB_adv_exp_of_ge {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hqm : q ≤ m)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ))
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    Real.exp (advExpConst *
        (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hm : 1 ≤ m := by omega
  have h2q4_pos : 0 < 2 * (q : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, mul_zero]
    rw [Real.zero_rpow (inv_ne_zero h2q4_pos.ne'), mul_zero, Real.exp_zero]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · have hpoly := obliviousLB_adv_poly_of_ge hq hqm hδ0 hδ_half hε0 hε1 hm_bad hC
    have hL : (7 / 4 : ℝ) < Real.log ((q : ℝ) / ε) := seven_quarters_lt_log_div hq hε0 hε1
    let L := Real.log ((q : ℝ) / ε); let M := Real.logb 2 (m : ℝ) + 2
    let A := advPolyConst * L ^ 2 / δ
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hM_eq : M = Real.log (4 * (m : ℝ)) / Real.log 2 := by
      dsimp only [M]
      rw [Real.logb, Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Nat.cast_ofNat, add_div, mul_div_assoc, div_self hlog2_pos.ne', mul_one,
        add_comm]
    have hM_nn : 0 ≤ M := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : 0 ≤ Real.logb 2 (m : ℝ) := div_nonneg (Real.log_nonneg hmR) hlog2_pos.le
      dsimp only [M]; linarith
    have hA_pos : 0 < A := by have := advPolyConst_pos; positivity
    have hmul_poly : (ε ^ 3 * (n : ℝ)) * A⁻¹ ^ q ≤ M ^ (2 * q - 4) := by
      have h1 := mul_le_mul_of_nonneg_left hpoly (mul_nonneg (pow_nonneg hε0.le 3)
        (pow_nonneg (inv_nonneg.mpr hA_pos.le) q))
      rw [show (ε ^ 3 * A⁻¹ ^ q) * (n : ℝ) = (ε ^ 3 * (n : ℝ)) * A⁻¹ ^ q by ring] at h1
      refine h1.trans_eq ?_
      rw [show (ε ^ 3 * A⁻¹ ^ q) * ((1 / ε ^ 3) * A ^ q * M ^ (2 * q - 4)) =
          (ε ^ 3 * (1 / ε ^ 3)) * (A⁻¹ ^ q * A ^ q) * M ^ (2 * q - 4) by ring,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero q hA_pos.ne'),
        mul_one_div_cancel (pow_ne_zero 3 hε0.ne'), one_mul, one_mul]
    have hrpow := Real.rpow_le_rpow (by positivity) hmul_poly (inv_nonneg.mpr h2q4_pos.le)
    have h2q4_nat : ((2 * q - 4 : ℕ) : ℝ) = 2 * (q : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ 2 * q)]; push_cast; ring
    have hRHS_rpow : (M ^ (2 * q - 4)) ^ ((2 * (q : ℝ) - 4)⁻¹) = M := by
      rw [← Real.rpow_natCast M (2 * q - 4), h2q4_nat,
        ← Real.rpow_mul hM_nn, mul_inv_cancel₀ h2q4_pos.ne', Real.rpow_one]
    have hB_eq : A⁻¹ = advPolyConst⁻¹ * (δ / L ^ 2) := by
      dsimp only [A]; field_simp [advPolyConst_pos.ne', hδ0.ne', (by linarith : L ≠ 0)]
    have hLHS_rpow : ((ε ^ 3 * (n : ℝ)) * A⁻¹ ^ q) ^ ((2 * (q : ℝ) - 4)⁻¹) =
        (advPolyConst⁻¹ ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
          (δ / L ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4))) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast A⁻¹ q,
        ← Real.rpow_mul (inv_nonneg.mpr hA_pos.le), ← div_eq_mul_inv, hB_eq,
        Real.mul_rpow (inv_nonneg.mpr advPolyConst_pos.le) (by positivity)]
      ring
    rw [hRHS_rpow, hLHS_rpow, hM_eq] at hrpow
    have hmul_log := mul_le_mul_of_nonneg_right hrpow hlog2_pos.le
    rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul_log
    have hr_le : (q : ℝ) / (2 * (q : ℝ) - 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ h2q4_pos]
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hC_rpow : advPolyConst ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) ≤ (2 : ℝ) ^ 27 := by
      refine (Real.rpow_le_rpow_of_exponent_le
        (by rw [advPolyConst_def]; norm_num) hr_le).trans_eq ?_
      rw [advPolyConst_def, ← Real.rpow_natCast (2 : ℝ) 18, ← Real.rpow_mul (by norm_num),
        show ((18 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hC_inv_ge : ((2 : ℝ) ^ 27)⁻¹ ≤ advPolyConst⁻¹ ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) := by
      rw [Real.inv_rpow advPolyConst_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos advPolyConst_pos _) hC_rpow
    have hcoeff : advExpConst ≤ Real.log 2 * advPolyConst⁻¹ ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) := by
      rw [advExpConst_def]
      exact (by norm_num : ((2 : ℝ) ^ 28)⁻¹ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ 27)⁻¹).trans
        (mul_le_mul half_lt_log_two.le hC_inv_ge (by positivity) (by positivity))
    have hexp_le : advExpConst * (δ / L ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) ≤ Real.log (4 * (m : ℝ)) := by
      calc
        _ ≤ (Real.log 2 * advPolyConst⁻¹ ^ ((q : ℝ) / (2 * (q : ℝ) - 4))) *
              (δ / L ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
              (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity))
              (by positivity)
        _ = (advPolyConst⁻¹ ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
              (δ / L ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
              (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) * Real.log 2 := by ring
        _ ≤ Real.log (4 * (m : ℝ)) := hmul_log
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (by positivity))

/-- **Theorem 3 Part 1 (`q = 3` specialization, explicit `m` hypothesis)**. -/
theorem obliviousLB_adv_exp_q3_of_ge {n m : ℕ} {δ ε : ℝ} (hm3 : 3 ≤ m)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ))
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC 3 δ ε C) :
    Real.exp (advExpConst * (δ / (Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ) := by
  have h := obliviousLB_adv_exp_of_ge (q := 3) le_rfl hm3 hδ0 hδ_half hε0 hε1 hm_bad hC
  have hsqrt : (ε ^ 3 * (n : ℝ)) ^ ((2 * (3 : ℝ) - 4)⁻¹) = Real.sqrt (ε ^ 3 * (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  have h32 : (3 : ℝ) / (2 * (3 : ℝ) - 4) = (3 / 2 : ℝ) := by norm_num
  simpa only [Nat.cast_ofNat, hsqrt, h32] using h

/-- **Theorem 3 Part 1 (`q ≥ 4` specialization, explicit `m` hypothesis)**. -/
theorem obliviousLB_adv_exp_qge4_of_ge {n m q : ℕ} {δ ε : ℝ} (hq : 4 ≤ q) (hqm : q ≤ m)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ))
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    Real.exp (advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have h := obliviousLB_adv_exp_of_ge (by omega : 3 ≤ q) hqm hδ0 hδ_half hε0 hε1 hm_bad hC
  have hL := seven_quarters_lt_log_div (by omega : 3 ≤ q) hε0 hε1
  have hr := adv_qge4_rpow_le hq hδ0 (by linarith) (by linarith)
  have hexp : advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) ≤
      advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr advExpConst_pos.le) (by positivity)
  exact (Real.exp_le_exp.mpr hexp).trans h

private theorem adv_params_of_minN {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hn_min : advMinN q δ ε ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    1 ≤ n ∧ q ≤ m ∧ δ < 1 / 2 ∧ ε ≤ 1 / 2 ∧ (8 / δ ^ 2) * Real.log (64 / ε) ≤ (m : ℝ) := by
  rw [advMinN_def] at hn_min
  have hqn : q ≤ n := (le_max_left _ _).trans hn_min
  have hn1 : 1 ≤ n := by omega
  have hnm : n ≤ m := hC.isInsdelLDC.le_length hδ0.le hε0
  have hn_bad : (8 / δ ^ 2) * Real.log (64 / ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn_min)
  exact ⟨hn1, hqn.trans hnm, hC.isInsdelLDC.delta_lt_half hn1 hε0,
    hC.isInsdelLDC.eps_le_half hn1 hδ0.le, hn_bad.trans (by exact_mod_cast hnm)⟩

/-- **Theorem 3 Part 1 (polynomial form, no `m` hypothesis)** (`thm:obliviousLBcombined`). -/
theorem obliviousLB_adv_poly {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN q δ ε ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    (n : ℝ) ≤ (1 / ε ^ 3) * (advPolyConst * (Real.log ((q : ℝ) / ε)) ^ 2 / δ) ^ q *
      (Real.logb 2 (m : ℝ) + 2) ^ (2 * q - 4) := by
  obtain ⟨_, hqm, hδ_half, hε1, hm_bad⟩ := adv_params_of_minN hq hδ0 hε0 hn_min hC
  exact obliviousLB_adv_poly_of_ge hq hqm hδ0 hδ_half hε0 hε1 hm_bad hC

/-- **Theorem 3 Part 1 (general `q ≥ 3` exponential form, no `m` hypothesis)**
(`thm:obliviousLBcombined`). -/
theorem obliviousLB_adv_exp {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN q δ ε ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    Real.exp (advExpConst *
        (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨_, hqm, hδ_half, hε1, hm_bad⟩ := adv_params_of_minN hq hδ0 hε0 hn_min hC
  exact obliviousLB_adv_exp_of_ge hq hqm hδ0 hδ_half hε0 hε1 hm_bad hC

/-- **Theorem 3 Part 1 (`q = 3` specialization, no `m` hypothesis)** (`thm:obliviousLBcombined`). -/
theorem obliviousLB_adv_exp_q3 {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN 3 δ ε ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC 3 δ ε C) :
    Real.exp (advExpConst * (δ / (Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ) := by
  obtain ⟨_, hm3, hδ_half, hε1, hm_bad⟩ := adv_params_of_minN (q := 3) le_rfl hδ0 hε0 hn_min hC
  exact obliviousLB_adv_exp_q3_of_ge hm3 hδ0 hδ_half hε0 hε1 hm_bad hC

/-- **Theorem 3 Part 1 (`q ≥ 4` specialization, no `m` hypothesis)** (`thm:obliviousLBcombined`). -/
theorem obliviousLB_adv_exp_qge4 {n m q : ℕ} {δ ε : ℝ} (hq : 4 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN q δ ε ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    Real.exp (advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨_, hqm, hδ_half, hε1, hm_bad⟩ := adv_params_of_minN (by omega : 3 ≤ q) hδ0 hε0 hn_min hC
  exact obliviousLB_adv_exp_qge4_of_ge hq hqm hδ0 hδ_half hε0 hε1 hm_bad hC

/-- **Corollary 3 Part 1 (adaptive decoders, general `q ≥ 3`)** (`cor:adaptive`,
`intro.tex:123-133`): via the Katz--Trevisan reduction `isNonAdaptiveInsdelLDC_of_isInsdelLDC`. -/
theorem adaptiveLB_adv_exp {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC q δ ε C) :
    Real.exp (advAdaptExpConst *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hC_na : IsNonAdaptiveInsdelLDC q δ (ε / (2 : ℝ) ^ (q - 1)) C := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using
      isNonAdaptiveInsdelLDC_of_isInsdelLDC (by omega : 1 ≤ q) hC
  let ε' := ε / (2 : ℝ) ^ (q - 1)
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨_, _, _, hε'1, _⟩ := adv_params_of_minN hq hδ0 hε'_pos hn_min hC_na
  have hna := obliviousLB_adv_exp hq hδ0 hε'_pos hn_min hC_na
  have hL'_pos : 0 < Real.log ((q : ℝ) / ε') := by
    linarith [seven_quarters_lt_log_div hq hε'_pos hε'1]
  have hL'_le : Real.log ((q : ℝ) / ε') ≤ (q : ℝ) + Real.log ((q : ℝ) / ε) := by
    have hrew : (q : ℝ) / ε' = (2 : ℝ) ^ (q - 1) * ((q : ℝ) / ε) := by dsimp only [ε']; field_simp
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hq_sub : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    nlinarith [log_two_le_one, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h2q4_pos : 0 < 2 * (q : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hratio_le : δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2 ≤ δ / (Real.log ((q : ℝ) / ε')) ^ 2 :=
    div_le_div_of_nonneg_left hδ0.le (sq_pos_of_pos hL'_pos) (pow_le_pow_left₀ hL'_pos.le hL'_le 2)
  have hrpow1 : (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) ≤
      (δ / (Real.log ((q : ℝ) / ε')) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) :=
    Real.rpow_le_rpow (by positivity) hratio_le (div_nonneg (Nat.cast_nonneg q) h2q4_pos.le)
  have heps3 : ε' ^ 3 * (n : ℝ) = ((2 : ℝ) ^ (3 * (q - 1)))⁻¹ * (ε ^ 3 * (n : ℝ)) := by
    dsimp only [ε']; rw [div_pow, ← pow_mul]; ring
  have h2_pow_le : (2 : ℝ) ^ (((3 * (q - 1) : ℕ) : ℝ) * (2 * (q : ℝ) - 4)⁻¹) ≤ (8 : ℝ) := by
    have hmul_le : ((3 * (q - 1) : ℕ) : ℝ) * (2 * (q : ℝ) - 4)⁻¹ ≤ (3 : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2q4_pos]
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul_le).trans_eq (by norm_num)
  have hinv_ge : (1 / 8 : ℝ) ≤ ((2 : ℝ) ^ (3 * (q - 1)))⁻¹ ^ ((2 * (q : ℝ) - 4)⁻¹) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (3 * (q - 1)),
      ← Real.rpow_mul (by norm_num)]
    simpa [one_div] using inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h2_pow_le
  have hrpow2 : (1 / 8 : ℝ) * (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) ≤
      (ε' ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) :=
    (mul_le_mul_of_nonneg_right hinv_ge (by positivity)).trans_eq
      (by rw [← Real.mul_rpow (by positivity) (by positivity), ← heps3])
  have hexp_le : advAdaptExpConst *
      (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) ≤
      advExpConst * (δ / (Real.log ((q : ℝ) / ε')) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
      (ε' ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) := by
    have := advExpConst_pos
    rw [show advAdaptExpConst = advExpConst * (1 / 8 : ℝ) by
      rw [advAdaptExpConst_def, advExpConst_def]; norm_num,
      show advExpConst * (1 / 8 : ℝ) *
          (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) =
        advExpConst *
          (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
          ((1 / 8 : ℝ) * (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 advExpConst_pos.le) hrpow2
      (by positivity) (by positivity)
  exact (Real.exp_le_exp.mpr hexp_le).trans hna

/-- **Corollary 3 Part 1 (`q = 3` adaptive specialization)** (`cor:adaptive`, `intro.tex:129`). -/
theorem adaptiveLB_adv_exp_q3 {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN 3 δ (ε / 4) ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC 3 δ ε C) :
    Real.exp (advAdaptExpConst * (δ / (3 + Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ) := by
  have hn' : advMinN 3 δ (ε / (2 : ℝ) ^ (3 - 1)) ≤ n := by
    simpa only [show (3 - 1 : ℕ) = 2 by rfl, show (2 : ℝ) ^ 2 = 4 by norm_num] using hn_min
  have h := adaptiveLB_adv_exp (q := 3) le_rfl hδ0 hε0 hn' hC
  have hsqrt : (ε ^ 3 * (n : ℝ)) ^ ((2 * (3 : ℝ) - 4)⁻¹) = Real.sqrt (ε ^ 3 * (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  have h32 : (3 : ℝ) / (2 * (3 : ℝ) - 4) = (3 / 2 : ℝ) := by norm_num
  simpa only [Nat.cast_ofNat, hsqrt, h32] using h

/-- **Corollary 3 Part 1 (`q ≥ 4` adaptive specialization)** (`cor:adaptive`, `intro.tex:130`). -/
theorem adaptiveLB_adv_exp_qge4 {n m q : ℕ} {δ ε : ℝ} (hq : 4 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hn_min : advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC q δ ε C) :
    Real.exp (advAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have h := adaptiveLB_adv_exp (by omega : 3 ≤ q) hδ0 hε0 hn_min hC
  have hn1 : 1 ≤ n := by rw [advMinN_def] at hn_min; have := (le_max_left _ _).trans hn_min; omega
  have hδ1 : δ ≤ 1 := (hC.delta_lt_half hn1 hε0).le.trans (by norm_num)
  have hε1 : ε ≤ 1 / 2 := hC.eps_le_half hn1 hδ0.le
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; nlinarith)
  have hr := adv_qge4_rpow_le hq hδ0 hδ1 (by linarith : 1 ≤ (q : ℝ) + Real.log ((q : ℝ) / ε))
  have hexp : advAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) ≤
      advAdaptExpConst *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr advAdaptExpConst_pos.le) (by positivity)
  exact (Real.exp_le_exp.mpr hexp).trans h

end Papers.arxiv_2111_01060
