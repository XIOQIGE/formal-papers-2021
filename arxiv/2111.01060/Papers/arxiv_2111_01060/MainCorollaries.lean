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

public import Papers.arxiv_2111_01060.AdversarialBounds
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.PrivateKeyBounds

import all Papers.arxiv_2111_01060.Defs

/-!
# Main Corollaries and Unified Lower Bounds (Theorem 3, Corollaries 3 and 4)

This module assembles the headline introduction insdel LDC bounds of Blocki, Cheng, Grigorescu,
Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable Codes for
Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean axioms:

1. **Monotone Query-Budget Lifting**:
   `NonAdaptiveRule.weaken`, `PrivKeyScheme.weaken`, `NonAdaptivePrivKeyScheme.weaken`,
   `IsNonAdaptiveInsdelLDC.mono_q`, `IsInsdelLDC.mono_q`,
   `IsPrivKeyInsdelLDCAtError.mono_q`, and `IsNonAdaptivePrivKeyInsdelLDCAtError.mono_q`.
2. **Theorem 3 Combined (`\label{thm:obliviousLBcombined}`, `intro.tex:92-111`)**:
   Unified packaging of Part 1 (adversarial channels) and Part 2 (private-key setting).
3. **Corollary 3 (`\label{cor:adaptive}`, `intro.tex:123-140`)**:
   Adaptive lower bounds in both the adversarial-channel model (`AdversarialBounds`) and the
   private-key / oblivious-channel model with simplified denominator
   $(q + \ln(q / \varepsilon))^2$ and constant `oblAdaptExpConst := oblExpConst / 4`.
4. **Corollary 4 (`\label{cor:super-constant-query-obl}`, `intro.tex:145-153`)**:
   Super-constant query lower bounds for adaptive public-key and private-key insdel LDCs in the
   $q = O(\log \log n)$, $q \le \frac{\ln n}{2 c \ln \ln n}$ ($c > 3$), and $m = \mathrm{poly}(n)$
   regimes (both quantitative fooling-error bounds and negligible-error corollaries).

## Main declarations

* `Papers.arxiv_2111_01060.IsInsdelLDC.mono_q`,
  `Papers.arxiv_2111_01060.IsPrivKeyInsdelLDCAtError.mono_q`: Monotone query lifting.
* `Papers.arxiv_2111_01060.theorem3_obliviousLB_combined`: Theorem 3 combined.
* `Papers.arxiv_2111_01060.oblAdaptExpConst`,
  `Papers.arxiv_2111_01060.adaptiveLB_obl_exp`,
  `Papers.arxiv_2111_01060.adaptiveLB_privKey_exp`,
  `Papers.arxiv_2111_01060.corollary3_adaptive_combined`: Corollary 3.
* `Papers.arxiv_2111_01060.cor4_analytic_item2a_scaled`,
  `Papers.arxiv_2111_01060.cor4_item2b_of_item2a`: Analytic kernels for Corollary 4.
* `Papers.arxiv_2111_01060.corollary4_publicKey_item1`,
  `Papers.arxiv_2111_01060.corollary4_publicKey_item2a`,
  `Papers.arxiv_2111_01060.corollary4_publicKey_item2b`,
  `Papers.arxiv_2111_01060.corollary4_privKey_item1`,
  `Papers.arxiv_2111_01060.corollary4_privKey_item2a`,
  `Papers.arxiv_2111_01060.corollary4_privKey_item2b`: Corollary 4.

## Source correspondence

* Theorem 3 (`\label{thm:obliviousLBcombined}`, `intro.tex:92-111`) ↔ `theorem3_obliviousLB_*`.
* Corollary 3 (`\label{cor:adaptive}`, `intro.tex:123-140`) ↔ `oblAdaptExpConst`,
  `adaptiveLB_obl_exp`, `adaptiveLB_privKey_exp`, `corollary3_adaptive_*`.
* Corollary 4 (`\label{cor:super-constant-query-obl}`, `intro.tex:145-153`) ↔ `corollary4_*`.
-/

public section

namespace Papers.arxiv_2111_01060

universe u

/-! ### Monotone query-budget lifting (`mono_q`) -/

/-- Increase the query budget of a `NonAdaptiveRule` from `q₁` to `q₂ ≥ q₁`. -/
def NonAdaptiveRule.weaken {α β : Type*} {m' q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (r : NonAdaptiveRule α β m' q₁) : NonAdaptiveRule α β m' q₂ where
  queries := r.queries
  card_le := r.card_le.trans hq
  combine := r.combine

@[simp]
theorem NonAdaptiveRule.eval_weaken {α β : Type*} {m' q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (r : NonAdaptiveRule α β m' q₁) (y : Fin m' → α) :
    (r.weaken hq).eval y = r.eval y := by
  rw [NonAdaptiveRule.eval_def, NonAdaptiveRule.eval_def]
  rfl

/-- Any non-adaptive `(q₁, δ, ε)`-insdel LDC is also a non-adaptive `(q₂, δ, ε)`-insdel LDC for
`q₁ ≤ q₂`. -/
theorem IsNonAdaptiveInsdelLDC.mono_q {q₁ q₂ n m : ℕ} {δ ε : ℝ} {α : Type*} [DecidableEq α]
    (hq : q₁ ≤ q₂) {C : (Fin n → Bool) → (Fin m → α)} (hC : IsNonAdaptiveInsdelLDC q₁ δ ε C) :
    IsNonAdaptiveInsdelLDC q₂ δ ε C := by
  rw [isNonAdaptiveInsdelLDC_def] at hC ⊢
  obtain ⟨Dec, hDec⟩ := hC
  refine ⟨fun m' i ↦ (Dec m' i).map (NonAdaptiveRule.weaken hq), fun x {m'} y hy i ↦ ?_⟩
  rw [nonAdaptiveDecProb_def, pmfEventProb_map]
  simp only [NonAdaptiveRule.eval_weaken]
  rw [← nonAdaptiveDecProb_def]
  exact hDec x y hy i

/-- Any adaptive `(q₁, δ, ε)`-insdel LDC is also an adaptive `(q₂, δ, ε)`-insdel LDC for
`q₁ ≤ q₂`. -/
theorem IsInsdelLDC.mono_q {q₁ q₂ n m : ℕ} {δ ε : ℝ} {α : Type*} [DecidableEq α]
    (hq : q₁ ≤ q₂) {C : (Fin n → Bool) → (Fin m → α)} (hC : IsInsdelLDC q₁ δ ε C) :
    IsInsdelLDC q₂ δ ε C := by
  rw [isInsdelLDC_def] at hC ⊢
  obtain ⟨Dec, hDec⟩ := hC
  refine ⟨fun m' i ↦ (Dec m' i).map (QueryTree.weaken hq), fun x {m'} y hy i ↦ ?_⟩
  rw [treeDecProb_def, pmfEventProb_map]
  simp only [QueryTree.eval_weaken]
  rw [← treeDecProb_def]
  exact hDec x y hy i

/-- Increase the query budget of a `PrivKeyScheme` from `q₁` to `q₂ ≥ q₁`. -/
noncomputable def PrivKeyScheme.weaken {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : PrivKeyScheme Key α n m q₁) : PrivKeyScheme Key α n m q₂ where
  keyDist := S.keyDist
  enc := S.enc
  dec R m' i := (S.dec R m' i).map (QueryTree.weaken hq)

@[simp]
theorem PrivKeyScheme.weaken_keyDist {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : PrivKeyScheme Key α n m q₁) :
    (S.weaken hq).keyDist = S.keyDist := by
  rfl

@[simp]
theorem PrivKeyScheme.weaken_enc {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : PrivKeyScheme Key α n m q₁) :
    (S.weaken hq).enc = S.enc := by
  rfl

@[simp]
theorem PrivKeyScheme.weaken_dec {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : PrivKeyScheme Key α n m q₁) (R : Key) (m' : ℕ) (i : Fin n) :
    (S.weaken hq).dec R m' i = (S.dec R m' i).map (QueryTree.weaken hq) := by
  rfl

/-- Increase the query budget of a `NonAdaptivePrivKeyScheme` from `q₁` to `q₂ ≥ q₁`. -/
noncomputable def NonAdaptivePrivKeyScheme.weaken {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : NonAdaptivePrivKeyScheme Key α n m q₁) : NonAdaptivePrivKeyScheme Key α n m q₂ where
  keyDist := S.keyDist
  enc := S.enc
  dec R m' i := (S.dec R m' i).map (NonAdaptiveRule.weaken hq)

@[simp]
theorem NonAdaptivePrivKeyScheme.weaken_keyDist {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : NonAdaptivePrivKeyScheme Key α n m q₁) :
    (S.weaken hq).keyDist = S.keyDist := by
  rfl

@[simp]
theorem NonAdaptivePrivKeyScheme.weaken_enc {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : NonAdaptivePrivKeyScheme Key α n m q₁) :
    (S.weaken hq).enc = S.enc := by
  rfl

@[simp]
theorem NonAdaptivePrivKeyScheme.weaken_dec {Key α : Type*} {n m q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (S : NonAdaptivePrivKeyScheme Key α n m q₁) (R : Key) (m' : ℕ) (i : Fin n) :
    (S.weaken hq).dec R m' i = (S.dec R m' i).map (NonAdaptiveRule.weaken hq) := by
  rfl

/-- Any adaptive `(q₁, δ, ε)` private-key insdel LDC with error bound `μ_err` remains secure with
the same parameters after weakening the query budget to `q₂ ≥ q₁`. -/
theorem IsPrivKeyInsdelLDCAtError.mono_q {Key α : Type*} [DecidableEq α] {n m q₁ q₂ : ℕ}
    {δ ε μ_err : ℝ} (hq : q₁ ≤ q₂) {S : PrivKeyScheme Key α n m q₁}
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    IsPrivKeyInsdelLDCAtError (S.weaken hq) δ ε μ_err := by
  classical
  rw [isPrivKeyInsdelLDCAtError_def] at hS ⊢
  intro A x
  have hfool_eq : ∀ R (w : Σ m' : ℕ, Fin m' → α),
      decide (IsFoolingWord (S.weaken hq) δ ε x R w) = decide (IsFoolingWord S δ ε x R w) := by
    intro R w
    congr 1
    apply propext
    rw [isFoolingWord_def, isFoolingWord_def, PrivKeyScheme.weaken_enc]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    rw [PrivKeyScheme.weaken_dec, treeDecProb_def, treeDecProb_def, pmfEventProb_map]
    simp only [QueryTree.eval_weaken]
  have hprob : privKeyFoolProb (S.weaken hq) δ ε A x = privKeyFoolProb S δ ε A x := by
    rw [privKeyFoolProb_def, privKeyFoolProb_def, PrivKeyScheme.weaken_keyDist]
    have hfn : (fun R ↦ (A x ((S.weaken hq).enc R x)).map fun w ↦
          decide (IsFoolingWord (S.weaken hq) δ ε x R w)) =
        (fun R ↦ (A x (S.enc R x)).map fun w ↦ decide (IsFoolingWord S δ ε x R w)) := by
      funext R
      rw [PrivKeyScheme.weaken_enc]
      congr 1
      funext w
      exact hfool_eq R w
    rw [hfn]
  rw [hprob]
  exact hS A x

/-- Non-adaptive query-budget monotonicity for private-key insdel LDCs. -/
theorem IsNonAdaptivePrivKeyInsdelLDCAtError.mono_q {Key α : Type*} [DecidableEq α]
    {n m q₁ q₂ : ℕ} {δ ε μ_err : ℝ} (hq : q₁ ≤ q₂)
    {S : NonAdaptivePrivKeyScheme Key α n m q₁}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    IsNonAdaptivePrivKeyInsdelLDCAtError (S.weaken hq) δ ε μ_err := by
  classical
  rw [isNonAdaptivePrivKeyInsdelLDCAtError_def, isPrivKeyInsdelLDCAtError_def] at hS ⊢
  intro A x
  have hdec_prob : ∀ R {m' : ℕ} (y : Fin m' → α) (i : Fin n) (b : Bool),
      treeDecProb ((S.weaken hq).toPrivKeyScheme.dec R m' i) y b =
        treeDecProb (S.toPrivKeyScheme.dec R m' i) y b := by
    intro R m' y i b
    rw [NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec, treeDecProb_toAdaptive,
      treeDecProb_toAdaptive, NonAdaptivePrivKeyScheme.weaken_dec, nonAdaptiveDecProb_def,
      nonAdaptiveDecProb_def, pmfEventProb_map]
    simp only [NonAdaptiveRule.eval_weaken]
  have hfool_eq : ∀ R (w : Σ m' : ℕ, Fin m' → α),
      decide (IsFoolingWord (S.weaken hq).toPrivKeyScheme δ ε x R w) =
        decide (IsFoolingWord S.toPrivKeyScheme δ ε x R w) := by
    intro R w
    congr 1
    apply propext
    rw [isFoolingWord_def, isFoolingWord_def, NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc, NonAdaptivePrivKeyScheme.weaken_enc]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    rw [hdec_prob R w.2 i (x i)]
  have hprob : privKeyFoolProb (S.weaken hq).toPrivKeyScheme δ ε A x =
      privKeyFoolProb S.toPrivKeyScheme δ ε A x := by
    rw [privKeyFoolProb_def, privKeyFoolProb_def, NonAdaptivePrivKeyScheme.toPrivKeyScheme_keyDist,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_keyDist, NonAdaptivePrivKeyScheme.weaken_keyDist]
    have hfn : (fun R ↦ (A x ((S.weaken hq).toPrivKeyScheme.enc R x)).map fun w ↦
          decide (IsFoolingWord (S.weaken hq).toPrivKeyScheme δ ε x R w)) =
        (fun R ↦ (A x (S.toPrivKeyScheme.enc R x)).map fun w ↦
          decide (IsFoolingWord S.toPrivKeyScheme δ ε x R w)) := by
      funext R
      rw [NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc,
        NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc, NonAdaptivePrivKeyScheme.weaken_enc]
      congr 1
      funext w
      exact hfool_eq R w
    rw [hfn]
  rw [hprob]
  exact hS A x

/-! ### Theorem 3 Combined (`thm:obliviousLBcombined`) -/

/-- **Theorem 3, Part 1 (`thm:obliviousLBcombined`, `intro.tex:95-101`)**:
Combined adversarial-channel non-adaptive lower bound for `q = 3` and `q ≥ 4`. -/
theorem theorem3_obliviousLB_adv {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hn_min : advMinN q δ ε ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC q δ ε C) :
    (q = 3 → Real.exp (advExpConst * (δ / (Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ)) ∧
    (4 ≤ q → Real.exp (advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact obliviousLB_adv_exp_q3 hδ0 hε0 hn_min hC
  · intro hq4
    exact obliviousLB_adv_exp_qge4 hq4 hδ0 hε0 hn_min hC

/-- **Theorem 3, Part 2 (`thm:obliviousLBcombined`, `intro.tex:104-108`)**:
Re-export of the non-adaptive private-key lower bound. -/
theorem theorem3_obliviousLB_privKey {Key : Type*} {n m q : ℕ} {δ ε μ_err : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / 16) {S : NonAdaptivePrivKeyScheme Key Bool n m q}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) :=
  obliviousLB_privKey_exp_lower_bound hn hq hδ0 hε0 hε1 hμ hS

/-- **Theorem 3 Combined (`\label{thm:obliviousLBcombined}`, `intro.tex:92-111`)**:
Unified statement packaging Part 1 (adversarial channels for `q = 3` and `q ≥ 4`) and Part 2
(private-key setting). -/
theorem theorem3_obliviousLB_combined {q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∀ {n m : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)},
      advMinN q δ ε ≤ n → IsNonAdaptiveInsdelLDC q δ ε C →
      (q = 3 → Real.exp (advExpConst * (δ / (Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
          Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ)) ∧
      (4 ≤ q → Real.exp (advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ))) ∧
    (∀ {Key : Type u} {n m : ℕ} {μ_err : ℝ} {S : NonAdaptivePrivKeyScheme Key Bool n m q},
      1 ≤ n → μ_err ≤ ε / 16 → IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err →
      Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ)) :=
  ⟨fun hn_min hC ↦ theorem3_obliviousLB_adv hq hδ0 hε0 hn_min hC,
   fun hn hμ hS ↦ theorem3_obliviousLB_privKey hn hq hδ0 hε0 hε1 hμ hS⟩

/-! ### Corollary 3 (`cor:adaptive`) -/

/-- Universal exponential rate constant `c_obl / 4 = Real.log 2 / 131072` in Corollary 3
Part 2. -/
noncomputable def oblAdaptExpConst : ℝ :=
  oblExpConst / 4

theorem oblAdaptExpConst_def : oblAdaptExpConst = oblExpConst / 4 := by
  rfl

theorem oblAdaptExpConst_pos : 0 < oblAdaptExpConst := by
  rw [oblAdaptExpConst_def]
  exact div_pos oblExpConst_pos (by norm_num)

private theorem log_two_le_one_mc : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem one_half_le_log_two_mc : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem oblAdapt_exp_of_raw {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hraw : Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / (ε / (2 : ℝ) ^ (q - 1)))) ^ 2) *
        ((ε / (2 : ℝ) ^ (q - 1)) ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ)) :
    Real.exp (oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  let ε' := ε / (2 : ℝ) ^ (q - 1)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2q3_pos : 0 < 2 * (q : ℝ) - 3 := by linarith
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hε'_le : ε' ≤ 1 / 2 := by
    dsimp only [ε']
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq_div_ge : (6 : ℝ) ≤ (q : ℝ) / ε' := by
    rw [le_div_iff₀ hε'_pos]
    nlinarith
  have hL'_pos : 0 < Real.log ((q : ℝ) / ε') := by
    have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
    exact hlog6.trans_le (Real.log_le_log (by norm_num) hq_div_ge)
  have hL'_le : Real.log ((q : ℝ) / ε') ≤ (q : ℝ) + Real.log ((q : ℝ) / ε) := by
    have hrew : (q : ℝ) / ε' = (2 : ℝ) ^ (q - 1) * ((q : ℝ) / ε) := by
      dsimp only [ε']; field_simp
    rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hq_sub : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith [log_two_le_one_mc]
  have hratio_le : δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2 ≤
      δ / (Real.log ((q : ℝ) / ε')) ^ 2 :=
    div_le_div_of_nonneg_left hδ0.le (sq_pos_of_pos hL'_pos)
      (pow_le_pow_left₀ hL'_pos.le hL'_le 2)
  have heps3 : ε' ^ 3 * (n : ℝ) = ((2 : ℝ) ^ (3 * (q - 1)))⁻¹ * (ε ^ 3 * (n : ℝ)) := by
    dsimp only [ε']
    rw [div_pow, ← pow_mul]
    ring
  have h2_pow_le : (2 : ℝ) ^ (((3 * (q - 1) : ℕ) : ℝ) * (2 * (q : ℝ) - 3)⁻¹) ≤ (4 : ℝ) := by
    have hmul_le : ((3 * (q - 1) : ℕ) : ℝ) * (2 * (q : ℝ) - 3)⁻¹ ≤ (2 : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2q3_pos, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul_le).trans_eq (by norm_num)
  have hinv_ge : (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (3 * (q - 1)))⁻¹ ^ ((2 * (q : ℝ) - 3)⁻¹) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (3 * (q - 1)),
      ← Real.rpow_mul (by norm_num)]
    simpa [one_div] using inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h2_pow_le
  have hrpow_le : (1 / 4 : ℝ) * (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) ≤
      (ε' ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) :=
    (mul_le_mul_of_nonneg_right hinv_ge (by positivity)).trans_eq
      (by rw [← Real.mul_rpow (by positivity) (by positivity), ← heps3])
  have hexp_le : oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) ≤
      oblExpConst * (δ / (Real.log ((q : ℝ) / ε')) ^ 2) *
      (ε' ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) := by
    rw [oblAdaptExpConst_def, show oblExpConst / 4 *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹) =
      oblExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        ((1 / 4 : ℝ) * (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hratio_le oblExpConst_pos.le) hrpow_le
      (by positivity) (mul_nonneg oblExpConst_pos.le (div_nonneg hδ0.le (sq_nonneg _)))
  exact (Real.exp_le_exp.mpr hexp_le).trans hraw

/-- **Corollary 3, Part 2 (public-key adaptive exponential lower bound)**
(`cor:adaptive`, `intro.tex:123-140`): clean `(q + Real.log (q / ε)) ^ 2` denominator form. -/
theorem adaptiveLB_obl_exp {n m q : ℕ} {δ ε : ℝ} (hn : 1 ≤ n) (hq : 3 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsInsdelLDC q δ ε C) :
    Real.exp (oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) :=
  oblAdapt_exp_of_raw hq hδ0 hε0 (hC.eps_le_half hn hδ0.le)
    (obliviousLB_publicKey_adaptive_exp_lower_bound hn hq hδ0 hε0 hC)

/-- **Corollary 3, Part 2 (private-key adaptive exponential lower bound)**
(`cor:adaptive`, `intro.tex:135-140`): clean `(q + Real.log (q / ε)) ^ 2` denominator form. -/
theorem adaptiveLB_privKey_exp {Key : Type*} {n m q : ℕ} {δ ε μ_err : ℝ}
    (hn : 1 ≤ n) (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / (16 * (2 : ℝ) ^ (q - 1))) {S : PrivKeyScheme Key Bool n m q}
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    Real.exp (oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) :=
  oblAdapt_exp_of_raw hq hδ0 hε0 hε1
    (obliviousLB_privKey_adaptive_exp_lower_bound hn hq hδ0 hε0 hε1 hμ hS)

/-- **Corollary 3, Part 1 (`cor:adaptive`, `intro.tex:126-132`)**:
Combined adversarial-channel adaptive lower bound for `q = 3` and `q ≥ 4`. -/
theorem corollary3_adaptive_adv {n m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hn_min : advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) ≤ n)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC q δ ε C) :
    Real.exp (advAdaptExpConst *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) ∧
    (q = 3 → Real.exp (advAdaptExpConst * (δ / (3 + Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ)) ∧
    (4 ≤ q → Real.exp (advAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ)) := by
  refine ⟨adaptiveLB_adv_exp hq hδ0 hε0 hn_min hC, ?_, ?_⟩
  · rintro rfl
    have hn' : advMinN 3 δ (ε / 4) ≤ n := by
      simpa only [show (3 - 1 : ℕ) = 2 by rfl, show (2 : ℝ) ^ 2 = 4 by norm_num] using hn_min
    exact adaptiveLB_adv_exp_q3 hδ0 hε0 hn' hC
  · intro hq4
    exact adaptiveLB_adv_exp_qge4 hq4 hδ0 hε0 hn_min hC

/-- **Corollary 3 Combined (`\label{cor:adaptive}`, `intro.tex:123-140`)**:
Unified statement packaging adaptive adversarial-channel and private-key lower bounds. -/
theorem corollary3_adaptive_combined {q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∀ {n m : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)},
      advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) ≤ n → IsInsdelLDC q δ ε C →
      (q = 3 → Real.exp (advAdaptExpConst * (δ / (3 + Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
          Real.sqrt (ε ^ 3 * (n : ℝ))) ≤ 4 * (m : ℝ)) ∧
      (4 ≤ q → Real.exp (advAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ))) ∧
    (∀ {Key : Type u} {n m : ℕ} {μ_err : ℝ} {S : PrivKeyScheme Key Bool n m q},
      1 ≤ n → μ_err ≤ ε / (16 * (2 : ℝ) ^ (q - 1)) → IsPrivKeyInsdelLDCAtError S δ ε μ_err →
      Real.exp (oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ)) :=
  ⟨fun hn_min hC ↦ (corollary3_adaptive_adv hq hδ0 hε0 hn_min hC).2,
   fun hn hμ hS ↦ adaptiveLB_privKey_exp hn hq hδ0 hε0 hε1 hμ hS⟩

/-! ### Analytic helpers for Corollary 4 (`cor:super-constant-query-obl`) -/

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith

private theorem log_four_lt_two : Real.log 4 < 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have hpow := pow_lt_pow_left₀ h2 (by norm_num : (0 : ℝ) ≤ 2) (by decide : 2 ≠ 0)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 4) h4

private theorem nat_ceil_exp_add_one_le_log {L₀ : ℝ} (n : ℕ)
    (hn : Nat.ceil (Real.exp L₀) + 1 ≤ n) : L₀ ≤ Real.log (n : ℝ) := by
  have h1 : Real.exp L₀ < (n : ℝ) := by
    have hc : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have hnR : (Nat.ceil (Real.exp L₀) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos L₀) h1).le

private theorem cor4_analytic_item1 {A δ ε : ℝ} (hA : 0 < A) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {n m q' : ℕ},
      L₀ ≤ Real.log (n : ℝ) → 3 ≤ q' →
      (q' : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) →
      Real.exp (oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (n : ℝ)) ^ ((2 * (q' : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) →
      Real.exp (Real.exp (Real.log (n : ℝ) / (16 * A * Real.log (Real.log (n : ℝ))))) ≤
        (m : ℝ) := by
  let K_num : ℝ := 72 * A ^ 2 / (oblAdaptExpConst * δ)
  let K_den : ℝ := (3 / (32 * A)) ^ 4 / 24
  have hK_den_pos : 0 < K_den := by dsimp only [K_den]; positivity
  have hO_pos : 0 < oblAdaptExpConst := oblAdaptExpConst_pos
  let L₀ : ℝ := max (Real.exp (max 1 (max (3 / A) (|Real.log ε| / A))))
    (max (6 * |Real.log ε|) (max ((32 * A) ^ 2) (max 2 (K_num / K_den))))
  have hL₀_ge2 : 2 ≤ L₀ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨L₀, hL₀_ge2, fun {n m q'} hL_ge hq3 hq_le hexp_bound ↦ ?_⟩
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hL_exp1 : Real.exp (max 1 (max (3 / A) (|Real.log ε| / A))) ≤ L :=
    (le_max_left _ _).trans hL_ge
  have hL_6eps : 6 * |Real.log ε| ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_sq32 : (32 * A) ^ 2 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
  have hL_ge2 : 2 ≤ L := hL₀_ge2.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL_ratio : K_num / K_den ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)))
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : L = 0 := by simp [L]
      linarith
    · have hn1 : (n : ℝ) = 1 := le_antisymm hle (by exact_mod_cast hn_pos)
      have : L = 0 := by simp [L, hn1]
      linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLL_ge1 : 1 ≤ LL := by
    have h1 := Real.log_le_log (Real.exp_pos _)
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hL_exp1)
    simpa [Real.log_exp] using h1
  have hLL_ge_abs : |Real.log ε| / A ≤ LL := by
    have h1 := Real.log_le_log (Real.exp_pos _)
      ((Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))).trans hL_exp1)
    simpa [Real.log_exp] using h1
  have hLL_pos : 0 < LL := by linarith
  have hLL_sqrt : LL ≤ 2 * Real.sqrt L := log_le_two_sqrt hL_pos
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  have h2q3_pos : 0 < 2 * (q' : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq3
    linarith
  have h2q3_le : 2 * (q' : ℝ) - 3 ≤ 2 * A * LL := by linarith
  have hL_eps : L / 2 ≤ L + 3 * Real.log ε := by
    have hneg : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
    linarith
  have hrpow_lb : Real.exp (L / (4 * A * LL)) ≤
      (ε ^ 3 * (n : ℝ)) ^ ((2 * (q' : ℝ) - 3)⁻¹) := by
    have heq : ε ^ 3 * (n : ℝ) = Real.exp (L + 3 * Real.log ε) := by
      rw [Real.exp_add, Real.exp_log hn_pos, show (3 : ℝ) * Real.log ε = Real.log (ε ^ 3) by
        rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hε0 3)]
      ring
    rw [heq, ← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    rw [le_mul_inv_iff₀ h2q3_pos]
    have h1 : L / (4 * A * LL) * (2 * (q' : ℝ) - 3) ≤ L / (4 * A * LL) * (2 * A * LL) :=
      mul_le_mul_of_nonneg_left h2q3_le (by positivity)
    have h2 : L / (4 * A * LL) * (2 * A * LL) = L / 2 := by
      field_simp [hA.ne', hLL_pos.ne']
      norm_num
    exact (h1.trans_eq h2).trans hL_eps
  have hqε_ge6 : (6 : ℝ) ≤ (q' : ℝ) / ε := by
    have hq3R : (3 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq3
    rw [le_div_iff₀ hε0]
    nlinarith
  have hlog_q_pos : 0 < Real.log ((q' : ℝ) / ε) := Real.log_pos (by linarith)
  have hden_pos : 0 < (q' : ℝ) + Real.log ((q' : ℝ) / ε) := by positivity
  have hlog_q_le : Real.log ((q' : ℝ) / ε) ≤ 2 * A * LL := by
    rw [Real.log_div hq'_pos.ne' hε0.ne']
    have hlogq : Real.log (q' : ℝ) ≤ (q' : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hq'_pos]
    have habs : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
    have hA_abs : |Real.log ε| ≤ A * LL := by rwa [div_le_iff₀ hA, mul_comm] at hLL_ge_abs
    linarith
  have hden_ub : (q' : ℝ) + Real.log ((q' : ℝ) / ε) ≤ 3 * A * LL := by linarith
  have hcoeff_lb : oblAdaptExpConst * δ / (3 * A * LL) ^ 2 ≤
      oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hδ0.le (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le hden_ub 2))
      hO_pos.le
  let u : ℝ := L / (16 * A * LL)
  have hu_ge1 : 1 ≤ u := by
    have hsqrt_ge : 32 * A ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * A)]
      exact Real.sqrt_le_sqrt hL_sq32
    have h1 : 16 * A * LL ≤ 32 * A * Real.sqrt L := by nlinarith
    have h2 : 32 * A * Real.sqrt L ≤ (Real.sqrt L) * (Real.sqrt L) :=
      mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg L)
    rw [Real.mul_self_sqrt hL_pos.le] at h2
    dsimp only [u]
    rw [one_le_div (by positivity)]
    linarith
  have hlog4_le_expu : Real.log 4 ≤ Real.exp u := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    exact log_four_lt_two.le.trans (h2.le.trans (Real.exp_le_exp.mpr hu_ge1))
  let x : ℝ := (3 / (32 * A)) * Real.sqrt L
  have hx_nonneg : 0 ≤ x := by dsimp only [x]; positivity
  have hx_le_3u : x ≤ 3 * u := by
    have hpos : 0 < 32 * A * Real.sqrt L := by positivity
    have h16_le : 16 * A * LL ≤ 32 * A * Real.sqrt L := by nlinarith
    have hdiv : 3 * L / (32 * A * Real.sqrt L) ≤ 3 * L / (16 * A * LL) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h16_le
    have hx_eq : x = 3 * L / (32 * A * Real.sqrt L) := by
      have hsq : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      calc
        (3 / (32 * A)) * Real.sqrt L =
            (3 * (Real.sqrt L * Real.sqrt L)) / (32 * A * Real.sqrt L) :=
          by field_simp [hA.ne', hsq]
        _ = 3 * L / (32 * A * Real.sqrt L) := by rw [Real.mul_self_sqrt hL_pos.le]
    have hu_eq : 3 * u = 3 * L / (16 * A * LL) := by dsimp only [u]; ring
    linarith
  have hpow4_exp : x ^ 4 / 24 ≤ Real.exp (3 * u) := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 5
    have hterm : x ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 4 < 5))
    have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24] at hterm
    exact (hterm.trans hsum).trans (Real.exp_le_exp.mpr hx_le_3u)
  have hLL_sq_le : LL ^ 2 ≤ 4 * L := by
    have hsq := pow_le_pow_left₀ hLL_pos.le hLL_sqrt 2
    calc
      LL ^ 2 ≤ (2 * Real.sqrt L) ^ 2 := hsq
      _ = 4 * (Real.sqrt L) ^ 2 := by ring
      _ = 4 * L := by rw [Real.sq_sqrt hL_pos.le]
  have h2_le_ratio : 2 * (3 * A * LL) ^ 2 / (oblAdaptExpConst * δ) ≤ Real.exp (3 * u) := by
    have h1 : 2 * (3 * A * LL) ^ 2 / (oblAdaptExpConst * δ) ≤ K_num * L := by
      dsimp only [K_num]
      rw [show 2 * (3 * A * LL) ^ 2 / (oblAdaptExpConst * δ) =
          18 * A ^ 2 * LL ^ 2 / (oblAdaptExpConst * δ) by ring,
        show 72 * A ^ 2 / (oblAdaptExpConst * δ) * L =
          18 * A ^ 2 * (4 * L) / (oblAdaptExpConst * δ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLL_sq_le (by positivity)) (by positivity)
    have h2 : K_num * L ≤ K_den * L ^ 2 := by
      have hK_le : K_num ≤ K_den * L := by rwa [div_le_iff₀ hK_den_pos, mul_comm] at hL_ratio
      calc
        K_num * L ≤ (K_den * L) * L := mul_le_mul_of_nonneg_right hK_le hL_pos.le
        _ = K_den * L ^ 2 := by ring
    have h3 : K_den * L ^ 2 = x ^ 4 / 24 := by
      dsimp only [K_den, x]
      have hsqrt4 : (Real.sqrt L) ^ 4 = L ^ 2 := by
        calc
          (Real.sqrt L) ^ 4 = ((Real.sqrt L) ^ 2) ^ 2 := by ring
          _ = L ^ 2 := by rw [Real.sq_sqrt hL_pos.le]
      rw [mul_pow, hsqrt4]
      ring
    exact h1.trans (h2.trans (h3.symm ▸ hpow4_exp))
  have h2_mul_le : 2 ≤ (oblAdaptExpConst * δ / (3 * A * LL) ^ 2) * Real.exp (3 * u) := by
    have hden_pos' : 0 < (3 * A * LL) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2_le_ratio
      (show 0 ≤ oblAdaptExpConst * δ / (3 * A * LL) ^ 2 by positivity)
    have hrew : (oblAdaptExpConst * δ / (3 * A * LL) ^ 2) *
        (2 * (3 * A * LL) ^ 2 / (oblAdaptExpConst * δ)) = 2 := by
      field_simp [hO_pos.ne', hδ0.ne', hden_pos'.ne']
    linarith
  have hexp_split : Real.exp (L / (4 * A * LL)) = Real.exp u * Real.exp (3 * u) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [u]
    ring
  have hlog_lhs : Real.log 4 + Real.exp u ≤
      oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (n : ℝ)) ^ ((2 * (q' : ℝ) - 3)⁻¹) := by
    calc
      Real.log 4 + Real.exp u
        ≤ 2 * Real.exp u := by linarith [hlog4_le_expu]
      _ ≤ (oblAdaptExpConst * δ / (3 * A * LL) ^ 2 * Real.exp (3 * u)) * Real.exp u :=
          mul_le_mul_of_nonneg_right h2_mul_le (Real.exp_pos u).le
      _ = (oblAdaptExpConst * δ / (3 * A * LL) ^ 2) * Real.exp (L / (4 * A * LL)) := by
          rw [hexp_split]; ring
      _ ≤ oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
            (ε ^ 3 * (n : ℝ)) ^ ((2 * (q' : ℝ) - 3)⁻¹) :=
          mul_le_mul hcoeff_lb hrpow_lb (Real.exp_pos _).le (by positivity)
  have h4_le : 4 * Real.exp (Real.exp u) ≤ 4 * (m : ℝ) := by
    calc
      4 * Real.exp (Real.exp u) = Real.exp (Real.log 4) * Real.exp (Real.exp u) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 4 + Real.exp u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
            (ε ^ 3 * (n : ℝ)) ^ ((2 * (q' : ℝ) - 3)⁻¹)) := Real.exp_le_exp.mpr hlog_lhs
      _ ≤ 4 * (m : ℝ) := hexp_bound
  exact le_of_mul_le_mul_left h4_le (by norm_num)

/-- Scaled analytic kernel for Corollary 4 Item 2a and its insdel LCC reduction. -/
theorem cor4_analytic_item2a_scaled {c δ ε α : ℝ} (hc : 3 < c) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {n m q' : ℕ},
      L₀ ≤ Real.log (n : ℝ) → 3 ≤ q' →
      (q' : ℝ) ≤ Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) →
      Real.exp (oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (α * (n : ℝ))) ^ ((2 * (q' : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) →
      Real.exp ((oblAdaptExpConst * δ * ε * α ^ (1 / 3 : ℝ) / 8) *
          (Real.log (n : ℝ)) ^ (c - 2)) ≤ (m : ℝ) := by
  have hO_pos : 0 < oblAdaptExpConst := oblAdaptExpConst_pos
  let K : ℝ := oblAdaptExpConst * δ * ε * α ^ (1 / 3 : ℝ) / 8
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let L₀ : ℝ := max (Real.exp 1) (max 16 (max (2 * |Real.log ε|) (max ((12 * c) ^ 2) (2 / K))))
  have hL₀_ge2 : 2 ≤ L₀ := (by norm_num : (2 : ℝ) ≤ 16).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨L₀, hL₀_ge2, fun {n m q'} hL_ge hq3 hq_le hexp_bound ↦ ?_⟩
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hL_exp1 : Real.exp 1 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_16 : 16 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_2eps : 2 * |Real.log ε| ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
  have hL_K : 2 / K ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)))
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : L = 0 := by simp [L]
      linarith
    · have hn1 : (n : ℝ) = 1 := le_antisymm hle (by exact_mod_cast hn_pos)
      have : L = 0 := by simp [L, hn1]
      linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLL_ge1 : 1 ≤ LL := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_exp1
  have hLL_pos : 0 < LL := by linarith
  have hLL_le_half_L : LL ≤ L / 2 := by
    have hsqrt_ge4 : 4 ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 := log_le_two_sqrt hL_pos
    have h2 : 4 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right hsqrt_ge4 (Real.sqrt_nonneg L)
    rw [Real.mul_self_sqrt hL_pos.le] at h2
    linarith
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hq'_le_L : (q' : ℝ) ≤ L := by
    have h1 : 1 ≤ 2 * c * LL := by nlinarith
    exact hq_le.trans (div_le_self hL_pos.le h1)
  have hlog_q_le : Real.log ((q' : ℝ) / ε) ≤ L := by
    have h1 : Real.log ((q' : ℝ) / ε) ≤ Real.log (L / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hq'_le_L hε0.le)
    rw [Real.log_div hL_pos.ne' hε0.ne'] at h1
    have habs : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
    linarith
  have hqε_ge6 : (6 : ℝ) ≤ (q' : ℝ) / ε := by
    have hq3R : (3 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq3
    rw [le_div_iff₀ hε0]
    nlinarith
  have hlog_q_pos : 0 < Real.log ((q' : ℝ) / ε) := Real.log_pos (by linarith)
  have hden_pos : 0 < (q' : ℝ) + Real.log ((q' : ℝ) / ε) := by positivity
  have hden_ub : (q' : ℝ) + Real.log ((q' : ℝ) / ε) ≤ 2 * L := by linarith
  have hcoeff_lb : oblAdaptExpConst * δ / (4 * L ^ 2) ≤
      oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) := by
    rw [mul_div_assoc, show (4 : ℝ) * L ^ 2 = (2 * L) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hδ0.le (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le hden_ub 2))
      hO_pos.le
  let r : ℝ := (2 * (q' : ℝ) - 3)⁻¹
  have h2q3_ge3 : 3 ≤ 2 * (q' : ℝ) - 3 := by
    have hq3R : (3 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq3
    linarith
  have h2q3_pos : 0 < 2 * (q' : ℝ) - 3 := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h2q3_pos
  have hr_le : r ≤ 1 / 3 := by
    dsimp only [r]
    rw [inv_le_iff_one_le_mul₀' h2q3_pos]
    linarith
  have heps_r : ε ≤ (ε ^ 3) ^ r := by
    have he1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    have hpow := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < ε ^ 3) he1 hr_le
    have hid : (ε ^ 3) ^ (1 / 3 : ℝ) = ε := by
      rw [← Real.rpow_natCast ε 3, ← Real.rpow_mul hε0.le]
      norm_num
    simpa only [hid] using hpow
  have hα_r : α ^ (1 / 3 : ℝ) ≤ α ^ r := Real.rpow_le_rpow_of_exponent_ge hα0 hα1 hr_le
  have hn_r : L ^ c ≤ (n : ℝ) ^ r := by
    rw [Real.rpow_def_of_pos hL_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    change LL * c ≤ L * r
    have h2q3_ub : 2 * (q' : ℝ) - 3 ≤ L / (c * LL) := by
      have h2 := mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 2)
      have hrew : 2 * (L / (2 * c * LL)) = L / (c * LL) := by
        field_simp [(by linarith : c ≠ 0), hLL_pos.ne']
      linarith
    have hc_prod : (LL * c) * (2 * (q' : ℝ) - 3) ≤ L := by
      calc
        (LL * c) * (2 * (q' : ℝ) - 3) ≤ (LL * c) * (L / (c * LL)) :=
            mul_le_mul_of_nonneg_left h2q3_ub (by positivity)
        _ = L := by field_simp [(by linarith : c ≠ 0), hLL_pos.ne']
    dsimp only [r]
    rw [← div_eq_mul_inv, le_div_iff₀ h2q3_pos]
    exact hc_prod
  have hrpow_lb : ε * α ^ (1 / 3 : ℝ) * L ^ c ≤ (ε ^ 3 * (α * (n : ℝ))) ^ r := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hα0.le (Nat.cast_nonneg n), ← mul_assoc]
    exact mul_le_mul (mul_le_mul heps_r hα_r (by positivity) (by positivity))
      hn_r (by positivity) (by positivity)
  have hLc_div : L ^ c / L ^ 2 = L ^ (c - 2) := by
    rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_neg hL_pos.le,
      ← Real.rpow_natCast L 2, div_eq_mul_inv]
    norm_num
  have hcomb_exp : 2 * K * L ^ (c - 2) ≤
      oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (α * (n : ℝ))) ^ r := by
    have h1 : 2 * K * L ^ (c - 2) =
        (oblAdaptExpConst * δ / (4 * L ^ 2)) * (ε * α ^ (1 / 3 : ℝ) * L ^ c) := by
      rw [← hLc_div]
      dsimp only [K]
      have hL2 : L ^ 2 ≠ 0 := (pow_pos hL_pos 2).ne'
      field_simp [hL2]
      ring
    rw [h1]
    exact mul_le_mul hcoeff_lb hrpow_lb (by positivity) (by positivity)
  have hL_le_pow : L ≤ L ^ (c - 2) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith : (1 : ℝ) ≤ c - 2)
  have hlog4_le : Real.log 4 ≤ K * L ^ (c - 2) := by
    have h2 : 2 ≤ K * L := by rwa [div_le_iff₀ hK_pos, mul_comm] at hL_K
    exact log_four_lt_two.le.trans (h2.trans (mul_le_mul_of_nonneg_left hL_le_pow hK_pos.le))
  have h4_le : 4 * Real.exp (K * L ^ (c - 2)) ≤ 4 * (m : ℝ) := by
    calc
      4 * Real.exp (K * L ^ (c - 2)) = Real.exp (Real.log 4) * Real.exp (K * L ^ (c - 2)) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 4 + K * L ^ (c - 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (oblAdaptExpConst * (δ / ((q' : ℝ) + Real.log ((q' : ℝ) / ε)) ^ 2) *
            (ε ^ 3 * (α * (n : ℝ))) ^ r) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 4 * (m : ℝ) := hexp_bound
  exact le_of_mul_le_mul_left h4_le (by norm_num)

/-- Analytic deduction of Corollary 4 Item 2b from Item 2a under a polynomial length bound. -/
theorem cor4_item2b_of_item2a {D d K : ℝ} (hD : 0 < D) (hK : 0 < K)
    {n m q : ℕ} (hL_ge : max 2 ((|Real.log D| + |d|) / K + 1) ≤ Real.log (n : ℝ))
    (hm_ub : (m : ℝ) ≤ D * (n : ℝ) ^ d)
    (hitem2a : (q : ℝ) ≤ Real.log (n : ℝ) / (8 * Real.log (Real.log (n : ℝ))) →
      Real.exp (K * (Real.log (n : ℝ)) ^ ((4 : ℝ) - 2)) ≤ (m : ℝ)) :
    Real.log (n : ℝ) / (8 * Real.log (Real.log (n : ℝ))) < (q : ℝ) := by
  by_contra hle
  push Not at hle
  set L : ℝ := Real.log (n : ℝ)
  have hL_ge2 : 2 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_gt : (|Real.log D| + |d|) / K < L := by
    have := (le_max_right _ _).trans hL_ge
    linarith
  have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hn0
    have h0 : n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rfl
      · exact absurd (by exact_mod_cast hpos : (0 : ℝ) < (n : ℝ)) hn0
    subst h0
    have : L = 0 := by simp [L]
    linarith
  have hm_lb : Real.exp (K * L ^ 2) ≤ (m : ℝ) := by
    have h := hitem2a hle
    have h42 : ((4 : ℝ) - 2) = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [h42, Real.rpow_natCast] using h
  have hm_pos : (0 : ℝ) < (m : ℝ) := (Real.exp_pos _).trans_le hm_lb
  have hlog_m : K * L ^ 2 ≤ Real.log (m : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hm_lb
  have hlog_ub : Real.log (m : ℝ) ≤ Real.log D + d * L := by
    have h1 := Real.log_le_log hm_pos hm_ub
    rw [Real.log_mul hD.ne' (Real.rpow_pos_of_pos hn_pos d).ne', Real.log_rpow hn_pos] at h1
    exact h1
  have hlin_ub : Real.log D + d * L ≤ (|Real.log D| + |d|) * L := by
    have hD1 : Real.log D ≤ |Real.log D| := le_abs_self _
    have hD2 : |Real.log D| ≤ |Real.log D| * L :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have hd1 : d * L ≤ |d| * L := mul_le_mul_of_nonneg_right (le_abs_self d) hL_pos.le
    linarith
  have hquad_lt : (|Real.log D| + |d|) * L < K * L ^ 2 := by
    rw [div_lt_iff₀ hK] at hL_gt
    nlinarith
  linarith

/-! ### Corollary 4 (`cor:super-constant-query-obl`) -/

/-- **Corollary 4, Item 1 (public-key adaptive, `q = O(log log n)`)**
(`cor:super-constant-query-obl`, `intro.tex:148`). -/
theorem corollary4_publicKey_item1 {A δ ε : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)},
      N₀ ≤ n → (q : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) →
      IsInsdelLDC q δ ε C →
      Real.exp (Real.exp (Real.log (n : ℝ) / (16 * A * Real.log (Real.log (n : ℝ))))) ≤
        (m : ℝ) := by
  by_cases hε1 : ε ≤ 1 / 2
  · obtain ⟨L₀, _, hL₀⟩ := cor4_analytic_item1 hA hδ0 hε0 hε1
    let L₀' : ℝ := max L₀ (Real.exp (3 / A))
    refine ⟨Nat.ceil (Real.exp L₀') + 1, fun {n m q C} hn hq hC ↦ ?_⟩
    have hL_ge' : L₀' ≤ Real.log (n : ℝ) := nat_ceil_exp_add_one_le_log n hn
    have hL_ge : L₀ ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge'
    have hL_exp3 : Real.exp (3 / A) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hL_ge'
    have hLL_ge : 3 / A ≤ Real.log (Real.log (n : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_exp3
    have h3_le : (3 : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) := by
      rwa [div_le_iff₀ hA, mul_comm] at hLL_ge
    have hq'_le : ((max q 3 : ℕ) : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) := by
      push_cast; exact max_le hq h3_le
    have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.ceil (Real.exp L₀') + 1) hn
    have hC' : IsInsdelLDC (max q 3) δ ε C := hC.mono_q (le_max_left q 3)
    exact hL₀ hL_ge (le_max_right q 3) hq'_le
      (adaptiveLB_obl_exp hn1 (le_max_right q 3) hδ0 hε0 hC')
  · refine ⟨1, fun {n m q C} hn _ hC ↦ ?_⟩
    exact absurd (hC.eps_le_half hn hδ0.le) hε1

/-- **Corollary 4, Item 2a (public-key adaptive, `q ≤ log n / (2 * c * log log n)`)**
(`cor:super-constant-query-obl`, `intro.tex:149-150`). -/
theorem corollary4_publicKey_item2a {c δ ε : ℝ} (hc : 3 < c) (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)},
      N₀ ≤ n → (q : ℝ) ≤ Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) →
      IsInsdelLDC q δ ε C →
      Real.exp ((oblAdaptExpConst * δ * ε / 8) * (Real.log (n : ℝ)) ^ (c - 2)) ≤ (m : ℝ) := by
  by_cases hε1 : ε ≤ 1 / 2
  · obtain ⟨L₀, _, hL₀⟩ :=
      cor4_analytic_item2a_scaled hc hδ0 hε0 hε1 (α := 1) (by norm_num) le_rfl
    let L₀' : ℝ := max L₀ (max (Real.exp 1) ((12 * c) ^ 2))
    refine ⟨Nat.ceil (Real.exp L₀') + 1, fun {n m q C} hn hq hC ↦ ?_⟩
    have hL_ge' : L₀' ≤ Real.log (n : ℝ) := nat_ceil_exp_add_one_le_log n hn
    have hL_ge : L₀ ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge'
    have hL_exp1 : Real.exp 1 ≤ Real.log (n : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge')
    have hL_12c : (12 * c) ^ 2 ≤ Real.log (n : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL_ge')
    have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hL_exp1
    have hLL_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_exp1
    have h3_le : (3 : ℝ) ≤ Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      have hsqrt_ge : 12 * c ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * c)]
        exact Real.sqrt_le_sqrt hL_12c
      have hmul : 12 * c * Real.sqrt (Real.log (n : ℝ)) ≤
          Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hL_pos.le] at hmul
      have hlog_sq := log_le_two_sqrt hL_pos
      nlinarith
    have hq'_le : ((max q 3 : ℕ) : ℝ) ≤
        Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) := by
      push_cast; exact max_le hq h3_le
    have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.ceil (Real.exp L₀') + 1) hn
    have hC' : IsInsdelLDC (max q 3) δ ε C := hC.mono_q (le_max_left q 3)
    have hbound := adaptiveLB_obl_exp hn1 (le_max_right q 3) hδ0 hε0 hC'
    have h := hL₀ hL_ge (le_max_right q 3) hq'_le (by simpa only [one_mul] using hbound)
    simpa only [Real.one_rpow, mul_one] using h
  · refine ⟨1, fun {n m q C} hn _ hC ↦ ?_⟩
    exact absurd (hC.eps_le_half hn hδ0.le) hε1

/-- **Corollary 4, Item 2b (public-key adaptive, polynomial-length query lower bound)**
(`cor:super-constant-query-obl`, `intro.tex:150`). -/
theorem corollary4_publicKey_item2b {D d δ ε : ℝ} (hD : 0 < D) (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)},
      N₀ ≤ n → (m : ℝ) ≤ D * (n : ℝ) ^ d → IsInsdelLDC q δ ε C →
      Real.log (n : ℝ) / (8 * Real.log (Real.log (n : ℝ))) < (q : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := corollary4_publicKey_item2a (c := 4) (by norm_num) hδ0 hε0
  let K : ℝ := oblAdaptExpConst * δ * ε / 8
  have hK_pos : 0 < K := by dsimp only [K]; have := oblAdaptExpConst_pos; positivity
  let L₁ : ℝ := max 2 ((|Real.log D| + |d|) / K + 1)
  refine ⟨max N₁ (Nat.ceil (Real.exp L₁) + 1), fun {n m q C} hn hm hC ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hL_ge : L₁ ≤ Real.log (n : ℝ) :=
    nat_ceil_exp_add_one_le_log n ((le_max_right _ _).trans hn)
  exact cor4_item2b_of_item2a hD hK_pos hL_ge hm fun hq ↦
    hN₁ hn1 (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hq) hC

/-- **Corollary 4, Item 1 (private-key adaptive, `q = O(log log n)`)**
(`cor:super-constant-query-obl`, `intro.tex:148, 152`). -/
theorem corollary4_privKey_item1 {A δ ε : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {Key : Type u} {μ_err : ℝ} {S : PrivKeyScheme Key Bool n m q},
      N₀ ≤ n → (q : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) →
      μ_err ≤ ε / (16 * (2 : ℝ) ^ (max q 3 - 1)) →
      IsPrivKeyInsdelLDCAtError S δ ε μ_err →
      Real.exp (Real.exp (Real.log (n : ℝ) / (16 * A * Real.log (Real.log (n : ℝ))))) ≤
        (m : ℝ) := by
  obtain ⟨L₀, _, hL₀⟩ := cor4_analytic_item1 hA hδ0 hε0 hε1
  let L₀' : ℝ := max L₀ (Real.exp (3 / A))
  refine ⟨Nat.ceil (Real.exp L₀') + 1, fun {n m q Key μ_err S} hn hq hμ hS ↦ ?_⟩
  have hL_ge' : L₀' ≤ Real.log (n : ℝ) := nat_ceil_exp_add_one_le_log n hn
  have hL_ge : L₀ ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge'
  have hL_exp3 : Real.exp (3 / A) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hL_ge'
  have hLL_ge : 3 / A ≤ Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_exp3
  have h3_le : (3 : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) := by
    rwa [div_le_iff₀ hA, mul_comm] at hLL_ge
  have hq'_le : ((max q 3 : ℕ) : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) := by
    push_cast; exact max_le hq h3_le
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.ceil (Real.exp L₀') + 1) hn
  have hS' : IsPrivKeyInsdelLDCAtError (S.weaken (le_max_left q 3)) δ ε μ_err :=
    hS.mono_q (le_max_left q 3)
  exact hL₀ hL_ge (le_max_right q 3) hq'_le
    (adaptiveLB_privKey_exp hn1 (le_max_right q 3) hδ0 hε0 hε1 hμ hS')

/-- **Corollary 4, Item 2a (private-key adaptive, `q ≤ log n / (2 * c * log log n)`)**
(`cor:super-constant-query-obl`, `intro.tex:149-152`). -/
theorem corollary4_privKey_item2a {c δ ε : ℝ} (hc : 3 < c) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {Key : Type u} {μ_err : ℝ} {S : PrivKeyScheme Key Bool n m q},
      N₀ ≤ n → (q : ℝ) ≤ Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) →
      μ_err ≤ ε / (16 * (2 : ℝ) ^ (max q 3 - 1)) →
      IsPrivKeyInsdelLDCAtError S δ ε μ_err →
      Real.exp ((oblAdaptExpConst * δ * ε / 8) * (Real.log (n : ℝ)) ^ (c - 2)) ≤ (m : ℝ) := by
  obtain ⟨L₀, _, hL₀⟩ :=
    cor4_analytic_item2a_scaled hc hδ0 hε0 hε1 (α := 1) (by norm_num) le_rfl
  let L₀' : ℝ := max L₀ (max (Real.exp 1) ((12 * c) ^ 2))
  refine ⟨Nat.ceil (Real.exp L₀') + 1, fun {n m q Key μ_err S} hn hq hμ hS ↦ ?_⟩
  have hL_ge' : L₀' ≤ Real.log (n : ℝ) := nat_ceil_exp_add_one_le_log n hn
  have hL_ge : L₀ ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge'
  have hL_exp1 : Real.exp 1 ≤ Real.log (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge')
  have hL_12c : (12 * c) ^ 2 ≤ Real.log (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL_ge')
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hL_exp1
  have hLL_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_exp1
  have h3_le : (3 : ℝ) ≤ Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have hsqrt_ge : 12 * c ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * c)]
      exact Real.sqrt_le_sqrt hL_12c
    have hmul : 12 * c * Real.sqrt (Real.log (n : ℝ)) ≤
        Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hL_pos.le] at hmul
    have hlog_sq := log_le_two_sqrt hL_pos
    nlinarith
  have hq'_le : ((max q 3 : ℕ) : ℝ) ≤
      Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) := by
    push_cast; exact max_le hq h3_le
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.ceil (Real.exp L₀') + 1) hn
  have hS' : IsPrivKeyInsdelLDCAtError (S.weaken (le_max_left q 3)) δ ε μ_err :=
    hS.mono_q (le_max_left q 3)
  have hbound := adaptiveLB_privKey_exp hn1 (le_max_right q 3) hδ0 hε0 hε1 hμ hS'
  have h := hL₀ hL_ge (le_max_right q 3) hq'_le (by simpa only [one_mul] using hbound)
  simpa only [Real.one_rpow, mul_one] using h

/-- **Corollary 4, Item 2b (private-key adaptive, polynomial-length query lower bound)**
(`cor:super-constant-query-obl`, `intro.tex:150-152`). -/
theorem corollary4_privKey_item2b {D d δ ε : ℝ} (hD : 0 < D) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {Key : Type u} {μ_err : ℝ} {S : PrivKeyScheme Key Bool n m q},
      N₀ ≤ n → (m : ℝ) ≤ D * (n : ℝ) ^ d →
      μ_err ≤ ε / (16 * (2 : ℝ) ^ (max q 3 - 1)) →
      IsPrivKeyInsdelLDCAtError S δ ε μ_err →
      Real.log (n : ℝ) / (8 * Real.log (Real.log (n : ℝ))) < (q : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := corollary4_privKey_item2a.{u} (c := 4) (by norm_num) hδ0 hε0 hε1
  let K : ℝ := oblAdaptExpConst * δ * ε / 8
  have hK_pos : 0 < K := by dsimp only [K]; have := oblAdaptExpConst_pos; positivity
  let L₁ : ℝ := max 2 ((|Real.log D| + |d|) / K + 1)
  refine ⟨max N₁ (Nat.ceil (Real.exp L₁) + 1), fun {n m q Key μ_err S} hn hm hμ hS ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hL_ge : L₁ ≤ Real.log (n : ℝ) :=
    nat_ceil_exp_add_one_le_log n ((le_max_right _ _).trans hn)
  exact cor4_item2b_of_item2a hD hK_pos hL_ge hm fun hq ↦
    hN₁ hn1 (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hq) hμ hS

private theorem negligible_le_subexp_thresh {ε : ℝ} {μ : ℕ → ℝ} (hε0 : 0 < ε)
    (hμ : IsNegligible μ) :
    ∃ N₁ : ℕ, ∀ {n q : ℕ}, N₁ ≤ n →
      (max q 3 : ℝ) ≤ Real.log (n : ℝ) / 2 →
      μ n ≤ ε / (16 * (2 : ℝ) ^ (max q 3 - 1)) := by
  obtain ⟨N_neg, hN_neg⟩ := hμ 1
  let L_thr : ℝ := max 2 (2 * Real.log (16 / ε))
  refine ⟨max N_neg (Nat.ceil (Real.exp L_thr) + 1), fun {n q} hn hq ↦ ?_⟩
  have hn_neg : N_neg ≤ n := (le_max_left _ _).trans hn
  have hL_ge : L_thr ≤ Real.log (n : ℝ) :=
    nat_ceil_exp_add_one_le_log n ((le_max_right _ _).trans hn)
  have hL_ge2 : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge
  have hL_eps : 2 * Real.log (16 / ε) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hL_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hn0
    have h0 : n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rfl
      · exact absurd (by exact_mod_cast hpos : (0 : ℝ) < (n : ℝ)) hn0
    subst h0
    simp only [Nat.cast_zero, Real.log_zero] at hL_ge2
    linarith
  have h16_le : 16 / ε ≤ Real.sqrt (n : ℝ) := by
    have hlog : Real.log (16 / ε) ≤ Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_sqrt hn_pos.le]; linarith
    exact (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hn_pos)).mp hlog
  have h2q_le : (2 : ℝ) ^ (max q 3 - 1) ≤ Real.sqrt (n : ℝ) := by
    have hpow_le : (((max q 3 - 1 : ℕ) : ℝ)) ≤ Real.log (n : ℝ) / 2 := by
      have hsub : ((max q 3 - 1 : ℕ) : ℝ) ≤ (max q 3 : ℝ) := by
        exact_mod_cast Nat.sub_le (max q 3) 1
      exact hsub.trans hq
    have hlog : Real.log ((2 : ℝ) ^ (max q 3 - 1)) ≤ Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_pow, Real.log_sqrt hn_pos.le]
      nlinarith [log_two_le_one_mc, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hn_pos)).mp hlog
  have hden_le : 16 * (2 : ℝ) ^ (max q 3 - 1) ≤ ε * (n : ℝ) := by
    calc
      16 * (2 : ℝ) ^ (max q 3 - 1) = ε * ((16 / ε) * (2 : ℝ) ^ (max q 3 - 1)) := by
          field_simp [hε0.ne']
      _ ≤ ε * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h16_le h2q_le (by positivity) (Real.sqrt_nonneg _)) hε0.le
      _ = ε * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hinv_le : ((n : ℝ) ^ 1)⁻¹ ≤ ε / (16 * (2 : ℝ) ^ (max q 3 - 1)) := by
    rw [pow_one, inv_eq_one_div, div_le_div_iff₀ hn_pos (by positivity)]
    linarith
  exact (le_abs_self (μ n)).trans ((hN_neg n hn_neg).trans hinv_le)

/-- **Corollary 4, Item 1 (private-key adaptive with negligible fooling rate
`IsNegligible μ`)**. -/
theorem corollary4_privKey_negligible_item1 {A δ ε : ℝ} {μ : ℕ → ℝ} (hA : 0 < A)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : IsNegligible μ) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {Key : Type u} {S : PrivKeyScheme Key Bool n m q},
      N₀ ≤ n → (q : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) →
      IsPrivKeyInsdelLDCAtError S δ ε (μ n) →
      Real.exp (Real.exp (Real.log (n : ℝ) / (16 * A * Real.log (Real.log (n : ℝ))))) ≤
        (m : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := corollary4_privKey_item1.{u} hA hδ0 hε0 hε1
  obtain ⟨N₁, hN₁⟩ := negligible_le_subexp_thresh hε0 hμ
  let L₁ : ℝ := max (Real.exp 1) (max (Real.exp (3 / A)) ((max 4 (4 * A)) ^ 2))
  refine ⟨max N₀ (max N₁ (Nat.ceil (Real.exp L₁) + 1)), fun {n m q Key S} hn hq hS ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hL_ge : L₁ ≤ Real.log (n : ℝ) :=
    nat_ceil_exp_add_one_le_log n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hL_exp1 : Real.exp 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge
  have hL_exp3 : Real.exp (3 / A) ≤ Real.log (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_4A : (max 4 (4 * A)) ^ 2 ≤ Real.log (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hL_exp1
  have hLL_ge : 3 / A ≤ Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_exp3
  have h3_le : (3 : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) := by
    rwa [div_le_iff₀ hA, mul_comm] at hLL_ge
  have h4A_le : 4 * A ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : 4 * A ≤ max 4 (4 * A) := le_max_right _ _
    have h2 : max 4 (4 * A) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ max 4 (4 * A))]
      exact Real.sqrt_le_sqrt hL_4A
    exact h1.trans h2
  have hALL_le : A * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 2 := by
    have hlog := log_le_two_sqrt hL_pos
    have hmul : 4 * A * Real.sqrt (Real.log (n : ℝ)) ≤
        Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h4A_le (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hL_pos.le] at hmul
    nlinarith
  have hmax_le : (max q 3 : ℝ) ≤ Real.log (n : ℝ) / 2 := (max_le hq h3_le).trans hALL_le
  exact hN₀ hn0 hq (hN₁ hn1 hmax_le) hS

/-- **Corollary 4, Item 2a (private-key adaptive with negligible fooling rate
`IsNegligible μ`)**. -/
theorem corollary4_privKey_negligible_item2a {c δ ε : ℝ} {μ : ℕ → ℝ} (hc : 3 < c)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : IsNegligible μ) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {Key : Type u} {S : PrivKeyScheme Key Bool n m q},
      N₀ ≤ n → (q : ℝ) ≤ Real.log (n : ℝ) / (2 * c * Real.log (Real.log (n : ℝ))) →
      IsPrivKeyInsdelLDCAtError S δ ε (μ n) →
      Real.exp ((oblAdaptExpConst * δ * ε / 8) * (Real.log (n : ℝ)) ^ (c - 2)) ≤ (m : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := corollary4_privKey_item2a.{u} hc hδ0 hε0 hε1
  obtain ⟨N₁, hN₁⟩ := negligible_le_subexp_thresh hε0 hμ
  let L₁ : ℝ := max (Real.exp 1) (max 36 ((12 * c) ^ 2))
  refine ⟨max N₀ (max N₁ (Nat.ceil (Real.exp L₁) + 1)), fun {n m q Key S} hn hq hS ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hL_ge : L₁ ≤ Real.log (n : ℝ) :=
    nat_ceil_exp_add_one_le_log n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hL_exp1 : Real.exp 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL_ge
  have hL_36 : 36 ≤ Real.log (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hLL_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_exp1
  have h3_le : (3 : ℝ) ≤ Real.log (n : ℝ) / 2 := by linarith
  have hq_le_half : (q : ℝ) ≤ Real.log (n : ℝ) / 2 := by
    have hden : 2 ≤ 2 * c * Real.log (Real.log (n : ℝ)) := by nlinarith
    exact hq.trans (div_le_div_of_nonneg_left hL_pos.le (by norm_num) hden)
  have hmax_le : (max q 3 : ℝ) ≤ Real.log (n : ℝ) / 2 := max_le hq_le_half h3_le
  exact hN₀ hn0 hq (hN₁ hn1 hmax_le) hS

/-- **Corollary 4, Item 2b (private-key adaptive with negligible fooling rate
`IsNegligible μ`)**. -/
theorem corollary4_privKey_negligible_item2b {D d δ ε : ℝ} {μ : ℕ → ℝ} (hD : 0 < D)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : IsNegligible μ) :
    ∃ N₀ : ℕ, ∀ {n m q : ℕ} {Key : Type u} {S : PrivKeyScheme Key Bool n m q},
      N₀ ≤ n → (m : ℝ) ≤ D * (n : ℝ) ^ d →
      IsPrivKeyInsdelLDCAtError S δ ε (μ n) →
      Real.log (n : ℝ) / (8 * Real.log (Real.log (n : ℝ))) < (q : ℝ) := by
  obtain ⟨N₁, hN₁⟩ :=
    corollary4_privKey_negligible_item2a.{u} (c := 4) (by norm_num) hδ0 hε0 hε1 hμ
  let K : ℝ := oblAdaptExpConst * δ * ε / 8
  have hK_pos : 0 < K := by dsimp only [K]; have := oblAdaptExpConst_pos; positivity
  let L₁ : ℝ := max 2 ((|Real.log D| + |d|) / K + 1)
  refine ⟨max N₁ (Nat.ceil (Real.exp L₁) + 1), fun {n m q Key S} hn hm hS ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hL_ge : L₁ ≤ Real.log (n : ℝ) :=
    nat_ceil_exp_add_one_le_log n ((le_max_right _ _).trans hn)
  exact cor4_item2b_of_item2a hD hK_pos hL_ge hm fun hq ↦
    hN₁ hn1 (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hq) hS

end Papers.arxiv_2111_01060
