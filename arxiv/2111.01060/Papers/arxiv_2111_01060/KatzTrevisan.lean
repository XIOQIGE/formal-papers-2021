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

public import Papers.arxiv_2111_01060.Defs

/-!
# General-Query Katz--Trevisan Adaptive-to-Non-Adaptive Reduction

This module formalizes the general-$q$ Katz--Trevisan adaptive-to-non-adaptive decoder reduction
discussed in Section 1.1.2 (`intro.tex:117-119`, footnote 1) of Blocki, Cheng, Grigorescu, Li,
Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable Codes for
Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean axioms.

Given a finite nonempty alphabet `α` (`K = |α|`) and any `q ≥ 1`, an adaptive `QueryTree α Bool
m' q` is simulated non-adaptively by sampling `q - 1` uniformly random guessed responses
`g : Fin (q - 1) → α` together with a uniformly random fallback bit `c : Bool`. Whenever the
guesses match the adaptive execution (or a fixed default symbol `a₀` after early termination at a
leaf), the rule outputs `t.eval y`; otherwise it outputs `c`. This yields the exact identity
$$\Pr[\mathrm{Dec}_{\mathrm{na}}(y) = b]
  = \frac{1 - K^{-(q - 1)}}{2} + K^{-(q - 1)} \Pr[\mathrm{Dec}(y) = b]$$
for every word `y` and bit `b`, converting adaptive `(q, δ, ε)` insdel LDCs, private-key insdel
LDCs, and channel-on-average LDCs into non-adaptive `(q, δ, ε / K^{q - 1})` counterparts.

## Main declarations

* `Papers.arxiv_2111_01060.treeToNonAdaptive`: Deterministic non-adaptive simulation of a
  depth-`(d + 1)` adaptive `QueryTree α Bool m' (d + 1)` given guesses `g : Fin d → α` and
  fallback bit `c : Bool`.
* `Papers.arxiv_2111_01060.adaptToNonAdaptive`: Randomized Katz--Trevisan reduction sending
  `PMF (QueryTree α Bool m' q)` to `PMF (NonAdaptiveRule α Bool m' q)`.
* `Papers.arxiv_2111_01060.nonAdaptiveDecProb_adaptToNonAdaptive`: Exact success-probability
  identity for `adaptToNonAdaptive`.
* `Papers.arxiv_2111_01060.isNonAdaptiveInsdelLDC_of_isInsdelLDC`: Public-key adaptive-to-non-
  adaptive reduction `(q, δ, ε) ↦ (q, δ, ε / |α|^{q - 1})`.
* `Papers.arxiv_2111_01060.isNonAdaptivePrivKey_of_privKey`: Private-key adaptive-to-non-
  adaptive reduction preserving `keyDist`, `enc`, and fooling bound `μ_err`.
* `Papers.arxiv_2111_01060.isNonAdaptiveChannel_of_channel`: Channel-on-average adaptive-to-non-
  adaptive reduction for binary channels `(q, ε) ↦ (q, ε / 2^{q - 1})`.

## Source correspondence

* Footnote 1 and adaptive reduction (`intro.tex:117-119`, `intro.tex:141`) ↔
  `treeToNonAdaptive`, `adaptToNonAdaptive`, `nonAdaptiveDecProb_adaptToNonAdaptive`,
  `isNonAdaptiveInsdelLDC_of_isInsdelLDC`, `isNonAdaptivePrivKey_of_privKey`,
  `isNonAdaptiveChannel_of_channel`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

private def evalLeafZero {α β : Type*} {m' : ℕ} : QueryTree α β m' 0 → β
  | .leaf out => out

private theorem evalLeafZero_eq_eval {α β : Type*} {m' : ℕ} (t : QueryTree α β m' 0)
    (y : Fin m' → α) :
    evalLeafZero t = t.eval y := by
  cases t with
  | leaf out => rw [QueryTree.eval_leaf]; rfl

/-- Deterministic non-adaptive simulation of an adaptive `QueryTree α Bool m' (d + 1)` using
guessed answers `g : Fin d → α`, fallback bit `c : Bool`, and default padding symbol `a₀ : α`
for early leaves. -/
def treeToNonAdaptive {α : Type*} [DecidableEq α] {m' : ℕ} (a₀ : α) :
    {d : ℕ} → QueryTree α Bool m' (d + 1) → (Fin d → α) → Bool → NonAdaptiveRule α Bool m' (d + 1)
  | 0, .leaf out, _, _ =>
    ⟨∅, by simp, fun _ ↦ out⟩
  | 0, .query idx next, _, _ =>
    ⟨{idx}, by simp, fun v ↦ evalLeafZero (next (v ⟨idx, Finset.mem_singleton_self idx⟩))⟩
  | d + 1, .leaf out, g, c =>
    ⟨∅, by simp, fun _ ↦ if ∀ j : Fin (d + 1), g j = a₀ then out else c⟩
  | d + 1, .query idx next, g, c =>
    let r := treeToNonAdaptive a₀ (next (g 0)) (fun j ↦ g j.succ) c
    ⟨insert idx r.queries,
      (Finset.card_insert_le idx r.queries).trans (Nat.succ_le_succ r.card_le),
      fun v ↦
        if v ⟨idx, Finset.mem_insert_self idx r.queries⟩ = g 0 then
          r.combine (fun j ↦ v ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        else c⟩

/-- Unique guess vector `g* : Fin d → α` on which `treeToNonAdaptive a₀ t g c` follows the true
execution of `t` on `y` (padding remaining steps after an early leaf with `a₀`). -/
private def matchGuess {α : Type*} {m' : ℕ} (a₀ : α) :
    {d : ℕ} → QueryTree α Bool m' (d + 1) → (Fin m' → α) → (Fin d → α)
  | 0, _, _ => Fin.elim0
  | _ + 1, .leaf _, _ => fun _ ↦ a₀
  | _ + 1, .query idx next, y => Fin.cons (y idx) (matchGuess a₀ (next (y idx)) y)

private theorem treeToNonAdaptive_eval {α : Type*} [DecidableEq α] {m' : ℕ} (a₀ : α) :
    ∀ {d : ℕ} (t : QueryTree α Bool m' (d + 1)) (g : Fin d → α) (c : Bool) (y : Fin m' → α),
      (treeToNonAdaptive a₀ t g c).eval y =
        if g = matchGuess a₀ t y then t.eval y else c
  | 0, .leaf out, g, c, y => by
    have hg : g = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    rw [NonAdaptiveRule.eval_def]
    simp only [treeToNonAdaptive, matchGuess, hg, ↓reduceIte, QueryTree.eval_leaf]
  | 0, .query idx next, g, c, y => by
    have hg : g = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    rw [NonAdaptiveRule.eval_def]
    simp only [matchGuess, hg, ↓reduceIte, QueryTree.eval_query]
    exact evalLeafZero_eq_eval (next (y idx)) y
  | d + 1, .leaf out, g, c, y => by
    rw [NonAdaptiveRule.eval_def]
    simp only [treeToNonAdaptive, matchGuess, QueryTree.eval_leaf]
    have hiff : (∀ j : Fin (d + 1), g j = a₀) ↔ g = (fun _ : Fin (d + 1) ↦ a₀) := by
      constructor
      · intro h; exact funext h
      · intro h j; exact congrFun h j
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  | d + 1, .query idx next, g, c, y => by
    have hcons_iff : g = Fin.cons (y idx) (matchGuess a₀ (next (y idx)) y) ↔
        y idx = g 0 ∧ (fun j : Fin d ↦ g j.succ) = matchGuess a₀ (next (y idx)) y := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using (congrFun h 0).symm
        · ext j; simpa using congrFun h j.succ
      · rintro ⟨h0, htail⟩
        ext j
        refine Fin.cases ?_ ?_ j
        · simpa using h0.symm
        · intro k; simpa using congrFun htail k
    rw [NonAdaptiveRule.eval_def]
    change (if y idx = g 0 then
        (treeToNonAdaptive a₀ (next (g 0)) (fun j ↦ g j.succ) c).combine (fun j ↦ y j.1)
      else c) =
      if g = Fin.cons (y idx) (matchGuess a₀ (next (y idx)) y) then
        (QueryTree.query idx next).eval y else c
    by_cases h0 : y idx = g 0
    · simp only [h0, ↓reduceIte]
      rw [← NonAdaptiveRule.eval_def]
      split_ifs with h1
      · rw [← h0, treeToNonAdaptive_eval a₀ (next (y idx)) (fun j ↦ g j.succ) c y,
          QueryTree.eval_query]
        rw [← h0] at h1
        have htail := (hcons_iff.mp h1).2
        simp only [htail, ↓reduceIte]
      · rw [← h0, treeToNonAdaptive_eval a₀ (next (y idx)) (fun j ↦ g j.succ) c y]
        rw [← h0] at h1
        have hnt : (fun j : Fin d ↦ g j.succ) ≠ matchGuess a₀ (next (y idx)) y :=
          fun ht ↦ h1 (hcons_iff.mpr ⟨h0, ht⟩)
        simp only [hnt, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      split_ifs with h1
      · exact absurd (hcons_iff.mp h1).1 h0
      · rfl

/-- Randomized Katz--Trevisan reduction sending a distribution over depth-`(d + 1)` adaptive
query trees to a distribution over non-adaptive `(d + 1)`-query rules. -/
noncomputable def adaptToNonAdaptive {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {m' d : ℕ} (μ : PMF (QueryTree α Bool m' (d + 1))) :
    PMF (NonAdaptiveRule α Bool m' (d + 1)) :=
  let a₀ : α := Classical.arbitrary α
  μ.bind fun t ↦
    (uniformFintype ((Fin d → α) × Bool)).map fun gc ↦ treeToNonAdaptive a₀ t gc.1 gc.2

/-- Exact success-probability identity for the general-$q$ Katz--Trevisan reduction:
$$\Pr[\mathrm{Dec}_{\mathrm{na}}(y) = b] = \frac{1 - |\alpha|^{-d}}{2}
  + |\alpha|^{-d} \Pr[\mathrm{Dec}(y) = b].$$ -/
theorem nonAdaptiveDecProb_adaptToNonAdaptive {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {m' d : ℕ} (μ : PMF (QueryTree α Bool m' (d + 1))) (y : Fin m' → α) (b : Bool) :
    nonAdaptiveDecProb (adaptToNonAdaptive μ) y b =
      (1 - ((Fintype.card α : ℝ) ^ d)⁻¹) / 2 +
        ((Fintype.card α : ℝ) ^ d)⁻¹ * treeDecProb μ y b := by
  classical
  let a₀ : α := Classical.arbitrary α
  let K : ℕ := Fintype.card α
  have hKpos : 0 < K := Fintype.card_pos
  have hKd_pos : 0 < K ^ d := pow_pos hKpos d
  have hKdR_pos : (0 : ℝ) < (K : ℝ) ^ d := by exact_mod_cast hKd_pos
  have hKdE_ne0 : ((K ^ d : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast hKd_pos.ne'
  rw [nonAdaptiveDecProb_def, treeDecProb_def, pmfEventProb_eq_toReal_tsum,
    pmfEventProb_eq_toReal_tsum]
  have hmap_lhs : (∑' r : NonAdaptiveRule α Bool m' (d + 1),
      if r.eval y = b then adaptToNonAdaptive μ r else 0) =
      ((adaptToNonAdaptive μ).map fun r ↦ decide (r.eval y = b)) true := by
    rw [PMF.map_apply]
    refine tsum_congr fun r ↦ ?_
    by_cases h : r.eval y = b <;> simp [h]
  have hmap_rhs : (∑' t : QueryTree α Bool m' (d + 1), if t.eval y = b then μ t else 0) =
      (μ.map fun t ↦ decide (t.eval y = b)) true := by
    rw [PMF.map_apply]
    refine tsum_congr fun t ↦ ?_
    by_cases h : t.eval y = b <;> simp [h]
  rw [hmap_lhs, hmap_rhs]
  dsimp only [adaptToNonAdaptive]
  rw [PMF.map_bind]
  let c0 : ENNReal := ((K ^ d - 1 : ℕ) : ENNReal) / ((2 * K ^ d : ℕ) : ENNReal)
  let c1 : ENNReal := ((K ^ d : ℕ) : ENNReal)⁻¹
  have hinner : ∀ t : QueryTree α Bool m' (d + 1),
      ((((uniformFintype ((Fin d → α) × Bool)).map fun gc ↦
          treeToNonAdaptive a₀ t gc.1 gc.2).map fun r ↦ decide (r.eval y = b)) true) =
        c0 + c1 * (if t.eval y = b then (1 : ENNReal) else 0) := fun t ↦ by
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hcard_prod : Fintype.card ((Fin d → α) × Bool) = 2 * K ^ d := by
      simp [K, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    let gStar : Fin d → α := matchGuess a₀ t y
    trans ∑ g : Fin d → α, ∑ c : Bool,
        if (if g = gStar then t.eval y else c) = b then
          (((2 * K ^ d : ℕ) : ENNReal))⁻¹ else 0
    · refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Function.comp_apply, uniformFintype_apply, hcard_prod,
        treeToNonAdaptive_eval a₀ t g c y]
      by_cases h : (if g = gStar then t.eval y else c) = b <;> simp [gStar, h]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ gStar)]
    have hstar : (∑ c : Bool, if (if gStar = gStar then t.eval y else c) = b then
        (((2 * K ^ d : ℕ) : ENNReal))⁻¹ else 0) =
        c1 * (if t.eval y = b then (1 : ENNReal) else 0) := by
      simp only [↓reduceIte, Fintype.sum_bool]
      by_cases he : t.eval y = b
      · simp only [he, ↓reduceIte, mul_one, c1]
        rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num))
          (Or.inl (by norm_num))]
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      · simp [he]
    have hother : (∑ g ∈ Finset.univ.erase gStar, ∑ c : Bool,
        if (if g = gStar then t.eval y else c) = b then
          (((2 * K ^ d : ℕ) : ENNReal))⁻¹ else 0) = c0 := by
      have heach : ∀ g ∈ Finset.univ.erase gStar,
          (∑ c : Bool, if (if g = gStar then t.eval y else c) = b then
            (((2 * K ^ d : ℕ) : ENNReal))⁻¹ else 0) =
            (((2 * K ^ d : ℕ) : ENNReal))⁻¹ := fun g hg ↦ by
        have hne : g ≠ gStar := (Finset.mem_erase.mp hg).1
        simp only [hne, ↓reduceIte, Fintype.sum_bool]
        cases b <;> simp
      dsimp only [c0]
      rw [Finset.sum_congr rfl heach, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    rw [hstar, hother, add_comm]
  have hbind : (((μ.bind fun t ↦
      ((uniformFintype ((Fin d → α) × Bool)).map fun gc ↦
        treeToNonAdaptive a₀ t gc.1 gc.2).map fun r ↦ decide (r.eval y = b))) true) =
      c0 + c1 * (μ.map fun t ↦ decide (t.eval y = b)) true := by
    rw [PMF.bind_apply]
    simp_rw [hinner, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    congr 1
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    by_cases heq : t.eval y = b <;> simp [heq, mul_comm, eq_comm]
  have hc0_neTop : c0 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (by exact_mod_cast (Nat.mul_pos (by decide) hKd_pos).ne')
  have hc1_neTop : c1 ≠ ⊤ := ENNReal.inv_ne_top.mpr hKdE_ne0
  rw [hbind, ENNReal.toReal_add hc0_neTop
    (ENNReal.mul_ne_top hc1_neTop ((PMF.map _ _).apply_ne_top true)), ENNReal.toReal_mul]
  have hc1_real : c1.toReal = ((K : ℝ) ^ d)⁻¹ := by
    dsimp only [c1]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]
  have hc0_real : c0.toReal = (1 - ((K : ℝ) ^ d)⁻¹) / 2 := by
    dsimp only [c0]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hKd_pos.ne'), Nat.cast_pow, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp [hKdR_pos.ne']
  rw [hc0_real, hc1_real]

/-- **General-$q$ Katz--Trevisan reduction (public-key insdel LDCs)**:
Every adaptive `(q, δ, ε)`-insdel LDC (`1 ≤ q`) over a finite nonempty alphabet `α` is a
non-adaptive `(q, δ, ε / |α|^{q - 1})`-insdel LDC. -/
theorem isNonAdaptiveInsdelLDC_of_isInsdelLDC {q n m : ℕ} {δ ε : ℝ} {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α] (hq : 1 ≤ q)
    {C : (Fin n → Bool) → (Fin m → α)} (hC : IsInsdelLDC q δ ε C) :
    IsNonAdaptiveInsdelLDC q δ (ε / (Fintype.card α : ℝ) ^ (q - 1)) C := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [isInsdelLDC_def] at hC
  rw [isNonAdaptiveInsdelLDC_def]
  obtain ⟨Dec, hDec⟩ := hC
  refine ⟨fun m' i ↦ adaptToNonAdaptive (Dec m' i), fun x {m'} y hy i ↦ ?_⟩
  rw [nonAdaptiveDecProb_adaptToNonAdaptive]
  have h1 := hDec x y hy i
  have hpos : (0 : ℝ) < ((Fintype.card α : ℝ) ^ d)⁻¹ := by
    have hK : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
    positivity
  have hmul : ((Fintype.card α : ℝ) ^ d)⁻¹ * (1 / 2 + ε) ≤
      ((Fintype.card α : ℝ) ^ d)⁻¹ * treeDecProb (Dec m' i) y (x i) :=
    mul_le_mul_of_nonneg_left h1 hpos.le
  have hrew : 1 / 2 + ε / (Fintype.card α : ℝ) ^ d =
      (1 - ((Fintype.card α : ℝ) ^ d)⁻¹) / 2 +
        ((Fintype.card α : ℝ) ^ d)⁻¹ * (1 / 2 + ε) := by
    rw [div_eq_mul_inv]
    ring
  linarith

/-- **General-$q$ Katz--Trevisan reduction (private-key insdel LDCs)**:
Every adaptive `(q, δ, ε)`-private-key insdel LDC (`1 ≤ q`) over a finite nonempty alphabet `α`
yields a non-adaptive `(q, δ, ε / |α|^{q - 1})`-private-key insdel LDC with the same key
distribution, encoder, and fooling-probability bound `μ_err`. -/
theorem isNonAdaptivePrivKey_of_privKey {Key α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {q n m : ℕ} {δ ε μ_err : ℝ} (hq : 1 ≤ q)
    {S : PrivKeyScheme Key α n m q} (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    ∃ S_na : NonAdaptivePrivKeyScheme Key α n m q,
      S_na.keyDist = S.keyDist ∧ S_na.enc = S.enc ∧
        IsNonAdaptivePrivKeyInsdelLDCAtError S_na δ (ε / (Fintype.card α : ℝ) ^ (q - 1)) μ_err := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let S_na : NonAdaptivePrivKeyScheme Key α n m (d + 1) :=
    { keyDist := S.keyDist
      enc := S.enc
      dec := fun R m' i ↦ adaptToNonAdaptive (S.dec R m' i) }
  refine ⟨S_na, rfl, rfl, (isNonAdaptivePrivKeyInsdelLDCAtError_def _ _ _ _).mpr
    ((isPrivKeyInsdelLDCAtError_def _ _ _ _).mpr fun A x ↦ ?_)⟩
  have hpos : (0 : ℝ) < ((Fintype.card α : ℝ) ^ d)⁻¹ := by
    have hK : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
    positivity
  have hEq : ∀ R (w : Σ m' : ℕ, Fin m' → α),
      decide (IsFoolingWord S_na.toPrivKeyScheme δ (ε / (Fintype.card α : ℝ) ^ d) x R w) =
        decide (IsFoolingWord S δ ε x R w) := fun R w ↦ by
    congr 1
    apply propext
    rw [isFoolingWord_def, isFoolingWord_def]
    simp only [S_na, NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec, treeDecProb_toAdaptive,
      nonAdaptiveDecProb_adaptToNonAdaptive]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    have hrew : 1 / 2 + ε / (Fintype.card α : ℝ) ^ d =
        (1 - ((Fintype.card α : ℝ) ^ d)⁻¹) / 2 +
          ((Fintype.card α : ℝ) ^ d)⁻¹ * (1 / 2 + ε) := by
      rw [div_eq_mul_inv]
      ring
    rw [hrew, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hpos]
  have hprob : privKeyFoolProb S_na.toPrivKeyScheme δ (ε / (Fintype.card α : ℝ) ^ d) A x =
      privKeyFoolProb S δ ε A x := by
    rw [privKeyFoolProb_def, privKeyFoolProb_def]
    simp only [S_na, NonAdaptivePrivKeyScheme.toPrivKeyScheme_keyDist,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc]
    have hfn : (fun R ↦ (A x (S.enc R x)).map fun w ↦
          decide (IsFoolingWord S_na.toPrivKeyScheme δ (ε / (Fintype.card α : ℝ) ^ d) x R w)) =
        (fun R ↦ (A x (S.enc R x)).map fun w ↦ decide (IsFoolingWord S δ ε x R w)) := by
      funext R
      congr 1
      funext w
      exact hEq R w
    rw [hfn]
  rw [hprob]
  exact (isPrivKeyInsdelLDCAtError_def _ _ _ _).mp hS A x

/-- **General-$q$ Katz--Trevisan reduction (channel-on-average binary LDCs)**:
Every adaptive `(q, ε)`-locally decodable code on average for a binary channel `Ch` (`1 ≤ q`) is
non-adaptively `(q, ε / 2^{q - 1})`-locally decodable on average for `Ch`. -/
theorem isNonAdaptiveChannel_of_channel {q n m : ℕ} {ε : ℝ} (hq : 1 ≤ q)
    {Ch : BoolChannel m} {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsChannelLDCOnAverage q ε Ch C) :
    IsNonAdaptiveChannelLDCOnAverage q (ε / (2 : ℝ) ^ (q - 1)) Ch C := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [isChannelLDCOnAverage_def] at hC
  rw [isNonAdaptiveChannelLDCOnAverage_def]
  obtain ⟨Dec, hDec⟩ := hC
  refine ⟨fun m' i ↦ adaptToNonAdaptive (Dec m' i), fun i ↦ ?_⟩
  have h1 := hDec i
  have hrew : ∀ x : Fin n → Bool,
      (∑ y : Fin m → Bool, (Ch (C x) y).toReal *
        nonAdaptiveDecProb (adaptToNonAdaptive (Dec m i)) y (x i)) =
      (1 - ((2 : ℝ) ^ d)⁻¹) / 2 + ((2 : ℝ) ^ d)⁻¹ *
        ∑ y : Fin m → Bool, (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i) := by
    intro x
    have hsum1 : (∑ y : Fin m → Bool, (Ch (C x) y).toReal) = 1 := by
      have hts := (Ch (C x)).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun y _ ↦ (Ch (C x)).apply_ne_top y), hts, ENNReal.toReal_one]
    calc
      (∑ y : Fin m → Bool, (Ch (C x) y).toReal *
          nonAdaptiveDecProb (adaptToNonAdaptive (Dec m i)) y (x i))
        = ∑ y : Fin m → Bool, ((Ch (C x) y).toReal * ((1 - ((2 : ℝ) ^ d)⁻¹) / 2) +
            ((2 : ℝ) ^ d)⁻¹ * ((Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i))) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [nonAdaptiveDecProb_adaptToNonAdaptive]
          simp only [Fintype.card_bool, Nat.cast_ofNat]
          ring
      _ = (∑ y : Fin m → Bool, (Ch (C x) y).toReal) * ((1 - ((2 : ℝ) ^ d)⁻¹) / 2) +
            ((2 : ℝ) ^ d)⁻¹ * ∑ y : Fin m → Bool,
              (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 - ((2 : ℝ) ^ d)⁻¹) / 2 + ((2 : ℝ) ^ d)⁻¹ *
            ∑ y : Fin m → Bool, (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i) := by
          rw [hsum1, one_mul]
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.mul_sum, mul_add]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hconst : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * ((1 - ((2 : ℝ) ^ d)⁻¹) / 2)) =
      (1 - ((2 : ℝ) ^ d)⁻¹) / 2 := by
    field_simp [h2n]
  rw [hconst]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ := by positivity
  have hmul : ((2 : ℝ) ^ d)⁻¹ * (1 / 2 + ε) ≤
      ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        ∑ y : Fin m → Bool, (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i)) :=
    mul_le_mul_of_nonneg_left h1 hpos.le
  have hrew2 : 1 / 2 + ε / (2 : ℝ) ^ d =
      (1 - ((2 : ℝ) ^ d)⁻¹) / 2 + ((2 : ℝ) ^ d)⁻¹ * (1 / 2 + ε) := by
    rw [div_eq_mul_inv]
    ring
  have hcomm : ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ d)⁻¹ *
      ∑ x : Fin n → Bool, ∑ y : Fin m → Bool, (Ch (C x) y).toReal *
        treeDecProb (Dec m i) y (x i)) =
      ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool, ∑ y : Fin m → Bool, (Ch (C x) y).toReal *
          treeDecProb (Dec m i) y (x i)) := by
    ring
  linarith

end Papers.arxiv_2111_01060
